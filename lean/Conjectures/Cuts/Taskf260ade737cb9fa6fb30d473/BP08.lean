import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Bitwise
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.BP07

open scoped BigOperators
noncomputable section

namespace F260
namespace PowerEngine
open Finset PackedWord HistSieve RowSieve ZModEngine UBound FastUnpack
noncomputable section
theorem runHalfFamOn_2345 {α ι β : Type} (fam : GRFam α ι) (toSub : ι → ℕ) (ofSub : ℕ → ι)
    (half sh w : ℕ) (isOdd : Bool) (h1s : List ℕ) (onClass : ℕ → ℕ → ℕ → ℕ → β) :
    let nOf (k : ℕ) := w * lenK sh k + (fam.s2 + 1)
    let mOf (k : ℕ) := ((1 : ℕ) <<< nOf k) - 1
    let b1 := (fam.mkG (nOf 2)).fwd fun j =>
      let idx := toSub j
      let a := (h1s.getD idx 0) &&& mOf 2
      let b := (h1s.getD (half + idx) 0) &&& mOf 2
      if isOdd then subN ((1 : ℕ) <<< nOf 2) a b else addN ((1 : ℕ) <<< nOf 2) a b
    let b2 := (fam.mkG (nOf 2)).ops.sq b1
    let b2_3 := fam.maskFn (mOf 3) b2
    let b3 := (fam.mkG (nOf 3)).ops.mul b2_3 (fam.maskFn (mOf 3) b1)
    let b4 := (fam.mkG (nOf 4)).ops.sq (fam.maskFn (mOf 4) b2_3)
    let b5 := (fam.mkG (nOf 5)).ops.mul (fam.maskFn (mOf 5) b4) (fam.maskFn (mOf 5) b1)
    let fin (k : ℕ) (x : α) := ((List.range half).map fun j => (fam.mkG (nOf k)).inv x (ofSub j)).map fun y =>
      onClass k sh w (unscaleHalf fam.s2 fam.sO w (lenK sh k) isOdd y)
    runHalfFamOn fam toSub ofSub half sh w [2, 3, 4, 5] isOdd h1s onClass =
      [(2, fin 2 b2), (3, fin 3 b3), (4, fin 4 b4), (5, fin 5 b5)] := rfl


theorem c43Chain2345_eq (sp : ModSpec) (hm1 : sp.m1 = 2) (hm2 : sp.m2 = 3) (hm3 : sp.m3 = 7)
    (rows : List (List ℕ)) (sh w : ℕ) (isOdd : Bool)
    {b1 b2 b4 : C43St} {s2 s3 s4 s5 : List (List ℕ)}
    (hb1 : b1 = c43Fwd sp rows sh w 2 isOdd)
    (hb2 : b2 = c43SqOp (w * lenK sh 2 + 1) b1)
    (hs2 : s2 = c43Finish sh w 2 isOdd (Stream.summarizeTail sp.st0) b2)
    (hs3 : s3 = c43Finish sh w 3 isOdd (Stream.summarizeTail sp.st0)
      (c43MulOp (w * lenK sh 3 + 1) (c43Mask (w * lenK sh 3 + 1) b2) (c43Mask (w * lenK sh 3 + 1) b1)))
    (hb4 : b4 = c43SqOp (w * lenK sh 4 + 1) (c43Mask (w * lenK sh 4 + 1) (c43Mask (w * lenK sh 3 + 1) b2)))
    (hs4 : s4 = c43Finish sh w 4 isOdd (Stream.summarizeTail sp.st0) b4)
    (hs5 : s5 = c43Finish sh w 5 isOdd (Stream.summarizeTail sp.st0)
      (c43MulOp (w * lenK sh 5 + 1) (c43Mask (w * lenK sh 5 + 1) b4) (c43Mask (w * lenK sh 5 + 1) b1))) :
    [[2] :: s2, [3] :: s3, [4] :: s4, [5] :: s5] = Stream.runC2TailHalf sp rows sh w [2, 3, 4, 5] isOdd false := by
  have hs20 : (famC3 (famPrimeCyc 7)).s2 = 0 := rfl
  have hsO21 : (famC3 (famPrimeCyc 7)).sO = 21 := rfl
  have hfwd : ((famC3 (famPrimeCyc 7)).mkG (w * lenK sh 2 + (0 + 1))).fwd (fun j =>
      let idx := (fun (v, r) => v * 7 + r) j
      let a := ((buildAllH1Fast sp rows sh w).getD idx 0) &&& (((1 : ℕ) <<< (w * lenK sh 2 + (0 + 1))) - 1)
      let b := ((buildAllH1Fast sp rows sh w).getD (21 + idx) 0) &&& (((1 : ℕ) <<< (w * lenK sh 2 + (0 + 1))) - 1)
      if isOdd then subN ((1 : ℕ) <<< (w * lenK sh 2 + (0 + 1))) a b else addN ((1 : ℕ) <<< (w * lenK sh 2 + (0 + 1))) a b) =
      c43Fwd sp rows sh w 2 isOdd := by
    unfold c43Fwd; congr 1
  unfold Stream.runC2TailHalf evalModC2HalfOn evalModC2HalfOnH1
  rw [hm1, hm2, hm3, runHalfFamOn_2345]
  dsimp only [Bool.false_eq_true, ↓reduceIte, List.map]
  simp only [hs20, hsO21]
  rw [hfwd, ← hb1]
  have hsq : ∀ N x, ((famC3 (famPrimeCyc 7)).mkG N).ops.sq x = c43SqOp N x := fun _ _ => rfl
  have hmul : ∀ N x y, ((famC3 (famPrimeCyc 7)).mkG N).ops.mul x y = c43MulOp N x y := fun _ _ _ => rfl
  have hmsk : ∀ N x, (famC3 (famPrimeCyc 7)).maskFn (((1 : ℕ) <<< N) - 1) x = c43Mask N x := fun _ _ => rfl
  have hfin : ∀ k x, (((List.range 21).map fun j => ((famC3 (famPrimeCyc 7)).mkG (w * lenK sh k + 1)).inv x (j / 7, j % 7)).map fun y =>
      Stream.summarizeTail sp.st0 k sh w (unscaleHalf 0 21 w (lenK sh k) isOdd y)) = c43Finish sh w k isOdd (Stream.summarizeTail sp.st0) x := fun _ _ => rfl
  simp only [Nat.zero_add, hsq, hmul, hmsk, hfin]
  rw [← hb2, ← hb4, hs2, hs3, hs4, hs5]
  rfl


theorem c16Chain23_eq (sp : ModSpec) (hm1 : sp.m1 = 1) (hm2 : sp.m2 = 1) (hm3 : sp.m3 = 16) (hphi : sp.phi = 16)
    (rows : List (List ℕ)) (sh w : ℕ)
    {b1 b2 : C16St} {s2 s3 : List (List ℕ)}
    (hb1 : b1 = c16Fwd sp rows sh w)
    (hb2 : b2 = c16SqOp (w * lenK sh 2 + 4) b1)
    (hs2 : s2 = c16Finish sh w 2 (Stream.summarizeTail sp.st0) b2)
    (hs3 : s3 = c16Finish sh w 3 (Stream.summarizeTail sp.st0)
      (c16MulOp (w * lenK sh 3 + 4) (c16Mask (w * lenK sh 3 + 4) b2) (c16Mask (w * lenK sh 3 + 4) b1))) :
    [[2] :: s2, [3] :: s3] = Stream.runBatchTail sp rows sh w [2, 3] false := by
  unfold Stream.runBatchTail evalModBatch runModChain
  rw [hm1, hm2, hm3, hphi]
  change _ =
    (let x1 := c16Fwd sp rows sh w
     let x2 := c16SqOp (w * lenK sh 2 + 4) x1
     [[2] :: c16Finish sh w 2 (Stream.summarizeTail sp.st0) x2,
      [3] :: c16Finish sh w 3 (Stream.summarizeTail sp.st0) (c16MulOp (w * lenK sh 3 + 4) (c16Mask (w * lenK sh 3 + 4) x2) (c16Mask (w * lenK sh 3 + 4) x1))])
  dsimp only
  rw [← hb1, ← hb2, hs2, hs3]


theorem runHalfFamOn_23_eq {α ι β : Type} (fam : GRFam α ι) (toSub : ι → ℕ) (ofSub : ℕ → ι)
    (half sh w : ℕ) (isOdd : Bool) (h1s : List ℕ) (onClass : ℕ → ℕ → ℕ → ℕ → β)
    {b1 b2 : α} {s2 s3 : List β}
    (hb1 : b1 = hfFwd fam toSub half sh w 2 isOdd h1s)
    (hb2 : b2 = hfSq fam sh w 2 b1)
    (hs2 : s2 = hfFinish fam ofSub half sh w 2 isOdd onClass b2)
    (hs3 : s3 = hfFinish fam ofSub half sh w 3 isOdd onClass (hfMul fam sh w 3 (hfMask fam sh w 3 b2) (hfMask fam sh w 3 b1))) :
    [(2, s2), (3, s3)] = runHalfFamOn fam toSub ofSub half sh w [2, 3] isOdd h1s onClass := by
  subst hb1; subst hb2; subst hs2; subst hs3; rfl


theorem runHalfFamOn_34_eq {α ι β : Type} (fam : GRFam α ι) (toSub : ι → ℕ) (ofSub : ℕ → ι)
    (half sh w : ℕ) (isOdd : Bool) (h1s : List ℕ) (onClass : ℕ → ℕ → ℕ → ℕ → β)
    {b1 b2 : α} {s3 s4 : List β}
    (hb1 : b1 = hfFwd fam toSub half sh w 3 isOdd h1s)
    (hb2 : b2 = hfSq fam sh w 3 b1)
    (hs3 : s3 = hfFinish fam ofSub half sh w 3 isOdd onClass (hfMul fam sh w 3 b2 b1))
    (hs4 : s4 = hfFinish fam ofSub half sh w 4 isOdd onClass (hfSq fam sh w 4 (hfMask fam sh w 4 b2))) :
    [(3, s3), (4, s4)] = runHalfFamOn fam toSub ofSub half sh w [3, 4] isOdd h1s onClass := by
  subst hb1; subst hb2; subst hs3; subst hs4; rfl


theorem hfChain23_eq {α ι : Type} (sp : ModSpec) (rows : List (List ℕ)) (sh w : ℕ) (isOdd inc1 : Bool)
    (fam : GRFam α ι) (toSub : ι → ℕ) (ofSub : ℕ → ι) (half : ℕ)
    (hdisp : ∀ h, evalModC2HalfOnH1 sp h sh w [2, 3] isOdd inc1 (Stream.summarizeTail sp.st0) =
      (if inc1 then [(1, h.map (Stream.summarizeTail sp.st0 1 sh w))] else []) ++
      runHalfFamOn fam toSub ofSub half sh w [2, 3] isOdd h (Stream.summarizeTail sp.st0))
    {h1s : List ℕ} {b1 b2 : α} {s1 s2 s3 : List (List ℕ)}
    (hh1 : h1s = buildAllH1Fast sp rows sh w)
    (hs1 : inc1 = true → s1 = h1s.map (Stream.summarizeTail sp.st0 1 sh w))
    (hb1 : b1 = hfFwd fam toSub half sh w 2 isOdd h1s)
    (hb2 : b2 = hfSq fam sh w 2 b1)
    (hs2 : s2 = hfFinish fam ofSub half sh w 2 isOdd (Stream.summarizeTail sp.st0) b2)
    (hs3 : s3 = hfFinish fam ofSub half sh w 3 isOdd (Stream.summarizeTail sp.st0) (hfMul fam sh w 3 (hfMask fam sh w 3 b2) (hfMask fam sh w 3 b1))) :
    (if inc1 then [[1] :: s1] else []) ++ [[2] :: s2, [3] :: s3] =
      Stream.runC2TailHalf sp rows sh w [2, 3] isOdd inc1 := by
  rw [← runC2TailHalfH1_eq, ← hh1]
  unfold Stream.runC2TailHalfH1
  rw [hdisp h1s, ← runHalfFamOn_23_eq fam toSub ofSub half sh w isOdd h1s (Stream.summarizeTail sp.st0) hb1 hb2 hs2 hs3]
  cases inc1 <;> simp_all


theorem hfChain34_eq {α ι : Type} (sp : ModSpec) (rows : List (List ℕ)) (sh w : ℕ) (isOdd : Bool)
    (fam : GRFam α ι) (toSub : ι → ℕ) (ofSub : ℕ → ι) (half : ℕ)
    (hdisp : ∀ h, evalModC2HalfOnH1 sp h sh w [3, 4] isOdd false (Stream.summarizeTail sp.st0) =
      runHalfFamOn fam toSub ofSub half sh w [3, 4] isOdd h (Stream.summarizeTail sp.st0))
    {h1s : List ℕ} {b1 b2 : α} {s3 s4 : List (List ℕ)}
    (hh1 : h1s = buildAllH1Fast sp rows sh w)
    (hb1 : b1 = hfFwd fam toSub half sh w 3 isOdd h1s)
    (hb2 : b2 = hfSq fam sh w 3 b1)
    (hs3 : s3 = hfFinish fam ofSub half sh w 3 isOdd (Stream.summarizeTail sp.st0) (hfMul fam sh w 3 b2 b1))
    (hs4 : s4 = hfFinish fam ofSub half sh w 4 isOdd (Stream.summarizeTail sp.st0) (hfSq fam sh w 4 (hfMask fam sh w 4 b2))) :
    [[3] :: s3, [4] :: s4] = Stream.runC2TailHalf sp rows sh w [3, 4] isOdd false := by
  rw [← runC2TailHalfH1_eq, ← hh1]
  unfold Stream.runC2TailHalfH1
  rw [hdisp h1s, ← runHalfFamOn_34_eq fam toSub ofSub half sh w isOdd h1s (Stream.summarizeTail sp.st0) hb1 hb2 hs3 hs4]
  rfl

end
end PowerEngine
end F260

namespace F260
namespace Stream
noncomputable section
open Finset PackedWord WheelCert HistSieve RowSieve UBound PowerEngine
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable def kKnotAnchor :
    PLift (MicroGrid.anchor knotBlock = knotAnchorVal ∧
      MicroGrid.node0 jlo0Const ≤ XLO ∧
      xPrevInit ≤ MicroGrid.node0 jlo0Const ∧
      7000000000 ≤ MicroGrid.node0 jlo0Const) := ⟨by decide +kernel⟩


noncomputable def kLogBCUT : PLift (MicroGrid.rawEdge (MicroGrid.last0 - 1) < BCUT) := ⟨by
  have hb := (MicroGrid.edgeVal_bounds 36811 142 (by decide) (by decide)).2
  have hr := (MicroGrid.edge_range 36811 142).1
  have he1 : Real.exp 1 ≤ (2.7182818286 : ℝ) := Real.exp_one_lt_d9.le
  have hq : Real.exp (255431 / 1048576 : ℝ) ≤ (1.2758315 : ℝ) := by
    refine (Real.exp_bound' (n := 7) (by norm_num) (by norm_num) (by decide)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hp1 : Real.exp 17 ≤ (2.7182818286 : ℝ) ^ 17 := by
    rw [show (17 : ℝ) = (17 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he1 17
  have hp2 : Real.exp (4 * (255431 / 1048576 : ℝ)) ≤ (1.2758315 : ℝ) ^ 4 := by
    rw [show (4 : ℝ) * (255431 / 1048576 : ℝ) = (4 : ℕ) * (255431 / 1048576 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hq 4
  have hexp : Real.exp (((36811 : ℝ) * 256 + 142) / 524288) < (BCUT : ℝ) := by
    rw [show ((36811 : ℝ) * 256 + 142) / 524288 = (17 : ℝ) + 4 * (255431 / 1048576) by norm_num, Real.exp_add]
    change Real.exp 17 * Real.exp (4 * (255431 / 1048576 : ℝ)) < (64000000 : ℝ)
    exact (mul_le_mul hp1 hp2 (Real.exp_pos _).le (by positivity)).trans_lt (by norm_num)
  have hreal : (MicroGrid.edge 36811 142 : ℝ) < (BCUT : ℝ) := lt_of_le_of_lt (hr.trans hb) hexp
  change MicroGrid.edge 36811 142 < BCUT
  exact_mod_cast hreal⟩


theorem sv_phi_pos {sp : ModSpec} (hsv : SpecValid sp) : 0 < sp.phi := by
  obtain ⟨hq9, _, _, hphi, _⟩ := hsv
  rw [← hphi]
  exact Nat.totient_pos.mpr (by omega)

theorem sv_sh_ok {sp : ModSpec} (hsv : SpecValid sp) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    sp.shMin ≤ shOf sp k ∧ shOf sp k ≤ 4 ∧ 2 ^ shOf sp k ∣ sp.st0 := by
  obtain ⟨_, _, _, _, _, hsh, _⟩ := hsv
  exact hsh k hk1 hk7

theorem sv_st0 {sp : ModSpec} (hsv : SpecValid sp) :
    sp.st0 = 2 ∨ sp.st0 = 4 ∨ sp.st0 = 8 ∨ sp.st0 = 16 ∨ sp.st0 = 32 ∨ sp.st0 = 64 := by
  obtain ⟨_, _, _, _, _, _, hst, _⟩ := hsv
  exact hst

theorem sv_elem_prop {sp : ModSpec} (hsv : SpecValid sp) (c : ℕ) (hc : c < sp.phi) :
    1 ≤ elemIdx sp c ∧ elemIdx sp c < sp.q ∧ (elemIdx sp c).Coprime sp.q := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hep, _⟩ := hsv
  exact hep c hc


theorem sv_elem_surj {sp : ModSpec} (hsv : SpecValid sp) (a : ℕ) (ha : a < sp.q) (hcop : a.Coprime sp.q) :
    ∃ c < sp.phi, elemIdx sp c = a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsurj, _⟩ := hsv
  exact hsurj a ha hcop


theorem logB_bounds :
    (logBLo : ℝ) ≤ (LDEN : ℝ) * Real.log (BCUT : ℝ) ∧
      (LDEN : ℝ) * Real.log (BCUT : ℝ) ≤ (logBHi : ℝ) := by
  have h1 := MicroGrid.endpoint0_lower (j := MicroGrid.last0 - 1) (by decide) (m := BCUT)
    (by decide) le_rfl (by unfold MicroGrid.endpoint0; exact lt_of_le_of_lt (min_le_right ..) kLogBCUT.down)
  have h2 := MicroGrid.endpoint0_upper (j := MicroGrid.last0) (by decide) (m := BCUT)
    (by decide) (by unfold MicroGrid.endpoint0; exact le_min le_rfl MicroGrid.kEdgeLast.down)
  have hL : (LDEN : ℝ) = 512 * 524288 := by norm_num [LDEN]
  have hlast : ((MicroGrid.last0 - 1 : ℕ) : ℝ) + 1 = (MicroGrid.last0 : ℝ) := by norm_num [MicroGrid.last0]
  rw [hlast] at h1
  constructor
  · have h1m := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ (LDEN : ℝ))
    have hsimp : (LDEN : ℝ) * (((MicroGrid.last0 : ℝ) - 1 / 4096) / 524288) = 512 * (MicroGrid.last0 : ℝ) - 1 / 8 := by
      rw [hL]; ring
    rw [hsimp] at h1m
    have hcast : (logBLo : ℝ) = 512 * (MicroGrid.last0 : ℝ) - 1 := by norm_num [logBLo, MicroGrid.last0]
    rw [hcast]
    exact le_trans (by linarith only) h1m
  · have h2m := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ (LDEN : ℝ))
    have hsimp : (LDEN : ℝ) * (((MicroGrid.last0 : ℝ) + 1) / 524288) = 512 * ((MicroGrid.last0 : ℝ) + 1) := by
      rw [hL]; ring
    rw [hsimp] at h2m
    have hcast : (logBHi : ℝ) = 512 * ((MicroGrid.last0 : ℝ) + 1) := by norm_num [logBHi, MicroGrid.last0]
    rw [hcast]; exact h2m


theorem edgeOf_anchor (b s : ℕ) : edgeOf (MicroGrid.anchor b) s = MicroGrid.edge b s := rfl

theorem advAnchor_sound {d fuel b a b' a' : ℕ} (ha : a = MicroGrid.anchor b)
    (h : advAnchor d fuel b a = some (b', a')) : a' = MicroGrid.anchor b' := by
  induction fuel generalizing b a with
  | zero => simp [advAnchor] at h
  | succ fuel ih =>
    unfold advAnchor at h
    split_ifs at h
    · exact ih (by rw [ha]; rfl) h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ha

noncomputable def LogDEntryOk (e : ℕ × ℤ × ℕ × ℕ) : Prop :=
  let (d, mu, lo, hi) := e
  1 ≤ d ∧ d ≤ DMAX ∧ mu = muW9 d ∧ (mu = 1 ∨ mu = -1) ∧
  (lo : ℝ) ≤ (LDEN : ℝ) * Real.log (d : ℝ) ∧ (LDEN : ℝ) * Real.log (d : ℝ) ≤ (hi : ℝ)

theorem muW9_vals (d : ℕ) : muW9 d = 0 ∨ muW9 d = 1 ∨ muW9 d = -1 := by
  unfold muW9; dsimp only; split_ifs <;> simp


theorem buildLogDAux_sound {fuel b a : ℕ} {ds : List ℕ} {acc out : List (ℕ × ℤ × ℕ × ℕ)}
    (ha : a = MicroGrid.anchor b) (hds : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ DMAX)
    (hacc : ∀ e ∈ acc, LogDEntryOk e)
    (hrun : buildLogDAux fuel b a ds acc = some out) :
    (∀ e ∈ out, LogDEntryOk e) ∧
    out.map Prod.fst = acc.reverse.map Prod.fst ++ ds.filter (fun d => muW9 d != 0) := by
  induction ds generalizing b a acc with
  | nil =>
    simp only [buildLogDAux, Option.some.injEq] at hrun; subst hrun
    exact ⟨fun e he => hacc e (List.mem_reverse.mp he), by simp⟩
  | cons d rest ih =>
    have hd_bd := hds d (by simp)
    have hrest_bd : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ DMAX := fun x hx => hds x (by simp [hx])
    unfold buildLogDAux at hrun
    dsimp only at hrun
    by_cases hmu0 : muW9 d = 0
    · have hbeq : (muW9 d == 0) = true := beq_iff_eq.mpr hmu0
      simp only [hbeq, ↓reduceIte] at hrun
      obtain ⟨hok, hmap⟩ := ih ha hrest_bd hacc hrun
      refine ⟨hok, ?_⟩
      rw [hmap]; simp [hmu0]
    · have hbeq : (muW9 d == 0) = false := beq_false_of_ne hmu0
      have hne_b : (muW9 d != 0) = true := by simp [bne_iff_ne, hmu0]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hrun
      have hmu_pm : muW9 d = 1 ∨ muW9 d = -1 := by
        rcases muW9_vals d with h | h | h; exact (hmu0 h).elim; exact Or.inl h; exact Or.inr h
      by_cases hd1 : d = 1
      · have hd1b : (d == 1) = true := beq_iff_eq.mpr hd1
        simp only [hd1b, ↓reduceIte] at hrun
        have hok1 : LogDEntryOk (1, 1, 0, 0) := by
          subst hd1
          refine ⟨le_rfl, by decide, by decide, Or.inl rfl, by simp, by simp⟩
        obtain ⟨hok, hmap⟩ := ih ha hrest_bd (fun e he => by
          rcases List.mem_cons.mp he with rfl | hmem; exact hok1; exact hacc e hmem) hrun
        refine ⟨hok, ?_⟩
        rw [hmap]; subst hd1; simp [hne_b]
      · have hd1b : (d == 1) = false := beq_false_of_ne hd1
        simp only [hd1b, Bool.false_eq_true, ↓reduceIte] at hrun
        cases hadv : advAnchor d fuel b a with
        | none => simp [hadv] at hrun
        | some ba =>
          rcases ba with ⟨b', a'⟩
          simp only [hadv] at hrun
          set s := bsearchS a' d 9 0 256
          split_ifs at hrun with hchk
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
            obtain ⟨⟨⟨⟨hb59, hs256⟩, hd29⟩, hlo⟩, hhi⟩ := hchk
            have ha' : a' = MicroGrid.anchor b' := advAnchor_sound ha hadv
            rw [ha', edgeOf_anchor] at hlo hhi
            have hL : (LDEN : ℝ) = 512 * 524288 := by norm_num [LDEN]
            have hlog_lo := MicroGrid.log_above_edge b' s d hb59 (by omega) hd29 hlo
            have hlog_hi := MicroGrid.log_below_edge b' (s + 1) d hb59 (by omega) (by omega) hhi
            have hokd : LogDEntryOk (d, muW9 d, 512 * (256 * b' + s) - 1, 512 * (256 * b' + s + 1)) := by
              refine ⟨hd_bd.1, hd_bd.2, rfl, hmu_pm, ?_, ?_⟩
              · have hm := mul_le_mul_of_nonneg_left hlog_lo (by norm_num : (0 : ℝ) ≤ (LDEN : ℝ))
                rw [hL] at hm ⊢
                have hpos : 1 ≤ 512 * (256 * b' + s) := by
                  by_contra! h0
                  have hb0 : b' = 0 := by omega
                  have hs0 : s = 0 := by omega
                  rw [hb0, hs0] at hhi
                  have : MicroGrid.edge 0 (0 + 1) = 1 := by decide
                  omega
                have hcast : ((512 * (256 * b' + s) - 1 : ℕ) : ℝ) = 512 * (256 * (b' : ℝ) + (s : ℝ)) - 1 := by
                  rw [Nat.cast_sub hpos]; push_cast; ring
                have hsimp : (512 : ℝ) * 524288 * (((b' : ℝ) * 256 + (s : ℝ) - 1 / 4096) / 524288) =
                    512 * (256 * (b' : ℝ) + (s : ℝ)) - 1 / 8 := by ring
                rw [hsimp] at hm
                rw [hcast]; linarith only [hm]
              · have hm := mul_le_mul_of_nonneg_left hlog_hi (by norm_num : (0 : ℝ) ≤ (LDEN : ℝ))
                rw [hL] at hm ⊢
                have hsimp : (512 : ℝ) * 524288 * (((b' : ℝ) * 256 + ((s + 1 : ℕ) : ℝ)) / 524288) =
                    512 * ((b' : ℝ) * 256 + ((s + 1 : ℕ) : ℝ)) := by ring
                rw [hsimp] at hm
                have hcast : ((512 * (256 * b' + s + 1) : ℕ) : ℝ) = 512 * ((b' : ℝ) * 256 + ((s + 1 : ℕ) : ℝ)) := by
                  push_cast; ring
                rw [hcast]; linarith only [hm]
            obtain ⟨hok, hmap⟩ := ih ha' hrest_bd (fun e he => by
              rcases List.mem_cons.mp he with rfl | hmem; exact hokd; exact hacc e hmem) hrun
            refine ⟨hok, ?_⟩
            rw [hmap]; simp [hne_b]


theorem buildLogD_sound {out : List (ℕ × ℤ × ℕ × ℕ)} (h : buildLogD = some out) :
    (∀ e ∈ out, LogDEntryOk e) ∧
    out.map Prod.fst = ((List.range DMAX).map (· + 1)).filter (fun d => muW9 d != 0) := by
  unfold buildLogD at h
  have hba : anchor6896 = MicroGrid.anchor baseBlock := anchor6896_eq
  have hbd : ∀ d ∈ (List.range DMAX).map (· + 1), 1 ≤ d ∧ d ≤ DMAX := by
    intro d hd; simp only [List.mem_map, List.mem_range] at hd
    obtain ⟨k, hk, rfl⟩ := hd; omega
  have hres := buildLogDAux_sound hba hbd (by simp) h
  exact ⟨hres.1, by simpa only [List.reverse_nil, List.map_nil, List.nil_append] using hres.2⟩

theorem ite_some_eq {α : Type} {c : Bool} {a : Option α} {x : α}
    (h : (if c = true then a else none) = some x) : c = true ∧ a = some x := by
  cases c <;> simp at h ⊢; exact h

theorem ite_true_false_eq {c b : Bool}
    (h : (if c = true then b else false) = true) : c = true ∧ b = true := by
  cases c <;> simp at h ⊢; exact h


theorem ite_branch_true {c a b : Bool}
    (h : (if c = true then a else b) = true) : (c = true ∧ a = true) ∨ (c = false ∧ b = true) := by
  cases c <;> simpa using h

theorem ite_branch_some {α : Type} {c : Bool} {a b : Option α} {v : α}
    (h : (if c = true then a else b) = some v) : (c = true ∧ a = some v) ∨ (c = false ∧ b = some v) := by
  cases c <;> simpa using h

theorem list_get_eq {α : Type} (l : List α) {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (h : i = j) : l[i] = l[j] := by
  subst h; rfl


theorem findFirst_some {n r : ℕ} {p : ℕ → Bool} (h : findFirst n p = some r) :
    r < n ∧ p r = true := by
  induction n with
  | zero => simp [findFirst] at h
  | succ n ih =>
    unfold findFirst at h
    cases hf : findFirst n p with
    | some k =>
      simp only [hf, Option.some.injEq] at h; subst h
      have := ih hf; exact ⟨by omega, this.2⟩
    | none =>
      simp only [hf] at h
      split_ifs at h with hp
      simp only [Option.some.injEq] at h; subst h; exact ⟨by omega, hp⟩

theorem S0_0_div_10 : 10 ∣ S0_0 := by decide

theorem S0Lo_lt (sp : ModSpec) : S0Lo sp < 2 ^ 42 := by
  unfold S0Lo
  exact (Nat.succ_le_succ (Nat.div_le_self S0_0 sp.phi)).trans_lt (by decide : S0_0 + 1 < 2 ^ 42)


theorem S0Lo_cast_ge {sp : ModSpec} (hphi : 0 < sp.phi) :
    (S0_0 : ℝ) / (sp.phi : ℝ) ≤ ((S0Lo sp : ℕ) : ℝ) := by
  unfold S0Lo
  rw [div_le_iff₀ (by exact_mod_cast hphi : (0 : ℝ) < (sp.phi : ℝ))]
  exact_mod_cast (by rw [mul_comm]; exact (Nat.lt_mul_div_succ S0_0 hphi).le : S0_0 ≤ (S0_0 / sp.phi + 1) * sp.phi)

theorem S0Hi_cast_le {sp : ModSpec} (hphi : 0 < sp.phi) :
    ((S0_0 / sp.phi : ℕ) : ℝ) ≤ (S0_0 : ℝ) / (sp.phi : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hphi : (0 : ℝ) < (sp.phi : ℝ))]
  exact_mod_cast Nat.div_mul_le_self S0_0 sp.phi


theorem epHi_ge {sp : ModSpec} (hsv : SpecValid sp) :
    (S0_0 : ℝ) * ((sp.eNum : ℝ) / 10 + WheelCert.rhoQ sp.q) ≤ (epHi sp : ℝ) := by
  have hq_pos : 0 < sp.q := by have := hsv.1; omega
  have hden_posN : 0 < 676039 * rhoDenN sp.q := Nat.mul_pos (by decide) (rhoDenN_pos hq_pos)
  have h10 : ((S0_0 / 10 : ℕ) : ℝ) * 10 = (S0_0 : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (S0_0_div_10)
  have hrho : (S0_0 : ℝ) * WheelCert.rhoQ sp.q =
      ((S0_0 * 110592 : ℕ) : ℝ) / ((676039 * rhoDenN sp.q : ℕ) : ℝ) := by
    unfold WheelCert.rhoQ; push_cast; ring
  have hdiv : ((S0_0 * 110592 : ℕ) : ℝ) / ((676039 * rhoDenN sp.q : ℕ) : ℝ) ≤
      (((S0_0 * 110592) / (676039 * rhoDenN sp.q) : ℕ) : ℝ) + 1 := by
    have hden_pos : (0 : ℝ) < ((676039 * rhoDenN sp.q : ℕ) : ℝ) := by exact_mod_cast hden_posN
    rw [div_le_iff₀ hden_pos]
    have hlt := Nat.lt_mul_div_succ (S0_0 * 110592) hden_posN
    have hle : ((S0_0 * 110592 : ℕ) : ℝ) ≤ ((676039 * rhoDenN sp.q : ℕ) : ℝ) *
        ((((S0_0 * 110592) / (676039 * rhoDenN sp.q) : ℕ) : ℝ) + 1) := by exact_mod_cast hlt.le
    linarith only [hle]
  unfold epHi; push_cast
  rw [mul_add, hrho]
  have hterm1 : (S0_0 : ℝ) * ((sp.eNum : ℝ) / 10) = ((S0_0 / 10 : ℕ) : ℝ) * (sp.eNum : ℝ) := by
    rw [← h10]; ring
  linarith only [hterm1, hdiv]


theorem floor_mul_log_diff {x d : ℕ} (hd : 1 ≤ d) (hBY : BCUT < x / d) :
    let Y := x / d
    0 ≤ ((x : ℝ) / (d : ℝ)) * (Real.log (x : ℝ) - 1) - (Y : ℝ) * (Real.log ((d * Y : ℕ) : ℝ) - 1) ∧
    ((x : ℝ) / (d : ℝ)) * (Real.log (x : ℝ) - 1) - (Y : ℝ) * (Real.log ((d * Y : ℕ) : ℝ) - 1) ≤ Real.log (x : ℝ) := by
  intro Y
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hY_posN : 0 < Y := by dsimp [Y]; unfold BCUT at hBY; omega
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY_posN
  have hdY_le : d * Y ≤ x := Nat.mul_div_le x d
  have hx_lt : x < d * (Y + 1) := by
    have := Nat.lt_mul_div_succ x (by omega : 0 < d); dsimp [Y]; omega
  have hdY_pos : (0 : ℝ) < ((d * Y : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd hY_posN
  have hx_pos : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le hdY_pos (by exact_mod_cast hdY_le)
  have hdY_ge4 : (4 : ℝ) ≤ ((d * Y : ℕ) : ℝ) := by
    have : 4 ≤ d * Y := by have : BCUT < Y := hBY; unfold BCUT at this; nlinarith
    exact_mod_cast this
  have hlogdY_ge1 : 1 ≤ Real.log ((d * Y : ℕ) : ℝ) := by
    have h4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have h1 := Real.log_le_log (Real.exp_pos 1) (h4.trans hdY_ge4)
    rwa [Real.log_exp] at h1
  have hlog_mono : Real.log ((d * Y : ℕ) : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log hdY_pos (by exact_mod_cast hdY_le)
  have hY_le_xd : (Y : ℝ) ≤ (x : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]; exact_mod_cast (by rw [mul_comm]; exact hdY_le)
  have hxd_lt_Y1 : (x : ℝ) / (d : ℝ) - (Y : ℝ) < 1 := by
    have h1 : (x : ℝ) < (d : ℝ) * ((Y : ℝ) + 1) := by exact_mod_cast hx_lt
    have h2 : (x : ℝ) / (d : ℝ) < (Y : ℝ) + 1 := (div_lt_iff₀ hd_pos).2 (by linarith only [h1])
    linarith only [h2]
  constructor
  · have h1 := mul_le_mul hY_le_xd (by linarith only [hlog_mono] : Real.log ((d * Y : ℕ) : ℝ) - 1 ≤ Real.log (x : ℝ) - 1)
      (by linarith only [hlogdY_ge1]) (div_nonneg hx_pos.le hd_pos.le)
    linarith only [h1]
  · have hlog_diff : Real.log (x : ℝ) - Real.log ((d * Y : ℕ) : ℝ) ≤ (x : ℝ) / ((d * Y : ℕ) : ℝ) - 1 := by
      rw [← Real.log_div hx_pos.ne' hdY_pos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hx_pos hdY_pos)
    have hY_log : (Y : ℝ) * (Real.log (x : ℝ) - Real.log ((d * Y : ℕ) : ℝ)) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hlog_diff hY_pos.le
      have h2 : (Y : ℝ) * ((x : ℝ) / ((d * Y : ℕ) : ℝ) - 1) = (x : ℝ) / (d : ℝ) - (Y : ℝ) := by
        push_cast; field_simp [hd_pos.ne', hY_pos.ne']
      linarith only [h1, h2, hxd_lt_Y1]
    have h3 : ((x : ℝ) / (d : ℝ) - (Y : ℝ)) * (Real.log (x : ℝ) - 1) ≤ Real.log (x : ℝ) - 1 := by
      have h4 := mul_le_mul_of_nonneg_right hxd_lt_Y1.le (by linarith only [hlogdY_ge1, hlog_mono] : 0 ≤ Real.log (x : ℝ) - 1)
      linarith only [h4]
    have hsplit : ((x : ℝ) / (d : ℝ)) * (Real.log (x : ℝ) - 1) - (Y : ℝ) * (Real.log ((d * Y : ℕ) : ℝ) - 1) =
        ((x : ℝ) / (d : ℝ) - (Y : ℝ)) * (Real.log (x : ℝ) - 1) +
        (Y : ℝ) * (Real.log (x : ℝ) - Real.log ((d * Y : ℕ) : ℝ)) := by ring
    linarith only [hsplit, hY_log, h3]


theorem longSum_eq_sum_d (x q a : ℕ) :
    (∑ n ∈ residueRange x q a, F260.D (rough W9 μ * largeFactors (rough W9 ζ) BCUT) n) =
      ∑ d ∈ Icc 1 (x / (BCUT + 1)),
        if d.Coprime W9 then
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ m ∈ (Ioc BCUT (x / d)).filter (fun m => m.Coprime W9 ∧ (d * m) % q = a % q),
              Real.log ((d * m : ℕ) : ℝ)
        else 0 := by
  have hLHS : (∑ n ∈ residueRange x q a, F260.D (rough W9 μ * largeFactors (rough W9 ζ) BCUT) n) =
      ∑ p ∈ (residueRange x q a).sigma (fun n => n.divisorsAntidiagonal),
        rough W9 μ p.2.1 * largeFactors (rough W9 ζ) BCUT p.2.2 * Real.log (p.1 : ℝ) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [F260.D, ArithmeticFunction.pmul_apply, ArithmeticFunction.log_apply,
      ArithmeticFunction.mul_apply, Finset.sum_mul]
  have hRHS : (∑ d ∈ Icc 1 (x / (BCUT + 1)),
        if d.Coprime W9 then
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ m ∈ (Ioc BCUT (x / d)).filter (fun m => m.Coprime W9 ∧ (d * m) % q = a % q),
              Real.log ((d * m : ℕ) : ℝ)
        else 0) =
      ∑ p ∈ ((Icc 1 (x / (BCUT + 1))).filter (fun d => d.Coprime W9)).sigma
          (fun d => (Ioc BCUT (x / d)).filter (fun m => m.Coprime W9 ∧ (d * m) % q = a % q)),
        ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * Real.log ((p.1 * p.2 : ℕ) : ℝ) := by
    rw [Finset.sum_sigma, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs
    · rw [Finset.mul_sum]
    · rfl
  rw [hLHS, hRHS]
  let S1 := ((residueRange x q a).sigma (fun n => n.divisorsAntidiagonal)).filter
    (fun p => p.2.1.Coprime W9 ∧ p.2.2.Coprime W9 ∧ BCUT < p.2.2)
  have hS1 : (∑ p ∈ (residueRange x q a).sigma (fun n => n.divisorsAntidiagonal),
      rough W9 μ p.2.1 * largeFactors (rough W9 ζ) BCUT p.2.2 * Real.log (p.1 : ℝ)) =
      ∑ p ∈ S1, rough W9 μ p.2.1 * largeFactors (rough W9 ζ) BCUT p.2.2 * Real.log (p.1 : ℝ) := by
    symm; apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hnot
    simp only [S1, mem_filter, hp, true_and, not_and, not_lt] at hnot
    by_cases h1 : p.2.1.Coprime W9
    · by_cases h2 : p.2.2.Coprime W9
      · have hle : p.2.2 ≤ BCUT := hnot h1 h2
        have hl : largeFactors (rough W9 ζ) BCUT p.2.2 = 0 := by
          change rough W9 ζ p.2.2 - (if p.2.2 ≤ BCUT then rough W9 ζ p.2.2 else 0) = 0
          simp [hle]
        rw [hl, mul_zero, zero_mul]
      · have hl : largeFactors (rough W9 ζ) BCUT p.2.2 = 0 := by
          change (if p.2.2.Coprime W9 then (ζ : AF) p.2.2 else 0) -
            (if p.2.2 ≤ BCUT then (if p.2.2.Coprime W9 then (ζ : AF) p.2.2 else 0) else 0) = 0
          simp [h2]
        rw [hl, mul_zero, zero_mul]
    · have hm : rough W9 μ p.2.1 = 0 := by change (if p.2.1.Coprime W9 then _ else 0) = 0; simp [h1]
      rw [hm, zero_mul, zero_mul]
  rw [hS1]
  apply Finset.sum_bij (fun p _ => ⟨p.2.1, p.2.2⟩)
  · rintro ⟨n, ⟨d, m⟩⟩ hp
    simp only [S1, mem_filter, mem_sigma, residueRange, mem_range, Nat.mem_divisorsAntidiagonal,
      mem_Icc, mem_Ioc] at hp ⊢
    obtain ⟨⟨⟨hnx, hnmod⟩, ⟨hdm, hn0⟩⟩, hd_cop, hm_cop, hmB⟩ := hp
    have hd1 : 1 ≤ d := by
      by_contra! h0
      have hd0 : d = 0 := by omega
      subst hd0; simp at hdm; exact hn0 hdm.symm
    have hdx : d * (BCUT + 1) ≤ x := by nlinarith
    have hd_le : d ≤ x / (BCUT + 1) := (Nat.le_div_iff_mul_le (by decide : 0 < BCUT + 1)).mpr hdx
    have hm_le : m ≤ x / d := (Nat.le_div_iff_mul_le hd1).mpr (by rw [mul_comm]; omega)
    exact ⟨⟨⟨hd1, hd_le⟩, hd_cop⟩, ⟨hmB, hm_le⟩, hm_cop, hdm ▸ hnmod⟩
  · rintro ⟨n1, ⟨d1, m1⟩⟩ hp1 ⟨n2, ⟨d2, m2⟩⟩ hp2 heq
    simp only [S1, mem_filter, mem_sigma, Nat.mem_divisorsAntidiagonal] at hp1 hp2
    have h1 : d1 = d2 := congrArg Sigma.fst heq
    have h2 : m1 = m2 := congrArg Sigma.snd heq
    have hn : n1 = n2 := by rw [← hp1.1.2.1, ← hp2.1.2.1, h1, h2]
    subst hn h1 h2; rfl
  · rintro ⟨d, m⟩ hp
    simp only [mem_sigma, mem_filter, mem_Icc, mem_Ioc] at hp
    obtain ⟨⟨⟨hd1, hd_le⟩, hd_cop⟩, ⟨hmB, hm_le⟩, hm_cop, hmod⟩ := hp
    have hdm_le : d * m ≤ x := (Nat.mul_le_mul_left d hm_le).trans (Nat.mul_div_le x d)
    have hdm_ne : d * m ≠ 0 := Nat.mul_ne_zero (by omega) (by unfold BCUT at hmB; omega)
    refine ⟨⟨d * m, (d, m)⟩, ?_, rfl⟩
    simp only [S1, mem_filter, mem_sigma, residueRange, mem_range, Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨⟨by omega, hmod⟩, ⟨trivial, hdm_ne⟩⟩, hd_cop, hm_cop, hmB⟩
  · rintro ⟨n, ⟨d, m⟩⟩ hp
    simp only [S1, mem_filter, mem_sigma, Nat.mem_divisorsAntidiagonal] at hp
    obtain ⟨⟨_, ⟨hdm, _⟩⟩, hd_cop, hm_cop, hmB⟩ := hp
    have hm_ne : m ≠ 0 := by unfold BCUT at hmB; omega
    have hmu : rough W9 μ d = ((ArithmeticFunction.moebius d : ℤ) : ℝ) := by
      change (if d.Coprime W9 then _ else 0) = _
      rw [if_pos hd_cop]; rfl
    have hlg : largeFactors (rough W9 ζ) BCUT m = 1 := by
      change (if m.Coprime W9 then (ζ : AF) m else 0) -
        (if m ≤ BCUT then (if m.Coprime W9 then (ζ : AF) m else 0) else 0) = 1
      rw [if_pos hm_cop, if_neg (by omega : ¬(m ≤ BCUT)), sub_zero]
      simp [hm_ne]
    rw [hmu, hlg, mul_one, ← hdm]


noncomputable def LongEntryValid (sp : ModSpec) (c dCap : ℕ) (e : LongEntry) : Prop :=
  e.aHi < 2 ^ 45 ∧ e.bPosHi < 2 ^ 115 ∧ e.bNegHi < 2 ^ 115 ∧
  ∀ x, BCUT + 1 ≤ x → x ≤ XMAX → x / (BCUT + 1) = dCap →
    let S := ∑ n ∈ residueRange x sp.q (elemIdx sp c), F260.D (rough W9 μ * largeFactors (rough W9 ζ) BCUT) n
    (e.aLo : ℝ) * (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) + (e.bPosLo : ℝ) - (e.bNegHi : ℝ) -
      (epHi sp : ℝ) * (2 * (e.nD : ℝ) * ((LDEN : ℝ) * Real.log (x : ℝ)) - (e.sLogLo : ℝ))
      ≤ (S0_0 : ℝ) * (LDEN : ℝ) * S ∧
    (S0_0 : ℝ) * (LDEN : ℝ) * S ≤
      (e.aHi : ℝ) * (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) + (e.bPosHi : ℝ) - (e.bNegLo : ℝ) +
      (epHi sp : ℝ) * (2 * (e.nD : ℝ) * ((LDEN : ℝ) * Real.log (x : ℝ)) - (e.sLogLo : ℝ))


theorem longTerm_bound {sp : ModSpec} (hsv : SpecValid sp)
    (hwheel : WheelCert.ErrorBound W9 sp.q (WheelCert.rhoQ sp.q) ((sp.eNum : ℝ) / 10))
    {c d dInv c' lLo lHi x : ℕ} (hc : c < sp.phi)
    (hd1 : 1 ≤ d) (hdM : d ≤ DMAX) (hd_cop : d.Coprime W9)
    (hinv : (d * dInv) % sp.q = 1) (hc' : c' < sp.phi)
    (had : elemIdx sp c' = (elemIdx sp c * dInv) % sp.q)
    (hlogd : (lLo : ℝ) ≤ (LDEN : ℝ) * Real.log (d : ℝ) ∧ (LDEN : ℝ) * Real.log (d : ℝ) ≤ (lHi : ℝ))
    (hBY : BCUT < x / d) :
    let a := elemIdx sp c
    let ad := elemIdx sp c'
    let fB := wheelCountQ W9 sp.q ad BCUT
    let s0 := S0_0
    let den := 676039 * rhoDenN sp.q * d
    let qLo := (s0 * 110592) / den
    let qHi := (s0 * 110592 + den - 1) / den
    let rBLo := (s0 * LDEN * 110592 * BCUT) / (676039 * rhoDenN sp.q)
    let rBHi := rBLo + 1
    let fLo := s0 * fB * (lLo + logBLo)
    let fHi := s0 * fB * (lHi + logBHi)
    let T := ∑ m ∈ (Ioc BCUT (x / d)).filter (fun m => m.Coprime W9 ∧ (d * m) % sp.q = a % sp.q),
        Real.log ((d * m : ℕ) : ℝ)
    (qLo : ℝ) * (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) + (rBLo : ℝ) - (fHi : ℝ) -
      (epHi sp : ℝ) * (2 * ((LDEN : ℝ) * Real.log (x : ℝ)) - ((lLo + logBLo : ℕ) : ℝ))
      ≤ (s0 : ℝ) * (LDEN : ℝ) * T ∧
    (s0 : ℝ) * (LDEN : ℝ) * T ≤
      (qHi : ℝ) * (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) + (rBHi : ℝ) - (fLo : ℝ) +
      (epHi sp : ℝ) * (2 * ((LDEN : ℝ) * Real.log (x : ℝ)) - ((lLo + logBLo : ℕ) : ℝ)) := by
  intro a ad fB s0 den qLo qHi rBLo rBHi fLo fHi T
  have hq9 := hsv.1
  have ha_prop := sv_elem_prop hsv c hc
  have had_prop := sv_elem_prop hsv c' hc'
  have ha_lt : a < sp.q := ha_prop.2.1
  have had_lt : ad < sp.q := had_prop.2.1
  have had_cop : ad.Coprime sp.q := had_prop.2.2
  have hmul_iff : ∀ m : ℕ, (d * m) % sp.q = a % sp.q ↔ m % sp.q = ad % sp.q := by
    intro m; rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt had_lt]
    constructor
    · intro h
      have h1 : (dInv * (d * m)) % sp.q = (dInv * a) % sp.q := by
        rw [Nat.mul_mod, h]; conv_rhs => rw [Nat.mul_mod, Nat.mod_eq_of_lt ha_lt]
      have h2 : (dInv * (d * m)) % sp.q = m % sp.q := by
        rw [show dInv * (d * m) = (d * dInv) * m by ring, Nat.mul_mod, hinv, one_mul, Nat.mod_mod]
      rw [← h2, h1, mul_comm]; dsimp only [ad]; rw [had]
    · intro h
      have h1 : (d * m) % sp.q = (d * ad) % sp.q := by
        rw [Nat.mul_mod, h]; conv_rhs => rw [Nat.mul_mod, Nat.mod_eq_of_lt had_lt]
      have h2 : (d * ad) % sp.q = a := by
        dsimp only [ad]; rw [had, Nat.mul_mod_mod, show d * (a * dInv) = (d * dInv) * a by ring,
          Nat.mul_mod, hinv, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt ha_lt]
      rw [h1, h2]
  have hT_eq : T = ∑ m ∈ (Ioc BCUT (x / d)).filter (fun m => m.Coprime W9 ∧ Nat.mod m sp.q = Nat.mod ad sp.q),
      Real.log ((d * m : ℕ) : ℝ) := by
    dsimp only [T]
    exact Finset.sum_congr (Finset.filter_congr fun m _ => and_congr_right fun _ => hmul_iff m) fun _ _ => rfl
  have hρ_nn : 0 ≤ WheelCert.rhoQ sp.q := by unfold WheelCert.rhoQ; positivity
  have hE_nn : 0 ≤ (sp.eNum : ℝ) / 10 := by positivity
  have hcnt : ∀ m : ℕ, |(wheelCountQ W9 sp.q ad m : ℝ) - WheelCert.rhoQ sp.q * (m : ℝ)| ≤ (sp.eNum : ℝ) / 10 := by
    intro m
    have h := hwheel ad had_lt had_cop (m : ℝ) (Nat.cast_nonneg m)
    rwa [Nat.floor_natCast] at h
  have habel := discrete_abel_log_mul (w := W9) (q := sp.q) (a := ad) (d := d) (B := BCUT) (Y := x / d)
    (by decide) hBY hd1 hρ_nn hE_nn hcnt
  rw [← hT_eq] at habel
  have hfl := floor_mul_log_diff hd1 hBY
  have hY_pos : 0 < x / d := by unfold BCUT at hBY; omega
  have hdY_le : d * (x / d) ≤ x := Nat.mul_div_le x d
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (lt_of_lt_of_le (Nat.mul_pos hd1 hY_pos) hdY_le)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hY_posR : (0 : ℝ) < ((x / d : ℕ) : ℝ) := by exact_mod_cast hY_pos
  have hlogdY_le : Real.log ((d * (x / d) : ℕ) : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by exact_mod_cast Nat.mul_pos hd1 hY_pos) (by exact_mod_cast hdY_le)
  have hlogY_eq : Real.log ((x / d : ℕ) : ℝ) = Real.log ((d * (x / d) : ℕ) : ℝ) - Real.log (d : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul hd_pos.ne' hY_posR.ne']; ring
  have hlogdB : Real.log ((d * BCUT : ℕ) : ℝ) = Real.log (d : ℝ) + Real.log (BCUT : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul hd_pos.ne' (by norm_num [BCUT])]
  have hfl_mul : |WheelCert.rhoQ sp.q * ((x / d : ℕ) : ℝ) * (Real.log ((d * (x / d) : ℕ) : ℝ) - 1) -
      WheelCert.rhoQ sp.q * ((x : ℝ) / (d : ℝ)) * (Real.log (x : ℝ) - 1)| ≤ WheelCert.rhoQ sp.q * Real.log (x : ℝ) := by
    rw [show WheelCert.rhoQ sp.q * ((x / d : ℕ) : ℝ) * (Real.log ((d * (x / d) : ℕ) : ℝ) - 1) -
        WheelCert.rhoQ sp.q * ((x : ℝ) / (d : ℝ)) * (Real.log (x : ℝ) - 1) =
        -(WheelCert.rhoQ sp.q * (((x : ℝ) / (d : ℝ)) * (Real.log (x : ℝ) - 1) -
          ((x / d : ℕ) : ℝ) * (Real.log ((d * (x / d) : ℕ) : ℝ) - 1))) by ring,
      abs_neg, abs_mul, abs_of_nonneg hρ_nn, abs_of_nonneg hfl.1]
    exact mul_le_mul_of_nonneg_left hfl.2 hρ_nn
  obtain ⟨ha1, ha2⟩ := abs_le.mp habel
  obtain ⟨hf1, hf2⟩ := abs_le.mp hfl_mul
  have herr_le : ((sp.eNum : ℝ) / 10) * (Real.log ((d * (x / d) : ℕ) : ℝ) + Real.log ((x / d : ℕ) : ℝ) - Real.log (BCUT : ℝ)) +
      WheelCert.rhoQ sp.q * (Real.log ((x / d : ℕ) : ℝ) - Real.log (BCUT : ℝ)) + WheelCert.rhoQ sp.q * Real.log (x : ℝ) ≤
      ((sp.eNum : ℝ) / 10 + WheelCert.rhoQ sp.q) * (2 * Real.log (x : ℝ) - Real.log (d : ℝ) - Real.log (BCUT : ℝ)) := by
    rw [hlogY_eq]; nlinarith only [hlogdY_le, hE_nn, hρ_nn]
  have hs0_nn : (0 : ℝ) ≤ (s0 : ℝ) := Nat.cast_nonneg _
  have hLD_pos : (0 : ℝ) < (LDEN : ℝ) := by norm_num [LDEN]
  have hcomb_lo : (s0 : ℝ) * (WheelCert.rhoQ sp.q / (d : ℝ)) * ((x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1))) +
      (s0 : ℝ) * (LDEN : ℝ) * WheelCert.rhoQ sp.q * (BCUT : ℝ) -
      (s0 : ℝ) * (fB : ℝ) * ((LDEN : ℝ) * Real.log (d : ℝ) + (LDEN : ℝ) * Real.log (BCUT : ℝ)) -
      (s0 : ℝ) * ((sp.eNum : ℝ) / 10 + WheelCert.rhoQ sp.q) *
        (2 * ((LDEN : ℝ) * Real.log (x : ℝ)) - (LDEN : ℝ) * Real.log (d : ℝ) - (LDEN : ℝ) * Real.log (BCUT : ℝ)) ≤
      (s0 : ℝ) * (LDEN : ℝ) * T := by
    have hcore : WheelCert.rhoQ sp.q * ((x : ℝ) / (d : ℝ)) * (Real.log (x : ℝ) - 1) +
        WheelCert.rhoQ sp.q * (BCUT : ℝ) - (fB : ℝ) * (Real.log (d : ℝ) + Real.log (BCUT : ℝ)) -
        ((sp.eNum : ℝ) / 10 + WheelCert.rhoQ sp.q) * (2 * Real.log (x : ℝ) - Real.log (d : ℝ) - Real.log (BCUT : ℝ)) ≤ T := by
      have ha1' : WheelCert.rhoQ sp.q * ((x / d : ℕ) : ℝ) * (Real.log ((d * (x / d) : ℕ) : ℝ) - 1) +
          WheelCert.rhoQ sp.q * (BCUT : ℝ) - (fB : ℝ) * (Real.log (d : ℝ) + Real.log (BCUT : ℝ)) -
          ((sp.eNum : ℝ) / 10 * (Real.log ((d * (x / d) : ℕ) : ℝ) + Real.log ((x / d : ℕ) : ℝ) - Real.log (BCUT : ℝ)) +
            WheelCert.rhoQ sp.q * (Real.log ((x / d : ℕ) : ℝ) - Real.log (BCUT : ℝ))) ≤ T := by
        rw [← hlogdB]; linarith only [ha1]
      linarith only [ha1', hf1, herr_le]
    have hm := mul_le_mul_of_nonneg_left hcore (mul_nonneg hs0_nn hLD_pos.le)
    have hre : (s0 : ℝ) * (LDEN : ℝ) * (WheelCert.rhoQ sp.q * ((x : ℝ) / (d : ℝ)) * (Real.log (x : ℝ) - 1) +
        WheelCert.rhoQ sp.q * (BCUT : ℝ) - (fB : ℝ) * (Real.log (d : ℝ) + Real.log (BCUT : ℝ)) -
        ((sp.eNum : ℝ) / 10 + WheelCert.rhoQ sp.q) * (2 * Real.log (x : ℝ) - Real.log (d : ℝ) - Real.log (BCUT : ℝ))) =
        (s0 : ℝ) * (WheelCert.rhoQ sp.q / (d : ℝ)) * ((x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1))) +
        (s0 : ℝ) * (LDEN : ℝ) * WheelCert.rhoQ sp.q * (BCUT : ℝ) -
        (s0 : ℝ) * (fB : ℝ) * ((LDEN : ℝ) * Real.log (d : ℝ) + (LDEN : ℝ) * Real.log (BCUT : ℝ)) -
        (s0 : ℝ) * ((sp.eNum : ℝ) / 10 + WheelCert.rhoQ sp.q) *
          (2 * ((LDEN : ℝ) * Real.log (x : ℝ)) - (LDEN : ℝ) * Real.log (d : ℝ) - (LDEN : ℝ) * Real.log (BCUT : ℝ)) := by ring
    linarith only [hm, hre]
  have hcomb_hi : (s0 : ℝ) * (LDEN : ℝ) * T ≤
      (s0 : ℝ) * (WheelCert.rhoQ sp.q / (d : ℝ)) * ((x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1))) +
      (s0 : ℝ) * (LDEN : ℝ) * WheelCert.rhoQ sp.q * (BCUT : ℝ) -
      (s0 : ℝ) * (fB : ℝ) * ((LDEN : ℝ) * Real.log (d : ℝ) + (LDEN : ℝ) * Real.log (BCUT : ℝ)) +
      (s0 : ℝ) * ((sp.eNum : ℝ) / 10 + WheelCert.rhoQ sp.q) *
        (2 * ((LDEN : ℝ) * Real.log (x : ℝ)) - (LDEN : ℝ) * Real.log (d : ℝ) - (LDEN : ℝ) * Real.log (BCUT : ℝ)) := by
    have hcore : T ≤ WheelCert.rhoQ sp.q * ((x : ℝ) / (d : ℝ)) * (Real.log (x : ℝ) - 1) +
        WheelCert.rhoQ sp.q * (BCUT : ℝ) - (fB : ℝ) * (Real.log (d : ℝ) + Real.log (BCUT : ℝ)) +
        ((sp.eNum : ℝ) / 10 + WheelCert.rhoQ sp.q) * (2 * Real.log (x : ℝ) - Real.log (d : ℝ) - Real.log (BCUT : ℝ)) := by
      have ha2' : T ≤ WheelCert.rhoQ sp.q * ((x / d : ℕ) : ℝ) * (Real.log ((d * (x / d) : ℕ) : ℝ) - 1) +
          WheelCert.rhoQ sp.q * (BCUT : ℝ) - (fB : ℝ) * (Real.log (d : ℝ) + Real.log (BCUT : ℝ)) +
          ((sp.eNum : ℝ) / 10 * (Real.log ((d * (x / d) : ℕ) : ℝ) + Real.log ((x / d : ℕ) : ℝ) - Real.log (BCUT : ℝ)) +
            WheelCert.rhoQ sp.q * (Real.log ((x / d : ℕ) : ℝ) - Real.log (BCUT : ℝ))) := by
        rw [← hlogdB]; linarith only [ha2]
      linarith only [ha2', hf2, herr_le]
    have hm := mul_le_mul_of_nonneg_left hcore (mul_nonneg hs0_nn hLD_pos.le)
    have hre : (s0 : ℝ) * (LDEN : ℝ) * (WheelCert.rhoQ sp.q * ((x : ℝ) / (d : ℝ)) * (Real.log (x : ℝ) - 1) +
        WheelCert.rhoQ sp.q * (BCUT : ℝ) - (fB : ℝ) * (Real.log (d : ℝ) + Real.log (BCUT : ℝ)) +
        ((sp.eNum : ℝ) / 10 + WheelCert.rhoQ sp.q) * (2 * Real.log (x : ℝ) - Real.log (d : ℝ) - Real.log (BCUT : ℝ))) =
        (s0 : ℝ) * (WheelCert.rhoQ sp.q / (d : ℝ)) * ((x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1))) +
        (s0 : ℝ) * (LDEN : ℝ) * WheelCert.rhoQ sp.q * (BCUT : ℝ) -
        (s0 : ℝ) * (fB : ℝ) * ((LDEN : ℝ) * Real.log (d : ℝ) + (LDEN : ℝ) * Real.log (BCUT : ℝ)) +
        (s0 : ℝ) * ((sp.eNum : ℝ) / 10 + WheelCert.rhoQ sp.q) *
          (2 * ((LDEN : ℝ) * Real.log (x : ℝ)) - (LDEN : ℝ) * Real.log (d : ℝ) - (LDEN : ℝ) * Real.log (BCUT : ℝ)) := by ring
    linarith only [hm, hre]
  have hq_pos : 0 < sp.q := by have := hsv.1; omega
  have hden_posN : 0 < den := by
    dsimp [den]; exact Nat.mul_pos (Nat.mul_pos (by decide) (rhoDenN_pos hq_pos)) hd1
  have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_posN
  have hq_eq : (s0 : ℝ) * (WheelCert.rhoQ sp.q / (d : ℝ)) = ((s0 * 110592 : ℕ) : ℝ) / (den : ℝ) := by
    unfold WheelCert.rhoQ; dsimp [den]; push_cast; ring
  have hqLo : (qLo : ℝ) ≤ (s0 : ℝ) * (WheelCert.rhoQ sp.q / (d : ℝ)) := by
    rw [hq_eq, le_div_iff₀ hden_pos]; exact_mod_cast Nat.div_mul_le_self (s0 * 110592) den
  have hqHi : (s0 : ℝ) * (WheelCert.rhoQ sp.q / (d : ℝ)) ≤ (qHi : ℝ) := by
    rw [hq_eq, div_le_iff₀ hden_pos]
    have h1 : s0 * 110592 ≤ ((s0 * 110592 + den - 1) / den) * den := by
      have hlt := Nat.lt_mul_div_succ (s0 * 110592 + den - 1) hden_posN
      have h2 : den * ((s0 * 110592 + den - 1) / den + 1) = ((s0 * 110592 + den - 1) / den) * den + den := by ring
      omega
    exact_mod_cast h1
  have hdenB_posN : 0 < 676039 * rhoDenN sp.q := Nat.mul_pos (by decide) (rhoDenN_pos hq_pos)
  have hdenB_pos : (0 : ℝ) < ((676039 * rhoDenN sp.q : ℕ) : ℝ) := by exact_mod_cast hdenB_posN
  have hrB_eq : (s0 : ℝ) * (LDEN : ℝ) * WheelCert.rhoQ sp.q * (BCUT : ℝ) =
      ((s0 * LDEN * 110592 * BCUT : ℕ) : ℝ) / ((676039 * rhoDenN sp.q : ℕ) : ℝ) := by
    unfold WheelCert.rhoQ; push_cast; ring
  have hrBLo : (rBLo : ℝ) ≤ (s0 : ℝ) * (LDEN : ℝ) * WheelCert.rhoQ sp.q * (BCUT : ℝ) := by
    rw [hrB_eq, le_div_iff₀ hdenB_pos]; exact_mod_cast Nat.div_mul_le_self _ _
  have hrBHi : (s0 : ℝ) * (LDEN : ℝ) * WheelCert.rhoQ sp.q * (BCUT : ℝ) ≤ (rBHi : ℝ) := by
    rw [hrB_eq, div_le_iff₀ hdenB_pos]
    have hlt := Nat.lt_mul_div_succ (s0 * LDEN * 110592 * BCUT) hdenB_posN
    have hle : ((s0 * LDEN * 110592 * BCUT : ℕ) : ℝ) ≤
        ((676039 * rhoDenN sp.q : ℕ) : ℝ) * ((rBLo : ℝ) + 1) := by exact_mod_cast hlt.le
    have hrB_cast : (rBHi : ℝ) = (rBLo : ℝ) + 1 := by dsimp [rBHi]; push_cast; ring
    rw [hrB_cast]; linarith only [hle]
  have hlogB := logB_bounds
  have hfLo : (fLo : ℝ) ≤ (s0 : ℝ) * (fB : ℝ) * ((LDEN : ℝ) * Real.log (d : ℝ) + (LDEN : ℝ) * Real.log (BCUT : ℝ)) := by
    have hfc : (fLo : ℝ) = (s0 : ℝ) * (fB : ℝ) * ((lLo : ℝ) + (logBLo : ℝ)) := by dsimp [fLo]; push_cast; ring
    rw [hfc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hlogd.1, hlogB.1]) (mul_nonneg hs0_nn (Nat.cast_nonneg _))
  have hfHi : (s0 : ℝ) * (fB : ℝ) * ((LDEN : ℝ) * Real.log (d : ℝ) + (LDEN : ℝ) * Real.log (BCUT : ℝ)) ≤ (fHi : ℝ) := by
    have hfc : (fHi : ℝ) = (s0 : ℝ) * (fB : ℝ) * ((lHi : ℝ) + (logBHi : ℝ)) := by dsimp [fHi]; push_cast; ring
    rw [hfc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hlogd.2, hlogB.2]) (mul_nonneg hs0_nn (Nat.cast_nonneg _))
  have hlogx_ge1 : 1 ≤ Real.log (x : ℝ) := by
    have hx4 : (4 : ℝ) ≤ (x : ℝ) := by
      have hBY4 : 4 ≤ x / d := by unfold BCUT at hBY; omega
      have h4 : 4 ≤ d * (x / d) := hBY4.trans (Nat.le_mul_of_pos_left _ hd1)
      exact_mod_cast h4.trans hdY_le
    have h4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have h1 := Real.log_le_log (Real.exp_pos 1) (h4.trans hx4)
    rwa [Real.log_exp] at h1
  have hxL_nn : 0 ≤ (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) :=
    mul_nonneg hx_pos.le (mul_nonneg hLD_pos.le (by linarith only [hlogx_ge1]))
  have hlogdB_le_x : Real.log (d : ℝ) + Real.log (BCUT : ℝ) ≤ Real.log (x : ℝ) := by
    rw [← hlogdB]
    have hBpos : 0 < BCUT := by unfold BCUT; omega
    exact Real.log_le_log (by exact_mod_cast Nat.mul_pos hd1 hBpos)
      (by exact_mod_cast (Nat.mul_le_mul_left d hBY.le).trans hdY_le)
  have herr_arg_nn : 0 ≤ 2 * ((LDEN : ℝ) * Real.log (x : ℝ)) - (LDEN : ℝ) * Real.log (d : ℝ) - (LDEN : ℝ) * Real.log (BCUT : ℝ) := by
    have : 0 ≤ Real.log (x : ℝ) := by linarith only [hlogx_ge1]
    nlinarith only [hlogdB_le_x, this, hLD_pos]
  have herr_arg_le : 2 * ((LDEN : ℝ) * Real.log (x : ℝ)) - (LDEN : ℝ) * Real.log (d : ℝ) - (LDEN : ℝ) * Real.log (BCUT : ℝ) ≤
      2 * ((LDEN : ℝ) * Real.log (x : ℝ)) - ((lLo + logBLo : ℕ) : ℝ) := by
    have hlc : ((lLo + logBLo : ℕ) : ℝ) = (lLo : ℝ) + (logBLo : ℝ) := by push_cast; ring
    rw [hlc]; linarith only [hlogd.1, hlogB.1]
  have hep := epHi_ge hsv
  have hep_nn : 0 ≤ (s0 : ℝ) * ((sp.eNum : ℝ) / 10 + WheelCert.rhoQ sp.q) :=
    mul_nonneg hs0_nn (add_nonneg hE_nn hρ_nn)
  have herr_tot : (s0 : ℝ) * ((sp.eNum : ℝ) / 10 + WheelCert.rhoQ sp.q) *
      (2 * ((LDEN : ℝ) * Real.log (x : ℝ)) - (LDEN : ℝ) * Real.log (d : ℝ) - (LDEN : ℝ) * Real.log (BCUT : ℝ)) ≤
      (epHi sp : ℝ) * (2 * ((LDEN : ℝ) * Real.log (x : ℝ)) - ((lLo + logBLo : ℕ) : ℝ)) :=
    mul_le_mul hep herr_arg_le herr_arg_nn (hep_nn.trans hep)
  have hq_lo_mul := mul_le_mul_of_nonneg_right hqLo hxL_nn
  have hq_hi_mul := mul_le_mul_of_nonneg_right hqHi hxL_nn
  have ha1_eq : (qLo : ℝ) * (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) =
      (qLo : ℝ) * ((x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1))) := by ring
  have ha2_eq : (qHi : ℝ) * (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) =
      (qHi : ℝ) * ((x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1))) := by ring
  constructor
  · rw [ha1_eq]
    exact (sub_le_sub (sub_le_sub (add_le_add hq_lo_mul hrBLo) hfHi) herr_tot).trans hcomb_lo
  · rw [ha2_eq]
    exact hcomb_hi.trans (add_le_add (sub_le_sub (add_le_add hq_hi_mul hrBHi) hfLo) herr_tot)


theorem long_step_pos {aPL aPH aNL aNH bPL bPH bNL bNH nD sLL qLo qHi rBLo rBHi fLo fHi xL ep lx lB sPrev sTerm : ℝ}
    (hp1 : (aPL - aNH) * xL + bPL - bNH - ep * (2 * nD * lx - sLL) ≤ sPrev)
    (hp2 : sPrev ≤ (aPH - aNL) * xL + bPH - bNL + ep * (2 * nD * lx - sLL))
    (ht1 : qLo * xL + rBLo - fHi - ep * (2 * lx - lB) ≤ sTerm)
    (ht2 : sTerm ≤ qHi * xL + rBHi - fLo + ep * (2 * lx - lB)) :
    (aPL + qLo - aNH) * xL + (bPL + rBLo) - (bNH + fHi) - ep * (2 * (nD + 1) * lx - (sLL + lB)) ≤ sPrev + sTerm ∧
    sPrev + sTerm ≤ (aPH + qHi - aNL) * xL + (bPH + rBHi) - (bNL + fLo) + ep * (2 * (nD + 1) * lx - (sLL + lB)) := by
  constructor
  · have h : (aPL + qLo - aNH) * xL + (bPL + rBLo) - (bNH + fHi) - ep * (2 * (nD + 1) * lx - (sLL + lB)) =
        ((aPL - aNH) * xL + bPL - bNH - ep * (2 * nD * lx - sLL)) + (qLo * xL + rBLo - fHi - ep * (2 * lx - lB)) := by ring
    linarith only [h, hp1, ht1]
  · have h : (aPH + qHi - aNL) * xL + (bPH + rBHi) - (bNL + fLo) + ep * (2 * (nD + 1) * lx - (sLL + lB)) =
        ((aPH - aNL) * xL + bPH - bNL + ep * (2 * nD * lx - sLL)) + (qHi * xL + rBHi - fLo + ep * (2 * lx - lB)) := by ring
    linarith only [h, hp2, ht2]


theorem long_step_neg {aPL aPH aNL aNH bPL bPH bNL bNH nD sLL qLo qHi rBLo rBHi fLo fHi xL ep lx lB sPrev sTerm : ℝ}
    (hp1 : (aPL - aNH) * xL + bPL - bNH - ep * (2 * nD * lx - sLL) ≤ sPrev)
    (hp2 : sPrev ≤ (aPH - aNL) * xL + bPH - bNL + ep * (2 * nD * lx - sLL))
    (ht1 : qLo * xL + rBLo - fHi - ep * (2 * lx - lB) ≤ sTerm)
    (ht2 : sTerm ≤ qHi * xL + rBHi - fLo + ep * (2 * lx - lB)) :
    (aPL - (aNH + qHi)) * xL + (bPL + fLo) - (bNH + rBHi) - ep * (2 * (nD + 1) * lx - (sLL + lB)) ≤ sPrev + -sTerm ∧
    sPrev + -sTerm ≤ (aPH - (aNL + qLo)) * xL + (bPH + fHi) - (bNL + rBLo) + ep * (2 * (nD + 1) * lx - (sLL + lB)) := by
  constructor
  · have h : (aPL - (aNH + qHi)) * xL + (bPL + fLo) - (bNH + rBHi) - ep * (2 * (nD + 1) * lx - (sLL + lB)) =
        ((aPL - aNH) * xL + bPL - bNH - ep * (2 * nD * lx - sLL)) - (qHi * xL + rBHi - fLo + ep * (2 * lx - lB)) := by ring
    linarith only [h, hp1, ht2]
  · have h : (aPH - (aNL + qLo)) * xL + (bPH + fHi) - (bNL + rBLo) + ep * (2 * (nD + 1) * lx - (sLL + lB)) =
        ((aPH - aNL) * xL + bPH - bNL + ep * (2 * nD * lx - sLL)) - (qLo * xL + rBLo - fHi - ep * (2 * lx - lB)) := by ring
    linarith only [h, hp2, ht1]


noncomputable def JumpTableValid (sp : ModSpec) (c : ℕ) : List (ℕ × LongEntry) → Prop
  | [] => False
  | [(d, ent)] => ∀ D, d ≤ D → D ≤ DMAX → LongEntryValid sp c D ent
  | (d, ent) :: (d2, ent2) :: rest =>
    (∀ D, d ≤ D → D < d2 → LongEntryValid sp c D ent) ∧ JumpTableValid sp c ((d2, ent2) :: rest)


theorem buildLongTable_sound {sp : ModSpec} (hsv : SpecValid sp)
    (hwheel : WheelCert.ErrorBound W9 sp.q (WheelCert.rhoQ sp.q) ((sp.eNum : ℝ) / 10))
    {logDs : List (ℕ × ℤ × ℕ × ℕ)} {h1Totals : List ℕ} {c : ℕ} {tab : List (ℕ × LongEntry)}
    (hc : c < sp.phi) (hlogD : buildLogD = some logDs)
    (h1len : h1Totals.length = sp.phi)
    (h1get : ∀ c' (hc' : c' < sp.phi), h1Totals[c']'(h1len ▸ hc') = wheelCountQ W9 sp.q (elemIdx sp c') BCUT)
    (hrun : buildLongTable sp logDs h1Totals c = some tab) :
    ∃ e0 rest, tab = (1, e0) :: rest ∧ JumpTableValid sp c tab := by
  obtain ⟨hlog_ok, hlog_map⟩ := buildLogD_sound hlogD
  let SPart (x dMax : ℕ) : ℝ :=
    ∑ d ∈ Icc 1 dMax,
      if d.Coprime W9 then
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          ∑ m ∈ (Ioc BCUT (x / d)).filter (fun m => m.Coprime W9 ∧ (d * m) % sp.q = (elemIdx sp c) % sp.q),
            Real.log ((d * m : ℕ) : ℝ)
      else 0
  let AccOk (dMax aPL aPH aNL aNH bPL bPH bNL bNH nD sLL : ℕ) : Prop :=
    ∀ x, BCUT + 1 ≤ x → x ≤ XMAX → dMax ≤ x / (BCUT + 1) →
      ((aPL : ℝ) - (aNH : ℝ)) * (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) + (bPL : ℝ) - (bNH : ℝ) -
        (epHi sp : ℝ) * (2 * (nD : ℝ) * ((LDEN : ℝ) * Real.log (x : ℝ)) - (sLL : ℝ))
        ≤ (S0_0 : ℝ) * (LDEN : ℝ) * SPart x dMax ∧
      (S0_0 : ℝ) * (LDEN : ℝ) * SPart x dMax ≤
        ((aPH : ℝ) - (aNL : ℝ)) * (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) + (bPH : ℝ) - (bNL : ℝ) +
        (epHi sp : ℝ) * (2 * (nD : ℝ) * ((LDEN : ℝ) * Real.log (x : ℝ)) - (sLL : ℝ))
  have hSPart_gap : ∀ x d0 d1, d0 ≤ d1 → d1 ≤ DMAX → (∀ d, d0 < d → d ≤ d1 → muW9 d = 0) →
      SPart x d1 = SPart x d0 := by
    intro x d0 d1 hle hd1 hzero
    dsimp only [SPart]
    symm; apply Finset.sum_subset (Finset.Icc_subset_Icc_right hle)
    intro d hd hnot
    simp only [mem_Icc] at hd hnot
    have hgt : d0 < d := by omega
    have hmz := hzero d hgt hd.2
    rw [muW9_eq hd.1 (hd.2.trans hd1)] at hmz
    split_ifs with hcop
    · rw [if_pos hcop] at hmz
      rw [hmz]; simp
    · rfl
  have hSPart_succ : ∀ x d, 1 ≤ d → SPart x d = SPart x (d - 1) +
      if d.Coprime W9 then
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          ∑ m ∈ (Ioc BCUT (x / d)).filter (fun m => m.Coprime W9 ∧ (d * m) % sp.q = (elemIdx sp c) % sp.q),
            Real.log ((d * m : ℕ) : ℝ)
      else 0 := by
    intro x d hd1
    dsimp only [SPart]
    have hI : Icc 1 d = insert d (Icc 1 (d - 1)) := by ext k; simp only [mem_Icc, mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp only [mem_Icc]; omega), add_comm]
  have hent_of_acc : ∀ {dMax dCap aPL aPH aNL aNH bPL bPH bNL bNH nD sLL},
      dMax ≤ dCap → dCap ≤ DMAX → (∀ d, dMax < d → d ≤ dCap → muW9 d = 0) →
      aNH ≤ aPL → aPH - aNL < 2 ^ 45 → bPH < 2 ^ 115 → bNH < 2 ^ 115 →
      AccOk dMax aPL aPH aNL aNH bPL bPH bNL bNH nD sLL →
      LongEntryValid sp c dCap ⟨aPL - aNH, aPH - aNL, bPL, bPH, bNL, bNH, nD, sLL⟩ := by
    intro dMax dCap aPL aPH aNL aNH bPL bPH bNL bNH nD sLL hle hDM hzero hsub ha45 hb1 hb2 hacc
    refine ⟨ha45, hb1, hb2, fun x hx1 hxM hxD => ?_⟩
    have hS : (∑ n ∈ residueRange x sp.q (elemIdx sp c), F260.D (rough W9 μ * largeFactors (rough W9 ζ) BCUT) n) =
        SPart x dMax := by
      rw [longSum_eq_sum_d, hxD]
      exact hSPart_gap x dMax dCap hle hDM hzero
    have h := hacc x hx1 hxM (hxD ▸ hle)
    have h1 : ((aPL - aNH : ℕ) : ℝ) = (aPL : ℝ) - (aNH : ℝ) := Nat.cast_sub hsub
    have h2 : (aPH : ℝ) - (aNL : ℝ) ≤ ((aPH - aNL : ℕ) : ℝ) := by
      by_cases hnl : aNL ≤ aPH
      · rw [Nat.cast_sub hnl]
      · have h0 : aPH - aNL = 0 := by omega
        rw [h0, Nat.cast_zero]
        have hlt : (aPH : ℝ) < (aNL : ℝ) := by exact_mod_cast (by omega : aPH < aNL)
        linarith only [hlt]
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by unfold BCUT at hx1; omega : 0 < x)
    have hlogx_ge1 : 1 ≤ Real.log (x : ℝ) := by
      have hx4 : (4 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by unfold BCUT at hx1; omega : 4 ≤ x)
      have h4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      have hl := Real.log_le_log (Real.exp_pos 1) (h4.trans hx4); rwa [Real.log_exp] at hl
    have hxL_nn : 0 ≤ (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) :=
      mul_nonneg hx_pos.le (mul_nonneg (by positivity) (by linarith only [hlogx_ge1]))
    have h2m := mul_le_mul_of_nonneg_right h2 hxL_nn
    have hre1 : ((aPH : ℝ) - (aNL : ℝ)) * (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) =
        ((aPH : ℝ) - (aNL : ℝ)) * ((x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1))) := by ring
    have hre2 : ((aPH - aNL : ℕ) : ℝ) * (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) =
        ((aPH - aNL : ℕ) : ℝ) * ((x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1))) := by ring
    dsimp only; rw [hS, h1]
    exact ⟨h.1, h.2.trans (by linarith only [h2m, hre1, hre2])⟩
  have haux : ∀ (rem : List (ℕ × ℤ × ℕ × ℕ)) (dPrev aPL aPH aNL aNH bPL bPH bNL bNH nD sLL : ℕ)
      (acc out : List (ℕ × LongEntry)),
      (∀ e ∈ rem, LogDEntryOk e) →
      rem.map Prod.fst = ((List.range (DMAX - dPrev)).map (fun k => dPrev + 1 + k)).filter (fun d => muW9 d != 0) →
      dPrev ≤ DMAX →
      AccOk dPrev aPL aPH aNL aNH bPL bPH bNL bNH nD sLL →
      (match acc with
       | [] => True
       | (d0, e0) :: _ => d0 = dPrev ∧ aNH ≤ aPL ∧ aPH - aNL < 2 ^ 45 ∧ bPH < 2 ^ 115 ∧ bNH < 2 ^ 115 ∧
           e0 = ⟨aPL - aNH, aPH - aNL, bPL, bPH, bNL, bNH, nD, sLL⟩) →
      (∀ k (hk : k + 1 < acc.length),
        let (dHi, _) := acc[k]'(by omega)
        let (dLo, eLo) := acc[k + 1]'(by omega)
        ∀ dCap, dLo ≤ dCap → dCap < dHi → LongEntryValid sp c dCap eLo) →
      buildLongTableAux sp h1Totals (elemIdx sp c) rem aPL aPH aNL aNH bPL bPH bNL bNH nD sLL acc = some out →
      (∀ k (hk : k + 1 < out.length),
        let (dLo, eLo) := out[k]'(by omega)
        let (dHi, _) := out[k + 1]'(by omega)
        ∀ dCap, dLo ≤ dCap → dCap < dHi → LongEntryValid sp c dCap eLo) ∧
      (∀ (hne : out ≠ []),
        let last := out.getLast hne
        ∀ dCap, last.1 ≤ dCap → dCap ≤ DMAX → LongEntryValid sp c dCap last.2) ∧
      out.map Prod.fst = acc.reverse.map Prod.fst ++ rem.map Prod.fst := by
    intro rem
    induction rem with
    | nil =>
      intro dPrev aPL aPH aNL aNH bPL bPH bNL bNH nD sLL acc out _ hmap hdM hacc htop hchain hrun
      simp only [buildLongTableAux, Option.some.injEq] at hrun; subst hrun
      have hzero_tail : ∀ d, dPrev < d → d ≤ DMAX → muW9 d = 0 := by
        intro d hd1 hd2
        by_contra hne
        have hmem : d ∈ ((List.range (DMAX - dPrev)).map (fun k => dPrev + 1 + k)).filter (fun x => muW9 x != 0) := by
          rw [List.mem_filter]
          refine ⟨List.mem_map.mpr ⟨d - dPrev - 1, List.mem_range.mpr (by omega), by omega⟩, by simp [bne_iff_ne, hne]⟩
        rw [← hmap] at hmem; simp at hmem
      refine ⟨?_, ?_, by simp⟩
      · intro k hk
        have hk' : k + 1 < acc.length := by simpa using hk
        have h1 := hchain (acc.length - 2 - k) (by omega)
        dsimp only at h1 ⊢
        simp only [List.getElem_reverse]
        have heq1 : acc[acc.length - 1 - k]'(by omega) = acc[acc.length - 2 - k + 1]'(by omega) :=
          list_get_eq acc (by omega) (by omega) (by omega)
        have heq2 : acc[acc.length - 1 - (k + 1)]'(by omega) = acc[acc.length - 2 - k]'(by omega) :=
          list_get_eq acc (by omega) (by omega) (by omega)
        rw [heq1, heq2]; exact h1
      · intro hne
        cases acc with
        | nil => simp at hne
        | cons hd tl =>
          rcases hd with ⟨d0, e0⟩
          have hlast : ((d0, e0) :: tl).reverse.getLast hne = (d0, e0) := by simp
          rw [hlast]
          obtain ⟨rfl, hsub, ha45, hb1, hb2, rfl⟩ := htop
          exact fun dCap hD1 hD2 => hent_of_acc hD1 hD2 (fun d h1 h2 => hzero_tail d h1 (h2.trans hD2))
            hsub ha45 hb1 hb2 hacc
    | cons entry rest ih =>
      rcases entry with ⟨d, mu, lLo, lHi⟩
      intro dPrev aPL aPH aNL aNH bPL bPH bNL bNH nD sLL acc out hok hmap hdM hacc htop hchain hrun
      have hok0 := hok (d, mu, lLo, lHi) (by simp)
      obtain ⟨hd1, hdM', hmu_eq, hmu_pm, hlog_lo, hlog_hi⟩ := hok0
      have hd_gt : dPrev < d := by
        have hmem : d ∈ ((List.range (DMAX - dPrev)).map (fun k => dPrev + 1 + k)).filter (fun x => muW9 x != 0) := by
          rw [← hmap]; simp
        rw [List.mem_filter, List.mem_map] at hmem
        obtain ⟨⟨k, _, hk⟩, _⟩ := hmem; omega
      have hzero_mid : ∀ t, dPrev < t → t < d → muW9 t = 0 := by
        intro t ht1 ht2
        by_contra hne
        have hfilt_head : ∀ L : List ℕ, ∀ p : ℕ → Bool, ∀ x y tl, L.filter p = x :: tl →
            L.Pairwise (· < ·) → y ∈ L → p y = true → x ≤ y := by
          intro L p x y tl hfp hpw hy hpy
          have hpw' : (L.filter p).Pairwise (· < ·) := hpw.filter p
          have hyf : y ∈ L.filter p := List.mem_filter.mpr ⟨hy, hpy⟩
          rw [hfp] at hpw' hyf
          rcases List.mem_cons.mp hyf with rfl | htl
          · exact le_rfl
          · exact ((List.pairwise_cons.mp hpw').1 y htl).le
        have hpw : ((List.range (DMAX - dPrev)).map (fun k => dPrev + 1 + k)).Pairwise (· < ·) := by
          rw [List.pairwise_map]
          exact (List.pairwise_lt_range).imp fun {a b} hab => by omega
        have ht_mem : t ∈ (List.range (DMAX - dPrev)).map (fun k => dPrev + 1 + k) :=
          List.mem_map.mpr ⟨t - dPrev - 1, List.mem_range.mpr (by omega), by omega⟩
        have hle := hfilt_head _ _ d t _ hmap.symm hpw ht_mem (by simp [bne_iff_ne, hne])
        omega
      have hrest_map : rest.map Prod.fst = ((List.range (DMAX - d)).map (fun k => d + 1 + k)).filter (fun x => muW9 x != 0) := by
        have hsplit_gen : ∀ M, dPrev < d → d ≤ M →
            (List.range (M - dPrev)).map (fun k => dPrev + 1 + k) =
            (List.range (d - dPrev - 1)).map (fun k => dPrev + 1 + k) ++ [d] ++
            (List.range (M - d)).map (fun k => d + 1 + k) := by
          intro M h1M h2M
          have h1 : M - dPrev = (d - dPrev - 1) + 1 + (M - d) := by omega
          rw [h1, List.range_add, List.range_add, List.map_append, List.map_append, List.map_map, List.map_map]
          refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl ?_) ?_
          · simp only [List.range_one, List.map_cons, List.map_nil, Function.comp_apply]
            exact congrArg (· :: []) (by omega)
          · refine List.map_congr_left fun k _ => by dsimp only [Function.comp_apply]; omega
        have hsplit := hsplit_gen DMAX hd_gt hdM'
        rw [hsplit, List.filter_append, List.filter_append] at hmap
        have hmid0 : ((List.range (d - dPrev - 1)).map (fun k => dPrev + 1 + k)).filter (fun x => muW9 x != 0) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx; rw [List.mem_map] at hx; obtain ⟨k, hk, rfl⟩ := hx
          rw [List.mem_range] at hk; simp [hzero_mid (dPrev + 1 + k) (by omega) (by omega)]
        have hmu_ne : muW9 d ≠ 0 := by rw [← hmu_eq]; rcases hmu_pm with h | h <;> simp [h]
        have hd_filt : [d].filter (fun x => muW9 x != 0) = [d] := by simp [bne_iff_ne, hmu_ne]
        rw [hmid0, hd_filt, List.nil_append, List.singleton_append] at hmap
        exact List.cons.inj hmap |>.2
      unfold buildLongTableAux at hrun
      cases hinv : findFirst sp.q (fun r => (d * r) % sp.q == 1) with
      | none =>
        simp only [hinv] at hrun
        obtain ⟨hchk, hrun⟩ := ite_some_eq hrun
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        obtain ⟨⟨⟨⟨hgcd, hsub'⟩, ha45'⟩, hb1'⟩, hb2'⟩ := hchk
        rw [Nat.one_shiftLeft] at ha45' hb1' hb2'
        let ent : LongEntry := ⟨aPL - aNH, aPH - aNL, bPL, bPH, bNL, bNH, nD, sLL⟩
        have hacc' : AccOk d aPL aPH aNL aNH bPL bPH bNL bNH nD sLL := by
          intro x hx1 hxM hdx
          have hprev := hacc x hx1 hxM (le_trans (by omega : dPrev ≤ d) hdx)
          have hzero_term : ∑ m ∈ (Ioc BCUT (x / d)).filter (fun m => m.Coprime W9 ∧ (d * m) % sp.q = (elemIdx sp c) % sp.q),
              Real.log ((d * m : ℕ) : ℝ) = 0 := by
            refine Finset.sum_eq_zero fun m hm => ?_
            simp only [Finset.mem_filter] at hm
            have hmod := hm.2.2
            have hg_d : Nat.gcd d sp.q ∣ d := Nat.gcd_dvd_left d sp.q
            have hg_q : Nat.gcd d sp.q ∣ sp.q := Nat.gcd_dvd_right d sp.q
            have hg_dm : Nat.gcd d sp.q ∣ d * m := dvd_mul_of_dvd_left hg_d m
            have hg_mod : Nat.gcd d sp.q ∣ (d * m) % sp.q := (Nat.dvd_mod_iff hg_q).mpr hg_dm
            rw [hmod] at hg_mod
            have hg_a : Nat.gcd d sp.q ∣ elemIdx sp c := (Nat.dvd_mod_iff hg_q).mp hg_mod
            have hg_1 : Nat.gcd d sp.q ∣ 1 := by
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hel, _⟩ := hsv
              have hcop := (hel c hc).2.2
              rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hg_a hg_q
            have := Nat.le_of_dvd (by decide) hg_1
            omega
          have hsp_eq : SPart x d = SPart x dPrev := by
            rw [hSPart_succ x d hd1, hSPart_gap x dPrev (d - 1) (by omega) (by omega) (fun t h1 h2 => hzero_mid t h1 (by omega))]
            by_cases hdc : d.Coprime W9
            · rw [ite_eq_left hdc, hzero_term, mul_zero, add_zero]
            · rw [ite_eq_right hdc, add_zero]
          rw [hsp_eq]; exact hprev
        have hchain' : ∀ k (hk : k + 1 < ((d, ent) :: acc).length),
            let (dHi, _) := ((d, ent) :: acc)[k]'(by omega)
            let (dLo, eLo) := ((d, ent) :: acc)[k + 1]'(by omega)
            ∀ dCap, dLo ≤ dCap → dCap < dHi → LongEntryValid sp c dCap eLo := by
          intro k hk
          cases k with
          | zero =>
            cases acc with
            | nil => simp at hk
            | cons hd tl =>
              rcases hd with ⟨d0, e0⟩
              obtain ⟨rfl, hsub, ha45, hb1, hb2, rfl⟩ := htop
              dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
              intro dCap hD1 hD2
              exact hent_of_acc hD1 (by omega) (fun t h1 h2 => hzero_mid t h1 (by omega))
                hsub ha45 hb1 hb2 hacc
          | succ k' => exact hchain k' (by simpa using hk)
        obtain ⟨h1, h2, h3⟩ := ih d aPL aPH aNL aNH bPL bPH bNL bNH nD sLL ((d, ent) :: acc) out
          (fun e he => hok e (by simp [he])) hrest_map hdM' hacc'
          ⟨rfl, hsub', ha45', hb1', hb2', rfl⟩ hchain' hrun
        refine ⟨h1, h2, ?_⟩
        rw [h3]; simp
      | some dInv =>
        simp only [hinv] at hrun
        cases hc' : findFirst sp.phi (fun cc => elemIdx sp cc == (elemIdx sp c * dInv) % sp.q) with
        | none => simp [hc'] at hrun
        | some c' =>
          simp only [hc'] at hrun
          obtain ⟨hdInv_lt, hdInv_eq⟩ := findFirst_some hinv
          obtain ⟨hc'_lt, hc'_eq⟩ := findFirst_some hc'
          rw [beq_iff_eq] at hdInv_eq hc'_eq
          have hfB_eq : h1Totals.getD c' 0 = wheelCountQ W9 sp.q (elemIdx sp c') BCUT := by
            rw [List.getD_eq_getElem _ _ (h1len ▸ hc'_lt)]
            exact h1get c' hc'_lt
          obtain ⟨hchk, hrun⟩ := ite_some_eq hrun
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
          obtain ⟨⟨⟨hsub', ha45'⟩, hb1'⟩, hb2'⟩ := hchk
          rw [Nat.one_shiftLeft] at ha45' hb1' hb2'
          have hd_cop : d.Coprime W9 := by
            by_contra hnc
            have : muW9 d = 0 := by rw [muW9_eq hd1 hdM']; simp [hnc]
            rw [← hmu_eq] at this; rcases hmu_pm with h | h <;> simp [h] at this
          have hmu_moeb : ((ArithmeticFunction.moebius d : ℤ) : ℝ) = (mu : ℝ) := by
            have h := muW9_eq hd1 hdM'
            rw [ite_eq_left hd_cop] at h
            exact_mod_cast (h.symm.trans hmu_eq.symm)
          let qLo := S0_0 * 110592 / (676039 * rhoDenN sp.q * d)
          let qHi := (S0_0 * 110592 + 676039 * rhoDenN sp.q * d - 1) / (676039 * rhoDenN sp.q * d)
          let rBLo := S0_0 * LDEN * 110592 * BCUT / (676039 * rhoDenN sp.q)
          let rBHi := rBLo + 1
          let fLo := S0_0 * h1Totals.getD c' 0 * (lLo + logBLo)
          let fHi := S0_0 * h1Totals.getD c' 0 * (lHi + logBHi)
          let aPL' := if mu == 1 then aPL + qLo else aPL
          let aPH' := if mu == 1 then aPH + qHi else aPH
          let aNL' := if mu == 1 then aNL else aNL + qLo
          let aNH' := if mu == 1 then aNH else aNH + qHi
          let bPL' := if mu == 1 then bPL + rBLo else bPL + fLo
          let bPH' := if mu == 1 then bPH + rBHi else bPH + fHi
          let bNL' := if mu == 1 then bNL + fLo else bNL + rBLo
          let bNH' := if mu == 1 then bNH + fHi else bNH + rBHi
          let ent : LongEntry := ⟨aPL' - aNH', aPH' - aNL', bPL', bPH', bNL', bNH', nD + 1, sLL + lLo + logBLo⟩
          have hacc' : AccOk d aPL' aPH' aNL' aNH' bPL' bPH' bNL' bNH' (nD + 1) (sLL + lLo + logBLo) := by
            intro x hx1 hxM hdx
            have hBY : BCUT < x / d := by
              have h1 : d * (BCUT + 1) ≤ x := (Nat.le_div_iff_mul_le (by decide : 0 < BCUT + 1)).mp hdx
              have h2 : BCUT + 1 ≤ x / d := (Nat.le_div_iff_mul_le hd1).mpr (by rw [mul_comm]; exact h1)
              omega
            have hprev := hacc x hx1 hxM (le_trans (by omega : dPrev ≤ d) hdx)
            have hsp_eq : SPart x d = SPart x dPrev + (mu : ℝ) *
                ∑ m ∈ (Ioc BCUT (x / d)).filter (fun m => m.Coprime W9 ∧ (d * m) % sp.q = (elemIdx sp c) % sp.q),
                  Real.log ((d * m : ℕ) : ℝ) := by
              rw [hSPart_succ x d hd1, hSPart_gap x dPrev (d - 1) (by omega) (by omega) (fun t h1 h2 => hzero_mid t h1 (by omega))]
              rw [ite_eq_left hd_cop, hmu_moeb]
            have hterm := longTerm_bound hsv hwheel hc hd1 hdM' hd_cop hdInv_eq hc'_lt hc'_eq ⟨hlog_lo, hlog_hi⟩ hBY
            dsimp only at hterm
            rw [hsp_eq, mul_add]
            dsimp only [aPL', aPH', aNL', aNH', bPL', bPH', bNL', bNH', qLo, qHi, rBLo, rBHi, fLo, fHi]
            rw [hfB_eq]
            have hmul_assoc : ∀ A : ℝ, A * (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) =
                A * ((x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1))) := fun _ => by ring
            rw [hmul_assoc, hmul_assoc] at hprev
            rw [hmul_assoc, hmul_assoc] at hterm
            have hrBHi_cast : ((S0_0 * LDEN * 110592 * BCUT / (676039 * rhoDenN sp.q) + 1 : ℕ) : ℝ) =
                ((S0_0 * LDEN * 110592 * BCUT / (676039 * rhoDenN sp.q) : ℕ) : ℝ) + 1 := by
              rw [Nat.cast_add, Nat.cast_one]
            rw [hrBHi_cast] at hterm
            rcases hmu_pm with hmu1 | hmu1
            · rw [hmu1]
              simp only [beq_self_eq_true, ↓reduceIte, Int.cast_one, one_mul, Nat.cast_add, Nat.cast_one]
              rw [show (sLL : ℝ) + (lLo : ℝ) + (logBLo : ℝ) = (sLL : ℝ) + ((lLo + logBLo : ℕ) : ℝ) by rw [Nat.cast_add]; ring,
                hmul_assoc, hmul_assoc]
              exact long_step_pos hprev.1 hprev.2 hterm.1 hterm.2
            · rw [hmu1]
              simp only [show ((-1 : ℤ) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
                Int.cast_neg, Int.cast_one, neg_mul, one_mul, mul_neg, Nat.cast_add, Nat.cast_one]
              rw [show (sLL : ℝ) + (lLo : ℝ) + (logBLo : ℝ) = (sLL : ℝ) + ((lLo + logBLo : ℕ) : ℝ) by rw [Nat.cast_add]; ring,
                hmul_assoc, hmul_assoc]
              exact long_step_neg hprev.1 hprev.2 hterm.1 hterm.2
          have hchain' : ∀ k (hk : k + 1 < ((d, ent) :: acc).length),
              let (dHi, _) := ((d, ent) :: acc)[k]'(by omega)
              let (dLo, eLo) := ((d, ent) :: acc)[k + 1]'(by omega)
              ∀ dCap, dLo ≤ dCap → dCap < dHi → LongEntryValid sp c dCap eLo := by
            intro k hk
            cases k with
            | zero =>
              cases acc with
              | nil => simp at hk
              | cons hd tl =>
                rcases hd with ⟨d0, e0⟩
                obtain ⟨rfl, hsub, ha45, hb1, hb2, rfl⟩ := htop
                dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
                intro dCap hD1 hD2
                exact hent_of_acc hD1 (by omega) (fun t h1 h2 => hzero_mid t h1 (by omega))
                  hsub ha45 hb1 hb2 hacc
            | succ k' =>
              exact hchain k' (by simpa using hk)
          obtain ⟨h1, h2, h3⟩ := ih d aPL' aPH' aNL' aNH' bPL' bPH' bNL' bNH' (nD + 1) (sLL + lLo + logBLo) ((d, ent) :: acc) out
            (fun e he => hok e (by simp [he])) hrest_map hdM' hacc'
            ⟨rfl, hsub', ha45', hb1', hb2', rfl⟩ hchain' hrun
          refine ⟨h1, h2, ?_⟩
          rw [h3]; simp
  have hacc0 : AccOk 0 0 0 0 0 0 0 0 0 0 0 := fun x _ _ _ => by
    have h0 : SPart x 0 = 0 := by simp [SPart]
    rw [h0]; simp
  have hmap0 : logDs.map Prod.fst = ((List.range (DMAX - 0)).map (fun k => 0 + 1 + k)).filter (fun d => muW9 d != 0) := by
    rw [hlog_map, Nat.sub_zero]
    exact congrArg (List.filter _) (List.map_congr_left fun k _ => by omega)
  obtain ⟨hstep, hlast, hmap_out⟩ := haux logDs 0 0 0 0 0 0 0 0 0 0 0 [] tab hlog_ok hmap0 (Nat.zero_le _) hacc0 trivial
    (fun k hk => by simp at hk) hrun
  have hhead1 : ∃ e0 rest, tab = (1, e0) :: rest := by
    have hmu1 : (muW9 1 != 0) = true := by decide
    have hmap1 : tab.map Prod.fst = 1 :: ((List.range (DMAX - 1)).map (fun k => 2 + k)).filter (fun d => muW9 d != 0) := by
      rw [hmap_out, List.reverse_nil, List.map_nil, List.nil_append, hlog_map]
      have hr : List.range DMAX = 0 :: (List.range (DMAX - 1)).map Nat.succ := by
        conv_lhs => rw [show DMAX = (DMAX - 1) + 1 by decide]
        exact List.range_succ_eq_map
      rw [hr, List.map_cons, List.map_map, List.filter_cons, hmu1]
      simp only [↓reduceIte, Nat.zero_add]
      exact congrArg (1 :: ·) (congrArg (List.filter _) (List.map_congr_left fun k _ => by dsimp; omega))
    cases tab with
    | nil => simp at hmap1
    | cons hd tl =>
      rcases hd with ⟨d0, e0⟩
      have hd0 : d0 = 1 := (List.cons.inj hmap1).1
      exact ⟨e0, tl, by rw [hd0]⟩
  obtain ⟨e0, rest, htab_eq⟩ := hhead1
  refine ⟨e0, rest, htab_eq, ?_⟩
  have hto_jtv : ∀ L : List (ℕ × LongEntry), L ≠ [] →
      (∀ k (hk : k + 1 < L.length), let (dLo, eLo) := L[k]'(by omega); let (dHi, _) := L[k + 1]'(by omega);
        ∀ dCap, dLo ≤ dCap → dCap < dHi → LongEntryValid sp c dCap eLo) →
      (∀ (hne : L ≠ []), let last := L.getLast hne; ∀ dCap, last.1 ≤ dCap → dCap ≤ DMAX → LongEntryValid sp c dCap last.2) →
      JumpTableValid sp c L := by
    intro L
    induction L with
    | nil => intro h; exact (h rfl).elim
    | cons a tl ih =>
      cases tl with
      | nil =>
        intro _ _ hl; rcases a with ⟨d1, e1⟩
        exact hl (by simp)
      | cons b tl' =>
        intro _ hs hl; rcases a with ⟨d1, e1⟩; rcases b with ⟨d2, e2⟩
        refine ⟨hs 0 (by simp), ih (by simp) (fun k hk => hs (k + 1) (by simpa using hk)) (fun _ => ?_)⟩
        have hgl := hl (by simp)
        simpa [List.getLast_cons] using hgl
  exact hto_jtv tab (by rw [htab_eq]; simp) hstep hlast


theorem word_pad_zeros (b M M' : ℕ) (hMM : M ≤ M') (f : ℕ → ℕ) :
    word b M f = word b M' (fun t => if t < M then f t else 0) := by
  rw [word_split b M' M hMM]
  have hz : word b (M' - M) (fun j => if M + j < M then f (M + j) else 0) = 0 := by
    unfold word; apply Finset.sum_eq_zero; intro j _; simp
  rw [hz, mul_zero, add_zero]
  exact word_congr fun i hi => by simp [hi]

theorem word_group (w st M : ℕ) (a : ℕ → ℕ) :
    word (2 ^ w) (st * M) a =
      word (2 ^ (st * w)) M (fun u => ∑ v ∈ range st, a (st * u + v) * (2 ^ w) ^ v) := by
  induction M with
  | zero => simp [word]
  | succ m ih =>
    rw [show st * (m + 1) = st * m + st by ring]
    unfold word at ih ⊢
    rw [Finset.sum_range_add, Finset.sum_range_succ, ih]
    refine congrArg (_ + ·) ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pow_add, ← pow_mul, ← pow_mul, ← pow_mul]
    have hexp : w * (st * m) = st * w * m := by ring
    rw [hexp]; ring


theorem group_sum_lt {w st : ℕ} (g : ℕ → ℕ) (hg : ∀ v < st, g v < 2 ^ w) :
    (∑ v ∈ range st, g v * (2 ^ w) ^ v) < 2 ^ (st * w) := by
  have h := word_bound (2 ^ w) st g (Nat.two_pow_pos w) hg
  unfold word at h
  rwa [← pow_mul, mul_comm w st] at h


theorem word_extract_sublane {w st M v : ℕ} (hw : 0 < w) (hv : v < st) (a : ℕ → ℕ)
    (ha : ∀ t < st * M, a t < 2 ^ w) :
    (word (2 ^ w) (st * M) a >>> (v * w)) &&& repW (st * w) M (((1 : ℕ) <<< w) - 1) =
      word (2 ^ (st * w)) M (fun u => a (st * u + v)) := by
  have hst_pos : 0 < st := by omega
  have hsw_pos : 0 < st * w := Nat.mul_pos hst_pos hw
  have hpow_le : w + v * w ≤ st * w := by
    have : v + 1 ≤ st := hv
    have := Nat.mul_le_mul_right w this; nlinarith
  rw [word_group w st M a, repW_eq (st * w) M _ hsw_pos, Nat.one_shiftLeft]
  have hglt : ∀ u < M, (∑ r ∈ range st, a (st * u + r) * (2 ^ w) ^ r) < 2 ^ (st * w) := fun u hu =>
    group_sum_lt (fun r => a (st * u + r)) (fun r hr => ha _ (by
      have h1 : (u + 1) * st ≤ M * st := Nat.mul_le_mul_right st (by omega)
      nlinarith))
  rw [word_shift_mask (w := st * w) (k := w) (s := v * w) _ hglt hpow_le]
  refine word_congr fun u hu => ?_
  have hau : ∀ r < st, a (st * u + r) < 2 ^ w := fun r hr => ha _ (by
    have h1 : (u + 1) * st ≤ M * st := Nat.mul_le_mul_right st (by omega)
    nlinarith)
  rw [Nat.shiftRight_eq_div_pow]
  change word (2 ^ w) st (fun r => a (st * u + r)) / 2 ^ (v * w) % 2 ^ w = a (st * u + v)
  rw [show 2 ^ (v * w) = (2 ^ w) ^ v by rw [← pow_mul, mul_comm]]
  rw [word_split (2 ^ w) st v hv.le]
  have hlow := word_bound (2 ^ w) v (fun r => a (st * u + r)) (Nat.two_pow_pos w) (fun r hr => hau r (by omega))
  rw [Nat.add_mul_div_left _ _ (pow_pos (Nat.two_pow_pos w) v), Nat.div_eq_of_lt hlow, Nat.zero_add]
  rw [word_split (2 ^ w) (st - v) 1 (by omega)]
  simp only [word, range_one, sum_singleton, pow_zero, mul_one, add_zero, pow_one]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hau v hv)]


theorem pow_succ_mod_sq (d i : ℕ) : (1 + d) ^ i % (d * d) = (1 + i * d) % (d * d) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Nat.mul_mod, ih, ← Nat.mul_mod]
    have h : (1 + i * d) * (1 + d) = (1 + (i + 1) * d) + (d * d) * i := by ring
    rw [h, Nat.add_mul_mod_self_left]


theorem word_mod_d2 {w n : ℕ} (hw : 16 ≤ w) (hn : n ≤ 12250000) (h : ℕ → ℕ)
    (hh : ∀ k < n, h k < 2 ^ w) :
    let s := 4 * w
    let d := ((1 : ℕ) <<< s) - 1
    let q := word (2 ^ s) n h % (d * d)
    q % d = ∑ k ∈ range n, h k ∧ q / d = ∑ k ∈ range n, k * h k := by
  intro s d q
  have hd_eq : d = 2 ^ s - 1 := by dsimp [d]; rw [Nat.one_shiftLeft]
  have h2s_gt1 : 1 < 2 ^ s := by
    have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by dsimp [s]; omega)
    omega
  have hd_pos : 0 < d := by omega
  have h1d : 1 + d = 2 ^ s := by omega
  have hn2 : n * n < 2 ^ 48 := by
    calc n * n ≤ 12250000 * 12250000 := Nat.mul_le_mul hn hn
      _ < 2 ^ 48 := by decide
  have h3w : 2 ^ 48 ≤ 2 ^ (3 * w) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow_split : 2 ^ s = 2 ^ (3 * w) * 2 ^ w := by
    dsimp [s]; rw [← pow_add]; congr 1; omega
  have hnnw_lt : n * (n * 2 ^ w) < d := by
    have h1 : n * (n * 2 ^ w) = (n * n) * 2 ^ w := by ring
    have h2 : n * n + 1 ≤ 2 ^ 48 := hn2
    have h4 : 2 ^ 48 * 2 ^ w ≤ 2 ^ s := by rw [hpow_split]; exact Nat.mul_le_mul_right _ h3w
    have h5 : (n * n) * 2 ^ w + 2 ^ w ≤ 2 ^ 48 * 2 ^ w := by
      rw [show n * n * 2 ^ w + 2 ^ w = (n * n + 1) * 2 ^ w by ring]; exact Nat.mul_le_mul_right _ h2
    have h6 : 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ w)
    omega
  have htot_le : (∑ k ∈ range n, h k) ≤ n * 2 ^ w := by
    calc (∑ k ∈ range n, h k) ≤ ∑ _k ∈ range n, 2 ^ w := Finset.sum_le_sum fun k hk => (hh k (mem_range.mp hk)).le
      _ = n * 2 ^ w := by simp
  have hC_lt : (∑ k ∈ range n, h k) < d := by
    by_cases hn0 : n = 0
    · subst hn0; simp; exact hd_pos
    · exact lt_of_le_of_lt (htot_le.trans (Nat.le_mul_of_pos_left _ (by omega))) hnnw_lt
  have hS_lt : (∑ k ∈ range n, k * h k) < d := by
    have hle : (∑ k ∈ range n, k * h k) ≤ ∑ _k ∈ range n, n * 2 ^ w :=
      Finset.sum_le_sum fun k hk => Nat.mul_le_mul (mem_range.mp hk).le (hh k (mem_range.mp hk)).le
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
    exact lt_of_le_of_lt hle hnnw_lt
  have hcong : ∀ m, word (1 + d) m h % (d * d) =
      ((∑ k ∈ range m, h k) + d * (∑ k ∈ range m, k * h k)) % (d * d) := fun m => by
    induction m with
    | zero => simp [word]
    | succ m ih =>
      unfold word at ih ⊢
      rw [Finset.sum_range_succ, Nat.add_mod, ih]
      have hterm : (h m * (1 + d) ^ m) % (d * d) = (h m * (1 + m * d)) % (d * d) := by
        rw [Nat.mul_mod, pow_succ_mod_sq, ← Nat.mul_mod]
      rw [hterm, ← Nat.add_mod, Finset.sum_range_succ, Finset.sum_range_succ]
      congr 1; ring
  have hsum_lt : (∑ k ∈ range n, h k) + d * (∑ k ∈ range n, k * h k) < d * d := by
    have h1 : d * (∑ k ∈ range n, k * h k) + d ≤ d * d := by
      rw [show d * (∑ k ∈ range n, k * h k) + d = d * ((∑ k ∈ range n, k * h k) + 1) by ring]
      exact Nat.mul_le_mul_left d hS_lt
    omega
  have hq : q = (∑ k ∈ range n, h k) + d * (∑ k ∈ range n, k * h k) := by
    dsimp only [q]; rw [← h1d, hcong n, Nat.mod_eq_of_lt hsum_lt]
  rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hC_lt,
      Nat.add_mul_div_left _ _ hd_pos, Nat.div_eq_of_lt hC_lt, zero_add]
  exact ⟨rfl, rfl⟩


theorem sumAndWeighted4W_word {w L : ℕ} (hw : 16 ≤ w) (hL : L ≤ 49000000) (f : ℕ → ℕ)
    (hf : ∀ i < L, f i < 2 ^ w) :
    (sumAndWeighted4W w L (word (2 ^ w) L f)).1 = ∑ i ∈ range L, f i ∧
    (sumAndWeighted4W w L (word (2 ^ w) L f)).2 = ∑ i ∈ range L, i * f i := by
  set n4 := (L + 3) / 4
  have hn4 : n4 ≤ 12250000 := by dsimp [n4]; omega
  have h4n : L ≤ 4 * n4 := by dsimp [n4]; omega
  let g := fun i => if i < L then f i else 0
  have hg : ∀ i < 4 * n4, g i < 2 ^ w := fun i _ => by
    dsimp [g]; split_ifs with h; exact hf i h; exact Nat.two_pow_pos w
  have hwg : word (2 ^ w) L f = word (2 ^ w) (4 * n4) g := word_pad_zeros (2 ^ w) L (4 * n4) h4n f
  have hgrp : ∀ (F : ℕ → ℕ), (∀ i ≥ L, F i = 0) →
      (∑ k ∈ range n4, (F (4 * k) + F (4 * k + 1) + F (4 * k + 2) + F (4 * k + 3))) =
        ∑ i ∈ range L, F i := fun F hF0 => by
    have h4 : ∀ m, (∑ k ∈ range m, (F (4 * k) + F (4 * k + 1) + F (4 * k + 2) + F (4 * k + 3))) =
        ∑ i ∈ range (4 * m), F i := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, show 4 * (m + 1) = 4 * m + 4 by ring, Finset.sum_range_add]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
    rw [h4 n4, show 4 * n4 = L + (4 * n4 - L) by omega, Finset.sum_range_add]
    have hz : ∑ j ∈ range (4 * n4 - L), F (L + j) = 0 :=
      Finset.sum_eq_zero fun j _ => hF0 (L + j) (by omega)
    rw [hz, add_zero]
  have e0 := word_extract_sublane (w := w) (st := 4) (M := n4) (v := 0) (by omega) (by decide) g hg
  have e1 := word_extract_sublane (w := w) (st := 4) (M := n4) (v := 1) (by omega) (by decide) g hg
  have e2 := word_extract_sublane (w := w) (st := 4) (M := n4) (v := 2) (by omega) (by decide) g hg
  have e3 := word_extract_sublane (w := w) (st := 4) (M := n4) (v := 3) (by omega) (by decide) g hg
  simp only [zero_mul, Nat.shiftRight_zero, one_mul, add_zero] at e0 e1
  have h0 := word_mod_d2 hw hn4 (fun k => g (4 * k)) (fun k hk => hg _ (by omega))
  have h1 := word_mod_d2 hw hn4 (fun k => g (4 * k + 1)) (fun k hk => hg _ (by omega))
  have h2 := word_mod_d2 hw hn4 (fun k => g (4 * k + 2)) (fun k hk => hg _ (by omega))
  have h3 := word_mod_d2 hw hn4 (fun k => g (4 * k + 3)) (fun k hk => hg _ (by omega))
  unfold sumAndWeighted4W; dsimp only
  rw [hwg, e0, e1, e2, e3]
  dsimp only at h0 h1 h2 h3
  constructor
  · rw [h0.1, h1.1, h2.1, h3.1]
    simp only [← Finset.sum_add_distrib]
    exact (hgrp g (fun i hi => by dsimp [g]; simp [show ¬(i < L) by omega])).trans
      (Finset.sum_congr rfl fun i hi => by dsimp [g]; simp [mem_range.mp hi])
  · rw [h0.2, h1.2, h2.2, h3.2, h1.1, h2.1, h3.1]
    have hlhs : 4 * ((∑ k ∈ range n4, k * g (4 * k)) + (∑ k ∈ range n4, k * g (4 * k + 1)) +
        (∑ k ∈ range n4, k * g (4 * k + 2)) + (∑ k ∈ range n4, k * g (4 * k + 3))) +
        (∑ k ∈ range n4, g (4 * k + 1)) + 2 * (∑ k ∈ range n4, g (4 * k + 2)) +
        3 * (∑ k ∈ range n4, g (4 * k + 3)) =
        ∑ k ∈ range n4, ((4 * k) * g (4 * k) + (4 * k + 1) * g (4 * k + 1) +
          (4 * k + 2) * g (4 * k + 2) + (4 * k + 3) * g (4 * k + 3)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hlhs]
    exact (hgrp (fun i => i * g i) (fun i hi => by dsimp [g]; simp [show ¬(i < L) by omega])).trans
      (Finset.sum_congr rfl fun i hi => by dsimp [g]; simp [mem_range.mp hi])


theorem word_mod_lanes {w M k : ℕ} (hk : k ≤ M) (f : ℕ → ℕ) (hf : ∀ r < M, f r < 2 ^ w) :
    word (2 ^ w) M f &&& (((1 : ℕ) <<< (w * k)) - 1) = word (2 ^ w) k f := by
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, pow_mul, word_split (2 ^ w) M k hk f,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (word_bound (2 ^ w) k f (Nat.two_pow_pos w) (fun r hr => hf r (by omega)))]

theorem word_div_lanes {w M k : ℕ} (hk : k ≤ M) (f : ℕ → ℕ) (hf : ∀ r < M, f r < 2 ^ w) :
    word (2 ^ w) M f >>> (w * k) = word (2 ^ w) (M - k) (fun r => f (k + r)) := by
  rw [Nat.shiftRight_eq_div_pow, pow_mul, word_split (2 ^ w) M k hk f,
    Nat.add_mul_div_left _ _ (pow_pos (Nat.two_pow_pos w) k),
    Nat.div_eq_of_lt (word_bound (2 ^ w) k f (Nat.two_pow_pos w) (fun r hr => hf r (by omega))), Nat.zero_add]


theorem splitRaw_spec (w lc : ℕ) : ∀ (fuel n M : ℕ) (f : ℕ → ℕ),
    n ≤ 2 ^ fuel → lc * n ≤ M → (∀ r < M, f r < 2 ^ w) →
    ∃ (hlen : (splitRaw (w * lc) fuel n (word (2 ^ w) M f)).length = n),
      ∀ ch (hch : ch < n),
        (splitRaw (w * lc) fuel n (word (2 ^ w) M f))[ch]'(hlen.symm ▸ hch) =
          word (2 ^ w) lc (fun u => f (lc * ch + u)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n M f hn hM hf
    simp only [pow_zero] at hn
    by_cases h0 : n = 0
    · subst h0; exact ⟨by simp [splitRaw], fun ch hch => by omega⟩
    · have h1 : n = 1 := by omega
      subst h1
      refine ⟨by simp [splitRaw], fun ch hch => ?_⟩
      have hc0 : ch = 0 := by omega
      subst hc0
      simp only [splitRaw, OfNat.one_ne_ofNat, ↓reduceIte, List.getElem_cons_zero]
      exact (word_mod_lanes (k := lc) (by omega) f hf).trans (word_congr fun u _ => by simp)
  | succ fuel ih =>
    intro n M f hn hM hf
    by_cases h0 : n = 0
    · subst h0; exact ⟨by simp [splitRaw], fun ch hch => by omega⟩
    · by_cases h1 : n = 1
      · subst h1
        refine ⟨by simp [splitRaw], fun ch hch => ?_⟩
        have hc0 : ch = 0 := by omega
        subst hc0
        simp only [splitRaw, OfNat.one_ne_ofNat, ↓reduceIte, List.getElem_cons_zero]
        exact (word_mod_lanes (k := lc) (by omega) f hf).trans (word_congr fun u _ => by simp)
      · set h := n / 2
        have hh_le : h ≤ 2 ^ fuel := by rw [pow_succ] at hn; omega
        have hr_le : n - h ≤ 2 ^ fuel := by rw [pow_succ] at hn; omega
        have hcb : w * lc * h = w * (lc * h) := by ring
        have hlc_le : lc * h ≤ M := le_trans (Nat.mul_le_mul_left lc (Nat.div_le_self n 2)) hM
        have hL_eq : word (2 ^ w) M f &&& (((1 : ℕ) <<< (w * lc * h)) - 1) = word (2 ^ w) (lc * h) f := by
          rw [hcb]; exact word_mod_lanes hlc_le f hf
        have hR_eq : word (2 ^ w) M f >>> (w * lc * h) = word (2 ^ w) (M - lc * h) (fun r => f (lc * h + r)) := by
          rw [hcb]; exact word_div_lanes hlc_le f hf
        have hrem_le : lc * (n - h) ≤ M - lc * h := by
          have : lc * h + lc * (n - h) = lc * n := by rw [← mul_add, Nat.add_sub_cancel' (Nat.div_le_self n 2)]
          omega
        obtain ⟨hLl, hLg⟩ := ih h (lc * h) f hh_le le_rfl (fun r hr => hf r (by omega))
        obtain ⟨hRl, hRg⟩ := ih (n - h) (M - lc * h) (fun r => f (lc * h + r)) hr_le hrem_le
          (fun r hr => hf (lc * h + r) (by omega))
        have hsp : splitRaw (w * lc) (fuel + 1) n (word (2 ^ w) M f) =
            splitRaw (w * lc) fuel h (word (2 ^ w) (lc * h) f) ++
            splitRaw (w * lc) fuel (n - h) (word (2 ^ w) (M - lc * h) (fun r => f (lc * h + r))) := by
          conv_lhs => unfold splitRaw
          simp only [h0, h1, ↓reduceIte]; rw [hL_eq, hR_eq]
        have hlen : (splitRaw (w * lc) (fuel + 1) n (word (2 ^ w) M f)).length = n := by
          rw [hsp, List.length_append, hLl, hRl]; dsimp [h]; omega
        refine ⟨hlen, fun ch hch => ?_⟩
        simp only [hsp]
        by_cases hch_l : ch < h
        · rw [List.getElem_append_left (by rw [hLl]; exact hch_l)]
          exact hLg ch hch_l
        · rw [List.getElem_append_right (by rw [hLl]; omega)]
          have hsub : ch - (splitRaw (w * lc) fuel h (word (2 ^ w) (lc * h) f)).length = ch - h := by rw [hLl]
          simp only [hsub]
          rw [hRg (ch - h) (by dsimp [h]; omega)]
          exact word_congr fun u _ => by
            congr 1; have : lc * h + lc * (ch - h) = lc * ch := by rw [← mul_add, Nat.add_sub_cancel' (by omega)]
            omega


theorem sumSmallLanes_spec (w : ℕ) : ∀ (k sBase : ℕ) (f : ℕ → ℕ),
    (∀ t < k, f t < 2 ^ w) →
    (sumSmallLanes w sBase k (word (2 ^ w) k f)).1 = ∑ t ∈ range k, f t ∧
    (sumSmallLanes w sBase k (word (2 ^ w) k f)).2 = ∑ t ∈ range k, (sBase + t) * f t := by
  intro k; induction k with
  | zero => intro sBase f _; simp [sumSmallLanes]
  | succ k ih =>
    intro sBase f hf
    unfold sumSmallLanes; dsimp only
    have hv : word (2 ^ w) (k + 1) f &&& (((1 : ℕ) <<< w) - 1) = f 0 := by
      have h := word_mod_lanes (w := w) (M := k + 1) (k := 1) (by omega) f hf
      simp only [mul_one, word, range_one, sum_singleton, pow_zero, mul_one] at h; exact h
    have hr : word (2 ^ w) (k + 1) f >>> w = word (2 ^ w) k (fun t => f (1 + t)) := by
      have h := word_div_lanes (w := w) (M := k + 1) (k := 1) (by omega) f hf
      simpa only [mul_one, Nat.add_sub_cancel] using h
    rw [hv, hr]
    obtain ⟨h1, h2⟩ := ih (sBase + 1) (fun t => f (1 + t)) (fun t ht => hf _ (by omega))
    constructor
    · rw [h1, Finset.sum_range_succ']; simp [Nat.add_comm]
    · rw [h2, Finset.sum_range_succ']; simp only [add_zero]
      rw [Nat.add_comm]; congr 1
      refine Finset.sum_congr rfl fun t _ => by ring_nf


theorem countQ_zero_below {q sh k a i : ℕ} (hi : i < k * origQ sh) :
    countQ q BCUT (MicroGrid.binQ sh) k a i = 0 := by
  unfold countQ; apply Finset.sum_eq_zero; intro t _
  rw [ite_eq_right]; rintro ⟨hidx, _⟩
  have hge : k * origQ sh ≤ tindex (MicroGrid.binQ sh) t := by
    unfold tindex
    have h1 : ∀ idx : Fin k, origQ sh ≤ MicroGrid.binQ sh (aval (t idx)) := fun idx => by
      have hb := MicroGrid.bin0_ge_first0 (aval_ge29 (t idx)) (aval_le (t idx))
      unfold origQ MicroGrid.binQ
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_div_right (le_trans (by decide : baseOrigin ≤ MicroGrid.first0) hb)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun idx _ => h1 idx)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hsum
  omega


theorem countQ1_zero_above {q sh a i : ℕ} (hsh : sh ≤ 4) (hi : origQ sh + totalLenQ sh ≤ i) :
    countQ q BCUT (MicroGrid.binQ sh) 1 a i = 0 := by
  unfold countQ; apply Finset.sum_eq_zero; intro t _
  rw [ite_eq_right]; rintro ⟨hidx, _⟩
  have hle : MicroGrid.bin0 (aval (t 0)) ≤ MicroGrid.last0 :=
    MicroGrid.bin0_le_last0 (aval_le (t 0))
  have hbq : MicroGrid.binQ sh (aval (t 0)) < origQ sh + totalLenQ sh := by
    unfold MicroGrid.binQ origQ totalLenQ rowLenQ baseOrigin NROW
    rw [Nat.shiftRight_eq_div_pow]
    have hlast : MicroGrid.last0 = 9423758 := rfl
    rw [hlast] at hle
    interval_cases sh <;> omega
  have ht : tindex (MicroGrid.binQ sh) t = MicroGrid.binQ sh (aval (t 0)) := by
    simp [tindex]
  omega


theorem summarizeLevel1_spec {q a sh w : ℕ} (hsh : sh ≤ 4) (hw : 16 ≤ w) (st0 : ℕ)
    (hbd : ∀ s < totalLenQ sh, countQ q BCUT (MicroGrid.binQ sh) 1 a (origQ sh + s) < 2 ^ w) :
    let H1 := word (2 ^ w) (totalLenQ sh) (fun s => countQ q BCUT (MicroGrid.binQ sh) 1 a (origQ sh + s))
    let ls := summarizeLevel st0 1 sh w H1
    ls.cbL = ∑ s ∈ range (totalLenQ sh), countQ q BCUT (MicroGrid.binQ sh) 1 a (origQ sh + s) ∧
    ∀ m, jloQ sh - 1 ≤ m →
      (∑ i ∈ range (m + 1), countQ q BCUT (MicroGrid.binQ sh) 1 a i) = ls.cbL ∧
      (∑ i ∈ range (m + 1), i * countQ q BCUT (MicroGrid.binQ sh) 1 a i) = ls.w0L := by
  intro H1 ls
  have htl_le : totalLenQ sh ≤ 12071936 := by
    unfold totalLenQ rowLenQ NROW; interval_cases sh <;> decide
  have hsw := sumAndWeighted4W_word hw (htl_le.trans (by decide)) (fun s => countQ q BCUT (MicroGrid.binQ sh) 1 a (origQ sh + s)) hbd
  have hls_eq : ls.cbL = (sumAndWeighted4W w (totalLenQ sh) H1).1 ∧
      ls.w0L = origQ sh * (sumAndWeighted4W w (totalLenQ sh) H1).1 + (sumAndWeighted4W w (totalLenQ sh) H1).2 := by
    simp [ls, summarizeLevel]
  refine ⟨hls_eq.1.trans hsw.1, fun m hm => ?_⟩
  have hfit : origQ sh + totalLenQ sh ≤ m + 1 := by
    have : origQ sh + totalLenQ sh ≤ jloQ sh := by
      unfold origQ totalLenQ rowLenQ jloQ jlo0Const baseOrigin NROW; interval_cases sh <;> decide
    omega
  constructor
  · rw [show m + 1 = (origQ sh + totalLenQ sh) + (m + 1 - (origQ sh + totalLenQ sh)) by omega,
      Finset.sum_range_add, Finset.sum_range_add]
    have hz1 : ∑ i ∈ range (origQ sh), countQ q BCUT (MicroGrid.binQ sh) 1 a i = 0 :=
      Finset.sum_eq_zero fun i hi => countQ_zero_below (by simpa using mem_range.mp hi)
    have hz2 : ∑ j ∈ range (m + 1 - (origQ sh + totalLenQ sh)),
        countQ q BCUT (MicroGrid.binQ sh) 1 a (origQ sh + totalLenQ sh + j) = 0 :=
      Finset.sum_eq_zero fun j _ => countQ1_zero_above hsh (by omega)
    rw [hz1, hz2, zero_add, add_zero, hls_eq.1, hsw.1]
  · rw [show m + 1 = (origQ sh + totalLenQ sh) + (m + 1 - (origQ sh + totalLenQ sh)) by omega,
      Finset.sum_range_add, Finset.sum_range_add]
    have hz1 : ∑ i ∈ range (origQ sh), i * countQ q BCUT (MicroGrid.binQ sh) 1 a i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [countQ_zero_below (by simpa using mem_range.mp hi), mul_zero]
    have hz2 : ∑ j ∈ range (m + 1 - (origQ sh + totalLenQ sh)),
        (origQ sh + totalLenQ sh + j) * countQ q BCUT (MicroGrid.binQ sh) 1 a (origQ sh + totalLenQ sh + j) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [countQ1_zero_above hsh (by omega), mul_zero]
    rw [hz1, hz2, zero_add, add_zero, hls_eq.2, hsw.1, hsw.2, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring


theorem summarizeLevelK_spec {q a st0 k sh w : ℕ}
    (hst0 : st0 = 2 ∨ st0 = 4 ∨ st0 = 8 ∨ st0 = 16 ∨ st0 = 32 ∨ st0 = 64)
    (hk2 : 2 ≤ k) (hk7 : k ≤ 7) (hsh : sh ≤ 4) (hdvd : 2 ^ sh ∣ st0) (hst8 : st0 >>> sh ≤ 8) (hw : 16 ≤ w)
    (hbd : ∀ s < lenK sh k, countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s) < 2 ^ w) :
    let Hk := word (2 ^ w) (lenK sh k) (fun s => countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s))
    let ls := summarizeLevel st0 k sh w Hk
    let st := st0 >>> sh
    let sLoU := jloQ sh - st + 1
    let sLoL := sLoU - k
    let cnt := fun i => countQ q BCUT (MicroGrid.binQ sh) k a i
    let gU := fun t => if sLoU + t ≤ jhiQ sh then cnt (sLoU + t) else 0
    ls.cbL = ∑ i ∈ range sLoL, cnt i ∧
    ls.w0L = ∑ i ∈ range sLoL, i * cnt i ∧
    ls.cbU = ∑ i ∈ range sLoU, cnt i ∧
    ls.w0U = ∑ i ∈ range sLoU, i * cnt i ∧
    ls.prevK0 = word (2 ^ w) k (fun t => cnt (sLoL + t)) ∧
    ls.chunks.length = nChunkW st0 ∧
    (∀ ch < nChunkW st0,
      ls.chunks.getD ch 0 = word (2 ^ w) (st * KW) (fun u => gU (st * KW * ch + u))) ∧
    (∀ t, gU t < 2 ^ w) ∧
    (∀ t < k, cnt (sLoL + t) < 2 ^ w) := by
  intro Hk ls st sLoU sLoL cnt gU
  have hst_bd : 1 ≤ st ∧ st ≤ 8 := by
    refine ⟨?_, hst8⟩
    dsimp [st]; rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_pos (Nat.le_of_dvd (by rcases hst0 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) hdvd) (Nat.two_pow_pos sh)
  have hnc_le : nChunkW st0 ≤ 2 ^ 10 := by
    unfold nChunkW nKnotsOf jhi0Const jlo0Const KW
    rcases hst0 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hlenK : lenK sh k = jhiQ sh - k * origQ sh + 1 := by
    unfold lenK; rw [ite_eq_right (by omega)]
  have hjlo_ge : 16 ≤ jloQ sh := by unfold jloQ jlo0Const; interval_cases sh <;> decide
  have hjhi_ge : jloQ sh ≤ jhiQ sh := by unfold jloQ jhiQ jlo0Const jhi0Const; interval_cases sh <;> decide
  have hcnt_lt : ∀ i ≤ jhiQ sh, cnt i < 2 ^ w := fun i hi => by
    by_cases hge : k * origQ sh ≤ i
    · have hs : i - k * origQ sh < lenK sh k := by rw [hlenK]; omega
      simpa only [show k * origQ sh + (i - k * origQ sh) = i by omega] using hbd (i - k * origQ sh) hs
    · dsimp [cnt]; rw [countQ_zero_below (by omega)]; exact Nat.two_pow_pos w
  have hgU_lt : ∀ t, gU t < 2 ^ w := fun t => by
    dsimp [gU]; split_ifs with h; exact hcnt_lt _ h; exact Nat.two_pow_pos w
  have hprev_lt : ∀ t < k, cnt (sLoL + t) < 2 ^ w := fun t ht => hcnt_lt _ (by omega)
  have hsplit_gU : ∀ (M : ℕ), jhiQ sh - sLoU + 1 ≤ M →
      let W := word (2 ^ w) M gU
      (splitRaw (w * (st * KW)) 10 (nChunkW st0) W).length = nChunkW st0 ∧
      ∀ ch < nChunkW st0,
        (splitRaw (w * (st * KW)) 10 (nChunkW st0) W).getD ch 0 =
          word (2 ^ w) (st * KW) (fun u => gU (st * KW * ch + u)) := fun M hM => by
    let M' := max M (st * KW * nChunkW st0)
    have hpad : word (2 ^ w) M gU = word (2 ^ w) M' gU := by
      rw [word_pad_zeros (2 ^ w) M M' (le_max_left ..) gU]
      refine word_congr fun t _ => ?_
      split_ifs with ht
      · rfl
      · dsimp [gU]; rw [ite_eq_right (by omega)]
    rw [hpad]
    obtain ⟨hl, hg⟩ := splitRaw_spec w (st * KW) 10 (nChunkW st0) M' gU hnc_le (le_max_right ..) (fun r _ => hgU_lt r)
    exact ⟨hl, fun ch hch => by rw [List.getD_eq_getElem _ _ (hl.symm ▸ hch)]; exact hg ch hch⟩
  have hsum_shift : ∀ (sOff m : ℕ),
      (∑ i ∈ range (sOff + m), cnt i) = (∑ i ∈ range sOff, cnt i) + ∑ s ∈ range m, cnt (sOff + s) ∧
      (∑ i ∈ range (sOff + m), i * cnt i) = (∑ i ∈ range sOff, i * cnt i) +
        (sOff * (∑ s ∈ range m, cnt (sOff + s)) + ∑ s ∈ range m, s * cnt (sOff + s)) := fun sOff m => by
    constructor
    · exact Finset.sum_range_add cnt sOff m
    · rw [Finset.sum_range_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun s _ => by ring
  dsimp only [ls]; unfold summarizeLevel; rw [ite_eq_right (by omega : k ≠ 1)]
  dsimp only
  by_cases hk6 : k ≤ 6
  · rw [ite_eq_left hk6]
    have hgeom6 : k * origQ sh ≤ sLoL ∧ sLoL - k * origQ sh ≤ 12071936 := by
      dsimp [sLoL, sLoU]
      have h6 : 6 * origQ sh + 16 ≤ jloQ sh := by
        unfold origQ jloQ baseOrigin jlo0Const; interval_cases sh <;> decide
      have hk_le : k * origQ sh ≤ 6 * origQ sh := Nat.mul_le_mul_right _ hk6
      have hj_le : jloQ sh ≤ 12071936 := by unfold jloQ jlo0Const; interval_cases sh <;> decide
      omega
    set sOff := k * origQ sh
    set pre := sLoL - sOff
    have hpre_le : pre ≤ lenK sh k := by rw [hlenK]; omega
    have hpre_k_le : pre + k ≤ lenK sh k := by rw [hlenK]; omega
    have hhPre : Hk &&& (((1 : ℕ) <<< (w * pre)) - 1) = word (2 ^ w) pre (fun s => cnt (sOff + s)) :=
      word_mod_lanes hpre_le _ hbd
    have hafter : Hk >>> (w * pre) = word (2 ^ w) (lenK sh k - pre) (fun s => cnt (sLoL + s)) := by
      rw [word_div_lanes hpre_le _ hbd]
      exact word_congr fun s _ => by congr 1; omega
    have hafter_bd : ∀ s < lenK sh k - pre, cnt (sLoL + s) < 2 ^ w := fun s hs =>
      hcnt_lt _ (by rw [hlenK] at hs; omega)
    have hprevK : (Hk >>> (w * pre)) &&& (((1 : ℕ) <<< (w * k)) - 1) = word (2 ^ w) k (fun t => cnt (sLoL + t)) := by
      rw [hafter]; exact word_mod_lanes (by omega) _ hafter_bd
    have htailU : (Hk >>> (w * pre)) >>> (w * k) = word (2 ^ w) (lenK sh k - pre - k) gU := by
      rw [hafter, word_div_lanes (by omega) _ hafter_bd]
      refine word_congr fun t ht => ?_
      have hs : sLoL + (k + t) = sLoU + t := by omega
      have hle : sLoU + t ≤ jhiQ sh := by rw [hlenK] at ht; omega
      dsimp [gU]; rw [ite_eq_left hle, hs]
    have hsw := sumAndWeighted4W_word hw (hgeom6.2.trans (by decide)) (fun s => cnt (sOff + s)) (fun s hs => hbd s (by omega))
    have hadd := sumSmallLanes_spec w k sLoL (fun t => cnt (sLoL + t)) hprev_lt
    have hz_c : ∑ i ∈ range sOff, cnt i = 0 := Finset.sum_eq_zero fun i hi => countQ_zero_below (mem_range.mp hi)
    have hz_w : ∑ i ∈ range sOff, i * cnt i = 0 := Finset.sum_eq_zero fun i hi => by
      dsimp only [cnt]; rw [countQ_zero_below (mem_range.mp hi), mul_zero]
    have hshL := hsum_shift sOff pre
    rw [show sOff + pre = sLoL by omega, hz_c, hz_w, zero_add, zero_add] at hshL
    have hsp := hsplit_gU (lenK sh k - pre - k) (by rw [hlenK]; omega)
    dsimp only
    rw [hhPre, hprevK, htailU]
    have hcbL : (sumAndWeighted4W w pre (word (2 ^ w) pre fun s => cnt (sOff + s))).1 = ∑ i ∈ range sLoL, cnt i :=
      hsw.1.trans hshL.1.symm
    have hw0L : sOff * (sumAndWeighted4W w pre (word (2 ^ w) pre fun s => cnt (sOff + s))).1 +
        (sumAndWeighted4W w pre (word (2 ^ w) pre fun s => cnt (sOff + s))).2 = ∑ i ∈ range sLoL, i * cnt i := by
      rw [hsw.1, hsw.2, hshL.2]
    refine ⟨hcbL, hw0L, ?_, ?_, rfl, hsp.1, hsp.2, hgU_lt, hprev_lt⟩
    · rw [hcbL, hadd.1, ← Finset.sum_range_add, show sLoL + k = sLoU by omega]
    · rw [hw0L, hadd.2, ← Finset.sum_range_add, show sLoL + k = sLoU by omega]
  · have hk7eq : k = 7 := by omega
    subst hk7eq
    rw [ite_eq_right hk6]
    have h7ge : jloQ sh < 7 * origQ sh ∧ 7 * origQ sh ≤ jhiQ sh := by
      unfold origQ jloQ jhiQ baseOrigin jlo0Const jhi0Const; interval_cases sh <;> decide
    have hsLoU_le : sLoU ≤ jloQ sh := by dsimp only [sLoU]; omega
    have hsLoL_le : sLoL + 7 = sLoU := by dsimp only [sLoL]; omega
    set pad := 7 * origQ sh - sLoU
    have hzL_c : ∑ i ∈ range sLoL, cnt i = 0 := Finset.sum_eq_zero fun i hi =>
      countQ_zero_below (by have := mem_range.mp hi; omega)
    have hzL_w : ∑ i ∈ range sLoL, i * cnt i = 0 := Finset.sum_eq_zero fun i hi => by
      dsimp only [cnt]; rw [countQ_zero_below (by have := mem_range.mp hi; omega), mul_zero]
    have hzU_c : ∑ i ∈ range sLoU, cnt i = 0 := Finset.sum_eq_zero fun i hi =>
      countQ_zero_below (by have := mem_range.mp hi; omega)
    have hzU_w : ∑ i ∈ range sLoU, i * cnt i = 0 := Finset.sum_eq_zero fun i hi => by
      dsimp only [cnt]; rw [countQ_zero_below (by have := mem_range.mp hi; omega), mul_zero]
    have hzP : word (2 ^ w) 7 (fun t => cnt (sLoL + t)) = 0 := by
      unfold word; apply Finset.sum_eq_zero; intro t ht
      dsimp only [cnt]; rw [countQ_zero_below (by have := mem_range.mp ht; omega), zero_mul]
    have htailU : Hk <<< (w * pad) = word (2 ^ w) (pad + lenK sh 7) gU := by
      rw [word_split (2 ^ w) (pad + lenK sh 7) pad (Nat.le_add_right ..) gU]
      have hz0 : word (2 ^ w) pad gU = 0 := by
        unfold word; apply Finset.sum_eq_zero; intro t ht
        dsimp only [gU, cnt]; split_ifs
        · rw [countQ_zero_below (by have := mem_range.mp ht; omega), zero_mul]
        · exact zero_mul _
      rw [hz0, zero_add, Nat.add_sub_cancel_left, Nat.shiftLeft_eq, pow_mul, mul_comm Hk]
      refine congrArg ((2 ^ w) ^ pad * ·) (word_congr fun s hs => ?_)
      dsimp [gU]
      have hs_eq : sLoU + (pad + s) = 7 * origQ sh + s := by omega
      have hs_le : sLoU + (pad + s) ≤ jhiQ sh := by rw [hlenK] at hs; omega
      rw [ite_eq_left hs_le, hs_eq]
    have hsp := hsplit_gU (pad + lenK sh 7) (by rw [hlenK]; omega)
    dsimp only
    rw [htailU]
    exact ⟨hzL_c.symm, hzL_w.symm, hzU_c.symm, hzU_w.symm, hzP.symm, hsp.1, hsp.2, hgU_lt, hprev_lt⟩


theorem toW128_spec {st0 k sh w : ℕ} (hw : 16 ≤ w) (hw20 : w ≤ 20)
    (hst : let st := st0 >>> sh; st = 1 ∨ st = 2 ∨ st = 4 ∨ st = 8)
    (f : ℕ → ℕ) (hf : ∀ u < KW, f u < 2 ^ (min (st0 >>> sh * w) 128)) :
    toW128 (mkLevelMasks st0 k sh w) (word (2 ^ (st0 >>> sh * w)) KW f) = word (2 ^ 128) KW f := by
  set st := st0 >>> sh
  set sw := st * w
  have hsw_pos : 0 < sw := by rcases hst with h | h | h | h <;> dsimp [sw] <;> rw [h] <;> omega
  unfold toW128 mkLevelMasks; dsimp only
  by_cases hlt : sw < 128
  · rw [ite_eq_left hlt, ite_eq_left hlt]
    have hf' : ∀ u < 2 ^ KPOW, f u < 2 ^ sw := fun u hu => by
      have := hf u hu; rwa [min_eq_left hlt.le] at this
    exact FastUnpack.expandFast_word hsw_pos hlt.le f hf'
  · rw [ite_eq_right hlt]
    by_cases heq : sw = 128
    · rw [ite_eq_left heq, heq]
    · have hgt : 128 < sw := by omega
      rw [ite_eq_right heq, ite_eq_left hgt, compactWithMasks_zero]
      have hf' : ∀ u < 2 ^ KPOW, f u < 2 ^ 128 := fun u hu => by
        have := hf u hu; rwa [min_eq_right hgt.le] at this
      exact compactN_word (by decide : 0 < 128) hgt.le (by decide : 0 < KPOW) f hf'


theorem unpack32_pair {f g : ℕ → ℕ}
    (hf : ∀ u < KW, f u < 2 ^ 32) (hg : ∀ u < KW, g u < 2 ^ 32) :
    let z := word (2 ^ 128) KW (fun u => f u + 2 ^ 32 * g u)
    z &&& mask32W = word (2 ^ 128) KW f ∧ (z >>> 32) &&& mask32W = word (2 ^ 128) KW g := by
  have hfg : ∀ u < KW, f u + 2 ^ 32 * g u < 2 ^ 128 := fun u hu => by
    have := hf u hu; have := hg u hu; omega
  have hm : mask32W = word (2 ^ 128) KW (fun _ => 2 ^ 32 - 1) := by
    unfold mask32W; rw [show ((1 : ℕ) <<< 32) - 1 = 2 ^ 32 - 1 by decide]
    exact repW_eq 128 KW (2 ^ 32 - 1) (by decide)
  constructor
  · rw [hm, word_and _ _ hfg (fun _ _ => by decide)]
    exact word_congr fun u hu => by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf u hu)]
  · rw [hm, word_shift_mask (w := 128) (s := 32) (k := 32) _ hfg (by decide)]
    exact word_congr fun u hu => by
      rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (hf u hu),
          zero_add, Nat.mod_eq_of_lt (hg u hu)]


theorem foldDelta_spec {st0 k sh w : ℕ} (hw : 16 ≤ w) (hw20 : w ≤ 20)
    (hst : let st := st0 >>> sh; st = 1 ∨ st = 2 ∨ st = 4 ∨ st = 8)
    (a : ℕ → ℕ) (ha : ∀ t < (st0 >>> sh) * KW, a t < 2 ^ w) :
    let lm := mkLevelMasks st0 k sh w
    let st := st0 >>> sh
    let res := foldDelta lm (word (2 ^ w) (st * KW) a)
    res.1 = word (2 ^ 128) KW (fun u => ∑ v ∈ range st, a (st * u + v)) ∧
    res.2 = word (2 ^ 128) KW (fun u => ∑ v ∈ range st, (st - 1 - v) * a (st * u + v)) ∧
    (∀ u < KW, (∑ v ∈ range st, a (st * u + v)) < st * 2 ^ w) ∧
    (∀ u < KW, (∑ v ∈ range st, (st - 1 - v) * a (st * u + v)) < 28 * 2 ^ w) := by
  set st := st0 >>> sh
  have hc_lt : ∀ u < KW, (∑ v ∈ range st, a (st * u + v)) < st * 2 ^ w := fun u hu => by
    have hst_p : 0 < st := by rcases hst with h | h | h | h <;> omega
    have hsum : ∑ v ∈ range st, a (st * u + v) ≤ ∑ _v ∈ range st, (2 ^ w - 1) :=
      Finset.sum_le_sum fun v hv => Nat.le_pred_of_lt (ha _ (by
        have hv' := mem_range.mp hv; nlinarith))
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    have h2w : 1 ≤ 2 ^ w := Nat.two_pow_pos w
    have hmul_ge : st ≤ st * 2 ^ w := Nat.le_mul_of_pos_right st h2w
    rw [Nat.mul_sub_left_distrib, mul_one] at hsum; omega
  have hw_lt : ∀ u < KW, (∑ v ∈ range st, (st - 1 - v) * a (st * u + v)) < 28 * 2 ^ w := fun u hu => by
    have hsum : ∑ v ∈ range st, (st - 1 - v) * a (st * u + v) ≤ ∑ v ∈ range st, (st - 1 - v) * (2 ^ w - 1) :=
      Finset.sum_le_sum fun v hv => Nat.mul_le_mul_left _ (Nat.le_pred_of_lt (ha _ (by
        have hv' := mem_range.mp hv; nlinarith)))
    rw [← Finset.sum_mul] at hsum
    have hcoef : ∑ v ∈ range st, (st - 1 - v) ≤ 28 := by
      rcases hst with h | h | h | h <;> rw [h] <;> decide
    have h1 : (∑ v ∈ range st, (st - 1 - v)) * (2 ^ w - 1) ≤ 28 * (2 ^ w - 1) :=
      Nat.mul_le_mul_right _ hcoef
    have h2w : 1 ≤ 2 ^ w := Nat.two_pow_pos w
    omega
  have h16 : 2 ^ 16 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hpow2 : ∀ c, c ≤ 28 → c * 2 ^ w ≤ 2 ^ (2 * w) := fun c hc => by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul_right _ (by omega)
  have h2w_lt : ∀ c, c ≤ 28 → c * 2 ^ w ≤ 2 ^ (min (2 * w) 128) := fun c hc => by
    rw [min_eq_left (by omega)]; exact hpow2 c hc
  have h4w_lt : ∀ c, c ≤ 28 → c * 2 ^ w ≤ 2 ^ (min (4 * w) 128) := fun c hc => by
    rw [min_eq_left (by omega)]
    exact (hpow2 c hc).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h8w_lt : ∀ c, c ≤ 28 → c * 2 ^ w ≤ 2 ^ (min (8 * w) 128) := fun c hc => by
    rw [min_eq_right (by omega)]
    have : 2 ^ w ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) hw20
    calc c * 2 ^ w ≤ 28 * 2 ^ 20 := Nat.mul_le_mul hc this
      _ ≤ 2 ^ 128 := by decide
  have hst_def : st0 >>> sh = st := rfl
  let lm := mkLevelMasks st0 k sh w
  have hlm_st : lm.st = st := rfl
  have hlm_w : lm.w = w := rfl
  have hlm_mask : lm.laneMask = repW (st * w) KW (((1 : ℕ) <<< w) - 1) := rfl
  have h128 : ∀ (g : ℕ → ℕ), (∀ u < KW, g u < 2 ^ min (st * w) 128) →
      toW128 lm (word (2 ^ (st * w)) KW g) = word (2 ^ 128) KW g :=
    fun g hg => toW128_spec (st0 := st0) (k := k) (sh := sh) hw hw20 hst g hg
  have hfst : (foldDelta lm (word (2 ^ w) (st * KW) a)).1 =
      word (2 ^ 128) KW (fun u => ∑ v ∈ range st, a (st * u + v)) := by
    unfold foldDelta; rw [hlm_st, hlm_w, hlm_mask]
    rcases hst with hs | hs | hs | hs
    · have ha1 : ∀ r < KW, a r < 2 ^ w := fun r hr => ha r (by rw [hs, one_mul]; exact hr)
      simp only [hs, ↓reduceIte, one_mul]
      have ht := h128 a (fun u hu => by rw [hs, one_mul, min_eq_left (by omega)]; exact ha1 u hu)
      rw [hs, one_mul] at ht
      exact ht.trans (word_congr fun u _ => by simp)
    · have ha2 : ∀ r < 2 * KW, a r < 2 ^ w := fun r hr => ha r (by rw [hs]; exact hr)
      have e0 := word_extract_sublane (w := w) (st := 2) (M := KW) (v := 0) (by omega) (by decide) a ha2
      have e1 := word_extract_sublane (w := w) (st := 2) (M := KW) (v := 1) (by omega) (by decide) a ha2
      simp only [zero_mul, Nat.shiftRight_zero, one_mul] at e0 e1; simp only [add_zero] at e0
      simp only [hs, OfNat.ofNat_ne_one, ↓reduceIte]
      rw [e0, e1, word_add]
      have ht := h128 (fun u => a (2 * u) + a (2 * u + 1)) (fun u hu => by
        rw [hs]; have := ha2 (2*u) (by omega); have := ha2 (2*u+1) (by omega)
        exact lt_of_lt_of_le (by omega : _ < 2 * 2 ^ w) (h2w_lt 2 (by decide)))
      rw [hs] at ht; exact ht.trans (word_congr fun u _ => by simp [Finset.sum_range_succ])
    · have ha4 : ∀ r < 4 * KW, a r < 2 ^ w := fun r hr => ha r (by rw [hs]; exact hr)
      have h2w20 : 2 ^ w ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) hw20
      have e0 := word_extract_sublane (w := w) (st := 4) (M := KW) (v := 0) (by omega) (by decide) a ha4
      have e1 := word_extract_sublane (w := w) (st := 4) (M := KW) (v := 1) (by omega) (by decide) a ha4
      have e2 := word_extract_sublane (w := w) (st := 4) (M := KW) (v := 2) (by omega) (by decide) a ha4
      have e3 := word_extract_sublane (w := w) (st := 4) (M := KW) (v := 3) (by omega) (by decide) a ha4
      simp only [zero_mul, Nat.shiftRight_zero, one_mul] at e0 e1; simp only [add_zero] at e0
      simp only [hs, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte]
      rw [e0, e1, e2, e3, Nat.shiftLeft_eq]; simp only [word_mul_left, word_add, mul_comm _ (2 ^ 32)]
      set fC := fun u => a (4*u) + a (4*u+1) + a (4*u+2) + a (4*u+3)
      set fW := fun u => 3 * a (4*u) + 2 * a (4*u+1) + a (4*u+2)
      have hfC : ∀ u < KW, fC u < 2 ^ 32 := fun u hu => by
        dsimp [fC]; have := ha4 (4*u) (by omega); have := ha4 (4*u+1) (by omega)
        have := ha4 (4*u+2) (by omega); have := ha4 (4*u+3) (by omega); omega
      have hfW : ∀ u < KW, fW u < 2 ^ 32 := fun u hu => by
        dsimp [fW]; have := ha4 (4*u) (by omega); have := ha4 (4*u+1) (by omega)
        have := ha4 (4*u+2) (by omega); omega
      have h64 : 2 ^ 64 ≤ 2 ^ (min (4 * w) 128) := by
        rw [min_eq_left (by omega)]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have ht := h128 (fun u => fC u + 2 ^ 32 * fW u) (fun u hu => by
        rw [hs]; have := hfC u hu; have := hfW u hu; omega)
      rw [hs] at ht
      change (toW128 lm (word (2 ^ (4 * w)) KW fun u => fC u + 2 ^ 32 * fW u)) &&& mask32W = _
      rw [ht, (unpack32_pair hfC hfW).1]
      exact word_congr fun u _ => by dsimp [fC]; simp [Finset.sum_range_succ]
    · have ha8 : ∀ r < 8 * KW, a r < 2 ^ w := fun r hr => ha r (by rw [hs]; exact hr)
      have h2w20 : 2 ^ w ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) hw20
      have e0 := word_extract_sublane (w := w) (st := 8) (M := KW) (v := 0) (by omega) (by decide) a ha8
      have e1 := word_extract_sublane (w := w) (st := 8) (M := KW) (v := 1) (by omega) (by decide) a ha8
      have e2 := word_extract_sublane (w := w) (st := 8) (M := KW) (v := 2) (by omega) (by decide) a ha8
      have e3 := word_extract_sublane (w := w) (st := 8) (M := KW) (v := 3) (by omega) (by decide) a ha8
      have e4 := word_extract_sublane (w := w) (st := 8) (M := KW) (v := 4) (by omega) (by decide) a ha8
      have e5 := word_extract_sublane (w := w) (st := 8) (M := KW) (v := 5) (by omega) (by decide) a ha8
      have e6 := word_extract_sublane (w := w) (st := 8) (M := KW) (v := 6) (by omega) (by decide) a ha8
      have e7 := word_extract_sublane (w := w) (st := 8) (M := KW) (v := 7) (by omega) (by decide) a ha8
      simp only [zero_mul, Nat.shiftRight_zero, one_mul] at e0 e1; simp only [add_zero] at e0
      simp only [hs, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte]
      rw [e0, e1, e2, e3, e4, e5, e6, e7, Nat.shiftLeft_eq]; simp only [word_mul_left, word_add, mul_comm _ (2 ^ 32)]
      set fC := fun u => a (8*u) + a (8*u+1) + a (8*u+2) + a (8*u+3) + a (8*u+4) + a (8*u+5) + a (8*u+6) + a (8*u+7)
      set fW := fun u => 7*a (8*u) + 6*a (8*u+1) + 5*a (8*u+2) + 4*a (8*u+3) + 3*a (8*u+4) + 2*a (8*u+5) + a (8*u+6)
      have hfC : ∀ u < KW, fC u < 2 ^ 32 := fun u hu => by
        dsimp [fC]; have := ha8 (8*u) (by omega); have := ha8 (8*u+1) (by omega)
        have := ha8 (8*u+2) (by omega); have := ha8 (8*u+3) (by omega); have := ha8 (8*u+4) (by omega)
        have := ha8 (8*u+5) (by omega); have := ha8 (8*u+6) (by omega); have := ha8 (8*u+7) (by omega); omega
      have hfW : ∀ u < KW, fW u < 2 ^ 32 := fun u hu => by
        dsimp [fW]; have := ha8 (8*u) (by omega); have := ha8 (8*u+1) (by omega)
        have := ha8 (8*u+2) (by omega); have := ha8 (8*u+3) (by omega); have := ha8 (8*u+4) (by omega)
        have := ha8 (8*u+5) (by omega); have := ha8 (8*u+6) (by omega); omega
      have h128m : min (8 * w) 128 = 128 := min_eq_right (by omega)
      have ht := h128 (fun u => fC u + 2 ^ 32 * fW u) (fun u hu => by
        rw [hs, h128m]; have := hfC u hu; have := hfW u hu; omega)
      rw [hs] at ht
      change (toW128 lm (word (2 ^ (8 * w)) KW fun u => fC u + 2 ^ 32 * fW u)) &&& mask32W = _
      rw [ht, (unpack32_pair hfC hfW).1]
      exact word_congr fun u _ => by dsimp [fC]; simp [Finset.sum_range_succ]
  have hsnd : (foldDelta lm (word (2 ^ w) (st * KW) a)).2 =
      word (2 ^ 128) KW (fun u => ∑ v ∈ range st, (st - 1 - v) * a (st * u + v)) := by
    unfold foldDelta; rw [hlm_st, hlm_w, hlm_mask]
    rcases hst with hs | hs | hs | hs
    · simp only [hs, ↓reduceIte, range_one, sum_singleton, Nat.sub_self, zero_mul]
      unfold word; symm; exact Finset.sum_eq_zero fun _ _ => zero_mul _
    · have ha2 : ∀ r < 2 * KW, a r < 2 ^ w := fun r hr => ha r (by rw [hs]; exact hr)
      have e0 := word_extract_sublane (w := w) (st := 2) (M := KW) (v := 0) (by omega) (by decide) a ha2
      simp only [zero_mul, Nat.shiftRight_zero, add_zero] at e0
      simp only [hs, OfNat.ofNat_ne_one, ↓reduceIte]
      rw [e0]
      have ht := h128 (fun u => a (2 * u)) (fun u hu => by
        rw [hs]; have := ha2 (2*u) (by omega)
        exact lt_of_lt_of_le (by omega : _ < 1 * 2 ^ w) (h2w_lt 1 (by decide)))
      rw [hs] at ht; exact ht.trans (word_congr fun u _ => by simp [Finset.sum_range_succ])
    · have ha4 : ∀ r < 4 * KW, a r < 2 ^ w := fun r hr => ha r (by rw [hs]; exact hr)
      have h2w20 : 2 ^ w ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) hw20
      have e0 := word_extract_sublane (w := w) (st := 4) (M := KW) (v := 0) (by omega) (by decide) a ha4
      have e1 := word_extract_sublane (w := w) (st := 4) (M := KW) (v := 1) (by omega) (by decide) a ha4
      have e2 := word_extract_sublane (w := w) (st := 4) (M := KW) (v := 2) (by omega) (by decide) a ha4
      have e3 := word_extract_sublane (w := w) (st := 4) (M := KW) (v := 3) (by omega) (by decide) a ha4
      simp only [zero_mul, Nat.shiftRight_zero, one_mul] at e0 e1; simp only [add_zero] at e0
      simp only [hs, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte]
      rw [e0, e1, e2, e3, Nat.shiftLeft_eq]; simp only [word_mul_left, word_add, mul_comm _ (2 ^ 32)]
      set fC := fun u => a (4*u) + a (4*u+1) + a (4*u+2) + a (4*u+3)
      set fW := fun u => 3 * a (4*u) + 2 * a (4*u+1) + a (4*u+2)
      have hfC : ∀ u < KW, fC u < 2 ^ 32 := fun u hu => by
        dsimp [fC]; have := ha4 (4*u) (by omega); have := ha4 (4*u+1) (by omega)
        have := ha4 (4*u+2) (by omega); have := ha4 (4*u+3) (by omega); omega
      have hfW : ∀ u < KW, fW u < 2 ^ 32 := fun u hu => by
        dsimp [fW]; have := ha4 (4*u) (by omega); have := ha4 (4*u+1) (by omega)
        have := ha4 (4*u+2) (by omega); omega
      have h64 : 2 ^ 64 ≤ 2 ^ (min (4 * w) 128) := by
        rw [min_eq_left (by omega)]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have ht := h128 (fun u => fC u + 2 ^ 32 * fW u) (fun u hu => by
        rw [hs]; have := hfC u hu; have := hfW u hu; omega)
      rw [hs] at ht
      change ((toW128 lm (word (2 ^ (4 * w)) KW fun u => fC u + 2 ^ 32 * fW u)) >>> 32) &&& mask32W = _
      rw [ht, (unpack32_pair hfC hfW).2]
      exact word_congr fun u _ => by dsimp [fW]; simp [Finset.sum_range_succ]
    · have ha8 : ∀ r < 8 * KW, a r < 2 ^ w := fun r hr => ha r (by rw [hs]; exact hr)
      have h2w20 : 2 ^ w ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) hw20
      have e0 := word_extract_sublane (w := w) (st := 8) (M := KW) (v := 0) (by omega) (by decide) a ha8
      have e1 := word_extract_sublane (w := w) (st := 8) (M := KW) (v := 1) (by omega) (by decide) a ha8
      have e2 := word_extract_sublane (w := w) (st := 8) (M := KW) (v := 2) (by omega) (by decide) a ha8
      have e3 := word_extract_sublane (w := w) (st := 8) (M := KW) (v := 3) (by omega) (by decide) a ha8
      have e4 := word_extract_sublane (w := w) (st := 8) (M := KW) (v := 4) (by omega) (by decide) a ha8
      have e5 := word_extract_sublane (w := w) (st := 8) (M := KW) (v := 5) (by omega) (by decide) a ha8
      have e6 := word_extract_sublane (w := w) (st := 8) (M := KW) (v := 6) (by omega) (by decide) a ha8
      have e7 := word_extract_sublane (w := w) (st := 8) (M := KW) (v := 7) (by omega) (by decide) a ha8
      simp only [zero_mul, Nat.shiftRight_zero, one_mul] at e0 e1; simp only [add_zero] at e0
      simp only [hs, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte]
      rw [e0, e1, e2, e3, e4, e5, e6, e7, Nat.shiftLeft_eq]; simp only [word_mul_left, word_add, mul_comm _ (2 ^ 32)]
      set fC := fun u => a (8*u) + a (8*u+1) + a (8*u+2) + a (8*u+3) + a (8*u+4) + a (8*u+5) + a (8*u+6) + a (8*u+7)
      set fW := fun u => 7*a (8*u) + 6*a (8*u+1) + 5*a (8*u+2) + 4*a (8*u+3) + 3*a (8*u+4) + 2*a (8*u+5) + a (8*u+6)
      have hfC : ∀ u < KW, fC u < 2 ^ 32 := fun u hu => by
        dsimp [fC]; have := ha8 (8*u) (by omega); have := ha8 (8*u+1) (by omega)
        have := ha8 (8*u+2) (by omega); have := ha8 (8*u+3) (by omega); have := ha8 (8*u+4) (by omega)
        have := ha8 (8*u+5) (by omega); have := ha8 (8*u+6) (by omega); have := ha8 (8*u+7) (by omega); omega
      have hfW : ∀ u < KW, fW u < 2 ^ 32 := fun u hu => by
        dsimp [fW]; have := ha8 (8*u) (by omega); have := ha8 (8*u+1) (by omega)
        have := ha8 (8*u+2) (by omega); have := ha8 (8*u+3) (by omega); have := ha8 (8*u+4) (by omega)
        have := ha8 (8*u+5) (by omega); have := ha8 (8*u+6) (by omega); omega
      have h128m : min (8 * w) 128 = 128 := min_eq_right (by omega)
      have ht := h128 (fun u => fC u + 2 ^ 32 * fW u) (fun u hu => by
        rw [hs, h128m]; have := hfC u hu; have := hfW u hu; omega)
      rw [hs] at ht
      change ((toW128 lm (word (2 ^ (8 * w)) KW fun u => fC u + 2 ^ 32 * fW u)) >>> 32) &&& mask32W = _
      rw [ht, (unpack32_pair hfC hfW).2]
      exact word_congr fun u _ => by dsimp [fW]; simp [Finset.sum_range_succ]
  exact ⟨hfst, hsnd, hc_lt, hw_lt⟩


theorem delayChunk_spec {st0 k sh w : ℕ} (hk : k ≤ (st0 >>> sh) * KW)
    (prevF curF : ℕ → ℕ)
    (hp : ∀ t < k, prevF t < 2 ^ w)
    (hc : ∀ t < (st0 >>> sh) * KW, curF t < 2 ^ w) :
    let lm := mkLevelMasks st0 k sh w
    let lc := (st0 >>> sh) * KW
    let res := delayChunk lm (word (2 ^ w) k prevF) (word (2 ^ w) lc curF)
    res.1 = word (2 ^ w) lc (fun t => if t < k then prevF t else curF (t - k)) ∧
    res.2 = word (2 ^ w) k (fun t => curF (lc - k + t)) := by
  intro lm lc res
  dsimp only [res, lm]; unfold delayChunk mkLevelMasks; dsimp only
  have hmod : word (2 ^ w) lc curF &&& (((1 : ℕ) <<< (w * (lc - k))) - 1) =
      word (2 ^ w) (lc - k) curF := word_mod_lanes (Nat.sub_le lc k) curF hc
  have hdiv : word (2 ^ w) lc curF >>> (w * (lc - k)) =
      word (2 ^ w) k (fun t => curF (lc - k + t)) := by
    have h := word_div_lanes (Nat.sub_le lc k) curF hc
    rwa [Nat.sub_sub_self hk] at h
  refine ⟨?_, hdiv⟩
  rw [hmod, Nat.shiftLeft_eq, pow_mul, mul_comm (word (2 ^ w) (lc - k) curF)]
  symm; rw [word_split (2 ^ w) lc k hk]
  refine congrArg₂ (· + ·) (word_congr fun t ht => by simp [ht]) ?_
  congr 1; exact word_congr fun j _ => by simp [show ¬(k + j < k) by omega]


theorem expandSmallStep_eq (w r : ℕ) :
    ∀ (n M : ℕ) (f : ℕ → ℕ), (∀ u < n, r * u < M) → (∀ t < M, f t < 2 ^ w) →
      expandSmallStep w (r * w) n (word (2 ^ w) M f) = word (2 ^ 128) n (fun u => f (r * u)) := by
  intro n; induction n with
  | zero => intro _ _ _ _; unfold expandSmallStep word; exact Finset.sum_empty.symm
  | succ n ih =>
    intro M f hlt hf
    have h0 : 0 < M := by have h := hlt 0 (Nat.zero_lt_succ n); rw [mul_zero] at h; exact h
    unfold expandSmallStep
    have hv : word (2 ^ w) M f &&& (((1 : ℕ) <<< w) - 1) = f 0 := by
      have h := word_mod_lanes (w := w) (M := M) (k := 1) h0 f hf
      simp only [mul_one, word, range_one, sum_singleton, pow_zero, mul_one] at h; exact h
    rw [hv]
    cases n with
    | zero =>
      change f 0 + (0 <<< 128) = word (2 ^ 128) 1 (fun u => f (r * u))
      rw [Nat.zero_shiftLeft, add_zero]
      unfold word; simp only [range_one, sum_singleton, mul_zero, pow_zero, mul_one]
    | succ n' =>
      have hrM : r ≤ M := by have := hlt 1 (by omega); omega
      have hdiv : word (2 ^ w) M f >>> (r * w) = word (2 ^ w) (M - r) (fun t => f (r + t)) := by
        rw [mul_comm r w]; exact word_div_lanes hrM f hf
      rw [hdiv, ih (M - r) (fun t => f (r + t))
        (fun u hu => by have h := hlt (u + 1) (by omega); have hmul : r * (u + 1) = r * u + r := Nat.mul_succ r u; omega)
        (fun t ht => hf _ (by omega))]
      symm
      rw [word_split (2 ^ 128) (n' + 2) 1 (by omega)]
      simp only [show n' + 2 - 1 = n' + 1 by omega, pow_one]
      have hhd : word (2 ^ 128) 1 (fun u => f (r * u)) = f 0 := by
        unfold word; simp only [range_one, sum_singleton, mul_zero, pow_zero, mul_one]
      rw [hhd, Nat.shiftLeft_eq, mul_comm (2 ^ 128)]
      refine congrArg (f 0 + ·) (congrArg (· * 2 ^ 128) ?_)
      unfold word; exact Finset.sum_congr rfl fun u _ => congrArg (· * _) (congrArg f (by ring))


theorem delay128_eq {m : ℕ} (hm : m ≤ KW) (pf cf : ℕ → ℕ) (hcf : ∀ u < KW, cf u < 2 ^ 128) :
    word (2 ^ 128) m pf +
      ((word (2 ^ 128) KW cf &&& (((1 : ℕ) <<< (128 * (KW - m))) - 1)) <<< (128 * m)) =
      word (2 ^ 128) KW (fun u => if u < m then pf u else cf (u - m)) := by
  rw [word_mod_lanes (Nat.sub_le KW m) cf hcf, Nat.shiftLeft_eq, pow_mul, mul_comm (word ..)]
  symm; rw [word_split (2 ^ 128) KW m hm]
  refine congrArg₂ (· + ·) (word_congr fun u hu => by simp [hu]) ?_
  congr 1; exact word_congr fun j _ => by simp [show ¬(m + j < m) by omega]


theorem unpackW_pair {w : ℕ} (hw : 16 ≤ w) (hw20 : w ≤ 20) {f g : ℕ → ℕ}
    (hf : ∀ u < KW, f u < 2 ^ w) (hg : ∀ u < KW, g u < 2 ^ w) :
    let mW := repW 128 KW (((1 : ℕ) <<< w) - 1)
    let z := word (2 ^ 128) KW (fun u => f u + 2 ^ w * g u)
    z &&& mW = word (2 ^ 128) KW f ∧ (z >>> w) &&& mW = word (2 ^ 128) KW g := by
  have h2w : 2 ^ w ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) hw20
  have hfg : ∀ u < KW, f u + 2 ^ w * g u < 2 ^ 128 := fun u hu => by
    have := hf u hu; have := hg u hu; nlinarith
  have hm : repW 128 KW (((1 : ℕ) <<< w) - 1) = word (2 ^ 128) KW (fun _ => 2 ^ w - 1) := by
    rw [Nat.one_shiftLeft]; exact repW_eq 128 KW (2 ^ w - 1) (by decide)
  constructor
  · rw [hm, word_and _ _ hfg (fun _ _ => by omega)]
    exact word_congr fun u hu => by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf u hu)]
  · rw [hm, word_shift_mask (w := 128) (s := w) (k := w) _ hfg (by omega)]
    exact word_congr fun u hu => by
      rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
          Nat.div_eq_of_lt (hf u hu), zero_add, Nat.mod_eq_of_lt (hg u hu)]



theorem lowSW1Tab_eq {w : ℕ} (hw : 16 ≤ w) (hw20 : w ≤ 20) :
    lowSW1Tab w = ((1 : ℕ) <<< (8 * w * (KW - 1))) - 1 := by
  interval_cases w <;> rfl


end
end Stream
end F260

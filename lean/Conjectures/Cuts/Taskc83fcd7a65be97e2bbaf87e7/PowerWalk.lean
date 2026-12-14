import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowerLeaf

/- Adapted from yxydw98, Task526c9b49614d44d25300ea64.EngineB,
revision 77918ecd6 (Apache-2.0).

Each block encloses both integer endpoints of every step using the two
quadratic bounds for the exponential. If the common bounds are too wide,
the checker splits the block and checks both halves. -/

noncomputable section
namespace QuadAP.Power
open Ap2PowWalk
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowLogShort Ap2PowBoxes Ap2PowEdges Ap2PowNode
open Ap2PowDensity Ap2PowLong Ap2PowSharpLong Ap2PowEndpointRank Ap2PowShortInt
open Ap2PowCenter Ap2PowRegisters Ap2PowResolvedCoarse Ap2PowGrid Ap2PowWheelData
open Ap2PowTiles Ap2PowTilesChecked Ap2PowHistBank Ap2PowHistTile Ap2PowHistLanes
open Ap2PowGroupFFT Ap2PowScalarChain Ap2PowCoordEngine Ap2PowMomentEngine Ap2PowAtomTuples
open scoped ArithmeticFunction.Moebius

def WordsOK (k b : ℕ) (words : List (ℕ × ℕ)) : Prop :=
  ∀ u < 2 * 2 ^ k, ∀ m < QuadAP.NGrid k b,
    ((lane 240 m (words.getD u (0, 0)).1 : ℤ) - 2 ^ 239 =
      (2 ^ k : ℤ) * (QuadAP.strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k b + QuadAP.ws k b * m)).lo) ∧
    ((lane 240 m (words.getD u (0, 0)).2 : ℤ) - 2 ^ 239 =
      (2 ^ k : ℤ) * (QuadAP.strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k b + QuadAP.ws k b * m)).hi)

def WalkSpan (k b i0 i1 : ℕ) : Prop :=
  ∀ u < 2 * 2 ^ k, ∀ n : ℕ,
    max 90000000000 (edge (2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * i0))) ≤ n →
    n < edge (2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * i1)) →
    |psi (4 * 2 ^ k) ((oddResidues k).getD u 0) n - (n : ℝ) / ((4 * 2 ^ k).totient : ℝ)| ≤
      4 * Real.sqrt (n : ℝ)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 65536 in
private def wm1 : {w : WideMasks // w = mkWideMasks 1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 65536 in
private def wm2 : {w : WideMasks // w = mkWideMasks 2} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 65536 in
private def wm4 : {w : WideMasks // w = mkWideMasks 4} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 65536 in
private def wm8 : {w : WideMasks // w = mkWideMasks 8} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 65536 in
private def wm16 : {w : WideMasks // w = mkWideMasks 16} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 65536 in
private def wm32 : {w : WideMasks // w = mkWideMasks 32} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 65536 in
private def wm64 : {w : WideMasks // w = mkWideMasks 64} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl


private def maskAt (len : ℕ) : {w : WideMasks // w = mkWideMasks len} :=
  match len with
  | 1 => wm1
  | 2 => wm2
  | 4 => wm4
  | 8 => wm8
  | 16 => wm16
  | 32 => wm32
  | 64 => wm64
  | 128 => wm128
  | 256 => wm256
  | 512 => wm512
  | L => ⟨mkWideMasks L, rfl⟩

private def blockOpt (kc : KConsts) (maxLen j0Start i0 len : ℕ)
    (wsL : List (ℕ × ℕ)) (st : WalkState) (rf : RegFast) : Option (WalkState × RegFast) :=
  if Nat.ble 1 len && Nat.ble len maxLen && Nat.ble len 1024 then
    checkBlock lowerTree32.1 kc (maskAt len).1 j0Start i0 len wsL st rf
  else none

private def walk (kc : KConsts) (maxLen j0Start : ℕ) :
    ℕ → ℕ → ℕ → List (ℕ × ℕ) → WalkState → RegFast → Option (WalkState × RegFast)
  | 0, _, _, _, _, _ => none
  | fuel + 1, i0, len, wsL, st, rf =>
    match blockOpt kc maxLen j0Start i0 len wsL st rf with
    | some t => some t
    | none =>
      if Nat.ble 2 len then
        let m1 := Nat.shiftRight len 1
        let m2 := Nat.sub len m1
        let mask1 := Nat.sub (Nat.shiftLeft 1 (Nat.mul 240 (Nat.add m1 1))) 1
        let sh := Nat.mul 240 m1
        match walk kc maxLen j0Start fuel i0 m1 (splitLeft mask1 wsL) st rf with
        | none => none
        | some (st1, rf1) =>
          walk kc maxLen j0Start fuel (Nat.add i0 m1) m2 (splitRight sh wsL) st1 rf1
      else none

def checkChunk (k b i0 len maxLen : ℕ) (words : List (ℕ × ℕ)) : Bool :=
  let kc := QuadAP.kConstsOf k b
  let rf := QuadAP.rf0Of k b
  let j0Start := Nat.mul (Nat.shiftLeft 1 k) (QuadAP.JStart k b)
  let wsSlice := splitLeft (Nat.sub (Nat.shiftLeft 1 (Nat.mul 240 (Nat.add len 1))) 1) (splitRight (Nat.mul 240 i0) words)
  decide (k ≤ 4 ∧ b ≤ 1 ∧ i0 + len ≤ QuadAP.NGrid k b - 1 ∧ words.length = 2 * 2 ^ k) &&
  (walk kc maxLen j0Start 20 i0 len wsSlice initWalkState rf).isSome

private theorem mask_sound {L : ℕ} (hL : 0 < L) (hL1024 : L ≤ 1024) {wm : WideMasks}
    (hwm : wm = mkWideMasks L) :
    0 < wm.L ∧
    wm.ones = Ap2PowMomentLaw.packed 240 wm.L (fun _ => 1) ∧
    wm.ramp = Ap2PowMomentLaw.packed 240 wm.L (fun m => m) ∧
    wm.quad = Ap2PowMomentLaw.packed 240 wm.L (fun m => m * m) ∧
    wm.biasShift = Ap2PowMomentLaw.packed 240 wm.L (fun _ => 1) * (2 ^ 239 - 2 ^ 200) ∧
    wm.gMask = Nat.shiftLeft (Ap2PowMomentLaw.packed 240 wm.L (fun _ => 1)) 239 ∧
    wm.topMask = Ap2PowMomentLaw.packed 240 wm.L (fun _ => 1) * (((1 <<< 39) - 1) <<< 201) ∧
    wm.mL = (1 <<< (240 * wm.L)) - 1 := by
  have hwm_L : wm.L = L := by rw [hwm]; rfl
  have hwm_L_pos : 0 < wm.L := hwm_L ▸ hL
  have ho : onesFuel 240 10 L = Ap2PowMomentLaw.packed 240 L (fun _ => 1) := onesFuel_eq 240 10 L (by omega)
  have hwm_ones : wm.ones = Ap2PowMomentLaw.packed 240 wm.L (fun _ => 1) := by
    rw [hwm_L, hwm]; dsimp only [mkWideMasks]; exact ho
  have hwm_ramp : wm.ramp = Ap2PowMomentLaw.packed 240 wm.L (fun m => m) := by
    rw [hwm_L, hwm]; dsimp only [mkWideMasks]; exact rampFuel_eq 240 le_rfl L
  have hwm_quad : wm.quad = Ap2PowMomentLaw.packed 240 wm.L (fun m => m * m) := by
    rw [hwm_L, hwm]; dsimp only [mkWideMasks]; exact quadFuel_eq 240 le_rfl L
  have hwm_bias : wm.biasShift = Ap2PowMomentLaw.packed 240 wm.L (fun _ => 1) * (2 ^ 239 - 2 ^ 200) := by
    rw [hwm_L, hwm]; dsimp only [mkWideMasks]; rw [ho, nat_mul_eq]
    exact congrArg (Ap2PowMomentLaw.packed 240 L (fun _ => 1) * ·)
      (by decide : Nat.sub (Nat.shiftLeft 1 239) (Nat.shiftLeft 1 200) = 2 ^ 239 - 2 ^ 200)
  have hwm_gMask : wm.gMask = Nat.shiftLeft (Ap2PowMomentLaw.packed 240 wm.L (fun _ => 1)) 239 := by
    rw [hwm_L, hwm]; dsimp only [mkWideMasks]; rw [ho]
  have htop_const : Nat.sub (Nat.shiftLeft 1 240) (Nat.shiftLeft 1 201) = ((1 <<< 39) - 1) <<< 201 := by decide
  have hwm_top : wm.topMask = Ap2PowMomentLaw.packed 240 wm.L (fun _ => 1) * (((1 <<< 39) - 1) <<< 201) := by
    rw [hwm_L, hwm]; dsimp only [mkWideMasks]; rw [ho, htop_const, nat_mul_eq]
  have hwm_mL : wm.mL = (1 <<< (240 * wm.L)) - 1 := by
    rw [hwm_L, hwm]; dsimp only [mkWideMasks]; rfl
  exact ⟨hwm_L_pos, hwm_ones, hwm_ramp, hwm_quad, hwm_bias, hwm_gMask, hwm_top, hwm_mL⟩

set_option maxHeartbeats 1600000 in
private theorem walk_sound {k b : ℕ} (hk : k ≤ 4) (maxLen : ℕ) :
    ∀ (fuel len i0 : ℕ) (wsL : List (ℕ × ℕ)) (st : WalkState) (rf : RegFast) (stEnd : WalkState) (rfEnd : RegFast),
      wsL.length = 2 * 2 ^ k →
      WalkInv st →
      rf = mkRegFast (QuadAP.mkKConsts k b).h840 (QuadAP.mkKConsts k b).f840d (QuadAP.mkKConsts k b).f840_11 st.reg →
      (∀ u < 2 * 2 ^ k, ∀ m ≤ len,
        ((lane 240 m (wsL.getD u (0, 0)).1 : ℤ) - 2 ^ 239 =
          (2 ^ k : ℤ) * (QuadAP.strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m))).lo) ∧
        ((lane 240 m (wsL.getD u (0, 0)).2 : ℤ) - 2 ^ 239 =
          (2 ^ k : ℤ) * (QuadAP.strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m))).hi)) →
      walk (QuadAP.mkKConsts k b) maxLen (2 ^ k * QuadAP.JStart k b) fuel i0 len wsL st rf = some (stEnd, rfEnd) →
      WalkInv stEnd ∧ rfEnd = mkRegFast (QuadAP.mkKConsts k b).h840 (QuadAP.mkKConsts k b).f840d (QuadAP.mkKConsts k b).f840_11 stEnd.reg ∧
      WalkSpan k b i0 (i0 + len) := by
  intro fuel
  induction fuel with
  | zero =>
    intro len i0 wsL st rf stEnd rfEnd hlen hinv hrf hwords hchk
    simp [walk] at hchk
  | succ fuel ih =>
    intro len i0 wsL st rf stEnd rfEnd hlen hinv hrf hwords hchk
    rw [walk] at hchk
    cases hopt : blockOpt (QuadAP.mkKConsts k b) maxLen (2 ^ k * QuadAP.JStart k b)
        i0 len wsL st rf with
    | some t =>
      rw [hopt] at hchk
      have ht : t = (stEnd, rfEnd) := Option.some.inj hchk
      subst t
      unfold blockOpt at hopt
      split_ifs at hopt with hcond
      · simp only [Bool.and_eq_true, Nat.ble_eq] at hcond
        obtain ⟨hl, ho, hr, hq, hb, hg, ht, hm⟩ := mask_sound hcond.1.1 hcond.2 (maskAt len).2
        exact checkBlock_sound (b := b) hk _ i0 len hcond.1.1 hl ho hr hq hb hg ht hm
          wsL st rf stEnd rfEnd hlen hinv hrf hwords hopt
    | none =>
      rw [hopt] at hchk
      dsimp only at hchk
      split_ifs at hchk with h2
      · set m1 := Nat.shiftRight len 1
        set m2 := Nat.sub len m1
        set mask1 := Nat.sub (Nat.shiftLeft 1 (Nat.mul 240 (Nat.add m1 1))) 1
        set sh := Nat.mul 240 m1
        have hm1_le : m1 ≤ len := by
          change len >>> 1 ≤ len
          rw [Nat.shiftRight_eq_div_pow]
          exact Nat.div_le_self len 2
        have hm2_eq : m2 = len - m1 := nat_sub_eq len m1
        have hsplitLeft_eq : ∀ xs, splitLeft mask1 xs = xs.map (fun p => (p.1 &&& mask1, p.2 &&& mask1)) := by
          intro xs; induction xs with | nil => rfl | cons hd tl ihs => rcases hd with ⟨a, b⟩; simp [splitLeft, ihs]
        have hsplitRight_eq : ∀ xs, splitRight sh xs = xs.map (fun p => (p.1 >>> sh, p.2 >>> sh)) := by
          intro xs; induction xs with | nil => rfl | cons hd tl ihs => rcases hd with ⟨a, b⟩; simp [splitRight, ihs]
        set wsLeft := splitLeft mask1 wsL
        set wsRight := splitRight sh wsL
        cases hL : walk (QuadAP.mkKConsts k b) maxLen (2 ^ k * QuadAP.JStart k b) fuel i0 m1 wsLeft st rf with
        | none => rw [hL] at hchk; contradiction
        | some tup1 =>
          rcases tup1 with ⟨st1, rf1⟩
          rw [hL] at hchk
          have hlenL : wsLeft.length = 2 * 2 ^ k := by dsimp [wsLeft]; rw [hsplitLeft_eq]; simp [hlen]
          have hlenR : wsRight.length = 2 * 2 ^ k := by dsimp [wsRight]; rw [hsplitRight_eq]; simp [hlen]
          have hwordsL : ∀ u < 2 * 2 ^ k, ∀ m ≤ m1,
              ((lane 240 m (wsLeft.getD u (0, 0)).1 : ℤ) - 2 ^ 239 =
                (2 ^ k : ℤ) * (QuadAP.strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m))).lo) ∧
              ((lane 240 m (wsLeft.getD u (0, 0)).2 : ℤ) - 2 ^ 239 =
                (2 ^ k : ℤ) * (QuadAP.strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m))).hi) := by
            intro u hu m hm
            have hu_len : u < wsL.length := hlen.symm ▸ hu
            have hgetL : wsLeft.getD u (0, 0) = ((wsL.getD u (0, 0)).1 &&& mask1, (wsL.getD u (0, 0)).2 &&& mask1) := by
              dsimp [wsLeft]; rw [hsplitLeft_eq]
              simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hu_len]
            rw [hgetL]; dsimp only [mask1]
            simp only [nat_sub_eq, nat_shl_eq, nat_mul_eq, nat_add_eq]
            rw [lane_and_mask (by omega : m < m1 + 1), lane_and_mask (by omega : m < m1 + 1)]
            exact hwords u hu m (hm.trans hm1_le)
          have hwordsR : ∀ u < 2 * 2 ^ k, ∀ m ≤ m2,
              ((lane 240 m (wsRight.getD u (0, 0)).1 : ℤ) - 2 ^ 239 =
                (2 ^ k : ℤ) * (QuadAP.strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m1 + m))).lo) ∧
              ((lane 240 m (wsRight.getD u (0, 0)).2 : ℤ) - 2 ^ 239 =
                (2 ^ k : ℤ) * (QuadAP.strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m1 + m))).hi) := by
            intro u hu m hm
            have hu_len : u < wsL.length := hlen.symm ▸ hu
            have hgetR : wsRight.getD u (0, 0) = ((wsL.getD u (0, 0)).1 >>> sh, (wsL.getD u (0, 0)).2 >>> sh) := by
              dsimp [wsRight]; rw [hsplitRight_eq]
              simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hu_len]
            rw [hgetR]; dsimp only [sh]
            simp only [nat_mul_eq]
            rw [lane_shiftRight, lane_shiftRight]
            have hw := hwords u hu (m1 + m) (by rw [hm2_eq] at hm; omega)
            simpa only [Nat.add_assoc] using hw
          have resL := ih m1 i0 wsLeft st rf st1 rf1 hlenL hinv hrf hwordsL hL
          have hchkR : walk (QuadAP.mkKConsts k b) maxLen (2 ^ k * QuadAP.JStart k b) fuel (i0 + m1) m2 wsRight st1 rf1 = some (stEnd, rfEnd) := by
            simpa only [nat_add_eq] using hchk
          have resR := ih m2 (i0 + m1) wsRight st1 rf1 stEnd rfEnd hlenR resL.1 resL.2.1 hwordsR hchkR
          refine ⟨resR.1, resR.2.1, fun u hu n hn_lo hn_hi => ?_⟩
          by_cases hmid : n < edge (2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m1)))
          · exact resL.2.2 u hu n hn_lo hmid
          · have hn_loR : max 90000000000 (edge (2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m1)))) ≤ n :=
              max_le ((le_max_left _ _).trans hn_lo) (Nat.le_of_not_lt hmid)
            have hn_hiR : n < edge (2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m1 + m2))) := by
              have heq : i0 + m1 + m2 = i0 + len := by rw [hm2_eq]; omega
              simpa only [heq] using hn_hi
            exact resR.2.2 u hu n hn_loR hn_hiR


theorem chunk_sound {k b i0 len maxLen : ℕ} {words : List (ℕ × ℕ)}
    (hw : WordsOK k b words) (hchk : checkChunk k b i0 len maxLen words = true) :
    WalkSpan k b i0 (i0 + len) := by
  unfold checkChunk at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hchk
  rcases hchk with ⟨⟨hk, hb, hi0_len, hlen⟩, ⟨⟨stEnd, rfEnd⟩, hrange⟩⟩
  have hkc_eq := QuadAP.kConstsOf_eq hk hb
  have hrf_eq := QuadAP.rf0Of_eq hk hb
  rw [hkc_eq] at hrf_eq
  rw [hkc_eq, nat_mul_eq, nat_shl_eq, Nat.one_shiftLeft] at hrange
  set maskC := (1 <<< (240 * (len + 1))) - 1
  set shC := 240 * i0
  set wsSlice := splitLeft maskC (splitRight shC words)
  have hslice_eq : splitLeft (Nat.sub (Nat.shiftLeft 1 (Nat.mul 240 (Nat.add len 1))) 1)
      (splitRight (Nat.mul 240 i0) words) = wsSlice := by
    simp only [nat_sub_eq, nat_shl_eq, nat_mul_eq, nat_add_eq]; rfl
  rw [hslice_eq] at hrange
  have hsplitLeft_eq : ∀ xs, splitLeft maskC xs = xs.map (fun p => (p.1 &&& maskC, p.2 &&& maskC)) := by
    intro xs; induction xs with | nil => rfl | cons hd tl ihs => rcases hd with ⟨a, b⟩; simp [splitLeft, ihs]
  have hsplitRight_eq : ∀ xs, splitRight shC xs = xs.map (fun p => (p.1 >>> shC, p.2 >>> shC)) := by
    intro xs; induction xs with | nil => rfl | cons hd tl ihs => rcases hd with ⟨a, b⟩; simp [splitRight, ihs]
  have hlenS : wsSlice.length = 2 * 2 ^ k := by
    dsimp [wsSlice]; rw [hsplitLeft_eq, hsplitRight_eq]; simp [hlen]
  have hN_pos : 0 < QuadAP.NGrid k b := Nat.succ_pos _
  have hwordsS : ∀ u < 2 * 2 ^ k, ∀ m ≤ len,
      ((lane 240 m (wsSlice.getD u (0, 0)).1 : ℤ) - 2 ^ 239 =
        (2 ^ k : ℤ) * (QuadAP.strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m))).lo) ∧
      ((lane 240 m (wsSlice.getD u (0, 0)).2 : ℤ) - 2 ^ 239 =
        (2 ^ k : ℤ) * (QuadAP.strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m))).hi) := by
    intro u hu m hm
    have hu_len : u < words.length := hlen.symm ▸ hu
    have hgetS : wsSlice.getD u (0, 0) = (((words.getD u (0, 0)).1 >>> shC) &&& maskC, ((words.getD u (0, 0)).2 >>> shC) &&& maskC) := by
      dsimp [wsSlice]; rw [hsplitLeft_eq, hsplitRight_eq]
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hu_len]
    rw [hgetS]; dsimp only [maskC, shC]
    rw [lane_and_mask (by omega : m < len + 1), lane_and_mask (by omega : m < len + 1),
      lane_shiftRight, lane_shiftRight]
    exact hw u hu (i0 + m) (by omega)
  exact (walk_sound (b := b) hk maxLen 20 len i0 wsSlice initWalkState (QuadAP.rf0Of k b)
    stEnd rfEnd hlenS initWalkState_inv hrf_eq hwordsS hrange).2.2

theorem join {k b i0 i1 i2 : ℕ} (h1 : WalkSpan k b i0 i1)
    (h2 : WalkSpan k b i1 i2) : WalkSpan k b i0 i2 := by
  intro u hu n hn_lo hn_hi
  by_cases hmid : n < edge (2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * i1))
  · exact h1 u hu n hn_lo hmid
  · exact h2 u hu n (max_le ((le_max_left _ _).trans hn_lo) (Nat.le_of_not_lt hmid)) hn_hi


private theorem grid_min : edge 106235136 ≤ 10^11 := by
  rw [← edgeFast_eq]
  decide +kernel

private theorem grid_max : 10^12 < edge 115892992 := by
  rw [← edgeFast_eq]
  decide +kernel

def PowResult (q : ℕ) : Prop :=
  ∀ a n : ℕ, a < q → a.Coprime q → 10^11 ≤ n → n ≤ 10^12 →
    |∑ m ∈ Finset.range (n+1) with m % q = a % q, ArithmeticFunction.vonMangoldt m -
      (n : ℝ) / (q.totient : ℝ)| ≤ 4 * Real.sqrt (n : ℝ) + Real.log (n : ℝ)

theorem full {k : ℕ} (hk : k ≤ 4)
    (hs : WalkSpan k 0 0 (QuadAP.NGrid k 0 - 1))
    (ht : WalkSpan k 1 0 (QuadAP.NGrid k 1 - 1)) : PowResult (4 * 2 ^ k) := by
  have hc : 2 ^ k * QuadAP.JStart k 0 = 106235136 ∧
      QuadAP.JEnd k 0 = QuadAP.JStart k 1 ∧ 2 ^ k * QuadAP.JEnd k 1 = 115892992 := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> decide
  intro a n ha hcop hn hx
  have ha_mem : a ∈ oddResidues k := by
    have hcov := of_decide_eq_true (List.all_eq_true.mp (oddResidues_cover_ok k hk) a (List.mem_range.mpr ha))
    have hcont : (oddResidues k).contains a = true := by
      rcases Bool.or_eq_true_iff.mp hcov with hnc | hcon
      · exfalso; simp [hcop] at hnc
      · exact hcon
    exact List.mem_of_elem_eq_true hcont
  obtain ⟨u, hu_len, hu_eq⟩ := List.mem_iff_getElem.mp ha_mem
  have hu : u < 2 * 2 ^ k := by rwa [oddResidues_len hk] at hu_len
  have hu_get : (oddResidues k).getD u 0 = a := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_len, hu_eq]
  have h90 : 90000000000 ≤ n := by omega
  have hpsi :
      |psi (4 * 2 ^ k) ((oddResidues k).getD u 0) n - (n : ℝ) / ((4 * 2 ^ k).totient : ℝ)| ≤
        4 * Real.sqrt (n : ℝ) := by
    by_cases hmid : n < edge (2 ^ k * QuadAP.JStart k 1)
    · refine hs u hu n (max_le h90 ?_) ?_
      · rw [Nat.mul_zero, Nat.add_zero, hc.1]
        exact grid_min.trans hn
      · change n < edge (2 ^ k * QuadAP.JEnd k 0)
        rwa [hc.2.1]
    · refine ht u hu n (max_le h90 ?_) ?_
      · rw [Nat.mul_zero, Nat.add_zero]
        exact Nat.le_of_not_lt hmid
      · change n < edge (2 ^ k * QuadAP.JEnd k 1)
        rw [hc.2.2]
        exact hx.trans_lt grid_max
  rw [hu_get] at hpsi
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact hpsi.trans (le_add_of_nonneg_right (Real.log_nonneg hn'))

end QuadAP.Power
end

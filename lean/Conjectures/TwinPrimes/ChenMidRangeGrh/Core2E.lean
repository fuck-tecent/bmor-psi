import Conjectures.TwinPrimes.ChenMidRangeGrh.Core2D

namespace MidZoneSwarDp
open Real Finset
open ChenMidRange ChenMidRange.OrdinaryRows ChenSections.UpperSupportProof
open SwitchedFold19Proto SwitchedHead19TableProto
private theorem swarMDStepFast_mod (K mT mF dT dF j : ℕ) :
    ∀ (cs : List ℕ) (r aMT aMF aDT aDF bMT bMF bDT bDF : ℕ),
      aMT % 2 ^ ((K + 1) * 128) = bMT % 2 ^ ((K + 1) * 128) →
      aMF % 2 ^ ((K + 1) * 128) = bMF % 2 ^ ((K + 1) * 128) →
      aDT % 2 ^ ((K + 1) * 128) = bDT % 2 ^ ((K + 1) * 128) →
      aDF % 2 ^ ((K + 1) * 128) = bDF % 2 ^ ((K + 1) * 128) →
      let resF := swarMDStepFast K (B ^ (K + 1) - 1) mT mF dT dF j r cs aMT aMF aDT aDF
      let resO := swarMDStepLoop K (B ^ (K + 1) - 1) mT mF dT dF j r cs bMT bMF bDT bDF
      resF.1 % 2 ^ ((K + 1) * 128) = resO.1 % 2 ^ ((K + 1) * 128) ∧
      resF.2.1 % 2 ^ ((K + 1) * 128) = resO.2.1 % 2 ^ ((K + 1) * 128) ∧
      resF.2.2.1 % 2 ^ ((K + 1) * 128) = resO.2.2.1 % 2 ^ ((K + 1) * 128) ∧
      resF.2.2.2 % 2 ^ ((K + 1) * 128) = resO.2.2.2 % 2 ^ ((K + 1) * 128) := by
  intro cs
  induction cs with
  | nil =>
    intro r aMT aMF aDT aDF bMT bMF bDT bDF h1 h2 h3 h4
    dsimp only [swarMDStepFast, swarMDStepLoop]
    simp only [land_maskAll_eq_mod, Nat.mod_mod, h1, h2, h3, h4, and_self]
  | cons c rest ih =>
    intro r aMT aMF aDT aDF bMT bMF bDT bDF h1 h2 h3 h4
    cases c with
    | zero =>
      cases r with
      | zero => exact ih 1 aMT aMF aDT aDF bMT bMF bDT bDF h1 h2 h3 h4
      | succ rm => exact ih (rm + 2) aMT aMF aDT aDF bMT bMF bDT bDF h1 h2 h3 h4
    | succ cm =>
      have hc0 : ((cm + 1 == 0) : Bool) = false := by simp
      cases r with
      | zero =>
        dsimp only [swarMDStepFast, swarMDStepLoop]
        rw [hc0]; simp only [Bool.false_eq_true, ↓reduceIte, binReqU, binNextU, Nat.zero_mul,
          Nat.sub_zero, Nat.zero_le, Nat.shiftRight_zero, Nat.shiftLeft_zero, zero_mul, add_zero]
        exact ih 1 _ _ _ _ _ _ _ _
          (add_land_mod K _ _ _ h1) (add_land_mod K _ _ _ h2)
          (add_land_mod K _ _ _ h3) (add_land_mod K _ _ _ h4)
      | succ rm =>
        dsimp only [swarMDStepFast, swarMDStepLoop]
        rw [hc0]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hr1 : Nat.add rm 1 = rm + 1 := rfl
        have hrj : Nat.mul (rm + 1) j = (rm + 1) * j := rfl
        have hr2 : Nat.add (rm + 1) 1 = rm + 1 + 1 := rfl
        have hc1 : Nat.add cm 1 = cm + 1 := rfl
        simp only [hr1, hrj, hr2, hc1]
        rw [odd_mux_T (rm + 1) mT mF, odd_mux_T (rm + 1) dT dF, odd_mux_F (rm + 1) mT mF, odd_mux_F (rm + 1) dT dF]
        have hT := swarMDLane_mod K ((rm + 1) * j) (cm + 1)
          (if binNextU true (rm + 1) then mT else mF) (if binNextU true (rm + 1) then dT else dF)
          (binReqU true j (rm + 1)) aMT aDT bMT bDT h1 h3
        have hF := swarMDLane_mod K ((rm + 1) * j) (cm + 1)
          (if binNextU false (rm + 1) then mT else mF) (if binNextU false (rm + 1) then dT else dF)
          (binReqU false j (rm + 1)) aMF aDF bMF bDF h2 h4
        rcases hpT : swarMDLane K (B ^ (K + 1) - 1) ((rm + 1) * j) (cm + 1)
            (if binNextU true (rm + 1) then mT else mF) (if binNextU true (rm + 1) then dT else dF)
            (binReqU true j (rm + 1)) aMT aDT with ⟨aMT', aDT'⟩
        rcases hpF : swarMDLane K (B ^ (K + 1) - 1) ((rm + 1) * j) (cm + 1)
            (if binNextU false (rm + 1) then mT else mF) (if binNextU false (rm + 1) then dT else dF)
            (binReqU false j (rm + 1)) aMF aDF with ⟨aMF', aDF'⟩
        rw [hpT] at hT; rw [hpF] at hF; dsimp only at hT hF ⊢
        exact ih (rm + 1 + 1) aMT' aMF' aDT' aDF' _ _ _ _ hT.1 hF.1 hT.2 hF.2
theorem runMDStreamFast_eq {M : SwarMDMasks} (hM : M.Valid) :
    ∀ (steps : List (SwarMDSpec × List MDQuery)) (mT mF dT dF : ℕ),
      runMDStreamFast M steps mT mF dT dF = runMDStream M steps mT mF dT dF := by
  intro steps
  induction steps with
  | nil => intro _ _ _ _; rfl
  | cons hd tl ih =>
    intro mT mF dT dF
    rcases hd with ⟨sp, qs⟩
    unfold runMDStreamFast runMDStream; dsimp only
    by_cases hbad : (!((0 < sp.j) && (sp.coeffs.length == sp.rCap + 1) && (sp.tailC < 18446744073709551616) && coeffsOk sp.coeffs 0)) = true
    · rw [if_pos hbad, if_pos hbad]
    · rw [if_neg hbad, if_neg hbad]
      have hmod := swarMDStepFast_mod M.K mT mF dT dF sp.j sp.coeffs 0 0 0 0 0 0 0 0 0 rfl rfl rfl rfl
      rw [← hM.2.2.2.2.2.2.1] at hmod
      rcases h1 : swarMDStepFast M.K M.maskAll mT mF dT dF sp.j 0 sp.coeffs 0 0 0 0 with ⟨a1, a2, a3, a4⟩
      rcases h2 : swarMDStepLoop M.K M.maskAll mT mF dT dF sp.j 0 sp.coeffs 0 0 0 0 with ⟨b1, b2, b3, b4⟩
      rw [h1, h2] at hmod; dsimp only at hmod ⊢
      have hK := hM.2.2.2.2.2.1
      rw [swarDivCeil_mod_eq_raw M.K M.maskLow M.maskKeep M.maskAll hK hmod.1,
          swarDivCeil_mod_eq_raw M.K M.maskLow M.maskKeep M.maskAll hK hmod.2.1,
          swarDivCeil_mod_eq_raw M.K M.maskLow M.maskKeep M.maskAll hK hmod.2.2.1,
          swarDivCeil_mod_eq_raw M.K M.maskLow M.maskKeep M.maskAll hK hmod.2.2.2]
      by_cases hok : ((Nat.land (swarDivCeil M.maskLow M.maskKeep M.maskAll b1 + tailMask M.K M.maskOnes ((sp.rCap + 1) * sp.j) ((sp.tailC * (1 <<< M.limMPow) + S_TAIL - 1) >>> 64)) M.maskLimM == 0) &&
          (Nat.land (swarDivCeil M.maskLow M.maskKeep M.maskAll b2 + tailMask M.K M.maskOnes ((sp.rCap + 1) * sp.j) ((sp.tailC * (1 <<< M.limMPow) + S_TAIL - 1) >>> 64)) M.maskLimM == 0) &&
          (Nat.land (swarDivCeil M.maskLow M.maskKeep M.maskAll b3 + tailMask M.K M.maskOnes ((sp.rCap + 1) * sp.j) ((sp.tailC * ((1 <<< M.limDPow) + M.K * (1 <<< M.limMPow)) + S_TAIL - 1) >>> 64)) M.maskLimD == 0) &&
          (Nat.land (swarDivCeil M.maskLow M.maskKeep M.maskAll b4 + tailMask M.K M.maskOnes ((sp.rCap + 1) * sp.j) ((sp.tailC * ((1 <<< M.limDPow) + M.K * (1 <<< M.limMPow)) + S_TAIL - 1) >>> 64)) M.maskLimD == 0) &&
          checkMDQueries
            (swarDivCeil M.maskLow M.maskKeep M.maskAll b1 + tailMask M.K M.maskOnes ((sp.rCap + 1) * sp.j) ((sp.tailC * (1 <<< M.limMPow) + S_TAIL - 1) >>> 64))
            (swarDivCeil M.maskLow M.maskKeep M.maskAll b2 + tailMask M.K M.maskOnes ((sp.rCap + 1) * sp.j) ((sp.tailC * (1 <<< M.limMPow) + S_TAIL - 1) >>> 64))
            (swarDivCeil M.maskLow M.maskKeep M.maskAll b3 + tailMask M.K M.maskOnes ((sp.rCap + 1) * sp.j) ((sp.tailC * ((1 <<< M.limDPow) + M.K * (1 <<< M.limMPow)) + S_TAIL - 1) >>> 64))
            (swarDivCeil M.maskLow M.maskKeep M.maskAll b4 + tailMask M.K M.maskOnes ((sp.rCap + 1) * sp.j) ((sp.tailC * ((1 <<< M.limDPow) + M.K * (1 <<< M.limMPow)) + S_TAIL - 1) >>> 64)) qs) = true
      · rw [if_pos hok, if_pos hok]; exact ih _ _ _ _
      · rw [if_neg hok, if_neg hok]
def SwarGapMasks.Valid (M : SwarGapMasks) : Prop :=
  32 ≤ M.limGPow ∧ M.limGPow ≤ 64 ∧ M.K < 2 ^ 12 ∧
  M.maskOnes = mkOnes M.K ∧
  M.maskLow = mkMask M.K (S - 1) ∧
  M.maskKeep = mkMask M.K KEEP_MASK ∧
  M.maskAll = B ^ (M.K + 1) - 1 ∧
  M.maskLimG = mkMask M.K (guardSlot M.limGPow)
theorem mkSwarGapMasks_valid {K limGPow : ℕ}
    (hG1 : 32 ≤ limGPow) (hG2 : limGPow ≤ 64) (hK : K < 2 ^ 12) :
    (mkSwarGapMasks K limGPow).Valid := by
  refine ⟨hG1, hG2, hK, rfl, (mkMask_eq_mul_ones K _).symm, (mkMask_eq_mul_ones K _).symm, ?_,
    (mkMask_eq_mul_ones K _).symm⟩
  dsimp [mkSwarGapMasks]
  rw [shiftLeft_128_eq_mul_B_pow, one_mul]
def swarGapStepLoop (K maskOnes maskAll gU gL j : ℕ) :
    ℕ → List ℕ → ℕ → ℕ → (ℕ × ℕ)
  | _, [], aU, aL => (aU, aL)
  | r, c :: rest, aU, aL =>
    if c == 0 then swarGapStepLoop K maskOnes maskAll gU gL j (r + 1) rest aU aL
    else
      let rj := r * j
      let reqT := binReqU true j r
      let reqF := binReqU false j r
      let uT := binNextU true r
      let uF := binNextU false r
      let srcT := if uT then gU else gL
      let srcF := if uF then gU else gL
      let pU := if reqT ≤ K then
        Nat.land ((c * (srcT >>> ((reqT - rj) * 128))) <<< (reqT * 128)) maskAll else 0
      let pL := if reqF ≤ K then
        Nat.land ((c * (srcF >>> ((reqF - rj) * 128))) <<< (reqF * 128)) maskAll else 0
      let rU := if Nat.mod r 2 == 1 then
        rangeMask K maskOnes (gapRejLo true j r) reqT (c * S) else 0
      let rL := if (2 ≤ r) && (Nat.mod r 2 == 0) then
        rangeMask K maskOnes (gapRejLo false j r) reqF (c * S) else 0
      swarGapStepLoop K maskOnes maskAll gU gL j (r + 1) rest (aU + pU + rU) (aL + pL + rL)
def runGapStream (M : SwarGapMasks) :
    List (SwarGapSpec × List GapQuery) → ℕ → ℕ → Bool
  | [], _, _ => true
  | (sp, qs) :: rest, gU, gL =>
    if !((0 < sp.j) && (sp.coeffs.length == sp.rCap + 1) && (sp.tailC < 18446744073709551616) && coeffsOk sp.coeffs 0) then
      false
    else
      let (rU, rL) := swarGapStepLoop M.K M.maskOnes M.maskAll gU gL sp.j 0 sp.coeffs 0 0
      let maxG := 1 <<< M.limGPow
      let tailG := (sp.tailC * maxG + S_TAIL - 1) >>> 64
      let skipTail := (sp.rCap + 1) * sp.j
      let tg := tailMask M.K M.maskOnes skipTail tailG
      let nU := swarDivCeil M.maskLow M.maskKeep M.maskAll rU + tg
      let nL := swarDivCeil M.maskLow M.maskKeep M.maskAll rL + tg
      if (Nat.land nU M.maskLimG == 0) && (Nat.land nL M.maskLimG == 0) &&
         checkGapQueries nU nL qs then
        runGapStream M rest nU nL
      else false
private theorem swarGapLane_mod (K rj c src req a b : ℕ)
    (hab : a % 2 ^ ((K + 1) * 128) = b % 2 ^ ((K + 1) * 128)) :
    (swarGapLane K (B ^ (K + 1) - 1) rj c src req a) % 2 ^ ((K + 1) * 128) =
      (b + if req ≤ K then Nat.land ((c * (src >>> ((req - rj) * 128))) <<< (req * 128)) (B ^ (K + 1) - 1) else 0) % 2 ^ ((K + 1) * 128) := by
  unfold swarGapLane
  by_cases hreq : req ≤ K
  · rw [Nat.ble_eq.mpr hreq, if_pos hreq]; dsimp only
    set sh := (req - rj) * 128
    set cap := (B ^ (K + 1) - 1) >>> (req * 128)
    have hsh : Nat.mul (Nat.sub req rj) 128 = sh := rfl
    have hshL : Nat.mul req 128 = req * 128 := rfl
    rw [hsh, hshL]
    have hmul := mul_land_cap_shiftLeft_mod K req c (src >>> sh) hreq
    cases hs : Nat.land (src >>> sh) cap with
    | zero =>
      dsimp only
      have h0 : (0 : ℕ) % 2 ^ ((K + 1) * 128) = ((c * (src >>> sh)) <<< (req * 128)) % 2 ^ ((K + 1) * 128) := by
        rw [← hmul, hs, mul_zero, Nat.zero_shiftLeft]
      rw [← Nat.add_zero a]; exact add_land_mod_eq K a b 0 _ hab h0
    | succ sm =>
      dsimp only
      have h1 : ((c * (sm + 1)) <<< (req * 128)) % 2 ^ ((K + 1) * 128) =
          ((c * (src >>> sh)) <<< (req * 128)) % 2 ^ ((K + 1) * 128) := by
        rw [← hmul, hs]
      exact add_land_mod_eq K a b _ _ hab h1
  · have hbf : Nat.ble req K = false := by
      cases h : Nat.ble req K with
      | false => rfl
      | true => exact absurd (Nat.ble_eq.mp h) hreq
    rw [hbf, if_neg hreq]; simp [hab]
private theorem swarGapStepFast_mod (K maskOnes gU gL j : ℕ) :
    ∀ (cs : List ℕ) (r aU aL bU bL : ℕ),
      aU % 2 ^ ((K + 1) * 128) = bU % 2 ^ ((K + 1) * 128) →
      aL % 2 ^ ((K + 1) * 128) = bL % 2 ^ ((K + 1) * 128) →
      let resF := swarGapStepFast K maskOnes (B ^ (K + 1) - 1) gU gL j r cs aU aL
      let resO := swarGapStepLoop K maskOnes (B ^ (K + 1) - 1) gU gL j r cs bU bL
      resF.1 % 2 ^ ((K + 1) * 128) = resO.1 % 2 ^ ((K + 1) * 128) ∧
      resF.2 % 2 ^ ((K + 1) * 128) = resO.2 % 2 ^ ((K + 1) * 128) := by
  intro cs
  induction cs with
  | nil =>
    intro r aU aL bU bL h1 h2
    dsimp only [swarGapStepFast, swarGapStepLoop]
    simp only [land_maskAll_eq_mod, Nat.mod_mod, h1, h2, and_self]
  | cons c rest ih =>
    intro r aU aL bU bL h1 h2
    cases c with
    | zero =>
      cases r with
      | zero => exact ih 1 aU aL bU bL h1 h2
      | succ rm => exact ih (rm + 2) aU aL bU bL h1 h2
    | succ cm =>
      have hc0 : ((cm + 1 == 0) : Bool) = false := by simp
      cases r with
      | zero =>
        dsimp only [swarGapStepFast, swarGapStepLoop]
        rw [hc0]; simp only [Bool.false_eq_true, ↓reduceIte, binReqU, binNextU, Nat.zero_mul,
          Nat.sub_zero, Nat.zero_le, Nat.shiftRight_zero, Nat.shiftLeft_zero,
          beq_self_eq_true, Bool.and_true, decide_eq_true_eq]
        change let resF := swarGapStepFast K maskOnes (B ^ (K + 1) - 1) gU gL j 1 rest (aU + (cm + 1) * gU) (aL + (cm + 1) * gL)
               let resO := swarGapStepLoop K maskOnes (B ^ (K + 1) - 1) gU gL j 1 rest
                 (bU + Nat.land ((cm + 1) * gU) (B ^ (K + 1) - 1) + (if (0 == 1) = true then rangeMask K maskOnes (gapRejLo true j 0) 0 ((cm + 1) * S) else 0))
                 (bL + Nat.land ((cm + 1) * gL) (B ^ (K + 1) - 1) + (if (decide (2 ≤ 0)) = true then rangeMask K maskOnes (gapRejLo false j 0) 0 ((cm + 1) * S) else 0))
               resF.1 % 2 ^ ((K + 1) * 128) = resO.1 % 2 ^ ((K + 1) * 128) ∧ resF.2 % 2 ^ ((K + 1) * 128) = resO.2 % 2 ^ ((K + 1) * 128)
        simp only [show (0 == 1) = false by decide, show decide (2 ≤ 0) = false by decide,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih 1 _ _ _ _ (add_land_mod K _ _ _ h1) (add_land_mod K _ _ _ h2)
      | succ rm =>
        dsimp only [swarGapStepFast, swarGapStepLoop]
        rw [hc0]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hr1 : Nat.add rm 1 = rm + 1 := rfl
        have hrj : Nat.mul (rm + 1) j = (rm + 1) * j := rfl
        have hr2 : Nat.add (rm + 1) 1 = rm + 1 + 1 := rfl
        have hc1 : Nat.add cm 1 = cm + 1 := rfl
        simp only [hr1, hrj, hr2, hc1]
        rw [odd_mux_T (rm + 1) gU gL, odd_mux_F (rm + 1) gU gL]
        have hU1 := swarGapLane_mod K ((rm + 1) * j) (cm + 1)
          (if binNextU true (rm + 1) then gU else gL) (binReqU true j (rm + 1)) aU bU h1
        have hL1 := swarGapLane_mod K ((rm + 1) * j) (cm + 1)
          (if binNextU false (rm + 1) then gU else gL) (binReqU false j (rm + 1)) aL bL h2
        cases hodd : Nat.beq (Nat.mod (rm + 1) 2) 1 with
        | true =>
          have hmod1 : Nat.mod (rm + 1) 2 = 1 := Nat.eq_of_beq_eq_true hodd
          dsimp only
          have hbeq1 : (Nat.mod (rm + 1) 2 == 1) = true := by rw [hmod1]; rfl
          have hbeq0 : (Nat.mod (rm + 1) 2 == 0) = false := by rw [hmod1]; rfl
          rw [hbeq1, hbeq0]; simp only [↓reduceIte, Bool.and_false, Bool.false_eq_true, Nat.add_zero]
          exact ih (rm + 1 + 1) _ _ _ _
            (add_mod_right _ _ _ (rangeMask K maskOnes (gapRejLo true j (rm + 1)) (binReqU true j (rm + 1)) ((cm + 1) * S)) hU1) hL1
        | false =>
          have hlt2 : Nat.mod (rm + 1) 2 < 2 := Nat.mod_lt (rm + 1) (by decide)
          have hne1 : Nat.mod (rm + 1) 2 ≠ 1 := fun h => by
            have : Nat.beq (Nat.mod (rm + 1) 2) 1 = true := by rw [h]; rfl
            rw [this] at hodd; exact absurd hodd (by decide)
          have hmod0 : Nat.mod (rm + 1) 2 = 0 := by omega
          dsimp only
          have hbeq1 : (Nat.mod (rm + 1) 2 == 1) = false := by rw [hmod0]; rfl
          have hbeq0 : (Nat.mod (rm + 1) 2 == 0) = true := by rw [hmod0]; rfl
          rw [hbeq1, hbeq0]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Nat.add_zero]
          by_cases h2r : 2 ≤ rm + 1
          · rw [Nat.ble_eq.mpr h2r, decide_eq_true h2r]; simp only [↓reduceIte]
            exact ih (rm + 1 + 1) _ _ _ _ hU1
              (add_mod_right _ _ _ (rangeMask K maskOnes (gapRejLo false j (rm + 1)) (binReqU false j (rm + 1)) ((cm + 1) * S)) hL1)
          · have hbf : Nat.ble 2 (rm + 1) = false := by
              cases h : Nat.ble 2 (rm + 1) with
              | false => rfl
              | true => exact absurd (Nat.ble_eq.mp h) h2r
            rw [hbf, decide_eq_false h2r]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            exact ih (rm + 1 + 1) _ _ _ _ hU1 hL1
theorem runGapStreamFast_eq {M : SwarGapMasks} (hM : M.Valid) :
    ∀ (steps : List (SwarGapSpec × List GapQuery)) (gU gL : ℕ),
      runGapStreamFast M steps gU gL = runGapStream M steps gU gL := by
  intro steps
  induction steps with
  | nil => intro _ _; rfl
  | cons hd tl ih =>
    intro gU gL
    rcases hd with ⟨sp, qs⟩
    unfold runGapStreamFast runGapStream; dsimp only
    by_cases hbad : (!((0 < sp.j) && (sp.coeffs.length == sp.rCap + 1) && (sp.tailC < 18446744073709551616) && coeffsOk sp.coeffs 0)) = true
    · rw [if_pos hbad, if_pos hbad]
    · rw [if_neg hbad, if_neg hbad]
      have hmod := swarGapStepFast_mod M.K M.maskOnes gU gL sp.j sp.coeffs 0 0 0 0 0 rfl rfl
      rw [← hM.2.2.2.2.2.2.1] at hmod
      rcases h1 : swarGapStepFast M.K M.maskOnes M.maskAll gU gL sp.j 0 sp.coeffs 0 0 with ⟨a1, a2⟩
      rcases h2 : swarGapStepLoop M.K M.maskOnes M.maskAll gU gL sp.j 0 sp.coeffs 0 0 with ⟨b1, b2⟩
      rw [h1, h2] at hmod; dsimp only at hmod ⊢
      have hK := hM.2.2.2.2.2.1
      rw [swarDivCeil_mod_eq_raw M.K M.maskLow M.maskKeep M.maskAll hK hmod.1,
          swarDivCeil_mod_eq_raw M.K M.maskLow M.maskKeep M.maskAll hK hmod.2]
      by_cases hok : ((Nat.land (swarDivCeil M.maskLow M.maskKeep M.maskAll b1 + tailMask M.K M.maskOnes ((sp.rCap + 1) * sp.j) ((sp.tailC * (1 <<< M.limGPow) + S_TAIL - 1) >>> 64)) M.maskLimG == 0) &&
          (Nat.land (swarDivCeil M.maskLow M.maskKeep M.maskAll b2 + tailMask M.K M.maskOnes ((sp.rCap + 1) * sp.j) ((sp.tailC * (1 <<< M.limGPow) + S_TAIL - 1) >>> 64)) M.maskLimG == 0) &&
          checkGapQueries
            (swarDivCeil M.maskLow M.maskKeep M.maskAll b1 + tailMask M.K M.maskOnes ((sp.rCap + 1) * sp.j) ((sp.tailC * (1 <<< M.limGPow) + S_TAIL - 1) >>> 64))
            (swarDivCeil M.maskLow M.maskKeep M.maskAll b2 + tailMask M.K M.maskOnes ((sp.rCap + 1) * sp.j) ((sp.tailC * (1 <<< M.limGPow) + S_TAIL - 1) >>> 64)) qs) = true
      · rw [if_pos hok, if_pos hok]; exact ih _ _
      · rw [if_neg hok, if_neg hok]
end MidZoneSwarDp
namespace MidZoneSwarSound
open Real Finset
open ChenMidRange ChenMidRange.OrdinaryRows ChenSections.UpperSupportProof ChenSections.UpperMass
open SwitchedFold19Proto SwitchedHead19TableProto
open MidZoneSwarDp
open scoped Classical
private def U12 : ℕ := 2 ^ 12
private def U34 : ℕ := 2 ^ 34
private def U64 : ℕ := 2 ^ 64
private def U65 : ℕ := 2 ^ 65
private def U78 : ℕ := 2 ^ 78
private def U96 : ℕ := 2 ^ 96
private def U112 : ℕ := 2 ^ 112
private theorem U64_pos : 0 < U64 := by unfold U64; positivity
private theorem U112_pos : 0 < U112 := by unfold U112; positivity
private theorem S_lt_U64 : S < U64 := by
  unfold U64; rw [S_eq_pow2]; exact Nat.pow_lt_pow_right (by decide) (by decide)
private theorem U112_lt_B : U112 < B := by
  unfold U112; rw [B_eq_pow2]; exact Nat.pow_lt_pow_right (by decide) (by decide)
private theorem U96_lt_B : U96 < B := pow96_lt_B
private theorem U96_add_U78_lt_B : U96 + U78 < B := by
  unfold U96 U78; rw [B_eq_pow2]
  exact (Nat.add_lt_add_left (Nat.pow_lt_pow_right (by decide) (by decide : 78 < 96)) (2 ^ 96)).trans_le
    (by rw [← two_mul, ← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by decide))
private theorem U96_add_U65_lt_B : U96 + U65 < B :=
  (Nat.add_lt_add_left (Nat.pow_lt_pow_right (by decide) (by decide : 65 < 78)) U96).trans U96_add_U78_lt_B
private theorem U64_add_one_le_U65 : U64 + 1 ≤ U65 := by
  unfold U64 U65
  calc 2 ^ 64 + 1 ≤ 2 ^ 64 + 2 ^ 64 := Nat.add_le_add_left (Nat.one_le_pow 64 2 (by decide)) _
    _ = 2 ^ 65 := by rw [← two_mul, ← pow_succ']
private theorem U64_comb_add_one_le_U78 : U64 + U12 * U64 + 1 ≤ U78 := by
  unfold U64 U12 U78
  calc 2 ^ 64 + 2 ^ 12 * 2 ^ 64 + 1 ≤ 2 ^ 64 + 2 ^ 12 * 2 ^ 64 + 2 ^ 64 :=
        Nat.add_le_add_left (Nat.one_le_pow 64 2 (by decide)) _
    _ = (2 + 2 ^ 12) * 2 ^ 64 := by ring
    _ ≤ 2 ^ 14 * 2 ^ 64 := Nat.mul_le_mul_right _ (by decide)
    _ = 2 ^ 78 := by rw [← pow_add]
private theorem md_unit_lt : U34 * (U64 + U12 * U64) < U112 := by
  unfold U34 U64 U12 U112
  have h1 : 2 ^ 64 + 2 ^ 12 * 2 ^ 64 = (1 + 2 ^ 12) * 2 ^ 64 := by ring
  rw [h1, ← mul_assoc]
  have h2 : 2 ^ 34 * (1 + 2 ^ 12) < 2 ^ 48 :=
    calc 2 ^ 34 * (1 + 2 ^ 12) < 2 ^ 34 * 2 ^ 14 := Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
      _ = 2 ^ 48 := by rw [← pow_add]
  calc 2 ^ 34 * (1 + 2 ^ 12) * 2 ^ 64 < 2 ^ 48 * 2 ^ 64 := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
    _ = 2 ^ 112 := by rw [← pow_add]
private theorem gap_unit_lt : U34 * (U64 + S) < U112 := by
  unfold U34 U64 U112
  have h1 : S < 2 ^ 64 := S_lt_U64
  have h2 : 2 ^ 64 + S < 2 ^ 65 :=
    calc 2 ^ 64 + S < 2 ^ 64 + 2 ^ 64 := Nat.add_lt_add_left h1 _
      _ = 2 ^ 65 := by rw [← two_mul, ← pow_succ']
  calc 2 ^ 34 * (2 ^ 64 + S) < 2 ^ 34 * 2 ^ 65 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
    _ = 2 ^ 99 := by rw [← pow_add]
    _ < 2 ^ 112 := Nat.pow_lt_pow_right (by decide) (by decide)
private theorem mul16_U112_add_S_lt_B : 16 * U112 + (S - 1) < B := by
  unfold U112
  have h1 : 16 * 2 ^ 112 = 2 ^ 116 := by rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]
  have h2 : S - 1 < 2 ^ 116 := by
    rw [S_eq_pow2]; exact lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide)) (Nat.pow_le_pow_right (by decide) (by decide))
  rw [h1, B_eq_pow2]
  calc 2 ^ 116 + (S - 1) < 2 ^ 116 + 2 ^ 116 := Nat.add_lt_add_left h2 _
    _ = 2 ^ 117 := by rw [← two_mul, ← pow_succ']
    _ ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) (by decide)
private theorem pow_add_ge_first_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (r : ℕ) :
    a ^ (r + 1) + ((r + 1 : ℕ) : ℝ) * b * a ^ r ≤ (a + b) ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ m ih =>
    have h1 : (a + b) ^ (m + 2) = (a + b) * (a + b) ^ (m + 1) := by rw [pow_succ']
    have h2 : (a + b) * (a ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * b * a ^ m) ≤ (a + b) ^ (m + 2) := by
      rw [h1]; exact mul_le_mul_of_nonneg_left ih (add_nonneg ha hb)
    have h3 : 0 ≤ ((m + 1 : ℕ) : ℝ) * b ^ 2 * a ^ m := by positivity
    calc a ^ (m + 2) + ((m + 2 : ℕ) : ℝ) * b * a ^ (m + 1)
        ≤ a ^ (m + 2) + ((m + 2 : ℕ) : ℝ) * b * a ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * b ^ 2 * a ^ m :=
          le_add_of_nonneg_right h3
      _ = (a + b) * (a ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * b * a ^ m) := by push_cast; ring
      _ ≤ (a + b) ^ (m + 2) := h2
theorem sublistWeightSum_le_pow_div_factorial {g : ℕ → ℝ} (hg : ∀ p, 0 ≤ g p)
    (Bs : List ℕ) (r : ℕ) :
    sublistWeightSum g Bs r ≤ (Bs.map g).sum ^ r / (r.factorial : ℝ) := by
  induction Bs generalizing r with
  | nil => cases r <;> simp [sublistWeightSum]
  | cons p ps ih =>
    cases r with
    | zero => simp [sublistWeightSum]
    | succ m =>
      have hsum_nn : 0 ≤ (ps.map g).sum := List.sum_nonneg fun x hx => by
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact hg q
      have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) := by positivity
      have hfac_eq : (((m + 1).factorial : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have h1 := ih (m + 1)
      have h2 := mul_le_mul_of_nonneg_left (ih m) (hg p)
      simp only [sublistWeightSum, List.map_cons, List.sum_cons]
      have hcomb : (ps.map g).sum ^ (m + 1) / ((m + 1).factorial : ℝ) +
          g p * ((ps.map g).sum ^ m / (m.factorial : ℝ)) =
          ((ps.map g).sum ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * g p * (ps.map g).sum ^ m) /
            ((m + 1).factorial : ℝ) := by
        rw [hfac_eq]
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hm1, hmf]
      calc sublistWeightSum g ps (m + 1) + g p * sublistWeightSum g ps m
          ≤ (ps.map g).sum ^ (m + 1) / ((m + 1).factorial : ℝ) +
              g p * ((ps.map g).sum ^ m / (m.factorial : ℝ)) := add_le_add h1 h2
        _ = ((ps.map g).sum ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * g p * (ps.map g).sum ^ m) /
              ((m + 1).factorial : ℝ) := hcomb
        _ ≤ ((ps.map g).sum + g p) ^ (m + 1) / ((m + 1).factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_add_ge_first_two hsum_nn (hg p) m) hfac_pos.le
        _ = (g p + (ps.map g).sum) ^ (m + 1) / ((m + 1).factorial : ℝ) := by rw [add_comm]
private theorem sum_half_pow_le_two (n : ℕ) :
    (∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ m) ≤ 2 := by
  have h : (∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ m) = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h]
  have : 0 ≤ 2 * (1 / 2 : ℝ) ^ n := by positivity
  linarith
theorem geom_tail_factorial_le {w : ℝ} (hw0 : 0 ≤ w) {rCap : ℕ}
    (hsmall : w / ((rCap + 2 : ℕ) : ℝ) ≤ 1 / 2) (N : ℕ) :
    (∑ r ∈ Finset.Ico (rCap + 1) N, w ^ r / (r.factorial : ℝ)) ≤
      2 * (w ^ (rCap + 1) / ((rCap + 1).factorial : ℝ)) := by
  have hterm : ∀ m : ℕ,
      w ^ (rCap + 1 + m) / ((rCap + 1 + m).factorial : ℝ) ≤
        (w ^ (rCap + 1) / ((rCap + 1).factorial : ℝ)) * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hstep : w ^ (rCap + 1 + (k + 1)) / ((rCap + 1 + (k + 1)).factorial : ℝ) =
          (w ^ (rCap + 1 + k) / ((rCap + 1 + k).factorial : ℝ)) *
            (w / ((rCap + 2 + k : ℕ) : ℝ)) := by
        have heq : rCap + 1 + (k + 1) = (rCap + 1 + k) + 1 := by omega
        have heq2 : rCap + 1 + k + 1 = rCap + 2 + k := by omega
        rw [heq, pow_succ, Nat.factorial_succ, heq2, Nat.cast_mul]; ring
      have hrat : w / ((rCap + 2 + k : ℕ) : ℝ) ≤ 1 / 2 := by
        refine (div_le_div_of_nonneg_left hw0 (by positivity) ?_).trans hsmall
        exact_mod_cast (show rCap + 2 ≤ rCap + 2 + k by omega)
      rw [hstep, pow_succ]
      calc (w ^ (rCap + 1 + k) / ((rCap + 1 + k).factorial : ℝ)) * (w / ((rCap + 2 + k : ℕ) : ℝ))
          ≤ (w ^ (rCap + 1) / ((rCap + 1).factorial : ℝ) * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) :=
            mul_le_mul ih hrat (by positivity) (by positivity)
        _ = w ^ (rCap + 1) / ((rCap + 1).factorial : ℝ) * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ)) := by ring
  by_cases hN : rCap + 1 ≤ N
  · have hbij : (∑ r ∈ Finset.Ico (rCap + 1) N, w ^ r / (r.factorial : ℝ)) =
        ∑ m ∈ Finset.range (N - (rCap + 1)),
          w ^ (rCap + 1 + m) / ((rCap + 1 + m).factorial : ℝ) := by
      refine Finset.sum_nbij (fun r => r - (rCap + 1)) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_Ico] at hr; simp only [Finset.mem_range]; omega
      · intro r1 hr1 r2 hr2 heq; simp only [Finset.mem_coe, Finset.mem_Ico] at hr1 hr2; dsimp at heq; omega
      · intro m hm; simp only [Finset.mem_coe, Finset.mem_range] at hm
        exact ⟨rCap + 1 + m, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro r hr; simp only [Finset.mem_Ico] at hr
        have heq : rCap + 1 + (r - (rCap + 1)) = r := by omega
        rw [heq]
    rw [hbij]
    calc (∑ m ∈ Finset.range (N - (rCap + 1)), w ^ (rCap + 1 + m) / ((rCap + 1 + m).factorial : ℝ))
        ≤ ∑ m ∈ Finset.range (N - (rCap + 1)),
            (w ^ (rCap + 1) / ((rCap + 1).factorial : ℝ)) * (1 / 2 : ℝ) ^ m :=
          Finset.sum_le_sum fun m _ => hterm m
      _ = (w ^ (rCap + 1) / ((rCap + 1).factorial : ℝ)) *
            ∑ m ∈ Finset.range (N - (rCap + 1)), (1 / 2 : ℝ) ^ m := by rw [← Finset.mul_sum]
      _ ≤ (w ^ (rCap + 1) / ((rCap + 1).factorial : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left (sum_half_pow_le_two _) (by positivity)
      _ = 2 * (w ^ (rCap + 1) / ((rCap + 1).factorial : ℝ)) := by ring
  · have hemp : Finset.Ico (rCap + 1) N = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; positivity
theorem div_ceil_nat_le (a d : ℕ) (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ (((a + d - 1) / d : ℕ) : ℝ) := by
  have hnat : a ≤ ((a + d - 1) / d) * d := by
    have hmod := Nat.div_add_mod (a + d - 1) d
    have hlt := Nat.mod_lt (a + d - 1) hd
    rw [Nat.mul_comm] at hmod
    omega
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hdR]
  exact_mod_cast hnat
theorem sieveProduct_pos {g : ℕ → ℝ} {ps : List ℕ} (hg : ∀ p ∈ ps, g p < 1) :
    0 < sieveProduct g ps := by
  induction ps with
  | nil => simp [sieveProduct]
  | cons p ps ih =>
    simp only [sieveProduct]
    exact mul_pos (sub_pos.mpr (hg p List.mem_cons_self))
      (ih fun q hq => hg q (List.mem_cons_of_mem _ hq))
theorem sieveProduct_le_one {g : ℕ → ℝ} {ps : List ℕ} (hg : ∀ p ∈ ps, 0 ≤ g p ∧ g p ≤ 1) :
    sieveProduct g ps ≤ 1 := by
  induction ps with
  | nil => simp [sieveProduct]
  | cons p ps ih =>
    simp only [sieveProduct]
    have hp := hg p List.mem_cons_self
    have hps := ih fun q hq => hg q (List.mem_cons_of_mem _ hq)
    have hnn : 0 ≤ sieveProduct g ps := by
      have hps_g : ∀ q ∈ ps, 0 ≤ g q ∧ g q ≤ 1 := fun q hq => hg q (List.mem_cons_of_mem _ hq)
      clear ih hps hp hg
      induction ps with
      | nil => simp [sieveProduct]
      | cons q qs ihq =>
        simp only [sieveProduct]
        exact mul_nonneg (sub_nonneg.mpr (hps_g q List.mem_cons_self).2)
          (ihq fun r hr => hps_g r (List.mem_cons_of_mem _ hr))
    calc (1 - g p) * sieveProduct g ps ≤ 1 * 1 :=
          mul_le_mul (by linarith) hps hnn (by norm_num)
      _ = 1 := one_mul 1
theorem sieveProduct_append (g : ℕ → ℝ) (ps1 ps2 : List ℕ) :
    sieveProduct g (ps1 ++ ps2) = sieveProduct g ps1 * sieveProduct g ps2 := by
  induction ps1 with
  | nil => simp [sieveProduct]
  | cons p ps ih => simp [sieveProduct, ih, mul_assoc]
theorem sieveProduct_le_of_suffix {g : ℕ → ℝ} {ps1 ps2 : List ℕ}
    (hg1 : ∀ p ∈ ps1, 0 ≤ g p ∧ g p ≤ 1) (hg2 : ∀ p ∈ ps2, g p < 1) :
    sieveProduct g (ps1 ++ ps2) ≤ sieveProduct g ps2 := by
  rw [sieveProduct_append]
  calc sieveProduct g ps1 * sieveProduct g ps2
      ≤ 1 * sieveProduct g ps2 := mul_le_mul_of_nonneg_right (sieveProduct_le_one hg1) (sieveProduct_pos hg2).le
    _ = sieveProduct g ps2 := one_mul _
def gapRejCond (u : Bool) (r : ℕ) : Prop :=
  if u then Nat.mod r 2 = 1 else 2 ≤ r ∧ Nat.mod r 2 = 0
private theorem mod2_cases (r : ℕ) : Nat.mod r 2 = 0 ∨ Nat.mod r 2 = 1 := by
  change r % 2 = 0 ∨ r % 2 = 1; omega
private theorem mod2_succ (r : ℕ) :
    (Nat.mod r 2 = 0 → Nat.mod (r + 1) 2 = 1) ∧ (Nat.mod r 2 = 1 → Nat.mod (r + 1) 2 = 0) := by
  change (r % 2 = 0 → (r + 1) % 2 = 1) ∧ (r % 2 = 1 → (r + 1) % 2 = 0); omega
private theorem gapRejLo_step_true {j r k : ℕ} (hopen : 3 * j < k) (hr2 : 2 ≤ r) :
    gapRejLo false j r ≤ k - j ↔ gapRejLo true j (r + 1) ≤ k := by
  unfold gapRejLo
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hne1 : (r + 1 == 1) = false := beq_false_of_ne (by omega)
  rw [hne1]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : r = 2
  · subst h2; simp only [beq_self_eq_true, ↓reduceIte]
    have : (2 + 1) * j + 1 = 3 * j + 1 := by ring
    omega
  · have hne2 : (r == 2) = false := beq_false_of_ne h2
    rw [hne2]; simp only [Bool.false_eq_true, ↓reduceIte]
    have : (r + 1) * j + 1 = r * j + 1 + j := by ring
    omega
private theorem gapRejLo_step_false {j r k : ℕ} (hopen : j ≤ k) (hr1 : 1 ≤ r) :
    gapRejLo true j r ≤ k - j ↔ gapRejLo false j (r + 1) ≤ k := by
  unfold gapRejLo
  simp only [↓reduceIte, Bool.false_eq_true]
  by_cases h1 : r = 1
  · subst h1; simp only [beq_self_eq_true, ↓reduceIte]; omega
  · have hne1 : (r == 1) = false := beq_false_of_ne h1
    have hne2 : (r + 1 == 2) = false := beq_false_of_ne (by omega)
    rw [hne1, hne2]; simp only [Bool.false_eq_true, ↓reduceIte]
    have : (r + 1) * j + 1 = r * j + 1 + j := by ring
    omega
private theorem gapRej_step_iff (u : Bool) {j r k : ℕ}
    (hopen : if u then 3 * j < k else j ≤ k)
    (hnot : ¬ (binReqU u j (r + 1) ≤ k)) :
    (gapRejCond (!u) r ∧ gapRejLo (!u) j r ≤ k - j) ↔
      (gapRejCond u (r + 1) ∧ gapRejLo u j (r + 1) ≤ k) := by
  cases u
  · simp only [Bool.false_eq_true, ↓reduceIte] at hopen
    simp only [Bool.not_false, gapRejCond, ↓reduceIte, Bool.false_eq_true]
    rcases mod2_cases r with h0 | h1
    · have hs := (mod2_succ r).1 h0; simp [h0, hs]
    · have hs := (mod2_succ r).2 h1
      have hr1 : 1 ≤ r := by
        by_contra hlt
        have hr0 : r = 0 := by omega
        subst hr0; simp at h1
      have hr2 : 2 ≤ r + 1 := by omega
      simp only [h1, hs, hr2, true_and]
      exact gapRejLo_step_false hopen hr1
  · simp only [↓reduceIte] at hopen
    simp only [Bool.not_true, gapRejCond, Bool.false_eq_true, ↓reduceIte]
    rcases mod2_cases r with h0 | h1
    · have hs := (mod2_succ r).1 h0
      by_cases hr2 : 2 ≤ r
      · simp only [hr2, h0, hs, and_self, true_and]
        exact gapRejLo_step_true hopen hr2
      · have hr0 : r = 0 := by change r % 2 = 0 at h0; omega
        subst hr0
        unfold binReqU at hnot
        simp only [zero_add, one_ne_zero, ↓reduceIte] at hnot
        have : (1 + 2) * j + 1 = 3 * j + 1 := by ring
        omega
    · have hs := (mod2_succ r).2 h1; simp [h1, hs]
private theorem binReqU_ge_mul (u : Bool) (j r : ℕ) : r * j ≤ binReqU u j r := by
  unfold binReqU
  by_cases hr : r = 0
  · subst hr; simp
  · rw [ite_eq_right hr]
    cases u <;> simp only []
    · split_ifs
      · subst_vars; simp
      · have : (r + 2) * j = r * j + 2 * j := by ring
        omega
      · have : (r + 1) * j = r * j + j := by ring
        omega
    · split_ifs
      · have : (r + 2) * j = r * j + 2 * j := by ring
        omega
      · have : (r + 1) * j = r * j + j := by ring
        omega
private theorem binReqU_true_gt_of_le3j {j k r : ℕ} (_hj : 0 < j) (hr : 1 ≤ r) (hkt : k ≤ 3 * j) :
    ¬ (binReqU true j r ≤ k) := by
  unfold binReqU
  rw [ite_eq_right (by omega : r ≠ 0)]
  dsimp only []
  split_ifs with hodd
  · have : 3 * j + 1 ≤ (r + 2) * j + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right j (by omega : 3 ≤ r + 2)) 1
    omega
  · have hr2 : 2 ≤ r := by
      by_contra hlt
      have hr1 : r = 1 := by omega
      subst hr1; simp at hodd
    have : 3 * j + 1 ≤ (r + 1) * j + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right j (by omega : 3 ≤ r + 1)) 1
    omega
private theorem gapRejLo_true_gt_of_le3j {j k r : ℕ} (hr : 2 ≤ r) (hkt : k ≤ 3 * j)
    (hodd : Nat.mod r 2 = 1) : ¬ (gapRejLo true j r ≤ k) := by
  have hr3 : 3 ≤ r := by
    by_contra hlt
    have hr2 : r = 2 := by omega
    subst hr2; simp at hodd
  unfold gapRejLo
  have hne1 : (r == 1) = false := beq_false_of_ne (by omega)
  rw [ite_eq_left rfl, ite_eq_right (by simp [hne1])]
  have : 3 * j ≤ r * j := Nat.mul_le_mul_right j hr3
  omega
theorem single_bin_collapse_gap {K j : ℕ} (hj : 0 < j) {deg : ℕ → ℕ} {g : ℕ → ℝ}
    (hg_nn : ∀ p, 0 ≤ g p) (rest : List ℕ) (hrest_lt1 : ∀ p ∈ rest, g p < 1)
    (Φ : Bool → ℕ → ℝ)
    (hrest : ∀ u s, (u = false → j ≤ K - s) →
      gapColumn deg g K rest (some (u, s)) ≤ Φ u (K - s) * sieveProduct g rest) :
    ∀ (Bs : List ℕ), (∀ p ∈ Bs, deg p = j ∧ g p < 1) → ∀ (u : Bool) (s : ℕ),
      (u = false → j ≤ K - s) →
      gapColumn deg g K (Bs ++ rest) (some (u, s)) ≤
        sieveProduct g rest *
          ∑ r ∈ Finset.range ((K - s) / j + 2),
            if binReqU u j r ≤ K - s then
              sublistWeightSum g Bs r * Φ (binNextU u r) (K - s - r * j)
            else if gapRejCond u r ∧ gapRejLo u j r ≤ K - s then
              sublistWeightSum g Bs r
            else 0 := by
  intro Bs
  induction Bs with
  | nil =>
    intro _ u s hinv
    simp only [List.nil_append]
    rw [Finset.sum_range_succ']
    have hz : ∑ r ∈ Finset.range ((K - s) / j + 1),
        (if binReqU u j (r + 1) ≤ K - s then
          sublistWeightSum g [] (r + 1) * Φ (binNextU u (r + 1)) (K - s - (r + 1) * j)
        else if gapRejCond u (r + 1) ∧ gapRejLo u j (r + 1) ≤ K - s then
          sublistWeightSum g [] (r + 1)
        else 0) = 0 := Finset.sum_eq_zero fun r _ => by simp [sublistWeightSum]
    rw [hz, zero_add]
    simpa [binReqU, sublistWeightSum, binNextU, mul_comm] using hrest u s hinv
  | cons p ps ih =>
    intro hB u s hinv
    have hpj : deg p = j := (hB p List.mem_cons_self).1
    have hps : ∀ q ∈ ps, deg q = j ∧ g q < 1 := fun q hq => hB q (List.mem_cons_of_mem _ hq)
    set k := K - s
    have hskip := ih hps u s hinv
    simp only [List.cons_append, gapColumn, hpj]
    have hV_pos : 0 < sieveProduct g rest := sieveProduct_pos hrest_lt1
    by_cases hrej : u = true ∧ K ≤ s + 3 * j
    · obtain ⟨rfl, hKs⟩ := hrej
      have hng : nextGap K j (true, s) = none := by unfold nextGap; simp [hKs]
      rw [hng, gapColumn_volume]
      have hV_le : sieveProduct g (ps ++ rest) ≤ sieveProduct g rest :=
        sieveProduct_le_of_suffix (fun q hq => ⟨hg_nn q, (hps q hq).2.le⟩) hrest_lt1
      have hkt : k ≤ 3 * j := by dsimp [k]; omega
      have htot : gapColumn deg g K (ps ++ rest) (some (true, s)) +
            g p * sieveProduct g (ps ++ rest) ≤
          sieveProduct g rest *
            ((∑ r ∈ Finset.range (k / j + 2),
              if binReqU true j r ≤ k then
                sublistWeightSum g ps r * Φ (binNextU true r) (k - r * j)
              else if gapRejCond true r ∧ gapRejLo true j r ≤ k then
                sublistWeightSum g ps r
              else 0) + g p) := by
        have h1 := add_le_add hskip (mul_le_mul_of_nonneg_left hV_le (hg_nn p))
        linarith only [h1]
      refine htot.trans (mul_le_mul_of_nonneg_left ?_ hV_pos.le)
      have heval_fn : ∀ (L : List ℕ),
          (∑ r ∈ Finset.range (k / j + 2),
            if binReqU true j r ≤ k then
              sublistWeightSum g L r * Φ (binNextU true r) (k - r * j)
            else if gapRejCond true r ∧ gapRejLo true j r ≤ k then
              sublistWeightSum g L r
            else 0) = Φ true k + sublistWeightSum g L 1 := fun L => by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have htail0 : ∑ r ∈ Finset.range (k / j),
            (if binReqU true j (r + 2) ≤ k then
              sublistWeightSum g L (r + 2) * Φ (binNextU true (r + 2)) (k - (r + 2) * j)
            else if gapRejCond true (r + 2) ∧ gapRejLo true j (r + 2) ≤ k then
              sublistWeightSum g L (r + 2)
            else 0) = 0 := Finset.sum_eq_zero fun r _ => by
          rw [ite_eq_right (binReqU_true_gt_of_le3j hj (by omega) hkt)]
          rw [ite_eq_right]
          rintro ⟨hodd, hlo⟩
          exact gapRejLo_true_gt_of_le3j (by omega) hkt hodd hlo
        have hr0 : (if binReqU true j 0 ≤ k then
            sublistWeightSum g L 0 * Φ (binNextU true 0) (k - 0 * j)
          else if gapRejCond true 0 ∧ gapRejLo true j 0 ≤ k then
            sublistWeightSum g L 0
          else 0) = Φ true k := by simp [binReqU, sublistWeightSum_zero, binNextU]
        have hr1 : (if binReqU true j 1 ≤ k then
            sublistWeightSum g L 1 * Φ (binNextU true 1) (k - 1 * j)
          else if gapRejCond true 1 ∧ gapRejLo true j 1 ≤ k then
            sublistWeightSum g L 1
          else 0) = sublistWeightSum g L 1 := by
          rw [ite_eq_right (binReqU_true_gt_of_le3j hj le_rfl hkt)]
          rw [ite_eq_left]
          exact ⟨by unfold gapRejCond; decide, by unfold gapRejLo; simp⟩
        rw [htail0, zero_add, hr1, hr0, add_comm]
      rw [heval_fn ps, heval_fn (p :: ps)]
      simp only [sublistWeightSum, sublistWeightSum_zero, mul_one]
      linarith
    · have hopen : if u then 3 * j < k else j ≤ k := by
        cases u
        · simpa using hinv rfl
        · simp only [↓reduceIte]
          have : ¬ (K ≤ s + 3 * j) := fun h => hrej ⟨rfl, h⟩
          dsimp [k]; omega
      have hng : nextGap K j (u, s) = some (!u, j + s) := by
        unfold nextGap
        cases u
        · simp
        · simp only [Bool.true_and, ite_eq_right_iff, decide_eq_true_eq]
          intro h; exact absurd ⟨rfl, h⟩ hrej
      rw [hng]
      have hjk : j ≤ k := by cases u <;> simp at hopen <;> omega
      have hrem_p : K - (j + s) = k - j := by dsimp [k]; omega
      have hinv_p : ((!u) = false) → j ≤ K - (j + s) := by
        intro hu; rw [hrem_p]
        cases u
        · simp at hu
        · simp only [↓reduceIte] at hopen; omega
      have hrec := ih hps (!u) (j + s) hinv_p
      rw [hrem_p] at hrec
      have hdiv_sub : (k - j) / j + 2 = k / j + 1 := by
        have h1 : k = (k - j) + j := (Nat.sub_add_cancel hjk).symm
        conv_rhs => rw [h1]; rw [Nat.add_div_right _ hj]
      have htot := add_le_add hskip (mul_le_mul_of_nonneg_left hrec (hg_nn p))
      refine htot.trans ?_
      have hlhs : sieveProduct g rest *
            (∑ r ∈ Finset.range (k / j + 2),
              if binReqU u j r ≤ k then sublistWeightSum g ps r * Φ (binNextU u r) (k - r * j)
              else if gapRejCond u r ∧ gapRejLo u j r ≤ k then sublistWeightSum g ps r else 0) +
          g p * (sieveProduct g rest *
            (∑ r ∈ Finset.range ((k - j) / j + 2),
              if binReqU (!u) j r ≤ k - j then sublistWeightSum g ps r * Φ (binNextU (!u) r) (k - j - r * j)
              else if gapRejCond (!u) r ∧ gapRejLo (!u) j r ≤ k - j then sublistWeightSum g ps r else 0)) =
          sieveProduct g rest *
            ((∑ r ∈ Finset.range (k / j + 2),
              if binReqU u j r ≤ k then sublistWeightSum g ps r * Φ (binNextU u r) (k - r * j)
              else if gapRejCond u r ∧ gapRejLo u j r ≤ k then sublistWeightSum g ps r else 0) +
            g p * (∑ r ∈ Finset.range (k / j + 1),
              if binReqU (!u) j r ≤ k - j then sublistWeightSum g ps r * Φ (binNextU (!u) r) (k - j - r * j)
              else if gapRejCond (!u) r ∧ gapRejLo (!u) j r ≤ k - j then sublistWeightSum g ps r else 0)) := by
        rw [hdiv_sub]; ring
      rw [hlhs]
      refine mul_le_mul_of_nonneg_left ?_ hV_pos.le
      rw [Finset.sum_range_succ' (fun r =>
        if binReqU u j r ≤ k then sublistWeightSum g (p :: ps) r * Φ (binNextU u r) (k - r * j)
        else if gapRejCond u r ∧ gapRejLo u j r ≤ k then sublistWeightSum g (p :: ps) r else 0),
        Finset.sum_range_succ' (fun r =>
        if binReqU u j r ≤ k then sublistWeightSum g ps r * Φ (binNextU u r) (k - r * j)
        else if gapRejCond u r ∧ gapRejLo u j r ≤ k then sublistWeightSum g ps r else 0),
        Finset.mul_sum]
      have hr0 : (if binReqU u j 0 ≤ k then sublistWeightSum g (p :: ps) 0 * Φ (binNextU u 0) (k - 0 * j)
          else if gapRejCond u 0 ∧ gapRejLo u j 0 ≤ k then sublistWeightSum g (p :: ps) 0 else 0) =
          (if binReqU u j 0 ≤ k then sublistWeightSum g ps 0 * Φ (binNextU u 0) (k - 0 * j)
          else if gapRejCond u 0 ∧ gapRejLo u j 0 ≤ k then sublistWeightSum g ps 0 else 0) := by
        simp [sublistWeightSum_zero]
      rw [hr0]
      have hcomb : (∑ r ∈ Finset.range (k / j + 1),
          (if binReqU u j (r + 1) ≤ k then sublistWeightSum g ps (r + 1) * Φ (binNextU u (r + 1)) (k - (r + 1) * j)
           else if gapRejCond u (r + 1) ∧ gapRejLo u j (r + 1) ≤ k then sublistWeightSum g ps (r + 1) else 0)) +
          (∑ r ∈ Finset.range (k / j + 1),
            g p * (if binReqU (!u) j r ≤ k - j then sublistWeightSum g ps r * Φ (binNextU (!u) r) (k - j - r * j)
                   else if gapRejCond (!u) r ∧ gapRejLo (!u) j r ≤ k - j then sublistWeightSum g ps r else 0)) ≤
          ∑ r ∈ Finset.range (k / j + 1),
            (if binReqU u j (r + 1) ≤ k then sublistWeightSum g (p :: ps) (r + 1) * Φ (binNextU u (r + 1)) (k - (r + 1) * j)
             else if gapRejCond u (r + 1) ∧ gapRejLo u j (r + 1) ≤ k then sublistWeightSum g (p :: ps) (r + 1) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun r _ => ?_
        have hreq := binReqU_step_iff u hj hopen (r := r)
        have hnxt := binNextU_step u r
        have hsub : k - j - r * j = k - (r + 1) * j := by
          have : (r + 1) * j = j + r * j := by ring
          omega
        by_cases h1 : binReqU u j (r + 1) ≤ k
        · have h1' : binReqU (!u) j r ≤ k - j := hreq.mpr h1
          rw [ite_eq_left h1, ite_eq_left h1', ite_eq_left h1, hnxt, hsub]
          simp only [sublistWeightSum]; linarith
        · have h1' : ¬ (binReqU (!u) j r ≤ k - j) := mt hreq.mp h1
          have hrej_eq := gapRej_step_iff u hopen h1
          rw [ite_eq_right h1, ite_eq_right h1', ite_eq_right h1]
          by_cases h2 : gapRejCond u (r + 1) ∧ gapRejLo u j (r + 1) ≤ k
          · have h2' : gapRejCond (!u) r ∧ gapRejLo (!u) j r ≤ k - j := hrej_eq.mpr h2
            rw [ite_eq_left h2, ite_eq_left h2', ite_eq_left h2]
            simp only [sublistWeightSum]; linarith
          · have h2' : ¬ (gapRejCond (!u) r ∧ gapRejLo (!u) j r ≤ k - j) := mt hrej_eq.mp h2
            rw [ite_eq_right h2, ite_eq_right h2', ite_eq_right h2]; simp
      linarith
theorem slot_shift_mul_land_spec {K c src req rj U : ℕ}
    (hsrc : src < B ^ (K + 1)) (hU : ∀ k ≤ K, slot src k < U)
    (hcU : c * U < B) (hrj : rj ≤ req) :
    Nat.land ((c * (src >>> ((req - rj) * 128))) <<< (req * 128)) (B ^ (K + 1) - 1) < B ^ (K + 1) ∧
    ∀ k, slot (Nat.land ((c * (src >>> ((req - rj) * 128))) <<< (req * 128)) (B ^ (K + 1) - 1)) k =
      if req ≤ k ∧ k ≤ K then c * slot src (k - rj) else 0 := by
  refine ⟨land_maskAll_lt K _, fun k => ?_⟩
  rw [slot_land_maskAll, shiftRight_128_eq_div_B_pow, shiftLeft_128_eq_mul_B_pow]
  have hdiv_lt : src / B ^ (req - rj) < B ^ (K + 1) := lt_of_le_of_lt (Nat.div_le_self _ _) hsrc
  have hdiv_nc : ∀ t ≤ K, c * slot (src / B ^ (req - rj)) t < B := fun t _ => by
    rw [slot_div_pow_B]
    by_cases htk : t + (req - rj) ≤ K
    · exact lt_of_le_of_lt (Nat.mul_le_mul_left c (Nat.le_of_lt (hU _ htk))) hcU
    · rw [slot_of_lt_B_pow hsrc (by omega), mul_zero]; exact B_pos
  obtain ⟨_, hmul_sl⟩ := slot_mul_scalar_no_carry hdiv_lt hdiv_nc
  rw [slot_mul_pow_B]
  by_cases hkK : k ≤ K
  · rw [ite_eq_left hkK]
    by_cases hreqk : req ≤ k
    · rw [ite_eq_left hreqk, ite_eq_left ⟨hreqk, hkK⟩, hmul_sl, slot_div_pow_B]
      have heq : k - req + (req - rj) = k - rj := by omega
      rw [heq]
    · rw [ite_eq_right hreqk, ite_eq_right (fun h => hreqk h.1)]
  · rw [ite_eq_right hkK, ite_eq_right (fun h => hkK h.2)]
theorem slot_shift_comb_mul_land_spec {K c dSrc mSrc req rj Ud Um : ℕ}
    (hd : dSrc < B ^ (K + 1)) (hm : mSrc < B ^ (K + 1))
    (hUd : ∀ k ≤ K, slot dSrc k < Ud) (hUm : ∀ k ≤ K, slot mSrc k < Um)
    (hcomb_lt : Ud + rj * Um < B) (hc_lt : c * (Ud + rj * Um) < B)
    (hrj : rj ≤ req) :
    let sh := (req - rj) * 128
    Nat.land ((c * ((dSrc >>> sh) + rj * (mSrc >>> sh))) <<< (req * 128)) (B ^ (K + 1) - 1) < B ^ (K + 1) ∧
    ∀ k, slot (Nat.land ((c * ((dSrc >>> sh) + rj * (mSrc >>> sh))) <<< (req * 128)) (B ^ (K + 1) - 1)) k =
      if req ≤ k ∧ k ≤ K then c * (slot dSrc (k - rj) + rj * slot mSrc (k - rj)) else 0 := by
  intro sh
  refine ⟨land_maskAll_lt K _, fun k => ?_⟩
  rw [slot_land_maskAll]; dsimp only [sh]
  simp_rw [shiftRight_128_eq_div_B_pow, shiftLeft_128_eq_mul_B_pow]
  have hd_div : dSrc / B ^ (req - rj) < B ^ (K + 1) := lt_of_le_of_lt (Nat.div_le_self _ _) hd
  have hm_div : mSrc / B ^ (req - rj) < B ^ (K + 1) := lt_of_le_of_lt (Nat.div_le_self _ _) hm
  have hrm_nc : ∀ t ≤ K, rj * slot (mSrc / B ^ (req - rj)) t < B := fun t _ => by
    rw [slot_div_pow_B]
    by_cases htk : t + (req - rj) ≤ K
    · exact lt_of_le_of_lt (Nat.le_add_left _ Ud) (lt_of_le_of_lt
        (Nat.add_le_add_left (Nat.mul_le_mul_left rj (Nat.le_of_lt (hUm _ htk))) Ud) hcomb_lt)
    · rw [slot_of_lt_B_pow hm (by omega), mul_zero]; exact B_pos
  obtain ⟨hrm_lt, hrm_sl⟩ := slot_mul_scalar_no_carry hm_div hrm_nc
  have hadd_nc : ∀ t ≤ K, slot (dSrc / B ^ (req - rj)) t + slot (rj * (mSrc / B ^ (req - rj))) t < Ud + rj * Um := fun t _ => by
    rw [hrm_sl, slot_div_pow_B, slot_div_pow_B]
    by_cases htk : t + (req - rj) ≤ K
    · exact Nat.add_lt_add_of_lt_of_le (hUd _ htk) (Nat.mul_le_mul_left rj (Nat.le_of_lt (hUm _ htk)))
    · rw [slot_of_lt_B_pow hd (by omega), slot_of_lt_B_pow hm (by omega), mul_zero, zero_add]
      have h0 : 0 < Ud := lt_of_le_of_lt (Nat.zero_le _) (hUd 0 (Nat.zero_le K))
      omega
  obtain ⟨hadd_lt, hadd_sl⟩ := slot_add_no_carry hd_div hrm_lt (fun t ht => (hadd_nc t ht).trans hcomb_lt)
  have hmul_nc : ∀ t ≤ K, c * slot (dSrc / B ^ (req - rj) + rj * (mSrc / B ^ (req - rj))) t < B := fun t ht => by
    rw [hadd_sl t]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left c (Nat.le_of_lt (hadd_nc t ht))) hc_lt
  obtain ⟨_, hmul_sl⟩ := slot_mul_scalar_no_carry hadd_lt hmul_nc
  rw [slot_mul_pow_B]
  by_cases hkK : k ≤ K
  · rw [ite_eq_left hkK]
    by_cases hreqk : req ≤ k
    · rw [ite_eq_left hreqk, ite_eq_left ⟨hreqk, hkK⟩, hmul_sl, hadd_sl, hrm_sl, slot_div_pow_B, slot_div_pow_B]
      have heq : k - req + (req - rj) = k - rj := by omega
      rw [heq]
    · rw [ite_eq_right hreqk, ite_eq_right (fun h => hreqk h.1)]
  · rw [ite_eq_right hkK, ite_eq_right (fun h => hkK h.2)]
theorem coeffsOk_spec : ∀ (cs : List ℕ) (n : ℕ), coeffsOk cs n = true →
    cs.length + n ≤ 16 ∧ ∀ c ∈ cs, c < U34 := by
  intro cs
  induction cs with
  | nil =>
    intro n h; simp only [coeffsOk, decide_eq_true_eq] at h
    exact ⟨by simp [h], fun _ hc => nomatch hc⟩
  | cons c cs ih =>
    intro n h; simp only [coeffsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlen, hall⟩ := ih (n + 1) h.2
    refine ⟨by simp only [List.length_cons]; omega, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact hall x hx'
private theorem md_shift_piece_spec {K c src req rj : ℕ}
    (hc : c < U34) (hsrc : src < B ^ (K + 1)) (hb : ∀ k ≤ K, slot src k < U64)
    (hrj : rj ≤ req) :
    let p := if req ≤ K then Nat.land ((c * (src >>> ((req - rj) * 128))) <<< (req * 128)) (B ^ (K + 1) - 1) else 0
    p < B ^ (K + 1) ∧
    (∀ k ≤ K, slot p k < U112) ∧
    (∀ k ≤ K, slot p k = if req ≤ k then c * slot src (k - rj) else 0) := by
  have hcM_lt : c * U64 < U112 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left c (Nat.le_add_right _ _))
      (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hc (Nat.add_pos_left U64_pos _)) md_unit_lt.le)
  have hcM_B : c * U64 < B := hcM_lt.trans U112_lt_B
  dsimp only
  by_cases h : req ≤ K
  · rw [ite_eq_left h]
    obtain ⟨hlt, hsl⟩ := slot_shift_mul_land_spec hsrc hb hcM_B hrj
    refine ⟨hlt, fun k hk => ?_, fun k hk => ?_⟩
    · rw [hsl k]; by_cases hr : req ≤ k
      · rw [ite_eq_left ⟨hr, hk⟩]
        exact lt_of_le_of_lt (Nat.mul_le_mul_left c (Nat.le_of_lt (hb (k - rj) (by omega)))) hcM_lt
      · rw [ite_eq_right (fun hx => hr hx.1)]; exact U112_pos
    · rw [hsl k]; by_cases hr : req ≤ k
      · rw [ite_eq_left ⟨hr, hk⟩, ite_eq_left hr]
      · rw [ite_eq_right (fun hx => hr hx.1), ite_eq_right hr]
  · rw [ite_eq_right h]
    refine ⟨pow_pos B_pos _, fun k _ => by simp only [slot, Nat.zero_div, Nat.zero_mod]; exact U112_pos,
      fun k hk => by simp only [slot, Nat.zero_div, Nat.zero_mod]; rw [ite_eq_right (by omega)]⟩
private theorem md_comb_piece_spec {K c dSrc mSrc req rj : ℕ}
    (hK : K < U12) (hc : c < U34)
    (hd : dSrc < B ^ (K + 1)) (hm : mSrc < B ^ (K + 1))
    (hdb : ∀ k ≤ K, slot dSrc k < U64) (hmb : ∀ k ≤ K, slot mSrc k < U64)
    (hrj : rj ≤ req) :
    let sh := (req - rj) * 128
    let p := if req ≤ K then Nat.land ((c * ((dSrc >>> sh) + rj * (mSrc >>> sh))) <<< (req * 128)) (B ^ (K + 1) - 1) else 0
    p < B ^ (K + 1) ∧
    (∀ k ≤ K, slot p k < U112) ∧
    (∀ k ≤ K, slot p k = if req ≤ k then c * (slot dSrc (k - rj) + rj * slot mSrc (k - rj)) else 0) := by
  have hcU_lt : c * (U64 + U12 * U64) < U112 :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hc (Nat.add_pos_left U64_pos _)) md_unit_lt.le
  have hcU_B : c * (U64 + U12 * U64) < B := hcU_lt.trans U112_lt_B
  have hU_B : U64 + U12 * U64 < B :=
    (Nat.le_mul_of_pos_left _ (by unfold U34; positivity)).trans_lt (md_unit_lt.trans U112_lt_B)
  dsimp only
  by_cases h : req ≤ K
  · rw [ite_eq_left h]
    have hrjK : rj ≤ U12 := hrj.trans (h.trans hK.le)
    have h1 : U64 + rj * U64 < B :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right U64 hrjK) U64).trans_lt hU_B
    have h2 : c * (U64 + rj * U64) < B :=
      (Nat.mul_le_mul_left c (Nat.add_le_add_left (Nat.mul_le_mul_right U64 hrjK) U64)).trans_lt hcU_B
    obtain ⟨hlt, hsl⟩ := slot_shift_comb_mul_land_spec hd hm hdb hmb h1 h2 hrj
    refine ⟨hlt, fun k hk => ?_, fun k hk => ?_⟩
    · rw [hsl k]; by_cases hr : req ≤ k
      · rw [ite_eq_left ⟨hr, hk⟩]
        have hsum_le : slot dSrc (k - rj) + rj * slot mSrc (k - rj) ≤ U64 + U12 * U64 :=
          Nat.add_le_add (Nat.le_of_lt (hdb (k - rj) (by omega)))
            (Nat.mul_le_mul hrjK (Nat.le_of_lt (hmb (k - rj) (by omega))))
        exact (Nat.mul_le_mul_left c hsum_le).trans_lt hcU_lt
      · rw [ite_eq_right (fun hx => hr hx.1)]; exact U112_pos
    · rw [hsl k]; by_cases hr : req ≤ k
      · rw [ite_eq_left ⟨hr, hk⟩, ite_eq_left hr]
      · rw [ite_eq_right (fun hx => hr hx.1), ite_eq_right hr]
  · rw [ite_eq_right h]
    refine ⟨pow_pos B_pos _, fun k _ => by simp only [slot, Nat.zero_div, Nat.zero_mod]; exact U112_pos,
      fun k hk => by simp only [slot, Nat.zero_div, Nat.zero_mod]; rw [ite_eq_right (by omega)]⟩
theorem swarMDStepLoop_spec {K j : ℕ} (hK : K < U12)
    {mT mF dT dF : ℕ}
    (hmT_lt : mT < B ^ (K + 1)) (hmF_lt : mF < B ^ (K + 1))
    (hdT_lt : dT < B ^ (K + 1)) (hdF_lt : dF < B ^ (K + 1))
    (hmT_b : ∀ k ≤ K, slot mT k < U64) (hmF_b : ∀ k ≤ K, slot mF k < U64)
    (hdT_b : ∀ k ≤ K, slot dT k < U64) (hdF_b : ∀ k ≤ K, slot dF k < U64) :
    ∀ (cs : List ℕ) (r0 aMT aMF aDT aDF : ℕ),
      coeffsOk cs r0 = true →
      aMT < B ^ (K + 1) → aMF < B ^ (K + 1) → aDT < B ^ (K + 1) → aDF < B ^ (K + 1) →
      (∀ k ≤ K, slot aMT k ≤ r0 * U112) →
      (∀ k ≤ K, slot aMF k ≤ r0 * U112) →
      (∀ k ≤ K, slot aDT k ≤ r0 * U112) →
      (∀ k ≤ K, slot aDF k ≤ r0 * U112) →
      let res := swarMDStepLoop K (B ^ (K + 1) - 1) mT mF dT dF j r0 cs aMT aMF aDT aDF
      res.1 < B ^ (K + 1) ∧ res.2.1 < B ^ (K + 1) ∧ res.2.2.1 < B ^ (K + 1) ∧ res.2.2.2 < B ^ (K + 1) ∧
      (∀ k ≤ K, slot res.1 k ≤ (r0 + cs.length) * U112) ∧
      (∀ k ≤ K, slot res.2.1 k ≤ (r0 + cs.length) * U112) ∧
      (∀ k ≤ K, slot res.2.2.1 k ≤ (r0 + cs.length) * U112) ∧
      (∀ k ≤ K, slot res.2.2.2 k ≤ (r0 + cs.length) * U112) ∧
      (∀ k ≤ K, slot res.1 k = slot aMT k +
        ∑ i ∈ Finset.range cs.length,
          if binReqU true j (r0 + i) ≤ k then
            cs.getD i 0 * slot (if binNextU true (r0 + i) then mT else mF) (k - (r0 + i) * j)
          else 0) ∧
      (∀ k ≤ K, slot res.2.1 k = slot aMF k +
        ∑ i ∈ Finset.range cs.length,
          if binReqU false j (r0 + i) ≤ k then
            cs.getD i 0 * slot (if binNextU false (r0 + i) then mT else mF) (k - (r0 + i) * j)
          else 0) ∧
      (∀ k ≤ K, slot res.2.2.1 k = slot aDT k +
        ∑ i ∈ Finset.range cs.length,
          if binReqU true j (r0 + i) ≤ k then
            cs.getD i 0 * (slot (if binNextU true (r0 + i) then dT else dF) (k - (r0 + i) * j) +
              (r0 + i) * j * slot (if binNextU true (r0 + i) then mT else mF) (k - (r0 + i) * j))
          else 0) ∧
      (∀ k ≤ K, slot res.2.2.2 k = slot aDF k +
        ∑ i ∈ Finset.range cs.length,
          if binReqU false j (r0 + i) ≤ k then
            cs.getD i 0 * (slot (if binNextU false (r0 + i) then dT else dF) (k - (r0 + i) * j) +
              (r0 + i) * j * slot (if binNextU false (r0 + i) then mT else mF) (k - (r0 + i) * j))
          else 0) := by
  intro cs
  induction cs with
  | nil =>
    intro r0 aMT aMF aDT aDF _ h1 h2 h3 h4 b1 b2 b3 b4
    refine ⟨h1, h2, h3, h4, by simpa [swarMDStepLoop] using b1, by simpa [swarMDStepLoop] using b2,
      by simpa [swarMDStepLoop] using b3, by simpa [swarMDStepLoop] using b4,
      fun k _ => by simp [swarMDStepLoop], fun k _ => by simp [swarMDStepLoop],
      fun k _ => by simp [swarMDStepLoop], fun k _ => by simp [swarMDStepLoop]⟩
  | cons c rest ih =>
    intro r0 aMT aMF aDT aDF hok haMT haMF haDT haDF baMT baMF baDT baDF
    obtain ⟨hlen, hall⟩ := coeffsOk_spec (c :: rest) r0 hok
    have hc_lt : c < U34 := hall c List.mem_cons_self
    have hok' : coeffsOk rest (r0 + 1) = true := by
      simp only [coeffsOk, Bool.and_eq_true] at hok; exact hok.2
    have hr0_16 : r0 + 1 ≤ 16 := by simp only [List.length_cons] at hlen; omega
    have hB_bound : (r0 + 1) * U112 < B :=
      (Nat.mul_le_mul_right U112 hr0_16).trans_lt (lt_of_le_of_lt (Nat.le_add_right _ (S - 1)) mul16_U112_add_S_lt_B)
    have hlen_eq : r0 + 1 + rest.length = r0 + (c :: rest).length := by simp; omega
    by_cases hc0 : c = 0
    · subst hc0
      simp only [swarMDStepLoop, beq_self_eq_true, ↓reduceIte]
      have ba1 : ∀ k ≤ K, slot aMT k ≤ (r0 + 1) * U112 := fun k hk => (baMT k hk).trans (Nat.mul_le_mul_right _ (Nat.le_succ r0))
      have ba2 : ∀ k ≤ K, slot aMF k ≤ (r0 + 1) * U112 := fun k hk => (baMF k hk).trans (Nat.mul_le_mul_right _ (Nat.le_succ r0))
      have ba3 : ∀ k ≤ K, slot aDT k ≤ (r0 + 1) * U112 := fun k hk => (baDT k hk).trans (Nat.mul_le_mul_right _ (Nat.le_succ r0))
      have ba4 : ∀ k ≤ K, slot aDF k ≤ (r0 + 1) * U112 := fun k hk => (baDF k hk).trans (Nat.mul_le_mul_right _ (Nat.le_succ r0))
      obtain ⟨r1, r2, r3, r4, b1, b2, b3, b4, s1, s2, s3, s4⟩ :=
        ih (r0 + 1) aMT aMF aDT aDF hok' haMT haMF haDT haDF ba1 ba2 ba3 ba4
      rw [hlen_eq] at b1 b2 b3 b4
      refine ⟨r1, r2, r3, r4, b1, b2, b3, b4, ?_, ?_, ?_, ?_⟩
      · intro k hk; rw [s1 k hk, List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, zero_mul, ite_self, add_zero, List.getD_cons_succ]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        have hi : r0 + 1 + i = r0 + (i + 1) := by omega
        rw [hi]
      · intro k hk; rw [s2 k hk, List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, zero_mul, ite_self, add_zero, List.getD_cons_succ]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        have hi : r0 + 1 + i = r0 + (i + 1) := by omega
        rw [hi]
      · intro k hk; rw [s3 k hk, List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, zero_mul, ite_self, add_zero, List.getD_cons_succ]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        have hi : r0 + 1 + i = r0 + (i + 1) := by omega
        rw [hi]
      · intro k hk; rw [s4 k hk, List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, zero_mul, ite_self, add_zero, List.getD_cons_succ]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        have hi : r0 + 1 + i = r0 + (i + 1) := by omega
        rw [hi]
    · have hc0b : (c == 0) = false := beq_false_of_ne hc0
      simp only [swarMDStepLoop, hc0b, Bool.false_eq_true, ↓reduceIte]
      set mSrcT := if binNextU true r0 then mT else mF
      set dSrcT := if binNextU true r0 then dT else dF
      set mSrcF := if binNextU false r0 then mT else mF
      set dSrcF := if binNextU false r0 then dT else dF
      have hmST_lt : mSrcT < B ^ (K + 1) := by dsimp [mSrcT]; split_ifs <;> assumption
      have hdST_lt : dSrcT < B ^ (K + 1) := by dsimp [dSrcT]; split_ifs <;> assumption
      have hmSF_lt : mSrcF < B ^ (K + 1) := by dsimp [mSrcF]; split_ifs <;> assumption
      have hdSF_lt : dSrcF < B ^ (K + 1) := by dsimp [dSrcF]; split_ifs <;> assumption
      have hmST_b : ∀ k ≤ K, slot mSrcT k < U64 := fun k hk => by dsimp [mSrcT]; split_ifs; exact hmT_b k hk; exact hmF_b k hk
      have hdST_b : ∀ k ≤ K, slot dSrcT k < U64 := fun k hk => by dsimp [dSrcT]; split_ifs; exact hdT_b k hk; exact hdF_b k hk
      have hmSF_b : ∀ k ≤ K, slot mSrcF k < U64 := fun k hk => by dsimp [mSrcF]; split_ifs; exact hmT_b k hk; exact hmF_b k hk
      have hdSF_b : ∀ k ≤ K, slot dSrcF k < U64 := fun k hk => by dsimp [dSrcF]; split_ifs; exact hdT_b k hk; exact hdF_b k hk
      have hp1 := md_shift_piece_spec hc_lt hmST_lt hmST_b (binReqU_ge_mul true j r0)
      have hp2 := md_shift_piece_spec hc_lt hmSF_lt hmSF_b (binReqU_ge_mul false j r0)
      have hp3 := md_comb_piece_spec hK hc_lt hdST_lt hmST_lt hdST_b hmST_b (binReqU_ge_mul true j r0)
      have hp4 := md_comb_piece_spec hK hc_lt hdSF_lt hmSF_lt hdSF_b hmSF_b (binReqU_ge_mul false j r0)
      have hsb : ∀ u v : ℕ, u ≤ r0 * U112 → v < U112 → u + v ≤ (r0 + 1) * U112 := fun u v hu hv => by
        rw [add_mul, one_mul]; exact Nat.add_le_add hu hv.le
      obtain ⟨na1, ns1⟩ := slot_add_no_carry haMT hp1.1 (fun k hk => (hsb _ _ (baMT k hk) (hp1.2.1 k hk)).trans_lt hB_bound)
      obtain ⟨na2, ns2⟩ := slot_add_no_carry haMF hp2.1 (fun k hk => (hsb _ _ (baMF k hk) (hp2.2.1 k hk)).trans_lt hB_bound)
      obtain ⟨na3, ns3⟩ := slot_add_no_carry haDT hp3.1 (fun k hk => (hsb _ _ (baDT k hk) (hp3.2.1 k hk)).trans_lt hB_bound)
      obtain ⟨na4, ns4⟩ := slot_add_no_carry haDF hp4.1 (fun k hk => (hsb _ _ (baDF k hk) (hp4.2.1 k hk)).trans_lt hB_bound)
      obtain ⟨r1, r2, r3, r4, b1, b2, b3, b4, s1, s2, s3, s4⟩ :=
        ih (r0 + 1) _ _ _ _ hok' na1 na2 na3 na4
          (fun k hk => by rw [ns1]; exact hsb _ _ (baMT k hk) (hp1.2.1 k hk))
          (fun k hk => by rw [ns2]; exact hsb _ _ (baMF k hk) (hp2.2.1 k hk))
          (fun k hk => by rw [ns3]; exact hsb _ _ (baDT k hk) (hp3.2.1 k hk))
          (fun k hk => by rw [ns4]; exact hsb _ _ (baDF k hk) (hp4.2.1 k hk))
      rw [hlen_eq] at b1 b2 b3 b4
      refine ⟨r1, r2, r3, r4, b1, b2, b3, b4, ?_, ?_, ?_, ?_⟩
      · intro k hk; rw [s1 k hk, ns1, hp1.2.2 k hk, List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, add_zero]
        have hsum_eq : ∑ x ∈ Finset.range rest.length,
            (if binReqU true j (r0 + 1 + x) ≤ k then rest.getD x 0 * slot (if binNextU true (r0 + 1 + x) then mT else mF) (k - (r0 + 1 + x) * j) else 0) =
            ∑ x ∈ Finset.range rest.length,
            (if binReqU true j (r0 + (x + 1)) ≤ k then rest.getD x 0 * slot (if binNextU true (r0 + (x + 1)) then mT else mF) (k - (r0 + (x + 1)) * j) else 0) :=
          Finset.sum_congr rfl fun x _ => by
            have hx : r0 + 1 + x = r0 + (x + 1) := by omega
            rw [hx]
        rw [hsum_eq]; dsimp [mSrcT]; ring
      · intro k hk; rw [s2 k hk, ns2, hp2.2.2 k hk, List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, add_zero]
        have hsum_eq : ∑ x ∈ Finset.range rest.length,
            (if binReqU false j (r0 + 1 + x) ≤ k then rest.getD x 0 * slot (if binNextU false (r0 + 1 + x) then mT else mF) (k - (r0 + 1 + x) * j) else 0) =
            ∑ x ∈ Finset.range rest.length,
            (if binReqU false j (r0 + (x + 1)) ≤ k then rest.getD x 0 * slot (if binNextU false (r0 + (x + 1)) then mT else mF) (k - (r0 + (x + 1)) * j) else 0) :=
          Finset.sum_congr rfl fun x _ => by
            have hx : r0 + 1 + x = r0 + (x + 1) := by omega
            rw [hx]
        rw [hsum_eq]; dsimp [mSrcF]; ring
      · intro k hk; rw [s3 k hk, ns3, hp3.2.2 k hk, List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, add_zero]
        have hsum_eq : ∑ x ∈ Finset.range rest.length,
            (if binReqU true j (r0 + 1 + x) ≤ k then rest.getD x 0 * (slot (if binNextU true (r0 + 1 + x) then dT else dF) (k - (r0 + 1 + x) * j) +
              (r0 + 1 + x) * j * slot (if binNextU true (r0 + 1 + x) then mT else mF) (k - (r0 + 1 + x) * j)) else 0) =
            ∑ x ∈ Finset.range rest.length,
            (if binReqU true j (r0 + (x + 1)) ≤ k then rest.getD x 0 * (slot (if binNextU true (r0 + (x + 1)) then dT else dF) (k - (r0 + (x + 1)) * j) +
              (r0 + (x + 1)) * j * slot (if binNextU true (r0 + (x + 1)) then mT else mF) (k - (r0 + (x + 1)) * j)) else 0) :=
          Finset.sum_congr rfl fun x _ => by
            have hx : r0 + 1 + x = r0 + (x + 1) := by omega
            rw [hx]
        rw [hsum_eq]; dsimp [mSrcT, dSrcT]; ring
      · intro k hk; rw [s4 k hk, ns4, hp4.2.2 k hk, List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, add_zero]
        have hsum_eq : ∑ x ∈ Finset.range rest.length,
            (if binReqU false j (r0 + 1 + x) ≤ k then rest.getD x 0 * (slot (if binNextU false (r0 + 1 + x) then dT else dF) (k - (r0 + 1 + x) * j) +
              (r0 + 1 + x) * j * slot (if binNextU false (r0 + 1 + x) then mT else mF) (k - (r0 + 1 + x) * j)) else 0) =
            ∑ x ∈ Finset.range rest.length,
            (if binReqU false j (r0 + (x + 1)) ≤ k then rest.getD x 0 * (slot (if binNextU false (r0 + (x + 1)) then dT else dF) (k - (r0 + (x + 1)) * j) +
              (r0 + (x + 1)) * j * slot (if binNextU false (r0 + (x + 1)) then mT else mF) (k - (r0 + (x + 1)) * j)) else 0) :=
          Finset.sum_congr rfl fun x _ => by
            have hx : r0 + 1 + x = r0 + (x + 1) := by omega
            rw [hx]
        rw [hsum_eq]; dsimp [mSrcF, dSrcF]; ring
def MDBinSound (deg : ℕ → ℕ) (g : ℕ → ℝ) (E : ℝ) (K : ℕ) (sp : SwarMDSpec) (Bs : List ℕ) : Prop :=
  (∀ p ∈ Bs, deg p = sp.j) ∧
  (∀ r ≤ sp.rCap, sublistWeightSum g Bs r / E ^ (r * sp.j) ≤ (sp.coeffs.getD r 0 : ℝ) / (S : ℝ)) ∧
  (∀ k ≤ K, ∑ r ∈ Finset.Ico (sp.rCap + 1) (k / sp.j + 1),
    sublistWeightSum g Bs r / E ^ (r * sp.j) ≤ (sp.tailC : ℝ) / (S_TAIL : ℝ))
def MDStateValid (M : SwarMDMasks) (deg : ℕ → ℕ) (g : ℕ → ℝ) (Φ0 Ψ0 : Bool → ℕ → ℝ)
    (E : ℝ) (ps : List ℕ) (maxDeg : ℕ) (mT mF dT dF : ℕ) : Prop :=
  mT < B ^ (M.K + 1) ∧ mF < B ^ (M.K + 1) ∧ dT < B ^ (M.K + 1) ∧ dF < B ^ (M.K + 1) ∧
  (∀ k ≤ M.K, slot mT k < 2 ^ M.limMPow) ∧ (∀ k ≤ M.K, slot mF k < 2 ^ M.limMPow) ∧
  (∀ k ≤ M.K, slot dT k < 2 ^ M.limDPow) ∧ (∀ k ≤ M.K, slot dF k < 2 ^ M.limDPow) ∧
  (∀ K_cell ≤ M.K, ∀ (u : Bool) (s : List ℕ), (u = false → maxDeg ≤ K_cell - (s.map deg).sum) →
    tailMassSum deg K_cell g Φ0 u s (retainedWords (binGate deg K_cell) u ps s) ≤
      (slot (if u then mT else mF) (K_cell - (s.map deg).sum) : ℝ) / (S : ℝ) *
        E ^ (K_cell - (s.map deg).sum) ∧
    tailLogSum deg K_cell g Φ0 Ψ0 u s (retainedWords (binGate deg K_cell) u ps s) ≤
      (slot (if u then dT else dF) (K_cell - (s.map deg).sum) : ℝ) / (S : ℝ) *
        E ^ (K_cell - (s.map deg).sum))
theorem checkMDQueries_sound {mT mF dT dF : ℕ} {qs : List MDQuery}
    (h : checkMDQueries mT mF dT dF qs = true) :
    ∀ q ∈ qs, slot (if q.u then mT else mF) q.k ≤ q.limM ∧
      slot (if q.u then dT else dF) q.k ≤ q.limD := by
  induction qs with
  | nil => intro _ hq; nomatch hq
  | cons q rest ih =>
    simp only [checkMDQueries, Bool.and_eq_true, decide_eq_true_eq, slotShift_eq_slot] at h
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact ih h.2 x hx'
private theorem tail_div_lt {tC cap U : ℕ} (htC : tC < S_TAIL) (hcap : cap + 1 ≤ U) :
    (tC * cap + S_TAIL - 1) >>> 64 < U := by
  rw [shiftRight_64_eq_div_STAIL, Nat.div_lt_iff_lt_mul (by rw [S_TAIL_eq_pow2]; positivity)]
  have hpos : 0 < S_TAIL := by rw [S_TAIL_eq_pow2]; positivity
  have hlt : tC * cap + S_TAIL - 1 < tC * cap + S_TAIL := Nat.sub_lt (Nat.add_pos_right _ hpos) (by decide)
  calc tC * cap + S_TAIL - 1 < tC * cap + S_TAIL := hlt
    _ ≤ S_TAIL * cap + S_TAIL := Nat.add_le_add_right (Nat.mul_le_mul_right cap htC.le) S_TAIL
    _ = (cap + 1) * S_TAIL := by ring
    _ ≤ U * S_TAIL := Nat.mul_le_mul_right S_TAIL hcap
private theorem tail_div_ge_real (tC cap : ℕ) :
    (tC : ℝ) / (S_TAIL : ℝ) * ((cap : ℝ) / (S : ℝ)) ≤
      (((tC * cap + S_TAIL - 1) >>> 64 : ℕ) : ℝ) / (S : ℝ) := by
  have h1 := div_ceil_nat_le (tC * cap) S_TAIL (by rw [S_TAIL_eq_pow2]; positivity)
  rw [shiftRight_64_eq_div_STAIL]
  push_cast at h1 ⊢
  calc (tC : ℝ) / (S_TAIL : ℝ) * ((cap : ℝ) / (S : ℝ))
      = ((tC : ℝ) * (cap : ℝ) / (S_TAIL : ℝ)) / (S : ℝ) := by ring
    _ ≤ (((tC * cap + S_TAIL - 1) / S_TAIL : ℕ) : ℝ) / (S : ℝ) :=
      div_le_div_of_nonneg_right h1 (by exact_mod_cast S_pos.le)
private theorem swar_div_add_tail_spec {K r skipTail tVal U : ℕ}
    (hr : r < B ^ (K + 1)) (hrb : ∀ k ≤ K, slot r k ≤ 16 * U112)
    (htU : tVal < U) (hUB : U96 + U < B) :
    let n := swarDivCeil (mkMask K (S - 1)) (mkMask K KEEP_MASK) (B ^ (K + 1) - 1) r +
      tailMask K (mkOnes K) skipTail tVal
    n < B ^ (K + 1) ∧
    ∀ k ≤ K, slot n k = (slot r k + S - 1) / S + (if skipTail ≤ k then tVal else 0) := by
  have hnc : ∀ k ≤ K, slot r k + (S - 1) < B := fun k hk =>
    (Nat.add_le_add_right (hrb k hk) (S - 1)).trans_lt mul16_U112_add_S_lt_B
  obtain ⟨hd_lt, hd_sl⟩ := slot_swarDivCeil hr hnc
  have htB : tVal < B := htU.trans ((Nat.le_add_left U U96).trans_lt hUB)
  obtain ⟨ht_lt, ht_sl⟩ := slot_tailMask (K := K) (skipTail := skipTail) htB
  have hq_lt : ∀ k ≤ K, (slot r k + S - 1) / S < U96 := fun k hk => by
    unfold U96; rw [Nat.div_lt_iff_lt_mul S_pos, mul_comm, ← B_eq_S_mul, Nat.add_sub_assoc S_ge_one]
    exact hnc k hk
  obtain ⟨hn_lt, hn_sl⟩ := slot_add_no_carry hd_lt ht_lt (fun k hk => by
    rw [hd_sl, ht_sl, ite_eq_left hk]
    split_ifs
    · exact (Nat.add_lt_add (hq_lt k hk) htU).trans hUB
    · rw [add_zero]; exact (hq_lt k hk).trans U96_lt_B)
  refine ⟨hn_lt, fun k hk => ?_⟩
  rw [hn_sl, hd_sl, ht_sl, ite_eq_left hk]
  by_cases hs : skipTail ≤ k
  · rw [ite_eq_left ⟨hs, hk⟩, ite_eq_left hs]
  · rw [ite_eq_right (fun h => hs h.1), ite_eq_right hs]
private theorem split_range_le {a b : ℕ} {f : ℕ → ℝ} (hf : ∀ r, 0 ≤ f r) :
    (∑ r ∈ Finset.range b, f r) ≤ (∑ r ∈ Finset.range a, f r) + (∑ r ∈ Finset.Ico a b, f r) := by
  by_cases hle : b ≤ a
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun _ _ _ => hf _
  · have hun : Finset.range a ∪ Finset.Ico a b = Finset.range b := by
      ext r; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range a) (Finset.Ico a b) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    rw [← Finset.sum_union hdisj, hun]
private theorem swarMD_mass_step_le {K j rCap k tailC maxM rVal nVal : ℕ}
    {g : ℕ → ℝ} (hg : ∀ p, 0 ≤ g p) {E : ℝ} (hE : 0 < E) {Bs : List ℕ} {u : Bool}
    {coeffs : List ℕ} {mT mF : ℕ}
    (hj : 0 < j) (hk : k ≤ K)
    (hc_le : ∀ r ≤ rCap, sublistWeightSum g Bs r / E ^ (r * j) ≤ (coeffs.getD r 0 : ℝ) / (S : ℝ))
    (ht_le : ∑ r ∈ Finset.Ico (rCap + 1) (k / j + 1), sublistWeightSum g Bs r / E ^ (r * j) ≤ (tailC : ℝ) / (S_TAIL : ℝ))
    (hmax : ∀ (b : Bool) (t : ℕ), t ≤ K → slot (if b then mT else mF) t ≤ maxM)
    (hr_eq : rVal = ∑ r ∈ Finset.range (rCap + 1),
      if binReqU u j r ≤ k then coeffs.getD r 0 * slot (if binNextU u r then mT else mF) (k - r * j) else 0)
    (hn_eq : nVal = (rVal + S - 1) / S + (if (rCap + 1) * j ≤ k then (tailC * maxM + S_TAIL - 1) >>> 64 else 0)) :
    (∑ r ∈ Finset.range (k / j + 1),
      if binReqU u j r ≤ k then
        sublistWeightSum g Bs r * ((slot (if binNextU u r then mT else mF) (k - r * j) : ℝ) / (S : ℝ) * E ^ (k - r * j))
      else 0) ≤
    (nVal : ℝ) / (S : ℝ) * E ^ k := by
  have hS_posR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos
  have hEk_pos : 0 < E ^ k := pow_pos hE k
  have hpow_sp : ∀ r : ℕ, r * j ≤ k → E ^ (k - r * j) = E ^ k / E ^ (r * j) := fun r hr => by
    rw [eq_div_iff (pow_pos hE _).ne', ← pow_add, Nat.sub_add_cancel hr]
  refine (split_range_le (a := rCap + 1) fun r => by
    by_cases hreq : binReqU u j r ≤ k
    · rw [ite_eq_left hreq]; exact mul_nonneg (sublistWeightSum_nonneg hg Bs r) (by positivity)
    · rw [ite_eq_right hreq]).trans ?_
  have hhead : (∑ r ∈ Finset.range (rCap + 1),
      if binReqU u j r ≤ k then
        sublistWeightSum g Bs r * ((slot (if binNextU u r then mT else mF) (k - r * j) : ℝ) / (S : ℝ) * E ^ (k - r * j))
      else 0) ≤ ((rVal : ℝ) / ((S : ℝ) * (S : ℝ))) * E ^ k := by
    rw [hr_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr_le : r ≤ rCap := by rw [Finset.mem_range] at hr; omega
    by_cases hreq : binReqU u j r ≤ k
    · rw [ite_eq_left hreq, ite_eq_left hreq, hpow_sp r ((binReqU_ge_mul u j r).trans hreq), Nat.cast_mul]
      have h1 : sublistWeightSum g Bs r * ((slot (if binNextU u r then mT else mF) (k - r * j) : ℝ) / (S : ℝ) * (E ^ k / E ^ (r * j))) =
          (sublistWeightSum g Bs r / E ^ (r * j)) * ((slot (if binNextU u r then mT else mF) (k - r * j) : ℝ) / (S : ℝ) * E ^ k) := by ring
      have h2 : (coeffs.getD r 0 : ℝ) * (slot (if binNextU u r then mT else mF) (k - r * j) : ℝ) / ((S : ℝ) * (S : ℝ)) * E ^ k =
          ((coeffs.getD r 0 : ℝ) / (S : ℝ)) * ((slot (if binNextU u r then mT else mF) (k - r * j) : ℝ) / (S : ℝ) * E ^ k) := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right (hc_le r hr_le) (by positivity)
    · rw [ite_eq_right hreq, ite_eq_right hreq]; simp
  set tailM := (tailC * maxM + S_TAIL - 1) >>> 64
  have htail : (∑ r ∈ Finset.Ico (rCap + 1) (k / j + 1),
      if binReqU u j r ≤ k then
        sublistWeightSum g Bs r * ((slot (if binNextU u r then mT else mF) (k - r * j) : ℝ) / (S : ℝ) * E ^ (k - r * j))
      else 0) ≤ (if (rCap + 1) * j ≤ k then (tailM : ℝ) / (S : ℝ) else 0) * E ^ k := by
    by_cases hskip : (rCap + 1) * j ≤ k
    · rw [ite_eq_left hskip]
      calc _ ≤ ∑ r ∈ Finset.Ico (rCap + 1) (k / j + 1),
              (sublistWeightSum g Bs r / E ^ (r * j)) * ((maxM : ℝ) / (S : ℝ) * E ^ k) := by
            refine Finset.sum_le_sum fun r _ => ?_
            by_cases hreq : binReqU u j r ≤ k
            · rw [ite_eq_left hreq, hpow_sp r ((binReqU_ge_mul u j r).trans hreq)]
              have hm_le : (slot (if binNextU u r then mT else mF) (k - r * j) : ℝ) / (S : ℝ) ≤ (maxM : ℝ) / (S : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast hmax _ _ (by omega)) hS_posR.le
              have h1 : sublistWeightSum g Bs r * ((slot (if binNextU u r then mT else mF) (k - r * j) : ℝ) / (S : ℝ) * (E ^ k / E ^ (r * j))) =
                  (sublistWeightSum g Bs r / E ^ (r * j)) * ((slot (if binNextU u r then mT else mF) (k - r * j) : ℝ) / (S : ℝ) * E ^ k) := by ring
              rw [h1]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm_le hEk_pos.le)
                (div_nonneg (sublistWeightSum_nonneg hg Bs r) (pow_pos hE _).le)
            · rw [ite_eq_right hreq]
              exact mul_nonneg (div_nonneg (sublistWeightSum_nonneg hg Bs r) (pow_pos hE _).le) (by positivity)
        _ = (∑ r ∈ Finset.Ico (rCap + 1) (k / j + 1), sublistWeightSum g Bs r / E ^ (r * j)) * ((maxM : ℝ) / (S : ℝ) * E ^ k) := by
            rw [← Finset.sum_mul]
        _ ≤ ((tailC : ℝ) / (S_TAIL : ℝ)) * ((maxM : ℝ) / (S : ℝ) * E ^ k) := mul_le_mul_of_nonneg_right ht_le (by positivity)
        _ = ((tailC : ℝ) / (S_TAIL : ℝ) * ((maxM : ℝ) / (S : ℝ))) * E ^ k := by ring
        _ ≤ ((tailM : ℝ) / (S : ℝ)) * E ^ k := mul_le_mul_of_nonneg_right (tail_div_ge_real tailC maxM) hEk_pos.le
    · rw [ite_eq_right hskip, zero_mul]
      have hemp : Finset.Ico (rCap + 1) (k / j + 1) = ∅ := Finset.Ico_eq_empty (by
        have : k / j < rCap + 1 := (Nat.div_lt_iff_lt_mul hj).mpr (by omega); omega)
      rw [hemp, Finset.sum_empty]
  have hceil : (rVal : ℝ) / ((S : ℝ) * (S : ℝ)) ≤ (((rVal + S - 1) / S : ℕ) : ℝ) / (S : ℝ) := by
    rw [← div_div]; exact div_le_div_of_nonneg_right (div_ceil_nat_le rVal S S_pos) hS_posR.le
  have hcomb : (rVal : ℝ) / ((S : ℝ) * (S : ℝ)) + (if (rCap + 1) * j ≤ k then (tailM : ℝ) / (S : ℝ) else 0) ≤ (nVal : ℝ) / (S : ℝ) := by
    rw [hn_eq, Nat.cast_add, add_div]
    by_cases hskip : (rCap + 1) * j ≤ k
    · rw [ite_eq_left hskip, ite_eq_left hskip]; linarith only [hceil]
    · rw [ite_eq_right hskip, ite_eq_right hskip, Nat.cast_zero, zero_div, add_zero, add_zero]; exact hceil
  calc _ ≤ ((rVal : ℝ) / ((S : ℝ) * (S : ℝ))) * E ^ k + (if (rCap + 1) * j ≤ k then (tailM : ℝ) / (S : ℝ) else 0) * E ^ k := add_le_add hhead htail
    _ = ((rVal : ℝ) / ((S : ℝ) * (S : ℝ)) + (if (rCap + 1) * j ≤ k then (tailM : ℝ) / (S : ℝ) else 0)) * E ^ k := by ring
    _ ≤ (nVal : ℝ) / (S : ℝ) * E ^ k := mul_le_mul_of_nonneg_right hcomb hEk_pos.le
private theorem swarMD_log_step_le {K j rCap k tailC maxM maxD rVal nVal : ℕ}
    {g : ℕ → ℝ} (hg : ∀ p, 0 ≤ g p) {E : ℝ} (hE : 0 < E) {Bs : List ℕ} {u : Bool}
    {coeffs : List ℕ} {mT mF dT dF : ℕ}
    (hj : 0 < j) (hk : k ≤ K)
    (hc_le : ∀ r ≤ rCap, sublistWeightSum g Bs r / E ^ (r * j) ≤ (coeffs.getD r 0 : ℝ) / (S : ℝ))
    (ht_le : ∑ r ∈ Finset.Ico (rCap + 1) (k / j + 1), sublistWeightSum g Bs r / E ^ (r * j) ≤ (tailC : ℝ) / (S_TAIL : ℝ))
    (hmaxM : ∀ (b : Bool) (t : ℕ), t ≤ K → slot (if b then mT else mF) t ≤ maxM)
    (hmaxD : ∀ (b : Bool) (t : ℕ), t ≤ K → slot (if b then dT else dF) t ≤ maxD)
    (hr_eq : rVal = ∑ r ∈ Finset.range (rCap + 1),
      if binReqU u j r ≤ k then
        coeffs.getD r 0 * (slot (if binNextU u r then dT else dF) (k - r * j) +
          r * j * slot (if binNextU u r then mT else mF) (k - r * j))
      else 0)
    (hn_eq : nVal = (rVal + S - 1) / S + (if (rCap + 1) * j ≤ k then (tailC * (maxD + K * maxM) + S_TAIL - 1) >>> 64 else 0)) :
    (∑ r ∈ Finset.range (k / j + 1),
      if binReqU u j r ≤ k then
        sublistWeightSum g Bs r *
          ((slot (if binNextU u r then dT else dF) (k - r * j) : ℝ) / (S : ℝ) * E ^ (k - r * j) +
           ((r * j : ℕ) : ℝ) * ((slot (if binNextU u r then mT else mF) (k - r * j) : ℝ) / (S : ℝ) * E ^ (k - r * j)))
      else 0) ≤
    (nVal : ℝ) / (S : ℝ) * E ^ k := by
  have hS_posR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos
  have hEk_pos : 0 < E ^ k := pow_pos hE k
  have hpow_sp : ∀ r : ℕ, r * j ≤ k → E ^ (k - r * j) = E ^ k / E ^ (r * j) := fun r hr => by
    rw [eq_div_iff (pow_pos hE _).ne', ← pow_add, Nat.sub_add_cancel hr]
  refine (split_range_le (a := rCap + 1) fun r => by
    by_cases hreq : binReqU u j r ≤ k
    · rw [ite_eq_left hreq]; exact mul_nonneg (sublistWeightSum_nonneg hg Bs r) (by positivity)
    · rw [ite_eq_right hreq]).trans ?_
  have hhead : (∑ r ∈ Finset.range (rCap + 1),
      if binReqU u j r ≤ k then
        sublistWeightSum g Bs r *
          ((slot (if binNextU u r then dT else dF) (k - r * j) : ℝ) / (S : ℝ) * E ^ (k - r * j) +
           ((r * j : ℕ) : ℝ) * ((slot (if binNextU u r then mT else mF) (k - r * j) : ℝ) / (S : ℝ) * E ^ (k - r * j)))
      else 0) ≤ ((rVal : ℝ) / ((S : ℝ) * (S : ℝ))) * E ^ k := by
    rw [hr_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr_le : r ≤ rCap := by rw [Finset.mem_range] at hr; omega
    by_cases hreq : binReqU u j r ≤ k
    · rw [ite_eq_left hreq, ite_eq_left hreq, hpow_sp r ((binReqU_ge_mul u j r).trans hreq)]
      have h1 : sublistWeightSum g Bs r *
            ((slot (if binNextU u r then dT else dF) (k - r * j) : ℝ) / (S : ℝ) * (E ^ k / E ^ (r * j)) +
             ((r * j : ℕ) : ℝ) * ((slot (if binNextU u r then mT else mF) (k - r * j) : ℝ) / (S : ℝ) * (E ^ k / E ^ (r * j)))) =
          (sublistWeightSum g Bs r / E ^ (r * j)) *
            (((slot (if binNextU u r then dT else dF) (k - r * j) : ℝ) +
              ((r * j : ℕ) : ℝ) * (slot (if binNextU u r then mT else mF) (k - r * j) : ℝ)) / (S : ℝ) * E ^ k) := by ring
      have h2 : ((coeffs.getD r 0 * (slot (if binNextU u r then dT else dF) (k - r * j) +
              r * j * slot (if binNextU u r then mT else mF) (k - r * j)) : ℕ) : ℝ) / ((S : ℝ) * (S : ℝ)) * E ^ k =
          ((coeffs.getD r 0 : ℝ) / (S : ℝ)) *
            (((slot (if binNextU u r then dT else dF) (k - r * j) : ℝ) +
              ((r * j : ℕ) : ℝ) * (slot (if binNextU u r then mT else mF) (k - r * j) : ℝ)) / (S : ℝ) * E ^ k) := by
        push_cast; ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right (hc_le r hr_le) (by positivity)
    · rw [ite_eq_right hreq, ite_eq_right hreq]; simp
  set tailD := (tailC * (maxD + K * maxM) + S_TAIL - 1) >>> 64
  have htail : (∑ r ∈ Finset.Ico (rCap + 1) (k / j + 1),
      if binReqU u j r ≤ k then
        sublistWeightSum g Bs r *
          ((slot (if binNextU u r then dT else dF) (k - r * j) : ℝ) / (S : ℝ) * E ^ (k - r * j) +
           ((r * j : ℕ) : ℝ) * ((slot (if binNextU u r then mT else mF) (k - r * j) : ℝ) / (S : ℝ) * E ^ (k - r * j)))
      else 0) ≤ (if (rCap + 1) * j ≤ k then (tailD : ℝ) / (S : ℝ) else 0) * E ^ k := by
    by_cases hskip : (rCap + 1) * j ≤ k
    · rw [ite_eq_left hskip]
      calc _ ≤ ∑ r ∈ Finset.Ico (rCap + 1) (k / j + 1),
              (sublistWeightSum g Bs r / E ^ (r * j)) * (((maxD + K * maxM : ℕ) : ℝ) / (S : ℝ) * E ^ k) := by
            refine Finset.sum_le_sum fun r _ => ?_
            by_cases hreq : binReqU u j r ≤ k
            · rw [ite_eq_left hreq]
              have hrjk : r * j ≤ k := (binReqU_ge_mul u j r).trans hreq
              rw [hpow_sp r hrjk]
              have hnat_le : slot (if binNextU u r then dT else dF) (k - r * j) +
                  r * j * slot (if binNextU u r then mT else mF) (k - r * j) ≤ maxD + K * maxM :=
                Nat.add_le_add (hmaxD _ _ (by omega)) (Nat.mul_le_mul (hrjk.trans hk) (hmaxM _ _ (by omega)))
              have hR_le : ((slot (if binNextU u r then dT else dF) (k - r * j) : ℝ) +
                  ((r * j : ℕ) : ℝ) * (slot (if binNextU u r then mT else mF) (k - r * j) : ℝ)) / (S : ℝ) ≤
                  ((maxD + K * maxM : ℕ) : ℝ) / (S : ℝ) := by
                refine div_le_div_of_nonneg_right ?_ hS_posR.le
                exact_mod_cast hnat_le
              have h1 : sublistWeightSum g Bs r *
                    ((slot (if binNextU u r then dT else dF) (k - r * j) : ℝ) / (S : ℝ) * (E ^ k / E ^ (r * j)) +
                     ((r * j : ℕ) : ℝ) * ((slot (if binNextU u r then mT else mF) (k - r * j) : ℝ) / (S : ℝ) * (E ^ k / E ^ (r * j)))) =
                  (sublistWeightSum g Bs r / E ^ (r * j)) *
                    ((((slot (if binNextU u r then dT else dF) (k - r * j) : ℝ) +
                      ((r * j : ℕ) : ℝ) * (slot (if binNextU u r then mT else mF) (k - r * j) : ℝ)) / (S : ℝ)) * E ^ k) := by ring
              rw [h1]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR_le hEk_pos.le)
                (div_nonneg (sublistWeightSum_nonneg hg Bs r) (pow_pos hE _).le)
            · rw [ite_eq_right hreq]
              exact mul_nonneg (div_nonneg (sublistWeightSum_nonneg hg Bs r) (pow_pos hE _).le) (by positivity)
        _ = (∑ r ∈ Finset.Ico (rCap + 1) (k / j + 1), sublistWeightSum g Bs r / E ^ (r * j)) *
              (((maxD + K * maxM : ℕ) : ℝ) / (S : ℝ) * E ^ k) := by rw [← Finset.sum_mul]
        _ ≤ ((tailC : ℝ) / (S_TAIL : ℝ)) * (((maxD + K * maxM : ℕ) : ℝ) / (S : ℝ) * E ^ k) :=
            mul_le_mul_of_nonneg_right ht_le (by positivity)
        _ = ((tailC : ℝ) / (S_TAIL : ℝ) * (((maxD + K * maxM : ℕ) : ℝ) / (S : ℝ))) * E ^ k := by ring
        _ ≤ ((tailD : ℝ) / (S : ℝ)) * E ^ k := mul_le_mul_of_nonneg_right (tail_div_ge_real tailC _) hEk_pos.le
    · rw [ite_eq_right hskip, zero_mul]
      have hemp : Finset.Ico (rCap + 1) (k / j + 1) = ∅ := Finset.Ico_eq_empty (by
        have : k / j < rCap + 1 := (Nat.div_lt_iff_lt_mul hj).mpr (by omega); omega)
      rw [hemp, Finset.sum_empty]
  have hceil : (rVal : ℝ) / ((S : ℝ) * (S : ℝ)) ≤ (((rVal + S - 1) / S : ℕ) : ℝ) / (S : ℝ) := by
    rw [← div_div]; exact div_le_div_of_nonneg_right (div_ceil_nat_le rVal S S_pos) hS_posR.le
  have hcomb : (rVal : ℝ) / ((S : ℝ) * (S : ℝ)) + (if (rCap + 1) * j ≤ k then (tailD : ℝ) / (S : ℝ) else 0) ≤ (nVal : ℝ) / (S : ℝ) := by
    rw [hn_eq, Nat.cast_add, add_div]
    by_cases hskip : (rCap + 1) * j ≤ k
    · rw [ite_eq_left hskip, ite_eq_left hskip]; linarith only [hceil]
    · rw [ite_eq_right hskip, ite_eq_right hskip, Nat.cast_zero, zero_div, add_zero, add_zero]; exact hceil
  calc _ ≤ ((rVal : ℝ) / ((S : ℝ) * (S : ℝ))) * E ^ k + (if (rCap + 1) * j ≤ k then (tailD : ℝ) / (S : ℝ) else 0) * E ^ k := add_le_add hhead htail
    _ = ((rVal : ℝ) / ((S : ℝ) * (S : ℝ)) + (if (rCap + 1) * j ≤ k then (tailD : ℝ) / (S : ℝ) else 0)) * E ^ k := by ring
    _ ≤ (nVal : ℝ) / (S : ℝ) * E ^ k := mul_le_mul_of_nonneg_right hcomb hEk_pos.le
private theorem swarMD_single_step_sound {M : SwarMDMasks} (hM : M.Valid)
    {deg : ℕ → ℕ} {g : ℕ → ℝ} (hg : ∀ p, 0 ≤ g p) {Φ0 Ψ0 : Bool → ℕ → ℝ}
    {E : ℝ} (hE : 0 < E)
    {ps Bs : List ℕ} {maxDeg : ℕ} {sp : SwarMDSpec}
    (hmono : maxDeg ≤ sp.j) (hbin : MDBinSound deg g E M.K sp Bs)
    {mT mF dT dF : ℕ} (hst : MDStateValid M deg g Φ0 Ψ0 E ps maxDeg mT mF dT dF)
    (hsp_ok : (0 < sp.j) ∧ sp.coeffs.length = sp.rCap + 1 ∧ sp.tailC < 18446744073709551616 ∧ coeffsOk sp.coeffs 0 = true) :
    let res := swarMDStepLoop M.K M.maskAll mT mF dT dF sp.j 0 sp.coeffs 0 0 0 0
    let maxM := 1 <<< M.limMPow
    let maxD := 1 <<< M.limDPow
    let tailM := (sp.tailC * maxM + S_TAIL - 1) >>> 64
    let tailD := (sp.tailC * (maxD + M.K * maxM) + S_TAIL - 1) >>> 64
    let skipTail := (sp.rCap + 1) * sp.j
    let tm := tailMask M.K M.maskOnes skipTail tailM
    let td := tailMask M.K M.maskOnes skipTail tailD
    let nMT := swarDivCeil M.maskLow M.maskKeep M.maskAll res.1 + tm
    let nMF := swarDivCeil M.maskLow M.maskKeep M.maskAll res.2.1 + tm
    let nDT := swarDivCeil M.maskLow M.maskKeep M.maskAll res.2.2.1 + td
    let nDF := swarDivCeil M.maskLow M.maskKeep M.maskAll res.2.2.2 + td
    Nat.land nMT M.maskLimM = 0 → Nat.land nMF M.maskLimM = 0 →
    Nat.land nDT M.maskLimD = 0 → Nat.land nDF M.maskLimD = 0 →
    MDStateValid M deg g Φ0 Ψ0 E (Bs ++ ps) sp.j nMT nMF nDT nDF := by
  dsimp only
  obtain ⟨hlimM, hlimD, hMK, hOnes, hLow, hKeep, hAll, hMaskM, hMaskD⟩ := hM
  obtain ⟨hmT_lt, hmF_lt, hdT_lt, hdF_lt, hmT_b, hmF_b, hdT_b, hdF_b, hsem⟩ := hst
  obtain ⟨hj_pos, hclen, htailC_lt, hok⟩ := hsp_ok
  have hM64 : ∀ k ≤ M.K, slot mT k < U64 := fun k hk => (hmT_b k hk).trans_le (Nat.pow_le_pow_right (by decide) hlimM)
  have hMF64 : ∀ k ≤ M.K, slot mF k < U64 := fun k hk => (hmF_b k hk).trans_le (Nat.pow_le_pow_right (by decide) hlimM)
  have hD64 : ∀ k ≤ M.K, slot dT k < U64 := fun k hk => (hdT_b k hk).trans_le (Nat.pow_le_pow_right (by decide) hlimD)
  have hDF64 : ∀ k ≤ M.K, slot dF k < U64 := fun k hk => (hdF_b k hk).trans_le (Nat.pow_le_pow_right (by decide) hlimD)
  have hloop := swarMDStepLoop_spec (j := sp.j) hMK hmT_lt hmF_lt hdT_lt hdF_lt hM64 hMF64 hD64 hDF64
    sp.coeffs 0 0 0 0 0 hok (pow_pos B_pos _) (pow_pos B_pos _) (pow_pos B_pos _) (pow_pos B_pos _)
    (fun k _ => by simp [slot]) (fun k _ => by simp [slot])
    (fun k _ => by simp [slot]) (fun k _ => by simp [slot])
  rw [← hAll] at hloop
  set res := swarMDStepLoop M.K M.maskAll mT mF dT dF sp.j 0 sp.coeffs 0 0 0 0
  obtain ⟨hr1, hr2, hr3, hr4, hb1, hb2, hb3, hb4, hs1, hs2, hs3, hs4⟩ := hloop
  have hclen16 : sp.coeffs.length ≤ 16 := (coeffsOk_spec sp.coeffs 0 hok).1
  have hrb : ∀ r : ℕ, (∀ k ≤ M.K, slot r k ≤ (0 + sp.coeffs.length) * U112) → ∀ k ≤ M.K, slot r k ≤ 16 * U112 :=
    fun r h k hk => (Nat.zero_add _ ▸ h k hk).trans (Nat.mul_le_mul_right U112 hclen16)
  set maxM := 1 <<< M.limMPow
  set maxD := 1 <<< M.limDPow
  have hmaxM_eq : maxM = 2 ^ M.limMPow := by dsimp [maxM]; rw [Nat.shiftLeft_eq, one_mul]
  have hmaxD_eq : maxD = 2 ^ M.limDPow := by dsimp [maxD]; rw [Nat.shiftLeft_eq, one_mul]
  have hSTAIL_val : S_TAIL = 18446744073709551616 := by rw [S_TAIL_eq_pow2]; norm_num
  have htC : sp.tailC < S_TAIL := htailC_lt.trans_eq hSTAIL_val.symm
  have htailM_lt : (sp.tailC * maxM + S_TAIL - 1) >>> 64 < U65 :=
    tail_div_lt htC ((Nat.add_le_add_right (by rw [hmaxM_eq]; exact Nat.pow_le_pow_right (by decide) hlimM) 1).trans U64_add_one_le_U65)
  have htailD_lt : (sp.tailC * (maxD + M.K * maxM) + S_TAIL - 1) >>> 64 < U78 :=
    tail_div_lt htC ((Nat.add_le_add_right (Nat.add_le_add
      (by rw [hmaxD_eq]; exact Nat.pow_le_pow_right (by decide) hlimD)
      (Nat.mul_le_mul hMK.le (by rw [hmaxM_eq]; exact Nat.pow_le_pow_right (by decide) hlimM))) 1).trans U64_comb_add_one_le_U78)
  have hn1 := swar_div_add_tail_spec (skipTail := (sp.rCap + 1) * sp.j) hr1 (hrb _ hb1) htailM_lt U96_add_U65_lt_B
  have hn2 := swar_div_add_tail_spec (skipTail := (sp.rCap + 1) * sp.j) hr2 (hrb _ hb2) htailM_lt U96_add_U65_lt_B
  have hn3 := swar_div_add_tail_spec (skipTail := (sp.rCap + 1) * sp.j) hr3 (hrb _ hb3) htailD_lt U96_add_U78_lt_B
  have hn4 := swar_div_add_tail_spec (skipTail := (sp.rCap + 1) * sp.j) hr4 (hrb _ hb4) htailD_lt U96_add_U78_lt_B
  rw [← hLow, ← hKeep, ← hAll, ← hOnes] at hn1 hn2 hn3 hn4
  intro hgMT hgMF hgDT hgDF
  refine ⟨hn1.1, hn2.1, hn3.1, hn4.1,
    slot_lt_pow2_of_guard (by omega) hn1.1 (hMaskM ▸ hgMT),
    slot_lt_pow2_of_guard (by omega) hn2.1 (hMaskM ▸ hgMF),
    slot_lt_pow2_of_guard (by omega) hn3.1 (hMaskD ▸ hgDT),
    slot_lt_pow2_of_guard (by omega) hn4.1 (hMaskD ▸ hgDF), ?_⟩
  intro K_cell hKc u s hinv
  set k := K_cell - (s.map deg).sum
  have hkM : k ≤ M.K := (Nat.sub_le _ _).trans hKc
  have hcol := single_bin_collapse_mass_log (K := K_cell) hj_pos hg ps Φ0 Ψ0
    (fun b t => (slot (if b then mT else mF) t : ℝ) / (S : ℝ) * E ^ t)
    (fun b t => (slot (if b then dT else dF) t : ℝ) / (S : ℝ) * E ^ t)
    (fun b s' hs' => hsem K_cell hKc b s' (fun hb => hmono.trans (hs' hb))) Bs hbin.1 u s hinv
  have hmaxM_b : ∀ (b : Bool) (t : ℕ), t ≤ M.K → slot (if b then mT else mF) t ≤ maxM := fun b t ht => by
    rw [hmaxM_eq]; cases b <;> [exact (hmF_b t ht).le; exact (hmT_b t ht).le]
  have hmaxD_b : ∀ (b : Bool) (t : ℕ), t ≤ M.K → slot (if b then dT else dF) t ≤ maxD := fun b t ht => by
    rw [hmaxD_eq]; cases b <;> [exact (hdF_b t ht).le; exact (hdT_b t ht).le]
  constructor
  · cases u
    · refine hcol.1.trans (swarMD_mass_step_le (rVal := slot res.2.1 k) hg hE hj_pos hkM
        hbin.2.1 (hbin.2.2 k hkM) hmaxM_b (by simpa [hclen, slot] using hs2 k hkM) (hn2.2 k hkM))
    · refine hcol.1.trans (swarMD_mass_step_le (rVal := slot res.1 k) hg hE hj_pos hkM
        hbin.2.1 (hbin.2.2 k hkM) hmaxM_b (by simpa [hclen, slot] using hs1 k hkM) (hn1.2 k hkM))
  · cases u
    · refine hcol.2.trans (swarMD_log_step_le (rVal := slot res.2.2.2 k) hg hE hj_pos hkM
        hbin.2.1 (hbin.2.2 k hkM) hmaxM_b hmaxD_b (by simpa [hclen, slot] using hs4 k hkM) (hn4.2 k hkM))
    · refine hcol.2.trans (swarMD_log_step_le (rVal := slot res.2.2.1 k) hg hE hj_pos hkM
        hbin.2.1 (hbin.2.2 k hkM) hmaxM_b hmaxD_b (by simpa [hclen, slot] using hs3 k hkM) (hn3.2 k hkM))
def prefixBins (ps0 : List ℕ) : List (List ℕ) → ℕ → List ℕ
  | [], _ => ps0
  | Bs :: _, 0 => Bs ++ ps0
  | Bs :: rest, n + 1 => prefixBins (Bs ++ ps0) rest n
theorem runMDStream_sound {M : SwarMDMasks} (hM : M.Valid)
    {deg : ℕ → ℕ} {g : ℕ → ℝ} (hg : ∀ p, 0 ≤ g p) {Φ0 Ψ0 : Bool → ℕ → ℝ}
    {E : ℝ} (hE : 0 < E) :
    ∀ (steps : List (SwarMDSpec × List MDQuery)) (bins : List (List ℕ))
      (ps0 : List ℕ) (maxDeg0 mT0 mF0 dT0 dF0 : ℕ) (hlen : steps.length = bins.length),
      (∀ i (hi : i < steps.length),
        (if i = 0 then maxDeg0 else (steps[i - 1]'(by omega)).1.j) ≤ (steps[i]'hi).1.j ∧
        MDBinSound deg g E M.K (steps[i]'hi).1 (bins[i]'(by omega))) →
      MDStateValid M deg g Φ0 Ψ0 E ps0 maxDeg0 mT0 mF0 dT0 dF0 →
      runMDStream M steps mT0 mF0 dT0 dF0 = true →
      ∀ (i : ℕ) (hi : i < steps.length) (q : MDQuery), q ∈ (steps[i]'hi).2 →
        q.k ≤ M.K → (q.u = false → (steps[i]'hi).1.j ≤ q.k) →
        let ps_i := prefixBins ps0 bins i
        tailMassSum deg q.k g Φ0 q.u [] (retainedWords (binGate deg q.k) q.u ps_i []) ≤
          (q.limM : ℝ) / (S : ℝ) * E ^ q.k ∧
        tailLogSum deg q.k g Φ0 Ψ0 q.u [] (retainedWords (binGate deg q.k) q.u ps_i []) ≤
          (q.limD : ℝ) / (S : ℝ) * E ^ q.k := by
  intro steps
  induction steps with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ i hi; simp at hi
  | cons hd rest ih =>
    intro bins ps0 maxDeg0 mT0 mF0 dT0 dF0 hlen hbins hst0 hrun
    cases bins with
    | nil => simp at hlen
    | cons Bs brest =>
      obtain ⟨sp, qs⟩ := hd
      have hbin0 := hbins 0 (by simp)
      simp only [↓reduceIte, List.getElem_cons_zero] at hbin0
      unfold runMDStream at hrun; dsimp only at hrun
      by_cases hchk : (0 < sp.j) && (sp.coeffs.length == sp.rCap + 1) &&
          (sp.tailC < 18446744073709551616) && coeffsOk sp.coeffs 0
      · rw [hchk, Bool.not_true, ite_eq_right (by decide)] at hrun
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
        obtain ⟨⟨⟨hj0, hcl⟩, htl⟩, hok⟩ := hchk
        split_ifs at hrun with hguard
        simp only [Bool.and_eq_true, beq_iff_eq] at hguard
        obtain ⟨⟨⟨⟨hg1, hg2⟩, hg3⟩, hg4⟩, hqs_ok⟩ := hguard
        have hst1 := swarMD_single_step_sound hM hg hE hbin0.1 hbin0.2 hst0
          ⟨hj0, hcl, htl, hok⟩ hg1 hg2 hg3 hg4
        intro i hi q hq hqk hqu
        cases i with
        | zero =>
          simp only [prefixBins, List.getElem_cons_zero] at hq hqu ⊢
          obtain ⟨hm_le, hd_le⟩ := checkMDQueries_sound hqs_ok q hq
          have hsem := hst1.2.2.2.2.2.2.2.2 q.k hqk q.u [] (by simpa using hqu)
          simp only [List.map_nil, List.sum_nil, Nat.sub_zero] at hsem
          have hS_nn : (0 : ℝ) ≤ (S : ℝ) := by positivity
          have hE_nn : 0 ≤ E ^ q.k := (pow_pos hE q.k).le
          exact ⟨hsem.1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hm_le) hS_nn) hE_nn),
            hsem.2.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hd_le) hS_nn) hE_nn)⟩
        | succ i' =>
          simp only [prefixBins, List.getElem_cons_succ] at hq hqu ⊢
          have hlen' : rest.length = brest.length := by simp at hlen; exact hlen
          have hbins' : ∀ j (hj : j < rest.length),
              (if j = 0 then sp.j else (rest[j - 1]'(by omega)).1.j) ≤ (rest[j]'hj).1.j ∧
              MDBinSound deg g E M.K (rest[j]'hj).1 (brest[j]'(by omega)) := fun j hj => by
            have h := hbins (j + 1) (by simp; omega)
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel, List.getElem_cons_succ] at h
            cases j <;> exact h
          exact ih brest (Bs ++ ps0) sp.j _ _ _ _ hlen' hbins' hst1 hrun i' (by simp at hi; omega) q hq hqk hqu
      · rw [Bool.eq_false_iff.mpr hchk, Bool.not_false, ite_eq_left rfl] at hrun; simp at hrun
private theorem gap_step_piece_spec {K c src j r0 : ℕ} (u : Bool)
    (hc : c < U34) (hsrc : src < B ^ (K + 1)) (hb : ∀ k ≤ K, slot src k < U64) :
    let req := binReqU u j r0
    let rj := r0 * j
    let p := if req ≤ K then Nat.land ((c * (src >>> ((req - rj) * 128))) <<< (req * 128)) (B ^ (K + 1) - 1) else 0
    let rr := if (if u then Nat.mod r0 2 == 1 else (2 ≤ r0) && (Nat.mod r0 2 == 0)) then
      rangeMask K (mkOnes K) (gapRejLo u j r0) req (c * S) else 0
    p < B ^ (K + 1) ∧ rr < B ^ (K + 1) ∧
    (∀ k ≤ K, slot p k + slot rr k < U112) ∧
    (∀ k ≤ K, slot p k + slot rr k =
      if req ≤ k then c * slot src (k - rj)
      else if gapRejCond u r0 ∧ gapRejLo u j r0 ≤ k then c * S else 0) := by
  have hc64_lt : c * U64 < U112 :=
    (Nat.mul_le_mul_left c (Nat.le_add_right U64 S)).trans_lt
      (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hc (Nat.add_pos_left U64_pos S)) gap_unit_lt.le)
  have hcS_lt : c * S < U112 :=
    (Nat.mul_le_mul_left c (Nat.le_add_left S U64)).trans_lt
      (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hc (Nat.add_pos_left U64_pos S)) gap_unit_lt.le)
  have hc64_B : c * U64 < B := hc64_lt.trans U112_lt_B
  have hcS_B : c * S < B := hcS_lt.trans U112_lt_B
  dsimp only
  set req := binReqU u j r0
  set rj := r0 * j
  have hp : (if req ≤ K then Nat.land ((c * (src >>> ((req - rj) * 128))) <<< (req * 128)) (B ^ (K + 1) - 1) else 0) < B ^ (K + 1) ∧
      ∀ k ≤ K, slot (if req ≤ K then Nat.land ((c * (src >>> ((req - rj) * 128))) <<< (req * 128)) (B ^ (K + 1) - 1) else 0) k =
        if req ≤ k then c * slot src (k - rj) else 0 := by
    by_cases h : req ≤ K
    · rw [ite_eq_left h]
      obtain ⟨hlt, hsl⟩ := slot_shift_mul_land_spec hsrc hb hc64_B (binReqU_ge_mul u j r0)
      refine ⟨hlt, fun k hk => by rw [hsl k]; by_cases hr : req ≤ k <;> [rw [ite_eq_left ⟨hr, hk⟩, ite_eq_left hr]; rw [ite_eq_right (fun hx => hr hx.1), ite_eq_right hr]]⟩
    · rw [ite_eq_right h]
      refine ⟨pow_pos B_pos _, fun k hk => by simp only [slot, Nat.zero_div, Nat.zero_mod]; rw [ite_eq_right (by omega)]⟩
  have hrc_iff : ((if u then Nat.mod r0 2 == 1 else (2 ≤ r0) && (Nat.mod r0 2 == 0)) = true) ↔ gapRejCond u r0 := by
    cases u <;> simp [gapRejCond]
  have hrr : (if (if u then Nat.mod r0 2 == 1 else (2 ≤ r0) && (Nat.mod r0 2 == 0)) then
        rangeMask K (mkOnes K) (gapRejLo u j r0) req (c * S) else 0) < B ^ (K + 1) ∧
      ∀ k ≤ K, slot (if (if u then Nat.mod r0 2 == 1 else (2 ≤ r0) && (Nat.mod r0 2 == 0)) then
        rangeMask K (mkOnes K) (gapRejLo u j r0) req (c * S) else 0) k =
        if ¬ (req ≤ k) ∧ gapRejCond u r0 ∧ gapRejLo u j r0 ≤ k then c * S else 0 := by
    by_cases hcond : gapRejCond u r0
    · rw [ite_eq_left (hrc_iff.mpr hcond)]
      obtain ⟨hlt, hsl⟩ := slot_rangeMask (K := K) (lo := gapRejLo u j r0) (hi := req) hcS_B
      refine ⟨hlt, fun k hk => ?_⟩
      rw [hsl k]
      by_cases hlo : gapRejLo u j r0 ≤ k <;> by_cases hhi : k < req
      · rw [ite_eq_left ⟨hlo, hhi, hk⟩, ite_eq_left ⟨not_le.mpr hhi, hcond, hlo⟩]
      · rw [ite_eq_right (fun h => hhi h.2.1), ite_eq_right (fun h => h.1 (Nat.not_lt.mp hhi))]
      · rw [ite_eq_right (fun h => hlo h.1), ite_eq_right (fun h => hlo h.2.2)]
      · rw [ite_eq_right (fun h => hlo h.1), ite_eq_right (fun h => hlo h.2.2)]
    · have hf : (if u then Nat.mod r0 2 == 1 else (2 ≤ r0) && (Nat.mod r0 2 == 0)) = false :=
        Bool.eq_false_iff.mpr (mt hrc_iff.mp hcond)
      rw [ite_eq_right (by simp [hf])]
      refine ⟨pow_pos B_pos _, fun k _ => by simp only [slot, Nat.zero_div, Nat.zero_mod]; rw [ite_eq_right (fun h => hcond h.2.1)]⟩
  refine ⟨hp.1, hrr.1, fun k hk => ?_, fun k hk => ?_⟩
  · rw [hp.2 k hk, hrr.2 k hk]
    by_cases hr : req ≤ k
    · rw [ite_eq_left hr, ite_eq_right (fun h => h.1 hr), add_zero]
      exact (Nat.mul_le_mul_left c (hb (k - rj) (by omega)).le).trans_lt hc64_lt
    · rw [ite_eq_right hr, zero_add]; split_ifs
      · exact hcS_lt
      · exact U112_pos
  · rw [hp.2 k hk, hrr.2 k hk]
    by_cases hr : req ≤ k
    · rw [ite_eq_left hr, ite_eq_left hr, ite_eq_right (fun h => h.1 hr), add_zero]
    · rw [ite_eq_right hr, ite_eq_right hr, zero_add]
      by_cases hrc : gapRejCond u r0 ∧ gapRejLo u j r0 ≤ k
      · rw [ite_eq_left ⟨hr, hrc⟩, ite_eq_left hrc]
      · rw [ite_eq_right (fun h => hrc h.2), ite_eq_right hrc]
theorem swarGapStepLoop_spec {K j : ℕ} {gU gL : ℕ}
    (hgU_lt : gU < B ^ (K + 1)) (hgL_lt : gL < B ^ (K + 1))
    (hgU_b : ∀ k ≤ K, slot gU k < U64) (hgL_b : ∀ k ≤ K, slot gL k < U64) :
    ∀ (cs : List ℕ) (r0 aU aL : ℕ),
      coeffsOk cs r0 = true →
      aU < B ^ (K + 1) → aL < B ^ (K + 1) →
      (∀ k ≤ K, slot aU k ≤ r0 * U112) →
      (∀ k ≤ K, slot aL k ≤ r0 * U112) →
      let res := swarGapStepLoop K (mkOnes K) (B ^ (K + 1) - 1) gU gL j r0 cs aU aL
      res.1 < B ^ (K + 1) ∧ res.2 < B ^ (K + 1) ∧
      (∀ k ≤ K, slot res.1 k ≤ (r0 + cs.length) * U112) ∧
      (∀ k ≤ K, slot res.2 k ≤ (r0 + cs.length) * U112) ∧
      (∀ k ≤ K, slot res.1 k = slot aU k +
        ∑ i ∈ Finset.range cs.length,
          (if binReqU true j (r0 + i) ≤ k then
            cs.getD i 0 * slot (if binNextU true (r0 + i) then gU else gL) (k - (r0 + i) * j)
          else if gapRejCond true (r0 + i) ∧ gapRejLo true j (r0 + i) ≤ k then
            cs.getD i 0 * S
          else 0)) ∧
      (∀ k ≤ K, slot res.2 k = slot aL k +
        ∑ i ∈ Finset.range cs.length,
          (if binReqU false j (r0 + i) ≤ k then
            cs.getD i 0 * slot (if binNextU false (r0 + i) then gU else gL) (k - (r0 + i) * j)
          else if gapRejCond false (r0 + i) ∧ gapRejLo false j (r0 + i) ≤ k then
            cs.getD i 0 * S
          else 0)) := by
  intro cs
  induction cs with
  | nil =>
    intro r0 aU aL _ h1 h2 b1 b2
    refine ⟨h1, h2, by simpa [swarGapStepLoop] using b1, by simpa [swarGapStepLoop] using b2,
      fun k _ => by simp [swarGapStepLoop], fun k _ => by simp [swarGapStepLoop]⟩
  | cons c rest ih =>
    intro r0 aU aL hok haU haL baU baL
    obtain ⟨hlen, hall⟩ := coeffsOk_spec (c :: rest) r0 hok
    have hc_lt : c < U34 := hall c List.mem_cons_self
    have hok' : coeffsOk rest (r0 + 1) = true := by
      simp only [coeffsOk, Bool.and_eq_true] at hok; exact hok.2
    have hr0_16 : r0 + 1 ≤ 16 := by simp only [List.length_cons] at hlen; omega
    have hB_bound : (r0 + 1) * U112 < B :=
      (Nat.mul_le_mul_right U112 hr0_16).trans_lt (lt_of_le_of_lt (Nat.le_add_right _ (S - 1)) mul16_U112_add_S_lt_B)
    have hlen_eq : r0 + 1 + rest.length = r0 + (c :: rest).length := by simp; omega
    by_cases hc0 : c = 0
    · subst hc0
      simp only [swarGapStepLoop, beq_self_eq_true, ↓reduceIte]
      have ba1 : ∀ k ≤ K, slot aU k ≤ (r0 + 1) * U112 := fun k hk => (baU k hk).trans (Nat.mul_le_mul_right _ (Nat.le_succ r0))
      have ba2 : ∀ k ≤ K, slot aL k ≤ (r0 + 1) * U112 := fun k hk => (baL k hk).trans (Nat.mul_le_mul_right _ (Nat.le_succ r0))
      obtain ⟨r1, r2, b1, b2, s1, s2⟩ := ih (r0 + 1) aU aL hok' haU haL ba1 ba2
      rw [hlen_eq] at b1 b2
      refine ⟨r1, r2, b1, b2, ?_, ?_⟩
      · intro k hk; rw [s1 k hk, List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, zero_mul, ite_self, add_zero, List.getD_cons_succ]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        have hi : r0 + 1 + i = r0 + (i + 1) := by omega
        rw [hi]
      · intro k hk; rw [s2 k hk, List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, zero_mul, ite_self, add_zero, List.getD_cons_succ]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        have hi : r0 + 1 + i = r0 + (i + 1) := by omega
        rw [hi]
    · have hc0b : (c == 0) = false := beq_false_of_ne hc0
      simp only [swarGapStepLoop, hc0b, Bool.false_eq_true, ↓reduceIte]
      set srcT := if binNextU true r0 then gU else gL
      set srcF := if binNextU false r0 then gU else gL
      have hsT_lt : srcT < B ^ (K + 1) := by dsimp [srcT]; split_ifs <;> assumption
      have hsF_lt : srcF < B ^ (K + 1) := by dsimp [srcF]; split_ifs <;> assumption
      have hsT_b : ∀ k ≤ K, slot srcT k < U64 := fun k hk => by dsimp [srcT]; split_ifs; exact hgU_b k hk; exact hgL_b k hk
      have hsF_b : ∀ k ≤ K, slot srcF k < U64 := fun k hk => by dsimp [srcF]; split_ifs; exact hgU_b k hk; exact hgL_b k hk
      have hU := gap_step_piece_spec true hc_lt hsT_lt hsT_b (j := j) (r0 := r0)
      have hL := gap_step_piece_spec false hc_lt hsF_lt hsF_b (j := j) (r0 := r0)
      simp only [↓reduceIte, Bool.false_eq_true] at hU hL
      have hsb : ∀ u v : ℕ, u ≤ r0 * U112 → v < U112 → u + v ≤ (r0 + 1) * U112 := fun u v hu hv => by
        rw [add_mul, one_mul]; exact Nat.add_le_add hu hv.le
      obtain ⟨na1U, ns1U⟩ := slot_add_no_carry haU hU.1 (fun k hk => (hsb _ _ (baU k hk) ((Nat.le_add_right _ _).trans_lt (hU.2.2.1 k hk))).trans_lt hB_bound)
      obtain ⟨na2U, ns2U⟩ := slot_add_no_carry na1U hU.2.1 (fun k hk => by rw [ns1U, Nat.add_assoc]; exact (hsb _ _ (baU k hk) (hU.2.2.1 k hk)).trans_lt hB_bound)
      obtain ⟨na1L, ns1L⟩ := slot_add_no_carry haL hL.1 (fun k hk => (hsb _ _ (baL k hk) ((Nat.le_add_right _ _).trans_lt (hL.2.2.1 k hk))).trans_lt hB_bound)
      obtain ⟨na2L, ns2L⟩ := slot_add_no_carry na1L hL.2.1 (fun k hk => by rw [ns1L, Nat.add_assoc]; exact (hsb _ _ (baL k hk) (hL.2.2.1 k hk)).trans_lt hB_bound)
      obtain ⟨r1, r2, b1, b2, s1, s2⟩ :=
        ih (r0 + 1) _ _ hok' na2U na2L
          (fun k hk => by rw [ns2U, ns1U, Nat.add_assoc]; exact hsb _ _ (baU k hk) (hU.2.2.1 k hk))
          (fun k hk => by rw [ns2L, ns1L, Nat.add_assoc]; exact hsb _ _ (baL k hk) (hL.2.2.1 k hk))
      rw [hlen_eq] at b1 b2
      refine ⟨r1, r2, b1, b2, ?_, ?_⟩
      · intro k hk; rw [s1 k hk, ns2U, ns1U, List.length_cons, Finset.sum_range_succ']
        have hreU := hU.2.2.2 k hk
        simp only [List.getD_cons_zero, List.getD_cons_succ, add_zero]
        have hsum_eq : ∑ x ∈ Finset.range rest.length,
            (if binReqU true j (r0 + 1 + x) ≤ k then rest.getD x 0 * slot (if binNextU true (r0 + 1 + x) then gU else gL) (k - (r0 + 1 + x) * j)
             else if gapRejCond true (r0 + 1 + x) ∧ gapRejLo true j (r0 + 1 + x) ≤ k then rest.getD x 0 * S else 0) =
            ∑ x ∈ Finset.range rest.length,
            (if binReqU true j (r0 + (x + 1)) ≤ k then rest.getD x 0 * slot (if binNextU true (r0 + (x + 1)) then gU else gL) (k - (r0 + (x + 1)) * j)
             else if gapRejCond true (r0 + (x + 1)) ∧ gapRejLo true j (r0 + (x + 1)) ≤ k then rest.getD x 0 * S else 0) :=
          Finset.sum_congr rfl fun x _ => by
            have hx : r0 + 1 + x = r0 + (x + 1) := by omega
            rw [hx]
        rw [hsum_eq, Nat.add_assoc (slot aU k), hreU]; dsimp [srcT]; ring
      · intro k hk; rw [s2 k hk, ns2L, ns1L, List.length_cons, Finset.sum_range_succ']
        have hreL := hL.2.2.2 k hk
        simp only [List.getD_cons_zero, List.getD_cons_succ, add_zero]
        have hsum_eq : ∑ x ∈ Finset.range rest.length,
            (if binReqU false j (r0 + 1 + x) ≤ k then rest.getD x 0 * slot (if binNextU false (r0 + 1 + x) then gU else gL) (k - (r0 + 1 + x) * j)
             else if gapRejCond false (r0 + 1 + x) ∧ gapRejLo false j (r0 + 1 + x) ≤ k then rest.getD x 0 * S else 0) =
            ∑ x ∈ Finset.range rest.length,
            (if binReqU false j (r0 + (x + 1)) ≤ k then rest.getD x 0 * slot (if binNextU false (r0 + (x + 1)) then gU else gL) (k - (r0 + (x + 1)) * j)
             else if gapRejCond false (r0 + (x + 1)) ∧ gapRejLo false j (r0 + (x + 1)) ≤ k then rest.getD x 0 * S else 0) :=
          Finset.sum_congr rfl fun x _ => by
            have hx : r0 + 1 + x = r0 + (x + 1) := by omega
            rw [hx]
        rw [hsum_eq, Nat.add_assoc (slot aL k), hreL]; dsimp [srcF]; ring
def GapBinSound (deg : ℕ → ℕ) (g : ℕ → ℝ) (K : ℕ) (sp : SwarGapSpec) (Bs : List ℕ) : Prop :=
  (∀ p ∈ Bs, deg p = sp.j ∧ g p < 1) ∧
  (2 ≤ sp.rCap ∨ Bs.length ≤ sp.rCap) ∧
  (∀ r ≤ sp.rCap, sublistWeightSum g Bs r / sieveProduct g Bs ≤ (sp.coeffs.getD r 0 : ℝ) / (S : ℝ)) ∧
  (∀ k ≤ K, ∑ r ∈ Finset.Ico (sp.rCap + 1) (k / sp.j + 2),
    sublistWeightSum g Bs r / sieveProduct g Bs ≤ (sp.tailC : ℝ) / (S_TAIL : ℝ))
def GapStateValid (M : SwarGapMasks) (deg : ℕ → ℕ) (g : ℕ → ℝ)
    (ps : List ℕ) (maxDeg gU gL : ℕ) : Prop :=
  (∀ p ∈ ps, g p < 1) ∧
  gU < B ^ (M.K + 1) ∧ gL < B ^ (M.K + 1) ∧
  (∀ k ≤ M.K, slot gU k < 2 ^ M.limGPow) ∧ (∀ k ≤ M.K, slot gL k < 2 ^ M.limGPow) ∧
  (∀ K_cell ≤ M.K, ∀ (u : Bool) (s : ℕ), (u = false → maxDeg ≤ K_cell - s) →
    gapColumn deg g K_cell ps (some (u, s)) ≤
      ((slot (if u then gU else gL) (K_cell - s) : ℝ) / (S : ℝ)) * sieveProduct g ps)
theorem checkGapQueries_sound {gU gL : ℕ} {qs : List GapQuery}
    (h : checkGapQueries gU gL qs = true) :
    ∀ q ∈ qs, slot (if q.u then gU else gL) q.k ≤ q.limG := by
  induction qs with
  | nil => intro _ hq; nomatch hq
  | cons q rest ih =>
    simp only [checkGapQueries, Bool.and_eq_true, decide_eq_true_eq, slotShift_eq_slot] at h
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact ih h.2 x hx'
private theorem sublistWeightSum_zero_of_gt_len (g : ℕ → ℝ) :
    ∀ (Bs : List ℕ) (r : ℕ), Bs.length < r → sublistWeightSum g Bs r = 0 := by
  intro Bs
  induction Bs with
  | nil => intro r hr; cases r with | zero => simp at hr | succ _ => simp [sublistWeightSum]
  | cons p ps ih =>
    intro r hr
    cases r with
    | zero => simp at hr
    | succ m => simp only [List.length_cons] at hr; simp only [sublistWeightSum, ih (m + 1) (by omega), ih m (by omega), mul_zero, add_zero]
private theorem swarGap_step_bound {K j rCap k tailC maxG rVal nVal : ℕ}
    {g : ℕ → ℝ} (hg : ∀ p, 0 ≤ g p) {Bs : List ℕ} {u : Bool}
    {coeffs : List ℕ} {gU gL : ℕ}
    (hVB : 0 < sieveProduct g Bs) (hk : k ≤ K) (hS_le : S ≤ maxG)
    (hrc_or : 2 ≤ rCap ∨ Bs.length ≤ rCap)
    (hc_le : ∀ r ≤ rCap, sublistWeightSum g Bs r / sieveProduct g Bs ≤ (coeffs.getD r 0 : ℝ) / (S : ℝ))
    (ht_le : ∑ r ∈ Finset.Ico (rCap + 1) (k / j + 2), sublistWeightSum g Bs r / sieveProduct g Bs ≤ (tailC : ℝ) / (S_TAIL : ℝ))
    (hmax : ∀ (b : Bool) (t : ℕ), t ≤ K → slot (if b then gU else gL) t ≤ maxG)
    (hr_eq : rVal = ∑ r ∈ Finset.range (rCap + 1),
      if binReqU u j r ≤ k then coeffs.getD r 0 * slot (if binNextU u r then gU else gL) (k - r * j)
      else if gapRejCond u r ∧ gapRejLo u j r ≤ k then coeffs.getD r 0 * S else 0)
    (hn_eq : nVal = (rVal + S - 1) / S + (if (rCap + 1) * j ≤ k then (tailC * maxG + S_TAIL - 1) >>> 64 else 0)) :
    (∑ r ∈ Finset.range (k / j + 2),
      (if binReqU u j r ≤ k then sublistWeightSum g Bs r * ((slot (if binNextU u r then gU else gL) (k - r * j) : ℝ) / (S : ℝ))
       else if gapRejCond u r ∧ gapRejLo u j r ≤ k then sublistWeightSum g Bs r else 0) / sieveProduct g Bs) ≤
    (nVal : ℝ) / (S : ℝ) := by
  have hS_posR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos
  refine (split_range_le (a := rCap + 1) fun r => div_nonneg (by
    by_cases hreq : binReqU u j r ≤ k
    · rw [ite_eq_left hreq]; exact mul_nonneg (sublistWeightSum_nonneg hg Bs r) (by positivity)
    · rw [ite_eq_right hreq]
      by_cases hrc : gapRejCond u r ∧ gapRejLo u j r ≤ k
      · rw [ite_eq_left hrc]; exact sublistWeightSum_nonneg hg Bs r
      · rw [ite_eq_right hrc]) hVB.le).trans ?_
  have hhead : (∑ r ∈ Finset.range (rCap + 1),
      (if binReqU u j r ≤ k then sublistWeightSum g Bs r * ((slot (if binNextU u r then gU else gL) (k - r * j) : ℝ) / (S : ℝ))
       else if gapRejCond u r ∧ gapRejLo u j r ≤ k then sublistWeightSum g Bs r else 0) / sieveProduct g Bs) ≤
      (rVal : ℝ) / ((S : ℝ) * (S : ℝ)) := by
    rw [hr_eq, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr_le : r ≤ rCap := by rw [Finset.mem_range] at hr; omega
    by_cases hreq : binReqU u j r ≤ k
    · rw [ite_eq_left hreq, ite_eq_left hreq, mul_div_right_comm, Nat.cast_mul]
      have hrew : (coeffs.getD r 0 : ℝ) * (slot (if binNextU u r then gU else gL) (k - r * j) : ℝ) / ((S : ℝ) * (S : ℝ)) =
          ((coeffs.getD r 0 : ℝ) / (S : ℝ)) * ((slot (if binNextU u r then gU else gL) (k - r * j) : ℝ) / (S : ℝ)) := by ring
      rw [hrew]; exact mul_le_mul_of_nonneg_right (hc_le r hr_le) (by positivity)
    · rw [ite_eq_right hreq, ite_eq_right hreq]
      by_cases hrc : gapRejCond u r ∧ gapRejLo u j r ≤ k
      · rw [ite_eq_left hrc, ite_eq_left hrc, Nat.cast_mul]
        have hrew : (coeffs.getD r 0 : ℝ) * (S : ℝ) / ((S : ℝ) * (S : ℝ)) = (coeffs.getD r 0 : ℝ) / (S : ℝ) := by
          field_simp [hS_posR.ne']
        rw [hrew]; exact hc_le r hr_le
      · rw [ite_eq_right hrc, ite_eq_right hrc]; simp
  set tailG := (tailC * maxG + S_TAIL - 1) >>> 64
  have htail : (∑ r ∈ Finset.Ico (rCap + 1) (k / j + 2),
      (if binReqU u j r ≤ k then sublistWeightSum g Bs r * ((slot (if binNextU u r then gU else gL) (k - r * j) : ℝ) / (S : ℝ))
       else if gapRejCond u r ∧ gapRejLo u j r ≤ k then sublistWeightSum g Bs r else 0) / sieveProduct g Bs) ≤
      if (rCap + 1) * j ≤ k then (tailG : ℝ) / (S : ℝ) else 0 := by
    have h1_le : (1 : ℝ) ≤ (maxG : ℝ) / (S : ℝ) := (one_le_div hS_posR).mpr (by exact_mod_cast hS_le)
    by_cases hskip : (rCap + 1) * j ≤ k
    · rw [ite_eq_left hskip]
      calc _ ≤ ∑ r ∈ Finset.Ico (rCap + 1) (k / j + 2),
              (sublistWeightSum g Bs r / sieveProduct g Bs) * ((maxG : ℝ) / (S : ℝ)) := by
            refine Finset.sum_le_sum fun r _ => ?_
            have hsw : 0 ≤ sublistWeightSum g Bs r / sieveProduct g Bs := div_nonneg (sublistWeightSum_nonneg hg Bs r) hVB.le
            by_cases hreq : binReqU u j r ≤ k
            · rw [ite_eq_left hreq, mul_div_right_comm]
              exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast hmax _ _ (by omega)) hS_posR.le) hsw
            · rw [ite_eq_right hreq]
              by_cases hrc : gapRejCond u r ∧ gapRejLo u j r ≤ k
              · rw [ite_eq_left hrc]
                calc sublistWeightSum g Bs r / sieveProduct g Bs
                      = (sublistWeightSum g Bs r / sieveProduct g Bs) * 1 := (mul_one _).symm
                    _ ≤ (sublistWeightSum g Bs r / sieveProduct g Bs) * ((maxG : ℝ) / (S : ℝ)) := mul_le_mul_of_nonneg_left h1_le hsw
              · rw [ite_eq_right hrc, zero_div]; exact mul_nonneg hsw (by positivity)
        _ = (∑ r ∈ Finset.Ico (rCap + 1) (k / j + 2), sublistWeightSum g Bs r / sieveProduct g Bs) * ((maxG : ℝ) / (S : ℝ)) := by
            rw [← Finset.sum_mul]
        _ ≤ ((tailC : ℝ) / (S_TAIL : ℝ)) * ((maxG : ℝ) / (S : ℝ)) := mul_le_mul_of_nonneg_right ht_le (by positivity)
        _ ≤ (tailG : ℝ) / (S : ℝ) := tail_div_ge_real tailC maxG
    · rw [ite_eq_right hskip]
      have hall0 : ∀ r ∈ Finset.Ico (rCap + 1) (k / j + 2),
          (if binReqU u j r ≤ k then sublistWeightSum g Bs r * ((slot (if binNextU u r then gU else gL) (k - r * j) : ℝ) / (S : ℝ))
           else if gapRejCond u r ∧ gapRejLo u j r ≤ k then sublistWeightSum g Bs r else 0) / sieveProduct g Bs = 0 := by
        intro r hr; rw [Finset.mem_Ico] at hr
        rcases hrc_or with hrc2 | hBlen
        · have hr3 : 3 ≤ r := by omega
          have hrjk : ¬ (r * j ≤ k) := fun h => hskip ((Nat.mul_le_mul_right j hr.1).trans h)
          have hreq : ¬ (binReqU u j r ≤ k) := fun h => hrjk ((binReqU_ge_mul u j r).trans h)
          have hrej : ¬ (gapRejLo u j r ≤ k) := by
            unfold gapRejLo
            have hne1 : (r == 1) = false := beq_false_of_ne (by omega)
            have hne2 : (r == 2) = false := beq_false_of_ne (by omega)
            cases u <;> simp only [Bool.false_eq_true, ↓reduceIte, hne1, hne2] <;> omega
          rw [ite_eq_right hreq, ite_eq_right (fun h => hrej h.2), zero_div]
        · rw [sublistWeightSum_zero_of_gt_len g Bs r (by omega)]; simp
      rw [Finset.sum_eq_zero hall0]
  have hceil : (rVal : ℝ) / ((S : ℝ) * (S : ℝ)) ≤ (((rVal + S - 1) / S : ℕ) : ℝ) / (S : ℝ) := by
    rw [← div_div]; exact div_le_div_of_nonneg_right (div_ceil_nat_le rVal S S_pos) hS_posR.le
  refine (add_le_add hhead htail).trans ?_
  rw [hn_eq, Nat.cast_add, add_div]
  by_cases hskip : (rCap + 1) * j ≤ k
  · rw [ite_eq_left hskip, ite_eq_left hskip]; linarith only [hceil]
  · rw [ite_eq_right hskip, ite_eq_right hskip, Nat.cast_zero, zero_div, add_zero, add_zero]; exact hceil
theorem swarGap_single_step_sound {M : SwarGapMasks} (hM : M.Valid)
    {deg : ℕ → ℕ} {g : ℕ → ℝ} (hg : ∀ p, 0 ≤ g p)
    {ps Bs : List ℕ} {maxDeg : ℕ} {sp : SwarGapSpec}
    (hmono : maxDeg ≤ sp.j) (hbin : GapBinSound deg g M.K sp Bs)
    {gU gL : ℕ} (hst : GapStateValid M deg g ps maxDeg gU gL)
    (hsp_ok : (0 < sp.j) ∧ sp.coeffs.length = sp.rCap + 1 ∧ sp.tailC < 18446744073709551616 ∧ coeffsOk sp.coeffs 0 = true) :
    let res := swarGapStepLoop M.K M.maskOnes M.maskAll gU gL sp.j 0 sp.coeffs 0 0
    let maxG := 1 <<< M.limGPow
    let tailG := (sp.tailC * maxG + S_TAIL - 1) >>> 64
    let skipTail := (sp.rCap + 1) * sp.j
    let tg := tailMask M.K M.maskOnes skipTail tailG
    let nU := swarDivCeil M.maskLow M.maskKeep M.maskAll res.1 + tg
    let nL := swarDivCeil M.maskLow M.maskKeep M.maskAll res.2 + tg
    Nat.land nU M.maskLimG = 0 → Nat.land nL M.maskLimG = 0 →
    GapStateValid M deg g (Bs ++ ps) sp.j nU nL := by
  dsimp only
  obtain ⟨hlimG1, hlimG2, hMK, hOnes, hLow, hKeep, hAll, hMaskG⟩ := hM
  obtain ⟨hps_lt1, hgU_lt, hgL_lt, hgU_b, hgL_b, hsem⟩ := hst
  obtain ⟨hj_pos, hclen, htailC_lt, hok⟩ := hsp_ok
  have hG64U : ∀ k ≤ M.K, slot gU k < U64 := fun k hk => (hgU_b k hk).trans_le (Nat.pow_le_pow_right (by decide) hlimG2)
  have hG64L : ∀ k ≤ M.K, slot gL k < U64 := fun k hk => (hgL_b k hk).trans_le (Nat.pow_le_pow_right (by decide) hlimG2)
  have hloop := swarGapStepLoop_spec (j := sp.j) hgU_lt hgL_lt hG64U hG64L
    sp.coeffs 0 0 0 hok (pow_pos B_pos _) (pow_pos B_pos _)
    (fun k _ => by simp [slot]) (fun k _ => by simp [slot])
  rw [← hOnes, ← hAll] at hloop
  set res := swarGapStepLoop M.K M.maskOnes M.maskAll gU gL sp.j 0 sp.coeffs 0 0
  obtain ⟨hr1, hr2, hb1, hb2, hs1, hs2⟩ := hloop
  have hclen16 : sp.coeffs.length ≤ 16 := (coeffsOk_spec sp.coeffs 0 hok).1
  have hrb : ∀ r : ℕ, (∀ k ≤ M.K, slot r k ≤ (0 + sp.coeffs.length) * U112) → ∀ k ≤ M.K, slot r k ≤ 16 * U112 :=
    fun r h k hk => (Nat.zero_add _ ▸ h k hk).trans (Nat.mul_le_mul_right U112 hclen16)
  set maxG := 1 <<< M.limGPow
  have hmaxG_eq : maxG = 2 ^ M.limGPow := by dsimp [maxG]; rw [Nat.shiftLeft_eq, one_mul]
  have hS_le : S ≤ maxG := by rw [S_eq_pow2, hmaxG_eq]; exact Nat.pow_le_pow_right (by decide) hlimG1
  have hSTAIL_val : S_TAIL = 18446744073709551616 := by rw [S_TAIL_eq_pow2]; norm_num
  have htC : sp.tailC < S_TAIL := htailC_lt.trans_eq hSTAIL_val.symm
  have htailG_lt : (sp.tailC * maxG + S_TAIL - 1) >>> 64 < U65 :=
    tail_div_lt htC ((Nat.add_le_add_right (by rw [hmaxG_eq]; exact Nat.pow_le_pow_right (by decide) hlimG2) 1).trans U64_add_one_le_U65)
  have hn1 := swar_div_add_tail_spec (skipTail := (sp.rCap + 1) * sp.j) hr1 (hrb _ hb1) htailG_lt U96_add_U65_lt_B
  have hn2 := swar_div_add_tail_spec (skipTail := (sp.rCap + 1) * sp.j) hr2 (hrb _ hb2) htailG_lt U96_add_U65_lt_B
  rw [← hLow, ← hKeep, ← hAll, ← hOnes] at hn1 hn2
  intro hgU hgL
  have hBps_lt1 : ∀ p ∈ Bs ++ ps, g p < 1 := fun p hp => by
    rcases List.mem_append.mp hp with h | h; exact (hbin.1 p h).2; exact hps_lt1 p h
  refine ⟨hBps_lt1, hn1.1, hn2.1,
    slot_lt_pow2_of_guard (by omega) hn1.1 (hMaskG ▸ hgU),
    slot_lt_pow2_of_guard (by omega) hn2.1 (hMaskG ▸ hgL), ?_⟩
  intro K_cell hKc u s hinv
  set k := K_cell - s
  have hkM : k ≤ M.K := (Nat.sub_le _ _).trans hKc
  have hcol := single_bin_collapse_gap (K := K_cell) hj_pos hg ps hps_lt1
    (fun b t => (slot (if b then gU else gL) t : ℝ) / (S : ℝ))
    (fun b s' hs' => hsem K_cell hKc b s' (fun hb => hmono.trans (hs' hb))) Bs hbin.1 u s hinv
  have hVB_pos : 0 < sieveProduct g Bs := sieveProduct_pos fun p hp => (hbin.1 p hp).2
  have hVps_pos : 0 < sieveProduct g ps := sieveProduct_pos hps_lt1
  have hmaxG_b : ∀ (b : Bool) (t : ℕ), t ≤ M.K → slot (if b then gU else gL) t ≤ maxG := fun b t ht => by
    rw [hmaxG_eq]; cases b <;> [exact (hgL_b t ht).le; exact (hgU_b t ht).le]
  rw [sieveProduct_append]
  refine hcol.trans ?_
  have hgoal_rew : ∀ X : ℝ, sieveProduct g ps * (sieveProduct g Bs * X) = X * (sieveProduct g Bs * sieveProduct g ps) := fun _ => by ring
  rw [← hgoal_rew]
  refine mul_le_mul_of_nonneg_left ?_ hVps_pos.le
  rw [← div_le_iff₀' hVB_pos, Finset.sum_div]
  cases u
  · exact swarGap_step_bound (rVal := slot res.2 k) hg hVB_pos hkM hS_le hbin.2.1
      hbin.2.2.1 (hbin.2.2.2 k hkM) hmaxG_b (by simpa [hclen, slot] using hs2 k hkM) (hn2.2 k hkM)
  · exact swarGap_step_bound (rVal := slot res.1 k) hg hVB_pos hkM hS_le hbin.2.1
      hbin.2.2.1 (hbin.2.2.2 k hkM) hmaxG_b (by simpa [hclen, slot] using hs1 k hkM) (hn1.2 k hkM)
end MidZoneSwarSound

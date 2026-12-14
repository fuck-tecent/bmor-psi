import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB14
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowerBudget

/- Adapted from yxydw98, Task526c9b49614d44d25300ea64.EngineB15 and EngineB,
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

def checkWordsAll (biasShift gMask topMask mLen loW hiW : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p1, p2) :: rest =>
    let pLo := Nat.land p1 mLen
    let pHi := Nat.land (Nat.shiftRight p2 240) mLen
    match Nat.ble biasShift pLo with
    | false => false
    | true =>
      match Nat.ble biasShift pHi with
      | false => false
      | true =>
        let xLo := Nat.sub pLo biasShift
        let xHi := Nat.sub pHi biasShift
        match Nat.beq (Nat.land xLo topMask) 0 with
        | false => false
        | true =>
          match Nat.beq (Nat.land xHi topMask) 0 with
          | false => false
          | true =>
            match Nat.beq (Nat.land (Nat.sub (Nat.add xLo gMask) loW) gMask) gMask with
            | false => false
            | true =>
              match Nat.beq (Nat.land (Nat.sub (Nat.add hiW gMask) xHi) gMask) gMask with
              | false => false
              | true => checkWordsAll biasShift gMask topMask mLen loW hiW rest

structure QuadLoCoeffs where
  P0 : ℕ
  P1 : ℕ
  P2 : ℕ
  N0 : ℕ
  N1 : ℕ
  N2 : ℕ

structure QuadHiCoeffs where
  P0 : ℕ
  P1 : ℕ
  P2 : ℕ
  N0 : ℕ
  N1 : ℕ
  N2 : ℕ

def splitLeft (mask1 : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (a, b) :: rest => (Nat.land a mask1, Nat.land b mask1) :: splitLeft mask1 rest

def splitRight (sh : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (a, b) :: rest => (Nat.shiftRight a sh, Nat.shiftRight b sh) :: splitRight sh rest

theorem exists_step_interval {f : ℕ → ℕ} :
    ∀ rem idx n, f idx ≤ n → n < f (idx + rem) → ∃ m < rem, f (idx + m) ≤ n ∧ n < f (idx + m + 1)
  | 0, _, _, hlo, hhi => by rw [Nat.add_zero] at hhi; omega
  | rem + 1, idx, n, hlo, hhi => by
    by_cases h1 : n < f (idx + 1)
    · exact ⟨0, by omega, hlo, h1⟩
    · obtain ⟨m, hm, h1', h2'⟩ := exists_step_interval rem (idx + 1) n (Nat.le_of_not_lt h1)
        (by simpa only [show idx + 1 + rem = idx + (rem + 1) by omega] using hhi)
      exact ⟨m + 1, by omega, by simpa only [show idx + 1 + m = idx + (m + 1) by omega] using h1',
        by simpa only [show idx + 1 + m + 1 = idx + (m + 1) + 1 by omega] using h2'⟩

theorem checkWordsAll_sound {len biasShift gMask topMask mLen loW hiW : ℕ}
    (_hlen : 0 < len)
    (hbias : biasShift = Ap2PowMomentLaw.packed 240 len (fun _ => 1) * (2 ^ 239 - 2 ^ 200))
    (hg : gMask = Nat.shiftLeft (Ap2PowMomentLaw.packed 240 len (fun _ => 1)) 239)
    (htop : topMask = Ap2PowMomentLaw.packed 240 len (fun _ => 1) * (((1 <<< 39) - 1) <<< 201))
    (hmLen : mLen = (1 <<< (240 * len)) - 1)
    (hlo_lt : loW < (2 ^ 240) ^ len) (hhi_lt : hiW < (2 ^ 240) ^ len)
    (hlo_b : ∀ m < len, lane 240 m loW < 2 ^ 239)
    (hhi_b : ∀ m < len, lane 240 m hiW < 2 ^ 239) :
    ∀ (wsL : List (ℕ × ℕ)),
      checkWordsAll biasShift gMask topMask mLen loW hiW wsL = true →
      ∀ p ∈ wsL, ∀ m < len,
        (lane 240 m loW : ℤ) - 2 ^ 200 ≤ (lane 240 m p.1 : ℤ) - 2 ^ 239 ∧
        (lane 240 (m + 1) p.2 : ℤ) - 2 ^ 239 ≤ (lane 240 m hiW : ℤ) - 2 ^ 200 := by
  intro wsL hchk p hp m hm
  induction wsL with
  | nil => simp at hp
  | cons hd tl ih =>
    rcases hd with ⟨p1, p2⟩
    unfold checkWordsAll at hchk
    dsimp only at hchk
    set pLo := Nat.land p1 mLen
    set pHi := Nat.land (Nat.shiftRight p2 240) mLen
    cases h1 : Nat.ble biasShift pLo <;> rw [h1] at hchk <;> simp only at hchk
    · contradiction
    cases h2 : Nat.ble biasShift pHi <;> rw [h2] at hchk <;> simp only at hchk
    · contradiction
    cases h3 : Nat.beq (Nat.land (Nat.sub pLo biasShift) topMask) 0 <;> rw [h3] at hchk <;> simp only at hchk
    · contradiction
    cases h4 : Nat.beq (Nat.land (Nat.sub pHi biasShift) topMask) 0 <;> rw [h4] at hchk <;> simp only at hchk
    · contradiction
    cases h5 : Nat.beq (Nat.land (Nat.sub (Nat.add (Nat.sub pLo biasShift) gMask) loW) gMask) gMask <;> rw [h5] at hchk <;> simp only at hchk
    · contradiction
    cases h6 : Nat.beq (Nat.land (Nat.sub (Nat.add hiW gMask) (Nat.sub pHi biasShift)) gMask) gMask <;> rw [h6] at hchk <;> simp only at hchk
    · contradiction
    rcases List.mem_cons.mp hp with rfl | htl
    · have hm_lt : mLen < (2 ^ 240) ^ len := by
        rw [hmLen, Nat.one_shiftLeft, pow_mul]
        exact Nat.sub_lt (Nat.pow_pos (Nat.two_pow_pos 240)) (by omega)
      have hpLo_lt : pLo < (2 ^ 240) ^ len := by
        dsimp only [pLo]; rw [nat_land_eq]; exact Nat.lt_of_le_of_lt Nat.and_le_right hm_lt
      have hpHi_lt : pHi < (2 ^ 240) ^ len := by
        dsimp only [pHi]; rw [nat_land_eq]; exact Nat.lt_of_le_of_lt Nat.and_le_right hm_lt
      have hxLo_lt : pLo - biasShift < (2 ^ 240) ^ len := lt_of_le_of_lt (Nat.sub_le _ _) hpLo_lt
      have hxHi_lt : pHi - biasShift < (2 ^ 240) ^ len := lt_of_le_of_lt (Nat.sub_le _ _) hpHi_lt
      have h1_le : Ap2PowMomentLaw.packed 240 len (fun _ => 1) * (2 ^ 239 - 2 ^ 200) ≤ pLo := by
        rw [← hbias]; exact Nat.ble_eq.mp h1
      have h2_le : Ap2PowMomentLaw.packed 240 len (fun _ => 1) * (2 ^ 239 - 2 ^ 200) ≤ pHi := by
        rw [← hbias]; exact Nat.ble_eq.mp h2
      have h3_land : Nat.land (pLo - Ap2PowMomentLaw.packed 240 len (fun _ => 1) * (2 ^ 239 - 2 ^ 200))
          (Ap2PowMomentLaw.packed 240 len (fun _ => 1) * (((1 <<< 39) - 1) <<< 201)) = 0 := by
        rw [← hbias, ← htop, ← nat_sub_eq]; exact Nat.eq_of_beq_eq_true h3
      have h4_land : Nat.land (pHi - Ap2PowMomentLaw.packed 240 len (fun _ => 1) * (2 ^ 239 - 2 ^ 200))
          (Ap2PowMomentLaw.packed 240 len (fun _ => 1) * (((1 <<< 39) - 1) <<< 201)) = 0 := by
        rw [← hbias, ← htop, ← nat_sub_eq]; exact Nat.eq_of_beq_eq_true h4
      have hsubLo := swar_sub_bias len pLo hpLo_lt h1_le h3_land
      have hsubHi := swar_sub_bias len pHi hpHi_lt h2_le h4_land
      have hB_lt : 2 ^ 239 - 2 ^ 200 < 2 ^ 240 :=
        lt_trans (Nat.sub_lt (Nat.two_pow_pos 239) (Nat.two_pow_pos 200))
          (Nat.pow_lt_pow_right (by omega : 1 < 2) (by decide : 239 < 240))
      have hxLo_lane : ∀ r < len, lane 240 r (pLo - biasShift) = lane 240 r pLo - (2 ^ 239 - 2 ^ 200) := by
        rw [hbias]; exact lane_sub_packed_ones (2 ^ 239 - 2 ^ 200) hB_lt len pLo hpLo_lt (fun r hr => (hsubLo r hr).1)
      have hxHi_lane : ∀ r < len, lane 240 r (pHi - biasShift) = lane 240 r pHi - (2 ^ 239 - 2 ^ 200) := by
        rw [hbias]; exact lane_sub_packed_ones (2 ^ 239 - 2 ^ 200) hB_lt len pHi hpHi_lt (fun r hr => (hsubHi r hr).1)
      have hxLo_b : ∀ r < len, lane 240 r (pLo - biasShift) < 2 ^ 239 := by
        intro r hr; rw [hxLo_lane r hr]
        exact lt_trans (hsubLo r hr).2 (Nat.pow_lt_pow_right (by omega : 1 < 2) (by decide : 201 < 239))
      have hxHi_b : ∀ r < len, lane 240 r (pHi - biasShift) < 2 ^ 239 := by
        intro r hr; rw [hxHi_lane r hr]
        exact lt_trans (hsubHi r hr).2 (Nat.pow_lt_pow_right (by omega : 1 < 2) (by decide : 201 < 239))
      have h5' : Nat.land (pLo - biasShift + gMask - loW) gMask = gMask := by
        simpa only [nat_add_eq, nat_sub_eq] using Nat.eq_of_beq_eq_true h5
      have h6' : Nat.land (hiW + gMask - (pHi - biasShift)) gMask = gMask := by
        simpa only [nat_add_eq, nat_sub_eq] using Nat.eq_of_beq_eq_true h6
      have hle_lo := swar_le_of_mask len (pLo - biasShift) loW hxLo_lt hlo_lt hxLo_b hlo_b (hg ▸ h5') m hm
      have hle_hi := swar_le_of_mask len hiW (pHi - biasShift) hhi_lt hxHi_lt hhi_b hxHi_b (hg ▸ h6') m hm
      rw [hxLo_lane m hm] at hle_lo
      rw [hxHi_lane m hm] at hle_hi
      have hpLo_lane : lane 240 m pLo = lane 240 m p1 := by
        dsimp only [pLo]; rw [nat_land_eq, hmLen]; exact lane_and_mask hm
      have hpHi_lane : lane 240 m pHi = lane 240 (m + 1) p2 := by
        dsimp only [pHi]
        rw [nat_land_eq, hmLen, lane_and_mask hm, nat_shr_eq,
          show (240 : ℕ) = 240 * 1 by ring, lane_shiftRight, Nat.add_comm 1 m]
      have hb1 := (hsubLo m hm).1
      have hb2 := (hsubHi m hm).1
      rw [hpLo_lane] at hle_lo hb1
      rw [hpHi_lane] at hle_hi hb2
      have hpow200 : 2 ^ 200 ≤ 2 ^ 239 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by decide : 200 ≤ 239)
      exact ⟨swar_unbias_le hpow200 hb1 hle_lo, swar_unbias_ge hpow200 hb2 hle_hi⟩
    · exact ih hchk htl

structure WideMasks where
  L : ℕ
  ones : ℕ
  ramp : ℕ
  quad : ℕ
  biasShift : ℕ
  gMask : ℕ
  topMask : ℕ
  mL : ℕ

def mkWideMasks (L : ℕ) : WideMasks :=
  let o := onesFuel 240 10 L
  let r := rampFuel 240 L
  let q := quadFuel 240 L
  let c239m200 := Nat.sub (Nat.shiftLeft 1 239) (Nat.shiftLeft 1 200)
  let top39 := Nat.sub (Nat.shiftLeft 1 240) (Nat.shiftLeft 1 201)
  ⟨L, o, r, q, Nat.mul o c239m200, Nat.shiftLeft o 239, Nat.mul o top39, Nat.sub (Nat.shiftLeft 1 (Nat.mul 240 L)) 1⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 65536 in
def wm128 : {w : WideMasks // w = mkWideMasks 128} := by refine ⟨?v, ?h⟩; case h => reduce; rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 65536 in
def wm256 : {w : WideMasks // w = mkWideMasks 256} := by refine ⟨?v, ?h⟩; case h => reduce; rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 65536 in
def wm512 : {w : WideMasks // w = mkWideMasks 512} := by refine ⟨?v, ?h⟩; case h => reduce; rfl

def myNegPart (z : ℤ) : ℤ := if 0 ≤ z then 0 else z
def myPosPart (z : ℤ) : ℤ := if 0 ≤ z then z else 0

def stepRegSlack (target : ℕ) (r0 : Reg) (c0Lo c0Hi : ℤ) (l0 uE pLo pHi : ℤ) :
    Reg → List (ℕ × ℤ × ℕ) → ℕ → ℕ → Reg × List (ℕ × ℤ × ℕ) × ℕ × ℕ
  | r, [], sLo, sHi => (r, [], sLo, sHi)
  | r, (d, m, j) :: rest, sLo, sHi =>
    if Nat.ble d target then
      let r' := update r m j d
      let c' := cConstBox r'
      let dIl := r'.il - r0.il
      let dNeg := myNegPart r'.il - myNegPart r0.il
      let minDiffLo := (if 0 ≤ dIl then dIl * pLo else dIl * pHi) + (if 0 ≤ dNeg then dNeg * l0 else dNeg * uE) - (c'.hi - c0Hi)
      let needLo := (-minDiffLo).toNat
      let dIu := r'.iu - r0.iu
      let dPos := myPosPart r'.iu - myPosPart r0.iu
      let maxDiffHi := (if 0 ≤ dIu then dIu * pHi else dIu * pLo) + (if 0 ≤ dPos then dPos * uE else dPos * l0) - (c'.lo - c0Lo)
      let needHi := maxDiffHi.toNat
      stepRegSlack target r0 c0Lo c0Hi l0 uE pLo pHi r' rest (Nat.max sLo needLo) (Nat.max sHi needHi)
    else (r, (d, m, j) :: rest, sLo, sHi)


def checkQuadWide (kc : KConsts) (wm : WideMasks) (jl0 l0 budPosSc budNegSc : ℕ)
    (wsL : List (ℕ × ℕ)) (rf0 : RegFast) : Bool :=
  let S := kc.stepBin
  let maxM := wm.L - 1
  let l0Lo := l0 - 1
  let e1Lo := (l0Lo * S) >>> 22
  let e2Lo := (l0Lo * (S * S)) >>> 45
  let e1Hi := (l0 * S + 4194303) >>> 22
  let e2Hi := (513 * l0 * (S * S) + 18014398509481983) >>> 54
  let a0 := jl0 - 4194304
  let u0Hi := l0 + e1Hi + e2Hi
  let u1Hi := e1Hi + 2 * e2Hi
  let bLoP0 := kc.fac200 + budNegSc + u0Hi * kc.uSc + rf0.hConstHi + rf0.fNz * (jl0 + 1)
  let bLoP1 := u1Hi * kc.uSc + rf0.fNz * S
  let bLoP2 := e2Hi * kc.uSc
  let lo : QuadLoCoeffs := match rf0.ilNn with
    | true => ⟨bLoP0, bLoP1, bLoP2, budPosSc + kc.shift120H + rf0.hIl * (l0Lo * a0), rf0.hIl * (l0Lo * S + e1Lo * a0), rf0.hIl * (e1Lo * S + e2Lo * a0)⟩
    | false => ⟨bLoP0 + rf0.hIl * (l0 * (a0 + 1)), bLoP1 + rf0.hIl * (l0 * S + e1Hi * (a0 + 1)), bLoP2 + rf0.hIl * (e1Hi * S + e2Hi * (a0 + 1) + maxM * (e2Hi * S)), budPosSc + kc.shift120H, 0, 0⟩
  let ju0 := jl0 + S
  let a1 := a0 + S
  let u0Lo := l0Lo + e1Lo + e2Lo
  let u1Lo := e1Lo + 2 * e2Lo
  let bHiP0 := kc.fac200 + budPosSc + l0Lo * kc.uSc + rf0.hConstLo
  let bHiP1 := e1Lo * kc.uSc
  let bHiP2 := e2Lo * kc.uSc
  let bHiN0 := budNegSc + kc.shift120H + rf0.fNz11 * (ju0 + 1)
  let bHiN1 := rf0.fNz11 * S
  let hi : QuadHiCoeffs := match rf0.iuNn with
    | true => ⟨bHiP0, bHiP1, bHiP2, bHiN0 + rf0.hIu * (u0Hi * (a1 + 1)), bHiN1 + rf0.hIu * (u0Hi * S + u1Hi * (a1 + 1)), rf0.hIu * (u1Hi * S + e2Hi * (a1 + 1) + maxM * (e2Hi * S))⟩
    | false => ⟨bHiP0 + rf0.hIu * (u0Lo * a1), bHiP1 + rf0.hIu * (u0Lo * S + u1Lo * a1), bHiP2 + rf0.hIu * (u1Lo * S + e2Lo * a1), bHiN0, bHiN1, 0⟩
  let loP0 := Nat.div (Nat.add lo.P0 kc.facQm1) kc.facQ
  let loP1 := Nat.div (Nat.add lo.P1 kc.facQm1) kc.facQ
  let loP2 := Nat.div (Nat.add lo.P2 kc.facQm1) kc.facQ
  let loN0 := Nat.div lo.N0 kc.facQ
  let loN1 := Nat.div lo.N1 kc.facQ
  let loN2 := Nat.div lo.N2 kc.facQ
  let hiP0 := Nat.div hi.P0 kc.facQ
  let hiP1 := Nat.div hi.P1 kc.facQ
  let hiP2 := Nat.div hi.P2 kc.facQ
  let hiN0 := Nat.div (Nat.add hi.N0 kc.facQm1) kc.facQ
  let hiN1 := Nat.div (Nat.add hi.N1 kc.facQm1) kc.facQ
  let hiN2 := Nat.div (Nat.add hi.N2 kc.facQm1) kc.facQ
  let m2 := maxM * maxM
  if Nat.ble kc.c201v (loP0 + maxM * loP1 + m2 * loP2) ||
     Nat.ble kc.c201v (loN0 + maxM * loN1 + m2 * loN2) ||
     Nat.ble kc.c201v (hiP0 + maxM * hiP1 + m2 * hiP2) ||
     Nat.ble kc.c201v (hiN0 + maxM * hiN1 + m2 * hiN2) then false
  else
    let loPosW := loP0 * wm.ones + loP1 * wm.ramp + loP2 * wm.quad
    let loNegW := loN0 * wm.ones + loN1 * wm.ramp + loN2 * wm.quad
    let hiPosW := hiP0 * wm.ones + hiP1 * wm.ramp + hiP2 * wm.quad
    let hiNegW := hiN0 * wm.ones + hiN1 * wm.ramp + hiN2 * wm.quad
    Nat.beq (Nat.land (loPosW + wm.gMask - loNegW) wm.gMask) wm.gMask &&
    Nat.beq (Nat.land (hiPosW + wm.gMask - hiNegW) wm.gMask) wm.gMask &&
    checkWordsAll wm.biasShift wm.gMask wm.topMask wm.mL (loPosW - loNegW) (hiPosW - hiNegW) wsL

private theorem nz_le_update (r : Reg) (m : ℤ) (j d : ℕ) :
    r.nz ≤ (update r m j d).nz := by
  dsimp only [update]; omega

private theorem nz_le_stepRegList (t : ℕ) (r : Reg) (rest : List (ℕ × ℤ × ℕ)) :
    r.nz ≤ (stepRegList t r rest).1.nz := by
  induction rest generalizing r with
  | nil => simp [stepRegList]
  | cons hd tl ih =>
    rcases hd with ⟨d, m, j⟩
    dsimp only [stepRegList]
    split_ifs
    · exact (nz_le_update r m j d).trans (ih _)
    · exact le_rfl

private theorem mul_bound_lo (d x a pLo pHi : ℤ) (hlo : pLo ≤ x * a) (hhi : x * a ≤ pHi) :
    (if 0 ≤ d then d * pLo else d * pHi) ≤ d * (x * a) := by
  split_ifs with hd
  · exact mul_le_mul_of_nonneg_left hlo hd
  · exact mul_le_mul_of_nonpos_left hhi (le_of_not_ge hd)

private theorem mul_bound_hi (d x a pLo pHi : ℤ) (hlo : pLo ≤ x * a) (hhi : x * a ≤ pHi) :
    d * (x * a) ≤ (if 0 ≤ d then d * pHi else d * pLo) := by
  split_ifs with hd
  · exact mul_le_mul_of_nonneg_left hhi hd
  · exact mul_le_mul_of_nonpos_left hlo (le_of_not_ge hd)

private theorem mul_bound_lo1 (d x l0 uE : ℤ) (hlo : l0 ≤ x) (hhi : x ≤ uE) :
    (if 0 ≤ d then d * l0 else d * uE) ≤ d * x := by
  split_ifs with hd
  · exact mul_le_mul_of_nonneg_left hlo hd
  · exact mul_le_mul_of_nonpos_left hhi (le_of_not_ge hd)

private theorem mul_bound_hi1 (d x l0 uE : ℤ) (hlo : l0 ≤ x) (hhi : x ≤ uE) :
    d * x ≤ (if 0 ≤ d then d * uE else d * l0) := by
  split_ifs with hd
  · exact mul_le_mul_of_nonneg_left hhi hd
  · exact mul_le_mul_of_nonpos_left hlo (le_of_not_ge hd)

theorem stepRegSlack_spec (target : ℕ) (r0 : Reg) (c0Lo c0Hi : ℤ) (l0 uE pLo pHi : ℤ)
    (hc0Lo : c0Lo = (cConstBox r0).lo) (hc0Hi : c0Hi = (cConstBox r0).hi) :
    ∀ (rest : List (ℕ × ℤ × ℕ)) (r : Reg) (sLo sHi : ℕ),
      let res := stepRegSlack target r0 c0Lo c0Hi l0 uE pLo pHi r rest sLo sHi
      res.1 = (stepRegList target r rest).1 ∧
      res.2.1 = (stepRegList target r rest).2 ∧
      sLo ≤ res.2.2.1 ∧
      sHi ≤ res.2.2.2 ∧
      (∀ t ≤ target, (stepRegList t r rest).1.nz ≤ res.1.nz) ∧
      (∀ x j : ℕ, l0 ≤ (x : ℤ) → (x : ℤ) ≤ uE → 4194304 ≤ j →
        pLo ≤ (x : ℤ) * ((j : ℤ) - 4194304) → (x : ℤ) * ((j : ℤ) - 4194304) ≤ pHi →
        (centerUse capB x j jbCapB r0).lo - (sLo : ℤ) ≤ (centerUse capB x j jbCapB r).lo →
        (centerUse capB x j jbCapB r).hi ≤ (centerUse capB x j jbCapB r0).hi + (sHi : ℤ) →
        ∀ t ≤ target,
          (centerUse capB x j jbCapB r0).lo - (res.2.2.1 : ℤ) ≤
            (centerUse capB x j jbCapB (stepRegList t r rest).1).lo ∧
          (centerUse capB x j jbCapB (stepRegList t r rest).1).hi ≤
            (centerUse capB x j jbCapB r0).hi + (res.2.2.2 : ℤ)) := by
  intro rest
  induction rest with
  | nil =>
    intro r sLo sHi
    dsimp only [stepRegSlack, stepRegList]
    refine ⟨rfl, rfl, le_rfl, le_rfl, fun _ _ => le_rfl, ?_⟩
    intro x j _ _ _ _ _ hlo hhi t _
    exact ⟨hlo, hhi⟩
  | cons hd tl ih =>
    intro r sLo sHi
    rcases hd with ⟨d, m, j'⟩
    dsimp only [stepRegSlack, stepRegList]
    by_cases hdt : d ≤ target
    · have hble : Nat.ble d target = true := Nat.ble_eq.mpr hdt
      rw [hble, ite_eq_left hdt, ite_eq_left rfl]
      set r1 := update r m j' d
      set c1 := cConstBox r1
      set dIl := r1.il - r0.il
      set dNeg := myNegPart r1.il - myNegPart r0.il
      set minDiffLo := (if 0 ≤ dIl then dIl * pLo else dIl * pHi) + (if 0 ≤ dNeg then dNeg * l0 else dNeg * uE) - (c1.hi - c0Hi)
      set needLo := (-minDiffLo).toNat
      set dIu := r1.iu - r0.iu
      set dPos := myPosPart r1.iu - myPosPart r0.iu
      set maxDiffHi := (if 0 ≤ dIu then dIu * pHi else dIu * pLo) + (if 0 ≤ dPos then dPos * uE else dPos * l0) - (c1.lo - c0Lo)
      set needHi := maxDiffHi.toNat
      set sLo1 := Nat.max sLo needLo
      set sHi1 := Nat.max sHi needHi
      have hrec := ih r1 sLo1 sHi1
      dsimp only at hrec
      rcases hrec with ⟨h1, h2, hlo_le, hhi_le, hnz, hbound⟩
      refine ⟨h1, h2, (Nat.le_max_left sLo needLo).trans hlo_le, (Nat.le_max_left sHi needHi).trans hhi_le, ?_, ?_⟩
      · intro t ht
        by_cases hdt' : d ≤ t
        · rw [ite_eq_left hdt']; exact hnz t ht
        · rw [ite_eq_right hdt']; exact (nz_le_update r m j' d).trans (h1 ▸ nz_le_stepRegList target r1 tl)
      · intro x j hxlo hxhi hj hplo hphi hlo_r hhi_r t ht
        set a : ℤ := (j : ℤ) - 4194304
        have hlo_r1 : (centerUse capB x j jbCapB r0).lo - (sLo1 : ℤ) ≤ (centerUse capB x j jbCapB r1).lo := by
          have hclo0 : (centerUse capB x j jbCapB r0).lo = (x : ℤ) * (r0.il * a + myNegPart r0.il) - (cConstBox r0).hi := by
            dsimp only [centerUse, cConstBox, lbConst, Ap2PowBoxes.sub, Ap2PowBoxes.add, Ap2PowBoxes.neg,
              Ap2PowBoxes.point, Ap2PowBoxes.posProd]
            simp only [Ap2PowBoxes.times, ite_eq_left (Int.natCast_nonneg x), myNegPart]
            split_ifs <;> simp only [a] <;> ring
          have hclo1 : (centerUse capB x j jbCapB r1).lo = (x : ℤ) * (r1.il * a + myNegPart r1.il) - c1.hi := by
            dsimp only [c1, centerUse, cConstBox, lbConst, Ap2PowBoxes.sub, Ap2PowBoxes.add, Ap2PowBoxes.neg,
              Ap2PowBoxes.point, Ap2PowBoxes.posProd]
            simp only [Ap2PowBoxes.times, ite_eq_left (Int.natCast_nonneg x), myNegPart]
            split_ifs <;> simp only [a] <;> ring
          have hb1 := mul_bound_lo dIl x a pLo pHi hplo hphi
          have hb2 := mul_bound_lo1 dNeg x l0 uE hxlo hxhi
          have hneed : -(sLo1 : ℤ) ≤ minDiffLo := by
            have hle1 : (-minDiffLo) ≤ (needLo : ℤ) := Int.self_le_toNat _
            have hle2 : (needLo : ℤ) ≤ (sLo1 : ℤ) := Int.ofNat_le.mpr (Nat.le_max_right sLo needLo)
            omega
          have hdiff : (centerUse capB x j jbCapB r1).lo - (centerUse capB x j jbCapB r0).lo =
              dIl * ((x : ℤ) * a) + dNeg * (x : ℤ) - (c1.hi - c0Hi) := by
            rw [hclo1, hclo0, hc0Hi]; dsimp only [dIl, dNeg]; ring
          linarith
        have hhi_r1 : (centerUse capB x j jbCapB r1).hi ≤ (centerUse capB x j jbCapB r0).hi + (sHi1 : ℤ) := by
          have hchi0 : (centerUse capB x j jbCapB r0).hi = (x : ℤ) * (r0.iu * a + myPosPart r0.iu) - (cConstBox r0).lo := by
            dsimp only [centerUse, cConstBox, lbConst, Ap2PowBoxes.sub, Ap2PowBoxes.add, Ap2PowBoxes.neg,
              Ap2PowBoxes.point, Ap2PowBoxes.posProd]
            simp only [Ap2PowBoxes.times, ite_eq_left (Int.natCast_nonneg x), myPosPart]
            split_ifs <;> simp only [a] <;> ring
          have hchi1 : (centerUse capB x j jbCapB r1).hi = (x : ℤ) * (r1.iu * a + myPosPart r1.iu) - c1.lo := by
            dsimp only [c1, centerUse, cConstBox, lbConst, Ap2PowBoxes.sub, Ap2PowBoxes.add, Ap2PowBoxes.neg,
              Ap2PowBoxes.point, Ap2PowBoxes.posProd]
            simp only [Ap2PowBoxes.times, ite_eq_left (Int.natCast_nonneg x), myPosPart]
            split_ifs <;> simp only [a] <;> ring
          have hb1 := mul_bound_hi dIu x a pLo pHi hplo hphi
          have hb2 := mul_bound_hi1 dPos x l0 uE hxlo hxhi
          have hneed : maxDiffHi ≤ (sHi1 : ℤ) := by
            have hle1 : maxDiffHi ≤ (needHi : ℤ) := Int.self_le_toNat _
            have hle2 : (needHi : ℤ) ≤ (sHi1 : ℤ) := Int.ofNat_le.mpr (Nat.le_max_right sHi needHi)
            omega
          have hdiff : (centerUse capB x j jbCapB r1).hi - (centerUse capB x j jbCapB r0).hi =
              dIu * ((x : ℤ) * a) + dPos * (x : ℤ) - (c1.lo - c0Lo) := by
            rw [hchi1, hchi0, hc0Lo]; dsimp only [dIu, dPos]; ring
          linarith
        by_cases hdt' : d ≤ t
        · rw [ite_eq_left hdt']
          exact hbound x j hxlo hxhi hj hplo hphi hlo_r1 hhi_r1 t ht
        · rw [ite_eq_right hdt']
          have hsLo_t : (sLo : ℤ) ≤ (stepRegSlack target r0 c0Lo c0Hi l0 uE pLo pHi r1 tl sLo1 sHi1).2.2.1 :=
            Int.ofNat_le.mpr ((Nat.le_max_left sLo needLo).trans hlo_le)
          have hsHi_t : (sHi : ℤ) ≤ (stepRegSlack target r0 c0Lo c0Hi l0 uE pLo pHi r1 tl sLo1 sHi1).2.2.2 :=
            Int.ofNat_le.mpr ((Nat.le_max_left sHi needHi).trans hhi_le)
          exact ⟨by linarith, by linarith⟩
    · have hble : Nat.ble d target = false := Bool.eq_false_iff.mpr fun h => hdt (Nat.ble_eq.mp h)
      rw [hble, ite_eq_right hdt, ite_eq_right Bool.false_ne_true]
      refine ⟨rfl, rfl, le_rfl, le_rfl, ?_, ?_⟩
      · intro t ht; rw [ite_eq_right (by omega)]
      · intro x j _ _ _ _ _ hlo hhi t ht; rw [ite_eq_right (by omega)]; exact ⟨hlo, hhi⟩


def tryBlock (kc : KConsts) (wm : WideMasks) (len jl0 juEnd l0 uE dE : ℕ)
    (wsL : List (ℕ × ℕ)) (st0 : WalkState) (rf0 : RegFast) :
    Option (WalkState × RegFast) :=
  if Nat.beq len wm.L && Nat.ble (Nat.mul wm.L kc.stepBin) 16384 &&
     Nat.ble 4194304 jl0 && rf0.valid then
    let nextU0 := nextThresh kc.capBv st0.rest
    let bPos := Nat.mul 4 (Nat.sqrt l0)
    let bNeg := 0
    let budPosSc := Nat.mul bPos kc.boxScaleQ
    let budNegSc := Nat.mul bNeg kc.boxScaleQ
    if !Nat.ble nextU0 uE then
      if checkQuadWide kc wm jl0 l0 budPosSc budNegSc wsL rf0 then
        some (⟨dE, st0.reg, st0.rest⟩, rf0)
      else none
    else
      let c0 := cConstBox st0.reg
      let a0 : ℤ := ((Nat.sub jl0 4194304 : ℕ) : ℤ)
      let aE : ℤ := ((Nat.sub juEnd 4194304 : ℕ) : ℤ)
      let (rE, restE, sLo, sHi) :=
        stepRegSlack dE st0.reg c0.lo c0.hi (l0 : ℤ) (uE : ℤ) ((l0 : ℤ) * a0) ((uE : ℤ) * aE) st0.reg st0.rest 0 0
      let hSLo := Nat.mul kc.h840 sLo
      let hSHi := Nat.mul kc.h840 sHi
      if Nat.ble hSHi rf0.hConstLo then
        let fnzE := Nat.mul kc.f840d rE.nz
        let rfSlack : RegFast :=
          { valid := true, ilNn := rf0.ilNn, hIl := rf0.hIl, iuNn := rf0.iuNn, hIu := rf0.hIu
            hConstHi := Nat.add rf0.hConstHi hSLo, hConstLo := Nat.sub rf0.hConstLo hSHi
            fNz := fnzE, fNz11 := Nat.add fnzE kc.f840_11 }
        if checkQuadWide kc wm jl0 l0 budPosSc budNegSc wsL rfSlack then
          some (⟨dE, rE, restE⟩, mkRegFast kc.h840 kc.f840d kc.f840_11 rE)
        else none
      else none
  else none

def checkBlock (lt : Tree32) (kc : KConsts) (wm : WideMasks) (j0Start i0 len : ℕ) (wsL : List (ℕ × ℕ)) (st : WalkState) (rf : RegFast) :
    Option (WalkState × RegFast) :=
  let jl0 := Nat.add j0Start (Nat.mul kc.stepBin i0)
  let juEnd := Nat.add jl0 (Nat.mul kc.stepBin len)
  let b0 := Nat.shiftRight jl0 9
  let bE := Nat.shiftRight juEnd 9
  let s0 := (seedAt b0).1
  let sE := (seedAt bE).1
  let l0 := Nat.shiftRight (Nat.add (Nat.mul s0 (QuadAP.lowerAt16 lt jl0)) kc.c224m1v) 224
  let uE := Nat.shiftRight (Nat.add (Nat.mul sE (QuadAP.lowerAt16 lt juEnd)) kc.c224m1v) 224
  let d0 := Nat.div l0 kc.capBv
  let dE := Nat.div uE kc.capBv
  if Nat.ble 207488 b0 && Nat.ble bE 247754 && Nat.ble 90000000000 l0 && Nat.ble uE 1100000000000 &&
     Nat.ble dE 27200 && Nat.ble st.dCur d0 then
    let needAdv0 := match st.rest with | [] => false | (d', _, _) :: _ => Nat.ble d' d0
    let st0 : WalkState := if needAdv0 then advanceReg d0 st else ⟨d0, st.reg, st.rest⟩
    let rf0 : RegFast := if needAdv0 then mkRegFast kc.h840 kc.f840d kc.f840_11 st0.reg else rf
    tryBlock kc wm len jl0 juEnd l0 uE dE wsL st0 rf0
  else none

set_option maxHeartbeats 1400000 in
private theorem checkQuadWide_sound {k : ℕ}
    (kc : KConsts) (wm : WideMasks) (jl0 l0 budPosSc budNegSc : ℕ) (wsL : List (ℕ × ℕ))
    (rf0 rfSlack : RegFast)
    (hkc_q : kc.facQ = fac (4 * 2 ^ k))
    (hkc_qm1 : kc.facQm1 = fac (4 * 2 ^ k) - 1)
    (hkc_c201 : kc.c201v = 2 ^ 201)
    (hwm_L : 0 < wm.L)
    (hwm_ones : wm.ones = Ap2PowMomentLaw.packed 240 wm.L (fun _ => 1))
    (hwm_ramp : wm.ramp = Ap2PowMomentLaw.packed 240 wm.L (fun m => m))
    (hwm_quad : wm.quad = Ap2PowMomentLaw.packed 240 wm.L (fun m => m * m))
    (hwm_bias : wm.biasShift = Ap2PowMomentLaw.packed 240 wm.L (fun _ => 1) * (2 ^ 239 - 2 ^ 200))
    (hwm_gMask : wm.gMask = Nat.shiftLeft (Ap2PowMomentLaw.packed 240 wm.L (fun _ => 1)) 239)
    (hwm_top : wm.topMask = Ap2PowMomentLaw.packed 240 wm.L (fun _ => 1) * (((1 <<< 39) - 1) <<< 201))
    (hwm_mL : wm.mL = (1 <<< (240 * wm.L)) - 1)
    (hfac_pos : 0 < kc.facQ)
    (hil_eq : rfSlack.ilNn = rf0.ilNn ∧ rfSlack.hIl = rf0.hIl ∧ rfSlack.iuNn = rf0.iuNn ∧ rfSlack.hIu = rf0.hIu)
    (hchk : checkQuadWide kc wm jl0 l0 budPosSc budNegSc wsL rfSlack = true) :
    let S := kc.stepBin
    let l0Lo := l0 - 1
    let e1Lo := (l0Lo * S) >>> 22
    let e2Lo := (l0Lo * (S * S)) >>> 45
    let e1Hi := (l0 * S + 4194303) >>> 22
    let e2Hi := (513 * l0 * (S * S) + 18014398509481983) >>> 54
    let a0 := jl0 - 4194304
    let ju0 := jl0 + S
    let a1 := a0 + S
    ∀ p ∈ wsL, ∀ m : ℕ, m < wm.L → ∀ l_m u_m : ℕ,
      l0Lo + m * e1Lo + m * m * e2Lo ≤ l_m →
      l_m ≤ l0 + m * e1Hi + m * m * e2Hi →
      (l0Lo + e1Lo + e2Lo) + m * (e1Lo + 2 * e2Lo) + m * m * e2Lo ≤ u_m →
      u_m ≤ (l0 + e1Hi + e2Hi) + m * (e1Hi + 2 * e2Hi) + m * m * e2Hi →
      let loP_m := (kc.fac200 + u_m * kc.uSc + rfSlack.hConstHi + rfSlack.fNz * (jl0 + m * S + 1) +
        (match rf0.ilNn with | true => 0 | false => rf0.hIl * (l_m * (a0 + m * S + 1))) + budNegSc)
      let loN_m := (match rf0.ilNn with | true => kc.shift120H + rf0.hIl * (l_m * (a0 + m * S)) | false => kc.shift120H) + budPosSc
      let hiP_m := kc.fac200 + l_m * kc.uSc + budPosSc +
        (match rf0.iuNn with | true => rfSlack.hConstLo | false => rfSlack.hConstLo + rf0.hIu * (u_m * (a1 + m * S)))
      let hiN_m := kc.shift120H + rfSlack.fNz11 * (ju0 + m * S + 1) +
        (match rf0.iuNn with | true => rf0.hIu * (u_m * (a1 + m * S + 1)) | false => 0) + budNegSc
      ∃ lo_m hi_m : ℕ,
        (loP_m : ℤ) - (loN_m : ℤ) ≤ (lo_m : ℤ) * (fac (4 * 2 ^ k) : ℤ) ∧
        (hi_m : ℤ) * (fac (4 * 2 ^ k) : ℤ) ≤ (hiP_m : ℤ) - (hiN_m : ℤ) ∧
        (lo_m : ℤ) - 2 ^ 200 ≤ (lane 240 m p.1 : ℤ) - 2 ^ 239 ∧
        (lane 240 (m + 1) p.2 : ℤ) - 2 ^ 239 ≤ (hi_m : ℤ) - 2 ^ 200 := by
  intro S l0Lo e1Lo e2Lo e1Hi e2Hi a0 ju0 a1
  let u0Hi := l0 + e1Hi + e2Hi
  let u1Hi := e1Hi + 2 * e2Hi
  let bLoP0 := kc.fac200 + budNegSc + u0Hi * kc.uSc + rfSlack.hConstHi + rfSlack.fNz * (jl0 + 1)
  let bLoP1 := u1Hi * kc.uSc + rfSlack.fNz * S
  let bLoP2 := e2Hi * kc.uSc
  let u0Lo := l0Lo + e1Lo + e2Lo
  let u1Lo := e1Lo + 2 * e2Lo
  let bHiP0 := kc.fac200 + budPosSc + l0Lo * kc.uSc + rfSlack.hConstLo
  let bHiP1 := e1Lo * kc.uSc
  let bHiP2 := e2Lo * kc.uSc
  let bHiN0 := budNegSc + kc.shift120H + rfSlack.fNz11 * (ju0 + 1)
  let bHiN1 := rfSlack.fNz11 * S
  unfold checkQuadWide at hchk
  dsimp only at hchk
  set maxM := wm.L - 1
  set lo : QuadLoCoeffs := match rfSlack.ilNn with
    | true => ⟨bLoP0, bLoP1, bLoP2, budPosSc + kc.shift120H + rfSlack.hIl * (l0Lo * a0), rfSlack.hIl * (l0Lo * S + e1Lo * a0), rfSlack.hIl * (e1Lo * S + e2Lo * a0)⟩
    | false => ⟨bLoP0 + rfSlack.hIl * (l0 * (a0 + 1)), bLoP1 + rfSlack.hIl * (l0 * S + e1Hi * (a0 + 1)), bLoP2 + rfSlack.hIl * (e1Hi * S + e2Hi * (a0 + 1) + maxM * (e2Hi * S)), budPosSc + kc.shift120H, 0, 0⟩
  set hi : QuadHiCoeffs := match rfSlack.iuNn with
    | true => ⟨bHiP0, bHiP1, bHiP2, bHiN0 + rfSlack.hIu * (u0Hi * (a1 + 1)), bHiN1 + rfSlack.hIu * (u0Hi * S + u1Hi * (a1 + 1)), rfSlack.hIu * (u1Hi * S + e2Hi * (a1 + 1) + maxM * (e2Hi * S))⟩
    | false => ⟨bHiP0 + rfSlack.hIu * (u0Lo * a1), bHiP1 + rfSlack.hIu * (u0Lo * S + u1Lo * a1), bHiP2 + rfSlack.hIu * (u1Lo * S + e2Lo * a1), bHiN0, bHiN1, 0⟩
  set loP0 := Nat.div (Nat.add lo.P0 kc.facQm1) kc.facQ
  set loP1 := Nat.div (Nat.add lo.P1 kc.facQm1) kc.facQ
  set loP2 := Nat.div (Nat.add lo.P2 kc.facQm1) kc.facQ
  set loN0 := Nat.div lo.N0 kc.facQ
  set loN1 := Nat.div lo.N1 kc.facQ
  set loN2 := Nat.div lo.N2 kc.facQ
  set hiP0 := Nat.div hi.P0 kc.facQ
  set hiP1 := Nat.div hi.P1 kc.facQ
  set hiP2 := Nat.div hi.P2 kc.facQ
  set hiN0 := Nat.div (Nat.add hi.N0 kc.facQm1) kc.facQ
  set hiN1 := Nat.div (Nat.add hi.N1 kc.facQm1) kc.facQ
  set hiN2 := Nat.div (Nat.add hi.N2 kc.facQm1) kc.facQ
  set m2 := maxM * maxM
  split_ifs at hchk with hov
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hov
  have hloP_lt : loP0 + maxM * loP1 + m2 * loP2 < 2 ^ 201 :=
    hkc_c201 ▸ ble_eq_false_lt hov.1.1.1
  have hloN_lt : loN0 + maxM * loN1 + m2 * loN2 < 2 ^ 201 :=
    hkc_c201 ▸ ble_eq_false_lt hov.1.1.2
  have hhiP_lt : hiP0 + maxM * hiP1 + m2 * hiP2 < 2 ^ 201 :=
    hkc_c201 ▸ ble_eq_false_lt hov.1.2
  have hhiN_lt : hiN0 + maxM * hiN1 + m2 * hiN2 < 2 ^ 201 :=
    hkc_c201 ▸ ble_eq_false_lt hov.2
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hmLo, hmHi⟩, hcw_chk⟩
  let loPosW := loP0 * wm.ones + loP1 * wm.ramp + loP2 * wm.quad
  let loNegW := loN0 * wm.ones + loN1 * wm.ramp + loN2 * wm.quad
  let hiPosW := hiP0 * wm.ones + hiP1 * wm.ramp + hiP2 * wm.quad
  let hiNegW := hiN0 * wm.ones + hiN1 * wm.ramp + hiN2 * wm.quad
  have hloSub := packed_quad_sub_sound_wide (len := wm.L) hwm_L hloP_lt hloN_lt (by
    have h1 := Nat.eq_of_beq_eq_true hmLo
    rwa [hwm_ones, hwm_ramp, hwm_quad, hwm_gMask] at h1)
  have hhiSub := packed_quad_sub_sound_wide (len := wm.L) hwm_L hhiP_lt hhiN_lt (by
    have h1 := Nat.eq_of_beq_eq_true hmHi
    rwa [hwm_ones, hwm_ramp, hwm_quad, hwm_gMask] at h1)
  rw [← hwm_ones, ← hwm_ramp, ← hwm_quad] at hloSub hhiSub
  have h201_239 : (2 ^ 201 : ℕ) < 2 ^ 239 := Nat.pow_lt_pow_right (by omega : 1 < 2) (by decide : 201 < 239)
  have hcw := checkWordsAll_sound hwm_L hwm_bias hwm_gMask hwm_top hwm_mL
    hloSub.1 hhiSub.1 (fun m hm => (hloSub.2 m hm).2.2.trans h201_239)
    (fun m hm => (hhiSub.2 m hm).2.2.trans h201_239) wsL hcw_chk
  have hqm1_eq : kc.facQm1 = kc.facQ - 1 := by rw [hkc_qm1, hkc_q]
  intro p hp m hm l_m u_m hl_lo hl_hi hu_lo hu_hi
  have hlo_lane_eq := hloSub.2 m hm
  have hhi_lane_eq := hhiSub.2 m hm
  have hlo_div := poly_div_le_comb lo.P0 lo.P1 lo.P2 lo.N0 lo.N1 lo.N2 kc.facQ m hfac_pos
    (by have h := hlo_lane_eq.1; dsimp only [loP0, loP1, loP2, loN0, loN1, loN2] at h; rwa [hqm1_eq] at h)
  have hhi_div := poly_div_ge_comb hi.P0 hi.P1 hi.P2 hi.N0 hi.N1 hi.N2 kc.facQ m hfac_pos
    (by have h := hhi_lane_eq.1; dsimp only [hiP0, hiP1, hiP2, hiN0, hiN1, hiN2] at h; rwa [hqm1_eq] at h)
  rw [← hqm1_eq] at hlo_div hhi_div
  change ((lo.P0 + m * lo.P1 + m * m * lo.P2 : ℕ) : ℤ) - ((lo.N0 + m * lo.N1 + m * m * lo.N2 : ℕ) : ℤ) ≤
      ((loP0 + m * loP1 + m * m * loP2 - (loN0 + m * loN1 + m * m * loN2) : ℕ) : ℤ) * (kc.facQ : ℤ) at hlo_div
  change ((hiP0 + m * hiP1 + m * m * hiP2 - (hiN0 + m * hiN1 + m * m * hiN2) : ℕ) : ℤ) * (kc.facQ : ℤ) ≤
      ((hi.P0 + m * hi.P1 + m * m * hi.P2 : ℕ) : ℤ) - ((hi.N0 + m * hi.N1 + m * m * hi.N2 : ℕ) : ℤ) at hhi_div
  rw [← hlo_lane_eq.2.1, hkc_q] at hlo_div
  rw [← hhi_lane_eq.2.1, hkc_q] at hhi_div
  have hsw := hcw p hp m hm
  have hlo_poly : kc.fac200 + u_m * kc.uSc + rfSlack.hConstHi + rfSlack.fNz * (jl0 + m * S + 1) +
      (match rf0.ilNn with | true => 0 | false => rf0.hIl * (l_m * (a0 + m * S + 1))) + budNegSc ≤
      lo.P0 + m * lo.P1 + m * m * lo.P2 ∧
      lo.N0 + m * lo.N1 + m * m * lo.N2 ≤
      (match rf0.ilNn with | true => kc.shift120H + rf0.hIl * (l_m * (a0 + m * S)) | false => kc.shift120H) + budPosSc := by
    have hu_sc : u_m * kc.uSc ≤ (u0Hi + m * u1Hi + m * m * e2Hi) * kc.uSc :=
      Nat.mul_le_mul_right kc.uSc hu_hi
    have hbase : kc.fac200 + u_m * kc.uSc + rfSlack.hConstHi + rfSlack.fNz * (jl0 + m * S + 1) + budNegSc ≤
        bLoP0 + m * bLoP1 + m * m * bLoP2 := by
      have hring : bLoP0 + m * bLoP1 + m * m * bLoP2 =
          kc.fac200 + budNegSc + (u0Hi + m * u1Hi + m * m * e2Hi) * kc.uSc + rfSlack.hConstHi + rfSlack.fNz * (jl0 + m * S + 1) := by
        dsimp only [bLoP0, bLoP1, bLoP2]; ring
      rw [hring]; omega
    dsimp only [lo]
    rw [hil_eq.1, hil_eq.2.1]
    cases rf0.ilNn with
    | true =>
      dsimp only
      refine ⟨by simpa only [Nat.add_zero] using hbase, ?_⟩
      have hqp := quad_prod_lo l0Lo e1Lo e2Lo a0 S m l_m hl_lo
      have hmul : rf0.hIl * (l0Lo * a0) + m * (rf0.hIl * (l0Lo * S + e1Lo * a0)) + m * m * (rf0.hIl * (e1Lo * S + e2Lo * a0)) ≤
          rf0.hIl * (l_m * (a0 + m * S)) := by
        have hring : rf0.hIl * (l0Lo * a0) + m * (rf0.hIl * (l0Lo * S + e1Lo * a0)) + m * m * (rf0.hIl * (e1Lo * S + e2Lo * a0)) =
            rf0.hIl * (l0Lo * a0 + m * (l0Lo * S + e1Lo * a0) + m * m * (e1Lo * S + e2Lo * a0)) := by ring
        rw [hring]; exact Nat.mul_le_mul_left rf0.hIl hqp
      omega
    | false =>
      dsimp only
      have hqp := quad_prod_hi_wide wm.L l0 e1Hi e2Hi (a0 + 1) S m l_m hm hl_hi
      have hmul : rf0.hIl * (l_m * (a0 + m * S + 1)) ≤
          rf0.hIl * (l0 * (a0 + 1)) + m * (rf0.hIl * (l0 * S + e1Hi * (a0 + 1))) +
            m * m * (rf0.hIl * (e1Hi * S + e2Hi * (a0 + 1) + maxM * (e2Hi * S))) := by
        have h1 : l_m * (a0 + m * S + 1) = l_m * ((a0 + 1) + m * S) := by ring
        have hring : rf0.hIl * (l0 * (a0 + 1)) + m * (rf0.hIl * (l0 * S + e1Hi * (a0 + 1))) +
            m * m * (rf0.hIl * (e1Hi * S + e2Hi * (a0 + 1) + maxM * (e2Hi * S))) =
            rf0.hIl * (l0 * (a0 + 1) + m * (l0 * S + e1Hi * (a0 + 1)) + m * m * (e1Hi * S + e2Hi * (a0 + 1) + maxM * (e2Hi * S))) := by
          ring
        rw [h1, hring]; exact Nat.mul_le_mul_left rf0.hIl hqp
      have hring_rhs : (bLoP0 + rf0.hIl * (l0 * (a0 + 1))) + m * (bLoP1 + rf0.hIl * (l0 * S + e1Hi * (a0 + 1))) +
          m * m * (bLoP2 + rf0.hIl * (e1Hi * S + e2Hi * (a0 + 1) + maxM * (e2Hi * S))) =
          (bLoP0 + m * bLoP1 + m * m * bLoP2) +
          (rf0.hIl * (l0 * (a0 + 1)) + m * (rf0.hIl * (l0 * S + e1Hi * (a0 + 1))) +
            m * m * (rf0.hIl * (e1Hi * S + e2Hi * (a0 + 1) + maxM * (e2Hi * S)))) := by ring
      rw [hring_rhs]; refine ⟨by omega, ?_⟩
      omega
  have hhi_poly : hi.P0 + m * hi.P1 + m * m * hi.P2 ≤
      kc.fac200 + l_m * kc.uSc + budPosSc +
        (match rf0.iuNn with | true => rfSlack.hConstLo | false => rfSlack.hConstLo + rf0.hIu * (u_m * (a1 + m * S))) ∧
      kc.shift120H + rfSlack.fNz11 * (ju0 + m * S + 1) +
        (match rf0.iuNn with | true => rf0.hIu * (u_m * (a1 + m * S + 1)) | false => 0) + budNegSc ≤
      hi.N0 + m * hi.N1 + m * m * hi.N2 := by
    have hl_sc : (l0Lo + m * e1Lo + m * m * e2Lo) * kc.uSc ≤ l_m * kc.uSc :=
      Nat.mul_le_mul_right kc.uSc hl_lo
    have hbaseP : bHiP0 + m * bHiP1 + m * m * bHiP2 ≤ kc.fac200 + l_m * kc.uSc + budPosSc + rfSlack.hConstLo := by
      have hring : bHiP0 + m * bHiP1 + m * m * bHiP2 =
          kc.fac200 + budPosSc + (l0Lo + m * e1Lo + m * m * e2Lo) * kc.uSc + rfSlack.hConstLo := by
        dsimp only [bHiP0, bHiP1, bHiP2]; ring
      rw [hring]; omega
    have hbaseN : budNegSc + kc.shift120H + rfSlack.fNz11 * (ju0 + m * S + 1) ≤ bHiN0 + m * bHiN1 := by
      have hring : bHiN0 + m * bHiN1 = budNegSc + kc.shift120H + rfSlack.fNz11 * (ju0 + m * S + 1) := by
        dsimp only [bHiN0, bHiN1]; ring
      rw [hring]
    dsimp only [hi]
    rw [hil_eq.2.2.1, hil_eq.2.2.2]
    cases rf0.iuNn with
    | true =>
      dsimp only
      refine ⟨by omega, ?_⟩
      have hqp := quad_prod_hi_wide wm.L u0Hi u1Hi e2Hi (a1 + 1) S m u_m hm hu_hi
      have hmul : rf0.hIu * (u_m * (a1 + m * S + 1)) ≤
          rf0.hIu * (u0Hi * (a1 + 1)) + m * (rf0.hIu * (u0Hi * S + u1Hi * (a1 + 1))) +
            m * m * (rf0.hIu * (u1Hi * S + e2Hi * (a1 + 1) + maxM * (e2Hi * S))) := by
        have h1 : u_m * (a1 + m * S + 1) = u_m * ((a1 + 1) + m * S) := by ring
        have hring : rf0.hIu * (u0Hi * (a1 + 1)) + m * (rf0.hIu * (u0Hi * S + u1Hi * (a1 + 1))) +
            m * m * (rf0.hIu * (u1Hi * S + e2Hi * (a1 + 1) + maxM * (e2Hi * S))) =
            rf0.hIu * (u0Hi * (a1 + 1) + m * (u0Hi * S + u1Hi * (a1 + 1)) + m * m * (u1Hi * S + e2Hi * (a1 + 1) + maxM * (e2Hi * S))) := by
          ring
        rw [h1, hring]; exact Nat.mul_le_mul_left rf0.hIu hqp
      have hring_rhs : (bHiN0 + rf0.hIu * (u0Hi * (a1 + 1))) + m * (bHiN1 + rf0.hIu * (u0Hi * S + u1Hi * (a1 + 1))) +
          m * m * (rf0.hIu * (u1Hi * S + e2Hi * (a1 + 1) + maxM * (e2Hi * S))) =
          (bHiN0 + m * bHiN1) +
          (rf0.hIu * (u0Hi * (a1 + 1)) + m * (rf0.hIu * (u0Hi * S + u1Hi * (a1 + 1))) +
            m * m * (rf0.hIu * (u1Hi * S + e2Hi * (a1 + 1) + maxM * (e2Hi * S)))) := by ring
      rw [hring_rhs]; omega
    | false =>
      dsimp only
      have hqp := quad_prod_lo u0Lo u1Lo e2Lo a1 S m u_m hu_lo
      have hmul : rf0.hIu * (u0Lo * a1) + m * (rf0.hIu * (u0Lo * S + u1Lo * a1)) + m * m * (rf0.hIu * (u1Lo * S + e2Lo * a1)) ≤
          rf0.hIu * (u_m * (a1 + m * S)) := by
        have hring : rf0.hIu * (u0Lo * a1) + m * (rf0.hIu * (u0Lo * S + u1Lo * a1)) + m * m * (rf0.hIu * (u1Lo * S + e2Lo * a1)) =
            rf0.hIu * (u0Lo * a1 + m * (u0Lo * S + u1Lo * a1) + m * m * (u1Lo * S + e2Lo * a1)) := by ring
        rw [hring]; exact Nat.mul_le_mul_left rf0.hIu hqp
      have hring_lhs : (bHiP0 + rf0.hIu * (u0Lo * a1)) + m * (bHiP1 + rf0.hIu * (u0Lo * S + u1Lo * a1)) +
          m * m * (bHiP2 + rf0.hIu * (u1Lo * S + e2Lo * a1)) =
          (bHiP0 + m * bHiP1 + m * m * bHiP2) +
          (rf0.hIu * (u0Lo * a1) + m * (rf0.hIu * (u0Lo * S + u1Lo * a1)) + m * m * (rf0.hIu * (u1Lo * S + e2Lo * a1))) := by ring
      rw [hring_lhs]; refine ⟨by omega, ?_⟩
      omega
  refine ⟨lane 240 m (loPosW - loNegW), lane 240 m (hiPosW - hiNegW), ?_, ?_, hsw.1, hsw.2⟩
  · have h1 := Int.ofNat_le.mpr hlo_poly.1
    have h2 := Int.ofNat_le.mpr hlo_poly.2
    simp only [Nat.cast_add, Nat.cast_mul] at h1 h2 hlo_div ⊢
    linarith [h1, h2, hlo_div]
  · have h1 := Int.ofNat_le.mpr hhi_poly.1
    have h2 := Int.ofNat_le.mpr hhi_poly.2
    simp only [Nat.cast_add, Nat.cast_mul] at h1 h2 hhi_div ⊢
    linarith [h1, h2, hhi_div]

set_option maxHeartbeats 1300000 in
private theorem checkBlock_quad_core {k b : ℕ} (hk : k ≤ 4) (i0 len jl0 juEnd l0 uE budPosSc budNegSc bPos bNeg sLo sHi : ℕ)
    (wm : WideMasks) (wsL : List (ℕ × ℕ)) (st0 : WalkState) (rf0 rfSlack : RegFast) (rE : Reg)
    (hwm_L : 0 < wm.L) (hwm_LS : wm.L * (QuadAP.mkKConsts k b).stepBin ≤ 16384)
    (hwm_ones : wm.ones = Ap2PowMomentLaw.packed 240 wm.L (fun _ => 1))
    (hwm_ramp : wm.ramp = Ap2PowMomentLaw.packed 240 wm.L (fun m => m))
    (hwm_quad : wm.quad = Ap2PowMomentLaw.packed 240 wm.L (fun m => m * m))
    (hwm_bias : wm.biasShift = Ap2PowMomentLaw.packed 240 wm.L (fun _ => 1) * (2 ^ 239 - 2 ^ 200))
    (hwm_gMask : wm.gMask = Nat.shiftLeft (Ap2PowMomentLaw.packed 240 wm.L (fun _ => 1)) 239)
    (hwm_top : wm.topMask = Ap2PowMomentLaw.packed 240 wm.L (fun _ => 1) * (((1 <<< 39) - 1) <<< 201))
    (hwm_mL : wm.mL = (1 <<< (240 * wm.L)) - 1)
    (hlen : wsL.length = 2 * 2 ^ k) (hlen_wm : len = wm.L)
    (hjl0_eq : jl0 = 2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * (i0 + 0)))
    (hjuEnd_add : juEnd = jl0 + (QuadAP.mkKConsts k b).stepBin * len)
    (hb0_le : 207488 ≤ jl0 / 512) (hbE_lt : juEnd / 512 < 247755)
    (hl0_eq : l0 = edge jl0) (huE_eq : uE = edge juEnd)
    (hl0_bound : 90000000000 ≤ l0)
    (huE_bound : uE ≤ 1100000000000) (hdE_27200 : uE / capB ≤ 27200)
    (hjl0_4194 : 4194304 ≤ jl0)
    (hinv0 : WalkInv st0) (hsd0 : st0.dCur = l0 / capB)
    (hrf0 : rf0 = mkRegFast (QuadAP.mkKConsts k b).h840 (QuadAP.mkKConsts k b).f840d (QuadAP.mkKConsts k b).f840_11 st0.reg)
    (hval0 : rf0.valid = true)
    (hSHi_le : (QuadAP.mkKConsts k b).h840 * sHi ≤ rf0.hConstLo)
    (hrfS : rfSlack =
      { valid := true, ilNn := rf0.ilNn, hIl := rf0.hIl, iuNn := rf0.iuNn, hIu := rf0.hIu
        hConstHi := rf0.hConstHi + (QuadAP.mkKConsts k b).h840 * sLo, hConstLo := rf0.hConstLo - (QuadAP.mkKConsts k b).h840 * sHi
        fNz := (QuadAP.mkKConsts k b).f840d * rE.nz, fNz11 := (QuadAP.mkKConsts k b).f840d * rE.nz + (QuadAP.mkKConsts k b).f840_11 })
    (hstep_slack : ∀ x j : ℕ, l0 ≤ x → x ≤ uE → jl0 ≤ j → j ≤ juEnd →
      ∀ t, st0.dCur ≤ t → t ≤ uE / capB →
        (stepRegList t st0.reg st0.rest).1.nz ≤ rE.nz ∧
        (centerUse capB x j jbCapB st0.reg).lo - (sLo : ℤ) ≤ (centerUse capB x j jbCapB (stepRegList t st0.reg st0.rest).1).lo ∧
        (centerUse capB x j jbCapB (stepRegList t st0.reg st0.rest).1).hi ≤ (centerUse capB x j jbCapB st0.reg).hi + (sHi : ℤ))
    (hbudPos : budPosSc = Nat.mul bPos (QuadAP.mkKConsts k b).boxScaleQ)
    (hbudNeg : budNegSc = Nat.mul bNeg (QuadAP.mkKConsts k b).boxScaleQ)
    (hbPos_eq : bPos = 4 * Nat.sqrt (max 90000000000 l0))
    (hbNeg_le : 0 ≤ bNeg)
    (hwords : ∀ u < 2 * 2 ^ k, ∀ m ≤ len,
      ((lane 240 m (wsL.getD u (0, 0)).1 : ℤ) - 2 ^ 239 =
        (2 ^ k : ℤ) * (QuadAP.strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m))).lo) ∧
      ((lane 240 m (wsL.getD u (0, 0)).2 : ℤ) - 2 ^ 239 =
        (2 ^ k : ℤ) * (QuadAP.strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m))).hi))
    (hquad : checkQuadWide (QuadAP.mkKConsts k b) wm jl0 l0 budPosSc budNegSc wsL rfSlack = true) :
    ∀ u < 2 * 2 ^ k, ∀ n : ℕ,
      max 90000000000 (edge (2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * i0))) ≤ n →
      n < edge (2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * (i0 + len))) →
      |psi (4 * 2 ^ k) ((oddResidues k).getD u 0) n - (n : ℝ) / ((4 * 2 ^ k).totient : ℝ)| ≤
        4 * Real.sqrt (n : ℝ) := by
  set kc := QuadAP.mkKConsts k b
  have hkc_q : kc.facQ = fac (4 * 2 ^ k) := by dsimp [kc, QuadAP.mkKConsts]; rw [Nat.one_shiftLeft]
  have hkc_qm1 : kc.facQm1 = fac (4 * 2 ^ k) - 1 := by dsimp [kc, QuadAP.mkKConsts]; rw [Nat.one_shiftLeft]
  have hkc_step : kc.stepBin = 2 ^ k * QuadAP.ws k b := by dsimp [kc, QuadAP.mkKConsts]; rw [Nat.one_shiftLeft]
  have hfac_pos : 0 < kc.facQ := by
    rw [hkc_q]; unfold fac Ap2PowCenter.F Ap2PowLogShort.wheel
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by decide)) (Nat.totient_pos.mpr (Nat.mul_pos (by decide) (Nat.two_pow_pos k)))
  have hq_pos : 0 < 4 * 2 ^ k := Nat.mul_pos (by decide) (Nat.two_pow_pos k)
  have hquad_s := checkQuadWide_sound (k := k) kc wm jl0 l0 budPosSc budNegSc wsL rf0 rfSlack
    hkc_q hkc_qm1 (Nat.one_shiftLeft 201)
    hwm_L hwm_ones hwm_ramp hwm_quad hwm_bias hwm_gMask hwm_top hwm_mL hfac_pos
    ⟨by rw [hrfS], by rw [hrfS], by rw [hrfS], by rw [hrfS]⟩ hquad
  intro u hu n hn_lo hn_hi
  have hle0_n : edge (2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * (i0 + 0))) ≤ n :=
    (le_max_right _ _).trans (by simpa only [Nat.add_zero] using hn_lo)
  obtain ⟨m, hm_lt, hm_lo, hm_hi⟩ := exists_step_interval
    (f := fun t => edge (2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * t))) len i0 n hle0_n hn_hi
  have hm_wm : m < wm.L := hlen_wm ▸ hm_lt
  set S := kc.stepBin
  have hjl_m_eq : 2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m)) = jl0 + m * S := by rw [hjl0_eq, hkc_step]; ring
  have hju_m_eq : 2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m + 1)) = jl0 + (m + 1) * S := by rw [hjl0_eq, hkc_step]; ring
  have hjuEnd_L : juEnd = jl0 + wm.L * S := by rw [hjuEnd_add, hlen_wm, mul_comm wm.L S]
  have hbE_L : (jl0 + wm.L * S) / tileSize < 247755 := by
    change (jl0 + wm.L * S) / 512 < 247755; rwa [← hjuEnd_L]
  have hmS_L : jl0 + m * S ≤ juEnd := by rw [hjuEnd_L]; exact Nat.add_le_add_left (Nat.mul_le_mul_right S (by omega)) jl0
  have hm1S_L : jl0 + (m + 1) * S ≤ juEnd := by rw [hjuEnd_L]; exact Nat.add_le_add_left (Nat.mul_le_mul_right S (by omega)) jl0
  have hbL_lo : 207488 ≤ (2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m))) / 512 := by
    rw [hjl_m_eq]; exact hb0_le.trans (Nat.div_le_div_right (Nat.le_add_right _ _))
  have hbL_hi : (2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m))) / 512 < 247755 := by
    rw [hjl_m_eq]; exact lt_of_le_of_lt (Nat.div_le_div_right hmS_L) hbE_lt
  have hbU_lo : 207488 ≤ (2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m + 1))) / 512 := by
    rw [hju_m_eq]; exact hb0_le.trans (Nat.div_le_div_right (Nat.le_add_right _ _))
  have hbU_hi : (2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m + 1))) / 512 < 247755 := by
    rw [hju_m_eq]; exact lt_of_le_of_lt (Nat.div_le_div_right hm1S_L) hbE_lt
  set l_m := edge (2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m)))
  set u_m := edge (2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m + 1)))
  have hl0_lm : l0 ≤ l_m := by
    dsimp only [l_m]; rw [hl0_eq, hjl_m_eq]; exact QuadAP.edge_le_of_le_walk hb0_le (by rwa [← hjl_m_eq]) (Nat.le_add_right _ _)
  have hlm_um : l_m ≤ u_m := by
    dsimp only [l_m, u_m]; rw [hjl_m_eq, hju_m_eq]
    exact QuadAP.edge_le_of_le_walk (by rwa [← hjl_m_eq]) (by rwa [← hju_m_eq]) (Nat.add_le_add_left (Nat.mul_le_mul_right S (Nat.le_succ m)) jl0)
  have hum_uE : u_m ≤ uE := by
    dsimp only [u_m]; rw [huE_eq, hju_m_eq]; exact QuadAP.edge_le_of_le_walk (by rwa [← hju_m_eq]) hbE_lt hm1S_L
  have hdu_ge : l_m / capB ≤ u_m / capB := Nat.div_le_div_right hlm_um
  have hdu_27 : u_m / capB ≤ 27200 := (Nat.div_le_div_right hum_uE).trans hdE_27200
  have hdl_27 : l_m / capB ≤ 27200 := hdu_ge.trans hdu_27
  have hdl_ge : st0.dCur ≤ l_m / capB := hsd0 ▸ Nat.div_le_div_right hl0_lm
  have hdu_leE : u_m / capB ≤ uE / capB := Nat.div_le_div_right hum_uE
  have hdl_leE : l_m / capB ≤ uE / capB := hdu_ge.trans hdu_leE
  set st_m := advanceReg (l_m / capB) st0
  have hinv_m : WalkInv st_m := advanceReg_inv hinv0 hdl_ge hdl_27
  set st'_m := advanceReg (u_m / capB) st_m
  have hinv'_m : WalkInv st'_m := advanceReg_inv hinv_m hdu_ge hdu_27
  have hst'_reg : st'_m.reg = (stepRegList (u_m / capB) st0.reg st0.rest).1 := by
    have hb := advanceReg_inv hinv0 (hdl_ge.trans hdu_ge) hdu_27
    have hst_inv : st'_m.reg = record (u_m / capB) := hinv'_m.2.1
    have hst0_inv : (stepRegList (u_m / capB) st0.reg st0.rest).1 = record (u_m / capB) := hb.2.1
    rw [hst_inv, hst0_inv]
  have hstm_reg : st_m.reg = (stepRegList (l_m / capB) st0.reg st0.rest).1 := rfl
  have hl_quad := QuadAP.edge_quad_bounds_wide hwm_LS (by omega : m ≤ wm.L) hb0_le hbE_L (by rw [← hl0_eq]; omega)
  have hu_quad := QuadAP.edge_quad_bounds_wide hwm_LS (by omega : m + 1 ≤ wm.L) hb0_le hbE_L (by rw [← hl0_eq]; omega)
  rw [← hl0_eq, ← hjl_m_eq] at hl_quad
  rw [← hl0_eq, ← hju_m_eq] at hu_quad
  have hu_lo_b : ((l0 - 1) + ((l0 - 1) * S) >>> 22 + ((l0 - 1) * (S * S)) >>> 45) +
      m * (((l0 - 1) * S) >>> 22 + 2 * (((l0 - 1) * (S * S)) >>> 45)) + m * m * (((l0 - 1) * (S * S)) >>> 45) ≤ u_m := by
    have hring : ((l0 - 1) + ((l0 - 1) * S) >>> 22 + ((l0 - 1) * (S * S)) >>> 45) +
        m * (((l0 - 1) * S) >>> 22 + 2 * (((l0 - 1) * (S * S)) >>> 45)) + m * m * (((l0 - 1) * (S * S)) >>> 45) =
        (l0 - 1) + (m + 1) * (((l0 - 1) * S) >>> 22) + (m + 1) * (m + 1) * (((l0 - 1) * (S * S)) >>> 45) := by ring
    rw [hring]; exact hu_quad.1
  have hu_hi_b : u_m ≤ (l0 + (l0 * S + 4194303) >>> 22 + (513 * l0 * (S * S) + 18014398509481983) >>> 54) +
      m * ((l0 * S + 4194303) >>> 22 + 2 * ((513 * l0 * (S * S) + 18014398509481983) >>> 54)) +
      m * m * ((513 * l0 * (S * S) + 18014398509481983) >>> 54) := by
    have hring : (l0 + (l0 * S + 4194303) >>> 22 + (513 * l0 * (S * S) + 18014398509481983) >>> 54) +
        m * ((l0 * S + 4194303) >>> 22 + 2 * ((513 * l0 * (S * S) + 18014398509481983) >>> 54)) +
        m * m * ((513 * l0 * (S * S) + 18014398509481983) >>> 54) =
        l0 + (m + 1) * ((l0 * S + 4194303) >>> 22) + (m + 1) * (m + 1) * ((513 * l0 * (S * S) + 18014398509481983) >>> 54) := by ring
    rw [hring]; exact hu_quad.2
  have hjl_m_4194 : 4194304 ≤ jl0 + m * S := hjl0_4194.trans (Nat.le_add_right _ _)
  have hju_m_4194 : 4194304 ≤ jl0 + (m + 1) * S := hjl0_4194.trans (Nat.le_add_right _ _)
  have ha_l_eq : (jl0 + m * S) - 4194304 = (jl0 - 4194304) + m * S := by omega
  have ha_u_eq : (jl0 + (m + 1) * S) - 4194304 = ((jl0 - 4194304) + S) + m * S := sub_add_mul_succ jl0 S m hjl0_4194
  have hcLo_0 := QuadAP.cLo_nat_free (k := k) (x := l_m) (j := jl0 + m * S) hjl_m_4194 (r := st0.reg)
    (h840 := kc.h840) (f840d := kc.f840d) (f840_11 := kc.f840_11) (shift120H := kc.shift120H)
    rfl (by dsimp [kc, QuadAP.mkKConsts]; rw [Nat.one_shiftLeft]) rfl (hrf0 ▸ hval0)
  have hcHi_0 := QuadAP.cHi_nat_free (k := k) (x := u_m) (j := jl0 + (m + 1) * S) hju_m_4194 (r := st0.reg)
    (h840 := kc.h840) (f840d := kc.f840d) (f840_11 := kc.f840_11) (shift120H := kc.shift120H)
    rfl (by dsimp [kc, QuadAP.mkKConsts]; rw [Nat.one_shiftLeft]) (by dsimp [kc, QuadAP.mkKConsts]; rw [Nat.one_shiftLeft]) rfl (hrf0 ▸ hval0)
  rw [← hrf0] at hcLo_0 hcHi_0
  dsimp only at hcLo_0 hcHi_0
  have hu_len : u < wsL.length := hlen.symm ▸ hu
  have hp_mem : wsL.getD u (0, 0) ∈ wsL := by
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_len, Option.getD_some] using List.getElem_mem hu_len
  obtain ⟨lo_m, hi_m, hquad_lo, hquad_hi, hsw1, hsw2⟩ :=
    hquad_s (wsL.getD u (0, 0)) hp_mem m hm_wm l_m u_m hl_quad.1 hl_quad.2 hu_lo_b hu_hi_b
  obtain ⟨hl_nz, hl_cLo, _⟩ := hstep_slack l_m (jl0 + m * S) hl0_lm (hlm_um.trans hum_uE)
    (Nat.le_add_right _ _) hmS_L (l_m / capB) hdl_ge hdl_leE
  obtain ⟨hu_nz, _, hu_cHi⟩ := hstep_slack u_m (jl0 + (m + 1) * S) (hl0_lm.trans hlm_um) hum_uE
    (Nat.le_add_right _ _) hm1S_L (u_m / capB) (hdl_ge.trans hdu_ge) hdu_leE
  rw [← hstm_reg] at hl_nz hl_cLo
  rw [← hst'_reg] at hu_nz hu_cHi
  have hshPos : budPosSc = (bPos : ℤ).toNat * boxScale (4 * 2 ^ k) := by
    rw [hbudPos]; dsimp [kc, QuadAP.mkKConsts]; rw [Nat.one_shiftLeft]
  have hshNeg : budNegSc = (bNeg : ℤ).toNat * boxScale (4 * 2 ^ k) := by
    rw [hbudNeg]; dsimp [kc, QuadAP.mkKConsts]; rw [Nat.one_shiftLeft]
  have hkc_h840Z : (kc.h840 : ℤ) = 840 * (phiWheel : ℤ) := by dsimp [kc, QuadAP.mkKConsts]
  have hkc_f840dZ : (kc.f840d : ℤ) = 840 * (fac (4 * 2 ^ k) : ℤ) * (QuadAP.dValK k : ℤ) := by
    dsimp [kc, QuadAP.mkKConsts]; rw [Nat.one_shiftLeft]
  have hkc_f840_11Z : (kc.f840_11 : ℤ) = 840 * (fac (4 * 2 ^ k) : ℤ) * 11 := by
    dsimp [kc, QuadAP.mkKConsts]; rw [Nat.one_shiftLeft]
  have hkc_f200Z : (kc.fac200 : ℤ) = ((fac (4 * 2 ^ k) <<< 200 : ℕ) : ℤ) := by
    dsimp [kc, QuadAP.mkKConsts]; rw [Nat.one_shiftLeft]
  have hkc_uScZ : (kc.uSc : ℤ) = (uScale : ℤ) := rfl
  have hl_lo_num :
      (((fac (4 * 2 ^ k) <<< 200) + u_m * uScale + budNegSc : ℕ) : ℤ) - (budPosSc : ℤ) -
        (840 * (phiWheel : ℤ) * (centerUse capB l_m (jl0 + m * S) jbCapB st_m.reg).lo -
          840 * (fac (4 * 2 ^ k) : ℤ) * (st_m.reg.nz : ℤ) * (QuadAP.dValK k : ℤ) * (((jl0 + m * S : ℕ) : ℤ) + 1)) ≤
      (lo_m : ℤ) * (fac (4 * 2 ^ k) : ℤ) := by
    have hdiff_cLo : 840 * (phiWheel : ℤ) * ((centerUse capB l_m (jl0 + m * S) jbCapB st0.reg).lo - (sLo : ℤ)) ≤
        840 * (phiWheel : ℤ) * (centerUse capB l_m (jl0 + m * S) jbCapB st_m.reg).lo := by
      exact mul_le_mul_of_nonneg_left hl_cLo (by positivity)
    have hdiff_nz : 840 * (fac (4 * 2 ^ k) : ℤ) * (st_m.reg.nz : ℤ) * (QuadAP.dValK k : ℤ) * (((jl0 + m * S : ℕ) : ℤ) + 1) ≤
        840 * (fac (4 * 2 ^ k) : ℤ) * (rE.nz : ℤ) * (QuadAP.dValK k : ℤ) * (((jl0 + m * S : ℕ) : ℤ) + 1) := by
      have h1 : 840 * (fac (4 * 2 ^ k) : ℤ) * (st_m.reg.nz : ℤ) ≤ 840 * (fac (4 * 2 ^ k) : ℤ) * (rE.nz : ℤ) :=
        mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hl_nz) (by positivity)
      have h2 : 840 * (fac (4 * 2 ^ k) : ℤ) * (st_m.reg.nz : ℤ) * (QuadAP.dValK k : ℤ) ≤
          840 * (fac (4 * 2 ^ k) : ℤ) * (rE.nz : ℤ) * (QuadAP.dValK k : ℤ) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have hrfS_lo : ((kc.fac200 + u_m * kc.uSc + rfSlack.hConstHi + rfSlack.fNz * (jl0 + m * S + 1) +
        (match rf0.ilNn with | true => 0 | false => rf0.hIl * (l_m * (jl0 - 4194304 + m * S + 1))) + budNegSc : ℕ) : ℤ) -
        (((match rf0.ilNn with | true => kc.shift120H + rf0.hIl * (l_m * (jl0 - 4194304 + m * S)) | false => kc.shift120H) + budPosSc : ℕ) : ℤ) =
        (((fac (4 * 2 ^ k) <<< 200) + u_m * uScale + budNegSc : ℕ) : ℤ) - (budPosSc : ℤ) -
          (840 * (phiWheel : ℤ) * ((centerUse capB l_m (jl0 + m * S) jbCapB st0.reg).lo - (sLo : ℤ)) -
            840 * (fac (4 * 2 ^ k) : ℤ) * (rE.nz : ℤ) * (QuadAP.dValK k : ℤ) * (((jl0 + m * S : ℕ) : ℤ) + 1)) := by
      have hc0_z : ((match rf0.ilNn with | true => kc.shift120H + rf0.hIl * (l_m * (jl0 - 4194304 + m * S)) | false => kc.shift120H : ℕ) : ℤ) -
          ((rf0.hConstHi + (match rf0.ilNn with | true => 0 | false => rf0.hIl * (l_m * (jl0 - 4194304 + m * S + 1))) : ℕ) : ℤ) =
          840 * (phiWheel : ℤ) * (centerUse capB l_m (jl0 + m * S) jbCapB st0.reg).lo := by
        have hfnz0 : rf0.fNz = kc.f840d * st0.reg.nz := by rw [hrf0]; rfl
        have hnz0_comm : 840 * (fac (4 * 2 ^ k) : ℤ) * (QuadAP.dValK k : ℤ) * (st0.reg.nz : ℤ) =
            840 * (fac (4 * 2 ^ k) : ℤ) * (st0.reg.nz : ℤ) * (QuadAP.dValK k : ℤ) := by ring
        have h := hcLo_0
        rw [hfnz0] at h
        cases h_il : rf0.ilNn <;> simp only [h_il, ha_l_eq] at h ⊢ <;>
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
            hkc_f840dZ, hnz0_comm, mul_add] at h ⊢ <;>
          linarith only [h]
      have hnzE_comm : 840 * (fac (4 * 2 ^ k) : ℤ) * (QuadAP.dValK k : ℤ) * (rE.nz : ℤ) =
          840 * (fac (4 * 2 ^ k) : ℤ) * (rE.nz : ℤ) * (QuadAP.dValK k : ℤ) := by ring
      rw [hrfS]; dsimp only
      cases h_il : rf0.ilNn <;>
        simp only [h_il, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
          hkc_h840Z, hkc_f840dZ, hkc_f200Z, hkc_uScZ, hnzE_comm, mul_add, mul_sub] at hc0_z ⊢ <;>
        linarith only [hc0_z]
    rw [hrfS_lo] at hquad_lo
    linarith only [hdiff_cLo, hdiff_nz, hquad_lo]
  have hhi_num_le : (hi_m : ℤ) * (fac (4 * 2 ^ k) : ℤ) ≤
      (((fac (4 * 2 ^ k) <<< 200) + l_m * uScale + budPosSc : ℕ) : ℤ) - (budNegSc : ℤ) -
        (840 * (phiWheel : ℤ) * (centerUse capB u_m (jl0 + (m + 1) * S) jbCapB st'_m.reg).hi +
          840 * (fac (4 * 2 ^ k) : ℤ) * ((st'_m.reg.nz : ℤ) * (QuadAP.dValK k : ℤ) + 11) * (((jl0 + (m + 1) * S : ℕ) : ℤ) + 1)) := by
    have hdiff_cHi : 840 * (phiWheel : ℤ) * (centerUse capB u_m (jl0 + (m + 1) * S) jbCapB st'_m.reg).hi ≤
        840 * (phiWheel : ℤ) * ((centerUse capB u_m (jl0 + (m + 1) * S) jbCapB st0.reg).hi + (sHi : ℤ)) :=
      mul_le_mul_of_nonneg_left hu_cHi (by positivity)
    have hdiff_nz : 840 * (fac (4 * 2 ^ k) : ℤ) * ((st'_m.reg.nz : ℤ) * (QuadAP.dValK k : ℤ) + 11) * (((jl0 + (m + 1) * S : ℕ) : ℤ) + 1) ≤
        840 * (fac (4 * 2 ^ k) : ℤ) * ((rE.nz : ℤ) * (QuadAP.dValK k : ℤ) + 11) * (((jl0 + (m + 1) * S : ℕ) : ℤ) + 1) := by
      have hm1 : (st'_m.reg.nz : ℤ) * (QuadAP.dValK k : ℤ) ≤ (rE.nz : ℤ) * (QuadAP.dValK k : ℤ) :=
        mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hu_nz) (Int.natCast_nonneg _)
      have h1 : (st'_m.reg.nz : ℤ) * (QuadAP.dValK k : ℤ) + 11 ≤ (rE.nz : ℤ) * (QuadAP.dValK k : ℤ) + 11 := by omega
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℤ) ≤ 840 * (fac (4 * 2 ^ k) : ℤ))
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have hrfS_hi : ((kc.fac200 + l_m * kc.uSc + budPosSc +
        (match rf0.iuNn with | true => rfSlack.hConstLo | false => rfSlack.hConstLo + rf0.hIu * (u_m * (jl0 - 4194304 + S + m * S))) : ℕ) : ℤ) -
        ((kc.shift120H + rfSlack.fNz11 * (jl0 + S + m * S + 1) +
          (match rf0.iuNn with | true => rf0.hIu * (u_m * (jl0 - 4194304 + S + m * S + 1)) | false => 0) + budNegSc : ℕ) : ℤ) =
        (((fac (4 * 2 ^ k) <<< 200) + l_m * uScale + budPosSc : ℕ) : ℤ) - (budNegSc : ℤ) -
          (840 * (phiWheel : ℤ) * ((centerUse capB u_m (jl0 + (m + 1) * S) jbCapB st0.reg).hi + (sHi : ℤ)) +
            840 * (fac (4 * 2 ^ k) : ℤ) * ((rE.nz : ℤ) * (QuadAP.dValK k : ℤ) + 11) * (((jl0 + (m + 1) * S : ℕ) : ℤ) + 1)) := by
      have hc0_z : ((kc.shift120H + (match rf0.iuNn with | true => rf0.hIu * (u_m * (jl0 - 4194304 + S + m * S + 1)) | false => 0) : ℕ) : ℤ) -
          ((match rf0.iuNn with | true => rf0.hConstLo | false => rf0.hConstLo + rf0.hIu * (u_m * (jl0 - 4194304 + S + m * S)) : ℕ) : ℤ) =
          840 * (phiWheel : ℤ) * (centerUse capB u_m (jl0 + (m + 1) * S) jbCapB st0.reg).hi := by
        have hfnz11 : rf0.fNz11 = kc.f840d * st0.reg.nz + kc.f840_11 := by rw [hrf0]; rfl
        have hnz0_comm : 840 * (fac (4 * 2 ^ k) : ℤ) * (QuadAP.dValK k : ℤ) * (st0.reg.nz : ℤ) =
            840 * (fac (4 * 2 ^ k) : ℤ) * ((st0.reg.nz : ℤ) * (QuadAP.dValK k : ℤ)) := by ring
        have h := hcHi_0
        rw [hfnz11] at h
        cases h_iu : rf0.iuNn <;> simp only [h_iu, ha_u_eq] at h ⊢ <;>
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
            hkc_f840dZ, hkc_f840_11Z, hnz0_comm, add_mul, mul_add, one_mul] at h ⊢ <;>
          linarith only [h]
      have hnzE_comm : 840 * (fac (4 * 2 ^ k) : ℤ) * (QuadAP.dValK k : ℤ) * (rE.nz : ℤ) =
          840 * (fac (4 * 2 ^ k) : ℤ) * ((rE.nz : ℤ) * (QuadAP.dValK k : ℤ)) := by ring
      rw [hrfS]; dsimp only
      have hj_id : jl0 + S + m * S + 1 = jl0 + (m + 1) * S + 1 := by ring
      rw [hj_id]
      cases h_iu : rf0.iuNn <;>
        simp only [h_iu, Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.cast_sub hSHi_le,
          hkc_h840Z, hkc_f840dZ, hkc_f840_11Z, hkc_f200Z, hkc_uScZ, hnzE_comm, add_mul, mul_add, one_mul] at hc0_z ⊢ <;>
        linarith only [hc0_z]
    rw [hrfS_hi] at hquad_hi
    linarith only [hdiff_cHi, hdiff_nz, hquad_hi]
  set cLo_m : ℤ := 840 * (phiWheel : ℤ) * (centerUse capB l_m (2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m))) jbCapB st_m.reg).lo -
      840 * (fac (4 * 2 ^ k) : ℤ) * (st_m.reg.nz : ℤ) * (QuadAP.dValK k : ℤ) * (((2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m)) : ℕ) : ℤ) + 1)
  set cLoP_m : ℕ := cLo_m.toNat
  set cLoN_m : ℕ := (-cLo_m).toNat
  have hcLo_m_eq : cLo_m = (cLoP_m : ℤ) - (cLoN_m : ℤ) := by dsimp only [cLoP_m, cLoN_m]; omega
  set cHi_m : ℤ := 840 * (phiWheel : ℤ) * (centerUse capB u_m (2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m + 1))) jbCapB st'_m.reg).hi +
      840 * (fac (4 * 2 ^ k) : ℤ) * ((st'_m.reg.nz : ℤ) * (QuadAP.dValK k : ℤ) + 11) * (((2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m + 1)) : ℕ) : ℤ) + 1)
  set cHiP_m : ℕ := cHi_m.toNat
  set cHiN_m : ℕ := (-cHi_m).toNat
  have hcHi_m_eq : cHi_m = (cHiP_m : ℤ) - (cHiN_m : ℤ) := by dsimp only [cHiP_m, cHiN_m]; omega
  have hju_le_end : 2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m + 1)) ≤ juEnd := by rw [hju_m_eq]; exact hm1S_L
  have hbud_m := QuadAP.bud_leaf_le hl0_lm hum_uE hju_le_end hbPos_eq hbNeg_le
  have hl_lo_num' : (((fac (4 * 2 ^ k) <<< 200) + u_m * uScale + cLoN_m + budNegSc : ℕ) : ℤ) - (cLoP_m + budPosSc : ℤ) ≤
      (lo_m : ℤ) * (fac (4 * 2 ^ k) : ℤ) := by
    have hring : (((fac (4 * 2 ^ k) <<< 200) + u_m * uScale + cLoN_m + budNegSc : ℕ) : ℤ) - (cLoP_m + budPosSc : ℤ) =
        (((fac (4 * 2 ^ k) <<< 200) + u_m * uScale + budNegSc : ℕ) : ℤ) - (budPosSc : ℤ) - cLo_m := by
      simp only [Nat.cast_add]; linarith only [hcLo_m_eq]
    rw [hring]
    simpa only [cLo_m, hjl_m_eq] using hl_lo_num
  have hhi_num_le' : (hi_m : ℤ) * (fac (4 * 2 ^ k) : ℤ) ≤
      (((fac (4 * 2 ^ k) <<< 200) + l_m * uScale + budPosSc + cHiN_m : ℕ) : ℤ) - (cHiP_m + budNegSc : ℤ) := by
    have hring : (((fac (4 * 2 ^ k) <<< 200) + l_m * uScale + budPosSc + cHiN_m : ℕ) : ℤ) - (cHiP_m + budNegSc : ℤ) =
        (((fac (4 * 2 ^ k) <<< 200) + l_m * uScale + budPosSc : ℕ) : ℤ) - (budNegSc : ℤ) - cHi_m := by
      simp only [Nat.cast_add]; linarith only [hcHi_m_eq]
    rw [hring]
    simpa only [cHi_m, hju_m_eq] using hhi_num_le
  have hlo_lim := loN_sound_of_le (q := 4 * 2 ^ k) (u := u_m) hq_pos hcLo_m_eq hshPos hshNeg
    (Int.natCast_nonneg bPos) (Int.natCast_nonneg bNeg) hbud_m hl_lo_num'
  have hhi_lim := hiN_sound_of_le (q := 4 * 2 ^ k) (lEff := l_m) hq_pos hcHi_m_eq hshPos hshNeg
    (Int.natCast_nonneg bPos) (Int.natCast_nonneg bNeg) hbud_m hhi_num_le'
  have hw0 := (hwords u hu m (by omega)).1
  have hw1 := (hwords u hu (m + 1) (by omega)).2
  rw [← Nat.add_assoc i0 m 1] at hw1
  have hchk_lo : loLimit (4 * 2 ^ k) u_m cLo_m
      (QuadAP.budFloor (max 90000000000 l_m) (2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m + 1)) + 1) u_m) ≤
      (2 ^ k : ℤ) * (QuadAP.strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m))).lo := by
    rw [← hw0]; exact hlo_lim.trans hsw1
  have hchk_hi : (2 ^ k : ℤ) * (QuadAP.strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m + 1))).hi ≤
      hiLimit (4 * 2 ^ k) (max 90000000000 l_m) cHi_m
        (QuadAP.budFloor (max 90000000000 l_m) (2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m + 1)) + 1) u_m) := by
    have hlEff_m : max 90000000000 l_m = l_m := max_eq_right (hl0_bound.trans hl0_lm)
    rw [← hw1, hlEff_m]; rw [hlEff_m] at hhi_lim; exact hsw2.trans hhi_lim
  have hn_lo_m : max 90000000000 l_m ≤ n := max_le ((le_max_left _ _).trans hn_lo) hm_lo
  have hn_hi_m : n ≤ u_m := Nat.le_of_lt hm_hi
  have hm_ws : 2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m + 1)) = 2 ^ k * ((QuadAP.JStart k b + QuadAP.ws k b * (i0 + m)) + QuadAP.ws k b) := by ring
  rw [hm_ws] at hchk_lo
  have hju1' : 207488 ≤ (2 ^ k * ((QuadAP.JStart k b + QuadAP.ws k b * (i0 + m)) + QuadAP.ws k b)) / 512 := hm_ws ▸ hbU_lo
  have hju2' : (2 ^ k * ((QuadAP.JStart k b + QuadAP.ws k b * (i0 + m)) + QuadAP.ws k b)) / 512 < 247755 := hm_ws ▸ hbU_hi
  have hchk_hi' : (2 ^ k : ℤ) * (QuadAP.strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) ((QuadAP.JStart k b + QuadAP.ws k b * (i0 + m)) + QuadAP.ws k b)).hi ≤
      hiLimit (4 * 2 ^ k) (max 90000000000 l_m)
        (840 * (phiWheel : ℤ) * (centerUse capB u_m (2 ^ k * ((QuadAP.JStart k b + QuadAP.ws k b * (i0 + m)) + QuadAP.ws k b)) jbCapB st'_m.reg).hi +
         840 * (fac (4 * 2 ^ k) : ℤ) * ((st'_m.reg.nz : ℤ) * (QuadAP.dValK k : ℤ) + 11) * (((2 ^ k * ((QuadAP.JStart k b + QuadAP.ws k b * (i0 + m)) + QuadAP.ws k b) : ℕ) : ℤ) + 1))
        (QuadAP.budFloor (max 90000000000 l_m) (2 ^ k * ((QuadAP.JStart k b + QuadAP.ws k b * (i0 + m)) + QuadAP.ws k b) + 1) u_m) := by
    have hidx : QuadAP.JStart k b + QuadAP.ws k b * (i0 + m + 1) = (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m)) + QuadAP.ws k b := by ring
    simpa only [cHi_m, hidx] using hchk_hi
  exact QuadAP.grid_step_sound (b := b) (j := QuadAP.JStart k b + QuadAP.ws k b * (i0 + m)) (l := l_m) (uVal := u_m)
    hk hu hinv_m hbL_lo hbL_hi hju1' hju2'
    rfl (by dsimp only [u_m]; rw [hm_ws])
    (hl0_bound.trans hl0_lm) (hl0_bound.trans (hl0_lm.trans hlm_um)) hlm_um (hum_uE.trans huE_bound)
    rfl hdu_27 hdu_ge rfl rfl rfl ⟨hchk_lo, hchk_hi'⟩ n hn_lo_m hn_hi_m

private theorem tryBlock_sound {k b : ℕ} (hk : k ≤ 4) (wm : WideMasks) (i0 len jl0 juEnd l0 uE dE : ℕ)
    (hwm_L : 0 < wm.L)
    (hwm_ones : wm.ones = Ap2PowMomentLaw.packed 240 wm.L (fun _ => 1))
    (hwm_ramp : wm.ramp = Ap2PowMomentLaw.packed 240 wm.L (fun m => m))
    (hwm_quad : wm.quad = Ap2PowMomentLaw.packed 240 wm.L (fun m => m * m))
    (hwm_bias : wm.biasShift = Ap2PowMomentLaw.packed 240 wm.L (fun _ => 1) * (2 ^ 239 - 2 ^ 200))
    (hwm_gMask : wm.gMask = Nat.shiftLeft (Ap2PowMomentLaw.packed 240 wm.L (fun _ => 1)) 239)
    (hwm_top : wm.topMask = Ap2PowMomentLaw.packed 240 wm.L (fun _ => 1) * (((1 <<< 39) - 1) <<< 201))
    (hwm_mL : wm.mL = (1 <<< (240 * wm.L)) - 1)
    (wsL : List (ℕ × ℕ)) (st0 : WalkState) (rf0 : RegFast) (stEnd : WalkState) (rfEnd : RegFast)
    (hlen : wsL.length = 2 * 2 ^ k)
    (hjl0_eq : jl0 = 2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * (i0 + 0)))
    (hjuEnd_add : juEnd = jl0 + (QuadAP.mkKConsts k b).stepBin * len)
    (hb0_le : 207488 ≤ jl0 / 512) (hbE_lt : juEnd / 512 < 247755)
    (hl0_eq : l0 = edge jl0) (huE_eq : uE = edge juEnd)
    (hl0_bound : 90000000000 ≤ l0) (huE_bound : uE ≤ 1100000000000)
    (hd0_dE : l0 / capB ≤ uE / capB) (hdE_27200 : uE / capB ≤ 27200) (hdE_eq : dE = uE / capB)
    (hst0_inv : WalkInv st0) (hsd0 : st0.dCur = l0 / capB)
    (hrf0 : rf0 = mkRegFast (QuadAP.mkKConsts k b).h840 (QuadAP.mkKConsts k b).f840d (QuadAP.mkKConsts k b).f840_11 st0.reg)
    (hwords : ∀ u < 2 * 2 ^ k, ∀ m ≤ len,
      ((lane 240 m (wsL.getD u (0, 0)).1 : ℤ) - 2 ^ 239 =
        (2 ^ k : ℤ) * (QuadAP.strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m))).lo) ∧
      ((lane 240 m (wsL.getD u (0, 0)).2 : ℤ) - 2 ^ 239 =
        (2 ^ k : ℤ) * (QuadAP.strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m))).hi))
    (htw : tryBlock (QuadAP.mkKConsts k b) wm len jl0 juEnd l0 uE dE wsL st0 rf0 = some (stEnd, rfEnd)) :
    WalkInv stEnd ∧ rfEnd = mkRegFast (QuadAP.mkKConsts k b).h840 (QuadAP.mkKConsts k b).f840d (QuadAP.mkKConsts k b).f840_11 stEnd.reg ∧
    (∀ u < 2 * 2 ^ k, ∀ n : ℕ,
      max 90000000000 (edge (2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * i0))) ≤ n →
      n < edge (2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * (i0 + len))) →
      |psi (4 * 2 ^ k) ((oddResidues k).getD u 0) n - (n : ℝ) / ((4 * 2 ^ k).totient : ℝ)| ≤
        4 * Real.sqrt (n : ℝ)) := by
  unfold tryBlock at htw
  dsimp only at htw
  set kc := QuadAP.mkKConsts k b
  cases hcond_w : (Nat.beq len wm.L && Nat.ble (Nat.mul wm.L kc.stepBin) 16384 &&
      Nat.ble 4194304 jl0 && rf0.valid) with
  | false =>
    rw [hcond_w] at htw; simp at htw
  | true =>
    rw [hcond_w] at htw; simp only [↓reduceIte] at htw
    simp only [Bool.and_eq_true] at hcond_w
    rcases hcond_w with ⟨⟨⟨hlen_b, hwm_b⟩, hjl0_b⟩, hval0⟩
    have hlen_wm : len = wm.L := Nat.eq_of_beq_eq_true hlen_b
    have hwm_LS : wm.L * kc.stepBin ≤ 16384 := by simpa only [nat_mul_eq] using Nat.ble_eq.mp hwm_b
    have hjl0_4194 : 4194304 ≤ jl0 := Nat.ble_eq.mp hjl0_b
    set nextU0 := nextThresh kc.capBv st0.rest
    set bPos := Nat.mul 4 (Nat.sqrt l0)
    set bNeg : ℕ := 0
    set budPosSc := Nat.mul bPos kc.boxScaleQ
    set budNegSc := Nat.mul bNeg kc.boxScaleQ
    have hbPos_eq : bPos = 4 * Nat.sqrt (max 90000000000 l0) := by
      rw [max_eq_right hl0_bound]
      rfl
    have hbNeg_le : 0 ≤ bNeg := Nat.zero_le _
    cases hnu : Nat.ble nextU0 uE with
    | false =>
      rw [hnu] at htw; simp only [Bool.not_false, ↓reduceIte] at htw
      have hnu_lt : uE < nextThresh capB st0.rest := ble_eq_false_lt hnu
      cases hqw : checkQuadWide kc wm jl0 l0 budPosSc budNegSc wsL rf0 with
      | false => rw [hqw] at htw; simp at htw
      | true =>
        rw [hqw] at htw; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at htw
        rcases htw with ⟨rfl, rfl⟩
        have hinv_E0 : WalkInv (advanceReg (uE / capB) st0) :=
          advanceReg_inv hst0_inv (by rw [hsd0]; exact hd0_dE) hdE_27200
        have hno_E : stepRegList (uE / capB) st0.reg st0.rest = (st0.reg, st0.rest) :=
          stepReg_no_adv_eq hnu_lt
        have hinv_end : WalkInv ⟨dE, st0.reg, st0.rest⟩ := by
          unfold advanceReg at hinv_E0; rw [hno_E] at hinv_E0; rw [hdE_eq]; exact hinv_E0
        have hslack0 : ∀ x j : ℕ, l0 ≤ x → x ≤ uE → jl0 ≤ j → j ≤ juEnd →
            ∀ t, st0.dCur ≤ t → t ≤ uE / capB →
              (stepRegList t st0.reg st0.rest).1.nz ≤ st0.reg.nz ∧
              (centerUse capB x j jbCapB st0.reg).lo - (0 : ℤ) ≤
                (centerUse capB x j jbCapB (stepRegList t st0.reg st0.rest).1).lo ∧
              (centerUse capB x j jbCapB (stepRegList t st0.reg st0.rest).1).hi ≤
                (centerUse capB x j jbCapB st0.reg).hi + (0 : ℤ) := by
          intro x j _ _ _ _ t _ ht_le
          have hcap_pos : 0 < capB := by decide
          have ht_lt : t * capB < nextThresh capB st0.rest := by
            have h1 : t * capB ≤ (uE / capB) * capB := Nat.mul_le_mul_right capB ht_le
            have h2 : (uE / capB) * capB ≤ uE := Nat.div_mul_le_self uE capB
            exact lt_of_le_of_lt (h1.trans h2) hnu_lt
          have hst_t : stepRegList t st0.reg st0.rest = (st0.reg, st0.rest) := by
            have h := stepReg_no_adv_eq (reg := st0.reg) ht_lt
            rwa [Nat.mul_div_cancel t hcap_pos] at h
          rw [hst_t]; exact ⟨le_rfl, by simp only [sub_zero, le_refl], by simp only [add_zero, le_refl]⟩
        have hrf_slack0 : rf0 =
            { valid := true, ilNn := rf0.ilNn, hIl := rf0.hIl, iuNn := rf0.iuNn, hIu := rf0.hIu
              hConstHi := rf0.hConstHi + kc.h840 * 0, hConstLo := rf0.hConstLo - kc.h840 * 0
              fNz := kc.f840d * st0.reg.nz, fNz11 := kc.f840d * st0.reg.nz + kc.f840_11 } := by
          have hv' : decide (0 ≤ (cConstBox st0.reg).lo + shift120 ∧ 0 ≤ (cConstBox st0.reg).hi + shift120) = true := by
            change (mkRegFast kc.h840 kc.f840d kc.f840_11 st0.reg).valid = true
            rw [← hrf0]; exact hval0
          rw [hrf0]
          simp only [mkRegFast, hv', nat_mul_eq, nat_add_eq, Nat.mul_zero, Nat.add_zero, Nat.sub_zero]
        refine ⟨hinv_end, hrf0, checkBlock_quad_core (b := b) hk i0 len jl0 juEnd l0 uE budPosSc budNegSc
          bPos bNeg 0 0 wm wsL st0 rf0 rf0 st0.reg hwm_L hwm_LS hwm_ones hwm_ramp hwm_quad
          hwm_bias hwm_gMask hwm_top hwm_mL hlen hlen_wm hjl0_eq hjuEnd_add hb0_le hbE_lt
          hl0_eq huE_eq hl0_bound huE_bound hdE_27200 hjl0_4194 hst0_inv hsd0 hrf0 hval0
          (Nat.zero_le _) hrf_slack0 hslack0 rfl rfl hbPos_eq hbNeg_le hwords hqw⟩
    | true =>
      rw [hnu] at htw; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htw
      set c0 := cConstBox st0.reg
      set a0 : ℤ := ((Nat.sub jl0 4194304 : ℕ) : ℤ)
      set aE : ℤ := ((Nat.sub juEnd 4194304 : ℕ) : ℤ)
      set tup := stepRegSlack dE st0.reg c0.lo c0.hi (l0 : ℤ) (uE : ℤ) ((l0 : ℤ) * a0) ((uE : ℤ) * aE) st0.reg st0.rest 0 0
      set rE := tup.1
      set restE := tup.2.1
      set sLo := tup.2.2.1
      set sHi := tup.2.2.2
      set hSLo := Nat.mul kc.h840 sLo
      set hSHi := Nat.mul kc.h840 sHi
      cases hsle : Nat.ble hSHi rf0.hConstLo with
      | false =>
        change (if Nat.ble hSHi rf0.hConstLo then _ else none) = some (stEnd, rfEnd) at htw
        rw [hsle] at htw; simp at htw
      | true =>
        have hSHi_le : kc.h840 * sHi ≤ rf0.hConstLo := Nat.ble_eq.mp hsle
        set fnzE := Nat.mul kc.f840d rE.nz
        set rfSlack : RegFast :=
          { valid := true, ilNn := rf0.ilNn, hIl := rf0.hIl, iuNn := rf0.iuNn, hIu := rf0.hIu
            hConstHi := Nat.add rf0.hConstHi hSLo, hConstLo := Nat.sub rf0.hConstLo hSHi
            fNz := fnzE, fNz11 := Nat.add fnzE kc.f840_11 }
        change (if Nat.ble hSHi rf0.hConstLo then
          if checkQuadWide kc wm jl0 l0 budPosSc budNegSc wsL rfSlack then
            some (({ dCur := dE, reg := rE, rest := restE } : WalkState), mkRegFast kc.h840 kc.f840d kc.f840_11 rE)
          else none else none) = some (stEnd, rfEnd) at htw
        rw [hsle] at htw; simp only [↓reduceIte] at htw
        cases hqw : checkQuadWide kc wm jl0 l0 budPosSc budNegSc wsL rfSlack with
        | false => rw [hqw] at htw; simp at htw
        | true =>
          rw [hqw] at htw; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at htw
          rcases htw with ⟨rfl, rfl⟩
          have hsp := stepRegSlack_spec dE st0.reg c0.lo c0.hi (l0 : ℤ) (uE : ℤ)
            ((l0 : ℤ) * a0) ((uE : ℤ) * aE) rfl rfl st0.rest st0.reg 0 0
          dsimp only at hsp
          rcases hsp with ⟨hrE_eq, hrestE_eq, _, _, hnz_spec, hbound_spec⟩
          have hinv_end : WalkInv ⟨dE, rE, restE⟩ := by
            have ha : WalkInv (advanceReg (uE / capB) st0) :=
              advanceReg_inv hst0_inv (by rw [hsd0]; exact hd0_dE) hdE_27200
            unfold advanceReg at ha
            dsimp only at ha
            rw [← hdE_eq] at ha
            rw [← hrE_eq, ← hrestE_eq] at ha
            exact ha
          have hslack : ∀ x j : ℕ, l0 ≤ x → x ≤ uE → jl0 ≤ j → j ≤ juEnd →
              ∀ t, st0.dCur ≤ t → t ≤ uE / capB →
                (stepRegList t st0.reg st0.rest).1.nz ≤ rE.nz ∧
                (centerUse capB x j jbCapB st0.reg).lo - (sLo : ℤ) ≤
                  (centerUse capB x j jbCapB (stepRegList t st0.reg st0.rest).1).lo ∧
                (centerUse capB x j jbCapB (stepRegList t st0.reg st0.rest).1).hi ≤
                  (centerUse capB x j jbCapB st0.reg).hi + (sHi : ℤ) := by
            intro x j hxl hxu hjl hju t _ ht_le
            have hj_4194 : 4194304 ≤ j := hjl0_4194.trans hjl
            have hx_nn : (0 : ℤ) ≤ (x : ℤ) := Int.natCast_nonneg x
            have ha0_nn : (0 : ℤ) ≤ a0 := Int.natCast_nonneg _
            have ha_le : a0 ≤ (j : ℤ) - 4194304 ∧ (j : ℤ) - 4194304 ≤ aE := by
              have h1 := Int.ofNat_sub hjl0_4194
              have h2 := Int.ofNat_sub (hjl0_4194.trans (hjl.trans hju))
              simp only [a0, aE, nat_sub_eq]; omega
            have hpLo : (l0 : ℤ) * a0 ≤ (x : ℤ) * ((j : ℤ) - 4194304) :=
              mul_le_mul (Int.ofNat_le.mpr hxl) ha_le.1 ha0_nn hx_nn
            have hpHi : (x : ℤ) * ((j : ℤ) - 4194304) ≤ (uE : ℤ) * aE :=
              mul_le_mul (Int.ofNat_le.mpr hxu) ha_le.2 (by linarith) (Int.natCast_nonneg uE)
            have ht_dE : t ≤ dE := hdE_eq ▸ ht_le
            have hnz := hnz_spec t ht_dE
            have hbnd := hbound_spec x j (Int.ofNat_le.mpr hxl) (Int.ofNat_le.mpr hxu) hj_4194
              hpLo hpHi (by omega) (by omega) t ht_dE
            exact ⟨hnz, hbnd.1, hbnd.2⟩
          refine ⟨hinv_end, rfl, checkBlock_quad_core (b := b) hk i0 len jl0 juEnd l0 uE budPosSc budNegSc
            bPos bNeg sLo sHi wm wsL st0 rf0 rfSlack rE hwm_L hwm_LS hwm_ones hwm_ramp hwm_quad
            hwm_bias hwm_gMask hwm_top hwm_mL hlen hlen_wm hjl0_eq hjuEnd_add hb0_le hbE_lt
            hl0_eq huE_eq hl0_bound huE_bound hdE_27200 hjl0_4194 hst0_inv hsd0 hrf0 hval0
            hSHi_le rfl hslack rfl rfl hbPos_eq hbNeg_le hwords hqw⟩

theorem checkBlock_sound {k b : ℕ} (hk : k ≤ 4) (wm : WideMasks) (i0 len : ℕ) (_hlen_pos : 0 < len)
    (hwm_L : 0 < wm.L)
    (hwm_ones : wm.ones = Ap2PowMomentLaw.packed 240 wm.L (fun _ => 1))
    (hwm_ramp : wm.ramp = Ap2PowMomentLaw.packed 240 wm.L (fun m => m))
    (hwm_quad : wm.quad = Ap2PowMomentLaw.packed 240 wm.L (fun m => m * m))
    (hwm_bias : wm.biasShift = Ap2PowMomentLaw.packed 240 wm.L (fun _ => 1) * (2 ^ 239 - 2 ^ 200))
    (hwm_gMask : wm.gMask = Nat.shiftLeft (Ap2PowMomentLaw.packed 240 wm.L (fun _ => 1)) 239)
    (hwm_top : wm.topMask = Ap2PowMomentLaw.packed 240 wm.L (fun _ => 1) * (((1 <<< 39) - 1) <<< 201))
    (hwm_mL : wm.mL = (1 <<< (240 * wm.L)) - 1)
    (wsL : List (ℕ × ℕ)) (st : WalkState) (rf : RegFast) (stEnd : WalkState) (rfEnd : RegFast)
    (hlen : wsL.length = 2 * 2 ^ k) (hinv : WalkInv st)
    (hrf : rf = mkRegFast (QuadAP.mkKConsts k b).h840 (QuadAP.mkKConsts k b).f840d (QuadAP.mkKConsts k b).f840_11 st.reg)
    (hwords : ∀ u < 2 * 2 ^ k, ∀ m ≤ len,
      ((lane 240 m (wsL.getD u (0, 0)).1 : ℤ) - 2 ^ 239 =
        (2 ^ k : ℤ) * (QuadAP.strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m))).lo) ∧
      ((lane 240 m (wsL.getD u (0, 0)).2 : ℤ) - 2 ^ 239 =
        (2 ^ k : ℤ) * (QuadAP.strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k b + QuadAP.ws k b * (i0 + m))).hi))
    (hchk : checkBlock lowerTree32.1 (QuadAP.mkKConsts k b) wm (2 ^ k * QuadAP.JStart k b) i0 len wsL st rf = some (stEnd, rfEnd)) :
    WalkInv stEnd ∧ rfEnd = mkRegFast (QuadAP.mkKConsts k b).h840 (QuadAP.mkKConsts k b).f840d (QuadAP.mkKConsts k b).f840_11 stEnd.reg ∧
    (∀ u < 2 * 2 ^ k, ∀ n : ℕ,
      max 90000000000 (edge (2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * i0))) ≤ n →
      n < edge (2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * (i0 + len))) →
      |psi (4 * 2 ^ k) ((oddResidues k).getD u 0) n - (n : ℝ) / ((4 * 2 ^ k).totient : ℝ)| ≤
        4 * Real.sqrt (n : ℝ)) := by
  unfold checkBlock at hchk
  dsimp only at hchk
  set kc := QuadAP.mkKConsts k b
  have hstepBin_eq : kc.stepBin = 2 ^ k * QuadAP.ws k b := by dsimp [kc, QuadAP.mkKConsts]; rw [Nat.one_shiftLeft]
  set jl0 := Nat.add (2 ^ k * QuadAP.JStart k b) (Nat.mul kc.stepBin i0)
  set juEnd := Nat.add jl0 (Nat.mul kc.stepBin len)
  have hjl0_eq : jl0 = 2 ^ k * (QuadAP.JStart k b + QuadAP.ws k b * (i0 + 0)) := by
    dsimp only [jl0]; rw [nat_add_eq, nat_mul_eq, hstepBin_eq]; ring
  have hjuEnd_add : juEnd = jl0 + kc.stepBin * len := by
    dsimp only [juEnd]; simp only [nat_add_eq, nat_mul_eq]
  set b0 := Nat.shiftRight jl0 9
  set bE := Nat.shiftRight juEnd 9
  have hb0_eq : b0 = jl0 / 512 := Nat.shiftRight_eq_div_pow jl0 9
  have hbE_eq : bE = juEnd / 512 := Nat.shiftRight_eq_div_pow juEnd 9
  generalize hl0_v : Nat.shiftRight (Nat.add (Nat.mul (seedAt b0).1 (QuadAP.lowerAt16 lowerTree32.1 jl0)) kc.c224m1v) 224 = l0 at hchk
  generalize huE_v : Nat.shiftRight (Nat.add (Nat.mul (seedAt bE).1 (QuadAP.lowerAt16 lowerTree32.1 juEnd)) kc.c224m1v) 224 = uE at hchk
  have hl0_eq : l0 = edge jl0 := by
    rw [← hl0_v]; dsimp only [b0, kc, QuadAP.mkKConsts]; exact QuadAP.fastEdge_eq
  have huE_eq : uE = edge juEnd := by
    rw [← huE_v]; dsimp only [bE, kc, QuadAP.mkKConsts]; exact QuadAP.fastEdge_eq
  clear hl0_v huE_v
  cases hcond : (Nat.ble 207488 b0 && Nat.ble bE 247754 && Nat.ble 90000000000 l0 && Nat.ble uE 1100000000000 &&
      Nat.ble (Nat.div uE kc.capBv) 27200 && Nat.ble st.dCur (Nat.div l0 kc.capBv)) with
  | false => rw [hcond] at hchk; simp at hchk
  | true =>
  rw [hcond] at hchk; simp only [↓reduceIte] at hchk
  simp only [Bool.and_eq_true] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨hb0, hbE⟩, hl0_big⟩, huE_cap⟩, hdE⟩, hst_d⟩
  have hb0_le : 207488 ≤ jl0 / 512 := hb0_eq ▸ Nat.ble_eq.mp hb0
  have hbE_lt : juEnd / 512 < 247755 := by have := Nat.ble_eq.mp hbE; rw [hbE_eq] at this; omega
  have hl0_bound : 90000000000 ≤ l0 := Nat.ble_eq.mp hl0_big
  have huE_bound : uE ≤ 1100000000000 := Nat.ble_eq.mp huE_cap
  have hdE_27200 : uE / capB ≤ 27200 := Nat.ble_eq.mp hdE
  have hst_d0 : st.dCur ≤ l0 / capB := Nat.ble_eq.mp hst_d
  have hlu_0E : l0 ≤ uE := by
    rw [hl0_eq, huE_eq]
    exact QuadAP.edge_le_of_le_walk hb0_le hbE_lt (by dsimp only [juEnd]; rw [nat_add_eq]; exact Nat.le_add_right jl0 _)
  have hd0_dE : l0 / capB ≤ uE / capB := Nat.div_le_div_right hlu_0E
  have hd0_27200 : l0 / capB ≤ 27200 := hd0_dE.trans hdE_27200
  set d0 := Nat.div l0 kc.capBv
  set dE := Nat.div uE kc.capBv
  have hd0_eq : d0 = l0 / capB := rfl
  have hdE_eq : dE = uE / capB := rfl
  set needAdv0 := match st.rest with | [] => false | (d', _, _) :: _ => Nat.ble d' d0
  set st0 : WalkState := if needAdv0 then advanceReg d0 st else ⟨d0, st.reg, st.rest⟩
  set rf0 : RegFast := if needAdv0 then mkRegFast kc.h840 kc.f840d kc.f840_11 st0.reg else rf
  have hst0_inv : WalkInv st0 := by
    cases hna : needAdv0 with
    | false =>
      dsimp only [st0]; simp only [hna, Bool.false_eq_true, ↓reduceIte]
      have hlt : l0 < nextThresh capB st.rest := by
        cases hrest : st.rest with
        | nil => dsimp [nextThresh]; omega
        | cons hd tl =>
          rcases hd with ⟨d', m', j'⟩
          dsimp only [needAdv0] at hna; rw [hrest] at hna
          have hlt' : l0 / capB < d' := ble_eq_false_lt hna
          dsimp [nextThresh]
          calc l0 < (l0 / capB + 1) * capB := by
                rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ l0 (by decide : 0 < capB)
            _ ≤ d' * capB := Nat.mul_le_mul_right capB hlt'
      have hno := stepReg_no_adv_eq (reg := st.reg) hlt
      have ha := advanceReg_inv hinv hst_d0 hd0_27200
      have hst_eq : advanceReg (l0 / capB) st = ⟨l0 / capB, st.reg, st.rest⟩ := by
        unfold advanceReg; rw [hno]
      exact hst_eq ▸ ha
    | true =>
      dsimp only [st0]; simp only [hna, ↓reduceIte]
      exact advanceReg_inv hinv hst_d0 hd0_27200
  have hsd0 : st0.dCur = l0 / capB := by
    cases hna : needAdv0 <;> simp only [st0, hna, Bool.false_eq_true, ite_true, ite_false, advanceReg, hd0_eq]
  have hrf0 : rf0 = mkRegFast kc.h840 kc.f840d kc.f840_11 st0.reg := by
    cases hna : needAdv0 with
    | false => simp only [rf0, st0, hna, Bool.false_eq_true, ite_false, hrf]
    | true => simp only [rf0, hna, ↓reduceIte]
  exact tryBlock_sound (b := b) hk wm i0 len jl0 juEnd l0 uE dE
    hwm_L hwm_ones hwm_ramp hwm_quad hwm_bias hwm_gMask hwm_top hwm_mL
    wsL st0 rf0 stEnd rfEnd hlen hjl0_eq hjuEnd_add hb0_le hbE_lt hl0_eq huE_eq
    hl0_bound huE_bound hd0_dE hdE_27200 hdE_eq hst0_inv hsd0 hrf0 hwords hchk

end QuadAP.Power
end

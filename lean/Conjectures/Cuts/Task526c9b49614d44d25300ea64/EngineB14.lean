import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB13

noncomputable section
namespace Ap2PowWalk
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowLogShort Ap2PowBoxes Ap2PowEdges Ap2PowNode
open Ap2PowDensity Ap2PowLong Ap2PowSharpLong Ap2PowEndpointRank Ap2PowShortInt
open Ap2PowCenter Ap2PowRegisters Ap2PowResolvedCoarse Ap2PowGrid Ap2PowWheelData
open Ap2PowTiles Ap2PowTilesChecked Ap2PowHistBank Ap2PowHistTile Ap2PowHistLanes
open Ap2PowGroupFFT Ap2PowScalarChain Ap2PowCoordEngine Ap2PowMomentEngine Ap2PowAtomTuples
open scoped ArithmeticFunction.Moebius

theorem cHi_nat_free {k x j : ℕ} {r : Reg} (hj : 4194304 ≤ j)
    {h840 f840d f840_11 shift120H : ℕ}
    (hh840 : h840 = 840 * phiWheel) (hf840d : f840d = 840 * fac (4 * 2 ^ k) * dValK k)
    (hf840_11 : f840_11 = 840 * fac (4 * 2 ^ k) * 11) (hsh120H : shift120H = (840 * phiWheel) <<< 120) :
    let rf := mkRegFast h840 f840d f840_11 r
    rf.valid = true →
    let a := j - 4194304
    let cHiP : ℕ := shift120H + rf.fNz11 * (j + 1) +
      (match rf.iuNn with | true => rf.hIu * (x * (a + 1)) | false => 0)
    let cHiN : ℕ := match rf.iuNn with | true => rf.hConstLo | false => rf.hConstLo + rf.hIu * (x * a)
    (cHiP : ℤ) - (cHiN : ℤ) =
      840 * (phiWheel : ℤ) * (centerUse capB x j jbCapB r).hi +
        840 * (fac (4 * 2 ^ k) : ℤ) * ((r.nz : ℤ) * (dValK k : ℤ) + 11) * ((j : ℤ) + 1) := by
  intro rf hval a cHiP cHiN
  have hval' : 0 ≤ (cConstBox r).lo + shift120 ∧ 0 ≤ (cConstBox r).hi + shift120 := of_decide_eq_true hval
  have hlo_to : (((cConstBox r).lo + shift120).toNat : ℤ) = (cConstBox r).lo + shift120 := Int.toNat_of_nonneg hval'.1
  have hj_cast : ((a : ℕ) : ℤ) = (j : ℤ) - 4194304 := by
    dsimp only [a]; rw [Int.ofNat_sub hj]; simp only [Nat.cast_ofNat]
  have hsh120 : (shift120 : ℤ) = 2 ^ 120 := rfl
  have hk_shH : shift120H = (840 * phiWheel) * 2 ^ 120 := by rw [hsh120H, Nat.shiftLeft_eq]
  have hcenter_hi : (centerUse capB x j jbCapB r).hi =
      (x : ℤ) * (if 0 ≤ r.iu then r.iu * ((j : ℤ) - 4194304 + 1) else r.iu * ((j : ℤ) - 4194304)) - (cConstBox r).lo := by
    dsimp only [centerUse, cConstBox, lbConst, Ap2PowBoxes.sub, Ap2PowBoxes.add, Ap2PowBoxes.neg,
      Ap2PowBoxes.point, Ap2PowBoxes.posProd]
    have hxnn : (0 : ℤ) ≤ (x : ℤ) := Int.natCast_nonneg x
    simp only [Ap2PowBoxes.times, if_pos hxnn]
    split_ifs with hriu <;> simp <;> ring
  rw [hcenter_hi]
  dsimp only [cHiP, cHiN]
  by_cases hriu : 0 ≤ r.iu
  · have hnn : rf.iuNn = true := decide_eq_true hriu
    have hriu_eq : (r.iu.natAbs : ℤ) = r.iu := Int.natAbs_of_nonneg hriu
    rw [hnn]; dsimp only
    simp only [rf, mkRegFast, nat_add_eq, nat_mul_eq, Nat.add_zero, hnn, if_pos hriu]
    rw [hk_shH, hh840, hf840d, hf840_11]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hlo_to, hsh120, hriu_eq, hj_cast]; ring
  · have hnn : rf.iuNn = false := decide_eq_false hriu
    have hriu_lt : r.iu < 0 := Int.lt_of_not_ge hriu
    have hriu_pos : (r.iu.natAbs : ℤ) = -r.iu := by omega
    rw [hnn]; dsimp only
    simp only [rf, mkRegFast, nat_add_eq, nat_mul_eq, hnn, if_neg hriu]
    rw [hk_shH, hh840, hf840d, hf840_11]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hlo_to, hsh120, hriu_pos, hj_cast]; ring

theorem sub_add_mul_succ (jl S m : ℕ) (h : 4194304 ≤ jl) :
    jl + (m + 1) * S - 4194304 = (jl - 4194304 + S) + m * S := by
  have h1 : 4194304 ≤ jl + (m + 1) * S := h.trans (Nat.le_add_right _ _)
  zify [h, h1]
  ring

theorem loN_sound {q u cLoP cLoN budPosSc budNegSc loN : ℕ} {cLo bPos bNeg budReal : ℤ}
    (hq_pos : 0 < q)
    (hcLo : cLo = (cLoP : ℤ) - (cLoN : ℤ))
    (hshPos : budPosSc = bPos.toNat * boxScale q)
    (hshNeg : budNegSc = bNeg.toNat * boxScale q)
    (hbPos0 : 0 ≤ bPos) (hbNeg0 : 0 ≤ bNeg)
    (hbud : bPos - bNeg ≤ budReal)
    (hloN : loN = Nat.div (Nat.add (Nat.sub (Nat.add (Nat.add (Nat.add (fac q <<< 200) (Nat.mul u uScale)) cLoN) budNegSc)
      (Nat.add cLoP budPosSc)) (fac q - 1)) (fac q)) :
    loLimit q u cLo budReal ≤ (loN : ℤ) - 2 ^ 200 := by
  simp only [nat_div_eq, nat_add_eq, nat_sub_eq, nat_mul_eq] at hloN
  have hfac_pos : 0 < fac q := by
    unfold fac Ap2PowCenter.F Ap2PowLogShort.wheel
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by decide)) (Nat.totient_pos.mpr hq_pos)
  have hfac_posZ : (0 : ℤ) < (fac q : ℤ) := by exact_mod_cast hfac_pos
  have hbox_nn : (0 : ℤ) ≤ (boxScale q : ℤ) := Int.natCast_nonneg _
  set A := fac q <<< 200 + u * uScale + cLoN + budNegSc
  set B := cLoP + budPosSc
  have hsub_le : (A : ℤ) - (B : ℤ) ≤ ((A - B : ℕ) : ℤ) := by omega
  have hbPos_to : (bPos.toNat : ℤ) = bPos := Int.toNat_of_nonneg hbPos0
  have hbNeg_to : (bNeg.toNat : ℤ) = bNeg := Int.toNat_of_nonneg hbNeg0
  have hbud_eq : (budPosSc : ℤ) - (budNegSc : ℤ) = (bPos - bNeg) * (boxScale q : ℤ) := by
    rw [hshPos, hshNeg]; push_cast; rw [hbPos_to, hbNeg_to]; ring
  have hnum_le : (u : ℤ) * (uScale : ℤ) - cLo - budReal * (boxScale q : ℤ) + 2 ^ 200 * (fac q : ℤ) ≤
      (A : ℤ) - (B : ℤ) := by
    have h1 : (bPos - bNeg) * (boxScale q : ℤ) ≤ budReal * (boxScale q : ℤ) :=
      mul_le_mul_of_nonneg_right hbud hbox_nn
    dsimp only [A, B]
    rw [Nat.shiftLeft_eq]
    push_cast
    linarith [hcLo, hbud_eq, h1]
  have hZ : (u : ℤ) * (uScale : ℤ) - cLo - budReal * (boxScale q : ℤ) + 2 ^ 200 * (fac q : ℤ) ≤
      ((A - B : ℕ) : ℤ) := hnum_le.trans hsub_le
  have hloN_eq : loN = (A - B + (fac q - 1)) / fac q := hloN
  have hdiv : ((A - B : ℕ) : ℤ) ≤ (loN : ℤ) * (fac q : ℤ) := by
    rw [hloN_eq]
    have hd : A - B ≤ (A - B + (fac q - 1)) / fac q * fac q := by
      have hdm := Nat.div_add_mod (A - B + (fac q - 1)) (fac q)
      have hmod : (A - B + (fac q - 1)) % fac q ≤ fac q - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ hfac_pos)
      rw [Nat.mul_comm] at hdm
      omega
    exact_mod_cast hd
  have hloZ : -((loN : ℤ) - 2 ^ 200) * (fac q : ℤ) ≤ -((u : ℤ) * (uScale : ℤ) - cLo - budReal * (boxScale q : ℤ)) := by
    linarith [hZ, hdiv]
  have hle_div : -((loN : ℤ) - 2 ^ 200) ≤ (-((u : ℤ) * (uScale : ℤ) - cLo - budReal * (boxScale q : ℤ))) / (fac q : ℤ) :=
    (Int.le_ediv_iff_mul_le hfac_posZ).mpr hloZ
  unfold loLimit
  omega

theorem loN_sound_of_le {q u cLoP cLoN budPosSc budNegSc loN : ℕ} {cLo bPos bNeg budReal : ℤ}
    (hq_pos : 0 < q)
    (hcLo : cLo = (cLoP : ℤ) - (cLoN : ℤ))
    (hshPos : budPosSc = bPos.toNat * boxScale q)
    (hshNeg : budNegSc = bNeg.toNat * boxScale q)
    (hbPos0 : 0 ≤ bPos) (hbNeg0 : 0 ≤ bNeg)
    (hbud : bPos - bNeg ≤ budReal)
    (hle : ((fac q <<< 200) + u * uScale + cLoN + budNegSc : ℤ) - (cLoP + budPosSc : ℤ) ≤ (loN : ℤ) * (fac q : ℤ)) :
    loLimit q u cLo budReal ≤ (loN : ℤ) - 2 ^ 200 := by
  have hfac_pos : 0 < fac q := by
    unfold fac Ap2PowCenter.F Ap2PowLogShort.wheel
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by decide)) (Nat.totient_pos.mpr hq_pos)
  have hfac_posZ : (0 : ℤ) < (fac q : ℤ) := by exact_mod_cast hfac_pos
  have hbox_nn : (0 : ℤ) ≤ (boxScale q : ℤ) := Int.natCast_nonneg _
  have hbPos_to : (bPos.toNat : ℤ) = bPos := Int.toNat_of_nonneg hbPos0
  have hbNeg_to : (bNeg.toNat : ℤ) = bNeg := Int.toNat_of_nonneg hbNeg0
  have hbud_eq : (budPosSc : ℤ) - (budNegSc : ℤ) = (bPos - bNeg) * (boxScale q : ℤ) := by
    rw [hshPos, hshNeg]; push_cast; rw [hbPos_to, hbNeg_to]; ring
  have hnum_le : (u : ℤ) * (uScale : ℤ) - cLo - budReal * (boxScale q : ℤ) + 2 ^ 200 * (fac q : ℤ) ≤
      (loN : ℤ) * (fac q : ℤ) := by
    have h1 : (bPos - bNeg) * (boxScale q : ℤ) ≤ budReal * (boxScale q : ℤ) :=
      mul_le_mul_of_nonneg_right hbud hbox_nn
    have hsh : ((fac q <<< 200 : ℕ) : ℤ) = (fac q : ℤ) * 2 ^ 200 := by
      rw [Nat.shiftLeft_eq]; simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hle' : ((fac q <<< 200 : ℕ) : ℤ) + (u : ℤ) * (uScale : ℤ) + (cLoN : ℤ) + (budNegSc : ℤ) -
        ((cLoP : ℤ) + (budPosSc : ℤ)) ≤ (loN : ℤ) * (fac q : ℤ) := by
      simpa only [Nat.cast_add, Nat.cast_mul] using hle
    rw [hsh] at hle'
    linarith [hcLo, hbud_eq, h1, hle']
  have hloZ : -((loN : ℤ) - 2 ^ 200) * (fac q : ℤ) ≤ -((u : ℤ) * (uScale : ℤ) - cLo - budReal * (boxScale q : ℤ)) := by
    linarith [hnum_le]
  have hle_div : -((loN : ℤ) - 2 ^ 200) ≤ (-((u : ℤ) * (uScale : ℤ) - cLo - budReal * (boxScale q : ℤ))) / (fac q : ℤ) :=
    (Int.le_ediv_iff_mul_le hfac_posZ).mpr hloZ
  unfold loLimit
  omega

theorem hiN_sound {q lEff cHiP cHiN budPosSc budNegSc hiN : ℕ} {cHi bPos bNeg budReal : ℤ}
    (hq_pos : 0 < q)
    (hcHi : cHi = (cHiP : ℤ) - (cHiN : ℤ))
    (hshPos : budPosSc = bPos.toNat * boxScale q)
    (hshNeg : budNegSc = bNeg.toNat * boxScale q)
    (hbPos0 : 0 ≤ bPos) (hbNeg0 : 0 ≤ bNeg)
    (hbud : bPos - bNeg ≤ budReal)
    (hno_under : cHiP + budNegSc ≤ (fac q <<< 200) + lEff * uScale + budPosSc + cHiN)
    (hhiN : hiN = Nat.div (Nat.sub (Nat.add (Nat.add (Nat.add (fac q <<< 200) (Nat.mul lEff uScale)) budPosSc) cHiN)
      (Nat.add cHiP budNegSc)) (fac q)) :
    (hiN : ℤ) - 2 ^ 200 ≤ hiLimit q lEff cHi budReal := by
  simp only [nat_div_eq, nat_add_eq, nat_sub_eq, nat_mul_eq] at hhiN
  have hfac_pos : 0 < fac q := by
    unfold fac Ap2PowCenter.F Ap2PowLogShort.wheel
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by decide)) (Nat.totient_pos.mpr hq_pos)
  have hfac_posZ : (0 : ℤ) < (fac q : ℤ) := by exact_mod_cast hfac_pos
  have hbox_nn : (0 : ℤ) ≤ (boxScale q : ℤ) := Int.natCast_nonneg _
  have hbPos_to : (bPos.toNat : ℤ) = bPos := Int.toNat_of_nonneg hbPos0
  have hbNeg_to : (bNeg.toNat : ℤ) = bNeg := Int.toNat_of_nonneg hbNeg0
  have hbud_eq : (budPosSc : ℤ) - (budNegSc : ℤ) = (bPos - bNeg) * (boxScale q : ℤ) := by
    rw [hshPos, hshNeg]; push_cast; rw [hbPos_to, hbNeg_to]; ring
  have h1 : (bPos - bNeg) * (boxScale q : ℤ) ≤ budReal * (boxScale q : ℤ) :=
    mul_le_mul_of_nonneg_right hbud hbox_nn
  set P := fac q <<< 200 + lEff * uScale + budPosSc + cHiN
  set Q := cHiP + budNegSc
  have hhiN_mul : (hiN : ℤ) * (fac q : ℤ) ≤ (P : ℤ) - (Q : ℤ) := by
    have hm := Nat.div_mul_le_self (P - Q) (fac q)
    have hhiN' : hiN = (P - Q) / fac q := hhiN
    rw [← hhiN'] at hm
    have hz : ((hiN * fac q : ℕ) : ℤ) ≤ ((P - Q : ℕ) : ℤ) := by exact_mod_cast hm
    push_cast at hz
    have hqp : (Q : ℤ) ≤ (P : ℤ) := by exact_mod_cast hno_under
    omega
  have hhiZ : ((hiN : ℤ) - 2 ^ 200) * (fac q : ℤ) ≤ (lEff : ℤ) * (uScale : ℤ) + budReal * (boxScale q : ℤ) - cHi := by
    have hP : (P : ℤ) = (fac q : ℤ) * 2 ^ 200 + (lEff : ℤ) * (uScale : ℤ) + (budPosSc : ℤ) + (cHiN : ℤ) := by
      dsimp only [P]; rw [Nat.shiftLeft_eq]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hQ : (Q : ℤ) = (cHiP : ℤ) + (budNegSc : ℤ) := by
      dsimp only [Q]; simp only [Nat.cast_add]
    rw [hP, hQ] at hhiN_mul
    linarith [hcHi, hbud_eq, h1, hhiN_mul]
  unfold hiLimit
  exact (Int.le_ediv_iff_mul_le hfac_posZ).mpr hhiZ

theorem hiN_sound_of_le {q lEff cHiP cHiN budPosSc budNegSc hiN : ℕ} {cHi bPos bNeg budReal : ℤ}
    (hq_pos : 0 < q)
    (hcHi : cHi = (cHiP : ℤ) - (cHiN : ℤ))
    (hshPos : budPosSc = bPos.toNat * boxScale q)
    (hshNeg : budNegSc = bNeg.toNat * boxScale q)
    (hbPos0 : 0 ≤ bPos) (hbNeg0 : 0 ≤ bNeg)
    (hbud : bPos - bNeg ≤ budReal)
    (hle : (hiN : ℤ) * (fac q : ℤ) ≤ ((fac q <<< 200) + lEff * uScale + budPosSc + cHiN : ℤ) - (cHiP + budNegSc : ℤ)) :
    (hiN : ℤ) - 2 ^ 200 ≤ hiLimit q lEff cHi budReal := by
  have hfac_pos : 0 < fac q := by
    unfold fac Ap2PowCenter.F Ap2PowLogShort.wheel
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by decide)) (Nat.totient_pos.mpr hq_pos)
  have hfac_posZ : (0 : ℤ) < (fac q : ℤ) := by exact_mod_cast hfac_pos
  have hbox_nn : (0 : ℤ) ≤ (boxScale q : ℤ) := Int.natCast_nonneg _
  have hbPos_to : (bPos.toNat : ℤ) = bPos := Int.toNat_of_nonneg hbPos0
  have hbNeg_to : (bNeg.toNat : ℤ) = bNeg := Int.toNat_of_nonneg hbNeg0
  have hbud_eq : (budPosSc : ℤ) - (budNegSc : ℤ) = (bPos - bNeg) * (boxScale q : ℤ) := by
    rw [hshPos, hshNeg]; push_cast; rw [hbPos_to, hbNeg_to]; ring
  have h1 : (bPos - bNeg) * (boxScale q : ℤ) ≤ budReal * (boxScale q : ℤ) :=
    mul_le_mul_of_nonneg_right hbud hbox_nn
  have hhiZ : ((hiN : ℤ) - 2 ^ 200) * (fac q : ℤ) ≤ (lEff : ℤ) * (uScale : ℤ) + budReal * (boxScale q : ℤ) - cHi := by
    have hsh : ((fac q <<< 200 : ℕ) : ℤ) = (fac q : ℤ) * 2 ^ 200 := by
      rw [Nat.shiftLeft_eq]; simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hle' : (hiN : ℤ) * (fac q : ℤ) ≤
        ((fac q <<< 200 : ℕ) : ℤ) + (lEff : ℤ) * (uScale : ℤ) + (budPosSc : ℤ) + (cHiN : ℤ) -
        ((cHiP : ℤ) + (budNegSc : ℤ)) := by
      simpa only [Nat.cast_add, Nat.cast_mul] using hle
    rw [hsh] at hle'
    linarith [hcHi, hbud_eq, h1, hle']
  unfold hiLimit
  exact (Int.le_ediv_iff_mul_le hfac_posZ).mpr hhiZ

theorem packed_quad_sub_sound {P0 P1 P2 N0 N1 N2 : ℕ}
    (hP : P0 + 63 * P1 + 3969 * P2 < 2 ^ 201)
    (hN : N0 + 63 * N1 + 3969 * N2 < 2 ^ 201)
    (hmask : Nat.land
      ((P0 * Ap2PowMomentLaw.packed 240 64 (fun _ => 1) +
        P1 * Ap2PowMomentLaw.packed 240 64 (fun m => m) +
        P2 * Ap2PowMomentLaw.packed 240 64 (fun m => m * m)) +
       Nat.shiftLeft (Ap2PowMomentLaw.packed 240 64 (fun _ => 1)) 239 -
       (N0 * Ap2PowMomentLaw.packed 240 64 (fun _ => 1) +
        N1 * Ap2PowMomentLaw.packed 240 64 (fun m => m) +
        N2 * Ap2PowMomentLaw.packed 240 64 (fun m => m * m)))
      (Nat.shiftLeft (Ap2PowMomentLaw.packed 240 64 (fun _ => 1)) 239) =
      Nat.shiftLeft (Ap2PowMomentLaw.packed 240 64 (fun _ => 1)) 239) :
    let posW := P0 * Ap2PowMomentLaw.packed 240 64 (fun _ => 1) +
      P1 * Ap2PowMomentLaw.packed 240 64 (fun m => m) +
      P2 * Ap2PowMomentLaw.packed 240 64 (fun m => m * m)
    let negW := N0 * Ap2PowMomentLaw.packed 240 64 (fun _ => 1) +
      N1 * Ap2PowMomentLaw.packed 240 64 (fun m => m) +
      N2 * Ap2PowMomentLaw.packed 240 64 (fun m => m * m)
    posW - negW < (2 ^ 240) ^ 64 ∧
    ∀ m < 64, N0 + m * N1 + m * m * N2 ≤ P0 + m * P1 + m * m * P2 ∧
      lane 240 m (posW - negW) = (P0 + m * P1 + m * m * P2) - (N0 + m * N1 + m * m * N2) ∧
      lane 240 m (posW - negW) < 2 ^ 201 := by
  intro posW negW
  set fP := fun m => P0 + m * P1 + m * m * P2
  set fN := fun m => N0 + m * N1 + m * m * N2
  have hfP_lt : ∀ m < 64, fP m < 2 ^ 201 := fun m hm => by
    have hm1 : m ≤ 63 := by omega
    have hm2 : m * m ≤ 3969 := by nlinarith
    have h1 : m * P1 ≤ 63 * P1 := Nat.mul_le_mul_right P1 hm1
    have h2 : m * m * P2 ≤ 3969 * P2 := Nat.mul_le_mul_right P2 hm2
    dsimp only [fP]; omega
  have hfN_lt : ∀ m < 64, fN m < 2 ^ 201 := fun m hm => by
    have hm1 : m ≤ 63 := by omega
    have hm2 : m * m ≤ 3969 := by nlinarith
    have h1 : m * N1 ≤ 63 * N1 := Nat.mul_le_mul_right N1 hm1
    have h2 : m * m * N2 ≤ 3969 * N2 := Nat.mul_le_mul_right N2 hm2
    dsimp only [fN]; omega
  have hpos_eq : posW = Ap2PowMomentLaw.packed 240 64 fP := by
    dsimp only [posW]
    rw [scale_pack, scale_pack, scale_pack, pack_add, pack_add]
    exact pack_congr 240 64 fun m _ => by dsimp only [fP]; ring
  have hneg_eq : negW = Ap2PowMomentLaw.packed 240 64 fN := by
    dsimp only [negW]
    rw [scale_pack, scale_pack, scale_pack, pack_add, pack_add]
    exact pack_congr 240 64 fun m _ => by dsimp only [fN]; ring
  have h201_239 : (2 ^ 201 : ℕ) < 2 ^ 239 := Nat.pow_lt_pow_right (by omega : 1 < 2) (by decide : 201 < 239)
  have h201_240 : (2 ^ 201 : ℕ) < 2 ^ 240 := Nat.pow_lt_pow_right (by omega : 1 < 2) (by decide : 201 < 240)
  have hfitP : Fits 240 64 fP := fun m hm => (hfP_lt m hm).trans h201_240
  have hfitN : Fits 240 64 fN := fun m hm => (hfN_lt m hm).trans h201_240
  have hpos_lt : posW < (2 ^ 240) ^ 64 := by
    rw [← pow_mul, hpos_eq]; exact packed_lt 240 64 fP hfitP
  have hneg_lt : negW < (2 ^ 240) ^ 64 := by
    rw [← pow_mul, hneg_eq]; exact packed_lt 240 64 fN hfitN
  have hpos_b : ∀ m < 64, lane 240 m posW < 2 ^ 239 := fun m hm => by
    rw [hpos_eq, lane_packed 240 64 fP hfitP m, if_pos hm]
    exact (hfP_lt m hm).trans h201_239
  have hneg_b : ∀ m < 64, lane 240 m negW < 2 ^ 239 := fun m hm => by
    rw [hneg_eq, lane_packed 240 64 fN hfitN m, if_pos hm]
    exact (hfN_lt m hm).trans h201_239
  have hle_lane := swar_le_of_mask 64 posW negW hpos_lt hneg_lt hpos_b hneg_b hmask
  have hle_fn : ∀ m < 64, fN m ≤ fP m := fun m hm => by
    have h := hle_lane m hm
    rw [hpos_eq, hneg_eq, lane_packed 240 64 fP hfitP m, lane_packed 240 64 fN hfitN m, if_pos hm, if_pos hm] at h
    exact h
  have hsub_eq : posW - negW = Ap2PowMomentLaw.packed 240 64 (fun m => fP m - fN m) := by
    rw [hpos_eq, hneg_eq, pack_sub 240 64 fP fN hle_fn]
  have hfitS : Fits 240 64 (fun m => fP m - fN m) := fun m hm =>
    lt_of_le_of_lt (Nat.sub_le _ _) (hfitP m hm)
  refine ⟨lt_of_le_of_lt (Nat.sub_le _ _) hpos_lt, fun m hm => ⟨hle_fn m hm, ?_, ?_⟩⟩
  · rw [hsub_eq, lane_packed 240 64 _ hfitS m, if_pos hm]
  · rw [hsub_eq, lane_packed 240 64 _ hfitS m, if_pos hm]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (hfP_lt m hm)


theorem packed_quad_sub_sound_wide {len P0 P1 P2 N0 N1 N2 : ℕ} (hlen : 0 < len)
    (hP : P0 + (len - 1) * P1 + ((len - 1) * (len - 1)) * P2 < 2 ^ 201)
    (hN : N0 + (len - 1) * N1 + ((len - 1) * (len - 1)) * N2 < 2 ^ 201)
    (hmask : Nat.land
      ((P0 * Ap2PowMomentLaw.packed 240 len (fun _ => 1) +
        P1 * Ap2PowMomentLaw.packed 240 len (fun m => m) +
        P2 * Ap2PowMomentLaw.packed 240 len (fun m => m * m)) +
       Nat.shiftLeft (Ap2PowMomentLaw.packed 240 len (fun _ => 1)) 239 -
       (N0 * Ap2PowMomentLaw.packed 240 len (fun _ => 1) +
        N1 * Ap2PowMomentLaw.packed 240 len (fun m => m) +
        N2 * Ap2PowMomentLaw.packed 240 len (fun m => m * m)))
      (Nat.shiftLeft (Ap2PowMomentLaw.packed 240 len (fun _ => 1)) 239) =
      Nat.shiftLeft (Ap2PowMomentLaw.packed 240 len (fun _ => 1)) 239) :
    let posW := P0 * Ap2PowMomentLaw.packed 240 len (fun _ => 1) +
      P1 * Ap2PowMomentLaw.packed 240 len (fun m => m) +
      P2 * Ap2PowMomentLaw.packed 240 len (fun m => m * m)
    let negW := N0 * Ap2PowMomentLaw.packed 240 len (fun _ => 1) +
      N1 * Ap2PowMomentLaw.packed 240 len (fun m => m) +
      N2 * Ap2PowMomentLaw.packed 240 len (fun m => m * m)
    posW - negW < (2 ^ 240) ^ len ∧
    ∀ m < len, N0 + m * N1 + m * m * N2 ≤ P0 + m * P1 + m * m * P2 ∧
      lane 240 m (posW - negW) = (P0 + m * P1 + m * m * P2) - (N0 + m * N1 + m * m * N2) ∧
      lane 240 m (posW - negW) < 2 ^ 201 := by
  intro posW negW
  set fP := fun m => P0 + m * P1 + m * m * P2
  set fN := fun m => N0 + m * N1 + m * m * N2
  have hfP_lt : ∀ m < len, fP m < 2 ^ 201 := fun m hm => by
    have hm1 : m ≤ len - 1 := by omega
    have hm2 : m * m ≤ (len - 1) * (len - 1) := Nat.mul_le_mul hm1 hm1
    have h1 : m * P1 ≤ (len - 1) * P1 := Nat.mul_le_mul_right P1 hm1
    have h2 : m * m * P2 ≤ ((len - 1) * (len - 1)) * P2 := Nat.mul_le_mul_right P2 hm2
    dsimp only [fP]; omega
  have hfN_lt : ∀ m < len, fN m < 2 ^ 201 := fun m hm => by
    have hm1 : m ≤ len - 1 := by omega
    have hm2 : m * m ≤ (len - 1) * (len - 1) := Nat.mul_le_mul hm1 hm1
    have h1 : m * N1 ≤ (len - 1) * N1 := Nat.mul_le_mul_right N1 hm1
    have h2 : m * m * N2 ≤ ((len - 1) * (len - 1)) * N2 := Nat.mul_le_mul_right N2 hm2
    dsimp only [fN]; omega
  have hpos_eq : posW = Ap2PowMomentLaw.packed 240 len fP := by
    dsimp only [posW]
    rw [scale_pack, scale_pack, scale_pack, pack_add, pack_add]
    exact pack_congr 240 len fun m _ => by dsimp only [fP]; ring
  have hneg_eq : negW = Ap2PowMomentLaw.packed 240 len fN := by
    dsimp only [negW]
    rw [scale_pack, scale_pack, scale_pack, pack_add, pack_add]
    exact pack_congr 240 len fun m _ => by dsimp only [fN]; ring
  have h201_239 : (2 ^ 201 : ℕ) < 2 ^ 239 := Nat.pow_lt_pow_right (by omega : 1 < 2) (by decide : 201 < 239)
  have h201_240 : (2 ^ 201 : ℕ) < 2 ^ 240 := Nat.pow_lt_pow_right (by omega : 1 < 2) (by decide : 201 < 240)
  have hfitP : Fits 240 len fP := fun m hm => (hfP_lt m hm).trans h201_240
  have hfitN : Fits 240 len fN := fun m hm => (hfN_lt m hm).trans h201_240
  have hpos_lt : posW < (2 ^ 240) ^ len := by
    rw [← pow_mul, hpos_eq]; exact packed_lt 240 len fP hfitP
  have hneg_lt : negW < (2 ^ 240) ^ len := by
    rw [← pow_mul, hneg_eq]; exact packed_lt 240 len fN hfitN
  have hpos_b : ∀ m < len, lane 240 m posW < 2 ^ 239 := fun m hm => by
    rw [hpos_eq, lane_packed 240 len fP hfitP m, if_pos hm]
    exact (hfP_lt m hm).trans h201_239
  have hneg_b : ∀ m < len, lane 240 m negW < 2 ^ 239 := fun m hm => by
    rw [hneg_eq, lane_packed 240 len fN hfitN m, if_pos hm]
    exact (hfN_lt m hm).trans h201_239
  have hle_lane := swar_le_of_mask len posW negW hpos_lt hneg_lt hpos_b hneg_b hmask
  have hle_fn : ∀ m < len, fN m ≤ fP m := fun m hm => by
    have h := hle_lane m hm
    rw [hpos_eq, hneg_eq, lane_packed 240 len fP hfitP m, lane_packed 240 len fN hfitN m, if_pos hm, if_pos hm] at h
    exact h
  have hsub_eq : posW - negW = Ap2PowMomentLaw.packed 240 len (fun m => fP m - fN m) := by
    rw [hpos_eq, hneg_eq, pack_sub 240 len fP fN hle_fn]
  have hfitS : Fits 240 len (fun m => fP m - fN m) := fun m hm =>
    lt_of_le_of_lt (Nat.sub_le _ _) (hfitP m hm)
  refine ⟨lt_of_le_of_lt (Nat.sub_le _ _) hpos_lt, fun m hm => ⟨hle_fn m hm, ?_, ?_⟩⟩
  · rw [hsub_eq, lane_packed 240 len _ hfitS m, if_pos hm]
  · rw [hsub_eq, lane_packed 240 len _ hfitS m, if_pos hm]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (hfP_lt m hm)

private theorem stepBin_le_256 {k : ℕ} (hk : k ≤ 4) : (mkKConsts k).stepBin ≤ 256 := by
  dsimp only [mkKConsts, ws]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem ceil_div_mul_ge (a b : ℕ) (hb : 0 < b) : a ≤ ((a + (b - 1)) / b) * b :=
  mul_le_div_ceil a b hb

private theorem poly3_le_63 (c0 c1 c2 c3 m : ℕ) (hm : m < 64) :
    c0 + m * c1 + m * m * c2 + m * m * m * c3 ≤ c0 + m * c1 + m * m * (c2 + 63 * c3) := by
  have hm1 : m ≤ 63 := by omega
  have h1 : m * m * m * c3 ≤ 63 * (m * m * c3) := by
    rw [show m * m * m * c3 = m * (m * m * c3) by ring]
    exact Nat.mul_le_mul_right _ hm1
  have h2 : c0 + m * c1 + m * m * (c2 + 63 * c3) = c0 + m * c1 + m * m * c2 + 63 * (m * m * c3) := by ring
  omega

theorem poly_div_le_comb (P0 P1 P2 N0 N1 N2 Q m : ℕ) (hQ : 0 < Q)
    (hPN : N0 / Q + m * (N1 / Q) + m * m * (N2 / Q) ≤
      (P0 + (Q - 1)) / Q + m * ((P1 + (Q - 1)) / Q) + m * m * ((P2 + (Q - 1)) / Q)) :
    (P0 + m * P1 + m * m * P2 : ℤ) - (N0 + m * N1 + m * m * N2 : ℤ) ≤
      (((P0 + (Q - 1)) / Q + m * ((P1 + (Q - 1)) / Q) + m * m * ((P2 + (Q - 1)) / Q) -
        (N0 / Q + m * (N1 / Q) + m * m * (N2 / Q)) : ℕ) : ℤ) * (Q : ℤ) := by
  have h0P := mul_le_div_ceil P0 Q hQ
  have h1P := mul_le_div_ceil P1 Q hQ
  have h2P := mul_le_div_ceil P2 Q hQ
  have h0N := Nat.div_mul_le_self N0 Q
  have h1N := Nat.div_mul_le_self N1 Q
  have h2N := Nat.div_mul_le_self N2 Q
  have hP_le : P0 + m * P1 + m * m * P2 ≤
      ((P0 + (Q - 1)) / Q + m * ((P1 + (Q - 1)) / Q) + m * m * ((P2 + (Q - 1)) / Q)) * Q := by
    nlinarith
  have hN_ge : (N0 / Q + m * (N1 / Q) + m * m * (N2 / Q)) * Q ≤ N0 + m * N1 + m * m * N2 := by
    nlinarith
  have hsub : (((P0 + (Q - 1)) / Q + m * ((P1 + (Q - 1)) / Q) + m * m * ((P2 + (Q - 1)) / Q) -
      (N0 / Q + m * (N1 / Q) + m * m * (N2 / Q)) : ℕ) : ℤ) =
      (((P0 + (Q - 1)) / Q + m * ((P1 + (Q - 1)) / Q) + m * m * ((P2 + (Q - 1)) / Q) : ℕ) : ℤ) -
      ((N0 / Q + m * (N1 / Q) + m * m * (N2 / Q) : ℕ) : ℤ) := Int.ofNat_sub hPN
  rw [hsub]
  have hPZ : (P0 + m * P1 + m * m * P2 : ℤ) ≤
      (((P0 + (Q - 1)) / Q + m * ((P1 + (Q - 1)) / Q) + m * m * ((P2 + (Q - 1)) / Q) : ℕ) : ℤ) * (Q : ℤ) := by
    exact_mod_cast hP_le
  have hNZ : ((N0 / Q + m * (N1 / Q) + m * m * (N2 / Q) : ℕ) : ℤ) * (Q : ℤ) ≤
      (N0 + m * N1 + m * m * N2 : ℤ) := by
    exact_mod_cast hN_ge
  nlinarith

theorem poly_div_ge_comb (P0 P1 P2 N0 N1 N2 Q m : ℕ) (hQ : 0 < Q)
    (hNP : (N0 + (Q - 1)) / Q + m * ((N1 + (Q - 1)) / Q) + m * m * ((N2 + (Q - 1)) / Q) ≤
      P0 / Q + m * (P1 / Q) + m * m * (P2 / Q)) :
    (((P0 / Q + m * (P1 / Q) + m * m * (P2 / Q) -
        ((N0 + (Q - 1)) / Q + m * ((N1 + (Q - 1)) / Q) + m * m * ((N2 + (Q - 1)) / Q)) : ℕ) : ℤ) * (Q : ℤ)) ≤
      (P0 + m * P1 + m * m * P2 : ℤ) - (N0 + m * N1 + m * m * N2 : ℤ) := by
  have h0P := Nat.div_mul_le_self P0 Q
  have h1P := Nat.div_mul_le_self P1 Q
  have h2P := Nat.div_mul_le_self P2 Q
  have h0N := mul_le_div_ceil N0 Q hQ
  have h1N := mul_le_div_ceil N1 Q hQ
  have h2N := mul_le_div_ceil N2 Q hQ
  have hP_ge : (P0 / Q + m * (P1 / Q) + m * m * (P2 / Q)) * Q ≤ P0 + m * P1 + m * m * P2 := by
    nlinarith
  have hN_le : N0 + m * N1 + m * m * N2 ≤
      ((N0 + (Q - 1)) / Q + m * ((N1 + (Q - 1)) / Q) + m * m * ((N2 + (Q - 1)) / Q)) * Q := by
    nlinarith
  have hsub : (((P0 / Q + m * (P1 / Q) + m * m * (P2 / Q) -
      ((N0 + (Q - 1)) / Q + m * ((N1 + (Q - 1)) / Q) + m * m * ((N2 + (Q - 1)) / Q)) : ℕ) : ℤ)) =
      ((P0 / Q + m * (P1 / Q) + m * m * (P2 / Q) : ℕ) : ℤ) -
      (((N0 + (Q - 1)) / Q + m * ((N1 + (Q - 1)) / Q) + m * m * ((N2 + (Q - 1)) / Q) : ℕ) : ℤ) := Int.ofNat_sub hNP
  rw [hsub]
  have hPZ : ((P0 / Q + m * (P1 / Q) + m * m * (P2 / Q) : ℕ) : ℤ) * (Q : ℤ) ≤
      (P0 + m * P1 + m * m * P2 : ℤ) := by
    exact_mod_cast hP_ge
  have hNZ : (N0 + m * N1 + m * m * N2 : ℤ) ≤
      (((N0 + (Q - 1)) / Q + m * ((N1 + (Q - 1)) / Q) + m * m * ((N2 + (Q - 1)) / Q) : ℕ) : ℤ) * (Q : ℤ) := by
    exact_mod_cast hN_le
  nlinarith

theorem quad_prod_lo (l0 e1 e2 a0 S m l_m : ℕ)
    (hl : l0 + m * e1 + m * m * e2 ≤ l_m) :
    l0 * a0 + m * (l0 * S + e1 * a0) + m * m * (e1 * S + e2 * a0) ≤ l_m * (a0 + m * S) := by
  have hm : (l0 + m * e1 + m * m * e2) * (a0 + m * S) ≤ l_m * (a0 + m * S) :=
    Nat.mul_le_mul_right _ hl
  have hring : (l0 + m * e1 + m * m * e2) * (a0 + m * S) =
      l0 * a0 + m * (l0 * S + e1 * a0) + m * m * (e1 * S + e2 * a0) + m * m * m * (e2 * S) := by ring
  omega

theorem quad_prod_hi (l0 e1 e2 a0 S m l_m : ℕ) (hm : m < 64)
    (hl : l_m ≤ l0 + m * e1 + m * m * e2) :
    l_m * (a0 + m * S) ≤
      l0 * a0 + m * (l0 * S + e1 * a0) + m * m * (e1 * S + e2 * a0 + 63 * (e2 * S)) := by
  have hm1 : (l0 + m * e1 + m * m * e2) * (a0 + m * S) =
      l0 * a0 + m * (l0 * S + e1 * a0) + m * m * (e1 * S + e2 * a0) + m * m * m * (e2 * S) := by ring
  have hm2 : l_m * (a0 + m * S) ≤ (l0 + m * e1 + m * m * e2) * (a0 + m * S) :=
    Nat.mul_le_mul_right _ hl
  have h63 := poly3_le_63 (l0 * a0) (l0 * S + e1 * a0) (e1 * S + e2 * a0) (e2 * S) m hm
  omega


theorem quad_prod_hi_wide (L l0 e1 e2 a0 S m l_m : ℕ) (hm : m < L)
    (hl : l_m ≤ l0 + m * e1 + m * m * e2) :
    l_m * (a0 + m * S) ≤
      l0 * a0 + m * (l0 * S + e1 * a0) + m * m * (e1 * S + e2 * a0 + (L - 1) * (e2 * S)) := by
  have hm1 : (l0 + m * e1 + m * m * e2) * (a0 + m * S) =
      l0 * a0 + m * (l0 * S + e1 * a0) + m * m * (e1 * S + e2 * a0) + m * m * m * (e2 * S) := by ring
  have hm2 : m * m * m * (e2 * S) ≤ m * m * ((L - 1) * (e2 * S)) := by
    have hL : m ≤ L - 1 := by omega
    nlinarith [Nat.mul_le_mul_left (m * m * (e2 * S)) hL]
  have hm3 : l_m * (a0 + m * S) ≤ (l0 + m * e1 + m * m * e2) * (a0 + m * S) :=
    Nat.mul_le_mul_right _ hl
  linarith

theorem stepReg_no_adv_eq {u : ℕ} {reg : Reg} {rest : List (ℕ × ℤ × ℕ)}
    (hlt : u < nextThresh capB rest) :
    stepRegList (u / capB) reg rest = (reg, rest) := by
  cases rest with
  | nil => rfl
  | cons hd tl =>
    rcases hd with ⟨d', m', j'⟩
    have hu_lt : u < d' * capB := hlt
    have hdu_lt : u / capB < d' := (Nat.div_lt_iff_lt_mul (by decide : 0 < capB)).mpr hu_lt
    unfold stepRegList
    rw [if_neg (by omega)]

private theorem cbrtApprox_mono {a b : ℕ} (h : a ≤ b) : cbrtApprox a ≤ cbrtApprox b := by
  unfold cbrtApprox
  split_ifs <;> omega

theorem bud_leaf_le {l0 l ju u juEnd uE bPos bNeg : ℕ}
    (hl : l0 ≤ l) (hu : u ≤ uE) (hj : ju ≤ juEnd)
    (hbPos : bPos = (max 1000000000000 l0 <<< 22) / (3360 * (juEnd + 1)))
    (hbNeg : (243 * (Nat.sqrt uE + 1) + 99) / 100 +
      (2 * cbrtApprox uE * (juEnd + 1) + 4194303) >>> 22 ≤ bNeg) :
    (bPos : ℤ) - (bNeg : ℤ) ≤ budFloor (max 1000000000000 l) (ju + 1) u := by
  have hl_eff : max 1000000000000 l0 ≤ max 1000000000000 l := max_le_max le_rfl hl
  have h1 : bPos ≤ (4194304 * max 1000000000000 l) / (3360 * (ju + 1)) := by
    rw [hbPos, Nat.shiftLeft_eq, show (2 : ℕ) ^ 22 = 4194304 by decide, Nat.mul_comm (max _ l0)]
    have hnum : 4194304 * max 1000000000000 l0 ≤ 4194304 * max 1000000000000 l :=
      Nat.mul_le_mul_left _ hl_eff
    have hden_pos : 0 < 3360 * (ju + 1) := Nat.mul_pos (by decide) (Nat.succ_pos _)
    have hden_le : 3360 * (ju + 1) ≤ 3360 * (juEnd + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ hj)
    exact (Nat.div_le_div_left hden_le hden_pos).trans (Nat.div_le_div_right hnum)
  have h2 : (243 * (Nat.sqrt u + 1) + 99) / 100 +
      (2 * cbrtApprox u * (ju + 1) + 4194303) / 4194304 ≤ bNeg := by
    have hsq : Nat.sqrt u + 1 ≤ Nat.sqrt uE + 1 := Nat.succ_le_succ (Nat.sqrt_le_sqrt hu)
    have hcu : cbrtApprox u ≤ cbrtApprox uE := cbrtApprox_mono hu
    have hcu_mul : 2 * cbrtApprox u * (ju + 1) + 4194303 ≤ 2 * cbrtApprox uE * (juEnd + 1) + 4194303 := by
      have hm : 2 * cbrtApprox u * (ju + 1) ≤ 2 * cbrtApprox uE * (juEnd + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hcu) (Nat.succ_le_succ hj)
      omega
    have hpart1 : (243 * (Nat.sqrt u + 1) + 99) / 100 ≤ (243 * (Nat.sqrt uE + 1) + 99) / 100 :=
      Nat.div_le_div_right (by omega)
    have hpart2 : (2 * cbrtApprox u * (ju + 1) + 4194303) / 4194304 ≤
        (2 * cbrtApprox uE * (juEnd + 1) + 4194303) >>> 22 := by
      rw [Nat.shiftRight_eq_div_pow, show (2 : ℕ) ^ 22 = 4194304 by decide]
      exact Nat.div_le_div_right hcu_mul
    omega
  unfold budFloor
  dsimp only
  omega


end Ap2PowWalk
end

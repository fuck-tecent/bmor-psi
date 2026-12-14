import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowerGrid
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowerEdges
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.StrictTwo
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.BoxTwo
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB14

/-! Bounds for each cell of the dyadic modulus grid. The endpoint conversion
and packed comparison use Task526c9b49614d44d25300ea64, Edges2, EngineB13 and EngineB14.
Original work by yxydw98 at 77918ecd6, Apache-2.0. -/

noncomputable section
namespace QuadAP
open Ap2PowWords Ap2PowEdges Ap2PowBoxes Ap2PowTiles
open Ap2PowNode Ap2PowResolvedCoarse Ap2PowGrid


def budFloor (l _ju1 _u : ℕ) : ℤ := ((4 * Nat.sqrt l : ℕ) : ℤ)

theorem bud_leaf_le {l0 l ju u juEnd uE bPos bNeg : ℕ}
    (hl : l0 ≤ l) (_hu : u ≤ uE) (_hj : ju ≤ juEnd)
    (hbPos : bPos = 4 * Nat.sqrt (max 90000000000 l0)) (_hbNeg : 0 ≤ bNeg) :
    (bPos : ℤ) - (bNeg : ℤ) ≤ budFloor (max 90000000000 l) (ju + 1) u := by
  have h := Nat.sqrt_le_sqrt (max_le_max (le_refl 90000000000) hl)
  unfold budFloor
  omega

private theorem budget_bound {l n ju u : ℕ} (hln : l ≤ n) :
    (budFloor l ju u : ℝ) ≤ 4 * Real.sqrt (n : ℝ) := by
  have h : (Nat.sqrt l : ℝ) ≤ Real.sqrt (n : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (Nat.sqrt_le' l).trans hln
  unfold budFloor
  push_cast
  exact mul_le_mul_of_nonneg_left h (by norm_num)

private theorem edge_logs {dR j x : ℕ} (hd : 0 < dR) (hdv : dR ∣ 4194304)
    (hlo : 207488 ≤ dR * j / 512) (hhi : dR * j / 512 < 247755)
    (he : x = edge (dR * j)) (hx : 1 < x) :
    0 < j ∧ Real.log ((x : ℝ) - 1) < (j : ℝ) / ((4194304 / dR : ℕ) : ℝ) ∧
      (j : ℝ) / ((4194304 / dR : ℕ) : ℝ) ≤ Real.log (x : ℝ) := by
  have hp : 0 < 4194304 / dR := Nat.div_pos (Nat.le_of_dvd (by decide) hdv) hd
  have h1 : logBin (4194304 / dR) (x - 1) < j := by
    rw [logBin_div hd hdv, Nat.div_lt_iff_lt_mul hd, Nat.mul_comm j dR]
    exact lt_of_not_ge fun h =>
      (not_le_of_gt (show x - 1 < edge (dR * j) by omega))
        ((walk_edge_le_index hlo hhi (by omega : 0 < x - 1)).2 h)
  have h2 : j ≤ logBin (4194304 / dR) x := by
    rw [logBin_div hd hdv, Nat.le_div_iff_mul_le hd, Nat.mul_comm j dR]
    exact (walk_edge_le_index hlo hhi (by omega : 0 < x)).1 he.ge
  have h3 : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one]
  refine ⟨by omega, ?_, ?_⟩
  · rw [← h3]
    exact (bin_le_log _ hp (by omega : 0 < x-1)).2.trans_le
      (div_le_div_of_nonneg_right (by exact_mod_cast h1) (Nat.cast_nonneg _))
  · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr h2) (Nat.cast_nonneg _)).trans
      (bin_le_log _ hp (by omega : 0 < x)).1

private theorem slab_of_limits {q a l n u : ℕ} {cLo cHi wLo wHi bud : ℤ}
    (hq : 0 < q)
    (hpsi_l : ((fac q : ℤ) * wLo + cLo : ℝ) ≤ (boxScale q : ℝ) * psi q a l)
    (hpsi_u : (boxScale q : ℝ) * psi q a u ≤ ((fac q : ℤ) * wHi + cHi : ℝ))
    (hln : l ≤ n) (hnu : n ≤ u)
    (hbud : (bud : ℝ) ≤ 4 * Real.sqrt (n : ℝ))
    (hlo : loLimit q u cLo bud ≤ wLo)
    (hhi : wHi ≤ hiLimit q l cHi bud) :
    |psi q a n - (n : ℝ) / (q.totient : ℝ)| ≤ 4 * Real.sqrt (n : ℝ) := by
  have hfac_pos : (0 : ℤ) < (fac q : ℤ) := by
    unfold fac Ap2PowCenter.F Ap2PowLogShort.wheel
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by norm_num) (by norm_num)) (Nat.totient_pos.mpr hq)
  have hbox_pos : (0 : ℝ) < (boxScale q : ℝ) := by
    unfold boxScale
    have hfp : (0 : ℝ) < (fac q : ℝ) := by exact_mod_cast hfac_pos
    push_cast
    exact mul_pos (by norm_num : (0 : ℝ) < 3523215360) hfp
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hscale_eq : (boxScale q : ℝ) = (uScale : ℝ) * (q.totient : ℝ) := by
    unfold boxScale uScale fac; push_cast; ring
  have hloZ : (u : ℤ) * (uScale : ℤ) - cLo - bud * (boxScale q : ℤ) ≤ (fac q : ℤ) * wLo := by
    have h1 : -wLo ≤ (-((u : ℤ) * (uScale : ℤ) - cLo - bud * (boxScale q : ℤ))) / (fac q : ℤ) := by
      unfold loLimit at hlo; omega
    have h2 := (Int.le_ediv_iff_mul_le hfac_pos).mp h1
    linarith [show (-wLo) * (fac q : ℤ) = -((fac q : ℤ) * wLo) by ring]
  have hhiZ : (fac q : ℤ) * wHi ≤ (l : ℤ) * (uScale : ℤ) + bud * (boxScale q : ℤ) - cHi := by
    have h1 := (Int.le_ediv_iff_mul_le hfac_pos).mp hhi
    linarith [show wHi * (fac q : ℤ) = (fac q : ℤ) * wHi by ring]
  have hloR : (u : ℝ) * (uScale : ℝ) - (cLo : ℝ) - (bud : ℝ) * (boxScale q : ℝ) ≤ (fac q : ℝ) * (wLo : ℝ) := by
    have h := (Int.cast_le (R := ℝ)).mpr hloZ
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] at h
    exact h
  have hhiR : (fac q : ℝ) * (wHi : ℝ) ≤ (l : ℝ) * (uScale : ℝ) + (bud : ℝ) * (boxScale q : ℝ) - (cHi : ℝ) := by
    have h := (Int.cast_le (R := ℝ)).mpr hhiZ
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast] at h
    exact h
  have hmono_l : psi q a l ≤ psi q a n := psi_mono q a hln
  have hmono_u : psi q a n ≤ psi q a u := psi_mono q a hnu
  have hlnR : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast hln
  have hnuR : (n : ℝ) ≤ (u : ℝ) := by exact_mod_cast hnu
  have hb_lo : (u : ℝ) / (q.totient : ℝ) - (bud : ℝ) ≤ psi q a l := by
    have hu_eq : (u : ℝ) / (q.totient : ℝ) * (boxScale q : ℝ) = (u : ℝ) * (uScale : ℝ) := by
      rw [hscale_eq]; field_simp [hphi_pos.ne']
    have hsc : ((u : ℝ) / (q.totient : ℝ) - (bud : ℝ)) * (boxScale q : ℝ) ≤ ((fac q : ℝ) * (wLo : ℝ) + (cLo : ℝ)) := by
      rw [sub_mul, hu_eq]; linarith only [hloR]
    exact le_of_mul_le_mul_right (hsc.trans (hpsi_l.trans_eq (mul_comm _ _))) hbox_pos
  have hb_hi : psi q a u ≤ (l : ℝ) / (q.totient : ℝ) + (bud : ℝ) := by
    have hl_eq : (l : ℝ) / (q.totient : ℝ) * (boxScale q : ℝ) = (l : ℝ) * (uScale : ℝ) := by
      rw [hscale_eq]; field_simp [hphi_pos.ne']
    have hsc : ((fac q : ℝ) * (wHi : ℝ) + (cHi : ℝ)) ≤ ((l : ℝ) / (q.totient : ℝ) + (bud : ℝ)) * (boxScale q : ℝ) := by
      rw [add_mul, hl_eq]; linarith only [hhiR]
    exact le_of_mul_le_mul_right (((mul_comm _ _).trans_le hpsi_u).trans hsc) hbox_pos
  have hdiv_lo : (l : ℝ) / (q.totient : ℝ) ≤ (n : ℝ) / (q.totient : ℝ) :=
    div_le_div_of_nonneg_right hlnR hphi_pos.le
  have hdiv_hi : (n : ℝ) / (q.totient : ℝ) ≤ (u : ℝ) / (q.totient : ℝ) :=
    div_le_div_of_nonneg_right hnuR hphi_pos.le
  have habs : |psi q a n - (n : ℝ) / (q.totient : ℝ)| ≤ (bud : ℝ) := by
    rw [abs_le]
    constructor <;> linarith only [hb_lo, hb_hi, hmono_l, hmono_u, hdiv_lo, hdiv_hi]
  exact habs.trans hbud


open Finset Ap2PowLogShort Ap2PowShortInt Ap2PowCenter Ap2PowRegisters
open Ap2PowHistBank Ap2PowLong
open Ap2PowWalk (Tree32 lowerTree32 KConsts RegFast c64Ones c64Ramp c64Quad
  edgeFast_eq jbCapB jbCapB_eq mkRegFast initWalkState shift120 lbConst cConstBox
  nat_add_eq nat_mul_eq WalkState WalkInv advanceReg advanceReg_inv)

/-- All 512 micro-edges are available, even off the step-16 subgrid. -/
def lowerAt16 (_t : Tree32) (j : ℕ) : ℕ :=
  lane 288 (j % 512) lower

theorem fastEdge_eq {j : ℕ} :
    Nat.shiftRight (Nat.add (Nat.mul (seedAt (Nat.shiftRight j 9)).1
      (lowerAt16 lowerTree32.1 j)) ((1 <<< 224) - 1)) 224 = edge j := by
  change (((seedAt (j >>> 9)).1 * lane 288 (j % 512) lower + ((1 <<< 224) - 1)) >>> 224) = edge j
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft]
  exact edgeFast_eq j

def mkKConsts (k b : ℕ) : KConsts :=
  let dR := 1 <<< k
  let q := 4 * dR
  let f := fac q
  let h840 := 840 * phiWheel
  let o64 := c64Ones.1
  let r64 := c64Ramp.1
  let q64 := c64Quad.1
  let t39 := Nat.shiftLeft ((1 <<< 39) - 1) 201
  { dR := dR
    wsK := ws k b
    stepBin := dR * ws k b
    facQ := f
    facQm1 := f - 1
    boxScaleQ := boxScale q
    h840 := h840
    f840d := 840 * f * dValK k
    f840_11 := 840 * f * 11
    fac200 := f <<< 200
    shift120H := h840 <<< 120
    uSc := uScale
    capBv := capB
    c224m1v := (1 <<< 224) - 1
    c201v := 1 <<< 201
    c239m200v := (1 <<< 239) - (1 <<< 200)
    top39Unit := t39
    ones64 := o64
    ramp64 := r64
    quad64 := q64
    biasShift64 := o64 * ((1 <<< 239) - (1 <<< 200))
    gMask64 := o64 <<< 239
    topMask64 := o64 * t39
    m64 := (1 <<< (240 * 64)) - 1 }

set_option maxHeartbeats 16000000 in
private def cst00 : {x : KConsts // x = mkKConsts 0 0} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl
set_option maxHeartbeats 16000000 in
private def cst01 : {x : KConsts // x = mkKConsts 0 1} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl
set_option maxHeartbeats 16000000 in
private def cst10 : {x : KConsts // x = mkKConsts 1 0} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl
set_option maxHeartbeats 16000000 in
private def cst11 : {x : KConsts // x = mkKConsts 1 1} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl
set_option maxHeartbeats 16000000 in
private def cst20 : {x : KConsts // x = mkKConsts 2 0} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl
set_option maxHeartbeats 16000000 in
private def cst21 : {x : KConsts // x = mkKConsts 2 1} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl
set_option maxHeartbeats 16000000 in
private def cst30 : {x : KConsts // x = mkKConsts 3 0} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl
set_option maxHeartbeats 16000000 in
private def cst31 : {x : KConsts // x = mkKConsts 3 1} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl
set_option maxHeartbeats 16000000 in
private def cst40 : {x : KConsts // x = mkKConsts 4 0} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl
set_option maxHeartbeats 16000000 in
private def cst41 : {x : KConsts // x = mkKConsts 4 1} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

def kConstsOf : ℕ → ℕ → KConsts
  | 0, b => if b = 0 then cst00.1 else cst01.1
  | 1, b => if b = 0 then cst10.1 else cst11.1
  | 2, b => if b = 0 then cst20.1 else cst21.1
  | 3, b => if b = 0 then cst30.1 else cst31.1
  | _, b => if b = 0 then cst40.1 else cst41.1

theorem kConstsOf_eq {k b : ℕ} (hk : k ≤ 4) (hb : b ≤ 1) : kConstsOf k b = mkKConsts k b := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · exact cst00.2
  · exact cst01.2
  · exact cst10.2
  · exact cst11.2
  · exact cst20.2
  · exact cst21.2
  · exact cst30.2
  · exact cst31.2
  · exact cst40.2
  · exact cst41.2

def rf0Of (k b : ℕ) : RegFast :=
  mkRegFast (kConstsOf k b).h840 (kConstsOf k b).f840d (kConstsOf k b).f840_11 initWalkState.reg

theorem rf0Of_eq {k b : ℕ} (_hk : k ≤ 4) (_hb : b ≤ 1) :
    rf0Of k b = mkRegFast (kConstsOf k b).h840 (kConstsOf k b).f840d
      (kConstsOf k b).f840_11 initWalkState.reg := rfl

theorem cLo_nat_free {k x j : ℕ} {r : Reg} (hj : 4194304 ≤ j)
    {h840 f840d f840_11 shift120H : ℕ}
    (hh840 : h840 = 840 * phiWheel) (hf840d : f840d = 840 * fac (4 * 2 ^ k) * dValK k)
    (hsh120H : shift120H = (840 * phiWheel) <<< 120) :
    let rf := mkRegFast h840 f840d f840_11 r
    rf.valid = true →
    let a := j - 4194304
    let cLoP : ℕ := match rf.ilNn with | true => shift120H + rf.hIl * (x * a) | false => shift120H
    let cLoN : ℕ := rf.hConstHi + rf.fNz * (j + 1) +
      (match rf.ilNn with | true => 0 | false => rf.hIl * (x * (a + 1)))
    (cLoP : ℤ) - (cLoN : ℤ) =
      840 * (phiWheel : ℤ) * (centerUse capB x j jbCapB r).lo -
        840 * (fac (4 * 2 ^ k) : ℤ) * (r.nz : ℤ) * (dValK k : ℤ) * ((j : ℤ) + 1) := by
  intro rf hval a cLoP cLoN
  have hval' : 0 ≤ (cConstBox r).lo + shift120 ∧ 0 ≤ (cConstBox r).hi + shift120 := of_decide_eq_true hval
  have hhi_to : (((cConstBox r).hi + shift120).toNat : ℤ) = (cConstBox r).hi + shift120 := Int.toNat_of_nonneg hval'.2
  have hj_cast : ((a : ℕ) : ℤ) = (j : ℤ) - 4194304 := by
    dsimp only [a]; rw [Int.ofNat_sub hj]; simp only [Nat.cast_ofNat]
  have hsh120 : (shift120 : ℤ) = 2 ^ 120 := rfl
  have hk_shH : shift120H = (840 * phiWheel) * 2 ^ 120 := by rw [hsh120H, Nat.shiftLeft_eq]
  have hcenter_lo : (centerUse capB x j jbCapB r).lo =
      (x : ℤ) * (if 0 ≤ r.il then r.il * ((j : ℤ) - 4194304) else r.il * ((j : ℤ) - 4194304 + 1)) - (cConstBox r).hi := by
    dsimp only [centerUse, cConstBox, lbConst, Ap2PowBoxes.sub, Ap2PowBoxes.add, Ap2PowBoxes.neg,
      Ap2PowBoxes.point, Ap2PowBoxes.posProd]
    have hxnn : (0 : ℤ) ≤ (x : ℤ) := Int.natCast_nonneg x
    simp only [Ap2PowBoxes.times, ite_eq_left hxnn]
    split_ifs with hril <;> simp <;> ring
  rw [hcenter_lo]
  dsimp only [cLoP, cLoN]
  by_cases hril : 0 ≤ r.il
  · have hnn : rf.ilNn = true := decide_eq_true hril
    have hril_eq : (r.il.natAbs : ℤ) = r.il := Int.natAbs_of_nonneg hril
    rw [hnn]; dsimp only
    simp only [rf, mkRegFast, nat_add_eq, nat_mul_eq, Nat.add_zero, ite_eq_left hril]
    rw [hk_shH, hh840, hf840d]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hhi_to, hsh120, hril_eq, hj_cast]; ring
  · have hnn : rf.ilNn = false := decide_eq_false hril
    have hril_lt : r.il < 0 := Int.lt_of_not_ge hril
    have hril_pos : (r.il.natAbs : ℤ) = -r.il := by omega
    rw [hnn]; dsimp only
    simp only [rf, mkRegFast, nat_add_eq, nat_mul_eq, ite_eq_right hril]
    rw [hk_shH, hh840, hf840d]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hhi_to, hsh120, hril_pos, hj_cast]; ring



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
    simp only [Ap2PowBoxes.times, ite_eq_left hxnn]
    split_ifs with hriu <;> simp <;> ring
  rw [hcenter_hi]
  dsimp only [cHiP, cHiN]
  by_cases hriu : 0 ≤ r.iu
  · have hnn : rf.iuNn = true := decide_eq_true hriu
    have hriu_eq : (r.iu.natAbs : ℤ) = r.iu := Int.natAbs_of_nonneg hriu
    rw [hnn]; dsimp only
    simp only [rf, mkRegFast, nat_add_eq, nat_mul_eq, ite_eq_left hriu]
    rw [hk_shH, hh840, hf840d, hf840_11]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hlo_to, hsh120, hriu_eq, hj_cast]; ring
  · have hnn : rf.iuNn = false := decide_eq_false hriu
    have hriu_lt : r.iu < 0 := Int.lt_of_not_ge hriu
    have hriu_pos : (r.iu.natAbs : ℤ) = -r.iu := by omega
    rw [hnn]; dsimp only
    simp only [rf, mkRegFast, nat_add_eq, nat_mul_eq, ite_eq_right hriu]
    rw [hk_shH, hh840, hf840d, hf840_11]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hlo_to, hsh120, hriu_pos, hj_cast]; ring

private theorem hdR_dvd_of_le4 {k : ℕ} (hk : k ≤ 4) : 2 ^ k ∣ 4194304 := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem oddResidues_coprime {k u : ℕ} (hk : k ≤ 4) (hu : u < 2 * 2 ^ k) :
    ((oddResidues k).getD u 0).Coprime (4 * 2 ^ k) := by
  have hu_len : u < (oddResidues k).length := (oddResidues_len hk).symm ▸ hu
  have hmem : (oddResidues k).getD u 0 ∈ oddResidues k := by
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_len, Option.getD_some] using
      List.getElem_mem hu_len
  have h_all : ∀ k' ≤ 4, (oddResidues k').all (fun r => decide (r.Coprime (4 * 2 ^ k'))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp (h_all k hk) _ hmem)

set_option maxHeartbeats 16000000 in
theorem grid_step_sound {k b u j l uVal : ℕ} {wLoL wHiU : ℤ} {st st' : WalkState}
    (hk : k ≤ 4) (hu : u < 2 * 2 ^ k) (hinv : WalkInv st)
    (hj_lo1 : 207488 ≤ (2 ^ k * j) / 512) (hj_lo2 : (2 ^ k * j) / 512 < 247755)
    (hj_hi1 : 207488 ≤ (2 ^ k * (j + ws k b)) / 512) (hj_hi2 : (2 ^ k * (j + ws k b)) / 512 < 247755)
    (hl_eq : l = edge (2 ^ k * j)) (hu_eq : uVal = edge (2 ^ k * (j + ws k b)))
    (hl_big : 90000000000 ≤ l) (hu_big : 90000000000 ≤ uVal) (hlu : l ≤ uVal) (hu_cap : uVal ≤ 1100000000000)
    (hd_l : st.dCur = l / capB) (hdu27 : uVal / capB ≤ 27200) (hdu_ge : st.dCur ≤ uVal / capB)
    (hst' : st' = advanceReg (uVal / capB) st)
    (hwLo_eq : wLoL = (2 ^ k : ℤ) * (strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) j).lo)
    (hwHi_eq : wHiU = (2 ^ k : ℤ) * (strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (j + ws k b)).hi)
    (hcheck : loLimit (4 * 2 ^ k) uVal (840 * (phiWheel : ℤ) * (centerUse capB l (2 ^ k * j) jbCapB st.reg).lo -
        840 * (fac (4 * 2 ^ k) : ℤ) * (st.reg.nz : ℤ) * (dValK k : ℤ) * (((2 ^ k * j : ℕ) : ℤ) + 1))
        (budFloor (max 90000000000 l) (2 ^ k * (j + ws k b) + 1) uVal) ≤ wLoL ∧
      wHiU ≤ hiLimit (4 * 2 ^ k) (max 90000000000 l) (840 * (phiWheel : ℤ) * (centerUse capB uVal (2 ^ k * (j + ws k b)) jbCapB st'.reg).hi +
        840 * (fac (4 * 2 ^ k) : ℤ) * ((st'.reg.nz : ℤ) * (dValK k : ℤ) + 11) * (((2 ^ k * (j + ws k b) : ℕ) : ℤ) + 1))
        (budFloor (max 90000000000 l) (2 ^ k * (j + ws k b) + 1) uVal)) :
    ∀ n : ℕ, max 90000000000 l ≤ n → n ≤ uVal →
      |psi (4 * 2 ^ k) ((oddResidues k).getD u 0) n - (n : ℝ) / ((4 * 2 ^ k).totient : ℝ)| ≤
        4 * Real.sqrt (n : ℝ) := by
  intro n hn_lo hn_hi
  set q := 4 * 2 ^ k
  set dR := 2 ^ k
  set a := (oddResidues k).getD u 0
  have hdR_pos : 0 < dR := Nat.two_pow_pos k
  have hdR_dvd : dR ∣ 4194304 := hdR_dvd_of_le4 hk
  have ha_lt : a < q := oddResidues_lt hk hu
  have ha_cop : a.Coprime q := oddResidues_coprime hk hu
  have hlog_l : logBinMax l = dR * j := by rw [hl_eq]; exact logBinMax_edge_eq hj_lo1 hj_lo2 (by omega)
  have hlog_u : logBinMax uVal = dR * (j + ws k b) := by rw [hu_eq]; exact logBinMax_edge_eq hj_hi1 hj_hi2 (by omega)
  let wL := times (dR : ℤ) (strictCoarseExact (4194304 / dR) q capB a j)
  let wU := times (dR : ℤ) (strictCoarseExact (4194304 / dR) q capB a (j + ws k b))
  obtain ⟨hj, hl, hu'⟩ := edge_logs hdR_pos hdR_dvd hj_lo1 hj_lo2 hl_eq (by omega)
  obtain ⟨hj', hl', hu''⟩ := edge_logs hdR_pos hdR_dvd hj_hi1 hj_hi2 hu_eq (by omega)
  have hboxL := box_sound_of (w := wL) hk hdR_pos hdR_dvd ha_lt ha_cop hj hl hu' rfl hl_big (hlu.trans hu_cap)
  have hboxU := box_sound_of (w := wU) hk hdR_pos hdR_dvd ha_lt ha_cop hj' hl' hu'' rfl hu_big hu_cap
  have hreg_l : st.reg = record (l / capB) := by rw [← hd_l]; exact hinv.2.1
  have hinv' := advanceReg_inv hinv hdu_ge hdu27
  have hreg_u : st'.reg = record (uVal / capB) := by rw [hst']; exact hinv'.2.1
  have hc_l_eq : centerUse capB l (dR * j) jbCapB st.reg = center 4194304 capB l := by
    rw [hreg_l, ← hlog_l, ← jbCapB_eq]; exact center_use capB l
  have hnz_l_eq : st.reg.nz = (nonzeroDivs capB l).card := by
    rw [hreg_l]; exact nz_use capB l
  have hc_u_eq : centerUse capB uVal (dR * (j + ws k b)) jbCapB st'.reg = center 4194304 capB uVal := by
    rw [hreg_u, ← hlog_u, ← jbCapB_eq]; exact center_use capB uVal
  have hnz_u_eq : st'.reg.nz = (nonzeroDivs capB uVal).card := by
    rw [hreg_u]; exact nz_use capB uVal
  have hwLo_val : wL.lo = wLoL := by
    have h0 : (0 : ℤ) ≤ dR := Int.natCast_nonneg dR
    have hcast : (dR : ℤ) = (2 : ℤ) ^ k := by dsimp only [dR]; exact Nat.cast_pow 2 k
    rw [hwLo_eq]; dsimp only [wL, times]; rw [ite_eq_left h0, hcast]
  have hwHi_val : wU.hi = wHiU := by
    have h0 : (0 : ℤ) ≤ dR := Int.natCast_nonneg dR
    have hcast : (dR : ℤ) = (2 : ℤ) ^ k := by dsimp only [dR]; exact Nat.cast_pow 2 k
    rw [hwHi_eq]; dsimp only [wU, times]; rw [ite_eq_left h0, hcast]
  let cLo : ℤ := 840 * (phiWheel : ℤ) * (centerUse capB l (dR * j) jbCapB st.reg).lo -
    840 * (fac q : ℤ) * (st.reg.nz : ℤ) * (dValK k : ℤ) * (((dR * j : ℕ) : ℤ) + 1)
  let cHi : ℤ := 840 * (phiWheel : ℤ) * (centerUse capB uVal (dR * (j + ws k b)) jbCapB st'.reg).hi +
    840 * (fac q : ℤ) * ((st'.reg.nz : ℤ) * (dValK k : ℤ) + 11) * (((dR * (j + ws k b) : ℕ) : ℤ) + 1)
  have hloZ : (boxWith wL q (dValK k) l).lo = (fac q : ℤ) * wLoL + cLo := by
    dsimp only [boxWith, cLo]; rw [← hc_l_eq, ← hnz_l_eq, hlog_l, hwLo_val]
    exact add_sub_assoc _ _ _
  have hpsi_l_raw : ((fac q : ℤ) * wLoL + cLo : ℝ) ≤ (boxScale q : ℝ) * psi q a l := by
    have h1 := hboxL.1
    rw [hloZ, Int.cast_add, Int.cast_mul] at h1
    exact h1
  have hpsi_l : ((fac q : ℤ) * wLoL + cLo : ℝ) ≤ (boxScale q : ℝ) * psi q a (max 90000000000 l) := by
    have hbox_nn : (0 : ℝ) ≤ boxScale q := Nat.cast_nonneg _
    exact hpsi_l_raw.trans (mul_le_mul_of_nonneg_left (psi_mono q a (le_max_right _ _)) hbox_nn)
  have hhiZ : (boxWith wU q (dValK k) uVal).hi = (fac q : ℤ) * wHiU + cHi := by
    dsimp only [boxWith, cHi]; rw [← hc_u_eq, ← hnz_u_eq, hlog_u, hwHi_val]
    exact add_assoc _ _ _
  have hpsi_u : (boxScale q : ℝ) * psi q a uVal ≤ ((fac q : ℤ) * wHiU + cHi : ℝ) := by
    have h2 := hboxU.2
    rw [hhiZ, Int.cast_add, Int.cast_mul] at h2
    exact h2
  have hq_pos : 0 < q := Nat.mul_pos (by decide) hdR_pos
  exact slab_of_limits hq_pos hpsi_l hpsi_u hn_lo hn_hi (budget_bound hn_lo) hcheck.1 hcheck.2

end QuadAP
end

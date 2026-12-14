import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseBridge1

namespace Task4791Bridge
open Finset
open Cyclo43.Words Cyclo43.MomentLaw
private theorem orbitRow_sound {T : RefTier} (BW : BandWeights T) (S : ℕ) (O : OrbitData T)
    {row : List ℤ} {thetas : List ℕ}
    (hths : thetas.length = BW.lens.length) (hrow_len : row.length = O.S.d)
    (hrow_ok : orbitRowOK T.nodeW T.nodeCount S O.cap BW.maxW (listMax thetas)
      (stitchBands T.nodeW BW.lens BW.wbs thetas)
      O.pL O.nL O.pH O.nH O.bpL O.bnL O.bpH O.bnH row = true) :
    ∀ i < T.nodeCount,
      (S : ℤ) * |((rowCombFn O.pL_fn O.nL_fn O.bpL_fn O.bnL_fn row i).1 : ℤ) -
          ((rowCombFn O.pL_fn O.nL_fn O.bpL_fn O.bnL_fn row i).2 : ℤ)| ≤
        (thetas.getD (bandOf BW.lens i) 0 : ℤ) * (BW.W i : ℤ) ∧
      (S : ℤ) * |((rowCombFn O.pH_fn O.nH_fn O.bpH_fn O.bnH_fn row i).1 : ℤ) -
          ((rowCombFn O.pH_fn O.nH_fn O.bpH_fn O.bnH_fn row i).2 : ℤ)| ≤
        (thetas.getD (bandOf BW.lens i) 0 : ℤ) * (BW.W i : ℤ) := by
  have hthr : stitchBands T.nodeW BW.lens BW.wbs thetas =
      packed T.nodeW T.nodeCount (fun i => thetas.getD (bandOf BW.lens i) 0 * BW.W i) :=
    BW.stitch_eq hths
  unfold orbitRowOK at hrow_ok
  dsimp only at hrow_ok
  split_ifs at hrow_ok with hfit
  simp only [decide_eq_true_eq, Nat.one_shiftLeft] at hfit
  simp only [Bool.and_eq_true] at hrow_ok
  obtain ⟨⟨⟨hL1, hL2⟩, hH1⟩, hH2⟩ := hrow_ok
  have hcL := rowCombW_eq (w := T.nodeW) (len := T.nodeCount)
    (O.len_pL.trans hrow_len.symm) (O.len_nL.trans hrow_len.symm)
    (fun r hr => O.pL_eq r (hrow_len ▸ hr)) (fun r hr => O.nL_eq r (hrow_len ▸ hr))
    O.bpL_eq O.bnL_eq
  have hcH := rowCombW_eq (w := T.nodeW) (len := T.nodeCount)
    (O.len_pH.trans hrow_len.symm) (O.len_nH.trans hrow_len.symm)
    (fun r hr => O.pH_eq r (hrow_len ▸ hr)) (fun r hr => O.nH_eq r (hrow_len ▸ hr))
    O.bpH_eq O.bnH_eq
  rw [hcL, hthr, scale_pack, scale_pack, pack_add] at hL1 hL2
  rw [hcH, hthr, scale_pack, scale_pack, pack_add] at hH1 hH2
  have hL_le : ∀ i < T.nodeCount,
      (rowCombFn O.pL_fn O.nL_fn O.bpL_fn O.bnL_fn row i).1 ≤ (listL1 row + row.sum.natAbs) * O.cap ∧
      (rowCombFn O.pL_fn O.nL_fn O.bpL_fn O.bnL_fn row i).2 ≤ (listL1 row + row.sum.natAbs) * O.cap :=
    fun i hi => rowCombFn_le (fun r hr => O.pL_le r (hrow_len ▸ hr) i hi)
      (fun r hr => O.nL_le r (hrow_len ▸ hr) i hi) (O.bpL_le i hi) (O.bnL_le i hi)
  have hH_le : ∀ i < T.nodeCount,
      (rowCombFn O.pH_fn O.nH_fn O.bpH_fn O.bnH_fn row i).1 ≤ (listL1 row + row.sum.natAbs) * O.cap ∧
      (rowCombFn O.pH_fn O.nH_fn O.bpH_fn O.bnH_fn row i).2 ≤ (listL1 row + row.sum.natAbs) * O.cap :=
    fun i hi => rowCombFn_le (fun r hr => O.pH_le r (hrow_len ▸ hr) i hi)
      (fun r hr => O.nH_le r (hrow_len ▸ hr) i hi) (O.bpH_le i hi) (O.bnH_le i hi)
  have hthr_le : ∀ i < T.nodeCount,
      thetas.getD (bandOf BW.lens i) 0 * BW.W i ≤ listMax thetas * BW.maxW := fun i hi =>
    Nat.mul_le_mul (le_listMax thetas _) (BW.hW_le i hi)
  intro i hi
  have hl1 := of_allLe T.hnodeW
    (fun j hj => by have := Nat.mul_le_mul_left S (hL_le j hj).1; omega)
    (fun j hj => by have := Nat.mul_le_mul_left S (hL_le j hj).2; have := hthr_le j hj; omega)
    hL1 hi
  have hl2 := of_allLe T.hnodeW
    (fun j hj => by have := Nat.mul_le_mul_left S (hL_le j hj).2; omega)
    (fun j hj => by have := Nat.mul_le_mul_left S (hL_le j hj).1; have := hthr_le j hj; omega)
    hL2 hi
  have hh1 := of_allLe T.hnodeW
    (fun j hj => by have := Nat.mul_le_mul_left S (hH_le j hj).1; omega)
    (fun j hj => by have := Nat.mul_le_mul_left S (hH_le j hj).2; have := hthr_le j hj; omega)
    hH1 hi
  have hh2 := of_allLe T.hnodeW
    (fun j hj => by have := Nat.mul_le_mul_left S (hH_le j hj).2; omega)
    (fun j hj => by have := Nat.mul_le_mul_left S (hH_le j hj).1; have := hthr_le j hj; omega)
    hH2 hi
  have hS0 : (0 : ℤ) ≤ S := Nat.cast_nonneg S
  constructor
  · have h1 : (S : ℤ) * ((rowCombFn O.pL_fn O.nL_fn O.bpL_fn O.bnL_fn row i).1 : ℤ) ≤
        (S : ℤ) * ((rowCombFn O.pL_fn O.nL_fn O.bpL_fn O.bnL_fn row i).2 : ℤ) +
          (thetas.getD (bandOf BW.lens i) 0 : ℤ) * (BW.W i : ℤ) := by exact_mod_cast hl1
    have h2 : (S : ℤ) * ((rowCombFn O.pL_fn O.nL_fn O.bpL_fn O.bnL_fn row i).2 : ℤ) ≤
        (S : ℤ) * ((rowCombFn O.pL_fn O.nL_fn O.bpL_fn O.bnL_fn row i).1 : ℤ) +
          (thetas.getD (bandOf BW.lens i) 0 : ℤ) * (BW.W i : ℤ) := by exact_mod_cast hl2
    have habs : (S : ℤ) * |((rowCombFn O.pL_fn O.nL_fn O.bpL_fn O.bnL_fn row i).1 : ℤ) -
        ((rowCombFn O.pL_fn O.nL_fn O.bpL_fn O.bnL_fn row i).2 : ℤ)| =
        |(S : ℤ) * (((rowCombFn O.pL_fn O.nL_fn O.bpL_fn O.bnL_fn row i).1 : ℤ) -
          ((rowCombFn O.pL_fn O.nL_fn O.bpL_fn O.bnL_fn row i).2 : ℤ))| := by
      rw [abs_mul, abs_of_nonneg hS0]
    rw [habs, abs_le]
    constructor <;> linarith
  · have h1 : (S : ℤ) * ((rowCombFn O.pH_fn O.nH_fn O.bpH_fn O.bnH_fn row i).1 : ℤ) ≤
        (S : ℤ) * ((rowCombFn O.pH_fn O.nH_fn O.bpH_fn O.bnH_fn row i).2 : ℤ) +
          (thetas.getD (bandOf BW.lens i) 0 : ℤ) * (BW.W i : ℤ) := by exact_mod_cast hh1
    have h2 : (S : ℤ) * ((rowCombFn O.pH_fn O.nH_fn O.bpH_fn O.bnH_fn row i).2 : ℤ) ≤
        (S : ℤ) * ((rowCombFn O.pH_fn O.nH_fn O.bpH_fn O.bnH_fn row i).1 : ℤ) +
          (thetas.getD (bandOf BW.lens i) 0 : ℤ) * (BW.W i : ℤ) := by exact_mod_cast hh2
    have habs : (S : ℤ) * |((rowCombFn O.pH_fn O.nH_fn O.bpH_fn O.bnH_fn row i).1 : ℤ) -
        ((rowCombFn O.pH_fn O.nH_fn O.bpH_fn O.bnH_fn row i).2 : ℤ)| =
        |(S : ℤ) * (((rowCombFn O.pH_fn O.nH_fn O.bpH_fn O.bnH_fn row i).1 : ℤ) -
          ((rowCombFn O.pH_fn O.nH_fn O.bpH_fn O.bnH_fn row i).2 : ℤ))| := by
      rw [abs_mul, abs_of_nonneg hS0]
    rw [habs, abs_le]
    constructor <;> linarith
theorem orbitBand_sound {T : RefTier} (BW : BandWeights T) (S : ℕ) (O : OrbitData T)
    (rows : List (List ℤ)) (thetaRows : List (List ℕ))
    (ok : orbitBandOK BW S O rows thetaRows = true) :
    OrbitEnvSound BW S O rows thetaRows := by
  unfold orbitBandOK at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨hlen_eq, hall⟩ := ok
  refine ⟨hlen_eq, fun r hr => ?_⟩
  obtain ⟨⟨hths, hrow_len⟩, hrow_ok⟩ := hall r (List.mem_range.mpr hr)
  exact ⟨hrow_len, orbitRow_sound BW S O hths hrow_len hrow_ok⟩
private theorem list_getD_mem_aux {α : Type*} [Inhabited α] : ∀ (l : List α) (idx : ℕ),
    idx < l.length → l.getD idx default ∈ l
  | [], _, h => by simp at h
  | x :: _, 0, _ => by simp [List.getD]
  | _ :: xs, idx + 1, h => by
    simp only [List.getD, List.getElem?_cons_succ]
    exact List.mem_cons_of_mem _ (list_getD_mem_aux xs idx (by simp at h; omega))
theorem orbitBandUniform_sound {T : RefTier} (BW : BandWeights T) (S : ℕ) (O : OrbitData T)
    (rows : List (List ℤ)) (thetas : List ℕ)
    (ok : orbitBandUniformOK BW S O rows thetas = true) :
    OrbitEnvSound BW S O rows (List.replicate rows.length thetas) := by
  unfold orbitBandUniformOK at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨hths, hall⟩ := ok
  refine ⟨(List.length_replicate ..).symm, fun r hr => ?_⟩
  have hrep : (List.replicate rows.length thetas).getD r [] = thetas := by
    simp [List.getD, hr]
  have hmem : rows.getD r [] ∈ rows := list_getD_mem_aux rows r hr
  obtain ⟨hrow_len, hrow_ok⟩ := hall (rows.getD r []) hmem
  dsimp only
  rw [hrep]
  exact ⟨hrow_len, orbitRow_sound BW S O hths hrow_len hrow_ok⟩
def principalModOK {T : RefTier} (BW : BandWeights T) (P0 : PrincipalData T)
    (S nCells q Dlong : ℕ) (slackBands : List ℕ) : Bool :=
  let phiQ := q.totient
  let pen := Task4791Analytic.resPenNum q
  let halfCap := 1 <<< (T.nodeW - 1)
  let maxSl := listMax slackBands
  let loLhsCap := S * (T.phiLoPosCap phiQ pen Dlong + 2 * P0.cap) + maxSl * BW.maxW
  let loRhsCap := S * (2 * P0.cap + T.phiLoNegCap phiQ)
  let hiLhsCap := S * (2 * P0.cap + T.phiHiNegCap phiQ Dlong) + maxSl * BW.maxW
  let hiRhsCap := S * (T.phiHiPosCap phiQ + 2 * P0.cap)
  if decide (nCells ≤ T.cellCount ∧ slackBands.length = BW.lens.length ∧
      T.u420RCap < 2 ^ T.nodeW ∧ T.l420RCap < 2 ^ T.nodeW ∧ T.netBudgetCap < 2 ^ T.nodeW ∧
      T.sqrtUnitCap < 2 ^ T.nodeW ∧ T.centerCap < 2 ^ T.nodeW ∧ T.nzLogCap < 2 ^ T.nodeW ∧
      T.log14Cap < 2 ^ T.nodeW ∧ maxSl * BW.maxW < 2 ^ T.nodeW ∧
      loLhsCap < halfCap ∧ loRhsCap < halfCap ∧ hiLhsCap < halfCap ∧ hiRhsCap < halfCap) then
    let m := (1 <<< (T.nodeW * nCells)) - 1
    let slW := stitchBands T.nodeW BW.lens BW.wbs slackBands
    let loPos := T.phiLoPosW nCells phiQ pen Dlong
    let loNeg := T.phiLoNegW nCells phiQ
    let hiPos := T.phiHiPosW nCells phiQ
    let hiNeg := T.phiHiNegW nCells phiQ Dlong
    let pL0 := P0.pL &&& m
    let nL0 := P0.nL &&& m
    let bpL0 := P0.bpL &&& m
    let bnL0 := P0.bnL &&& m
    let pH0 := (P0.pH >>> T.nodeW) &&& m
    let nH0 := (P0.nH >>> T.nodeW) &&& m
    let bpH0 := (P0.bpH >>> T.nodeW) &&& m
    let bnH0 := (P0.bnH >>> T.nodeW) &&& m
    allLe T.nodeW nCells (S * (loPos + nL0 + bpL0) + (slW &&& m)) (S * (pL0 + bnL0 + loNeg)) &&
    allLe T.nodeW nCells (S * (pH0 + bnH0 + hiNeg) + ((slW >>> T.nodeW) &&& m)) (S * (hiPos + nH0 + bpH0))
  else false
theorem principalMod_sound {T : RefTier} (BW : BandWeights T) (P0 : PrincipalData T)
    {S nCells q Dlong : ℕ} {slackBands : List ℕ}
    (ok : principalModOK BW P0 S nCells q Dlong slackBands = true) :
    nCells ≤ T.cellCount ∧
    ∀ i < nCells,
      (S : ℤ) * ((T.phiLoPosFn q.totient (Task4791Analytic.resPenNum q) Dlong i : ℤ) -
          (T.phiLoNegFn q.totient i : ℤ)) +
        (slackBands.getD (bandOf BW.lens i) 0 : ℤ) * (BW.W i : ℤ) ≤
      (S : ℤ) * ((P0.pL_fn i : ℤ) - (P0.nL_fn i : ℤ) - ((P0.bpL_fn i : ℤ) - (P0.bnL_fn i : ℤ))) ∧
      (S : ℤ) * ((P0.pH_fn (i + 1) : ℤ) - (P0.nH_fn (i + 1) : ℤ) -
          ((P0.bpH_fn (i + 1) : ℤ) - (P0.bnH_fn (i + 1) : ℤ))) +
        (slackBands.getD (bandOf BW.lens (i + 1)) 0 : ℤ) * (BW.W (i + 1) : ℤ) ≤
      (S : ℤ) * ((T.phiHiPosFn q.totient i : ℤ) - (T.phiHiNegFn q.totient Dlong i : ℤ)) := by
  have hw0 : 0 < T.nodeW := by have := T.hnodeW; omega
  unfold principalModOK at ok
  dsimp only at ok
  split_ifs at ok with hcond
  simp only [decide_eq_true_eq, Nat.one_shiftLeft] at hcond
  obtain ⟨hnC, hslLen, hcu, hcl, hcnet, hcsq, hccen, hcnz, hc14, hcsW,
    hloL, hloR, hhiL, hhiR⟩ := hcond
  simp only [Bool.and_eq_true] at ok
  obtain ⟨hlo_ok, hhi_ok⟩ := ok
  have hnc1 : nCells ≤ T.nodeCount := by unfold RefTier.nodeCount; omega
  have hnc2 : nCells + 1 ≤ T.nodeCount := by unfold RefTier.nodeCount; omega
  have hslW : stitchBands T.nodeW BW.lens BW.wbs slackBands =
      packed T.nodeW T.nodeCount (fun i => slackBands.getD (bandOf BW.lens i) 0 * BW.W i) :=
    BW.stitch_eq hslLen
  have fsl : Fits T.nodeW T.nodeCount (fun i => slackBands.getD (bandOf BW.lens i) 0 * BW.W i) :=
    fun i hi => (Nat.mul_le_mul (le_listMax slackBands _) (BW.hW_le i hi)).trans_lt hcsW
  have fu : Fits T.nodeW T.cellCount (fun i => 420 * (T.R : ℕ) * T.node (i + 1)) :=
    fun i hi => (T.u420R_le i hi).trans_lt hcu
  have fl : Fits T.nodeW T.cellCount (fun i => 420 * (T.R : ℕ) * T.node i) :=
    fun i hi => (T.l420R_le i hi).trans_lt hcl
  have fnet : Fits T.nodeW T.cellCount T.netBudgetLo := fun i hi => (T.netBudget_le i hi).trans_lt hcnet
  have fsq : Fits T.nodeW T.cellCount T.sqrtUnitHi := fun i hi => (T.sqrtUnit_le i hi).trans_lt hcsq
  have fcLo : Fits T.nodeW T.cellCount T.centerLo := fun i hi => (T.centerLo_le i hi).trans_lt hccen
  have fcHi : Fits T.nodeW T.cellCount T.centerHi := fun i hi => (T.centerHi_le i hi).trans_lt hccen
  have fnzLo : Fits T.nodeW T.cellCount T.nzLogLo := fun i hi => (T.nzLogLo_le i hi).trans_lt hcnz
  have fnzHi : Fits T.nodeW T.cellCount T.nzLogHi := fun i hi => (T.nzLogHi_le i hi).trans_lt hcnz
  have f14 : Fits T.nodeW T.cellCount T.log14Hi := fun i hi => (T.log14_le i hi).trans_lt hc14
  have fpL0 : Fits T.nodeW T.nodeCount P0.pL_fn := fun i hi => (P0.pL_le i hi).trans_lt P0.hcap_lt
  have fnL0 : Fits T.nodeW T.nodeCount P0.nL_fn := fun i hi => (P0.nL_le i hi).trans_lt P0.hcap_lt
  have fbpL0 : Fits T.nodeW T.nodeCount P0.bpL_fn := fun i hi => (P0.bpL_le i hi).trans_lt P0.hcap_lt
  have fbnL0 : Fits T.nodeW T.nodeCount P0.bnL_fn := fun i hi => (P0.bnL_le i hi).trans_lt P0.hcap_lt
  have fpH0 : Fits T.nodeW T.nodeCount P0.pH_fn := fun i hi => (P0.pH_le i hi).trans_lt P0.hcap_lt
  have fnH0 : Fits T.nodeW T.nodeCount P0.nH_fn := fun i hi => (P0.nH_le i hi).trans_lt P0.hcap_lt
  have fbpH0 : Fits T.nodeW T.nodeCount P0.bpH_fn := fun i hi => (P0.bpH_le i hi).trans_lt P0.hcap_lt
  have fbnH0 : Fits T.nodeW T.nodeCount P0.bnH_fn := fun i hi => (P0.bnH_le i hi).trans_lt P0.hcap_lt
  have hloPos : T.phiLoPosW nCells q.totient (Task4791Analytic.resPenNum q) Dlong =
      packed T.nodeW nCells (T.phiLoPosFn q.totient (Task4791Analytic.resPenNum q) Dlong) := by
    unfold RefTier.phiLoPosW RefTier.phiLoPosFn; dsimp only
    rw [T.u420RW_eq, T.sqrtUnitHiW_eq, T.nzLogLoW_eq,
      packed_and_prefix hw0 hnC _ fu, packed_and_prefix hw0 hnC _ fsq, packed_and_prefix hw0 hnC _ fnzLo,
      scale_pack, scale_pack, pack_add, pack_add]
  have hloNeg : T.phiLoNegW nCells q.totient = packed T.nodeW nCells (T.phiLoNegFn q.totient) := by
    unfold RefTier.phiLoNegW RefTier.phiLoNegFn; dsimp only
    rw [T.netBudgetLoW_eq, T.centerLoW_eq,
      packed_and_prefix hw0 hnC _ fnet, packed_and_prefix hw0 hnC _ fcLo, scale_pack, pack_add]
  have hhiPos : T.phiHiPosW nCells q.totient = packed T.nodeW nCells (T.phiHiPosFn q.totient) := by
    unfold RefTier.phiHiPosW RefTier.phiHiPosFn; dsimp only
    rw [T.l420RW_eq, T.netBudgetLoW_eq,
      packed_and_prefix hw0 hnC _ fl, packed_and_prefix hw0 hnC _ fnet, scale_pack, pack_add]
  have hhiNeg : T.phiHiNegW nCells q.totient Dlong = packed T.nodeW nCells (T.phiHiNegFn q.totient Dlong) := by
    unfold RefTier.phiHiNegW RefTier.phiHiNegFn; dsimp only
    rw [T.sqrtUnitHiW_eq, T.centerHiW_eq, T.nzLogHiW_eq, T.log14HiW_eq,
      packed_and_prefix hw0 hnC _ fsq, packed_and_prefix hw0 hnC _ fcHi,
      packed_and_prefix hw0 hnC _ fnzHi, packed_and_prefix hw0 hnC _ f14,
      scale_pack, scale_pack, scale_pack, pack_add, pack_add, pack_add]
  rw [hloPos, hloNeg, P0.pL_eq, P0.nL_eq, P0.bpL_eq, P0.bnL_eq, hslW,
    packed_and_prefix hw0 hnc1 _ fpL0, packed_and_prefix hw0 hnc1 _ fnL0,
    packed_and_prefix hw0 hnc1 _ fbpL0, packed_and_prefix hw0 hnc1 _ fbnL0,
    packed_and_prefix hw0 hnc1 _ fsl,
    pack_add, pack_add, scale_pack, pack_add, pack_add, pack_add, scale_pack] at hlo_ok
  rw [hhiPos, hhiNeg, P0.pH_eq, P0.nH_eq, P0.bpH_eq, P0.bnH_eq, hslW,
    packed_shr_one_and hw0 hnc2 _ fpH0, packed_shr_one_and hw0 hnc2 _ fnH0,
    packed_shr_one_and hw0 hnc2 _ fbpH0, packed_shr_one_and hw0 hnc2 _ fbnH0,
    packed_shr_one_and hw0 hnc2 _ fsl,
    pack_add, pack_add, scale_pack, pack_add, pack_add, pack_add, scale_pack] at hhi_ok
  have hphiLoPos_le : ∀ i < nCells,
      T.phiLoPosFn q.totient (Task4791Analytic.resPenNum q) Dlong i ≤
        T.phiLoPosCap q.totient (Task4791Analytic.resPenNum q) Dlong := fun i hi => by
    unfold RefTier.phiLoPosFn RefTier.phiLoPosCap
    have h1 := T.u420R_le i (hi.trans_le hnC)
    have h2 := Nat.mul_le_mul_left (q.totient * (1386295 + Task4791Analytic.resPenNum q)) (T.sqrtUnit_le i (hi.trans_le hnC))
    have h3 := Nat.mul_le_mul_left (q.totient * Dlong) (T.nzLogLo_le i (hi.trans_le hnC))
    omega
  have hphiLoNeg_le : ∀ i < nCells, T.phiLoNegFn q.totient i ≤ T.phiLoNegCap q.totient := fun i hi => by
    unfold RefTier.phiLoNegFn RefTier.phiLoNegCap
    have h1 := Nat.mul_le_mul_left q.totient (T.netBudget_le i (hi.trans_le hnC))
    have h2 := T.centerLo_le i (hi.trans_le hnC)
    omega
  have hphiHiPos_le : ∀ i < nCells, T.phiHiPosFn q.totient i ≤ T.phiHiPosCap q.totient := fun i hi => by
    unfold RefTier.phiHiPosFn RefTier.phiHiPosCap
    have h1 := T.l420R_le i (hi.trans_le hnC)
    have h2 := Nat.mul_le_mul_left q.totient (T.netBudget_le i (hi.trans_le hnC))
    omega
  have hphiHiNeg_le : ∀ i < nCells, T.phiHiNegFn q.totient Dlong i ≤ T.phiHiNegCap q.totient Dlong := fun i hi => by
    unfold RefTier.phiHiNegFn RefTier.phiHiNegCap
    have h1 := Nat.mul_le_mul_left (q.totient * 1386295) (T.sqrtUnit_le i (hi.trans_le hnC))
    have h2 := T.centerHi_le i (hi.trans_le hnC)
    have h3 := Nat.mul_le_mul_left (q.totient * Dlong) (T.nzLogHi_le i (hi.trans_le hnC))
    have h4 := Nat.mul_le_mul_left q.totient (T.log14_le i (hi.trans_le hnC))
    omega
  refine ⟨hnC, fun i hi => ?_⟩
  have hl := of_allLe T.hnodeW
    (fun j hj => by
      have a := hphiLoPos_le j hj
      have b := P0.nL_le j (hj.trans_le hnc1)
      have c := P0.bpL_le j (hj.trans_le hnc1)
      have d := Nat.mul_le_mul (le_listMax slackBands (bandOf BW.lens j)) (BW.hW_le j (hj.trans_le hnc1))
      have e := Nat.mul_le_mul_left S (show T.phiLoPosFn q.totient (Task4791Analytic.resPenNum q) Dlong j +
        P0.nL_fn j + P0.bpL_fn j ≤
        T.phiLoPosCap q.totient (Task4791Analytic.resPenNum q) Dlong + 2 * P0.cap by omega)
      omega)
    (fun j hj => by
      have a := P0.pL_le j (hj.trans_le hnc1)
      have b := P0.bnL_le j (hj.trans_le hnc1)
      have c := hphiLoNeg_le j hj
      have e := Nat.mul_le_mul_left S (show P0.pL_fn j + P0.bnL_fn j + T.phiLoNegFn q.totient j ≤
        2 * P0.cap + T.phiLoNegCap q.totient by omega)
      omega)
    hlo_ok hi
  have hh := of_allLe T.hnodeW
    (fun j hj => by
      have a := P0.pH_le (j + 1) (by omega)
      have b := P0.bnH_le (j + 1) (by omega)
      have c := hphiHiNeg_le j hj
      have d := Nat.mul_le_mul (le_listMax slackBands (bandOf BW.lens (j + 1))) (BW.hW_le (j + 1) (by omega))
      have e := Nat.mul_le_mul_left S (show P0.pH_fn (j + 1) + P0.bnH_fn (j + 1) +
        T.phiHiNegFn q.totient Dlong j ≤
        2 * P0.cap + T.phiHiNegCap q.totient Dlong by omega)
      omega)
    (fun j hj => by
      have a := hphiHiPos_le j hj
      have b := P0.nH_le (j + 1) (by omega)
      have c := P0.bpH_le (j + 1) (by omega)
      have e := Nat.mul_le_mul_left S (show T.phiHiPosFn q.totient j + P0.nH_fn (j + 1) +
        P0.bpH_fn (j + 1) ≤
        T.phiHiPosCap q.totient + 2 * P0.cap by omega)
      omega)
    hhi_ok hi
  have hlZ : (S : ℤ) * ((T.phiLoPosFn q.totient (Task4791Analytic.resPenNum q) Dlong i : ℤ) +
      (P0.nL_fn i : ℤ) + (P0.bpL_fn i : ℤ)) +
      (slackBands.getD (bandOf BW.lens i) 0 : ℤ) * (BW.W i : ℤ) ≤
      (S : ℤ) * ((P0.pL_fn i : ℤ) + (P0.bnL_fn i : ℤ) + (T.phiLoNegFn q.totient i : ℤ)) := by
    exact_mod_cast hl
  have hhZ : (S : ℤ) * ((P0.pH_fn (i + 1) : ℤ) + (P0.bnH_fn (i + 1) : ℤ) +
      (T.phiHiNegFn q.totient Dlong i : ℤ)) +
      (slackBands.getD (bandOf BW.lens (i + 1)) 0 : ℤ) * (BW.W (i + 1) : ℤ) ≤
      (S : ℤ) * ((T.phiHiPosFn q.totient i : ℤ) + (P0.nH_fn (i + 1) : ℤ) + (P0.bpH_fn (i + 1) : ℤ)) := by
    exact_mod_cast hh
  constructor <;> linarith
structure ModOrbitEntry (T : RefTier) (BW : BandWeights T) (S : ℕ) (q : ℕ) where
  O : OrbitData T
  hfq : O.f ∣ q
  rows : List (List ℤ)
  thetaRows : List (List ℕ)
  env : OrbitEnvSound BW S O rows thetaRows
  pick : ℕ → ℕ × Bool
  pick_lt : ∀ a < q, a.Coprime q → (pick a).1 < rows.length
def orthoEnvOK {T : RefTier} {BW : BandWeights T} {S q : ℕ}
    (entries : List (ModOrbitEntry T BW S q)) : Bool :=
  let cop := (List.range q).filter (fun a => decide (a.Coprime q))
  cop.all fun a =>
    cop.all fun c =>
      let tot : ℤ := 1 + (entries.map fun E =>
        let p := E.pick a
        let w := traceWeightList E.O.S E.O.f E.O.ind (E.rows.getD p.1 []) c
        if p.2 then -w else w).sum
      decide (tot = if a = c then (q.totient : ℤ) else 0)
def bandBudgetOK {T : RefTier} {BW : BandWeights T} {S q : ℕ}
    (nBands : ℕ) (entries : List (ModOrbitEntry T BW S q)) (slackBands : List ℕ) : Bool :=
  let cop := (List.range q).filter (fun a => decide (a.Coprime q))
  cop.all fun a =>
    (List.range nBands).all fun b =>
      decide ((entries.map fun E => (E.thetaRows.getD (E.pick a).1 []).getD b 0).sum ≤
        slackBands.getD b 0)
private theorem bandOf_lt : ∀ (lens : List ℕ) (i : ℕ), i < lens.sum → bandOf lens i < lens.length
  | [], i, hi => by simp at hi
  | len :: lens, i, hi => by
    unfold bandOf
    by_cases hlt : i < len
    · simp [hlt]
    · simp only [hlt, ite_false, List.length_cons]
      have hrec := bandOf_lt lens (i - len) (by simp at hi; omega)
      omega
private theorem list_sum_finset_sum_Z {α β : Type*} (l : List α) (s : Finset β) (f : α → β → ℤ) :
    (l.map (fun x => ∑ c ∈ s, f x c)).sum = ∑ c ∈ s, (l.map (fun x => f x c)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
private theorem list_abs_sum_le_Z {α : Type*} (l : List α) (f : α → ℤ) :
    |(l.map f).sum| ≤ (l.map (fun x => |f x|)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)
private theorem list_sum_le_sum_Z {α : Type*} (l : List α) (f g : α → ℤ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
private theorem list_sum_mul_Z {α : Type*} (l : List α) (f : α → ℤ) (c : ℤ) :
    (l.map f).sum * c = (l.map (fun x => f x * c)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]
private theorem list_mul_sum_Z {α : Type*} (c : ℤ) (l : List α) (f : α → ℤ) :
    c * (l.map f).sum = (l.map (fun x => c * f x)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]
private theorem list_sum_natCast_Z {α : Type*} (l : List α) (f : α → ℕ) :
    (((l.map f).sum : ℕ) : ℤ) = (l.map (fun x => (f x : ℤ))).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
private theorem list_getD_mem {α : Type*} [Inhabited α] : ∀ (l : List α) (idx : ℕ),
    idx < l.length → l.getD idx default ∈ l
  | [], _, h => by simp at h
  | x :: _, 0, _ => by simp [List.getD]
  | _ :: xs, idx + 1, h => by
    simp only [List.getD, List.getElem?_cons_succ]
    exact List.mem_cons_of_mem _ (list_getD_mem xs idx (by simp at h; omega))
theorem modulus_of_orbit_env_8band {T : RefTier} (BW : BandWeights T) (P0 : PrincipalData T)
    {S nCells q Dlong : ℕ} (hS : 0 < S) (hnPos : 0 < nCells)
    (hq : q ∈ Task4791Analytic.oddComps105) (hqw : q ∣ Low43.LogShort.wheel43)
    (hloNode : T.node 0 ≤ 10 ^ 12) (hhiNode : Task4791Analytic.highCut q ≤ T.node nCells)
    {E E0 : ℝ} (den : Low43.Density.ErrorBound q Low43.LogShort.wheel43 (rho43 q) E)
    (hE : 0 ≤ E) (ep : Low43.SharpLong.AtEndpoint q Low43.LogShort.wheel43 (rho43 q) T.B E0)
    (hE0 : 0 ≤ E0) (hD : 4 * E + 3 * E0 ≤ 3 * (Dlong : ℝ))
    (slackBands : List ℕ)
    (hPrin : principalModOK BW P0 S nCells q Dlong slackBands = true)
    (entries : List (ModOrbitEntry T BW S q))
    (hOrtho : orthoEnvOK entries = true)
    (hBud : bandBudgetOK BW.lens.length entries slackBands = true) :
    LowBandPsiOK q := by
  have hq_pos : 0 < q := by
    have : 9 ≤ q := by
      simp only [Task4791Analytic.oddComps105, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    omega
  obtain ⟨hnC, hP⟩ := principalMod_sound BW P0 hPrin
  have hS_posZ : (0 : ℤ) < S := Nat.cast_pos.mpr hS
  have hS_nnZ : (0 : ℤ) ≤ S := hS_posZ.le
  have hOrtho' : ∀ a < q, a.Coprime q → ∀ c < q, c.Coprime q →
      (1 : ℤ) + (entries.map fun E =>
        let p := E.pick a
        let w := traceWeight E.O.S E.O.f E.O.ind (E.rows.getD p.1 []) c
        if p.2 then -w else w).sum = if a = c then (q.totient : ℤ) else 0 := by
    intro a ha hca c hc hcc
    unfold orthoEnvOK at hOrtho
    have ha_mem : a ∈ (List.range q).filter (fun x => decide (x.Coprime q)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr ha, decide_eq_true hca⟩
    have hc_mem : c ∈ (List.range q).filter (fun x => decide (x.Coprime q)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hc, decide_eq_true hcc⟩
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hOrtho a ha_mem) c hc_mem
    have h2 := of_decide_eq_true h1
    rw [← h2]
    congr 1
    congr 1
    refine List.map_congr_left fun E _ => ?_
    have hlen := (E.env.2 (E.pick a).1 (E.pick_lt a ha hca)).1
    dsimp only
    rw [traceWeightList_eq E.O.S E.O.f E.O.ind hlen c]
  have hBud' : ∀ a < q, a.Coprime q → ∀ b < BW.lens.length,
      (entries.map fun E => (E.thetaRows.getD (E.pick a).1 []).getD b 0).sum ≤ slackBands.getD b 0 := by
    intro a ha hca b hb
    unfold bandBudgetOK at hBud
    have ha_mem : a ∈ (List.range q).filter (fun x => decide (x.Coprime q)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr ha, decide_eq_true hca⟩
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hBud a ha_mem) b (List.mem_range.mpr hb))
  intro a ha hca x hxLo hxHi
  apply low_of_cells_psi hnPos (hloNode.trans hxLo) (hxHi.trans hhiNode)
  intro i hi
  have hi_nc : i < T.nodeCount := by unfold RefTier.nodeCount; omega
  have hi1_nc : i + 1 < T.nodeCount := by unfold RefTier.nodeCount; omega
  have hcell_lt : i < T.cellCount := hi.trans_le hnC
  let copF := (range q).filter (fun c => c.Coprime q)
  have ha_in : a ∈ copF := mem_filter.mpr ⟨mem_range.mpr ha, hca⟩
  have hreconLo : (q.totient : ℤ) * shortLo420 q T.B T.bin a (T.J i) =
      ((P0.pL_fn i : ℤ) - (P0.nL_fn i : ℤ) - ((P0.bpL_fn i : ℤ) - (P0.bnL_fn i : ℤ))) +
      (entries.map fun E =>
        let p := E.pick a
        let row := E.rows.getD p.1 []
        let val : ℤ := ((rowCombFn E.O.pL_fn E.O.nL_fn E.O.bpL_fn E.O.bnL_fn row i).1 : ℤ) -
                       ((rowCombFn E.O.pL_fn E.O.nL_fn E.O.bpL_fn E.O.bnL_fn row i).2 : ℤ)
        if p.2 then -val else val).sum := by
    rw [← P0.sum_lo hq_pos hqw hi_nc]
    have hterms : (entries.map fun E =>
        let p := E.pick a
        let row := E.rows.getD p.1 []
        let val : ℤ := ((rowCombFn E.O.pL_fn E.O.nL_fn E.O.bpL_fn E.O.bnL_fn row i).1 : ℤ) -
                       ((rowCombFn E.O.pL_fn E.O.nL_fn E.O.bpL_fn E.O.bnL_fn row i).2 : ℤ)
        if p.2 then -val else val) =
      entries.map fun E => ∑ c ∈ copF,
        (let p := E.pick a
         let w := traceWeight E.O.S E.O.f E.O.ind (E.rows.getD p.1 []) c
         if p.2 then -w else w) * shortLo420 q T.B T.bin c (T.J i) := by
      refine List.map_congr_left fun E _ => ?_
      have hlen := (E.env.2 (E.pick a).1 (E.pick_lt a ha hca)).1
      have htr := E.O.trace_lo hq_pos E.hfq hqw hlen hi_nc
      dsimp only
      rw [htr]
      cases hf : (E.pick a).2
      · simp only [Bool.false_eq_true, ite_false, copF]
      · simp only [ite_true, ← Finset.sum_neg_distrib, copF]
        refine Finset.sum_congr rfl fun c _ => by ring
    rw [hterms, list_sum_finset_sum_Z, ← Finset.sum_add_distrib]
    have hcomb : ∑ c ∈ copF,
        (shortLo420 q T.B T.bin c (T.J i) +
          (entries.map fun E => (if (E.pick a).2 then -(traceWeight E.O.S E.O.f E.O.ind (E.rows.getD (E.pick a).1 []) c)
            else traceWeight E.O.S E.O.f E.O.ind (E.rows.getD (E.pick a).1 []) c) *
            shortLo420 q T.B T.bin c (T.J i)).sum) =
        ∑ c ∈ copF, (if a = c then (q.totient : ℤ) else 0) * shortLo420 q T.B T.bin c (T.J i) := by
      refine Finset.sum_congr rfl fun c hc => ?_
      obtain ⟨hcr, hcc⟩ := mem_filter.mp hc
      rw [← hOrtho' a ha hca c (mem_range.mp hcr) hcc, ← list_sum_mul_Z]
      ring
    rw [hcomb, Finset.sum_eq_single a]
    · simp
    · intro c _ hne; simp [Ne.symm hne]
    · intro h; exact absurd ha_in h
  have hreconHi : (q.totient : ℤ) * shortHi420 q T.B T.bin a (T.J (i + 1)) =
      ((P0.pH_fn (i + 1) : ℤ) - (P0.nH_fn (i + 1) : ℤ) -
        ((P0.bpH_fn (i + 1) : ℤ) - (P0.bnH_fn (i + 1) : ℤ))) +
      (entries.map fun E =>
        let p := E.pick a
        let row := E.rows.getD p.1 []
        let val : ℤ := ((rowCombFn E.O.pH_fn E.O.nH_fn E.O.bpH_fn E.O.bnH_fn row (i + 1)).1 : ℤ) -
                       ((rowCombFn E.O.pH_fn E.O.nH_fn E.O.bpH_fn E.O.bnH_fn row (i + 1)).2 : ℤ)
        if p.2 then -val else val).sum := by
    rw [← P0.sum_hi hq_pos hqw hi1_nc]
    have hterms : (entries.map fun E =>
        let p := E.pick a
        let row := E.rows.getD p.1 []
        let val : ℤ := ((rowCombFn E.O.pH_fn E.O.nH_fn E.O.bpH_fn E.O.bnH_fn row (i + 1)).1 : ℤ) -
                       ((rowCombFn E.O.pH_fn E.O.nH_fn E.O.bpH_fn E.O.bnH_fn row (i + 1)).2 : ℤ)
        if p.2 then -val else val) =
      entries.map fun E => ∑ c ∈ copF,
        (let p := E.pick a
         let w := traceWeight E.O.S E.O.f E.O.ind (E.rows.getD p.1 []) c
         if p.2 then -w else w) * shortHi420 q T.B T.bin c (T.J (i + 1)) := by
      refine List.map_congr_left fun E _ => ?_
      have hlen := (E.env.2 (E.pick a).1 (E.pick_lt a ha hca)).1
      have htr := E.O.trace_hi hq_pos E.hfq hqw hlen hi1_nc
      dsimp only
      rw [htr]
      cases hf : (E.pick a).2
      · simp only [Bool.false_eq_true, ite_false, copF]
      · simp only [ite_true, ← Finset.sum_neg_distrib, copF]
        refine Finset.sum_congr rfl fun c _ => by ring
    rw [hterms, list_sum_finset_sum_Z, ← Finset.sum_add_distrib]
    have hcomb : ∑ c ∈ copF,
        (shortHi420 q T.B T.bin c (T.J (i + 1)) +
          (entries.map fun E => (if (E.pick a).2 then -(traceWeight E.O.S E.O.f E.O.ind (E.rows.getD (E.pick a).1 []) c)
            else traceWeight E.O.S E.O.f E.O.ind (E.rows.getD (E.pick a).1 []) c) *
            shortHi420 q T.B T.bin c (T.J (i + 1))).sum) =
        ∑ c ∈ copF, (if a = c then (q.totient : ℤ) else 0) * shortHi420 q T.B T.bin c (T.J (i + 1)) := by
      refine Finset.sum_congr rfl fun c hc => ?_
      obtain ⟨hcr, hcc⟩ := mem_filter.mp hc
      rw [← hOrtho' a ha hca c (mem_range.mp hcr) hcc, ← list_sum_mul_Z]
      ring
    rw [hcomb, Finset.sum_eq_single a]
    · simp
    · intro c _ hne; simp [Ne.symm hne]
    · intro h; exact absurd ha_in h
  have hTailLo : |(S : ℤ) * (entries.map fun E =>
      let p := E.pick a
      let row := E.rows.getD p.1 []
      let val : ℤ := ((rowCombFn E.O.pL_fn E.O.nL_fn E.O.bpL_fn E.O.bnL_fn row i).1 : ℤ) -
                     ((rowCombFn E.O.pL_fn E.O.nL_fn E.O.bpL_fn E.O.bnL_fn row i).2 : ℤ)
      if p.2 then -val else val).sum| ≤
      (slackBands.getD (bandOf BW.lens i) 0 : ℤ) * (BW.W i : ℤ) := by
    rw [abs_mul, abs_of_nonneg hS_nnZ]
    calc
      (S : ℤ) * |_| ≤ (S : ℤ) * (entries.map fun E =>
          |let p := E.pick a; let row := E.rows.getD p.1 []
           let val : ℤ := ((rowCombFn E.O.pL_fn E.O.nL_fn E.O.bpL_fn E.O.bnL_fn row i).1 : ℤ) -
                          ((rowCombFn E.O.pL_fn E.O.nL_fn E.O.bpL_fn E.O.bnL_fn row i).2 : ℤ)
           if p.2 then -val else val|).sum :=
        mul_le_mul_of_nonneg_left (list_abs_sum_le_Z _ _) hS_nnZ
      _ = (entries.map fun E =>
          (S : ℤ) * |((rowCombFn E.O.pL_fn E.O.nL_fn E.O.bpL_fn E.O.bnL_fn (E.rows.getD (E.pick a).1 []) i).1 : ℤ) -
            ((rowCombFn E.O.pL_fn E.O.nL_fn E.O.bpL_fn E.O.bnL_fn (E.rows.getD (E.pick a).1 []) i).2 : ℤ)|).sum := by
        rw [list_mul_sum_Z]
        congr 1
        refine List.map_congr_left fun E _ => ?_
        dsimp only
        cases hf : (E.pick a).2
        · simp only [Bool.false_eq_true, ite_false]
        · simp only [ite_true, abs_neg]
      _ ≤ (entries.map fun E => ((E.thetaRows.getD (E.pick a).1 []).getD (bandOf BW.lens i) 0 : ℤ) * (BW.W i : ℤ)).sum := by
        refine list_sum_le_sum_Z _ _ _ fun E _ => ?_
        exact ((E.env.2 (E.pick a).1 (E.pick_lt a ha hca)).2 i hi_nc).1
      _ = (((entries.map fun E => (E.thetaRows.getD (E.pick a).1 []).getD (bandOf BW.lens i) 0).sum : ℕ) : ℤ) * (BW.W i : ℤ) := by
        rw [list_sum_natCast_Z, list_sum_mul_Z]
      _ ≤ (slackBands.getD (bandOf BW.lens i) 0 : ℤ) * (BW.W i : ℤ) := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact_mod_cast hBud' a ha hca (bandOf BW.lens i) (bandOf_lt BW.lens i (BW.hlen_sum ▸ hi_nc))
  have hTailHi : |(S : ℤ) * (entries.map fun E =>
      let p := E.pick a
      let row := E.rows.getD p.1 []
      let val : ℤ := ((rowCombFn E.O.pH_fn E.O.nH_fn E.O.bpH_fn E.O.bnH_fn row (i + 1)).1 : ℤ) -
                     ((rowCombFn E.O.pH_fn E.O.nH_fn E.O.bpH_fn E.O.bnH_fn row (i + 1)).2 : ℤ)
      if p.2 then -val else val).sum| ≤
      (slackBands.getD (bandOf BW.lens (i + 1)) 0 : ℤ) * (BW.W (i + 1) : ℤ) := by
    rw [abs_mul, abs_of_nonneg hS_nnZ]
    calc
      (S : ℤ) * |_| ≤ (S : ℤ) * (entries.map fun E =>
          |let p := E.pick a; let row := E.rows.getD p.1 []
           let val : ℤ := ((rowCombFn E.O.pH_fn E.O.nH_fn E.O.bpH_fn E.O.bnH_fn row (i + 1)).1 : ℤ) -
                          ((rowCombFn E.O.pH_fn E.O.nH_fn E.O.bpH_fn E.O.bnH_fn row (i + 1)).2 : ℤ)
           if p.2 then -val else val|).sum :=
        mul_le_mul_of_nonneg_left (list_abs_sum_le_Z _ _) hS_nnZ
      _ = (entries.map fun E =>
          (S : ℤ) * |((rowCombFn E.O.pH_fn E.O.nH_fn E.O.bpH_fn E.O.bnH_fn (E.rows.getD (E.pick a).1 []) (i + 1)).1 : ℤ) -
            ((rowCombFn E.O.pH_fn E.O.nH_fn E.O.bpH_fn E.O.bnH_fn (E.rows.getD (E.pick a).1 []) (i + 1)).2 : ℤ)|).sum := by
        rw [list_mul_sum_Z]
        congr 1
        refine List.map_congr_left fun E _ => ?_
        dsimp only
        cases hf : (E.pick a).2
        · simp only [Bool.false_eq_true, ite_false]
        · simp only [ite_true, abs_neg]
      _ ≤ (entries.map fun E => ((E.thetaRows.getD (E.pick a).1 []).getD (bandOf BW.lens (i + 1)) 0 : ℤ) * (BW.W (i + 1) : ℤ)).sum := by
        refine list_sum_le_sum_Z _ _ _ fun E _ => ?_
        exact ((E.env.2 (E.pick a).1 (E.pick_lt a ha hca)).2 (i + 1) hi1_nc).2
      _ = (((entries.map fun E => (E.thetaRows.getD (E.pick a).1 []).getD (bandOf BW.lens (i + 1)) 0).sum : ℕ) : ℤ) * (BW.W (i + 1) : ℤ) := by
        rw [list_sum_natCast_Z, list_sum_mul_Z]
      _ ≤ (slackBands.getD (bandOf BW.lens (i + 1)) 0 : ℤ) * (BW.W (i + 1) : ℤ) := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact_mod_cast hBud' a ha hca (bandOf BW.lens (i + 1)) (bandOf_lt BW.lens (i + 1) (BW.hlen_sum ▸ hi1_nc))
  obtain ⟨hPlo, hPhi⟩ := hP i hi
  have hloInt : (T.phiLoPosFn q.totient (Task4791Analytic.resPenNum q) Dlong i : ℤ) -
      (T.phiLoNegFn q.totient i : ℤ) ≤ (q.totient : ℤ) * shortLo420 q T.B T.bin a (T.J i) := by
    apply le_of_mul_le_mul_left _ hS_posZ
    have hneg := neg_abs_le ((S : ℤ) * (entries.map fun E =>
      let p := E.pick a; let row := E.rows.getD p.1 []
      let val : ℤ := ((rowCombFn E.O.pL_fn E.O.nL_fn E.O.bpL_fn E.O.bnL_fn row i).1 : ℤ) -
                     ((rowCombFn E.O.pL_fn E.O.nL_fn E.O.bpL_fn E.O.bnL_fn row i).2 : ℤ)
      if p.2 then -val else val).sum)
    have h1 := congrArg (fun z : ℤ => (S : ℤ) * z) hreconLo
    rw [mul_add] at h1
    linarith only [hPlo, hTailLo, hneg, h1]
  have hhiInt : (q.totient : ℤ) * shortHi420 q T.B T.bin a (T.J (i + 1)) ≤
      (T.phiHiPosFn q.totient i : ℤ) - (T.phiHiNegFn q.totient Dlong i : ℤ) := by
    apply le_of_mul_le_mul_left _ hS_posZ
    have hpos := le_abs_self ((S : ℤ) * (entries.map fun E =>
      let p := E.pick a; let row := E.rows.getD p.1 []
      let val : ℤ := ((rowCombFn E.O.pH_fn E.O.nH_fn E.O.bpH_fn E.O.bnH_fn row (i + 1)).1 : ℤ) -
                     ((rowCombFn E.O.pH_fn E.O.nH_fn E.O.bpH_fn E.O.bnH_fn row (i + 1)).2 : ℤ)
      if p.2 then -val else val).sum)
    have h1 := congrArg (fun z : ℤ => (S : ℤ) * z) hreconHi
    rw [mul_add] at h1
    linarith only [hPhi, hTailHi, hpos, h1]
  exact T.cell_of_shortInt hq_pos hqw ha hca den hE ep hE0 hD hcell_lt hloInt hhiInt
structure DirectOrbitEntry (T : RefTier) (q : ℕ) where
  O : OrbitData T
  hfq : O.f ∣ q
  pick : ℕ → List ℤ × Bool
  pick_len : ∀ a < q, a.Coprime q → (pick a).1.length = O.S.d
def orthoDirectOK {T : RefTier} {q : ℕ} (entries : List (DirectOrbitEntry T q)) : Bool :=
  let cop := (List.range q).filter (fun a => decide (a.Coprime q))
  cop.all fun a =>
    cop.all fun c =>
      let tot : ℤ := 1 + (entries.map fun E =>
        let p := E.pick a
        let w := traceWeightList E.O.S E.O.f E.O.ind p.1 c
        if p.2 then -w else w).sum
      decide (tot = if a = c then (q.totient : ℤ) else 0)
def directAccumW {T : RefTier} {q : ℕ} (nCells a : ℕ) (isHi : Bool) :
    List (DirectOrbitEntry T q) → ℕ × ℕ
  | [] => (0, 0)
  | E :: rest =>
    let m := (1 <<< (T.nodeW * nCells)) - 1
    let p := E.pick a
    let c := if isHi then rowCombW E.O.pH E.O.nH E.O.bpH E.O.bnH p.1
             else rowCombW E.O.pL E.O.nL E.O.bpL E.O.bnL p.1
    let r1 := if isHi then (c.1 >>> T.nodeW) &&& m else c.1 &&& m
    let r2 := if isHi then (c.2 >>> T.nodeW) &&& m else c.2 &&& m
    let tail := directAccumW nCells a isHi rest
    if p.2 then (r2 + tail.1, r1 + tail.2) else (r1 + tail.1, r2 + tail.2)
def directAccumFn {T : RefTier} {q : ℕ} (a : ℕ) (isHi : Bool)
    (entries : List (DirectOrbitEntry T q)) (i : ℕ) : ℕ × ℕ :=
  match entries with
  | [] => (0, 0)
  | E :: rest =>
    let p := E.pick a
    let c := if isHi then rowCombFn E.O.pH_fn E.O.nH_fn E.O.bpH_fn E.O.bnH_fn p.1 (i + 1)
             else rowCombFn E.O.pL_fn E.O.nL_fn E.O.bpL_fn E.O.bnL_fn p.1 i
    let tail := directAccumFn a isHi rest i
    if p.2 then (c.2 + tail.1, c.1 + tail.2) else (c.1 + tail.1, c.2 + tail.2)
def directEntryCap {T : RefTier} {q : ℕ} (a : ℕ) (E : DirectOrbitEntry T q) : ℕ :=
  let row := (E.pick a).1
  (listL1 row + row.sum.natAbs) * E.O.cap
def directSumCap {T : RefTier} {q : ℕ} (a : ℕ) (entries : List (DirectOrbitEntry T q)) : ℕ :=
  (entries.map (directEntryCap a)).sum
private theorem directAccumW_eq {T : RefTier} {q : ℕ} (nCells a : ℕ) (isHi : Bool)
    (ha : a < q) (hca : a.Coprime q) (hnC : nCells ≤ T.cellCount)
    (entries : List (DirectOrbitEntry T q))
    (hfitE : ∀ E ∈ entries, directEntryCap a E < 2 ^ T.nodeW) :
    directAccumW nCells a isHi entries =
      (packed T.nodeW nCells (fun i => (directAccumFn a isHi entries i).1),
       packed T.nodeW nCells (fun i => (directAccumFn a isHi entries i).2)) := by
  have hw0 : 0 < T.nodeW := by have := T.hnodeW; omega
  have hnc1 : nCells ≤ T.nodeCount := by unfold RefTier.nodeCount; omega
  have hnc2 : nCells + 1 ≤ T.nodeCount := by unfold RefTier.nodeCount; omega
  induction entries with
  | nil => simp [directAccumW, directAccumFn, packed, word]
  | cons E rest ih =>
    have hE_lt := hfitE E List.mem_cons_self
    have hrest := ih (fun X hX => hfitE X (List.mem_cons_of_mem _ hX))
    have hlen := E.pick_len a ha hca
    have hcombL := rowCombW_eq (w := T.nodeW) (len := T.nodeCount)
      (E.O.len_pL.trans hlen.symm) (E.O.len_nL.trans hlen.symm)
      (fun r hr => E.O.pL_eq r (hlen ▸ hr)) (fun r hr => E.O.nL_eq r (hlen ▸ hr))
      E.O.bpL_eq E.O.bnL_eq
    have hcombH := rowCombW_eq (w := T.nodeW) (len := T.nodeCount)
      (E.O.len_pH.trans hlen.symm) (E.O.len_nH.trans hlen.symm)
      (fun r hr => E.O.pH_eq r (hlen ▸ hr)) (fun r hr => E.O.nH_eq r (hlen ▸ hr))
      E.O.bpH_eq E.O.bnH_eq
    have hfL1 : Fits T.nodeW T.nodeCount (fun i => (rowCombFn E.O.pL_fn E.O.nL_fn E.O.bpL_fn E.O.bnL_fn (E.pick a).1 i).1) :=
      fun i hi => (rowCombFn_le (fun r hr => E.O.pL_le r (hlen ▸ hr) i hi)
        (fun r hr => E.O.nL_le r (hlen ▸ hr) i hi) (E.O.bpL_le i hi) (E.O.bnL_le i hi)).1.trans_lt hE_lt
    have hfL2 : Fits T.nodeW T.nodeCount (fun i => (rowCombFn E.O.pL_fn E.O.nL_fn E.O.bpL_fn E.O.bnL_fn (E.pick a).1 i).2) :=
      fun i hi => (rowCombFn_le (fun r hr => E.O.pL_le r (hlen ▸ hr) i hi)
        (fun r hr => E.O.nL_le r (hlen ▸ hr) i hi) (E.O.bpL_le i hi) (E.O.bnL_le i hi)).2.trans_lt hE_lt
    have hfH1 : Fits T.nodeW T.nodeCount (fun i => (rowCombFn E.O.pH_fn E.O.nH_fn E.O.bpH_fn E.O.bnH_fn (E.pick a).1 i).1) :=
      fun i hi => (rowCombFn_le (fun r hr => E.O.pH_le r (hlen ▸ hr) i hi)
        (fun r hr => E.O.nH_le r (hlen ▸ hr) i hi) (E.O.bpH_le i hi) (E.O.bnH_le i hi)).1.trans_lt hE_lt
    have hfH2 : Fits T.nodeW T.nodeCount (fun i => (rowCombFn E.O.pH_fn E.O.nH_fn E.O.bpH_fn E.O.bnH_fn (E.pick a).1 i).2) :=
      fun i hi => (rowCombFn_le (fun r hr => E.O.pH_le r (hlen ▸ hr) i hi)
        (fun r hr => E.O.nH_le r (hlen ▸ hr) i hi) (E.O.bpH_le i hi) (E.O.bnH_le i hi)).2.trans_lt hE_lt
    unfold directAccumW directAccumFn
    rw [hrest]
    cases isHi
    · simp only [Bool.false_eq_true, ite_false, hcombL,
        packed_and_prefix hw0 hnc1 _ hfL1, packed_and_prefix hw0 hnc1 _ hfL2]
      by_cases hfl : (E.pick a).2 = true <;> simp [hfl, pack_add]
    · simp only [ite_true, hcombH,
        packed_shr_one_and hw0 hnc2 _ hfH1, packed_shr_one_and hw0 hnc2 _ hfH2]
      by_cases hfl : (E.pick a).2 = true <;> simp [hfl, pack_add]
private theorem directAccumFn_le {T : RefTier} {q : ℕ} (a : ℕ) (isHi : Bool)
    (ha : a < q) (hca : a.Coprime q) (nCells : ℕ) (hnC : nCells ≤ T.cellCount)
    (entries : List (DirectOrbitEntry T q)) {i : ℕ} (hi : i < nCells) :
    (directAccumFn a isHi entries i).1 ≤ directSumCap a entries ∧
    (directAccumFn a isHi entries i).2 ≤ directSumCap a entries := by
  have hi_nc : i < T.nodeCount := by unfold RefTier.nodeCount; omega
  have hi1_nc : i + 1 < T.nodeCount := by unfold RefTier.nodeCount; omega
  induction entries with
  | nil => simp [directAccumFn, directSumCap]
  | cons E rest ih =>
    have hlen := E.pick_len a ha hca
    have hc : (if isHi then (rowCombFn E.O.pH_fn E.O.nH_fn E.O.bpH_fn E.O.bnH_fn (E.pick a).1 (i + 1)).1
        else (rowCombFn E.O.pL_fn E.O.nL_fn E.O.bpL_fn E.O.bnL_fn (E.pick a).1 i).1) ≤ directEntryCap a E ∧
        (if isHi then (rowCombFn E.O.pH_fn E.O.nH_fn E.O.bpH_fn E.O.bnH_fn (E.pick a).1 (i + 1)).2
        else (rowCombFn E.O.pL_fn E.O.nL_fn E.O.bpL_fn E.O.bnL_fn (E.pick a).1 i).2) ≤ directEntryCap a E := by
      cases isHi
      · unfold directEntryCap
        simpa using rowCombFn_le (fun r hr => E.O.pL_le r (hlen ▸ hr) i hi_nc)
          (fun r hr => E.O.nL_le r (hlen ▸ hr) i hi_nc) (E.O.bpL_le i hi_nc) (E.O.bnL_le i hi_nc)
      · unfold directEntryCap
        simpa using rowCombFn_le (fun r hr => E.O.pH_le r (hlen ▸ hr) (i + 1) hi1_nc)
          (fun r hr => E.O.nH_le r (hlen ▸ hr) (i + 1) hi1_nc) (E.O.bpH_le (i + 1) hi1_nc) (E.O.bnH_le (i + 1) hi1_nc)
    unfold directAccumFn directSumCap
    rw [List.map_cons, List.sum_cons]
    change _ ≤ directEntryCap a E + directSumCap a rest ∧ _ ≤ directEntryCap a E + directSumCap a rest
    dsimp only
    cases isHi <;> cases hfl : (E.pick a).2
    · simp only [Bool.false_eq_true, ite_false] at hc ⊢
      exact ⟨Nat.add_le_add hc.1 ih.1, Nat.add_le_add hc.2 ih.2⟩
    · simp only [Bool.false_eq_true, ite_false, ite_true] at hc ⊢
      exact ⟨Nat.add_le_add hc.2 ih.1, Nat.add_le_add hc.1 ih.2⟩
    · simp only [Bool.false_eq_true, ite_false, ite_true] at hc ⊢
      exact ⟨Nat.add_le_add hc.1 ih.1, Nat.add_le_add hc.2 ih.2⟩
    · simp only [ite_true] at hc ⊢
      exact ⟨Nat.add_le_add hc.2 ih.1, Nat.add_le_add hc.1 ih.2⟩
private theorem directAccumFn_diff {T : RefTier} {q : ℕ} (a : ℕ) (isHi : Bool)
    (entries : List (DirectOrbitEntry T q)) (i : ℕ) :
    ((directAccumFn a isHi entries i).1 : ℤ) - ((directAccumFn a isHi entries i).2 : ℤ) =
      (entries.map fun E =>
        let p := E.pick a
        let c := if isHi then rowCombFn E.O.pH_fn E.O.nH_fn E.O.bpH_fn E.O.bnH_fn p.1 (i + 1)
                 else rowCombFn E.O.pL_fn E.O.nL_fn E.O.bpL_fn E.O.bnL_fn p.1 i
        let val : ℤ := (c.1 : ℤ) - (c.2 : ℤ)
        if p.2 then -val else val).sum := by
  induction entries with
  | nil => simp [directAccumFn]
  | cons E rest ih =>
    unfold directAccumFn
    rw [List.map_cons, List.sum_cons, ← ih]
    dsimp only
    cases hfl : (E.pick a).2
    · simp only [Bool.false_eq_true, ite_false, Nat.cast_add]; ring
    · simp only [ite_true, Nat.cast_add]; ring
def directModOK {T : RefTier} (P0 : PrincipalData T) (nCells q Dlong : ℕ)
    (entries : List (DirectOrbitEntry T q)) : Bool :=
  let phiQ := q.totient
  let pen := Task4791Analytic.resPenNum q
  let halfCap := 1 <<< (T.nodeW - 1)
  if decide (nCells ≤ T.cellCount ∧
      T.u420RCap < 2 ^ T.nodeW ∧ T.l420RCap < 2 ^ T.nodeW ∧ T.netBudgetCap < 2 ^ T.nodeW ∧
      T.sqrtUnitCap < 2 ^ T.nodeW ∧ T.centerCap < 2 ^ T.nodeW ∧ T.nzLogCap < 2 ^ T.nodeW ∧
      T.log14Cap < 2 ^ T.nodeW) then
    let m := (1 <<< (T.nodeW * nCells)) - 1
    let loPos := T.phiLoPosW nCells phiQ pen Dlong
    let loNeg := T.phiLoNegW nCells phiQ
    let hiPos := T.phiHiPosW nCells phiQ
    let hiNeg := T.phiHiNegW nCells phiQ Dlong
    let pL0 := P0.pL &&& m
    let nL0 := P0.nL &&& m
    let bpL0 := P0.bpL &&& m
    let bnL0 := P0.bnL &&& m
    let pH0 := (P0.pH >>> T.nodeW) &&& m
    let nH0 := (P0.nH >>> T.nodeW) &&& m
    let bpH0 := (P0.bpH >>> T.nodeW) &&& m
    let bnH0 := (P0.bnH >>> T.nodeW) &&& m
    let cop := (List.range q).filter (fun a => decide (a.Coprime q))
    cop.all fun a =>
      let sCap := directSumCap a entries
      let eFits := entries.all fun E => decide (directEntryCap a E < 2 ^ T.nodeW)
      if eFits && decide (
          T.phiLoPosCap phiQ pen Dlong + 2 * P0.cap + sCap < halfCap ∧
          2 * P0.cap + sCap + T.phiLoNegCap phiQ < halfCap ∧
          2 * P0.cap + sCap + T.phiHiNegCap phiQ Dlong < halfCap ∧
          T.phiHiPosCap phiQ + 2 * P0.cap + sCap < halfCap) then
        let accL := directAccumW nCells a false entries
        let accH := directAccumW nCells a true entries
        allLe T.nodeW nCells (loPos + nL0 + bpL0 + accL.2) (pL0 + bnL0 + accL.1 + loNeg) &&
        allLe T.nodeW nCells (pH0 + bnH0 + accH.1 + hiNeg) (hiPos + nH0 + bpH0 + accH.2)
      else false
  else false
theorem modulus_of_direct {T : RefTier} (P0 : PrincipalData T)
    {nCells q Dlong : ℕ} (hnPos : 0 < nCells)
    (hq : q ∈ Task4791Analytic.oddComps105) (hqw : q ∣ Low43.LogShort.wheel43)
    (hloNode : T.node 0 ≤ 10 ^ 12) (hhiNode : Task4791Analytic.highCut q ≤ T.node nCells)
    {E E0 : ℝ} (den : Low43.Density.ErrorBound q Low43.LogShort.wheel43 (rho43 q) E)
    (hE : 0 ≤ E) (ep : Low43.SharpLong.AtEndpoint q Low43.LogShort.wheel43 (rho43 q) T.B E0)
    (hE0 : 0 ≤ E0) (hD : 4 * E + 3 * E0 ≤ 3 * (Dlong : ℝ))
    (entries : List (DirectOrbitEntry T q))
    (hOrtho : orthoDirectOK entries = true)
    (hDir : directModOK P0 nCells q Dlong entries = true) :
    LowBandPsiOK q := by
  have hw0 : 0 < T.nodeW := by have := T.hnodeW; omega
  have hq_pos : 0 < q := by
    have : 9 ≤ q := by
      simp only [Task4791Analytic.oddComps105, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    omega
  unfold directModOK at hDir
  dsimp only at hDir
  split_ifs at hDir with hcond
  simp only [decide_eq_true_eq] at hcond
  obtain ⟨hnC, hcu, hcl, hcnet, hcsq, hccen, hcnz, hc14⟩ := hcond
  have hnc1 : nCells ≤ T.nodeCount := by unfold RefTier.nodeCount; omega
  have hnc2 : nCells + 1 ≤ T.nodeCount := by unfold RefTier.nodeCount; omega
  have fu : Fits T.nodeW T.cellCount (fun i => 420 * (T.R : ℕ) * T.node (i + 1)) :=
    fun i hi => (T.u420R_le i hi).trans_lt hcu
  have fl : Fits T.nodeW T.cellCount (fun i => 420 * (T.R : ℕ) * T.node i) :=
    fun i hi => (T.l420R_le i hi).trans_lt hcl
  have fnet : Fits T.nodeW T.cellCount T.netBudgetLo := fun i hi => (T.netBudget_le i hi).trans_lt hcnet
  have fsq : Fits T.nodeW T.cellCount T.sqrtUnitHi := fun i hi => (T.sqrtUnit_le i hi).trans_lt hcsq
  have fcLo : Fits T.nodeW T.cellCount T.centerLo := fun i hi => (T.centerLo_le i hi).trans_lt hccen
  have fcHi : Fits T.nodeW T.cellCount T.centerHi := fun i hi => (T.centerHi_le i hi).trans_lt hccen
  have fnzLo : Fits T.nodeW T.cellCount T.nzLogLo := fun i hi => (T.nzLogLo_le i hi).trans_lt hcnz
  have fnzHi : Fits T.nodeW T.cellCount T.nzLogHi := fun i hi => (T.nzLogHi_le i hi).trans_lt hcnz
  have f14 : Fits T.nodeW T.cellCount T.log14Hi := fun i hi => (T.log14_le i hi).trans_lt hc14
  have fpL0 : Fits T.nodeW T.nodeCount P0.pL_fn := fun i hi => (P0.pL_le i hi).trans_lt P0.hcap_lt
  have fnL0 : Fits T.nodeW T.nodeCount P0.nL_fn := fun i hi => (P0.nL_le i hi).trans_lt P0.hcap_lt
  have fbpL0 : Fits T.nodeW T.nodeCount P0.bpL_fn := fun i hi => (P0.bpL_le i hi).trans_lt P0.hcap_lt
  have fbnL0 : Fits T.nodeW T.nodeCount P0.bnL_fn := fun i hi => (P0.bnL_le i hi).trans_lt P0.hcap_lt
  have fpH0 : Fits T.nodeW T.nodeCount P0.pH_fn := fun i hi => (P0.pH_le i hi).trans_lt P0.hcap_lt
  have fnH0 : Fits T.nodeW T.nodeCount P0.nH_fn := fun i hi => (P0.nH_le i hi).trans_lt P0.hcap_lt
  have fbpH0 : Fits T.nodeW T.nodeCount P0.bpH_fn := fun i hi => (P0.bpH_le i hi).trans_lt P0.hcap_lt
  have fbnH0 : Fits T.nodeW T.nodeCount P0.bnH_fn := fun i hi => (P0.bnH_le i hi).trans_lt P0.hcap_lt
  have hloPos : T.phiLoPosW nCells q.totient (Task4791Analytic.resPenNum q) Dlong =
      packed T.nodeW nCells (T.phiLoPosFn q.totient (Task4791Analytic.resPenNum q) Dlong) := by
    unfold RefTier.phiLoPosW RefTier.phiLoPosFn; dsimp only
    rw [T.u420RW_eq, T.sqrtUnitHiW_eq, T.nzLogLoW_eq,
      packed_and_prefix hw0 hnC _ fu, packed_and_prefix hw0 hnC _ fsq, packed_and_prefix hw0 hnC _ fnzLo,
      scale_pack, scale_pack, pack_add, pack_add]
  have hloNeg : T.phiLoNegW nCells q.totient = packed T.nodeW nCells (T.phiLoNegFn q.totient) := by
    unfold RefTier.phiLoNegW RefTier.phiLoNegFn; dsimp only
    rw [T.netBudgetLoW_eq, T.centerLoW_eq,
      packed_and_prefix hw0 hnC _ fnet, packed_and_prefix hw0 hnC _ fcLo, scale_pack, pack_add]
  have hhiPos : T.phiHiPosW nCells q.totient = packed T.nodeW nCells (T.phiHiPosFn q.totient) := by
    unfold RefTier.phiHiPosW RefTier.phiHiPosFn; dsimp only
    rw [T.l420RW_eq, T.netBudgetLoW_eq,
      packed_and_prefix hw0 hnC _ fl, packed_and_prefix hw0 hnC _ fnet, scale_pack, pack_add]
  have hhiNeg : T.phiHiNegW nCells q.totient Dlong = packed T.nodeW nCells (T.phiHiNegFn q.totient Dlong) := by
    unfold RefTier.phiHiNegW RefTier.phiHiNegFn; dsimp only
    rw [T.sqrtUnitHiW_eq, T.centerHiW_eq, T.nzLogHiW_eq, T.log14HiW_eq,
      packed_and_prefix hw0 hnC _ fsq, packed_and_prefix hw0 hnC _ fcHi,
      packed_and_prefix hw0 hnC _ fnzHi, packed_and_prefix hw0 hnC _ f14,
      scale_pack, scale_pack, scale_pack, pack_add, pack_add, pack_add]
  have hOrtho' : ∀ a < q, a.Coprime q → ∀ c < q, c.Coprime q →
      (1 : ℤ) + (entries.map fun E =>
        let p := E.pick a
        let w := traceWeight E.O.S E.O.f E.O.ind p.1 c
        if p.2 then -w else w).sum = if a = c then (q.totient : ℤ) else 0 := by
    intro a ha hca c hc hcc
    unfold orthoDirectOK at hOrtho
    have ha_mem : a ∈ (List.range q).filter (fun x => decide (x.Coprime q)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr ha, decide_eq_true hca⟩
    have hc_mem : c ∈ (List.range q).filter (fun x => decide (x.Coprime q)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hc, decide_eq_true hcc⟩
    have h2 := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hOrtho a ha_mem) c hc_mem)
    rw [← h2]
    congr 1; congr 1
    refine List.map_congr_left fun E _ => ?_
    dsimp only
    rw [traceWeightList_eq E.O.S E.O.f E.O.ind (E.pick_len a ha hca) c]
  intro a ha hca x hxLo hxHi
  have ha_mem : a ∈ (List.range q).filter (fun r => decide (r.Coprime q)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr ha, decide_eq_true hca⟩
  have ha_ok := List.all_eq_true.mp hDir a ha_mem
  split_ifs at ha_ok with hfitA
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.one_shiftLeft] at hfitA
  simp only [Bool.and_eq_true] at ha_ok
  obtain ⟨heFits, hcap1, hcap2, hcap3, hcap4⟩ := hfitA
  obtain ⟨hlo_ok, hhi_ok⟩ := ha_ok
  have haccL := directAccumW_eq nCells a false ha hca hnC entries heFits
  have haccH := directAccumW_eq nCells a true ha hca hnC entries heFits
  rw [hloPos, hloNeg, P0.pL_eq, P0.nL_eq, P0.bpL_eq, P0.bnL_eq,
    packed_and_prefix hw0 hnc1 _ fpL0, packed_and_prefix hw0 hnc1 _ fnL0,
    packed_and_prefix hw0 hnc1 _ fbpL0, packed_and_prefix hw0 hnc1 _ fbnL0,
    haccL, pack_add, pack_add, pack_add, pack_add, pack_add, pack_add] at hlo_ok
  rw [hhiPos, hhiNeg, P0.pH_eq, P0.nH_eq, P0.bpH_eq, P0.bnH_eq,
    packed_shr_one_and hw0 hnc2 _ fpH0, packed_shr_one_and hw0 hnc2 _ fnH0,
    packed_shr_one_and hw0 hnc2 _ fbpH0, packed_shr_one_and hw0 hnc2 _ fbnH0,
    haccH, pack_add, pack_add, pack_add, pack_add, pack_add, pack_add] at hhi_ok
  have hphiLoPos_le : ∀ i < nCells,
      T.phiLoPosFn q.totient (Task4791Analytic.resPenNum q) Dlong i ≤
        T.phiLoPosCap q.totient (Task4791Analytic.resPenNum q) Dlong := fun i hi => by
    unfold RefTier.phiLoPosFn RefTier.phiLoPosCap
    have h1 := T.u420R_le i (hi.trans_le hnC)
    have h2 := Nat.mul_le_mul_left (q.totient * (1386295 + Task4791Analytic.resPenNum q)) (T.sqrtUnit_le i (hi.trans_le hnC))
    have h3 := Nat.mul_le_mul_left (q.totient * Dlong) (T.nzLogLo_le i (hi.trans_le hnC))
    omega
  have hphiLoNeg_le : ∀ i < nCells, T.phiLoNegFn q.totient i ≤ T.phiLoNegCap q.totient := fun i hi => by
    unfold RefTier.phiLoNegFn RefTier.phiLoNegCap
    have h1 := Nat.mul_le_mul_left q.totient (T.netBudget_le i (hi.trans_le hnC))
    have h2 := T.centerLo_le i (hi.trans_le hnC)
    omega
  have hphiHiPos_le : ∀ i < nCells, T.phiHiPosFn q.totient i ≤ T.phiHiPosCap q.totient := fun i hi => by
    unfold RefTier.phiHiPosFn RefTier.phiHiPosCap
    have h1 := T.l420R_le i (hi.trans_le hnC)
    have h2 := Nat.mul_le_mul_left q.totient (T.netBudget_le i (hi.trans_le hnC))
    omega
  have hphiHiNeg_le : ∀ i < nCells, T.phiHiNegFn q.totient Dlong i ≤ T.phiHiNegCap q.totient Dlong := fun i hi => by
    unfold RefTier.phiHiNegFn RefTier.phiHiNegCap
    have h1 := Nat.mul_le_mul_left (q.totient * 1386295) (T.sqrtUnit_le i (hi.trans_le hnC))
    have h2 := T.centerHi_le i (hi.trans_le hnC)
    have h3 := Nat.mul_le_mul_left (q.totient * Dlong) (T.nzLogHi_le i (hi.trans_le hnC))
    have h4 := Nat.mul_le_mul_left q.totient (T.log14_le i (hi.trans_le hnC))
    omega
  apply low_of_cells_psi hnPos (hloNode.trans hxLo) (hxHi.trans hhiNode)
  intro i hi
  have hi_nc : i < T.nodeCount := by unfold RefTier.nodeCount; omega
  have hi1_nc : i + 1 < T.nodeCount := by unfold RefTier.nodeCount; omega
  have hcell_lt : i < T.cellCount := hi.trans_le hnC
  have hl := of_allLe T.hnodeW
    (fun j hj => by
      have a1 := hphiLoPos_le j hj
      have a2 := P0.nL_le j (hj.trans_le hnc1)
      have a3 := P0.bpL_le j (hj.trans_le hnc1)
      have a4 := (directAccumFn_le a false ha hca nCells hnC entries hj).2
      omega)
    (fun j hj => by
      have a1 := P0.pL_le j (hj.trans_le hnc1)
      have a2 := P0.bnL_le j (hj.trans_le hnc1)
      have a3 := (directAccumFn_le a false ha hca nCells hnC entries hj).1
      have a4 := hphiLoNeg_le j hj
      omega)
    hlo_ok hi
  have hh := of_allLe T.hnodeW
    (fun j hj => by
      have a1 := P0.pH_le (j + 1) (by omega)
      have a2 := P0.bnH_le (j + 1) (by omega)
      have a3 := (directAccumFn_le a true ha hca nCells hnC entries hj).1
      have a4 := hphiHiNeg_le j hj
      omega)
    (fun j hj => by
      have a1 := hphiHiPos_le j hj
      have a2 := P0.nH_le (j + 1) (by omega)
      have a3 := P0.bpH_le (j + 1) (by omega)
      have a4 := (directAccumFn_le a true ha hca nCells hnC entries hj).2
      omega)
    hhi_ok hi
  let copF := (range q).filter (fun c => c.Coprime q)
  have ha_in : a ∈ copF := mem_filter.mpr ⟨mem_range.mpr ha, hca⟩
  have hreconLo : (q.totient : ℤ) * shortLo420 q T.B T.bin a (T.J i) =
      ((P0.pL_fn i : ℤ) - (P0.nL_fn i : ℤ) - ((P0.bpL_fn i : ℤ) - (P0.bnL_fn i : ℤ))) +
      (((directAccumFn a false entries i).1 : ℤ) - ((directAccumFn a false entries i).2 : ℤ)) := by
    rw [← P0.sum_lo hq_pos hqw hi_nc, directAccumFn_diff]
    have hterms : (entries.map fun E =>
        let p := E.pick a
        let c := rowCombFn E.O.pL_fn E.O.nL_fn E.O.bpL_fn E.O.bnL_fn p.1 i
        let val : ℤ := (c.1 : ℤ) - (c.2 : ℤ)
        if p.2 then -val else val) =
      entries.map fun E => ∑ c ∈ copF,
        (let p := E.pick a; let w := traceWeight E.O.S E.O.f E.O.ind p.1 c
         if p.2 then -w else w) * shortLo420 q T.B T.bin c (T.J i) := by
      refine List.map_congr_left fun E _ => ?_
      have htr := E.O.trace_lo hq_pos E.hfq hqw (E.pick_len a ha hca) hi_nc
      dsimp only
      rw [htr]
      cases hf : (E.pick a).2
      · simp only [Bool.false_eq_true, ite_false, copF]
      · simp only [ite_true, ← Finset.sum_neg_distrib, copF]
        refine Finset.sum_congr rfl fun c _ => by ring
    simp only [Bool.false_eq_true, ite_false]
    rw [hterms, list_sum_finset_sum_Z, ← Finset.sum_add_distrib]
    have hcomb : ∑ c ∈ copF,
        (shortLo420 q T.B T.bin c (T.J i) +
          (entries.map fun E => (if (E.pick a).2 then -(traceWeight E.O.S E.O.f E.O.ind (E.pick a).1 c)
            else traceWeight E.O.S E.O.f E.O.ind (E.pick a).1 c) *
            shortLo420 q T.B T.bin c (T.J i)).sum) =
        ∑ c ∈ copF, (if a = c then (q.totient : ℤ) else 0) * shortLo420 q T.B T.bin c (T.J i) := by
      refine Finset.sum_congr rfl fun c hc => ?_
      obtain ⟨hcr, hcc⟩ := mem_filter.mp hc
      rw [← hOrtho' a ha hca c (mem_range.mp hcr) hcc, ← list_sum_mul_Z]
      ring
    rw [hcomb, Finset.sum_eq_single a]
    · simp
    · intro c _ hne; simp [Ne.symm hne]
    · intro h; exact absurd ha_in h
  have hreconHi : (q.totient : ℤ) * shortHi420 q T.B T.bin a (T.J (i + 1)) =
      ((P0.pH_fn (i + 1) : ℤ) - (P0.nH_fn (i + 1) : ℤ) -
        ((P0.bpH_fn (i + 1) : ℤ) - (P0.bnH_fn (i + 1) : ℤ))) +
      (((directAccumFn a true entries i).1 : ℤ) - ((directAccumFn a true entries i).2 : ℤ)) := by
    rw [← P0.sum_hi hq_pos hqw hi1_nc, directAccumFn_diff]
    have hterms : (entries.map fun E =>
        let p := E.pick a
        let c := rowCombFn E.O.pH_fn E.O.nH_fn E.O.bpH_fn E.O.bnH_fn p.1 (i + 1)
        let val : ℤ := (c.1 : ℤ) - (c.2 : ℤ)
        if p.2 then -val else val) =
      entries.map fun E => ∑ c ∈ copF,
        (let p := E.pick a; let w := traceWeight E.O.S E.O.f E.O.ind p.1 c
         if p.2 then -w else w) * shortHi420 q T.B T.bin c (T.J (i + 1)) := by
      refine List.map_congr_left fun E _ => ?_
      have htr := E.O.trace_hi hq_pos E.hfq hqw (E.pick_len a ha hca) hi1_nc
      dsimp only
      rw [htr]
      cases hf : (E.pick a).2
      · simp only [Bool.false_eq_true, ite_false, copF]
      · simp only [ite_true, ← Finset.sum_neg_distrib, copF]
        refine Finset.sum_congr rfl fun c _ => by ring
    simp only [ite_true]
    rw [hterms, list_sum_finset_sum_Z, ← Finset.sum_add_distrib]
    have hcomb : ∑ c ∈ copF,
        (shortHi420 q T.B T.bin c (T.J (i + 1)) +
          (entries.map fun E => (if (E.pick a).2 then -(traceWeight E.O.S E.O.f E.O.ind (E.pick a).1 c)
            else traceWeight E.O.S E.O.f E.O.ind (E.pick a).1 c) *
            shortHi420 q T.B T.bin c (T.J (i + 1))).sum) =
        ∑ c ∈ copF, (if a = c then (q.totient : ℤ) else 0) * shortHi420 q T.B T.bin c (T.J (i + 1)) := by
      refine Finset.sum_congr rfl fun c hc => ?_
      obtain ⟨hcr, hcc⟩ := mem_filter.mp hc
      rw [← hOrtho' a ha hca c (mem_range.mp hcr) hcc, ← list_sum_mul_Z]
      ring
    rw [hcomb, Finset.sum_eq_single a]
    · simp
    · intro c _ hne; simp [Ne.symm hne]
    · intro h; exact absurd ha_in h
  have hlZ : (T.phiLoPosFn q.totient (Task4791Analytic.resPenNum q) Dlong i : ℤ) +
      (P0.nL_fn i : ℤ) + (P0.bpL_fn i : ℤ) + ((directAccumFn a false entries i).2 : ℤ) ≤
      (P0.pL_fn i : ℤ) + (P0.bnL_fn i : ℤ) + ((directAccumFn a false entries i).1 : ℤ) +
      (T.phiLoNegFn q.totient i : ℤ) := by exact_mod_cast hl
  have hhZ : (P0.pH_fn (i + 1) : ℤ) + (P0.bnH_fn (i + 1) : ℤ) +
      ((directAccumFn a true entries i).1 : ℤ) + (T.phiHiNegFn q.totient Dlong i : ℤ) ≤
      (T.phiHiPosFn q.totient i : ℤ) + (P0.nH_fn (i + 1) : ℤ) + (P0.bpH_fn (i + 1) : ℤ) +
      ((directAccumFn a true entries i).2 : ℤ) := by exact_mod_cast hh
  exact T.cell_of_shortInt hq_pos hqw ha hca den hE ep hE0 hD hcell_lt
    (by linarith only [hlZ, hreconLo]) (by linarith only [hhZ, hreconHi])
end Task4791Bridge

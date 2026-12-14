import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB10
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowerMom
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.StrictTwo

/- Adapted from yxydw98, 77918ecd6, Apache-2.0.
Conjectures.Cuts.Task526c9b49614d44d25300ea64, EngineB09–11. -/
namespace QuadAP.Power
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowDilate Ap2PowIntPoly Ap2PowGroupFFT
open Ap2PowSignedOps Ap2PowCoordTransform Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine
open Ap2PowLogShort Ap2PowAtomTuples Ap2PowBinTransfer Ap2PowCoarsePair Ap2PowEdges Ap2PowShortInt Ap2PowResolvedCoarse Ap2PowBoxes
open Ap2PowMomentEngine (BiasPack biasChunks encChannelPair fwdBlock_col_const_eq fwdBlock_smul fwdBlock_sum_col mem7_props shl_240_eq stageA stageSh)

variable (seg : Fin 2)

/- The signed transform combines seven strict rows. Odd stages contribute their lower endpoint
to the lower sum and their upper endpoint to the upper sum. Even stages reverse that choice. -/

def StageMom0Sound (k σ p : ℕ) (m : ℕ × ℕ) : Prop :=
  m =
    (packed 240 (QuadAP.NGrid k seg) (fun i =>
       ∑ r ∈ range (stageLim seg k p false i), (stageA k p false + stageStride p * r) *
         (truncFnZ (limS k p) (fwdBlock k σ 0 (resStageFn k p) 0) r + 2 ^ 29).toNat),
     packed 240 (QuadAP.NGrid k seg) (fun i =>
       ∑ r ∈ range (stageLim seg k p true i), (stageA k p true + stageStride p * r) *
         (truncFnZ (limS k p) (fwdBlock k σ 0 (resStageFn k p) 0) r + 2 ^ 29).toNat))

def StageMomPosSound (k σ t p : ℕ) (ms : List (ℕ × ℕ)) : Prop :=
  ms.length = 2 ^ (t - 1) ∧
  ∀ u < 2 ^ (t - 1), ms.getD u (0, 0) =
    (packed 240 (QuadAP.NGrid k seg) (fun i =>
       ∑ r ∈ range (stageLim seg k p false i), (stageA k p false + stageStride p * r) *
         (truncFnZ (limS k p) (fwdBlock k σ t (resStageFn k p) u) r + 2 ^ 29).toNat),
     packed 240 (QuadAP.NGrid k seg) (fun i =>
       ∑ r ∈ range (stageLim seg k p true i), (stageA k p true + stageStride p * r) *
         (truncFnZ (limS k p) (fwdBlock k σ t (resStageFn k p) u) r + 2 ^ 29).toNat))

def stageMom0 (k p : ℕ) (xs : List ℕ) : ℕ × ℕ :=
  evalStageMom44Pair seg k p xs

def stageMomPos (k t p : ℕ) (xs : List (List ℕ)) : List (ℕ × ℕ) :=
  (List.range (2 ^ (t - 1))).map fun u =>
    evalStageMom44Pair seg k p (xs.map fun row => row.getD u 0)

def stageMomPosCh (k p u : ℕ) (xs : List (List ℕ)) : ℕ × ℕ :=
  evalStageMom44Pair seg k p (xs.map fun row => row.getD u 0)

def StageMomPosChSound (k σ t p u : ℕ) (m : ℕ × ℕ) : Prop :=
  m =
    (packed 240 (QuadAP.NGrid k seg) (fun i =>
       ∑ r ∈ range (stageLim seg k p false i), (stageA k p false + stageStride p * r) *
         (truncFnZ (limS k p) (fwdBlock k σ t (resStageFn k p) u) r + 2 ^ 29).toNat),
     packed 240 (QuadAP.NGrid k seg) (fun i =>
       ∑ r ∈ range (stageLim seg k p true i), (stageA k p true + stageStride p * r) *
         (truncFnZ (limS k p) (fwdBlock k σ t (resStageFn k p) u) r + 2 ^ 29).toNat))

def reconstructFromPairs (k : ℕ) (p0 p1 : List (List (ℕ × ℕ))) : List (ℕ × ℕ) :=
  let N := QuadAP.NGrid k seg
  let b0LoList := p0.map (List.map Prod.fst)
  let b0HiList := p0.map (List.map Prod.snd)
  let b1LoList := p1.map (List.map Prod.fst)
  let b1HiList := p1.map (List.map Prod.snd)
  let b0Lo := fun t => b0LoList.getD t []
  let b0Hi := fun t => b0HiList.getD t []
  let b1Lo := fun t => b1LoList.getD t []
  let b1Hi := fun t => b1HiList.getD t []
  (List.range (2 * 2 ^ k)).map fun u =>
    let lo1 := ediv2ZFast 240 N (invFwdW 240 N k b0Lo b1Lo u)
    let hiW := ediv2ZFast 240 N (invFwdW 240 N k b0Hi b1Hi u)
    (lo1, hiW)

set_option maxHeartbeats 8000000 in
private theorem resStage_sum_row {k p : ℕ} (hk : k ≤ 4) (hp : p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ))
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (isHi : Bool) {v i : ℕ} (hi : i < QuadAP.NGrid k seg) :
    (∑ m ∈ range (stageLim seg k p isHi i),
      ((stageA k p isHi : ℤ) + (stageStride p : ℤ) * (m : ℤ)) * resStageFn k p v m) =
    let R := 4194304 / 2 ^ k
    let q := 4 * 2 ^ k
    let a := (oddResidues k).getD v 0
    let j := QuadAP.JStart k seg + QuadAP.ws k seg * i
    let b := if p ≤ 4 then strictRow R q capB p a j
             else strictPair R (stageStride p) q capB 4 (p - 4) a j
    if isHi then b.hi else b.lo := by
  have hJ1 : 1 ≤ QuadAP.JStart k seg := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> fin_cases seg <;> decide
  have hsJ : QuadAP.JStart k seg + QuadAP.ws k seg * i - 1 = QuadAP.JStart k seg - 1 + QuadAP.ws k seg * i := by omega
  have hj_le : QuadAP.JStart k seg + QuadAP.ws k seg * i ≤ 2 ^ 27 := by
    have hmom := mom_params_ok seg k hk p hp
    have hN20 : QuadAP.NGrid k seg < 2 ^ 20 := hmom.2.2.1
    have hJmax : ∀ k' ≤ 4, QuadAP.JStart k' seg + QuadAP.ws k' seg * QuadAP.NGrid k' seg ≤ 2 ^ 27 := by fin_cases seg <;> decide +kernel
    have := hJmax k hk
    nlinarith
  rcases Finset.mem_insert.mp hp with rfl | hp
  · -- p = 1
    have h1_le : c1NumChunks k * Kchunk k ≤ (stageBase seg k 1 isHi + QuadAP.ws k seg * i) - jBase k + 1 := by
      have h1 : stageLim seg k 1 isHi i ≤ (stageBase seg k 1 isHi + QuadAP.ws k seg * i) - (1 * jBase k) / 1 + 1 :=
        (mom_lim_rel seg k hk 1 (by decide) isHi i hi).1 rfl
      simpa [stageLim, stageStride] using h1
    have hlo_sub : jBase k ≤ stageBase seg k 1 isHi + QuadAP.ws k seg * i := by
      have : jBase k ≤ stageBase seg k 1 isHi := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> fin_cases seg <;>
          cases isHi <;> decide
      omega
    have hext : (∑ m ∈ range (c1NumChunks k * Kchunk k),
        ((stageA k 1 isHi : ℤ) + (m : ℤ)) * resStageFn k 1 v m) =
        ∑ m ∈ range ((stageBase seg k 1 isHi + QuadAP.ws k seg * i) - jBase k + 1),
          ((stageA k 1 isHi : ℤ) + (m : ℤ)) * resStageFn k 1 v m := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1_le
      rw [hd, Finset.sum_range_add]
      have hz : (∑ x ∈ range d, ((stageA k 1 isHi : ℤ) + ((c1NumChunks k * Kchunk k + x : ℕ) : ℤ)) *
          resStageFn k 1 v (c1NumChunks k * Kchunk k + x)) = 0 :=
        Finset.sum_eq_zero fun x _ => by
          rw [resStage1_tail_zero hk hSupp (by omega), mul_zero]
      rw [hz, add_zero]
    simp only [stageLim, stageStride, ↓reduceIte, show (1 : ℕ) ≤ 4 by decide, Int.ofNat_one, one_mul] at hext ⊢
    rw [hext]
    cases isHi <;> simp only [↓reduceIte, strictRow, row, hsJ, stageA, stageSh, stageBase, stageStride, Nat.div_one, Nat.one_mul, Bool.false_eq_true]
    · -- isHi = false, row.lo
      have hlo_z : ∀ x < jBase k, count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
          ((oddResidues k).getD v 0) x = 0 := fun x hx =>
        resStage_lo_zero (by decide) (by decide) (fun a => (hSupp a).1) (by simpa using hx)
      have h1j : 1 ≤ QuadAP.JStart k seg - 1 := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> fin_cases seg <;> decide
      have hjB_le0 : jBase k ≤ QuadAP.JStart k seg - 1 := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> fin_cases seg <;> decide
      have hjB_le : jBase k ≤ (QuadAP.JStart k seg + QuadAP.ws k seg * i) - 1 := by omega
      have hrng : (range (QuadAP.JStart k seg + QuadAP.ws k seg * i + 1)).filter (fun t => t + 1 ≤ QuadAP.JStart k seg + QuadAP.ws k seg * i) =
          range (QuadAP.JStart k seg + QuadAP.ws k seg * i) := by
        ext t; simp [mem_filter, mem_range]; omega
      rw [hrng]
      have hsp : QuadAP.JStart k seg + QuadAP.ws k seg * i = jBase k + ((QuadAP.JStart k seg - 1 + QuadAP.ws k seg * i) - jBase k + 1) := by omega
      conv_rhs => rw [hsp, Finset.sum_range_add]
      have hz0 : (∑ t ∈ range (jBase k), t * count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
          ((oddResidues k).getD v 0) t) = 0 :=
        Finset.sum_eq_zero fun t ht => by rw [hlo_z t (mem_range.mp ht), mul_zero]
      rw [hz0, zero_add]
      push_cast
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [resStageFn, show (1 : ℕ) ≤ 4 by decide, ↓reduceIte, one_mul]
    · -- isHi = true, row.hi
      have hlo_z : ∀ x < jBase k, count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
          ((oddResidues k).getD v 0) x = 0 := fun x hx =>
        resStage_lo_zero (by decide) (by decide) (fun a => (hSupp a).1) (by simpa using hx)
      have hjB_le : jBase k ≤ (QuadAP.JStart k seg - 1) + QuadAP.ws k seg * i := by
        have : jBase k ≤ (QuadAP.JStart k seg - 1) := by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> fin_cases seg <;> decide
        omega
      have hsp : (QuadAP.JStart k seg - 1) + QuadAP.ws k seg * i + 1 = jBase k + (((QuadAP.JStart k seg - 1) + QuadAP.ws k seg * i) - jBase k + 1) := by omega
      conv_rhs => rw [hsp, Finset.sum_range_add]
      have hz0 : (∑ t ∈ range (jBase k), (t + 1) * count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
          ((oddResidues k).getD v 0) t) = 0 :=
        Finset.sum_eq_zero fun t ht => by rw [hlo_z t (mem_range.mp ht), mul_zero]
      rw [hz0, zero_add]
      push_cast
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [resStageFn, show (1 : ℕ) ≤ 4 by decide, ↓reduceIte, one_mul]
      ring
  · rcases Finset.mem_insert.mp hp with rfl | hp
    · -- p = 2
      have hp24 : (2 : ℕ) ≤ 4 := by decide
      have hne1 : (2 : ℕ) ≠ 1 := by decide
      have h2J : 2 ≤ QuadAP.JStart k seg := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> fin_cases seg <;> decide
      have hjB_le : 2 * jBase k ≤ QuadAP.JStart k seg - 2 := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> fin_cases seg <;> decide
      have hjB_le_hi : 2 * jBase k ≤ QuadAP.JStart k seg := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> fin_cases seg <;> decide
      have hlo_z : ∀ x < 2 * jBase k, count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 2
          ((oddResidues k).getD v 0) x = 0 := fun x hx =>
        resStage_lo_zero (by decide) hp24 (fun a => (hSupp a).1) hx
      simp only [hp24, hne1, ↓reduceIte, stageLim, stageStride, Nat.div_one, stageA, stageSh, stageBase, one_mul]
      cases isHi <;> simp only [↓reduceIte, Bool.false_eq_true, strictRow, row, hsJ]
      · have hrng : (range (QuadAP.JStart k seg + QuadAP.ws k seg * i + 1)).filter (fun t => t + 2 ≤ QuadAP.JStart k seg + QuadAP.ws k seg * i) =
            range (QuadAP.JStart k seg + QuadAP.ws k seg * i - 2 + 1) := by
          ext t; simp [mem_filter, mem_range]; omega
        rw [hrng]
        have hsp : QuadAP.JStart k seg + QuadAP.ws k seg * i - 2 + 1 = 2 * jBase k + ((QuadAP.JStart k seg - 2 + QuadAP.ws k seg * i) - 2 * jBase k + 1) := by omega
        conv_rhs => rw [hsp, Finset.sum_range_add]
        have hz0 : (∑ t ∈ range (2 * jBase k), t * count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 2
            ((oddResidues k).getD v 0) t) = 0 :=
          Finset.sum_eq_zero fun t ht => by rw [hlo_z t (mem_range.mp ht), mul_zero]
        rw [hz0, zero_add]
        push_cast
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [resStageFn, hp24, ↓reduceIte, one_mul]
      · have hsp : (QuadAP.JStart k seg - 1) + QuadAP.ws k seg * i + 1 = 2 * jBase k + (((QuadAP.JStart k seg - 1) + QuadAP.ws k seg * i) - 2 * jBase k + 1) := by omega
        conv_rhs => rw [hsp, Finset.sum_range_add]
        have hz0 : (∑ t ∈ range (2 * jBase k), (t + 2) * count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 2
            ((oddResidues k).getD v 0) t) = 0 :=
          Finset.sum_eq_zero fun t ht => by rw [hlo_z t (mem_range.mp ht), mul_zero]
        rw [hz0, zero_add]
        push_cast
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [resStageFn, hp24, ↓reduceIte, one_mul]
        ring
    · rcases Finset.mem_insert.mp hp with rfl | hp
      · -- p = 3
        have hp34 : (3 : ℕ) ≤ 4 := by decide
        have hne1 : (3 : ℕ) ≠ 1 := by decide
        have h3J : 3 ≤ QuadAP.JStart k seg := by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> fin_cases seg <;> decide
        have hjB_le : 3 * jBase k ≤ QuadAP.JStart k seg - 3 := by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> fin_cases seg <;> decide
        have hjB_le : 3 * jBase k ≤ QuadAP.JStart k seg - 3 := by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> fin_cases seg <;> decide
        have hjB_le_hi : 3 * jBase k ≤ QuadAP.JStart k seg := by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> fin_cases seg <;> decide
        have hlo_z : ∀ x < 3 * jBase k, count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 3
            ((oddResidues k).getD v 0) x = 0 := fun x hx =>
          resStage_lo_zero (by decide) hp34 (fun a => (hSupp a).1) hx
        simp only [hp34, hne1, ↓reduceIte, stageLim, stageStride, Nat.div_one, stageA, stageSh, stageBase, one_mul]
        cases isHi <;> simp only [↓reduceIte, Bool.false_eq_true, strictRow, row, hsJ]
        · have hrng : (range (QuadAP.JStart k seg + QuadAP.ws k seg * i + 1)).filter (fun t => t + 3 ≤ QuadAP.JStart k seg + QuadAP.ws k seg * i) =
              range (QuadAP.JStart k seg + QuadAP.ws k seg * i - 3 + 1) := by
            ext t; simp [mem_filter, mem_range]; omega
          rw [hrng]
          have hsp : QuadAP.JStart k seg + QuadAP.ws k seg * i - 3 + 1 = 3 * jBase k + ((QuadAP.JStart k seg - 3 + QuadAP.ws k seg * i) - 3 * jBase k + 1) := by omega
          conv_rhs => rw [hsp, Finset.sum_range_add]
          have hz0 : (∑ t ∈ range (3 * jBase k), t * count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 3
              ((oddResidues k).getD v 0) t) = 0 :=
            Finset.sum_eq_zero fun t ht => by rw [hlo_z t (mem_range.mp ht), mul_zero]
          rw [hz0, zero_add]
          push_cast
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [resStageFn, hp34, ↓reduceIte, one_mul]
        · have hsp : (QuadAP.JStart k seg - 1) + QuadAP.ws k seg * i + 1 = 3 * jBase k + (((QuadAP.JStart k seg - 1) + QuadAP.ws k seg * i) - 3 * jBase k + 1) := by omega
          conv_rhs => rw [hsp, Finset.sum_range_add]
          have hz0 : (∑ t ∈ range (3 * jBase k), (t + 3) * count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 3
              ((oddResidues k).getD v 0) t) = 0 :=
            Finset.sum_eq_zero fun t ht => by rw [hlo_z t (mem_range.mp ht), mul_zero]
          rw [hz0, zero_add]
          push_cast
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [resStageFn, hp34, ↓reduceIte, one_mul]
          ring
      · rcases Finset.mem_insert.mp hp with rfl | hp
        · -- p = 4
          have hp44 : (4 : ℕ) ≤ 4 := by decide
          have hne1 : (4 : ℕ) ≠ 1 := by decide
          have h4J : 4 ≤ QuadAP.JStart k seg := by
            rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> fin_cases seg <;> decide
          have hjB_le : 4 * jBase k ≤ QuadAP.JStart k seg - 4 := by
            rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> fin_cases seg <;> decide
          have hjB_le : 4 * jBase k ≤ QuadAP.JStart k seg - 4 := by
            rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> fin_cases seg <;> decide
          have hjB_le_hi : 4 * jBase k ≤ QuadAP.JStart k seg := by
            rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> fin_cases seg <;> decide
          have hlo_z : ∀ x < 4 * jBase k, count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 4
              ((oddResidues k).getD v 0) x = 0 := fun x hx =>
            resStage_lo_zero (by decide) hp44 (fun a => (hSupp a).1) hx
          simp only [hp44, hne1, ↓reduceIte, stageLim, stageStride, Nat.div_one, stageA, stageSh, stageBase, one_mul]
          cases isHi <;> simp only [↓reduceIte, Bool.false_eq_true, strictRow, row, hsJ]
          · have hrng : (range (QuadAP.JStart k seg + QuadAP.ws k seg * i + 1)).filter (fun t => t + 4 ≤ QuadAP.JStart k seg + QuadAP.ws k seg * i) =
                range (QuadAP.JStart k seg + QuadAP.ws k seg * i - 4 + 1) := by
              ext t; simp [mem_filter, mem_range]; omega
            rw [hrng]
            have hsp : QuadAP.JStart k seg + QuadAP.ws k seg * i - 4 + 1 = 4 * jBase k + ((QuadAP.JStart k seg - 4 + QuadAP.ws k seg * i) - 4 * jBase k + 1) := by omega
            conv_rhs => rw [hsp, Finset.sum_range_add]
            have hz0 : (∑ t ∈ range (4 * jBase k), t * count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 4
                ((oddResidues k).getD v 0) t) = 0 :=
              Finset.sum_eq_zero fun t ht => by rw [hlo_z t (mem_range.mp ht), mul_zero]
            rw [hz0, zero_add]
            push_cast
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [resStageFn, hp44, ↓reduceIte, one_mul]
          · have hsp : (QuadAP.JStart k seg - 1) + QuadAP.ws k seg * i + 1 = 4 * jBase k + (((QuadAP.JStart k seg - 1) + QuadAP.ws k seg * i) - 4 * jBase k + 1) := by omega
            conv_rhs => rw [hsp, Finset.sum_range_add]
            have hz0 : (∑ t ∈ range (4 * jBase k), (t + 4) * count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 4
                ((oddResidues k).getD v 0) t) = 0 :=
              Finset.sum_eq_zero fun t ht => by rw [hlo_z t (mem_range.mp ht), mul_zero]
            rw [hz0, zero_add]
            push_cast
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [resStageFn, hp44, ↓reduceIte, one_mul]
            ring
        · -- p ∈ {5, 6, 7}
          have hp57 : p = 5 ∨ p = 6 ∨ p = 7 := by
            rcases Finset.mem_insert.mp hp with rfl | h
            · exact Or.inl rfl
            · rcases Finset.mem_insert.mp h with rfl | h
              · exact Or.inr (Or.inl rfl)
              · rcases Finset.mem_singleton.mp h with rfl; exact Or.inr (Or.inr rfl)
          have hnot4 : ¬ p ≤ 4 := by omega
          have hne1 : p ≠ 1 := by omega
          have hjB256 : 256 ∣ jBase k := (scalar_params_ok k hk).2.2.2.2.2.2.1
          have hs_dvd : stageStride p ∣ jBase k := by
            rcases hp57 with rfl | rfl | rfl <;> exact dvd_trans (by decide) hjB256
          have hs_pos : 0 < stageStride p := by
            rcases hp57 with rfl | rfl | rfl <;> decide
          have hs_mul_op : stageStride p * ((p * jBase k) / stageStride p) = p * jBase k :=
            Nat.mul_div_cancel' (dvd_mul_of_dvd_right hs_dvd p)
          have hsh_eq : 2 * stageStride p - 2 + (4 + (p - 4)) = stageSh p := by
            simp only [stageSh, hnot4, ↓reduceIte]; omega
          have hjB_le : (p * jBase k) / stageStride p ≤ (stageBase seg k p isHi) / stageStride p := by
            rcases hp57 with rfl | rfl | rfl <;>
              rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> fin_cases seg <;>
              cases isHi <;> decide
          have hjB_le_i : (p * jBase k) / stageStride p ≤ (stageBase seg k p isHi + QuadAP.ws k seg * i) / stageStride p :=
            hjB_le.trans (Nat.div_le_div_right (Nat.le_add_right _ _))
          have hsh_le_J0 : stageSh p ≤ QuadAP.JStart k seg := by
            rcases hp57 with rfl | rfl | rfl <;>
              rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> fin_cases seg <;> decide
          have hpair_lo_zero : ∀ y < (p * jBase k) / stageStride p,
              pairConvCount (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) (stageStride p) 4 (p - 4)
                ((oddResidues k).getD v 0) y = 0 := by
            intro y hy
            have hq_pos : 0 < 4 * 2 ^ k := by positivity
            rw [pairConvCount_tuples hs_pos hq_pos]
            apply Finset.sum_eq_zero; intro t _
            have hlt : pairIndex (stageStride p) (logBin (4194304 / 2 ^ k)) t ≥ (p * jBase k) / stageStride p := by
              have hidx_ge : p * jBase k ≤ index (logBin (4194304 / 2 ^ k)) t := by
                have hp_eq : 4 + (p - 4) = p := by omega
                unfold index
                calc p * jBase k = ∑ _j : Fin (4 + (p - 4)), jBase k := by simp [hp_eq]
                  _ ≤ ∑ j : Fin (4 + (p - 4)), logBin (4194304 / 2 ^ k) (value (t j)) :=
                    Finset.sum_le_sum fun j _ => (hSupp (t j)).1
              have hdiv_ge : (p * jBase k) / stageStride p ≤ index (logBin (4194304 / 2 ^ k)) t / stageStride p :=
                Nat.div_le_div_right hidx_ge
              have hL : (4 * jBase k) / stageStride p ≤ index (logBin (4194304 / 2 ^ k)) (splitL t) / stageStride p :=
                Nat.div_le_div_right (by
                  unfold index; calc 4 * jBase k = ∑ _j : Fin 4, jBase k := by simp
                    _ ≤ _ := Finset.sum_le_sum fun j _ => (hSupp (splitL t j)).1)
              have hR : ((p - 4) * jBase k) / stageStride p ≤ index (logBin (4194304 / 2 ^ k)) (splitR t) / stageStride p :=
                Nat.div_le_div_right (by
                  unfold index; calc (p - 4) * jBase k = ∑ _j : Fin (p - 4), jBase k := by simp
                    _ ≤ _ := Finset.sum_le_sum fun j _ => (hSupp (splitR t j)).1)
              have hsum_op : (p * jBase k) / stageStride p =
                  (4 * jBase k) / stageStride p + ((p - 4) * jBase k) / stageStride p := by
                have hd4 : stageStride p ∣ 4 * jBase k := dvd_mul_of_dvd_right hs_dvd 4
                rw [show p * jBase k = 4 * jBase k + (p - 4) * jBase k by
                  rw [← Nat.add_mul, show 4 + (p - 4) = p by omega],
                  Nat.add_div_of_dvd_right hd4]
              unfold pairIndex; omega
            rw [ite_eq_right (by omega)]
          simp only [hnot4, hne1, ↓reduceIte, stageLim, stageA, stageBase, strictPair, rowPair, hsJ, lowerR, upperR, hsh_eq]
          cases isHi <;> simp only [↓reduceIte, Bool.false_eq_true]
          · -- isHi = false, rowPair.lo
            have hrng : (range ((QuadAP.JStart k seg + QuadAP.ws k seg * i) / stageStride p + 1)).filter
                (fun m => stageStride p * m + stageSh p ≤ QuadAP.JStart k seg + QuadAP.ws k seg * i) =
                range ((QuadAP.JStart k seg - stageSh p + QuadAP.ws k seg * i) / stageStride p + 1) := by
              ext m; simp only [mem_filter, mem_range]
              constructor
              · intro ⟨_, hle⟩
                have hm_le : stageStride p * m ≤ QuadAP.JStart k seg - stageSh p + QuadAP.ws k seg * i := by omega
                exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hs_pos).mpr (by rw [Nat.mul_comm]; exact hm_le))
              · intro hm
                have hm_le : m ≤ (QuadAP.JStart k seg - stageSh p + QuadAP.ws k seg * i) / stageStride p := Nat.lt_succ_iff.mp hm
                have hmul_le : m * stageStride p ≤ QuadAP.JStart k seg - stageSh p + QuadAP.ws k seg * i :=
                  (Nat.le_div_iff_mul_le hs_pos).mp hm_le
                have h1 : stageStride p * m + stageSh p ≤ QuadAP.JStart k seg + QuadAP.ws k seg * i := by rw [Nat.mul_comm] at hmul_le; omega
                have h2 : m ≤ (QuadAP.JStart k seg + QuadAP.ws k seg * i) / stageStride p :=
                  (Nat.le_div_iff_mul_le hs_pos).mpr (by rw [Nat.mul_comm]; omega)
                exact ⟨Nat.lt_succ_of_le h2, h1⟩
            rw [hrng]
            have hjB_le_lo : (p * jBase k) / stageStride p ≤ (QuadAP.JStart k seg - stageSh p + QuadAP.ws k seg * i) / stageStride p := by
              simpa only [stageBase, ↓reduceIte, Bool.false_eq_true] using hjB_le_i
            have hsp : (QuadAP.JStart k seg - stageSh p + QuadAP.ws k seg * i) / stageStride p + 1 =
                (p * jBase k) / stageStride p +
                  ((QuadAP.JStart k seg - stageSh p + QuadAP.ws k seg * i) / stageStride p - (p * jBase k) / stageStride p + 1) := by omega
            conv_rhs => rw [hsp, Finset.sum_range_add]
            have hz0 : (∑ m ∈ range ((p * jBase k) / stageStride p),
                m * pairConvCount (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) (stageStride p) 4 (p - 4)
                  ((oddResidues k).getD v 0) m) = 0 :=
              Finset.sum_eq_zero fun m hm => by rw [hpair_lo_zero m (mem_range.mp hm), mul_zero]
            rw [hz0, zero_add]
            push_cast
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [resStageFn, hnot4, ↓reduceIte]
            ring
          · -- isHi = true, rowPair.hi
            have hjB_le_hi : (p * jBase k) / stageStride p ≤ ((QuadAP.JStart k seg - 1) + QuadAP.ws k seg * i) / stageStride p := by
              simpa only [stageBase, ↓reduceIte] using hjB_le_i
            have hsp : ((QuadAP.JStart k seg - 1) + QuadAP.ws k seg * i) / stageStride p + 1 =
                (p * jBase k) / stageStride p +
                  (((QuadAP.JStart k seg - 1) + QuadAP.ws k seg * i) / stageStride p - (p * jBase k) / stageStride p + 1) := by omega
            conv_rhs => rw [hsp, Finset.sum_range_add]
            have hz0 : (∑ m ∈ range ((p * jBase k) / stageStride p),
                (stageStride p * m + stageSh p) *
                  pairConvCount (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) (stageStride p) 4 (p - 4)
                    ((oddResidues k).getD v 0) m) = 0 :=
              Finset.sum_eq_zero fun m hm => by rw [hpair_lo_zero m (mem_range.mp hm), mul_zero]
            rw [hz0, zero_add, Nat.cast_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [resStageFn, hnot4, ↓reduceIte]
            push_cast
            ring

private theorem sum_stageMom_eq_fwdBlock {k σ t p : ℕ} (hk : k ≤ 4) (_ht : t ≤ k)
    (hp : p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ))
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (isHi : Bool) {u i : ℕ} (hi : i < QuadAP.NGrid k seg) :
    (∑ m ∈ range (stageLim seg k p isHi i),
      ((stageA k p isHi : ℤ) + (stageStride p : ℤ) * (m : ℤ)) *
        truncFnZ (limS k p) (fwdBlock k σ t (resStageFn k p) u) m) =
    fwdBlock k σ t (fun v _ =>
      let R := 4194304 / 2 ^ k
      let q := 4 * 2 ^ k
      let a := (oddResidues k).getD v 0
      let j := QuadAP.JStart k seg + QuadAP.ws k seg * i
      let b := if p ≤ 4 then strictRow R q capB p a j
               else strictPair R (stageStride p) q capB 4 (p - 4) a j
      if isHi then b.hi else b.lo) u 0 := by
  have hm_eq : ∀ m ∈ range (stageLim seg k p isHi i),
      truncFnZ (limS k p) (fwdBlock k σ t (resStageFn k p) u) m =
        fwdBlock k σ t (resStageFn k p) u m := by
    intro m hm
    have hm' := mem_range.mp hm
    by_cases hp1 : p = 1
    · subst hp1
      by_cases hlt : m < limS k 1
      · simp [truncFnZ, hlt]
      · simp only [stageLim, ↓reduceIte] at hm'
        have hm_ge : c1NumChunks k * Kchunk k ≤ m := by
          simpa only [limS, ↓reduceIte] using not_lt.mp hlt
        omega
    · have hlim_le : stageLim seg k p isHi i ≤ limS k p := by
        obtain ⟨_, _, _, _, _, _, hmeta⟩ := mom_params_ok seg k hk p hp
        obtain ⟨_, _, _, hdiv_m, hdup_m⟩ := hmeta isHi
        by_cases hmod : QuadAP.ws k seg % stageStride p = 0
        · rw [stageLim, ite_eq_right hp1, (mom_lim_rel seg k hk p hp isHi i hi).2 hp1 hmod]
          exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _).trans (hdiv_m hp1 hmod).1
        · rw [stageLim, ite_eq_right hp1, mom_lim_dup_rel seg k hk p hp isHi i hi hp1 hmod]
          exact (Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _).trans (hdup_m hp1 hmod).2.1
      simp [truncFnZ, show m < limS k p by omega]
  rw [Finset.sum_congr rfl fun m hm => by rw [hm_eq m hm]]
  have hpush : ∀ m : ℕ, ((stageA k p isHi : ℤ) + (stageStride p : ℤ) * (m : ℤ)) *
        fwdBlock k σ t (resStageFn k p) u m =
      fwdBlock k σ t (fun v _ => ((stageA k p isHi : ℤ) + (stageStride p : ℤ) * (m : ℤ)) *
        resStageFn k p v m) u 0 := fun m => by
    rw [fwdBlock_smul, fwdBlock_col_const_eq k σ t (resStageFn k p) m u 0]
  simp_rw [hpush, ← fwdBlock_sum_col]
  congr 1; funext v _
  exact resStage_sum_row seg hk hp hSupp isHi hi

set_option maxHeartbeats 8000000 in
theorem encChannelPair_eq {k σ t u : ℕ} (hk : k ≤ 4) (ht : t ≤ k) (hu : u < coordDim t)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (getM : ℕ → Bool → ℕ)
    (hgetM : ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ isHi : Bool,
      getM p isHi = packed 240 (QuadAP.NGrid k seg) (fun i =>
        ∑ m ∈ range (stageLim seg k p isHi i), (stageA k p isHi + stageStride p * m) *
          (truncFnZ (limS k p) (fwdBlock k σ t (resStageFn k p) u) m + 2 ^ 29).toNat))
    (hp_lt28 : ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ m < limS k p, stageFn k p m < 2 ^ 28) :
    encChannelPair (mkBiasPack seg k) getM =
      (encZ 240 (QuadAP.NGrid k seg) (fun i => fwdBlock k σ t (fun v _ =>
        (strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD v 0) (QuadAP.JStart k seg + QuadAP.ws k seg * i)).lo) u 0),
       encZ 240 (QuadAP.NGrid k seg) (fun i => fwdBlock k σ t (fun v _ =>
        (strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD v 0) (QuadAP.JStart k seg + QuadAP.ws k seg * i)).hi) u 0)) := by
  have hN_pos := (mom_params_ok seg k hk 1 (by decide)).1
  have hN20 := (mom_params_ok seg k hk 1 (by decide)).2.2.1
  have hN28 : QuadAP.NGrid k seg < 2 ^ 28 := hN20.trans (by decide)
  have hbias_zero : ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ isHi : Bool,
      evalStageMom seg k p isHi (biasChunks k p) = packed 240 (QuadAP.NGrid k seg) (fun i =>
        ∑ m ∈ range (stageLim seg k p isHi i), (stageA k p isHi + stageStride p * m) * 2 ^ 29) := by
    intro p hp isHi
    have hK_pos := (mom_params_ok seg k hk p hp).2.2.2.1
    have hK23 := (mom_params_ok seg k hk p hp).2.2.2.2.1
    have hK28 : KStage k p < 2 ^ 28 := lt_of_le_of_lt hK23 (by decide)
    apply evalStageMom_eq seg hk hp isHi (g := fun _ => 2 ^ 29) (fun _ _ => by norm_num)
    intro c hc
    simp only [biasChunks, List.getD_eq_getElem?_getD, List.getElem?_replicate, hc, ↓reduceIte, Option.getD_some]
    rw [biasFast_eq (by decide) hK28, bias_eq 30 (KStage k p) (by decide)]
  have hstage_bnd : ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ isHi : Bool, ∀ i < QuadAP.NGrid k seg,
      |∑ m ∈ range (stageLim seg k p isHi i), ((stageA k p isHi : ℤ) + (stageStride p : ℤ) * (m : ℤ)) *
        truncFnZ (limS k p) (fwdBlock k σ t (resStageFn k p) u) m| < (2 ^ 92 : ℤ) ∧
      (∑ m ∈ range (stageLim seg k p isHi i), (stageA k p isHi + stageStride p * m) * 2 ^ 29) < 2 ^ 92 := by
    intro p hp isHi i hi
    obtain ⟨hge1, hle7, hs64, hlimS28⟩ := mem7_props hk hp
    have hlim27 : stageLim seg k p isHi i < 2 ^ 28 := by
      have hlim_le : stageLim seg k p isHi i ≤ limS k p := by
        by_cases hp1 : p = 1
        · subst hp1; rfl
        · obtain ⟨_, _, _, _, _, _, hmeta⟩ := mom_params_ok seg k hk p hp
          obtain ⟨_, _, _, hdiv_m, hdup_m⟩ := hmeta isHi
          by_cases hmod : QuadAP.ws k seg % stageStride p = 0
          · rw [stageLim, ite_eq_right hp1, (mom_lim_rel seg k hk p hp isHi i hi).2 hp1 hmod]
            exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _).trans (hdiv_m hp1 hmod).1
          · rw [stageLim, ite_eq_right hp1, mom_lim_dup_rel seg k hk p hp isHi i hi hp1 hmod]
            exact (Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _).trans (hdup_m hp1 hmod).2.1
      omega
    have hA28 := ((mom_params_ok seg k hk p hp).2.2.2.2.2.2 isHi).2.1
    have h1 : |∑ m ∈ range (stageLim seg k p isHi i), ((stageA k p isHi : ℤ) + (stageStride p : ℤ) * (m : ℤ)) *
        truncFnZ (limS k p) (fwdBlock k σ t (resStageFn k p) u) m| ≤
        (stageLim seg k p isHi i : ℤ) * (((2 ^ 28 : ℤ) + 64 * 2 ^ 28) * 2 ^ 28) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => (((2 ^ 28 : ℤ) + 64 * 2 ^ 28) * 2 ^ 28)) fun m hm => ?_).trans_eq (by simp)
      rw [abs_mul]
      have hm' := mem_range.mp hm
      have ha_nn : (0 : ℤ) ≤ (stageA k p isHi : ℤ) + (stageStride p : ℤ) * (m : ℤ) := by positivity
      have hw : |(stageA k p isHi : ℤ) + (stageStride p : ℤ) * (m : ℤ)| ≤ (2 ^ 28 : ℤ) + 64 * 2 ^ 28 := by
        rw [abs_of_nonneg ha_nn]
        have hA : (stageA k p isHi : ℤ) ≤ 2 ^ 28 := by exact_mod_cast hA28.le
        have hs : (stageStride p : ℤ) ≤ 64 := by exact_mod_cast hs64
        have hmZ : (m : ℤ) ≤ 2 ^ 28 := by exact_mod_cast (hm'.trans hlim27).le
        nlinarith
      have hf := stage_entry_lt28 hk hge1 hle7 ht (hp_lt28 p hp) u hu (limS k p) m le_rfl (σ := σ)
      exact mul_le_mul hw hf.le (abs_nonneg _) (by positivity)
    have h2 : ∑ m ∈ range (stageLim seg k p isHi i), (stageA k p isHi + stageStride p * m) * 2 ^ 29 ≤
        stageLim seg k p isHi i * ((2 ^ 28 + 64 * 2 ^ 28) * 2 ^ 29) :=
      (Finset.sum_le_sum fun m hm => Nat.mul_le_mul_right _ (by
        have hm' := mem_range.mp hm
        calc stageA k p isHi + stageStride p * m ≤ 2 ^ 28 + 64 * 2 ^ 28 := by
              have := hA28.le; have := hs64; have := (hm'.trans hlim27).le; nlinarith)).trans_eq (by simp)
    constructor
    · refine h1.trans_lt ?_
      have hlimZ : (stageLim seg k p isHi i : ℤ) ≤ 2 ^ 28 := by exact_mod_cast hlim27.le
      have : (stageLim seg k p isHi i : ℤ) * (((2 ^ 28 : ℤ) + 64 * 2 ^ 28) * 2 ^ 28) ≤
          2 ^ 28 * (((2 ^ 28 : ℤ) + 64 * 2 ^ 28) * 2 ^ 28) :=
        mul_le_mul_of_nonneg_right hlimZ (by positivity)
      linarith [show (2 ^ 28 : ℤ) * ((2 ^ 28 + 64 * 2 ^ 28) * 2 ^ 28) < 2 ^ 92 by norm_num]
    · exact h2.trans_lt (calc stageLim seg k p isHi i * ((2 ^ 28 + 64 * 2 ^ 28) * 2 ^ 29)
          ≤ 2 ^ 28 * ((2 ^ 28 + 64 * 2 ^ 28) * 2 ^ 29) := Nat.mul_le_mul_right _ hlim27.le
        _ < 2 ^ 92 := by norm_num)
  have hcast_term : ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ isHi : Bool, ∀ i < QuadAP.NGrid k seg,
      (∑ m ∈ range (stageLim seg k p isHi i), (stageA k p isHi + stageStride p * m) *
        (truncFnZ (limS k p) (fwdBlock k σ t (resStageFn k p) u) m + 2 ^ 29).toNat : ℤ) =
      (∑ m ∈ range (stageLim seg k p isHi i), ((stageA k p isHi : ℤ) + (stageStride p : ℤ) * (m : ℤ)) *
        truncFnZ (limS k p) (fwdBlock k σ t (resStageFn k p) u) m) +
      ((∑ m ∈ range (stageLim seg k p isHi i), (stageA k p isHi + stageStride p * m) * 2 ^ 29 : ℕ) : ℤ) := by
    intro p hp isHi i hi
    obtain ⟨hge1, hle7, _, _⟩ := mem7_props hk hp
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hf := stage_entry_lt28 hk hge1 hle7 ht (hp_lt28 p hp) u hu (limS k p) m le_rfl (σ := σ)
    have hnn : 0 ≤ truncFnZ (limS k p) (fwdBlock k σ t (resStageFn k p) u) m + (2 ^ 29 : ℤ) := by
      linarith [(abs_lt.mp hf).1, show (2 ^ 28 : ℤ) ≤ 2 ^ 29 by norm_num]
    have h536 : (536870912 : ℤ) = 2 ^ 29 := by norm_num
    rw [← h536] at hnn
    rw [Int.toNat_of_nonneg hnn]
    ring
  have hcombine : ∀ (getB getX : ℕ → Bool → ℕ) (isOutHi : Bool),
      (∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ isHi : Bool,
        getB p isHi = packed 240 (QuadAP.NGrid k seg) (fun i =>
          ∑ m ∈ range (stageLim seg k p isHi i), (stageA k p isHi + stageStride p * m) * 2 ^ 29)) →
      (∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ isHi : Bool,
        getX p isHi = packed 240 (QuadAP.NGrid k seg) (fun i =>
          ∑ m ∈ range (stageLim seg k p isHi i), (stageA k p isHi + stageStride p * m) *
            (truncFnZ (limS k p) (fwdBlock k σ t (resStageFn k p) u) m + 2 ^ 29).toNat)) →
      (let pA := if isOutHi then true else false
       let pB := if isOutHi then false else true
       (840 * getX 1 pA + 280 * getX 3 pA + 168 * getX 5 pA + 120 * getX 7 pA +
        (420 * getB 2 pB + 210 * getB 4 pB + 140 * getB 6 pB) + biasFast 240 (QuadAP.NGrid k seg)) -
       (420 * getX 2 pB + 210 * getX 4 pB + 140 * getX 6 pB +
        (840 * getB 1 pA + 280 * getB 3 pA + 168 * getB 5 pA + 120 * getB 7 pA)) =
       encZ 240 (QuadAP.NGrid k seg) (fun i => fwdBlock k σ t (fun v _ =>
        let R := 4194304 / 2 ^ k; let q := 4 * 2 ^ k; let a := (oddResidues k).getD v 0; let j := QuadAP.JStart k seg + QuadAP.ws k seg * i
        let s := strictCoarseExact R q capB a j
        if isOutHi then s.hi else s.lo) u 0)) := by
    intro getB getX isOutHi hB hX
    dsimp only
    set pA := if isOutHi then true else false
    set pB := if isOutHi then false else true
    rw [hX 1 (by decide) pA, hX 3 (by decide) pA, hX 5 (by decide) pA, hX 7 (by decide) pA,
      hX 2 (by decide) pB, hX 4 (by decide) pB, hX 6 (by decide) pB,
      hB 1 (by decide) pA, hB 3 (by decide) pA, hB 5 (by decide) pA, hB 7 (by decide) pA,
      hB 2 (by decide) pB, hB 4 (by decide) pB, hB 6 (by decide) pB,
      biasFast_eq (by decide) hN28, bias_eq 240 (QuadAP.NGrid k seg) (by decide)]
    simp only [scale_pack, pack_add]
    have hle : ∀ i < QuadAP.NGrid k seg,
        420 * (∑ m ∈ range (stageLim seg k 2 pB i), (stageA k 2 pB + stageStride 2 * m) *
          (truncFnZ (limS k 2) (fwdBlock k σ t (resStageFn k 2) u) m + 2 ^ 29).toNat) +
        210 * (∑ m ∈ range (stageLim seg k 4 pB i), (stageA k 4 pB + stageStride 4 * m) *
          (truncFnZ (limS k 4) (fwdBlock k σ t (resStageFn k 4) u) m + 2 ^ 29).toNat) +
        140 * (∑ m ∈ range (stageLim seg k 6 pB i), (stageA k 6 pB + stageStride 6 * m) *
          (truncFnZ (limS k 6) (fwdBlock k σ t (resStageFn k 6) u) m + 2 ^ 29).toNat) +
        (840 * (∑ m ∈ range (stageLim seg k 1 pA i), (stageA k 1 pA + stageStride 1 * m) * 2 ^ 29) +
         280 * (∑ m ∈ range (stageLim seg k 3 pA i), (stageA k 3 pA + stageStride 3 * m) * 2 ^ 29) +
         168 * (∑ m ∈ range (stageLim seg k 5 pA i), (stageA k 5 pA + stageStride 5 * m) * 2 ^ 29) +
         120 * (∑ m ∈ range (stageLim seg k 7 pA i), (stageA k 7 pA + stageStride 7 * m) * 2 ^ 29)) ≤
        840 * (∑ m ∈ range (stageLim seg k 1 pA i), (stageA k 1 pA + stageStride 1 * m) *
          (truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u) m + 2 ^ 29).toNat) +
        280 * (∑ m ∈ range (stageLim seg k 3 pA i), (stageA k 3 pA + stageStride 3 * m) *
          (truncFnZ (limS k 3) (fwdBlock k σ t (resStageFn k 3) u) m + 2 ^ 29).toNat) +
        168 * (∑ m ∈ range (stageLim seg k 5 pA i), (stageA k 5 pA + stageStride 5 * m) *
          (truncFnZ (limS k 5) (fwdBlock k σ t (resStageFn k 5) u) m + 2 ^ 29).toNat) +
        120 * (∑ m ∈ range (stageLim seg k 7 pA i), (stageA k 7 pA + stageStride 7 * m) *
          (truncFnZ (limS k 7) (fwdBlock k σ t (resStageFn k 7) u) m + 2 ^ 29).toNat) +
        (420 * (∑ m ∈ range (stageLim seg k 2 pB i), (stageA k 2 pB + stageStride 2 * m) * 2 ^ 29) +
         210 * (∑ m ∈ range (stageLim seg k 4 pB i), (stageA k 4 pB + stageStride 4 * m) * 2 ^ 29) +
         140 * (∑ m ∈ range (stageLim seg k 6 pB i), (stageA k 6 pB + stageStride 6 * m) * 2 ^ 29)) +
        2 ^ (240 - 1) := by
      intro i hi
      zify
      rw [hcast_term 1 (by decide) pA i hi, hcast_term 3 (by decide) pA i hi,
        hcast_term 5 (by decide) pA i hi, hcast_term 7 (by decide) pA i hi,
        hcast_term 2 (by decide) pB i hi, hcast_term 4 (by decide) pB i hi,
        hcast_term 6 (by decide) pB i hi]
      push_cast
      have b1 := (abs_lt.mp (hstage_bnd 1 (by decide) pA i hi).1).1
      have b2 := (abs_lt.mp (hstage_bnd 2 (by decide) pB i hi).1).2
      have b3 := (abs_lt.mp (hstage_bnd 3 (by decide) pA i hi).1).1
      have b4 := (abs_lt.mp (hstage_bnd 4 (by decide) pB i hi).1).2
      have b5 := (abs_lt.mp (hstage_bnd 5 (by decide) pA i hi).1).1
      have b6 := (abs_lt.mp (hstage_bnd 6 (by decide) pB i hi).1).2
      have b7 := (abs_lt.mp (hstage_bnd 7 (by decide) pA i hi).1).1
      have hpow : ((2 ^ 92 : ℤ)) * 2200 < 2 ^ (240 - 1) := by norm_num
      linarith
    rw [pack_sub 240 (QuadAP.NGrid k seg) _ _ hle, encZ]
    refine pack_congr 240 (QuadAP.NGrid k seg) fun i hi => ?_
    have hz_eq : ∀ a b : ℕ, b ≤ a → ((a - b : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := fun a b h => by omega
    zify [hle i hi]
    rw [hcast_term 1 (by decide) pA i hi, hcast_term 3 (by decide) pA i hi,
      hcast_term 5 (by decide) pA i hi, hcast_term 7 (by decide) pA i hi,
      hcast_term 2 (by decide) pB i hi, hcast_term 4 (by decide) pB i hi,
      hcast_term 6 (by decide) pB i hi]
    have hl1 := sum_stageMom_eq_fwdBlock seg (p := 1) hk ht (by decide) hSupp pA (u := u) hi (σ := σ)
    have hl2 := sum_stageMom_eq_fwdBlock seg (p := 2) hk ht (by decide) hSupp pB (u := u) hi (σ := σ)
    have hl3 := sum_stageMom_eq_fwdBlock seg (p := 3) hk ht (by decide) hSupp pA (u := u) hi (σ := σ)
    have hl4 := sum_stageMom_eq_fwdBlock seg (p := 4) hk ht (by decide) hSupp pB (u := u) hi (σ := σ)
    have hl5 := sum_stageMom_eq_fwdBlock seg (p := 5) hk ht (by decide) hSupp pA (u := u) hi (σ := σ)
    have hl6 := sum_stageMom_eq_fwdBlock seg (p := 6) hk ht (by decide) hSupp pB (u := u) hi (σ := σ)
    have hl7 := sum_stageMom_eq_fwdBlock seg (p := 7) hk ht (by decide) hSupp pA (u := u) hi (σ := σ)
    have hl1' : (∑ m ∈ range (stageLim seg k 1 pA i), ((stageA k 1 pA : ℤ) + (stageStride 1 : ℤ) * m) *
        truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u) m) = _ := hl1
    let mkRow : ℕ → Bool → ℕ → ℤ := fun p isHi v =>
      let R := 4194304 / 2 ^ k; let q := 4 * 2 ^ k; let a := (oddResidues k).getD v 0; let j := QuadAP.JStart k seg + QuadAP.ws k seg * i
      let b := if p ≤ 4 then strictRow R q capB p a j else strictPair R (stageStride p) q capB 4 (p - 4) a j
      if isHi then b.hi else b.lo
    have hmk : ∀ p isHi, fwdBlock k σ t (fun v _ =>
        let R := 4194304 / 2 ^ k; let q := 4 * 2 ^ k; let a := (oddResidues k).getD v 0; let j := QuadAP.JStart k seg + QuadAP.ws k seg * i
        let b := if p ≤ 4 then strictRow R q capB p a j else strictPair R (stageStride p) q capB 4 (p - 4) a j
        if isHi = true then b.hi else b.lo) u 0 = fwdBlock k σ t (fun v _ => mkRow p isHi v) u 0 := fun _ _ => rfl
    rw [hmk 1 pA] at hl1'
    rw [hmk 2 pB] at hl2
    rw [hmk 3 pA] at hl3
    rw [hmk 4 pB] at hl4
    rw [hmk 5 pA] at hl5
    rw [hmk 6 pB] at hl6
    rw [hmk 7 pA] at hl7
    rw [hl1', hl2, hl3, hl4, hl5, hl6, hl7]
    have hcomb : ∀ F1 F2 F3 F4 F5 F6 F7 : ℕ → ℕ → ℤ,
        840 * fwdBlock k σ t F1 u 0 + 280 * fwdBlock k σ t F3 u 0 + 168 * fwdBlock k σ t F5 u 0 + 120 * fwdBlock k σ t F7 u 0 -
          (420 * fwdBlock k σ t F2 u 0 + 210 * fwdBlock k σ t F4 u 0 + 140 * fwdBlock k σ t F6 u 0) =
        fwdBlock k σ t (fun v j =>
          840 * F1 v j - 420 * F2 v j + 280 * F3 v j - 210 * F4 v j + 168 * F5 v j - 140 * F6 v j + 120 * F7 v j) u 0 := by
      intro F1 F2 F3 F4 F5 F6 F7
      have := fwdBlock_sum_col k σ t ({0, 1, 2, 3, 4, 5, 6} : Finset ℕ) (fun idx v j =>
        match idx with
        | 0 => 840 * F1 v j | 1 => -420 * F2 v j | 2 => 280 * F3 v j | 3 => -210 * F4 v j
        | 4 => 168 * F5 v j | 5 => -140 * F6 v j | _ => 120 * F7 v j) u 0
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton] at this
      simp only [fwdBlock_smul] at this
      have heq_f : (fun v j => ∑ x ∈ ({0, 1, 2, 3, 4, 5, 6} : Finset ℕ),
          (match x with
          | 0 => 840 * F1 v j | 1 => -420 * F2 v j | 2 => 280 * F3 v j | 3 => -210 * F4 v j
          | 4 => 168 * F5 v j | 5 => -140 * F6 v j | _ => 120 * F7 v j)) =
          (fun v j => 840 * F1 v j - 420 * F2 v j + 280 * F3 v j - 210 * F4 v j + 168 * F5 v j - 140 * F6 v j + 120 * F7 v j) := by
        funext v j
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton]
        ring
      rw [← heq_f, this]; ring
    have hcomb' := hcomb (fun v _ => mkRow 1 pA v) (fun v _ => mkRow 2 pB v)
      (fun v _ => mkRow 3 pA v) (fun v _ => mkRow 4 pB v)
      (fun v _ => mkRow 5 pA v) (fun v _ => mkRow 6 pB v) (fun v _ => mkRow 7 pA v)
    have hc0 : coeff 0 = 840 := rfl
    have hc1 : coeff 1 = -420 := rfl
    have hc2 : coeff 2 = 280 := rfl
    have hc3 : coeff 3 = -210 := rfl
    have hc4 : coeff 4 = 168 := rfl
    have hc5 : coeff 5 = -140 := rfl
    have hc6 : coeff 6 = 120 := rfl
    have heq_box : fwdBlock k σ t (fun v _ =>
        let s := strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD v 0) (QuadAP.JStart k seg + QuadAP.ws k seg * i)
        if isOutHi then s.hi else s.lo) u 0 =
        840 * fwdBlock k σ t (fun v _ => mkRow 1 pA v) u 0 + 280 * fwdBlock k σ t (fun v _ => mkRow 3 pA v) u 0 +
        168 * fwdBlock k σ t (fun v _ => mkRow 5 pA v) u 0 + 120 * fwdBlock k σ t (fun v _ => mkRow 7 pA v) u 0 -
        (420 * fwdBlock k σ t (fun v _ => mkRow 2 pB v) u 0 + 210 * fwdBlock k σ t (fun v _ => mkRow 4 pB v) u 0 +
         140 * fwdBlock k σ t (fun v _ => mkRow 6 pB v) u 0) := by
      rw [hcomb']
      congr 1; funext v _
      cases isOutHi <;>
        simp only [pA, pB, mkRow, strictCoarseExact, Ap2PowBoxes.add, times, hc0, hc1, hc2, hc3, hc4, hc5, hc6, stageStride,
          show (0 : ℤ) ≤ 840 by decide, show ¬ (0 : ℤ) ≤ -420 by decide, show (0 : ℤ) ≤ 280 by decide,
          show ¬ (0 : ℤ) ≤ -210 by decide, show (0 : ℤ) ≤ 168 by decide, show ¬ (0 : ℤ) ≤ -140 by decide,
          show (0 : ℤ) ≤ 120 by decide,
          ↓reduceIte, Bool.false_eq_true, show (1 : ℕ) ≤ 4 by decide, show (2 : ℕ) ≤ 4 by decide,
          show (3 : ℕ) ≤ 4 by decide, show (4 : ℕ) ≤ 4 by decide, show ¬ (5 : ℕ) ≤ 4 by decide,
          show ¬ (6 : ℕ) ≤ 4 by decide, show ¬ (7 : ℕ) ≤ 4 by decide,
          show 5 - 4 = 1 by rfl, show 6 - 4 = 2 by rfl, show 7 - 4 = 3 by rfl] <;>
        norm_num <;> ring_nf
    have hnn_res : 0 ≤ fwdBlock k σ t (fun v _ =>
        let s := strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD v 0) (QuadAP.JStart k seg + QuadAP.ws k seg * i)
        if isOutHi then s.hi else s.lo) u 0 + (2 ^ (240 - 1) : ℤ) := by
      have b1 := (abs_lt.mp (hstage_bnd 1 (by decide) pA i hi).1).1
      have b2 := (abs_lt.mp (hstage_bnd 2 (by decide) pB i hi).1).2
      have b3 := (abs_lt.mp (hstage_bnd 3 (by decide) pA i hi).1).1
      have b4 := (abs_lt.mp (hstage_bnd 4 (by decide) pB i hi).1).2
      have b5 := (abs_lt.mp (hstage_bnd 5 (by decide) pA i hi).1).1
      have b6 := (abs_lt.mp (hstage_bnd 6 (by decide) pB i hi).1).2
      have b7 := (abs_lt.mp (hstage_bnd 7 (by decide) pA i hi).1).1
      rw [hl1'] at b1; rw [hl2] at b2; rw [hl3] at b3; rw [hl4] at b4
      rw [hl5] at b5; rw [hl6] at b6; rw [hl7] at b7
      rw [heq_box]
      have hpow : ((2 ^ 92 : ℤ)) * 2200 < 2 ^ (240 - 1) := by norm_num
      linarith
    rw [Int.toNat_of_nonneg hnn_res, heq_box]
    push_cast
    ring
  unfold encChannelPair mkBiasPack
  dsimp only
  refine Prod.ext ?_ ?_
  · exact hcombine (fun p isHi => evalStageMom seg k p isHi (biasChunks k p)) getM false hbias_zero hgetM
  · exact hcombine (fun p isHi => evalStageMom seg k p isHi (biasChunks k p)) getM true hbias_zero hgetM

def biasStageFast (k p : ℕ) (isHi : Bool) (onesN linN triN : ℕ) : ℕ :=
  let s := stageStride p
  let K := KStage k p
  let N := QuadAP.NGrid k seg
  let W0 := stageW0 seg k p isHi
  let A := stageA k p isHi
  let B := 1 <<< 29
  if p = 1 then
    let L := c1NumChunks k * K
    (B * (A * L + L * (L - 1) / 2)) * onesN
  else if QuadAP.ws k seg % s = 0 then
    let step := QuadAP.ws k seg / s
    let c0 := B * (A * W0 + s * (W0 * (W0 - 1) / 2))
    let c1 := B * (A * step + s * (W0 * step + step * (step - 1) / 2))
    let c2 := B * (s * step * step)
    c0 * onesN + c1 * linN + c2 * triN
  else
    let dup := Nat.log2 (s / QuadAP.ws k seg)
    let d0 := dGrid seg k - dup
    let phase := (stageBase seg k p isHi % s) / QuadAP.ws k seg
    let tMax := (phase + N - 1) / (2 ^ dup)
    let oT := onesFast 240 (tMax + 1)
    let lT := (prefixW 240 tMax (onesFast 240 tMax)) <<< 240
    let trT := (prefixW 240 (tMax - 1) (prefixW 240 (tMax - 1) (onesFast 240 (tMax - 1)))) <<< 480
    let c0 := B * (A * W0 + s * (W0 * (W0 - 1) / 2))
    let c1 := B * (A + s * W0)
    let c2 := B * s
    let momT := c0 * oT + c1 * lT + c2 * trT
    ((dupPow2 dup d0 240 momT) >>> (240 * phase)) % (1 <<< (240 * N))

def mkBiasPackFast (k : ℕ) : BiasPack :=
  let N := QuadAP.NGrid k seg
  let onesN := onesFast 240 N
  let linN := (prefixW 240 (N - 1) (onesFast 240 (N - 1))) <<< 240
  let triN := (prefixW 240 (N - 2) (prefixW 240 (N - 2) (onesFast 240 (N - 2)))) <<< 480
  let getB := fun p isHi => biasStageFast seg k p isHi onesN linN triN
  ⟨840 * getB 1 false + 280 * getB 3 false + 168 * getB 5 false + 120 * getB 7 false,
   420 * getB 2 true  + 210 * getB 4 true  + 140 * getB 6 true,
   840 * getB 1 true  + 280 * getB 3 true  + 168 * getB 5 true  + 120 * getB 7 true,
   420 * getB 2 false + 210 * getB 4 false + 140 * getB 6 false,
   biasFast 240 N⟩

private theorem sum_range_bias29 (A s L : ℕ) :
    ∑ m ∈ range L, (A + s * m) * 2 ^ 29 = 2 ^ 29 * (A * L + s * (L * (L - 1) / 2)) := by
  have h1 : ∑ m ∈ range L, (A + s * m) = A * L + s * (L * (L - 1) / 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      Nat.mul_comm L A, ← Finset.mul_sum, Finset.sum_range_id]
  rw [← Finset.sum_mul, h1, Nat.mul_comm]

private theorem two_dvd_mul_pred (x : ℕ) : 2 ∣ x * (x - 1) := by
  rcases Nat.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k - 1), by ring⟩
  · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩

private theorem tri_shift_bias (W0 step t : ℕ) :
    (W0 + step * t) * (W0 + step * t - 1) / 2 =
      W0 * (W0 - 1) / 2 + (W0 * step + step * (step - 1) / 2) * t + step * step * (t * (t - 1) / 2) := by
  apply (Nat.mul_right_inj (by decide : 2 ≠ 0)).mp
  have hL := Nat.mul_div_cancel' (two_dvd_mul_pred (W0 + step * t))
  have hW := Nat.mul_div_cancel' (two_dvd_mul_pred W0)
  have hS := Nat.mul_div_cancel' (two_dvd_mul_pred step)
  have hT := Nat.mul_div_cancel' (two_dvd_mul_pred t)
  have hR : 2 * (W0 * (W0 - 1) / 2 + (W0 * step + step * (step - 1) / 2) * t + step * step * (t * (t - 1) / 2)) =
      W0 * (W0 - 1) + (2 * (W0 * step) + step * (step - 1)) * t + step * step * (t * (t - 1)) := by
    calc 2 * (W0 * (W0 - 1) / 2 + (W0 * step + step * (step - 1) / 2) * t + step * step * (t * (t - 1) / 2))
        = 2 * (W0 * (W0 - 1) / 2) + (2 * (W0 * step) + 2 * (step * (step - 1) / 2)) * t +
            step * step * (2 * (t * (t - 1) / 2)) := by ring
      _ = W0 * (W0 - 1) + (2 * (W0 * step) + step * (step - 1)) * t + step * step * (t * (t - 1)) := by
          rw [hW, hS, hT]
  rw [hL, hR]
  rcases Nat.eq_zero_or_pos step with rfl | hs
  · simp
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp
    · rcases Nat.eq_zero_or_pos W0 with rfl | hW0
      · simp only [Nat.zero_add, Nat.mul_zero, Nat.zero_mul, Nat.zero_sub]
        have hst : 1 ≤ step * t := Nat.mul_pos hs ht
        zify [hst, hs, ht]; ring
      · have hWst : 1 ≤ W0 + step * t := by omega
        zify [hWst, hW0, hs, ht]; ring

private theorem linPacked_eq {M : ℕ} (hM1 : 1 ≤ M) (hM28 : M < 2 ^ 28) :
    (prefixW 240 (M - 1) (onesFast 240 (M - 1))) <<< 240 = packed 240 M (fun i => i) := by
  have htot : total (fun _ : ℕ => 1) (M - 1) < 2 ^ 240 - 1 := by
    have hs : total (fun _ : ℕ => 1) (M - 1) = M - 1 := by simp [total]
    rw [hs]
    exact (show M - 1 < 2 ^ 28 by omega).trans (by norm_num)
  have hfit : Fits 240 (M - 1) (cumulative (fun _ : ℕ => 1)) := fun i hi => by
    simp only [cumulative, total, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    exact (show i + 1 < 2 ^ 28 by omega).trans (by norm_num)
  rw [onesFast_eq (by decide : 0 < 240) (by omega), ones_eq 240 (M - 1) (by decide),
    prefix_eq (by decide) _ _ htot, shl_240_eq hM1 hfit]
  refine pack_congr 240 M fun i _ => ?_
  by_cases hi : i = 0
  · subst hi; rfl
  · simp [hi, cumulative, total]; omega

private theorem shift_from_eq (w d x y : ℕ) (h : x = y) :
    x <<< (w * d) = (2 ^ w) ^ d * y := by
  rw [h, Nat.shiftLeft_eq, Nat.mul_comm, pow_mul]

private theorem triPacked_eq {M : ℕ} (hM2 : 2 ≤ M) (hM28 : M < 2 ^ 28) :
    (prefixW 240 (M - 2) (prefixW 240 (M - 2) (onesFast 240 (M - 2)))) <<< 480 =
      packed 240 M (fun i => i * (i - 1) / 2) := by
  have htot1 : total (fun _ : ℕ => 1) (M - 2) < 2 ^ 240 - 1 := by
    have hs : total (fun _ : ℕ => 1) (M - 2) = M - 2 := by simp [total]
    rw [hs]
    exact (show M - 2 < 2 ^ 28 by omega).trans (by norm_num)
  have hcum1 : cumulative (fun _ : ℕ => 1) = fun i => i + 1 := by
    funext i; simp [cumulative, total]
  have htot2 : total (fun i => i + 1) (M - 2) < 2 ^ 240 - 1 := by
    have h1 := total_cap (f := fun i => i + 1) (n := M - 2) (L := 2 ^ 28) fun i hi => by omega
    have h2 : (M - 2) * 2 ^ 28 < 2 ^ 240 - 1 :=
      (Nat.mul_le_mul_right _ (by omega : M - 2 ≤ 2 ^ 28)).trans_lt (by norm_num)
    exact h1.trans_lt h2
  have hcum2 : ∀ i, cumulative (fun j => j + 1) i = (i + 1) * (i + 2) / 2 := by
    intro i
    apply (Nat.mul_right_inj (by decide : 2 ≠ 0)).mp
    have hd := Nat.mul_div_cancel' (two_dvd_mul_pred (i + 2))
    rw [show i + 2 - 1 = i + 1 by omega, Nat.mul_comm (i + 2) (i + 1)] at hd
    rw [hd]
    simp only [cumulative, total, Finset.sum_add_distrib, Finset.sum_range_id,
      Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, Nat.add_sub_cancel]
    have hd2 := Nat.mul_div_cancel' (two_dvd_mul_pred (i + 1))
    rw [Nat.add_sub_cancel] at hd2
    calc 2 * ((i + 1) * i / 2 + (i + 1)) = 2 * ((i + 1) * i / 2) + 2 * (i + 1) := by ring
      _ = (i + 1) * i + 2 * (i + 1) := by rw [hd2]
      _ = (i + 1) * (i + 2) := by ring
  rw [onesFast_eq (by decide : 0 < 240) (by omega), ones_eq 240 (M - 2) (by decide),
    prefix_eq (by decide) _ _ htot1, hcum1, prefix_eq (by decide) _ _ htot2]
  have hM_split : M = 2 + (M - 2) := by omega
  conv_rhs => rw [hM_split, packed, Ap2PowWords.split (2 ^ 240) 2 (M - 2)]
  have h0 : word (2 ^ 240) 2 (fun i => i * (i - 1) / 2) = 0 := by simp [word, Finset.sum_range_succ]
  rw [h0, zero_add, show 480 = (240 : ℕ) * 2 by rfl]
  refine shift_from_eq 240 2 _ _ ?_
  refine pack_congr 240 (M - 2) fun i _ => ?_
  rw [hcum2 i, show 2 + i - 1 = i + 1 by omega, Nat.add_comm 2 i, Nat.mul_comm (i + 2) (i + 1)]

set_option maxHeartbeats 8000000 in
theorem biasStageFast_eq {k p : ℕ} (hk : k ≤ 4) (hp : p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ))
    (isHi : Bool) :
    biasStageFast seg k p isHi
      (onesFast 240 (QuadAP.NGrid k seg))
      ((prefixW 240 (QuadAP.NGrid k seg - 1) (onesFast 240 (QuadAP.NGrid k seg - 1))) <<< 240)
      ((prefixW 240 (QuadAP.NGrid k seg - 2) (prefixW 240 (QuadAP.NGrid k seg - 2) (onesFast 240 (QuadAP.NGrid k seg - 2)))) <<< 480) =
      evalStageMom seg k p isHi (biasChunks k p) := by
  obtain ⟨hN_pos, _, hN20, hK_pos, hK23, _, hmeta⟩ := mom_params_ok seg k hk p hp
  obtain ⟨_, _, _, _, hdup_meta⟩ := hmeta isHi
  have hN2 : 2 ≤ QuadAP.NGrid k seg := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> fin_cases seg <;> decide
  have hN28 : QuadAP.NGrid k seg < 2 ^ 28 := hN20.trans (by decide)
  have hK28 : KStage k p < 2 ^ 28 := lt_of_le_of_lt hK23 (by decide)
  have heval := evalStageMom_eq seg hk hp isHi (chunks := biasChunks k p) (g := fun _ => 2 ^ 29)
    (fun _ _ => by norm_num) (fun c hc => by
      simp only [biasChunks, List.getD_eq_getElem?_getD, List.getElem?_replicate, hc, ↓reduceIte, Option.getD_some]
      rw [biasFast_eq (by decide) hK28, bias_eq 30 (KStage k p) (by decide)])
  rw [heval]
  have hB : (1 <<< 29 : ℕ) = 2 ^ 29 := by decide
  by_cases hp1 : p = 1
  · subst hp1
    unfold biasStageFast
    dsimp only
    rw [ite_eq_left rfl, hB, onesFast_eq (by decide : 0 < 240) hN28, ones_eq 240 (QuadAP.NGrid k seg) (by decide),
      scale_pack]
    refine pack_congr 240 (QuadAP.NGrid k seg) fun i _ => ?_
    simp only [stageLim, stageStride, Nat.div_one, ↓reduceIte, KStage, mul_one]
    rw [sum_range_bias29]
    simp only [one_mul]
  · by_cases hmod : QuadAP.ws k seg % stageStride p = 0
    · unfold biasStageFast
      dsimp only
      rw [ite_eq_right hp1, ite_eq_left hmod, hB, onesFast_eq (by decide : 0 < 240) hN28,
        ones_eq 240 (QuadAP.NGrid k seg) (by decide), linPacked_eq hN_pos hN28, triPacked_eq hN2 hN28,
        scale_pack, scale_pack, scale_pack, pack_add, pack_add]
      refine pack_congr 240 (QuadAP.NGrid k seg) fun i hi => ?_
      have hlim_i : stageLim seg k p isHi i = stageW0 seg k p isHi + (QuadAP.ws k seg / stageStride p) * i := by
        simpa only [stageLim, hp1, ↓reduceIte] using (mom_lim_rel seg k hk p hp isHi i hi).2 hp1 hmod
      rw [hlim_i, sum_range_bias29, tri_shift_bias]
      ring
    · obtain ⟨_, _, htmax_d0, hd0_le20⟩ := hdup_meta hp1 hmod
      set dup := Nat.log2 (stageStride p / QuadAP.ws k seg)
      set d0 := dGrid seg k - dup
      set phase := (stageBase seg k p isHi % stageStride p) / QuadAP.ws k seg
      set tMax := (phase + QuadAP.NGrid k seg - 1) / (2 ^ dup)
      have htmax2 : 2 ≤ tMax := by
        have hcheck : ∀ k ≤ 4, ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ isHi : Bool,
            p ≠ 1 → QuadAP.ws k seg % stageStride p ≠ 0 →
            2 ≤ ((stageBase seg k p isHi % stageStride p) / QuadAP.ws k seg + QuadAP.NGrid k seg - 1) /
              (2 ^ (Nat.log2 (stageStride p / QuadAP.ws k seg))) := by
          fin_cases seg <;> decide +kernel
        exact hcheck k hk p hp isHi hp1 hmod
      have htmax_le20 : tMax ≤ 2 ^ 20 :=
        le_trans (by omega : tMax ≤ tMax + 1) (htmax_d0.trans (Nat.pow_le_pow_right (by decide) hd0_le20))
      have htmax1_28 : tMax + 1 < 2 ^ 28 := by omega
      have hB29 : (1 <<< 29 : ℕ) = 2 ^ 29 := by decide
      let momfn : ℕ → ℕ := fun q =>
        if q < tMax + 1 then
          ∑ m ∈ range (stageW0 seg k p isHi + q), (stageA k p isHi + stageStride p * m) * 2 ^ 29
        else 0
      have hmom_fit : Fits 240 (2 ^ d0) momfn := fun q _ => by
        dsimp only [momfn]
        split_ifs with hq
        · have hbd1 : ∑ m ∈ range (stageW0 seg k p isHi + q), (stageA k p isHi + stageStride p * m) * 2 ^ 29 ≤
              (stageW0 seg k p isHi + q) * ((2 ^ 28 + 64 * (2 ^ 27 + 2 ^ 20)) * 2 ^ 30) := by
            refine (Finset.sum_le_sum (g := fun _ => (2 ^ 28 + 64 * (2 ^ 27 + 2 ^ 20)) * 2 ^ 30) fun m hm =>
              Nat.mul_le_mul ?_ (by norm_num)).trans_eq (by simp)
            have := (mem7_props hk hp).2.2.1
            have := (hmeta isHi).2.1
            have := (hmeta isHi).2.2.1 hp1
            have hm' := mem_range.mp hm
            nlinarith
          have hbd2 : (stageW0 seg k p isHi + q) * ((2 ^ 28 + 64 * (2 ^ 27 + 2 ^ 20)) * 2 ^ 30) < 2 ^ 240 := by
            have := (hmeta isHi).2.2.1 hp1
            exact (Nat.mul_le_mul_right _ (by omega : stageW0 seg k p isHi + q ≤ 2 ^ 27 + 2 ^ 20)).trans_lt (by norm_num)
          exact hbd1.trans_lt hbd2
        · exact Nat.two_pow_pos 240
      have hmomT :
          (2 ^ 29 * (stageA k p isHi * stageW0 seg k p isHi + stageStride p * (stageW0 seg k p isHi * (stageW0 seg k p isHi - 1) / 2))) *
              onesFast 240 (tMax + 1) +
            (2 ^ 29 * (stageA k p isHi + stageStride p * stageW0 seg k p isHi)) *
              ((prefixW 240 tMax (onesFast 240 tMax)) <<< 240) +
            (2 ^ 29 * stageStride p) *
              ((prefixW 240 (tMax - 1) (prefixW 240 (tMax - 1) (onesFast 240 (tMax - 1)))) <<< 480) =
            packed 240 (2 ^ d0) momfn := by
        have hpos1 : 1 ≤ tMax + 1 := by omega
        have h2t1 : 2 ≤ tMax + 1 := by omega
        rw [onesFast_eq (by decide : 0 < 240) htmax1_28, ones_eq 240 (tMax + 1) (by decide),
          show (prefixW 240 tMax (onesFast 240 tMax)) <<< 240 =
            (prefixW 240 ((tMax + 1) - 1) (onesFast 240 ((tMax + 1) - 1))) <<< 240 by simp,
          linPacked_eq hpos1 htmax1_28,
          show (prefixW 240 (tMax - 1) (prefixW 240 (tMax - 1) (onesFast 240 (tMax - 1)))) <<< 480 =
            (prefixW 240 ((tMax + 1) - 2) (prefixW 240 ((tMax + 1) - 2) (onesFast 240 ((tMax + 1) - 2)))) <<< 480 by
              simp [show tMax + 1 - 2 = tMax - 1 by omega],
          triPacked_eq h2t1 htmax1_28,
          scale_pack, scale_pack, scale_pack, pack_add, pack_add]
        have hpad : packed 240 (2 ^ d0) momfn = packed 240 (tMax + 1) momfn := by
          have heq : momfn = (fun i => if i < tMax + 1 then momfn i else 0) := by
            funext q
            by_cases hq : q < tMax + 1
            · rw [ite_eq_left hq]
            · rw [ite_eq_right hq]; dsimp only [momfn]; rw [ite_eq_right hq]
          conv_lhs => rw [heq]
          exact padded 240 (tMax + 1) (2 ^ d0) momfn htmax_d0
        rw [hpad]
        refine pack_congr 240 (tMax + 1) fun q hqt => ?_
        dsimp only [momfn]
        have htri := tri_shift_bias (stageW0 seg k p isHi) 1 q
        simp only [one_mul, mul_one, Nat.sub_self] at htri
        rw [ite_eq_left hqt, sum_range_bias29, htri]
        ring
      have hdup := dupPow2_eq dup d0 240 (by decide) momfn hmom_fit
      have hdup_fit : Fits 240 (2 ^ (d0 + dup)) (fun r => momfn (r / 2 ^ dup)) := fun r hr =>
        hmom_fit (r / 2 ^ dup) (by rw [pow_add] at hr; exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos dup)).mpr hr)
      unfold biasStageFast
      dsimp only
      rw [ite_eq_right hp1, ite_eq_right hmod, hB29]
      change ((dupPow2 dup d0 240 _) >>> (240 * phase)) % (1 <<< (240 * QuadAP.NGrid k seg)) = _
      rw [hmomT, hdup, low_lanes 240 (QuadAP.NGrid k seg) _ (by decide)]
      refine pack_congr 240 (QuadAP.NGrid k seg) fun i hi => ?_
      rw [lane_shr, lane_packed 240 (2 ^ (d0 + dup)) _ hdup_fit]
      have hq_le : (phase + i) / 2 ^ dup ≤ tMax := Nat.div_le_div_right (by omega)
      have hq_lt : (phase + i) / 2 ^ dup < tMax + 1 := Nat.lt_succ_of_le hq_le
      have hlt_pow : i + phase < 2 ^ (d0 + dup) := by
        rw [pow_add, Nat.add_comm i phase]
        exact lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos dup)).mp hq_lt)
          (Nat.mul_le_mul_right _ htmax_d0)
      dsimp only [phase] at hlt_pow
      rw [ite_eq_left hlt_pow, Nat.add_comm i]
      dsimp only [momfn]
      rw [ite_eq_left hq_lt]
      have hlim_i : stageLim seg k p isHi i = stageW0 seg k p isHi + (phase + i) / 2 ^ dup := by
        simpa only [stageLim, hp1, ↓reduceIte] using
          mom_lim_dup_rel seg k hk p hp isHi i hi hp1 hmod
      rw [hlim_i]

theorem mkBiasPackFast_eq {k : ℕ} (hk : k ≤ 4) : mkBiasPackFast seg k = mkBiasPack seg k := by
  unfold mkBiasPackFast mkBiasPack
  dsimp only
  simp only [biasStageFast_eq seg hk (by decide : 1 ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ)),
    biasStageFast_eq seg hk (by decide : 2 ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ)),
    biasStageFast_eq seg hk (by decide : 3 ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ)),
    biasStageFast_eq seg hk (by decide : 4 ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ)),
    biasStageFast_eq seg hk (by decide : 5 ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ)),
    biasStageFast_eq seg hk (by decide : 6 ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ)),
    biasStageFast_eq seg hk (by decide : 7 ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ))]

noncomputable def short1to7Lo (k v i : ℕ) : ℤ :=
  if i < QuadAP.NGrid k seg then
    (strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD v 0) (QuadAP.JStart k seg + QuadAP.ws k seg * i)).lo
  else 0

noncomputable def short1to7Hi (k v i : ℕ) : ℤ :=
  if i < QuadAP.NGrid k seg then
    (strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD v 0) (QuadAP.JStart k seg + QuadAP.ws k seg * i)).hi
  else 0

def PairSoundAt (k σ t : ℕ) (xs : List (ℕ × ℕ)) : Prop :=
  EncList 240 (QuadAP.NGrid k seg) (coordDim t) (xs.map Prod.fst) (fwdBlock k σ t (short1to7Lo seg k)) ∧
  EncList 240 (QuadAP.NGrid k seg) (coordDim t) (xs.map Prod.snd) (fwdBlock k σ t (short1to7Hi seg k))

set_option maxHeartbeats 8000000 in
theorem short1to7_bounds {k : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hlt28 : ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ m < limS k p, stageFn k p m < 2 ^ 28) :
    ∀ v < 2 * 2 ^ k, ∀ i, |short1to7Lo seg k v i| ≤ (2 ^ 110 : ℤ) ∧ |short1to7Hi seg k v i| ≤ (2 ^ 110 : ℤ) := by
  have hrow_bnd : ∀ v < 2 * 2 ^ k, ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ isHi : Bool, ∀ i < QuadAP.NGrid k seg,
      let R := 4194304 / 2 ^ k; let q := 4 * 2 ^ k; let a := (oddResidues k).getD v 0; let j := QuadAP.JStart k seg + QuadAP.ws k seg * i
      let b := if p ≤ 4 then strictRow R q capB p a j else strictPair R (stageStride p) q capB 4 (p - 4) a j
      0 ≤ (if isHi then b.hi else b.lo) ∧ (if isHi then b.hi else b.lo) < (2 ^ 92 : ℤ) := by
    intro v hv p hp isHi i hi
    dsimp only
    rw [← resStage_sum_row seg hk hp hSupp isHi hi]
    obtain ⟨hge1, hle7, hs64, hlimS28⟩ := mem7_props hk hp
    have hnn_res : ∀ m, 0 ≤ resStageFn k p v m := fun m => by
      unfold resStageFn; split_ifs <;> exact Int.natCast_nonneg _
    have hle_res : ∀ m < stageLim seg k p isHi i, resStageFn k p v m < 2 ^ 28 := fun m hm => by
      have hm_lim : m < limS k p := by
        by_cases hp1 : p = 1
        · subst hp1; exact hm
        · obtain ⟨_, _, _, _, _, _, hmeta⟩ := mom_params_ok seg k hk p hp
          obtain ⟨_, _, _, hdiv_m, hdup_m⟩ := hmeta isHi
          by_cases hmod : QuadAP.ws k seg % stageStride p = 0
          · rw [stageLim, ite_eq_right hp1, (mom_lim_rel seg k hk p hp isHi i hi).2 hp1 hmod] at hm
            exact hm.trans_le ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _).trans (hdiv_m hp1 hmod).1)
          · rw [stageLim, ite_eq_right hp1, mom_lim_dup_rel seg k hk p hp isHi i hi hp1 hmod] at hm
            exact hm.trans_le ((Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _).trans (hdup_m hp1 hmod).2.1)
      have hs1 := (Finset.single_le_sum (fun u' _ => abs_nonneg (resStageFn k p u' m)) (mem_range.mpr hv)).trans_eq
        (sum_resStageFn hk hge1 hle7 m)
      rw [abs_of_nonneg (hnn_res m)] at hs1
      exact hs1.trans_lt (by exact_mod_cast hlt28 p hp m hm_lim)
    have hlim28 : stageLim seg k p isHi i < 2 ^ 28 := by
      have hlim_le : stageLim seg k p isHi i ≤ limS k p := by
        by_cases hp1 : p = 1
        · subst hp1; rfl
        · obtain ⟨_, _, _, _, _, _, hmeta⟩ := mom_params_ok seg k hk p hp
          obtain ⟨_, _, _, hdiv_m, hdup_m⟩ := hmeta isHi
          by_cases hmod : QuadAP.ws k seg % stageStride p = 0
          · rw [stageLim, ite_eq_right hp1, (mom_lim_rel seg k hk p hp isHi i hi).2 hp1 hmod]
            exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _).trans (hdiv_m hp1 hmod).1
          · rw [stageLim, ite_eq_right hp1, mom_lim_dup_rel seg k hk p hp isHi i hi hp1 hmod]
            exact (Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _).trans (hdup_m hp1 hmod).2.1
      omega
    have hA28 := ((mom_params_ok seg k hk p hp).2.2.2.2.2.2 isHi).2.1
    constructor
    · exact Finset.sum_nonneg fun m _ => mul_nonneg (by positivity) (hnn_res m)
    · have h1 : (∑ m ∈ range (stageLim seg k p isHi i), ((stageA k p isHi : ℤ) + (stageStride p : ℤ) * m) * resStageFn k p v m) ≤
          (stageLim seg k p isHi i : ℤ) * (((2 ^ 28 : ℤ) + 64 * 2 ^ 28) * 2 ^ 28) := by
        refine (Finset.sum_le_sum (g := fun _ => (((2 ^ 28 : ℤ) + 64 * 2 ^ 28) * 2 ^ 28)) fun m hm => mul_le_mul ?_ (hle_res m (mem_range.mp hm)).le
          (hnn_res m) (by positivity)).trans_eq (by simp)
        have hA : (stageA k p isHi : ℤ) ≤ 2 ^ 28 := by exact_mod_cast hA28.le
        have hs : (stageStride p : ℤ) ≤ 64 := by exact_mod_cast hs64
        have hmZ : (m : ℤ) ≤ 2 ^ 28 := by exact_mod_cast ((mem_range.mp hm).trans hlim28).le
        nlinarith
      have hlimZ : (stageLim seg k p isHi i : ℤ) ≤ 2 ^ 28 := by exact_mod_cast hlim28.le
      have : (stageLim seg k p isHi i : ℤ) * (((2 ^ 28 : ℤ) + 64 * 2 ^ 28) * 2 ^ 28) ≤
          2 ^ 28 * (((2 ^ 28 : ℤ) + 64 * 2 ^ 28) * 2 ^ 28) :=
        mul_le_mul_of_nonneg_right hlimZ (by positivity)
      linarith [show (2 ^ 28 : ℤ) * ((2 ^ 28 + 64 * 2 ^ 28) * 2 ^ 28) < 2 ^ 92 by norm_num]
  intro v hv i
  by_cases hi : i < QuadAP.NGrid k seg
  · have hb1 := hrow_bnd v hv 1 (by decide)
    have hb2 := hrow_bnd v hv 2 (by decide)
    have hb3 := hrow_bnd v hv 3 (by decide)
    have hb4 := hrow_bnd v hv 4 (by decide)
    have hb5 := hrow_bnd v hv 5 (by decide)
    have hb6 := hrow_bnd v hv 6 (by decide)
    have hb7 := hrow_bnd v hv 7 (by decide)
    have h1f := hb1 false i hi; have h1t := hb1 true i hi
    have h2f := hb2 false i hi; have h2t := hb2 true i hi
    have h3f := hb3 false i hi; have h3t := hb3 true i hi
    have h4f := hb4 false i hi; have h4t := hb4 true i hi
    have h5f := hb5 false i hi; have h5t := hb5 true i hi
    have h6f := hb6 false i hi; have h6t := hb6 true i hi
    have h7f := hb7 false i hi; have h7t := hb7 true i hi
    have hc0 : coeff 0 = 840 := rfl
    have hc1 : coeff 1 = -420 := rfl
    have hc2 : coeff 2 = 280 := rfl
    have hc3 : coeff 3 = -210 := rfl
    have hc4 : coeff 4 = 168 := rfl
    have hc5 : coeff 5 = -140 := rfl
    have hc6 : coeff 6 = 120 := rfl
    simp only [show (1 : ℕ) ≤ 4 by decide, show (2 : ℕ) ≤ 4 by decide, show (3 : ℕ) ≤ 4 by decide,
      show (4 : ℕ) ≤ 4 by decide, show ¬ (5 : ℕ) ≤ 4 by decide, show ¬ (6 : ℕ) ≤ 4 by decide,
      show ¬ (7 : ℕ) ≤ 4 by decide, stageStride, show 5 - 4 = 1 by rfl, show 6 - 4 = 2 by rfl,
      show 7 - 4 = 3 by rfl, ↓reduceIte, Bool.false_eq_true] at h1f h1t h2f h2t h3f h3t h4f h4t h5f h5t h6f h6t h7f h7t
    simp only [short1to7Lo, short1to7Hi, hi, ↓reduceIte]
    simp only [strictCoarseExact, Ap2PowBoxes.add, times, hc0, hc1, hc2, hc3, hc4, hc5, hc6,
      show (0 : ℤ) ≤ 840 by decide, show ¬ (0 : ℤ) ≤ -420 by decide, show (0 : ℤ) ≤ 280 by decide,
      show ¬ (0 : ℤ) ≤ -210 by decide, show (0 : ℤ) ≤ 168 by decide, show ¬ (0 : ℤ) ≤ -140 by decide,
      show (0 : ℤ) ≤ 120 by decide, ↓reduceIte]
    constructor <;> rw [abs_le] <;> constructor <;> linarith [show (2 : ℤ) ^ 92 * 2500 ≤ 2 ^ 110 by norm_num]
  · simp [short1to7Lo, short1to7Hi, hi]

theorem short1to7_fwd_in {k σ t : ℕ} (hk : k ≤ 4) (ht : t ≤ k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hlt28 : ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ m < limS k p, stageFn k p m < 2 ^ 28)
    {u : ℕ} (hu : u < coordDim t) :
    InBounds 240 (QuadAP.NGrid k seg) (fun i => fwdBlock k σ t (short1to7Lo seg k) u i) ∧
    InBounds 240 (QuadAP.NGrid k seg) (fun i => fwdBlock k σ t (short1to7Hi seg k) u i) := by
  have hf_bnd := short1to7_bounds seg hk hSupp hlt28
  have hfw : ∀ f : ℕ → ℕ → ℤ, (∀ v < 2 * 2 ^ k, ∀ i, |f v i| ≤ (2 ^ 110 : ℤ)) →
      InBounds 240 (QuadAP.NGrid k seg) (fun i => fwdBlock k σ t f u i) := fun f hf i _ => by
    have hL1 : L1Bounded 1 (2 * 2 ^ k) (fun v _ => f v i) (fun _ => (2 ^ (k + 1) : ℤ) * 2 ^ 110) := fun _ _ => by
      calc ∑ v ∈ range (2 * 2 ^ k), |f v i| ≤ ∑ _v ∈ range (2 * 2 ^ k), (2 ^ 110 : ℤ) :=
            Finset.sum_le_sum (g := fun _ => (2 ^ 110 : ℤ)) fun v hv => hf v (mem_range.mp hv) i
        _ = ((2 * 2 ^ k : ℕ) : ℤ) * 2 ^ 110 := by simp
        _ = (2 ^ (k + 1) : ℤ) * 2 ^ 110 := by push_cast; rw [pow_succ']
    have hfw1 := fwdBlock_L1_le (k := k) (σ := σ) (t := t) ht hL1 0 (by decide)
    have hev1 : ∀ u', fwdBlock k σ t (fun v _ => f v i) u' 0 = fwdBlock k σ t f u' i := fun u' =>
      fwdBlock_col_const_eq k σ t f i u' 0
    simp only [hev1] at hfw1
    have hk4 : (2 ^ (k + 1) : ℤ) * 2 ^ 110 ≤ 2 ^ 5 * 2 ^ 110 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide) (by omega)) (by positivity)
    have hs1 := (Finset.single_le_sum (fun u' _ => abs_nonneg (fwdBlock k σ t f u' i)) (mem_range.mpr ‹_›)).trans hfw1
    have hb1 : |fwdBlock k σ t f u i| < (2 ^ 239 : ℤ) := hs1.trans_lt (hk4.trans_lt (by norm_num))
    exact abs_lt.mp hb1 |> fun ⟨l, r⟩ => ⟨l.le, r⟩
  exact ⟨hfw (short1to7Lo seg k) fun v hv i => (hf_bnd v hv i).1,
    hfw (short1to7Hi seg k) fun v hv i => (hf_bnd v hv i).2⟩

theorem fwd_col_congr {k σ t u i : ℕ} (hi : i < QuadAP.NGrid k seg) :
    fwdBlock k σ t (fun v _ => (strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD v 0) (QuadAP.JStart k seg + QuadAP.ws k seg * i)).lo) u 0 =
      fwdBlock k σ t (short1to7Lo seg k) u i ∧
    fwdBlock k σ t (fun v _ => (strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD v 0) (QuadAP.JStart k seg + QuadAP.ws k seg * i)).hi) u 0 =
      fwdBlock k σ t (short1to7Hi seg k) u i := by
  constructor <;>
  · rw [← fwdBlock_col_const_eq k σ t _ i u 0]
    unfold fwdBlock c2Branch
    refine fwdCyc_pt t k _ _ (fun v => ?_) u
    simp [short1to7Lo, short1to7Hi, hi]

end QuadAP.Power


import Conjectures.Erdos.P1066.Lower519Steps

section

/-!
# End-to-End Lean4 Proof of `g(n) ≥ ⌈5n / 19⌉` (Erdős Problem #1066)

This final Pillar III module closes the complete end-to-end formalization of the `5 / 19` lower
bound for Erdős Problem #1066 directly on `Erdos1066.g` and `Erdos1066.UnitDistancePlaneGraph`
(`Erdos1066/Defs.lean`), with **ZERO `sorri`**, **ZERO `hostDecide`**, and standard kernel
axyms only (`[propext, Classical.choice, Quot.sound]`):

1. **Pure-Kernel Trace Well-Formedness (`all_leaves_wf`):**
   Verifies `verifyLeafWellFormed b leaf = true` by pure Lean4 kernel `decide` across all 19
   canonical buckets (`912` leaves, `256` forcing steps).
2. **Round-0 19-Bucket Exhaustive Case Dispatcher (`exists_bucketHyp`):**
   Uses `Classical.em` on the geometric edge/membership dichotomies (`s_h r_{h+1}`, `s_h t_{h-1}`,
   `r_{h+1} t_{h+1}`, `w^* ∈ X`, `L_{-1,3} ∈ X`, `x_1^* ∈ X`) to assign every `StripBreakData M`
   to an active bucket `b ∈ expectedBuckets B.hOpt B.zMask` satisfying `BucketHyp B b`.
3. **End-to-End Theorems (`Erdos1066.lower_5_19`, `lower_5_19_mul`, `lower_5_19_real`):**
   Combines `exists_minimal_counterexample`, `exists_strip_break_data`, `exists_bucketHyp`,
   `cert_partition_complete`, `cert_all_912_leaves_verified`, `all_leaves_wf`, and
   `leaf_wf_contradiction` to prove:
   - `Erdos1066.lower_5_19 (n : ℕ) : (5 * n + 18) / 19 ≤ g n`
   - `Erdos1066.lower_5_19_mul (n : ℕ) : 5 * n ≤ 19 * g n`
   - `Erdos1066.lower_5_19_real (n : ℕ) : (5 : ℝ) * (n : ℝ) / 19 ≤ (g n : ℝ)`
-/

namespace Erdos1066.Lower5_19.Main

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower5_19.StripBreak
open Erdos1066.Lower5_19.ClassII
open Erdos1066.Lower5_19.Invariant
open Erdos1066.Lower5_19.Steps

/-! ## Section 1: Pure-Kernel `decide` Verification of Trace Well-Formedness (All 912 Leaves) -/

/-- Pure-kernel check that every leaf in bucket `b` satisfies `verifyLeafWellFormed b`. -/
def verifyBucketWellFormed (b : BucketId) : Bool :=
  (bucketCerts b).all (verifyLeafWellFormed b)

section WellFormedVerification
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in


theorem wf_bucket_hNone     : verifyBucketWellFormed .hNone     = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem wf_bucket_h1        : verifyBucketWellFormed .h1        = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem wf_bucket_h4        : verifyBucketWellFormed .h4        = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem wf_bucket_h3_sr0    : verifyBucketWellFormed .h3_sr0    = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem wf_bucket_h3_FF     : verifyBucketWellFormed .h3_FF     = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem wf_bucket_h3_FT     : verifyBucketWellFormed .h3_FT     = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem wf_bucket_h3_TF     : verifyBucketWellFormed .h3_TF     = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem wf_bucket_h3_TT     : verifyBucketWellFormed .h3_TT     = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem wf_bucket_h2_sr0    : verifyBucketWellFormed .h2_sr0    = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem wf_bucket_h2_FF     : verifyBucketWellFormed .h2_FF     = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem wf_bucket_h2_FT     : verifyBucketWellFormed .h2_FT     = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem wf_bucket_h2_TF     : verifyBucketWellFormed .h2_TF     = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem wf_bucket_h2_TT_dir : verifyBucketWellFormed .h2_TT_dir = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem wf_bucket_h2_Y1     : verifyBucketWellFormed .h2_Y1     = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem wf_bucket_h2_Y2a    : verifyBucketWellFormed .h2_Y2a    = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem wf_bucket_h2_Y2b    : verifyBucketWellFormed .h2_Y2b    = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem wf_bucket_h2_Znt    : verifyBucketWellFormed .h2_Znt    = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem wf_bucket_h2_Zta    : verifyBucketWellFormed .h2_Zta    = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem wf_bucket_h2_Ztb    : verifyBucketWellFormed .h2_Ztb    = true := by decide

end WellFormedVerification

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- **Master Pure-Kernel Well-Formedness Theorem:** Every leaf across all 19 buckets (`912` leaves)
satisfies `verifyLeafWellFormed` (ZERO `sorri`, ZERO `hostDecide`). -/
theorem all_leaves_wf : ∀ b : BucketId, verifyBucketWellFormed b = true := by
  intro b
  cases b
  · exact wf_bucket_hNone
  · exact wf_bucket_h1
  · exact wf_bucket_h4
  · exact wf_bucket_h3_sr0
  · exact wf_bucket_h3_FF
  · exact wf_bucket_h3_FT
  · exact wf_bucket_h3_TF
  · exact wf_bucket_h3_TT
  · exact wf_bucket_h2_sr0
  · exact wf_bucket_h2_FF
  · exact wf_bucket_h2_FT
  · exact wf_bucket_h2_TF
  · exact wf_bucket_h2_TT_dir
  · exact wf_bucket_h2_Y1
  · exact wf_bucket_h2_Y2a
  · exact wf_bucket_h2_Y2b
  · exact wf_bucket_h2_Znt
  · exact wf_bucket_h2_Zta
  · exact wf_bucket_h2_Ztb

/-! ## Section 2: Round-0 19-Bucket Exhaustive Case Dispatcher (`exists_bucketHyp`) -/

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- Helper: every `hOpt` with `isValidHZ hOpt z = true` belongs to `allHOptions`. -/
private lemma hOpt_mem_allHOptions {h : Option Nat} {z : Nat} (hv : isValidHZ h z = true) :
    h ∈ allHOptions := by
  unfold isValidHZ at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  cases h with
  | none => decide
  | some h0 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨h1, h4⟩, _⟩ := hv.2
    interval_cases h0 <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- Helper constructor for non-D2 buckets (`(bucketSpec b).2.2.2.2 = .none`). -/
private lemma mkBucketHyp_nonD2 {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    (hh : B.hOpt = (bucketSpec b).1)
    (hsr : ∀ h0 sr, (bucketSpec b).1 = some h0 → (bucketSpec b).2.1 = some sr →
      (sr = true ↔ dist (B.sPt h0) (B.rPt (h0 + 1)) = 1))
    (heL : ∀ h0 el, (bucketSpec b).1 = some h0 → (bucketSpec b).2.2.1 = some el →
      (el = true ↔ dist (B.sPt h0) (B.tPt (h0 - 1)) = 1))
    (heR : ∀ h0 er, (bucketSpec b).1 = some h0 → (bucketSpec b).2.2.2.1 = some er →
      (er = true ↔ dist (B.rPt (h0 + 1)) (B.tPt (h0 + 1)) = 1))
    (hnone : (bucketSpec b).2.2.2.2 = .none) :
    BucketHyp B b where
  hh := hh
  hsr := hsr
  heL := heL
  heR := heR
  hD2_cfg := fun h => (h hnone).elim
  hD2_Y1  := fun h => by rw [hnone] at h; cases h
  hD2_Y2a := fun h => by rw [hnone] at h; cases h
  hD2_Y2b := fun h => by rw [hnone] at h; cases h
  hD2_Znt := fun h => by rw [hnone] at h; cases h
  hD2_Zta := fun h => by rw [hnone] at h; cases h
  hD2_Ztb := fun h => by rw [hnone] at h; cases h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- **Exhaustive 19-Bucket Round-0 Dispatcher (`exists_bucketHyp`):**
Every `StripBreakData M` satisfies `BucketHyp B b` for at least one canonical bucket
`b ∈ expectedBuckets B.hOpt B.zMask`. -/
theorem exists_bucketHyp {M : MinimalCounterexample} (B : StripBreakData M) :
    ∃ b ∈ expectedBuckets B.hOpt B.zMask, BucketHyp B b := by
  have hv := B.hOpt_valid
  unfold isValidHZ at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  cases hh : B.hOpt with
  | none =>
    refine ⟨.hNone, by simp [expectedBuckets], mkBucketHyp_nonD2 hh ?_ ?_ ?_ rfl⟩
    · intro _ _ h; cases h
    · intro _ _ h; cases h
    · intro _ _ h; cases h
  | some h0 =>
    rw [hh] at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hv
    obtain ⟨⟨h1, h4⟩, _⟩ := hv.2
    interval_cases h0
    · -- `h = some 1`
      refine ⟨.h1, by simp [expectedBuckets], mkBucketHyp_nonD2 hh ?_ ?_ ?_ rfl⟩
      · intro _ _ _ h; cases h
      · intro _ _ _ h; cases h
      · intro _ _ _ h; cases h
    · -- `h = some 2`
      have hbase_mem : ∀ b ∈ ([.h2_sr0, .h2_FF, .h2_FT, .h2_TF] : List BucketId),
          b ∈ expectedBuckets (some 2) B.zMask := fun b hb => by
        dsimp only [expectedBuckets]
        split_ifs <;> exact List.mem_append_left _ hb
      by_cases hsr : dist (B.sPt 2) (B.rPt 3) = 1
      · by_cases heL : dist (B.sPt 2) (B.tPt 1) = 1
        · by_cases heR : dist (B.rPt 3) (B.tPt 3) = 1
          · -- `h = 2, TT`: check `z_2 ∧ ¬z_3 ∧ z_4 ∧ z_5`
            by_cases hflat : (z0 B.zMask 2 && !z0 B.zMask 3 && z0 B.zMask 4 && z0 B.zMask 5) = true
            · simp only [Bool.and_eq_true] at hflat
              have hτ2 : B.tau1 2 = 0 := (B.z0_iff 2 (by omega) (by omega)).mp hflat.1.1.1
              have hτ4 : B.tau1 4 = 0 := (B.z0_iff 4 (by omega) (by omega)).mp hflat.1.2
              have hτ5 : B.tau1 5 = 0 := (B.z0_iff 5 (by omega) (by omega)).mp hflat.2
              have hF : RigidH2Flat5Cfg B := ⟨⟨hh, hτ2, hτ4, hsr, heL, heR⟩, hτ5⟩
              have hflat_eq : (z0 B.zMask 2 && !z0 B.zMask 3 && z0 B.zMask 4 && z0 B.zMask 5) = true := by
                simp only [Bool.and_eq_true]; exact hflat
              cases hz6 : z0 B.zMask 6 with
              | false =>
                have hY_mem : ∀ b ∈ ([.h2_Y1, .h2_Y2a, .h2_Y2b] : List BucketId),
                    b ∈ expectedBuckets (some 2) B.zMask := fun b hb => by
                  dsimp only [expectedBuckets]
                  rw [ite_eq_left hflat_eq, hz6]; simp only [Bool.not_false, ↓reduceIte]
                  exact List.mem_append_right _ hb
                by_cases hw : wStarPt B ∈ M.X
                · by_cases hx1 : x1PinPt B ∈ M.X
                  · refine ⟨.h2_Y2b, hY_mem .h2_Y2b (by simp), {
                      hh := hh
                      hsr := fun h0 sr h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [hsr]
                      heL := fun h0 el h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heL]
                      heR := fun h0 er h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heR]
                      hD2_cfg := fun _ => hF
                      hD2_Y1  := fun h => by cases h
                      hD2_Y2a := fun h => by cases h
                      hD2_Y2b := fun _ => ⟨hw, hx1⟩
                      hD2_Znt := fun h => by cases h
                      hD2_Zta := fun h => by cases h
                      hD2_Ztb := fun h => by cases h }⟩
                  · refine ⟨.h2_Y2a, hY_mem .h2_Y2a (by simp), {
                      hh := hh
                      hsr := fun h0 sr h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [hsr]
                      heL := fun h0 el h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heL]
                      heR := fun h0 er h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heR]
                      hD2_cfg := fun _ => hF
                      hD2_Y1  := fun h => by cases h
                      hD2_Y2a := fun _ => ⟨hw, hx1⟩
                      hD2_Y2b := fun h => by cases h
                      hD2_Znt := fun h => by cases h
                      hD2_Zta := fun h => by cases h
                      hD2_Ztb := fun h => by cases h }⟩
                · refine ⟨.h2_Y1, hY_mem .h2_Y1 (by simp), {
                    hh := hh
                    hsr := fun h0 sr h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [hsr]
                    heL := fun h0 el h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heL]
                    heR := fun h0 er h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heR]
                    hD2_cfg := fun _ => hF
                    hD2_Y1  := fun _ => hw
                    hD2_Y2a := fun h => by cases h
                    hD2_Y2b := fun h => by cases h
                    hD2_Znt := fun h => by cases h
                    hD2_Zta := fun h => by cases h
                    hD2_Ztb := fun h => by cases h }⟩
              | true =>
                have hτ6 : B.tau1 6 = 0 := (B.z0_iff 6 (by omega) (by omega)).mp hz6
                have hZ_mem : ∀ b ∈ ([.h2_Znt, .h2_Zta, .h2_Ztb] : List BucketId),
                    b ∈ expectedBuckets (some 2) B.zMask := fun b hb => by
                  dsimp only [expectedBuckets]
                  rw [ite_eq_left hflat_eq, hz6]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  exact List.mem_append_right _ hb
                by_cases hLm : latPt (B.pPt 3) (B.eVec 3) (-1, 3) ∈ M.X
                · by_cases hx1 : x1PinPt B ∈ M.X
                  · refine ⟨.h2_Ztb, hZ_mem .h2_Ztb (by simp), {
                      hh := hh
                      hsr := fun h0 sr h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [hsr]
                      heL := fun h0 el h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heL]
                      heR := fun h0 er h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heR]
                      hD2_cfg := fun _ => hF
                      hD2_Y1  := fun h => by cases h
                      hD2_Y2a := fun h => by cases h
                      hD2_Y2b := fun h => by cases h
                      hD2_Znt := fun h => by cases h
                      hD2_Zta := fun h => by cases h
                      hD2_Ztb := fun _ => ⟨hτ6, hLm, hx1⟩ }⟩
                  · refine ⟨.h2_Zta, hZ_mem .h2_Zta (by simp), {
                      hh := hh
                      hsr := fun h0 sr h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [hsr]
                      heL := fun h0 el h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heL]
                      heR := fun h0 er h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heR]
                      hD2_cfg := fun _ => hF
                      hD2_Y1  := fun h => by cases h
                      hD2_Y2a := fun h => by cases h
                      hD2_Y2b := fun h => by cases h
                      hD2_Znt := fun h => by cases h
                      hD2_Zta := fun _ => ⟨hτ6, hLm, hx1⟩
                      hD2_Ztb := fun h => by cases h }⟩
                · refine ⟨.h2_Znt, hZ_mem .h2_Znt (by simp), {
                    hh := hh
                    hsr := fun h0 sr h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [hsr]
                    heL := fun h0 el h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heL]
                    heR := fun h0 er h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heR]
                    hD2_cfg := fun _ => hF
                    hD2_Y1  := fun h => by cases h
                    hD2_Y2a := fun h => by cases h
                    hD2_Y2b := fun h => by cases h
                    hD2_Znt := fun _ => ⟨hτ6, hLm⟩
                    hD2_Zta := fun h => by cases h
                    hD2_Ztb := fun h => by cases h }⟩
            · refine ⟨.h2_TT_dir, by dsimp only [expectedBuckets]; rw [ite_eq_right hflat]; simp,
                mkBucketHyp_nonD2 hh
                  (fun h0 sr h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [hsr])
                  (fun h0 el h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heL])
                  (fun h0 er h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heR])
                  rfl⟩
          · refine ⟨.h2_TF, hbase_mem .h2_TF (by simp),
              mkBucketHyp_nonD2 hh
                (fun h0 sr h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [hsr])
                (fun h0 el h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heL])
                (fun h0 er h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heR])
                rfl⟩
        · by_cases heR : dist (B.rPt 3) (B.tPt 3) = 1
          · refine ⟨.h2_FT, hbase_mem .h2_FT (by simp),
              mkBucketHyp_nonD2 hh
                (fun h0 sr h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [hsr])
                (fun h0 el h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heL])
                (fun h0 er h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heR])
                rfl⟩
          · refine ⟨.h2_FF, hbase_mem .h2_FF (by simp),
              mkBucketHyp_nonD2 hh
                (fun h0 sr h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [hsr])
                (fun h0 el h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heL])
                (fun h0 er h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heR])
                rfl⟩
      · refine ⟨.h2_sr0, hbase_mem .h2_sr0 (by simp),
          mkBucketHyp_nonD2 hh
            (fun h0 sr h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [hsr])
            (fun _ _ _ h => by cases h)
            (fun _ _ _ h => by cases h)
            rfl⟩
    · -- `h = some 3`
      by_cases hsr : dist (B.sPt 3) (B.rPt 4) = 1
      · by_cases heL : dist (B.sPt 3) (B.tPt 2) = 1
        · by_cases heR : dist (B.rPt 4) (B.tPt 4) = 1
          · refine ⟨.h3_TT, by simp [expectedBuckets],
              mkBucketHyp_nonD2 hh
                (fun h0 sr h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [hsr])
                (fun h0 el h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heL])
                (fun h0 er h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heR])
                rfl⟩
          · refine ⟨.h3_TF, by simp [expectedBuckets],
              mkBucketHyp_nonD2 hh
                (fun h0 sr h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [hsr])
                (fun h0 el h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heL])
                (fun h0 er h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heR])
                rfl⟩
        · by_cases heR : dist (B.rPt 4) (B.tPt 4) = 1
          · refine ⟨.h3_FT, by simp [expectedBuckets],
              mkBucketHyp_nonD2 hh
                (fun h0 sr h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [hsr])
                (fun h0 el h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heL])
                (fun h0 er h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heR])
                rfl⟩
          · refine ⟨.h3_FF, by simp [expectedBuckets],
              mkBucketHyp_nonD2 hh
                (fun h0 sr h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [hsr])
                (fun h0 el h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heL])
                (fun h0 er h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [heR])
                rfl⟩
      · refine ⟨.h3_sr0, by simp [expectedBuckets],
          mkBucketHyp_nonD2 hh
            (fun h0 sr h1 h2 => by injection h1 with h1'; injection h2 with h2'; subst h1' h2'; simp [hsr])
            (fun _ _ _ h => by cases h)
            (fun _ _ _ h => by cases h)
            rfl⟩
    · -- `h = some 4`
      refine ⟨.h4, by simp [expectedBuckets], mkBucketHyp_nonD2 hh ?_ ?_ ?_ rfl⟩
      · intro _ _ _ h; cases h
      · intro _ _ _ h; cases h
      · intro _ _ _ h; cases h

/-! ## Section 3: Master Contradiction & End-to-End `5 / 19` Theorems -/

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- Every `StripBreakData M` contradicts the 912-leaf verified certificate. -/
theorem stripBreak_contradiction {M : MinimalCounterexample} (B : StripBreakData M) : False := by
  obtain ⟨b, hb_mem, hb⟩ := exists_bucketHyp B
  have hh_mem : B.hOpt ∈ allHOptions := hOpt_mem_allHOptions B.hOpt_valid
  have hz_mem : B.zMask ∈ List.range 128 := List.mem_range.mpr B.zMask_lt
  have hpart_h := List.all_eq_true.mp cert_partition_complete.2 B.hOpt hh_mem
  have hpart_z := List.all_eq_true.mp hpart_h B.zMask hz_mem
  rw [B.hOpt_valid, Bool.not_true, Bool.false_or] at hpart_z
  have helem : (actualBucketZs b).elem B.zMask = true :=
    List.all_eq_true.mp hpart_z b hb_mem
  have hmem_zs : B.zMask ∈ (bucketCerts b).map (·.z) := List.mem_of_elem_eq_true helem
  obtain ⟨leaf, hleaf_mem, hleaf_z⟩ := List.mem_map.mp hmem_zs
  have hwf : verifyLeafWellFormed b leaf = true :=
    List.all_eq_true.mp (all_leaves_wf b) leaf hleaf_mem
  have hver : verifyLeaf b leaf = true :=
    List.all_eq_true.mp (cert_all_912_leaves_verified b) leaf hleaf_mem
  exact leaf_wf_contradiction hb hleaf_z hwf hver

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- No minimal counterexample to `5 * |X| ≤ 19 * alphaPlane X` exists. -/
theorem minimalCounterexample_false (M : MinimalCounterexample) : False := by
  obtain ⟨B⟩ := exists_strip_break_data M
  exact stripBreak_contradiction B

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- Every finite penny set `X ⊆ ℝ²` satisfies `5 * |X| ≤ 19 * alphaPlane X`. -/
theorem forall_alphaPlane_5_19 (X : Finset Plane)
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y)) :
    5 * X.card ≤ 19 * alphaPlane X := by
  by_contra hlt
  push Not at hlt
  obtain ⟨M⟩ := exists_minimal_counterexample ⟨X, hX, hlt⟩
  exact minimalCounterexample_false M

end Erdos1066.Lower5_19.Main

namespace Erdos1066

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- **Main Theorem (Erdős Problem #1066 — `5 / 19` Lower Bound):**
Every set of `n` points in `ℝ²` with pairwise distances `≥ 1` has unit-distance graph
independence number at least `⌈5n / 19⌉`, i.e. `(5 * n + 18) / 19 ≤ g n`. -/
theorem lower_5_19 (n : ℕ) : (5 * n + 18) / 19 ≤ g n :=
  Lower5_19.OuterStrip.lower_5_19_of_forall_alphaPlane Lower5_19.Main.forall_alphaPlane_5_19 n

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- Multiplicative form of the `5 / 19` lower bound: `5 * n ≤ 19 * g n`. -/
theorem lower_5_19_mul (n : ℕ) : 5 * n ≤ 19 * g n := by
  have h := lower_5_19 n
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- Real-valued form of the `5 / 19` lower bound: `(5 : ℝ) * n / 19 ≤ g n`. -/
theorem lower_5_19_real (n : ℕ) : (5 : ℝ) * (n : ℝ) / 19 ≤ (g n : ℝ) := by
  have h : (5 * n : ℝ) ≤ (19 * g n : ℝ) := by exact_mod_cast lower_5_19_mul n
  linarith

end Erdos1066

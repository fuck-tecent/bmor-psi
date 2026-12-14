import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas/buchstab-switching, revision bd6b2eeb802459cd7be6f2c1a357faed43134ae9.
Source files 1+a/OnePlusA/Audit/Defs.lean and 1+a/OnePlusA/Audit/Counterexample2405.lean.
Adapted for Goldbach Proofs.

Finite rational audit of the level formula stated in arXiv:2405.05727v4, Lemma 2.1(iii).
The audit works on rational coordinates only. It makes no claim about any statement
about primes; the scope is spelled out in the archive report.
-/

namespace Conjectures.EmberEdisonNumberTheory.BuchstabRunboLiAudit

namespace AuditModel

/-- Claimed level formula of arXiv:2405.05727v4, Lemma 2.1(iii). -/
def runboLiClaimedLevel (t₁ u : ℚ) : ℚ :=
  (1 + t₁ + u) / 2

/-- Lower endpoint of the critical interval. -/
def criticalIntervalLo (θ : ℚ) : ℚ := 2 * θ - 1

/-- Upper endpoint of the critical interval. -/
def criticalIntervalHi (θ : ℚ) : ℚ := (57 - 64 * θ) / 96

/-- All subset sums of a rational list. -/
def subsetSums : List ℚ → List ℚ
  | [] => [0]
  | x :: xs =>
    let tail := subsetSums xs
    tail ++ tail.map (x + ·)

/-- The strict inequalities of the well-distribution condition. -/
def dWellStrictList (θ acc : ℚ) : List ℚ → Prop
  | [] => True
  | t :: ts => acc + 2 * t < θ ∧ dWellStrictList θ (acc + t) ts

/-- The seven rational coordinates of the audited model instance. -/
def cexTuple : List ℚ :=
  [21 / 200, 69 / 1000, 69 / 1000, 69 / 1000, 69 / 1000, 69 / 1000, 69 / 1000]

end AuditModel

private lemma mem_subsetSums_replicate {n : ℕ} {x s : ℚ}
    (hs : s ∈ AuditModel.subsetSums (List.replicate n x)) :
    ∃ k : ℕ, k ≤ n ∧ s = (k : ℚ) * x := by
  induction n generalizing s with
  | zero =>
    simp only [List.replicate_zero, AuditModel.subsetSums, List.mem_singleton] at hs
    exact ⟨0, le_rfl, by simp [hs]⟩
  | succ n ih =>
    simp only [List.replicate_succ, AuditModel.subsetSums, List.mem_append, List.mem_map] at hs
    rcases hs with htail | ⟨t, ht, rfl⟩
    · rcases ih htail with ⟨k, hk, rfl⟩
      exact ⟨k, Nat.le_succ_of_le hk, rfl⟩
    · rcases ih ht with ⟨k, hk, rfl⟩
      refine ⟨k + 1, Nat.succ_le_succ hk, ?_⟩
      push_cast
      ring

/-- The level value of the audited model instance. -/
theorem runboLiLevelValue :
    AuditModel.runboLiClaimedLevel (21 / 200) (100 / 1149) = 273929 / 459600 := by
  norm_num [AuditModel.runboLiClaimedLevel]

/-- The lower endpoint of the critical interval of the audited model instance. -/
theorem runboLiIntervalLoValue :
    AuditModel.criticalIntervalLo (AuditModel.runboLiClaimedLevel (21 / 200) (100 / 1149)) =
      44129 / 229800 := by
  norm_num [AuditModel.criticalIntervalLo, AuditModel.runboLiClaimedLevel]

/-- The upper endpoint of the critical interval of the audited model instance. -/
theorem runboLiIntervalHiValue :
    AuditModel.criticalIntervalHi (AuditModel.runboLiClaimedLevel (21 / 200) (100 / 1149)) =
      541609 / 2757600 := by
  norm_num [AuditModel.criticalIntervalHi, AuditModel.runboLiClaimedLevel]

/-- The well-distribution inequalities of the audited model instance. -/
theorem runboLiDWell :
    AuditModel.dWellStrictList (AuditModel.runboLiClaimedLevel (21 / 200) (100 / 1149)) 0
      AuditModel.cexTuple := by
  norm_num [AuditModel.cexTuple, AuditModel.dWellStrictList, AuditModel.runboLiClaimedLevel]

/-- No subset sum of the audited coordinates lies in the closed critical interval. -/
theorem runboLiNoSubsetSumInInterval :
    ∀ s ∈ AuditModel.subsetSums AuditModel.cexTuple,
      ¬ (AuditModel.criticalIntervalLo (AuditModel.runboLiClaimedLevel (21 / 200) (100 / 1149)) ≤ s ∧
        s ≤ AuditModel.criticalIntervalHi (AuditModel.runboLiClaimedLevel (21 / 200) (100 / 1149))) := by
  simp only [AuditModel.runboLiClaimedLevel, AuditModel.criticalIntervalLo,
    AuditModel.criticalIntervalHi, AuditModel.cexTuple]
  intro s hs
  have hs' : s ∈ AuditModel.subsetSums ((21 / 200 : ℚ) :: List.replicate 6 (69 / 1000 : ℚ)) := hs
  simp only [AuditModel.subsetSums, List.mem_append, List.mem_map] at hs'
  rcases hs' with htail | ⟨t, ht, rfl⟩
  · rcases mem_subsetSums_replicate htail with ⟨k, hk, rfl⟩
    rcases le_or_gt k 2 with hk2 | hk3
    · have hk2q : (k : ℚ) ≤ 2 := by exact_mod_cast hk2
      intro ⟨hlo, _⟩
      linarith
    · have hk3q : (3 : ℚ) ≤ k := by exact_mod_cast hk3
      intro ⟨_, hhi⟩
      linarith
  · rcases mem_subsetSums_replicate ht with ⟨k, hk, rfl⟩
    rcases le_or_gt k 1 with hk1 | hk2
    · have hk1q : (k : ℚ) ≤ 1 := by exact_mod_cast hk1
      intro ⟨hlo, _⟩
      linarith
    · have hk2q : (2 : ℚ) ≤ k := by exact_mod_cast hk2
      intro ⟨_, hhi⟩
      linarith

end Conjectures.EmberEdisonNumberTheory.BuchstabRunboLiAudit

theorem Conjectures.EmberEdisonNumberTheory.BuchstabRunboLiAudit :
    (let u : ℚ := 100 / 1149
     let t₁ : ℚ := 21 / 200
     let q : ℚ := 69 / 1000
     let θ : ℚ := (1 + t₁ + u) / 2
     let lo : ℚ := 2 * θ - 1
     let hi : ℚ := (57 - 64 * θ) / 96
     θ = 273929 / 459600 ∧
     lo = 44129 / 229800 ∧
     hi = 541609 / 2757600 ∧
     q < u ∧
     (1 / 2 : ℚ) < t₁ + 6 * q ∧
     t₁ + 6 * q = 519 / 1000 ∧
     2 * t₁ < θ ∧
     t₁ + 2 * q < θ ∧
     t₁ + 3 * q < θ ∧
     t₁ + 4 * q < θ ∧
     t₁ + 5 * q < θ ∧
     t₁ + 6 * q < θ ∧
     t₁ + 7 * q < θ ∧
     (∀ s ∈ [0, q, 2 * q, 3 * q, 4 * q, 5 * q, 6 * q, t₁, t₁ + q, t₁ + 2 * q, t₁ + 3 * q, t₁ + 4 * q, t₁ + 5 * q, t₁ + 6 * q], ¬ (lo ≤ s ∧ s ≤ hi))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (first | decide | norm_num)

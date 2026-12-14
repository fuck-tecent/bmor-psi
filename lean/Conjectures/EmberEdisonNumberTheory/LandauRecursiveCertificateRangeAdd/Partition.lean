import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate

/-
SPDX-License-Identifier: Apache-2.0
Proof of the range decomposition for the archived Landau certificate program.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau

private def zeroCertificate : RecursiveCertificateData := ⟨0, 0, 0, 0⟩

private def certificateStep (n b tailSteps : ℕ) (data : RecursiveCertificateData) (i : ℕ) :
    RecursiveCertificateData :=
  let cell := recursiveCellData n b tailSteps i
  ⟨data.savingSum + cell.saving, data.tailSum + cell.tail, data.a3Sum + cell.a3,
    data.positive + if 0 < cell.saving then 1 else 0⟩

private theorem certificateStep_add (n b tailSteps i : ℕ) (a c : RecursiveCertificateData) :
    certificateStep n b tailSteps (addRecursiveCertificateData a c) i =
      addRecursiveCertificateData a (certificateStep n b tailSteps c i) := by
  cases a
  cases c
  simp only [certificateStep, addRecursiveCertificateData, Nat.add_assoc]

private theorem certificateFold_add (n b tailSteps : ℕ) (index : ℕ → ℕ)
    (indices : List ℕ) (a c : RecursiveCertificateData) :
    indices.foldl (fun d j => certificateStep n b tailSteps d (index j))
        (addRecursiveCertificateData a c) =
      addRecursiveCertificateData a
        (indices.foldl (fun d j => certificateStep n b tailSteps d (index j)) c) := by
  induction indices generalizing c with
  | nil => rfl
  | cons j indices ih => simp only [List.foldl_cons, certificateStep_add, ih]

theorem recursiveCertificateDataRange_add (n b tailSteps start len more : ℕ) :
    recursiveCertificateDataRange n b tailSteps start (len + more) =
      addRecursiveCertificateData (recursiveCertificateDataRange n b tailSteps start len)
        (recursiveCertificateDataRange n b tailSteps (start + len) more) := by
  let a := (List.range len).foldl (fun d j => certificateStep n b tailSteps d (start + j))
    zeroCertificate
  change (List.range (len + more)).foldl (fun d j =>
    certificateStep n b tailSteps d (start + j)) zeroCertificate =
    addRecursiveCertificateData a ((List.range more).foldl (fun d j =>
      certificateStep n b tailSteps d (start + len + j)) zeroCertificate)
  rw [List.range_add, List.foldl_append, List.foldl_map]
  simp only [← Nat.add_assoc]
  have hz : addRecursiveCertificateData a zeroCertificate = a := by
    generalize a = a'
    cases a'
    rfl
  simpa only [hz, Nat.add_assoc] using
    certificateFold_add n b tailSteps (fun j => start + len + j) (List.range more) a zeroCertificate

theorem recursiveCertificateDataRange_full (n b tailSteps : ℕ) :
    recursiveCertificateDataRange n b tailSteps 0 n = recursiveCertificateData n b tailSteps := by
  simp only [recursiveCertificateDataRange, recursiveCertificateData, Nat.zero_add]

end Landau

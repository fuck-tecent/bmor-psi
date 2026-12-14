import Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain.ChenRay.Rosser.PackedMSData
import Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain.ChenRay.Rosser.PackedData

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source ChenRay.Rosser.PackedMSMeta (e7e6b581bb47c9380d0874cc5c07ac896dbdb2d2).
Adapted for Goldbach Proofs.
-/

namespace ChenRay.Rosser.Packed

open ChenRay.Pack ChenRay.Support Finset Real

inductive MSMeta where
  | single (mn md cn cd : ℕ)
  | cell (mn md cn cd : ℕ)

def msMetaChk (n s : ℕ) (d : StepData) : MSMeta → Bool
  | .single mn md cn cd => msingleOk n s d mn md cn cd
  | .cell mn md cn cd => msgroupOk n s d mn md cn cd

def msMetaOk (n s : ℕ) : List StepData → List MSMeta → Bool
  | [], [] => true
  | d :: ds, m :: ms => msMetaChk n s d m && msMetaOk n s ds ms
  | _, _ => false

theorem runMS_append (W n s b : ℕ) : ∀ (as bs : List StepData) (Y : ℕ × ℕ),
    runMS W n s b (as ++ bs) Y = (runMS W n s b as Y).bind (runMS W n s b bs)
  | [], bs, Y => rfl
  | a :: as, bs, Y => by
    simp only [List.cons_append, runMS]
    split_ifs
    · exact runMS_append W n s b as bs _
    · rfl

theorem msMetaOk_append (n s : ℕ) : ∀ (as bs : List StepData) (cs ds : List MSMeta),
    msMetaOk n s as cs = true → msMetaOk n s bs ds = true →
      msMetaOk n s (as ++ bs) (cs ++ ds) = true
  | [], bs, [], ds, _, h => h
  | a :: as, bs, c :: cs, ds, h1, h2 => by
    simp only [List.cons_append, msMetaOk, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, msMetaOk_append n s as bs cs ds h1.2 h2⟩
  | [], _, _ :: _, _, h, _ => by simp [msMetaOk] at h
  | _ :: _, _, [], _, h, _ => by simp [msMetaOk] at h

def MSMetaReal (α : ℝ) (d : StepData) : MSMeta → (Tab → Tab) → Prop
  | .single mn md cn cd, R => ∃ u : ℝ, 0 ≤ u ∧ u * exp (-α * d.j) ≤ (mn : ℝ) / md ∧
      u ≤ (cn : ℝ) / cd ∧ R = MstepsDetS α d.j [u]
  | .cell mn md cn cd, R => ∃ us : List ℝ, (∀ u ∈ us, 0 ≤ u) ∧
      lsum (us.map (· * exp (-α * d.j))) ≤ (mn : ℝ) / md ∧ lsum us ≤ (cn : ℝ) / cd ∧
      R = MstepsDetS α d.j us

theorem msdom_of_meta (n s : ℕ) (α : ℝ) (d : StepData) (m : MSMeta) (R : Tab → Tab)
    (hc : msMetaChk n s d m = true) (hR : MSMetaReal α d m R) : MSDom n s d R := by
  cases m with
  | single mn md cn cd =>
    obtain ⟨u, hu, hm, hcc, rfl⟩ := hR
    exact msdom_single n s d mn md cn cd α hc u hu hm hcc
  | cell mn md cn cd =>
    obtain ⟨us, hu, hm, hcc, rfl⟩ := hR
    exact msdom_group n s d mn md cn cd α hc us hu hm hcc

theorem forall₂_msdom (n s : ℕ) (α : ℝ) : ∀ (ds : List StepData) (ms : List MSMeta)
    (Rs : List (Tab → Tab)), msMetaOk n s ds ms = true →
    List.Forall₂ (fun (dm : StepData × MSMeta) R => MSMetaReal α dm.1 dm.2 R) (ds.zip ms) Rs →
    List.Forall₂ (MSDom n s) ds Rs
  | [], [], [], _, _ => List.Forall₂.nil
  | d :: ds, m :: ms, R :: Rs, h, hR => by
    simp only [msMetaOk, Bool.and_eq_true] at h
    simp only [List.zip_cons_cons, List.forall₂_cons] at hR
    exact List.Forall₂.cons (msdom_of_meta n s α d m R h.1 hR.1)
      (forall₂_msdom n s α ds ms Rs h.2 hR.2)
  | [], [], _ :: _, _, hR => by simp at hR
  | [], _ :: _, _, h, _ => by simp [msMetaOk] at h
  | _ :: _, [], _, h, _ => by simp [msMetaOk] at h
  | _ :: _, _ :: _, [], _, hR => by simp at hR

def yOf (ys : List ℕ) (k : ℕ) : ℕ := ys.getD k 0

end ChenRay.Rosser.Packed

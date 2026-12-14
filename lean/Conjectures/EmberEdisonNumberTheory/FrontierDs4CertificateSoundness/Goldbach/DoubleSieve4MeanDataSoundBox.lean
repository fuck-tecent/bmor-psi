import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateSoundness.Goldbach.DoubleSieve4MeanDataSoundQ

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve4MeanDataSoundBox (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS4Mean

open Goldbach Goldbach.DS4Sign

theorem val_uncFp (G : List (List ℕ)) (i : ℕ) :
    val (uncFp G i) = |ds4Gv (gridF G) (i - 10624) - ds4Gv (gridF G) i| * 82048 / i +
      2 * ds4GridErr * 82048 / i := by
  unfold uncFp
  rw [val_qadd, val_qmul, val_qabs, val_qsub, val_qgv, val_qgv, val_mk, val_mk]
  simp only [Nat.sub_eq, Nat.mul_eq]
  unfold ds4GridErr
  push_cast
  ring

theorem val_uncSx (S : ℕ) (ms : List ℕ) (h : ∀ m ∈ ms, 1 ≤ m) :
    val (uncSx S ms) = (ms.map ds4LogHi).prod * (ms.map fun m => ds4XHi m / (S * ds4LogHi m)).sum := by
  unfold uncSx
  rw [val_qmul, val_qprodMap, val_qsumMap]
  congr 1
  · congr 1
    exact List.map_congr_left (fun m hm => val_qlogHi (h m hm))
  · congr 1
    apply List.map_congr_left
    intro m hm
    rw [val_qdiv, val_qmul, val_qxHi (h m hm), val_qlogHi (h m hm), val_mk]
    simp

theorem val_uncRem (S : ℕ) (ms : List ℕ) :
    val (uncRem S ms) = ds4SupF2 * (ms.length : ℚ) / (24 * (S : ℚ) ^ 2 * (ms.prod : ℚ)) := by
  unfold uncRem val ds4SupF2
  simp only [Nat.mul_eq]
  rw [ds4LenN_eq, ds4ProdN_eq]
  push_cast
  ring

theorem uncut_val (G : List (List ℕ)) (S : ℕ) (ms : List ℕ) (h : ∀ m ∈ ms, 1 ≤ m) :
    val (uncutQ G S ms).1 = (ds4Uncut (gridF G) S ms).1 ∧
      val (uncutQ G S ms).2 = (ds4Uncut (gridF G) S ms).2 := by
  have hlo : (ms.map fun x => val (qlogLo x)) = ms.map ds4LogLo :=
    List.map_congr_left (fun m _ => val_qlogLo m)
  have hhi : (ms.map fun x => val (qlogHi x)) = ms.map ds4LogHi :=
    List.map_congr_left (fun m hm => val_qlogHi (h m hm))
  unfold uncutQ ds4Uncut
  simp only [val_qsub, val_qadd, val_qmul, val_qprodMap, hlo, hhi, val_qgv, val_qerr, val_uncFp,
    val_uncSx S ms h, val_uncRem, nodeN_eq, and_self]

theorem flatMap_single_eq_map' {α β : Type*} (l : List α) (f : α → β) :
    l.flatMap (fun x => [f x]) = l.map f := by
  induction l <;> simp [*]

theorem val_cutVol (S k m : ℕ) (hk : k ≤ 4) (hm : 1 ≤ m) (hmk : m < k) :
    val (cutVol S k m) = ds4VolC k m / (S : ℚ) ^ k := by
  unfold cutVol
  rw [val_qmul, (val_volC_momC hk hm hmk).1, val_mk]
  simp only [Nat.pow_eq]
  push_cast
  ring

theorem val_cutMom (S k m : ℕ) (hk : k ≤ 4) (hm : 1 ≤ m) (hmk : m < k) :
    val (cutMom S k m) = (ds4MomC k m / k - ds4VolC k m / 2) / (S : ℚ) ^ (k + 1) := by
  unfold cutMom
  rw [val_qmul, val_qsub, val_qmul, val_qmul, (val_volC_momC hk hm hmk).1,
    (val_volC_momC hk hm hmk).2, val_mk, val_mk, val_mk]
  simp only [Nat.pow_eq, Nat.add_eq]
  push_cast
  ring

theorem val_cutP (S : ℕ) (ms : List ℕ) :
    val (cutP S ms) = (ms.map fun a => (2 * S : ℚ) / (2 * a + 1)).prod := by
  rw [show (ms.map fun a => (2 * S : ℚ) / (2 * a + 1)) = ms.map (fun a : ℕ => (2 * S : ℚ) / (2 * (a : ℚ) + 1)) by
      simp [flatMap_single_eq_map', Function.comp_def]]
  unfold cutP
  rw [val_qprodMap]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [val_mk]
  simp only [Nat.mul_eq, Nat.add_eq]
  push_cast
  ring

theorem val_cutSc (S : ℕ) (ms : List ℕ) :
    val (cutSc S ms) = (ms.map fun a => (2 * S : ℚ) / (2 * a + 1)).sum := by
  rw [show (ms.map fun a => (2 * S : ℚ) / (2 * a + 1)) = ms.map (fun a : ℕ => (2 * S : ℚ) / (2 * (a : ℚ) + 1)) by
      simp [flatMap_single_eq_map', Function.comp_def]]
  unfold cutSc
  rw [val_qsumMap]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [val_mk]
  simp only [Nat.mul_eq, Nat.add_eq]
  push_cast
  ring

theorem val_cutFps (G : List (List ℕ)) (i : ℕ) :
    val (cutFps G i) = (ds4Gv (gridF G) (i - 10624) - ds4Gv (gridF G) i) * 82048 / i := by
  unfold cutFps
  rw [val_qmul, val_qsub, val_qgv, val_qgv, val_mk]
  simp only [Nat.sub_eq]
  push_cast
  ring

theorem val_cutEfp (i : ℕ) : val (cutEfp i) = 2 * ds4GridErr * 82048 / i := by
  unfold cutEfp val ds4GridErr
  simp only [Nat.mul_eq]
  push_cast
  ring

theorem val_cutPmax (S : ℕ) (ms : List ℕ) :
    val (cutPmax S ms) = (ms.map fun a => (S : ℚ) / a).prod := by
  rw [show (ms.map fun a => (S : ℚ) / a) = ms.map (fun a : ℕ => (S : ℚ) / (a : ℚ)) by
      simp [flatMap_single_eq_map', Function.comp_def]]
  unfold cutPmax
  rw [val_qprodMap]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [val_mk]
  simp

theorem val_cutSa (S : ℕ) (ms : List ℕ) :
    val (cutSa S ms) = (ms.map fun a => (S : ℚ) / a).sum := by
  rw [show (ms.map fun a => (S : ℚ) / a) = ms.map (fun a : ℕ => (S : ℚ) / (a : ℚ)) by
      simp [flatMap_single_eq_map', Function.comp_def]]
  unfold cutSa
  rw [val_qsumMap]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [val_mk]
  simp

theorem val_cutSa2 (S : ℕ) (ms : List ℕ) :
    val (cutSa2 S ms) = (ms.map fun a => ((S : ℚ) / a) ^ 2).sum := by
  rw [show (ms.map fun a => ((S : ℚ) / a) ^ 2) = ms.map (fun a : ℕ => ((S : ℚ) / (a : ℚ)) ^ 2) by
      simp [flatMap_single_eq_map', Function.comp_def]]
  unfold cutSa2
  rw [val_qsumMap]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [val_mk]
  simp only [Nat.mul_eq]
  push_cast
  ring

theorem cut_val (G : List (List ℕ)) (S : ℕ) (ms : List ℕ) (m : ℕ) (hk : ms.length ≤ 4) (hm : 1 ≤ m)
    (hmk : m < ms.length) :
    val (cutQ G S ms m).1 = (ds4Cut (gridF G) S ms m).1 ∧
      val (cutQ G S ms m).2 = (ds4Cut (gridF G) S ms m).2 := by
  unfold cutQ cutMain cutErr cutRem ds4Cut
  simp only [val_qsub, val_qadd, val_qmul, val_qabs, val_cutVol S ms.length m hk hm hmk,
    val_cutMom S ms.length m hk hm hmk, val_cutP, val_cutSc, val_cutFps, val_cutEfp, val_cutPmax, val_cutSa,
    val_cutSa2, val_qgv, val_qerr, val_mk, ds4LenN_eq, nodeN_eq, ds4SupF2, ds4SupF1, ds4SupF,
    Nat.mul_eq]
  push_cast
  constructor <;> ring

end Goldbach.DS4Mean

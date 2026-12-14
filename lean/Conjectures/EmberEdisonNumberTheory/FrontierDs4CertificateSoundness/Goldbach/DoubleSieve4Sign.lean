import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateSoundness.Goldbach.DoubleSieve4SignAuxMassTerm

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve4Sign (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS4Sign

open Goldbach

theorem ds4TableOK_of_storage (T1 : ℕ) (T2 T3 T4 : List ℕ) : ds4TableOK (ds4TableOf T1 T2 T3 T4) :=
  ds4TableOK_ds4TableOf T1 T2 T3 T4

theorem ds4SignPlus_of_chunks {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds4TabWF T1 T2 T3 T4 = true)
    (h : ds4Chunk0 T1 T2 T3 T4 true 83 641 = true) : ds4SignPlus (ds4TableOf T1 T2 T3 T4) := by
  intro v hv
  exact (ds4TestN_sound hwf true v hv (ds4Chunk0_all T1 T2 T3 T4 true h v hv)).1 rfl

theorem ds4SignMinus_of_chunks {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds4TabWF T1 T2 T3 T4 = true)
    (h : ds4Chunk0 T1 T2 T3 T4 false 83 641 = true) : ds4SignMinus (ds4TableOf T1 T2 T3 T4) := by
  intro v hv hover
  exact (ds4TestN_sound hwf false v hv (ds4Chunk0_all T1 T2 T3 T4 false h v hv)).2 rfl hover

theorem ds4RMassK_five_le_of_chunks {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds4TabWF T1 T2 T3 T4 = true)
    (N : ℕ) (hN : ds4RChunk0 T1 T2 T3 T4 83 129 = N) :
    ds4RMassK (ds4TableOf T1 T2 T3 T4) 5 ≤ (N : ℝ) / 10 ^ 30 := by
  rw [← hN]; exact ds4RMassK_five_le hwf

theorem ds4RMassK_two_le_of_chunk {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds4TabWF T1 T2 T3 T4 = true)
    (N : ℕ) (hN : ds4RChunk2 T1 T2 T3 T4 = N) :
    ds4RMassK (ds4TableOf T1 T2 T3 T4) 2 ≤ (N : ℝ) / 10 ^ 30 := by
  rw [← hN]; exact ds4RMassK_two_le hwf

theorem ds4RMass_le_of_chunks {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds4TabWF T1 T2 T3 T4 = true)
    (N2 N5 : ℕ) (h2 : ds4RChunk2 T1 T2 T3 T4 = N2) (h5 : ds4RChunk0 T1 T2 T3 T4 83 129 = N5) :
    ds4RMass (ds4TableOf T1 T2 T3 T4) ≤ ((N2 + N5 : ℕ) : ℝ) / 10 ^ 30 := by
  unfold ds4RMass
  have a := ds4RMassK_two_le_of_chunk hwf N2 h2
  have b := ds4RMassK_five_le_of_chunks hwf N5 h5
  push_cast
  rw [add_div]
  linarith

theorem ds4Num_single (T1 : ℕ) (T2 T3 T4 : List ℕ) (a : ℕ) (ha : 83 ≤ a) (ha' : a < 362) :
    ds4Num (ds4TableOf T1 T2 T3 T4) [a] = ds4FieldVal (ds4F1 T1 a) := by
  rw [ds4Num_sorted _ [a] (by simp) (by simpa using ha), if_pos (by simp; omega)]
  rfl

theorem ds4Num_pair (T1 : ℕ) (T2 T3 T4 : List ℕ) (a b : ℕ) (ha : 83 ≤ a) (hab : a ≤ b)
    (hs : a + b < 362) :
    ds4Num (ds4TableOf T1 T2 T3 T4) [a, b] = ds4FieldVal (ds4F2 (ds4Nth T2 (a - 83)) b) := by
  rw [ds4Num_sorted _ [a, b] (by simpa using hab) (by simp; omega), if_pos (by simp; omega)]
  rfl

theorem ds4Num_triple (T1 : ℕ) (T2 T3 T4 : List ℕ) (a b c : ℕ) (ha : 83 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hs : a + b + c < 362) :
    ds4Num (ds4TableOf T1 T2 T3 T4) [a, b, c] =
      ds4FieldVal (ds4F3 (ds4Nth T3 (a - 83)) (113 * (b - 83)) c) := by
  rw [ds4Num_sorted _ [a, b, c] (by simp; omega) (by simp; omega), if_pos (by simp; omega)]
  rfl

theorem ds4Num_quad (T1 : ℕ) (T2 T3 T4 : List ℕ) (a b c d : ℕ) (ha : 83 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (hs : a + b + c + d < 362) :
    ds4Num (ds4TableOf T1 T2 T3 T4) [a, b, c, d] =
      ds4FieldVal (ds4F4 (ds4Nth T4 (a - 83)) (450 * (b - 83) + 30 * (c - 83)) d) := by
  rw [ds4Num_sorted _ [a, b, c, d] (by simp; omega) (by simp; omega), if_pos (by simp; omega)]
  rfl

end Goldbach.DS4Sign

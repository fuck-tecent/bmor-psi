import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data009 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0235Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7744, 8044, 9130, 9662, 10656, 12364], 16⟩, ⟨⟨0, 169692402⟩, ⟨0, 240000000⟩, ⟨0, 90846244⟩, ⟨112444538, 0⟩, ⟨94127944, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0235Chunk01_first : w150D6Samples0235Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0235Chunk01_second : w150D6Samples0235Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0235Chunk01_third : w150D6Samples0235Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0235Chunk01_fourth : w150D6Samples0235Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0235Chunk01_fifth : w150D6Samples0235Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0235 : List (SampleRow 6) :=
  w150D6Samples0235Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0235_first {row : SampleRow 6} (h : row ∈ w150D6Samples0235) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0235.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0235, List.all_append, Bool.and_self,
      w150D6Samples0235Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0235_second {row : SampleRow 6} (h : row ∈ w150D6Samples0235) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0235.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0235, List.all_append, Bool.and_self,
      w150D6Samples0235Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0235_third {row : SampleRow 6} (h : row ∈ w150D6Samples0235) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0235.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0235, List.all_append, Bool.and_self,
      w150D6Samples0235Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0235_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0235) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0235.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0235, List.all_append, Bool.and_self,
      w150D6Samples0235Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0235_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0235) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0235.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0235, List.all_append, Bool.and_self,
      w150D6Samples0235Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0236Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8108, 8336, 8594, 9406, 10656, 12500], 16⟩, ⟨⟨0, 169692402⟩, ⟨0, 240000000⟩, ⟨0, 90000090⟩, ⟨106000094, 0⟩, ⟨90646534, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0236Chunk01_first : w150D6Samples0236Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0236Chunk01_second : w150D6Samples0236Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0236Chunk01_third : w150D6Samples0236Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0236Chunk01_fourth : w150D6Samples0236Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0236Chunk01_fifth : w150D6Samples0236Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0236 : List (SampleRow 6) :=
  w150D6Samples0236Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0236_first {row : SampleRow 6} (h : row ∈ w150D6Samples0236) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0236.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0236, List.all_append, Bool.and_self,
      w150D6Samples0236Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0236_second {row : SampleRow 6} (h : row ∈ w150D6Samples0236) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0236.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0236, List.all_append, Bool.and_self,
      w150D6Samples0236Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0236_third {row : SampleRow 6} (h : row ∈ w150D6Samples0236) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0236.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0236, List.all_append, Bool.and_self,
      w150D6Samples0236Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0236_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0236) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0236.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0236, List.all_append, Bool.and_self,
      w150D6Samples0236Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0236_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0236) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0236.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0236, List.all_append, Bool.and_self,
      w150D6Samples0236Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0237Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8860, 9328, 10330, 10526, 11988, 13768], 18⟩, ⟨⟨0, 169230862⟩, ⟨0, 240000000⟩, ⟨0, 80692398⟩, ⟨100444538, 0⟩, ⟨83618330, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0237Chunk01_first : w150D6Samples0237Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0237Chunk01_second : w150D6Samples0237Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0237Chunk01_third : w150D6Samples0237Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0237Chunk01_fourth : w150D6Samples0237Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0237Chunk01_fifth : w150D6Samples0237Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0237 : List (SampleRow 6) :=
  w150D6Samples0237Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0237_first {row : SampleRow 6} (h : row ∈ w150D6Samples0237) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0237.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0237, List.all_append, Bool.and_self,
      w150D6Samples0237Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0237_second {row : SampleRow 6} (h : row ∈ w150D6Samples0237) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0237.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0237, List.all_append, Bool.and_self,
      w150D6Samples0237Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0237_third {row : SampleRow 6} (h : row ∈ w150D6Samples0237) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0237.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0237, List.all_append, Bool.and_self,
      w150D6Samples0237Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0237_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0237) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0237.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0237, List.all_append, Bool.and_self,
      w150D6Samples0237Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0237_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0237) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0237.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0237, List.all_append, Bool.and_self,
      w150D6Samples0237Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0238Chunk01 : List (SampleRow 6) := [
  ⟨⟨![12200, 12764, 13262, 13738, 15984, 18452], 24⟩, ⟨⟨0, 169230862⟩, ⟨0, 240000000⟩, ⟨0, 79846244⟩, ⟨94000094, 0⟩, ⟨80136920, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0238Chunk01_first : w150D6Samples0238Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0238Chunk01_second : w150D6Samples0238Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0238Chunk01_third : w150D6Samples0238Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0238Chunk01_fourth : w150D6Samples0238Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0238Chunk01_fifth : w150D6Samples0238Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0238 : List (SampleRow 6) :=
  w150D6Samples0238Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0238_first {row : SampleRow 6} (h : row ∈ w150D6Samples0238) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0238.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0238, List.all_append, Bool.and_self,
      w150D6Samples0238Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0238_second {row : SampleRow 6} (h : row ∈ w150D6Samples0238) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0238.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0238, List.all_append, Bool.and_self,
      w150D6Samples0238Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0238_third {row : SampleRow 6} (h : row ∈ w150D6Samples0238) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0238.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0238, List.all_append, Bool.and_self,
      w150D6Samples0238Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0238_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0238) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0238.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0238, List.all_append, Bool.and_self,
      w150D6Samples0238Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0238_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0238) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0238.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0238, List.all_append, Bool.and_self,
      w150D6Samples0238Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0239Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6580, 7252, 7756, 8876, 9324, 10612], 14⟩, ⟨⟨0, 174923170⟩, ⟨0, 240000000⟩, ⟨0, 94307782⟩, ⟨102222316, 0⟩, ⟨100515550, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0239Chunk01_first : w150D6Samples0239Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0239Chunk01_second : w150D6Samples0239Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0239Chunk01_third : w150D6Samples0239Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0239Chunk01_fourth : w150D6Samples0239Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0239Chunk01_fifth : w150D6Samples0239Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0239 : List (SampleRow 6) :=
  w150D6Samples0239Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0239_first {row : SampleRow 6} (h : row ∈ w150D6Samples0239) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0239.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0239, List.all_append, Bool.and_self,
      w150D6Samples0239Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0239_second {row : SampleRow 6} (h : row ∈ w150D6Samples0239) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0239.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0239, List.all_append, Bool.and_self,
      w150D6Samples0239Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0239_third {row : SampleRow 6} (h : row ∈ w150D6Samples0239) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0239.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0239, List.all_append, Bool.and_self,
      w150D6Samples0239Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0239_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0239) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0239.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0239, List.all_append, Bool.and_self,
      w150D6Samples0239Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0239_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0239) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0239.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0239, List.all_append, Bool.and_self,
      w150D6Samples0239Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0240Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10490, 11138, 12470, 13594, 14652, 16856], 22⟩, ⟨⟨0, 174923170⟩, ⟨0, 240000000⟩, ⟨0, 93461628⟩, ⟨95777872, 0⟩, ⟨97034140, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0240Chunk01_first : w150D6Samples0240Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0240Chunk01_second : w150D6Samples0240Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0240Chunk01_third : w150D6Samples0240Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0240Chunk01_fourth : w150D6Samples0240Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0240Chunk01_fifth : w150D6Samples0240Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0240 : List (SampleRow 6) :=
  w150D6Samples0240Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0240_first {row : SampleRow 6} (h : row ∈ w150D6Samples0240) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0240.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0240, List.all_append, Bool.and_self,
      w150D6Samples0240Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0240_second {row : SampleRow 6} (h : row ∈ w150D6Samples0240) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0240.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0240, List.all_append, Bool.and_self,
      w150D6Samples0240Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0240_third {row : SampleRow 6} (h : row ∈ w150D6Samples0240) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0240.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0240, List.all_append, Bool.and_self,
      w150D6Samples0240Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0240_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0240) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0240.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0240, List.all_append, Bool.and_self,
      w150D6Samples0240Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0240_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0240) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0240.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0240, List.all_append, Bool.and_self,
      w150D6Samples0240Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0241Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8994, 9498, 9606, 10698, 11988, 14016], 18⟩, ⟨⟨0, 174923170⟩, ⟨0, 240000000⟩, ⟨0, 92615474⟩, ⟨89333428, 0⟩, ⟨93552730, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0241Chunk01_first : w150D6Samples0241Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0241Chunk01_second : w150D6Samples0241Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0241Chunk01_third : w150D6Samples0241Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0241Chunk01_fourth : w150D6Samples0241Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0241Chunk01_fifth : w150D6Samples0241Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0241 : List (SampleRow 6) :=
  w150D6Samples0241Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0241_first {row : SampleRow 6} (h : row ∈ w150D6Samples0241) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0241.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0241, List.all_append, Bool.and_self,
      w150D6Samples0241Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0241_second {row : SampleRow 6} (h : row ∈ w150D6Samples0241) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0241.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0241, List.all_append, Bool.and_self,
      w150D6Samples0241Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0241_third {row : SampleRow 6} (h : row ∈ w150D6Samples0241) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0241.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0241, List.all_append, Bool.and_self,
      w150D6Samples0241Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0241_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0241) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0241.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0241, List.all_append, Bool.and_self,
      w150D6Samples0241Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0241_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0241) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0241.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0241, List.all_append, Bool.and_self,
      w150D6Samples0241Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0242Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4840, 5356, 5692, 6152, 6660, 7300], 10⟩, ⟨⟨0, 174461630⟩, ⟨0, 240000000⟩, ⟨0, 84153936⟩, ⟨90222316, 0⟩, ⟨90005936, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0242Chunk01_first : w150D6Samples0242Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0242Chunk01_second : w150D6Samples0242Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0242Chunk01_third : w150D6Samples0242Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0242Chunk01_fourth : w150D6Samples0242Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0242Chunk01_fifth : w150D6Samples0242Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0242 : List (SampleRow 6) :=
  w150D6Samples0242Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0242_first {row : SampleRow 6} (h : row ∈ w150D6Samples0242) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0242.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0242, List.all_append, Bool.and_self,
      w150D6Samples0242Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0242_second {row : SampleRow 6} (h : row ∈ w150D6Samples0242) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0242.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0242, List.all_append, Bool.and_self,
      w150D6Samples0242Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0242_third {row : SampleRow 6} (h : row ∈ w150D6Samples0242) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0242.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0242, List.all_append, Bool.and_self,
      w150D6Samples0242Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0242_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0242) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0242.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0242, List.all_append, Bool.and_self,
      w150D6Samples0242Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0242_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0242) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0242.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0242, List.all_append, Bool.and_self,
      w150D6Samples0242Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0243Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9764, 10544, 11504, 11920, 13320, 14948], 20⟩, ⟨⟨0, 174461630⟩, ⟨0, 240000000⟩, ⟨0, 83307782⟩, ⟨83777872, 0⟩, ⟨86524526, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0243Chunk01_first : w150D6Samples0243Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0243Chunk01_second : w150D6Samples0243Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0243Chunk01_third : w150D6Samples0243Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0243Chunk01_fourth : w150D6Samples0243Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0243Chunk01_fifth : w150D6Samples0243Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0243 : List (SampleRow 6) :=
  w150D6Samples0243Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0243_first {row : SampleRow 6} (h : row ∈ w150D6Samples0243) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0243.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0243, List.all_append, Bool.and_self,
      w150D6Samples0243Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0243_second {row : SampleRow 6} (h : row ∈ w150D6Samples0243) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0243.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0243, List.all_append, Bool.and_self,
      w150D6Samples0243Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0243_third {row : SampleRow 6} (h : row ∈ w150D6Samples0243) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0243.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0243, List.all_append, Bool.and_self,
      w150D6Samples0243Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0243_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0243) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0243.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0243, List.all_append, Bool.and_self,
      w150D6Samples0243Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0243_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0243) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0243.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0243, List.all_append, Bool.and_self,
      w150D6Samples0243Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0244Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11124, 11964, 12108, 12696, 14652, 16656], 22⟩, ⟨⟨0, 174461630⟩, ⟨0, 240000000⟩, ⟨0, 82461628⟩, ⟨77333428, 0⟩, ⟨83043116, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0244Chunk01_first : w150D6Samples0244Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0244Chunk01_second : w150D6Samples0244Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0244Chunk01_third : w150D6Samples0244Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0244Chunk01_fourth : w150D6Samples0244Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0244Chunk01_fifth : w150D6Samples0244Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0244 : List (SampleRow 6) :=
  w150D6Samples0244Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0244_first {row : SampleRow 6} (h : row ∈ w150D6Samples0244) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0244.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0244, List.all_append, Bool.and_self,
      w150D6Samples0244Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0244_second {row : SampleRow 6} (h : row ∈ w150D6Samples0244) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0244.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0244, List.all_append, Bool.and_self,
      w150D6Samples0244Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0244_third {row : SampleRow 6} (h : row ∈ w150D6Samples0244) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0244.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0244, List.all_append, Bool.and_self,
      w150D6Samples0244Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0244_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0244) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0244.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0244, List.all_append, Bool.and_self,
      w150D6Samples0244Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0244_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0244) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0244.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0244, List.all_append, Bool.and_self,
      w150D6Samples0244Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0245Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6408, 7840, 8528, 8872, 9264, 9488], 14⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 231615474⟩, ⟨216000094, 0⟩, ⟨254910850, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0245Chunk01_first : w150D6Samples0245Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0245Chunk01_second : w150D6Samples0245Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0245Chunk01_third : w150D6Samples0245Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0245Chunk01_fourth : w150D6Samples0245Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0245Chunk01_fifth : w150D6Samples0245Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0245 : List (SampleRow 6) :=
  w150D6Samples0245Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0245_first {row : SampleRow 6} (h : row ∈ w150D6Samples0245) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0245.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0245, List.all_append, Bool.and_self,
      w150D6Samples0245Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0245_second {row : SampleRow 6} (h : row ∈ w150D6Samples0245) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0245.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0245, List.all_append, Bool.and_self,
      w150D6Samples0245Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0245_third {row : SampleRow 6} (h : row ∈ w150D6Samples0245) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0245.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0245, List.all_append, Bool.and_self,
      w150D6Samples0245Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0245_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0245) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0245.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0245, List.all_append, Bool.and_self,
      w150D6Samples0245Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0245_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0245) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0245.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0245, List.all_append, Bool.and_self,
      w150D6Samples0245Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0246Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10420, 12252, 13144, 13590, 14664, 15130], 22⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 87615474⟩, ⟨80000094, 0⟩, ⟨96393542, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0246Chunk01_first : w150D6Samples0246Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0246Chunk01_second : w150D6Samples0246Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0246Chunk01_third : w150D6Samples0246Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0246Chunk01_fourth : w150D6Samples0246Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0246Chunk01_fifth : w150D6Samples0246Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0246 : List (SampleRow 6) :=
  w150D6Samples0246Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0246_first {row : SampleRow 6} (h : row ∈ w150D6Samples0246) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0246.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0246, List.all_append, Bool.and_self,
      w150D6Samples0246Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0246_second {row : SampleRow 6} (h : row ∈ w150D6Samples0246) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0246.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0246, List.all_append, Bool.and_self,
      w150D6Samples0246Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0246_third {row : SampleRow 6} (h : row ∈ w150D6Samples0246) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0246.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0246, List.all_append, Bool.and_self,
      w150D6Samples0246Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0246_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0246) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0246.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0246, List.all_append, Bool.and_self,
      w150D6Samples0246Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0246_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0246) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0246.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0246, List.all_append, Bool.and_self,
      w150D6Samples0246Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0247Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7650, 8646, 9354, 9852, 10656, 11442], 16⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 86769320⟩, ⟨73555650, 0⟩, ⟨92912132, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0247Chunk01_first : w150D6Samples0247Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0247Chunk01_second : w150D6Samples0247Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0247Chunk01_third : w150D6Samples0247Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0247Chunk01_fourth : w150D6Samples0247Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0247Chunk01_fifth : w150D6Samples0247Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0247 : List (SampleRow 6) :=
  w150D6Samples0247Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0247_first {row : SampleRow 6} (h : row ∈ w150D6Samples0247) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0247.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0247, List.all_append, Bool.and_self,
      w150D6Samples0247Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0247_second {row : SampleRow 6} (h : row ∈ w150D6Samples0247) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0247.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0247, List.all_append, Bool.and_self,
      w150D6Samples0247Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0247_third {row : SampleRow 6} (h : row ∈ w150D6Samples0247) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0247.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0247, List.all_append, Bool.and_self,
      w150D6Samples0247Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0247_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0247) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0247.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0247, List.all_append, Bool.and_self,
      w150D6Samples0247Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0247_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0247) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0247.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0247, List.all_append, Bool.and_self,
      w150D6Samples0247Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0248Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10590, 11700, 12978, 13086, 14652, 16194], 22⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 85923166⟩, ⟨67111206, 0⟩, ⟨89430722, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0248Chunk01_first : w150D6Samples0248Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0248Chunk01_second : w150D6Samples0248Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0248Chunk01_third : w150D6Samples0248Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0248Chunk01_fourth : w150D6Samples0248Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0248Chunk01_fifth : w150D6Samples0248Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0248 : List (SampleRow 6) :=
  w150D6Samples0248Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0248_first {row : SampleRow 6} (h : row ∈ w150D6Samples0248) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0248.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0248, List.all_append, Bool.and_self,
      w150D6Samples0248Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0248_second {row : SampleRow 6} (h : row ∈ w150D6Samples0248) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0248.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0248, List.all_append, Bool.and_self,
      w150D6Samples0248Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0248_third {row : SampleRow 6} (h : row ∈ w150D6Samples0248) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0248.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0248, List.all_append, Bool.and_self,
      w150D6Samples0248Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0248_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0248) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0248.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0248, List.all_append, Bool.and_self,
      w150D6Samples0248Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0248_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0248) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0248.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0248, List.all_append, Bool.and_self,
      w150D6Samples0248Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0249Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9918, 11172, 11262, 11334, 13320, 14994], 20⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 85077012⟩, ⟨60666762, 0⟩, ⟨85949312, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0249Chunk01_first : w150D6Samples0249Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0249Chunk01_second : w150D6Samples0249Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0249Chunk01_third : w150D6Samples0249Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0249Chunk01_fourth : w150D6Samples0249Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0249Chunk01_fifth : w150D6Samples0249Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0249 : List (SampleRow 6) :=
  w150D6Samples0249Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0249_first {row : SampleRow 6} (h : row ∈ w150D6Samples0249) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0249.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0249, List.all_append, Bool.and_self,
      w150D6Samples0249Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0249_second {row : SampleRow 6} (h : row ∈ w150D6Samples0249) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0249.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0249, List.all_append, Bool.and_self,
      w150D6Samples0249Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0249_third {row : SampleRow 6} (h : row ∈ w150D6Samples0249) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0249.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0249, List.all_append, Bool.and_self,
      w150D6Samples0249Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0249_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0249) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0249.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0249, List.all_append, Bool.and_self,
      w150D6Samples0249Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0249_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0249) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0249.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0249, List.all_append, Bool.and_self,
      w150D6Samples0249Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0250Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11522, 12206, 13142, 15478, 15984, 18068], 24⟩, ⟨⟨0, 180153938⟩, ⟨0, 240000000⟩, ⟨0, 96923166⟩, ⟨85555650, 0⟩, ⟨103421746, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0250Chunk01_first : w150D6Samples0250Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0250Chunk01_second : w150D6Samples0250Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0250Chunk01_third : w150D6Samples0250Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0250Chunk01_fourth : w150D6Samples0250Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0250Chunk01_fifth : w150D6Samples0250Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0250 : List (SampleRow 6) :=
  w150D6Samples0250Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0250_first {row : SampleRow 6} (h : row ∈ w150D6Samples0250) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0250.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0250, List.all_append, Bool.and_self,
      w150D6Samples0250Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0250_second {row : SampleRow 6} (h : row ∈ w150D6Samples0250) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0250.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0250, List.all_append, Bool.and_self,
      w150D6Samples0250Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0250_third {row : SampleRow 6} (h : row ∈ w150D6Samples0250) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0250.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0250, List.all_append, Bool.and_self,
      w150D6Samples0250Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0250_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0250) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0250.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0250, List.all_append, Bool.and_self,
      w150D6Samples0250Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0250_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0250) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0250.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0250, List.all_append, Bool.and_self,
      w150D6Samples0250Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0251Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7894, 8110, 8542, 10394, 10656, 12004], 16⟩, ⟨⟨0, 180153938⟩, ⟨0, 240000000⟩, ⟨0, 97769320⟩, ⟨92000094, 0⟩, ⟨106903156, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0251Chunk01_first : w150D6Samples0251Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0251Chunk01_second : w150D6Samples0251Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0251Chunk01_third : w150D6Samples0251Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0251Chunk01_fourth : w150D6Samples0251Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0251Chunk01_fifth : w150D6Samples0251Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0251 : List (SampleRow 6) :=
  w150D6Samples0251Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0251_first {row : SampleRow 6} (h : row ∈ w150D6Samples0251) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0251.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0251, List.all_append, Bool.and_self,
      w150D6Samples0251Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0251_second {row : SampleRow 6} (h : row ∈ w150D6Samples0251) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0251.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0251, List.all_append, Bool.and_self,
      w150D6Samples0251Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0251_third {row : SampleRow 6} (h : row ∈ w150D6Samples0251) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0251.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0251, List.all_append, Bool.and_self,
      w150D6Samples0251Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0251_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0251) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0251.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0251, List.all_append, Bool.and_self,
      w150D6Samples0251Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0251_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0251) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0251.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0251, List.all_append, Bool.and_self,
      w150D6Samples0251Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0252Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11676, 11820, 13476, 15252, 15984, 18192], 24⟩, ⟨⟨0, 180153938⟩, ⟨0, 240000000⟩, ⟨0, 96077012⟩, ⟨79111206, 0⟩, ⟨99940336, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0252Chunk01_first : w150D6Samples0252Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0252Chunk01_second : w150D6Samples0252Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0252Chunk01_third : w150D6Samples0252Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0252Chunk01_fourth : w150D6Samples0252Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0252Chunk01_fifth : w150D6Samples0252Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0252 : List (SampleRow 6) :=
  w150D6Samples0252Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0252_first {row : SampleRow 6} (h : row ∈ w150D6Samples0252) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0252.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0252, List.all_append, Bool.and_self,
      w150D6Samples0252Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0252_second {row : SampleRow 6} (h : row ∈ w150D6Samples0252) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0252.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0252, List.all_append, Bool.and_self,
      w150D6Samples0252Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0252_third {row : SampleRow 6} (h : row ∈ w150D6Samples0252) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0252.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0252, List.all_append, Bool.and_self,
      w150D6Samples0252Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0252_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0252) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0252.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0252, List.all_append, Bool.and_self,
      w150D6Samples0252Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0252_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0252) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0252.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0252, List.all_append, Bool.and_self,
      w150D6Samples0252Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0253Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8212, 8284, 8356, 9716, 10656, 12376], 16⟩, ⟨⟨0, 180153938⟩, ⟨0, 240000000⟩, ⟨0, 95230858⟩, ⟨72666762, 0⟩, ⟨96458926, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0253Chunk01_first : w150D6Samples0253Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0253Chunk01_second : w150D6Samples0253Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0253Chunk01_third : w150D6Samples0253Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0253Chunk01_fourth : w150D6Samples0253Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0253Chunk01_fifth : w150D6Samples0253Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0253 : List (SampleRow 6) :=
  w150D6Samples0253Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0253_first {row : SampleRow 6} (h : row ∈ w150D6Samples0253) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0253.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0253, List.all_append, Bool.and_self,
      w150D6Samples0253Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0253_second {row : SampleRow 6} (h : row ∈ w150D6Samples0253) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0253.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0253, List.all_append, Bool.and_self,
      w150D6Samples0253Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0253_third {row : SampleRow 6} (h : row ∈ w150D6Samples0253) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0253.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0253, List.all_append, Bool.and_self,
      w150D6Samples0253Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0253_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0253) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0253.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0253, List.all_append, Bool.and_self,
      w150D6Samples0253Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0253_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0253) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0253.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0253, List.all_append, Bool.and_self,
      w150D6Samples0253Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0254Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9884, 10514, 11486, 12652, 13320, 14144], 20⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 86769320⟩, ⟨73555650, 0⟩, ⟨92912132, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0254Chunk01_first : w150D6Samples0254Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0254Chunk01_second : w150D6Samples0254Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0254Chunk01_third : w150D6Samples0254Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0254Chunk01_fourth : w150D6Samples0254Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0254Chunk01_fifth : w150D6Samples0254Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0254 : List (SampleRow 6) :=
  w150D6Samples0254Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0254_first {row : SampleRow 6} (h : row ∈ w150D6Samples0254) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0254.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0254, List.all_append, Bool.and_self,
      w150D6Samples0254Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0254_second {row : SampleRow 6} (h : row ∈ w150D6Samples0254) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0254.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0254, List.all_append, Bool.and_self,
      w150D6Samples0254Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0254_third {row : SampleRow 6} (h : row ∈ w150D6Samples0254) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0254.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0254, List.all_append, Bool.and_self,
      w150D6Samples0254Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0254_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0254) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0254.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0254, List.all_append, Bool.and_self,
      w150D6Samples0254Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0254_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0254) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0254.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0254, List.all_append, Bool.and_self,
      w150D6Samples0254Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0255Chunk01 : List (SampleRow 6) := [
  ⟨⟨![13244, 13714, 14654, 16740, 17316, 17932], 26⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 87615474⟩, ⟨80000094, 0⟩, ⟨96393542, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0255Chunk01_first : w150D6Samples0255Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0255Chunk01_second : w150D6Samples0255Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0255Chunk01_third : w150D6Samples0255Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0255Chunk01_fourth : w150D6Samples0255Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0255Chunk01_fifth : w150D6Samples0255Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0255 : List (SampleRow 6) :=
  w150D6Samples0255Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0255_first {row : SampleRow 6} (h : row ∈ w150D6Samples0255) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0255.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0255, List.all_append, Bool.and_self,
      w150D6Samples0255Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0255_second {row : SampleRow 6} (h : row ∈ w150D6Samples0255) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0255.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0255, List.all_append, Bool.and_self,
      w150D6Samples0255Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0255_third {row : SampleRow 6} (h : row ∈ w150D6Samples0255) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0255.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0255, List.all_append, Bool.and_self,
      w150D6Samples0255Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0255_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0255) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0255.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0255, List.all_append, Bool.and_self,
      w150D6Samples0255Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0255_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0255) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0255.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0255, List.all_append, Bool.and_self,
      w150D6Samples0255Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0256Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10122, 10230, 11682, 12342, 13320, 14304], 20⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 85923166⟩, ⟨67111206, 0⟩, ⟨89430722, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0256Chunk01_first : w150D6Samples0256Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0256Chunk01_second : w150D6Samples0256Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0256Chunk01_third : w150D6Samples0256Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0256Chunk01_fourth : w150D6Samples0256Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0256Chunk01_fifth : w150D6Samples0256Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0256 : List (SampleRow 6) :=
  w150D6Samples0256Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0256_first {row : SampleRow 6} (h : row ∈ w150D6Samples0256) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0256.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0256, List.all_append, Bool.and_self,
      w150D6Samples0256Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0256_second {row : SampleRow 6} (h : row ∈ w150D6Samples0256) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0256.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0256, List.all_append, Bool.and_self,
      w150D6Samples0256Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0256_third {row : SampleRow 6} (h : row ∈ w150D6Samples0256) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0256.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0256, List.all_append, Bool.and_self,
      w150D6Samples0256Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0256_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0256) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0256.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0256, List.all_append, Bool.and_self,
      w150D6Samples0256Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0256_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0256) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0256.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0256, List.all_append, Bool.and_self,
      w150D6Samples0256Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0257Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8566, 8638, 8710, 9362, 10656, 11668], 16⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 85077012⟩, ⟨60666762, 0⟩, ⟨85949312, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0257Chunk01_first : w150D6Samples0257Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0257Chunk01_second : w150D6Samples0257Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0257Chunk01_third : w150D6Samples0257Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0257Chunk01_fourth : w150D6Samples0257Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0257Chunk01_fifth : w150D6Samples0257Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0257 : List (SampleRow 6) :=
  w150D6Samples0257Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0257_first {row : SampleRow 6} (h : row ∈ w150D6Samples0257) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0257.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0257, List.all_append, Bool.and_self,
      w150D6Samples0257Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0257_second {row : SampleRow 6} (h : row ∈ w150D6Samples0257) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0257.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0257, List.all_append, Bool.and_self,
      w150D6Samples0257Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0257_third {row : SampleRow 6} (h : row ∈ w150D6Samples0257) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0257.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0257, List.all_append, Bool.and_self,
      w150D6Samples0257Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0257_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0257) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0257.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0257, List.all_append, Bool.and_self,
      w150D6Samples0257Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0257_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0257) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0257.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0257, List.all_append, Bool.and_self,
      w150D6Samples0257Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0258Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4592, 5290, 6142, 6584, 6616, 6776], 10⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 234230858⟩, ⟨199333428, 0⟩, ⟨257817046, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0258Chunk01_first : w150D6Samples0258Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0258Chunk01_second : w150D6Samples0258Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0258Chunk01_third : w150D6Samples0258Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0258Chunk01_fourth : w150D6Samples0258Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0258Chunk01_fifth : w150D6Samples0258Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0258 : List (SampleRow 6) :=
  w150D6Samples0258Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0258_first {row : SampleRow 6} (h : row ∈ w150D6Samples0258) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0258.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0258, List.all_append, Bool.and_self,
      w150D6Samples0258Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0258_second {row : SampleRow 6} (h : row ∈ w150D6Samples0258) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0258.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0258, List.all_append, Bool.and_self,
      w150D6Samples0258Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0258_third {row : SampleRow 6} (h : row ∈ w150D6Samples0258) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0258.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0258, List.all_append, Bool.and_self,
      w150D6Samples0258Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0258_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0258) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0258.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0258, List.all_append, Bool.and_self,
      w150D6Samples0258Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0258_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0258) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0258.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0258, List.all_append, Bool.and_self,
      w150D6Samples0258Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0259Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9718, 10754, 11986, 12650, 13324, 13568], 20⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 90230858⟩, ⟨63333428, 0⟩, ⟨99299738, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0259Chunk01_first : w150D6Samples0259Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0259Chunk01_second : w150D6Samples0259Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0259Chunk01_third : w150D6Samples0259Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0259Chunk01_fourth : w150D6Samples0259Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0259Chunk01_fifth : w150D6Samples0259Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0259 : List (SampleRow 6) :=
  w150D6Samples0259Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0259_first {row : SampleRow 6} (h : row ∈ w150D6Samples0259) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0259.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0259, List.all_append, Bool.and_self,
      w150D6Samples0259Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0259_second {row : SampleRow 6} (h : row ∈ w150D6Samples0259) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0259.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0259, List.all_append, Bool.and_self,
      w150D6Samples0259Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0259_third {row : SampleRow 6} (h : row ∈ w150D6Samples0259) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0259.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0259, List.all_append, Bool.and_self,
      w150D6Samples0259Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0259_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0259) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0259.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0259, List.all_append, Bool.and_self,
      w150D6Samples0259Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0259_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0259) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0259.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0259, List.all_append, Bool.and_self,
      w150D6Samples0259Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0260Chunk01 : List (SampleRow 6) := [
  ⟨⟨![14796, 16020, 17724, 18948, 19980, 20532], 30⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 89384704⟩, ⟨56888984, 0⟩, ⟨95818328, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0260Chunk01_first : w150D6Samples0260Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0260Chunk01_second : w150D6Samples0260Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0260Chunk01_third : w150D6Samples0260Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0260Chunk01_fourth : w150D6Samples0260Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0260Chunk01_fifth : w150D6Samples0260Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0260 : List (SampleRow 6) :=
  w150D6Samples0260Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0260_first {row : SampleRow 6} (h : row ∈ w150D6Samples0260) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0260.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0260, List.all_append, Bool.and_self,
      w150D6Samples0260Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0260_second {row : SampleRow 6} (h : row ∈ w150D6Samples0260) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0260.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0260, List.all_append, Bool.and_self,
      w150D6Samples0260Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0260_third {row : SampleRow 6} (h : row ∈ w150D6Samples0260) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0260.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0260, List.all_append, Bool.and_self,
      w150D6Samples0260Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0260_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0260) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0260.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0260, List.all_append, Bool.and_self,
      w150D6Samples0260Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0260_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0260) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0260.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0260, List.all_append, Bool.and_self,
      w150D6Samples0260Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0261Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9060, 9588, 10548, 11400, 11988, 12216], 18⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 90230858⟩, ⟨63333428, 0⟩, ⟨99299738, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0261Chunk01_first : w150D6Samples0261Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0261Chunk01_second : w150D6Samples0261Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0261Chunk01_third : w150D6Samples0261Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0261Chunk01_fourth : w150D6Samples0261Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0261Chunk01_fifth : w150D6Samples0261Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0261 : List (SampleRow 6) :=
  w150D6Samples0261Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0261_first {row : SampleRow 6} (h : row ∈ w150D6Samples0261) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0261.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0261, List.all_append, Bool.and_self,
      w150D6Samples0261Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0261_second {row : SampleRow 6} (h : row ∈ w150D6Samples0261) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0261.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0261, List.all_append, Bool.and_self,
      w150D6Samples0261Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0261_third {row : SampleRow 6} (h : row ∈ w150D6Samples0261) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0261.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0261, List.all_append, Bool.and_self,
      w150D6Samples0261Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0261_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0261) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0261.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0261, List.all_append, Bool.and_self,
      w150D6Samples0261Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0261_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0261) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0261.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0261, List.all_append, Bool.and_self,
      w150D6Samples0261Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0262Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8076, 8220, 9708, 9852, 10656, 11088], 16⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 88538550⟩, ⟨50444540, 0⟩, ⟨92336918, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0262Chunk01_first : w150D6Samples0262Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0262Chunk01_second : w150D6Samples0262Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0262Chunk01_third : w150D6Samples0262Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0262Chunk01_fourth : w150D6Samples0262Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0262Chunk01_fifth : w150D6Samples0262Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0262 : List (SampleRow 6) :=
  w150D6Samples0262Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0262_first {row : SampleRow 6} (h : row ∈ w150D6Samples0262) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0262.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0262, List.all_append, Bool.and_self,
      w150D6Samples0262Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0262_second {row : SampleRow 6} (h : row ∈ w150D6Samples0262) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0262.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0262, List.all_append, Bool.and_self,
      w150D6Samples0262Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0262_third {row : SampleRow 6} (h : row ∈ w150D6Samples0262) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0262.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0262, List.all_append, Bool.and_self,
      w150D6Samples0262Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0262_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0262) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0262.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0262, List.all_append, Bool.and_self,
      w150D6Samples0262Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0262_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0262) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0262.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0262, List.all_append, Bool.and_self,
      w150D6Samples0262Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0263Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5508, 5580, 5616, 5688, 6660, 6948], 10⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 87692396⟩, ⟨44000096, 0⟩, ⟨88855508, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0263Chunk01_first : w150D6Samples0263Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0263Chunk01_second : w150D6Samples0263Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0263Chunk01_third : w150D6Samples0263Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0263Chunk01_fourth : w150D6Samples0263Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0263Chunk01_fifth : w150D6Samples0263Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0263Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2760, 2912, 3944, 3952, 3968, 4064], 6⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 236846242⟩, ⟨182666762, 0⟩, ⟨260723242, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0263Chunk02_first : w150D6Samples0263Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0263Chunk02_second : w150D6Samples0263Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0263Chunk02_third : w150D6Samples0263Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0263Chunk02_fourth : w150D6Samples0263Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0263Chunk02_fifth : w150D6Samples0263Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0263 : List (SampleRow 6) :=
  w150D6Samples0263Chunk01 ++ w150D6Samples0263Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0263_first {row : SampleRow 6} (h : row ∈ w150D6Samples0263) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0263.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0263, List.all_append, Bool.and_self,
      w150D6Samples0263Chunk01_first, w150D6Samples0263Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0263_second {row : SampleRow 6} (h : row ∈ w150D6Samples0263) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0263.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0263, List.all_append, Bool.and_self,
      w150D6Samples0263Chunk01_second, w150D6Samples0263Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0263_third {row : SampleRow 6} (h : row ∈ w150D6Samples0263) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0263.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0263, List.all_append, Bool.and_self,
      w150D6Samples0263Chunk01_third, w150D6Samples0263Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0263_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0263) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0263.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0263, List.all_append, Bool.and_self,
      w150D6Samples0263Chunk01_fourth, w150D6Samples0263Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0263_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0263) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0263.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0263, List.all_append, Bool.and_self,
      w150D6Samples0263Chunk01_fifth, w150D6Samples0263Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0264Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8536, 8848, 10468, 10500, 11324, 11524], 17⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 92846242⟩, ⟨46666762, 0⟩, ⟨102205934, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0264Chunk01_first : w150D6Samples0264Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0264Chunk01_second : w150D6Samples0264Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0264Chunk01_third : w150D6Samples0264Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0264Chunk01_fourth : w150D6Samples0264Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0264Chunk01_fifth : w150D6Samples0264Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0264 : List (SampleRow 6) :=
  w150D6Samples0264Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0264_first {row : SampleRow 6} (h : row ∈ w150D6Samples0264) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0264.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0264, List.all_append, Bool.and_self,
      w150D6Samples0264Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0264_second {row : SampleRow 6} (h : row ∈ w150D6Samples0264) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0264.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0264, List.all_append, Bool.and_self,
      w150D6Samples0264Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0264_third {row : SampleRow 6} (h : row ∈ w150D6Samples0264) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0264.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0264, List.all_append, Bool.and_self,
      w150D6Samples0264Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0264_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0264) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0264.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0264, List.all_append, Bool.and_self,
      w150D6Samples0264Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0264_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0264) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0264.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0264, List.all_append, Bool.and_self,
      w150D6Samples0264Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0265Chunk01 : List (SampleRow 6) := [
  ⟨⟨![12254, 12470, 14594, 14810, 15984, 16288], 24⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 92000088⟩, ⟨40222318, 0⟩, ⟨98724524, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0265Chunk01_first : w150D6Samples0265Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0265Chunk01_second : w150D6Samples0265Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0265Chunk01_third : w150D6Samples0265Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0265Chunk01_fourth : w150D6Samples0265Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0265Chunk01_fifth : w150D6Samples0265Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0265 : List (SampleRow 6) :=
  w150D6Samples0265Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0265_first {row : SampleRow 6} (h : row ∈ w150D6Samples0265) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0265.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0265, List.all_append, Bool.and_self,
      w150D6Samples0265Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0265_second {row : SampleRow 6} (h : row ∈ w150D6Samples0265) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0265.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0265, List.all_append, Bool.and_self,
      w150D6Samples0265Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0265_third {row : SampleRow 6} (h : row ∈ w150D6Samples0265) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0265.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0265, List.all_append, Bool.and_self,
      w150D6Samples0265Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0265_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0265) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0265.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0265, List.all_append, Bool.and_self,
      w150D6Samples0265Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0265_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0265) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0265.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0265, List.all_append, Bool.and_self,
      w150D6Samples0265Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0266Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8264, 8296, 9624, 9912, 10656, 10848], 16⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 92846242⟩, ⟨46666762, 0⟩, ⟨102205934, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0266Chunk01_first : w150D6Samples0266Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0266Chunk01_second : w150D6Samples0266Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0266Chunk01_third : w150D6Samples0266Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0266Chunk01_fourth : w150D6Samples0266Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0266Chunk01_fifth : w150D6Samples0266Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0266 : List (SampleRow 6) :=
  w150D6Samples0266Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0266_first {row : SampleRow 6} (h : row ∈ w150D6Samples0266) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0266.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0266, List.all_append, Bool.and_self,
      w150D6Samples0266Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0266_second {row : SampleRow 6} (h : row ∈ w150D6Samples0266) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0266.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0266, List.all_append, Bool.and_self,
      w150D6Samples0266Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0266_third {row : SampleRow 6} (h : row ∈ w150D6Samples0266) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0266.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0266, List.all_append, Bool.and_self,
      w150D6Samples0266Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0266_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0266) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0266.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0266, List.all_append, Bool.and_self,
      w150D6Samples0266Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0266_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0266) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0266.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0266, List.all_append, Bool.and_self,
      w150D6Samples0266Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0267Chunk01 : List (SampleRow 6) := [
  ⟨⟨![13352, 13464, 15798, 15910, 17316, 17760], 26⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 91153934⟩, ⟨33777874, 0⟩, ⟨95243114, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0267Chunk01_first : w150D6Samples0267Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0267Chunk01_second : w150D6Samples0267Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0267Chunk01_third : w150D6Samples0267Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0267Chunk01_fourth : w150D6Samples0267Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0267Chunk01_fifth : w150D6Samples0267Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0267 : List (SampleRow 6) :=
  w150D6Samples0267Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0267_first {row : SampleRow 6} (h : row ∈ w150D6Samples0267) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0267.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0267, List.all_append, Bool.and_self,
      w150D6Samples0267Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0267_second {row : SampleRow 6} (h : row ∈ w150D6Samples0267) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0267.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0267, List.all_append, Bool.and_self,
      w150D6Samples0267Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0267_third {row : SampleRow 6} (h : row ∈ w150D6Samples0267) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0267.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0267, List.all_append, Bool.and_self,
      w150D6Samples0267Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0267_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0267) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0267.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0267, List.all_append, Bool.and_self,
      w150D6Samples0267Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0267_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0267) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0267.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0267, List.all_append, Bool.and_self,
      w150D6Samples0267Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0268Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5544, 5580, 5634, 5670, 6660, 6912], 10⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 90307780⟩, ⟨27333430, 0⟩, ⟨91761704, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0268Chunk01_first : w150D6Samples0268Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0268Chunk01_second : w150D6Samples0268Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0268Chunk01_third : w150D6Samples0268Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0268Chunk01_fourth : w150D6Samples0268Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0268Chunk01_fifth : w150D6Samples0268Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0268Chunk02 : List (SampleRow 6) := [
  ⟨⟨![5506, 5670, 5686, 5702, 6660, 6776], 10⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 95461626⟩, ⟨30000096, 0⟩, ⟨105112130, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0268Chunk02_first : w150D6Samples0268Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0268Chunk02_second : w150D6Samples0268Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0268Chunk02_third : w150D6Samples0268Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0268Chunk02_fourth : w150D6Samples0268Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0268Chunk02_fifth : w150D6Samples0268Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0268 : List (SampleRow 6) :=
  w150D6Samples0268Chunk01 ++ w150D6Samples0268Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0268_first {row : SampleRow 6} (h : row ∈ w150D6Samples0268) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0268.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0268, List.all_append, Bool.and_self,
      w150D6Samples0268Chunk01_first, w150D6Samples0268Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0268_second {row : SampleRow 6} (h : row ∈ w150D6Samples0268) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0268.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0268, List.all_append, Bool.and_self,
      w150D6Samples0268Chunk01_second, w150D6Samples0268Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0268_third {row : SampleRow 6} (h : row ∈ w150D6Samples0268) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0268.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0268, List.all_append, Bool.and_self,
      w150D6Samples0268Chunk01_third, w150D6Samples0268Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0268_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0268) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0268.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0268, List.all_append, Bool.and_self,
      w150D6Samples0268Chunk01_fourth, w150D6Samples0268Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0268_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0268) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0268.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0268, List.all_append, Bool.and_self,
      w150D6Samples0268Chunk01_fifth, w150D6Samples0268Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D7Data004 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0084Chunk01 : List (SampleRow 7) := [
  ⟨⟨![7044, 7299, 7350, 7418, 7520, 7724, 9645], 15⟩, ⟨⟨0, 270384924⟩, ⟨0, 240000000⟩, ⟨0, 89231012⟩, ⟨593333662, 0⟩, ⟨175551068, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0084Chunk01_first : w150D7Samples0084Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0084Chunk01_second : w150D7Samples0084Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0084Chunk01_third : w150D7Samples0084Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0084Chunk01_fourth : w150D7Samples0084Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0084Chunk01_fifth : w150D7Samples0084Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0084Chunk02 : List (SampleRow 7) := [
  ⟨⟨![7078, 7282, 7333, 7401, 7503, 7707, 9696], 15⟩, ⟨⟨0, 283461844⟩, ⟨0, 240000000⟩, ⟨0, 100769472⟩, ⟨570000332, 0⟩, ⟨183563888, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0084Chunk02_first : w150D7Samples0084Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0084Chunk02_second : w150D7Samples0084Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0084Chunk02_third : w150D7Samples0084Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0084Chunk02_fourth : w150D7Samples0084Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0084Chunk02_fifth : w150D7Samples0084Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0084 : List (SampleRow 7) :=
  w150D7Samples0084Chunk01 ++ w150D7Samples0084Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0084_first {row : SampleRow 7} (h : row ∈ w150D7Samples0084) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0084.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0084, List.all_append, Bool.and_self,
      w150D7Samples0084Chunk01_first, w150D7Samples0084Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0084_second {row : SampleRow 7} (h : row ∈ w150D7Samples0084) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0084.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0084, List.all_append, Bool.and_self,
      w150D7Samples0084Chunk01_second, w150D7Samples0084Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0084_third {row : SampleRow 7} (h : row ∈ w150D7Samples0084) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0084.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0084, List.all_append, Bool.and_self,
      w150D7Samples0084Chunk01_third, w150D7Samples0084Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0084_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0084) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0084.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0084, List.all_append, Bool.and_self,
      w150D7Samples0084Chunk01_fourth, w150D7Samples0084Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0084_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0084) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0084.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0084, List.all_append, Bool.and_self,
      w150D7Samples0084Chunk01_fifth, w150D7Samples0084Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0085Chunk01 : List (SampleRow 7) := [
  ⟨⟨![9186, 9582, 9681, 9813, 10011, 10407, 13320], 20⟩, ⟨⟨0, 322692592⟩, ⟨0, 240000000⟩, ⟨0, 140000232⟩, ⟨570000250, 0⟩, ⟨197358800, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0085Chunk01_first : w150D7Samples0085Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0085Chunk01_second : w150D7Samples0085Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0085Chunk01_third : w150D7Samples0085Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0085Chunk01_fourth : w150D7Samples0085Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0085Chunk01_fifth : w150D7Samples0085Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0085 : List (SampleRow 7) :=
  w150D7Samples0085Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0085_first {row : SampleRow 7} (h : row ∈ w150D7Samples0085) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0085.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0085, List.all_append, Bool.and_self,
      w150D7Samples0085Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0085_second {row : SampleRow 7} (h : row ∈ w150D7Samples0085) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0085.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0085, List.all_append, Bool.and_self,
      w150D7Samples0085Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0085_third {row : SampleRow 7} (h : row ∈ w150D7Samples0085) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0085.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0085, List.all_append, Bool.and_self,
      w150D7Samples0085Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0085_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0085) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0085.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0085, List.all_append, Bool.and_self,
      w150D7Samples0085Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0085_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0085) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0085.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0085, List.all_append, Bool.and_self,
      w150D7Samples0085Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0086Chunk01 : List (SampleRow 7) := [
  ⟨⟨![11070, 11450, 11545, 11797, 11987, 12367, 16184], 24⟩, ⟨⟨0, 322692592⟩, ⟨0, 240000000⟩, ⟨0, 140000232⟩, ⟨570000312, 0⟩, ⟨196416438, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0086Chunk01_first : w150D7Samples0086Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0086Chunk01_second : w150D7Samples0086Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0086Chunk01_third : w150D7Samples0086Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0086Chunk01_fourth : w150D7Samples0086Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0086Chunk01_fifth : w150D7Samples0086Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0086 : List (SampleRow 7) :=
  w150D7Samples0086Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0086_first {row : SampleRow 7} (h : row ∈ w150D7Samples0086) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0086.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0086, List.all_append, Bool.and_self,
      w150D7Samples0086Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0086_second {row : SampleRow 7} (h : row ∈ w150D7Samples0086) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0086.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0086, List.all_append, Bool.and_self,
      w150D7Samples0086Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0086_third {row : SampleRow 7} (h : row ∈ w150D7Samples0086) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0086.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0086, List.all_append, Bool.and_self,
      w150D7Samples0086Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0086_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0086) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0086.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0086, List.all_append, Bool.and_self,
      w150D7Samples0086Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0086_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0086) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0086.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0086, List.all_append, Bool.and_self,
      w150D7Samples0086Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0087Chunk01 : List (SampleRow 7) := [
  ⟨⟨![11507, 11773, 11859, 12073, 12206, 12472, 18110], 25⟩, ⟨⟨0, 322692592⟩, ⟨0, 240000000⟩, ⟨0, 157307910⟩, ⟨583333672, 0⟩, ⟨209378030, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0087Chunk01_first : w150D7Samples0087Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0087Chunk01_second : w150D7Samples0087Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0087Chunk01_third : w150D7Samples0087Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0087Chunk01_fourth : w150D7Samples0087Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0087Chunk01_fifth : w150D7Samples0087Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0087 : List (SampleRow 7) :=
  w150D7Samples0087Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0087_first {row : SampleRow 7} (h : row ∈ w150D7Samples0087) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0087.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0087, List.all_append, Bool.and_self,
      w150D7Samples0087Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0087_second {row : SampleRow 7} (h : row ∈ w150D7Samples0087) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0087.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0087, List.all_append, Bool.and_self,
      w150D7Samples0087Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0087_third {row : SampleRow 7} (h : row ∈ w150D7Samples0087) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0087.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0087, List.all_append, Bool.and_self,
      w150D7Samples0087Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0087_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0087) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0087.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0087, List.all_append, Bool.and_self,
      w150D7Samples0087Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0087_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0087) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0087.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0087, List.all_append, Bool.and_self,
      w150D7Samples0087Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0088Chunk01 : List (SampleRow 7) := [
  ⟨⟨![5485, 5563, 5602, 5628, 5667, 5745, 9510], 12⟩, ⟨⟨0, 322692592⟩, ⟨0, 240000000⟩, ⟨0, 174615612⟩, ⟨540000302, 0⟩, ⟨223128020, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0088Chunk01_first : w150D7Samples0088Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0088Chunk01_second : w150D7Samples0088Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0088Chunk01_third : w150D7Samples0088Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0088Chunk01_fourth : w150D7Samples0088Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0088Chunk01_fifth : w150D7Samples0088Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0088 : List (SampleRow 7) :=
  w150D7Samples0088Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0088_first {row : SampleRow 7} (h : row ∈ w150D7Samples0088) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0088.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0088, List.all_append, Bool.and_self,
      w150D7Samples0088Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0088_second {row : SampleRow 7} (h : row ∈ w150D7Samples0088) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0088.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0088, List.all_append, Bool.and_self,
      w150D7Samples0088Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0088_third {row : SampleRow 7} (h : row ∈ w150D7Samples0088) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0088.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0088, List.all_append, Bool.and_self,
      w150D7Samples0088Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0088_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0088) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0088.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0088, List.all_append, Bool.and_self,
      w150D7Samples0088Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0088_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0088) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0088.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0088, List.all_append, Bool.and_self,
      w150D7Samples0088Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0001 : List MassRow := [
  ⟨⟨151200, [[21600, 21294, 21294, 19152, 20580, 21056, 21294], [21600, 21294, 21294, 22008, 20580, 21056, 21294], [21600, 21294, 21294, 22008, 22008, 21056, 21294], [21600, 21294, 21294, 22008, 22008, 22008, 21294], [21600, 21294, 21294, 22008, 22008, 22008, 22008], [21600, 22365, 21294, 22008, 22008, 22008, 22008], [21600, 22365, 23436, 22008, 22008, 22008, 22008]], 24137569, 228562145280000000000000⟩, 3, 870891269936, 870891579566⟩,
  ⟨⟨108000, [[14904, 15210, 15210, 13680, 14700, 15040, 15210], [14904, 15210, 15210, 15720, 14700, 15040, 15210], [14904, 15210, 15210, 15720, 15720, 15040, 15210], [14904, 15210, 15210, 15720, 15720, 15720, 15210], [16128, 15210, 15210, 15720, 15720, 15720, 15720], [16128, 15975, 15210, 15720, 15720, 15720, 15720], [16128, 15975, 16740, 15720, 15720, 15720, 15720]], 24137569, 163258675200000000000000⟩, 3, 1220068801583, 1220069264838⟩,
  ⟨⟨108000, [[14904, 15210, 15210, 14904, 13680, 14700, 15040], [14904, 15210, 15210, 14904, 15720, 14700, 15040], [14904, 15210, 15210, 14904, 15720, 15720, 15040], [15516, 15210, 15210, 14904, 15720, 15720, 15720], [15516, 15210, 15210, 16128, 15720, 15720, 15720], [16128, 15975, 15210, 16128, 15720, 15720, 15720], [16128, 15975, 16740, 16128, 15720, 15720, 15720]], 24137569, 136048896000000000000000⟩, 3, 1464657792978, 1464658348884⟩,
  ⟨⟨54000, [[7350, 7605, 7452, 6840, 7350, 7520, 7452], [7350, 7605, 7452, 7860, 7350, 7520, 7452], [7350, 7605, 7452, 7860, 7860, 7520, 7452], [7860, 7605, 7452, 7860, 7860, 7860, 7758], [7860, 7605, 8064, 7860, 7860, 7860, 7758], [7860, 7605, 8064, 7860, 7860, 7860, 8064], [8370, 8370, 8064, 7860, 7860, 7860, 8064]], 24137569, 102036672000000000000000⟩, 3, 1954272661115, 1954273566335⟩,
  ⟨⟨54000, [[6840, 7452, 6840, 7350, 7520, 7452, 7350], [6840, 7452, 7860, 7350, 7520, 7452, 7350], [6840, 7452, 7860, 7860, 7520, 7452, 7350], [8370, 7452, 7860, 7860, 7860, 7758, 7860], [8370, 8064, 7860, 7860, 7860, 7758, 7860], [8370, 8064, 7860, 7860, 7860, 8064, 7860], [8370, 8064, 7860, 7860, 7860, 8064, 8370]], 24137569, 51018336000000000000000⟩, 4, 3919221934553, 3919222653524⟩,
  ⟨⟨252000, [[35490, 35490, 33960, 34776, 31920, 34300, 34776], [35490, 35490, 33960, 34776, 36680, 34300, 34776], [35490, 35490, 36000, 34776, 36680, 36680, 34776], [35490, 35490, 36000, 34776, 36680, 36680, 36204], [35490, 35490, 36000, 37632, 36680, 36680, 36204], [37275, 35490, 38040, 37632, 36680, 36680, 37632], [37275, 39060, 38040, 37632, 36680, 36680, 37632]], 24137569, 105815808000000000000000⟩, 3, 1884284058368, 1884285047229⟩,
  ⟨⟨126000, [[17150, 17745, 16980, 17388, 15960, 17150, 17388], [17150, 17745, 16980, 17388, 18340, 17150, 17388], [17150, 17745, 18000, 17388, 18340, 18340, 17388], [18340, 17745, 18000, 17388, 18340, 18340, 18102], [18340, 17745, 18000, 18816, 18340, 18340, 18102], [18340, 17745, 19020, 18816, 18340, 18340, 18816], [19530, 19530, 19020, 18816, 18340, 18340, 18816]], 24137569, 79361856000000000000000⟩, 3, 2514231041991, 2514232634226⟩,
  ⟨⟨126000, [[15960, 16980, 17388, 15960, 17150, 17388, 17150], [15960, 16980, 17388, 18340, 17150, 17388, 17150], [15960, 18000, 17388, 18340, 18340, 17388, 17150], [19530, 18000, 17388, 18340, 18340, 18102, 18340], [19530, 18000, 18816, 18340, 18340, 18102, 18340], [19530, 19020, 18816, 18340, 18340, 18816, 18340], [19530, 19020, 18816, 18340, 18340, 18816, 19530]], 24137569, 39680928000000000000000⟩, 4, 5042569736285, 5042570622553⟩,
  ⟨⟨252000, [[35490, 33705, 34776, 31920, 34300, 33960, 34300], [35490, 33705, 34776, 36680, 34300, 33960, 34300], [35490, 35490, 34776, 36680, 36680, 36000, 34300], [35490, 35490, 34776, 36680, 36680, 36000, 36680], [35490, 37275, 37632, 36680, 36680, 36000, 36680], [35490, 37275, 37632, 36680, 36680, 38040, 36680], [39060, 39060, 37632, 36680, 36680, 38040, 39060]], 24137569, 63489484800000000000000⟩, 3, 3144893052618, 3144895322331⟩,
  ⟨⟨252000, [[31920, 33705, 34776, 31920, 34300, 33960, 34300], [31920, 33705, 34776, 36680, 34300, 33960, 34300], [31920, 35490, 34776, 36680, 36680, 36000, 34300], [39060, 35490, 34776, 36680, 36680, 36000, 36680], [39060, 37275, 37632, 36680, 36680, 36000, 36680], [39060, 37275, 37632, 36680, 36680, 38040, 36680], [39060, 39060, 37632, 36680, 36680, 38040, 39060]], 24137569, 31744742400000000000000⟩, 4, 6307933105440, 6307934213275⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0001_checked :
    w150MassD7Chunk0001.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0002 : List MassRow := [
  ⟨⟨252000, [[31920, 34776, 31920, 31920, 34300, 33960, 33705], [31920, 34776, 31920, 36680, 34300, 33960, 33705], [35490, 34776, 31920, 36680, 36680, 36000, 35490], [35490, 34776, 39060, 36680, 36680, 36000, 35490], [39060, 37632, 39060, 36680, 36680, 36000, 37275], [39060, 37632, 39060, 36680, 36680, 38040, 37275], [39060, 37632, 39060, 36680, 36680, 38040, 39060]], 24137569, 21163161600000000000000⟩, 4, 9480157194729, 9480158856481⟩,
  ⟨⟨50400, [[7098, 6384, 6384, 6860, 6792, 6741, 6860], [7098, 6384, 7336, 6860, 6792, 6741, 6860], [7098, 7336, 7336, 7336, 7200, 7098, 6860], [7098, 7336, 7336, 7336, 7200, 7098, 7336], [7098, 7336, 7336, 7336, 7200, 7455, 7336], [7098, 7336, 7336, 7336, 7608, 7455, 7336], [7812, 8288, 7336, 7336, 7608, 7812, 7812]], 24137569, 38093690880000000000000⟩, 4, 5252201714061, 5252201998508⟩,
  ⟨⟨50400, [[6384, 6384, 6384, 6860, 6792, 6741, 6860], [6384, 6384, 7336, 6860, 6792, 6741, 6860], [6384, 7336, 7336, 7336, 7200, 7098, 6860], [7812, 7336, 7336, 7336, 7200, 7098, 7336], [7812, 7336, 7336, 7336, 7200, 7455, 7336], [7812, 7336, 7336, 7336, 7608, 7455, 7336], [7812, 8288, 7336, 7336, 7608, 7812, 7812]], 24137569, 19046845440000000000000⟩, 4, 10537059379810, 10537061750290⟩,
  ⟨⟨50400, [[6384, 6384, 6384, 6384, 6860, 6792, 6741], [6384, 6384, 6384, 7336, 6860, 6792, 6741], [7098, 7336, 6384, 7336, 7336, 7200, 7098], [7098, 7336, 7812, 7336, 7336, 7200, 7098], [7812, 7336, 7812, 7336, 7336, 7200, 7455], [7812, 7336, 7812, 7336, 7336, 7608, 7455], [7812, 8288, 7812, 7336, 7336, 7608, 7812]], 24137569, 12697896960000000000000⟩, 4, 15838632504003, 15838636059722⟩,
  ⟨⟨25200, [[3192, 3192, 3192, 3192, 3192, 3430, 3396], [3192, 3192, 3192, 3192, 3668, 3430, 3396], [3668, 3668, 3549, 3192, 3668, 3668, 3600], [3668, 3668, 3549, 3906, 3668, 3668, 3600], [3668, 3668, 3906, 3906, 3668, 3668, 3600], [3906, 3668, 3906, 3906, 3668, 3668, 3804], [3906, 4144, 3906, 3906, 3668, 3668, 3804]], 24137569, 9523422720000000000000⟩, 4, 21151816656173, 21151821397130⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0002_checked :
    w150MassD7Chunk0002.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0003 : List MassRow := [
  ⟨⟨18000, [[2280, 2280, 2280, 2280, 2280, 2280, 2450], [2280, 2280, 2280, 2280, 2280, 2620, 2450], [2688, 2620, 2620, 2535, 2280, 2620, 2620], [2688, 2620, 2620, 2535, 2790, 2620, 2620], [2688, 2620, 2620, 2790, 2790, 2620, 2620], [2688, 2790, 2620, 2790, 2790, 2620, 2620], [2688, 2790, 2960, 2790, 2790, 2620, 2620]], 24137569, 6802444800000000000000⟩, 4, 29665547081476, 29665556495874⟩,
  ⟨⟨252000, [[35490, 35490, 34776, 31920, 31920, 33960, 34776], [35490, 35490, 34776, 35490, 36680, 33960, 34776], [35490, 35490, 34776, 35490, 36680, 36000, 34776], [35490, 35490, 34776, 35490, 36680, 36000, 36204], [35490, 35490, 37632, 35490, 36680, 36000, 36204], [37275, 35490, 37632, 39060, 36680, 38040, 37632], [37275, 39060, 37632, 39060, 36680, 38040, 37632]], 24137569, 70543872000000000000000⟩, 3, 2829883270907, 2829885585344⟩,
  ⟨⟨126000, [[17150, 17745, 17388, 15960, 15960, 16980, 17388], [17150, 17745, 17388, 17745, 18340, 16980, 17388], [17150, 17745, 17388, 17745, 18340, 18000, 17388], [18340, 17745, 17388, 17745, 18340, 18000, 18102], [18340, 17745, 18816, 17745, 18340, 18000, 18102], [18340, 17745, 18816, 19530, 18340, 19020, 18816], [19530, 19530, 18816, 19530, 18340, 19020, 18816]], 24137569, 52907904000000000000000⟩, 3, 3776105170480, 3776108836556⟩,
  ⟨⟨126000, [[15960, 17388, 15960, 15960, 16980, 17388, 17150], [15960, 17388, 17745, 18340, 16980, 17388, 17150], [15960, 17388, 17745, 18340, 18000, 17388, 17150], [19530, 17388, 17745, 18340, 18000, 18102, 18340], [19530, 18816, 17745, 18340, 18000, 18102, 18340], [19530, 18816, 19530, 18340, 19020, 18816, 18340], [19530, 18816, 19530, 18340, 19020, 18816, 19530]], 24137569, 26453952000000000000000⟩, 4, 7574352310161, 7574353895556⟩,
  ⟨⟨252000, [[35490, 33705, 34776, 31920, 31920, 33960, 34300], [35490, 33705, 34776, 35490, 36680, 33960, 34300], [35490, 35490, 34776, 35490, 36680, 36000, 34300], [35490, 35490, 34776, 35490, 36680, 36000, 36680], [35490, 37275, 37632, 35490, 36680, 36000, 36680], [35490, 37275, 37632, 39060, 36680, 38040, 36680], [39060, 39060, 37632, 39060, 36680, 38040, 39060]], 24137569, 42326323200000000000000⟩, 3, 4723453364051, 4723458522239⟩,
  ⟨⟨252000, [[31920, 33705, 34776, 31920, 31920, 33960, 34300], [31920, 33705, 34776, 35490, 36680, 33960, 34300], [31920, 35490, 34776, 35490, 36680, 36000, 34300], [39060, 35490, 34776, 35490, 36680, 36000, 36680], [39060, 37275, 37632, 35490, 36680, 36000, 36680], [39060, 37275, 37632, 39060, 36680, 38040, 36680], [39060, 39060, 37632, 39060, 36680, 38040, 39060]], 24137569, 21163161600000000000000⟩, 4, 9475360582976, 9475362564720⟩,
  ⟨⟨252000, [[31920, 34776, 31920, 31920, 31920, 33960, 33705], [31920, 34776, 35490, 31920, 36680, 33960, 33705], [35490, 34776, 35490, 31920, 36680, 36000, 35490], [35490, 34776, 35490, 39060, 36680, 36000, 35490], [39060, 37632, 35490, 39060, 36680, 36000, 37275], [39060, 37632, 39060, 39060, 36680, 38040, 37275], [39060, 37632, 39060, 39060, 36680, 38040, 39060]], 24137569, 14108774400000000000000⟩, 4, 14241620037114, 14241623009729⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0003_checked :
    w150MassD7Chunk0003.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0004 : List MassRow := [
  ⟨⟨50400, [[7098, 6384, 6384, 6384, 6792, 6741, 6860], [7098, 6384, 7098, 7336, 6792, 6741, 6860], [7098, 7336, 7098, 7336, 7200, 7098, 6860], [7098, 7336, 7098, 7336, 7200, 7098, 7336], [7098, 7336, 7098, 7336, 7200, 7455, 7336], [7098, 7336, 7812, 7336, 7608, 7455, 7336], [7812, 8288, 7812, 7336, 7608, 7812, 7812]], 24137569, 25395793920000000000000⟩, 4, 7889211656568, 7889212242104⟩,
  ⟨⟨50400, [[6384, 6384, 6384, 6384, 6792, 6741, 6860], [6384, 6384, 7098, 7336, 6792, 6741, 6860], [6384, 7336, 7098, 7336, 7200, 7098, 6860], [7812, 7336, 7098, 7336, 7200, 7098, 7336], [7812, 7336, 7098, 7336, 7200, 7455, 7336], [7812, 7336, 7812, 7336, 7608, 7455, 7336], [7812, 8288, 7812, 7336, 7608, 7812, 7812]], 24137569, 12697896960000000000000⟩, 4, 15829496222714, 15829500434846⟩,
  ⟨⟨50400, [[6384, 6384, 6384, 6384, 6384, 6792, 6741], [6384, 6384, 7098, 6384, 7336, 6792, 6741], [7098, 7336, 7098, 6384, 7336, 7200, 7098], [7098, 7336, 7098, 7812, 7336, 7200, 7098], [7812, 7336, 7098, 7812, 7336, 7200, 7455], [7812, 7336, 7812, 7812, 7336, 7608, 7455], [7812, 8288, 7812, 7812, 7336, 7608, 7812]], 24137569, 8465264640000000000000⟩, 4, 23795836858012, 23795842699265⟩,
  ⟨⟨25200, [[3192, 3192, 3192, 3192, 3192, 3192, 3396], [3192, 3549, 3192, 3192, 3192, 3668, 3396], [3668, 3549, 3668, 3549, 3192, 3668, 3600], [3668, 3549, 3668, 3549, 3906, 3668, 3600], [3668, 3549, 3668, 3906, 3906, 3668, 3600], [3906, 3906, 3668, 3906, 3906, 3668, 3804], [3906, 3906, 4144, 3906, 3906, 3668, 3804]], 24137569, 6348948480000000000000⟩, 4, 31780234305386, 31780242093722⟩,
  ⟨⟨36000, [[5070, 4968, 4560, 4560, 4560, 4815, 4900], [5070, 4968, 4968, 5240, 5070, 4815, 4900], [5070, 4968, 4968, 5240, 5070, 5070, 4900], [5070, 4968, 4968, 5240, 5070, 5070, 5240], [5070, 5376, 5376, 5240, 5070, 5325, 5240], [5070, 5376, 5376, 5240, 5580, 5325, 5240], [5580, 5376, 5784, 5240, 5580, 5580, 5580]], 24137569, 30233088000000000000000⟩, 3, 6621748701730, 6621760225262⟩,
  ⟨⟨36000, [[4560, 4968, 4560, 4560, 4560, 4815, 4900], [4560, 4968, 4968, 5240, 5070, 4815, 4900], [4560, 4968, 4968, 5240, 5070, 5070, 4900], [5580, 4968, 4968, 5240, 5070, 5070, 5240], [5580, 5376, 5376, 5240, 5070, 5325, 5240], [5580, 5376, 5376, 5240, 5580, 5325, 5240], [5580, 5376, 5784, 5240, 5580, 5580, 5580]], 24137569, 15116544000000000000000⟩, 4, 13285181954969, 13285185801840⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0004_checked :
    w150MassD7Chunk0004.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0005 : List MassRow := [
  ⟨⟨36000, [[4560, 4968, 4560, 4560, 4560, 4560, 4815], [4560, 4968, 4968, 4560, 5240, 5070, 4815], [5070, 4968, 4968, 4560, 5240, 5070, 5070], [5070, 4968, 4968, 5580, 5240, 5070, 5070], [5580, 5376, 5376, 5580, 5240, 5070, 5325], [5580, 5376, 5376, 5580, 5240, 5580, 5325], [5580, 5376, 5784, 5580, 5240, 5580, 5580]], 24137569, 10077696000000000000000⟩, 4, 19969571245689, 19969577015994⟩,
  ⟨⟨36000, [[5070, 4560, 4560, 4560, 4560, 4815, 4900], [5070, 4560, 4968, 5240, 5070, 4815, 4900], [5070, 5240, 4968, 5240, 5070, 5070, 4900], [5070, 5240, 4968, 5240, 5070, 5070, 5240], [5070, 5240, 5376, 5240, 5070, 5325, 5240], [5070, 5240, 5376, 5240, 5580, 5325, 5240], [5580, 5920, 5784, 5240, 5580, 5580, 5580]], 24137569, 18139852800000000000000⟩, 4, 11060752909899, 11060753962809⟩,
  ⟨⟨36000, [[4560, 4560, 4560, 4560, 4560, 4815, 4900], [4560, 4560, 4968, 5240, 5070, 4815, 4900], [4560, 5240, 4968, 5240, 5070, 5070, 4900], [5580, 5240, 4968, 5240, 5070, 5070, 5240], [5580, 5240, 5376, 5240, 5070, 5325, 5240], [5580, 5240, 5376, 5240, 5580, 5325, 5240], [5580, 5920, 5784, 5240, 5580, 5580, 5580]], 24137569, 9069926400000000000000⟩, 4, 22196136934902, 22196144447232⟩,
  ⟨⟨36000, [[4560, 4560, 4560, 4560, 4560, 4560, 4815], [4560, 4560, 4968, 4560, 5240, 5070, 4815], [5070, 5240, 4968, 4560, 5240, 5070, 5070], [5070, 5240, 4968, 5580, 5240, 5070, 5070], [5580, 5240, 5376, 5580, 5240, 5070, 5325], [5580, 5240, 5376, 5580, 5240, 5580, 5325], [5580, 5920, 5784, 5580, 5240, 5580, 5580]], 24137569, 6046617600000000000000⟩, 4, 33369472551008, 33369482413460⟩,
  ⟨⟨18000, [[2280, 2280, 2484, 2280, 2280, 2280, 2280], [2450, 2280, 2484, 2280, 2620, 2535, 2484], [2450, 2535, 2484, 2280, 2620, 2535, 2484], [2450, 2535, 2484, 2790, 2620, 2535, 2484], [2790, 2790, 2688, 2790, 2620, 2535, 2688], [2790, 2790, 2688, 2790, 2620, 2790, 2688], [2790, 2790, 2688, 2790, 2620, 2790, 2892]], 24137569, 7558272000000000000000⟩, 4, 26667546764847, 26667556144167⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0005_checked :
    w150MassD7Chunk0005.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0006 : List MassRow := [
  ⟨⟨18000, [[2535, 2280, 2280, 2280, 2280, 2280, 2450], [2535, 2450, 2620, 2535, 2280, 2484, 2450], [2535, 2450, 2620, 2535, 2620, 2484, 2450], [2535, 2620, 2620, 2535, 2620, 2484, 2620], [2535, 2620, 2620, 2535, 2620, 2688, 2620], [2535, 2620, 2620, 2790, 2620, 2688, 2620], [2790, 2960, 2620, 2790, 2960, 2892, 2790]], 24137569, 13604889600000000000000⟩, 4, 14768276724856, 14768278128735⟩,
  ⟨⟨18000, [[2280, 2280, 2280, 2280, 2280, 2280, 2450], [2280, 2450, 2620, 2535, 2280, 2484, 2450], [2280, 2450, 2620, 2535, 2620, 2484, 2450], [2790, 2620, 2620, 2535, 2620, 2484, 2620], [2790, 2620, 2620, 2535, 2620, 2688, 2620], [2790, 2620, 2620, 2790, 2620, 2688, 2620], [2790, 2960, 2620, 2790, 2960, 2892, 2790]], 24137569, 6802444800000000000000⟩, 4, 29640265690145, 29640275706584⟩,
  ⟨⟨18000, [[2280, 2280, 2280, 2280, 2535, 2280, 2280], [2535, 2620, 2535, 2280, 2535, 2484, 2450], [2535, 2620, 2535, 2620, 2535, 2484, 2450], [2535, 2620, 2535, 2620, 2535, 2484, 2620], [2535, 2620, 2535, 2620, 2535, 2688, 2620], [2535, 2620, 2790, 2620, 2535, 2688, 2620], [3045, 2620, 2790, 2960, 2790, 2892, 2960]], 24137569, 9069926400000000000000⟩, 4, 22196436694288, 22196440296154⟩,
  ⟨⟨252000, [[34776, 35490, 35490, 34776, 31920, 33960, 34776], [34776, 35490, 35490, 34776, 35490, 33960, 34776], [34776, 35490, 35490, 34776, 35490, 36000, 34776], [34776, 35490, 35490, 34776, 35490, 36000, 36204], [34776, 35490, 35490, 37632, 35490, 36000, 36204], [39060, 37275, 35490, 37632, 39060, 38040, 37632], [39060, 37275, 39060, 37632, 39060, 38040, 37632]], 24137569, 117573120000000000000000⟩, 3, 1699083394478, 1699084103736⟩,
  ⟨⟨126000, [[17388, 17388, 17745, 17388, 15960, 16980, 17388], [17388, 17388, 17745, 17388, 17745, 16980, 17388], [17388, 17388, 17745, 17388, 17745, 18000, 17388], [17388, 17388, 17745, 17388, 17745, 18000, 18102], [17388, 17388, 17745, 18816, 17745, 18000, 18102], [19530, 18816, 17745, 18816, 19530, 19020, 18816], [19530, 20244, 19530, 18816, 19530, 19020, 18816]], 24137569, 146966400000000000000000⟩, 3, 1360963140081, 1360963933068⟩,
  ⟨⟨252000, [[34776, 34776, 34300, 31920, 33705, 33960, 34776], [34776, 34776, 34300, 35490, 33705, 33960, 34776], [34776, 34776, 34300, 35490, 35490, 36000, 34776], [34776, 34776, 34300, 35490, 35490, 36000, 36204], [34776, 34776, 36680, 35490, 35490, 36000, 36204], [39060, 37632, 39060, 39060, 39060, 38040, 37632], [39060, 40488, 39060, 39060, 39060, 38040, 37632]], 24137569, 352719360000000000000000⟩, 3, 568425080339, 568425152828⟩,
  ⟨⟨36000, [[4968, 4968, 4900, 4560, 4815, 4900, 4968], [4968, 4968, 4900, 5070, 4815, 4900, 4968], [4968, 4968, 4900, 5070, 5070, 4900, 4968], [4968, 4968, 4900, 5070, 5070, 5070, 5172], [4968, 4968, 5240, 5070, 5070, 5070, 5172], [5580, 5376, 5580, 5580, 5580, 5580, 5376], [5580, 5784, 5580, 5580, 5580, 5580, 5376]], 24137569, 302330880000000000000000⟩, 3, 663624493660, 663624563552⟩,
  ⟨⟨126000, [[17388, 17388, 17150, 17388, 15960, 16980, 17388], [17388, 17388, 17150, 17388, 17745, 16980, 17388], [17388, 17388, 17150, 17388, 17745, 18000, 17388], [17388, 17388, 17150, 17388, 17745, 18000, 18102], [17388, 17388, 18340, 18816, 17745, 18000, 18102], [19530, 18816, 19530, 18816, 19530, 19020, 18816], [19530, 20244, 19530, 18816, 19530, 19020, 18816]], 24137569, 220449600000000000000000⟩, 3, 908520792255, 908520958150⟩,
  ⟨⟨126000, [[16980, 17150, 17745, 17388, 15960, 16980, 17388], [16980, 17150, 17745, 17388, 17745, 16980, 17388], [16980, 17150, 17745, 17388, 17745, 18000, 17388], [18000, 18340, 17745, 17388, 17745, 18000, 18102], [18000, 18340, 17745, 18816, 17745, 18000, 18102], [19020, 18340, 17745, 18816, 19530, 19020, 18816], [20040, 19530, 19530, 18816, 19530, 19020, 18816]], 24137569, 123451776000000000000000⟩, 3, 1620128554620, 1620129473790⟩,
  ⟨⟨126000, [[16980, 17388, 17745, 17388, 15960, 16980, 17388], [16980, 17388, 17745, 17388, 17745, 16980, 17388], [16980, 17388, 17745, 17388, 17745, 18000, 17388], [18000, 17388, 17745, 17388, 17745, 18000, 18102], [18000, 17388, 17745, 18816, 17745, 18000, 18102], [19020, 18816, 17745, 18816, 19530, 19020, 18816], [20040, 20244, 19530, 18816, 19530, 19020, 18816]], 24137569, 102876480000000000000000⟩, 3, 1944950572722, 1944952051621⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0006_checked :
    w150MassD7Chunk0006.all (MassRow.check 7) = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0007 : List MassRow := [
  ⟨⟨252000, [[33960, 34776, 34300, 31920, 33705, 34300, 34776], [33960, 34776, 34300, 35490, 33705, 34300, 34776], [33960, 34776, 34300, 35490, 35490, 34300, 34776], [36000, 34776, 34300, 35490, 35490, 35490, 36204], [36000, 34776, 36680, 35490, 35490, 35490, 36204], [38040, 37632, 39060, 39060, 39060, 39060, 37632], [40080, 40488, 39060, 39060, 39060, 39060, 37632]], 24137569, 211631616000000000000000⟩, 3, 948370734269, 948370849499⟩,
  ⟨⟨252000, [[33960, 34776, 34300, 31920, 33705, 33960, 34776], [33960, 34776, 34300, 35490, 33705, 33960, 34776], [33960, 34776, 34300, 35490, 35490, 36000, 34776], [36000, 34776, 34300, 35490, 35490, 36000, 36204], [36000, 34776, 36680, 35490, 35490, 36000, 36204], [38040, 37632, 39060, 39060, 39060, 38040, 37632], [40080, 40488, 39060, 39060, 39060, 38040, 37632]], 24137569, 246903552000000000000000⟩, 3, 812328374879, 812328496970⟩,
  ⟨⟨126000, [[16980, 17388, 17150, 17388, 15960, 16980, 17388], [16980, 17388, 17150, 17388, 17745, 16980, 17388], [16980, 17388, 17150, 17388, 17745, 18000, 17388], [18000, 17388, 17150, 17388, 17745, 18000, 18102], [18000, 17388, 18340, 18816, 17745, 18000, 18102], [19020, 18816, 19530, 18816, 19530, 19020, 18816], [20040, 20244, 19530, 18816, 19530, 19020, 18816]], 24137569, 154314720000000000000000⟩, 3, 1298362675675, 1298362951585⟩,
  ⟨⟨252000, [[31920, 34300, 31920, 33705, 33960, 34776, 34300], [31920, 34300, 35490, 33705, 33960, 34776, 34300], [31920, 34300, 35490, 35490, 36000, 34776, 34300], [39060, 34300, 35490, 35490, 36000, 36204, 36680], [39060, 36680, 35490, 35490, 36000, 36204, 36680], [39060, 39060, 39060, 39060, 38040, 37632, 36680], [39060, 39060, 39060, 39060, 38040, 37632, 39060]], 24137569, 84652646400000000000000⟩, 4, 2371755927404, 2371756129092⟩,
  ⟨⟨50400, [[6384, 6860, 6384, 6741, 6860, 6792, 6860], [6384, 6860, 7098, 6741, 6860, 6792, 6860], [6384, 6860, 7098, 7098, 6860, 6792, 6860], [7812, 6860, 7098, 7098, 7098, 7200, 7336], [7812, 7336, 7098, 7098, 7098, 7200, 7336], [7812, 7812, 7812, 7812, 7812, 7608, 7336], [7812, 7812, 7812, 7812, 7812, 8016, 7812]], 24137569, 101583175680000000000000⟩, 4, 1980495153803, 1980495254296⟩,
  ⟨⟨36000, [[4560, 4900, 4560, 4815, 4900, 4968, 4900], [4560, 4900, 5070, 4815, 4900, 4968, 4900], [4560, 4900, 5070, 5070, 4900, 4968, 4900], [5580, 4900, 5070, 5070, 5070, 5172, 5240], [5580, 5240, 5070, 5070, 5070, 5172, 5240], [5580, 5580, 5580, 5580, 5580, 5376, 5240], [5580, 5580, 5580, 5580, 5580, 5376, 5580]], 24137569, 72559411200000000000000⟩, 4, 2768790238129, 2768790424959⟩,
  ⟨⟨126000, [[15960, 17150, 17388, 15960, 16980, 17388, 17150], [15960, 17150, 17388, 17745, 16980, 17388, 17150], [15960, 17150, 17388, 17745, 18000, 17388, 17150], [19530, 17150, 17388, 17745, 18000, 18102, 18340], [19530, 18340, 18816, 17745, 18000, 18102, 18340], [19530, 19530, 18816, 19530, 19020, 18816, 18340], [19530, 19530, 18816, 19530, 19020, 18816, 19530]], 24137569, 52907904000000000000000⟩, 4, 3791126419059, 3791126741761⟩,
  ⟨⟨252000, [[34776, 35490, 33705, 34776, 31920, 33960, 34300], [34776, 35490, 33705, 34776, 35490, 33960, 34300], [34776, 35490, 35490, 34776, 35490, 36000, 34300], [34776, 35490, 35490, 34776, 35490, 36000, 36680], [34776, 35490, 37275, 37632, 35490, 36000, 36680], [37632, 35490, 37275, 37632, 39060, 38040, 36680], [40488, 39060, 39060, 37632, 39060, 38040, 39060]], 24137569, 70543872000000000000000⟩, 3, 2836433897384, 2836436310820⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0007_checked :
    w150MassD7Chunk0007.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0008 : List MassRow := [
  ⟨⟨756000, [[104328, 100520, 101115, 104328, 95760, 101880, 102900], [104328, 100520, 101115, 104328, 106470, 101880, 102900], [104328, 105280, 106470, 104328, 106470, 108000, 102900], [104328, 105280, 106470, 104328, 106470, 108000, 110040], [104328, 110040, 111825, 112896, 106470, 108000, 110040], [112896, 114800, 111825, 112896, 117180, 114120, 110040], [121464, 119560, 117180, 112896, 117180, 114120, 117180]], 24137569, 158723712000000000000000⟩, 3, 1262621832833, 1262622237606⟩,
  ⟨⟨756000, [[104328, 100520, 102900, 95760, 101115, 101880, 102900], [104328, 100520, 102900, 106470, 101115, 101880, 102900], [104328, 105280, 102900, 106470, 106470, 101880, 102900], [104328, 105280, 102900, 106470, 106470, 108000, 110040], [104328, 110040, 110040, 106470, 106470, 108000, 110040], [112896, 114800, 117180, 117180, 117180, 114120, 110040], [121464, 119560, 117180, 117180, 117180, 120240, 117180]], 24137569, 190468454400000000000000⟩, 3, 1054599357639, 1054599501155⟩,
  ⟨⟨756000, [[104328, 100520, 102900, 95760, 101115, 101880, 102900], [104328, 100520, 102900, 106470, 101115, 101880, 102900], [104328, 105280, 102900, 106470, 106470, 108000, 102900], [104328, 105280, 102900, 106470, 106470, 108000, 110040], [104328, 110040, 110040, 106470, 106470, 108000, 110040], [112896, 114800, 117180, 117180, 117180, 114120, 110040], [121464, 119560, 117180, 117180, 117180, 114120, 117180]], 24137569, 190468454400000000000000⟩, 3, 1053613038551, 1053613261704⟩,
  ⟨⟨378000, [[52164, 50260, 51450, 52164, 47880, 50940, 51450], [52164, 50260, 51450, 52164, 53235, 50940, 51450], [52164, 52640, 51450, 52164, 53235, 54000, 51450], [52164, 52640, 51450, 52164, 53235, 54000, 55020], [52164, 55020, 55020, 56448, 53235, 54000, 55020], [56448, 57400, 58590, 56448, 58590, 57060, 55020], [60732, 59780, 58590, 56448, 58590, 57060, 58590]], 24137569, 119042784000000000000000⟩, 3, 1684002397369, 1684003064199⟩,
  ⟨⟨756000, [[95760, 100520, 101115, 104328, 95760, 101880, 102900], [95760, 100520, 101115, 104328, 106470, 101880, 102900], [95760, 105280, 106470, 104328, 106470, 108000, 102900], [117180, 105280, 106470, 104328, 106470, 108000, 110040], [117180, 110040, 111825, 112896, 106470, 108000, 110040], [117180, 114800, 111825, 112896, 117180, 114120, 110040], [117180, 119560, 117180, 112896, 117180, 114120, 117180]], 24137569, 63489484800000000000000⟩, 4, 3162900850502, 3162901088477⟩,
  ⟨⟨378000, [[47880, 50260, 51450, 52164, 47880, 50940, 51450], [47880, 50260, 51450, 52164, 53235, 50940, 51450], [47880, 52640, 51450, 52164, 53235, 54000, 51450], [58590, 52640, 51450, 52164, 53235, 54000, 55020], [58590, 55020, 55020, 56448, 53235, 54000, 55020], [58590, 57400, 58590, 56448, 58590, 57060, 55020], [58590, 59780, 58590, 56448, 58590, 57060, 58590]], 24137569, 47617113600000000000000⟩, 4, 4218148618804, 4218149038900⟩,
  ⟨⟨151200, [[19152, 20104, 20580, 19152, 20223, 20376, 20580], [19152, 20104, 20580, 21294, 20223, 20376, 20580], [19152, 21056, 20580, 21294, 21294, 20376, 20580], [23436, 21056, 20580, 21294, 21294, 21600, 22008], [23436, 22008, 22008, 21294, 21294, 21600, 22008], [23436, 22960, 23436, 23436, 23436, 22824, 22008], [23436, 23912, 23436, 23436, 23436, 24048, 23436]], 24137569, 76187381760000000000000⟩, 4, 2641698986384, 2641699120374⟩,
  ⟨⟨151200, [[19152, 20104, 20580, 19152, 20223, 20376, 20580], [19152, 20104, 20580, 21294, 20223, 20376, 20580], [19152, 21056, 20580, 21294, 21294, 21600, 20580], [23436, 21056, 20580, 21294, 21294, 21600, 22008], [23436, 22008, 22008, 21294, 21294, 21600, 22008], [23436, 22960, 23436, 23436, 23436, 22824, 22008], [23436, 23912, 23436, 23436, 23436, 22824, 23436]], 24137569, 76187381760000000000000⟩, 4, 2639088112083, 2639088314840⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0008_checked :
    w150MassD7Chunk0008.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0009 : List MassRow := [
  ⟨⟨21600, [[2736, 2940, 2736, 2736, 2889, 2872, 2889], [2736, 2940, 2736, 3042, 2889, 2872, 2889], [3042, 2940, 2736, 3042, 3042, 3008, 3042], [3042, 2940, 3348, 3042, 3042, 3008, 3042], [3348, 3144, 3348, 3042, 3042, 3144, 3195], [3348, 3348, 3348, 3348, 3348, 3280, 3195], [3348, 3348, 3348, 3348, 3348, 3416, 3348]], 24137569, 58047528960000000000000⟩, 4, 3472921314321, 3472921455038⟩,
  ⟨⟨50400, [[6384, 6860, 6384, 6384, 6741, 6792, 6741], [6384, 6860, 6384, 7098, 6741, 6792, 6741], [7098, 6860, 6384, 7098, 7098, 7200, 7098], [7098, 6860, 7812, 7098, 7098, 7200, 7098], [7812, 7336, 7812, 7098, 7098, 7200, 7455], [7812, 7812, 7812, 7812, 7812, 7608, 7455], [7812, 7812, 7812, 7812, 7812, 7608, 7812]], 24137569, 45148078080000000000000⟩, 4, 4460229845985, 4460230094160⟩,
  ⟨⟨252000, [[31920, 34300, 34776, 31920, 31920, 33960, 33705], [31920, 34300, 34776, 31920, 35490, 33960, 33705], [35490, 34300, 34776, 31920, 35490, 36000, 35490], [35490, 34300, 34776, 39060, 35490, 36000, 35490], [39060, 36680, 37632, 39060, 35490, 36000, 37275], [39060, 39060, 37632, 39060, 39060, 38040, 37275], [39060, 39060, 37632, 39060, 39060, 38040, 39060]], 24137569, 28217548800000000000000⟩, 4, 7128872194253, 7128872704485⟩,
  ⟨⟨252000, [[34776, 31920, 31920, 33705, 33960, 33705, 34300], [34776, 31920, 35490, 33705, 33960, 33705, 34300], [34776, 36680, 35490, 35490, 36000, 35490, 34300], [34776, 36680, 35490, 35490, 36000, 35490, 36680], [34776, 36680, 35490, 35490, 36000, 37275, 36680], [37632, 36680, 39060, 39060, 38040, 37275, 36680], [40488, 41440, 39060, 39060, 38040, 39060, 39060]], 24137569, 84652646400000000000000⟩, 3, 2372184007080, 2372186471918⟩,
  ⟨⟨108000, [[14904, 13680, 13680, 14445, 14360, 14445, 14700], [14904, 13680, 15210, 14445, 14360, 14445, 14700], [14904, 15720, 15210, 15210, 15040, 15210, 14700], [14904, 15720, 15210, 15210, 15040, 15210, 15720], [14904, 15720, 15210, 15210, 15720, 15975, 15720], [16128, 15720, 16740, 16740, 16400, 15975, 15720], [17352, 17760, 16740, 16740, 17080, 16740, 16740]], 24137569, 108839116800000000000000⟩, 3, 1846927792031, 1846929119161⟩,
  ⟨⟨756000, [[104328, 95760, 95760, 101115, 100520, 101880, 102900], [104328, 95760, 106470, 101115, 100520, 101880, 102900], [104328, 110040, 106470, 106470, 105280, 101880, 102900], [104328, 110040, 106470, 106470, 105280, 108000, 110040], [104328, 110040, 106470, 106470, 110040, 108000, 110040], [112896, 110040, 117180, 117180, 114800, 114120, 110040], [121464, 124320, 117180, 117180, 119560, 120240, 117180]], 24137569, 95234227200000000000000⟩, 3, 2111834207674, 2111835655171⟩,
  ⟨⟨252000, [[34776, 35490, 31920, 31920, 33960, 33705, 34300], [34776, 35490, 31920, 35490, 33960, 33705, 34300], [34776, 35490, 36680, 35490, 36000, 35490, 34300], [34776, 35490, 36680, 35490, 36000, 35490, 36680], [34776, 35490, 36680, 35490, 36000, 37275, 36680], [37632, 35490, 36680, 39060, 38040, 37275, 36680], [40488, 39060, 41440, 39060, 38040, 39060, 39060]], 24137569, 42326323200000000000000⟩, 4, 4737633045803, 4737633174792⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0009_checked :
    w150MassD7Chunk0009.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0010 : List MassRow := [
  ⟨⟨50400, [[6384, 6384, 6384, 6741, 6792, 6741, 6860], [6384, 6384, 7098, 6741, 6792, 6741, 6860], [6384, 7336, 7098, 7098, 7200, 7098, 6860], [7812, 7336, 7098, 7098, 7200, 7098, 7336], [7812, 7336, 7098, 7098, 7200, 7455, 7336], [7812, 7336, 7812, 7812, 7608, 7455, 7336], [7812, 8288, 7812, 7812, 7608, 7812, 7812]], 24137569, 33861058560000000000000⟩, 4, 5943001211128, 5943001771515⟩,
  ⟨⟨151200, [[19152, 19152, 19152, 20223, 20104, 20376, 20580], [19152, 19152, 21294, 20223, 20104, 20376, 20580], [19152, 22008, 21294, 21294, 21056, 20376, 20580], [23436, 22008, 21294, 21294, 21056, 21600, 22008], [23436, 22008, 21294, 21294, 22008, 21600, 22008], [23436, 22008, 23436, 23436, 22960, 22824, 22008], [23436, 24864, 23436, 23436, 23912, 24048, 23436]], 24137569, 38093690880000000000000⟩, 4, 5290927125437, 5290927559681⟩,
  ⟨⟨21600, [[2736, 2736, 2736, 2889, 2872, 2889, 2940], [2736, 2736, 3042, 2889, 2872, 2889, 2940], [2736, 3144, 3042, 3042, 3008, 3042, 2940], [3348, 3144, 3042, 3042, 3008, 3042, 3144], [3348, 3144, 3042, 3042, 3144, 3195, 3144], [3348, 3144, 3348, 3348, 3280, 3195, 3144], [3348, 3552, 3348, 3348, 3416, 3348, 3348]], 24137569, 43535646720000000000000⟩, 4, 4627262662299, 4627263042264⟩,
  ⟨⟨50400, [[6384, 6384, 6384, 6384, 6741, 6792, 6741], [6384, 6384, 6384, 7098, 6741, 6792, 6741], [7098, 7336, 6384, 7098, 7098, 7200, 7098], [7098, 7336, 7812, 7098, 7098, 7200, 7098], [7812, 7336, 7812, 7098, 7098, 7200, 7455], [7812, 7336, 7812, 7812, 7812, 7608, 7455], [7812, 8288, 7812, 7812, 7812, 7608, 7812]], 24137569, 22574039040000000000000⟩, 4, 8934517426133, 8934518191869⟩,
  ⟨⟨21600, [[2736, 2736, 2736, 2736, 2889, 2872, 2889], [2736, 2736, 2736, 3042, 2889, 2872, 2889], [3042, 3144, 2736, 3042, 3042, 3008, 3042], [3042, 3144, 3348, 3042, 3042, 3008, 3042], [3348, 3144, 3348, 3042, 3042, 3144, 3195], [3348, 3144, 3348, 3348, 3348, 3280, 3195], [3348, 3552, 3348, 3348, 3348, 3416, 3348]], 24137569, 29023764480000000000000⟩, 4, 6956906508166, 6956906991809⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0010_checked :
    w150MassD7Chunk0010.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0011 : List MassRow := [
  ⟨⟨50400, [[6384, 6384, 6384, 6384, 6384, 6741, 6792], [6384, 6384, 6384, 6384, 7098, 6741, 6792], [7336, 7336, 7098, 6384, 7098, 7098, 7200], [7336, 7336, 7098, 7812, 7098, 7098, 7200], [7336, 7336, 7812, 7812, 7098, 7098, 7200], [7812, 7336, 7812, 7812, 7812, 7812, 7608], [7812, 8288, 7812, 7812, 7812, 7812, 7608]], 24137569, 16930529280000000000000⟩, 4, 11933012644213, 11933013665195⟩,
  ⟨⟨36000, [[4968, 5070, 4968, 4560, 4560, 4815, 4900], [4968, 5070, 4968, 4968, 5070, 4815, 4900], [4968, 5070, 4968, 4968, 5070, 5070, 4900], [4968, 5070, 4968, 4968, 5070, 5070, 5240], [4968, 5070, 5376, 5376, 5070, 5325, 5240], [5376, 5070, 5376, 5376, 5580, 5325, 5240], [5784, 5580, 5376, 5784, 5580, 5580, 5580]], 24137569, 50388480000000000000000⟩, 3, 3976420939776, 3976423901788⟩,
  ⟨⟨36000, [[4968, 4900, 4968, 4560, 4560, 4815, 4900], [4968, 4900, 4968, 4968, 5070, 4815, 4900], [4968, 4900, 4968, 4968, 5070, 5070, 4900], [4968, 4900, 4968, 4968, 5070, 5070, 5240], [4968, 5240, 5376, 5376, 5070, 5325, 5240], [5376, 5580, 5376, 5376, 5580, 5325, 5240], [5784, 5580, 5376, 5784, 5580, 5580, 5580]], 24137569, 75582720000000000000000⟩, 3, 2654568783276, 2654569607915⟩,
  ⟨⟨378000, [[52164, 51450, 47880, 47880, 50260, 50940, 51450], [52164, 51450, 52164, 53235, 50260, 50940, 51450], [52164, 51450, 52164, 53235, 52640, 50940, 51450], [52164, 51450, 52164, 53235, 52640, 54000, 55020], [52164, 55020, 56448, 53235, 55020, 54000, 55020], [56448, 58590, 56448, 58590, 57400, 57060, 55020], [60732, 58590, 60732, 58590, 59780, 60120, 58590]], 24137569, 119042784000000000000000⟩, 3, 1688553603641, 1688553969951⟩,
  ⟨⟨108000, [[14904, 14700, 13680, 13680, 14360, 14445, 14700], [14904, 14700, 14904, 15210, 14360, 14445, 14700], [14904, 14700, 14904, 15210, 15040, 15210, 14700], [14904, 14700, 14904, 15210, 15040, 15210, 15720], [14904, 15720, 16128, 15210, 15720, 15975, 15720], [16128, 16740, 16128, 16740, 16400, 15975, 15720], [17352, 16740, 17352, 16740, 17080, 16740, 16740]], 24137569, 136048896000000000000000⟩, 3, 1476708021691, 1476708303295⟩,
  ⟨⟨378000, [[47880, 51450, 47880, 47880, 50260, 50940, 51450], [47880, 51450, 52164, 53235, 50260, 50940, 51450], [47880, 51450, 52164, 53235, 52640, 50940, 51450], [58590, 51450, 52164, 53235, 52640, 54000, 55020], [58590, 55020, 56448, 53235, 55020, 54000, 55020], [58590, 58590, 56448, 58590, 57400, 57060, 55020], [58590, 58590, 60732, 58590, 59780, 60120, 58590]], 24137569, 47617113600000000000000⟩, 4, 4230123240655, 4230123471327⟩,
  ⟨⟨108000, [[13680, 14700, 13680, 13680, 14360, 14445, 14700], [13680, 14700, 14904, 15210, 14360, 14445, 14700], [13680, 14700, 14904, 15210, 15040, 15210, 14700], [16740, 14700, 14904, 15210, 15040, 15210, 15720], [16740, 15720, 16128, 15210, 15720, 15975, 15720], [16740, 16740, 16128, 16740, 16400, 15975, 15720], [16740, 16740, 17352, 16740, 17080, 16740, 16740]], 24137569, 54419558400000000000000⟩, 4, 3699421214801, 3699421416640⟩,
  ⟨⟨36000, [[4560, 4900, 4968, 4560, 4560, 4815, 4900], [4560, 4900, 4968, 4968, 5070, 4815, 4900], [4560, 4900, 4968, 4968, 5070, 5070, 4900], [5580, 4900, 4968, 4968, 5070, 5070, 5240], [5580, 5240, 5376, 5376, 5070, 5325, 5240], [5580, 5580, 5376, 5376, 5580, 5325, 5240], [5580, 5580, 5376, 5784, 5580, 5580, 5580]], 24137569, 30233088000000000000000⟩, 4, 6649913378098, 6649913993485⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0011_checked :
    w150MassD7Chunk0011.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0012 : List MassRow := [
  ⟨⟨108000, [[13680, 14700, 13680, 13680, 13680, 14360, 14445], [13680, 14700, 14904, 13680, 15210, 14360, 14445], [15210, 14700, 14904, 13680, 15210, 15040, 15210], [15210, 14700, 14904, 16740, 15210, 15040, 15210], [16740, 15720, 16128, 16740, 15210, 15720, 15975], [16740, 16740, 16128, 16740, 16740, 16400, 15975], [16740, 16740, 17352, 16740, 16740, 17080, 16740]], 24137569, 36279705600000000000000⟩, 4, 5561584203458, 5561584456355⟩,
  ⟨⟨36000, [[4560, 4900, 4968, 4560, 4560, 4560, 4815], [4560, 4900, 4968, 4968, 4560, 5070, 4815], [5070, 4900, 4968, 4968, 4560, 5070, 5070], [5070, 4900, 4968, 4968, 5580, 5070, 5070], [5580, 5240, 5376, 5376, 5580, 5070, 5325], [5580, 5580, 5376, 5376, 5580, 5580, 5325], [5580, 5580, 5376, 5784, 5580, 5580, 5580]], 24137569, 20155392000000000000000⟩, 4, 9996398471763, 9996399249118⟩,
  ⟨⟨378000, [[52164, 47880, 47880, 47880, 50260, 50940, 51450], [52164, 47880, 52164, 53235, 50260, 50940, 51450], [52164, 55020, 52164, 53235, 52640, 50940, 51450], [52164, 55020, 52164, 53235, 52640, 54000, 55020], [52164, 55020, 56448, 53235, 55020, 54000, 55020], [56448, 55020, 56448, 58590, 57400, 57060, 55020], [60732, 62160, 60732, 58590, 59780, 60120, 58590]], 24137569, 59521392000000000000000⟩, 3, 3381530327449, 3381533528752⟩,
  ⟨⟨108000, [[14904, 13680, 13680, 13680, 14360, 14445, 14700], [14904, 13680, 14904, 15210, 14360, 14445, 14700], [14904, 15720, 14904, 15210, 15040, 15210, 14700], [14904, 15720, 14904, 15210, 15040, 15210, 15720], [14904, 15720, 16128, 15210, 15720, 15975, 15720], [16128, 15720, 16128, 16740, 16400, 15975, 15720], [17352, 17760, 17352, 16740, 17080, 16740, 16740]], 24137569, 68024448000000000000000⟩, 3, 2957433827956, 2957436263539⟩,
  ⟨⟨36000, [[4968, 5070, 4560, 4560, 4560, 4815, 4900], [4968, 5070, 4560, 4968, 5070, 4815, 4900], [4968, 5070, 5240, 4968, 5070, 5070, 4900], [4968, 5070, 5240, 4968, 5070, 5070, 5240], [4968, 5070, 5240, 5376, 5070, 5325, 5240], [5376, 5070, 5240, 5376, 5580, 5325, 5240], [5784, 5580, 5920, 5784, 5580, 5580, 5580]], 24137569, 30233088000000000000000⟩, 3, 6642263720394, 6642276223519⟩,
  ⟨⟨108000, [[13680, 13680, 13680, 13680, 14360, 14445, 14700], [13680, 13680, 14904, 15210, 14360, 14445, 14700], [13680, 15720, 14904, 15210, 15040, 15210, 14700], [16740, 15720, 14904, 15210, 15040, 15210, 15720], [16740, 15720, 16128, 15210, 15720, 15975, 15720], [16740, 15720, 16128, 16740, 16400, 15975, 15720], [16740, 17760, 17352, 16740, 17080, 16740, 16740]], 24137569, 27209779200000000000000⟩, 4, 7410221617594, 7410222331757⟩,
  ⟨⟨378000, [[47880, 47880, 47880, 47880, 50260, 50940, 51450], [47880, 47880, 52164, 53235, 50260, 50940, 51450], [47880, 55020, 52164, 53235, 52640, 50940, 51450], [58590, 55020, 52164, 53235, 52640, 54000, 55020], [58590, 55020, 56448, 53235, 55020, 54000, 55020], [58590, 55020, 56448, 58590, 57400, 57060, 55020], [58590, 62160, 60732, 58590, 59780, 60120, 58590]], 24137569, 23808556800000000000000⟩, 4, 8472818151601, 8472818967786⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0012_checked :
    w150MassD7Chunk0012.all (MassRow.check 7) = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0013 : List MassRow := [
  ⟨⟨108000, [[13680, 13680, 13680, 13680, 13680, 14360, 14445], [13680, 13680, 14904, 13680, 15210, 14360, 14445], [15210, 15720, 14904, 13680, 15210, 15040, 15210], [15210, 15720, 14904, 16740, 15210, 15040, 15210], [16740, 15720, 16128, 16740, 15210, 15720, 15975], [16740, 15720, 16128, 16740, 16740, 16400, 15975], [16740, 17760, 17352, 16740, 16740, 17080, 16740]], 24137569, 18139852800000000000000⟩, 4, 11141569155551, 11141570068385⟩,
  ⟨⟨18000, [[2280, 2450, 2280, 2484, 2280, 2280, 2280], [2450, 2450, 2280, 2484, 2280, 2535, 2484], [2450, 2450, 2535, 2484, 2280, 2535, 2484], [2450, 2450, 2535, 2484, 2790, 2535, 2484], [2790, 2620, 2790, 2688, 2790, 2535, 2688], [2790, 2790, 2790, 2688, 2790, 2790, 2688], [2790, 2790, 2790, 2688, 2790, 2790, 2892]], 24137569, 15116544000000000000000⟩, 4, 13349824145927, 13349825111507⟩,
  ⟨⟨126000, [[17388, 15960, 15960, 15960, 15960, 16980, 17150], [17388, 17150, 17745, 15960, 17388, 16980, 17150], [17388, 17150, 17745, 18340, 17388, 16980, 17150], [17388, 18340, 17745, 18340, 17388, 18000, 18340], [17388, 18340, 17745, 18340, 18816, 18000, 18340], [18816, 18340, 19530, 18340, 18816, 19020, 18340], [20244, 20720, 19530, 20720, 20244, 20040, 19530]], 24137569, 39680928000000000000000⟩, 3, 5076607683482, 5076612485436⟩,
  ⟨⟨18000, [[2484, 2535, 2280, 2280, 2280, 2280, 2450], [2484, 2535, 2450, 2535, 2280, 2484, 2450], [2484, 2535, 2450, 2535, 2620, 2484, 2450], [2484, 2535, 2620, 2535, 2620, 2484, 2620], [2484, 2535, 2620, 2535, 2620, 2688, 2620], [2688, 2535, 2620, 2790, 2620, 2688, 2620], [2892, 2790, 2960, 2790, 2960, 2892, 2790]], 24137569, 22674816000000000000000⟩, 3, 8868829919955, 8868846590787⟩,
  ⟨⟨126000, [[15960, 15960, 15960, 15960, 15960, 16980, 17150], [15960, 17150, 17745, 15960, 17388, 16980, 17150], [15960, 17150, 17745, 18340, 17388, 16980, 17150], [19530, 18340, 17745, 18340, 17388, 18000, 18340], [19530, 18340, 17745, 18340, 18816, 18000, 18340], [19530, 18340, 19530, 18340, 18816, 19020, 18340], [19530, 20720, 19530, 20720, 20244, 20040, 19530]], 24137569, 15872371200000000000000⟩, 4, 12721463555527, 12721464779805⟩,
  ⟨⟨18000, [[2280, 2484, 2280, 2280, 2535, 2280, 2280], [2535, 2484, 2535, 2280, 2535, 2484, 2450], [2535, 2484, 2535, 2620, 2535, 2484, 2450], [2535, 2484, 2535, 2620, 2535, 2484, 2620], [2535, 2484, 2535, 2620, 2535, 2688, 2620], [2535, 2688, 2790, 2620, 2535, 2688, 2620], [3045, 2892, 2790, 2960, 2790, 2892, 2960]], 24137569, 15116544000000000000000⟩, 4, 13329970914023, 13329971325445⟩,
  ⟨⟨252000, [[34300, 33960, 31920, 33348, 33705, 34300, 33960], [34300, 33960, 34776, 33348, 33705, 34300, 33960], [34300, 33960, 34776, 34776, 33705, 34300, 33960], [34300, 33960, 34776, 34776, 35490, 36680, 36000], [36680, 38040, 37632, 37632, 37275, 36680, 36000], [36680, 38040, 37632, 37632, 37275, 36680, 38040], [41440, 40080, 40488, 40488, 40845, 39060, 40080]], 24137569, 370355328000000000000000⟩, 3, 543997863441, 543997903945⟩,
  ⟨⟨252000, [[34300, 33960, 31920, 33348, 33705, 34300, 33960], [34300, 33960, 34776, 33348, 33705, 34300, 33960], [34300, 33960, 34776, 34776, 35490, 34300, 33960], [34300, 33960, 34776, 34776, 35490, 36680, 36000], [36680, 38040, 37632, 37632, 37275, 36680, 36000], [36680, 38040, 37632, 37632, 37275, 36680, 38040], [41440, 40080, 40488, 40488, 39060, 39060, 40080]], 24137569, 370355328000000000000000⟩, 3, 543418060564, 543418108146⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0013_checked :
    w150MassD7Chunk0013.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0014 : List MassRow := [
  ⟨⟨756000, [[102900, 101880, 95760, 100044, 101115, 100520, 101880], [102900, 101880, 104328, 100044, 101115, 100520, 101880], [102900, 101880, 104328, 104328, 106470, 105280, 101880], [102900, 101880, 104328, 104328, 106470, 105280, 108000], [110040, 114120, 112896, 112896, 111825, 110040, 108000], [110040, 114120, 112896, 112896, 111825, 114800, 114120], [124320, 120240, 121464, 121464, 117180, 119560, 120240]], 24137569, 555532992000000000000000⟩, 3, 362645417026, 362645438786⟩,
  ⟨⟨252000, [[34300, 33960, 34776, 31920, 33705, 34300, 33960], [34300, 33960, 34776, 34776, 33705, 34300, 33960], [34300, 33960, 34776, 34776, 35490, 34300, 33960], [34300, 33960, 34776, 34776, 35490, 36680, 36000], [36680, 38040, 37632, 37632, 37275, 36680, 36000], [36680, 38040, 37632, 37632, 37275, 36680, 38040], [41440, 40080, 37632, 40488, 39060, 39060, 40080]], 24137569, 185177664000000000000000⟩, 3, 1084925483911, 1084925758875⟩,
  ⟨⟨756000, [[102900, 101880, 104328, 95760, 101115, 100520, 101880], [102900, 101880, 104328, 104328, 101115, 100520, 101880], [102900, 101880, 104328, 104328, 106470, 105280, 101880], [102900, 101880, 104328, 104328, 106470, 105280, 108000], [110040, 114120, 112896, 112896, 111825, 110040, 108000], [110040, 114120, 112896, 112896, 111825, 114800, 114120], [124320, 120240, 112896, 121464, 117180, 119560, 120240]], 24137569, 277766496000000000000000⟩, 3, 723972006323, 723972158408⟩,
  ⟨⟨378000, [[51450, 50940, 52164, 51450, 47880, 50260, 50940], [51450, 50940, 52164, 51450, 52164, 50260, 50940], [51450, 50940, 52164, 51450, 52164, 52640, 50940], [51450, 50940, 52164, 51450, 52164, 52640, 54000], [55020, 57060, 56448, 55020, 56448, 55020, 54000], [55020, 57060, 56448, 58590, 56448, 57400, 57060], [62160, 60120, 56448, 58590, 60732, 59780, 60120]], 24137569, 208324872000000000000000⟩, 3, 965628393225, 965628631678⟩,
  ⟨⟨252000, [[34300, 35490, 34776, 31920, 33705, 34300, 33960], [34300, 35490, 34776, 34776, 33705, 34300, 33960], [34300, 35490, 34776, 34776, 35490, 34300, 33960], [34300, 35490, 34776, 34776, 35490, 36680, 36000], [36680, 35490, 37632, 37632, 37275, 36680, 36000], [36680, 35490, 37632, 37632, 37275, 36680, 38040], [41440, 39060, 37632, 40488, 39060, 39060, 40080]], 24137569, 105815808000000000000000⟩, 3, 1894912148546, 1894913457492⟩,
  ⟨⟨756000, [[102900, 106470, 104328, 95760, 101115, 100520, 101880], [102900, 106470, 104328, 104328, 101115, 100520, 101880], [102900, 106470, 104328, 104328, 106470, 105280, 101880], [102900, 106470, 104328, 104328, 106470, 105280, 108000], [110040, 106470, 112896, 112896, 111825, 110040, 108000], [110040, 106470, 112896, 112896, 111825, 114800, 114120], [124320, 117180, 112896, 121464, 117180, 119560, 120240]], 24137569, 158723712000000000000000⟩, 3, 1264331577800, 1264332385727⟩,
  ⟨⟨378000, [[51450, 53235, 52164, 51450, 47880, 50260, 50940], [51450, 53235, 52164, 51450, 52164, 50260, 50940], [51450, 53235, 52164, 51450, 52164, 52640, 50940], [51450, 53235, 52164, 51450, 52164, 52640, 54000], [55020, 53235, 56448, 55020, 56448, 55020, 54000], [55020, 53235, 56448, 58590, 56448, 57400, 57060], [62160, 58590, 56448, 58590, 60732, 59780, 60120]], 24137569, 119042784000000000000000⟩, 3, 1686248784676, 1686250303625⟩,
  ⟨⟨378000, [[51450, 53235, 52164, 51450, 47880, 50260, 50940], [51450, 53235, 52164, 51450, 52164, 50260, 50940], [51450, 53235, 52164, 51450, 52164, 52640, 50940], [51450, 53235, 52164, 51450, 52164, 52640, 54000], [55020, 53235, 52164, 55020, 56448, 55020, 54000], [55020, 53235, 56448, 58590, 56448, 57400, 57060], [62160, 58590, 60732, 58590, 60732, 59780, 60120]], 24137569, 119042784000000000000000⟩, 3, 1687823374188, 1687824524077⟩,
  ⟨⟨252000, [[31920, 33960, 31920, 33348, 33705, 34300, 33960], [31920, 33960, 34776, 33348, 33705, 34300, 33960], [31920, 33960, 34776, 34776, 33705, 34300, 33960], [39060, 33960, 34776, 34776, 35490, 36680, 36000], [39060, 38040, 37632, 37632, 37275, 36680, 36000], [39060, 38040, 37632, 37632, 37275, 36680, 38040], [39060, 40080, 40488, 40488, 40845, 39060, 40080]], 24137569, 123451776000000000000000⟩, 4, 1634423501231, 1634423553344⟩,
  ⟨⟨252000, [[31920, 33960, 31920, 33348, 33705, 34300, 33960], [31920, 33960, 34776, 33348, 33705, 34300, 33960], [31920, 33960, 34776, 34776, 35490, 34300, 33960], [39060, 33960, 34776, 34776, 35490, 36680, 36000], [39060, 38040, 37632, 37632, 37275, 36680, 36000], [39060, 38040, 37632, 37632, 37275, 36680, 38040], [39060, 40080, 40488, 40488, 39060, 39060, 40080]], 24137569, 123451776000000000000000⟩, 4, 1632652619420, 1632652687280⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0014_checked :
    w150MassD7Chunk0014.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0015 : List MassRow := [
  ⟨⟨756000, [[95760, 101880, 95760, 100044, 101115, 100520, 101880], [95760, 101880, 104328, 100044, 101115, 100520, 101880], [95760, 101880, 104328, 104328, 106470, 105280, 101880], [117180, 101880, 104328, 104328, 106470, 105280, 108000], [117180, 114120, 112896, 112896, 111825, 110040, 108000], [117180, 114120, 112896, 112896, 111825, 114800, 114120], [117180, 120240, 121464, 121464, 117180, 119560, 120240]], 24137569, 185177664000000000000000⟩, 4, 1089482903217, 1089482937166⟩,
  ⟨⟨378000, [[47880, 50940, 52164, 51450, 47880, 50260, 50940], [47880, 50940, 52164, 51450, 52164, 50260, 50940], [47880, 50940, 52164, 51450, 52164, 52640, 50940], [58590, 50940, 52164, 51450, 52164, 52640, 54000], [58590, 57060, 56448, 55020, 56448, 55020, 54000], [58590, 57060, 56448, 58590, 56448, 57400, 57060], [58590, 60120, 56448, 58590, 60732, 59780, 60120]], 24137569, 69441624000000000000000⟩, 4, 2900776161636, 2900776296374⟩,
  ⟨⟨252000, [[31920, 33960, 34776, 31920, 33705, 34300, 33960], [31920, 33960, 34776, 34776, 33705, 34300, 33960], [31920, 33960, 34776, 34776, 35490, 34300, 33960], [39060, 33960, 34776, 34776, 35490, 36680, 36000], [39060, 38040, 37632, 37632, 37275, 36680, 36000], [39060, 38040, 37632, 37632, 37275, 36680, 38040], [39060, 40080, 37632, 40488, 39060, 39060, 40080]], 24137569, 61725888000000000000000⟩, 4, 3259469458808, 3259469690979⟩,
  ⟨⟨756000, [[95760, 101880, 104328, 95760, 101115, 100520, 101880], [95760, 101880, 104328, 104328, 101115, 100520, 101880], [95760, 101880, 104328, 104328, 106470, 105280, 101880], [117180, 101880, 104328, 104328, 106470, 105280, 108000], [117180, 114120, 112896, 112896, 111825, 110040, 108000], [117180, 114120, 112896, 112896, 111825, 114800, 114120], [117180, 120240, 112896, 121464, 117180, 119560, 120240]], 24137569, 92588832000000000000000⟩, 4, 2174938069511, 2174938199475⟩,
  ⟨⟨756000, [[95760, 101880, 95760, 95760, 100044, 101115, 100520], [95760, 101880, 95760, 104328, 100044, 101115, 100520], [106470, 101880, 95760, 104328, 104328, 106470, 105280], [106470, 101880, 117180, 104328, 104328, 106470, 105280], [117180, 114120, 117180, 112896, 112896, 111825, 110040], [117180, 114120, 117180, 112896, 112896, 111825, 114800], [117180, 120240, 117180, 121464, 121464, 117180, 119560]], 24137569, 105815808000000000000000⟩, 3, 1909437273614, 1909440895755⟩,
  ⟨⟨756000, [[95760, 101880, 104328, 95760, 95760, 101115, 100520], [95760, 101880, 104328, 95760, 104328, 101115, 100520], [106470, 101880, 104328, 95760, 104328, 106470, 105280], [106470, 101880, 104328, 117180, 104328, 106470, 105280], [117180, 114120, 112896, 117180, 112896, 111825, 110040], [117180, 114120, 112896, 117180, 112896, 111825, 114800], [117180, 120240, 112896, 117180, 121464, 117180, 119560]], 24137569, 52907904000000000000000⟩, 4, 3811591469238, 3811591653686⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0015_checked :
    w150MassD7Chunk0015.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0016 : List MassRow := [
  ⟨⟨378000, [[47880, 50940, 52164, 51450, 47880, 47880, 50260], [47880, 50940, 52164, 51450, 47880, 52164, 50260], [53235, 50940, 52164, 51450, 47880, 52164, 52640], [53235, 50940, 52164, 51450, 58590, 52164, 52640], [58590, 57060, 56448, 55020, 58590, 56448, 55020], [58590, 57060, 56448, 58590, 58590, 56448, 57400], [58590, 60120, 56448, 58590, 58590, 60732, 59780]], 24137569, 39680928000000000000000⟩, 4, 5083330237579, 5083330466208⟩,
  ⟨⟨252000, [[34300, 31920, 31920, 33348, 33705, 34300, 33960], [34300, 31920, 34776, 33348, 33705, 34300, 33960], [34300, 36680, 34776, 34776, 33705, 34300, 33960], [34300, 36680, 34776, 34776, 35490, 36680, 36000], [36680, 36680, 37632, 37632, 37275, 36680, 36000], [36680, 36680, 37632, 37632, 37275, 36680, 38040], [41440, 41440, 40488, 40488, 40845, 39060, 40080]], 24137569, 158723712000000000000000⟩, 3, 1270279250967, 1270279622941⟩,
  ⟨⟨252000, [[34300, 31920, 31920, 33348, 33705, 34300, 33960], [34300, 31920, 34776, 33348, 33705, 34300, 33960], [34300, 36680, 34776, 34776, 35490, 34300, 33960], [34300, 36680, 34776, 34776, 35490, 36680, 36000], [36680, 36680, 37632, 37632, 37275, 36680, 36000], [36680, 36680, 37632, 37632, 37275, 36680, 38040], [41440, 41440, 40488, 40488, 39060, 39060, 40080]], 24137569, 158723712000000000000000⟩, 3, 1268983343111, 1268983658490⟩,
  ⟨⟨756000, [[102900, 95760, 95760, 100044, 101115, 100520, 101880], [102900, 95760, 104328, 100044, 101115, 100520, 101880], [102900, 110040, 104328, 104328, 106470, 105280, 101880], [102900, 110040, 104328, 104328, 106470, 105280, 108000], [110040, 110040, 112896, 112896, 111825, 110040, 108000], [110040, 110040, 112896, 112896, 111825, 114800, 114120], [124320, 124320, 121464, 121464, 117180, 119560, 120240]], 24137569, 238085568000000000000000⟩, 3, 846849880762, 846850106091⟩,
  ⟨⟨252000, [[34300, 35490, 31920, 31920, 33705, 34300, 33960], [34300, 35490, 31920, 34776, 33705, 34300, 33960], [34300, 35490, 36680, 34776, 35490, 34300, 33960], [34300, 35490, 36680, 34776, 35490, 36680, 36000], [36680, 35490, 36680, 37632, 37275, 36680, 36000], [36680, 35490, 36680, 37632, 37275, 36680, 38040], [41440, 39060, 41440, 40488, 39060, 39060, 40080]], 24137569, 63489484800000000000000⟩, 3, 3165411161277, 3165415394896⟩,
  ⟨⟨756000, [[102900, 106470, 95760, 95760, 101115, 100520, 101880], [102900, 106470, 95760, 104328, 101115, 100520, 101880], [102900, 106470, 110040, 104328, 106470, 105280, 101880], [102900, 106470, 110040, 104328, 106470, 105280, 108000], [110040, 106470, 110040, 112896, 111825, 110040, 108000], [110040, 106470, 110040, 112896, 111825, 114800, 114120], [124320, 117180, 124320, 121464, 117180, 119560, 120240]], 24137569, 95234227200000000000000⟩, 3, 2112174161704, 2112177189322⟩,
  ⟨⟨378000, [[51450, 53235, 52164, 47880, 47880, 50260, 50940], [51450, 53235, 52164, 47880, 52164, 50260, 50940], [51450, 53235, 52164, 55020, 52164, 52640, 50940], [51450, 53235, 52164, 55020, 52164, 52640, 54000], [55020, 53235, 52164, 55020, 56448, 55020, 54000], [55020, 53235, 56448, 55020, 56448, 57400, 57060], [62160, 58590, 60732, 62160, 60732, 59780, 60120]], 24137569, 59521392000000000000000⟩, 3, 3379913384616, 3379919676534⟩,
  ⟨⟨252000, [[31920, 31920, 31920, 33348, 33705, 34300, 33960], [31920, 31920, 34776, 33348, 33705, 34300, 33960], [31920, 36680, 34776, 34776, 35490, 34300, 33960], [39060, 36680, 34776, 34776, 35490, 36680, 36000], [39060, 36680, 37632, 37632, 37275, 36680, 36000], [39060, 36680, 37632, 37632, 37275, 36680, 38040], [39060, 41440, 40488, 40488, 39060, 39060, 40080]], 24137569, 52907904000000000000000⟩, 4, 3813010158234, 3813010382886⟩,
  ⟨⟨756000, [[95760, 95760, 95760, 100044, 101115, 100520, 101880], [95760, 95760, 104328, 100044, 101115, 100520, 101880], [95760, 110040, 104328, 104328, 106470, 105280, 101880], [117180, 110040, 104328, 104328, 106470, 105280, 108000], [117180, 110040, 112896, 112896, 111825, 110040, 108000], [117180, 110040, 112896, 112896, 111825, 114800, 114120], [117180, 124320, 121464, 121464, 117180, 119560, 120240]], 24137569, 79361856000000000000000⟩, 4, 2544477200260, 2544477336028⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0016_checked :
    w150MassD7Chunk0016.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0017 : List MassRow := [
  ⟨⟨252000, [[31920, 31920, 31920, 33348, 33705, 34300, 33960], [31920, 31920, 34776, 33348, 33705, 34300, 33960], [31920, 36680, 34776, 34776, 33705, 34300, 33960], [39060, 36680, 34776, 34776, 35490, 36680, 36000], [39060, 36680, 37632, 37632, 37275, 36680, 36000], [39060, 36680, 37632, 37632, 37275, 36680, 38040], [39060, 41440, 40488, 40488, 40845, 39060, 40080]], 24137569, 52907904000000000000000⟩, 4, 3816968678397, 3816968903048⟩,
  ⟨⟨108000, [[13680, 13680, 13680, 13680, 14292, 14445, 14360], [13680, 13680, 13680, 14904, 14292, 14445, 14360], [15210, 15720, 13680, 14904, 14904, 15210, 15040], [15210, 15720, 16740, 14904, 14904, 15210, 15040], [16740, 15720, 16740, 16128, 16128, 15975, 15720], [16740, 15720, 16740, 16128, 16128, 15975, 16400], [16740, 17760, 16740, 17352, 17352, 16740, 17080]], 24137569, 45349632000000000000000⟩, 4, 4459891072447, 4459891251344⟩,
  ⟨⟨126000, [[15960, 16980, 15960, 17388, 17150, 15960, 15960], [17150, 16980, 15960, 17388, 17150, 15960, 17388], [17150, 16980, 17745, 17388, 17150, 15960, 17388], [17150, 16980, 17745, 17388, 17150, 19530, 17388], [19530, 19020, 19530, 18816, 18340, 19530, 18816], [19530, 19020, 19530, 18816, 19530, 19530, 18816], [19530, 20040, 19530, 18816, 19530, 19530, 20244]], 24137569, 26453952000000000000000⟩, 4, 7632670643778, 7632670986720⟩,
  ⟨⟨252000, [[34300, 31920, 31920, 31920, 33705, 34300, 33960], [34300, 34300, 31920, 34776, 33705, 34300, 33960], [34300, 34300, 36680, 34776, 33705, 34300, 33960], [34300, 36680, 36680, 34776, 35490, 36680, 36000], [36680, 36680, 36680, 37632, 37275, 36680, 36000], [36680, 36680, 36680, 37632, 37275, 36680, 38040], [41440, 41440, 41440, 40488, 40845, 39060, 40080]], 24137569, 95234227200000000000000⟩, 3, 2118126582702, 2118127202659⟩,
  ⟨⟨126000, [[17150, 17745, 15960, 15960, 15960, 17150, 16980], [17150, 17745, 17150, 15960, 17388, 17150, 16980], [17150, 17745, 17150, 18340, 17388, 17150, 16980], [17150, 17745, 18340, 18340, 17388, 18340, 18000], [18340, 17745, 18340, 18340, 18816, 18340, 18000], [18340, 17745, 18340, 18340, 18816, 18340, 19020], [20720, 19530, 20720, 20720, 20244, 19530, 20040]], 24137569, 47617113600000000000000⟩, 3, 4226578426815, 4226584071640⟩,
  ⟨⟨126000, [[17150, 17745, 17388, 15960, 15960, 15960, 16980], [17150, 17745, 17388, 17150, 15960, 17388, 16980], [17150, 17745, 17388, 17150, 18340, 17388, 16980], [17150, 17745, 17388, 18340, 18340, 17388, 18000], [18340, 17745, 17388, 18340, 18340, 18816, 18000], [18340, 17745, 18816, 18340, 18340, 18816, 19020], [20720, 19530, 20244, 20720, 20720, 20244, 20040]], 24137569, 39680928000000000000000⟩, 3, 5074025730841, 5074034557924⟩,
  ⟨⟨252000, [[31920, 31920, 31920, 31920, 33705, 34300, 33960], [31920, 34300, 31920, 34776, 33705, 34300, 33960], [31920, 34300, 36680, 34776, 33705, 34300, 33960], [39060, 36680, 36680, 34776, 35490, 36680, 36000], [39060, 36680, 36680, 37632, 37275, 36680, 36000], [39060, 36680, 36680, 37632, 37275, 36680, 38040], [39060, 41440, 41440, 40488, 40845, 39060, 40080]], 24137569, 31744742400000000000000⟩, 4, 6365102735430, 6365103109849⟩,
  ⟨⟨18000, [[2280, 2450, 2280, 2535, 2484, 2280, 2280], [2535, 2450, 2280, 2535, 2484, 2484, 2450], [2535, 2450, 2620, 2535, 2484, 2484, 2450], [2535, 2450, 2620, 2535, 2484, 2484, 2620], [2535, 2620, 2620, 2535, 2484, 2688, 2620], [2535, 2620, 2620, 2535, 2688, 2688, 2620], [3045, 2960, 2960, 2790, 2892, 2892, 2960]], 24137569, 22674816000000000000000⟩, 3, 8890271326705, 8890287919359⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0017_checked :
    w150MassD7Chunk0017.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0018 : List MassRow := [
  ⟨⟨252000, [[33705, 31920, 31920, 31920, 34776, 34300, 33960], [33705, 34300, 31920, 31920, 34776, 34300, 33960], [33705, 34300, 35490, 31920, 34776, 34300, 33960], [33705, 34300, 35490, 39060, 34776, 34300, 33960], [39060, 39060, 39060, 39060, 37632, 36680, 38040], [39060, 39060, 39060, 39060, 37632, 39060, 38040], [39060, 39060, 39060, 39060, 37632, 39060, 40080]], 24137569, 42326323200000000000000⟩, 4, 4771651133905, 4771651379640⟩,
  ⟨⟨151200, [[20376, 19152, 19152, 20104, 20580, 20223, 20376], [20376, 19152, 20580, 20104, 20580, 20223, 20376], [20376, 22008, 20580, 20104, 20580, 20223, 20376], [21600, 22008, 22008, 22008, 22008, 21294, 21600], [21600, 22008, 22008, 22008, 22008, 22365, 21600], [21600, 22008, 22008, 22008, 22008, 22365, 22824], [25272, 24864, 24864, 24864, 23436, 24507, 24048]], 24137569, 199991877120000000000000⟩, 3, 1009384286801, 1009384524897⟩,
  ⟨⟨50400, [[6792, 7098, 6384, 6384, 6860, 6741, 6792], [6792, 7098, 6384, 6860, 6860, 6741, 6792], [6792, 7098, 7336, 6860, 6860, 6741, 6792], [7200, 7098, 7336, 7336, 7336, 7098, 7200], [7200, 7098, 7336, 7336, 7336, 7455, 7200], [7200, 7098, 7336, 7336, 7336, 7455, 7608], [8424, 7812, 8288, 8288, 7812, 8169, 8016]], 24137569, 88885278720000000000000⟩, 3, 2265083673812, 2265086242444⟩,
  ⟨⟨50400, [[6792, 7098, 6860, 6384, 6384, 6741, 6792], [6792, 7098, 6860, 6384, 6860, 6741, 6792], [6792, 7098, 6860, 7336, 6860, 6741, 6792], [7200, 7098, 6860, 7336, 7336, 7098, 7200], [7200, 7098, 7336, 7336, 7336, 7455, 7200], [7200, 7098, 7336, 7336, 7336, 7455, 7608], [8424, 7812, 8288, 8288, 8288, 8169, 8016]], 24137569, 88885278720000000000000⟩, 3, 2267597548708, 2267601274199⟩,
  ⟨⟨126000, [[16980, 17745, 17150, 17388, 15960, 15960, 16980], [16980, 17745, 17150, 17388, 15960, 17150, 16980], [16980, 17745, 17150, 17388, 18340, 17150, 16980], [18000, 17745, 17150, 17388, 18340, 18340, 18000], [18000, 17745, 18340, 17388, 18340, 18340, 18000], [18000, 17745, 18340, 18816, 18340, 18340, 19020], [21060, 19530, 20720, 20244, 20720, 20720, 20040]], 24137569, 55553299200000000000000⟩, 3, 3625041421114, 3625047090096⟩,
  ⟨⟨151200, [[19152, 19152, 19152, 20104, 20580, 20223, 20376], [19152, 19152, 20580, 20104, 20580, 20223, 20376], [19152, 22008, 20580, 20104, 20580, 20223, 20376], [23436, 22008, 22008, 22008, 22008, 21294, 21600], [23436, 22008, 22008, 22008, 22008, 22365, 21600], [23436, 22008, 22008, 22008, 22008, 22365, 22824], [23436, 24864, 24864, 24864, 23436, 24507, 24048]], 24137569, 57140536320000000000000⟩, 4, 3537314449263, 3537314574295⟩,
  ⟨⟨126000, [[15960, 16980, 15960, 17745, 17150, 17388, 15960], [17745, 16980, 15960, 17745, 17150, 17388, 17150], [17745, 16980, 18340, 17745, 17150, 17388, 17150], [17745, 18000, 18340, 17745, 17150, 17388, 18340], [17745, 18000, 18340, 17745, 18340, 17388, 18340], [17745, 18000, 18340, 17745, 18340, 18816, 18340], [21315, 21060, 20720, 19530, 20720, 20244, 20720]], 24137569, 31744742400000000000000⟩, 3, 6351471727473, 6351481893521⟩,
  ⟨⟨252000, [[33705, 31920, 31920, 35490, 33960, 34300, 34776], [33705, 31920, 35490, 35490, 33960, 34300, 34776], [35490, 36680, 35490, 35490, 33960, 34300, 34776], [35490, 36680, 35490, 35490, 36000, 34300, 34776], [35490, 36680, 35490, 35490, 36000, 36680, 34776], [35490, 36680, 35490, 35490, 36000, 36680, 37632], [42630, 41440, 42630, 39060, 42120, 41440, 40488]], 24137569, 42326323200000000000000⟩, 3, 4764124919785, 4764132544321⟩,
  ⟨⟨252000, [[34776, 31920, 35490, 33705, 33960, 34300, 34776], [34776, 35490, 35490, 33705, 33960, 34300, 34776], [34776, 35490, 35490, 35490, 33960, 34300, 34776], [34776, 35490, 35490, 35490, 36000, 34300, 34776], [34776, 35490, 35490, 35490, 36000, 36680, 34776], [34776, 35490, 35490, 35490, 36000, 36680, 37632], [43344, 42630, 39060, 42630, 42120, 41440, 40488]], 24137569, 70543872000000000000000⟩, 3, 2858844051746, 2858846060999⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0018_checked :
    w150MassD7Chunk0018.all (MassRow.check 7) = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0019 : List MassRow := [
  ⟨⟨36000, [[4968, 4968, 4900, 4560, 4560, 4815, 4900], [4968, 4968, 4900, 5070, 4560, 4815, 4900], [4968, 4968, 4900, 5070, 4560, 5070, 4900], [4968, 4968, 4900, 5070, 4560, 5070, 5070], [4968, 4968, 5240, 5070, 4560, 5070, 5070], [5580, 5376, 5580, 5580, 6600, 5580, 5580], [5580, 5784, 5580, 5580, 6600, 5580, 5580]], 24137569, 60466176000000000000000⟩, 5, 3349111816002, 3349112106394⟩,
  ⟨⟨252000, [[33960, 34776, 34300, 31920, 31920, 33705, 34300], [33960, 34776, 34300, 35490, 31920, 33705, 34300], [33960, 34776, 34300, 35490, 31920, 35490, 34300], [36000, 34776, 34300, 35490, 31920, 35490, 35490], [36000, 34776, 36680, 35490, 31920, 35490, 35490], [38040, 37632, 39060, 39060, 46200, 39060, 39060], [40080, 40488, 39060, 39060, 46200, 39060, 39060]], 24137569, 42326323200000000000000⟩, 5, 4785906959323, 4785907423222⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0019_checked :
    w150MassD7Chunk0019.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0020 : List MassRow := [
  ⟨⟨50400, [[6384, 6860, 6384, 6384, 6741, 6860, 6792], [6384, 6860, 7098, 6384, 6741, 6860, 6792], [6384, 6860, 7098, 6384, 7098, 6860, 6792], [7812, 6860, 7098, 6384, 7098, 7098, 7200], [7812, 7336, 7098, 6384, 7098, 7098, 7200], [7812, 7812, 7812, 9240, 7812, 7812, 7608], [7812, 7812, 7812, 9240, 7812, 7812, 8016]], 24137569, 16930529280000000000000⟩, 5, 11985118760657, 11985123666585⟩,
  ⟨⟨756000, [[104328, 100520, 102900, 95760, 95760, 101115, 101880], [104328, 100520, 102900, 106470, 95760, 101115, 101880], [104328, 105280, 102900, 106470, 95760, 106470, 101880], [104328, 105280, 102900, 106470, 95760, 106470, 108000], [104328, 110040, 110040, 106470, 95760, 106470, 108000], [112896, 114800, 117180, 117180, 138600, 117180, 114120], [121464, 119560, 117180, 117180, 138600, 117180, 120240]], 24137569, 31744742400000000000000⟩, 5, 6383058001589, 6383058620121⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0020_checked :
    w150MassD7Chunk0020.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0021 : List MassRow := [
  ⟨⟨151200, [[19152, 20104, 20580, 19152, 19152, 20223, 20376], [19152, 20104, 20580, 21294, 19152, 20223, 20376], [19152, 21056, 20580, 21294, 19152, 21294, 20376], [23436, 21056, 20580, 21294, 19152, 21294, 21600], [23436, 22008, 22008, 21294, 19152, 21294, 21600], [23436, 22960, 23436, 23436, 27720, 23436, 22824], [23436, 23912, 23436, 23436, 27720, 23436, 24048]], 24137569, 12697896960000000000000⟩, 5, 15985722505451, 15985729046689⟩,
  ⟨⟨21600, [[2736, 2940, 2736, 2736, 2736, 2889, 2872], [2736, 2940, 2736, 3042, 2736, 2889, 2872], [3042, 2940, 2736, 3042, 2736, 3042, 3008], [3042, 2940, 3348, 3042, 2736, 3042, 3008], [3348, 3144, 3348, 3042, 2736, 3042, 3144], [3348, 3348, 3348, 3348, 3960, 3348, 3280], [3348, 3348, 3348, 3348, 3960, 3348, 3416]], 24137569, 7255941120000000000000⟩, 5, 28008110518541, 28008121095015⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0021_checked :
    w150MassD7Chunk0021.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0022 : List MassRow := [
  ⟨⟨756000, [[104328, 95760, 95760, 95760, 101115, 100520, 101880], [104328, 95760, 106470, 95760, 101115, 100520, 101880], [104328, 110040, 106470, 95760, 106470, 105280, 101880], [104328, 110040, 106470, 95760, 106470, 105280, 108000], [104328, 110040, 106470, 95760, 106470, 110040, 108000], [112896, 110040, 117180, 138600, 117180, 114800, 114120], [121464, 124320, 117180, 138600, 117180, 119560, 120240]], 24137569, 15872371200000000000000⟩, 5, 12780124375493, 12780127854835⟩,
  ⟨⟨151200, [[19152, 19152, 19152, 19152, 20223, 20104, 20376], [19152, 19152, 21294, 19152, 20223, 20104, 20376], [19152, 22008, 21294, 19152, 21294, 21056, 20376], [23436, 22008, 21294, 19152, 21294, 21056, 21600], [23436, 22008, 21294, 19152, 21294, 22008, 21600], [23436, 22008, 23436, 27720, 23436, 22960, 22824], [23436, 24864, 23436, 27720, 23436, 23912, 24048]], 24137569, 6348948480000000000000⟩, 5, 32012433119976, 32012460064817⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0022_checked :
    w150MassD7Chunk0022.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0023 : List MassRow := [
  ⟨⟨21600, [[2736, 2736, 2736, 2736, 2736, 2889, 2872], [2736, 2736, 2736, 3042, 2736, 2889, 2872], [3042, 3144, 2736, 3042, 2736, 3042, 3008], [3042, 3144, 3348, 3042, 2736, 3042, 3008], [3348, 3144, 3348, 3042, 2736, 3042, 3144], [3348, 3144, 3348, 3348, 3960, 3348, 3280], [3348, 3552, 3348, 3348, 3960, 3348, 3416]], 24137569, 3627970560000000000000⟩, 5, 56095996446779, 56096042068728⟩,
  ⟨⟨7200, [[912, 912, 912, 912, 912, 912, 963], [912, 912, 912, 912, 1014, 912, 963], [1048, 1048, 1014, 912, 1014, 912, 1014], [1048, 1048, 1014, 1116, 1014, 912, 1014], [1048, 1048, 1116, 1116, 1014, 912, 1014], [1116, 1048, 1116, 1116, 1116, 1320, 1116], [1116, 1184, 1116, 1116, 1116, 1320, 1116]], 24137569, 2418647040000000000000⟩, 5, 84229324555501, 84229392988424⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0023_checked :
    w150MassD7Chunk0023.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0024 : List MassRow := [
  ⟨⟨378000, [[52164, 51450, 47880, 47880, 47880, 50260, 50940], [52164, 51450, 52164, 53235, 47880, 50260, 50940], [52164, 51450, 52164, 53235, 47880, 52640, 50940], [52164, 51450, 52164, 53235, 47880, 52640, 54000], [52164, 55020, 56448, 53235, 47880, 55020, 54000], [56448, 58590, 56448, 58590, 69300, 57400, 57060], [60732, 58590, 60732, 58590, 69300, 59780, 60120]], 24137569, 19840464000000000000000⟩, 5, 10219230128788, 10219231451268⟩,
  ⟨⟨378000, [[47880, 51450, 47880, 47880, 47880, 50260, 50940], [47880, 51450, 52164, 53235, 47880, 50260, 50940], [47880, 51450, 52164, 53235, 47880, 52640, 50940], [58590, 51450, 52164, 53235, 47880, 52640, 54000], [58590, 55020, 56448, 53235, 47880, 55020, 54000], [58590, 58590, 56448, 58590, 69300, 57400, 57060], [58590, 58590, 60732, 58590, 69300, 59780, 60120]], 24137569, 7936185600000000000000⟩, 5, 25595662275320, 25595674318479⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0024_checked :
    w150MassD7Chunk0024.all (MassRow.check 7) = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0025 : List MassRow := [
  ⟨⟨54000, [[6840, 7350, 6840, 6840, 6840, 6840, 7180], [6840, 7350, 7452, 6840, 7605, 6840, 7180], [7605, 7350, 7452, 6840, 7605, 6840, 7520], [7605, 7350, 7452, 8370, 7605, 6840, 7520], [8370, 7860, 8064, 8370, 7605, 6840, 7860], [8370, 8370, 8064, 8370, 8370, 9900, 8200], [8370, 8370, 8676, 8370, 8370, 9900, 8540]], 24137569, 4534963200000000000000⟩, 5, 44848518983910, 44848540059437⟩,
  ⟨⟨378000, [[52164, 47880, 47880, 47880, 47880, 50260, 50940], [52164, 47880, 52164, 53235, 47880, 50260, 50940], [52164, 55020, 52164, 53235, 47880, 52640, 50940], [52164, 55020, 52164, 53235, 47880, 52640, 54000], [52164, 55020, 56448, 53235, 47880, 55020, 54000], [56448, 55020, 56448, 58590, 69300, 57400, 57060], [60732, 62160, 60732, 58590, 69300, 59780, 60120]], 24137569, 9920232000000000000000⟩, 5, 20462029534616, 20462036558530⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0025_checked :
    w150MassD7Chunk0025.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0026 : List MassRow := [
  ⟨⟨378000, [[47880, 47880, 47880, 47880, 47880, 50260, 50940], [47880, 47880, 52164, 53235, 47880, 50260, 50940], [47880, 55020, 52164, 53235, 47880, 52640, 50940], [58590, 55020, 52164, 53235, 47880, 52640, 54000], [58590, 55020, 56448, 53235, 47880, 55020, 54000], [58590, 55020, 56448, 58590, 69300, 57400, 57060], [58590, 62160, 60732, 58590, 69300, 59780, 60120]], 24137569, 3968092800000000000000⟩, 5, 51259849703174, 51259892814920⟩,
  ⟨⟨54000, [[6840, 6840, 6840, 6840, 6840, 6840, 7180], [6840, 6840, 7452, 6840, 7605, 6840, 7180], [7605, 7860, 7452, 6840, 7605, 6840, 7520], [7605, 7860, 7452, 8370, 7605, 6840, 7520], [8370, 7860, 8064, 8370, 7605, 6840, 7860], [8370, 7860, 8064, 8370, 8370, 9900, 8200], [8370, 8880, 8676, 8370, 8370, 9900, 8540]], 24137569, 2267481600000000000000⟩, 5, 89829904992134, 89829976267524⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0026_checked :
    w150MassD7Chunk0026.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0027 : List MassRow := [
  ⟨⟨18000, [[2280, 2280, 2450, 2280, 2280, 2280, 2280], [2450, 2280, 2450, 2280, 2535, 2280, 2484], [2450, 2535, 2450, 2280, 2535, 2280, 2484], [2450, 2535, 2450, 2790, 2535, 2280, 2484], [2790, 2790, 2620, 2790, 2535, 2280, 2688], [2790, 2790, 2790, 2790, 2790, 3300, 2688], [2790, 2790, 2790, 2790, 2790, 3300, 2892]], 24137569, 3023308800000000000000⟩, 5, 67334431168771, 67334462782062⟩,
  ⟨⟨126000, [[17388, 15960, 15960, 15960, 15960, 15960, 16980], [17388, 17150, 17745, 15960, 15960, 17388, 16980], [17388, 17150, 17745, 18340, 15960, 17388, 16980], [17388, 18340, 17745, 18340, 15960, 17388, 18000], [17388, 18340, 17745, 18340, 15960, 18816, 18000], [18816, 18340, 19530, 18340, 23100, 18816, 19020], [20244, 20720, 19530, 20720, 23100, 20244, 20040]], 24137569, 6613488000000000000000⟩, 5, 30715778611933, 30715789147804⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0027_checked :
    w150MassD7Chunk0027.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0028 : List MassRow := [
  ⟨⟨126000, [[15960, 15960, 15960, 15960, 15960, 15960, 16980], [15960, 17150, 17745, 15960, 15960, 17388, 16980], [15960, 17150, 17745, 18340, 15960, 17388, 16980], [19530, 18340, 17745, 18340, 15960, 17388, 18000], [19530, 18340, 17745, 18340, 15960, 18816, 18000], [19530, 18340, 19530, 18340, 23100, 18816, 19020], [19530, 20720, 19530, 20720, 23100, 20244, 20040]], 24137569, 2645395200000000000000⟩, 5, 76955873967657, 76955938635275⟩,
  ⟨⟨18000, [[2280, 2280, 2280, 2484, 2280, 2280, 2280], [2535, 2535, 2280, 2484, 2280, 2484, 2450], [2535, 2535, 2620, 2484, 2280, 2484, 2450], [2535, 2535, 2620, 2484, 2280, 2484, 2620], [2535, 2535, 2620, 2484, 2280, 2688, 2620], [2535, 2790, 2620, 2688, 3300, 2688, 2620], [3045, 2790, 2960, 2892, 3300, 2892, 2960]], 24137569, 3779136000000000000000⟩, 5, 53809415222374, 53809454912197⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0028_checked :
    w150MassD7Chunk0028.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0029 : List MassRow := [
  ⟨⟨378000, [[51450, 52164, 51450, 47880, 47880, 50260, 50940], [51450, 52164, 51450, 47880, 52164, 50260, 50940], [51450, 52164, 51450, 47880, 52164, 52640, 50940], [51450, 52164, 51450, 47880, 52164, 52640, 54000], [55020, 52164, 55020, 47880, 56448, 55020, 54000], [55020, 56448, 58590, 69300, 56448, 57400, 57060], [62160, 60732, 58590, 69300, 60732, 59780, 60120]], 24137569, 29760696000000000000000⟩, 5, 6814630247537, 6814631535479⟩,
  ⟨⟨378000, [[51450, 50940, 51450, 47880, 47880, 50260, 50940], [51450, 50940, 51450, 47880, 52164, 50260, 50940], [51450, 50940, 51450, 47880, 52164, 52640, 50940], [51450, 50940, 51450, 47880, 52164, 52640, 54000], [55020, 57060, 55020, 47880, 56448, 55020, 54000], [55020, 57060, 58590, 69300, 56448, 57400, 57060], [62160, 60120, 58590, 69300, 60732, 59780, 60120]], 24137569, 41664974400000000000000⟩, 5, 4870996518581, 4870997471982⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0029_checked :
    w150MassD7Chunk0029.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0030 : List MassRow := [
  ⟨⟨252000, [[34300, 33960, 31920, 31920, 33348, 33705, 33960], [34300, 33960, 31920, 34776, 33348, 33705, 33960], [34300, 33960, 31920, 34776, 34776, 33705, 33960], [34300, 33960, 31920, 34776, 34776, 35490, 36000], [36680, 38040, 31920, 37632, 37632, 37275, 36000], [36680, 38040, 46200, 37632, 37632, 37275, 38040], [41440, 40080, 46200, 40488, 40488, 40845, 40080]], 24137569, 61725888000000000000000⟩, 5, 3291320250955, 3291320710519⟩,
  ⟨⟨378000, [[51450, 50940, 47880, 47880, 50022, 50260, 50940], [51450, 50940, 47880, 52164, 50022, 50260, 50940], [51450, 50940, 47880, 52164, 52164, 52640, 50940], [51450, 50940, 47880, 52164, 52164, 52640, 54000], [55020, 57060, 47880, 56448, 56448, 55020, 54000], [55020, 57060, 69300, 56448, 56448, 57400, 57060], [62160, 60120, 69300, 60732, 60732, 59780, 60120]], 24137569, 69441624000000000000000⟩, 5, 2924506637777, 2924507097773⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0030_checked :
    w150MassD7Chunk0030.all (MassRow.check 7) = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0031 : List MassRow := [
  ⟨⟨252000, [[31920, 33960, 31920, 31920, 33348, 33705, 33960], [31920, 33960, 31920, 34776, 33348, 33705, 33960], [31920, 33960, 31920, 34776, 34776, 33705, 33960], [39060, 33960, 31920, 34776, 34776, 35490, 36000], [39060, 38040, 31920, 37632, 37632, 37275, 36000], [39060, 38040, 46200, 37632, 37632, 37275, 38040], [39060, 40080, 46200, 40488, 40488, 40845, 40080]], 24137569, 20575296000000000000000⟩, 5, 9887489831017, 9887493909738⟩,
  ⟨⟨378000, [[47880, 50940, 47880, 47880, 50022, 50260, 50940], [47880, 50940, 47880, 52164, 50022, 50260, 50940], [47880, 50940, 47880, 52164, 52164, 52640, 50940], [58590, 50940, 47880, 52164, 52164, 52640, 54000], [58590, 57060, 47880, 56448, 56448, 55020, 54000], [58590, 57060, 69300, 56448, 56448, 57400, 57060], [58590, 60120, 69300, 60732, 60732, 59780, 60120]], 24137569, 23147208000000000000000⟩, 5, 8785283900872, 8785287157560⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0031_checked :
    w150MassD7Chunk0031.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0032 : List MassRow := [
  ⟨⟨378000, [[47880, 50940, 51450, 47880, 47880, 50260, 50940], [47880, 50940, 51450, 47880, 52164, 50260, 50940], [47880, 50940, 51450, 47880, 52164, 52640, 50940], [58590, 50940, 51450, 47880, 52164, 52640, 54000], [58590, 57060, 55020, 47880, 56448, 55020, 54000], [58590, 57060, 58590, 69300, 56448, 57400, 57060], [58590, 60120, 58590, 69300, 60732, 59780, 60120]], 24137569, 13888324800000000000000⟩, 5, 14631976261840, 14631981948961⟩,
  ⟨⟨378000, [[47880, 50940, 47880, 47880, 47880, 50022, 50260], [47880, 50940, 47880, 47880, 52164, 50022, 50260], [53235, 50940, 47880, 47880, 52164, 52164, 52640], [53235, 50940, 58590, 47880, 52164, 52164, 52640], [58590, 57060, 58590, 47880, 56448, 56448, 55020], [58590, 57060, 58590, 69300, 56448, 56448, 57400], [58590, 60120, 58590, 69300, 60732, 60732, 59780]], 24137569, 13226976000000000000000⟩, 5, 15395225374984, 15395231481858⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0032_checked :
    w150MassD7Chunk0032.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0033 : List MassRow := [
  ⟨⟨378000, [[47880, 50940, 51450, 47880, 47880, 47880, 50260], [47880, 50940, 51450, 47880, 47880, 52164, 50260], [53235, 50940, 51450, 47880, 47880, 52164, 52640], [53235, 50940, 51450, 58590, 47880, 52164, 52640], [58590, 57060, 55020, 58590, 47880, 56448, 55020], [58590, 57060, 58590, 58590, 69300, 56448, 57400], [58590, 60120, 58590, 58590, 69300, 60732, 59780]], 24137569, 7936185600000000000000⟩, 5, 25638950847160, 25638961509305⟩,
  ⟨⟨252000, [[34300, 31920, 31920, 31920, 33348, 33705, 33960], [34300, 31920, 31920, 34776, 33348, 33705, 33960], [34300, 36680, 31920, 34776, 34776, 33705, 33960], [34300, 36680, 31920, 34776, 34776, 35490, 36000], [36680, 36680, 31920, 37632, 37632, 37275, 36000], [36680, 36680, 46200, 37632, 37632, 37275, 38040], [41440, 41440, 46200, 40488, 40488, 40845, 40080]], 24137569, 26453952000000000000000⟩, 5, 7684715328624, 7684716979026⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0033_checked :
    w150MassD7Chunk0033.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0034 : List MassRow := [
  ⟨⟨378000, [[51450, 47880, 47880, 47880, 50022, 50260, 50940], [51450, 47880, 47880, 52164, 50022, 50260, 50940], [51450, 55020, 47880, 52164, 52164, 52640, 50940], [51450, 55020, 47880, 52164, 52164, 52640, 54000], [55020, 55020, 47880, 56448, 56448, 55020, 54000], [55020, 55020, 69300, 56448, 56448, 57400, 57060], [62160, 62160, 69300, 60732, 60732, 59780, 60120]], 24137569, 29760696000000000000000⟩, 5, 6828499576417, 6828501130443⟩,
  ⟨⟨378000, [[51450, 52164, 47880, 47880, 47880, 50260, 50940], [51450, 52164, 47880, 47880, 52164, 50260, 50940], [51450, 52164, 55020, 47880, 52164, 52640, 50940], [51450, 52164, 55020, 47880, 52164, 52640, 54000], [55020, 52164, 55020, 47880, 56448, 55020, 54000], [55020, 56448, 55020, 69300, 56448, 57400, 57060], [62160, 60732, 62160, 69300, 60732, 59780, 60120]], 24137569, 14880348000000000000000⟩, 5, 13644921041923, 13644924388629⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0034_checked :
    w150MassD7Chunk0034.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0035 : List MassRow := [
  ⟨⟨378000, [[47880, 47880, 47880, 47880, 50022, 50260, 50940], [47880, 47880, 47880, 52164, 50022, 50260, 50940], [47880, 55020, 47880, 52164, 52164, 52640, 50940], [58590, 55020, 47880, 52164, 52164, 52640, 54000], [58590, 55020, 47880, 56448, 56448, 55020, 54000], [58590, 55020, 69300, 56448, 56448, 57400, 57060], [58590, 62160, 69300, 60732, 60732, 59780, 60120]], 24137569, 9920232000000000000000⟩, 5, 20515623061157, 20515638475031⟩,
  ⟨⟨252000, [[31920, 31920, 31920, 31920, 33348, 33705, 33960], [31920, 31920, 31920, 34776, 33348, 33705, 33960], [31920, 36680, 31920, 34776, 34776, 33705, 33960], [39060, 36680, 31920, 34776, 34776, 35490, 36000], [39060, 36680, 31920, 37632, 37632, 37275, 36000], [39060, 36680, 46200, 37632, 37632, 37275, 38040], [39060, 41440, 46200, 40488, 40488, 40845, 40080]], 24137569, 8817984000000000000000⟩, 5, 23088690595287, 23088707935894⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0035_checked :
    w150MassD7Chunk0035.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0036 : List MassRow := [
  ⟨⟨54000, [[6840, 6840, 6840, 6840, 6840, 7146, 7180], [6840, 6840, 6840, 6840, 7452, 7146, 7180], [7605, 7860, 6840, 6840, 7452, 7452, 7520], [7605, 7860, 8370, 6840, 7452, 7452, 7520], [8370, 7860, 8370, 6840, 8064, 8064, 7860], [8370, 7860, 8370, 9900, 8064, 8064, 8200], [8370, 8880, 8370, 9900, 8676, 8676, 8540]], 24137569, 5668704000000000000000⟩, 5, 35954747542320, 35954773016251⟩,
  ⟨⟨126000, [[15960, 16980, 15960, 17150, 15960, 15960, 15960], [17150, 16980, 15960, 17150, 15960, 15960, 17388], [17150, 16980, 17745, 17150, 15960, 15960, 17388], [17150, 16980, 17745, 17150, 19530, 15960, 17388], [19530, 19020, 19530, 18340, 19530, 15960, 18816], [19530, 19020, 19530, 19530, 19530, 23100, 18816], [19530, 20040, 19530, 19530, 19530, 23100, 20244]], 24137569, 5290790400000000000000⟩, 5, 38494570509755, 38494586502972⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0036_checked :
    w150MassD7Chunk0036.all (MassRow.check 7) = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0037 : List MassRow := [
  ⟨⟨252000, [[34300, 31920, 31920, 31920, 31920, 33705, 33960], [34300, 34300, 31920, 31920, 34776, 33705, 33960], [34300, 34300, 36680, 31920, 34776, 33705, 33960], [34300, 36680, 36680, 31920, 34776, 35490, 36000], [36680, 36680, 36680, 31920, 37632, 37275, 36000], [36680, 36680, 36680, 46200, 37632, 37275, 38040], [41440, 41440, 41440, 46200, 40488, 40845, 40080]], 24137569, 15872371200000000000000⟩, 5, 12812941883034, 12812944633702⟩,
  ⟨⟨126000, [[17150, 17388, 15960, 15960, 15960, 15960, 16980], [17150, 17388, 17150, 15960, 15960, 17388, 16980], [17150, 17388, 17150, 18340, 15960, 17388, 16980], [17150, 17388, 18340, 18340, 15960, 17388, 18000], [18340, 17388, 18340, 18340, 15960, 18816, 18000], [18340, 18816, 18340, 18340, 23100, 18816, 19020], [20720, 20244, 20720, 20720, 23100, 20244, 20040]], 24137569, 9920232000000000000000⟩, 5, 20482438372935, 20482443113574⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0037_checked :
    w150MassD7Chunk0037.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0038 : List MassRow := [
  ⟨⟨252000, [[31920, 31920, 31920, 31920, 31920, 33705, 33960], [31920, 34300, 31920, 31920, 34776, 33705, 33960], [31920, 34300, 36680, 31920, 34776, 33705, 33960], [39060, 36680, 36680, 31920, 34776, 35490, 36000], [39060, 36680, 36680, 31920, 37632, 37275, 36000], [39060, 36680, 36680, 46200, 37632, 37275, 38040], [39060, 41440, 41440, 46200, 40488, 40845, 40080]], 24137569, 5290790400000000000000⟩, 5, 38499672784619, 38499701685631⟩,
  ⟨⟨18000, [[2280, 2450, 2280, 2484, 2280, 2280, 2280], [2535, 2450, 2280, 2484, 2280, 2484, 2450], [2535, 2450, 2620, 2484, 2280, 2484, 2450], [2535, 2450, 2620, 2484, 2280, 2484, 2620], [2535, 2620, 2620, 2484, 2280, 2688, 2620], [2535, 2620, 2620, 2688, 3300, 2688, 2620], [3045, 2960, 2960, 2892, 3300, 2892, 2960]], 24137569, 5668704000000000000000⟩, 5, 35882200463008, 35882220200804⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0038_checked :
    w150MassD7Chunk0038.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0039 : List MassRow := [
  ⟨⟨50400, [[6741, 6384, 6384, 6384, 6384, 6860, 6792], [6741, 6860, 6384, 6384, 6384, 6860, 6792], [6741, 6860, 7098, 6384, 6384, 6860, 6792], [6741, 6860, 7098, 7812, 6384, 6860, 6792], [7812, 7812, 7812, 7812, 6384, 7336, 7608], [7812, 7812, 7812, 7812, 9240, 7812, 7608], [7812, 7812, 7812, 7812, 9240, 7812, 8016]], 24137569, 8465264640000000000000⟩, 5, 24064305769549, 24064313838893⟩,
  ⟨⟨151200, [[20376, 19152, 19152, 19152, 20104, 20223, 20376], [20376, 19152, 19152, 20580, 20104, 20223, 20376], [20376, 22008, 19152, 20580, 20104, 20223, 20376], [21600, 22008, 19152, 22008, 22008, 21294, 21600], [21600, 22008, 19152, 22008, 22008, 22365, 21600], [21600, 22008, 27720, 22008, 22008, 22365, 22824], [25272, 24864, 27720, 24864, 24864, 24507, 24048]], 24137569, 33331979520000000000000⟩, 5, 6105105005466, 6105106749488⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0039_checked :
    w150MassD7Chunk0039.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0040 : List MassRow := [
  ⟨⟨50400, [[6792, 6860, 6384, 6384, 6384, 6741, 6792], [6792, 6860, 6384, 6384, 6860, 6741, 6792], [6792, 6860, 7336, 6384, 6860, 6741, 6792], [7200, 6860, 7336, 6384, 7336, 7098, 7200], [7200, 7336, 7336, 6384, 7336, 7455, 7200], [7200, 7336, 7336, 9240, 7336, 7455, 7608], [8424, 8288, 8288, 9240, 8288, 8169, 8016]], 24137569, 22221319680000000000000⟩, 5, 9152632096651, 9152634835379⟩,
  ⟨⟨126000, [[16980, 17150, 17388, 15960, 15960, 15960, 16980], [16980, 17150, 17388, 15960, 15960, 17150, 16980], [16980, 17150, 17388, 18340, 15960, 17150, 16980], [18000, 17150, 17388, 18340, 15960, 18340, 18000], [18000, 18340, 17388, 18340, 15960, 18340, 18000], [18000, 18340, 18816, 18340, 23100, 18340, 19020], [21060, 20720, 20244, 20720, 23100, 20720, 20040]], 24137569, 13888324800000000000000⟩, 5, 14631731630639, 14631736056876⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0040_checked :
    w150MassD7Chunk0040.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0041 : List MassRow := [
  ⟨⟨151200, [[19152, 19152, 19152, 19152, 20104, 20223, 20376], [19152, 19152, 19152, 20580, 20104, 20223, 20376], [19152, 22008, 19152, 20580, 20104, 20223, 20376], [23436, 22008, 19152, 22008, 22008, 21294, 21600], [23436, 22008, 19152, 22008, 22008, 22365, 21600], [23436, 22008, 27720, 22008, 22008, 22365, 22824], [23436, 24864, 27720, 24864, 24864, 24507, 24048]], 24137569, 9523422720000000000000⟩, 5, 21394130835258, 21394145887636⟩,
  ⟨⟨126000, [[15960, 16980, 15960, 15960, 17150, 17388, 15960], [17745, 16980, 15960, 15960, 17150, 17388, 17150], [17745, 16980, 18340, 15960, 17150, 17388, 17150], [17745, 18000, 18340, 15960, 17150, 17388, 18340], [17745, 18000, 18340, 15960, 18340, 17388, 18340], [17745, 18000, 18340, 23100, 18340, 18816, 18340], [21315, 21060, 20720, 23100, 20720, 20244, 20720]], 24137569, 7936185600000000000000⟩, 5, 25632384010278, 25632395616032⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0041_checked :
    w150MassD7Chunk0041.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0042 : List MassRow := [
  ⟨⟨252000, [[33705, 31920, 31920, 31920, 33960, 34300, 34776], [33705, 31920, 31920, 35490, 33960, 34300, 34776], [35490, 36680, 31920, 35490, 33960, 34300, 34776], [35490, 36680, 31920, 35490, 36000, 34300, 34776], [35490, 36680, 31920, 35490, 36000, 36680, 34776], [35490, 36680, 46200, 35490, 36000, 36680, 37632], [42630, 41440, 46200, 42630, 42120, 41440, 40488]], 24137569, 10581580800000000000000⟩, 5, 19224695415589, 19224704119905⟩,
  ⟨⟨252000, [[34776, 31920, 31920, 33705, 33960, 34300, 34776], [34776, 31920, 35490, 33705, 33960, 34300, 34776], [34776, 31920, 35490, 35490, 33960, 34300, 34776], [34776, 31920, 35490, 35490, 36000, 34300, 34776], [34776, 31920, 35490, 35490, 36000, 36680, 34776], [34776, 46200, 35490, 35490, 36000, 36680, 37632], [43344, 46200, 42630, 42630, 42120, 41440, 40488]], 24137569, 17635968000000000000000⟩, 5, 11534587021776, 11534593586904⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0042_checked :
    w150MassD7Chunk0042.all (MassRow.check 7) = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0043 : List MassRow := [
  ⟨⟨252000, [[34300, 33960, 31920, 31920, 31920, 33348, 33705], [34300, 33960, 31920, 31920, 34776, 33348, 33705], [34300, 33960, 31920, 31920, 34776, 34776, 33705], [34300, 33960, 31920, 31920, 34776, 34776, 35490], [36680, 38040, 39060, 31920, 37632, 37632, 37275], [36680, 38040, 39060, 46200, 37632, 37632, 37275], [41440, 40080, 46200, 46200, 40488, 40488, 40845]], 24137569, 17635968000000000000000⟩, 5, 11597814834665, 11597816983128⟩,
  ⟨⟨252000, [[31920, 33960, 31920, 31920, 31920, 33348, 33705], [31920, 33960, 31920, 31920, 34776, 33348, 33705], [31920, 33960, 31920, 31920, 34776, 34776, 33705], [39060, 33960, 31920, 31920, 34776, 34776, 35490], [39060, 38040, 39060, 31920, 37632, 37632, 37275], [39060, 38040, 39060, 46200, 37632, 37632, 37275], [39060, 40080, 46200, 46200, 40488, 40488, 40845]], 24137569, 5878656000000000000000⟩, 5, 34838286815367, 34838301090886⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0043_checked :
    w150MassD7Chunk0043.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0044 : List MassRow := [
  ⟨⟨126000, [[15960, 16980, 15960, 15960, 15960, 15960, 16674], [15960, 16980, 15960, 15960, 15960, 17388, 16674], [17745, 16980, 15960, 15960, 15960, 17388, 17388], [17745, 16980, 19530, 15960, 15960, 17388, 17388], [19530, 19020, 19530, 19530, 15960, 18816, 18816], [19530, 19020, 19530, 19530, 23100, 18816, 18816], [19530, 20040, 19530, 23100, 23100, 20244, 20244]], 24137569, 2939328000000000000000⟩, 5, 69732249453470, 69732276934395⟩,
  ⟨⟨36000, [[4900, 4560, 4560, 4560, 4560, 4764, 4815], [4900, 4560, 4560, 4560, 4968, 4764, 4815], [4900, 5240, 4560, 4560, 4968, 4968, 4815], [4900, 5240, 4560, 4560, 4968, 4968, 5070], [5240, 5240, 5580, 4560, 5376, 5376, 5325], [5240, 5240, 5580, 6600, 5376, 5376, 5325], [5920, 5920, 6600, 6600, 5784, 5784, 5835]], 24137569, 7558272000000000000000⟩, 5, 27076209897959, 27076218286393⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0044_checked :
    w150MassD7Chunk0044.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0045 : List MassRow := [
  ⟨⟨36000, [[4560, 4560, 4560, 4560, 4560, 4764, 4815], [4560, 4560, 4560, 4560, 4968, 4764, 4815], [4560, 5240, 4560, 4560, 4968, 4968, 4815], [5580, 5240, 4560, 4560, 4968, 4968, 5070], [5580, 5240, 5580, 4560, 5376, 5376, 5325], [5580, 5240, 5580, 6600, 5376, 5376, 5325], [5580, 5920, 6600, 6600, 5784, 5784, 5835]], 24137569, 2519424000000000000000⟩, 5, 81344362781153, 81344421489318⟩,
  ⟨⟨18000, [[2280, 2280, 2280, 2280, 2280, 2280, 2382], [2280, 2280, 2280, 2280, 2280, 2484, 2382], [2535, 2620, 2280, 2280, 2280, 2484, 2484], [2535, 2620, 2790, 2280, 2280, 2484, 2484], [2790, 2620, 2790, 2790, 2280, 2688, 2688], [2790, 2620, 2790, 2790, 3300, 2688, 2688], [2790, 2960, 2790, 3300, 3300, 2892, 2892]], 24137569, 1259712000000000000000⟩, 5, 162836995035590, 162837107937422⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0045_checked :
    w150MassD7Chunk0045.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0046 : List MassRow := [
  ⟨⟨126000, [[15960, 15960, 16980, 15960, 15960, 15960, 15960], [17150, 15960, 16980, 15960, 15960, 15960, 17388], [17150, 17745, 16980, 15960, 15960, 15960, 17388], [17150, 17745, 16980, 19530, 15960, 15960, 17388], [19530, 19530, 19020, 19530, 19530, 15960, 18816], [19530, 19530, 19020, 19530, 19530, 23100, 18816], [19530, 19530, 20040, 19530, 23100, 23100, 20244]], 24137569, 1763596800000000000000⟩, 5, 116281758697272, 116281804498814⟩,
  ⟨⟨36000, [[4900, 4560, 4560, 4560, 4560, 4560, 4815], [4900, 4900, 4560, 4560, 4560, 4968, 4815], [4900, 4900, 5240, 4560, 4560, 4968, 4815], [4900, 5240, 5240, 4560, 4560, 4968, 5070], [5240, 5240, 5240, 5580, 4560, 5376, 5325], [5240, 5240, 5240, 5580, 6600, 5376, 5325], [5920, 5920, 5920, 6600, 6600, 5784, 5835]], 24137569, 4534963200000000000000⟩, 5, 45141533081040, 45141547061763⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0046_checked :
    w150MassD7Chunk0046.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0047 : List MassRow := [
  ⟨⟨36000, [[4560, 4560, 4560, 4560, 4560, 4560, 4815], [4560, 4900, 4560, 4560, 4560, 4968, 4815], [4560, 4900, 5240, 4560, 4560, 4968, 4815], [5580, 5240, 5240, 4560, 4560, 4968, 5070], [5580, 5240, 5240, 5580, 4560, 5376, 5325], [5580, 5240, 5240, 5580, 6600, 5376, 5325], [5580, 5920, 5920, 6600, 6600, 5784, 5835]], 24137569, 1511654400000000000000⟩, 5, 135629713372752, 135629811219693⟩,
  ⟨⟨18000, [[2280, 2280, 2450, 2280, 2280, 2280, 2280], [2535, 2280, 2450, 2280, 2280, 2484, 2450], [2535, 2620, 2450, 2280, 2280, 2484, 2450], [2535, 2620, 2450, 2280, 2280, 2484, 2620], [2535, 2620, 2620, 2790, 2280, 2688, 2620], [2535, 2620, 2620, 2790, 3300, 2688, 2620], [3045, 2960, 2960, 3300, 3300, 2892, 2960]], 24137569, 2267481600000000000000⟩, 5, 90325921780850, 90325988037192⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0047_checked :
    w150MassD7Chunk0047.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0048 : List MassRow := [
  ⟨⟨50400, [[6741, 6384, 6384, 6384, 6384, 6384, 6792], [6741, 6860, 6384, 6384, 6384, 6384, 6792], [6741, 6860, 7098, 6384, 6384, 6384, 6792], [6741, 6860, 7098, 7812, 6384, 6384, 6792], [7812, 7812, 7812, 7812, 7812, 6384, 7608], [7812, 7812, 7812, 7812, 7812, 9240, 7608], [7812, 7812, 7812, 7812, 9240, 9240, 8016]], 24137569, 2821754880000000000000⟩, 5, 72690539211079, 72690562295152⟩,
  ⟨⟨151200, [[20376, 19152, 19152, 19152, 19152, 20104, 20223], [20376, 19152, 19152, 19152, 20580, 20104, 20223], [20376, 22008, 19152, 19152, 20580, 20104, 20223], [21600, 22008, 19152, 19152, 22008, 22008, 21294], [21600, 22008, 23436, 19152, 22008, 22008, 22365], [21600, 22008, 23436, 27720, 22008, 22008, 22365], [25272, 24864, 27720, 27720, 24864, 24864, 24507]], 24137569, 9523422720000000000000⟩, 5, 21505977476377, 21505986041849⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0048_checked :
    w150MassD7Chunk0048.all (MassRow.check 7) = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0049 : List MassRow := [
  ⟨⟨50400, [[6792, 6860, 6384, 6384, 6384, 6384, 6741], [6792, 6860, 6384, 6384, 6384, 6860, 6741], [6792, 6860, 7336, 6384, 6384, 6860, 6741], [7200, 6860, 7336, 6384, 6384, 7336, 7098], [7200, 7336, 7336, 7812, 6384, 7336, 7455], [7200, 7336, 7336, 7812, 9240, 7336, 7455], [8424, 8288, 8288, 9240, 9240, 8288, 8169]], 24137569, 6348948480000000000000⟩, 5, 32243319240417, 32243332668075⟩,
  ⟨⟨21600, [[2736, 2736, 2736, 2736, 2736, 2872, 2889], [2736, 2736, 2736, 2736, 2940, 2872, 2889], [2736, 3144, 2736, 2736, 2940, 2872, 2889], [3348, 3144, 2736, 2736, 3144, 3144, 3042], [3348, 3144, 3348, 2736, 3144, 3144, 3195], [3348, 3144, 3348, 3960, 3144, 3144, 3195], [3348, 3552, 3960, 3960, 3552, 3552, 3501]], 24137569, 2720977920000000000000⟩, 5, 75363441318566, 75363492274027⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0049_checked :
    w150MassD7Chunk0049.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0050 : List MassRow := [
  ⟨⟨25200, [[3192, 3396, 3192, 3192, 3192, 3430, 3192], [3549, 3396, 3192, 3192, 3192, 3430, 3430], [3549, 3396, 3668, 3192, 3192, 3430, 3430], [3549, 3600, 3668, 3192, 3192, 3430, 3668], [3549, 3600, 3668, 3906, 3192, 3668, 3668], [3549, 3600, 3668, 3906, 4620, 3668, 3668], [4263, 4212, 4144, 4620, 4620, 4144, 4144]], 24137569, 3174474240000000000000⟩, 5, 64517106281692, 64517146635659⟩,
  ⟨⟨50400, [[6741, 6384, 6384, 6384, 6384, 6792, 6860], [6741, 6384, 6384, 7098, 6384, 6792, 6860], [7098, 7336, 6384, 7098, 6384, 6792, 6860], [7098, 7336, 6384, 7098, 6384, 7200, 6860], [7098, 7336, 7812, 7098, 6384, 7200, 7336], [7098, 7336, 7812, 7098, 9240, 7200, 7336], [8526, 8288, 9240, 8526, 9240, 8424, 8288]], 24137569, 4232632320000000000000⟩, 5, 48384785786828, 48384816052303⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0050_checked :
    w150MassD7Chunk0050.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0051 : List MassRow := [
  ⟨⟨252000, [[34776, 31920, 31920, 31920, 33705, 33960, 34300], [34776, 31920, 35490, 31920, 33705, 33960, 34300], [34776, 31920, 35490, 31920, 35490, 33960, 34300], [34776, 31920, 35490, 31920, 35490, 36000, 34300], [34776, 39060, 35490, 31920, 35490, 36000, 36680], [34776, 39060, 35490, 46200, 35490, 36000, 36680], [43344, 46200, 42630, 46200, 42630, 42120, 41440]], 24137569, 7054387200000000000000⟩, 5, 29026203746708, 29026226886393⟩,
  ⟨⟨7200, [[912, 912, 912, 912, 963, 912, 912], [912, 912, 912, 912, 963, 980, 912], [912, 912, 912, 912, 963, 980, 1014], [912, 1116, 912, 912, 963, 980, 1014], [1184, 1116, 912, 1116, 1116, 1116, 1116], [1184, 1116, 1320, 1116, 1116, 1116, 1116], [1184, 1116, 1320, 1320, 1116, 1116, 1116]], 24137569, 1209323520000000000000⟩, 5, 170593721687320, 170593830036587⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0051_checked :
    w150MassD7Chunk0051.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0052 : List MassRow := [
  ⟨⟨75600, [[10188, 9576, 9576, 9576, 9576, 9576, 10052], [10188, 9576, 9576, 9576, 9576, 10290, 10052], [10188, 11004, 9576, 9576, 9576, 10290, 10052], [10800, 11004, 11004, 9576, 9576, 11004, 11004], [10800, 11004, 11004, 9576, 11718, 11004, 11004], [10800, 11004, 11004, 13860, 11718, 11004, 11004], [12636, 12432, 13860, 13860, 13860, 12432, 12432]], 24137569, 3571283520000000000000⟩, 5, 57650469845956, 57650490566922⟩,
  ⟨⟨10800, [[1368, 1368, 1368, 1368, 1368, 1368, 1436], [1368, 1368, 1368, 1368, 1368, 1470, 1436], [1368, 1572, 1368, 1368, 1368, 1470, 1436], [1674, 1572, 1572, 1368, 1368, 1572, 1572], [1674, 1572, 1572, 1368, 1674, 1572, 1572], [1674, 1572, 1572, 1980, 1674, 1572, 1572], [1674, 1776, 1980, 1980, 1980, 1776, 1776]], 24137569, 1020366720000000000000⟩, 5, 202029534144788, 202029666794241⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0052_checked :
    w150MassD7Chunk0052.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0053 : List MassRow := [
  ⟨⟨25200, [[3192, 3192, 3192, 3192, 3192, 3396, 3192], [3549, 3192, 3192, 3192, 3192, 3396, 3430], [3549, 3668, 3192, 3192, 3192, 3396, 3430], [3549, 3668, 3668, 3192, 3192, 3600, 3668], [3549, 3668, 3668, 3192, 3906, 3600, 3668], [3549, 3668, 3668, 4620, 3906, 3600, 3668], [4263, 4144, 4620, 4620, 4620, 4212, 4144]], 24137569, 1587237120000000000000⟩, 5, 129731348659015, 129731426077806⟩,
  ⟨⟨50400, [[6741, 6384, 6384, 6384, 6384, 6384, 6792], [6741, 6384, 6384, 6384, 6384, 7098, 6792], [7098, 7336, 6384, 6384, 6384, 7098, 6792], [7098, 7336, 7336, 6384, 6384, 7098, 7200], [7098, 7336, 7336, 6384, 7812, 7098, 7200], [7098, 7336, 7336, 9240, 7812, 7098, 7200], [8526, 8288, 9240, 9240, 9240, 8526, 8424]], 24137569, 2116316160000000000000⟩, 5, 97284652709463, 97284710773557⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0053_checked :
    w150MassD7Chunk0053.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0054 : List MassRow := [
  ⟨⟨252000, [[34776, 31920, 31920, 31920, 31920, 33960, 33705], [34776, 31920, 31920, 31920, 35490, 33960, 33705], [34776, 31920, 31920, 31920, 35490, 33960, 35490], [34776, 36680, 31920, 31920, 35490, 36000, 35490], [34776, 36680, 31920, 39060, 35490, 36000, 35490], [34776, 36680, 46200, 39060, 35490, 36000, 35490], [43344, 46200, 46200, 46200, 42630, 42120, 42630]], 24137569, 3527193600000000000000⟩, 5, 58353662189163, 58353709451828⟩,
  ⟨⟨7200, [[912, 912, 912, 912, 912, 912, 963], [912, 912, 912, 912, 912, 1014, 963], [1048, 1014, 912, 912, 912, 1014, 1014], [1048, 1014, 912, 1048, 912, 1014, 1014], [1048, 1014, 912, 1048, 1116, 1014, 1014], [1048, 1014, 1320, 1048, 1116, 1014, 1014], [1184, 1320, 1320, 1320, 1320, 1218, 1218]], 24137569, 1209323520000000000000⟩, 5, 170985643539141, 170985741942725⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0054_checked :
    w150MassD7Chunk0054.all (MassRow.check 7) = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0055 : List MassRow := [
  ⟨⟨36000, [[4968, 4560, 4560, 4560, 4560, 4560, 4815], [4968, 4560, 4560, 4560, 4560, 5070, 4815], [4968, 5070, 4560, 4560, 4560, 5070, 5070], [4968, 5070, 4560, 5240, 4560, 5070, 5070], [4968, 5070, 4560, 5240, 5580, 5070, 5070], [4968, 5070, 6600, 5240, 5580, 5070, 5070], [6192, 6600, 6600, 6600, 6600, 6090, 6090]], 24137569, 2015539200000000000000⟩, 5, 102548447707113, 102548525324720⟩,
  ⟨⟨18000, [[2280, 2280, 2280, 2280, 2280, 2484, 2280], [2484, 2280, 2280, 2280, 2280, 2484, 2535], [2484, 2280, 2535, 2280, 2280, 2484, 2535], [2484, 2280, 2535, 2620, 2280, 2484, 2535], [2484, 2280, 2535, 2620, 2790, 2484, 2535], [2484, 3300, 2535, 2620, 2790, 2484, 2535], [3300, 3300, 3300, 3300, 3300, 3096, 3045]], 24137569, 1259712000000000000000⟩, 5, 164648240106612, 164648364294783⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0055_checked :
    w150MassD7Chunk0055.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0056 : List MassRow := [
  ⟨⟨18000, [[2450, 2280, 2280, 2280, 2280, 2280, 2484], [2450, 2280, 2484, 2280, 2280, 2280, 2484], [2450, 2280, 2484, 2535, 2280, 2280, 2484], [2450, 2280, 2484, 2535, 2620, 2280, 2484], [2450, 2280, 2484, 2535, 2620, 2790, 2484], [2450, 3300, 2484, 2535, 2620, 2790, 2484], [3300, 3300, 3300, 3300, 3300, 3300, 3096]], 24137569, 1889568000000000000000⟩, 5, 110071555567905, 110071654445754⟩,
  ⟨⟨18000, [[2280, 2280, 2440, 2280, 2280, 2280, 2280], [2280, 2280, 2440, 2472, 2280, 2280, 2280], [2280, 2280, 2440, 2472, 2520, 2280, 2280], [2280, 2280, 2440, 2472, 2520, 2600, 2280], [2280, 2280, 2440, 2472, 2520, 2600, 2760], [3300, 3240, 2440, 2472, 2520, 2600, 2760], [3300, 3360, 3360, 3360, 3360, 3360, 3360]], 1, 360406494140625⟩, 5, 24246103984474, 24246118997287⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0056_checked :
    w150MassD7Chunk0056.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0057 : List MassRow := [
  ⟨⟨18000, [[2280, 2450, 2440, 2280, 2280, 2280, 2280], [2280, 2450, 2440, 2472, 2280, 2280, 2280], [2280, 2450, 2440, 2472, 2520, 2280, 2280], [2280, 2450, 2440, 2472, 2520, 2600, 2280], [2280, 2450, 2440, 2472, 2520, 2600, 2760], [3300, 2450, 2440, 2472, 2520, 2600, 2760], [3300, 3300, 3360, 3360, 3360, 3360, 3360]], 17, 5766503906250000⟩, 5, 25585574024039, 25585590210747⟩,
  ⟨⟨18000, [[2280, 2450, 2280, 2280, 2280, 2280, 2280], [2280, 2450, 2484, 2472, 2280, 2280, 2280], [2280, 2450, 2484, 2472, 2520, 2280, 2280], [2280, 2450, 2484, 2472, 2520, 2600, 2280], [2280, 2450, 2484, 2472, 2520, 2600, 2760], [3300, 2450, 2484, 2472, 2520, 2600, 2760], [3300, 3300, 3300, 3360, 3360, 3360, 3360]], 289, 92264062500000000⟩, 5, 27175484060819, 27175499654648⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0057_checked :
    w150MassD7Chunk0057.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0058 : List MassRow := [
  ⟨⟨18000, [[2280, 2450, 2280, 2280, 2280, 2280, 2280], [2280, 2450, 2484, 2280, 2280, 2280, 2280], [2280, 2450, 2484, 2535, 2520, 2280, 2280], [2280, 2450, 2484, 2535, 2520, 2600, 2280], [2280, 2450, 2484, 2535, 2520, 2600, 2760], [3300, 2450, 2484, 2535, 2520, 2600, 2760], [3300, 3300, 3300, 3300, 3360, 3360, 3360]], 4913, 1476225000000000000⟩, 5, 28869549446608, 28869566465970⟩,
  ⟨⟨18000, [[2280, 2450, 2280, 2280, 2280, 2280, 2280], [2280, 2450, 2484, 2280, 2280, 2280, 2280], [2280, 2450, 2484, 2535, 2280, 2280, 2280], [2280, 2450, 2484, 2535, 2620, 2600, 2280], [2280, 2450, 2484, 2535, 2620, 2600, 2760], [3300, 2450, 2484, 2535, 2620, 2600, 2760], [3300, 3300, 3300, 3300, 3300, 3360, 3360]], 83521, 23619600000000000000⟩, 5, 30677910289190, 30677929176084⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0058_checked :
    w150MassD7Chunk0058.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0059 : List MassRow := [
  ⟨⟨18000, [[2280, 2450, 2280, 2280, 2280, 2280, 2280], [2280, 2450, 2484, 2280, 2280, 2280, 2280], [2280, 2450, 2484, 2535, 2280, 2280, 2280], [2280, 2450, 2484, 2535, 2620, 2280, 2280], [2280, 2450, 2484, 2535, 2620, 2790, 2760], [3300, 2450, 2484, 2535, 2620, 2790, 2760], [3300, 3300, 3300, 3300, 3300, 3300, 3360]], 1419857, 377913600000000000000⟩, 5, 32616257276003, 32616279503263⟩,
  ⟨⟨54000, [[6840, 6840, 7310, 6840, 6840, 6840, 6840], [6840, 6840, 7310, 7404, 6840, 6840, 6840], [6840, 6840, 7310, 7404, 7545, 6840, 6840], [6840, 6840, 7310, 7404, 7545, 7780, 6840], [6840, 6840, 7310, 7404, 7545, 7780, 8250], [9720, 9660, 7310, 7404, 7545, 7780, 8250], [10080, 10140, 10140, 10140, 10140, 10140, 10140]], 229345007, 275499014400000000000000⟩, 5, 7289880577783, 7289882984046⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0059_checked :
    w150MassD7Chunk0059.all (MassRow.check 7) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD7Chunk0060 : List MassRow := [
  ⟨⟨54000, [[6840, 7320, 7310, 6840, 6840, 6840, 6840], [6840, 7320, 7310, 7404, 6840, 6840, 6840], [6840, 7320, 7310, 7404, 7545, 6840, 6840], [6840, 7320, 7310, 7404, 7545, 7780, 6840], [6840, 7320, 7310, 7404, 7545, 7780, 8250], [9720, 7320, 7310, 7404, 7545, 7780, 8250], [10080, 10080, 10140, 10140, 10140, 10140, 10140]], 4879681, 5739562800000000000000⟩, 5, 7400912659851, 7400915115575⟩,
  ⟨⟨54000, [[6840, 7320, 6840, 6840, 6840, 6840, 6840], [6840, 7320, 7416, 7404, 6840, 6840, 6840], [6840, 7320, 7416, 7404, 7545, 6840, 6840], [6840, 7320, 7416, 7404, 7545, 7780, 6840], [6840, 7320, 7416, 7404, 7545, 7780, 8250], [9720, 7320, 7416, 7404, 7545, 7780, 8250], [10080, 10080, 10080, 10140, 10140, 10140, 10140]], 103823, 119574225000000000000⟩, 5, 7560099351667, 7560101880006⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD7Chunk0060_checked :
    w150MassD7Chunk0060.all (MassRow.check 7) = true := by decide +kernel

end Goldbach.DS7.Finite

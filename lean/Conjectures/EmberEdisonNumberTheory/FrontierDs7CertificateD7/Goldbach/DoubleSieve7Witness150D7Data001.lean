import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D7Data001 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0001Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8078, 8146, 8180, 8248, 8265, 8316, 8367], 16⟩, ⟨⟨0, 577692634⟩, ⟨0, 960000000⟩, ⟨0, 436154112⟩, ⟨910000322, 0⟩, ⟨477390788, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0001Chunk01_first : w150D7Samples0001Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0001Chunk01_second : w150D7Samples0001Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0001Chunk01_third : w150D7Samples0001Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0001Chunk01_fourth : w150D7Samples0001Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0001Chunk01_fifth : w150D7Samples0001Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0001Chunk02 : List (SampleRow 7) := [
  ⟨⟨![6962, 7030, 7064, 7132, 7353, 7404, 7455], 14⟩, ⟨⟨0, 552846480⟩, ⟨0, 912000000⟩, ⟨0, 409179752⟩, ⟨896666988, 0⟩, ⟨454597200, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0001Chunk02_first : w150D7Samples0001Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0001Chunk02_second : w150D7Samples0001Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0001Chunk02_third : w150D7Samples0001Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0001Chunk02_fourth : w150D7Samples0001Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0001Chunk02_fifth : w150D7Samples0001Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0001 : List (SampleRow 7) :=
  w150D7Samples0001Chunk01 ++ w150D7Samples0001Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0001_first {row : SampleRow 7} (h : row ∈ w150D7Samples0001) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0001.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0001, List.all_append, Bool.and_self,
      w150D7Samples0001Chunk01_first, w150D7Samples0001Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0001_second {row : SampleRow 7} (h : row ∈ w150D7Samples0001) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0001.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0001, List.all_append, Bool.and_self,
      w150D7Samples0001Chunk01_second, w150D7Samples0001Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0001_third {row : SampleRow 7} (h : row ∈ w150D7Samples0001) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0001.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0001, List.all_append, Bool.and_self,
      w150D7Samples0001Chunk01_third, w150D7Samples0001Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0001_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0001) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0001.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0001, List.all_append, Bool.and_self,
      w150D7Samples0001Chunk01_fourth, w150D7Samples0001Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0001_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0001) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0001.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0001, List.all_append, Bool.and_self,
      w150D7Samples0001Chunk01_fifth, w150D7Samples0001Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0002Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8939, 9007, 9041, 9211, 9415, 9568, 9619], 18⟩, ⟨⟨0, 528000326⟩, ⟨0, 864000000⟩, ⟨0, 382205392⟩, ⟨883333654, 0⟩, ⟨431803612, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0002Chunk01_first : w150D7Samples0002Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0002Chunk01_second : w150D7Samples0002Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0002Chunk01_third : w150D7Samples0002Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0002Chunk01_fourth : w150D7Samples0002Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0002Chunk01_fifth : w150D7Samples0002Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0002Chunk02 : List (SampleRow 7) := [
  ⟨⟨![8415, 8483, 8517, 8721, 8925, 9027, 9112], 17⟩, ⟨⟨0, 503154172⟩, ⟨0, 816000000⟩, ⟨0, 355231032⟩, ⟨870000320, 0⟩, ⟨409010024, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0002Chunk02_first : w150D7Samples0002Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0002Chunk02_second : w150D7Samples0002Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0002Chunk02_third : w150D7Samples0002Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0002Chunk02_fourth : w150D7Samples0002Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0002Chunk02_fifth : w150D7Samples0002Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0002 : List (SampleRow 7) :=
  w150D7Samples0002Chunk01 ++ w150D7Samples0002Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0002_first {row : SampleRow 7} (h : row ∈ w150D7Samples0002) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0002.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0002, List.all_append, Bool.and_self,
      w150D7Samples0002Chunk01_first, w150D7Samples0002Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0002_second {row : SampleRow 7} (h : row ∈ w150D7Samples0002) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0002.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0002, List.all_append, Bool.and_self,
      w150D7Samples0002Chunk01_second, w150D7Samples0002Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0002_third {row : SampleRow 7} (h : row ∈ w150D7Samples0002) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0002.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0002, List.all_append, Bool.and_self,
      w150D7Samples0002Chunk01_third, w150D7Samples0002Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0002_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0002) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0002.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0002, List.all_append, Bool.and_self,
      w150D7Samples0002Chunk01_fourth, w150D7Samples0002Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0002_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0002) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0002.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0002, List.all_append, Bool.and_self,
      w150D7Samples0002Chunk01_fifth, w150D7Samples0002Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0003Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8364, 8432, 8466, 8772, 8976, 9078, 9112], 17⟩, ⟨⟨0, 478308018⟩, ⟨0, 768000000⟩, ⟨0, 328256672⟩, ⟨856666986, 0⟩, ⟨386216436, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0003Chunk01_first : w150D7Samples0003Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0003Chunk01_second : w150D7Samples0003Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0003Chunk01_third : w150D7Samples0003Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0003Chunk01_fourth : w150D7Samples0003Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0003Chunk01_fifth : w150D7Samples0003Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0003Chunk02 : List (SampleRow 7) := [
  ⟨⟨![10831, 10899, 11137, 11239, 11443, 11800, 11851], 22⟩, ⟨⟨0, 503154172⟩, ⟨0, 816000000⟩, ⟨0, 355231032⟩, ⟨870000320, 0⟩, ⟨409010024, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0003Chunk02_first : w150D7Samples0003Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0003Chunk02_second : w150D7Samples0003Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0003Chunk02_third : w150D7Samples0003Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0003Chunk02_fourth : w150D7Samples0003Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0003Chunk02_fifth : w150D7Samples0003Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0003 : List (SampleRow 7) :=
  w150D7Samples0003Chunk01 ++ w150D7Samples0003Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0003_first {row : SampleRow 7} (h : row ∈ w150D7Samples0003) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0003.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0003, List.all_append, Bool.and_self,
      w150D7Samples0003Chunk01_first, w150D7Samples0003Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0003_second {row : SampleRow 7} (h : row ∈ w150D7Samples0003) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0003.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0003, List.all_append, Bool.and_self,
      w150D7Samples0003Chunk01_second, w150D7Samples0003Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0003_third {row : SampleRow 7} (h : row ∈ w150D7Samples0003) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0003.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0003, List.all_append, Bool.and_self,
      w150D7Samples0003Chunk01_third, w150D7Samples0003Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0003_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0003) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0003.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0003, List.all_append, Bool.and_self,
      w150D7Samples0003Chunk01_fourth, w150D7Samples0003Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0003_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0003) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0003.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0003, List.all_append, Bool.and_self,
      w150D7Samples0003Chunk01_fifth, w150D7Samples0003Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0004Chunk01 : List (SampleRow 7) := [
  ⟨⟨![10307, 10375, 10613, 10749, 10953, 11259, 11344], 21⟩, ⟨⟨0, 478308018⟩, ⟨0, 768000000⟩, ⟨0, 328256672⟩, ⟨856666986, 0⟩, ⟨386216436, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0004Chunk01_first : w150D7Samples0004Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0004Chunk01_second : w150D7Samples0004Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0004Chunk01_third : w150D7Samples0004Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0004Chunk01_fourth : w150D7Samples0004Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0004Chunk01_fifth : w150D7Samples0004Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0004Chunk02 : List (SampleRow 7) := [
  ⟨⟨![10256, 10324, 10562, 10800, 11004, 11310, 11344], 21⟩, ⟨⟨0, 453461864⟩, ⟨0, 720000000⟩, ⟨0, 301282312⟩, ⟨843333652, 0⟩, ⟨363422848, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0004Chunk02_first : w150D7Samples0004Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0004Chunk02_second : w150D7Samples0004Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0004Chunk02_third : w150D7Samples0004Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0004Chunk02_fourth : w150D7Samples0004Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0004Chunk02_fifth : w150D7Samples0004Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0004 : List (SampleRow 7) :=
  w150D7Samples0004Chunk01 ++ w150D7Samples0004Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0004_first {row : SampleRow 7} (h : row ∈ w150D7Samples0004) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0004.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0004, List.all_append, Bool.and_self,
      w150D7Samples0004Chunk01_first, w150D7Samples0004Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0004_second {row : SampleRow 7} (h : row ∈ w150D7Samples0004) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0004.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0004, List.all_append, Bool.and_self,
      w150D7Samples0004Chunk01_second, w150D7Samples0004Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0004_third {row : SampleRow 7} (h : row ∈ w150D7Samples0004) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0004.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0004, List.all_append, Bool.and_self,
      w150D7Samples0004Chunk01_third, w150D7Samples0004Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0004_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0004) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0004.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0004, List.all_append, Bool.and_self,
      w150D7Samples0004Chunk01_fourth, w150D7Samples0004Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0004_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0004) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0004.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0004, List.all_append, Bool.and_self,
      w150D7Samples0004Chunk01_fifth, w150D7Samples0004Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0005Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8786, 8854, 9143, 9177, 9432, 9636, 9772], 18⟩, ⟨⟨0, 453461864⟩, ⟨0, 720000000⟩, ⟨0, 301282312⟩, ⟨843333652, 0⟩, ⟨363422848, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0005Chunk01_first : w150D7Samples0005Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0005Chunk01_second : w150D7Samples0005Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0005Chunk01_third : w150D7Samples0005Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0005Chunk01_fourth : w150D7Samples0005Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0005Chunk01_fifth : w150D7Samples0005Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0005Chunk02 : List (SampleRow 7) := [
  ⟨⟨![8735, 8803, 9092, 9228, 9483, 9687, 9772], 18⟩, ⟨⟨0, 428615710⟩, ⟨0, 672000000⟩, ⟨0, 274307952⟩, ⟨830000318, 0⟩, ⟨340629260, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0005Chunk02_first : w150D7Samples0005Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0005Chunk02_second : w150D7Samples0005Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0005Chunk02_third : w150D7Samples0005Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0005Chunk02_fourth : w150D7Samples0005Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0005Chunk02_fifth : w150D7Samples0005Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0005 : List (SampleRow 7) :=
  w150D7Samples0005Chunk01 ++ w150D7Samples0005Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0005_first {row : SampleRow 7} (h : row ∈ w150D7Samples0005) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0005.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0005, List.all_append, Bool.and_self,
      w150D7Samples0005Chunk01_first, w150D7Samples0005Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0005_second {row : SampleRow 7} (h : row ∈ w150D7Samples0005) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0005.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0005, List.all_append, Bool.and_self,
      w150D7Samples0005Chunk01_second, w150D7Samples0005Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0005_third {row : SampleRow 7} (h : row ∈ w150D7Samples0005) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0005.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0005, List.all_append, Bool.and_self,
      w150D7Samples0005Chunk01_third, w150D7Samples0005Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0005_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0005) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0005.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0005, List.all_append, Bool.and_self,
      w150D7Samples0005Chunk01_fourth, w150D7Samples0005Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0005_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0005) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0005.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0005, List.all_append, Bool.and_self,
      w150D7Samples0005Chunk01_fifth, w150D7Samples0005Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0006Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8701, 8769, 9109, 9211, 9517, 9721, 9772], 18⟩, ⟨⟨0, 403769556⟩, ⟨0, 624000000⟩, ⟨0, 247333592⟩, ⟨816666984, 0⟩, ⟨317835672, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0006Chunk01_first : w150D7Samples0006Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0006Chunk01_second : w150D7Samples0006Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0006Chunk01_third : w150D7Samples0006Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0006Chunk01_fourth : w150D7Samples0006Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0006Chunk01_fifth : w150D7Samples0006Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0006Chunk02 : List (SampleRow 7) := [
  ⟨⟨![6758, 6826, 7183, 7217, 7268, 7472, 7676], 14⟩, ⟨⟨0, 428615710⟩, ⟨0, 672000000⟩, ⟨0, 274307952⟩, ⟨830000318, 0⟩, ⟨340629260, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0006Chunk02_first : w150D7Samples0006Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0006Chunk02_second : w150D7Samples0006Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0006Chunk02_third : w150D7Samples0006Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0006Chunk02_fourth : w150D7Samples0006Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0006Chunk02_fifth : w150D7Samples0006Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0006 : List (SampleRow 7) :=
  w150D7Samples0006Chunk01 ++ w150D7Samples0006Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0006_first {row : SampleRow 7} (h : row ∈ w150D7Samples0006) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0006.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0006, List.all_append, Bool.and_self,
      w150D7Samples0006Chunk01_first, w150D7Samples0006Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0006_second {row : SampleRow 7} (h : row ∈ w150D7Samples0006) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0006.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0006, List.all_append, Bool.and_self,
      w150D7Samples0006Chunk01_second, w150D7Samples0006Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0006_third {row : SampleRow 7} (h : row ∈ w150D7Samples0006) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0006.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0006, List.all_append, Bool.and_self,
      w150D7Samples0006Chunk01_third, w150D7Samples0006Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0006_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0006) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0006.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0006, List.all_append, Bool.and_self,
      w150D7Samples0006Chunk01_fourth, w150D7Samples0006Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0006_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0006) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0006.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0006, List.all_append, Bool.and_self,
      w150D7Samples0006Chunk01_fifth, w150D7Samples0006Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0007Chunk01 : List (SampleRow 7) := [
  ⟨⟨![6707, 6775, 7132, 7268, 7319, 7523, 7676], 14⟩, ⟨⟨0, 403769556⟩, ⟨0, 624000000⟩, ⟨0, 247333592⟩, ⟨816666984, 0⟩, ⟨317835672, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0007Chunk01_first : w150D7Samples0007Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0007Chunk01_second : w150D7Samples0007Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0007Chunk01_third : w150D7Samples0007Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0007Chunk01_fourth : w150D7Samples0007Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0007Chunk01_fifth : w150D7Samples0007Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0007Chunk02 : List (SampleRow 7) := [
  ⟨⟨![6673, 6741, 7149, 7251, 7353, 7557, 7676], 14⟩, ⟨⟨0, 378923402⟩, ⟨0, 576000000⟩, ⟨0, 220359232⟩, ⟨803333650, 0⟩, ⟨295042084, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0007Chunk02_first : w150D7Samples0007Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0007Chunk02_second : w150D7Samples0007Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0007Chunk02_third : w150D7Samples0007Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0007Chunk02_fourth : w150D7Samples0007Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0007Chunk02_fifth : w150D7Samples0007Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0007 : List (SampleRow 7) :=
  w150D7Samples0007Chunk01 ++ w150D7Samples0007Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0007_first {row : SampleRow 7} (h : row ∈ w150D7Samples0007) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0007.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0007, List.all_append, Bool.and_self,
      w150D7Samples0007Chunk01_first, w150D7Samples0007Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0007_second {row : SampleRow 7} (h : row ∈ w150D7Samples0007) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0007.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0007, List.all_append, Bool.and_self,
      w150D7Samples0007Chunk01_second, w150D7Samples0007Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0007_third {row : SampleRow 7} (h : row ∈ w150D7Samples0007) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0007.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0007, List.all_append, Bool.and_self,
      w150D7Samples0007Chunk01_third, w150D7Samples0007Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0007_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0007) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0007.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0007, List.all_append, Bool.and_self,
      w150D7Samples0007Chunk01_fourth, w150D7Samples0007Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0007_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0007) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0007.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0007, List.all_append, Bool.and_self,
      w150D7Samples0007Chunk01_fifth, w150D7Samples0007Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0008Chunk01 : List (SampleRow 7) := [
  ⟨⟨![6166, 6234, 6659, 6761, 6812, 7050, 7118], 13⟩, ⟨⟨0, 354077248⟩, ⟨0, 528000000⟩, ⟨0, 193384872⟩, ⟨790000316, 0⟩, ⟨272248496, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0008Chunk01_first : w150D7Samples0008Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0008Chunk01_second : w150D7Samples0008Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0008Chunk01_third : w150D7Samples0008Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0008Chunk01_fourth : w150D7Samples0008Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0008Chunk01_fifth : w150D7Samples0008Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0008Chunk02 : List (SampleRow 7) := [
  ⟨⟨![5050, 5118, 5747, 5849, 5900, 5934, 6002], 11⟩, ⟨⟨0, 329231094⟩, ⟨0, 480000000⟩, ⟨0, 166410512⟩, ⟨776666982, 0⟩, ⟨249454908, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0008Chunk02_first : w150D7Samples0008Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0008Chunk02_second : w150D7Samples0008Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0008Chunk02_third : w150D7Samples0008Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0008Chunk02_fourth : w150D7Samples0008Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0008Chunk02_fifth : w150D7Samples0008Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0008 : List (SampleRow 7) :=
  w150D7Samples0008Chunk01 ++ w150D7Samples0008Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0008_first {row : SampleRow 7} (h : row ∈ w150D7Samples0008) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0008.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0008, List.all_append, Bool.and_self,
      w150D7Samples0008Chunk01_first, w150D7Samples0008Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0008_second {row : SampleRow 7} (h : row ∈ w150D7Samples0008) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0008.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0008, List.all_append, Bool.and_self,
      w150D7Samples0008Chunk01_second, w150D7Samples0008Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0008_third {row : SampleRow 7} (h : row ∈ w150D7Samples0008) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0008.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0008, List.all_append, Bool.and_self,
      w150D7Samples0008Chunk01_third, w150D7Samples0008Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0008_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0008) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0008.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0008, List.all_append, Bool.and_self,
      w150D7Samples0008Chunk01_fourth, w150D7Samples0008Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0008_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0008) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0008.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0008, List.all_append, Bool.and_self,
      w150D7Samples0008Chunk01_fifth, w150D7Samples0008Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0009Chunk01 : List (SampleRow 7) := [
  ⟨⟨![10797, 10916, 11120, 11222, 11426, 11834, 11885], 22⟩, ⟨⟨0, 478308018⟩, ⟨0, 768000000⟩, ⟨0, 328256672⟩, ⟨856666986, 0⟩, ⟨386216436, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0009Chunk01_first : w150D7Samples0009Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0009Chunk01_second : w150D7Samples0009Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0009Chunk01_third : w150D7Samples0009Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0009Chunk01_fourth : w150D7Samples0009Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0009Chunk01_fifth : w150D7Samples0009Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0009Chunk02 : List (SampleRow 7) := [
  ⟨⟨![10273, 10392, 10596, 10732, 10936, 11293, 11378], 21⟩, ⟨⟨0, 453461864⟩, ⟨0, 720000000⟩, ⟨0, 301282312⟩, ⟨843333652, 0⟩, ⟨363422848, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0009Chunk02_first : w150D7Samples0009Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0009Chunk02_second : w150D7Samples0009Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0009Chunk02_third : w150D7Samples0009Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0009Chunk02_fourth : w150D7Samples0009Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0009Chunk02_fifth : w150D7Samples0009Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0009 : List (SampleRow 7) :=
  w150D7Samples0009Chunk01 ++ w150D7Samples0009Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0009_first {row : SampleRow 7} (h : row ∈ w150D7Samples0009) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0009.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0009, List.all_append, Bool.and_self,
      w150D7Samples0009Chunk01_first, w150D7Samples0009Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0009_second {row : SampleRow 7} (h : row ∈ w150D7Samples0009) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0009.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0009, List.all_append, Bool.and_self,
      w150D7Samples0009Chunk01_second, w150D7Samples0009Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0009_third {row : SampleRow 7} (h : row ∈ w150D7Samples0009) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0009.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0009, List.all_append, Bool.and_self,
      w150D7Samples0009Chunk01_third, w150D7Samples0009Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0009_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0009) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0009.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0009, List.all_append, Bool.and_self,
      w150D7Samples0009Chunk01_fourth, w150D7Samples0009Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0009_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0009) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0009.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0009, List.all_append, Bool.and_self,
      w150D7Samples0009Chunk01_fifth, w150D7Samples0009Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0010Chunk01 : List (SampleRow 7) := [
  ⟨⟨![10222, 10341, 10545, 10783, 10987, 11344, 11378], 21⟩, ⟨⟨0, 428615710⟩, ⟨0, 672000000⟩, ⟨0, 274307952⟩, ⟨830000318, 0⟩, ⟨340629260, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0010Chunk01_first : w150D7Samples0010Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0010Chunk01_second : w150D7Samples0010Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0010Chunk01_third : w150D7Samples0010Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0010Chunk01_fourth : w150D7Samples0010Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0010Chunk01_fifth : w150D7Samples0010Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0010Chunk02 : List (SampleRow 7) := [
  ⟨⟨![8752, 8871, 9126, 9160, 9415, 9670, 9806], 18⟩, ⟨⟨0, 428615710⟩, ⟨0, 672000000⟩, ⟨0, 274307952⟩, ⟨830000318, 0⟩, ⟨340629260, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0010Chunk02_first : w150D7Samples0010Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0010Chunk02_second : w150D7Samples0010Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0010Chunk02_third : w150D7Samples0010Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0010Chunk02_fourth : w150D7Samples0010Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0010Chunk02_fifth : w150D7Samples0010Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0010 : List (SampleRow 7) :=
  w150D7Samples0010Chunk01 ++ w150D7Samples0010Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0010_first {row : SampleRow 7} (h : row ∈ w150D7Samples0010) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0010.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0010, List.all_append, Bool.and_self,
      w150D7Samples0010Chunk01_first, w150D7Samples0010Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0010_second {row : SampleRow 7} (h : row ∈ w150D7Samples0010) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0010.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0010, List.all_append, Bool.and_self,
      w150D7Samples0010Chunk01_second, w150D7Samples0010Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0010_third {row : SampleRow 7} (h : row ∈ w150D7Samples0010) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0010.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0010, List.all_append, Bool.and_self,
      w150D7Samples0010Chunk01_third, w150D7Samples0010Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0010_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0010) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0010.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0010, List.all_append, Bool.and_self,
      w150D7Samples0010Chunk01_fourth, w150D7Samples0010Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0010_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0010) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0010.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0010, List.all_append, Bool.and_self,
      w150D7Samples0010Chunk01_fifth, w150D7Samples0010Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0011Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8701, 8820, 9075, 9211, 9466, 9721, 9806], 18⟩, ⟨⟨0, 403769556⟩, ⟨0, 624000000⟩, ⟨0, 247333592⟩, ⟨816666984, 0⟩, ⟨317835672, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0011Chunk01_first : w150D7Samples0011Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0011Chunk01_second : w150D7Samples0011Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0011Chunk01_third : w150D7Samples0011Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0011Chunk01_fourth : w150D7Samples0011Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0011Chunk01_fifth : w150D7Samples0011Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0011Chunk02 : List (SampleRow 7) := [
  ⟨⟨![8667, 8786, 9092, 9194, 9500, 9755, 9806], 18⟩, ⟨⟨0, 378923402⟩, ⟨0, 576000000⟩, ⟨0, 220359232⟩, ⟨803333650, 0⟩, ⟨295042084, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0011Chunk02_first : w150D7Samples0011Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0011Chunk02_second : w150D7Samples0011Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0011Chunk02_third : w150D7Samples0011Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0011Chunk02_fourth : w150D7Samples0011Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0011Chunk02_fifth : w150D7Samples0011Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0011 : List (SampleRow 7) :=
  w150D7Samples0011Chunk01 ++ w150D7Samples0011Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0011_first {row : SampleRow 7} (h : row ∈ w150D7Samples0011) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0011.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0011, List.all_append, Bool.and_self,
      w150D7Samples0011Chunk01_first, w150D7Samples0011Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0011_second {row : SampleRow 7} (h : row ∈ w150D7Samples0011) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0011.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0011, List.all_append, Bool.and_self,
      w150D7Samples0011Chunk01_second, w150D7Samples0011Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0011_third {row : SampleRow 7} (h : row ∈ w150D7Samples0011) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0011.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0011, List.all_append, Bool.and_self,
      w150D7Samples0011Chunk01_third, w150D7Samples0011Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0011_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0011) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0011.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0011, List.all_append, Bool.and_self,
      w150D7Samples0011Chunk01_fourth, w150D7Samples0011Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0011_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0011) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0011.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0011, List.all_append, Bool.and_self,
      w150D7Samples0011Chunk01_fifth, w150D7Samples0011Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0012Chunk01 : List (SampleRow 7) := [
  ⟨⟨![6724, 6843, 7166, 7200, 7251, 7506, 7710], 14⟩, ⟨⟨0, 403769556⟩, ⟨0, 624000000⟩, ⟨0, 247333592⟩, ⟨816666984, 0⟩, ⟨317835672, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0012Chunk01_first : w150D7Samples0012Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0012Chunk01_second : w150D7Samples0012Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0012Chunk01_third : w150D7Samples0012Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0012Chunk01_fourth : w150D7Samples0012Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0012Chunk01_fifth : w150D7Samples0012Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0012Chunk02 : List (SampleRow 7) := [
  ⟨⟨![6673, 6792, 7115, 7251, 7302, 7557, 7710], 14⟩, ⟨⟨0, 378923402⟩, ⟨0, 576000000⟩, ⟨0, 220359232⟩, ⟨803333650, 0⟩, ⟨295042084, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0012Chunk02_first : w150D7Samples0012Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0012Chunk02_second : w150D7Samples0012Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0012Chunk02_third : w150D7Samples0012Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0012Chunk02_fourth : w150D7Samples0012Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0012Chunk02_fifth : w150D7Samples0012Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0012 : List (SampleRow 7) :=
  w150D7Samples0012Chunk01 ++ w150D7Samples0012Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0012_first {row : SampleRow 7} (h : row ∈ w150D7Samples0012) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0012.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0012, List.all_append, Bool.and_self,
      w150D7Samples0012Chunk01_first, w150D7Samples0012Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0012_second {row : SampleRow 7} (h : row ∈ w150D7Samples0012) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0012.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0012, List.all_append, Bool.and_self,
      w150D7Samples0012Chunk01_second, w150D7Samples0012Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0012_third {row : SampleRow 7} (h : row ∈ w150D7Samples0012) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0012.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0012, List.all_append, Bool.and_self,
      w150D7Samples0012Chunk01_third, w150D7Samples0012Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0012_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0012) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0012.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0012, List.all_append, Bool.and_self,
      w150D7Samples0012Chunk01_fourth, w150D7Samples0012Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0012_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0012) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0012.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0012, List.all_append, Bool.and_self,
      w150D7Samples0012Chunk01_fifth, w150D7Samples0012Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0013Chunk01 : List (SampleRow 7) := [
  ⟨⟨![6639, 6758, 7132, 7234, 7336, 7591, 7710], 14⟩, ⟨⟨0, 354077248⟩, ⟨0, 528000000⟩, ⟨0, 193384872⟩, ⟨790000316, 0⟩, ⟨272248496, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0013Chunk01_first : w150D7Samples0013Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0013Chunk01_second : w150D7Samples0013Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0013Chunk01_third : w150D7Samples0013Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0013Chunk01_fourth : w150D7Samples0013Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0013Chunk01_fifth : w150D7Samples0013Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0013Chunk02 : List (SampleRow 7) := [
  ⟨⟨![6132, 6251, 6642, 6744, 6795, 7084, 7152], 13⟩, ⟨⟨0, 329231094⟩, ⟨0, 480000000⟩, ⟨0, 166410512⟩, ⟨776666982, 0⟩, ⟨249454908, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0013Chunk02_first : w150D7Samples0013Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0013Chunk02_second : w150D7Samples0013Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0013Chunk02_third : w150D7Samples0013Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0013Chunk02_fourth : w150D7Samples0013Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0013Chunk02_fifth : w150D7Samples0013Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0013 : List (SampleRow 7) :=
  w150D7Samples0013Chunk01 ++ w150D7Samples0013Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0013_first {row : SampleRow 7} (h : row ∈ w150D7Samples0013) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0013.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0013, List.all_append, Bool.and_self,
      w150D7Samples0013Chunk01_first, w150D7Samples0013Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0013_second {row : SampleRow 7} (h : row ∈ w150D7Samples0013) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0013.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0013, List.all_append, Bool.and_self,
      w150D7Samples0013Chunk01_second, w150D7Samples0013Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0013_third {row : SampleRow 7} (h : row ∈ w150D7Samples0013) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0013.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0013, List.all_append, Bool.and_self,
      w150D7Samples0013Chunk01_third, w150D7Samples0013Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0013_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0013) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0013.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0013, List.all_append, Bool.and_self,
      w150D7Samples0013Chunk01_fourth, w150D7Samples0013Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0013_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0013) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0013.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0013, List.all_append, Bool.and_self,
      w150D7Samples0013Chunk01_fifth, w150D7Samples0013Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0014Chunk01 : List (SampleRow 7) := [
  ⟨⟨![7636, 7959, 8010, 8044, 8503, 8554, 8894], 16⟩, ⟨⟨0, 403769556⟩, ⟨0, 624000000⟩, ⟨0, 247333592⟩, ⟨816666984, 0⟩, ⟨317835672, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0014Chunk01_first : w150D7Samples0014Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0014Chunk01_second : w150D7Samples0014Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0014Chunk01_third : w150D7Samples0014Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0014Chunk01_fourth : w150D7Samples0014Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0014Chunk01_fifth : w150D7Samples0014Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0014Chunk02 : List (SampleRow 7) := [
  ⟨⟨![7585, 7908, 7959, 8095, 8554, 8605, 8894], 16⟩, ⟨⟨0, 378923402⟩, ⟨0, 576000000⟩, ⟨0, 220359232⟩, ⟨803333650, 0⟩, ⟨295042084, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0014Chunk02_first : w150D7Samples0014Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0014Chunk02_second : w150D7Samples0014Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0014Chunk02_third : w150D7Samples0014Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0014Chunk02_fourth : w150D7Samples0014Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0014Chunk02_fifth : w150D7Samples0014Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0014 : List (SampleRow 7) :=
  w150D7Samples0014Chunk01 ++ w150D7Samples0014Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0014_first {row : SampleRow 7} (h : row ∈ w150D7Samples0014) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0014.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0014, List.all_append, Bool.and_self,
      w150D7Samples0014Chunk01_first, w150D7Samples0014Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0014_second {row : SampleRow 7} (h : row ∈ w150D7Samples0014) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0014.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0014, List.all_append, Bool.and_self,
      w150D7Samples0014Chunk01_second, w150D7Samples0014Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0014_third {row : SampleRow 7} (h : row ∈ w150D7Samples0014) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0014.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0014, List.all_append, Bool.and_self,
      w150D7Samples0014Chunk01_third, w150D7Samples0014Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0014_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0014) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0014.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0014, List.all_append, Bool.and_self,
      w150D7Samples0014Chunk01_fourth, w150D7Samples0014Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0014_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0014) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0014.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0014, List.all_append, Bool.and_self,
      w150D7Samples0014Chunk01_fifth, w150D7Samples0014Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0015Chunk01 : List (SampleRow 7) := [
  ⟨⟨![7551, 7874, 7976, 8078, 8588, 8639, 8894], 16⟩, ⟨⟨0, 354077248⟩, ⟨0, 528000000⟩, ⟨0, 193384872⟩, ⟨790000316, 0⟩, ⟨272248496, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0015Chunk01_first : w150D7Samples0015Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0015Chunk01_second : w150D7Samples0015Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0015Chunk01_third : w150D7Samples0015Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0015Chunk01_fourth : w150D7Samples0015Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0015Chunk01_fifth : w150D7Samples0015Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0015Chunk02 : List (SampleRow 7) := [
  ⟨⟨![5608, 5931, 6050, 6084, 6339, 6390, 6798], 12⟩, ⟨⟨0, 378923402⟩, ⟨0, 576000000⟩, ⟨0, 220359232⟩, ⟨803333650, 0⟩, ⟨295042084, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0015Chunk02_first : w150D7Samples0015Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0015Chunk02_second : w150D7Samples0015Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0015Chunk02_third : w150D7Samples0015Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0015Chunk02_fourth : w150D7Samples0015Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0015Chunk02_fifth : w150D7Samples0015Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0015 : List (SampleRow 7) :=
  w150D7Samples0015Chunk01 ++ w150D7Samples0015Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0015_first {row : SampleRow 7} (h : row ∈ w150D7Samples0015) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0015.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0015, List.all_append, Bool.and_self,
      w150D7Samples0015Chunk01_first, w150D7Samples0015Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0015_second {row : SampleRow 7} (h : row ∈ w150D7Samples0015) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0015.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0015, List.all_append, Bool.and_self,
      w150D7Samples0015Chunk01_second, w150D7Samples0015Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0015_third {row : SampleRow 7} (h : row ∈ w150D7Samples0015) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0015.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0015, List.all_append, Bool.and_self,
      w150D7Samples0015Chunk01_third, w150D7Samples0015Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0015_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0015) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0015.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0015, List.all_append, Bool.and_self,
      w150D7Samples0015Chunk01_fourth, w150D7Samples0015Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0015_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0015) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0015.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0015, List.all_append, Bool.and_self,
      w150D7Samples0015Chunk01_fifth, w150D7Samples0015Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0016Chunk01 : List (SampleRow 7) := [
  ⟨⟨![5557, 5880, 5999, 6135, 6390, 6441, 6798], 12⟩, ⟨⟨0, 354077248⟩, ⟨0, 528000000⟩, ⟨0, 193384872⟩, ⟨790000316, 0⟩, ⟨272248496, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0016Chunk01_first : w150D7Samples0016Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0016Chunk01_second : w150D7Samples0016Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0016Chunk01_third : w150D7Samples0016Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0016Chunk01_fourth : w150D7Samples0016Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0016Chunk01_fifth : w150D7Samples0016Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0016Chunk02 : List (SampleRow 7) := [
  ⟨⟨![5523, 5846, 6016, 6118, 6424, 6475, 6798], 12⟩, ⟨⟨0, 329231094⟩, ⟨0, 480000000⟩, ⟨0, 166410512⟩, ⟨776666982, 0⟩, ⟨249454908, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0016Chunk02_first : w150D7Samples0016Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0016Chunk02_second : w150D7Samples0016Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0016Chunk02_third : w150D7Samples0016Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0016Chunk02_fourth : w150D7Samples0016Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0016Chunk02_fifth : w150D7Samples0016Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0016 : List (SampleRow 7) :=
  w150D7Samples0016Chunk01 ++ w150D7Samples0016Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0016_first {row : SampleRow 7} (h : row ∈ w150D7Samples0016) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0016.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0016, List.all_append, Bool.and_self,
      w150D7Samples0016Chunk01_first, w150D7Samples0016Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0016_second {row : SampleRow 7} (h : row ∈ w150D7Samples0016) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0016.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0016, List.all_append, Bool.and_self,
      w150D7Samples0016Chunk01_second, w150D7Samples0016Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0016_third {row : SampleRow 7} (h : row ∈ w150D7Samples0016) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0016.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0016, List.all_append, Bool.and_self,
      w150D7Samples0016Chunk01_third, w150D7Samples0016Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0016_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0016) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0016.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0016, List.all_append, Bool.and_self,
      w150D7Samples0016Chunk01_fourth, w150D7Samples0016Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0016_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0016) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0016.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0016, List.all_append, Bool.and_self,
      w150D7Samples0016Chunk01_fifth, w150D7Samples0016Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0017Chunk01 : List (SampleRow 7) := [
  ⟨⟨![7044, 7401, 7452, 7554, 8081, 8132, 8336], 15⟩, ⟨⟨0, 329231094⟩, ⟨0, 480000000⟩, ⟨0, 166410512⟩, ⟨776666982, 0⟩, ⟨249454908, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0017Chunk01_first : w150D7Samples0017Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0017Chunk01_second : w150D7Samples0017Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0017Chunk01_third : w150D7Samples0017Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0017Chunk01_fourth : w150D7Samples0017Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0017Chunk01_fifth : w150D7Samples0017Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0017Chunk02 : List (SampleRow 7) := [
  ⟨⟨![5101, 5458, 5526, 5594, 5798, 5849, 6274], 11⟩, ⟨⟨0, 354077248⟩, ⟨0, 528000000⟩, ⟨0, 193384872⟩, ⟨790000316, 0⟩, ⟨272248496, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0017Chunk02_first : w150D7Samples0017Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0017Chunk02_second : w150D7Samples0017Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0017Chunk02_third : w150D7Samples0017Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0017Chunk02_fourth : w150D7Samples0017Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0017Chunk02_fifth : w150D7Samples0017Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0017 : List (SampleRow 7) :=
  w150D7Samples0017Chunk01 ++ w150D7Samples0017Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0017_first {row : SampleRow 7} (h : row ∈ w150D7Samples0017) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0017.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0017, List.all_append, Bool.and_self,
      w150D7Samples0017Chunk01_first, w150D7Samples0017Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0017_second {row : SampleRow 7} (h : row ∈ w150D7Samples0017) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0017.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0017, List.all_append, Bool.and_self,
      w150D7Samples0017Chunk01_second, w150D7Samples0017Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0017_third {row : SampleRow 7} (h : row ∈ w150D7Samples0017) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0017.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0017, List.all_append, Bool.and_self,
      w150D7Samples0017Chunk01_third, w150D7Samples0017Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0017_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0017) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0017.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0017, List.all_append, Bool.and_self,
      w150D7Samples0017Chunk01_fourth, w150D7Samples0017Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0017_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0017) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0017.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0017, List.all_append, Bool.and_self,
      w150D7Samples0017Chunk01_fifth, w150D7Samples0017Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0018Chunk01 : List (SampleRow 7) := [
  ⟨⟨![5050, 5407, 5475, 5645, 5849, 5900, 6274], 11⟩, ⟨⟨0, 329231094⟩, ⟨0, 480000000⟩, ⟨0, 166410512⟩, ⟨776666982, 0⟩, ⟨249454908, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0018Chunk01_first : w150D7Samples0018Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0018Chunk01_second : w150D7Samples0018Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0018Chunk01_third : w150D7Samples0018Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0018Chunk01_fourth : w150D7Samples0018Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0018Chunk01_fifth : w150D7Samples0018Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0018Chunk02 : List (SampleRow 7) := [
  ⟨⟨![5067, 5475, 5543, 5577, 5781, 5832, 6325], 11⟩, ⟨⟨0, 329231094⟩, ⟨0, 480000000⟩, ⟨0, 166410512⟩, ⟨776666982, 0⟩, ⟨249454908, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0018Chunk02_first : w150D7Samples0018Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0018Chunk02_second : w150D7Samples0018Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0018Chunk02_third : w150D7Samples0018Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0018Chunk02_fourth : w150D7Samples0018Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0018Chunk02_fifth : w150D7Samples0018Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0018 : List (SampleRow 7) :=
  w150D7Samples0018Chunk01 ++ w150D7Samples0018Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0018_first {row : SampleRow 7} (h : row ∈ w150D7Samples0018) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0018.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0018, List.all_append, Bool.and_self,
      w150D7Samples0018Chunk01_first, w150D7Samples0018Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0018_second {row : SampleRow 7} (h : row ∈ w150D7Samples0018) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0018.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0018, List.all_append, Bool.and_self,
      w150D7Samples0018Chunk01_second, w150D7Samples0018Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0018_third {row : SampleRow 7} (h : row ∈ w150D7Samples0018) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0018.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0018, List.all_append, Bool.and_self,
      w150D7Samples0018Chunk01_third, w150D7Samples0018Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0018_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0018) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0018.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0018, List.all_append, Bool.and_self,
      w150D7Samples0018Chunk01_fourth, w150D7Samples0018Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0018_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0018) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0018.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0018, List.all_append, Bool.and_self,
      w150D7Samples0018Chunk01_fifth, w150D7Samples0018Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0019Chunk01 : List (SampleRow 7) := [
  ⟨⟨![17252, 17303, 17558, 17677, 17915, 19020, 19275], 35⟩, ⟨⟨0, 453461864⟩, ⟨0, 720000000⟩, ⟨0, 301282312⟩, ⟨843333652, 0⟩, ⟨363422848, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0019Chunk01_first : w150D7Samples0019Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0019Chunk01_second : w150D7Samples0019Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0019Chunk01_third : w150D7Samples0019Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0019Chunk01_fourth : w150D7Samples0019Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0019Chunk01_fifth : w150D7Samples0019Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0019 : List (SampleRow 7) :=
  w150D7Samples0019Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0019_first {row : SampleRow 7} (h : row ∈ w150D7Samples0019) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0019.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0019, List.all_append, Bool.and_self,
      w150D7Samples0019Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0019_second {row : SampleRow 7} (h : row ∈ w150D7Samples0019) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0019.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0019, List.all_append, Bool.and_self,
      w150D7Samples0019Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0019_third {row : SampleRow 7} (h : row ∈ w150D7Samples0019) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0019.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0019, List.all_append, Bool.and_self,
      w150D7Samples0019Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0019_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0019) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0019.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0019, List.all_append, Bool.and_self,
      w150D7Samples0019Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0019_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0019) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0019.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0019, List.all_append, Bool.and_self,
      w150D7Samples0019Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0020Chunk01 : List (SampleRow 7) := [
  ⟨⟨![17640, 17691, 17946, 18303, 18541, 19493, 19986], 36⟩, ⟨⟨0, 428615710⟩, ⟨0, 672000000⟩, ⟨0, 274307952⟩, ⟨830000318, 0⟩, ⟨340629260, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0020Chunk01_first : w150D7Samples0020Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0020Chunk01_second : w150D7Samples0020Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0020Chunk01_third : w150D7Samples0020Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0020Chunk01_fourth : w150D7Samples0020Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0020Chunk01_fifth : w150D7Samples0020Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0020 : List (SampleRow 7) :=
  w150D7Samples0020Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0020_first {row : SampleRow 7} (h : row ∈ w150D7Samples0020) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0020.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0020, List.all_append, Bool.and_self,
      w150D7Samples0020Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0020_second {row : SampleRow 7} (h : row ∈ w150D7Samples0020) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0020.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0020, List.all_append, Bool.and_self,
      w150D7Samples0020Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0020_third {row : SampleRow 7} (h : row ∈ w150D7Samples0020) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0020.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0020, List.all_append, Bool.and_self,
      w150D7Samples0020Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0020_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0020) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0020.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0020, List.all_append, Bool.and_self,
      w150D7Samples0020Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0020_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0020) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0020.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0020, List.all_append, Bool.and_self,
      w150D7Samples0020Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0021Chunk01 : List (SampleRow 7) := [
  ⟨⟨![15105, 15156, 15411, 15870, 16108, 16856, 17094], 31⟩, ⟨⟨0, 403769556⟩, ⟨0, 624000000⟩, ⟨0, 247333592⟩, ⟨816666984, 0⟩, ⟨317835672, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0021Chunk01_first : w150D7Samples0021Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0021Chunk01_second : w150D7Samples0021Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0021Chunk01_third : w150D7Samples0021Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0021Chunk01_fourth : w150D7Samples0021Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0021Chunk01_fifth : w150D7Samples0021Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0021 : List (SampleRow 7) :=
  w150D7Samples0021Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0021_first {row : SampleRow 7} (h : row ∈ w150D7Samples0021) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0021.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0021, List.all_append, Bool.and_self,
      w150D7Samples0021Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0021_second {row : SampleRow 7} (h : row ∈ w150D7Samples0021) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0021.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0021, List.all_append, Bool.and_self,
      w150D7Samples0021Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0021_third {row : SampleRow 7} (h : row ∈ w150D7Samples0021) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0021.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0021, List.all_append, Bool.and_self,
      w150D7Samples0021Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0021_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0021) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0021.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0021, List.all_append, Bool.and_self,
      w150D7Samples0021Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0021_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0021) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0021.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0021, List.all_append, Bool.and_self,
      w150D7Samples0021Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0022Chunk01 : List (SampleRow 7) := [
  ⟨⟨![17065, 17116, 17490, 17728, 18085, 18952, 19564], 35⟩, ⟨⟨0, 403769556⟩, ⟨0, 624000000⟩, ⟨0, 247333592⟩, ⟨816666984, 0⟩, ⟨317835672, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0022Chunk01_first : w150D7Samples0022Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0022Chunk01_second : w150D7Samples0022Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0022Chunk01_third : w150D7Samples0022Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0022Chunk01_fourth : w150D7Samples0022Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0022Chunk01_fifth : w150D7Samples0022Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0022 : List (SampleRow 7) :=
  w150D7Samples0022Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0022_first {row : SampleRow 7} (h : row ∈ w150D7Samples0022) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0022.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0022, List.all_append, Bool.and_self,
      w150D7Samples0022Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0022_second {row : SampleRow 7} (h : row ∈ w150D7Samples0022) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0022.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0022, List.all_append, Bool.and_self,
      w150D7Samples0022Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0022_third {row : SampleRow 7} (h : row ∈ w150D7Samples0022) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0022.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0022, List.all_append, Bool.and_self,
      w150D7Samples0022Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0022_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0022) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0022.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0022, List.all_append, Bool.and_self,
      w150D7Samples0022Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0022_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0022) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0022.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0022, List.all_append, Bool.and_self,
      w150D7Samples0022Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0023Chunk01 : List (SampleRow 7) := [
  ⟨⟨![14530, 14581, 14955, 15295, 15652, 16315, 16672], 30⟩, ⟨⟨0, 378923402⟩, ⟨0, 576000000⟩, ⟨0, 220359232⟩, ⟨803333650, 0⟩, ⟨295042084, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0023Chunk01_first : w150D7Samples0023Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0023Chunk01_second : w150D7Samples0023Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0023Chunk01_third : w150D7Samples0023Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0023Chunk01_fourth : w150D7Samples0023Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0023Chunk01_fifth : w150D7Samples0023Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0023 : List (SampleRow 7) :=
  w150D7Samples0023Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0023_first {row : SampleRow 7} (h : row ∈ w150D7Samples0023) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0023.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0023, List.all_append, Bool.and_self,
      w150D7Samples0023Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0023_second {row : SampleRow 7} (h : row ∈ w150D7Samples0023) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0023.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0023, List.all_append, Bool.and_self,
      w150D7Samples0023Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0023_third {row : SampleRow 7} (h : row ∈ w150D7Samples0023) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0023.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0023, List.all_append, Bool.and_self,
      w150D7Samples0023Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0023_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0023) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0023.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0023, List.all_append, Bool.and_self,
      w150D7Samples0023Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0023_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0023) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0023.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0023, List.all_append, Bool.and_self,
      w150D7Samples0023Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0024Chunk01 : List (SampleRow 7) := [
  ⟨⟨![11100, 11151, 11576, 11678, 12086, 12545, 12664], 23⟩, ⟨⟨0, 354077248⟩, ⟨0, 528000000⟩, ⟨0, 193384872⟩, ⟨790000316, 0⟩, ⟨272248496, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0024Chunk01_first : w150D7Samples0024Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0024Chunk01_second : w150D7Samples0024Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0024Chunk01_third : w150D7Samples0024Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0024Chunk01_fourth : w150D7Samples0024Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0024Chunk01_fifth : w150D7Samples0024Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0024 : List (SampleRow 7) :=
  w150D7Samples0024Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0024_first {row : SampleRow 7} (h : row ∈ w150D7Samples0024) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0024.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0024, List.all_append, Bool.and_self,
      w150D7Samples0024Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0024_second {row : SampleRow 7} (h : row ∈ w150D7Samples0024) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0024.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0024, List.all_append, Bool.and_self,
      w150D7Samples0024Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0024_third {row : SampleRow 7} (h : row ∈ w150D7Samples0024) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0024.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0024, List.all_append, Bool.and_self,
      w150D7Samples0024Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0024_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0024) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0024.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0024, List.all_append, Bool.and_self,
      w150D7Samples0024Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0024_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0024) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0024.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0024, List.all_append, Bool.and_self,
      w150D7Samples0024Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0025Chunk01 : List (SampleRow 7) := [
  ⟨⟨![14547, 14598, 15040, 15278, 15397, 16230, 16910], 30⟩, ⟨⟨0, 378923402⟩, ⟨0, 576000000⟩, ⟨0, 220359232⟩, ⟨803333650, 0⟩, ⟨295042084, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0025Chunk01_first : w150D7Samples0025Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0025Chunk01_second : w150D7Samples0025Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0025Chunk01_third : w150D7Samples0025Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0025Chunk01_fourth : w150D7Samples0025Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0025Chunk01_fifth : w150D7Samples0025Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0025 : List (SampleRow 7) :=
  w150D7Samples0025Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0025_first {row : SampleRow 7} (h : row ∈ w150D7Samples0025) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0025.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0025, List.all_append, Bool.and_self,
      w150D7Samples0025Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0025_second {row : SampleRow 7} (h : row ∈ w150D7Samples0025) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0025.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0025, List.all_append, Bool.and_self,
      w150D7Samples0025Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0025_third {row : SampleRow 7} (h : row ∈ w150D7Samples0025) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0025.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0025, List.all_append, Bool.and_self,
      w150D7Samples0025Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0025_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0025) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0025.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0025, List.all_append, Bool.and_self,
      w150D7Samples0025Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0025_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0025) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0025.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0025, List.all_append, Bool.and_self,
      w150D7Samples0025Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0026Chunk01 : List (SampleRow 7) := [
  ⟨⟨![12012, 12063, 12505, 12845, 12964, 13593, 14018], 25⟩, ⟨⟨0, 354077248⟩, ⟨0, 528000000⟩, ⟨0, 193384872⟩, ⟨790000316, 0⟩, ⟨272248496, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0026Chunk01_first : w150D7Samples0026Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0026Chunk01_second : w150D7Samples0026Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0026Chunk01_third : w150D7Samples0026Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0026Chunk01_fourth : w150D7Samples0026Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0026Chunk01_fifth : w150D7Samples0026Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0026 : List (SampleRow 7) :=
  w150D7Samples0026Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0026_first {row : SampleRow 7} (h : row ∈ w150D7Samples0026) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0026.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0026, List.all_append, Bool.and_self,
      w150D7Samples0026Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0026_second {row : SampleRow 7} (h : row ∈ w150D7Samples0026) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0026.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0026, List.all_append, Bool.and_self,
      w150D7Samples0026Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0026_third {row : SampleRow 7} (h : row ∈ w150D7Samples0026) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0026.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0026, List.all_append, Bool.and_self,
      w150D7Samples0026Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0026_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0026) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0026.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0026, List.all_append, Bool.and_self,
      w150D7Samples0026Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0026_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0026) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0026.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0026, List.all_append, Bool.and_self,
      w150D7Samples0026Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

import Conjectures.Erdos.P1038.Part030

/-
External proof source: Shouqiao Wang; plby/lean-proofs revision 8822f7ddef30fadbd92e1c6ab4ed897af356af5e.
Public snapshot: https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e
MIT License

Copyright (c) 2026 Shouqiao Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace Erdos1038.HighKPlatformConstantMerged85
open Erdos1038 Set
open Erdos1038.HighKPlatformConstantCell

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_068 : Certificate data_068 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_069 : Certificate data_069 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_070 : Certificate data_070 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_071 : Certificate data_071 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_072 : Certificate data_072 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_073 : Certificate data_073 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_074 : Certificate data_074 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_075 : Certificate data_075 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_076 : Certificate data_076 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_077 : Certificate data_077 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_078 : Certificate data_078 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_079 : Certificate data_079 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_080 : Certificate data_080 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_081 : Certificate data_081 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_082 : Certificate data_082 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_083 : Certificate data_083 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_084 : Certificate data_084 := by
  apply certificate_of_shared_check
  decide +kernel

theorem leaf_at (d : Data) (a b : Rat)
    (ha : d.kLo = a) (hb : d.kHi = b) (h : Certificate d) :
    Covers (a : ℝ) (b : ℝ) := by
  rw [← ha, ← hb]
  exact covers_leaf (d := d) h

theorem cover_000_001 : Covers ((21 / 10 : Rat) : ℝ) ((211 / 100 : Rat) : ℝ) := by
  exact covers_join (a := ((21 / 10 : Rat) : ℝ)) (b := ((421 / 200 : Rat) : ℝ)) (c := ((211 / 100 : Rat) : ℝ))
    (leaf_at data_000 (21 / 10) (421 / 200) rfl rfl certificate_000) (leaf_at data_001 (421 / 200) (211 / 100) rfl rfl certificate_001)

theorem cover_000_002 : Covers ((21 / 10 : Rat) : ℝ) ((423 / 200 : Rat) : ℝ) := by
  exact covers_join (a := ((21 / 10 : Rat) : ℝ)) (b := ((211 / 100 : Rat) : ℝ)) (c := ((423 / 200 : Rat) : ℝ))
    cover_000_001 (leaf_at data_002 (211 / 100) (423 / 200) rfl rfl certificate_002)

theorem cover_003_004 : Covers ((423 / 200 : Rat) : ℝ) ((17 / 8 : Rat) : ℝ) := by
  exact covers_join (a := ((423 / 200 : Rat) : ℝ)) (b := ((53 / 25 : Rat) : ℝ)) (c := ((17 / 8 : Rat) : ℝ))
    (leaf_at data_003 (423 / 200) (53 / 25) rfl rfl certificate_003) (leaf_at data_004 (53 / 25) (17 / 8) rfl rfl certificate_004)

theorem cover_003_005 : Covers ((423 / 200 : Rat) : ℝ) ((213 / 100 : Rat) : ℝ) := by
  exact covers_join (a := ((423 / 200 : Rat) : ℝ)) (b := ((17 / 8 : Rat) : ℝ)) (c := ((213 / 100 : Rat) : ℝ))
    cover_003_004 (leaf_at data_005 (17 / 8) (213 / 100) rfl rfl certificate_005)

theorem cover_000_005 : Covers ((21 / 10 : Rat) : ℝ) ((213 / 100 : Rat) : ℝ) := by
  exact covers_join (a := ((21 / 10 : Rat) : ℝ)) (b := ((423 / 200 : Rat) : ℝ)) (c := ((213 / 100 : Rat) : ℝ))
    cover_000_002 cover_003_005

theorem cover_006_007 : Covers ((213 / 100 : Rat) : ℝ) ((107 / 50 : Rat) : ℝ) := by
  exact covers_join (a := ((213 / 100 : Rat) : ℝ)) (b := ((427 / 200 : Rat) : ℝ)) (c := ((107 / 50 : Rat) : ℝ))
    (leaf_at data_006 (213 / 100) (427 / 200) rfl rfl certificate_006) (leaf_at data_007 (427 / 200) (107 / 50) rfl rfl certificate_007)

theorem cover_006_008 : Covers ((213 / 100 : Rat) : ℝ) ((429 / 200 : Rat) : ℝ) := by
  exact covers_join (a := ((213 / 100 : Rat) : ℝ)) (b := ((107 / 50 : Rat) : ℝ)) (c := ((429 / 200 : Rat) : ℝ))
    cover_006_007 (leaf_at data_008 (107 / 50) (429 / 200) rfl rfl certificate_008)

theorem cover_009_010 : Covers ((429 / 200 : Rat) : ℝ) ((431 / 200 : Rat) : ℝ) := by
  exact covers_join (a := ((429 / 200 : Rat) : ℝ)) (b := ((43 / 20 : Rat) : ℝ)) (c := ((431 / 200 : Rat) : ℝ))
    (leaf_at data_009 (429 / 200) (43 / 20) rfl rfl certificate_009) (leaf_at data_010 (43 / 20) (431 / 200) rfl rfl certificate_010)

theorem cover_006_010 : Covers ((213 / 100 : Rat) : ℝ) ((431 / 200 : Rat) : ℝ) := by
  exact covers_join (a := ((213 / 100 : Rat) : ℝ)) (b := ((429 / 200 : Rat) : ℝ)) (c := ((431 / 200 : Rat) : ℝ))
    cover_006_008 cover_009_010

theorem cover_000_010 : Covers ((21 / 10 : Rat) : ℝ) ((431 / 200 : Rat) : ℝ) := by
  exact covers_join (a := ((21 / 10 : Rat) : ℝ)) (b := ((213 / 100 : Rat) : ℝ)) (c := ((431 / 200 : Rat) : ℝ))
    cover_000_005 cover_006_010

theorem cover_011_012 : Covers ((431 / 200 : Rat) : ℝ) ((867 / 400 : Rat) : ℝ) := by
  exact covers_join (a := ((431 / 200 : Rat) : ℝ)) (b := ((54 / 25 : Rat) : ℝ)) (c := ((867 / 400 : Rat) : ℝ))
    (leaf_at data_011 (431 / 200) (54 / 25) rfl rfl certificate_011) (leaf_at data_012 (54 / 25) (867 / 400) rfl rfl certificate_012)

theorem cover_011_013 : Covers ((431 / 200 : Rat) : ℝ) ((87 / 40 : Rat) : ℝ) := by
  exact covers_join (a := ((431 / 200 : Rat) : ℝ)) (b := ((867 / 400 : Rat) : ℝ)) (c := ((87 / 40 : Rat) : ℝ))
    cover_011_012 (leaf_at data_013 (867 / 400) (87 / 40) rfl rfl certificate_013)

theorem cover_014_015 : Covers ((87 / 40 : Rat) : ℝ) ((219 / 100 : Rat) : ℝ) := by
  exact covers_join (a := ((87 / 40 : Rat) : ℝ)) (b := ((873 / 400 : Rat) : ℝ)) (c := ((219 / 100 : Rat) : ℝ))
    (leaf_at data_014 (87 / 40) (873 / 400) rfl rfl certificate_014) (leaf_at data_015 (873 / 400) (219 / 100) rfl rfl certificate_015)

theorem cover_014_016 : Covers ((87 / 40 : Rat) : ℝ) ((879 / 400 : Rat) : ℝ) := by
  exact covers_join (a := ((87 / 40 : Rat) : ℝ)) (b := ((219 / 100 : Rat) : ℝ)) (c := ((879 / 400 : Rat) : ℝ))
    cover_014_015 (leaf_at data_016 (219 / 100) (879 / 400) rfl rfl certificate_016)

theorem cover_011_016 : Covers ((431 / 200 : Rat) : ℝ) ((879 / 400 : Rat) : ℝ) := by
  exact covers_join (a := ((431 / 200 : Rat) : ℝ)) (b := ((87 / 40 : Rat) : ℝ)) (c := ((879 / 400 : Rat) : ℝ))
    cover_011_013 cover_014_016

theorem cover_017_018 : Covers ((879 / 400 : Rat) : ℝ) ((177 / 80 : Rat) : ℝ) := by
  exact covers_join (a := ((879 / 400 : Rat) : ℝ)) (b := ((441 / 200 : Rat) : ℝ)) (c := ((177 / 80 : Rat) : ℝ))
    (leaf_at data_017 (879 / 400) (441 / 200) rfl rfl certificate_017) (leaf_at data_018 (441 / 200) (177 / 80) rfl rfl certificate_018)

theorem cover_017_019 : Covers ((879 / 400 : Rat) : ℝ) ((111 / 50 : Rat) : ℝ) := by
  exact covers_join (a := ((879 / 400 : Rat) : ℝ)) (b := ((177 / 80 : Rat) : ℝ)) (c := ((111 / 50 : Rat) : ℝ))
    cover_017_018 (leaf_at data_019 (177 / 80) (111 / 50) rfl rfl certificate_019)

theorem cover_020_021 : Covers ((111 / 50 : Rat) : ℝ) ((179 / 80 : Rat) : ℝ) := by
  exact covers_join (a := ((111 / 50 : Rat) : ℝ)) (b := ((891 / 400 : Rat) : ℝ)) (c := ((179 / 80 : Rat) : ℝ))
    (leaf_at data_020 (111 / 50) (891 / 400) rfl rfl certificate_020) (leaf_at data_021 (891 / 400) (179 / 80) rfl rfl certificate_021)

theorem cover_017_021 : Covers ((879 / 400 : Rat) : ℝ) ((179 / 80 : Rat) : ℝ) := by
  exact covers_join (a := ((879 / 400 : Rat) : ℝ)) (b := ((111 / 50 : Rat) : ℝ)) (c := ((179 / 80 : Rat) : ℝ))
    cover_017_019 cover_020_021

theorem cover_011_021 : Covers ((431 / 200 : Rat) : ℝ) ((179 / 80 : Rat) : ℝ) := by
  exact covers_join (a := ((431 / 200 : Rat) : ℝ)) (b := ((879 / 400 : Rat) : ℝ)) (c := ((179 / 80 : Rat) : ℝ))
    cover_011_016 cover_017_021

theorem cover_000_021 : Covers ((21 / 10 : Rat) : ℝ) ((179 / 80 : Rat) : ℝ) := by
  exact covers_join (a := ((21 / 10 : Rat) : ℝ)) (b := ((431 / 200 : Rat) : ℝ)) (c := ((179 / 80 : Rat) : ℝ))
    cover_000_010 cover_011_021

theorem cover_022_023 : Covers ((179 / 80 : Rat) : ℝ) ((903 / 400 : Rat) : ℝ) := by
  exact covers_join (a := ((179 / 80 : Rat) : ℝ)) (b := ((899 / 400 : Rat) : ℝ)) (c := ((903 / 400 : Rat) : ℝ))
    (leaf_at data_022 (179 / 80) (899 / 400) rfl rfl certificate_022) (leaf_at data_023 (899 / 400) (903 / 400) rfl rfl certificate_023)

theorem cover_022_024 : Covers ((179 / 80 : Rat) : ℝ) ((907 / 400 : Rat) : ℝ) := by
  exact covers_join (a := ((179 / 80 : Rat) : ℝ)) (b := ((903 / 400 : Rat) : ℝ)) (c := ((907 / 400 : Rat) : ℝ))
    cover_022_023 (leaf_at data_024 (903 / 400) (907 / 400) rfl rfl certificate_024)

theorem cover_025_026 : Covers ((907 / 400 : Rat) : ℝ) ((183 / 80 : Rat) : ℝ) := by
  exact covers_join (a := ((907 / 400 : Rat) : ℝ)) (b := ((911 / 400 : Rat) : ℝ)) (c := ((183 / 80 : Rat) : ℝ))
    (leaf_at data_025 (907 / 400) (911 / 400) rfl rfl certificate_025) (leaf_at data_026 (911 / 400) (183 / 80) rfl rfl certificate_026)

theorem cover_025_027 : Covers ((907 / 400 : Rat) : ℝ) ((919 / 400 : Rat) : ℝ) := by
  exact covers_join (a := ((907 / 400 : Rat) : ℝ)) (b := ((183 / 80 : Rat) : ℝ)) (c := ((919 / 400 : Rat) : ℝ))
    cover_025_026 (leaf_at data_027 (183 / 80) (919 / 400) rfl rfl certificate_027)

theorem cover_022_027 : Covers ((179 / 80 : Rat) : ℝ) ((919 / 400 : Rat) : ℝ) := by
  exact covers_join (a := ((179 / 80 : Rat) : ℝ)) (b := ((907 / 400 : Rat) : ℝ)) (c := ((919 / 400 : Rat) : ℝ))
    cover_022_024 cover_025_027

theorem cover_028_029 : Covers ((919 / 400 : Rat) : ℝ) ((929 / 400 : Rat) : ℝ) := by
  exact covers_join (a := ((919 / 400 : Rat) : ℝ)) (b := ((231 / 100 : Rat) : ℝ)) (c := ((929 / 400 : Rat) : ℝ))
    (leaf_at data_028 (919 / 400) (231 / 100) rfl rfl certificate_028) (leaf_at data_029 (231 / 100) (929 / 400) rfl rfl certificate_029)

theorem cover_028_030 : Covers ((919 / 400 : Rat) : ℝ) ((467 / 200 : Rat) : ℝ) := by
  exact covers_join (a := ((919 / 400 : Rat) : ℝ)) (b := ((929 / 400 : Rat) : ℝ)) (c := ((467 / 200 : Rat) : ℝ))
    cover_028_029 (leaf_at data_030 (929 / 400) (467 / 200) rfl rfl certificate_030)

theorem cover_031_032 : Covers ((467 / 200 : Rat) : ℝ) ((59 / 25 : Rat) : ℝ) := by
  exact covers_join (a := ((467 / 200 : Rat) : ℝ)) (b := ((939 / 400 : Rat) : ℝ)) (c := ((59 / 25 : Rat) : ℝ))
    (leaf_at data_031 (467 / 200) (939 / 400) rfl rfl certificate_031) (leaf_at data_032 (939 / 400) (59 / 25) rfl rfl certificate_032)

theorem cover_028_032 : Covers ((919 / 400 : Rat) : ℝ) ((59 / 25 : Rat) : ℝ) := by
  exact covers_join (a := ((919 / 400 : Rat) : ℝ)) (b := ((467 / 200 : Rat) : ℝ)) (c := ((59 / 25 : Rat) : ℝ))
    cover_028_030 cover_031_032

theorem cover_022_032 : Covers ((179 / 80 : Rat) : ℝ) ((59 / 25 : Rat) : ℝ) := by
  exact covers_join (a := ((179 / 80 : Rat) : ℝ)) (b := ((919 / 400 : Rat) : ℝ)) (c := ((59 / 25 : Rat) : ℝ))
    cover_022_027 cover_028_032

theorem cover_033_034 : Covers ((59 / 25 : Rat) : ℝ) ((191 / 80 : Rat) : ℝ) := by
  exact covers_join (a := ((59 / 25 : Rat) : ℝ)) (b := ((949 / 400 : Rat) : ℝ)) (c := ((191 / 80 : Rat) : ℝ))
    (leaf_at data_033 (59 / 25) (949 / 400) rfl rfl certificate_033) (leaf_at data_034 (949 / 400) (191 / 80) rfl rfl certificate_034)

theorem cover_033_035 : Covers ((59 / 25 : Rat) : ℝ) ((961 / 400 : Rat) : ℝ) := by
  exact covers_join (a := ((59 / 25 : Rat) : ℝ)) (b := ((191 / 80 : Rat) : ℝ)) (c := ((961 / 400 : Rat) : ℝ))
    cover_033_034 (leaf_at data_035 (191 / 80) (961 / 400) rfl rfl certificate_035)

theorem cover_036_037 : Covers ((961 / 400 : Rat) : ℝ) ((973 / 400 : Rat) : ℝ) := by
  exact covers_join (a := ((961 / 400 : Rat) : ℝ)) (b := ((967 / 400 : Rat) : ℝ)) (c := ((973 / 400 : Rat) : ℝ))
    (leaf_at data_036 (961 / 400) (967 / 400) rfl rfl certificate_036) (leaf_at data_037 (967 / 400) (973 / 400) rfl rfl certificate_037)

theorem cover_033_037 : Covers ((59 / 25 : Rat) : ℝ) ((973 / 400 : Rat) : ℝ) := by
  exact covers_join (a := ((59 / 25 : Rat) : ℝ)) (b := ((961 / 400 : Rat) : ℝ)) (c := ((973 / 400 : Rat) : ℝ))
    cover_033_035 cover_036_037

theorem cover_038_039 : Covers ((973 / 400 : Rat) : ℝ) ((987 / 400 : Rat) : ℝ) := by
  exact covers_join (a := ((973 / 400 : Rat) : ℝ)) (b := ((49 / 20 : Rat) : ℝ)) (c := ((987 / 400 : Rat) : ℝ))
    (leaf_at data_038 (973 / 400) (49 / 20) rfl rfl certificate_038) (leaf_at data_039 (49 / 20) (987 / 400) rfl rfl certificate_039)

theorem cover_038_040 : Covers ((973 / 400 : Rat) : ℝ) ((497 / 200 : Rat) : ℝ) := by
  exact covers_join (a := ((973 / 400 : Rat) : ℝ)) (b := ((987 / 400 : Rat) : ℝ)) (c := ((497 / 200 : Rat) : ℝ))
    cover_038_039 (leaf_at data_040 (987 / 400) (497 / 200) rfl rfl certificate_040)

theorem cover_041_042 : Covers ((497 / 200 : Rat) : ℝ) ((1009 / 400 : Rat) : ℝ) := by
  exact covers_join (a := ((497 / 200 : Rat) : ℝ)) (b := ((1001 / 400 : Rat) : ℝ)) (c := ((1009 / 400 : Rat) : ℝ))
    (leaf_at data_041 (497 / 200) (1001 / 400) rfl rfl certificate_041) (leaf_at data_042 (1001 / 400) (1009 / 400) rfl rfl certificate_042)

theorem cover_038_042 : Covers ((973 / 400 : Rat) : ℝ) ((1009 / 400 : Rat) : ℝ) := by
  exact covers_join (a := ((973 / 400 : Rat) : ℝ)) (b := ((497 / 200 : Rat) : ℝ)) (c := ((1009 / 400 : Rat) : ℝ))
    cover_038_040 cover_041_042

theorem cover_033_042 : Covers ((59 / 25 : Rat) : ℝ) ((1009 / 400 : Rat) : ℝ) := by
  exact covers_join (a := ((59 / 25 : Rat) : ℝ)) (b := ((973 / 400 : Rat) : ℝ)) (c := ((1009 / 400 : Rat) : ℝ))
    cover_033_037 cover_038_042

theorem cover_022_042 : Covers ((179 / 80 : Rat) : ℝ) ((1009 / 400 : Rat) : ℝ) := by
  exact covers_join (a := ((179 / 80 : Rat) : ℝ)) (b := ((59 / 25 : Rat) : ℝ)) (c := ((1009 / 400 : Rat) : ℝ))
    cover_022_032 cover_033_042

theorem cover_000_042 : Covers ((21 / 10 : Rat) : ℝ) ((1009 / 400 : Rat) : ℝ) := by
  exact covers_join (a := ((21 / 10 : Rat) : ℝ)) (b := ((179 / 80 : Rat) : ℝ)) (c := ((1009 / 400 : Rat) : ℝ))
    cover_000_021 cover_022_042

theorem cover_043_044 : Covers ((1009 / 400 : Rat) : ℝ) ((41 / 16 : Rat) : ℝ) := by
  exact covers_join (a := ((1009 / 400 : Rat) : ℝ)) (b := ((1017 / 400 : Rat) : ℝ)) (c := ((41 / 16 : Rat) : ℝ))
    (leaf_at data_043 (1009 / 400) (1017 / 400) rfl rfl certificate_043) (leaf_at data_044 (1017 / 400) (41 / 16) rfl rfl certificate_044)

theorem cover_043_045 : Covers ((1009 / 400 : Rat) : ℝ) ((1033 / 400 : Rat) : ℝ) := by
  exact covers_join (a := ((1009 / 400 : Rat) : ℝ)) (b := ((41 / 16 : Rat) : ℝ)) (c := ((1033 / 400 : Rat) : ℝ))
    cover_043_044 (leaf_at data_045 (41 / 16) (1033 / 400) rfl rfl certificate_045)

theorem cover_046_047 : Covers ((1033 / 400 : Rat) : ℝ) ((1051 / 400 : Rat) : ℝ) := by
  exact covers_join (a := ((1033 / 400 : Rat) : ℝ)) (b := ((521 / 200 : Rat) : ℝ)) (c := ((1051 / 400 : Rat) : ℝ))
    (leaf_at data_046 (1033 / 400) (521 / 200) rfl rfl certificate_046) (leaf_at data_047 (521 / 200) (1051 / 400) rfl rfl certificate_047)

theorem cover_046_048 : Covers ((1033 / 400 : Rat) : ℝ) ((53 / 20 : Rat) : ℝ) := by
  exact covers_join (a := ((1033 / 400 : Rat) : ℝ)) (b := ((1051 / 400 : Rat) : ℝ)) (c := ((53 / 20 : Rat) : ℝ))
    cover_046_047 (leaf_at data_048 (1051 / 400) (53 / 20) rfl rfl certificate_048)

theorem cover_043_048 : Covers ((1009 / 400 : Rat) : ℝ) ((53 / 20 : Rat) : ℝ) := by
  exact covers_join (a := ((1009 / 400 : Rat) : ℝ)) (b := ((1033 / 400 : Rat) : ℝ)) (c := ((53 / 20 : Rat) : ℝ))
    cover_043_045 cover_046_048

theorem cover_049_050 : Covers ((53 / 20 : Rat) : ℝ) ((27 / 10 : Rat) : ℝ) := by
  exact covers_join (a := ((53 / 20 : Rat) : ℝ)) (b := ((107 / 40 : Rat) : ℝ)) (c := ((27 / 10 : Rat) : ℝ))
    (leaf_at data_049 (53 / 20) (107 / 40) rfl rfl certificate_049) (leaf_at data_050 (107 / 40) (27 / 10) rfl rfl certificate_050)

theorem cover_049_051 : Covers ((53 / 20 : Rat) : ℝ) ((109 / 40 : Rat) : ℝ) := by
  exact covers_join (a := ((53 / 20 : Rat) : ℝ)) (b := ((27 / 10 : Rat) : ℝ)) (c := ((109 / 40 : Rat) : ℝ))
    cover_049_050 (leaf_at data_051 (27 / 10) (109 / 40) rfl rfl certificate_051)

theorem cover_052_053 : Covers ((109 / 40 : Rat) : ℝ) ((139 / 50 : Rat) : ℝ) := by
  exact covers_join (a := ((109 / 40 : Rat) : ℝ)) (b := ((1101 / 400 : Rat) : ℝ)) (c := ((139 / 50 : Rat) : ℝ))
    (leaf_at data_052 (109 / 40) (1101 / 400) rfl rfl certificate_052) (leaf_at data_053 (1101 / 400) (139 / 50) rfl rfl certificate_053)

theorem cover_049_053 : Covers ((53 / 20 : Rat) : ℝ) ((139 / 50 : Rat) : ℝ) := by
  exact covers_join (a := ((53 / 20 : Rat) : ℝ)) (b := ((109 / 40 : Rat) : ℝ)) (c := ((139 / 50 : Rat) : ℝ))
    cover_049_051 cover_052_053

theorem cover_043_053 : Covers ((1009 / 400 : Rat) : ℝ) ((139 / 50 : Rat) : ℝ) := by
  exact covers_join (a := ((1009 / 400 : Rat) : ℝ)) (b := ((53 / 20 : Rat) : ℝ)) (c := ((139 / 50 : Rat) : ℝ))
    cover_043_048 cover_049_053

theorem cover_054_055 : Covers ((139 / 50 : Rat) : ℝ) ((71 / 25 : Rat) : ℝ) := by
  exact covers_join (a := ((139 / 50 : Rat) : ℝ)) (b := ((281 / 100 : Rat) : ℝ)) (c := ((71 / 25 : Rat) : ℝ))
    (leaf_at data_054 (139 / 50) (281 / 100) rfl rfl certificate_054) (leaf_at data_055 (281 / 100) (71 / 25) rfl rfl certificate_055)

theorem cover_054_056 : Covers ((139 / 50 : Rat) : ℝ) ((287 / 100 : Rat) : ℝ) := by
  exact covers_join (a := ((139 / 50 : Rat) : ℝ)) (b := ((71 / 25 : Rat) : ℝ)) (c := ((287 / 100 : Rat) : ℝ))
    cover_054_055 (leaf_at data_056 (71 / 25) (287 / 100) rfl rfl certificate_056)

theorem cover_057_058 : Covers ((287 / 100 : Rat) : ℝ) ((587 / 200 : Rat) : ℝ) := by
  exact covers_join (a := ((287 / 100 : Rat) : ℝ)) (b := ((1161 / 400 : Rat) : ℝ)) (c := ((587 / 200 : Rat) : ℝ))
    (leaf_at data_057 (287 / 100) (1161 / 400) rfl rfl certificate_057) (leaf_at data_058 (1161 / 400) (587 / 200) rfl rfl certificate_058)

theorem cover_054_058 : Covers ((139 / 50 : Rat) : ℝ) ((587 / 200 : Rat) : ℝ) := by
  exact covers_join (a := ((139 / 50 : Rat) : ℝ)) (b := ((287 / 100 : Rat) : ℝ)) (c := ((587 / 200 : Rat) : ℝ))
    cover_054_056 cover_057_058

theorem cover_059_060 : Covers ((587 / 200 : Rat) : ℝ) ((601 / 200 : Rat) : ℝ) := by
  exact covers_join (a := ((587 / 200 : Rat) : ℝ)) (b := ((297 / 100 : Rat) : ℝ)) (c := ((601 / 200 : Rat) : ℝ))
    (leaf_at data_059 (587 / 200) (297 / 100) rfl rfl certificate_059) (leaf_at data_060 (297 / 100) (601 / 200) rfl rfl certificate_060)

theorem cover_059_061 : Covers ((587 / 200 : Rat) : ℝ) ((1217 / 400 : Rat) : ℝ) := by
  exact covers_join (a := ((587 / 200 : Rat) : ℝ)) (b := ((601 / 200 : Rat) : ℝ)) (c := ((1217 / 400 : Rat) : ℝ))
    cover_059_060 (leaf_at data_061 (601 / 200) (1217 / 400) rfl rfl certificate_061)

theorem cover_062_063 : Covers ((1217 / 400 : Rat) : ℝ) ((78 / 25 : Rat) : ℝ) := by
  exact covers_join (a := ((1217 / 400 : Rat) : ℝ)) (b := ((77 / 25 : Rat) : ℝ)) (c := ((78 / 25 : Rat) : ℝ))
    (leaf_at data_062 (1217 / 400) (77 / 25) rfl rfl certificate_062) (leaf_at data_063 (77 / 25) (78 / 25) rfl rfl certificate_063)

theorem cover_059_063 : Covers ((587 / 200 : Rat) : ℝ) ((78 / 25 : Rat) : ℝ) := by
  exact covers_join (a := ((587 / 200 : Rat) : ℝ)) (b := ((1217 / 400 : Rat) : ℝ)) (c := ((78 / 25 : Rat) : ℝ))
    cover_059_061 cover_062_063

theorem cover_054_063 : Covers ((139 / 50 : Rat) : ℝ) ((78 / 25 : Rat) : ℝ) := by
  exact covers_join (a := ((139 / 50 : Rat) : ℝ)) (b := ((587 / 200 : Rat) : ℝ)) (c := ((78 / 25 : Rat) : ℝ))
    cover_054_058 cover_059_063

theorem cover_043_063 : Covers ((1009 / 400 : Rat) : ℝ) ((78 / 25 : Rat) : ℝ) := by
  exact covers_join (a := ((1009 / 400 : Rat) : ℝ)) (b := ((139 / 50 : Rat) : ℝ)) (c := ((78 / 25 : Rat) : ℝ))
    cover_043_053 cover_054_063

theorem cover_064_065 : Covers ((78 / 25 : Rat) : ℝ) ((1281 / 400 : Rat) : ℝ) := by
  exact covers_join (a := ((78 / 25 : Rat) : ℝ)) (b := ((79 / 25 : Rat) : ℝ)) (c := ((1281 / 400 : Rat) : ℝ))
    (leaf_at data_064 (78 / 25) (79 / 25) rfl rfl certificate_064) (leaf_at data_065 (79 / 25) (1281 / 400) rfl rfl certificate_065)

theorem cover_064_066 : Covers ((78 / 25 : Rat) : ℝ) ((1299 / 400 : Rat) : ℝ) := by
  exact covers_join (a := ((78 / 25 : Rat) : ℝ)) (b := ((1281 / 400 : Rat) : ℝ)) (c := ((1299 / 400 : Rat) : ℝ))
    cover_064_065 (leaf_at data_066 (1281 / 400) (1299 / 400) rfl rfl certificate_066)

theorem cover_067_068 : Covers ((1299 / 400 : Rat) : ℝ) ((167 / 50 : Rat) : ℝ) := by
  exact covers_join (a := ((1299 / 400 : Rat) : ℝ)) (b := ((1317 / 400 : Rat) : ℝ)) (c := ((167 / 50 : Rat) : ℝ))
    (leaf_at data_067 (1299 / 400) (1317 / 400) rfl rfl certificate_067) (leaf_at data_068 (1317 / 400) (167 / 50) rfl rfl certificate_068)

theorem cover_067_069 : Covers ((1299 / 400 : Rat) : ℝ) ((339 / 100 : Rat) : ℝ) := by
  exact covers_join (a := ((1299 / 400 : Rat) : ℝ)) (b := ((167 / 50 : Rat) : ℝ)) (c := ((339 / 100 : Rat) : ℝ))
    cover_067_068 (leaf_at data_069 (167 / 50) (339 / 100) rfl rfl certificate_069)

theorem cover_064_069 : Covers ((78 / 25 : Rat) : ℝ) ((339 / 100 : Rat) : ℝ) := by
  exact covers_join (a := ((78 / 25 : Rat) : ℝ)) (b := ((1299 / 400 : Rat) : ℝ)) (c := ((339 / 100 : Rat) : ℝ))
    cover_064_066 cover_067_069

theorem cover_070_071 : Covers ((339 / 100 : Rat) : ℝ) ((1397 / 400 : Rat) : ℝ) := by
  exact covers_join (a := ((339 / 100 : Rat) : ℝ)) (b := ((86 / 25 : Rat) : ℝ)) (c := ((1397 / 400 : Rat) : ℝ))
    (leaf_at data_070 (339 / 100) (86 / 25) rfl rfl certificate_070) (leaf_at data_071 (86 / 25) (1397 / 400) rfl rfl certificate_071)

theorem cover_070_072 : Covers ((339 / 100 : Rat) : ℝ) ((1419 / 400 : Rat) : ℝ) := by
  exact covers_join (a := ((339 / 100 : Rat) : ℝ)) (b := ((1397 / 400 : Rat) : ℝ)) (c := ((1419 / 400 : Rat) : ℝ))
    cover_070_071 (leaf_at data_072 (1397 / 400) (1419 / 400) rfl rfl certificate_072)

theorem cover_073_074 : Covers ((1419 / 400 : Rat) : ℝ) ((183 / 50 : Rat) : ℝ) := by
  exact covers_join (a := ((1419 / 400 : Rat) : ℝ)) (b := ((1441 / 400 : Rat) : ℝ)) (c := ((183 / 50 : Rat) : ℝ))
    (leaf_at data_073 (1419 / 400) (1441 / 400) rfl rfl certificate_073) (leaf_at data_074 (1441 / 400) (183 / 50) rfl rfl certificate_074)

theorem cover_070_074 : Covers ((339 / 100 : Rat) : ℝ) ((183 / 50 : Rat) : ℝ) := by
  exact covers_join (a := ((339 / 100 : Rat) : ℝ)) (b := ((1419 / 400 : Rat) : ℝ)) (c := ((183 / 50 : Rat) : ℝ))
    cover_070_072 cover_073_074

theorem cover_064_074 : Covers ((78 / 25 : Rat) : ℝ) ((183 / 50 : Rat) : ℝ) := by
  exact covers_join (a := ((78 / 25 : Rat) : ℝ)) (b := ((339 / 100 : Rat) : ℝ)) (c := ((183 / 50 : Rat) : ℝ))
    cover_064_069 cover_070_074

theorem cover_075_076 : Covers ((183 / 50 : Rat) : ℝ) ((1513 / 400 : Rat) : ℝ) := by
  exact covers_join (a := ((183 / 50 : Rat) : ℝ)) (b := ((93 / 25 : Rat) : ℝ)) (c := ((1513 / 400 : Rat) : ℝ))
    (leaf_at data_075 (183 / 50) (93 / 25) rfl rfl certificate_075) (leaf_at data_076 (93 / 25) (1513 / 400) rfl rfl certificate_076)

theorem cover_075_077 : Covers ((183 / 50 : Rat) : ℝ) ((1539 / 400 : Rat) : ℝ) := by
  exact covers_join (a := ((183 / 50 : Rat) : ℝ)) (b := ((1513 / 400 : Rat) : ℝ)) (c := ((1539 / 400 : Rat) : ℝ))
    cover_075_076 (leaf_at data_077 (1513 / 400) (1539 / 400) rfl rfl certificate_077)

theorem cover_078_079 : Covers ((1539 / 400 : Rat) : ℝ) ((797 / 200 : Rat) : ℝ) := by
  exact covers_join (a := ((1539 / 400 : Rat) : ℝ)) (b := ((783 / 200 : Rat) : ℝ)) (c := ((797 / 200 : Rat) : ℝ))
    (leaf_at data_078 (1539 / 400) (783 / 200) rfl rfl certificate_078) (leaf_at data_079 (783 / 200) (797 / 200) rfl rfl certificate_079)

theorem cover_075_079 : Covers ((183 / 50 : Rat) : ℝ) ((797 / 200 : Rat) : ℝ) := by
  exact covers_join (a := ((183 / 50 : Rat) : ℝ)) (b := ((1539 / 400 : Rat) : ℝ)) (c := ((797 / 200 : Rat) : ℝ))
    cover_075_077 cover_078_079

theorem cover_080_081 : Covers ((797 / 200 : Rat) : ℝ) ((41 / 10 : Rat) : ℝ) := by
  exact covers_join (a := ((797 / 200 : Rat) : ℝ)) (b := ((1619 / 400 : Rat) : ℝ)) (c := ((41 / 10 : Rat) : ℝ))
    (leaf_at data_080 (797 / 200) (1619 / 400) rfl rfl certificate_080) (leaf_at data_081 (1619 / 400) (41 / 10) rfl rfl certificate_081)

theorem cover_080_082 : Covers ((797 / 200 : Rat) : ℝ) ((829 / 200 : Rat) : ℝ) := by
  exact covers_join (a := ((797 / 200 : Rat) : ℝ)) (b := ((41 / 10 : Rat) : ℝ)) (c := ((829 / 200 : Rat) : ℝ))
    cover_080_081 (leaf_at data_082 (41 / 10) (829 / 200) rfl rfl certificate_082)

theorem cover_083_084 : Covers ((829 / 200 : Rat) : ℝ) ((21 / 5 : Rat) : ℝ) := by
  exact covers_join (a := ((829 / 200 : Rat) : ℝ)) (b := ((837 / 200 : Rat) : ℝ)) (c := ((21 / 5 : Rat) : ℝ))
    (leaf_at data_083 (829 / 200) (837 / 200) rfl rfl certificate_083) (leaf_at data_084 (837 / 200) (21 / 5) rfl rfl certificate_084)

theorem cover_080_084 : Covers ((797 / 200 : Rat) : ℝ) ((21 / 5 : Rat) : ℝ) := by
  exact covers_join (a := ((797 / 200 : Rat) : ℝ)) (b := ((829 / 200 : Rat) : ℝ)) (c := ((21 / 5 : Rat) : ℝ))
    cover_080_082 cover_083_084

theorem cover_075_084 : Covers ((183 / 50 : Rat) : ℝ) ((21 / 5 : Rat) : ℝ) := by
  exact covers_join (a := ((183 / 50 : Rat) : ℝ)) (b := ((797 / 200 : Rat) : ℝ)) (c := ((21 / 5 : Rat) : ℝ))
    cover_075_079 cover_080_084

theorem cover_064_084 : Covers ((78 / 25 : Rat) : ℝ) ((21 / 5 : Rat) : ℝ) := by
  exact covers_join (a := ((78 / 25 : Rat) : ℝ)) (b := ((183 / 50 : Rat) : ℝ)) (c := ((21 / 5 : Rat) : ℝ))
    cover_064_074 cover_075_084

theorem cover_043_084 : Covers ((1009 / 400 : Rat) : ℝ) ((21 / 5 : Rat) : ℝ) := by
  exact covers_join (a := ((1009 / 400 : Rat) : ℝ)) (b := ((78 / 25 : Rat) : ℝ)) (c := ((21 / 5 : Rat) : ℝ))
    cover_043_063 cover_064_084

theorem cover_000_084 : Covers ((21 / 10 : Rat) : ℝ) ((21 / 5 : Rat) : ℝ) := by
  exact covers_join (a := ((21 / 10 : Rat) : ℝ)) (b := ((1009 / 400 : Rat) : ℝ)) (c := ((21 / 5 : Rat) : ℝ))
    cover_000_042 cover_043_084

theorem covered : Covers (gridStart : ℝ) (gridEnd : ℝ) := by
  simpa only [gridStart, gridEnd] using cover_000_084

end Erdos1038.HighKPlatformConstantMerged85

section
namespace Erdos1038.HighKPlatformConstantTableCertificate
open Erdos1038 Set
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformConstantCell
open Erdos1038.HighKPlatformGlobalCrossingProbes
open Erdos1038.HighKPlatformGlobalCrossingCertificates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def asGlobalParameter
    (k : Icc (gridStart : ℝ) (gridEnd : ℝ)) :
    Icc (constantKBox.lo : ℝ) (constantKBox.hi : ℝ) :=
  ⟨k, by
    simpa [gridStart, gridEnd, constantKBox] using! k.property⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem constantCalibration_on_fullRange
    {ell : ℝ}
    (hell : ellBox.Contains ell) :
    ∀ k : Icc (gridStart : ℝ) (gridEnd : ℝ),
      PlatformConstantEdgeCalibration k (highKPlatformEdge .constant k)
        (constantCrossingPair.xMinus (asGlobalParameter k))
        (constantCrossingPair.xPlus (asGlobalParameter k))
        (-1 / platformExteriorWx k (highKPlatformEdge .constant k)
          (constantCrossingPair.xMinus (asGlobalParameter k)))
        (1 / platformExteriorWx k (highKPlatformEdge .constant k)
          (constantCrossingPair.xPlus (asGlobalParameter k)))
        (platformEffectiveConstant ell k (highKPlatformEdge .constant k)
          (constantCrossingPair.xMinus (asGlobalParameter k))
          (constantCrossingPair.xPlus (asGlobalParameter k))
          (-1 / platformExteriorWx k (highKPlatformEdge .constant k)
            (constantCrossingPair.xMinus (asGlobalParameter k)))
          (1 / platformExteriorWx k (highKPlatformEdge .constant k)
            (constantCrossingPair.xPlus (asGlobalParameter k)))) := by
  intro k
  obtain ⟨d, hcert, hk⟩ :=
    Erdos1038.HighKPlatformConstantMerged85.covered (k : ℝ) k.property
  let localK : Icc (d.kLo : ℝ) (d.kHi : ℝ) := ⟨k, hk⟩
  have hcal := constantCalibration_along_globalCrossingPair d hcert hell localK
  simpa [asGlobalParameter, localK] using! hcal
end Erdos1038.HighKPlatformConstantTableCertificate
end
section
namespace Erdos1038
noncomputable section
open Set RatInterval
open HighKPlatformFormula
open HighKPlatformGlobalCrossingProbes
open HighKPlatformGlobalCrossingCertificates
open HighKPlatformConstantCell
open HighKPlatformConstantTableCertificate
theorem L_mem_highKConstantEllBox : ellBox.Contains L := by
  have hbounds :
      (1834430475762661 / 10 ^ 15 : ℝ) ≤ L ∧
        L ≤ (1834430475762662 / 10 ^ 15 : ℝ) :=
    ⟨oneCut_global_certificate.2.2.2.2.1.le,
      oneCut_global_certificate.2.2.2.2.2.le⟩
  simpa [ellBox, RatInterval.Contains] using! hbounds
theorem highKConstantGlobalCalibrationCertificate :
    HighKConstantGlobalCalibrationCertificate := by
  intro k
  let kg : Icc (gridStart : ℝ) (gridEnd : ℝ) :=
    ⟨k, by
      simpa [gridStart, gridEnd, constantKBox] using! k.property⟩
  have h := constantCalibration_on_fullRange L_mem_highKConstantEllBox kg
  simpa [asGlobalParameter, kg] using! h
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
theorem highKTerminalRatioCover_certificate : HighKTerminalRatioCover := by
  intro k hk
  exact exists_terminalPlatformRatio_eq_of_twenty_one_fifths_lt hk
theorem mainTheorem_of_affine_constant_terminalBase_and_uniformFiniteJump
    (haffine : HighKAffineGlobalCalibrationCertificate)
    (hconstant : HighKConstantGlobalCalibrationCertificate)
    (hterminalBase : HighKTerminalBaseCertificate)
    (hfiniteJump : PlatformResidualMaterialUniformFiniteJumpCertificate) :
    MainTheorem :=
  mainTheorem_of_completePlatformRegimeCertificates haffine hconstant
    highKTerminalRatioCover_certificate hterminalBase hfiniteJump
theorem mainTheorem_of_affine_constant_terminalBase
    (haffine : HighKAffineGlobalCalibrationCertificate)
    (hconstant : HighKConstantGlobalCalibrationCertificate)
    (hterminalBase : HighKTerminalBaseCertificate) :
    MainTheorem :=
  mainTheorem_of_completePlatformRegimes haffine hconstant
    highKTerminalRatioCover_certificate hterminalBase
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
theorem mainTheorem_of_affine_terminalBase_and_uniformFiniteJump
    (haffine : HighKAffineGlobalCalibrationCertificate)
    (hterminalBase : HighKTerminalBaseCertificate)
    (hfiniteJump : PlatformResidualMaterialUniformFiniteJumpCertificate) :
    MainTheorem :=
  mainTheorem_of_affine_constant_terminalBase_and_uniformFiniteJump
    haffine highKConstantGlobalCalibrationCertificate hterminalBase hfiniteJump
theorem mainTheorem_of_affine_and_terminalBase
    (haffine : HighKAffineGlobalCalibrationCertificate)
    (hterminalBase : HighKTerminalBaseCertificate) :
    MainTheorem :=
  mainTheorem_of_affine_constant_terminalBase haffine
    highKConstantGlobalCalibrationCertificate hterminalBase
end
end Erdos1038
end
section
namespace Erdos1038
theorem mainTheorem : MainTheorem :=
  mainTheorem_of_affine_and_terminalBase
    highKAffineGlobalCalibrationCertificate
    highKTerminalBaseCertificate
end Erdos1038
end

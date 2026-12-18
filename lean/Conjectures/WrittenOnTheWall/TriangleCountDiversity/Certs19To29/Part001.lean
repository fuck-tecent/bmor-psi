import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs19To29.Part000

import Conjectures.WrittenOnTheWall.TriangleCountDiversity.EarBridge

namespace WrittenOnTheWallII.GraphConjecture384b.Certs19_29
open SimpleGraph Finset UniformCert JointCert OtherBridge EarBridge

 

theorem ear_23 {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hE : EarCore G) (hcard : (counts G).card = 23) :
    ∃ S : Finset α, Feasible G S ∧ (23 + 1) / 2 ≤ S.card := by
  obtain ⟨many, pivs, q, low, e₁, x, y, hmany, hpivs, hq3, hlow_imp, hnd, hmem1, hmem2, he₁, hx, hy, he₁x, he₁y, hxy, hNe₁, hq, hlow⟩ := ear_strata_cases G hE
  have hU_card : (core G \ pivots G).card = 21 - pivs.length := by
    have hpiv_sub : pivots G ⊆ core G := fun p hp => ((mem_pivots G).mp hp).1
    have hpiv_c : (pivots G).card = pivs.length := by
      have h1 : ((pivots G).image G.numTrianglesAtVertex).card = (pivots G).card := card_image_of_injOn (hE.inj_counts.mono fun v hv => hpiv_sub hv)
      have h2 : (pivots G).image G.numTrianglesAtVertex = pivs.toFinset := by ext t; simp only [List.mem_toFinset]; exact ⟨hmem2 t, hmem1 t⟩
      rw [← h1, h2, List.toFinset_card_of_nodup hnd]
    rw [card_sdiff_of_subset hpiv_sub, ← hpiv_c]; have := hE.card_eq; omega
  cases many
  · cases low
    · rcases hpivs with rfl | rfl | rfl | rfl <;> interval_cases q
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_0_0_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_0_1_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_0_2_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_0_3_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_0_4_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_0_5_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_0_6_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_0_7_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_0_8_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_0_9_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_0_10_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_0_11_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_0_12_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_0_13_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_0_14_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_0_15_ok
    · obtain ⟨hp_no2, hq1⟩ := hlow_imp rfl
      rcases hp_no2 with rfl | rfl <;> interval_cases q
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_0_16_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_0_17_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_0_18_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_0_19_ok
  · cases low
    · rcases hpivs with rfl | rfl | rfl | rfl <;> interval_cases q
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_1_0_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_1_1_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_1_2_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_1_3_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_1_4_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_1_5_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_1_6_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_1_7_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_1_8_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_1_9_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_1_10_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_1_11_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_1_12_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_1_13_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_1_14_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_1_15_ok
    · obtain ⟨hp_no2, hq1⟩ := hlow_imp rfl
      rcases hp_no2 with rfl | rfl <;> interval_cases q
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_1_16_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_1_17_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_1_18_ok
      · exact ear_dual_sound G hE hcard ⟨11, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_23_1_19_ok

 

def other_25_0_0 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 148716⟩, ⟨3, 148716⟩, ⟨4, 148716⟩, ⟨5, 198220⟩, ⟨6, 198220⟩, ⟨7, 238260⟩, ⟨8, 268290⟩, ⟨9, 268290⟩, ⟨10, 280445⟩, ⟨11, 287452⟩, ⟨12, 294888⟩, ⟨13, 294888⟩, ⟨14, 294888⟩, ⟨15, 294888⟩, ⟨16, 301895⟩, ⟨17, 304326⟩, ⟨18, 304326⟩, ⟨19, 304326⟩, ⟨20, 304326⟩, ⟨21, 304326⟩, ⟨22, 310332⟩, ⟨23, 310431⟩, ⟨24, 310431⟩]⟩
theorem split_Certs19_29_other_25_0_0_ok : checkOtherDual ⟨25, 0, [1], false, 8⟩ other_25_0_0 = true := by decide +kernel
def other_25_0_1 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨1, 148716⟩, ⟨3, 148716⟩, ⟨4, 148716⟩, ⟨5, 198220⟩, ⟨6, 198220⟩, ⟨7, 238260⟩, ⟨8, 268290⟩, ⟨9, 268290⟩, ⟨10, 287452⟩, ⟨11, 287452⟩, ⟨12, 301895⟩, ⟨13, 301895⟩, ⟨14, 301895⟩, ⟨15, 301895⟩, ⟨16, 301895⟩, ⟨17, 310332⟩, ⟨18, 310332⟩, ⟨19, 310332⟩, ⟨20, 310332⟩, ⟨21, 310332⟩, ⟨22, 310332⟩, ⟨23, 315051⟩, ⟨24, 315051⟩]⟩
theorem split_Certs19_29_other_25_0_1_ok : checkOtherDual ⟨25, 0, [2], false, 8⟩ other_25_0_1 = true := by decide +kernel
def other_25_0_2 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨1, 148716⟩, ⟨2, 148716⟩, ⟨4, 148716⟩, ⟨5, 198220⟩, ⟨6, 198220⟩, ⟨7, 238260⟩, ⟨8, 268290⟩, ⟨9, 268290⟩, ⟨10, 289311⟩, ⟨11, 303039⟩, ⟨12, 303039⟩, ⟨13, 306900⟩, ⟨14, 306900⟩, ⟨15, 313335⟩, ⟨16, 313335⟩, ⟨17, 313335⟩, ⟨18, 313335⟩, ⟨19, 313335⟩, ⟨20, 316767⟩, ⟨21, 316767⟩, ⟨22, 316767⟩, ⟨23, 316767⟩, ⟨24, 316767⟩]⟩
theorem split_Certs19_29_other_25_0_2_ok : checkOtherDual ⟨25, 0, [3], false, 8⟩ other_25_0_2 = true := by decide +kernel
def other_25_0_3 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 101388⟩, ⟨4, 101388⟩, ⟨5, 133420⟩, ⟨6, 133420⟩, ⟨7, 158445⟩, ⟨8, 176463⟩, ⟨9, 176463⟩, ⟨10, 180610⟩, ⟨11, 185615⟩, ⟨12, 189333⟩, ⟨13, 189333⟩, ⟨14, 189333⟩, ⟨15, 189333⟩, ⟨16, 194052⟩, ⟨17, 194943⟩, ⟨18, 194943⟩, ⟨19, 194943⟩, ⟨20, 194943⟩, ⟨21, 194943⟩, ⟨22, 198507⟩, ⟨23, 198507⟩, ⟨24, 198507⟩]⟩
theorem split_Certs19_29_other_25_0_3_ok : checkOtherDual ⟨25, 0, [1, 2], false, 8⟩ other_25_0_3 = true := by decide +kernel
def other_25_0_4 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 101388⟩, ⟨4, 101388⟩, ⟨5, 133420⟩, ⟨6, 133420⟩, ⟨7, 158445⟩, ⟨8, 165595⟩, ⟨9, 165595⟩, ⟨10, 165595⟩, ⟨11, 179037⟩, ⟨12, 179037⟩, ⟨13, 179037⟩, ⟨14, 179037⟩, ⟨15, 179037⟩, ⟨16, 188475⟩, ⟨17, 188475⟩, ⟨18, 188475⟩, ⟨19, 188475⟩, ⟨20, 188475⟩, ⟨21, 188475⟩, ⟨22, 194811⟩, ⟨23, 194811⟩, ⟨24, 194811⟩]⟩
theorem split_Certs19_29_other_25_0_4_ok : checkOtherDual ⟨25, 0, [1, 2], true, 8⟩ other_25_0_4 = true := by decide +kernel
def other_25_0_5 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 101388⟩, ⟨4, 101388⟩, ⟨5, 133420⟩, ⟨6, 133420⟩, ⟨7, 158445⟩, ⟨8, 176463⟩, ⟨9, 176463⟩, ⟨10, 180610⟩, ⟨11, 185615⟩, ⟨12, 189333⟩, ⟨13, 189333⟩, ⟨14, 189333⟩, ⟨15, 189333⟩, ⟨16, 194052⟩, ⟨17, 194943⟩, ⟨18, 194943⟩, ⟨19, 194943⟩, ⟨20, 194943⟩, ⟨21, 194943⟩, ⟨22, 198507⟩, ⟨23, 198507⟩, ⟨24, 198507⟩]⟩
theorem split_Certs19_29_other_25_0_5_ok : checkOtherDual ⟨25, 0, [1, 3], false, 8⟩ other_25_0_5 = true := by decide +kernel
def other_25_0_6 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨1, 101388⟩, ⟨4, 101388⟩, ⟨5, 133420⟩, ⟨6, 133420⟩, ⟨7, 158445⟩, ⟨8, 176463⟩, ⟨9, 176463⟩, ⟨10, 185615⟩, ⟨11, 185615⟩, ⟨12, 194052⟩, ⟨13, 194052⟩, ⟨14, 194052⟩, ⟨15, 194052⟩, ⟨16, 194052⟩, ⟨17, 198771⟩, ⟨18, 198771⟩, ⟨19, 198771⟩, ⟨20, 198771⟩, ⟨21, 198771⟩, ⟨22, 198771⟩, ⟨23, 201279⟩, ⟨24, 201279⟩]⟩
theorem split_Certs19_29_other_25_0_6_ok : checkOtherDual ⟨25, 0, [2, 3], false, 8⟩ other_25_0_6 = true := by decide +kernel
def other_25_0_7 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 67340⟩, ⟨5, 87360⟩, ⟨6, 87360⟩, ⟨7, 102375⟩, ⟨8, 112671⟩, ⟨9, 112671⟩, ⟨10, 113100⟩, ⟨11, 116532⟩, ⟨12, 118215⟩, ⟨13, 118215⟩, ⟨14, 118215⟩, ⟨15, 118215⟩, ⟨16, 121251⟩, ⟨17, 121449⟩, ⟨18, 121449⟩, ⟨19, 121449⟩, ⟨20, 121449⟩, ⟨21, 121449⟩, ⟨22, 123459⟩, ⟨23, 123459⟩, ⟨24, 123459⟩]⟩
theorem split_Certs19_29_other_25_0_7_ok : checkOtherDual ⟨25, 0, [1, 2, 3], false, 8⟩ other_25_0_7 = true := by decide +kernel
def other_25_0_8 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 67340⟩, ⟨5, 87360⟩, ⟨6, 87360⟩, ⟨7, 102375⟩, ⟨8, 104520⟩, ⟨9, 104520⟩, ⟨10, 104520⟩, ⟨11, 112671⟩, ⟨12, 112671⟩, ⟨13, 112671⟩, ⟨14, 112671⟩, ⟨15, 112671⟩, ⟨16, 118215⟩, ⟨17, 118215⟩, ⟨18, 118215⟩, ⟨19, 118215⟩, ⟨20, 118215⟩, ⟨21, 118215⟩, ⟨22, 121779⟩, ⟨23, 121779⟩, ⟨24, 121779⟩]⟩
theorem split_Certs19_29_other_25_0_8_ok : checkOtherDual ⟨25, 0, [1, 2, 3], true, 8⟩ other_25_0_8 = true := by decide +kernel
def other_25_1_0 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨1, 193800⟩, ⟨3, 148716⟩, ⟨4, 148716⟩, ⟨5, 198220⟩, ⟨6, 198220⟩, ⟨7, 238260⟩, ⟨8, 268290⟩, ⟨9, 268290⟩, ⟨10, 287452⟩, ⟨11, 287452⟩, ⟨12, 301895⟩, ⟨13, 301895⟩, ⟨14, 301895⟩, ⟨15, 301895⟩, ⟨16, 301895⟩, ⟨17, 310332⟩, ⟨18, 310332⟩, ⟨19, 310332⟩, ⟨20, 310332⟩, ⟨21, 310332⟩, ⟨22, 310332⟩, ⟨23, 315051⟩, ⟨24, 315051⟩]⟩
theorem split_Certs19_29_other_25_1_0_ok : checkOtherDual ⟨25, 1, [2], false, 8⟩ other_25_1_0 = true := by decide +kernel
def other_25_1_1 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨1, 193800⟩, ⟨2, 148716⟩, ⟨4, 148716⟩, ⟨5, 198220⟩, ⟨6, 198220⟩, ⟨7, 238260⟩, ⟨8, 268290⟩, ⟨9, 268290⟩, ⟨10, 289311⟩, ⟨11, 303039⟩, ⟨12, 303039⟩, ⟨13, 306900⟩, ⟨14, 306900⟩, ⟨15, 313335⟩, ⟨16, 313335⟩, ⟨17, 313335⟩, ⟨18, 313335⟩, ⟨19, 313335⟩, ⟨20, 316767⟩, ⟨21, 316767⟩, ⟨22, 316767⟩, ⟨23, 316767⟩, ⟨24, 316767⟩]⟩
theorem split_Certs19_29_other_25_1_1_ok : checkOtherDual ⟨25, 1, [3], false, 8⟩ other_25_1_1 = true := by decide +kernel
def other_25_1_2 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨1, 127908⟩, ⟨4, 101388⟩, ⟨5, 133420⟩, ⟨6, 133420⟩, ⟨7, 158445⟩, ⟨8, 176463⟩, ⟨9, 176463⟩, ⟨10, 185615⟩, ⟨11, 185615⟩, ⟨12, 194052⟩, ⟨13, 194052⟩, ⟨14, 194052⟩, ⟨15, 194052⟩, ⟨16, 194052⟩, ⟨17, 198771⟩, ⟨18, 198771⟩, ⟨19, 198771⟩, ⟨20, 198771⟩, ⟨21, 198771⟩, ⟨22, 198771⟩, ⟨23, 201279⟩, ⟨24, 201279⟩]⟩
theorem split_Certs19_29_other_25_1_2_ok : checkOtherDual ⟨25, 1, [2, 3], false, 8⟩ other_25_1_2 = true := by decide +kernel
def other_25_2_0 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 101388⟩, ⟨4, 101388⟩, ⟨5, 133420⟩, ⟨6, 133420⟩, ⟨7, 158445⟩, ⟨8, 176463⟩, ⟨9, 176463⟩, ⟨10, 185615⟩, ⟨11, 185615⟩, ⟨12, 194052⟩, ⟨13, 194052⟩, ⟨14, 194052⟩, ⟨15, 194052⟩, ⟨16, 194052⟩, ⟨17, 198771⟩, ⟨18, 198771⟩, ⟨19, 198771⟩, ⟨20, 198771⟩, ⟨21, 198771⟩, ⟨22, 198771⟩, ⟨23, 201279⟩, ⟨24, 201279⟩]⟩
theorem split_Certs19_29_other_25_2_0_ok : checkOtherDual ⟨25, 2, [2], false, 8⟩ other_25_2_0 = true := by decide +kernel
def other_25_2_1 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 101388⟩, ⟨4, 101388⟩, ⟨5, 133420⟩, ⟨6, 133420⟩, ⟨7, 158445⟩, ⟨8, 176463⟩, ⟨9, 176463⟩, ⟨10, 188475⟩, ⟨11, 195867⟩, ⟨12, 195867⟩, ⟨13, 197055⟩, ⟨14, 197055⟩, ⟨15, 200487⟩, ⟨16, 200487⟩, ⟨17, 200487⟩, ⟨18, 200487⟩, ⟨19, 200487⟩, ⟨20, 202203⟩, ⟨21, 202203⟩, ⟨22, 202203⟩, ⟨23, 202203⟩, ⟨24, 202203⟩]⟩
theorem split_Certs19_29_other_25_2_1_ok : checkOtherDual ⟨25, 2, [3], false, 8⟩ other_25_2_1 = true := by decide +kernel
def other_25_2_2 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 67340⟩, ⟨5, 87360⟩, ⟨6, 87360⟩, ⟨7, 102375⟩, ⟨8, 112671⟩, ⟨9, 112671⟩, ⟨10, 116532⟩, ⟨11, 116532⟩, ⟨12, 121251⟩, ⟨13, 121251⟩, ⟨14, 121251⟩, ⟨15, 121251⟩, ⟨16, 121251⟩, ⟨17, 123759⟩, ⟨18, 123759⟩, ⟨19, 123759⟩, ⟨20, 123759⟩, ⟨21, 123759⟩, ⟨22, 123759⟩, ⟨23, 125013⟩, ⟨24, 125013⟩]⟩
theorem split_Certs19_29_other_25_2_2_ok : checkOtherDual ⟨25, 2, [2, 3], false, 8⟩ other_25_2_2 = true := by decide +kernel
def ear_25_0_0 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 148716⟩, ⟨3, 148716⟩, ⟨4, 148716⟩, ⟨5, 198220⟩, ⟨6, 198220⟩, ⟨7, 230252⟩, ⟨8, 263285⟩, ⟨9, 263285⟩, ⟨10, 263285⟩, ⟨11, 263285⟩, ⟨12, 286308⟩, ⟨13, 286308⟩, ⟨14, 286308⟩, ⟨15, 286308⟩, ⟨16, 286308⟩, ⟨17, 301323⟩, ⟨18, 301323⟩, ⟨19, 301323⟩, ⟨20, 301323⟩, ⟨21, 301323⟩, ⟨22, 301323⟩, ⟨23, 310431⟩, ⟨24, 310431⟩]⟩
theorem split_Certs19_29_ear_25_0_0_ok : checkEarDual ⟨25, false, [], 0, false, 8⟩ ear_25_0_0 = true := by decide +kernel
def ear_25_0_1 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 148716⟩, ⟨3, 148716⟩, ⟨4, 148716⟩, ⟨5, 198220⟩, ⟨6, 198220⟩, ⟨7, 237116⟩, ⟨8, 261140⟩, ⟨9, 261140⟩, ⟨10, 261140⟩, ⟨11, 261140⟩, ⟨12, 281160⟩, ⟨13, 281160⟩, ⟨14, 281160⟩, ⟨15, 281160⟩, ⟨16, 281160⟩, ⟨17, 296175⟩, ⟨18, 296175⟩, ⟨19, 296175⟩, ⟨20, 296175⟩, ⟨21, 296175⟩, ⟨22, 296175⟩, ⟨23, 306471⟩, ⟨24, 306471⟩]⟩
theorem split_Certs19_29_ear_25_0_1_ok : checkEarDual ⟨25, false, [], 1, false, 8⟩ ear_25_0_1 = true := by decide +kernel
def ear_25_0_2 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 148716⟩, ⟨3, 148716⟩, ⟨4, 148716⟩, ⟨5, 198220⟩, ⟨6, 198220⟩, ⟨7, 237116⟩, ⟨8, 261140⟩, ⟨9, 261140⟩, ⟨10, 281160⟩, ⟨11, 281160⟩, ⟨12, 296175⟩, ⟨13, 296175⟩, ⟨14, 306471⟩, ⟨15, 306471⟩, ⟨16, 312939⟩, ⟨17, 312939⟩, ⟨18, 313335⟩, ⟨19, 316635⟩, ⟨20, 316767⟩, ⟨21, 316767⟩, ⟨22, 316767⟩, ⟨23, 316767⟩, ⟨24, 316767⟩]⟩
theorem split_Certs19_29_ear_25_0_2_ok : checkEarDual ⟨25, false, [], 2, false, 8⟩ ear_25_0_2 = true := by decide +kernel
def ear_25_0_3 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 148716⟩, ⟨3, 148716⟩, ⟨4, 148716⟩, ⟨5, 198220⟩, ⟨6, 198220⟩, ⟨7, 238260⟩, ⟨8, 261140⟩, ⟨9, 268290⟩, ⟨10, 289311⟩, ⟨11, 295460⟩, ⟨12, 303039⟩, ⟨13, 306900⟩, ⟨14, 306900⟩, ⟨15, 306900⟩, ⟨16, 306900⟩, ⟨17, 313335⟩, ⟨18, 313335⟩, ⟨19, 313335⟩, ⟨20, 313335⟩, ⟨21, 313335⟩, ⟨22, 313335⟩, ⟨23, 316767⟩, ⟨24, 316767⟩]⟩
theorem split_Certs19_29_ear_25_0_3_ok : checkEarDual ⟨25, false, [], 3, false, 8⟩ ear_25_0_3 = true := by decide +kernel
def ear_25_0_4 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 101388⟩, ⟨4, 101388⟩, ⟨5, 133420⟩, ⟨6, 133420⟩, ⟨7, 153440⟩, ⟨8, 173460⟩, ⟨9, 173460⟩, ⟨10, 173460⟩, ⟨11, 173460⟩, ⟨12, 186759⟩, ⟨13, 186759⟩, ⟨14, 186759⟩, ⟨15, 186759⟩, ⟨16, 186759⟩, ⟨17, 194943⟩, ⟨18, 194943⟩, ⟨19, 194943⟩, ⟨20, 194943⟩, ⟨21, 194943⟩, ⟨22, 194943⟩, ⟨23, 199563⟩, ⟨24, 199563⟩]⟩
theorem split_Certs19_29_ear_25_0_4_ok : checkEarDual ⟨25, false, [2], 0, false, 8⟩ ear_25_0_4 = true := by decide +kernel
def ear_25_0_5 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 101388⟩, ⟨4, 101388⟩, ⟨5, 133420⟩, ⟨6, 133420⟩, ⟨7, 156300⟩, ⟨8, 171315⟩, ⟨9, 171315⟩, ⟨10, 171315⟩, ⟨11, 171315⟩, ⟨12, 183327⟩, ⟨13, 183327⟩, ⟨14, 183327⟩, ⟨15, 183327⟩, ⟨16, 183327⟩, ⟨17, 191907⟩, ⟨18, 191907⟩, ⟨19, 191907⟩, ⟨20, 191907⟩, ⟨21, 191907⟩, ⟨22, 191907⟩, ⟨23, 197451⟩, ⟨24, 197451⟩]⟩
theorem split_Certs19_29_ear_25_0_5_ok : checkEarDual ⟨25, false, [2], 1, false, 8⟩ ear_25_0_5 = true := by decide +kernel
def ear_25_0_6 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 101388⟩, ⟨4, 101388⟩, ⟨5, 133420⟩, ⟨6, 133420⟩, ⟨7, 156300⟩, ⟨8, 171315⟩, ⟨9, 171315⟩, ⟨10, 183327⟩, ⟨11, 183327⟩, ⟨12, 190620⟩, ⟨13, 191907⟩, ⟨14, 194052⟩, ⟨15, 194052⟩, ⟨16, 194052⟩, ⟨17, 197055⟩, ⟨18, 198771⟩, ⟨19, 198771⟩, ⟨20, 198771⟩, ⟨21, 198771⟩, ⟨22, 198771⟩, ⟨23, 200487⟩, ⟨24, 201279⟩]⟩
theorem split_Certs19_29_ear_25_0_6_ok : checkEarDual ⟨25, false, [2], 2, false, 8⟩ ear_25_0_6 = true := by decide +kernel
def ear_25_0_7 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 101388⟩, ⟨4, 101388⟩, ⟨5, 133420⟩, ⟨6, 133420⟩, ⟨7, 158445⟩, ⟨8, 171315⟩, ⟨9, 176463⟩, ⟨10, 185615⟩, ⟨11, 185615⟩, ⟨12, 190620⟩, ⟨13, 194052⟩, ⟨14, 194052⟩, ⟨15, 194052⟩, ⟨16, 194052⟩, ⟨17, 197055⟩, ⟨18, 198771⟩, ⟨19, 198771⟩, ⟨20, 198771⟩, ⟨21, 198771⟩, ⟨22, 198771⟩, ⟨23, 200487⟩, ⟨24, 201279⟩]⟩
theorem split_Certs19_29_ear_25_0_7_ok : checkEarDual ⟨25, false, [2], 3, false, 8⟩ ear_25_0_7 = true := by decide +kernel
def ear_25_0_8 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 101388⟩, ⟨4, 101388⟩, ⟨5, 133420⟩, ⟨6, 133420⟩, ⟨7, 153440⟩, ⟨8, 173460⟩, ⟨9, 173460⟩, ⟨10, 173460⟩, ⟨11, 173460⟩, ⟨12, 186759⟩, ⟨13, 186759⟩, ⟨14, 186759⟩, ⟨15, 186759⟩, ⟨16, 186759⟩, ⟨17, 194943⟩, ⟨18, 194943⟩, ⟨19, 194943⟩, ⟨20, 194943⟩, ⟨21, 194943⟩, ⟨22, 194943⟩, ⟨23, 199563⟩, ⟨24, 199563⟩]⟩
theorem split_Certs19_29_ear_25_0_8_ok : checkEarDual ⟨25, false, [3], 0, false, 8⟩ ear_25_0_8 = true := by decide +kernel
def ear_25_0_9 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 101388⟩, ⟨4, 101388⟩, ⟨5, 133420⟩, ⟨6, 133420⟩, ⟨7, 156300⟩, ⟨8, 171315⟩, ⟨9, 171315⟩, ⟨10, 171315⟩, ⟨11, 171315⟩, ⟨12, 183327⟩, ⟨13, 183327⟩, ⟨14, 183327⟩, ⟨15, 183327⟩, ⟨16, 183327⟩, ⟨17, 191907⟩, ⟨18, 191907⟩, ⟨19, 191907⟩, ⟨20, 191907⟩, ⟨21, 191907⟩, ⟨22, 191907⟩, ⟨23, 197451⟩, ⟨24, 197451⟩]⟩
theorem split_Certs19_29_ear_25_0_9_ok : checkEarDual ⟨25, false, [3], 1, false, 8⟩ ear_25_0_9 = true := by decide +kernel
def ear_25_0_10 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 101388⟩, ⟨4, 101388⟩, ⟨5, 133420⟩, ⟨6, 133420⟩, ⟨7, 156300⟩, ⟨8, 171315⟩, ⟨9, 171315⟩, ⟨10, 183327⟩, ⟨11, 183327⟩, ⟨12, 190620⟩, ⟨13, 191907⟩, ⟨14, 197055⟩, ⟨15, 197055⟩, ⟨16, 197055⟩, ⟨17, 197055⟩, ⟨18, 200487⟩, ⟨19, 200487⟩, ⟨20, 200487⟩, ⟨21, 200487⟩, ⟨22, 200487⟩, ⟨23, 200487⟩, ⟨24, 202203⟩]⟩
theorem split_Certs19_29_ear_25_0_10_ok : checkEarDual ⟨25, false, [3], 2, false, 8⟩ ear_25_0_10 = true := by decide +kernel
def ear_25_0_11 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 101388⟩, ⟨4, 101388⟩, ⟨5, 133420⟩, ⟨6, 133420⟩, ⟨7, 158445⟩, ⟨8, 171315⟩, ⟨9, 176463⟩, ⟨10, 188475⟩, ⟨11, 190620⟩, ⟨12, 190620⟩, ⟨13, 197055⟩, ⟨14, 197055⟩, ⟨15, 197055⟩, ⟨16, 197055⟩, ⟨17, 197055⟩, ⟨18, 200487⟩, ⟨19, 200487⟩, ⟨20, 200487⟩, ⟨21, 200487⟩, ⟨22, 200487⟩, ⟨23, 200487⟩, ⟨24, 202203⟩]⟩
theorem split_Certs19_29_ear_25_0_11_ok : checkEarDual ⟨25, false, [3], 3, false, 8⟩ ear_25_0_11 = true := by decide +kernel
def ear_25_0_12 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 67340⟩, ⟨5, 87360⟩, ⟨6, 87360⟩, ⟨7, 99372⟩, ⟨8, 110955⟩, ⟨9, 110955⟩, ⟨10, 110955⟩, ⟨11, 110955⟩, ⟨12, 118215⟩, ⟨13, 118215⟩, ⟨14, 118215⟩, ⟨15, 118215⟩, ⟨16, 118215⟩, ⟨17, 122373⟩, ⟨18, 122373⟩, ⟨19, 122373⟩, ⟨20, 122373⟩, ⟨21, 122373⟩, ⟨22, 122373⟩, ⟨23, 124515⟩, ⟨24, 124515⟩]⟩
theorem split_Certs19_29_ear_25_0_12_ok : checkEarDual ⟨25, false, [2, 3], 0, false, 8⟩ ear_25_0_12 = true := by decide +kernel
def ear_25_0_13 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 67340⟩, ⟨5, 87360⟩, ⟨6, 87360⟩, ⟨7, 100230⟩, ⟨8, 109239⟩, ⟨9, 109239⟩, ⟨10, 109239⟩, ⟨11, 109239⟩, ⟨12, 116103⟩, ⟨13, 116103⟩, ⟨14, 116103⟩, ⟨15, 116103⟩, ⟨16, 116103⟩, ⟨17, 120723⟩, ⟨18, 120723⟩, ⟨19, 120723⟩, ⟨20, 120723⟩, ⟨21, 120723⟩, ⟨22, 120723⟩, ⟨23, 123495⟩, ⟨24, 123495⟩]⟩
theorem split_Certs19_29_ear_25_0_13_ok : checkEarDual ⟨25, false, [2, 3], 1, false, 8⟩ ear_25_0_13 = true := by decide +kernel
def ear_25_0_14 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 67340⟩, ⟨5, 87360⟩, ⟨6, 87360⟩, ⟨7, 100230⟩, ⟨8, 109239⟩, ⟨9, 109239⟩, ⟨10, 116103⟩, ⟨11, 116103⟩, ⟨12, 119535⟩, ⟨13, 120723⟩, ⟨14, 121251⟩, ⟨15, 121251⟩, ⟨16, 121251⟩, ⟨17, 122967⟩, ⟨18, 123759⟩, ⟨19, 123759⟩, ⟨20, 123759⟩, ⟨21, 123759⟩, ⟨22, 123759⟩, ⟨23, 124683⟩, ⟨24, 125013⟩]⟩
theorem split_Certs19_29_ear_25_0_14_ok : checkEarDual ⟨25, false, [2, 3], 2, false, 8⟩ ear_25_0_14 = true := by decide +kernel
def ear_25_0_15 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 67340⟩, ⟨5, 87360⟩, ⟨6, 87360⟩, ⟨7, 102375⟩, ⟨8, 109239⟩, ⟨9, 112671⟩, ⟨10, 116532⟩, ⟨11, 116532⟩, ⟨12, 119535⟩, ⟨13, 121251⟩, ⟨14, 121251⟩, ⟨15, 121251⟩, ⟨16, 121251⟩, ⟨17, 122967⟩, ⟨18, 123759⟩, ⟨19, 123759⟩, ⟨20, 123759⟩, ⟨21, 123759⟩, ⟨22, 123759⟩, ⟨23, 124683⟩, ⟨24, 125013⟩]⟩
theorem split_Certs19_29_ear_25_0_15_ok : checkEarDual ⟨25, false, [2, 3], 3, false, 8⟩ ear_25_0_15 = true := by decide +kernel
def ear_25_0_16 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 244188⟩, ⟨3, 148716⟩, ⟨4, 148716⟩, ⟨5, 185844⟩, ⟨6, 198220⟩, ⟨7, 230252⟩, ⟨8, 263285⟩, ⟨9, 263285⟩, ⟨10, 263285⟩, ⟨11, 263285⟩, ⟨12, 286308⟩, ⟨13, 286308⟩, ⟨14, 286308⟩, ⟨15, 286308⟩, ⟨16, 286308⟩, ⟨17, 301323⟩, ⟨18, 301323⟩, ⟨19, 301323⟩, ⟨20, 301323⟩, ⟨21, 301323⟩, ⟨22, 301323⟩, ⟨23, 310431⟩, ⟨24, 310431⟩]⟩
theorem split_Certs19_29_ear_25_0_16_ok : checkEarDual ⟨25, false, [], 0, true, 8⟩ ear_25_0_16 = true := by decide +kernel
def ear_25_0_17 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 193800⟩, ⟨3, 148716⟩, ⟨4, 148716⟩, ⟨5, 185844⟩, ⟨6, 198220⟩, ⟨7, 230252⟩, ⟨8, 261140⟩, ⟨9, 261140⟩, ⟨10, 261140⟩, ⟨11, 261140⟩, ⟨12, 281160⟩, ⟨13, 281160⟩, ⟨14, 281160⟩, ⟨15, 281160⟩, ⟨16, 281160⟩, ⟨17, 296175⟩, ⟨18, 296175⟩, ⟨19, 296175⟩, ⟨20, 296175⟩, ⟨21, 296175⟩, ⟨22, 296175⟩, ⟨23, 306471⟩, ⟨24, 306471⟩]⟩
theorem split_Certs19_29_ear_25_0_17_ok : checkEarDual ⟨25, false, [], 1, true, 8⟩ ear_25_0_17 = true := by decide +kernel
def ear_25_0_18 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 159732⟩, ⟨4, 101388⟩, ⟨5, 125412⟩, ⟨6, 133420⟩, ⟨7, 153440⟩, ⟨8, 173460⟩, ⟨9, 173460⟩, ⟨10, 173460⟩, ⟨11, 173460⟩, ⟨12, 186759⟩, ⟨13, 186759⟩, ⟨14, 186759⟩, ⟨15, 186759⟩, ⟨16, 186759⟩, ⟨17, 194943⟩, ⟨18, 194943⟩, ⟨19, 194943⟩, ⟨20, 194943⟩, ⟨21, 194943⟩, ⟨22, 194943⟩, ⟨23, 199563⟩, ⟨24, 199563⟩]⟩
theorem split_Certs19_29_ear_25_0_18_ok : checkEarDual ⟨25, false, [3], 0, true, 8⟩ ear_25_0_18 = true := by decide +kernel
def ear_25_0_19 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 127908⟩, ⟨4, 101388⟩, ⟨5, 125412⟩, ⟨6, 133420⟩, ⟨7, 153440⟩, ⟨8, 171315⟩, ⟨9, 171315⟩, ⟨10, 171315⟩, ⟨11, 171315⟩, ⟨12, 183327⟩, ⟨13, 183327⟩, ⟨14, 183327⟩, ⟨15, 183327⟩, ⟨16, 183327⟩, ⟨17, 191907⟩, ⟨18, 191907⟩, ⟨19, 191907⟩, ⟨20, 191907⟩, ⟨21, 191907⟩, ⟨22, 191907⟩, ⟨23, 197451⟩, ⟨24, 197451⟩]⟩
theorem split_Certs19_29_ear_25_0_19_ok : checkEarDual ⟨25, false, [3], 1, true, 8⟩ ear_25_0_19 = true := by decide +kernel
def ear_25_1_0 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 148716⟩, ⟨3, 148716⟩, ⟨4, 148716⟩, ⟨5, 198220⟩, ⟨6, 198220⟩, ⟨7, 230252⟩, ⟨8, 263285⟩, ⟨9, 263285⟩, ⟨10, 263285⟩, ⟨11, 263285⟩, ⟨12, 286308⟩, ⟨13, 286308⟩, ⟨14, 286308⟩, ⟨15, 286308⟩, ⟨16, 286308⟩, ⟨17, 301323⟩, ⟨18, 301323⟩, ⟨19, 301323⟩, ⟨20, 301323⟩, ⟨21, 301323⟩, ⟨22, 301323⟩, ⟨23, 310431⟩, ⟨24, 310431⟩]⟩
theorem split_Certs19_29_ear_25_1_0_ok : checkEarDual ⟨25, true, [], 0, false, 8⟩ ear_25_1_0 = true := by decide +kernel
def ear_25_1_1 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 148716⟩, ⟨3, 148716⟩, ⟨4, 148716⟩, ⟨5, 198220⟩, ⟨6, 198220⟩, ⟨7, 237116⟩, ⟨8, 261140⟩, ⟨9, 261140⟩, ⟨10, 261140⟩, ⟨11, 261140⟩, ⟨12, 281160⟩, ⟨13, 281160⟩, ⟨14, 281160⟩, ⟨15, 281160⟩, ⟨16, 281160⟩, ⟨17, 296175⟩, ⟨18, 296175⟩, ⟨19, 296175⟩, ⟨20, 296175⟩, ⟨21, 296175⟩, ⟨22, 296175⟩, ⟨23, 306471⟩, ⟨24, 306471⟩]⟩
theorem split_Certs19_29_ear_25_1_1_ok : checkEarDual ⟨25, true, [], 1, false, 8⟩ ear_25_1_1 = true := by decide +kernel
def ear_25_1_2 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 148716⟩, ⟨3, 148716⟩, ⟨4, 148716⟩, ⟨5, 198220⟩, ⟨6, 198220⟩, ⟨7, 237116⟩, ⟨8, 261140⟩, ⟨9, 261140⟩, ⟨10, 281160⟩, ⟨11, 281160⟩, ⟨12, 296175⟩, ⟨13, 296175⟩, ⟨14, 306471⟩, ⟨15, 306471⟩, ⟨16, 306900⟩, ⟨17, 312939⟩, ⟨18, 313335⟩, ⟨19, 313335⟩, ⟨20, 313335⟩, ⟨21, 313335⟩, ⟨22, 313335⟩, ⟨23, 316767⟩, ⟨24, 316767⟩]⟩
theorem split_Certs19_29_ear_25_1_2_ok : checkEarDual ⟨25, true, [], 2, false, 8⟩ ear_25_1_2 = true := by decide +kernel
def ear_25_1_3 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 148716⟩, ⟨3, 148716⟩, ⟨4, 148716⟩, ⟨5, 198220⟩, ⟨6, 198220⟩, ⟨7, 238260⟩, ⟨8, 261140⟩, ⟨9, 268290⟩, ⟨10, 289311⟩, ⟨11, 295460⟩, ⟨12, 303039⟩, ⟨13, 306900⟩, ⟨14, 306900⟩, ⟨15, 306900⟩, ⟨16, 306900⟩, ⟨17, 313335⟩, ⟨18, 313335⟩, ⟨19, 313335⟩, ⟨20, 313335⟩, ⟨21, 313335⟩, ⟨22, 313335⟩, ⟨23, 316767⟩, ⟨24, 316767⟩]⟩
theorem split_Certs19_29_ear_25_1_3_ok : checkEarDual ⟨25, true, [], 3, false, 8⟩ ear_25_1_3 = true := by decide +kernel
def ear_25_1_4 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 101388⟩, ⟨4, 101388⟩, ⟨5, 133420⟩, ⟨6, 133420⟩, ⟨7, 153440⟩, ⟨8, 173460⟩, ⟨9, 173460⟩, ⟨10, 173460⟩, ⟨11, 173460⟩, ⟨12, 186759⟩, ⟨13, 186759⟩, ⟨14, 186759⟩, ⟨15, 186759⟩, ⟨16, 186759⟩, ⟨17, 194943⟩, ⟨18, 194943⟩, ⟨19, 194943⟩, ⟨20, 194943⟩, ⟨21, 194943⟩, ⟨22, 194943⟩, ⟨23, 199563⟩, ⟨24, 199563⟩]⟩
theorem split_Certs19_29_ear_25_1_4_ok : checkEarDual ⟨25, true, [2], 0, false, 8⟩ ear_25_1_4 = true := by decide +kernel
def ear_25_1_5 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 101388⟩, ⟨4, 101388⟩, ⟨5, 133420⟩, ⟨6, 133420⟩, ⟨7, 156300⟩, ⟨8, 171315⟩, ⟨9, 171315⟩, ⟨10, 171315⟩, ⟨11, 171315⟩, ⟨12, 183327⟩, ⟨13, 183327⟩, ⟨14, 183327⟩, ⟨15, 183327⟩, ⟨16, 183327⟩, ⟨17, 191907⟩, ⟨18, 191907⟩, ⟨19, 191907⟩, ⟨20, 191907⟩, ⟨21, 191907⟩, ⟨22, 191907⟩, ⟨23, 197451⟩, ⟨24, 197451⟩]⟩
theorem split_Certs19_29_ear_25_1_5_ok : checkEarDual ⟨25, true, [2], 1, false, 8⟩ ear_25_1_5 = true := by decide +kernel
def ear_25_1_6 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 101388⟩, ⟨4, 101388⟩, ⟨5, 133420⟩, ⟨6, 133420⟩, ⟨7, 156300⟩, ⟨8, 171315⟩, ⟨9, 171315⟩, ⟨10, 183327⟩, ⟨11, 183327⟩, ⟨12, 190620⟩, ⟨13, 191907⟩, ⟨14, 194052⟩, ⟨15, 194052⟩, ⟨16, 194052⟩, ⟨17, 197055⟩, ⟨18, 198771⟩, ⟨19, 198771⟩, ⟨20, 198771⟩, ⟨21, 198771⟩, ⟨22, 198771⟩, ⟨23, 200487⟩, ⟨24, 201279⟩]⟩
theorem split_Certs19_29_ear_25_1_6_ok : checkEarDual ⟨25, true, [2], 2, false, 8⟩ ear_25_1_6 = true := by decide +kernel
def ear_25_1_7 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 101388⟩, ⟨4, 101388⟩, ⟨5, 133420⟩, ⟨6, 133420⟩, ⟨7, 158445⟩, ⟨8, 171315⟩, ⟨9, 176463⟩, ⟨10, 185615⟩, ⟨11, 185615⟩, ⟨12, 190620⟩, ⟨13, 194052⟩, ⟨14, 194052⟩, ⟨15, 194052⟩, ⟨16, 194052⟩, ⟨17, 197055⟩, ⟨18, 198771⟩, ⟨19, 198771⟩, ⟨20, 198771⟩, ⟨21, 198771⟩, ⟨22, 198771⟩, ⟨23, 200487⟩, ⟨24, 201279⟩]⟩
theorem split_Certs19_29_ear_25_1_7_ok : checkEarDual ⟨25, true, [2], 3, false, 8⟩ ear_25_1_7 = true := by decide +kernel
def ear_25_1_8 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 101388⟩, ⟨4, 101388⟩, ⟨5, 133420⟩, ⟨6, 133420⟩, ⟨7, 153440⟩, ⟨8, 173460⟩, ⟨9, 173460⟩, ⟨10, 173460⟩, ⟨11, 173460⟩, ⟨12, 186759⟩, ⟨13, 186759⟩, ⟨14, 186759⟩, ⟨15, 186759⟩, ⟨16, 186759⟩, ⟨17, 194943⟩, ⟨18, 194943⟩, ⟨19, 194943⟩, ⟨20, 194943⟩, ⟨21, 194943⟩, ⟨22, 194943⟩, ⟨23, 199563⟩, ⟨24, 199563⟩]⟩
theorem split_Certs19_29_ear_25_1_8_ok : checkEarDual ⟨25, true, [3], 0, false, 8⟩ ear_25_1_8 = true := by decide +kernel
def ear_25_1_9 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 101388⟩, ⟨4, 101388⟩, ⟨5, 133420⟩, ⟨6, 133420⟩, ⟨7, 156300⟩, ⟨8, 171315⟩, ⟨9, 171315⟩, ⟨10, 171315⟩, ⟨11, 171315⟩, ⟨12, 183327⟩, ⟨13, 183327⟩, ⟨14, 183327⟩, ⟨15, 183327⟩, ⟨16, 183327⟩, ⟨17, 191907⟩, ⟨18, 191907⟩, ⟨19, 191907⟩, ⟨20, 191907⟩, ⟨21, 191907⟩, ⟨22, 191907⟩, ⟨23, 197451⟩, ⟨24, 197451⟩]⟩
theorem split_Certs19_29_ear_25_1_9_ok : checkEarDual ⟨25, true, [3], 1, false, 8⟩ ear_25_1_9 = true := by decide +kernel
def ear_25_1_10 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 101388⟩, ⟨4, 101388⟩, ⟨5, 133420⟩, ⟨6, 133420⟩, ⟨7, 156300⟩, ⟨8, 171315⟩, ⟨9, 171315⟩, ⟨10, 183327⟩, ⟨11, 183327⟩, ⟨12, 190620⟩, ⟨13, 191907⟩, ⟨14, 197055⟩, ⟨15, 197055⟩, ⟨16, 197055⟩, ⟨17, 197055⟩, ⟨18, 200487⟩, ⟨19, 200487⟩, ⟨20, 200487⟩, ⟨21, 200487⟩, ⟨22, 200487⟩, ⟨23, 200487⟩, ⟨24, 202203⟩]⟩
theorem split_Certs19_29_ear_25_1_10_ok : checkEarDual ⟨25, true, [3], 2, false, 8⟩ ear_25_1_10 = true := by decide +kernel
def ear_25_1_11 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 101388⟩, ⟨4, 101388⟩, ⟨5, 133420⟩, ⟨6, 133420⟩, ⟨7, 158445⟩, ⟨8, 171315⟩, ⟨9, 176463⟩, ⟨10, 188475⟩, ⟨11, 190620⟩, ⟨12, 190620⟩, ⟨13, 197055⟩, ⟨14, 197055⟩, ⟨15, 197055⟩, ⟨16, 197055⟩, ⟨17, 197055⟩, ⟨18, 200487⟩, ⟨19, 200487⟩, ⟨20, 200487⟩, ⟨21, 200487⟩, ⟨22, 200487⟩, ⟨23, 200487⟩, ⟨24, 202203⟩]⟩
theorem split_Certs19_29_ear_25_1_11_ok : checkEarDual ⟨25, true, [3], 3, false, 8⟩ ear_25_1_11 = true := by decide +kernel
def ear_25_1_12 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 67340⟩, ⟨5, 87360⟩, ⟨6, 87360⟩, ⟨7, 99372⟩, ⟨8, 110955⟩, ⟨9, 110955⟩, ⟨10, 110955⟩, ⟨11, 110955⟩, ⟨12, 118215⟩, ⟨13, 118215⟩, ⟨14, 118215⟩, ⟨15, 118215⟩, ⟨16, 118215⟩, ⟨17, 122373⟩, ⟨18, 122373⟩, ⟨19, 122373⟩, ⟨20, 122373⟩, ⟨21, 122373⟩, ⟨22, 122373⟩, ⟨23, 124515⟩, ⟨24, 124515⟩]⟩
theorem split_Certs19_29_ear_25_1_12_ok : checkEarDual ⟨25, true, [2, 3], 0, false, 8⟩ ear_25_1_12 = true := by decide +kernel
def ear_25_1_13 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 67340⟩, ⟨5, 87360⟩, ⟨6, 87360⟩, ⟨7, 100230⟩, ⟨8, 109239⟩, ⟨9, 109239⟩, ⟨10, 109239⟩, ⟨11, 109239⟩, ⟨12, 116103⟩, ⟨13, 116103⟩, ⟨14, 116103⟩, ⟨15, 116103⟩, ⟨16, 116103⟩, ⟨17, 120723⟩, ⟨18, 120723⟩, ⟨19, 120723⟩, ⟨20, 120723⟩, ⟨21, 120723⟩, ⟨22, 120723⟩, ⟨23, 123495⟩, ⟨24, 123495⟩]⟩
theorem split_Certs19_29_ear_25_1_13_ok : checkEarDual ⟨25, true, [2, 3], 1, false, 8⟩ ear_25_1_13 = true := by decide +kernel
def ear_25_1_14 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 67340⟩, ⟨5, 87360⟩, ⟨6, 87360⟩, ⟨7, 100230⟩, ⟨8, 109239⟩, ⟨9, 109239⟩, ⟨10, 116103⟩, ⟨11, 116103⟩, ⟨12, 119535⟩, ⟨13, 120723⟩, ⟨14, 121251⟩, ⟨15, 121251⟩, ⟨16, 121251⟩, ⟨17, 122967⟩, ⟨18, 123759⟩, ⟨19, 123759⟩, ⟨20, 123759⟩, ⟨21, 123759⟩, ⟨22, 123759⟩, ⟨23, 124683⟩, ⟨24, 125013⟩]⟩
theorem split_Certs19_29_ear_25_1_14_ok : checkEarDual ⟨25, true, [2, 3], 2, false, 8⟩ ear_25_1_14 = true := by decide +kernel
def ear_25_1_15 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 67340⟩, ⟨5, 87360⟩, ⟨6, 87360⟩, ⟨7, 102375⟩, ⟨8, 109239⟩, ⟨9, 112671⟩, ⟨10, 116532⟩, ⟨11, 116532⟩, ⟨12, 119535⟩, ⟨13, 121251⟩, ⟨14, 121251⟩, ⟨15, 121251⟩, ⟨16, 121251⟩, ⟨17, 122967⟩, ⟨18, 123759⟩, ⟨19, 123759⟩, ⟨20, 123759⟩, ⟨21, 123759⟩, ⟨22, 123759⟩, ⟨23, 124683⟩, ⟨24, 125013⟩]⟩
theorem split_Certs19_29_ear_25_1_15_ok : checkEarDual ⟨25, true, [2, 3], 3, false, 8⟩ ear_25_1_15 = true := by decide +kernel
def ear_25_1_16 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 244188⟩, ⟨3, 148716⟩, ⟨4, 148716⟩, ⟨5, 185844⟩, ⟨6, 198220⟩, ⟨7, 230252⟩, ⟨8, 263285⟩, ⟨9, 263285⟩, ⟨10, 263285⟩, ⟨11, 263285⟩, ⟨12, 286308⟩, ⟨13, 286308⟩, ⟨14, 286308⟩, ⟨15, 286308⟩, ⟨16, 286308⟩, ⟨17, 301323⟩, ⟨18, 301323⟩, ⟨19, 301323⟩, ⟨20, 301323⟩, ⟨21, 301323⟩, ⟨22, 301323⟩, ⟨23, 310431⟩, ⟨24, 310431⟩]⟩
theorem split_Certs19_29_ear_25_1_16_ok : checkEarDual ⟨25, true, [], 0, true, 8⟩ ear_25_1_16 = true := by decide +kernel
def ear_25_1_17 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 193800⟩, ⟨3, 148716⟩, ⟨4, 148716⟩, ⟨5, 185844⟩, ⟨6, 198220⟩, ⟨7, 230252⟩, ⟨8, 261140⟩, ⟨9, 261140⟩, ⟨10, 261140⟩, ⟨11, 261140⟩, ⟨12, 281160⟩, ⟨13, 281160⟩, ⟨14, 281160⟩, ⟨15, 281160⟩, ⟨16, 281160⟩, ⟨17, 296175⟩, ⟨18, 296175⟩, ⟨19, 296175⟩, ⟨20, 296175⟩, ⟨21, 296175⟩, ⟨22, 296175⟩, ⟨23, 306471⟩, ⟨24, 306471⟩]⟩
theorem split_Certs19_29_ear_25_1_17_ok : checkEarDual ⟨25, true, [], 1, true, 8⟩ ear_25_1_17 = true := by decide +kernel
def ear_25_1_18 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 159732⟩, ⟨4, 101388⟩, ⟨5, 125412⟩, ⟨6, 133420⟩, ⟨7, 153440⟩, ⟨8, 173460⟩, ⟨9, 173460⟩, ⟨10, 173460⟩, ⟨11, 173460⟩, ⟨12, 186759⟩, ⟨13, 186759⟩, ⟨14, 186759⟩, ⟨15, 186759⟩, ⟨16, 186759⟩, ⟨17, 194943⟩, ⟨18, 194943⟩, ⟨19, 194943⟩, ⟨20, 194943⟩, ⟨21, 194943⟩, ⟨22, 194943⟩, ⟨23, 199563⟩, ⟨24, 199563⟩]⟩
theorem split_Certs19_29_ear_25_1_18_ok : checkEarDual ⟨25, true, [3], 0, true, 8⟩ ear_25_1_18 = true := by decide +kernel
def ear_25_1_19 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 127908⟩, ⟨4, 101388⟩, ⟨5, 125412⟩, ⟨6, 133420⟩, ⟨7, 153440⟩, ⟨8, 171315⟩, ⟨9, 171315⟩, ⟨10, 171315⟩, ⟨11, 171315⟩, ⟨12, 183327⟩, ⟨13, 183327⟩, ⟨14, 183327⟩, ⟨15, 183327⟩, ⟨16, 183327⟩, ⟨17, 191907⟩, ⟨18, 191907⟩, ⟨19, 191907⟩, ⟨20, 191907⟩, ⟨21, 191907⟩, ⟨22, 191907⟩, ⟨23, 197451⟩, ⟨24, 197451⟩]⟩
theorem split_Certs19_29_ear_25_1_19_ok : checkEarDual ⟨25, true, [3], 1, true, 8⟩ ear_25_1_19 = true := by decide +kernel

theorem caseII_25 {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hII : CaseIICore G) (hcard : (counts G).card = 25) :
    ∃ S : Finset α, Feasible G S ∧ (25 + 1) / 2 ≤ S.card := by
  rcases hII.shape with hpl | ⟨s, hsC, w, hwC, hsw, hcn2, hts1, hext, hrest⟩
  · rcases caseII_pivot_cases G hII with ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩
    · exact other_dual_caseII G hII hcard ⟨12, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inl ⟨hpl, split_Certs19_29_other_25_0_0_ok⟩)
    · exact other_dual_caseII G hII hcard ⟨12, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inl ⟨hpl, split_Certs19_29_other_25_0_1_ok⟩)
    · exact other_dual_caseII G hII hcard ⟨12, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inl ⟨hpl, split_Certs19_29_other_25_0_2_ok⟩)
    · exact other_dual_caseII G hII hcard ⟨12, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inl ⟨hpl, split_Certs19_29_other_25_0_3_ok⟩)
    · exact other_dual_caseII G hII hcard ⟨12, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inl ⟨hpl, split_Certs19_29_other_25_0_4_ok⟩)
    · exact other_dual_caseII G hII hcard ⟨12, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inl ⟨hpl, split_Certs19_29_other_25_0_5_ok⟩)
    · exact other_dual_caseII G hII hcard ⟨12, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inl ⟨hpl, split_Certs19_29_other_25_0_6_ok⟩)
    · exact other_dual_caseII G hII hcard ⟨12, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inl ⟨hpl, split_Certs19_29_other_25_0_7_ok⟩)
    · exact other_dual_caseII G hII hcard ⟨12, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inl ⟨hpl, split_Certs19_29_other_25_0_8_ok⟩)
  · rcases caseII_pivot_cases G hII with ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩
    · exfalso
      have h1I : (1 : ℕ) ∈ (pivots G).image G.numTrianglesAtVertex := by rw [hI]; simp
      obtain ⟨p, hp, htp1⟩ := mem_image.mp h1I
      have heq := hII.inj_counts hsC ((mem_pivots G).mp hp).1 (hts1.trans htp1.symm)
      have hpv := (mem_pivots G).mp hp
      rw [heq, hpv.2.2, card_neighborFinset_eq_degree, hpv.2.1] at hcn2
      exact absurd hcn2 (by decide)
    · exact other_dual_caseII G hII hcard ⟨12, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inr ⟨⟨s, hsC, w, hwC, hsw, hcn2, hts1, hext, hrest⟩, split_Certs19_29_other_25_1_0_ok⟩)
    · exact other_dual_caseII G hII hcard ⟨12, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inr ⟨⟨s, hsC, w, hwC, hsw, hcn2, hts1, hext, hrest⟩, split_Certs19_29_other_25_1_1_ok⟩)
    · exfalso
      have h1I : (1 : ℕ) ∈ (pivots G).image G.numTrianglesAtVertex := by rw [hI]; simp
      obtain ⟨p, hp, htp1⟩ := mem_image.mp h1I
      have heq := hII.inj_counts hsC ((mem_pivots G).mp hp).1 (hts1.trans htp1.symm)
      have hpv := (mem_pivots G).mp hp
      rw [heq, hpv.2.2, card_neighborFinset_eq_degree, hpv.2.1] at hcn2
      exact absurd hcn2 (by decide)
    · exfalso
      have h1I : (1 : ℕ) ∈ (pivots G).image G.numTrianglesAtVertex := by rw [hI]; simp
      obtain ⟨p, hp, htp1⟩ := mem_image.mp h1I
      have heq := hII.inj_counts hsC ((mem_pivots G).mp hp).1 (hts1.trans htp1.symm)
      have hpv := (mem_pivots G).mp hp
      rw [heq, hpv.2.2, card_neighborFinset_eq_degree, hpv.2.1] at hcn2
      exact absurd hcn2 (by decide)
    · exfalso
      have h1I : (1 : ℕ) ∈ (pivots G).image G.numTrianglesAtVertex := by rw [hI]; simp
      obtain ⟨p, hp, htp1⟩ := mem_image.mp h1I
      have heq := hII.inj_counts hsC ((mem_pivots G).mp hp).1 (hts1.trans htp1.symm)
      have hpv := (mem_pivots G).mp hp
      rw [heq, hpv.2.2, card_neighborFinset_eq_degree, hpv.2.1] at hcn2
      exact absurd hcn2 (by decide)
    · exact other_dual_caseII G hII hcard ⟨12, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inr ⟨⟨s, hsC, w, hwC, hsw, hcn2, hts1, hext, hrest⟩, split_Certs19_29_other_25_1_2_ok⟩)
    · exfalso
      have h1I : (1 : ℕ) ∈ (pivots G).image G.numTrianglesAtVertex := by rw [hI]; simp
      obtain ⟨p, hp, htp1⟩ := mem_image.mp h1I
      have heq := hII.inj_counts hsC ((mem_pivots G).mp hp).1 (hts1.trans htp1.symm)
      have hpv := (mem_pivots G).mp hp
      rw [heq, hpv.2.2, card_neighborFinset_eq_degree, hpv.2.1] at hcn2
      exact absurd hcn2 (by decide)
    · exfalso
      have h1I : (1 : ℕ) ∈ (pivots G).image G.numTrianglesAtVertex := by rw [hI]; simp
      obtain ⟨p, hp, htp1⟩ := mem_image.mp h1I
      have heq := hII.inj_counts hsC ((mem_pivots G).mp hp).1 (hts1.trans htp1.symm)
      have hpv := (mem_pivots G).mp hp
      rw [heq, hpv.2.2, card_neighborFinset_eq_degree, hpv.2.1] at hcn2
      exact absurd hcn2 (by decide)

theorem petal_25 {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hP : PetalCore G) (hcard : (counts G).card = 25) (hpiv : (pivots G).Nonempty) :
    ∃ S : Finset α, Feasible G S ∧ (25 + 1) / 2 ≤ S.card := by
  rcases petal_pivot_cases G hP hpiv with hI | hI | hI
  · exact other_dual_petal G hP hcard ⟨12, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ split_Certs19_29_other_25_2_0_ok
  · exact other_dual_petal G hP hcard ⟨12, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ split_Certs19_29_other_25_2_1_ok
  · exact other_dual_petal G hP hcard ⟨12, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ split_Certs19_29_other_25_2_2_ok

theorem ear_25 {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hE : EarCore G) (hcard : (counts G).card = 25) :
    ∃ S : Finset α, Feasible G S ∧ (25 + 1) / 2 ≤ S.card := by
  obtain ⟨many, pivs, q, low, e₁, x, y, hmany, hpivs, hq3, hlow_imp, hnd, hmem1, hmem2, he₁, hx, hy, he₁x, he₁y, hxy, hNe₁, hq, hlow⟩ := ear_strata_cases G hE
  have hU_card : (core G \ pivots G).card = 23 - pivs.length := by
    have hpiv_sub : pivots G ⊆ core G := fun p hp => ((mem_pivots G).mp hp).1
    have hpiv_c : (pivots G).card = pivs.length := by
      have h1 : ((pivots G).image G.numTrianglesAtVertex).card = (pivots G).card := card_image_of_injOn (hE.inj_counts.mono fun v hv => hpiv_sub hv)
      have h2 : (pivots G).image G.numTrianglesAtVertex = pivs.toFinset := by ext t; simp only [List.mem_toFinset]; exact ⟨hmem2 t, hmem1 t⟩
      rw [← h1, h2, List.toFinset_card_of_nodup hnd]
    rw [card_sdiff_of_subset hpiv_sub, ← hpiv_c]; have := hE.card_eq; omega
  cases many
  · cases low
    · rcases hpivs with rfl | rfl | rfl | rfl <;> interval_cases q
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_0_0_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_0_1_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_0_2_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_0_3_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_0_4_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_0_5_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_0_6_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_0_7_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_0_8_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_0_9_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_0_10_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_0_11_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_0_12_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_0_13_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_0_14_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_0_15_ok
    · obtain ⟨hp_no2, hq1⟩ := hlow_imp rfl
      rcases hp_no2 with rfl | rfl <;> interval_cases q
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_0_16_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_0_17_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_0_18_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_0_19_ok
  · cases low
    · rcases hpivs with rfl | rfl | rfl | rfl <;> interval_cases q
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_1_0_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_1_1_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_1_2_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_1_3_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_1_4_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_1_5_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_1_6_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_1_7_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_1_8_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_1_9_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_1_10_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_1_11_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_1_12_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_1_13_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_1_14_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_1_15_ok
    · obtain ⟨hp_no2, hq1⟩ := hlow_imp rfl
      rcases hp_no2 with rfl | rfl <;> interval_cases q
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_1_16_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_1_17_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_1_18_ok
      · exact ear_dual_sound G hE hcard ⟨12, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_25_1_19_ok

 

def other_27_0_0 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 635664⟩, ⟨3, 635664⟩, ⟨4, 635664⟩, ⟨5, 837216⟩, ⟨6, 837216⟩, ⟨7, 996336⟩, ⟨8, 1113024⟩, ⟨9, 1113024⟩, ⟨10, 1153246⟩, ⟨11, 1183302⟩, ⟨12, 1210836⟩, ⟨13, 1210836⟩, ⟨14, 1210836⟩, ⟨15, 1210836⟩, ⟨16, 1239436⟩, ⟨17, 1248159⟩, ⟨18, 1248159⟩, ⟨19, 1248159⟩, ⟨20, 1248159⟩, ⟨21, 1248159⟩, ⟨22, 1271754⟩, ⟨23, 1272040⟩, ⟨24, 1272040⟩, ⟨25, 1272040⟩, ⟨26, 1272040⟩]⟩
theorem split_Certs19_29_other_27_0_0_ok : checkOtherDual ⟨27, 0, [1], false, 9⟩ other_27_0_0 = true := by decide +kernel
def other_27_0_1 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨1, 635664⟩, ⟨3, 635664⟩, ⟨4, 635664⟩, ⟨5, 837216⟩, ⟨6, 837216⟩, ⟨7, 996336⟩, ⟨8, 1113024⟩, ⟨9, 1113024⟩, ⟨10, 1183302⟩, ⟨11, 1183302⟩, ⟨12, 1239436⟩, ⟨13, 1239436⟩, ⟨14, 1239436⟩, ⟨15, 1239436⟩, ⟨16, 1239436⟩, ⟨17, 1271754⟩, ⟨18, 1271754⟩, ⟨19, 1271754⟩, ⟨20, 1271754⟩, ⟨21, 1271754⟩, ⟨22, 1271754⟩, ⟨23, 1289629⟩, ⟨24, 1289629⟩, ⟨25, 1289629⟩, ⟨26, 1289629⟩]⟩
theorem split_Certs19_29_other_27_0_1_ok : checkOtherDual ⟨27, 0, [2], false, 9⟩ other_27_0_1 = true := by decide +kernel
def other_27_0_2 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨1, 635664⟩, ⟨2, 635664⟩, ⟨4, 635664⟩, ⟨5, 837216⟩, ⟨6, 837216⟩, ⟨7, 996336⟩, ⟨8, 1113024⟩, ⟨9, 1113024⟩, ⟨10, 1193104⟩, ⟨11, 1244584⟩, ⟨12, 1244584⟩, ⟨13, 1258884⟩, ⟨14, 1258884⟩, ⟨15, 1283194⟩, ⟨16, 1283194⟩, ⟨17, 1283194⟩, ⟨18, 1283194⟩, ⟨19, 1283194⟩, ⟨20, 1296064⟩, ⟨21, 1296064⟩, ⟨22, 1296064⟩, ⟨23, 1296064⟩, ⟨24, 1296064⟩, ⟨25, 1296064⟩, ⟨26, 1302499⟩]⟩
theorem split_Certs19_29_other_27_0_2_ok : checkOtherDual ⟨27, 0, [3], false, 9⟩ other_27_0_2 = true := by decide +kernel
def other_27_0_3 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 422484⟩, ⟨4, 422484⟩, ⟨5, 549780⟩, ⟨6, 549780⟩, ⟨7, 647020⟩, ⟨8, 715660⟩, ⟨9, 715660⟩, ⟨10, 728530⟩, ⟨11, 749122⟩, ⟨12, 762850⟩, ⟨13, 762850⟩, ⟨14, 762850⟩, ⟨15, 762850⟩, ⟨16, 781440⟩, ⟨17, 784729⟩, ⟨18, 784729⟩, ⟨19, 784729⟩, ⟨20, 784729⟩, ⟨21, 784729⟩, ⟨22, 798457⟩, ⟨23, 798457⟩, ⟨24, 798457⟩, ⟨25, 798457⟩, ⟨26, 798457⟩]⟩
theorem split_Certs19_29_other_27_0_3_ok : checkOtherDual ⟨27, 0, [1, 2], false, 9⟩ other_27_0_3 = true := by decide +kernel
def other_27_0_4 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 422484⟩, ⟨4, 422484⟩, ⟨5, 549780⟩, ⟨6, 549780⟩, ⟨7, 647020⟩, ⟨8, 671330⟩, ⟨9, 671330⟩, ⟨10, 671330⟩, ⟨11, 724240⟩, ⟨12, 724240⟩, ⟨13, 724240⟩, ⟨14, 724240⟩, ⟨15, 724240⟩, ⟨16, 760705⟩, ⟨17, 760705⟩, ⟨18, 760705⟩, ⟨19, 760705⟩, ⟨20, 760705⟩, ⟨21, 760705⟩, ⟨22, 784729⟩, ⟨23, 784729⟩, ⟨24, 784729⟩, ⟨25, 784729⟩, ⟨26, 784729⟩]⟩
theorem split_Certs19_29_other_27_0_4_ok : checkOtherDual ⟨27, 0, [1, 2], true, 9⟩ other_27_0_4 = true := by decide +kernel
def other_27_0_5 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 422484⟩, ⟨4, 422484⟩, ⟨5, 549780⟩, ⟨6, 549780⟩, ⟨7, 647020⟩, ⟨8, 715660⟩, ⟨9, 715660⟩, ⟨10, 728530⟩, ⟨11, 749122⟩, ⟨12, 762850⟩, ⟨13, 762850⟩, ⟨14, 762850⟩, ⟨15, 762850⟩, ⟨16, 781440⟩, ⟨17, 784729⟩, ⟨18, 784729⟩, ⟨19, 784729⟩, ⟨20, 784729⟩, ⟨21, 784729⟩, ⟨22, 798457⟩, ⟨23, 798457⟩, ⟨24, 798457⟩, ⟨25, 798457⟩, ⟨26, 798457⟩]⟩
theorem split_Certs19_29_other_27_0_5_ok : checkOtherDual ⟨27, 0, [1, 3], false, 9⟩ other_27_0_5 = true := by decide +kernel
def other_27_0_6 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨1, 422484⟩, ⟨4, 422484⟩, ⟨5, 549780⟩, ⟨6, 549780⟩, ⟨7, 647020⟩, ⟨8, 715660⟩, ⟨9, 715660⟩, ⟨10, 749122⟩, ⟨11, 749122⟩, ⟨12, 781440⟩, ⟨13, 781440⟩, ⟨14, 781440⟩, ⟨15, 781440⟩, ⟨16, 781440⟩, ⟨17, 799315⟩, ⟨18, 799315⟩, ⟨19, 799315⟩, ⟨20, 799315⟩, ⟨21, 799315⟩, ⟨22, 799315⟩, ⟨23, 808753⟩, ⟨24, 808753⟩, ⟨25, 808753⟩, ⟨26, 808753⟩]⟩
theorem split_Certs19_29_other_27_0_6_ok : checkOtherDual ⟨27, 0, [2, 3], false, 9⟩ other_27_0_6 = true := by decide +kernel
def other_27_0_7 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 273768⟩, ⟨5, 351560⟩, ⟨6, 351560⟩, ⟨7, 408760⟩, ⟨8, 447370⟩, ⟨9, 447370⟩, ⟨10, 448085⟩, ⟨11, 461670⟩, ⟨12, 467962⟩, ⟨13, 467962⟩, ⟨14, 467962⟩, ⟨15, 467962⟩, ⟨16, 479545⟩, ⟨17, 480403⟩, ⟨18, 480403⟩, ⟨19, 480403⟩, ⟨20, 480403⟩, ⟨21, 480403⟩, ⟨22, 488026⟩, ⟨23, 488026⟩, ⟨24, 488026⟩, ⟨25, 488026⟩, ⟨26, 488026⟩]⟩
theorem split_Certs19_29_other_27_0_7_ok : checkOtherDual ⟨27, 0, [1, 2, 3], false, 9⟩ other_27_0_7 = true := by decide +kernel
def other_27_0_8 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 273768⟩, ⟨5, 351560⟩, ⟨6, 351560⟩, ⟨7, 408760⟩, ⟨8, 415910⟩, ⟨9, 415910⟩, ⟨10, 415910⟩, ⟨11, 447370⟩, ⟨12, 447370⟩, ⟨13, 447370⟩, ⟨14, 447370⟩, ⟨15, 447370⟩, ⟨16, 468391⟩, ⟨17, 468391⟩, ⟨18, 468391⟩, ⟨19, 468391⟩, ⟨20, 468391⟩, ⟨21, 468391⟩, ⟨22, 481690⟩, ⟨23, 481690⟩, ⟨24, 481690⟩, ⟨25, 481690⟩, ⟨26, 481690⟩]⟩
theorem split_Certs19_29_other_27_0_8_ok : checkOtherDual ⟨27, 0, [1, 2, 3], true, 9⟩ other_27_0_8 = true := by decide +kernel
def other_27_1_0 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨1, 810084⟩, ⟨3, 635664⟩, ⟨4, 635664⟩, ⟨5, 837216⟩, ⟨6, 837216⟩, ⟨7, 996336⟩, ⟨8, 1113024⟩, ⟨9, 1113024⟩, ⟨10, 1183302⟩, ⟨11, 1183302⟩, ⟨12, 1239436⟩, ⟨13, 1239436⟩, ⟨14, 1239436⟩, ⟨15, 1239436⟩, ⟨16, 1239436⟩, ⟨17, 1271754⟩, ⟨18, 1271754⟩, ⟨19, 1271754⟩, ⟨20, 1271754⟩, ⟨21, 1271754⟩, ⟨22, 1271754⟩, ⟨23, 1289629⟩, ⟨24, 1289629⟩, ⟨25, 1289629⟩, ⟨26, 1289629⟩]⟩
theorem split_Certs19_29_other_27_1_0_ok : checkOtherDual ⟨27, 1, [2], false, 9⟩ other_27_1_0 = true := by decide +kernel
def other_27_1_1 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨1, 810084⟩, ⟨2, 635664⟩, ⟨4, 635664⟩, ⟨5, 837216⟩, ⟨6, 837216⟩, ⟨7, 996336⟩, ⟨8, 1113024⟩, ⟨9, 1113024⟩, ⟨10, 1193104⟩, ⟨11, 1244584⟩, ⟨12, 1244584⟩, ⟨13, 1258884⟩, ⟨14, 1258884⟩, ⟨15, 1283194⟩, ⟨16, 1283194⟩, ⟨17, 1283194⟩, ⟨18, 1283194⟩, ⟨19, 1283194⟩, ⟨20, 1296064⟩, ⟨21, 1296064⟩, ⟨22, 1296064⟩, ⟨23, 1296064⟩, ⟨24, 1296064⟩, ⟨25, 1296064⟩, ⟨26, 1302499⟩]⟩
theorem split_Certs19_29_other_27_1_1_ok : checkOtherDual ⟨27, 1, [3], false, 9⟩ other_27_1_1 = true := by decide +kernel
def other_27_1_2 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨1, 523260⟩, ⟨4, 422484⟩, ⟨5, 549780⟩, ⟨6, 549780⟩, ⟨7, 647020⟩, ⟨8, 715660⟩, ⟨9, 715660⟩, ⟨10, 749122⟩, ⟨11, 749122⟩, ⟨12, 781440⟩, ⟨13, 781440⟩, ⟨14, 781440⟩, ⟨15, 781440⟩, ⟨16, 781440⟩, ⟨17, 799315⟩, ⟨18, 799315⟩, ⟨19, 799315⟩, ⟨20, 799315⟩, ⟨21, 799315⟩, ⟨22, 799315⟩, ⟨23, 808753⟩, ⟨24, 808753⟩, ⟨25, 808753⟩, ⟨26, 808753⟩]⟩
theorem split_Certs19_29_other_27_1_2_ok : checkOtherDual ⟨27, 1, [2, 3], false, 9⟩ other_27_1_2 = true := by decide +kernel
def other_27_2_0 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 422484⟩, ⟨4, 422484⟩, ⟨5, 549780⟩, ⟨6, 549780⟩, ⟨7, 647020⟩, ⟨8, 715660⟩, ⟨9, 715660⟩, ⟨10, 749122⟩, ⟨11, 749122⟩, ⟨12, 781440⟩, ⟨13, 781440⟩, ⟨14, 781440⟩, ⟨15, 781440⟩, ⟨16, 781440⟩, ⟨17, 799315⟩, ⟨18, 799315⟩, ⟨19, 799315⟩, ⟨20, 799315⟩, ⟨21, 799315⟩, ⟨22, 799315⟩, ⟨23, 808753⟩, ⟨24, 808753⟩, ⟨25, 808753⟩, ⟨26, 808753⟩]⟩
theorem split_Certs19_29_other_27_2_0_ok : checkOtherDual ⟨27, 2, [2], false, 9⟩ other_27_2_0 = true := by decide +kernel
def other_27_2_1 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 422484⟩, ⟨4, 422484⟩, ⟨5, 549780⟩, ⟨6, 549780⟩, ⟨7, 647020⟩, ⟨8, 715660⟩, ⟨9, 715660⟩, ⟨10, 760705⟩, ⟨11, 788161⟩, ⟨12, 788161⟩, ⟨13, 792880⟩, ⟨14, 792880⟩, ⟨15, 805750⟩, ⟨16, 805750⟩, ⟨17, 805750⟩, ⟨18, 805750⟩, ⟨19, 805750⟩, ⟨20, 812185⟩, ⟨21, 812185⟩, ⟨22, 812185⟩, ⟨23, 812185⟩, ⟨24, 812185⟩, ⟨25, 812185⟩, ⟨26, 815188⟩]⟩
theorem split_Certs19_29_other_27_2_1_ok : checkOtherDual ⟨27, 2, [3], false, 9⟩ other_27_2_1 = true := by decide +kernel
def other_27_2_2 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 273768⟩, ⟨5, 351560⟩, ⟨6, 351560⟩, ⟨7, 408760⟩, ⟨8, 447370⟩, ⟨9, 447370⟩, ⟨10, 461670⟩, ⟨11, 461670⟩, ⟨12, 479545⟩, ⟨13, 479545⟩, ⟨14, 479545⟩, ⟨15, 479545⟩, ⟨16, 479545⟩, ⟨17, 488983⟩, ⟨18, 488983⟩, ⟨19, 488983⟩, ⟨20, 488983⟩, ⟨21, 488983⟩, ⟨22, 488983⟩, ⟨23, 493702⟩, ⟨24, 493702⟩, ⟨25, 493702⟩, ⟨26, 493702⟩]⟩
theorem split_Certs19_29_other_27_2_2_ok : checkOtherDual ⟨27, 2, [2, 3], false, 9⟩ other_27_2_2 = true := by decide +kernel
def ear_27_0_0 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 635664⟩, ⟨3, 635664⟩, ⟨4, 635664⟩, ⟨5, 837216⟩, ⟨6, 837216⟩, ⟨7, 964512⟩, ⟨8, 1093576⟩, ⟨9, 1093576⟩, ⟨10, 1093576⟩, ⟨11, 1093576⟩, ⟨12, 1181664⟩, ⟨13, 1181664⟩, ⟨14, 1181664⟩, ⟨15, 1181664⟩, ⟨16, 1181664⟩, ⟨17, 1238149⟩, ⟨18, 1238149⟩, ⟨19, 1238149⟩, ⟨20, 1238149⟩, ⟨21, 1238149⟩, ⟨22, 1238149⟩, ⟨23, 1272040⟩, ⟨24, 1272040⟩, ⟨25, 1272040⟩, ⟨26, 1272040⟩]⟩
theorem split_Certs19_29_ear_27_0_0_ok : checkEarDual ⟨27, false, [], 0, false, 9⟩ ear_27_0_0 = true := by decide +kernel
def ear_27_0_1 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 635664⟩, ⟨3, 635664⟩, ⟨4, 635664⟩, ⟨5, 837216⟩, ⟨6, 837216⟩, ⟨7, 988380⟩, ⟨8, 1083852⟩, ⟨9, 1083852⟩, ⟨10, 1083852⟩, ⟨11, 1083852⟩, ⟨12, 1161644⟩, ⟨13, 1161644⟩, ⟨14, 1161644⟩, ⟨15, 1161644⟩, ⟨16, 1161644⟩, ⟨17, 1218844⟩, ⟨18, 1218844⟩, ⟨19, 1218844⟩, ⟨20, 1218844⟩, ⟨21, 1218844⟩, ⟨22, 1218844⟩, ⟨23, 1257454⟩, ⟨24, 1257454⟩, ⟨25, 1257454⟩, ⟨26, 1257454⟩]⟩
theorem split_Certs19_29_ear_27_0_1_ok : checkEarDual ⟨27, false, [], 1, false, 9⟩ ear_27_0_1 = true := by decide +kernel
def ear_27_0_2 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 635664⟩, ⟨3, 635664⟩, ⟨4, 635664⟩, ⟨5, 837216⟩, ⟨6, 837216⟩, ⟨7, 988380⟩, ⟨8, 1083852⟩, ⟨9, 1083852⟩, ⟨10, 1161644⟩, ⟨11, 1161644⟩, ⟨12, 1218844⟩, ⟨13, 1218844⟩, ⟨14, 1257454⟩, ⟨15, 1257454⟩, ⟨16, 1281478⟩, ⟨17, 1281478⟩, ⟨18, 1283194⟩, ⟨19, 1295206⟩, ⟨20, 1296064⟩, ⟨21, 1296064⟩, ⟨22, 1296064⟩, ⟨23, 1296064⟩, ⟨24, 1296064⟩, ⟨25, 1302499⟩, ⟨26, 1302499⟩]⟩
theorem split_Certs19_29_ear_27_0_2_ok : checkEarDual ⟨27, false, [], 2, false, 9⟩ ear_27_0_2 = true := by decide +kernel
def ear_27_0_3 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 635664⟩, ⟨3, 635664⟩, ⟨4, 635664⟩, ⟨5, 837216⟩, ⟨6, 837216⟩, ⟨7, 996336⟩, ⟨8, 1083852⟩, ⟨9, 1113024⟩, ⟨10, 1193104⟩, ⟨11, 1215126⟩, ⟨12, 1244584⟩, ⟨13, 1258884⟩, ⟨14, 1258884⟩, ⟨15, 1258884⟩, ⟨16, 1258884⟩, ⟨17, 1283194⟩, ⟨18, 1283194⟩, ⟨19, 1283194⟩, ⟨20, 1283194⟩, ⟨21, 1283194⟩, ⟨22, 1283194⟩, ⟨23, 1296064⟩, ⟨24, 1296064⟩, ⟨25, 1296064⟩, ⟨26, 1296064⟩]⟩
theorem split_Certs19_29_ear_27_0_3_ok : checkEarDual ⟨27, false, [], 3, false, 9⟩ ear_27_0_3 = true := by decide +kernel
def ear_27_0_4 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 422484⟩, ⟨4, 422484⟩, ⟨5, 549780⟩, ⟨6, 549780⟩, ⟨7, 627572⟩, ⟨8, 704220⟩, ⟨9, 704220⟩, ⟨10, 704220⟩, ⟨11, 704220⟩, ⟨12, 754270⟩, ⟨13, 754270⟩, ⟨14, 754270⟩, ⟨15, 754270⟩, ⟨16, 754270⟩, ⟨17, 784729⟩, ⟨18, 784729⟩, ⟨19, 784729⟩, ⟨20, 784729⟩, ⟨21, 784729⟩, ⟨22, 784729⟩, ⟨23, 801889⟩, ⟨24, 801889⟩, ⟨25, 801889⟩, ⟨26, 801889⟩]⟩
theorem split_Certs19_29_ear_27_0_4_ok : checkEarDual ⟨27, false, [2], 0, false, 9⟩ ear_27_0_4 = true := by decide +kernel
def ear_27_0_5 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 422484⟩, ⟨4, 422484⟩, ⟨5, 549780⟩, ⟨6, 549780⟩, ⟨7, 637296⟩, ⟨8, 695640⟩, ⟨9, 695640⟩, ⟨10, 695640⟩, ⟨11, 695640⟩, ⟨12, 741400⟩, ⟨13, 741400⟩, ⟨14, 741400⟩, ⟨15, 741400⟩, ⟨16, 741400⟩, ⟨17, 773575⟩, ⟨18, 773575⟩, ⟨19, 773575⟩, ⟨20, 773575⟩, ⟨21, 773575⟩, ⟨22, 773575⟩, ⟨23, 794167⟩, ⟨24, 794167⟩, ⟨25, 794167⟩, ⟨26, 794167⟩]⟩
theorem split_Certs19_29_ear_27_0_5_ok : checkEarDual ⟨27, false, [2], 1, false, 9⟩ ear_27_0_5 = true := by decide +kernel
def ear_27_0_6 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 422484⟩, ⟨4, 422484⟩, ⟨5, 549780⟩, ⟨6, 549780⟩, ⟨7, 637296⟩, ⟨8, 695640⟩, ⟨9, 695640⟩, ⟨10, 741400⟩, ⟨11, 741400⟩, ⟨12, 768570⟩, ⟨13, 773575⟩, ⟨14, 781440⟩, ⟨15, 781440⟩, ⟨16, 781440⟩, ⟨17, 792880⟩, ⟨18, 799315⟩, ⟨19, 799315⟩, ⟨20, 799315⟩, ⟨21, 799315⟩, ⟨22, 799315⟩, ⟨23, 805750⟩, ⟨24, 808753⟩, ⟨25, 808753⟩, ⟨26, 808753⟩]⟩
theorem split_Certs19_29_ear_27_0_6_ok : checkEarDual ⟨27, false, [2], 2, false, 9⟩ ear_27_0_6 = true := by decide +kernel
def ear_27_0_7 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 422484⟩, ⟨4, 422484⟩, ⟨5, 549780⟩, ⟨6, 549780⟩, ⟨7, 647020⟩, ⟨8, 695640⟩, ⟨9, 715660⟩, ⟨10, 749122⟩, ⟨11, 749122⟩, ⟨12, 768570⟩, ⟨13, 781440⟩, ⟨14, 781440⟩, ⟨15, 781440⟩, ⟨16, 781440⟩, ⟨17, 792880⟩, ⟨18, 799315⟩, ⟨19, 799315⟩, ⟨20, 799315⟩, ⟨21, 799315⟩, ⟨22, 799315⟩, ⟨23, 805750⟩, ⟨24, 808753⟩, ⟨25, 808753⟩, ⟨26, 808753⟩]⟩
theorem split_Certs19_29_ear_27_0_7_ok : checkEarDual ⟨27, false, [2], 3, false, 9⟩ ear_27_0_7 = true := by decide +kernel
def ear_27_0_8 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 422484⟩, ⟨4, 422484⟩, ⟨5, 549780⟩, ⟨6, 549780⟩, ⟨7, 627572⟩, ⟨8, 704220⟩, ⟨9, 704220⟩, ⟨10, 704220⟩, ⟨11, 704220⟩, ⟨12, 754270⟩, ⟨13, 754270⟩, ⟨14, 754270⟩, ⟨15, 754270⟩, ⟨16, 754270⟩, ⟨17, 784729⟩, ⟨18, 784729⟩, ⟨19, 784729⟩, ⟨20, 784729⟩, ⟨21, 784729⟩, ⟨22, 784729⟩, ⟨23, 801889⟩, ⟨24, 801889⟩, ⟨25, 801889⟩, ⟨26, 801889⟩]⟩
theorem split_Certs19_29_ear_27_0_8_ok : checkEarDual ⟨27, false, [3], 0, false, 9⟩ ear_27_0_8 = true := by decide +kernel
def ear_27_0_9 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 422484⟩, ⟨4, 422484⟩, ⟨5, 549780⟩, ⟨6, 549780⟩, ⟨7, 637296⟩, ⟨8, 695640⟩, ⟨9, 695640⟩, ⟨10, 695640⟩, ⟨11, 695640⟩, ⟨12, 741400⟩, ⟨13, 741400⟩, ⟨14, 741400⟩, ⟨15, 741400⟩, ⟨16, 741400⟩, ⟨17, 773575⟩, ⟨18, 773575⟩, ⟨19, 773575⟩, ⟨20, 773575⟩, ⟨21, 773575⟩, ⟨22, 773575⟩, ⟨23, 794167⟩, ⟨24, 794167⟩, ⟨25, 794167⟩, ⟨26, 794167⟩]⟩
theorem split_Certs19_29_ear_27_0_9_ok : checkEarDual ⟨27, false, [3], 1, false, 9⟩ ear_27_0_9 = true := by decide +kernel
def ear_27_0_10 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 422484⟩, ⟨4, 422484⟩, ⟨5, 549780⟩, ⟨6, 549780⟩, ⟨7, 637296⟩, ⟨8, 695640⟩, ⟨9, 695640⟩, ⟨10, 741400⟩, ⟨11, 741400⟩, ⟨12, 768570⟩, ⟨13, 773575⟩, ⟨14, 792880⟩, ⟨15, 792880⟩, ⟨16, 792880⟩, ⟨17, 792880⟩, ⟨18, 805750⟩, ⟨19, 805750⟩, ⟨20, 805750⟩, ⟨21, 805750⟩, ⟨22, 805750⟩, ⟨23, 805750⟩, ⟨24, 812185⟩, ⟨25, 812185⟩, ⟨26, 812185⟩]⟩
theorem split_Certs19_29_ear_27_0_10_ok : checkEarDual ⟨27, false, [3], 2, false, 9⟩ ear_27_0_10 = true := by decide +kernel
def ear_27_0_11 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 422484⟩, ⟨4, 422484⟩, ⟨5, 549780⟩, ⟨6, 549780⟩, ⟨7, 647020⟩, ⟨8, 695640⟩, ⟨9, 715660⟩, ⟨10, 760705⟩, ⟨11, 768570⟩, ⟨12, 768570⟩, ⟨13, 792880⟩, ⟨14, 792880⟩, ⟨15, 792880⟩, ⟨16, 792880⟩, ⟨17, 792880⟩, ⟨18, 805750⟩, ⟨19, 805750⟩, ⟨20, 805750⟩, ⟨21, 805750⟩, ⟨22, 805750⟩, ⟨23, 805750⟩, ⟨24, 812185⟩, ⟨25, 812185⟩, ⟨26, 812185⟩]⟩
theorem split_Certs19_29_ear_27_0_11_ok : checkEarDual ⟨27, false, [3], 3, false, 9⟩ ear_27_0_11 = true := by decide +kernel
def ear_27_0_12 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 273768⟩, ⟨5, 351560⟩, ⟨6, 351560⟩, ⟨7, 397320⟩, ⟨8, 440935⟩, ⟨9, 440935⟩, ⟨10, 440935⟩, ⟨11, 440935⟩, ⟨12, 467962⟩, ⟨13, 467962⟩, ⟨14, 467962⟩, ⟨15, 467962⟩, ⟨16, 467962⟩, ⟨17, 483406⟩, ⟨18, 483406⟩, ⟨19, 483406⟩, ⟨20, 483406⟩, ⟨21, 483406⟩, ⟨22, 483406⟩, ⟨23, 491458⟩, ⟨24, 491458⟩, ⟨25, 491458⟩, ⟨26, 491458⟩]⟩
theorem split_Certs19_29_ear_27_0_12_ok : checkEarDual ⟨27, false, [2, 3], 0, false, 9⟩ ear_27_0_12 = true := by decide +kernel
def ear_27_0_13 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 273768⟩, ⟨5, 351560⟩, ⟨6, 351560⟩, ⟨7, 400180⟩, ⟨8, 434500⟩, ⟨9, 434500⟩, ⟨10, 434500⟩, ⟨11, 434500⟩, ⟨12, 460240⟩, ⟨13, 460240⟩, ⟨14, 460240⟩, ⟨15, 460240⟩, ⟨16, 460240⟩, ⟨17, 477400⟩, ⟨18, 477400⟩, ⟨19, 477400⟩, ⟨20, 477400⟩, ⟨21, 477400⟩, ⟨22, 477400⟩, ⟨23, 487696⟩, ⟨24, 487696⟩, ⟨25, 487696⟩, ⟨26, 487696⟩]⟩
theorem split_Certs19_29_ear_27_0_13_ok : checkEarDual ⟨27, false, [2, 3], 1, false, 9⟩ ear_27_0_13 = true := by decide +kernel
def ear_27_0_14 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 273768⟩, ⟨5, 351560⟩, ⟨6, 351560⟩, ⟨7, 400180⟩, ⟨8, 434500⟩, ⟨9, 434500⟩, ⟨10, 460240⟩, ⟨11, 460240⟩, ⟨12, 473110⟩, ⟨13, 477400⟩, ⟨14, 479545⟩, ⟨15, 479545⟩, ⟨16, 479545⟩, ⟨17, 485980⟩, ⟨18, 488983⟩, ⟨19, 488983⟩, ⟨20, 488983⟩, ⟨21, 488983⟩, ⟨22, 488983⟩, ⟨23, 492415⟩, ⟨24, 493702⟩, ⟨25, 493702⟩, ⟨26, 493702⟩]⟩
theorem split_Certs19_29_ear_27_0_14_ok : checkEarDual ⟨27, false, [2, 3], 2, false, 9⟩ ear_27_0_14 = true := by decide +kernel
def ear_27_0_15 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 273768⟩, ⟨5, 351560⟩, ⟨6, 351560⟩, ⟨7, 408760⟩, ⟨8, 434500⟩, ⟨9, 447370⟩, ⟨10, 461670⟩, ⟨11, 461670⟩, ⟨12, 473110⟩, ⟨13, 479545⟩, ⟨14, 479545⟩, ⟨15, 479545⟩, ⟨16, 479545⟩, ⟨17, 485980⟩, ⟨18, 488983⟩, ⟨19, 488983⟩, ⟨20, 488983⟩, ⟨21, 488983⟩, ⟨22, 488983⟩, ⟨23, 492415⟩, ⟨24, 493702⟩, ⟨25, 493702⟩, ⟨26, 493702⟩]⟩
theorem split_Certs19_29_ear_27_0_15_ok : checkEarDual ⟨27, false, [2, 3], 3, false, 9⟩ ear_27_0_15 = true := by decide +kernel
def ear_27_0_16 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 1013574⟩, ⟨3, 635664⟩, ⟨4, 635664⟩, ⟨5, 786828⟩, ⟨6, 837216⟩, ⟨7, 964512⟩, ⟨8, 1093576⟩, ⟨9, 1093576⟩, ⟨10, 1093576⟩, ⟨11, 1093576⟩, ⟨12, 1181664⟩, ⟨13, 1181664⟩, ⟨14, 1181664⟩, ⟨15, 1181664⟩, ⟨16, 1181664⟩, ⟨17, 1238149⟩, ⟨18, 1238149⟩, ⟨19, 1238149⟩, ⟨20, 1238149⟩, ⟨21, 1238149⟩, ⟨22, 1238149⟩, ⟨23, 1272040⟩, ⟨24, 1272040⟩, ⟨25, 1272040⟩, ⟨26, 1272040⟩]⟩
theorem split_Certs19_29_ear_27_0_16_ok : checkEarDual ⟨27, false, [], 0, true, 9⟩ ear_27_0_16 = true := by decide +kernel
def ear_27_0_17 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 810084⟩, ⟨3, 635664⟩, ⟨4, 635664⟩, ⟨5, 786828⟩, ⟨6, 837216⟩, ⟨7, 964512⟩, ⟨8, 1083852⟩, ⟨9, 1083852⟩, ⟨10, 1083852⟩, ⟨11, 1083852⟩, ⟨12, 1161644⟩, ⟨13, 1161644⟩, ⟨14, 1161644⟩, ⟨15, 1161644⟩, ⟨16, 1161644⟩, ⟨17, 1218844⟩, ⟨18, 1218844⟩, ⟨19, 1218844⟩, ⟨20, 1218844⟩, ⟨21, 1218844⟩, ⟨22, 1218844⟩, ⟨23, 1257454⟩, ⟨24, 1257454⟩, ⟨25, 1257454⟩, ⟨26, 1257454⟩]⟩
theorem split_Certs19_29_ear_27_0_17_ok : checkEarDual ⟨27, false, [], 1, true, 9⟩ ear_27_0_17 = true := by decide +kernel
def ear_27_0_18 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 649230⟩, ⟨4, 422484⟩, ⟨5, 517956⟩, ⟨6, 549780⟩, ⟨7, 627572⟩, ⟨8, 704220⟩, ⟨9, 704220⟩, ⟨10, 704220⟩, ⟨11, 704220⟩, ⟨12, 754270⟩, ⟨13, 754270⟩, ⟨14, 754270⟩, ⟨15, 754270⟩, ⟨16, 754270⟩, ⟨17, 784729⟩, ⟨18, 784729⟩, ⟨19, 784729⟩, ⟨20, 784729⟩, ⟨21, 784729⟩, ⟨22, 784729⟩, ⟨23, 801889⟩, ⟨24, 801889⟩, ⟨25, 801889⟩, ⟨26, 801889⟩]⟩
theorem split_Certs19_29_ear_27_0_18_ok : checkEarDual ⟨27, false, [3], 0, true, 9⟩ ear_27_0_18 = true := by decide +kernel
def ear_27_0_19 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 523260⟩, ⟨4, 422484⟩, ⟨5, 517956⟩, ⟨6, 549780⟩, ⟨7, 627572⟩, ⟨8, 695640⟩, ⟨9, 695640⟩, ⟨10, 695640⟩, ⟨11, 695640⟩, ⟨12, 741400⟩, ⟨13, 741400⟩, ⟨14, 741400⟩, ⟨15, 741400⟩, ⟨16, 741400⟩, ⟨17, 773575⟩, ⟨18, 773575⟩, ⟨19, 773575⟩, ⟨20, 773575⟩, ⟨21, 773575⟩, ⟨22, 773575⟩, ⟨23, 794167⟩, ⟨24, 794167⟩, ⟨25, 794167⟩, ⟨26, 794167⟩]⟩
theorem split_Certs19_29_ear_27_0_19_ok : checkEarDual ⟨27, false, [3], 1, true, 9⟩ ear_27_0_19 = true := by decide +kernel
def ear_27_1_0 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 635664⟩, ⟨3, 635664⟩, ⟨4, 635664⟩, ⟨5, 837216⟩, ⟨6, 837216⟩, ⟨7, 964512⟩, ⟨8, 1093576⟩, ⟨9, 1093576⟩, ⟨10, 1093576⟩, ⟨11, 1093576⟩, ⟨12, 1181664⟩, ⟨13, 1181664⟩, ⟨14, 1181664⟩, ⟨15, 1181664⟩, ⟨16, 1181664⟩, ⟨17, 1238149⟩, ⟨18, 1238149⟩, ⟨19, 1238149⟩, ⟨20, 1238149⟩, ⟨21, 1238149⟩, ⟨22, 1238149⟩, ⟨23, 1272040⟩, ⟨24, 1272040⟩, ⟨25, 1272040⟩, ⟨26, 1272040⟩]⟩
theorem split_Certs19_29_ear_27_1_0_ok : checkEarDual ⟨27, true, [], 0, false, 9⟩ ear_27_1_0 = true := by decide +kernel
def ear_27_1_1 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 635664⟩, ⟨3, 635664⟩, ⟨4, 635664⟩, ⟨5, 837216⟩, ⟨6, 837216⟩, ⟨7, 988380⟩, ⟨8, 1083852⟩, ⟨9, 1083852⟩, ⟨10, 1083852⟩, ⟨11, 1083852⟩, ⟨12, 1161644⟩, ⟨13, 1161644⟩, ⟨14, 1161644⟩, ⟨15, 1161644⟩, ⟨16, 1161644⟩, ⟨17, 1218844⟩, ⟨18, 1218844⟩, ⟨19, 1218844⟩, ⟨20, 1218844⟩, ⟨21, 1218844⟩, ⟨22, 1218844⟩, ⟨23, 1257454⟩, ⟨24, 1257454⟩, ⟨25, 1257454⟩, ⟨26, 1257454⟩]⟩
theorem split_Certs19_29_ear_27_1_1_ok : checkEarDual ⟨27, true, [], 1, false, 9⟩ ear_27_1_1 = true := by decide +kernel
def ear_27_1_2 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 635664⟩, ⟨3, 635664⟩, ⟨4, 635664⟩, ⟨5, 837216⟩, ⟨6, 837216⟩, ⟨7, 988380⟩, ⟨8, 1083852⟩, ⟨9, 1083852⟩, ⟨10, 1161644⟩, ⟨11, 1161644⟩, ⟨12, 1218844⟩, ⟨13, 1218844⟩, ⟨14, 1257454⟩, ⟨15, 1257454⟩, ⟨16, 1258884⟩, ⟨17, 1281478⟩, ⟨18, 1283194⟩, ⟨19, 1283194⟩, ⟨20, 1283194⟩, ⟨21, 1283194⟩, ⟨22, 1283194⟩, ⟨23, 1296064⟩, ⟨24, 1296064⟩, ⟨25, 1296064⟩, ⟨26, 1296064⟩]⟩
theorem split_Certs19_29_ear_27_1_2_ok : checkEarDual ⟨27, true, [], 2, false, 9⟩ ear_27_1_2 = true := by decide +kernel
def ear_27_1_3 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 635664⟩, ⟨3, 635664⟩, ⟨4, 635664⟩, ⟨5, 837216⟩, ⟨6, 837216⟩, ⟨7, 996336⟩, ⟨8, 1083852⟩, ⟨9, 1113024⟩, ⟨10, 1193104⟩, ⟨11, 1215126⟩, ⟨12, 1244584⟩, ⟨13, 1258884⟩, ⟨14, 1258884⟩, ⟨15, 1258884⟩, ⟨16, 1258884⟩, ⟨17, 1283194⟩, ⟨18, 1283194⟩, ⟨19, 1283194⟩, ⟨20, 1283194⟩, ⟨21, 1283194⟩, ⟨22, 1283194⟩, ⟨23, 1296064⟩, ⟨24, 1296064⟩, ⟨25, 1296064⟩, ⟨26, 1296064⟩]⟩
theorem split_Certs19_29_ear_27_1_3_ok : checkEarDual ⟨27, true, [], 3, false, 9⟩ ear_27_1_3 = true := by decide +kernel
def ear_27_1_4 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 422484⟩, ⟨4, 422484⟩, ⟨5, 549780⟩, ⟨6, 549780⟩, ⟨7, 627572⟩, ⟨8, 704220⟩, ⟨9, 704220⟩, ⟨10, 704220⟩, ⟨11, 704220⟩, ⟨12, 754270⟩, ⟨13, 754270⟩, ⟨14, 754270⟩, ⟨15, 754270⟩, ⟨16, 754270⟩, ⟨17, 784729⟩, ⟨18, 784729⟩, ⟨19, 784729⟩, ⟨20, 784729⟩, ⟨21, 784729⟩, ⟨22, 784729⟩, ⟨23, 801889⟩, ⟨24, 801889⟩, ⟨25, 801889⟩, ⟨26, 801889⟩]⟩
theorem split_Certs19_29_ear_27_1_4_ok : checkEarDual ⟨27, true, [2], 0, false, 9⟩ ear_27_1_4 = true := by decide +kernel
def ear_27_1_5 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 422484⟩, ⟨4, 422484⟩, ⟨5, 549780⟩, ⟨6, 549780⟩, ⟨7, 637296⟩, ⟨8, 695640⟩, ⟨9, 695640⟩, ⟨10, 695640⟩, ⟨11, 695640⟩, ⟨12, 741400⟩, ⟨13, 741400⟩, ⟨14, 741400⟩, ⟨15, 741400⟩, ⟨16, 741400⟩, ⟨17, 773575⟩, ⟨18, 773575⟩, ⟨19, 773575⟩, ⟨20, 773575⟩, ⟨21, 773575⟩, ⟨22, 773575⟩, ⟨23, 794167⟩, ⟨24, 794167⟩, ⟨25, 794167⟩, ⟨26, 794167⟩]⟩
theorem split_Certs19_29_ear_27_1_5_ok : checkEarDual ⟨27, true, [2], 1, false, 9⟩ ear_27_1_5 = true := by decide +kernel
def ear_27_1_6 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 422484⟩, ⟨4, 422484⟩, ⟨5, 549780⟩, ⟨6, 549780⟩, ⟨7, 637296⟩, ⟨8, 695640⟩, ⟨9, 695640⟩, ⟨10, 741400⟩, ⟨11, 741400⟩, ⟨12, 768570⟩, ⟨13, 773575⟩, ⟨14, 781440⟩, ⟨15, 781440⟩, ⟨16, 781440⟩, ⟨17, 792880⟩, ⟨18, 799315⟩, ⟨19, 799315⟩, ⟨20, 799315⟩, ⟨21, 799315⟩, ⟨22, 799315⟩, ⟨23, 805750⟩, ⟨24, 808753⟩, ⟨25, 808753⟩, ⟨26, 808753⟩]⟩
theorem split_Certs19_29_ear_27_1_6_ok : checkEarDual ⟨27, true, [2], 2, false, 9⟩ ear_27_1_6 = true := by decide +kernel
def ear_27_1_7 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 422484⟩, ⟨4, 422484⟩, ⟨5, 549780⟩, ⟨6, 549780⟩, ⟨7, 647020⟩, ⟨8, 695640⟩, ⟨9, 715660⟩, ⟨10, 749122⟩, ⟨11, 749122⟩, ⟨12, 768570⟩, ⟨13, 781440⟩, ⟨14, 781440⟩, ⟨15, 781440⟩, ⟨16, 781440⟩, ⟨17, 792880⟩, ⟨18, 799315⟩, ⟨19, 799315⟩, ⟨20, 799315⟩, ⟨21, 799315⟩, ⟨22, 799315⟩, ⟨23, 805750⟩, ⟨24, 808753⟩, ⟨25, 808753⟩, ⟨26, 808753⟩]⟩
theorem split_Certs19_29_ear_27_1_7_ok : checkEarDual ⟨27, true, [2], 3, false, 9⟩ ear_27_1_7 = true := by decide +kernel
def ear_27_1_8 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 422484⟩, ⟨4, 422484⟩, ⟨5, 549780⟩, ⟨6, 549780⟩, ⟨7, 627572⟩, ⟨8, 704220⟩, ⟨9, 704220⟩, ⟨10, 704220⟩, ⟨11, 704220⟩, ⟨12, 754270⟩, ⟨13, 754270⟩, ⟨14, 754270⟩, ⟨15, 754270⟩, ⟨16, 754270⟩, ⟨17, 784729⟩, ⟨18, 784729⟩, ⟨19, 784729⟩, ⟨20, 784729⟩, ⟨21, 784729⟩, ⟨22, 784729⟩, ⟨23, 801889⟩, ⟨24, 801889⟩, ⟨25, 801889⟩, ⟨26, 801889⟩]⟩
theorem split_Certs19_29_ear_27_1_8_ok : checkEarDual ⟨27, true, [3], 0, false, 9⟩ ear_27_1_8 = true := by decide +kernel
def ear_27_1_9 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 422484⟩, ⟨4, 422484⟩, ⟨5, 549780⟩, ⟨6, 549780⟩, ⟨7, 637296⟩, ⟨8, 695640⟩, ⟨9, 695640⟩, ⟨10, 695640⟩, ⟨11, 695640⟩, ⟨12, 741400⟩, ⟨13, 741400⟩, ⟨14, 741400⟩, ⟨15, 741400⟩, ⟨16, 741400⟩, ⟨17, 773575⟩, ⟨18, 773575⟩, ⟨19, 773575⟩, ⟨20, 773575⟩, ⟨21, 773575⟩, ⟨22, 773575⟩, ⟨23, 794167⟩, ⟨24, 794167⟩, ⟨25, 794167⟩, ⟨26, 794167⟩]⟩
theorem split_Certs19_29_ear_27_1_9_ok : checkEarDual ⟨27, true, [3], 1, false, 9⟩ ear_27_1_9 = true := by decide +kernel
def ear_27_1_10 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 422484⟩, ⟨4, 422484⟩, ⟨5, 549780⟩, ⟨6, 549780⟩, ⟨7, 637296⟩, ⟨8, 695640⟩, ⟨9, 695640⟩, ⟨10, 741400⟩, ⟨11, 741400⟩, ⟨12, 768570⟩, ⟨13, 773575⟩, ⟨14, 792880⟩, ⟨15, 792880⟩, ⟨16, 792880⟩, ⟨17, 792880⟩, ⟨18, 805750⟩, ⟨19, 805750⟩, ⟨20, 805750⟩, ⟨21, 805750⟩, ⟨22, 805750⟩, ⟨23, 805750⟩, ⟨24, 812185⟩, ⟨25, 812185⟩, ⟨26, 812185⟩]⟩
theorem split_Certs19_29_ear_27_1_10_ok : checkEarDual ⟨27, true, [3], 2, false, 9⟩ ear_27_1_10 = true := by decide +kernel
def ear_27_1_11 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 422484⟩, ⟨4, 422484⟩, ⟨5, 549780⟩, ⟨6, 549780⟩, ⟨7, 647020⟩, ⟨8, 695640⟩, ⟨9, 715660⟩, ⟨10, 760705⟩, ⟨11, 768570⟩, ⟨12, 768570⟩, ⟨13, 792880⟩, ⟨14, 792880⟩, ⟨15, 792880⟩, ⟨16, 792880⟩, ⟨17, 792880⟩, ⟨18, 805750⟩, ⟨19, 805750⟩, ⟨20, 805750⟩, ⟨21, 805750⟩, ⟨22, 805750⟩, ⟨23, 805750⟩, ⟨24, 812185⟩, ⟨25, 812185⟩, ⟨26, 812185⟩]⟩
theorem split_Certs19_29_ear_27_1_11_ok : checkEarDual ⟨27, true, [3], 3, false, 9⟩ ear_27_1_11 = true := by decide +kernel
def ear_27_1_12 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 273768⟩, ⟨5, 351560⟩, ⟨6, 351560⟩, ⟨7, 397320⟩, ⟨8, 440935⟩, ⟨9, 440935⟩, ⟨10, 440935⟩, ⟨11, 440935⟩, ⟨12, 467962⟩, ⟨13, 467962⟩, ⟨14, 467962⟩, ⟨15, 467962⟩, ⟨16, 467962⟩, ⟨17, 483406⟩, ⟨18, 483406⟩, ⟨19, 483406⟩, ⟨20, 483406⟩, ⟨21, 483406⟩, ⟨22, 483406⟩, ⟨23, 491458⟩, ⟨24, 491458⟩, ⟨25, 491458⟩, ⟨26, 491458⟩]⟩
theorem split_Certs19_29_ear_27_1_12_ok : checkEarDual ⟨27, true, [2, 3], 0, false, 9⟩ ear_27_1_12 = true := by decide +kernel
def ear_27_1_13 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 273768⟩, ⟨5, 351560⟩, ⟨6, 351560⟩, ⟨7, 400180⟩, ⟨8, 434500⟩, ⟨9, 434500⟩, ⟨10, 434500⟩, ⟨11, 434500⟩, ⟨12, 460240⟩, ⟨13, 460240⟩, ⟨14, 460240⟩, ⟨15, 460240⟩, ⟨16, 460240⟩, ⟨17, 477400⟩, ⟨18, 477400⟩, ⟨19, 477400⟩, ⟨20, 477400⟩, ⟨21, 477400⟩, ⟨22, 477400⟩, ⟨23, 487696⟩, ⟨24, 487696⟩, ⟨25, 487696⟩, ⟨26, 487696⟩]⟩
theorem split_Certs19_29_ear_27_1_13_ok : checkEarDual ⟨27, true, [2, 3], 1, false, 9⟩ ear_27_1_13 = true := by decide +kernel
def ear_27_1_14 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 273768⟩, ⟨5, 351560⟩, ⟨6, 351560⟩, ⟨7, 400180⟩, ⟨8, 434500⟩, ⟨9, 434500⟩, ⟨10, 460240⟩, ⟨11, 460240⟩, ⟨12, 473110⟩, ⟨13, 477400⟩, ⟨14, 479545⟩, ⟨15, 479545⟩, ⟨16, 479545⟩, ⟨17, 485980⟩, ⟨18, 488983⟩, ⟨19, 488983⟩, ⟨20, 488983⟩, ⟨21, 488983⟩, ⟨22, 488983⟩, ⟨23, 492415⟩, ⟨24, 493702⟩, ⟨25, 493702⟩, ⟨26, 493702⟩]⟩
theorem split_Certs19_29_ear_27_1_14_ok : checkEarDual ⟨27, true, [2, 3], 2, false, 9⟩ ear_27_1_14 = true := by decide +kernel
def ear_27_1_15 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 273768⟩, ⟨5, 351560⟩, ⟨6, 351560⟩, ⟨7, 408760⟩, ⟨8, 434500⟩, ⟨9, 447370⟩, ⟨10, 461670⟩, ⟨11, 461670⟩, ⟨12, 473110⟩, ⟨13, 479545⟩, ⟨14, 479545⟩, ⟨15, 479545⟩, ⟨16, 479545⟩, ⟨17, 485980⟩, ⟨18, 488983⟩, ⟨19, 488983⟩, ⟨20, 488983⟩, ⟨21, 488983⟩, ⟨22, 488983⟩, ⟨23, 492415⟩, ⟨24, 493702⟩, ⟨25, 493702⟩, ⟨26, 493702⟩]⟩
theorem split_Certs19_29_ear_27_1_15_ok : checkEarDual ⟨27, true, [2, 3], 3, false, 9⟩ ear_27_1_15 = true := by decide +kernel
def ear_27_1_16 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 1013574⟩, ⟨3, 635664⟩, ⟨4, 635664⟩, ⟨5, 786828⟩, ⟨6, 837216⟩, ⟨7, 964512⟩, ⟨8, 1093576⟩, ⟨9, 1093576⟩, ⟨10, 1093576⟩, ⟨11, 1093576⟩, ⟨12, 1181664⟩, ⟨13, 1181664⟩, ⟨14, 1181664⟩, ⟨15, 1181664⟩, ⟨16, 1181664⟩, ⟨17, 1238149⟩, ⟨18, 1238149⟩, ⟨19, 1238149⟩, ⟨20, 1238149⟩, ⟨21, 1238149⟩, ⟨22, 1238149⟩, ⟨23, 1272040⟩, ⟨24, 1272040⟩, ⟨25, 1272040⟩, ⟨26, 1272040⟩]⟩
theorem split_Certs19_29_ear_27_1_16_ok : checkEarDual ⟨27, true, [], 0, true, 9⟩ ear_27_1_16 = true := by decide +kernel
def ear_27_1_17 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 810084⟩, ⟨3, 635664⟩, ⟨4, 635664⟩, ⟨5, 786828⟩, ⟨6, 837216⟩, ⟨7, 964512⟩, ⟨8, 1083852⟩, ⟨9, 1083852⟩, ⟨10, 1083852⟩, ⟨11, 1083852⟩, ⟨12, 1161644⟩, ⟨13, 1161644⟩, ⟨14, 1161644⟩, ⟨15, 1161644⟩, ⟨16, 1161644⟩, ⟨17, 1218844⟩, ⟨18, 1218844⟩, ⟨19, 1218844⟩, ⟨20, 1218844⟩, ⟨21, 1218844⟩, ⟨22, 1218844⟩, ⟨23, 1257454⟩, ⟨24, 1257454⟩, ⟨25, 1257454⟩, ⟨26, 1257454⟩]⟩
theorem split_Certs19_29_ear_27_1_17_ok : checkEarDual ⟨27, true, [], 1, true, 9⟩ ear_27_1_17 = true := by decide +kernel
def ear_27_1_18 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 649230⟩, ⟨4, 422484⟩, ⟨5, 517956⟩, ⟨6, 549780⟩, ⟨7, 627572⟩, ⟨8, 704220⟩, ⟨9, 704220⟩, ⟨10, 704220⟩, ⟨11, 704220⟩, ⟨12, 754270⟩, ⟨13, 754270⟩, ⟨14, 754270⟩, ⟨15, 754270⟩, ⟨16, 754270⟩, ⟨17, 784729⟩, ⟨18, 784729⟩, ⟨19, 784729⟩, ⟨20, 784729⟩, ⟨21, 784729⟩, ⟨22, 784729⟩, ⟨23, 801889⟩, ⟨24, 801889⟩, ⟨25, 801889⟩, ⟨26, 801889⟩]⟩
theorem split_Certs19_29_ear_27_1_18_ok : checkEarDual ⟨27, true, [3], 0, true, 9⟩ ear_27_1_18 = true := by decide +kernel
def ear_27_1_19 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 523260⟩, ⟨4, 422484⟩, ⟨5, 517956⟩, ⟨6, 549780⟩, ⟨7, 627572⟩, ⟨8, 695640⟩, ⟨9, 695640⟩, ⟨10, 695640⟩, ⟨11, 695640⟩, ⟨12, 741400⟩, ⟨13, 741400⟩, ⟨14, 741400⟩, ⟨15, 741400⟩, ⟨16, 741400⟩, ⟨17, 773575⟩, ⟨18, 773575⟩, ⟨19, 773575⟩, ⟨20, 773575⟩, ⟨21, 773575⟩, ⟨22, 773575⟩, ⟨23, 794167⟩, ⟨24, 794167⟩, ⟨25, 794167⟩, ⟨26, 794167⟩]⟩
theorem split_Certs19_29_ear_27_1_19_ok : checkEarDual ⟨27, true, [3], 1, true, 9⟩ ear_27_1_19 = true := by decide +kernel

theorem caseII_27 {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hII : CaseIICore G) (hcard : (counts G).card = 27) :
    ∃ S : Finset α, Feasible G S ∧ (27 + 1) / 2 ≤ S.card := by
  rcases hII.shape with hpl | ⟨s, hsC, w, hwC, hsw, hcn2, hts1, hext, hrest⟩
  · rcases caseII_pivot_cases G hII with ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩
    · exact other_dual_caseII G hII hcard ⟨13, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inl ⟨hpl, split_Certs19_29_other_27_0_0_ok⟩)
    · exact other_dual_caseII G hII hcard ⟨13, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inl ⟨hpl, split_Certs19_29_other_27_0_1_ok⟩)
    · exact other_dual_caseII G hII hcard ⟨13, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inl ⟨hpl, split_Certs19_29_other_27_0_2_ok⟩)
    · exact other_dual_caseII G hII hcard ⟨13, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inl ⟨hpl, split_Certs19_29_other_27_0_3_ok⟩)
    · exact other_dual_caseII G hII hcard ⟨13, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inl ⟨hpl, split_Certs19_29_other_27_0_4_ok⟩)
    · exact other_dual_caseII G hII hcard ⟨13, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inl ⟨hpl, split_Certs19_29_other_27_0_5_ok⟩)
    · exact other_dual_caseII G hII hcard ⟨13, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inl ⟨hpl, split_Certs19_29_other_27_0_6_ok⟩)
    · exact other_dual_caseII G hII hcard ⟨13, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inl ⟨hpl, split_Certs19_29_other_27_0_7_ok⟩)
    · exact other_dual_caseII G hII hcard ⟨13, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inl ⟨hpl, split_Certs19_29_other_27_0_8_ok⟩)
  · rcases caseII_pivot_cases G hII with ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩
    · exfalso
      have h1I : (1 : ℕ) ∈ (pivots G).image G.numTrianglesAtVertex := by rw [hI]; simp
      obtain ⟨p, hp, htp1⟩ := mem_image.mp h1I
      have heq := hII.inj_counts hsC ((mem_pivots G).mp hp).1 (hts1.trans htp1.symm)
      have hpv := (mem_pivots G).mp hp
      rw [heq, hpv.2.2, card_neighborFinset_eq_degree, hpv.2.1] at hcn2
      exact absurd hcn2 (by decide)
    · exact other_dual_caseII G hII hcard ⟨13, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inr ⟨⟨s, hsC, w, hwC, hsw, hcn2, hts1, hext, hrest⟩, split_Certs19_29_other_27_1_0_ok⟩)
    · exact other_dual_caseII G hII hcard ⟨13, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inr ⟨⟨s, hsC, w, hwC, hsw, hcn2, hts1, hext, hrest⟩, split_Certs19_29_other_27_1_1_ok⟩)
    · exfalso
      have h1I : (1 : ℕ) ∈ (pivots G).image G.numTrianglesAtVertex := by rw [hI]; simp
      obtain ⟨p, hp, htp1⟩ := mem_image.mp h1I
      have heq := hII.inj_counts hsC ((mem_pivots G).mp hp).1 (hts1.trans htp1.symm)
      have hpv := (mem_pivots G).mp hp
      rw [heq, hpv.2.2, card_neighborFinset_eq_degree, hpv.2.1] at hcn2
      exact absurd hcn2 (by decide)
    · exfalso
      have h1I : (1 : ℕ) ∈ (pivots G).image G.numTrianglesAtVertex := by rw [hI]; simp
      obtain ⟨p, hp, htp1⟩ := mem_image.mp h1I
      have heq := hII.inj_counts hsC ((mem_pivots G).mp hp).1 (hts1.trans htp1.symm)
      have hpv := (mem_pivots G).mp hp
      rw [heq, hpv.2.2, card_neighborFinset_eq_degree, hpv.2.1] at hcn2
      exact absurd hcn2 (by decide)
    · exfalso
      have h1I : (1 : ℕ) ∈ (pivots G).image G.numTrianglesAtVertex := by rw [hI]; simp
      obtain ⟨p, hp, htp1⟩ := mem_image.mp h1I
      have heq := hII.inj_counts hsC ((mem_pivots G).mp hp).1 (hts1.trans htp1.symm)
      have hpv := (mem_pivots G).mp hp
      rw [heq, hpv.2.2, card_neighborFinset_eq_degree, hpv.2.1] at hcn2
      exact absurd hcn2 (by decide)
    · exact other_dual_caseII G hII hcard ⟨13, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inr ⟨⟨s, hsC, w, hwC, hsw, hcn2, hts1, hext, hrest⟩, split_Certs19_29_other_27_1_2_ok⟩)
    · exfalso
      have h1I : (1 : ℕ) ∈ (pivots G).image G.numTrianglesAtVertex := by rw [hI]; simp
      obtain ⟨p, hp, htp1⟩ := mem_image.mp h1I
      have heq := hII.inj_counts hsC ((mem_pivots G).mp hp).1 (hts1.trans htp1.symm)
      have hpv := (mem_pivots G).mp hp
      rw [heq, hpv.2.2, card_neighborFinset_eq_degree, hpv.2.1] at hcn2
      exact absurd hcn2 (by decide)
    · exfalso
      have h1I : (1 : ℕ) ∈ (pivots G).image G.numTrianglesAtVertex := by rw [hI]; simp
      obtain ⟨p, hp, htp1⟩ := mem_image.mp h1I
      have heq := hII.inj_counts hsC ((mem_pivots G).mp hp).1 (hts1.trans htp1.symm)
      have hpv := (mem_pivots G).mp hp
      rw [heq, hpv.2.2, card_neighborFinset_eq_degree, hpv.2.1] at hcn2
      exact absurd hcn2 (by decide)

theorem petal_27 {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hP : PetalCore G) (hcard : (counts G).card = 27) (hpiv : (pivots G).Nonempty) :
    ∃ S : Finset α, Feasible G S ∧ (27 + 1) / 2 ≤ S.card := by
  rcases petal_pivot_cases G hP hpiv with hI | hI | hI
  · exact other_dual_petal G hP hcard ⟨13, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ split_Certs19_29_other_27_2_0_ok
  · exact other_dual_petal G hP hcard ⟨13, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ split_Certs19_29_other_27_2_1_ok
  · exact other_dual_petal G hP hcard ⟨13, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ split_Certs19_29_other_27_2_2_ok

theorem ear_27 {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hE : EarCore G) (hcard : (counts G).card = 27) :
    ∃ S : Finset α, Feasible G S ∧ (27 + 1) / 2 ≤ S.card := by
  obtain ⟨many, pivs, q, low, e₁, x, y, hmany, hpivs, hq3, hlow_imp, hnd, hmem1, hmem2, he₁, hx, hy, he₁x, he₁y, hxy, hNe₁, hq, hlow⟩ := ear_strata_cases G hE
  have hU_card : (core G \ pivots G).card = 25 - pivs.length := by
    have hpiv_sub : pivots G ⊆ core G := fun p hp => ((mem_pivots G).mp hp).1
    have hpiv_c : (pivots G).card = pivs.length := by
      have h1 : ((pivots G).image G.numTrianglesAtVertex).card = (pivots G).card := card_image_of_injOn (hE.inj_counts.mono fun v hv => hpiv_sub hv)
      have h2 : (pivots G).image G.numTrianglesAtVertex = pivs.toFinset := by ext t; simp only [List.mem_toFinset]; exact ⟨hmem2 t, hmem1 t⟩
      rw [← h1, h2, List.toFinset_card_of_nodup hnd]
    rw [card_sdiff_of_subset hpiv_sub, ← hpiv_c]; have := hE.card_eq; omega
  cases many
  · cases low
    · rcases hpivs with rfl | rfl | rfl | rfl <;> interval_cases q
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_0_0_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_0_1_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_0_2_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_0_3_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_0_4_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_0_5_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_0_6_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_0_7_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_0_8_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_0_9_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_0_10_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_0_11_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_0_12_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_0_13_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_0_14_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_0_15_ok
    · obtain ⟨hp_no2, hq1⟩ := hlow_imp rfl
      rcases hp_no2 with rfl | rfl <;> interval_cases q
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_0_16_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_0_17_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_0_18_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_0_19_ok
  · cases low
    · rcases hpivs with rfl | rfl | rfl | rfl <;> interval_cases q
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_1_0_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_1_1_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_1_2_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_1_3_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_1_4_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_1_5_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_1_6_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_1_7_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_1_8_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_1_9_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_1_10_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_1_11_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_1_12_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_1_13_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_1_14_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_1_15_ok
    · obtain ⟨hp_no2, hq1⟩ := hlow_imp rfl
      rcases hp_no2 with rfl | rfl <;> interval_cases q
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_1_16_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_1_17_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_1_18_ok
      · exact ear_dual_sound G hE hcard ⟨13, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Certs19_29_ear_27_1_19_ok

 

def other_29_0_0 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 1348050⟩, ⟨3, 1348050⟩, ⟨4, 1348050⟩, ⟨5, 1813170⟩, ⟨6, 1813170⟩, ⟨7, 2200770⟩, ⟨8, 2503098⟩, ⟨9, 2503098⟩, ⟨10, 2694960⟩, ⟨11, 2753100⟩, ⟨12, 2845206⟩, ⟨13, 2845206⟩, ⟨14, 2845206⟩, ⟨15, 2845206⟩, ⟨16, 2906202⟩, ⟨17, 2945540⟩, ⟨18, 2945540⟩, ⟨19, 2945540⟩, ⟨20, 2945540⟩, ⟨21, 2945540⟩, ⟨22, 3000348⟩, ⟨23, 3011866⟩, ⟨24, 3011866⟩, ⟨25, 3011866⟩, ⟨26, 3011866⟩, ⟨27, 3011866⟩, ⟨28, 3011866⟩]⟩
theorem split_Certs19_29_other_29_0_0_ok : checkOtherDual ⟨29, 0, [1], false, 9⟩ other_29_0_0 = true := by decide +kernel
def other_29_0_1 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨1, 1348050⟩, ⟨3, 1348050⟩, ⟨4, 1348050⟩, ⟨5, 1813170⟩, ⟨6, 1813170⟩, ⟨7, 2200770⟩, ⟨8, 2503098⟩, ⟨9, 2503098⟩, ⟨10, 2725866⟩, ⟨11, 2753100⟩, ⟨12, 2881450⟩, ⟨13, 2906202⟩, ⟨14, 2906202⟩, ⟨15, 2906202⟩, ⟨16, 2906202⟩, ⟨17, 3000348⟩, ⟨18, 3000348⟩, ⟨19, 3000348⟩, ⟨20, 3000348⟩, ⟨21, 3000348⟩, ⟨22, 3000348⟩, ⟨23, 3056482⟩, ⟨24, 3056482⟩, ⟨25, 3056482⟩, ⟨26, 3056482⟩, ⟨27, 3056482⟩, ⟨28, 3056482⟩]⟩
theorem split_Certs19_29_other_29_0_1_ok : checkOtherDual ⟨29, 0, [2], false, 9⟩ other_29_0_1 = true := by decide +kernel
def other_29_0_2 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨1, 1348050⟩, ⟨2, 1348050⟩, ⟨4, 1348050⟩, ⟨5, 1813170⟩, ⟨6, 1813170⟩, ⟨7, 2200770⟩, ⟨8, 2503098⟩, ⟨9, 2503098⟩, ⟨10, 2725866⟩, ⟨11, 2881450⟩, ⟨12, 2881450⟩, ⟨13, 2956590⟩, ⟨14, 2956590⟩, ⟨15, 3032172⟩, ⟨16, 3032172⟩, ⟨17, 3032172⟩, ⟨18, 3032172⟩, ⟨19, 3032172⟩, ⟨20, 3075930⟩, ⟨21, 3075930⟩, ⟨22, 3075930⟩, ⟨23, 3075930⟩, ⟨24, 3075930⟩, ⟨25, 3075930⟩, ⟨26, 3100240⟩, ⟨27, 3100240⟩, ⟨28, 3100240⟩]⟩
theorem split_Certs19_29_other_29_0_2_ok : checkOtherDual ⟨29, 0, [3], false, 9⟩ other_29_0_2 = true := by decide +kernel
def other_29_0_3 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 935085⟩, ⟨4, 935085⟩, ⟨5, 1245165⟩, ⟨6, 1245165⟩, ⟨7, 1497105⟩, ⟨8, 1688049⟩, ⟨9, 1688049⟩, ⟨10, 1782195⟩, ⟨11, 1824627⟩, ⟨12, 1876341⟩, ⟨13, 1876341⟩, ⟨14, 1876341⟩, ⟨15, 1876341⟩, ⟨16, 1918773⟩, ⟨17, 1938299⟩, ⟨18, 1938299⟩, ⟨19, 1938299⟩, ⟨20, 1938299⟩, ⟨21, 1938299⟩, ⟨22, 1974907⟩, ⟨23, 1978625⟩, ⟨24, 1978625⟩, ⟨25, 1978625⟩, ⟨26, 1978625⟩, ⟨27, 1978625⟩, ⟨28, 1978625⟩]⟩
theorem split_Certs19_29_other_29_0_3_ok : checkOtherDual ⟨29, 0, [1, 2], false, 9⟩ other_29_0_3 = true := by decide +kernel
def other_29_0_4 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 935085⟩, ⟨4, 935085⟩, ⟨5, 1245165⟩, ⟨6, 1245165⟩, ⟨7, 1497105⟩, ⟨8, 1623075⟩, ⟨9, 1623075⟩, ⟨10, 1623075⟩, ⟨11, 1759653⟩, ⟨12, 1759653⟩, ⟨13, 1759653⟩, ⟨14, 1759653⟩, ⟨15, 1759653⟩, ⟨16, 1858219⟩, ⟨17, 1858219⟩, ⟨18, 1858219⟩, ⟨19, 1858219⟩, ⟨20, 1858219⟩, ⟨21, 1858219⟩, ⟨22, 1927145⟩, ⟨23, 1927145⟩, ⟨24, 1927145⟩, ⟨25, 1927145⟩, ⟨26, 1927145⟩, ⟨27, 1927145⟩, ⟨28, 1927145⟩]⟩
theorem split_Certs19_29_other_29_0_4_ok : checkOtherDual ⟨29, 0, [1, 2], true, 9⟩ other_29_0_4 = true := by decide +kernel
def other_29_0_5 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 935085⟩, ⟨4, 935085⟩, ⟨5, 1245165⟩, ⟨6, 1245165⟩, ⟨7, 1497105⟩, ⟨8, 1688049⟩, ⟨9, 1688049⟩, ⟨10, 1782195⟩, ⟨11, 1824627⟩, ⟨12, 1876341⟩, ⟨13, 1876341⟩, ⟨14, 1876341⟩, ⟨15, 1876341⟩, ⟨16, 1918773⟩, ⟨17, 1938299⟩, ⟨18, 1938299⟩, ⟨19, 1938299⟩, ⟨20, 1938299⟩, ⟨21, 1938299⟩, ⟨22, 1974907⟩, ⟨23, 1978625⟩, ⟨24, 1978625⟩, ⟨25, 1978625⟩, ⟨26, 1978625⟩, ⟨27, 1978625⟩, ⟨28, 1978625⟩]⟩
theorem split_Certs19_29_other_29_0_5_ok : checkOtherDual ⟨29, 0, [1, 3], false, 9⟩ other_29_0_5 = true := by decide +kernel
def other_29_0_6 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨1, 935085⟩, ⟨4, 935085⟩, ⟨5, 1245165⟩, ⟨6, 1245165⟩, ⟨7, 1497105⟩, ⟨8, 1688049⟩, ⟨9, 1688049⟩, ⟨10, 1824185⟩, ⟨11, 1824627⟩, ⟨12, 1915705⟩, ⟨13, 1918773⟩, ⟨14, 1918773⟩, ⟨15, 1918773⟩, ⟨16, 1918773⟩, ⟨17, 1974907⟩, ⟨18, 1974907⟩, ⟨19, 1974907⟩, ⟨20, 1974907⟩, ⟨21, 1974907⟩, ⟨22, 1974907⟩, ⟨23, 2007225⟩, ⟨24, 2007225⟩, ⟨25, 2007225⟩, ⟨26, 2007225⟩, ⟨27, 2007225⟩, ⟨28, 2007225⟩]⟩
theorem split_Certs19_29_other_29_0_6_ok : checkOtherDual ⟨29, 0, [2, 3], false, 9⟩ other_29_0_6 = true := by decide +kernel
def other_29_0_7 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 635664⟩, ⟨5, 837216⟩, ⟨6, 837216⟩, ⟨7, 996336⟩, ⟨8, 1113024⟩, ⟨9, 1113024⟩, ⟨10, 1153246⟩, ⟨11, 1183302⟩, ⟨12, 1210836⟩, ⟨13, 1210836⟩, ⟨14, 1210836⟩, ⟨15, 1210836⟩, ⟨16, 1239436⟩, ⟨17, 1248159⟩, ⟨18, 1248159⟩, ⟨19, 1248159⟩, ⟨20, 1248159⟩, ⟨21, 1248159⟩, ⟨22, 1271754⟩, ⟨23, 1272040⟩, ⟨24, 1272040⟩, ⟨25, 1272040⟩, ⟨26, 1272040⟩, ⟨27, 1272040⟩, ⟨28, 1272040⟩]⟩
theorem split_Certs19_29_other_29_0_7_ok : checkOtherDual ⟨29, 0, [1, 2, 3], false, 9⟩ other_29_0_7 = true := by decide +kernel
def other_29_0_8 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 635664⟩, ⟨5, 837216⟩, ⟨6, 837216⟩, ⟨7, 996336⟩, ⟨8, 1056006⟩, ⟨9, 1056006⟩, ⟨10, 1056006⟩, ⟨11, 1142196⟩, ⟨12, 1142196⟩, ⟨13, 1142196⟩, ⟨14, 1142196⟩, ⟨15, 1142196⟩, ⟨16, 1203114⟩, ⟨17, 1203114⟩, ⟨18, 1203114⟩, ⟨19, 1203114⟩, ⟨20, 1203114⟩, ⟨21, 1203114⟩, ⟨22, 1244584⟩, ⟨23, 1244584⟩, ⟨24, 1244584⟩, ⟨25, 1244584⟩, ⟨26, 1244584⟩, ⟨27, 1244584⟩, ⟨28, 1244584⟩]⟩
theorem split_Certs19_29_other_29_0_8_ok : checkOtherDual ⟨29, 0, [1, 2, 3], true, 9⟩ other_29_0_8 = true := by decide +kernel
def other_29_1_0 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨1, 1817046⟩, ⟨3, 1348050⟩, ⟨4, 1348050⟩, ⟨5, 1813170⟩, ⟨6, 1813170⟩, ⟨7, 2200770⟩, ⟨8, 2503098⟩, ⟨9, 2503098⟩, ⟨10, 2725866⟩, ⟨11, 2753100⟩, ⟨12, 2881450⟩, ⟨13, 2906202⟩, ⟨14, 2906202⟩, ⟨15, 2906202⟩, ⟨16, 2906202⟩, ⟨17, 3000348⟩, ⟨18, 3000348⟩, ⟨19, 3000348⟩, ⟨20, 3000348⟩, ⟨21, 3000348⟩, ⟨22, 3000348⟩, ⟨23, 3056482⟩, ⟨24, 3056482⟩, ⟨25, 3056482⟩, ⟨26, 3056482⟩, ⟨27, 3056482⟩, ⟨28, 3056482⟩]⟩
theorem split_Certs19_29_other_29_1_0_ok : checkOtherDual ⟨29, 1, [2], false, 9⟩ other_29_1_0 = true := by decide +kernel
def other_29_1_1 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨1, 1817046⟩, ⟨2, 1348050⟩, ⟨4, 1348050⟩, ⟨5, 1813170⟩, ⟨6, 1813170⟩, ⟨7, 2200770⟩, ⟨8, 2503098⟩, ⟨9, 2503098⟩, ⟨10, 2725866⟩, ⟨11, 2881450⟩, ⟨12, 2881450⟩, ⟨13, 2956590⟩, ⟨14, 2956590⟩, ⟨15, 3032172⟩, ⟨16, 3032172⟩, ⟨17, 3032172⟩, ⟨18, 3032172⟩, ⟨19, 3032172⟩, ⟨20, 3075930⟩, ⟨21, 3075930⟩, ⟨22, 3075930⟩, ⟨23, 3075930⟩, ⟨24, 3075930⟩, ⟨25, 3075930⟩, ⟨26, 3100240⟩, ⟨27, 3100240⟩, ⟨28, 3100240⟩]⟩
theorem split_Certs19_29_other_29_1_1_ok : checkOtherDual ⟨29, 1, [3], false, 9⟩ other_29_1_1 = true := by decide +kernel
def other_29_1_2 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨1, 1225785⟩, ⟨4, 935085⟩, ⟨5, 1245165⟩, ⟨6, 1245165⟩, ⟨7, 1497105⟩, ⟨8, 1688049⟩, ⟨9, 1688049⟩, ⟨10, 1824185⟩, ⟨11, 1824627⟩, ⟨12, 1915705⟩, ⟨13, 1918773⟩, ⟨14, 1918773⟩, ⟨15, 1918773⟩, ⟨16, 1918773⟩, ⟨17, 1974907⟩, ⟨18, 1974907⟩, ⟨19, 1974907⟩, ⟨20, 1974907⟩, ⟨21, 1974907⟩, ⟨22, 1974907⟩, ⟨23, 2007225⟩, ⟨24, 2007225⟩, ⟨25, 2007225⟩, ⟨26, 2007225⟩, ⟨27, 2007225⟩, ⟨28, 2007225⟩]⟩
theorem split_Certs19_29_other_29_1_2_ok : checkOtherDual ⟨29, 1, [2, 3], false, 9⟩ other_29_1_2 = true := by decide +kernel
def other_29_2_0 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 935085⟩, ⟨4, 935085⟩, ⟨5, 1245165⟩, ⟨6, 1245165⟩, ⟨7, 1497105⟩, ⟨8, 1688049⟩, ⟨9, 1688049⟩, ⟨10, 1824185⟩, ⟨11, 1824627⟩, ⟨12, 1915705⟩, ⟨13, 1918773⟩, ⟨14, 1918773⟩, ⟨15, 1918773⟩, ⟨16, 1918773⟩, ⟨17, 1974907⟩, ⟨18, 1974907⟩, ⟨19, 1974907⟩, ⟨20, 1974907⟩, ⟨21, 1974907⟩, ⟨22, 1974907⟩, ⟨23, 2007225⟩, ⟨24, 2007225⟩, ⟨25, 2007225⟩, ⟨26, 2007225⟩, ⟨27, 2007225⟩, ⟨28, 2007225⟩]⟩
theorem split_Certs19_29_other_29_2_0_ok : checkOtherDual ⟨29, 2, [2], false, 9⟩ other_29_2_0 = true := by decide +kernel
def other_29_2_1 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 935085⟩, ⟨4, 935085⟩, ⟨5, 1245165⟩, ⟨6, 1245165⟩, ⟨7, 1497105⟩, ⟨8, 1688049⟩, ⟨9, 1688049⟩, ⟨10, 1824185⟩, ⟨11, 1915705⟩, ⟨12, 1915705⟩, ⟨13, 1950597⟩, ⟨14, 1950597⟩, ⟨15, 1994355⟩, ⟨16, 1994355⟩, ⟨17, 1994355⟩, ⟨18, 1994355⟩, ⟨19, 1994355⟩, ⟨20, 2018665⟩, ⟨21, 2018665⟩, ⟨22, 2018665⟩, ⟨23, 2018665⟩, ⟨24, 2018665⟩, ⟨25, 2018665⟩, ⟨26, 2031535⟩, ⟨27, 2031535⟩, ⟨28, 2031535⟩]⟩
theorem split_Certs19_29_other_29_2_1_ok : checkOtherDual ⟨29, 2, [3], false, 9⟩ other_29_2_1 = true := by decide +kernel
def other_29_2_2 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 635664⟩, ⟨5, 837216⟩, ⟨6, 837216⟩, ⟨7, 996336⟩, ⟨8, 1113024⟩, ⟨9, 1113024⟩, ⟨10, 1183302⟩, ⟨11, 1183302⟩, ⟨12, 1239436⟩, ⟨13, 1239436⟩, ⟨14, 1239436⟩, ⟨15, 1239436⟩, ⟨16, 1239436⟩, ⟨17, 1271754⟩, ⟨18, 1271754⟩, ⟨19, 1271754⟩, ⟨20, 1271754⟩, ⟨21, 1271754⟩, ⟨22, 1271754⟩, ⟨23, 1289629⟩, ⟨24, 1289629⟩, ⟨25, 1289629⟩, ⟨26, 1289629⟩, ⟨27, 1289629⟩, ⟨28, 1289629⟩]⟩
theorem split_Certs19_29_other_29_2_2_ok : checkOtherDual ⟨29, 2, [2, 3], false, 9⟩ other_29_2_2 = true := by decide +kernel
def ear_29_0_0 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 1348050⟩, ⟨3, 1348050⟩, ⟨4, 1348050⟩, ⟨5, 1813170⟩, ⟨6, 1813170⟩, ⟨7, 2123250⟩, ⟨8, 2452710⟩, ⟨9, 2452710⟩, ⟨10, 2452710⟩, ⟨11, 2452710⟩, ⟨12, 2694042⟩, ⟨13, 2694042⟩, ⟨14, 2694042⟩, ⟨15, 2694042⟩, ⟨16, 2694042⟩, ⟨17, 2862002⟩, ⟨18, 2862002⟩, ⟨19, 2862002⟩, ⟨20, 2862002⟩, ⟨21, 2862002⟩, ⟨22, 2862002⟩, ⟨23, 2972970⟩, ⟨24, 2972970⟩, ⟨25, 2972970⟩, ⟨26, 2972970⟩, ⟨27, 2972970⟩, ⟨28, 2972970⟩]⟩
theorem split_Certs19_29_ear_29_0_0_ok : checkEarDual ⟨29, false, [], 0, false, 9⟩ ear_29_0_0 = true := by decide +kernel
def ear_29_0_1 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 1348050⟩, ⟨3, 1348050⟩, ⟨4, 1348050⟩, ⟨5, 1813170⟩, ⟨6, 1813170⟩, ⟨7, 2200770⟩, ⟨8, 2452710⟩, ⟨9, 2452710⟩, ⟨10, 2452710⟩, ⟨11, 2452710⟩, ⟨12, 2654262⟩, ⟨13, 2654262⟩, ⟨14, 2654262⟩, ⟨15, 2654262⟩, ⟨16, 2654262⟩, ⟨17, 2813382⟩, ⟨18, 2813382⟩, ⟨19, 2813382⟩, ⟨20, 2813382⟩, ⟨21, 2813382⟩, ⟨22, 2813382⟩, ⟨23, 2930070⟩, ⟨24, 2930070⟩, ⟨25, 2930070⟩, ⟨26, 2930070⟩, ⟨27, 2930070⟩, ⟨28, 2930070⟩]⟩
theorem split_Certs19_29_ear_29_0_1_ok : checkEarDual ⟨29, false, [], 1, false, 9⟩ ear_29_0_1 = true := by decide +kernel
def ear_29_0_2 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 1348050⟩, ⟨3, 1348050⟩, ⟨4, 1348050⟩, ⟨5, 1813170⟩, ⟨6, 1813170⟩, ⟨7, 2200770⟩, ⟨8, 2452710⟩, ⟨9, 2452710⟩, ⟨10, 2654262⟩, ⟨11, 2654262⟩, ⟨12, 2813382⟩, ⟨13, 2813382⟩, ⟨14, 2930070⟩, ⟨15, 2930070⟩, ⟨16, 3010150⟩, ⟨17, 3010150⟩, ⟨18, 3032172⟩, ⟨19, 3061630⟩, ⟨20, 3075930⟩, ⟨21, 3075930⟩, ⟨22, 3075930⟩, ⟨23, 3075930⟩, ⟨24, 3075930⟩, ⟨25, 3100240⟩, ⟨26, 3100240⟩, ⟨27, 3100240⟩, ⟨28, 3100240⟩]⟩
theorem split_Certs19_29_ear_29_0_2_ok : checkEarDual ⟨29, false, [], 2, false, 9⟩ ear_29_0_2 = true := by decide +kernel
def ear_29_0_3 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 1348050⟩, ⟨3, 1348050⟩, ⟨4, 1348050⟩, ⟨5, 1813170⟩, ⟨6, 1813170⟩, ⟨7, 2200770⟩, ⟨8, 2452710⟩, ⟨9, 2503098⟩, ⟨10, 2725866⟩, ⟨11, 2813382⟩, ⟨12, 2881450⟩, ⟨13, 2956590⟩, ⟨14, 2956590⟩, ⟨15, 2956590⟩, ⟨16, 2956590⟩, ⟨17, 3032172⟩, ⟨18, 3032172⟩, ⟨19, 3032172⟩, ⟨20, 3032172⟩, ⟨21, 3032172⟩, ⟨22, 3032172⟩, ⟨23, 3075930⟩, ⟨24, 3075930⟩, ⟨25, 3075930⟩, ⟨26, 3075930⟩, ⟨27, 3075930⟩, ⟨28, 3075930⟩]⟩
theorem split_Certs19_29_ear_29_0_3_ok : checkEarDual ⟨29, false, [], 3, false, 9⟩ ear_29_0_3 = true := by decide +kernel
def ear_29_0_4 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 935085⟩, ⟨4, 935085⟩, ⟨5, 1245165⟩, ⟨6, 1245165⟩, ⟨7, 1446717⟩, ⟨8, 1656225⟩, ⟨9, 1656225⟩, ⟨10, 1656225⟩, ⟨11, 1656225⟩, ⟨12, 1804737⟩, ⟨13, 1804737⟩, ⟨14, 1804737⟩, ⟨15, 1804737⟩, ⟨16, 1804737⟩, ⟨17, 1904265⟩, ⟨18, 1904265⟩, ⟨19, 1904265⟩, ⟨20, 1904265⟩, ⟨21, 1904265⟩, ⟨22, 1904265⟩, ⟨23, 1967185⟩, ⟨24, 1967185⟩, ⟨25, 1967185⟩, ⟨26, 1967185⟩, ⟨27, 1967185⟩, ⟨28, 1967185⟩]⟩
theorem split_Certs19_29_ear_29_0_4_ok : checkEarDual ⟨29, false, [2], 0, false, 9⟩ ear_29_0_4 = true := by decide +kernel
def ear_29_0_5 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 935085⟩, ⟨4, 935085⟩, ⟨5, 1245165⟩, ⟨6, 1245165⟩, ⟨7, 1497105⟩, ⟨8, 1648269⟩, ⟨9, 1648269⟩, ⟨10, 1648269⟩, ⟨11, 1648269⟩, ⟨12, 1775565⟩, ⟨13, 1775565⟩, ⟨14, 1775565⟩, ⟨15, 1775565⟩, ⟨16, 1775565⟩, ⟨17, 1872805⟩, ⟨18, 1872805⟩, ⟨19, 1872805⟩, ⟨20, 1872805⟩, ⟨21, 1872805⟩, ⟨22, 1872805⟩, ⟨23, 1941445⟩, ⟨24, 1941445⟩, ⟨25, 1941445⟩, ⟨26, 1941445⟩, ⟨27, 1941445⟩, ⟨28, 1941445⟩]⟩
theorem split_Certs19_29_ear_29_0_5_ok : checkEarDual ⟨29, false, [2], 1, false, 9⟩ ear_29_0_5 = true := by decide +kernel
def ear_29_0_6 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 935085⟩, ⟨4, 935085⟩, ⟨5, 1245165⟩, ⟨6, 1245165⟩, ⟨7, 1497105⟩, ⟨8, 1648269⟩, ⟨9, 1648269⟩, ⟨10, 1775565⟩, ⟨11, 1775565⟩, ⟨12, 1872805⟩, ⟨13, 1872805⟩, ⟨14, 1918773⟩, ⟨15, 1918773⟩, ⟨16, 1918773⟩, ⟨17, 1950597⟩, ⟨18, 1974907⟩, ⟨19, 1974907⟩, ⟨20, 1974907⟩, ⟨21, 1974907⟩, ⟨22, 1974907⟩, ⟨23, 1994355⟩, ⟨24, 2007225⟩, ⟨25, 2007225⟩, ⟨26, 2007225⟩, ⟨27, 2007225⟩, ⟨28, 2007225⟩]⟩
theorem split_Certs19_29_ear_29_0_6_ok : checkEarDual ⟨29, false, [2], 2, false, 9⟩ ear_29_0_6 = true := by decide +kernel
def ear_29_0_7 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 935085⟩, ⟨4, 935085⟩, ⟨5, 1245165⟩, ⟨6, 1245165⟩, ⟨7, 1497105⟩, ⟨8, 1648269⟩, ⟨9, 1688049⟩, ⟨10, 1824185⟩, ⟨11, 1824627⟩, ⟨12, 1875015⟩, ⟨13, 1918773⟩, ⟨14, 1918773⟩, ⟨15, 1918773⟩, ⟨16, 1918773⟩, ⟨17, 1950597⟩, ⟨18, 1974907⟩, ⟨19, 1974907⟩, ⟨20, 1974907⟩, ⟨21, 1974907⟩, ⟨22, 1974907⟩, ⟨23, 1994355⟩, ⟨24, 2007225⟩, ⟨25, 2007225⟩, ⟨26, 2007225⟩, ⟨27, 2007225⟩, ⟨28, 2007225⟩]⟩
theorem split_Certs19_29_ear_29_0_7_ok : checkEarDual ⟨29, false, [2], 3, false, 9⟩ ear_29_0_7 = true := by decide +kernel
def ear_29_0_8 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 935085⟩, ⟨4, 935085⟩, ⟨5, 1245165⟩, ⟨6, 1245165⟩, ⟨7, 1446717⟩, ⟨8, 1656225⟩, ⟨9, 1656225⟩, ⟨10, 1656225⟩, ⟨11, 1656225⟩, ⟨12, 1804737⟩, ⟨13, 1804737⟩, ⟨14, 1804737⟩, ⟨15, 1804737⟩, ⟨16, 1804737⟩, ⟨17, 1904265⟩, ⟨18, 1904265⟩, ⟨19, 1904265⟩, ⟨20, 1904265⟩, ⟨21, 1904265⟩, ⟨22, 1904265⟩, ⟨23, 1967185⟩, ⟨24, 1967185⟩, ⟨25, 1967185⟩, ⟨26, 1967185⟩, ⟨27, 1967185⟩, ⟨28, 1967185⟩]⟩
end WrittenOnTheWallII.GraphConjecture384b.Certs19_29

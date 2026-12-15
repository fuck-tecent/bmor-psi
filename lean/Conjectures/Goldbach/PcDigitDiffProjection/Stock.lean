import Conjectures.Goldbach.PcDigitDiffProjection.Issued
import Conjectures.Goldbach.PcDigitDiffProjection.Complete
import Conjectures.Goldbach.PcDigitDiffProjection.Codes0
import Conjectures.Goldbach.PcDigitDiffProjection.Codes1
import Conjectures.Goldbach.PcDigitDiffProjection.Codes2
import Conjectures.Goldbach.PcDigitDiffProjection.Codes3

namespace DigitCover.Quartic
open Ribbon Ribbon.Rig Ribbon.Score

def bothLengths (b : ℕ) := existsRig b (b-2) ∧ existsRig b b

theorem lengths101 : bothLengths 101 :=
  ⟨⟨r101s99,rfl,rfl,params_of_checks r101s99_params r101s99_signs r101s99_ok⟩,
   ⟨r101s101,rfl,rfl,params_of_checks r101s101_params r101s101_signs r101s101_ok⟩⟩

theorem lengths103 : bothLengths 103 :=
  ⟨⟨r103s101,rfl,rfl,params_of_checks r103s101_params r103s101_signs r103s101_ok⟩,
   ⟨r103s103,rfl,rfl,params_of_checks r103s103_params r103s103_signs r103s103_ok⟩⟩

theorem lengths105 : bothLengths 105 :=
  ⟨⟨r105s103,rfl,rfl,params_of_checks r105s103_params r105s103_signs r105s103_ok⟩,
   ⟨r105s105,rfl,rfl,params_of_checks r105s105_params r105s105_signs r105s105_ok⟩⟩

theorem lengths107 : bothLengths 107 :=
  ⟨⟨r107s105,rfl,rfl,params_of_checks r107s105_params r107s105_signs r107s105_ok⟩,
   ⟨r107s107,rfl,rfl,params_of_checks r107s107_params r107s107_signs r107s107_ok⟩⟩

theorem lengths109 : bothLengths 109 :=
  ⟨⟨r109s107,rfl,rfl,params_of_checks r109s107_params r109s107_signs r109s107_ok⟩,
   ⟨r109s109,rfl,rfl,params_of_checks r109s109_params r109s109_signs r109s109_ok⟩⟩

theorem list0 (k : ℕ) (hk : 50 ≤ k) (hu : k < 55) : bothLengths (2*k+1) := by
  interval_cases k
  · exact lengths101
  · exact lengths103
  · exact lengths105
  · exact lengths107
  · exact lengths109

theorem lengths111 : bothLengths 111 :=
  ⟨⟨r111s109,rfl,rfl,params_of_checks r111s109_params r111s109_signs r111s109_ok⟩,
   ⟨r111s111,rfl,rfl,params_of_checks r111s111_params r111s111_signs r111s111_ok⟩⟩

theorem lengths113 : bothLengths 113 :=
  ⟨⟨r113s111,rfl,rfl,params_of_checks r113s111_params r113s111_signs r113s111_ok⟩,
   ⟨r113s113,rfl,rfl,params_of_checks r113s113_params r113s113_signs r113s113_ok⟩⟩

theorem lengths115 : bothLengths 115 :=
  ⟨⟨r115s113,rfl,rfl,params_of_checks r115s113_params r115s113_signs r115s113_ok⟩,
   ⟨r115s115,rfl,rfl,params_of_checks r115s115_params r115s115_signs r115s115_ok⟩⟩

theorem lengths117 : bothLengths 117 :=
  ⟨⟨r117s115,rfl,rfl,params_of_checks r117s115_params r117s115_signs r117s115_ok⟩,
   ⟨r117s117,rfl,rfl,params_of_checks r117s117_params r117s117_signs r117s117_ok⟩⟩

theorem lengths119 : bothLengths 119 :=
  ⟨⟨r119s117,rfl,rfl,params_of_checks r119s117_params r119s117_signs r119s117_ok⟩,
   ⟨r119s119,rfl,rfl,params_of_checks r119s119_params r119s119_signs r119s119_ok⟩⟩

theorem list1 (k : ℕ) (hk : 55 ≤ k) (hu : k < 60) : bothLengths (2*k+1) := by
  interval_cases k
  · exact lengths111
  · exact lengths113
  · exact lengths115
  · exact lengths117
  · exact lengths119

theorem lengths121 : bothLengths 121 :=
  ⟨⟨r121s119,rfl,rfl,params_of_checks r121s119_params r121s119_signs r121s119_ok⟩,
   ⟨r121s121,rfl,rfl,params_of_checks r121s121_params r121s121_signs r121s121_ok⟩⟩

theorem lengths123 : bothLengths 123 :=
  ⟨⟨r123s121,rfl,rfl,params_of_checks r123s121_params r123s121_signs r123s121_ok⟩,
   ⟨r123s123,rfl,rfl,params_of_checks r123s123_params r123s123_signs r123s123_ok⟩⟩

theorem lengths125 : bothLengths 125 :=
  ⟨⟨r125s123,rfl,rfl,params_of_checks r125s123_params r125s123_signs r125s123_ok⟩,
   ⟨r125s125,rfl,rfl,params_of_checks r125s125_params r125s125_signs r125s125_ok⟩⟩

theorem lengths127 : bothLengths 127 :=
  ⟨⟨r127s125,rfl,rfl,params_of_checks r127s125_params r127s125_signs r127s125_ok⟩,
   ⟨r127s127,rfl,rfl,params_of_checks r127s127_params r127s127_signs r127s127_ok⟩⟩

theorem lengths129 : bothLengths 129 :=
  ⟨⟨r129s127,rfl,rfl,params_of_checks r129s127_params r129s127_signs r129s127_ok⟩,
   ⟨r129s129,rfl,rfl,params_of_checks r129s129_params r129s129_signs r129s129_ok⟩⟩

theorem list2 (k : ℕ) (hk : 60 ≤ k) (hu : k < 65) : bothLengths (2*k+1) := by
  interval_cases k
  · exact lengths121
  · exact lengths123
  · exact lengths125
  · exact lengths127
  · exact lengths129

theorem lengths131 : bothLengths 131 :=
  ⟨⟨r131s129,rfl,rfl,params_of_checks r131s129_params r131s129_signs r131s129_ok⟩,
   ⟨r131s131,rfl,rfl,params_of_checks r131s131_params r131s131_signs r131s131_ok⟩⟩

theorem lengths133 : bothLengths 133 :=
  ⟨⟨r133s131,rfl,rfl,params_of_checks r133s131_params r133s131_signs r133s131_ok⟩,
   ⟨r133s133,rfl,rfl,params_of_checks r133s133_params r133s133_signs r133s133_ok⟩⟩

theorem lengths135 : bothLengths 135 :=
  ⟨⟨r135s133,rfl,rfl,params_of_checks r135s133_params r135s133_signs r135s133_ok⟩,
   ⟨r135s135,rfl,rfl,params_of_checks r135s135_params r135s135_signs r135s135_ok⟩⟩

theorem lengths137 : bothLengths 137 :=
  ⟨⟨r137s135,rfl,rfl,params_of_checks r137s135_params r137s135_signs r137s135_ok⟩,
   ⟨r137s137,rfl,rfl,params_of_checks r137s137_params r137s137_signs r137s137_ok⟩⟩

theorem lengths139 : bothLengths 139 :=
  ⟨⟨r139s137,rfl,rfl,params_of_checks r139s137_params r139s137_signs r139s137_ok⟩,
   ⟨r139s139,rfl,rfl,params_of_checks r139s139_params r139s139_signs r139s139_ok⟩⟩

theorem list3 (k : ℕ) (hk : 65 ≤ k) (hu : k < 70) : bothLengths (2*k+1) := by
  interval_cases k
  · exact lengths131
  · exact lengths133
  · exact lengths135
  · exact lengths137
  · exact lengths139

theorem computed : ∀ b : ℕ, 101 ≤ b → b < 141 → Odd b → ∀ m : ℕ, m=b-2 ∨ m=b → existsRig b m := by
  intro b hb hu ho m hm
  obtain ⟨k,rfl⟩ := ho
  have hh : bothLengths (2*k+1) := by
    by_cases h0 : k < 55
    · exact list0 k (by omega) h0
    by_cases h1 : k < 60
    · exact list1 k (by omega) h1
    by_cases h2 : k < 65
    · exact list2 k (by omega) h2
    exact list3 k (by omega) (by omega)
  rcases hm with rfl|rfl
  · exact hh.1
  exact hh.2

end DigitCover.Quartic


namespace DigitCover.Quartic
noncomputable section
open Real Finset
variable {b h d : ℕ} {p : Board h}

theorem ready_at [NeZero b] (hb : 101 ≤ b)
    (hc : b < 141) (ho : Odd b) (q : Site)
    (hq : q.pin ≠ true → legal b 2 q.s q.m) : Available q b := by
  by_cases ht : q.pin = true
  · exact pin_issue ht
  have he := hq ht
  unfold legal at he
  obtain ⟨r,hr,hm,ha⟩ := computed b hb hc ho q.m (by omega)
  subst b
  exact free_issue ht hm.symm ha (bright_step ha (all_sharp _ hb (by omega) ho))

theorem finish_all (hd : (100 ≤ b ∧ d = 1) ∨ (101 ≤ b ∧ Odd b ∧ d = 2))
    {B : ℝ} (hB : 0 < B) (U : Finset (Fin h))
    (hf : ∀ j, (p j).pin = true ↔ j ∈ U)
    (hpin : ∀ j ∈ U, (p j).a < b ∧ (p j).a' < b)
    (hfree : ∀ j ∉ U, legal b d (p j).s (p j).m)
    (hu : U.card ≤ h/20000)
    {F G : ℕ → ℂ}
    (hm : ∀ i ∈ range (b^h), ‖ft (b^h) F i‖ ≤ ((b^h:ℕ):ℝ)^(-(243/1000:ℝ)))
    (h₂ : ((b^h:ℕ):ℝ)⁻¹ * ∑ x ∈ range (b^h), ‖F x‖^2 ≤ B * ((b^h:ℕ):ℝ)^(1/50000:ℝ))
    (hg : ∀ i ∈ range (b^h), ‖G i‖ ≤ B * ((b^h:ℕ):ℝ)^(1/50000:ℝ))
    (hd₂ : d = 2) (hc : b < 165) :
    output p b d F G ≤ (1+B)^3 * exp (-(1/20000:ℝ)*h) := by
  subst d
  obtain ⟨hb,ho,_⟩ := hd.resolve_left (by omega)
  haveI : NeZero b := ⟨by omega⟩
  have hp (j : Fin h) : (p j).Good b := by
    simp only [Site.Good,hf]
    split
    · exact hpin j ‹_›
    exact legal_half (by omega) (hfree j ‹_›)
  by_cases hh : b < 141
  · exact available_bound hB (by omega) hp
      (fun j => ready_at hb hh ho (p j) (fun h => hfree j ((hf j).not.mp h)))
      U hf hu hm h₂ hg
  have hw (j : Fin h) : ∃ c : Channel Rim.Slot,
      c.Admissible (p j) b 2 17 ∧ Fine.tariff b 17 c (p j) := by
    by_cases hz : (p j).pin = true
    · exact ⟨_,pin_ok default hz b 2 17,Fine.pin_tariff _ (by omega) hz 17⟩
    have hj := hfree j ((hf j).not.mp hz)
    unfold legal at hj
    have hr : Strip.Regular (p j) b 2 := ⟨hz,by omega,by omega,hj.1,
      by omega,by intro; omega⟩
    exact Rim.Guide.get Rim.Guide.all_issued hr ho (by omega) hc (by omega)
  choose c hgood ht using hw
  exact Fine.channel_bound (k:=16) hB (by omega) (by decide) hp hgood ht U hf hu hm h₂ hg

end
end DigitCover.Quartic

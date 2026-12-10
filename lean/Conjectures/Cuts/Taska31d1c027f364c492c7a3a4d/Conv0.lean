import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.Conv12

namespace TA31D.Conv0
open TA31D
open TA31D.Conv12

private noncomputable def chk_73_fin_0 :
    (forceNat rough57Val fun r57 => checkRcmFinalHybridGrpRange mm_73 rp_73 r57 8 10 103744 [(cs_73_0,103744,26),(cs_73_1,117056,26),(cs_73_2,130368,25),(cs_73_3,143168,25)] 155968 0 0 7) = true := by
  decide +kernel

private noncomputable def chk_73_fin_1 :
    (forceNat rough57Val fun r57 => checkRcmFinalHybridGrpRange mm_73 rp_73 r57 8 10 103744 [(cs_73_0,103744,26),(cs_73_1,117056,26),(cs_73_2,130368,25),(cs_73_3,143168,25)] 155968 0 7 7) = true := by
  decide +kernel

private noncomputable def chk_73_fin_2 :
    (forceNat rough57Val fun r57 => checkRcmFinalHybridGrpRange mm_73 rp_73 r57 8 10 103744 [(cs_73_0,103744,26),(cs_73_1,117056,26),(cs_73_2,130368,25),(cs_73_3,143168,25)] 155968 0 14 7) = true := by
  decide +kernel

private noncomputable def chk_73_fin_3 :
    (forceNat rough57Val fun r57 => checkRcmFinalHybridGrpRange mm_73 rp_73 r57 8 10 103744 [(cs_73_0,103744,26),(cs_73_1,117056,26),(cs_73_2,130368,25),(cs_73_3,143168,25)] 155968 0 21 7) = true := by
  decide +kernel

private noncomputable def chk_73_fin_4 :
    (forceNat rough57Val fun r57 => checkRcmFinalHybridGrpRange mm_73 rp_73 r57 8 10 103744 [(cs_73_0,103744,26),(cs_73_1,117056,26),(cs_73_2,130368,25),(cs_73_3,143168,25)] 155968 0 28 7) = true := by
  decide +kernel

private noncomputable def chk_73_fin_5 :
    (forceNat rough57Val fun r57 => checkRcmFinalHybridGrpRange mm_73 rp_73 r57 8 10 103744 [(cs_73_0,103744,26),(cs_73_1,117056,26),(cs_73_2,130368,25),(cs_73_3,143168,25)] 155968 0 35 7) = true := by
  decide +kernel

private noncomputable def chk_73_fin_6 :
    (forceNat rough57Val fun r57 => checkRcmFinalHybridGrpRange mm_73 rp_73 r57 8 10 103744 [(cs_73_0,103744,26),(cs_73_1,117056,26),(cs_73_2,130368,25),(cs_73_3,143168,25)] 155968 0 42 7) = true := by
  decide +kernel

private noncomputable def chk_73_fin_7 :
    (forceNat rough57Val fun r57 => checkRcmFinalHybridGrpRange mm_73 rp_73 r57 8 10 103744 [(cs_73_0,103744,26),(cs_73_1,117056,26),(cs_73_2,130368,25),(cs_73_3,143168,25)] 155968 0 49 7) = true := by
  decide +kernel

theorem ok : ∀ c < 924, clsQ c = 73 → ∀ i, clsFirst c ≤ i → i ≤ clsLast c → KnotOK c i := by
  intro c hc hcq i hi1 hi2
  have hle_last : i - mm_73.first < 14336 := by
    have hm : modMetaOK mm_73 = true := by decide +kernel
    obtain ⟨_, hcF, hcL, _, _, _, _, _⟩ := (modMetaOK_facts hm).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 c hc hcq
    rw [hcF] at hi1; rw [hcL] at hi2; dsimp [mm_73] at hi1 hi2 ⊢; omega
  by_cases hlt0 : i - mm_73.first < 1792
  · have hf := chk_73_fin_0; rw [forceNat_eq] at hf
    exact checkRcmFinalHybridGrpRange_sound buildRough57_sound hspl hf c hc hcq i hi1 hi2 (Nat.zero_le _) hlt0
  ·
    by_cases hlt1 : i - mm_73.first < 3584
    · have hf := chk_73_fin_1; rw [forceNat_eq] at hf
      exact checkRcmFinalHybridGrpRange_sound buildRough57_sound hspl hf c hc hcq i hi1 hi2 (Nat.le_of_not_lt hlt0) hlt1
    ·
      by_cases hlt2 : i - mm_73.first < 5376
      · have hf := chk_73_fin_2; rw [forceNat_eq] at hf
        exact checkRcmFinalHybridGrpRange_sound buildRough57_sound hspl hf c hc hcq i hi1 hi2 (Nat.le_of_not_lt hlt1) hlt2
      ·
        by_cases hlt3 : i - mm_73.first < 7168
        · have hf := chk_73_fin_3; rw [forceNat_eq] at hf
          exact checkRcmFinalHybridGrpRange_sound buildRough57_sound hspl hf c hc hcq i hi1 hi2 (Nat.le_of_not_lt hlt2) hlt3
        ·
          by_cases hlt4 : i - mm_73.first < 8960
          · have hf := chk_73_fin_4; rw [forceNat_eq] at hf
            exact checkRcmFinalHybridGrpRange_sound buildRough57_sound hspl hf c hc hcq i hi1 hi2 (Nat.le_of_not_lt hlt3) hlt4
          ·
            by_cases hlt5 : i - mm_73.first < 10752
            · have hf := chk_73_fin_5; rw [forceNat_eq] at hf
              exact checkRcmFinalHybridGrpRange_sound buildRough57_sound hspl hf c hc hcq i hi1 hi2 (Nat.le_of_not_lt hlt4) hlt5
            ·
              by_cases hlt6 : i - mm_73.first < 12544
              · have hf := chk_73_fin_6; rw [forceNat_eq] at hf
                exact checkRcmFinalHybridGrpRange_sound buildRough57_sound hspl hf c hc hcq i hi1 hi2 (Nat.le_of_not_lt hlt5) hlt6
              ·
                have hf := chk_73_fin_7; rw [forceNat_eq] at hf
                exact checkRcmFinalHybridGrpRange_sound buildRough57_sound hspl hf c hc hcq i hi1 hi2 (Nat.le_of_not_lt hlt6) hle_last

end TA31D.Conv0

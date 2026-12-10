import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.Psi15BankProds

noncomputable section

namespace M69c.Psi15

open Psi14 (linkTy linkLM linkPM LMem PM)
open scoped Classical

noncomputable def gs5_0 := Psi14.natK (Psi14.groupStT (Psi14.digG secV2_5 0) (Psi14.digG secV3_5 0) (Psi14.digG secV4_5 0) KS st0K5.val)
theorem gs5E0 : gs5_0.val = groupStVal5 0 := gsT5_first secV2_5_eq secV3_5_eq secV4_5_eq st0K5_eq gs5_0.sound
noncomputable def gs5_1 := Psi14.natK (Psi14.groupStT (Psi14.digG secV2_5 1) (Psi14.digG secV3_5 1) (Psi14.digG secV4_5 1) (Nat.add KS (Nat.mul GK 1)) (Nat.shiftRight gs5_0.val (Nat.mul 768 33)))
theorem gs5E1 : gs5_1.val = groupStVal5 1 := gsT5_next 0 1 rfl secV2_5_eq secV3_5_eq secV4_5_eq gs5E0 gs5_1.sound
noncomputable def gs5_2 := Psi14.natK (Psi14.groupStT (Psi14.digG secV2_5 2) (Psi14.digG secV3_5 2) (Psi14.digG secV4_5 2) (Nat.add KS (Nat.mul GK 2)) (Nat.shiftRight gs5_1.val (Nat.mul 768 33)))
theorem gs5E2 : gs5_2.val = groupStVal5 2 := gsT5_next 1 2 rfl secV2_5_eq secV3_5_eq secV4_5_eq gs5E1 gs5_2.sound
noncomputable def gs5_3 := Psi14.natK (Psi14.groupStT (Psi14.digG secV2_5 3) (Psi14.digG secV3_5 3) (Psi14.digG secV4_5 3) (Nat.add KS (Nat.mul GK 3)) (Nat.shiftRight gs5_2.val (Nat.mul 768 33)))
theorem gs5E3 : gs5_3.val = groupStVal5 3 := gsT5_next 2 3 rfl secV2_5_eq secV3_5_eq secV4_5_eq gs5E2 gs5_3.sound
noncomputable def gs5_4 := Psi14.natK (Psi14.groupStT (Psi14.digG secV2_5 4) (Psi14.digG secV3_5 4) (Psi14.digG secV4_5 4) (Nat.add KS (Nat.mul GK 4)) (Nat.shiftRight gs5_3.val (Nat.mul 768 33)))
theorem gs5E4 : gs5_4.val = groupStVal5 4 := gsT5_next 3 4 rfl secV2_5_eq secV3_5_eq secV4_5_eq gs5E3 gs5_4.sound
noncomputable def gs5_5 := Psi14.natK (Psi14.groupStT (Psi14.digG secV2_5 5) (Psi14.digG secV3_5 5) (Psi14.digG secV4_5 5) (Nat.add KS (Nat.mul GK 5)) (Nat.shiftRight gs5_4.val (Nat.mul 768 33)))
theorem gs5E5 : gs5_5.val = groupStVal5 5 := gsT5_next 4 5 rfl secV2_5_eq secV3_5_eq secV4_5_eq gs5E4 gs5_5.sound
noncomputable def gs5_6 := Psi14.natK (Psi14.groupStT (Psi14.digG secV2_5 6) (Psi14.digG secV3_5 6) (Psi14.digG secV4_5 6) (Nat.add KS (Nat.mul GK 6)) (Nat.shiftRight gs5_5.val (Nat.mul 768 33)))
theorem gs5E6 : gs5_6.val = groupStVal5 6 := gsT5_next 5 6 rfl secV2_5_eq secV3_5_eq secV4_5_eq gs5E5 gs5_6.sound
noncomputable def gs5_7 := Psi14.natK (Psi14.groupStT (Psi14.digG secV2_5 7) (Psi14.digG secV3_5 7) (Psi14.digG secV4_5 7) (Nat.add KS (Nat.mul GK 7)) (Nat.shiftRight gs5_6.val (Nat.mul 768 33)))
theorem gs5E7 : gs5_7.val = groupStVal5 7 := gsT5_next 6 7 rfl secV2_5_eq secV3_5_eq secV4_5_eq gs5E6 gs5_7.sound
noncomputable def gs5_8 := Psi14.natK (Psi14.groupStT (Psi14.digG secV2_5 8) (Psi14.digG secV3_5 8) (Psi14.digG secV4_5 8) (Nat.add KS (Nat.mul GK 8)) (Nat.shiftRight gs5_7.val (Nat.mul 768 33)))
theorem gs5E8 : gs5_8.val = groupStVal5 8 := gsT5_next 7 8 rfl secV2_5_eq secV3_5_eq secV4_5_eq gs5E7 gs5_8.sound
noncomputable def gs5_9 := Psi14.natK (Psi14.groupStT (Psi14.digG secV2_5 9) (Psi14.digG secV3_5 9) (Psi14.digG secV4_5 9) (Nat.add KS (Nat.mul GK 9)) (Nat.shiftRight gs5_8.val (Nat.mul 768 33)))
theorem gs5E9 : gs5_9.val = groupStVal5 9 := gsT5_next 8 9 rfl secV2_5_eq secV3_5_eq secV4_5_eq gs5E8 gs5_9.sound
noncomputable def gs5_10 := Psi14.natK (Psi14.groupStT (Psi14.digG secV2_5 10) (Psi14.digG secV3_5 10) (Psi14.digG secV4_5 10) (Nat.add KS (Nat.mul GK 10)) (Nat.shiftRight gs5_9.val (Nat.mul 768 33)))
theorem gs5E10 : gs5_10.val = groupStVal5 10 := gsT5_next 9 10 rfl secV2_5_eq secV3_5_eq secV4_5_eq gs5E9 gs5_10.sound
noncomputable def gs5_11 := Psi14.natK (Psi14.groupStT (Psi14.digG secV2_5 11) (Psi14.digG secV3_5 11) (Psi14.digG secV4_5 11) (Nat.add KS (Nat.mul GK 11)) (Nat.shiftRight gs5_10.val (Nat.mul 768 33)))
theorem gs5E11 : gs5_11.val = groupStVal5 11 := gsT5_next 10 11 rfl secV2_5_eq secV3_5_eq secV4_5_eq gs5E10 gs5_11.sound
noncomputable def gs5_12 := Psi14.natK (Psi14.groupStT (Psi14.digG secV2_5 12) (Psi14.digG secV3_5 12) (Psi14.digG secV4_5 12) (Nat.add KS (Nat.mul GK 12)) (Nat.shiftRight gs5_11.val (Nat.mul 768 33)))
theorem gs5E12 : gs5_12.val = groupStVal5 12 := gsT5_next 11 12 rfl secV2_5_eq secV3_5_eq secV4_5_eq gs5E11 gs5_12.sound
noncomputable def gs5_13 := Psi14.natK (Psi14.groupStT (Psi14.digG secV2_5 13) (Psi14.digG secV3_5 13) (Psi14.digG secV4_5 13) (Nat.add KS (Nat.mul GK 13)) (Nat.shiftRight gs5_12.val (Nat.mul 768 33)))
theorem gs5E13 : gs5_13.val = groupStVal5 13 := gsT5_next 12 13 rfl secV2_5_eq secV3_5_eq secV4_5_eq gs5E12 gs5_13.sound
noncomputable def gs5_14 := Psi14.natK (Psi14.groupStT (Psi14.digG secV2_5 14) (Psi14.digG secV3_5 14) (Psi14.digG secV4_5 14) (Nat.add KS (Nat.mul GK 14)) (Nat.shiftRight gs5_13.val (Nat.mul 768 33)))
theorem gs5E14 : gs5_14.val = groupStVal5 14 := gsT5_next 13 14 rfl secV2_5_eq secV3_5_eq secV4_5_eq gs5E13 gs5_14.sound
noncomputable def gs5_15 := Psi14.natK (Psi14.groupStT (Psi14.digG secV2_5 15) (Psi14.digG secV3_5 15) (Psi14.digG secV4_5 15) (Nat.add KS (Nat.mul GK 15)) (Nat.shiftRight gs5_14.val (Nat.mul 768 33)))
theorem gs5E15 : gs5_15.val = groupStVal5 15 := gsT5_next 14 15 rfl secV2_5_eq secV3_5_eq secV4_5_eq gs5E14 gs5_15.sound
noncomputable def gs5_16 := Psi14.natK (Psi14.groupStT (Psi14.digG secV2_5 16) (Psi14.digG secV3_5 16) (Psi14.digG secV4_5 16) (Nat.add KS (Nat.mul GK 16)) (Nat.shiftRight gs5_15.val (Nat.mul 768 33)))
theorem gs5E16 : gs5_16.val = groupStVal5 16 := gsT5_next 15 16 rfl secV2_5_eq secV3_5_eq secV4_5_eq gs5E15 gs5_16.sound
noncomputable def gs5_17 := Psi14.natK (Psi14.groupStT (Psi14.digG secV2_5 17) (Psi14.digG secV3_5 17) (Psi14.digG secV4_5 17) (Nat.add KS (Nat.mul GK 17)) (Nat.shiftRight gs5_16.val (Nat.mul 768 33)))
theorem gs5E17 : gs5_17.val = groupStVal5 17 := gsT5_next 16 17 rfl secV2_5_eq secV3_5_eq secV4_5_eq gs5E16 gs5_17.sound
noncomputable def gs5_18 := Psi14.natK (Psi14.groupStT (Psi14.digG secV2_5 18) (Psi14.digG secV3_5 18) (Psi14.digG secV4_5 18) (Nat.add KS (Nat.mul GK 18)) (Nat.shiftRight gs5_17.val (Nat.mul 768 33)))
theorem gs5E18 : gs5_18.val = groupStVal5 18 := gsT5_next 17 18 rfl secV2_5_eq secV3_5_eq secV4_5_eq gs5E17 gs5_18.sound
noncomputable def gs5_19 := Psi14.natK (Psi14.groupStT (Psi14.digG secV2_5 19) (Psi14.digG secV3_5 19) (Psi14.digG secV4_5 19) (Nat.add KS (Nat.mul GK 19)) (Nat.shiftRight gs5_18.val (Nat.mul 768 33)))
theorem gs5E19 : gs5_19.val = groupStVal5 19 := gsT5_next 18 19 rfl secV2_5_eq secV3_5_eq secV4_5_eq gs5E18 gs5_19.sound

end M69c.Psi15

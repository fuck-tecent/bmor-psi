import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp8Gap.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp8Gap_P89
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp8Traj.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp8Cnt_P85
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseFiveGrids.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseShared

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp8 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

def coarseDpTraj_8 : CoarseDpGridTraj :=
  ⟨8, 960, 192, 64, 256, 96, 25, 74524, [(43, dp8_gst_43), (44, dp8_gst_44), (45, dp8_gst_45), (46, dp8_gst_46), (47, dp8_gst_47), (48, dp8_gst_48), (49, dp8_gst_49), (50, dp8_gst_50), (51, dp8_gst_51), (52, dp8_gst_52), (53, dp8_gst_53), (54, dp8_gst_54), (55, dp8_gst_55), (56, dp8_gst_56), (57, dp8_gst_57), (58, dp8_gst_58), (59, dp8_gst_59), (60, dp8_gst_60), (61, dp8_gst_61), (62, dp8_gst_62), (63, dp8_gst_63), (64, dp8_gst_64), (65, dp8_gst_65), (66, dp8_gst_66), (67, dp8_gst_67), (68, dp8_gst_68), (69, dp8_gst_69), (70, dp8_gst_70), (71, dp8_gst_71), (72, dp8_gst_72), (74, dp8_gst_74), (76, dp8_gst_76), (77, dp8_gst_77), (78, dp8_gst_78), (79, dp8_gst_79), (80, dp8_gst_80), (81, dp8_gst_81), (82, dp8_gst_82), (83, dp8_gst_83), (84, dp8_gst_84), (85, dp8_gst_85), (86, dp8_gst_86), (87, dp8_gst_87), (88, dp8_gst_88), (89, dp8_gst_89), (91, dp8_gst_91), (92, dp8_gst_92), (93, dp8_gst_93), (94, dp8_gst_94), (95, dp8_gst_95), (96, dp8_gst_96), (98, dp8_gst_98), (99, dp8_gst_99), (100, dp8_gst_100), (101, dp8_gst_101), (103, dp8_gst_103), (105, dp8_gst_105), (106, dp8_gst_106), (108, dp8_gst_108), (109, dp8_gst_109), (111, dp8_gst_111), (112, dp8_gst_112), (114, dp8_gst_114), (116, dp8_gst_116), (118, dp8_gst_118), (119, dp8_gst_119), (121, dp8_gst_121), (123, dp8_gst_123), (125, dp8_gst_125), (127, dp8_gst_127), (128, dp8_gst_128), (129, dp8_gst_129), (130, dp8_gst_130), (132, dp8_gst_132), (134, dp8_gst_134), (136, dp8_gst_136), (138, dp8_gst_138), (140, dp8_gst_140), (142, dp8_gst_142), (144, dp8_gst_144), (146, dp8_gst_146), (148, dp8_gst_148), (150, dp8_gst_150), (154, dp8_gst_154)], [(43, dp8_cst_43), (44, dp8_cst_44), (45, dp8_cst_45), (46, dp8_cst_46), (47, dp8_cst_47), (48, dp8_cst_48), (49, dp8_cst_49), (50, dp8_cst_50), (51, dp8_cst_51), (52, dp8_cst_52), (53, dp8_cst_53), (54, dp8_cst_54), (55, dp8_cst_55), (56, dp8_cst_56), (57, dp8_cst_57), (58, dp8_cst_58), (59, dp8_cst_59), (60, dp8_cst_60), (61, dp8_cst_61), (62, dp8_cst_62), (63, dp8_cst_63), (64, dp8_cst_64), (65, dp8_cst_65), (66, dp8_cst_66), (67, dp8_cst_67), (68, dp8_cst_68), (69, dp8_cst_69), (70, dp8_cst_70), (71, dp8_cst_71), (72, dp8_cst_72), (74, dp8_cst_74), (76, dp8_cst_76), (78, dp8_cst_78), (80, dp8_cst_80), (82, dp8_cst_82), (84, dp8_cst_84), (86, dp8_cst_86)]⟩

theorem coarseDpTraj_8_valid : CoarseDpGridTrajValid coarseSharedGrids coarseDpTraj_8 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, coarseGrid_8, rfl, ?_, ?_⟩
  · intro p hp
    simp only [coarseDpTraj_8, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dp8_gvalid_43
    · exact dp8_gvalid_44
    · exact dp8_gvalid_45
    · exact dp8_gvalid_46
    · exact dp8_gvalid_47
    · exact dp8_gvalid_48
    · exact dp8_gvalid_49
    · exact dp8_gvalid_50
    · exact dp8_gvalid_51
    · exact dp8_gvalid_52
    · exact dp8_gvalid_53
    · exact dp8_gvalid_54
    · exact dp8_gvalid_55
    · exact dp8_gvalid_56
    · exact dp8_gvalid_57
    · exact dp8_gvalid_58
    · exact dp8_gvalid_59
    · exact dp8_gvalid_60
    · exact dp8_gvalid_61
    · exact dp8_gvalid_62
    · exact dp8_gvalid_63
    · exact dp8_gvalid_64
    · exact dp8_gvalid_65
    · exact dp8_gvalid_66
    · exact dp8_gvalid_67
    · exact dp8_gvalid_68
    · exact dp8_gvalid_69
    · exact dp8_gvalid_70
    · exact dp8_gvalid_71
    · exact dp8_gvalid_72
    · exact dp8_gvalid_74
    · exact dp8_gvalid_76
    · exact dp8_gvalid_77
    · exact dp8_gvalid_78
    · exact dp8_gvalid_79
    · exact dp8_gvalid_80
    · exact dp8_gvalid_81
    · exact dp8_gvalid_82
    · exact dp8_gvalid_83
    · exact dp8_gvalid_84
    · exact dp8_gvalid_85
    · exact dp8_gvalid_86
    · exact dp8_gvalid_87
    · exact dp8_gvalid_88
    · exact dp8_gvalid_89
    · exact dp8_gvalid_91
    · exact dp8_gvalid_92
    · exact dp8_gvalid_93
    · exact dp8_gvalid_94
    · exact dp8_gvalid_95
    · exact dp8_gvalid_96
    · exact dp8_gvalid_98
    · exact dp8_gvalid_99
    · exact dp8_gvalid_100
    · exact dp8_gvalid_101
    · exact dp8_gvalid_103
    · exact dp8_gvalid_105
    · exact dp8_gvalid_106
    · exact dp8_gvalid_108
    · exact dp8_gvalid_109
    · exact dp8_gvalid_111
    · exact dp8_gvalid_112
    · exact dp8_gvalid_114
    · exact dp8_gvalid_116
    · exact dp8_gvalid_118
    · exact dp8_gvalid_119
    · exact dp8_gvalid_121
    · exact dp8_gvalid_123
    · exact dp8_gvalid_125
    · exact dp8_gvalid_127
    · exact dp8_gvalid_128
    · exact dp8_gvalid_129
    · exact dp8_gvalid_130
    · exact dp8_gvalid_132
    · exact dp8_gvalid_134
    · exact dp8_gvalid_136
    · exact dp8_gvalid_138
    · exact dp8_gvalid_140
    · exact dp8_gvalid_142
    · exact dp8_gvalid_144
    · exact dp8_gvalid_146
    · exact dp8_gvalid_148
    · exact dp8_gvalid_150
    · exact dp8_gvalid_154
  · intro p hp
    simp only [coarseDpTraj_8, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dp8_cvalid_43
    · exact dp8_cvalid_44
    · exact dp8_cvalid_45
    · exact dp8_cvalid_46
    · exact dp8_cvalid_47
    · exact dp8_cvalid_48
    · exact dp8_cvalid_49
    · exact dp8_cvalid_50
    · exact dp8_cvalid_51
    · exact dp8_cvalid_52
    · exact dp8_cvalid_53
    · exact dp8_cvalid_54
    · exact dp8_cvalid_55
    · exact dp8_cvalid_56
    · exact dp8_cvalid_57
    · exact dp8_cvalid_58
    · exact dp8_cvalid_59
    · exact dp8_cvalid_60
    · exact dp8_cvalid_61
    · exact dp8_cvalid_62
    · exact dp8_cvalid_63
    · exact dp8_cvalid_64
    · exact dp8_cvalid_65
    · exact dp8_cvalid_66
    · exact dp8_cvalid_67
    · exact dp8_cvalid_68
    · exact dp8_cvalid_69
    · exact dp8_cvalid_70
    · exact dp8_cvalid_71
    · exact dp8_cvalid_72
    · exact dp8_cvalid_74
    · exact dp8_cvalid_76
    · exact dp8_cvalid_78
    · exact dp8_cvalid_80
    · exact dp8_cvalid_82
    · exact dp8_cvalid_84
    · exact dp8_cvalid_86

end BuchstabSwitchingK2.FiniteSlabs

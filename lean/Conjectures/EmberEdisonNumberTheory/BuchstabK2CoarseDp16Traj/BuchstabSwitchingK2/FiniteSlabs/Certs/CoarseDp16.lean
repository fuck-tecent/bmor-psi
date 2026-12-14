import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp16Gap.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp16Gap_P92
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp16Traj.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp16Cnt_P85
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseFiveGrids.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseShared

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp16 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

def coarseDpTraj_16 : CoarseDpGridTraj :=
  ⟨16, 960, 192, 64, 256, 96, 1, 8886111, [(43, dp16_gst_43), (44, dp16_gst_44), (45, dp16_gst_45), (46, dp16_gst_46), (47, dp16_gst_47), (48, dp16_gst_48), (49, dp16_gst_49), (50, dp16_gst_50), (51, dp16_gst_51), (52, dp16_gst_52), (53, dp16_gst_53), (54, dp16_gst_54), (55, dp16_gst_55), (56, dp16_gst_56), (57, dp16_gst_57), (58, dp16_gst_58), (59, dp16_gst_59), (60, dp16_gst_60), (61, dp16_gst_61), (62, dp16_gst_62), (63, dp16_gst_63), (64, dp16_gst_64), (65, dp16_gst_65), (66, dp16_gst_66), (67, dp16_gst_67), (68, dp16_gst_68), (69, dp16_gst_69), (70, dp16_gst_70), (71, dp16_gst_71), (72, dp16_gst_72), (74, dp16_gst_74), (76, dp16_gst_76), (77, dp16_gst_77), (78, dp16_gst_78), (79, dp16_gst_79), (80, dp16_gst_80), (81, dp16_gst_81), (82, dp16_gst_82), (83, dp16_gst_83), (84, dp16_gst_84), (85, dp16_gst_85), (86, dp16_gst_86), (87, dp16_gst_87), (88, dp16_gst_88), (89, dp16_gst_89), (90, dp16_gst_90), (91, dp16_gst_91), (92, dp16_gst_92), (93, dp16_gst_93), (94, dp16_gst_94), (95, dp16_gst_95), (96, dp16_gst_96), (97, dp16_gst_97), (99, dp16_gst_99), (100, dp16_gst_100), (101, dp16_gst_101), (102, dp16_gst_102), (103, dp16_gst_103), (105, dp16_gst_105), (106, dp16_gst_106), (107, dp16_gst_107), (109, dp16_gst_109), (110, dp16_gst_110), (112, dp16_gst_112), (113, dp16_gst_113), (114, dp16_gst_114), (116, dp16_gst_116), (118, dp16_gst_118), (120, dp16_gst_120), (121, dp16_gst_121), (123, dp16_gst_123), (125, dp16_gst_125), (127, dp16_gst_127), (128, dp16_gst_128), (129, dp16_gst_129), (130, dp16_gst_130), (132, dp16_gst_132), (134, dp16_gst_134), (136, dp16_gst_136), (138, dp16_gst_138), (140, dp16_gst_140), (142, dp16_gst_142), (144, dp16_gst_144), (146, dp16_gst_146), (148, dp16_gst_148), (150, dp16_gst_150), (154, dp16_gst_154)], [(43, dp16_cst_43), (44, dp16_cst_44), (45, dp16_cst_45), (46, dp16_cst_46), (47, dp16_cst_47), (48, dp16_cst_48), (49, dp16_cst_49), (50, dp16_cst_50), (51, dp16_cst_51), (52, dp16_cst_52), (53, dp16_cst_53), (54, dp16_cst_54), (55, dp16_cst_55), (56, dp16_cst_56), (57, dp16_cst_57), (58, dp16_cst_58), (59, dp16_cst_59), (60, dp16_cst_60), (61, dp16_cst_61), (62, dp16_cst_62), (63, dp16_cst_63), (64, dp16_cst_64), (65, dp16_cst_65), (66, dp16_cst_66), (67, dp16_cst_67), (68, dp16_cst_68), (69, dp16_cst_69), (70, dp16_cst_70), (71, dp16_cst_71), (72, dp16_cst_72), (74, dp16_cst_74), (76, dp16_cst_76), (78, dp16_cst_78), (80, dp16_cst_80), (82, dp16_cst_82), (84, dp16_cst_84), (86, dp16_cst_86)]⟩

theorem coarseDpTraj_16_valid : CoarseDpGridTrajValid coarseSharedGrids coarseDpTraj_16 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, coarseGrid_16, rfl, ?_, ?_⟩
  · intro p hp
    simp only [coarseDpTraj_16, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dp16_gvalid_43
    · exact dp16_gvalid_44
    · exact dp16_gvalid_45
    · exact dp16_gvalid_46
    · exact dp16_gvalid_47
    · exact dp16_gvalid_48
    · exact dp16_gvalid_49
    · exact dp16_gvalid_50
    · exact dp16_gvalid_51
    · exact dp16_gvalid_52
    · exact dp16_gvalid_53
    · exact dp16_gvalid_54
    · exact dp16_gvalid_55
    · exact dp16_gvalid_56
    · exact dp16_gvalid_57
    · exact dp16_gvalid_58
    · exact dp16_gvalid_59
    · exact dp16_gvalid_60
    · exact dp16_gvalid_61
    · exact dp16_gvalid_62
    · exact dp16_gvalid_63
    · exact dp16_gvalid_64
    · exact dp16_gvalid_65
    · exact dp16_gvalid_66
    · exact dp16_gvalid_67
    · exact dp16_gvalid_68
    · exact dp16_gvalid_69
    · exact dp16_gvalid_70
    · exact dp16_gvalid_71
    · exact dp16_gvalid_72
    · exact dp16_gvalid_74
    · exact dp16_gvalid_76
    · exact dp16_gvalid_77
    · exact dp16_gvalid_78
    · exact dp16_gvalid_79
    · exact dp16_gvalid_80
    · exact dp16_gvalid_81
    · exact dp16_gvalid_82
    · exact dp16_gvalid_83
    · exact dp16_gvalid_84
    · exact dp16_gvalid_85
    · exact dp16_gvalid_86
    · exact dp16_gvalid_87
    · exact dp16_gvalid_88
    · exact dp16_gvalid_89
    · exact dp16_gvalid_90
    · exact dp16_gvalid_91
    · exact dp16_gvalid_92
    · exact dp16_gvalid_93
    · exact dp16_gvalid_94
    · exact dp16_gvalid_95
    · exact dp16_gvalid_96
    · exact dp16_gvalid_97
    · exact dp16_gvalid_99
    · exact dp16_gvalid_100
    · exact dp16_gvalid_101
    · exact dp16_gvalid_102
    · exact dp16_gvalid_103
    · exact dp16_gvalid_105
    · exact dp16_gvalid_106
    · exact dp16_gvalid_107
    · exact dp16_gvalid_109
    · exact dp16_gvalid_110
    · exact dp16_gvalid_112
    · exact dp16_gvalid_113
    · exact dp16_gvalid_114
    · exact dp16_gvalid_116
    · exact dp16_gvalid_118
    · exact dp16_gvalid_120
    · exact dp16_gvalid_121
    · exact dp16_gvalid_123
    · exact dp16_gvalid_125
    · exact dp16_gvalid_127
    · exact dp16_gvalid_128
    · exact dp16_gvalid_129
    · exact dp16_gvalid_130
    · exact dp16_gvalid_132
    · exact dp16_gvalid_134
    · exact dp16_gvalid_136
    · exact dp16_gvalid_138
    · exact dp16_gvalid_140
    · exact dp16_gvalid_142
    · exact dp16_gvalid_144
    · exact dp16_gvalid_146
    · exact dp16_gvalid_148
    · exact dp16_gvalid_150
    · exact dp16_gvalid_154
  · intro p hp
    simp only [coarseDpTraj_16, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dp16_cvalid_43
    · exact dp16_cvalid_44
    · exact dp16_cvalid_45
    · exact dp16_cvalid_46
    · exact dp16_cvalid_47
    · exact dp16_cvalid_48
    · exact dp16_cvalid_49
    · exact dp16_cvalid_50
    · exact dp16_cvalid_51
    · exact dp16_cvalid_52
    · exact dp16_cvalid_53
    · exact dp16_cvalid_54
    · exact dp16_cvalid_55
    · exact dp16_cvalid_56
    · exact dp16_cvalid_57
    · exact dp16_cvalid_58
    · exact dp16_cvalid_59
    · exact dp16_cvalid_60
    · exact dp16_cvalid_61
    · exact dp16_cvalid_62
    · exact dp16_cvalid_63
    · exact dp16_cvalid_64
    · exact dp16_cvalid_65
    · exact dp16_cvalid_66
    · exact dp16_cvalid_67
    · exact dp16_cvalid_68
    · exact dp16_cvalid_69
    · exact dp16_cvalid_70
    · exact dp16_cvalid_71
    · exact dp16_cvalid_72
    · exact dp16_cvalid_74
    · exact dp16_cvalid_76
    · exact dp16_cvalid_78
    · exact dp16_cvalid_80
    · exact dp16_cvalid_82
    · exact dp16_cvalid_84
    · exact dp16_cvalid_86

end BuchstabSwitchingK2.FiniteSlabs

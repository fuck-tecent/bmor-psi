import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp32Gap.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp32Gap_P90
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp32Traj.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp32Cnt_P79
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseFiveGrids.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseShared

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp32 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

def coarseDpTraj_32 : CoarseDpGridTraj :=
  ⟨32, 960, 192, 64, 256, 96, 1, 78962960182681, [(43, dp32_gst_43), (44, dp32_gst_44), (45, dp32_gst_45), (46, dp32_gst_46), (47, dp32_gst_47), (48, dp32_gst_48), (49, dp32_gst_49), (50, dp32_gst_50), (51, dp32_gst_51), (52, dp32_gst_52), (53, dp32_gst_53), (54, dp32_gst_54), (55, dp32_gst_55), (56, dp32_gst_56), (57, dp32_gst_57), (58, dp32_gst_58), (59, dp32_gst_59), (60, dp32_gst_60), (61, dp32_gst_61), (62, dp32_gst_62), (63, dp32_gst_63), (64, dp32_gst_64), (65, dp32_gst_65), (66, dp32_gst_66), (67, dp32_gst_67), (68, dp32_gst_68), (69, dp32_gst_69), (70, dp32_gst_70), (71, dp32_gst_71), (72, dp32_gst_72), (74, dp32_gst_74), (76, dp32_gst_76), (77, dp32_gst_77), (78, dp32_gst_78), (79, dp32_gst_79), (80, dp32_gst_80), (81, dp32_gst_81), (82, dp32_gst_82), (83, dp32_gst_83), (84, dp32_gst_84), (85, dp32_gst_85), (86, dp32_gst_86), (87, dp32_gst_87), (88, dp32_gst_88), (89, dp32_gst_89), (90, dp32_gst_90), (91, dp32_gst_91), (92, dp32_gst_92), (93, dp32_gst_93), (94, dp32_gst_94), (95, dp32_gst_95), (96, dp32_gst_96), (97, dp32_gst_97), (98, dp32_gst_98), (99, dp32_gst_99), (100, dp32_gst_100), (101, dp32_gst_101), (102, dp32_gst_102), (103, dp32_gst_103), (104, dp32_gst_104), (105, dp32_gst_105), (107, dp32_gst_107), (108, dp32_gst_108), (109, dp32_gst_109), (110, dp32_gst_110), (112, dp32_gst_112), (113, dp32_gst_113), (114, dp32_gst_114), (116, dp32_gst_116), (118, dp32_gst_118), (119, dp32_gst_119), (121, dp32_gst_121), (122, dp32_gst_122), (124, dp32_gst_124), (126, dp32_gst_126), (127, dp32_gst_127), (128, dp32_gst_128), (130, dp32_gst_130), (132, dp32_gst_132), (134, dp32_gst_134), (136, dp32_gst_136), (138, dp32_gst_138), (140, dp32_gst_140), (142, dp32_gst_142), (144, dp32_gst_144)], [(43, dp32_cst_43), (44, dp32_cst_44), (45, dp32_cst_45), (46, dp32_cst_46), (47, dp32_cst_47), (48, dp32_cst_48), (49, dp32_cst_49), (50, dp32_cst_50), (51, dp32_cst_51), (52, dp32_cst_52), (53, dp32_cst_53), (54, dp32_cst_54), (55, dp32_cst_55), (56, dp32_cst_56), (57, dp32_cst_57), (58, dp32_cst_58), (59, dp32_cst_59), (60, dp32_cst_60), (61, dp32_cst_61), (62, dp32_cst_62), (63, dp32_cst_63), (64, dp32_cst_64), (65, dp32_cst_65), (66, dp32_cst_66), (67, dp32_cst_67), (68, dp32_cst_68), (69, dp32_cst_69), (70, dp32_cst_70), (71, dp32_cst_71), (72, dp32_cst_72), (74, dp32_cst_74), (76, dp32_cst_76), (78, dp32_cst_78), (80, dp32_cst_80)]⟩

theorem coarseDpTraj_32_valid : CoarseDpGridTrajValid coarseSharedGrids coarseDpTraj_32 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, coarseGrid_32, rfl, ?_, ?_⟩
  · intro p hp
    simp only [coarseDpTraj_32, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dp32_gvalid_43
    · exact dp32_gvalid_44
    · exact dp32_gvalid_45
    · exact dp32_gvalid_46
    · exact dp32_gvalid_47
    · exact dp32_gvalid_48
    · exact dp32_gvalid_49
    · exact dp32_gvalid_50
    · exact dp32_gvalid_51
    · exact dp32_gvalid_52
    · exact dp32_gvalid_53
    · exact dp32_gvalid_54
    · exact dp32_gvalid_55
    · exact dp32_gvalid_56
    · exact dp32_gvalid_57
    · exact dp32_gvalid_58
    · exact dp32_gvalid_59
    · exact dp32_gvalid_60
    · exact dp32_gvalid_61
    · exact dp32_gvalid_62
    · exact dp32_gvalid_63
    · exact dp32_gvalid_64
    · exact dp32_gvalid_65
    · exact dp32_gvalid_66
    · exact dp32_gvalid_67
    · exact dp32_gvalid_68
    · exact dp32_gvalid_69
    · exact dp32_gvalid_70
    · exact dp32_gvalid_71
    · exact dp32_gvalid_72
    · exact dp32_gvalid_74
    · exact dp32_gvalid_76
    · exact dp32_gvalid_77
    · exact dp32_gvalid_78
    · exact dp32_gvalid_79
    · exact dp32_gvalid_80
    · exact dp32_gvalid_81
    · exact dp32_gvalid_82
    · exact dp32_gvalid_83
    · exact dp32_gvalid_84
    · exact dp32_gvalid_85
    · exact dp32_gvalid_86
    · exact dp32_gvalid_87
    · exact dp32_gvalid_88
    · exact dp32_gvalid_89
    · exact dp32_gvalid_90
    · exact dp32_gvalid_91
    · exact dp32_gvalid_92
    · exact dp32_gvalid_93
    · exact dp32_gvalid_94
    · exact dp32_gvalid_95
    · exact dp32_gvalid_96
    · exact dp32_gvalid_97
    · exact dp32_gvalid_98
    · exact dp32_gvalid_99
    · exact dp32_gvalid_100
    · exact dp32_gvalid_101
    · exact dp32_gvalid_102
    · exact dp32_gvalid_103
    · exact dp32_gvalid_104
    · exact dp32_gvalid_105
    · exact dp32_gvalid_107
    · exact dp32_gvalid_108
    · exact dp32_gvalid_109
    · exact dp32_gvalid_110
    · exact dp32_gvalid_112
    · exact dp32_gvalid_113
    · exact dp32_gvalid_114
    · exact dp32_gvalid_116
    · exact dp32_gvalid_118
    · exact dp32_gvalid_119
    · exact dp32_gvalid_121
    · exact dp32_gvalid_122
    · exact dp32_gvalid_124
    · exact dp32_gvalid_126
    · exact dp32_gvalid_127
    · exact dp32_gvalid_128
    · exact dp32_gvalid_130
    · exact dp32_gvalid_132
    · exact dp32_gvalid_134
    · exact dp32_gvalid_136
    · exact dp32_gvalid_138
    · exact dp32_gvalid_140
    · exact dp32_gvalid_142
    · exact dp32_gvalid_144
  · intro p hp
    simp only [coarseDpTraj_32, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dp32_cvalid_43
    · exact dp32_cvalid_44
    · exact dp32_cvalid_45
    · exact dp32_cvalid_46
    · exact dp32_cvalid_47
    · exact dp32_cvalid_48
    · exact dp32_cvalid_49
    · exact dp32_cvalid_50
    · exact dp32_cvalid_51
    · exact dp32_cvalid_52
    · exact dp32_cvalid_53
    · exact dp32_cvalid_54
    · exact dp32_cvalid_55
    · exact dp32_cvalid_56
    · exact dp32_cvalid_57
    · exact dp32_cvalid_58
    · exact dp32_cvalid_59
    · exact dp32_cvalid_60
    · exact dp32_cvalid_61
    · exact dp32_cvalid_62
    · exact dp32_cvalid_63
    · exact dp32_cvalid_64
    · exact dp32_cvalid_65
    · exact dp32_cvalid_66
    · exact dp32_cvalid_67
    · exact dp32_cvalid_68
    · exact dp32_cvalid_69
    · exact dp32_cvalid_70
    · exact dp32_cvalid_71
    · exact dp32_cvalid_72
    · exact dp32_cvalid_74
    · exact dp32_cvalid_76
    · exact dp32_cvalid_78
    · exact dp32_cvalid_80

end BuchstabSwitchingK2.FiniteSlabs

import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp4Gap.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp4Gap_P88
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp4Traj.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp4Cnt_P87
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseFiveGrids.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseShared

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp4 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

def coarseDpTraj_4 : CoarseDpGridTraj :=
  ⟨4, 960, 192, 64, 256, 96, 21, 1147, [(41, dp4_gst_41), (42, dp4_gst_42), (43, dp4_gst_43), (44, dp4_gst_44), (45, dp4_gst_45), (46, dp4_gst_46), (47, dp4_gst_47), (48, dp4_gst_48), (49, dp4_gst_49), (50, dp4_gst_50), (51, dp4_gst_51), (52, dp4_gst_52), (53, dp4_gst_53), (54, dp4_gst_54), (55, dp4_gst_55), (56, dp4_gst_56), (57, dp4_gst_57), (58, dp4_gst_58), (59, dp4_gst_59), (60, dp4_gst_60), (61, dp4_gst_61), (62, dp4_gst_62), (63, dp4_gst_63), (64, dp4_gst_64), (66, dp4_gst_66), (67, dp4_gst_67), (68, dp4_gst_68), (69, dp4_gst_69), (70, dp4_gst_70), (71, dp4_gst_71), (72, dp4_gst_72), (74, dp4_gst_74), (75, dp4_gst_75), (76, dp4_gst_76), (77, dp4_gst_77), (78, dp4_gst_78), (79, dp4_gst_79), (80, dp4_gst_80), (81, dp4_gst_81), (82, dp4_gst_82), (83, dp4_gst_83), (84, dp4_gst_84), (85, dp4_gst_85), (86, dp4_gst_86), (87, dp4_gst_87), (88, dp4_gst_88), (89, dp4_gst_89), (90, dp4_gst_90), (92, dp4_gst_92), (93, dp4_gst_93), (94, dp4_gst_94), (96, dp4_gst_96), (97, dp4_gst_97), (98, dp4_gst_98), (100, dp4_gst_100), (101, dp4_gst_101), (102, dp4_gst_102), (103, dp4_gst_103), (105, dp4_gst_105), (107, dp4_gst_107), (108, dp4_gst_108), (110, dp4_gst_110), (112, dp4_gst_112), (113, dp4_gst_113), (115, dp4_gst_115), (117, dp4_gst_117), (119, dp4_gst_119), (121, dp4_gst_121), (123, dp4_gst_123), (125, dp4_gst_125), (127, dp4_gst_127), (128, dp4_gst_128), (130, dp4_gst_130), (132, dp4_gst_132), (134, dp4_gst_134), (138, dp4_gst_138), (140, dp4_gst_140), (142, dp4_gst_142), (144, dp4_gst_144), (146, dp4_gst_146), (148, dp4_gst_148), (150, dp4_gst_150), (154, dp4_gst_154)], [(41, dp4_cst_41), (42, dp4_cst_42), (43, dp4_cst_43), (44, dp4_cst_44), (45, dp4_cst_45), (46, dp4_cst_46), (47, dp4_cst_47), (48, dp4_cst_48), (49, dp4_cst_49), (50, dp4_cst_50), (51, dp4_cst_51), (52, dp4_cst_52), (53, dp4_cst_53), (54, dp4_cst_54), (55, dp4_cst_55), (56, dp4_cst_56), (57, dp4_cst_57), (58, dp4_cst_58), (59, dp4_cst_59), (60, dp4_cst_60), (61, dp4_cst_61), (62, dp4_cst_62), (63, dp4_cst_63), (64, dp4_cst_64), (66, dp4_cst_66), (67, dp4_cst_67), (68, dp4_cst_68), (69, dp4_cst_69), (70, dp4_cst_70), (71, dp4_cst_71), (72, dp4_cst_72), (74, dp4_cst_74), (76, dp4_cst_76), (78, dp4_cst_78), (80, dp4_cst_80), (82, dp4_cst_82), (84, dp4_cst_84), (86, dp4_cst_86)]⟩

theorem coarseDpTraj_4_valid : CoarseDpGridTrajValid coarseSharedGrids coarseDpTraj_4 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, coarseGrid_4, rfl, ?_, ?_⟩
  · intro p hp
    simp only [coarseDpTraj_4, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dp4_gvalid_41
    · exact dp4_gvalid_42
    · exact dp4_gvalid_43
    · exact dp4_gvalid_44
    · exact dp4_gvalid_45
    · exact dp4_gvalid_46
    · exact dp4_gvalid_47
    · exact dp4_gvalid_48
    · exact dp4_gvalid_49
    · exact dp4_gvalid_50
    · exact dp4_gvalid_51
    · exact dp4_gvalid_52
    · exact dp4_gvalid_53
    · exact dp4_gvalid_54
    · exact dp4_gvalid_55
    · exact dp4_gvalid_56
    · exact dp4_gvalid_57
    · exact dp4_gvalid_58
    · exact dp4_gvalid_59
    · exact dp4_gvalid_60
    · exact dp4_gvalid_61
    · exact dp4_gvalid_62
    · exact dp4_gvalid_63
    · exact dp4_gvalid_64
    · exact dp4_gvalid_66
    · exact dp4_gvalid_67
    · exact dp4_gvalid_68
    · exact dp4_gvalid_69
    · exact dp4_gvalid_70
    · exact dp4_gvalid_71
    · exact dp4_gvalid_72
    · exact dp4_gvalid_74
    · exact dp4_gvalid_75
    · exact dp4_gvalid_76
    · exact dp4_gvalid_77
    · exact dp4_gvalid_78
    · exact dp4_gvalid_79
    · exact dp4_gvalid_80
    · exact dp4_gvalid_81
    · exact dp4_gvalid_82
    · exact dp4_gvalid_83
    · exact dp4_gvalid_84
    · exact dp4_gvalid_85
    · exact dp4_gvalid_86
    · exact dp4_gvalid_87
    · exact dp4_gvalid_88
    · exact dp4_gvalid_89
    · exact dp4_gvalid_90
    · exact dp4_gvalid_92
    · exact dp4_gvalid_93
    · exact dp4_gvalid_94
    · exact dp4_gvalid_96
    · exact dp4_gvalid_97
    · exact dp4_gvalid_98
    · exact dp4_gvalid_100
    · exact dp4_gvalid_101
    · exact dp4_gvalid_102
    · exact dp4_gvalid_103
    · exact dp4_gvalid_105
    · exact dp4_gvalid_107
    · exact dp4_gvalid_108
    · exact dp4_gvalid_110
    · exact dp4_gvalid_112
    · exact dp4_gvalid_113
    · exact dp4_gvalid_115
    · exact dp4_gvalid_117
    · exact dp4_gvalid_119
    · exact dp4_gvalid_121
    · exact dp4_gvalid_123
    · exact dp4_gvalid_125
    · exact dp4_gvalid_127
    · exact dp4_gvalid_128
    · exact dp4_gvalid_130
    · exact dp4_gvalid_132
    · exact dp4_gvalid_134
    · exact dp4_gvalid_138
    · exact dp4_gvalid_140
    · exact dp4_gvalid_142
    · exact dp4_gvalid_144
    · exact dp4_gvalid_146
    · exact dp4_gvalid_148
    · exact dp4_gvalid_150
    · exact dp4_gvalid_154
  · intro p hp
    simp only [coarseDpTraj_4, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dp4_cvalid_41
    · exact dp4_cvalid_42
    · exact dp4_cvalid_43
    · exact dp4_cvalid_44
    · exact dp4_cvalid_45
    · exact dp4_cvalid_46
    · exact dp4_cvalid_47
    · exact dp4_cvalid_48
    · exact dp4_cvalid_49
    · exact dp4_cvalid_50
    · exact dp4_cvalid_51
    · exact dp4_cvalid_52
    · exact dp4_cvalid_53
    · exact dp4_cvalid_54
    · exact dp4_cvalid_55
    · exact dp4_cvalid_56
    · exact dp4_cvalid_57
    · exact dp4_cvalid_58
    · exact dp4_cvalid_59
    · exact dp4_cvalid_60
    · exact dp4_cvalid_61
    · exact dp4_cvalid_62
    · exact dp4_cvalid_63
    · exact dp4_cvalid_64
    · exact dp4_cvalid_66
    · exact dp4_cvalid_67
    · exact dp4_cvalid_68
    · exact dp4_cvalid_69
    · exact dp4_cvalid_70
    · exact dp4_cvalid_71
    · exact dp4_cvalid_72
    · exact dp4_cvalid_74
    · exact dp4_cvalid_76
    · exact dp4_cvalid_78
    · exact dp4_cvalid_80
    · exact dp4_cvalid_82
    · exact dp4_cvalid_84
    · exact dp4_cvalid_86

end BuchstabSwitchingK2.FiniteSlabs

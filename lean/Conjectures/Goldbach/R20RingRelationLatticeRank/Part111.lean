import Conjectures.Goldbach.R20RingRelationLatticeRank.Part053
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part094
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part095
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part096
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part097
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part098
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part101
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part107
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part108
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part109
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part110

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.LowRows

def sum_0 := combineReports t0.val t1.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_0 : ReportFamily LowOK lowMeasure 0 2 sum_0 :=
  ReportFamily.append s0 s1 (by decide +kernel)

def sum_1 := combineReports t2.val t3.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_1 : ReportFamily LowOK lowMeasure 2 2 sum_1 :=
  ReportFamily.append s2 s3 (by decide +kernel)

def sum_2 := combineReports sum_0 sum_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_2 : ReportFamily LowOK lowMeasure 0 4 sum_2 :=
  ReportFamily.append sumProof_0 sumProof_1 (by decide +kernel)

def sum_3 := combineReports t4.val t5.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_3 : ReportFamily LowOK lowMeasure 4 2 sum_3 :=
  ReportFamily.append s4 s5 (by decide +kernel)

def sum_4 := combineReports t6.val t7.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_4 : ReportFamily LowOK lowMeasure 6 2 sum_4 :=
  ReportFamily.append s6 s7 (by decide +kernel)

def sum_5 := combineReports sum_3 sum_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_5 : ReportFamily LowOK lowMeasure 4 4 sum_5 :=
  ReportFamily.append sumProof_3 sumProof_4 (by decide +kernel)

def sum_6 := combineReports sum_2 sum_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_6 : ReportFamily LowOK lowMeasure 0 8 sum_6 :=
  ReportFamily.append sumProof_2 sumProof_5 (by decide +kernel)

def sum_7 := combineReports t8.val t9.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_7 : ReportFamily LowOK lowMeasure 8 2 sum_7 :=
  ReportFamily.append s8 s9 (by decide +kernel)

def sum_8 := combineReports t10.val t11.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_8 : ReportFamily LowOK lowMeasure 10 2 sum_8 :=
  ReportFamily.append s10 s11 (by decide +kernel)

def sum_9 := combineReports sum_7 sum_8
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_9 : ReportFamily LowOK lowMeasure 8 4 sum_9 :=
  ReportFamily.append sumProof_7 sumProof_8 (by decide +kernel)

def sum_10 := combineReports t12.val t13.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_10 : ReportFamily LowOK lowMeasure 12 2 sum_10 :=
  ReportFamily.append s12 s13 (by decide +kernel)

def sum_11 := combineReports t14.val t15.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_11 : ReportFamily LowOK lowMeasure 14 2 sum_11 :=
  ReportFamily.append s14 s15 (by decide +kernel)

def sum_12 := combineReports sum_10 sum_11
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_12 : ReportFamily LowOK lowMeasure 12 4 sum_12 :=
  ReportFamily.append sumProof_10 sumProof_11 (by decide +kernel)

def sum_13 := combineReports sum_9 sum_12
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_13 : ReportFamily LowOK lowMeasure 8 8 sum_13 :=
  ReportFamily.append sumProof_9 sumProof_12 (by decide +kernel)

def sum_14 := combineReports sum_6 sum_13
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_14 : ReportFamily LowOK lowMeasure 0 16 sum_14 :=
  ReportFamily.append sumProof_6 sumProof_13 (by decide +kernel)

def sum_15 := combineReports t16.val t17.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_15 : ReportFamily LowOK lowMeasure 16 2 sum_15 :=
  ReportFamily.append s16 s17 (by decide +kernel)

def sum_16 := combineReports t18.val t19.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_16 : ReportFamily LowOK lowMeasure 18 2 sum_16 :=
  ReportFamily.append s18 s19 (by decide +kernel)

def sum_17 := combineReports sum_15 sum_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_17 : ReportFamily LowOK lowMeasure 16 4 sum_17 :=
  ReportFamily.append sumProof_15 sumProof_16 (by decide +kernel)

def sum_18 := combineReports t20.val t21.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_18 : ReportFamily LowOK lowMeasure 20 2 sum_18 :=
  ReportFamily.append s20 s21 (by decide +kernel)

def sum_19 := combineReports t22.val t23.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_19 : ReportFamily LowOK lowMeasure 22 2 sum_19 :=
  ReportFamily.append s22 s23 (by decide +kernel)

def sum_20 := combineReports sum_18 sum_19
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_20 : ReportFamily LowOK lowMeasure 20 4 sum_20 :=
  ReportFamily.append sumProof_18 sumProof_19 (by decide +kernel)

def sum_21 := combineReports sum_17 sum_20
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_21 : ReportFamily LowOK lowMeasure 16 8 sum_21 :=
  ReportFamily.append sumProof_17 sumProof_20 (by decide +kernel)

def sum_22 := combineReports t24.val t25.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_22 : ReportFamily LowOK lowMeasure 24 2 sum_22 :=
  ReportFamily.append s24 s25 (by decide +kernel)

def sum_23 := combineReports t26.val t27.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_23 : ReportFamily LowOK lowMeasure 26 2 sum_23 :=
  ReportFamily.append s26 s27 (by decide +kernel)

def sum_24 := combineReports sum_22 sum_23
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_24 : ReportFamily LowOK lowMeasure 24 4 sum_24 :=
  ReportFamily.append sumProof_22 sumProof_23 (by decide +kernel)

def sum_25 := combineReports t28.val t29.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_25 : ReportFamily LowOK lowMeasure 28 2 sum_25 :=
  ReportFamily.append s28 s29 (by decide +kernel)

def sum_26 := combineReports t30.val t31.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_26 : ReportFamily LowOK lowMeasure 30 2 sum_26 :=
  ReportFamily.append s30 s31 (by decide +kernel)

def sum_27 := combineReports sum_25 sum_26
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_27 : ReportFamily LowOK lowMeasure 28 4 sum_27 :=
  ReportFamily.append sumProof_25 sumProof_26 (by decide +kernel)

def sum_28 := combineReports sum_24 sum_27
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_28 : ReportFamily LowOK lowMeasure 24 8 sum_28 :=
  ReportFamily.append sumProof_24 sumProof_27 (by decide +kernel)

def sum_29 := combineReports sum_21 sum_28
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_29 : ReportFamily LowOK lowMeasure 16 16 sum_29 :=
  ReportFamily.append sumProof_21 sumProof_28 (by decide +kernel)

def sum_30 := combineReports sum_14 sum_29
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_30 : ReportFamily LowOK lowMeasure 0 32 sum_30 :=
  ReportFamily.append sumProof_14 sumProof_29 (by decide +kernel)

def sum_31 := combineReports t32.val t33.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_31 : ReportFamily LowOK lowMeasure 32 2 sum_31 :=
  ReportFamily.append s32 s33 (by decide +kernel)

def sum_32 := combineReports t34.val t35.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_32 : ReportFamily LowOK lowMeasure 34 2 sum_32 :=
  ReportFamily.append s34 s35 (by decide +kernel)

def sum_33 := combineReports sum_31 sum_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_33 : ReportFamily LowOK lowMeasure 32 4 sum_33 :=
  ReportFamily.append sumProof_31 sumProof_32 (by decide +kernel)

def sum_34 := combineReports t36.val t37.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_34 : ReportFamily LowOK lowMeasure 36 2 sum_34 :=
  ReportFamily.append s36 s37 (by decide +kernel)

def sum_35 := combineReports t38.val t39.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_35 : ReportFamily LowOK lowMeasure 38 2 sum_35 :=
  ReportFamily.append s38 s39 (by decide +kernel)

def sum_36 := combineReports sum_34 sum_35
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_36 : ReportFamily LowOK lowMeasure 36 4 sum_36 :=
  ReportFamily.append sumProof_34 sumProof_35 (by decide +kernel)

def sum_37 := combineReports sum_33 sum_36
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_37 : ReportFamily LowOK lowMeasure 32 8 sum_37 :=
  ReportFamily.append sumProof_33 sumProof_36 (by decide +kernel)

def sum_38 := combineReports t40.val t41.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_38 : ReportFamily LowOK lowMeasure 40 2 sum_38 :=
  ReportFamily.append s40 s41 (by decide +kernel)

def sum_39 := combineReports t42.val t43.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_39 : ReportFamily LowOK lowMeasure 42 2 sum_39 :=
  ReportFamily.append s42 s43 (by decide +kernel)

def sum_40 := combineReports sum_38 sum_39
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_40 : ReportFamily LowOK lowMeasure 40 4 sum_40 :=
  ReportFamily.append sumProof_38 sumProof_39 (by decide +kernel)

def sum_41 := combineReports t44.val t45.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_41 : ReportFamily LowOK lowMeasure 44 2 sum_41 :=
  ReportFamily.append s44 s45 (by decide +kernel)

def sum_42 := combineReports t46.val t47.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_42 : ReportFamily LowOK lowMeasure 46 2 sum_42 :=
  ReportFamily.append s46 s47 (by decide +kernel)

def sum_43 := combineReports sum_41 sum_42
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_43 : ReportFamily LowOK lowMeasure 44 4 sum_43 :=
  ReportFamily.append sumProof_41 sumProof_42 (by decide +kernel)

def sum_44 := combineReports sum_40 sum_43
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_44 : ReportFamily LowOK lowMeasure 40 8 sum_44 :=
  ReportFamily.append sumProof_40 sumProof_43 (by decide +kernel)

def sum_45 := combineReports sum_37 sum_44
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_45 : ReportFamily LowOK lowMeasure 32 16 sum_45 :=
  ReportFamily.append sumProof_37 sumProof_44 (by decide +kernel)

def sum_46 := combineReports t48.val t49.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_46 : ReportFamily LowOK lowMeasure 48 2 sum_46 :=
  ReportFamily.append s48 s49 (by decide +kernel)

def sum_47 := combineReports t50.val t51.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_47 : ReportFamily LowOK lowMeasure 50 2 sum_47 :=
  ReportFamily.append s50 s51 (by decide +kernel)

def sum_48 := combineReports sum_46 sum_47
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_48 : ReportFamily LowOK lowMeasure 48 4 sum_48 :=
  ReportFamily.append sumProof_46 sumProof_47 (by decide +kernel)

def sum_49 := combineReports t52.val t53.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_49 : ReportFamily LowOK lowMeasure 52 2 sum_49 :=
  ReportFamily.append s52 s53 (by decide +kernel)

def sum_50 := combineReports t54.val t55.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_50 : ReportFamily LowOK lowMeasure 54 2 sum_50 :=
  ReportFamily.append s54 s55 (by decide +kernel)

def sum_51 := combineReports sum_49 sum_50
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_51 : ReportFamily LowOK lowMeasure 52 4 sum_51 :=
  ReportFamily.append sumProof_49 sumProof_50 (by decide +kernel)

def sum_52 := combineReports sum_48 sum_51
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_52 : ReportFamily LowOK lowMeasure 48 8 sum_52 :=
  ReportFamily.append sumProof_48 sumProof_51 (by decide +kernel)

def sum_53 := combineReports t56.val t57.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_53 : ReportFamily LowOK lowMeasure 56 2 sum_53 :=
  ReportFamily.append s56 s57 (by decide +kernel)

def sum_54 := combineReports t58.val t59.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_54 : ReportFamily LowOK lowMeasure 58 2 sum_54 :=
  ReportFamily.append s58 s59 (by decide +kernel)

def sum_55 := combineReports sum_53 sum_54
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_55 : ReportFamily LowOK lowMeasure 56 4 sum_55 :=
  ReportFamily.append sumProof_53 sumProof_54 (by decide +kernel)

def sum_56 := combineReports t60.val t61.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_56 : ReportFamily LowOK lowMeasure 60 2 sum_56 :=
  ReportFamily.append s60 s61 (by decide +kernel)

def sum_57 := combineReports t62.val t63.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_57 : ReportFamily LowOK lowMeasure 62 2 sum_57 :=
  ReportFamily.append s62 s63 (by decide +kernel)

def sum_58 := combineReports sum_56 sum_57
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_58 : ReportFamily LowOK lowMeasure 60 4 sum_58 :=
  ReportFamily.append sumProof_56 sumProof_57 (by decide +kernel)

def sum_59 := combineReports sum_55 sum_58
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_59 : ReportFamily LowOK lowMeasure 56 8 sum_59 :=
  ReportFamily.append sumProof_55 sumProof_58 (by decide +kernel)

def sum_60 := combineReports sum_52 sum_59
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_60 : ReportFamily LowOK lowMeasure 48 16 sum_60 :=
  ReportFamily.append sumProof_52 sumProof_59 (by decide +kernel)

def sum_61 := combineReports sum_45 sum_60
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_61 : ReportFamily LowOK lowMeasure 32 32 sum_61 :=
  ReportFamily.append sumProof_45 sumProof_60 (by decide +kernel)

def sum_62 := combineReports sum_30 sum_61
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_62 : ReportFamily LowOK lowMeasure 0 64 sum_62 :=
  ReportFamily.append sumProof_30 sumProof_61 (by decide +kernel)

def sum_63 := combineReports t64.val t65.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_63 : ReportFamily LowOK lowMeasure 64 2 sum_63 :=
  ReportFamily.append s64 s65 (by decide +kernel)

def sum_64 := combineReports t66.val t67.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_64 : ReportFamily LowOK lowMeasure 66 2 sum_64 :=
  ReportFamily.append s66 s67 (by decide +kernel)

def sum_65 := combineReports sum_63 sum_64
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_65 : ReportFamily LowOK lowMeasure 64 4 sum_65 :=
  ReportFamily.append sumProof_63 sumProof_64 (by decide +kernel)

def sum_66 := combineReports t68.val t69.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_66 : ReportFamily LowOK lowMeasure 68 2 sum_66 :=
  ReportFamily.append s68 s69 (by decide +kernel)

def sum_67 := combineReports t70.val t71.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_67 : ReportFamily LowOK lowMeasure 70 2 sum_67 :=
  ReportFamily.append s70 s71 (by decide +kernel)

def sum_68 := combineReports sum_66 sum_67
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_68 : ReportFamily LowOK lowMeasure 68 4 sum_68 :=
  ReportFamily.append sumProof_66 sumProof_67 (by decide +kernel)

def sum_69 := combineReports sum_65 sum_68
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_69 : ReportFamily LowOK lowMeasure 64 8 sum_69 :=
  ReportFamily.append sumProof_65 sumProof_68 (by decide +kernel)

def sum_70 := combineReports t72.val t73.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_70 : ReportFamily LowOK lowMeasure 72 2 sum_70 :=
  ReportFamily.append s72 s73 (by decide +kernel)

def sum_71 := combineReports t74.val t75.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_71 : ReportFamily LowOK lowMeasure 74 2 sum_71 :=
  ReportFamily.append s74 s75 (by decide +kernel)

def sum_72 := combineReports sum_70 sum_71
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_72 : ReportFamily LowOK lowMeasure 72 4 sum_72 :=
  ReportFamily.append sumProof_70 sumProof_71 (by decide +kernel)

def sum_73 := combineReports t76.val t77.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_73 : ReportFamily LowOK lowMeasure 76 2 sum_73 :=
  ReportFamily.append s76 s77 (by decide +kernel)

def sum_74 := combineReports t78.val t79.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_74 : ReportFamily LowOK lowMeasure 78 2 sum_74 :=
  ReportFamily.append s78 s79 (by decide +kernel)

def sum_75 := combineReports sum_73 sum_74
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_75 : ReportFamily LowOK lowMeasure 76 4 sum_75 :=
  ReportFamily.append sumProof_73 sumProof_74 (by decide +kernel)

def sum_76 := combineReports sum_72 sum_75
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_76 : ReportFamily LowOK lowMeasure 72 8 sum_76 :=
  ReportFamily.append sumProof_72 sumProof_75 (by decide +kernel)

def sum_77 := combineReports sum_69 sum_76
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_77 : ReportFamily LowOK lowMeasure 64 16 sum_77 :=
  ReportFamily.append sumProof_69 sumProof_76 (by decide +kernel)

def sum_78 := combineReports t80.val t81.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_78 : ReportFamily LowOK lowMeasure 80 2 sum_78 :=
  ReportFamily.append s80 s81 (by decide +kernel)

def sum_79 := combineReports t82.val t83.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_79 : ReportFamily LowOK lowMeasure 82 2 sum_79 :=
  ReportFamily.append s82 s83 (by decide +kernel)

def sum_80 := combineReports sum_78 sum_79
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_80 : ReportFamily LowOK lowMeasure 80 4 sum_80 :=
  ReportFamily.append sumProof_78 sumProof_79 (by decide +kernel)

def sum_81 := combineReports t84.val t85.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_81 : ReportFamily LowOK lowMeasure 84 2 sum_81 :=
  ReportFamily.append s84 s85 (by decide +kernel)

def sum_82 := combineReports t86.val t87.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_82 : ReportFamily LowOK lowMeasure 86 2 sum_82 :=
  ReportFamily.append s86 s87 (by decide +kernel)

def sum_83 := combineReports sum_81 sum_82
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_83 : ReportFamily LowOK lowMeasure 84 4 sum_83 :=
  ReportFamily.append sumProof_81 sumProof_82 (by decide +kernel)

def sum_84 := combineReports sum_80 sum_83
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_84 : ReportFamily LowOK lowMeasure 80 8 sum_84 :=
  ReportFamily.append sumProof_80 sumProof_83 (by decide +kernel)

def sum_85 := combineReports t88.val t89.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_85 : ReportFamily LowOK lowMeasure 88 2 sum_85 :=
  ReportFamily.append s88 s89 (by decide +kernel)

def sum_86 := combineReports t90.val t91.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_86 : ReportFamily LowOK lowMeasure 90 2 sum_86 :=
  ReportFamily.append s90 s91 (by decide +kernel)

def sum_87 := combineReports sum_85 sum_86
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_87 : ReportFamily LowOK lowMeasure 88 4 sum_87 :=
  ReportFamily.append sumProof_85 sumProof_86 (by decide +kernel)

def sum_88 := combineReports t92.val t93.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_88 : ReportFamily LowOK lowMeasure 92 2 sum_88 :=
  ReportFamily.append s92 s93 (by decide +kernel)

def sum_89 := combineReports t94.val t95.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_89 : ReportFamily LowOK lowMeasure 94 2 sum_89 :=
  ReportFamily.append s94 s95 (by decide +kernel)

def sum_90 := combineReports sum_88 sum_89
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_90 : ReportFamily LowOK lowMeasure 92 4 sum_90 :=
  ReportFamily.append sumProof_88 sumProof_89 (by decide +kernel)

def sum_91 := combineReports sum_87 sum_90
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_91 : ReportFamily LowOK lowMeasure 88 8 sum_91 :=
  ReportFamily.append sumProof_87 sumProof_90 (by decide +kernel)

def sum_92 := combineReports sum_84 sum_91
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_92 : ReportFamily LowOK lowMeasure 80 16 sum_92 :=
  ReportFamily.append sumProof_84 sumProof_91 (by decide +kernel)

def sum_93 := combineReports sum_77 sum_92
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_93 : ReportFamily LowOK lowMeasure 64 32 sum_93 :=
  ReportFamily.append sumProof_77 sumProof_92 (by decide +kernel)

def sum_94 := combineReports t96.val t97.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_94 : ReportFamily LowOK lowMeasure 96 2 sum_94 :=
  ReportFamily.append s96 s97 (by decide +kernel)

def sum_95 := combineReports t98.val t99.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_95 : ReportFamily LowOK lowMeasure 98 2 sum_95 :=
  ReportFamily.append s98 s99 (by decide +kernel)

def sum_96 := combineReports sum_94 sum_95
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_96 : ReportFamily LowOK lowMeasure 96 4 sum_96 :=
  ReportFamily.append sumProof_94 sumProof_95 (by decide +kernel)

def sum_97 := combineReports t100.val t101.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_97 : ReportFamily LowOK lowMeasure 100 2 sum_97 :=
  ReportFamily.append s100 s101 (by decide +kernel)

def sum_98 := combineReports t102.val t103.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_98 : ReportFamily LowOK lowMeasure 102 2 sum_98 :=
  ReportFamily.append s102 s103 (by decide +kernel)

def sum_99 := combineReports sum_97 sum_98
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_99 : ReportFamily LowOK lowMeasure 100 4 sum_99 :=
  ReportFamily.append sumProof_97 sumProof_98 (by decide +kernel)

def sum_100 := combineReports sum_96 sum_99
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_100 : ReportFamily LowOK lowMeasure 96 8 sum_100 :=
  ReportFamily.append sumProof_96 sumProof_99 (by decide +kernel)

def sum_101 := combineReports t104.val t105.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_101 : ReportFamily LowOK lowMeasure 104 2 sum_101 :=
  ReportFamily.append s104 s105 (by decide +kernel)

def sum_102 := combineReports t106.val t107.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_102 : ReportFamily LowOK lowMeasure 106 2 sum_102 :=
  ReportFamily.append s106 s107 (by decide +kernel)

def sum_103 := combineReports sum_101 sum_102
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_103 : ReportFamily LowOK lowMeasure 104 4 sum_103 :=
  ReportFamily.append sumProof_101 sumProof_102 (by decide +kernel)

def sum_104 := combineReports t108.val t109.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_104 : ReportFamily LowOK lowMeasure 108 2 sum_104 :=
  ReportFamily.append s108 s109 (by decide +kernel)

def sum_105 := combineReports t110.val t111.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_105 : ReportFamily LowOK lowMeasure 110 2 sum_105 :=
  ReportFamily.append s110 s111 (by decide +kernel)

def sum_106 := combineReports sum_104 sum_105
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_106 : ReportFamily LowOK lowMeasure 108 4 sum_106 :=
  ReportFamily.append sumProof_104 sumProof_105 (by decide +kernel)

def sum_107 := combineReports sum_103 sum_106
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_107 : ReportFamily LowOK lowMeasure 104 8 sum_107 :=
  ReportFamily.append sumProof_103 sumProof_106 (by decide +kernel)

def sum_108 := combineReports sum_100 sum_107
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_108 : ReportFamily LowOK lowMeasure 96 16 sum_108 :=
  ReportFamily.append sumProof_100 sumProof_107 (by decide +kernel)

def sum_109 := combineReports t112.val t113.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_109 : ReportFamily LowOK lowMeasure 112 2 sum_109 :=
  ReportFamily.append s112 s113 (by decide +kernel)

def sum_110 := combineReports t114.val t115.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_110 : ReportFamily LowOK lowMeasure 114 2 sum_110 :=
  ReportFamily.append s114 s115 (by decide +kernel)

def sum_111 := combineReports sum_109 sum_110
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_111 : ReportFamily LowOK lowMeasure 112 4 sum_111 :=
  ReportFamily.append sumProof_109 sumProof_110 (by decide +kernel)

def sum_112 := combineReports t116.val t117.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_112 : ReportFamily LowOK lowMeasure 116 2 sum_112 :=
  ReportFamily.append s116 s117 (by decide +kernel)

def sum_113 := combineReports t118.val t119.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_113 : ReportFamily LowOK lowMeasure 118 2 sum_113 :=
  ReportFamily.append s118 s119 (by decide +kernel)

def sum_114 := combineReports sum_112 sum_113
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_114 : ReportFamily LowOK lowMeasure 116 4 sum_114 :=
  ReportFamily.append sumProof_112 sumProof_113 (by decide +kernel)

def sum_115 := combineReports sum_111 sum_114
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_115 : ReportFamily LowOK lowMeasure 112 8 sum_115 :=
  ReportFamily.append sumProof_111 sumProof_114 (by decide +kernel)

def sum_116 := combineReports t120.val t121.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_116 : ReportFamily LowOK lowMeasure 120 2 sum_116 :=
  ReportFamily.append s120 s121 (by decide +kernel)

def sum_117 := combineReports t122.val t123.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_117 : ReportFamily LowOK lowMeasure 122 2 sum_117 :=
  ReportFamily.append s122 s123 (by decide +kernel)

def sum_118 := combineReports sum_116 sum_117
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_118 : ReportFamily LowOK lowMeasure 120 4 sum_118 :=
  ReportFamily.append sumProof_116 sumProof_117 (by decide +kernel)

def sum_119 := combineReports t124.val t125.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_119 : ReportFamily LowOK lowMeasure 124 2 sum_119 :=
  ReportFamily.append s124 s125 (by decide +kernel)

def sum_120 := combineReports t126.val t127.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_120 : ReportFamily LowOK lowMeasure 126 2 sum_120 :=
  ReportFamily.append s126 s127 (by decide +kernel)

def sum_121 := combineReports sum_119 sum_120
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_121 : ReportFamily LowOK lowMeasure 124 4 sum_121 :=
  ReportFamily.append sumProof_119 sumProof_120 (by decide +kernel)

def sum_122 := combineReports sum_118 sum_121
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_122 : ReportFamily LowOK lowMeasure 120 8 sum_122 :=
  ReportFamily.append sumProof_118 sumProof_121 (by decide +kernel)

def sum_123 := combineReports sum_115 sum_122
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_123 : ReportFamily LowOK lowMeasure 112 16 sum_123 :=
  ReportFamily.append sumProof_115 sumProof_122 (by decide +kernel)

def sum_124 := combineReports sum_108 sum_123
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_124 : ReportFamily LowOK lowMeasure 96 32 sum_124 :=
  ReportFamily.append sumProof_108 sumProof_123 (by decide +kernel)

def sum_125 := combineReports sum_93 sum_124
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_125 : ReportFamily LowOK lowMeasure 64 64 sum_125 :=
  ReportFamily.append sumProof_93 sumProof_124 (by decide +kernel)

def sum_126 := combineReports sum_62 sum_125
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_126 : ReportFamily LowOK lowMeasure 0 128 sum_126 :=
  ReportFamily.append sumProof_62 sumProof_125 (by decide +kernel)

def sum_127 := combineReports t128.val t129.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_127 : ReportFamily LowOK lowMeasure 128 2 sum_127 :=
  ReportFamily.append s128 s129 (by decide +kernel)

def sum_128 := combineReports t130.val t131.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_128 : ReportFamily LowOK lowMeasure 130 2 sum_128 :=
  ReportFamily.append s130 s131 (by decide +kernel)

def sum_129 := combineReports sum_127 sum_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_129 : ReportFamily LowOK lowMeasure 128 4 sum_129 :=
  ReportFamily.append sumProof_127 sumProof_128 (by decide +kernel)

def sum_130 := combineReports t132.val t133.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_130 : ReportFamily LowOK lowMeasure 132 2 sum_130 :=
  ReportFamily.append s132 s133 (by decide +kernel)

def sum_131 := combineReports t134.val t135.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_131 : ReportFamily LowOK lowMeasure 134 2 sum_131 :=
  ReportFamily.append s134 s135 (by decide +kernel)

def sum_132 := combineReports sum_130 sum_131
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_132 : ReportFamily LowOK lowMeasure 132 4 sum_132 :=
  ReportFamily.append sumProof_130 sumProof_131 (by decide +kernel)

def sum_133 := combineReports sum_129 sum_132
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_133 : ReportFamily LowOK lowMeasure 128 8 sum_133 :=
  ReportFamily.append sumProof_129 sumProof_132 (by decide +kernel)

def sum_134 := combineReports t136.val t137.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_134 : ReportFamily LowOK lowMeasure 136 2 sum_134 :=
  ReportFamily.append s136 s137 (by decide +kernel)

def sum_135 := combineReports t138.val t139.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_135 : ReportFamily LowOK lowMeasure 138 2 sum_135 :=
  ReportFamily.append s138 s139 (by decide +kernel)

def sum_136 := combineReports sum_134 sum_135
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_136 : ReportFamily LowOK lowMeasure 136 4 sum_136 :=
  ReportFamily.append sumProof_134 sumProof_135 (by decide +kernel)

def sum_137 := combineReports t140.val t141.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_137 : ReportFamily LowOK lowMeasure 140 2 sum_137 :=
  ReportFamily.append s140 s141 (by decide +kernel)

def sum_138 := combineReports t142.val t143.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_138 : ReportFamily LowOK lowMeasure 142 2 sum_138 :=
  ReportFamily.append s142 s143 (by decide +kernel)

def sum_139 := combineReports sum_137 sum_138
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_139 : ReportFamily LowOK lowMeasure 140 4 sum_139 :=
  ReportFamily.append sumProof_137 sumProof_138 (by decide +kernel)

def sum_140 := combineReports sum_136 sum_139
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_140 : ReportFamily LowOK lowMeasure 136 8 sum_140 :=
  ReportFamily.append sumProof_136 sumProof_139 (by decide +kernel)

def sum_141 := combineReports sum_133 sum_140
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_141 : ReportFamily LowOK lowMeasure 128 16 sum_141 :=
  ReportFamily.append sumProof_133 sumProof_140 (by decide +kernel)

def sum_142 := combineReports t144.val t145.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_142 : ReportFamily LowOK lowMeasure 144 2 sum_142 :=
  ReportFamily.append s144 s145 (by decide +kernel)

def sum_143 := combineReports t146.val t147.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_143 : ReportFamily LowOK lowMeasure 146 2 sum_143 :=
  ReportFamily.append s146 s147 (by decide +kernel)

def sum_144 := combineReports sum_142 sum_143
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_144 : ReportFamily LowOK lowMeasure 144 4 sum_144 :=
  ReportFamily.append sumProof_142 sumProof_143 (by decide +kernel)

def sum_145 := combineReports t148.val t149.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_145 : ReportFamily LowOK lowMeasure 148 2 sum_145 :=
  ReportFamily.append s148 s149 (by decide +kernel)

def sum_146 := combineReports t150.val t151.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_146 : ReportFamily LowOK lowMeasure 150 2 sum_146 :=
  ReportFamily.append s150 s151 (by decide +kernel)

def sum_147 := combineReports sum_145 sum_146
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_147 : ReportFamily LowOK lowMeasure 148 4 sum_147 :=
  ReportFamily.append sumProof_145 sumProof_146 (by decide +kernel)

def sum_148 := combineReports sum_144 sum_147
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_148 : ReportFamily LowOK lowMeasure 144 8 sum_148 :=
  ReportFamily.append sumProof_144 sumProof_147 (by decide +kernel)

def sum_149 := combineReports t152.val t153.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_149 : ReportFamily LowOK lowMeasure 152 2 sum_149 :=
  ReportFamily.append s152 s153 (by decide +kernel)

def sum_150 := combineReports t154.val t155.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_150 : ReportFamily LowOK lowMeasure 154 2 sum_150 :=
  ReportFamily.append s154 s155 (by decide +kernel)

def sum_151 := combineReports sum_149 sum_150
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_151 : ReportFamily LowOK lowMeasure 152 4 sum_151 :=
  ReportFamily.append sumProof_149 sumProof_150 (by decide +kernel)

def sum_152 := combineReports t156.val t157.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_152 : ReportFamily LowOK lowMeasure 156 2 sum_152 :=
  ReportFamily.append s156 s157 (by decide +kernel)

def sum_153 := combineReports t158.val t159.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_153 : ReportFamily LowOK lowMeasure 158 2 sum_153 :=
  ReportFamily.append s158 s159 (by decide +kernel)

def sum_154 := combineReports sum_152 sum_153
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_154 : ReportFamily LowOK lowMeasure 156 4 sum_154 :=
  ReportFamily.append sumProof_152 sumProof_153 (by decide +kernel)

def sum_155 := combineReports sum_151 sum_154
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_155 : ReportFamily LowOK lowMeasure 152 8 sum_155 :=
  ReportFamily.append sumProof_151 sumProof_154 (by decide +kernel)

def sum_156 := combineReports sum_148 sum_155
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_156 : ReportFamily LowOK lowMeasure 144 16 sum_156 :=
  ReportFamily.append sumProof_148 sumProof_155 (by decide +kernel)

def sum_157 := combineReports sum_141 sum_156
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_157 : ReportFamily LowOK lowMeasure 128 32 sum_157 :=
  ReportFamily.append sumProof_141 sumProof_156 (by decide +kernel)

def sum_158 := combineReports t160.val t161.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_158 : ReportFamily LowOK lowMeasure 160 2 sum_158 :=
  ReportFamily.append s160 s161 (by decide +kernel)

def sum_159 := combineReports t162.val t163.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_159 : ReportFamily LowOK lowMeasure 162 2 sum_159 :=
  ReportFamily.append s162 s163 (by decide +kernel)

def sum_160 := combineReports sum_158 sum_159
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_160 : ReportFamily LowOK lowMeasure 160 4 sum_160 :=
  ReportFamily.append sumProof_158 sumProof_159 (by decide +kernel)

def sum_161 := combineReports t164.val t165.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_161 : ReportFamily LowOK lowMeasure 164 2 sum_161 :=
  ReportFamily.append s164 s165 (by decide +kernel)

def sum_162 := combineReports t166.val t167.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_162 : ReportFamily LowOK lowMeasure 166 2 sum_162 :=
  ReportFamily.append s166 s167 (by decide +kernel)

def sum_163 := combineReports sum_161 sum_162
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_163 : ReportFamily LowOK lowMeasure 164 4 sum_163 :=
  ReportFamily.append sumProof_161 sumProof_162 (by decide +kernel)

def sum_164 := combineReports sum_160 sum_163
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_164 : ReportFamily LowOK lowMeasure 160 8 sum_164 :=
  ReportFamily.append sumProof_160 sumProof_163 (by decide +kernel)

def sum_165 := combineReports t168.val t169.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_165 : ReportFamily LowOK lowMeasure 168 2 sum_165 :=
  ReportFamily.append s168 s169 (by decide +kernel)

def sum_166 := combineReports t170.val t171.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_166 : ReportFamily LowOK lowMeasure 170 2 sum_166 :=
  ReportFamily.append s170 s171 (by decide +kernel)

def sum_167 := combineReports sum_165 sum_166
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_167 : ReportFamily LowOK lowMeasure 168 4 sum_167 :=
  ReportFamily.append sumProof_165 sumProof_166 (by decide +kernel)

def sum_168 := combineReports t172.val t173.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_168 : ReportFamily LowOK lowMeasure 172 2 sum_168 :=
  ReportFamily.append s172 s173 (by decide +kernel)

def sum_169 := combineReports t174.val t175.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_169 : ReportFamily LowOK lowMeasure 174 2 sum_169 :=
  ReportFamily.append s174 s175 (by decide +kernel)

def sum_170 := combineReports sum_168 sum_169
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_170 : ReportFamily LowOK lowMeasure 172 4 sum_170 :=
  ReportFamily.append sumProof_168 sumProof_169 (by decide +kernel)

def sum_171 := combineReports sum_167 sum_170
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_171 : ReportFamily LowOK lowMeasure 168 8 sum_171 :=
  ReportFamily.append sumProof_167 sumProof_170 (by decide +kernel)

def sum_172 := combineReports sum_164 sum_171
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_172 : ReportFamily LowOK lowMeasure 160 16 sum_172 :=
  ReportFamily.append sumProof_164 sumProof_171 (by decide +kernel)

def sum_173 := combineReports t176.val t177.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_173 : ReportFamily LowOK lowMeasure 176 2 sum_173 :=
  ReportFamily.append s176 s177 (by decide +kernel)

def sum_174 := combineReports t178.val t179.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_174 : ReportFamily LowOK lowMeasure 178 2 sum_174 :=
  ReportFamily.append s178 s179 (by decide +kernel)

def sum_175 := combineReports sum_173 sum_174
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_175 : ReportFamily LowOK lowMeasure 176 4 sum_175 :=
  ReportFamily.append sumProof_173 sumProof_174 (by decide +kernel)

def sum_176 := combineReports t180.val t181.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_176 : ReportFamily LowOK lowMeasure 180 2 sum_176 :=
  ReportFamily.append s180 s181 (by decide +kernel)

def sum_177 := combineReports t182.val t183.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_177 : ReportFamily LowOK lowMeasure 182 2 sum_177 :=
  ReportFamily.append s182 s183 (by decide +kernel)

def sum_178 := combineReports sum_176 sum_177
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_178 : ReportFamily LowOK lowMeasure 180 4 sum_178 :=
  ReportFamily.append sumProof_176 sumProof_177 (by decide +kernel)

def sum_179 := combineReports sum_175 sum_178
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_179 : ReportFamily LowOK lowMeasure 176 8 sum_179 :=
  ReportFamily.append sumProof_175 sumProof_178 (by decide +kernel)

def sum_180 := combineReports t184.val t185.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_180 : ReportFamily LowOK lowMeasure 184 2 sum_180 :=
  ReportFamily.append s184 s185 (by decide +kernel)

def sum_181 := combineReports t186.val t187.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_181 : ReportFamily LowOK lowMeasure 186 2 sum_181 :=
  ReportFamily.append s186 s187 (by decide +kernel)

def sum_182 := combineReports sum_180 sum_181
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_182 : ReportFamily LowOK lowMeasure 184 4 sum_182 :=
  ReportFamily.append sumProof_180 sumProof_181 (by decide +kernel)

def sum_183 := combineReports t188.val t189.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_183 : ReportFamily LowOK lowMeasure 188 2 sum_183 :=
  ReportFamily.append s188 s189 (by decide +kernel)

def sum_184 := combineReports t190.val t191.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_184 : ReportFamily LowOK lowMeasure 190 2 sum_184 :=
  ReportFamily.append s190 s191 (by decide +kernel)

def sum_185 := combineReports sum_183 sum_184
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_185 : ReportFamily LowOK lowMeasure 188 4 sum_185 :=
  ReportFamily.append sumProof_183 sumProof_184 (by decide +kernel)

def sum_186 := combineReports sum_182 sum_185
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_186 : ReportFamily LowOK lowMeasure 184 8 sum_186 :=
  ReportFamily.append sumProof_182 sumProof_185 (by decide +kernel)

def sum_187 := combineReports sum_179 sum_186
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_187 : ReportFamily LowOK lowMeasure 176 16 sum_187 :=
  ReportFamily.append sumProof_179 sumProof_186 (by decide +kernel)

def sum_188 := combineReports sum_172 sum_187
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_188 : ReportFamily LowOK lowMeasure 160 32 sum_188 :=
  ReportFamily.append sumProof_172 sumProof_187 (by decide +kernel)

def sum_189 := combineReports sum_157 sum_188
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_189 : ReportFamily LowOK lowMeasure 128 64 sum_189 :=
  ReportFamily.append sumProof_157 sumProof_188 (by decide +kernel)

def sum_190 := combineReports t192.val t193.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_190 : ReportFamily LowOK lowMeasure 192 2 sum_190 :=
  ReportFamily.append s192 s193 (by decide +kernel)

def sum_191 := combineReports t194.val t195.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_191 : ReportFamily LowOK lowMeasure 194 2 sum_191 :=
  ReportFamily.append s194 s195 (by decide +kernel)

def sum_192 := combineReports sum_190 sum_191
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_192 : ReportFamily LowOK lowMeasure 192 4 sum_192 :=
  ReportFamily.append sumProof_190 sumProof_191 (by decide +kernel)

def sum_193 := combineReports t196.val t197.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_193 : ReportFamily LowOK lowMeasure 196 2 sum_193 :=
  ReportFamily.append s196 s197 (by decide +kernel)

def sum_194 := combineReports t198.val t199.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_194 : ReportFamily LowOK lowMeasure 198 2 sum_194 :=
  ReportFamily.append s198 s199 (by decide +kernel)

def sum_195 := combineReports sum_193 sum_194
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_195 : ReportFamily LowOK lowMeasure 196 4 sum_195 :=
  ReportFamily.append sumProof_193 sumProof_194 (by decide +kernel)

def sum_196 := combineReports sum_192 sum_195
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_196 : ReportFamily LowOK lowMeasure 192 8 sum_196 :=
  ReportFamily.append sumProof_192 sumProof_195 (by decide +kernel)

def sum_197 := combineReports t200.val t201.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_197 : ReportFamily LowOK lowMeasure 200 2 sum_197 :=
  ReportFamily.append s200 s201 (by decide +kernel)

def sum_198 := combineReports t202.val t203.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_198 : ReportFamily LowOK lowMeasure 202 2 sum_198 :=
  ReportFamily.append s202 s203 (by decide +kernel)

def sum_199 := combineReports sum_197 sum_198
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_199 : ReportFamily LowOK lowMeasure 200 4 sum_199 :=
  ReportFamily.append sumProof_197 sumProof_198 (by decide +kernel)

def sum_200 := combineReports t204.val t205.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_200 : ReportFamily LowOK lowMeasure 204 2 sum_200 :=
  ReportFamily.append s204 s205 (by decide +kernel)

def sum_201 := combineReports t206.val t207.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_201 : ReportFamily LowOK lowMeasure 206 2 sum_201 :=
  ReportFamily.append s206 s207 (by decide +kernel)

def sum_202 := combineReports sum_200 sum_201
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_202 : ReportFamily LowOK lowMeasure 204 4 sum_202 :=
  ReportFamily.append sumProof_200 sumProof_201 (by decide +kernel)

def sum_203 := combineReports sum_199 sum_202
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_203 : ReportFamily LowOK lowMeasure 200 8 sum_203 :=
  ReportFamily.append sumProof_199 sumProof_202 (by decide +kernel)

def sum_204 := combineReports sum_196 sum_203
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_204 : ReportFamily LowOK lowMeasure 192 16 sum_204 :=
  ReportFamily.append sumProof_196 sumProof_203 (by decide +kernel)

def sum_205 := combineReports t208.val t209.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_205 : ReportFamily LowOK lowMeasure 208 2 sum_205 :=
  ReportFamily.append s208 s209 (by decide +kernel)

def sum_206 := combineReports t210.val t211.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_206 : ReportFamily LowOK lowMeasure 210 2 sum_206 :=
  ReportFamily.append s210 s211 (by decide +kernel)

def sum_207 := combineReports sum_205 sum_206
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_207 : ReportFamily LowOK lowMeasure 208 4 sum_207 :=
  ReportFamily.append sumProof_205 sumProof_206 (by decide +kernel)

def sum_208 := combineReports t212.val t213.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_208 : ReportFamily LowOK lowMeasure 212 2 sum_208 :=
  ReportFamily.append s212 s213 (by decide +kernel)

def sum_209 := combineReports t214.val t215.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_209 : ReportFamily LowOK lowMeasure 214 2 sum_209 :=
  ReportFamily.append s214 s215 (by decide +kernel)

def sum_210 := combineReports sum_208 sum_209
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_210 : ReportFamily LowOK lowMeasure 212 4 sum_210 :=
  ReportFamily.append sumProof_208 sumProof_209 (by decide +kernel)

def sum_211 := combineReports sum_207 sum_210
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_211 : ReportFamily LowOK lowMeasure 208 8 sum_211 :=
  ReportFamily.append sumProof_207 sumProof_210 (by decide +kernel)

def sum_212 := combineReports t216.val t217.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_212 : ReportFamily LowOK lowMeasure 216 2 sum_212 :=
  ReportFamily.append s216 s217 (by decide +kernel)

def sum_213 := combineReports t218.val t219.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_213 : ReportFamily LowOK lowMeasure 218 2 sum_213 :=
  ReportFamily.append s218 s219 (by decide +kernel)

def sum_214 := combineReports sum_212 sum_213
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_214 : ReportFamily LowOK lowMeasure 216 4 sum_214 :=
  ReportFamily.append sumProof_212 sumProof_213 (by decide +kernel)

def sum_215 := combineReports t220.val t221.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_215 : ReportFamily LowOK lowMeasure 220 2 sum_215 :=
  ReportFamily.append s220 s221 (by decide +kernel)

def sum_216 := combineReports t222.val t223.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_216 : ReportFamily LowOK lowMeasure 222 2 sum_216 :=
  ReportFamily.append s222 s223 (by decide +kernel)

def sum_217 := combineReports sum_215 sum_216
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_217 : ReportFamily LowOK lowMeasure 220 4 sum_217 :=
  ReportFamily.append sumProof_215 sumProof_216 (by decide +kernel)

def sum_218 := combineReports sum_214 sum_217
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_218 : ReportFamily LowOK lowMeasure 216 8 sum_218 :=
  ReportFamily.append sumProof_214 sumProof_217 (by decide +kernel)

def sum_219 := combineReports sum_211 sum_218
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_219 : ReportFamily LowOK lowMeasure 208 16 sum_219 :=
  ReportFamily.append sumProof_211 sumProof_218 (by decide +kernel)

def sum_220 := combineReports sum_204 sum_219
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_220 : ReportFamily LowOK lowMeasure 192 32 sum_220 :=
  ReportFamily.append sumProof_204 sumProof_219 (by decide +kernel)

def sum_221 := combineReports t224.val t225.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_221 : ReportFamily LowOK lowMeasure 224 2 sum_221 :=
  ReportFamily.append s224 s225 (by decide +kernel)

def sum_222 := combineReports t226.val t227.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_222 : ReportFamily LowOK lowMeasure 226 2 sum_222 :=
  ReportFamily.append s226 s227 (by decide +kernel)

def sum_223 := combineReports sum_221 sum_222
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_223 : ReportFamily LowOK lowMeasure 224 4 sum_223 :=
  ReportFamily.append sumProof_221 sumProof_222 (by decide +kernel)

def sum_224 := combineReports t228.val t229.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_224 : ReportFamily LowOK lowMeasure 228 2 sum_224 :=
  ReportFamily.append s228 s229 (by decide +kernel)

def sum_225 := combineReports t230.val t231.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_225 : ReportFamily LowOK lowMeasure 230 2 sum_225 :=
  ReportFamily.append s230 s231 (by decide +kernel)

def sum_226 := combineReports sum_224 sum_225
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_226 : ReportFamily LowOK lowMeasure 228 4 sum_226 :=
  ReportFamily.append sumProof_224 sumProof_225 (by decide +kernel)

def sum_227 := combineReports sum_223 sum_226
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_227 : ReportFamily LowOK lowMeasure 224 8 sum_227 :=
  ReportFamily.append sumProof_223 sumProof_226 (by decide +kernel)

def sum_228 := combineReports t232.val t233.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_228 : ReportFamily LowOK lowMeasure 232 2 sum_228 :=
  ReportFamily.append s232 s233 (by decide +kernel)

def sum_229 := combineReports t234.val t235.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_229 : ReportFamily LowOK lowMeasure 234 2 sum_229 :=
  ReportFamily.append s234 s235 (by decide +kernel)

def sum_230 := combineReports sum_228 sum_229
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_230 : ReportFamily LowOK lowMeasure 232 4 sum_230 :=
  ReportFamily.append sumProof_228 sumProof_229 (by decide +kernel)

def sum_231 := combineReports t236.val t237.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_231 : ReportFamily LowOK lowMeasure 236 2 sum_231 :=
  ReportFamily.append s236 s237 (by decide +kernel)

def sum_232 := combineReports t238.val t239.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_232 : ReportFamily LowOK lowMeasure 238 2 sum_232 :=
  ReportFamily.append s238 s239 (by decide +kernel)

def sum_233 := combineReports sum_231 sum_232
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_233 : ReportFamily LowOK lowMeasure 236 4 sum_233 :=
  ReportFamily.append sumProof_231 sumProof_232 (by decide +kernel)

def sum_234 := combineReports sum_230 sum_233
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_234 : ReportFamily LowOK lowMeasure 232 8 sum_234 :=
  ReportFamily.append sumProof_230 sumProof_233 (by decide +kernel)

def sum_235 := combineReports sum_227 sum_234
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_235 : ReportFamily LowOK lowMeasure 224 16 sum_235 :=
  ReportFamily.append sumProof_227 sumProof_234 (by decide +kernel)

def sum_236 := combineReports t240.val t241.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_236 : ReportFamily LowOK lowMeasure 240 2 sum_236 :=
  ReportFamily.append s240 s241 (by decide +kernel)

def sum_237 := combineReports t242.val t243.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_237 : ReportFamily LowOK lowMeasure 242 2 sum_237 :=
  ReportFamily.append s242 s243 (by decide +kernel)

def sum_238 := combineReports sum_236 sum_237
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_238 : ReportFamily LowOK lowMeasure 240 4 sum_238 :=
  ReportFamily.append sumProof_236 sumProof_237 (by decide +kernel)

def sum_239 := combineReports t244.val t245.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_239 : ReportFamily LowOK lowMeasure 244 2 sum_239 :=
  ReportFamily.append s244 s245 (by decide +kernel)

def sum_240 := combineReports t246.val t247.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_240 : ReportFamily LowOK lowMeasure 246 2 sum_240 :=
  ReportFamily.append s246 s247 (by decide +kernel)

def sum_241 := combineReports sum_239 sum_240
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_241 : ReportFamily LowOK lowMeasure 244 4 sum_241 :=
  ReportFamily.append sumProof_239 sumProof_240 (by decide +kernel)

def sum_242 := combineReports sum_238 sum_241
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_242 : ReportFamily LowOK lowMeasure 240 8 sum_242 :=
  ReportFamily.append sumProof_238 sumProof_241 (by decide +kernel)

def sum_243 := combineReports t248.val t249.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_243 : ReportFamily LowOK lowMeasure 248 2 sum_243 :=
  ReportFamily.append s248 s249 (by decide +kernel)

def sum_244 := combineReports t250.val t251.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_244 : ReportFamily LowOK lowMeasure 250 2 sum_244 :=
  ReportFamily.append s250 s251 (by decide +kernel)

def sum_245 := combineReports sum_243 sum_244
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_245 : ReportFamily LowOK lowMeasure 248 4 sum_245 :=
  ReportFamily.append sumProof_243 sumProof_244 (by decide +kernel)

def sum_246 := combineReports t252.val t253.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_246 : ReportFamily LowOK lowMeasure 252 2 sum_246 :=
  ReportFamily.append s252 s253 (by decide +kernel)

def sum_247 := combineReports t254.val t255.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_247 : ReportFamily LowOK lowMeasure 254 2 sum_247 :=
  ReportFamily.append s254 s255 (by decide +kernel)

def sum_248 := combineReports sum_246 sum_247
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_248 : ReportFamily LowOK lowMeasure 252 4 sum_248 :=
  ReportFamily.append sumProof_246 sumProof_247 (by decide +kernel)

def sum_249 := combineReports sum_245 sum_248
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_249 : ReportFamily LowOK lowMeasure 248 8 sum_249 :=
  ReportFamily.append sumProof_245 sumProof_248 (by decide +kernel)

def sum_250 := combineReports sum_242 sum_249
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_250 : ReportFamily LowOK lowMeasure 240 16 sum_250 :=
  ReportFamily.append sumProof_242 sumProof_249 (by decide +kernel)

def sum_251 := combineReports sum_235 sum_250
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_251 : ReportFamily LowOK lowMeasure 224 32 sum_251 :=
  ReportFamily.append sumProof_235 sumProof_250 (by decide +kernel)

def sum_252 := combineReports sum_220 sum_251
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_252 : ReportFamily LowOK lowMeasure 192 64 sum_252 :=
  ReportFamily.append sumProof_220 sumProof_251 (by decide +kernel)

def sum_253 := combineReports sum_189 sum_252
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_253 : ReportFamily LowOK lowMeasure 128 128 sum_253 :=
  ReportFamily.append sumProof_189 sumProof_252 (by decide +kernel)

def sum_254 := combineReports sum_126 sum_253
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_254 : ReportFamily LowOK lowMeasure 0 256 sum_254 :=
  ReportFamily.append sumProof_126 sumProof_253 (by decide +kernel)

def sum_255 := combineReports t256.val t257.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_255 : ReportFamily LowOK lowMeasure 256 2 sum_255 :=
  ReportFamily.append s256 s257 (by decide +kernel)

def sum_256 := combineReports t258.val t259.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_256 : ReportFamily LowOK lowMeasure 258 2 sum_256 :=
  ReportFamily.append s258 s259 (by decide +kernel)

def sum_257 := combineReports sum_255 sum_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_257 : ReportFamily LowOK lowMeasure 256 4 sum_257 :=
  ReportFamily.append sumProof_255 sumProof_256 (by decide +kernel)

def sum_258 := combineReports t260.val t261.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_258 : ReportFamily LowOK lowMeasure 260 2 sum_258 :=
  ReportFamily.append s260 s261 (by decide +kernel)

def sum_259 := combineReports t262.val t263.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_259 : ReportFamily LowOK lowMeasure 262 2 sum_259 :=
  ReportFamily.append s262 s263 (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.LowRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.LowRows

def sum_260 := combineReports sum_258 sum_259
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_260 : ReportFamily LowOK lowMeasure 260 4 sum_260 :=
  ReportFamily.append sumProof_258 sumProof_259 (by decide +kernel)

def sum_261 := combineReports sum_257 sum_260
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_261 : ReportFamily LowOK lowMeasure 256 8 sum_261 :=
  ReportFamily.append sumProof_257 sumProof_260 (by decide +kernel)

def sum_262 := combineReports t264.val t265.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_262 : ReportFamily LowOK lowMeasure 264 2 sum_262 :=
  ReportFamily.append s264 s265 (by decide +kernel)

def sum_263 := combineReports t266.val t267.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_263 : ReportFamily LowOK lowMeasure 266 2 sum_263 :=
  ReportFamily.append s266 s267 (by decide +kernel)

def sum_264 := combineReports sum_262 sum_263
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_264 : ReportFamily LowOK lowMeasure 264 4 sum_264 :=
  ReportFamily.append sumProof_262 sumProof_263 (by decide +kernel)

def sum_265 := combineReports t268.val t269.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_265 : ReportFamily LowOK lowMeasure 268 2 sum_265 :=
  ReportFamily.append s268 s269 (by decide +kernel)

def sum_266 := combineReports t270.val t271.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_266 : ReportFamily LowOK lowMeasure 270 2 sum_266 :=
  ReportFamily.append s270 s271 (by decide +kernel)

def sum_267 := combineReports sum_265 sum_266
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_267 : ReportFamily LowOK lowMeasure 268 4 sum_267 :=
  ReportFamily.append sumProof_265 sumProof_266 (by decide +kernel)

def sum_268 := combineReports sum_264 sum_267
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_268 : ReportFamily LowOK lowMeasure 264 8 sum_268 :=
  ReportFamily.append sumProof_264 sumProof_267 (by decide +kernel)

def sum_269 := combineReports sum_261 sum_268
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_269 : ReportFamily LowOK lowMeasure 256 16 sum_269 :=
  ReportFamily.append sumProof_261 sumProof_268 (by decide +kernel)

def sum_270 := combineReports t272.val t273.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_270 : ReportFamily LowOK lowMeasure 272 2 sum_270 :=
  ReportFamily.append s272 s273 (by decide +kernel)

def sum_271 := combineReports t274.val t275.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_271 : ReportFamily LowOK lowMeasure 274 2 sum_271 :=
  ReportFamily.append s274 s275 (by decide +kernel)

def sum_272 := combineReports sum_270 sum_271
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_272 : ReportFamily LowOK lowMeasure 272 4 sum_272 :=
  ReportFamily.append sumProof_270 sumProof_271 (by decide +kernel)

def sum_273 := combineReports t276.val t277.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_273 : ReportFamily LowOK lowMeasure 276 2 sum_273 :=
  ReportFamily.append s276 s277 (by decide +kernel)

def sum_274 := combineReports t278.val t279.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_274 : ReportFamily LowOK lowMeasure 278 2 sum_274 :=
  ReportFamily.append s278 s279 (by decide +kernel)

def sum_275 := combineReports sum_273 sum_274
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_275 : ReportFamily LowOK lowMeasure 276 4 sum_275 :=
  ReportFamily.append sumProof_273 sumProof_274 (by decide +kernel)

def sum_276 := combineReports sum_272 sum_275
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_276 : ReportFamily LowOK lowMeasure 272 8 sum_276 :=
  ReportFamily.append sumProof_272 sumProof_275 (by decide +kernel)

def sum_277 := combineReports t280.val t281.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_277 : ReportFamily LowOK lowMeasure 280 2 sum_277 :=
  ReportFamily.append s280 s281 (by decide +kernel)

def sum_278 := combineReports t282.val t283.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_278 : ReportFamily LowOK lowMeasure 282 2 sum_278 :=
  ReportFamily.append s282 s283 (by decide +kernel)

def sum_279 := combineReports sum_277 sum_278
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_279 : ReportFamily LowOK lowMeasure 280 4 sum_279 :=
  ReportFamily.append sumProof_277 sumProof_278 (by decide +kernel)

def sum_280 := combineReports t284.val t285.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_280 : ReportFamily LowOK lowMeasure 284 2 sum_280 :=
  ReportFamily.append s284 s285 (by decide +kernel)

def sum_281 := combineReports t286.val t287.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_281 : ReportFamily LowOK lowMeasure 286 2 sum_281 :=
  ReportFamily.append s286 s287 (by decide +kernel)

def sum_282 := combineReports sum_280 sum_281
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_282 : ReportFamily LowOK lowMeasure 284 4 sum_282 :=
  ReportFamily.append sumProof_280 sumProof_281 (by decide +kernel)

def sum_283 := combineReports sum_279 sum_282
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_283 : ReportFamily LowOK lowMeasure 280 8 sum_283 :=
  ReportFamily.append sumProof_279 sumProof_282 (by decide +kernel)

def sum_284 := combineReports sum_276 sum_283
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_284 : ReportFamily LowOK lowMeasure 272 16 sum_284 :=
  ReportFamily.append sumProof_276 sumProof_283 (by decide +kernel)

def sum_285 := combineReports sum_269 sum_284
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_285 : ReportFamily LowOK lowMeasure 256 32 sum_285 :=
  ReportFamily.append sumProof_269 sumProof_284 (by decide +kernel)

def sum_286 := combineReports t288.val t289.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_286 : ReportFamily LowOK lowMeasure 288 2 sum_286 :=
  ReportFamily.append s288 s289 (by decide +kernel)

def sum_287 := combineReports t290.val t291.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_287 : ReportFamily LowOK lowMeasure 290 2 sum_287 :=
  ReportFamily.append s290 s291 (by decide +kernel)

def sum_288 := combineReports sum_286 sum_287
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_288 : ReportFamily LowOK lowMeasure 288 4 sum_288 :=
  ReportFamily.append sumProof_286 sumProof_287 (by decide +kernel)

def sum_289 := combineReports t292.val t293.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_289 : ReportFamily LowOK lowMeasure 292 2 sum_289 :=
  ReportFamily.append s292 s293 (by decide +kernel)

def sum_290 := combineReports t294.val t295.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_290 : ReportFamily LowOK lowMeasure 294 2 sum_290 :=
  ReportFamily.append s294 s295 (by decide +kernel)

def sum_291 := combineReports sum_289 sum_290
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_291 : ReportFamily LowOK lowMeasure 292 4 sum_291 :=
  ReportFamily.append sumProof_289 sumProof_290 (by decide +kernel)

def sum_292 := combineReports sum_288 sum_291
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_292 : ReportFamily LowOK lowMeasure 288 8 sum_292 :=
  ReportFamily.append sumProof_288 sumProof_291 (by decide +kernel)

def sum_293 := combineReports t296.val t297.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_293 : ReportFamily LowOK lowMeasure 296 2 sum_293 :=
  ReportFamily.append s296 s297 (by decide +kernel)

def sum_294 := combineReports t298.val t299.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_294 : ReportFamily LowOK lowMeasure 298 2 sum_294 :=
  ReportFamily.append s298 s299 (by decide +kernel)

def sum_295 := combineReports sum_293 sum_294
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_295 : ReportFamily LowOK lowMeasure 296 4 sum_295 :=
  ReportFamily.append sumProof_293 sumProof_294 (by decide +kernel)

def sum_296 := combineReports t300.val t301.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_296 : ReportFamily LowOK lowMeasure 300 2 sum_296 :=
  ReportFamily.append s300 s301 (by decide +kernel)

def sum_297 := combineReports t302.val t303.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_297 : ReportFamily LowOK lowMeasure 302 2 sum_297 :=
  ReportFamily.append s302 s303 (by decide +kernel)

def sum_298 := combineReports sum_296 sum_297
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_298 : ReportFamily LowOK lowMeasure 300 4 sum_298 :=
  ReportFamily.append sumProof_296 sumProof_297 (by decide +kernel)

def sum_299 := combineReports sum_295 sum_298
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_299 : ReportFamily LowOK lowMeasure 296 8 sum_299 :=
  ReportFamily.append sumProof_295 sumProof_298 (by decide +kernel)

def sum_300 := combineReports sum_292 sum_299
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_300 : ReportFamily LowOK lowMeasure 288 16 sum_300 :=
  ReportFamily.append sumProof_292 sumProof_299 (by decide +kernel)

def sum_301 := combineReports t304.val t305.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_301 : ReportFamily LowOK lowMeasure 304 2 sum_301 :=
  ReportFamily.append s304 s305 (by decide +kernel)

def sum_302 := combineReports t306.val t307.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_302 : ReportFamily LowOK lowMeasure 306 2 sum_302 :=
  ReportFamily.append s306 s307 (by decide +kernel)

def sum_303 := combineReports sum_301 sum_302
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_303 : ReportFamily LowOK lowMeasure 304 4 sum_303 :=
  ReportFamily.append sumProof_301 sumProof_302 (by decide +kernel)

def sum_304 := combineReports t308.val t309.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_304 : ReportFamily LowOK lowMeasure 308 2 sum_304 :=
  ReportFamily.append s308 s309 (by decide +kernel)

def sum_305 := combineReports t310.val t311.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_305 : ReportFamily LowOK lowMeasure 310 2 sum_305 :=
  ReportFamily.append s310 s311 (by decide +kernel)

def sum_306 := combineReports sum_304 sum_305
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_306 : ReportFamily LowOK lowMeasure 308 4 sum_306 :=
  ReportFamily.append sumProof_304 sumProof_305 (by decide +kernel)

def sum_307 := combineReports sum_303 sum_306
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_307 : ReportFamily LowOK lowMeasure 304 8 sum_307 :=
  ReportFamily.append sumProof_303 sumProof_306 (by decide +kernel)

def sum_308 := combineReports t312.val t313.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_308 : ReportFamily LowOK lowMeasure 312 2 sum_308 :=
  ReportFamily.append s312 s313 (by decide +kernel)

def sum_309 := combineReports t314.val t315.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_309 : ReportFamily LowOK lowMeasure 314 2 sum_309 :=
  ReportFamily.append s314 s315 (by decide +kernel)

def sum_310 := combineReports sum_308 sum_309
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_310 : ReportFamily LowOK lowMeasure 312 4 sum_310 :=
  ReportFamily.append sumProof_308 sumProof_309 (by decide +kernel)

def sum_311 := combineReports t316.val t317.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_311 : ReportFamily LowOK lowMeasure 316 2 sum_311 :=
  ReportFamily.append s316 s317 (by decide +kernel)

def sum_312 := combineReports t318.val t319.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_312 : ReportFamily LowOK lowMeasure 318 2 sum_312 :=
  ReportFamily.append s318 s319 (by decide +kernel)

def sum_313 := combineReports sum_311 sum_312
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_313 : ReportFamily LowOK lowMeasure 316 4 sum_313 :=
  ReportFamily.append sumProof_311 sumProof_312 (by decide +kernel)

def sum_314 := combineReports sum_310 sum_313
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_314 : ReportFamily LowOK lowMeasure 312 8 sum_314 :=
  ReportFamily.append sumProof_310 sumProof_313 (by decide +kernel)

def sum_315 := combineReports sum_307 sum_314
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_315 : ReportFamily LowOK lowMeasure 304 16 sum_315 :=
  ReportFamily.append sumProof_307 sumProof_314 (by decide +kernel)

def sum_316 := combineReports sum_300 sum_315
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_316 : ReportFamily LowOK lowMeasure 288 32 sum_316 :=
  ReportFamily.append sumProof_300 sumProof_315 (by decide +kernel)

def sum_317 := combineReports sum_285 sum_316
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_317 : ReportFamily LowOK lowMeasure 256 64 sum_317 :=
  ReportFamily.append sumProof_285 sumProof_316 (by decide +kernel)

def sum_318 := combineReports t320.val t321.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_318 : ReportFamily LowOK lowMeasure 320 2 sum_318 :=
  ReportFamily.append s320 s321 (by decide +kernel)

def sum_319 := combineReports t322.val t323.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_319 : ReportFamily LowOK lowMeasure 322 2 sum_319 :=
  ReportFamily.append s322 s323 (by decide +kernel)

def sum_320 := combineReports sum_318 sum_319
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_320 : ReportFamily LowOK lowMeasure 320 4 sum_320 :=
  ReportFamily.append sumProof_318 sumProof_319 (by decide +kernel)

def sum_321 := combineReports t324.val t325.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_321 : ReportFamily LowOK lowMeasure 324 2 sum_321 :=
  ReportFamily.append s324 s325 (by decide +kernel)

def sum_322 := combineReports t326.val t327.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_322 : ReportFamily LowOK lowMeasure 326 2 sum_322 :=
  ReportFamily.append s326 s327 (by decide +kernel)

def sum_323 := combineReports sum_321 sum_322
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_323 : ReportFamily LowOK lowMeasure 324 4 sum_323 :=
  ReportFamily.append sumProof_321 sumProof_322 (by decide +kernel)

def sum_324 := combineReports sum_320 sum_323
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_324 : ReportFamily LowOK lowMeasure 320 8 sum_324 :=
  ReportFamily.append sumProof_320 sumProof_323 (by decide +kernel)

def sum_325 := combineReports t328.val t329.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_325 : ReportFamily LowOK lowMeasure 328 2 sum_325 :=
  ReportFamily.append s328 s329 (by decide +kernel)

def sum_326 := combineReports t330.val t331.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_326 : ReportFamily LowOK lowMeasure 330 2 sum_326 :=
  ReportFamily.append s330 s331 (by decide +kernel)

def sum_327 := combineReports sum_325 sum_326
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_327 : ReportFamily LowOK lowMeasure 328 4 sum_327 :=
  ReportFamily.append sumProof_325 sumProof_326 (by decide +kernel)

def sum_328 := combineReports t332.val t333.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_328 : ReportFamily LowOK lowMeasure 332 2 sum_328 :=
  ReportFamily.append s332 s333 (by decide +kernel)

def sum_329 := combineReports t334.val t335.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_329 : ReportFamily LowOK lowMeasure 334 2 sum_329 :=
  ReportFamily.append s334 s335 (by decide +kernel)

def sum_330 := combineReports sum_328 sum_329
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_330 : ReportFamily LowOK lowMeasure 332 4 sum_330 :=
  ReportFamily.append sumProof_328 sumProof_329 (by decide +kernel)

def sum_331 := combineReports sum_327 sum_330
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_331 : ReportFamily LowOK lowMeasure 328 8 sum_331 :=
  ReportFamily.append sumProof_327 sumProof_330 (by decide +kernel)

def sum_332 := combineReports sum_324 sum_331
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_332 : ReportFamily LowOK lowMeasure 320 16 sum_332 :=
  ReportFamily.append sumProof_324 sumProof_331 (by decide +kernel)

def sum_333 := combineReports t336.val t337.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_333 : ReportFamily LowOK lowMeasure 336 2 sum_333 :=
  ReportFamily.append s336 s337 (by decide +kernel)

def sum_334 := combineReports t338.val t339.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_334 : ReportFamily LowOK lowMeasure 338 2 sum_334 :=
  ReportFamily.append s338 s339 (by decide +kernel)

def sum_335 := combineReports sum_333 sum_334
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_335 : ReportFamily LowOK lowMeasure 336 4 sum_335 :=
  ReportFamily.append sumProof_333 sumProof_334 (by decide +kernel)

def sum_336 := combineReports t340.val t341.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_336 : ReportFamily LowOK lowMeasure 340 2 sum_336 :=
  ReportFamily.append s340 s341 (by decide +kernel)

def sum_337 := combineReports t342.val t343.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_337 : ReportFamily LowOK lowMeasure 342 2 sum_337 :=
  ReportFamily.append s342 s343 (by decide +kernel)

def sum_338 := combineReports sum_336 sum_337
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_338 : ReportFamily LowOK lowMeasure 340 4 sum_338 :=
  ReportFamily.append sumProof_336 sumProof_337 (by decide +kernel)

def sum_339 := combineReports sum_335 sum_338
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_339 : ReportFamily LowOK lowMeasure 336 8 sum_339 :=
  ReportFamily.append sumProof_335 sumProof_338 (by decide +kernel)

def sum_340 := combineReports t344.val t345.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_340 : ReportFamily LowOK lowMeasure 344 2 sum_340 :=
  ReportFamily.append s344 s345 (by decide +kernel)

def sum_341 := combineReports t346.val t347.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_341 : ReportFamily LowOK lowMeasure 346 2 sum_341 :=
  ReportFamily.append s346 s347 (by decide +kernel)

def sum_342 := combineReports sum_340 sum_341
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_342 : ReportFamily LowOK lowMeasure 344 4 sum_342 :=
  ReportFamily.append sumProof_340 sumProof_341 (by decide +kernel)

def sum_343 := combineReports t348.val t349.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_343 : ReportFamily LowOK lowMeasure 348 2 sum_343 :=
  ReportFamily.append s348 s349 (by decide +kernel)

def sum_344 := combineReports t350.val t351.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_344 : ReportFamily LowOK lowMeasure 350 2 sum_344 :=
  ReportFamily.append s350 s351 (by decide +kernel)

def sum_345 := combineReports sum_343 sum_344
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_345 : ReportFamily LowOK lowMeasure 348 4 sum_345 :=
  ReportFamily.append sumProof_343 sumProof_344 (by decide +kernel)

def sum_346 := combineReports sum_342 sum_345
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_346 : ReportFamily LowOK lowMeasure 344 8 sum_346 :=
  ReportFamily.append sumProof_342 sumProof_345 (by decide +kernel)

def sum_347 := combineReports sum_339 sum_346
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_347 : ReportFamily LowOK lowMeasure 336 16 sum_347 :=
  ReportFamily.append sumProof_339 sumProof_346 (by decide +kernel)

def sum_348 := combineReports sum_332 sum_347
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_348 : ReportFamily LowOK lowMeasure 320 32 sum_348 :=
  ReportFamily.append sumProof_332 sumProof_347 (by decide +kernel)

def sum_349 := combineReports t352.val t353.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_349 : ReportFamily LowOK lowMeasure 352 2 sum_349 :=
  ReportFamily.append s352 s353 (by decide +kernel)

def sum_350 := combineReports t354.val t355.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_350 : ReportFamily LowOK lowMeasure 354 2 sum_350 :=
  ReportFamily.append s354 s355 (by decide +kernel)

def sum_351 := combineReports sum_349 sum_350
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_351 : ReportFamily LowOK lowMeasure 352 4 sum_351 :=
  ReportFamily.append sumProof_349 sumProof_350 (by decide +kernel)

def sum_352 := combineReports t356.val t357.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_352 : ReportFamily LowOK lowMeasure 356 2 sum_352 :=
  ReportFamily.append s356 s357 (by decide +kernel)

def sum_353 := combineReports t358.val t359.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_353 : ReportFamily LowOK lowMeasure 358 2 sum_353 :=
  ReportFamily.append s358 s359 (by decide +kernel)

def sum_354 := combineReports sum_352 sum_353
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_354 : ReportFamily LowOK lowMeasure 356 4 sum_354 :=
  ReportFamily.append sumProof_352 sumProof_353 (by decide +kernel)

def sum_355 := combineReports sum_351 sum_354
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_355 : ReportFamily LowOK lowMeasure 352 8 sum_355 :=
  ReportFamily.append sumProof_351 sumProof_354 (by decide +kernel)

def sum_356 := combineReports t360.val t361.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_356 : ReportFamily LowOK lowMeasure 360 2 sum_356 :=
  ReportFamily.append s360 s361 (by decide +kernel)

def sum_357 := combineReports t362.val t363.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_357 : ReportFamily LowOK lowMeasure 362 2 sum_357 :=
  ReportFamily.append s362 s363 (by decide +kernel)

def sum_358 := combineReports sum_356 sum_357
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_358 : ReportFamily LowOK lowMeasure 360 4 sum_358 :=
  ReportFamily.append sumProof_356 sumProof_357 (by decide +kernel)

def sum_359 := combineReports t364.val t365.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_359 : ReportFamily LowOK lowMeasure 364 2 sum_359 :=
  ReportFamily.append s364 s365 (by decide +kernel)

def sum_360 := combineReports t366.val t367.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_360 : ReportFamily LowOK lowMeasure 366 2 sum_360 :=
  ReportFamily.append s366 s367 (by decide +kernel)

def sum_361 := combineReports sum_359 sum_360
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_361 : ReportFamily LowOK lowMeasure 364 4 sum_361 :=
  ReportFamily.append sumProof_359 sumProof_360 (by decide +kernel)

def sum_362 := combineReports sum_358 sum_361
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_362 : ReportFamily LowOK lowMeasure 360 8 sum_362 :=
  ReportFamily.append sumProof_358 sumProof_361 (by decide +kernel)

def sum_363 := combineReports sum_355 sum_362
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_363 : ReportFamily LowOK lowMeasure 352 16 sum_363 :=
  ReportFamily.append sumProof_355 sumProof_362 (by decide +kernel)

def sum_364 := combineReports t368.val t369.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_364 : ReportFamily LowOK lowMeasure 368 2 sum_364 :=
  ReportFamily.append s368 s369 (by decide +kernel)

def sum_365 := combineReports t370.val t371.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_365 : ReportFamily LowOK lowMeasure 370 2 sum_365 :=
  ReportFamily.append s370 s371 (by decide +kernel)

def sum_366 := combineReports sum_364 sum_365
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_366 : ReportFamily LowOK lowMeasure 368 4 sum_366 :=
  ReportFamily.append sumProof_364 sumProof_365 (by decide +kernel)

def sum_367 := combineReports t372.val t373.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_367 : ReportFamily LowOK lowMeasure 372 2 sum_367 :=
  ReportFamily.append s372 s373 (by decide +kernel)

def sum_368 := combineReports t374.val t375.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_368 : ReportFamily LowOK lowMeasure 374 2 sum_368 :=
  ReportFamily.append s374 s375 (by decide +kernel)

def sum_369 := combineReports sum_367 sum_368
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_369 : ReportFamily LowOK lowMeasure 372 4 sum_369 :=
  ReportFamily.append sumProof_367 sumProof_368 (by decide +kernel)

def sum_370 := combineReports sum_366 sum_369
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_370 : ReportFamily LowOK lowMeasure 368 8 sum_370 :=
  ReportFamily.append sumProof_366 sumProof_369 (by decide +kernel)

def sum_371 := combineReports t376.val t377.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_371 : ReportFamily LowOK lowMeasure 376 2 sum_371 :=
  ReportFamily.append s376 s377 (by decide +kernel)

def sum_372 := combineReports t378.val t379.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_372 : ReportFamily LowOK lowMeasure 378 2 sum_372 :=
  ReportFamily.append s378 s379 (by decide +kernel)

def sum_373 := combineReports sum_371 sum_372
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_373 : ReportFamily LowOK lowMeasure 376 4 sum_373 :=
  ReportFamily.append sumProof_371 sumProof_372 (by decide +kernel)

def sum_374 := combineReports t380.val t381.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_374 : ReportFamily LowOK lowMeasure 380 2 sum_374 :=
  ReportFamily.append s380 s381 (by decide +kernel)

def sum_375 := combineReports t382.val t383.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_375 : ReportFamily LowOK lowMeasure 382 2 sum_375 :=
  ReportFamily.append s382 s383 (by decide +kernel)

def sum_376 := combineReports sum_374 sum_375
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_376 : ReportFamily LowOK lowMeasure 380 4 sum_376 :=
  ReportFamily.append sumProof_374 sumProof_375 (by decide +kernel)

def sum_377 := combineReports sum_373 sum_376
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_377 : ReportFamily LowOK lowMeasure 376 8 sum_377 :=
  ReportFamily.append sumProof_373 sumProof_376 (by decide +kernel)

def sum_378 := combineReports sum_370 sum_377
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_378 : ReportFamily LowOK lowMeasure 368 16 sum_378 :=
  ReportFamily.append sumProof_370 sumProof_377 (by decide +kernel)

def sum_379 := combineReports sum_363 sum_378
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_379 : ReportFamily LowOK lowMeasure 352 32 sum_379 :=
  ReportFamily.append sumProof_363 sumProof_378 (by decide +kernel)

def sum_380 := combineReports sum_348 sum_379
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_380 : ReportFamily LowOK lowMeasure 320 64 sum_380 :=
  ReportFamily.append sumProof_348 sumProof_379 (by decide +kernel)

def sum_381 := combineReports sum_317 sum_380
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_381 : ReportFamily LowOK lowMeasure 256 128 sum_381 :=
  ReportFamily.append sumProof_317 sumProof_380 (by decide +kernel)

def sum_382 := combineReports t384.val t385.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_382 : ReportFamily LowOK lowMeasure 384 2 sum_382 :=
  ReportFamily.append s384 s385 (by decide +kernel)

def sum_383 := combineReports t386.val t387.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_383 : ReportFamily LowOK lowMeasure 386 2 sum_383 :=
  ReportFamily.append s386 s387 (by decide +kernel)

def sum_384 := combineReports sum_382 sum_383
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_384 : ReportFamily LowOK lowMeasure 384 4 sum_384 :=
  ReportFamily.append sumProof_382 sumProof_383 (by decide +kernel)

def sum_385 := combineReports t388.val t389.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_385 : ReportFamily LowOK lowMeasure 388 2 sum_385 :=
  ReportFamily.append s388 s389 (by decide +kernel)

def sum_386 := combineReports t390.val t391.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_386 : ReportFamily LowOK lowMeasure 390 2 sum_386 :=
  ReportFamily.append s390 s391 (by decide +kernel)

def sum_387 := combineReports sum_385 sum_386
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_387 : ReportFamily LowOK lowMeasure 388 4 sum_387 :=
  ReportFamily.append sumProof_385 sumProof_386 (by decide +kernel)

def sum_388 := combineReports sum_384 sum_387
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_388 : ReportFamily LowOK lowMeasure 384 8 sum_388 :=
  ReportFamily.append sumProof_384 sumProof_387 (by decide +kernel)

def sum_389 := combineReports t392.val t393.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_389 : ReportFamily LowOK lowMeasure 392 2 sum_389 :=
  ReportFamily.append s392 s393 (by decide +kernel)

def sum_390 := combineReports t394.val t395.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_390 : ReportFamily LowOK lowMeasure 394 2 sum_390 :=
  ReportFamily.append s394 s395 (by decide +kernel)

def sum_391 := combineReports sum_389 sum_390
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_391 : ReportFamily LowOK lowMeasure 392 4 sum_391 :=
  ReportFamily.append sumProof_389 sumProof_390 (by decide +kernel)

def sum_392 := combineReports t396.val t397.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_392 : ReportFamily LowOK lowMeasure 396 2 sum_392 :=
  ReportFamily.append s396 s397 (by decide +kernel)

def sum_393 := combineReports t398.val t399.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_393 : ReportFamily LowOK lowMeasure 398 2 sum_393 :=
  ReportFamily.append s398 s399 (by decide +kernel)

def sum_394 := combineReports sum_392 sum_393
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_394 : ReportFamily LowOK lowMeasure 396 4 sum_394 :=
  ReportFamily.append sumProof_392 sumProof_393 (by decide +kernel)

def sum_395 := combineReports sum_391 sum_394
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_395 : ReportFamily LowOK lowMeasure 392 8 sum_395 :=
  ReportFamily.append sumProof_391 sumProof_394 (by decide +kernel)

def sum_396 := combineReports sum_388 sum_395
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_396 : ReportFamily LowOK lowMeasure 384 16 sum_396 :=
  ReportFamily.append sumProof_388 sumProof_395 (by decide +kernel)

def sum_397 := combineReports t400.val t401.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_397 : ReportFamily LowOK lowMeasure 400 2 sum_397 :=
  ReportFamily.append s400 s401 (by decide +kernel)

def sum_398 := combineReports t402.val t403.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_398 : ReportFamily LowOK lowMeasure 402 2 sum_398 :=
  ReportFamily.append s402 s403 (by decide +kernel)

def sum_399 := combineReports sum_397 sum_398
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_399 : ReportFamily LowOK lowMeasure 400 4 sum_399 :=
  ReportFamily.append sumProof_397 sumProof_398 (by decide +kernel)

def sum_400 := combineReports t404.val t405.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_400 : ReportFamily LowOK lowMeasure 404 2 sum_400 :=
  ReportFamily.append s404 s405 (by decide +kernel)

def sum_401 := combineReports t406.val t407.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_401 : ReportFamily LowOK lowMeasure 406 2 sum_401 :=
  ReportFamily.append s406 s407 (by decide +kernel)

def sum_402 := combineReports sum_400 sum_401
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_402 : ReportFamily LowOK lowMeasure 404 4 sum_402 :=
  ReportFamily.append sumProof_400 sumProof_401 (by decide +kernel)

def sum_403 := combineReports sum_399 sum_402
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_403 : ReportFamily LowOK lowMeasure 400 8 sum_403 :=
  ReportFamily.append sumProof_399 sumProof_402 (by decide +kernel)

def sum_404 := combineReports t408.val t409.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_404 : ReportFamily LowOK lowMeasure 408 2 sum_404 :=
  ReportFamily.append s408 s409 (by decide +kernel)

def sum_405 := combineReports t410.val t411.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_405 : ReportFamily LowOK lowMeasure 410 2 sum_405 :=
  ReportFamily.append s410 s411 (by decide +kernel)

def sum_406 := combineReports sum_404 sum_405
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_406 : ReportFamily LowOK lowMeasure 408 4 sum_406 :=
  ReportFamily.append sumProof_404 sumProof_405 (by decide +kernel)

def sum_407 := combineReports t412.val t413.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_407 : ReportFamily LowOK lowMeasure 412 2 sum_407 :=
  ReportFamily.append s412 s413 (by decide +kernel)

def sum_408 := combineReports t414.val t415.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_408 : ReportFamily LowOK lowMeasure 414 2 sum_408 :=
  ReportFamily.append s414 s415 (by decide +kernel)

def sum_409 := combineReports sum_407 sum_408
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_409 : ReportFamily LowOK lowMeasure 412 4 sum_409 :=
  ReportFamily.append sumProof_407 sumProof_408 (by decide +kernel)

def sum_410 := combineReports sum_406 sum_409
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_410 : ReportFamily LowOK lowMeasure 408 8 sum_410 :=
  ReportFamily.append sumProof_406 sumProof_409 (by decide +kernel)

def sum_411 := combineReports sum_403 sum_410
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_411 : ReportFamily LowOK lowMeasure 400 16 sum_411 :=
  ReportFamily.append sumProof_403 sumProof_410 (by decide +kernel)

def sum_412 := combineReports sum_396 sum_411
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_412 : ReportFamily LowOK lowMeasure 384 32 sum_412 :=
  ReportFamily.append sumProof_396 sumProof_411 (by decide +kernel)

def sum_413 := combineReports t416.val t417.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_413 : ReportFamily LowOK lowMeasure 416 2 sum_413 :=
  ReportFamily.append s416 s417 (by decide +kernel)

def sum_414 := combineReports t418.val t419.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_414 : ReportFamily LowOK lowMeasure 418 2 sum_414 :=
  ReportFamily.append s418 s419 (by decide +kernel)

def sum_415 := combineReports sum_413 sum_414
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_415 : ReportFamily LowOK lowMeasure 416 4 sum_415 :=
  ReportFamily.append sumProof_413 sumProof_414 (by decide +kernel)

def sum_416 := combineReports t420.val t421.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_416 : ReportFamily LowOK lowMeasure 420 2 sum_416 :=
  ReportFamily.append s420 s421 (by decide +kernel)

def sum_417 := combineReports t422.val t423.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_417 : ReportFamily LowOK lowMeasure 422 2 sum_417 :=
  ReportFamily.append s422 s423 (by decide +kernel)

def sum_418 := combineReports sum_416 sum_417
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_418 : ReportFamily LowOK lowMeasure 420 4 sum_418 :=
  ReportFamily.append sumProof_416 sumProof_417 (by decide +kernel)

def sum_419 := combineReports sum_415 sum_418
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_419 : ReportFamily LowOK lowMeasure 416 8 sum_419 :=
  ReportFamily.append sumProof_415 sumProof_418 (by decide +kernel)

def sum_420 := combineReports t424.val t425.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_420 : ReportFamily LowOK lowMeasure 424 2 sum_420 :=
  ReportFamily.append s424 s425 (by decide +kernel)

def sum_421 := combineReports t426.val t427.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_421 : ReportFamily LowOK lowMeasure 426 2 sum_421 :=
  ReportFamily.append s426 s427 (by decide +kernel)

def sum_422 := combineReports sum_420 sum_421
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_422 : ReportFamily LowOK lowMeasure 424 4 sum_422 :=
  ReportFamily.append sumProof_420 sumProof_421 (by decide +kernel)

def sum_423 := combineReports t428.val t429.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_423 : ReportFamily LowOK lowMeasure 428 2 sum_423 :=
  ReportFamily.append s428 s429 (by decide +kernel)

def sum_424 := combineReports t430.val t431.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_424 : ReportFamily LowOK lowMeasure 430 2 sum_424 :=
  ReportFamily.append s430 s431 (by decide +kernel)

def sum_425 := combineReports sum_423 sum_424
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_425 : ReportFamily LowOK lowMeasure 428 4 sum_425 :=
  ReportFamily.append sumProof_423 sumProof_424 (by decide +kernel)

def sum_426 := combineReports sum_422 sum_425
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_426 : ReportFamily LowOK lowMeasure 424 8 sum_426 :=
  ReportFamily.append sumProof_422 sumProof_425 (by decide +kernel)

def sum_427 := combineReports sum_419 sum_426
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_427 : ReportFamily LowOK lowMeasure 416 16 sum_427 :=
  ReportFamily.append sumProof_419 sumProof_426 (by decide +kernel)

def sum_428 := combineReports t432.val t433.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_428 : ReportFamily LowOK lowMeasure 432 2 sum_428 :=
  ReportFamily.append s432 s433 (by decide +kernel)

def sum_429 := combineReports t434.val t435.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_429 : ReportFamily LowOK lowMeasure 434 2 sum_429 :=
  ReportFamily.append s434 s435 (by decide +kernel)

def sum_430 := combineReports sum_428 sum_429
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_430 : ReportFamily LowOK lowMeasure 432 4 sum_430 :=
  ReportFamily.append sumProof_428 sumProof_429 (by decide +kernel)

def sum_431 := combineReports t436.val t437.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_431 : ReportFamily LowOK lowMeasure 436 2 sum_431 :=
  ReportFamily.append s436 s437 (by decide +kernel)

def sum_432 := combineReports t438.val t439.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_432 : ReportFamily LowOK lowMeasure 438 2 sum_432 :=
  ReportFamily.append s438 s439 (by decide +kernel)

def sum_433 := combineReports sum_431 sum_432
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_433 : ReportFamily LowOK lowMeasure 436 4 sum_433 :=
  ReportFamily.append sumProof_431 sumProof_432 (by decide +kernel)

def sum_434 := combineReports sum_430 sum_433
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_434 : ReportFamily LowOK lowMeasure 432 8 sum_434 :=
  ReportFamily.append sumProof_430 sumProof_433 (by decide +kernel)

def sum_435 := combineReports t440.val t441.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_435 : ReportFamily LowOK lowMeasure 440 2 sum_435 :=
  ReportFamily.append s440 s441 (by decide +kernel)

def sum_436 := combineReports t442.val t443.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_436 : ReportFamily LowOK lowMeasure 442 2 sum_436 :=
  ReportFamily.append s442 s443 (by decide +kernel)

def sum_437 := combineReports sum_435 sum_436
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_437 : ReportFamily LowOK lowMeasure 440 4 sum_437 :=
  ReportFamily.append sumProof_435 sumProof_436 (by decide +kernel)

def sum_438 := combineReports t444.val t445.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_438 : ReportFamily LowOK lowMeasure 444 2 sum_438 :=
  ReportFamily.append s444 s445 (by decide +kernel)

def sum_439 := combineReports t446.val t447.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_439 : ReportFamily LowOK lowMeasure 446 2 sum_439 :=
  ReportFamily.append s446 s447 (by decide +kernel)

def sum_440 := combineReports sum_438 sum_439
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_440 : ReportFamily LowOK lowMeasure 444 4 sum_440 :=
  ReportFamily.append sumProof_438 sumProof_439 (by decide +kernel)

def sum_441 := combineReports sum_437 sum_440
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_441 : ReportFamily LowOK lowMeasure 440 8 sum_441 :=
  ReportFamily.append sumProof_437 sumProof_440 (by decide +kernel)

def sum_442 := combineReports sum_434 sum_441
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_442 : ReportFamily LowOK lowMeasure 432 16 sum_442 :=
  ReportFamily.append sumProof_434 sumProof_441 (by decide +kernel)

def sum_443 := combineReports sum_427 sum_442
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_443 : ReportFamily LowOK lowMeasure 416 32 sum_443 :=
  ReportFamily.append sumProof_427 sumProof_442 (by decide +kernel)

def sum_444 := combineReports sum_412 sum_443
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_444 : ReportFamily LowOK lowMeasure 384 64 sum_444 :=
  ReportFamily.append sumProof_412 sumProof_443 (by decide +kernel)

def sum_445 := combineReports t448.val t449.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_445 : ReportFamily LowOK lowMeasure 448 2 sum_445 :=
  ReportFamily.append s448 s449 (by decide +kernel)

def sum_446 := combineReports t450.val t451.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_446 : ReportFamily LowOK lowMeasure 450 2 sum_446 :=
  ReportFamily.append s450 s451 (by decide +kernel)

def sum_447 := combineReports sum_445 sum_446
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_447 : ReportFamily LowOK lowMeasure 448 4 sum_447 :=
  ReportFamily.append sumProof_445 sumProof_446 (by decide +kernel)

def sum_448 := combineReports t452.val t453.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_448 : ReportFamily LowOK lowMeasure 452 2 sum_448 :=
  ReportFamily.append s452 s453 (by decide +kernel)

def sum_449 := combineReports t454.val t455.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_449 : ReportFamily LowOK lowMeasure 454 2 sum_449 :=
  ReportFamily.append s454 s455 (by decide +kernel)

def sum_450 := combineReports sum_448 sum_449
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_450 : ReportFamily LowOK lowMeasure 452 4 sum_450 :=
  ReportFamily.append sumProof_448 sumProof_449 (by decide +kernel)

def sum_451 := combineReports sum_447 sum_450
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_451 : ReportFamily LowOK lowMeasure 448 8 sum_451 :=
  ReportFamily.append sumProof_447 sumProof_450 (by decide +kernel)

def sum_452 := combineReports t456.val t457.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_452 : ReportFamily LowOK lowMeasure 456 2 sum_452 :=
  ReportFamily.append s456 s457 (by decide +kernel)

def sum_453 := combineReports t458.val t459.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_453 : ReportFamily LowOK lowMeasure 458 2 sum_453 :=
  ReportFamily.append s458 s459 (by decide +kernel)

def sum_454 := combineReports sum_452 sum_453
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_454 : ReportFamily LowOK lowMeasure 456 4 sum_454 :=
  ReportFamily.append sumProof_452 sumProof_453 (by decide +kernel)

def sum_455 := combineReports t460.val t461.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_455 : ReportFamily LowOK lowMeasure 460 2 sum_455 :=
  ReportFamily.append s460 s461 (by decide +kernel)

def sum_456 := combineReports t462.val t463.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_456 : ReportFamily LowOK lowMeasure 462 2 sum_456 :=
  ReportFamily.append s462 s463 (by decide +kernel)

def sum_457 := combineReports sum_455 sum_456
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_457 : ReportFamily LowOK lowMeasure 460 4 sum_457 :=
  ReportFamily.append sumProof_455 sumProof_456 (by decide +kernel)

def sum_458 := combineReports sum_454 sum_457
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_458 : ReportFamily LowOK lowMeasure 456 8 sum_458 :=
  ReportFamily.append sumProof_454 sumProof_457 (by decide +kernel)

def sum_459 := combineReports sum_451 sum_458
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_459 : ReportFamily LowOK lowMeasure 448 16 sum_459 :=
  ReportFamily.append sumProof_451 sumProof_458 (by decide +kernel)

def sum_460 := combineReports t464.val t465.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_460 : ReportFamily LowOK lowMeasure 464 2 sum_460 :=
  ReportFamily.append s464 s465 (by decide +kernel)

def sum_461 := combineReports t466.val t467.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_461 : ReportFamily LowOK lowMeasure 466 2 sum_461 :=
  ReportFamily.append s466 s467 (by decide +kernel)

def sum_462 := combineReports sum_460 sum_461
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_462 : ReportFamily LowOK lowMeasure 464 4 sum_462 :=
  ReportFamily.append sumProof_460 sumProof_461 (by decide +kernel)

def sum_463 := combineReports t468.val t469.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_463 : ReportFamily LowOK lowMeasure 468 2 sum_463 :=
  ReportFamily.append s468 s469 (by decide +kernel)

def sum_464 := combineReports t470.val t471.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_464 : ReportFamily LowOK lowMeasure 470 2 sum_464 :=
  ReportFamily.append s470 s471 (by decide +kernel)

def sum_465 := combineReports sum_463 sum_464
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_465 : ReportFamily LowOK lowMeasure 468 4 sum_465 :=
  ReportFamily.append sumProof_463 sumProof_464 (by decide +kernel)

def sum_466 := combineReports sum_462 sum_465
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_466 : ReportFamily LowOK lowMeasure 464 8 sum_466 :=
  ReportFamily.append sumProof_462 sumProof_465 (by decide +kernel)

def sum_467 := combineReports t472.val t473.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_467 : ReportFamily LowOK lowMeasure 472 2 sum_467 :=
  ReportFamily.append s472 s473 (by decide +kernel)

def sum_468 := combineReports t474.val t475.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_468 : ReportFamily LowOK lowMeasure 474 2 sum_468 :=
  ReportFamily.append s474 s475 (by decide +kernel)

def sum_469 := combineReports sum_467 sum_468
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_469 : ReportFamily LowOK lowMeasure 472 4 sum_469 :=
  ReportFamily.append sumProof_467 sumProof_468 (by decide +kernel)

def sum_470 := combineReports t476.val t477.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_470 : ReportFamily LowOK lowMeasure 476 2 sum_470 :=
  ReportFamily.append s476 s477 (by decide +kernel)

def sum_471 := combineReports t478.val t479.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_471 : ReportFamily LowOK lowMeasure 478 2 sum_471 :=
  ReportFamily.append s478 s479 (by decide +kernel)

def sum_472 := combineReports sum_470 sum_471
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_472 : ReportFamily LowOK lowMeasure 476 4 sum_472 :=
  ReportFamily.append sumProof_470 sumProof_471 (by decide +kernel)

def sum_473 := combineReports sum_469 sum_472
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_473 : ReportFamily LowOK lowMeasure 472 8 sum_473 :=
  ReportFamily.append sumProof_469 sumProof_472 (by decide +kernel)

def sum_474 := combineReports sum_466 sum_473
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_474 : ReportFamily LowOK lowMeasure 464 16 sum_474 :=
  ReportFamily.append sumProof_466 sumProof_473 (by decide +kernel)

def sum_475 := combineReports sum_459 sum_474
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_475 : ReportFamily LowOK lowMeasure 448 32 sum_475 :=
  ReportFamily.append sumProof_459 sumProof_474 (by decide +kernel)

def sum_476 := combineReports t480.val t481.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_476 : ReportFamily LowOK lowMeasure 480 2 sum_476 :=
  ReportFamily.append s480 s481 (by decide +kernel)

def sum_477 := combineReports t482.val t483.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_477 : ReportFamily LowOK lowMeasure 482 2 sum_477 :=
  ReportFamily.append s482 s483 (by decide +kernel)

def sum_478 := combineReports sum_476 sum_477
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_478 : ReportFamily LowOK lowMeasure 480 4 sum_478 :=
  ReportFamily.append sumProof_476 sumProof_477 (by decide +kernel)

def sum_479 := combineReports t484.val t485.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_479 : ReportFamily LowOK lowMeasure 484 2 sum_479 :=
  ReportFamily.append s484 s485 (by decide +kernel)

def sum_480 := combineReports t486.val t487.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_480 : ReportFamily LowOK lowMeasure 486 2 sum_480 :=
  ReportFamily.append s486 s487 (by decide +kernel)

def sum_481 := combineReports sum_479 sum_480
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_481 : ReportFamily LowOK lowMeasure 484 4 sum_481 :=
  ReportFamily.append sumProof_479 sumProof_480 (by decide +kernel)

def sum_482 := combineReports sum_478 sum_481
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_482 : ReportFamily LowOK lowMeasure 480 8 sum_482 :=
  ReportFamily.append sumProof_478 sumProof_481 (by decide +kernel)

def sum_483 := combineReports t488.val t489.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_483 : ReportFamily LowOK lowMeasure 488 2 sum_483 :=
  ReportFamily.append s488 s489 (by decide +kernel)

def sum_484 := combineReports t490.val t491.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_484 : ReportFamily LowOK lowMeasure 490 2 sum_484 :=
  ReportFamily.append s490 s491 (by decide +kernel)

def sum_485 := combineReports sum_483 sum_484
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_485 : ReportFamily LowOK lowMeasure 488 4 sum_485 :=
  ReportFamily.append sumProof_483 sumProof_484 (by decide +kernel)

def sum_486 := combineReports t492.val t493.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_486 : ReportFamily LowOK lowMeasure 492 2 sum_486 :=
  ReportFamily.append s492 s493 (by decide +kernel)

def sum_487 := combineReports t494.val t495.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_487 : ReportFamily LowOK lowMeasure 494 2 sum_487 :=
  ReportFamily.append s494 s495 (by decide +kernel)

def sum_488 := combineReports sum_486 sum_487
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_488 : ReportFamily LowOK lowMeasure 492 4 sum_488 :=
  ReportFamily.append sumProof_486 sumProof_487 (by decide +kernel)

def sum_489 := combineReports sum_485 sum_488
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_489 : ReportFamily LowOK lowMeasure 488 8 sum_489 :=
  ReportFamily.append sumProof_485 sumProof_488 (by decide +kernel)

def sum_490 := combineReports sum_482 sum_489
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_490 : ReportFamily LowOK lowMeasure 480 16 sum_490 :=
  ReportFamily.append sumProof_482 sumProof_489 (by decide +kernel)

def sum_491 := combineReports t496.val t497.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_491 : ReportFamily LowOK lowMeasure 496 2 sum_491 :=
  ReportFamily.append s496 s497 (by decide +kernel)

def sum_492 := combineReports t498.val t499.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_492 : ReportFamily LowOK lowMeasure 498 2 sum_492 :=
  ReportFamily.append s498 s499 (by decide +kernel)

def sum_493 := combineReports sum_491 sum_492
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_493 : ReportFamily LowOK lowMeasure 496 4 sum_493 :=
  ReportFamily.append sumProof_491 sumProof_492 (by decide +kernel)

def sum_494 := combineReports t500.val t501.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_494 : ReportFamily LowOK lowMeasure 500 2 sum_494 :=
  ReportFamily.append s500 s501 (by decide +kernel)

def sum_495 := combineReports t502.val t503.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_495 : ReportFamily LowOK lowMeasure 502 2 sum_495 :=
  ReportFamily.append s502 s503 (by decide +kernel)

def sum_496 := combineReports sum_494 sum_495
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_496 : ReportFamily LowOK lowMeasure 500 4 sum_496 :=
  ReportFamily.append sumProof_494 sumProof_495 (by decide +kernel)

def sum_497 := combineReports sum_493 sum_496
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_497 : ReportFamily LowOK lowMeasure 496 8 sum_497 :=
  ReportFamily.append sumProof_493 sumProof_496 (by decide +kernel)

def sum_498 := combineReports t504.val t505.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_498 : ReportFamily LowOK lowMeasure 504 2 sum_498 :=
  ReportFamily.append s504 s505 (by decide +kernel)

def sum_499 := combineReports t506.val t507.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_499 : ReportFamily LowOK lowMeasure 506 2 sum_499 :=
  ReportFamily.append s506 s507 (by decide +kernel)

def sum_500 := combineReports sum_498 sum_499
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_500 : ReportFamily LowOK lowMeasure 504 4 sum_500 :=
  ReportFamily.append sumProof_498 sumProof_499 (by decide +kernel)

def sum_501 := combineReports t508.val t509.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_501 : ReportFamily LowOK lowMeasure 508 2 sum_501 :=
  ReportFamily.append s508 s509 (by decide +kernel)

def sum_502 := combineReports t510.val t511.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_502 : ReportFamily LowOK lowMeasure 510 2 sum_502 :=
  ReportFamily.append s510 s511 (by decide +kernel)

def sum_503 := combineReports sum_501 sum_502
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_503 : ReportFamily LowOK lowMeasure 508 4 sum_503 :=
  ReportFamily.append sumProof_501 sumProof_502 (by decide +kernel)

def sum_504 := combineReports sum_500 sum_503
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_504 : ReportFamily LowOK lowMeasure 504 8 sum_504 :=
  ReportFamily.append sumProof_500 sumProof_503 (by decide +kernel)

def sum_505 := combineReports sum_497 sum_504
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_505 : ReportFamily LowOK lowMeasure 496 16 sum_505 :=
  ReportFamily.append sumProof_497 sumProof_504 (by decide +kernel)

def sum_506 := combineReports sum_490 sum_505
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_506 : ReportFamily LowOK lowMeasure 480 32 sum_506 :=
  ReportFamily.append sumProof_490 sumProof_505 (by decide +kernel)

def sum_507 := combineReports sum_475 sum_506
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_507 : ReportFamily LowOK lowMeasure 448 64 sum_507 :=
  ReportFamily.append sumProof_475 sumProof_506 (by decide +kernel)

def sum_508 := combineReports sum_444 sum_507
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_508 : ReportFamily LowOK lowMeasure 384 128 sum_508 :=
  ReportFamily.append sumProof_444 sumProof_507 (by decide +kernel)

def sum_509 := combineReports sum_381 sum_508
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_509 : ReportFamily LowOK lowMeasure 256 256 sum_509 :=
  ReportFamily.append sumProof_381 sumProof_508 (by decide +kernel)

def sum_510 := combineReports sum_254 sum_509
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_510 : ReportFamily LowOK lowMeasure 0 512 sum_510 :=
  ReportFamily.append sumProof_254 sumProof_509 (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.LowRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.UpperRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s10560 : ReportFamily HighOK highMeasure 10560 32 (upperReportField c10560.val) :=
  certified_upper_group c10560 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s10592 : ReportFamily HighOK highMeasure 10592 32 (upperReportField c10592.val) :=
  certified_upper_group c10592 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s10624 : ReportFamily HighOK highMeasure 10624 32 (upperReportField c10624.val) :=
  certified_upper_group c10624 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s10656 : ReportFamily HighOK highMeasure 10656 32 (upperReportField c10656.val) :=
  certified_upper_group c10656 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s10688 : ReportFamily HighOK highMeasure 10688 32 (upperReportField c10688.val) :=
  certified_upper_group c10688 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s10720 : ReportFamily HighOK highMeasure 10720 32 (upperReportField c10720.val) :=
  certified_upper_group c10720 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s10752 : ReportFamily HighOK highMeasure 10752 32 (upperReportField c10752.val) :=
  certified_upper_group c10752 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s10784 : ReportFamily HighOK highMeasure 10784 32 (upperReportField c10784.val) :=
  certified_upper_group c10784 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s10816 : ReportFamily HighOK highMeasure 10816 32 (upperReportField c10816.val) :=
  certified_upper_group c10816 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s10848 : ReportFamily HighOK highMeasure 10848 32 (upperReportField c10848.val) :=
  certified_upper_group c10848 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s10880 : ReportFamily HighOK highMeasure 10880 32 (upperReportField c10880.val) :=
  certified_upper_group c10880 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s10912 : ReportFamily HighOK highMeasure 10912 32 (upperReportField c10912.val) :=
  certified_upper_group c10912 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s10944 : ReportFamily HighOK highMeasure 10944 32 (upperReportField c10944.val) :=
  certified_upper_group c10944 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s10976 : ReportFamily HighOK highMeasure 10976 32 (upperReportField c10976.val) :=
  certified_upper_group c10976 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s11008 : ReportFamily HighOK highMeasure 11008 32 (upperReportField c11008.val) :=
  certified_upper_group c11008 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s11040 : ReportFamily HighOK highMeasure 11040 32 (upperReportField c11040.val) :=
  certified_upper_group c11040 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s11072 : ReportFamily HighOK highMeasure 11072 32 (upperReportField c11072.val) :=
  certified_upper_group c11072 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s11104 : ReportFamily HighOK highMeasure 11104 32 (upperReportField c11104.val) :=
  certified_upper_group c11104 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s11136 : ReportFamily HighOK highMeasure 11136 32 (upperReportField c11136.val) :=
  certified_upper_group c11136 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s11168 : ReportFamily HighOK highMeasure 11168 32 (upperReportField c11168.val) :=
  certified_upper_group c11168 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s11200 : ReportFamily HighOK highMeasure 11200 32 (upperReportField c11200.val) :=
  certified_upper_group c11200 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s11232 : ReportFamily HighOK highMeasure 11232 32 (upperReportField c11232.val) :=
  certified_upper_group c11232 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s11264 : ReportFamily HighOK highMeasure 11264 32 (upperReportField c11264.val) :=
  certified_upper_group c11264 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s11296 : ReportFamily HighOK highMeasure 11296 32 (upperReportField c11296.val) :=
  certified_upper_group c11296 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s11328 : ReportFamily HighOK highMeasure 11328 32 (upperReportField c11328.val) :=
  certified_upper_group c11328 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s11360 : ReportFamily HighOK highMeasure 11360 32 (upperReportField c11360.val) :=
  certified_upper_group c11360 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s11392 : ReportFamily HighOK highMeasure 11392 32 (upperReportField c11392.val) :=
  certified_upper_group c11392 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s11424 : ReportFamily HighOK highMeasure 11424 32 (upperReportField c11424.val) :=
  certified_upper_group c11424 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s11456 : ReportFamily HighOK highMeasure 11456 32 (upperReportField c11456.val) :=
  certified_upper_group c11456 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s11488 : ReportFamily HighOK highMeasure 11488 32 (upperReportField c11488.val) :=
  certified_upper_group c11488 (by decide) (by decide +kernel) (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.UpperRows
end

section
namespace PrimeRelations.Certificate

theorem verified_witnesses : ∀ p : ℕ, 7 ≤ p → p ≤ 100000000 → p.Prime → witnessed (support p) p :=
  all_to_limit testPrime (fun n => primeCheck_sound coverR20Div1000 (join (join coverR20Div100000 coverR20Div100001) coverR20Div100002) n)
    (join (join (join coverR20Small0 coverR20Small1) (join coverR20Small2 coverR20Small3)) (join (join coverR20Small4 coverR20Small5) coverR20Small6))
    (join (join coverR20Gap0 coverR20Gap1) coverR20Gap2)
    (join (join coverR20Block0 coverR20Block1) coverR20Block2)

theorem verified_ranks : ∀ m : ℕ, 5 ≤ m → m ≤ 100000000 → rankGoal m :=
  rank_through_limit verified_witnesses

end PrimeRelations.Certificate
end

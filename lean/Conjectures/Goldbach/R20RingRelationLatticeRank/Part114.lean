import Conjectures.Goldbach.R20RingRelationLatticeRank.Part110
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part111
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part112
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part113

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.UpperRows

def sum_0 := combineReports (upperReportField c32.val) (upperReportField c64.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_0 : ReportFamily HighOK highMeasure 32 64 sum_0 :=
  ReportFamily.append s32 s64 (by decide +kernel)

def sum_1 := combineReports (upperReportField c0.val) sum_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_1 : ReportFamily HighOK highMeasure 0 96 sum_1 :=
  ReportFamily.append s0 sumProof_0 (by decide +kernel)

def sum_2 := combineReports (upperReportField c96.val) (upperReportField c128.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_2 : ReportFamily HighOK highMeasure 96 64 sum_2 :=
  ReportFamily.append s96 s128 (by decide +kernel)

def sum_3 := combineReports (upperReportField c160.val) (upperReportField c192.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_3 : ReportFamily HighOK highMeasure 160 64 sum_3 :=
  ReportFamily.append s160 s192 (by decide +kernel)

def sum_4 := combineReports sum_2 sum_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_4 : ReportFamily HighOK highMeasure 96 128 sum_4 :=
  ReportFamily.append sumProof_2 sumProof_3 (by decide +kernel)

def sum_5 := combineReports sum_1 sum_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_5 : ReportFamily HighOK highMeasure 0 224 sum_5 :=
  ReportFamily.append sumProof_1 sumProof_4 (by decide +kernel)

def sum_6 := combineReports (upperReportField c256.val) (upperReportField c288.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_6 : ReportFamily HighOK highMeasure 256 64 sum_6 :=
  ReportFamily.append s256 s288 (by decide +kernel)

def sum_7 := combineReports (upperReportField c224.val) sum_6
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_7 : ReportFamily HighOK highMeasure 224 96 sum_7 :=
  ReportFamily.append s224 sumProof_6 (by decide +kernel)

def sum_8 := combineReports (upperReportField c320.val) (upperReportField c352.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_8 : ReportFamily HighOK highMeasure 320 64 sum_8 :=
  ReportFamily.append s320 s352 (by decide +kernel)

def sum_9 := combineReports (upperReportField c384.val) (upperReportField c416.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_9 : ReportFamily HighOK highMeasure 384 64 sum_9 :=
  ReportFamily.append s384 s416 (by decide +kernel)

def sum_10 := combineReports sum_8 sum_9
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_10 : ReportFamily HighOK highMeasure 320 128 sum_10 :=
  ReportFamily.append sumProof_8 sumProof_9 (by decide +kernel)

def sum_11 := combineReports sum_7 sum_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_11 : ReportFamily HighOK highMeasure 224 224 sum_11 :=
  ReportFamily.append sumProof_7 sumProof_10 (by decide +kernel)

def sum_12 := combineReports sum_5 sum_11
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_12 : ReportFamily HighOK highMeasure 0 448 sum_12 :=
  ReportFamily.append sumProof_5 sumProof_11 (by decide +kernel)

def sum_13 := combineReports (upperReportField c480.val) (upperReportField c512.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_13 : ReportFamily HighOK highMeasure 480 64 sum_13 :=
  ReportFamily.append s480 s512 (by decide +kernel)

def sum_14 := combineReports (upperReportField c448.val) sum_13
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_14 : ReportFamily HighOK highMeasure 448 96 sum_14 :=
  ReportFamily.append s448 sumProof_13 (by decide +kernel)

def sum_15 := combineReports (upperReportField c544.val) (upperReportField c576.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_15 : ReportFamily HighOK highMeasure 544 64 sum_15 :=
  ReportFamily.append s544 s576 (by decide +kernel)

def sum_16 := combineReports (upperReportField c608.val) (upperReportField c640.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_16 : ReportFamily HighOK highMeasure 608 64 sum_16 :=
  ReportFamily.append s608 s640 (by decide +kernel)

def sum_17 := combineReports sum_15 sum_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_17 : ReportFamily HighOK highMeasure 544 128 sum_17 :=
  ReportFamily.append sumProof_15 sumProof_16 (by decide +kernel)

def sum_18 := combineReports sum_14 sum_17
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_18 : ReportFamily HighOK highMeasure 448 224 sum_18 :=
  ReportFamily.append sumProof_14 sumProof_17 (by decide +kernel)

def sum_19 := combineReports (upperReportField c672.val) (upperReportField c704.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_19 : ReportFamily HighOK highMeasure 672 64 sum_19 :=
  ReportFamily.append s672 s704 (by decide +kernel)

def sum_20 := combineReports (upperReportField c736.val) (upperReportField c768.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_20 : ReportFamily HighOK highMeasure 736 64 sum_20 :=
  ReportFamily.append s736 s768 (by decide +kernel)

def sum_21 := combineReports sum_19 sum_20
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_21 : ReportFamily HighOK highMeasure 672 128 sum_21 :=
  ReportFamily.append sumProof_19 sumProof_20 (by decide +kernel)

def sum_22 := combineReports (upperReportField c800.val) (upperReportField c832.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_22 : ReportFamily HighOK highMeasure 800 64 sum_22 :=
  ReportFamily.append s800 s832 (by decide +kernel)

def sum_23 := combineReports (upperReportField c864.val) (upperReportField c896.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_23 : ReportFamily HighOK highMeasure 864 64 sum_23 :=
  ReportFamily.append s864 s896 (by decide +kernel)

def sum_24 := combineReports sum_22 sum_23
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_24 : ReportFamily HighOK highMeasure 800 128 sum_24 :=
  ReportFamily.append sumProof_22 sumProof_23 (by decide +kernel)

def sum_25 := combineReports sum_21 sum_24
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_25 : ReportFamily HighOK highMeasure 672 256 sum_25 :=
  ReportFamily.append sumProof_21 sumProof_24 (by decide +kernel)

def sum_26 := combineReports sum_18 sum_25
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_26 : ReportFamily HighOK highMeasure 448 480 sum_26 :=
  ReportFamily.append sumProof_18 sumProof_25 (by decide +kernel)

def sum_27 := combineReports sum_12 sum_26
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_27 : ReportFamily HighOK highMeasure 0 928 sum_27 :=
  ReportFamily.append sumProof_12 sumProof_26 (by decide +kernel)

def sum_28 := combineReports (upperReportField c960.val) (upperReportField c992.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_28 : ReportFamily HighOK highMeasure 960 64 sum_28 :=
  ReportFamily.append s960 s992 (by decide +kernel)

def sum_29 := combineReports (upperReportField c928.val) sum_28
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_29 : ReportFamily HighOK highMeasure 928 96 sum_29 :=
  ReportFamily.append s928 sumProof_28 (by decide +kernel)

def sum_30 := combineReports (upperReportField c1024.val) (upperReportField c1056.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_30 : ReportFamily HighOK highMeasure 1024 64 sum_30 :=
  ReportFamily.append s1024 s1056 (by decide +kernel)

def sum_31 := combineReports (upperReportField c1088.val) (upperReportField c1120.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_31 : ReportFamily HighOK highMeasure 1088 64 sum_31 :=
  ReportFamily.append s1088 s1120 (by decide +kernel)

def sum_32 := combineReports sum_30 sum_31
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_32 : ReportFamily HighOK highMeasure 1024 128 sum_32 :=
  ReportFamily.append sumProof_30 sumProof_31 (by decide +kernel)

def sum_33 := combineReports sum_29 sum_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_33 : ReportFamily HighOK highMeasure 928 224 sum_33 :=
  ReportFamily.append sumProof_29 sumProof_32 (by decide +kernel)

def sum_34 := combineReports (upperReportField c1184.val) (upperReportField c1216.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_34 : ReportFamily HighOK highMeasure 1184 64 sum_34 :=
  ReportFamily.append s1184 s1216 (by decide +kernel)

def sum_35 := combineReports (upperReportField c1152.val) sum_34
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_35 : ReportFamily HighOK highMeasure 1152 96 sum_35 :=
  ReportFamily.append s1152 sumProof_34 (by decide +kernel)

def sum_36 := combineReports (upperReportField c1248.val) (upperReportField c1280.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_36 : ReportFamily HighOK highMeasure 1248 64 sum_36 :=
  ReportFamily.append s1248 s1280 (by decide +kernel)

def sum_37 := combineReports (upperReportField c1312.val) (upperReportField c1344.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_37 : ReportFamily HighOK highMeasure 1312 64 sum_37 :=
  ReportFamily.append s1312 s1344 (by decide +kernel)

def sum_38 := combineReports sum_36 sum_37
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_38 : ReportFamily HighOK highMeasure 1248 128 sum_38 :=
  ReportFamily.append sumProof_36 sumProof_37 (by decide +kernel)

def sum_39 := combineReports sum_35 sum_38
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_39 : ReportFamily HighOK highMeasure 1152 224 sum_39 :=
  ReportFamily.append sumProof_35 sumProof_38 (by decide +kernel)

def sum_40 := combineReports sum_33 sum_39
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_40 : ReportFamily HighOK highMeasure 928 448 sum_40 :=
  ReportFamily.append sumProof_33 sumProof_39 (by decide +kernel)

def sum_41 := combineReports (upperReportField c1408.val) (upperReportField c1440.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_41 : ReportFamily HighOK highMeasure 1408 64 sum_41 :=
  ReportFamily.append s1408 s1440 (by decide +kernel)

def sum_42 := combineReports (upperReportField c1376.val) sum_41
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_42 : ReportFamily HighOK highMeasure 1376 96 sum_42 :=
  ReportFamily.append s1376 sumProof_41 (by decide +kernel)

def sum_43 := combineReports (upperReportField c1472.val) (upperReportField c1504.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_43 : ReportFamily HighOK highMeasure 1472 64 sum_43 :=
  ReportFamily.append s1472 s1504 (by decide +kernel)

def sum_44 := combineReports (upperReportField c1536.val) (upperReportField c1568.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_44 : ReportFamily HighOK highMeasure 1536 64 sum_44 :=
  ReportFamily.append s1536 s1568 (by decide +kernel)

def sum_45 := combineReports sum_43 sum_44
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_45 : ReportFamily HighOK highMeasure 1472 128 sum_45 :=
  ReportFamily.append sumProof_43 sumProof_44 (by decide +kernel)

def sum_46 := combineReports sum_42 sum_45
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_46 : ReportFamily HighOK highMeasure 1376 224 sum_46 :=
  ReportFamily.append sumProof_42 sumProof_45 (by decide +kernel)

def sum_47 := combineReports (upperReportField c1600.val) (upperReportField c1632.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_47 : ReportFamily HighOK highMeasure 1600 64 sum_47 :=
  ReportFamily.append s1600 s1632 (by decide +kernel)

def sum_48 := combineReports (upperReportField c1664.val) (upperReportField c1696.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_48 : ReportFamily HighOK highMeasure 1664 64 sum_48 :=
  ReportFamily.append s1664 s1696 (by decide +kernel)

def sum_49 := combineReports sum_47 sum_48
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_49 : ReportFamily HighOK highMeasure 1600 128 sum_49 :=
  ReportFamily.append sumProof_47 sumProof_48 (by decide +kernel)

def sum_50 := combineReports (upperReportField c1728.val) (upperReportField c1760.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_50 : ReportFamily HighOK highMeasure 1728 64 sum_50 :=
  ReportFamily.append s1728 s1760 (by decide +kernel)

def sum_51 := combineReports (upperReportField c1792.val) (upperReportField c1824.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_51 : ReportFamily HighOK highMeasure 1792 64 sum_51 :=
  ReportFamily.append s1792 s1824 (by decide +kernel)

def sum_52 := combineReports sum_50 sum_51
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_52 : ReportFamily HighOK highMeasure 1728 128 sum_52 :=
  ReportFamily.append sumProof_50 sumProof_51 (by decide +kernel)

def sum_53 := combineReports sum_49 sum_52
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_53 : ReportFamily HighOK highMeasure 1600 256 sum_53 :=
  ReportFamily.append sumProof_49 sumProof_52 (by decide +kernel)

def sum_54 := combineReports sum_46 sum_53
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_54 : ReportFamily HighOK highMeasure 1376 480 sum_54 :=
  ReportFamily.append sumProof_46 sumProof_53 (by decide +kernel)

def sum_55 := combineReports sum_40 sum_54
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_55 : ReportFamily HighOK highMeasure 928 928 sum_55 :=
  ReportFamily.append sumProof_40 sumProof_54 (by decide +kernel)

def sum_56 := combineReports sum_27 sum_55
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_56 : ReportFamily HighOK highMeasure 0 1856 sum_56 :=
  ReportFamily.append sumProof_27 sumProof_55 (by decide +kernel)

def sum_57 := combineReports (upperReportField c1888.val) (upperReportField c1920.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_57 : ReportFamily HighOK highMeasure 1888 64 sum_57 :=
  ReportFamily.append s1888 s1920 (by decide +kernel)

def sum_58 := combineReports (upperReportField c1856.val) sum_57
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_58 : ReportFamily HighOK highMeasure 1856 96 sum_58 :=
  ReportFamily.append s1856 sumProof_57 (by decide +kernel)

def sum_59 := combineReports (upperReportField c1952.val) (upperReportField c1984.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_59 : ReportFamily HighOK highMeasure 1952 64 sum_59 :=
  ReportFamily.append s1952 s1984 (by decide +kernel)

def sum_60 := combineReports (upperReportField c2016.val) (upperReportField c2048.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_60 : ReportFamily HighOK highMeasure 2016 64 sum_60 :=
  ReportFamily.append s2016 s2048 (by decide +kernel)

def sum_61 := combineReports sum_59 sum_60
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_61 : ReportFamily HighOK highMeasure 1952 128 sum_61 :=
  ReportFamily.append sumProof_59 sumProof_60 (by decide +kernel)

def sum_62 := combineReports sum_58 sum_61
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_62 : ReportFamily HighOK highMeasure 1856 224 sum_62 :=
  ReportFamily.append sumProof_58 sumProof_61 (by decide +kernel)

def sum_63 := combineReports (upperReportField c2112.val) (upperReportField c2144.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_63 : ReportFamily HighOK highMeasure 2112 64 sum_63 :=
  ReportFamily.append s2112 s2144 (by decide +kernel)

def sum_64 := combineReports (upperReportField c2080.val) sum_63
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_64 : ReportFamily HighOK highMeasure 2080 96 sum_64 :=
  ReportFamily.append s2080 sumProof_63 (by decide +kernel)

def sum_65 := combineReports (upperReportField c2176.val) (upperReportField c2208.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_65 : ReportFamily HighOK highMeasure 2176 64 sum_65 :=
  ReportFamily.append s2176 s2208 (by decide +kernel)

def sum_66 := combineReports (upperReportField c2240.val) (upperReportField c2272.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_66 : ReportFamily HighOK highMeasure 2240 64 sum_66 :=
  ReportFamily.append s2240 s2272 (by decide +kernel)

def sum_67 := combineReports sum_65 sum_66
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_67 : ReportFamily HighOK highMeasure 2176 128 sum_67 :=
  ReportFamily.append sumProof_65 sumProof_66 (by decide +kernel)

def sum_68 := combineReports sum_64 sum_67
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_68 : ReportFamily HighOK highMeasure 2080 224 sum_68 :=
  ReportFamily.append sumProof_64 sumProof_67 (by decide +kernel)

def sum_69 := combineReports sum_62 sum_68
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_69 : ReportFamily HighOK highMeasure 1856 448 sum_69 :=
  ReportFamily.append sumProof_62 sumProof_68 (by decide +kernel)

def sum_70 := combineReports (upperReportField c2336.val) (upperReportField c2368.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_70 : ReportFamily HighOK highMeasure 2336 64 sum_70 :=
  ReportFamily.append s2336 s2368 (by decide +kernel)

def sum_71 := combineReports (upperReportField c2304.val) sum_70
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_71 : ReportFamily HighOK highMeasure 2304 96 sum_71 :=
  ReportFamily.append s2304 sumProof_70 (by decide +kernel)

def sum_72 := combineReports (upperReportField c2400.val) (upperReportField c2432.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_72 : ReportFamily HighOK highMeasure 2400 64 sum_72 :=
  ReportFamily.append s2400 s2432 (by decide +kernel)

def sum_73 := combineReports (upperReportField c2464.val) (upperReportField c2496.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_73 : ReportFamily HighOK highMeasure 2464 64 sum_73 :=
  ReportFamily.append s2464 s2496 (by decide +kernel)

def sum_74 := combineReports sum_72 sum_73
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_74 : ReportFamily HighOK highMeasure 2400 128 sum_74 :=
  ReportFamily.append sumProof_72 sumProof_73 (by decide +kernel)

def sum_75 := combineReports sum_71 sum_74
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_75 : ReportFamily HighOK highMeasure 2304 224 sum_75 :=
  ReportFamily.append sumProof_71 sumProof_74 (by decide +kernel)

def sum_76 := combineReports (upperReportField c2528.val) (upperReportField c2560.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_76 : ReportFamily HighOK highMeasure 2528 64 sum_76 :=
  ReportFamily.append s2528 s2560 (by decide +kernel)

def sum_77 := combineReports (upperReportField c2592.val) (upperReportField c2624.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_77 : ReportFamily HighOK highMeasure 2592 64 sum_77 :=
  ReportFamily.append s2592 s2624 (by decide +kernel)

def sum_78 := combineReports sum_76 sum_77
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_78 : ReportFamily HighOK highMeasure 2528 128 sum_78 :=
  ReportFamily.append sumProof_76 sumProof_77 (by decide +kernel)

def sum_79 := combineReports (upperReportField c2656.val) (upperReportField c2688.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_79 : ReportFamily HighOK highMeasure 2656 64 sum_79 :=
  ReportFamily.append s2656 s2688 (by decide +kernel)

def sum_80 := combineReports (upperReportField c2720.val) (upperReportField c2752.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_80 : ReportFamily HighOK highMeasure 2720 64 sum_80 :=
  ReportFamily.append s2720 s2752 (by decide +kernel)

def sum_81 := combineReports sum_79 sum_80
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_81 : ReportFamily HighOK highMeasure 2656 128 sum_81 :=
  ReportFamily.append sumProof_79 sumProof_80 (by decide +kernel)

def sum_82 := combineReports sum_78 sum_81
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_82 : ReportFamily HighOK highMeasure 2528 256 sum_82 :=
  ReportFamily.append sumProof_78 sumProof_81 (by decide +kernel)

def sum_83 := combineReports sum_75 sum_82
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_83 : ReportFamily HighOK highMeasure 2304 480 sum_83 :=
  ReportFamily.append sumProof_75 sumProof_82 (by decide +kernel)

def sum_84 := combineReports sum_69 sum_83
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_84 : ReportFamily HighOK highMeasure 1856 928 sum_84 :=
  ReportFamily.append sumProof_69 sumProof_83 (by decide +kernel)

def sum_85 := combineReports (upperReportField c2816.val) (upperReportField c2848.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_85 : ReportFamily HighOK highMeasure 2816 64 sum_85 :=
  ReportFamily.append s2816 s2848 (by decide +kernel)

def sum_86 := combineReports (upperReportField c2784.val) sum_85
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_86 : ReportFamily HighOK highMeasure 2784 96 sum_86 :=
  ReportFamily.append s2784 sumProof_85 (by decide +kernel)

def sum_87 := combineReports (upperReportField c2880.val) (upperReportField c2912.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_87 : ReportFamily HighOK highMeasure 2880 64 sum_87 :=
  ReportFamily.append s2880 s2912 (by decide +kernel)

def sum_88 := combineReports (upperReportField c2944.val) (upperReportField c2976.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_88 : ReportFamily HighOK highMeasure 2944 64 sum_88 :=
  ReportFamily.append s2944 s2976 (by decide +kernel)

def sum_89 := combineReports sum_87 sum_88
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_89 : ReportFamily HighOK highMeasure 2880 128 sum_89 :=
  ReportFamily.append sumProof_87 sumProof_88 (by decide +kernel)

def sum_90 := combineReports sum_86 sum_89
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_90 : ReportFamily HighOK highMeasure 2784 224 sum_90 :=
  ReportFamily.append sumProof_86 sumProof_89 (by decide +kernel)

def sum_91 := combineReports (upperReportField c3008.val) (upperReportField c3040.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_91 : ReportFamily HighOK highMeasure 3008 64 sum_91 :=
  ReportFamily.append s3008 s3040 (by decide +kernel)

def sum_92 := combineReports (upperReportField c3072.val) (upperReportField c3104.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_92 : ReportFamily HighOK highMeasure 3072 64 sum_92 :=
  ReportFamily.append s3072 s3104 (by decide +kernel)

def sum_93 := combineReports sum_91 sum_92
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_93 : ReportFamily HighOK highMeasure 3008 128 sum_93 :=
  ReportFamily.append sumProof_91 sumProof_92 (by decide +kernel)

def sum_94 := combineReports (upperReportField c3136.val) (upperReportField c3168.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_94 : ReportFamily HighOK highMeasure 3136 64 sum_94 :=
  ReportFamily.append s3136 s3168 (by decide +kernel)

def sum_95 := combineReports (upperReportField c3200.val) (upperReportField c3232.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_95 : ReportFamily HighOK highMeasure 3200 64 sum_95 :=
  ReportFamily.append s3200 s3232 (by decide +kernel)

def sum_96 := combineReports sum_94 sum_95
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_96 : ReportFamily HighOK highMeasure 3136 128 sum_96 :=
  ReportFamily.append sumProof_94 sumProof_95 (by decide +kernel)

def sum_97 := combineReports sum_93 sum_96
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_97 : ReportFamily HighOK highMeasure 3008 256 sum_97 :=
  ReportFamily.append sumProof_93 sumProof_96 (by decide +kernel)

def sum_98 := combineReports sum_90 sum_97
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_98 : ReportFamily HighOK highMeasure 2784 480 sum_98 :=
  ReportFamily.append sumProof_90 sumProof_97 (by decide +kernel)

def sum_99 := combineReports (upperReportField c3296.val) (upperReportField c3328.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_99 : ReportFamily HighOK highMeasure 3296 64 sum_99 :=
  ReportFamily.append s3296 s3328 (by decide +kernel)

def sum_100 := combineReports (upperReportField c3264.val) sum_99
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_100 : ReportFamily HighOK highMeasure 3264 96 sum_100 :=
  ReportFamily.append s3264 sumProof_99 (by decide +kernel)

def sum_101 := combineReports (upperReportField c3360.val) (upperReportField c3392.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_101 : ReportFamily HighOK highMeasure 3360 64 sum_101 :=
  ReportFamily.append s3360 s3392 (by decide +kernel)

def sum_102 := combineReports (upperReportField c3424.val) (upperReportField c3456.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_102 : ReportFamily HighOK highMeasure 3424 64 sum_102 :=
  ReportFamily.append s3424 s3456 (by decide +kernel)

def sum_103 := combineReports sum_101 sum_102
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_103 : ReportFamily HighOK highMeasure 3360 128 sum_103 :=
  ReportFamily.append sumProof_101 sumProof_102 (by decide +kernel)

def sum_104 := combineReports sum_100 sum_103
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_104 : ReportFamily HighOK highMeasure 3264 224 sum_104 :=
  ReportFamily.append sumProof_100 sumProof_103 (by decide +kernel)

def sum_105 := combineReports (upperReportField c3488.val) (upperReportField c3520.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_105 : ReportFamily HighOK highMeasure 3488 64 sum_105 :=
  ReportFamily.append s3488 s3520 (by decide +kernel)

def sum_106 := combineReports (upperReportField c3552.val) (upperReportField c3584.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_106 : ReportFamily HighOK highMeasure 3552 64 sum_106 :=
  ReportFamily.append s3552 s3584 (by decide +kernel)

def sum_107 := combineReports sum_105 sum_106
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_107 : ReportFamily HighOK highMeasure 3488 128 sum_107 :=
  ReportFamily.append sumProof_105 sumProof_106 (by decide +kernel)

def sum_108 := combineReports (upperReportField c3616.val) (upperReportField c3648.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_108 : ReportFamily HighOK highMeasure 3616 64 sum_108 :=
  ReportFamily.append s3616 s3648 (by decide +kernel)

def sum_109 := combineReports (upperReportField c3680.val) (upperReportField c3712.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_109 : ReportFamily HighOK highMeasure 3680 64 sum_109 :=
  ReportFamily.append s3680 s3712 (by decide +kernel)

def sum_110 := combineReports sum_108 sum_109
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_110 : ReportFamily HighOK highMeasure 3616 128 sum_110 :=
  ReportFamily.append sumProof_108 sumProof_109 (by decide +kernel)

def sum_111 := combineReports sum_107 sum_110
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_111 : ReportFamily HighOK highMeasure 3488 256 sum_111 :=
  ReportFamily.append sumProof_107 sumProof_110 (by decide +kernel)

def sum_112 := combineReports sum_104 sum_111
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_112 : ReportFamily HighOK highMeasure 3264 480 sum_112 :=
  ReportFamily.append sumProof_104 sumProof_111 (by decide +kernel)

def sum_113 := combineReports sum_98 sum_112
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_113 : ReportFamily HighOK highMeasure 2784 960 sum_113 :=
  ReportFamily.append sumProof_98 sumProof_112 (by decide +kernel)

def sum_114 := combineReports sum_84 sum_113
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_114 : ReportFamily HighOK highMeasure 1856 1888 sum_114 :=
  ReportFamily.append sumProof_84 sumProof_113 (by decide +kernel)

def sum_115 := combineReports sum_56 sum_114
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_115 : ReportFamily HighOK highMeasure 0 3744 sum_115 :=
  ReportFamily.append sumProof_56 sumProof_114 (by decide +kernel)

def sum_116 := combineReports (upperReportField c3776.val) (upperReportField c3808.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_116 : ReportFamily HighOK highMeasure 3776 64 sum_116 :=
  ReportFamily.append s3776 s3808 (by decide +kernel)

def sum_117 := combineReports (upperReportField c3744.val) sum_116
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_117 : ReportFamily HighOK highMeasure 3744 96 sum_117 :=
  ReportFamily.append s3744 sumProof_116 (by decide +kernel)

def sum_118 := combineReports (upperReportField c3840.val) (upperReportField c3872.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_118 : ReportFamily HighOK highMeasure 3840 64 sum_118 :=
  ReportFamily.append s3840 s3872 (by decide +kernel)

def sum_119 := combineReports (upperReportField c3904.val) (upperReportField c3936.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_119 : ReportFamily HighOK highMeasure 3904 64 sum_119 :=
  ReportFamily.append s3904 s3936 (by decide +kernel)

def sum_120 := combineReports sum_118 sum_119
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_120 : ReportFamily HighOK highMeasure 3840 128 sum_120 :=
  ReportFamily.append sumProof_118 sumProof_119 (by decide +kernel)

def sum_121 := combineReports sum_117 sum_120
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_121 : ReportFamily HighOK highMeasure 3744 224 sum_121 :=
  ReportFamily.append sumProof_117 sumProof_120 (by decide +kernel)

def sum_122 := combineReports (upperReportField c4000.val) (upperReportField c4032.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_122 : ReportFamily HighOK highMeasure 4000 64 sum_122 :=
  ReportFamily.append s4000 s4032 (by decide +kernel)

def sum_123 := combineReports (upperReportField c3968.val) sum_122
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_123 : ReportFamily HighOK highMeasure 3968 96 sum_123 :=
  ReportFamily.append s3968 sumProof_122 (by decide +kernel)

def sum_124 := combineReports (upperReportField c4064.val) (upperReportField c4096.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_124 : ReportFamily HighOK highMeasure 4064 64 sum_124 :=
  ReportFamily.append s4064 s4096 (by decide +kernel)

def sum_125 := combineReports (upperReportField c4128.val) (upperReportField c4160.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_125 : ReportFamily HighOK highMeasure 4128 64 sum_125 :=
  ReportFamily.append s4128 s4160 (by decide +kernel)

def sum_126 := combineReports sum_124 sum_125
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_126 : ReportFamily HighOK highMeasure 4064 128 sum_126 :=
  ReportFamily.append sumProof_124 sumProof_125 (by decide +kernel)

def sum_127 := combineReports sum_123 sum_126
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_127 : ReportFamily HighOK highMeasure 3968 224 sum_127 :=
  ReportFamily.append sumProof_123 sumProof_126 (by decide +kernel)

def sum_128 := combineReports sum_121 sum_127
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_128 : ReportFamily HighOK highMeasure 3744 448 sum_128 :=
  ReportFamily.append sumProof_121 sumProof_127 (by decide +kernel)

def sum_129 := combineReports (upperReportField c4224.val) (upperReportField c4256.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_129 : ReportFamily HighOK highMeasure 4224 64 sum_129 :=
  ReportFamily.append s4224 s4256 (by decide +kernel)

def sum_130 := combineReports (upperReportField c4192.val) sum_129
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_130 : ReportFamily HighOK highMeasure 4192 96 sum_130 :=
  ReportFamily.append s4192 sumProof_129 (by decide +kernel)

def sum_131 := combineReports (upperReportField c4288.val) (upperReportField c4320.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_131 : ReportFamily HighOK highMeasure 4288 64 sum_131 :=
  ReportFamily.append s4288 s4320 (by decide +kernel)

def sum_132 := combineReports (upperReportField c4352.val) (upperReportField c4384.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_132 : ReportFamily HighOK highMeasure 4352 64 sum_132 :=
  ReportFamily.append s4352 s4384 (by decide +kernel)

def sum_133 := combineReports sum_131 sum_132
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_133 : ReportFamily HighOK highMeasure 4288 128 sum_133 :=
  ReportFamily.append sumProof_131 sumProof_132 (by decide +kernel)

def sum_134 := combineReports sum_130 sum_133
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_134 : ReportFamily HighOK highMeasure 4192 224 sum_134 :=
  ReportFamily.append sumProof_130 sumProof_133 (by decide +kernel)

def sum_135 := combineReports (upperReportField c4416.val) (upperReportField c4448.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_135 : ReportFamily HighOK highMeasure 4416 64 sum_135 :=
  ReportFamily.append s4416 s4448 (by decide +kernel)

def sum_136 := combineReports (upperReportField c4480.val) (upperReportField c4512.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_136 : ReportFamily HighOK highMeasure 4480 64 sum_136 :=
  ReportFamily.append s4480 s4512 (by decide +kernel)

def sum_137 := combineReports sum_135 sum_136
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_137 : ReportFamily HighOK highMeasure 4416 128 sum_137 :=
  ReportFamily.append sumProof_135 sumProof_136 (by decide +kernel)

def sum_138 := combineReports (upperReportField c4544.val) (upperReportField c4576.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_138 : ReportFamily HighOK highMeasure 4544 64 sum_138 :=
  ReportFamily.append s4544 s4576 (by decide +kernel)

def sum_139 := combineReports (upperReportField c4608.val) (upperReportField c4640.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_139 : ReportFamily HighOK highMeasure 4608 64 sum_139 :=
  ReportFamily.append s4608 s4640 (by decide +kernel)

def sum_140 := combineReports sum_138 sum_139
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_140 : ReportFamily HighOK highMeasure 4544 128 sum_140 :=
  ReportFamily.append sumProof_138 sumProof_139 (by decide +kernel)

def sum_141 := combineReports sum_137 sum_140
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_141 : ReportFamily HighOK highMeasure 4416 256 sum_141 :=
  ReportFamily.append sumProof_137 sumProof_140 (by decide +kernel)

def sum_142 := combineReports sum_134 sum_141
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_142 : ReportFamily HighOK highMeasure 4192 480 sum_142 :=
  ReportFamily.append sumProof_134 sumProof_141 (by decide +kernel)

def sum_143 := combineReports sum_128 sum_142
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_143 : ReportFamily HighOK highMeasure 3744 928 sum_143 :=
  ReportFamily.append sumProof_128 sumProof_142 (by decide +kernel)

def sum_144 := combineReports (upperReportField c4704.val) (upperReportField c4736.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_144 : ReportFamily HighOK highMeasure 4704 64 sum_144 :=
  ReportFamily.append s4704 s4736 (by decide +kernel)

def sum_145 := combineReports (upperReportField c4672.val) sum_144
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_145 : ReportFamily HighOK highMeasure 4672 96 sum_145 :=
  ReportFamily.append s4672 sumProof_144 (by decide +kernel)

def sum_146 := combineReports (upperReportField c4768.val) (upperReportField c4800.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_146 : ReportFamily HighOK highMeasure 4768 64 sum_146 :=
  ReportFamily.append s4768 s4800 (by decide +kernel)

def sum_147 := combineReports (upperReportField c4832.val) (upperReportField c4864.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_147 : ReportFamily HighOK highMeasure 4832 64 sum_147 :=
  ReportFamily.append s4832 s4864 (by decide +kernel)

def sum_148 := combineReports sum_146 sum_147
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_148 : ReportFamily HighOK highMeasure 4768 128 sum_148 :=
  ReportFamily.append sumProof_146 sumProof_147 (by decide +kernel)

def sum_149 := combineReports sum_145 sum_148
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_149 : ReportFamily HighOK highMeasure 4672 224 sum_149 :=
  ReportFamily.append sumProof_145 sumProof_148 (by decide +kernel)

def sum_150 := combineReports (upperReportField c4928.val) (upperReportField c4960.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_150 : ReportFamily HighOK highMeasure 4928 64 sum_150 :=
  ReportFamily.append s4928 s4960 (by decide +kernel)

def sum_151 := combineReports (upperReportField c4896.val) sum_150
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_151 : ReportFamily HighOK highMeasure 4896 96 sum_151 :=
  ReportFamily.append s4896 sumProof_150 (by decide +kernel)

def sum_152 := combineReports (upperReportField c4992.val) (upperReportField c5024.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_152 : ReportFamily HighOK highMeasure 4992 64 sum_152 :=
  ReportFamily.append s4992 s5024 (by decide +kernel)

def sum_153 := combineReports (upperReportField c5056.val) (upperReportField c5088.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_153 : ReportFamily HighOK highMeasure 5056 64 sum_153 :=
  ReportFamily.append s5056 s5088 (by decide +kernel)

def sum_154 := combineReports sum_152 sum_153
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_154 : ReportFamily HighOK highMeasure 4992 128 sum_154 :=
  ReportFamily.append sumProof_152 sumProof_153 (by decide +kernel)

def sum_155 := combineReports sum_151 sum_154
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_155 : ReportFamily HighOK highMeasure 4896 224 sum_155 :=
  ReportFamily.append sumProof_151 sumProof_154 (by decide +kernel)

def sum_156 := combineReports sum_149 sum_155
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_156 : ReportFamily HighOK highMeasure 4672 448 sum_156 :=
  ReportFamily.append sumProof_149 sumProof_155 (by decide +kernel)

def sum_157 := combineReports (upperReportField c5152.val) (upperReportField c5184.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_157 : ReportFamily HighOK highMeasure 5152 64 sum_157 :=
  ReportFamily.append s5152 s5184 (by decide +kernel)

def sum_158 := combineReports (upperReportField c5120.val) sum_157
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_158 : ReportFamily HighOK highMeasure 5120 96 sum_158 :=
  ReportFamily.append s5120 sumProof_157 (by decide +kernel)

def sum_159 := combineReports (upperReportField c5216.val) (upperReportField c5248.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_159 : ReportFamily HighOK highMeasure 5216 64 sum_159 :=
  ReportFamily.append s5216 s5248 (by decide +kernel)

def sum_160 := combineReports (upperReportField c5280.val) (upperReportField c5312.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_160 : ReportFamily HighOK highMeasure 5280 64 sum_160 :=
  ReportFamily.append s5280 s5312 (by decide +kernel)

def sum_161 := combineReports sum_159 sum_160
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_161 : ReportFamily HighOK highMeasure 5216 128 sum_161 :=
  ReportFamily.append sumProof_159 sumProof_160 (by decide +kernel)

def sum_162 := combineReports sum_158 sum_161
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_162 : ReportFamily HighOK highMeasure 5120 224 sum_162 :=
  ReportFamily.append sumProof_158 sumProof_161 (by decide +kernel)

def sum_163 := combineReports (upperReportField c5344.val) (upperReportField c5376.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_163 : ReportFamily HighOK highMeasure 5344 64 sum_163 :=
  ReportFamily.append s5344 s5376 (by decide +kernel)

def sum_164 := combineReports (upperReportField c5408.val) (upperReportField c5440.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_164 : ReportFamily HighOK highMeasure 5408 64 sum_164 :=
  ReportFamily.append s5408 s5440 (by decide +kernel)

def sum_165 := combineReports sum_163 sum_164
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_165 : ReportFamily HighOK highMeasure 5344 128 sum_165 :=
  ReportFamily.append sumProof_163 sumProof_164 (by decide +kernel)

def sum_166 := combineReports (upperReportField c5472.val) (upperReportField c5504.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_166 : ReportFamily HighOK highMeasure 5472 64 sum_166 :=
  ReportFamily.append s5472 s5504 (by decide +kernel)

def sum_167 := combineReports (upperReportField c5536.val) (upperReportField c5568.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_167 : ReportFamily HighOK highMeasure 5536 64 sum_167 :=
  ReportFamily.append s5536 s5568 (by decide +kernel)

def sum_168 := combineReports sum_166 sum_167
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_168 : ReportFamily HighOK highMeasure 5472 128 sum_168 :=
  ReportFamily.append sumProof_166 sumProof_167 (by decide +kernel)

def sum_169 := combineReports sum_165 sum_168
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_169 : ReportFamily HighOK highMeasure 5344 256 sum_169 :=
  ReportFamily.append sumProof_165 sumProof_168 (by decide +kernel)

def sum_170 := combineReports sum_162 sum_169
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_170 : ReportFamily HighOK highMeasure 5120 480 sum_170 :=
  ReportFamily.append sumProof_162 sumProof_169 (by decide +kernel)

def sum_171 := combineReports sum_156 sum_170
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_171 : ReportFamily HighOK highMeasure 4672 928 sum_171 :=
  ReportFamily.append sumProof_156 sumProof_170 (by decide +kernel)

def sum_172 := combineReports sum_143 sum_171
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_172 : ReportFamily HighOK highMeasure 3744 1856 sum_172 :=
  ReportFamily.append sumProof_143 sumProof_171 (by decide +kernel)

def sum_173 := combineReports (upperReportField c5632.val) (upperReportField c5664.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_173 : ReportFamily HighOK highMeasure 5632 64 sum_173 :=
  ReportFamily.append s5632 s5664 (by decide +kernel)

def sum_174 := combineReports (upperReportField c5600.val) sum_173
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_174 : ReportFamily HighOK highMeasure 5600 96 sum_174 :=
  ReportFamily.append s5600 sumProof_173 (by decide +kernel)

def sum_175 := combineReports (upperReportField c5696.val) (upperReportField c5728.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_175 : ReportFamily HighOK highMeasure 5696 64 sum_175 :=
  ReportFamily.append s5696 s5728 (by decide +kernel)

def sum_176 := combineReports (upperReportField c5760.val) (upperReportField c5792.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_176 : ReportFamily HighOK highMeasure 5760 64 sum_176 :=
  ReportFamily.append s5760 s5792 (by decide +kernel)

def sum_177 := combineReports sum_175 sum_176
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_177 : ReportFamily HighOK highMeasure 5696 128 sum_177 :=
  ReportFamily.append sumProof_175 sumProof_176 (by decide +kernel)

def sum_178 := combineReports sum_174 sum_177
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_178 : ReportFamily HighOK highMeasure 5600 224 sum_178 :=
  ReportFamily.append sumProof_174 sumProof_177 (by decide +kernel)

def sum_179 := combineReports (upperReportField c5856.val) (upperReportField c5888.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_179 : ReportFamily HighOK highMeasure 5856 64 sum_179 :=
  ReportFamily.append s5856 s5888 (by decide +kernel)

def sum_180 := combineReports (upperReportField c5824.val) sum_179
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_180 : ReportFamily HighOK highMeasure 5824 96 sum_180 :=
  ReportFamily.append s5824 sumProof_179 (by decide +kernel)

def sum_181 := combineReports (upperReportField c5920.val) (upperReportField c5952.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_181 : ReportFamily HighOK highMeasure 5920 64 sum_181 :=
  ReportFamily.append s5920 s5952 (by decide +kernel)

def sum_182 := combineReports (upperReportField c5984.val) (upperReportField c6016.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_182 : ReportFamily HighOK highMeasure 5984 64 sum_182 :=
  ReportFamily.append s5984 s6016 (by decide +kernel)

def sum_183 := combineReports sum_181 sum_182
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_183 : ReportFamily HighOK highMeasure 5920 128 sum_183 :=
  ReportFamily.append sumProof_181 sumProof_182 (by decide +kernel)

def sum_184 := combineReports sum_180 sum_183
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_184 : ReportFamily HighOK highMeasure 5824 224 sum_184 :=
  ReportFamily.append sumProof_180 sumProof_183 (by decide +kernel)

def sum_185 := combineReports sum_178 sum_184
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_185 : ReportFamily HighOK highMeasure 5600 448 sum_185 :=
  ReportFamily.append sumProof_178 sumProof_184 (by decide +kernel)

def sum_186 := combineReports (upperReportField c6080.val) (upperReportField c6112.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_186 : ReportFamily HighOK highMeasure 6080 64 sum_186 :=
  ReportFamily.append s6080 s6112 (by decide +kernel)

def sum_187 := combineReports (upperReportField c6048.val) sum_186
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_187 : ReportFamily HighOK highMeasure 6048 96 sum_187 :=
  ReportFamily.append s6048 sumProof_186 (by decide +kernel)

def sum_188 := combineReports (upperReportField c6144.val) (upperReportField c6176.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_188 : ReportFamily HighOK highMeasure 6144 64 sum_188 :=
  ReportFamily.append s6144 s6176 (by decide +kernel)

def sum_189 := combineReports (upperReportField c6208.val) (upperReportField c6240.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_189 : ReportFamily HighOK highMeasure 6208 64 sum_189 :=
  ReportFamily.append s6208 s6240 (by decide +kernel)

def sum_190 := combineReports sum_188 sum_189
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_190 : ReportFamily HighOK highMeasure 6144 128 sum_190 :=
  ReportFamily.append sumProof_188 sumProof_189 (by decide +kernel)

def sum_191 := combineReports sum_187 sum_190
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_191 : ReportFamily HighOK highMeasure 6048 224 sum_191 :=
  ReportFamily.append sumProof_187 sumProof_190 (by decide +kernel)

def sum_192 := combineReports (upperReportField c6272.val) (upperReportField c6304.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_192 : ReportFamily HighOK highMeasure 6272 64 sum_192 :=
  ReportFamily.append s6272 s6304 (by decide +kernel)

def sum_193 := combineReports (upperReportField c6336.val) (upperReportField c6368.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_193 : ReportFamily HighOK highMeasure 6336 64 sum_193 :=
  ReportFamily.append s6336 s6368 (by decide +kernel)

def sum_194 := combineReports sum_192 sum_193
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_194 : ReportFamily HighOK highMeasure 6272 128 sum_194 :=
  ReportFamily.append sumProof_192 sumProof_193 (by decide +kernel)

def sum_195 := combineReports (upperReportField c6400.val) (upperReportField c6432.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_195 : ReportFamily HighOK highMeasure 6400 64 sum_195 :=
  ReportFamily.append s6400 s6432 (by decide +kernel)

def sum_196 := combineReports (upperReportField c6464.val) (upperReportField c6496.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_196 : ReportFamily HighOK highMeasure 6464 64 sum_196 :=
  ReportFamily.append s6464 s6496 (by decide +kernel)

def sum_197 := combineReports sum_195 sum_196
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_197 : ReportFamily HighOK highMeasure 6400 128 sum_197 :=
  ReportFamily.append sumProof_195 sumProof_196 (by decide +kernel)

def sum_198 := combineReports sum_194 sum_197
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_198 : ReportFamily HighOK highMeasure 6272 256 sum_198 :=
  ReportFamily.append sumProof_194 sumProof_197 (by decide +kernel)

def sum_199 := combineReports sum_191 sum_198
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_199 : ReportFamily HighOK highMeasure 6048 480 sum_199 :=
  ReportFamily.append sumProof_191 sumProof_198 (by decide +kernel)

def sum_200 := combineReports sum_185 sum_199
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_200 : ReportFamily HighOK highMeasure 5600 928 sum_200 :=
  ReportFamily.append sumProof_185 sumProof_199 (by decide +kernel)

def sum_201 := combineReports (upperReportField c6560.val) (upperReportField c6592.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_201 : ReportFamily HighOK highMeasure 6560 64 sum_201 :=
  ReportFamily.append s6560 s6592 (by decide +kernel)

def sum_202 := combineReports (upperReportField c6528.val) sum_201
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_202 : ReportFamily HighOK highMeasure 6528 96 sum_202 :=
  ReportFamily.append s6528 sumProof_201 (by decide +kernel)

def sum_203 := combineReports (upperReportField c6624.val) (upperReportField c6656.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_203 : ReportFamily HighOK highMeasure 6624 64 sum_203 :=
  ReportFamily.append s6624 s6656 (by decide +kernel)

def sum_204 := combineReports (upperReportField c6688.val) (upperReportField c6720.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_204 : ReportFamily HighOK highMeasure 6688 64 sum_204 :=
  ReportFamily.append s6688 s6720 (by decide +kernel)

def sum_205 := combineReports sum_203 sum_204
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_205 : ReportFamily HighOK highMeasure 6624 128 sum_205 :=
  ReportFamily.append sumProof_203 sumProof_204 (by decide +kernel)

def sum_206 := combineReports sum_202 sum_205
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_206 : ReportFamily HighOK highMeasure 6528 224 sum_206 :=
  ReportFamily.append sumProof_202 sumProof_205 (by decide +kernel)

def sum_207 := combineReports (upperReportField c6752.val) (upperReportField c6784.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_207 : ReportFamily HighOK highMeasure 6752 64 sum_207 :=
  ReportFamily.append s6752 s6784 (by decide +kernel)

def sum_208 := combineReports (upperReportField c6816.val) (upperReportField c6848.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_208 : ReportFamily HighOK highMeasure 6816 64 sum_208 :=
  ReportFamily.append s6816 s6848 (by decide +kernel)

def sum_209 := combineReports sum_207 sum_208
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_209 : ReportFamily HighOK highMeasure 6752 128 sum_209 :=
  ReportFamily.append sumProof_207 sumProof_208 (by decide +kernel)

def sum_210 := combineReports (upperReportField c6880.val) (upperReportField c6912.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_210 : ReportFamily HighOK highMeasure 6880 64 sum_210 :=
  ReportFamily.append s6880 s6912 (by decide +kernel)

def sum_211 := combineReports (upperReportField c6944.val) (upperReportField c6976.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_211 : ReportFamily HighOK highMeasure 6944 64 sum_211 :=
  ReportFamily.append s6944 s6976 (by decide +kernel)

def sum_212 := combineReports sum_210 sum_211
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_212 : ReportFamily HighOK highMeasure 6880 128 sum_212 :=
  ReportFamily.append sumProof_210 sumProof_211 (by decide +kernel)

def sum_213 := combineReports sum_209 sum_212
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_213 : ReportFamily HighOK highMeasure 6752 256 sum_213 :=
  ReportFamily.append sumProof_209 sumProof_212 (by decide +kernel)

def sum_214 := combineReports sum_206 sum_213
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_214 : ReportFamily HighOK highMeasure 6528 480 sum_214 :=
  ReportFamily.append sumProof_206 sumProof_213 (by decide +kernel)

def sum_215 := combineReports (upperReportField c7040.val) (upperReportField c7072.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_215 : ReportFamily HighOK highMeasure 7040 64 sum_215 :=
  ReportFamily.append s7040 s7072 (by decide +kernel)

def sum_216 := combineReports (upperReportField c7008.val) sum_215
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_216 : ReportFamily HighOK highMeasure 7008 96 sum_216 :=
  ReportFamily.append s7008 sumProof_215 (by decide +kernel)

def sum_217 := combineReports (upperReportField c7104.val) (upperReportField c7136.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_217 : ReportFamily HighOK highMeasure 7104 64 sum_217 :=
  ReportFamily.append s7104 s7136 (by decide +kernel)

def sum_218 := combineReports (upperReportField c7168.val) (upperReportField c7200.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_218 : ReportFamily HighOK highMeasure 7168 64 sum_218 :=
  ReportFamily.append s7168 s7200 (by decide +kernel)

def sum_219 := combineReports sum_217 sum_218
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_219 : ReportFamily HighOK highMeasure 7104 128 sum_219 :=
  ReportFamily.append sumProof_217 sumProof_218 (by decide +kernel)

def sum_220 := combineReports sum_216 sum_219
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_220 : ReportFamily HighOK highMeasure 7008 224 sum_220 :=
  ReportFamily.append sumProof_216 sumProof_219 (by decide +kernel)

def sum_221 := combineReports (upperReportField c7232.val) (upperReportField c7264.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_221 : ReportFamily HighOK highMeasure 7232 64 sum_221 :=
  ReportFamily.append s7232 s7264 (by decide +kernel)

def sum_222 := combineReports (upperReportField c7296.val) (upperReportField c7328.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_222 : ReportFamily HighOK highMeasure 7296 64 sum_222 :=
  ReportFamily.append s7296 s7328 (by decide +kernel)

def sum_223 := combineReports sum_221 sum_222
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_223 : ReportFamily HighOK highMeasure 7232 128 sum_223 :=
  ReportFamily.append sumProof_221 sumProof_222 (by decide +kernel)

def sum_224 := combineReports (upperReportField c7360.val) (upperReportField c7392.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_224 : ReportFamily HighOK highMeasure 7360 64 sum_224 :=
  ReportFamily.append s7360 s7392 (by decide +kernel)

def sum_225 := combineReports (upperReportField c7424.val) (upperReportField c7456.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_225 : ReportFamily HighOK highMeasure 7424 64 sum_225 :=
  ReportFamily.append s7424 s7456 (by decide +kernel)

def sum_226 := combineReports sum_224 sum_225
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_226 : ReportFamily HighOK highMeasure 7360 128 sum_226 :=
  ReportFamily.append sumProof_224 sumProof_225 (by decide +kernel)

def sum_227 := combineReports sum_223 sum_226
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_227 : ReportFamily HighOK highMeasure 7232 256 sum_227 :=
  ReportFamily.append sumProof_223 sumProof_226 (by decide +kernel)

def sum_228 := combineReports sum_220 sum_227
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_228 : ReportFamily HighOK highMeasure 7008 480 sum_228 :=
  ReportFamily.append sumProof_220 sumProof_227 (by decide +kernel)

def sum_229 := combineReports sum_214 sum_228
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_229 : ReportFamily HighOK highMeasure 6528 960 sum_229 :=
  ReportFamily.append sumProof_214 sumProof_228 (by decide +kernel)

def sum_230 := combineReports sum_200 sum_229
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_230 : ReportFamily HighOK highMeasure 5600 1888 sum_230 :=
  ReportFamily.append sumProof_200 sumProof_229 (by decide +kernel)

def sum_231 := combineReports sum_172 sum_230
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_231 : ReportFamily HighOK highMeasure 3744 3744 sum_231 :=
  ReportFamily.append sumProof_172 sumProof_230 (by decide +kernel)

def sum_232 := combineReports sum_115 sum_231
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_232 : ReportFamily HighOK highMeasure 0 7488 sum_232 :=
  ReportFamily.append sumProof_115 sumProof_231 (by decide +kernel)

def sum_233 := combineReports (upperReportField c7520.val) (upperReportField c7552.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_233 : ReportFamily HighOK highMeasure 7520 64 sum_233 :=
  ReportFamily.append s7520 s7552 (by decide +kernel)

def sum_234 := combineReports (upperReportField c7488.val) sum_233
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_234 : ReportFamily HighOK highMeasure 7488 96 sum_234 :=
  ReportFamily.append s7488 sumProof_233 (by decide +kernel)

def sum_235 := combineReports (upperReportField c7584.val) (upperReportField c7616.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_235 : ReportFamily HighOK highMeasure 7584 64 sum_235 :=
  ReportFamily.append s7584 s7616 (by decide +kernel)

def sum_236 := combineReports (upperReportField c7648.val) (upperReportField c7680.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_236 : ReportFamily HighOK highMeasure 7648 64 sum_236 :=
  ReportFamily.append s7648 s7680 (by decide +kernel)

def sum_237 := combineReports sum_235 sum_236
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_237 : ReportFamily HighOK highMeasure 7584 128 sum_237 :=
  ReportFamily.append sumProof_235 sumProof_236 (by decide +kernel)

def sum_238 := combineReports sum_234 sum_237
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_238 : ReportFamily HighOK highMeasure 7488 224 sum_238 :=
  ReportFamily.append sumProof_234 sumProof_237 (by decide +kernel)

def sum_239 := combineReports (upperReportField c7744.val) (upperReportField c7776.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_239 : ReportFamily HighOK highMeasure 7744 64 sum_239 :=
  ReportFamily.append s7744 s7776 (by decide +kernel)

def sum_240 := combineReports (upperReportField c7712.val) sum_239
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_240 : ReportFamily HighOK highMeasure 7712 96 sum_240 :=
  ReportFamily.append s7712 sumProof_239 (by decide +kernel)

def sum_241 := combineReports (upperReportField c7808.val) (upperReportField c7840.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_241 : ReportFamily HighOK highMeasure 7808 64 sum_241 :=
  ReportFamily.append s7808 s7840 (by decide +kernel)

def sum_242 := combineReports (upperReportField c7872.val) (upperReportField c7904.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_242 : ReportFamily HighOK highMeasure 7872 64 sum_242 :=
  ReportFamily.append s7872 s7904 (by decide +kernel)

def sum_243 := combineReports sum_241 sum_242
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_243 : ReportFamily HighOK highMeasure 7808 128 sum_243 :=
  ReportFamily.append sumProof_241 sumProof_242 (by decide +kernel)

def sum_244 := combineReports sum_240 sum_243
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_244 : ReportFamily HighOK highMeasure 7712 224 sum_244 :=
  ReportFamily.append sumProof_240 sumProof_243 (by decide +kernel)

def sum_245 := combineReports sum_238 sum_244
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_245 : ReportFamily HighOK highMeasure 7488 448 sum_245 :=
  ReportFamily.append sumProof_238 sumProof_244 (by decide +kernel)

def sum_246 := combineReports (upperReportField c7968.val) (upperReportField c8000.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_246 : ReportFamily HighOK highMeasure 7968 64 sum_246 :=
  ReportFamily.append s7968 s8000 (by decide +kernel)

def sum_247 := combineReports (upperReportField c7936.val) sum_246
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_247 : ReportFamily HighOK highMeasure 7936 96 sum_247 :=
  ReportFamily.append s7936 sumProof_246 (by decide +kernel)

def sum_248 := combineReports (upperReportField c8032.val) (upperReportField c8064.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_248 : ReportFamily HighOK highMeasure 8032 64 sum_248 :=
  ReportFamily.append s8032 s8064 (by decide +kernel)

def sum_249 := combineReports (upperReportField c8096.val) (upperReportField c8128.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_249 : ReportFamily HighOK highMeasure 8096 64 sum_249 :=
  ReportFamily.append s8096 s8128 (by decide +kernel)

def sum_250 := combineReports sum_248 sum_249
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_250 : ReportFamily HighOK highMeasure 8032 128 sum_250 :=
  ReportFamily.append sumProof_248 sumProof_249 (by decide +kernel)

def sum_251 := combineReports sum_247 sum_250
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_251 : ReportFamily HighOK highMeasure 7936 224 sum_251 :=
  ReportFamily.append sumProof_247 sumProof_250 (by decide +kernel)

def sum_252 := combineReports (upperReportField c8160.val) (upperReportField c8192.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_252 : ReportFamily HighOK highMeasure 8160 64 sum_252 :=
  ReportFamily.append s8160 s8192 (by decide +kernel)

def sum_253 := combineReports (upperReportField c8224.val) (upperReportField c8256.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_253 : ReportFamily HighOK highMeasure 8224 64 sum_253 :=
  ReportFamily.append s8224 s8256 (by decide +kernel)

def sum_254 := combineReports sum_252 sum_253
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_254 : ReportFamily HighOK highMeasure 8160 128 sum_254 :=
  ReportFamily.append sumProof_252 sumProof_253 (by decide +kernel)

def sum_255 := combineReports (upperReportField c8288.val) (upperReportField c8320.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_255 : ReportFamily HighOK highMeasure 8288 64 sum_255 :=
  ReportFamily.append s8288 s8320 (by decide +kernel)

def sum_256 := combineReports (upperReportField c8352.val) (upperReportField c8384.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_256 : ReportFamily HighOK highMeasure 8352 64 sum_256 :=
  ReportFamily.append s8352 s8384 (by decide +kernel)

def sum_257 := combineReports sum_255 sum_256
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_257 : ReportFamily HighOK highMeasure 8288 128 sum_257 :=
  ReportFamily.append sumProof_255 sumProof_256 (by decide +kernel)

def sum_258 := combineReports sum_254 sum_257
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_258 : ReportFamily HighOK highMeasure 8160 256 sum_258 :=
  ReportFamily.append sumProof_254 sumProof_257 (by decide +kernel)

def sum_259 := combineReports sum_251 sum_258
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_259 : ReportFamily HighOK highMeasure 7936 480 sum_259 :=
  ReportFamily.append sumProof_251 sumProof_258 (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.UpperRows
end

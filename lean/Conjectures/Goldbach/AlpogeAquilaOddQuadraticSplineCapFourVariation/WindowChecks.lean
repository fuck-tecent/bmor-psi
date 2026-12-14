import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.WindowBlocks

namespace AquilaSpline
namespace KernelCert

set_option maxRecDepth 32768 in
theorem windowProof0_0 : validRange (windowBlockTest 0) 0 2 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof0_2 : validRange (windowBlockTest 0) 2 4 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof0_4 : validRange (windowBlockTest 0) 4 6 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof0_6 : validRange (windowBlockTest 0) 6 8 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof0_8 : validRange (windowBlockTest 0) 8 10 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof0_10 : validRange (windowBlockTest 0) 10 12 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof0_12 : validRange (windowBlockTest 0) 12 14 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof0_14 : validRange (windowBlockTest 0) 14 16 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof0_16 : validRange (windowBlockTest 0) 16 18 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof0_18 : validRange (windowBlockTest 0) 18 20 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof0_20 : validRange (windowBlockTest 0) 20 22 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof0_22 : validRange (windowBlockTest 0) 22 24 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof0_24 : validRange (windowBlockTest 0) 24 26 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof0_26 : validRange (windowBlockTest 0) 26 28 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof0_28 : validRange (windowBlockTest 0) 28 30 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof0_30 : validRange (windowBlockTest 0) 30 32 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof0_32 : validRange (windowBlockTest 0) 32 34 := by
  apply validRange_list
  decide +kernel

theorem windowProof0 : validRange (windowBlockTest 0) 0 34 :=
  (validRange_join (validRange_join (validRange_join (validRange_join (validRange_join windowProof0_0 windowProof0_2) (validRange_join windowProof0_4 windowProof0_6)) (validRange_join (validRange_join windowProof0_8 windowProof0_10) (validRange_join windowProof0_12 windowProof0_14))) (validRange_join (validRange_join (validRange_join windowProof0_16 windowProof0_18) (validRange_join windowProof0_20 windowProof0_22)) (validRange_join (validRange_join windowProof0_24 windowProof0_26) (validRange_join windowProof0_28 windowProof0_30)))) windowProof0_32)

set_option maxRecDepth 32768 in
theorem windowProof1_0 : validRange (windowBlockTest 1) 0 2 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof1_2 : validRange (windowBlockTest 1) 2 4 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof1_4 : validRange (windowBlockTest 1) 4 6 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof1_6 : validRange (windowBlockTest 1) 6 8 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof1_8 : validRange (windowBlockTest 1) 8 10 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof1_10 : validRange (windowBlockTest 1) 10 12 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof1_12 : validRange (windowBlockTest 1) 12 14 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof1_14 : validRange (windowBlockTest 1) 14 16 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof1_16 : validRange (windowBlockTest 1) 16 18 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof1_18 : validRange (windowBlockTest 1) 18 20 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof1_20 : validRange (windowBlockTest 1) 20 22 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof1_22 : validRange (windowBlockTest 1) 22 24 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof1_24 : validRange (windowBlockTest 1) 24 26 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof1_26 : validRange (windowBlockTest 1) 26 28 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof1_28 : validRange (windowBlockTest 1) 28 30 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof1_30 : validRange (windowBlockTest 1) 30 32 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof1_32 : validRange (windowBlockTest 1) 32 34 := by
  apply validRange_list
  decide +kernel

theorem windowProof1 : validRange (windowBlockTest 1) 0 34 :=
  (validRange_join (validRange_join (validRange_join (validRange_join (validRange_join windowProof1_0 windowProof1_2) (validRange_join windowProof1_4 windowProof1_6)) (validRange_join (validRange_join windowProof1_8 windowProof1_10) (validRange_join windowProof1_12 windowProof1_14))) (validRange_join (validRange_join (validRange_join windowProof1_16 windowProof1_18) (validRange_join windowProof1_20 windowProof1_22)) (validRange_join (validRange_join windowProof1_24 windowProof1_26) (validRange_join windowProof1_28 windowProof1_30)))) windowProof1_32)

set_option maxRecDepth 32768 in
theorem windowProof2_0 : validRange (windowBlockTest 2) 0 2 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof2_2 : validRange (windowBlockTest 2) 2 4 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof2_4 : validRange (windowBlockTest 2) 4 6 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof2_6 : validRange (windowBlockTest 2) 6 8 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof2_8 : validRange (windowBlockTest 2) 8 10 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof2_10 : validRange (windowBlockTest 2) 10 12 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof2_12 : validRange (windowBlockTest 2) 12 14 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof2_14 : validRange (windowBlockTest 2) 14 16 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof2_16 : validRange (windowBlockTest 2) 16 18 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof2_18 : validRange (windowBlockTest 2) 18 20 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof2_20 : validRange (windowBlockTest 2) 20 22 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof2_22 : validRange (windowBlockTest 2) 22 24 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof2_24 : validRange (windowBlockTest 2) 24 26 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof2_26 : validRange (windowBlockTest 2) 26 28 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof2_28 : validRange (windowBlockTest 2) 28 30 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof2_30 : validRange (windowBlockTest 2) 30 32 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof2_32 : validRange (windowBlockTest 2) 32 34 := by
  apply validRange_list
  decide +kernel

theorem windowProof2 : validRange (windowBlockTest 2) 0 34 :=
  (validRange_join (validRange_join (validRange_join (validRange_join (validRange_join windowProof2_0 windowProof2_2) (validRange_join windowProof2_4 windowProof2_6)) (validRange_join (validRange_join windowProof2_8 windowProof2_10) (validRange_join windowProof2_12 windowProof2_14))) (validRange_join (validRange_join (validRange_join windowProof2_16 windowProof2_18) (validRange_join windowProof2_20 windowProof2_22)) (validRange_join (validRange_join windowProof2_24 windowProof2_26) (validRange_join windowProof2_28 windowProof2_30)))) windowProof2_32)

set_option maxRecDepth 32768 in
theorem windowProof3_0 : validRange (windowBlockTest 3) 0 2 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof3_2 : validRange (windowBlockTest 3) 2 4 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof3_4 : validRange (windowBlockTest 3) 4 6 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof3_6 : validRange (windowBlockTest 3) 6 8 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof3_8 : validRange (windowBlockTest 3) 8 10 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof3_10 : validRange (windowBlockTest 3) 10 12 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof3_12 : validRange (windowBlockTest 3) 12 14 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof3_14 : validRange (windowBlockTest 3) 14 16 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof3_16 : validRange (windowBlockTest 3) 16 18 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof3_18 : validRange (windowBlockTest 3) 18 20 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof3_20 : validRange (windowBlockTest 3) 20 22 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof3_22 : validRange (windowBlockTest 3) 22 24 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof3_24 : validRange (windowBlockTest 3) 24 26 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof3_26 : validRange (windowBlockTest 3) 26 28 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof3_28 : validRange (windowBlockTest 3) 28 30 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof3_30 : validRange (windowBlockTest 3) 30 32 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof3_32 : validRange (windowBlockTest 3) 32 34 := by
  apply validRange_list
  decide +kernel

theorem windowProof3 : validRange (windowBlockTest 3) 0 34 :=
  (validRange_join (validRange_join (validRange_join (validRange_join (validRange_join windowProof3_0 windowProof3_2) (validRange_join windowProof3_4 windowProof3_6)) (validRange_join (validRange_join windowProof3_8 windowProof3_10) (validRange_join windowProof3_12 windowProof3_14))) (validRange_join (validRange_join (validRange_join windowProof3_16 windowProof3_18) (validRange_join windowProof3_20 windowProof3_22)) (validRange_join (validRange_join windowProof3_24 windowProof3_26) (validRange_join windowProof3_28 windowProof3_30)))) windowProof3_32)

set_option maxRecDepth 32768 in
theorem windowProof4_0 : validRange (windowBlockTest 4) 0 2 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof4_2 : validRange (windowBlockTest 4) 2 4 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof4_4 : validRange (windowBlockTest 4) 4 6 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof4_6 : validRange (windowBlockTest 4) 6 8 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof4_8 : validRange (windowBlockTest 4) 8 10 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof4_10 : validRange (windowBlockTest 4) 10 12 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof4_12 : validRange (windowBlockTest 4) 12 14 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof4_14 : validRange (windowBlockTest 4) 14 16 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof4_16 : validRange (windowBlockTest 4) 16 18 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof4_18 : validRange (windowBlockTest 4) 18 20 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof4_20 : validRange (windowBlockTest 4) 20 22 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof4_22 : validRange (windowBlockTest 4) 22 24 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof4_24 : validRange (windowBlockTest 4) 24 26 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof4_26 : validRange (windowBlockTest 4) 26 28 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof4_28 : validRange (windowBlockTest 4) 28 30 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof4_30 : validRange (windowBlockTest 4) 30 32 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof4_32 : validRange (windowBlockTest 4) 32 34 := by
  apply validRange_list
  decide +kernel

theorem windowProof4 : validRange (windowBlockTest 4) 0 34 :=
  (validRange_join (validRange_join (validRange_join (validRange_join (validRange_join windowProof4_0 windowProof4_2) (validRange_join windowProof4_4 windowProof4_6)) (validRange_join (validRange_join windowProof4_8 windowProof4_10) (validRange_join windowProof4_12 windowProof4_14))) (validRange_join (validRange_join (validRange_join windowProof4_16 windowProof4_18) (validRange_join windowProof4_20 windowProof4_22)) (validRange_join (validRange_join windowProof4_24 windowProof4_26) (validRange_join windowProof4_28 windowProof4_30)))) windowProof4_32)

set_option maxRecDepth 32768 in
theorem windowProof5_0 : validRange (windowBlockTest 5) 0 2 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof5_2 : validRange (windowBlockTest 5) 2 4 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof5_4 : validRange (windowBlockTest 5) 4 6 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof5_6 : validRange (windowBlockTest 5) 6 8 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof5_8 : validRange (windowBlockTest 5) 8 10 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof5_10 : validRange (windowBlockTest 5) 10 12 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof5_12 : validRange (windowBlockTest 5) 12 14 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof5_14 : validRange (windowBlockTest 5) 14 16 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof5_16 : validRange (windowBlockTest 5) 16 18 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof5_18 : validRange (windowBlockTest 5) 18 20 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof5_20 : validRange (windowBlockTest 5) 20 22 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof5_22 : validRange (windowBlockTest 5) 22 24 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof5_24 : validRange (windowBlockTest 5) 24 26 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof5_26 : validRange (windowBlockTest 5) 26 28 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof5_28 : validRange (windowBlockTest 5) 28 30 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof5_30 : validRange (windowBlockTest 5) 30 32 := by
  apply validRange_list
  decide +kernel

set_option maxRecDepth 32768 in
theorem windowProof5_32 : validRange (windowBlockTest 5) 32 34 := by
  apply validRange_list
  decide +kernel

theorem windowProof5 : validRange (windowBlockTest 5) 0 34 :=
  (validRange_join (validRange_join (validRange_join (validRange_join (validRange_join windowProof5_0 windowProof5_2) (validRange_join windowProof5_4 windowProof5_6)) (validRange_join (validRange_join windowProof5_8 windowProof5_10) (validRange_join windowProof5_12 windowProof5_14))) (validRange_join (validRange_join (validRange_join windowProof5_16 windowProof5_18) (validRange_join windowProof5_20 windowProof5_22)) (validRange_join (validRange_join windowProof5_24 windowProof5_26) (validRange_join windowProof5_28 windowProof5_30)))) windowProof5_32)

theorem windowProof {p k : ℕ} (hp : p < 6) (hk : k < 34) : windowBlockTest p k = true := by
  interval_cases p
  · exact windowProof0 k (by omega) hk
  · exact windowProof1 k (by omega) hk
  · exact windowProof2 k (by omega) hk
  · exact windowProof3 k (by omega) hk
  · exact windowProof4 k (by omega) hk
  · exact windowProof5 k (by omega) hk

end KernelCert
end AquilaSpline

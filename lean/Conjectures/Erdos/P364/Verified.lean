import Conjectures.Erdos.P364.Join0
import Conjectures.Erdos.P364.Join1
import Conjectures.Erdos.P364.Join2
import Conjectures.Erdos.P364.Join3

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, check the EMW lattice enumeration by kernel reduction.
-/

namespace BealWork.Packed

theorem all0 : Vertical false 1 46 :=
  (Vertical.join (Vertical.join (Vertical.join (Vertical.join (Vertical.join vert0_1 vert0_2) (Vertical.join vert0_3 (Vertical.join vert0_4 vert0_5))) (Vertical.join (Vertical.join vert0_6 (Vertical.join vert0_7 vert0_8)) (Vertical.join vert0_9 (Vertical.join vert0_10 vert0_11)))) (Vertical.join (Vertical.join (Vertical.join vert0_12 vert0_13) (Vertical.join vert0_14 (Vertical.join vert0_15 vert0_16))) (Vertical.join (Vertical.join vert0_17 (Vertical.join vert0_18 vert0_19)) (Vertical.join vert0_20 (Vertical.join vert0_21 vert0_22))))) (Vertical.join (Vertical.join (Vertical.join (Vertical.join vert0_23 vert0_24) (Vertical.join vert0_25 (Vertical.join vert0_26 vert0_27))) (Vertical.join (Vertical.join vert0_28 (Vertical.join vert0_29 vert0_30)) (Vertical.join vert0_31 (Vertical.join vert0_32 vert0_33)))) (Vertical.join (Vertical.join (Vertical.join vert0_34 (Vertical.join vert0_35 vert0_36)) (Vertical.join vert0_37 (Vertical.join vert0_38 vert0_39))) (Vertical.join (Vertical.join vert0_40 (Vertical.join vert0_41 vert0_42)) (Vertical.join vert0_43 (Vertical.join vert0_44 vert0_45))))))

theorem all1 : Vertical true 1 46 :=
  (Vertical.join (Vertical.join (Vertical.join (Vertical.join (Vertical.join vert1_1 vert1_2) (Vertical.join vert1_3 (Vertical.join vert1_4 vert1_5))) (Vertical.join (Vertical.join vert1_6 (Vertical.join vert1_7 vert1_8)) (Vertical.join vert1_9 (Vertical.join vert1_10 vert1_11)))) (Vertical.join (Vertical.join (Vertical.join vert1_12 vert1_13) (Vertical.join vert1_14 (Vertical.join vert1_15 vert1_16))) (Vertical.join (Vertical.join vert1_17 (Vertical.join vert1_18 vert1_19)) (Vertical.join vert1_20 (Vertical.join vert1_21 vert1_22))))) (Vertical.join (Vertical.join (Vertical.join (Vertical.join vert1_23 vert1_24) (Vertical.join vert1_25 (Vertical.join vert1_26 vert1_27))) (Vertical.join (Vertical.join vert1_28 (Vertical.join vert1_29 vert1_30)) (Vertical.join vert1_31 (Vertical.join vert1_32 vert1_33)))) (Vertical.join (Vertical.join (Vertical.join vert1_34 (Vertical.join vert1_35 vert1_36)) (Vertical.join vert1_37 (Vertical.join vert1_38 vert1_39))) (Vertical.join (Vertical.join vert1_40 (Vertical.join vert1_41 vert1_42)) (Vertical.join vert1_43 (Vertical.join vert1_44 vert1_45))))))

theorem verified : Table 1536 := tables all0 all1

end BealWork.Packed

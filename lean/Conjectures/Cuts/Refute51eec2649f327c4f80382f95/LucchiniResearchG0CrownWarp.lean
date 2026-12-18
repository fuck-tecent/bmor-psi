import Conjectures.Cuts.Refute51eec2649f327c4f80382f95.LucchiniResearchG0CrownWarpSteps0
import Conjectures.Cuts.Refute51eec2649f327c4f80382f95.LucchiniResearchG0CrownWarpSteps1
-- 来源 https://github.com/porarrirr/lucchini-20-49 ，Apache-2.0，许可随交付附带。
namespace Lucchini.G0CrownWarp
open G0CertificateLanes G0RowWarp
def program (i : Fin 26) : List Stage := match i.val with
  | 0 => [step_6_0,step_0_0]
  | 1 => [step_5_8,step_4_7,step_5_8,step_7_6,step_5_8,step_4_7,step_6_5,step_4_7,step_1_4,step_0_3,step_1_4,step_3_2,step_1_4,step_0_3,step_2_1,step_0_3]
  | 2 => [step_5_8,step_4_8,step_5_7,step_5_8,step_7_6,step_5_8,step_4_7,step_6_5,step_4_7,step_1_4,step_0_4,step_1_3,step_1_4,step_3_2,step_1_4,step_0_3,step_2_1,step_0_3]
  | 3 => [step_5_8,step_4_7,step_7_6,step_6_5,step_1_4,step_0_3,step_3_2,step_2_1]
  | 4 => [step_6_8,step_5_8,step_7_7,step_5_7,step_4_7,step_7_6,step_6_6,step_4_6,step_6_5,step_4_6,step_5_5,step_4_6,step_2_4,step_1_4,step_3_3,step_1_3,step_0_3,step_3_2,step_2_2,step_0_2,step_2_1,step_0_2,step_1_1,step_0_2]
  | 5 => [step_0_0]
  | 6 => [step_4_0]
  | 7 => [step_4_0,step_0_0]
  | 8 => [step_4_0,step_1_0]
  | 9 => [step_4_0,step_1_0,step_0_0]
  | 10 => [step_5_8,step_7_6,step_5_8,step_4_7,step_6_5,step_4_7,step_1_4,step_3_2,step_1_4,step_0_3,step_2_1,step_0_3]
  | 11 => [step_5_8,step_7_6,step_5_8,step_4_7,step_6_5,step_4_7,step_1_4,step_3_2,step_1_4,step_0_3,step_2_1,step_0_3,step_0_0]
  | 12 => [step_5_8,step_7_6,step_5_8,step_4_7,step_6_5,step_4_7,step_1_4,step_3_2,step_1_4,step_0_3,step_2_1,step_0_3,step_1_0]
  | 13 => [step_5_8,step_7_6,step_5_8,step_4_7,step_6_5,step_4_7,step_1_4,step_3_2,step_1_4,step_0_3,step_2_1,step_0_3,step_1_0,step_0_0]
  | 14 => [step_5_8,step_7_6,step_5_8,step_4_7,step_6_5,step_4_7,step_1_4,step_3_2,step_1_4,step_0_3,step_2_1,step_0_3,step_4_0]
  | 15 => [step_5_8,step_7_6,step_5_8,step_4_7,step_6_5,step_4_7,step_1_4,step_3_2,step_1_4,step_0_3,step_2_1,step_0_3,step_4_0,step_0_0]
  | 16 => [step_5_8,step_7_6,step_5_8,step_4_7,step_6_5,step_4_7,step_1_4,step_3_2,step_1_4,step_0_3,step_2_1,step_0_3,step_4_0,step_1_0]
  | 17 => [step_5_8,step_7_6,step_5_8,step_4_7,step_6_5,step_4_7,step_1_4,step_3_2,step_1_4,step_0_3,step_2_1,step_0_3,step_4_0,step_1_0,step_0_0]
  | 18 => [step_5_8,step_7_6,step_5_8,step_4_7,step_6_5,step_4_7,step_1_4,step_3_2,step_1_4,step_0_3,step_2_1,step_0_3,step_5_0]
  | 19 => [step_5_8,step_7_6,step_5_8,step_4_7,step_6_5,step_4_7,step_1_4,step_3_2,step_1_4,step_0_3,step_2_1,step_0_3,step_5_0,step_0_0]
  | 20 => [step_5_8,step_7_6,step_5_8,step_4_7,step_6_5,step_4_7,step_1_4,step_3_2,step_1_4,step_0_3,step_2_1,step_0_3,step_5_0,step_1_0]
  | 21 => [step_5_8,step_7_6,step_5_8,step_4_7,step_6_5,step_4_7,step_1_4,step_3_2,step_1_4,step_0_3,step_2_1,step_0_3,step_5_0,step_1_0,step_0_0]
  | 22 => [step_5_8,step_7_6,step_5_8,step_4_7,step_6_5,step_4_7,step_1_4,step_3_2,step_1_4,step_0_3,step_2_1,step_0_3,step_5_0,step_4_0]
  | 23 => [step_5_8,step_7_6,step_5_8,step_4_7,step_6_5,step_4_7,step_1_4,step_3_2,step_1_4,step_0_3,step_2_1,step_0_3,step_5_0,step_4_0,step_0_0]
  | 24 => [step_5_8,step_7_6,step_5_8,step_4_7,step_6_5,step_4_7,step_1_4,step_3_2,step_1_4,step_0_3,step_2_1,step_0_3,step_5_0,step_4_0,step_1_0]
  | 25 => [step_5_8,step_7_6,step_5_8,step_4_7,step_6_5,step_4_7,step_1_4,step_3_2,step_1_4,step_0_3,step_2_1,step_0_3,step_5_0,step_4_0,step_1_0,step_0_0]
  | _ => []
end Lucchini.G0CrownWarp

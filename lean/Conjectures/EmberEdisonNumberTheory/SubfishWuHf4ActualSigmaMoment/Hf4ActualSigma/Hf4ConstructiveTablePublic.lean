import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.Hf4ConstructiveTableChecks
import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.Hf4ConstructiveTableSoundness

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
Based on subfish-zhou/goldbach-lean, including the Wu Hf4 constructive certificate candidate.
Adapted for Goldbach Proofs.
-/

/-! Public forty-cell mass bounds with the original written headers. -/
noncomputable section

namespace WuHf4Actual.Panel0

theorem mass_bounds : ((17511388157/6000000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass 1 (21/20) ∧
    WuHf4Actual.endpointCellMass 1 (21/20) ≤ (21990320141/6000000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨0, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨0, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel0

namespace WuHf4Actual.Panel1

theorem mass_bounds : ((42735154237/2000000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (21/20) (11/10) ∧
    WuHf4Actual.endpointCellMass (21/20) (11/10) ≤ (44167542079/2000000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨1, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨1, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel1

namespace WuHf4Actual.Panel2

theorem mass_bounds : ((54983970103/1000000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (11/10) (23/20) ∧
    WuHf4Actual.endpointCellMass (11/10) (23/20) ≤ (27828694777/500000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨2, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨2, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel2

namespace WuHf4Actual.Panel3

theorem mass_bounds : ((75615759727/750000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (23/20) (6/5) ∧
    WuHf4Actual.endpointCellMass (23/20) (6/5) ≤ (304339421431/3000000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨3, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨3, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel3

namespace WuHf4Actual.Panel4

theorem mass_bounds : ((234731806523/1500000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (6/5) (5/4) ∧
    WuHf4Actual.endpointCellMass (6/5) (5/4) ≤ (117798272821/750000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨4, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨4, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel4

namespace WuHf4Actual.Panel5

theorem mass_bounds : ((1320201268963/6000000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (5/4) (13/10) ∧
    WuHf4Actual.endpointCellMass (5/4) (13/10) ≤ (1323374584873/6000000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨5, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨5, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel5

namespace WuHf4Actual.Panel6

theorem mass_bounds : ((869573851603/3000000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (13/10) (27/20) ∧
    WuHf4Actual.endpointCellMass (13/10) (27/20) ≤ (435512932469/1500000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨6, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨6, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel6

namespace WuHf4Actual.Panel7

theorem mass_bounds : ((1093929758717/3000000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (27/20) (7/5) ∧
    WuHf4Actual.endpointCellMass (27/20) (7/5) ≤ (1095256637681/3000000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨7, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨7, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel7

namespace WuHf4Actual.Panel8

theorem mass_bounds : ((2659799257229/6000000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (7/5) (29/20) ∧
    WuHf4Actual.endpointCellMass (7/5) (29/20) ≤ (106488928679/240000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨8, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨8, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel8

namespace WuHf4Actual.Panel9

theorem mass_bounds : ((314954555417/600000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (29/20) (3/2) ∧
    WuHf4Actual.endpointCellMass (29/20) (3/2) ≤ (787939918763/1500000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨9, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨9, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel9

namespace WuHf4Actual.Panel10

theorem mass_bounds : ((1217530203413/2000000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (3/2) (31/20) ∧
    WuHf4Actual.endpointCellMass (3/2) (31/20) ≤ (1218204654199/2000000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨10, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨10, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel10

namespace WuHf4Actual.Panel11

theorem mass_bounds : ((4165178758679/6000000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (31/20) (8/5) ∧
    WuHf4Actual.endpointCellMass (31/20) (8/5) ≤ (4167029268029/6000000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨11, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨11, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel11

namespace WuHf4Actual.Panel12

theorem mass_bounds : ((4684176470717/6000000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (8/5) (33/20) ∧
    WuHf4Actual.endpointCellMass (8/5) (33/20) ≤ (937174127203/1200000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨12, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨12, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel12

namespace WuHf4Actual.Panel13

theorem mass_bounds : ((5206966839587/6000000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (33/20) (17/10) ∧
    WuHf4Actual.endpointCellMass (33/20) (17/10) ≤ (1041703925701/1200000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨13, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨13, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel13

namespace WuHf4Actual.Panel14

theorem mass_bounds : ((5731363703357/6000000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (17/10) (7/4) ∧
    WuHf4Actual.endpointCellMass (17/10) (7/4) ≤ (5732788793351/6000000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨14, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨14, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel14

namespace WuHf4Actual.Panel15

theorem mass_bounds : ((6255541384729/6000000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (7/4) (9/5) ∧
    WuHf4Actual.endpointCellMass (7/4) (9/5) ≤ (6256850842267/6000000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨15, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨15, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel15

namespace WuHf4Actual.Panel16

theorem mass_bounds : ((564831380779/500000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (9/5) (37/20) ∧
    WuHf4Actual.endpointCellMass (9/5) (37/20) ≤ (564931775211/500000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨16, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨16, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel16

namespace WuHf4Actual.Panel17

theorem mass_bounds : ((3648700217911/3000000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (37/20) (19/10) ∧
    WuHf4Actual.endpointCellMass (37/20) (19/10) ≤ (3649255214407/3000000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨17, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨17, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel17

namespace WuHf4Actual.Panel18

theorem mass_bounds : ((976594892569/750000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (19/10) (39/20) ∧
    WuHf4Actual.endpointCellMass (19/10) (39/20) ≤ (3906891603151/3000000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨18, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨18, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel18

namespace WuHf4Actual.Panel19

theorem mass_bounds : ((4161590251993/3000000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (39/20) 2 ∧
    WuHf4Actual.endpointCellMass (39/20) 2 ≤ (4162063361221/3000000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨19, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨19, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel19

namespace WuHf4Actual.Panel20

theorem mass_bounds : ((8827946374543/6000000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass 2 (41/20) ∧
    WuHf4Actual.endpointCellMass 2 (41/20) ≤ (8828821822639/6000000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨20, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨20, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel20

namespace WuHf4Actual.Panel21

theorem mass_bounds : ((777205780931/500000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (41/20) (21/10) ∧
    WuHf4Actual.endpointCellMass (41/20) (21/10) ≤ (194318339979/125000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨21, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨21, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel21

namespace WuHf4Actual.Panel22

theorem mass_bounds : ((654551533467/400000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (21/10) (43/20) ∧
    WuHf4Actual.endpointCellMass (21/10) (43/20) ≤ (3273008426327/2000000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨22, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨22, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel22

namespace WuHf4Actual.Panel23

theorem mass_bounds : ((10302975706067/6000000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (43/20) (11/5) ∧
    WuHf4Actual.endpointCellMass (43/20) (11/5) ≤ (10303674263243/6000000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨23, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨23, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel23

namespace WuHf4Actual.Panel24

theorem mass_bounds : ((1796712675513/1000000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (11/5) (9/4) ∧
    WuHf4Actual.endpointCellMass (11/5) (9/4) ≤ (449205237451/250000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨24, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨24, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel24

namespace WuHf4Actual.Panel25

theorem mass_bounds : ((2812485416669/1500000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (9/4) (23/10) ∧
    WuHf4Actual.endpointCellMass (9/4) (23/10) ≤ (1125054642059/600000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨25, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨25, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel25

namespace WuHf4Actual.Panel26

theorem mass_bounds : ((2927949619921/1500000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (23/10) (47/20) ∧
    WuHf4Actual.endpointCellMass (23/10) (47/20) ≤ (5856181034321/3000000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨26, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨26, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel26

namespace WuHf4Actual.Panel27

theorem mass_bounds : ((6082861207903/3000000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (47/20) (12/5) ∧
    WuHf4Actual.endpointCellMass (47/20) (12/5) ≤ (6083124147787/3000000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨27, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨27, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel27

namespace WuHf4Actual.Panel28

theorem mass_bounds : ((4203877263587/2000000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (12/5) (49/20) ∧
    WuHf4Actual.endpointCellMass (12/5) (49/20) ≤ (4204041049541/2000000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨28, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨28, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel28

namespace WuHf4Actual.Panel29

theorem mass_bounds : ((13049481354647/6000000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (49/20) (5/2) ∧
    WuHf4Actual.endpointCellMass (49/20) (5/2) ≤ (13049941004429/6000000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨29, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨29, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel29

namespace WuHf4Actual.Panel30

theorem mass_bounds : ((2695851347101/1200000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (5/2) (51/20) ∧
    WuHf4Actual.endpointCellMass (5/2) (51/20) ≤ (13479686861231/6000000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨30, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨30, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel30

namespace WuHf4Actual.Panel31

theorem mass_bounds : ((1737621129151/750000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (51/20) (13/5) ∧
    WuHf4Actual.endpointCellMass (51/20) (13/5) ≤ (434417886841/187500000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨31, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨31, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel31

namespace WuHf4Actual.Panel32

theorem mass_bounds : ((14314652431237/6000000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (13/5) (53/20) ∧
    WuHf4Actual.endpointCellMass (13/5) (53/20) ≤ (14315030850379/6000000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨32, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨32, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel32

namespace WuHf4Actual.Panel33

theorem mass_bounds : ((14720359204091/6000000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (53/20) (27/10) ∧
    WuHf4Actual.endpointCellMass (53/20) (27/10) ≤ (14720714488721/6000000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨33, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨33, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel33

namespace WuHf4Actual.Panel34

theorem mass_bounds : ((251969289693/100000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (27/10) (11/4) ∧
    WuHf4Actual.endpointCellMass (27/10) (11/4) ≤ (2519748599913/1000000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨34, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨34, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel34

namespace WuHf4Actual.Panel35

theorem mass_bounds : ((5169376160163/2000000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (11/4) (14/5) ∧
    WuHf4Actual.endpointCellMass (11/4) (14/5) ≤ (5169480988789/2000000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨35, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨35, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel35

namespace WuHf4Actual.Panel36

theorem mass_bounds : ((5296788265951/2000000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (14/5) (57/20) ∧
    WuHf4Actual.endpointCellMass (14/5) (57/20) ≤ (5296886951373/2000000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨36, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨36, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel36

namespace WuHf4Actual.Panel37

theorem mass_bounds : ((5421655859689/2000000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (57/20) (29/10) ∧
    WuHf4Actual.endpointCellMass (57/20) (29/10) ≤ (5421748836573/2000000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨37, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨37, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel37

namespace WuHf4Actual.Panel38

theorem mass_bounds : ((2772007574167/1000000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (29/10) (59/20) ∧
    WuHf4Actual.endpointCellMass (29/10) (59/20) ≤ (554410292433/200000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨38, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨38, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel38

namespace WuHf4Actual.Panel39

theorem mass_bounds : ((566390443661/200000000000000):ℝ) ≤ WuHf4Actual.endpointCellMass (59/20) 3 ∧
    WuHf4Actual.endpointCellMass (59/20) 3 ≤ (707998417403/250000000000000) := by
  have hh := ConstructiveDag.DirectTable.mass_bounds ⟨39, by decide⟩
    (ConstructiveDag.DirectTable.all_panels ⟨39, by decide⟩)
  norm_num [ConstructiveDag.DirectTable.lowerTarget, ConstructiveDag.DirectTable.upperTarget,
    ConstructiveDag.DirectTable.midpoint, ConstructiveDag.DirectTable.halfwidth] at hh
  exact hh

end WuHf4Actual.Panel39

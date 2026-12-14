import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.PowerTable
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.TableCoarse00
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.TableCoarse01
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.TableCoarse02

namespace CesOsc.Certificate

def coarse : PowerTable 512 where
  size := 1010
  digits := 0x20024c20c24421c20c20021420c20025c20c21420020c22c20020c21c20020c20021420c27c21c20c21420020c23420020c25c20020c20021420c21c20020c21423420c20021c20c22c20020c20021420c24427420c21424c20c21c20020c20020020c20021420c23422c20c21420020c20020020c20025c20c21c21420c27420020c21421c20c20020020c20020020c24c21420c20020020c21422c20c24420020c23421c20c20021420c22c24c20c21420020c20023420c21c20020c20021420c20021c20c21420020c20022c20c20024420c20021420c21c20020c21425c20c20021c20c24c20020c24421420c20023420c21420020c21c20020c20022c20c25c21420c20020020c21420020c22c20020c20020020c21c21420c20024420c21421c20c20020020c20023420c20021420c20020020c21420020c24c20020c22c21c20c20021420c20020020c21420020c23420020c21c24c20c20021420c20021c20c21423420c25c24420c20020020c22c21420c21c20020c21420020c20021c20c24420020c20021420c23420020c21422c20c21c20020c20020020c20021420c22c20020c21420020c20024c20c20020020c21c21420c20020020c21421c20c20022c20c23420020c20021420c24420020c21420020c20023420c20021c20c20021420c24c20020c21420020c20020020c21c22c20c20021420c20021c20c21424420c22c20020c20020020c20021420c21c23420c21420020c24421c20c20020020c20021420c20020020c21420020c21c20020c22c20020c23421420c20020020c21420020c20020020c20023420c21c21420c20022c20c21421c20c20020020c20020020c22c21420c20020020c21420020c23420020c20021c20c20021420c20020020c21422c20c20020020c21c20020c20021420c22c21c20c21420020c20020020c20020020c20021420c21c20020c21420020c20021c20c20020020c20021420c20020020c21420020c21c20020c20020020c20021420c20020020c21420020c20020020c20020020c2002002000000
  halfPi := 0x1921fb54442d18469898cc51701b839a252049c1114cf98e804177d4c76273644a29410f31c6809bbdf2a33679a748636605614dbe4be286e9fc26adadaa3848c
  data := fun j =>
    if Nat.ble j 347 then
      coarseData00 j
    else
      if Nat.ble j 797 then
        coarseData01 j
      else
        coarseData02 j

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem coarseCheck0 : coarse.Block 0 144 :=
  coarse.scan_block 0 144 (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem coarseCheck144 : coarse.Block 144 288 :=
  coarse.scan_block 144 144 (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem coarseCheck288 : coarse.Block 288 432 :=
  coarse.scan_block 288 144 (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem coarseCheck432 : coarse.Block 432 576 :=
  coarse.scan_block 432 144 (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem coarseCheck576 : coarse.Block 576 720 :=
  coarse.scan_block 576 144 (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem coarseCheck720 : coarse.Block 720 864 :=
  coarse.scan_block 720 144 (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem coarseCheck864 : coarse.Block 864 1008 :=
  coarse.scan_block 864 144 (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem coarseCheck1008 : coarse.Block 1008 1010 :=
  coarse.scan_block 1008 2 (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem coarseValid : coarse.Valid := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact coarse.join (coarse.join (coarse.join coarseCheck0 coarseCheck144) (coarse.join coarseCheck288 coarseCheck432)) (coarse.join (coarse.join coarseCheck576 coarseCheck720) (coarse.join coarseCheck864 coarseCheck1008))

end CesOsc.Certificate

import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.PowerTable
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.TableFine00
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.TableFine01
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.TableFine02
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.TableFine03

namespace CesOsc.Certificate

def fine : PowerTable 1792 where
  size := 1522
  digits := 0x20c21c29420c24420020c22c21420c24c20020c21420020c20020020c20020020c21c21420c20023420c21421c20c20027c20c20020020c20021420c22c20020c21420020c20020020c20021c20c23421420c24420020c21425c20c20022c20c21c23420c24c21420c20021c20c21420020c29420020c27420020c25c21420c21c24c20c21424420c23421c20c27c22c20c20021420c20020020c21423420c21c20020c20020020c20021420c20020020c21420020c20020020c24c27c20c21c21420c23420020c21421c20c20027420c22c24420c20021420c20020020c21420020c25c20020c20021c20c24421420c20022c20c21420020c27420020c21c20020c22c21420c20021c20c21420020c24c23420c20020020c27c21420c21c24420c21422c20c20021c20c20024c20c20021420c22c20020c21420020c21c20020c20020020c20021420c25c23420c21427420c20022c20c20020020c21c21420c20020020c21421c20c20024420c20020020c23421420c20020020c21420020c20024c20c24421c20c20021420c20025c20c21420020c22c20020c21c20020c20021420c27c21c20c21420020c23420020c25c20020c20021420c21c20020c21423420c20021c20c22c20020c20021420c24427420c21424c20c21c20020c20020020c20021420c23422c20c21420020c20020020c20025c20c21c21420c27420020c21421c20c20020020c20020020c24c21420c20020020c21422c20c24420020c23421c20c20021420c22c24c20c21420020c20023420c21c20020c20021420c20021c20c21420020c20022c20c20024420c20021420c21c20020c21425c20c20021c20c24c20020c24421420c20023420c21420020c21c20020c20022c20c25c21420c20020020c21420020c22c20020c20020020c21c21420c20024420c21421c20c20020020c20023420c20021420c20020020c21420020c24c20020c22c21c20c20021420c20020020c21420020c23420020c21c24c20c20021420c20021c20c21423420c25c24420c20020020c22c21420c21c20020c21420020c20021c20c24420020c20021420c23420020c21422c20c21c20020c20020020c20021420c22c20020c21420020c20024c20c20020020c21c21420c20020020c21421c20c20022c20c23420020c20021420c24420020c21420020c20023420c20021c20c20021420c24c20020c21420020c20020020c21c22c20c20021420c20021c20c21424420c22c20020c20020020c20021420c21c23420c21420020c24421c20c20020020c20021420c20020020c21420020c21c20020c22c20020c23421420c20020020c21420020c20020020c20023420c21c21420c20022c20c21421c20c20020020c20020020c22c21420c20020020c21420020c23420020c20021c20c20021420c20020020c21422c20c20020020c21c20020c20021420c22c21c20c21420020c20020020c20020020c20021420c21c20020c21420020c20021c20c20020020c20021420c20020020c21420020c21c20020c20020020c20021420c20020020c21420020c20020020c20020020c2002002000000
  halfPi := 0x1921fb54442d18469898cc51701b839a252049c1114cf98e804177d4c76273644a29410f31c6809bbdf2a33679a748636605614dbe4be286e9fc26adadaa3848bc90b6aecc4bcfd8de89885d34c6fdad617feb96de80d6fdbdc70d7f6b5133f4b5d3e4822f8963fcc9250cca3d9c8b67b8400f97142c77e0b31b4906c38aba734d22c7f51fa499ebf06caba47b9475b2c38c5e6ac410aa5773daa520ee12d2cdace186a9c95793009e2e8d811943042f86520bc8c5c6d9c77c73cee58301d0c07364f0745d80f451f6b8abbe0de98a593bc5797ed2ab02e30732a92f9d52ad5ca
  data := fun j =>
    if Nat.ble j 797 then
      if Nat.ble j 347 then
        fineData00 j
      else
        fineData01 j
    else
      if Nat.ble j 1289 then
        fineData02 j
      else
        fineData03 j

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem fineCheck0 : fine.Block 0 144 :=
  fine.scan_block 0 144 (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem fineCheck144 : fine.Block 144 288 :=
  fine.scan_block 144 144 (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem fineCheck288 : fine.Block 288 432 :=
  fine.scan_block 288 144 (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem fineCheck432 : fine.Block 432 576 :=
  fine.scan_block 432 144 (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem fineCheck576 : fine.Block 576 720 :=
  fine.scan_block 576 144 (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem fineCheck720 : fine.Block 720 864 :=
  fine.scan_block 720 144 (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem fineCheck864 : fine.Block 864 1008 :=
  fine.scan_block 864 144 (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem fineCheck1008 : fine.Block 1008 1152 :=
  fine.scan_block 1008 144 (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem fineCheck1152 : fine.Block 1152 1296 :=
  fine.scan_block 1152 144 (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem fineCheck1296 : fine.Block 1296 1440 :=
  fine.scan_block 1296 144 (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem fineCheck1440 : fine.Block 1440 1522 :=
  fine.scan_block 1440 82 (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem fineValid : fine.Valid := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact fine.join (fine.join (fine.join (fine.join fineCheck0 fineCheck144) (fine.join fineCheck288 fineCheck432)) (fine.join (fine.join fineCheck576 fineCheck720) (fine.join fineCheck864 fineCheck1008))) (fine.join (fine.join fineCheck1152 fineCheck1296) fineCheck1440)

end CesOsc.Certificate

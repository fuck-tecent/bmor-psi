import Conjectures.Erdos.P398.SliceA
import Conjectures.Erdos.P398.SliceB
import Conjectures.Erdos.P398.SliceC
import Conjectures.Erdos.P398.SliceD

-- Alex Berish, Azerite Labs
-- SPDX-License-Identifier: Apache-2.0

namespace Brocard.Cert

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem small {n m : ℕ} (hn : n < 49152) (he : n.factorial + 1 = m^2) :
    n = 4 ∨ n = 5 ∨ n = 7 := by
  have hw := (join (join (join (join (join (join block0 block768) (join block1536 block2304)) (join (join block3072 block3840) (join block4608 block5376))) (join (join (join block6144 block6912) (join block7680 block8448)) (join (join block9216 block9984) (join block10752 block11520)))) (join (join (join (join block12288 block13056) (join block13824 block14592)) (join (join block15360 block16128) (join block16896 block17664))) (join (join (join block18432 block19200) (join block19968 block20736)) (join (join block21504 block22272) (join block23040 block23808))))) (join (join (join (join (join block24576 block25344) (join block26112 block26880)) (join (join block27648 block28416) (join block29184 block29952))) (join (join (join block30720 block31488) (join block32256 block33024)) (join (join block33792 block34560) (join block35328 block36096)))) (join (join (join (join block36864 block37632) (join block38400 block39168)) (join (join block39936 block40704) (join block41472 block42240))) (join (join (join block43008 block43776) (join block44544 block45312)) (join (join block46080 block46848) (join block47616 block48384))))))
  exact (hw (by decide)).2 n m (Nat.zero_le _) hn he

end Brocard.Cert

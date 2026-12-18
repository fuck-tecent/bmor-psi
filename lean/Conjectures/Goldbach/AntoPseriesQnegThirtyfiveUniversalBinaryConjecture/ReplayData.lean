import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ReplayData01
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ReplayData02
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ReplayData03
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ReplayData04
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ReplayData05
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ReplayData06
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ReplayData07
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ReplayData08
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ReplayData09
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ReplayData10
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ReplayData11
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ReplayData12
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ReplayData13
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ReplayData14
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ReplayData15
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ReplayData16
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ReplayData17
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ReplayData18
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ReplayData19
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ReplayData20
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ReplayData21
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ReplayData22
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ReplayData23
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ReplayData24

namespace Disc35.ReplayData
open Cover Replay Source

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunks : List Chunk := [
    ⟨seeds01,result01,cells01⟩,
    ⟨seeds02,result02,cells02⟩,
    ⟨seeds03,result03,cells03⟩,
    ⟨seeds04,result04,cells04⟩,
    ⟨seeds05,result05,cells05⟩,
    ⟨seeds06,result06,cells06⟩,
    ⟨seeds07,result07,cells07⟩,
    ⟨seeds08,result08,cells08⟩,
    ⟨seeds09,result09,cells09⟩,
    ⟨seeds10,result10,cells10⟩,
    ⟨seeds11,result11,cells11⟩,
    ⟨seeds12,result12,cells12⟩,
    ⟨seeds13,result13,cells13⟩,
    ⟨seeds14,result14,cells14⟩,
    ⟨seeds15,result15,cells15⟩,
    ⟨seeds16,result16,cells16⟩,
    ⟨seeds17,result17,cells17⟩,
    ⟨seeds18,result18,cells18⟩,
    ⟨seeds19,result19,cells19⟩,
    ⟨seeds20,result20,cells20⟩,
    ⟨seeds21,result21,cells21⟩,
    ⟨seeds22,result22,cells22⟩,
    ⟨seeds23,result23,cells23⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete : sorted (roots chunks) = sorted seeds := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem limits : Within (combine chunks) := by
  constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell_count : cells.length = 8984 :=
  (source_enclosures chunks complete).count_eq.trans limits.n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem replay_passes : Signed.Bounds (Model.price false) (Model.price true)
    Model.auxPrice F B J :=
  replay_sound prices_pass ledger_pass complete limits

end Disc35.ReplayData

namespace Disc35.ReplayData
open Cover Label

theorem label_normalization {p : Word} (hp : Active p) :
    pairs p (ways p true) + pairs p (ways p false) = parityDen p ∧
      ∀ a ∈ lowerMarks p, ∀ b ∈ higherMarks p, ways p true a b ≠ 0 → Model.minus a b = 0 :=
  Source.accounting (Replay.all_clean chunks ((Replay.perm_cells chunks complete).mem_iff.mpr
    (positive_cells_complete hp)))

theorem price_count : prices.length = 74 := by decide +kernel

end Disc35.ReplayData

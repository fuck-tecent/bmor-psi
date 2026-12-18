import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row12Prices
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols Physical186.Coarse
namespace Inner186EnlargedOrderFiveHalves.Row12
noncomputable section
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem sub2 : slicedCost pData (group (binaryFace 5)) x ((x.1.outs.drop 18).drop 18) (-44895846470404742728788327665950419129246953555833103354035766247670287517124218922532400) = true := by
  decide +kernel


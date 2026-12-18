import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row11Prices
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols Physical186.Coarse
namespace Inner186EnlargedOrderFiveHalves.Row11
noncomputable section
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem sub2 : slicedCost pData (group (binaryFace 5)) x ((x.1.outs.drop 18).drop 18) (-17563439209070946378612473085945322508614670769333313281898623884649189256347868176792638) = true := by
  decide +kernel


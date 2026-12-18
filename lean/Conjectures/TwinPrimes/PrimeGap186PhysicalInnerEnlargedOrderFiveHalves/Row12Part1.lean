import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row12Prices
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols Physical186.Coarse
namespace Inner186EnlargedOrderFiveHalves.Row12
noncomputable section
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem sub1 : slicedCost pData (group (binaryFace 5)) x ((x.1.outs.drop 18).take 18) (405802951264331010287891054584698782841117875962465027739701329821641166785709259473505606) = true := by
  decide +kernel


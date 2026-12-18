import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.Row7Prices
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols Physical186.Coarse
namespace InnerEnlarged186.Row7
noncomputable section
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem sub2 : slicedCost pData (group (binaryFace 4)) x ((x.1.outs.drop 18).drop 18) (-634453830730832615900215866904467087604734101968502814906471189528904787203640536725491) = true := by
  decide +kernel


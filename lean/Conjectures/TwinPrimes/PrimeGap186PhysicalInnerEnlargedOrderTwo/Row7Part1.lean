import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.Row7Prices
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols Physical186.Coarse
namespace InnerEnlarged186.Row7
noncomputable section
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem sub1 : slicedCost pData (group (binaryFace 4)) x ((x.1.outs.drop 18).take 18) (24233940868379322380411736055521251288479532754259887750151143114006914683186587233416360) = true := by
  decide +kernel


import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.Row6Prices
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols Physical186.Coarse
namespace InnerEnlarged186.Row6
noncomputable section
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem sub1 : slicedCost pData (group (binaryFace 4)) x ((x.1.outs.drop 18).take 18) (19216009685361372264880895326326598728468437321118472518229295576566454736421709201163034) = true := by
  decide +kernel


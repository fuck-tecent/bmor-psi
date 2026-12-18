import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderTwo.Row5Prices
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols Physical186.Coarse
namespace Inner186BaseOrderTwo.Row5
noncomputable section
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem sub1 : slicedCost pData (group (binaryFace 2)) x ((x.1.outs.drop 18).take 18) (178394830931108525295983098081461289411201775219535040014274573468783382197836110029362355) = true := by
  decide +kernel


import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderTwo.Row5Prices
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols Physical186.Coarse
namespace Inner186BaseOrderTwo.Row5
noncomputable section
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem sub2 : slicedCost pData (group (binaryFace 2)) x ((x.1.outs.drop 18).drop 18) (-10868656312039403577960105053811910364782931786639525130498498587707099552129830174017882) = true := by
  decide +kernel


import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderFiveHalves.Row7Prices
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols Physical186.Coarse
namespace Inner186BaseOrderFiveHalves.Row7
noncomputable section
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem sub2 : slicedCost pData (group (binaryFace 3)) x ((x.1.outs.drop 18).drop 18) (-138504745390607993454411109775530805688876822943207639958904412427746145737563527656049635) = true := by
  decide +kernel


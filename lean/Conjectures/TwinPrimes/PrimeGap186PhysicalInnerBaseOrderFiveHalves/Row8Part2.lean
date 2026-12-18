import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderFiveHalves.Row8Prices
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols Physical186.Coarse
namespace Inner186BaseOrderFiveHalves.Row8
noncomputable section
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem sub2 : slicedCost pData (group (binaryFace 3)) x ((x.1.outs.drop 18).drop 18) (-51328211993896933585258203743370152692682838796928510632765800283742425438625000837439274) = true := by
  decide +kernel


import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderFiveHalves.Row7Prices
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols Physical186.Coarse
namespace Inner186BaseOrderFiveHalves.Row7
noncomputable section
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem sub1 : slicedCost pData (group (binaryFace 3)) x ((x.1.outs.drop 18).take 18) (1147767546997101205829441691826201591983186980658918281505081773215530136367687350133354726) = true := by
  decide +kernel


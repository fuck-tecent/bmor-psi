import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.Row9Prices
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols Physical186.Coarse
namespace InnerEnlarged186.Row9
noncomputable section
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem sub2 : slicedCost pData (group (binaryFace 4)) x ((x.1.outs.drop 18).drop 18) (-28550653224930449154153025788272368812955391358323372703865290306773211321655892251984) = true := by
  decide +kernel


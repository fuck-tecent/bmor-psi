import Conjectures.TwinPrimes.ChenAllRangeGrh.Data5

namespace MidRegime5
open ChenMidRange MidZoneSwarDp MidZoneStreamCheck MidZoneOrdCheck MidZoneSwCheck
theorem headTbl_ok : checkHeadTblCert cfg headTblT headTblF headMaxTT headMaxTF = true := by decide +kernel
theorem hdr_ok : checkRegimeHeader cfg headTblT headTblF headMaxTT headMaxTF = true := by decide +kernel
theorem gap_ok : checkGapStreamCertFast cfg = true := by decide +kernel
theorem m0_ok : checkM0StreamCertFast cfg headTblT headTblF headMaxTT headMaxTF = true := by decide +kernel
theorem m1_ok : checkM1StreamCertFast cfg headTblT headTblF headMaxTT headMaxTF = true := by decide +kernel
theorem winB0_ok : winB0.checkAll = true := by decide +kernel
theorem winB1_ok : winB1.checkAll = true := by decide +kernel
theorem winB2_ok : winB2.checkAll = true := by decide +kernel
end MidRegime5

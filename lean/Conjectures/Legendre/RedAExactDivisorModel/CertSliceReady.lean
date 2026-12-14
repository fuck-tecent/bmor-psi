import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords00J0
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords00J1
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords00J2
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords00J3
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords00J4
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords00J5
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords00J6
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords00J7
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords00J8
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords00J9
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords01J0
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords01J1
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords01J2
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords01J3
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords01J4
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords01J5
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords01J6
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords01J7
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords01J8
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords01J9
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords02J0
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords02J1
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords02J2
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords02J3
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords02J4
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords02J5
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords02J6
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords02J7
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords02J8
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords02J9
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords10J0
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords10J1
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords10J2
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords10J3
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords10J4
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords10J5
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords10J6
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords10J7
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords10J8
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords10J9
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords11J0
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords11J1
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords11J2
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords11J3
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords11J4
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords11J5
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords11J6
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords11J7
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords11J8
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords11J9
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords12J0
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords12J1
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords12J2
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords12J3
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords12J4
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords12J5
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords12J6
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords12J7
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords12J8
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraWords12J9
import Conjectures.Legendre.RedAExactDivisorModel.CertHighData
import Conjectures.Legendre.RedAExactDivisorModel.CertInitialPack
import Conjectures.Legendre.RedAExactDivisorModel.CertSeries

section PartCertExtraWords00

namespace LegendreFloor.RedA.Cert

def extraWords00 : ℕ → ℕ → ℕ
  | 0 => extraWords00J0
  | 1 => extraWords00J1
  | 2 => extraWords00J2
  | 3 => extraWords00J3
  | 4 => extraWords00J4
  | 5 => extraWords00J5
  | 6 => extraWords00J6
  | 7 => extraWords00J7
  | 8 => extraWords00J8
  | 9 => extraWords00J9
  | _ => fun _ => 0

theorem extraWords00_B0 {j : ℕ} (hj : j ≤ 9) : extraWords00 j 0 = packedExtraBWith (literalHighWeightCache false) j 0 0 := by
  interval_cases j
  · exact extraWords00J0_0
  · exact extraWords00J1_0
  · exact extraWords00J2_0
  · exact extraWords00J3_0
  · exact extraWords00J4_0
  · exact extraWords00J5_0
  · exact extraWords00J6_0
  · exact extraWords00J7_0
  · exact extraWords00J8_0
  · exact extraWords00J9_0

theorem extraWords00_B1 {j : ℕ} (hj : j ≤ 9) : extraWords00 j 1 = packedExtraBWith (literalHighWeightCache false) j 0 1 := by
  interval_cases j
  · exact extraWords00J0_1
  · exact extraWords00J1_1
  · exact extraWords00J2_1
  · exact extraWords00J3_1
  · exact extraWords00J4_1
  · exact extraWords00J5_1
  · exact extraWords00J6_1
  · exact extraWords00J7_1
  · exact extraWords00J8_1
  · exact extraWords00J9_1

theorem extraWords00_B2 {j : ℕ} (hj : j ≤ 9) : extraWords00 j 2 = packedExtraBWith (literalHighWeightCache false) j 0 2 := by
  interval_cases j
  · exact extraWords00J0_2
  · exact extraWords00J1_2
  · exact extraWords00J2_2
  · exact extraWords00J3_2
  · exact extraWords00J4_2
  · exact extraWords00J5_2
  · exact extraWords00J6_2
  · exact extraWords00J7_2
  · exact extraWords00J8_2
  · exact extraWords00J9_2

theorem extraWords00_C {j : ℕ} (hj : j ≤ 9) : extraWords00 j 3 = packedExtraCWith (literalHighWeightCache false) j 0 := by
  interval_cases j
  · exact extraWords00J0_3
  · exact extraWords00J1_3
  · exact extraWords00J2_3
  · exact extraWords00J3_3
  · exact extraWords00J4_3
  · exact extraWords00J5_3
  · exact extraWords00J6_3
  · exact extraWords00J7_3
  · exact extraWords00J8_3
  · exact extraWords00J9_3

end LegendreFloor.RedA.Cert

end PartCertExtraWords00

section PartCertExtraWords01

namespace LegendreFloor.RedA.Cert

def extraWords01 : ℕ → ℕ → ℕ
  | 0 => extraWords01J0
  | 1 => extraWords01J1
  | 2 => extraWords01J2
  | 3 => extraWords01J3
  | 4 => extraWords01J4
  | 5 => extraWords01J5
  | 6 => extraWords01J6
  | 7 => extraWords01J7
  | 8 => extraWords01J8
  | 9 => extraWords01J9
  | _ => fun _ => 0

theorem extraWords01_B0 {j : ℕ} (hj : j ≤ 9) : extraWords01 j 0 = packedExtraBWith (literalHighWeightCache false) j 1 0 := by
  interval_cases j
  · exact extraWords01J0_0
  · exact extraWords01J1_0
  · exact extraWords01J2_0
  · exact extraWords01J3_0
  · exact extraWords01J4_0
  · exact extraWords01J5_0
  · exact extraWords01J6_0
  · exact extraWords01J7_0
  · exact extraWords01J8_0
  · exact extraWords01J9_0

theorem extraWords01_B1 {j : ℕ} (hj : j ≤ 9) : extraWords01 j 1 = packedExtraBWith (literalHighWeightCache false) j 1 1 := by
  interval_cases j
  · exact extraWords01J0_1
  · exact extraWords01J1_1
  · exact extraWords01J2_1
  · exact extraWords01J3_1
  · exact extraWords01J4_1
  · exact extraWords01J5_1
  · exact extraWords01J6_1
  · exact extraWords01J7_1
  · exact extraWords01J8_1
  · exact extraWords01J9_1

theorem extraWords01_B2 {j : ℕ} (hj : j ≤ 9) : extraWords01 j 2 = packedExtraBWith (literalHighWeightCache false) j 1 2 := by
  interval_cases j
  · exact extraWords01J0_2
  · exact extraWords01J1_2
  · exact extraWords01J2_2
  · exact extraWords01J3_2
  · exact extraWords01J4_2
  · exact extraWords01J5_2
  · exact extraWords01J6_2
  · exact extraWords01J7_2
  · exact extraWords01J8_2
  · exact extraWords01J9_2

theorem extraWords01_C {j : ℕ} (hj : j ≤ 9) : extraWords01 j 3 = packedExtraCWith (literalHighWeightCache false) j 1 := by
  interval_cases j
  · exact extraWords01J0_3
  · exact extraWords01J1_3
  · exact extraWords01J2_3
  · exact extraWords01J3_3
  · exact extraWords01J4_3
  · exact extraWords01J5_3
  · exact extraWords01J6_3
  · exact extraWords01J7_3
  · exact extraWords01J8_3
  · exact extraWords01J9_3

end LegendreFloor.RedA.Cert

end PartCertExtraWords01

section PartCertExtraWords02

namespace LegendreFloor.RedA.Cert

def extraWords02 : ℕ → ℕ → ℕ
  | 0 => extraWords02J0
  | 1 => extraWords02J1
  | 2 => extraWords02J2
  | 3 => extraWords02J3
  | 4 => extraWords02J4
  | 5 => extraWords02J5
  | 6 => extraWords02J6
  | 7 => extraWords02J7
  | 8 => extraWords02J8
  | 9 => extraWords02J9
  | _ => fun _ => 0

theorem extraWords02_B0 {j : ℕ} (hj : j ≤ 9) : extraWords02 j 0 = packedExtraBWith (literalHighWeightCache false) j 2 0 := by
  interval_cases j
  · exact extraWords02J0_0
  · exact extraWords02J1_0
  · exact extraWords02J2_0
  · exact extraWords02J3_0
  · exact extraWords02J4_0
  · exact extraWords02J5_0
  · exact extraWords02J6_0
  · exact extraWords02J7_0
  · exact extraWords02J8_0
  · exact extraWords02J9_0

theorem extraWords02_B1 {j : ℕ} (hj : j ≤ 9) : extraWords02 j 1 = packedExtraBWith (literalHighWeightCache false) j 2 1 := by
  interval_cases j
  · exact extraWords02J0_1
  · exact extraWords02J1_1
  · exact extraWords02J2_1
  · exact extraWords02J3_1
  · exact extraWords02J4_1
  · exact extraWords02J5_1
  · exact extraWords02J6_1
  · exact extraWords02J7_1
  · exact extraWords02J8_1
  · exact extraWords02J9_1

theorem extraWords02_B2 {j : ℕ} (hj : j ≤ 9) : extraWords02 j 2 = packedExtraBWith (literalHighWeightCache false) j 2 2 := by
  interval_cases j
  · exact extraWords02J0_2
  · exact extraWords02J1_2
  · exact extraWords02J2_2
  · exact extraWords02J3_2
  · exact extraWords02J4_2
  · exact extraWords02J5_2
  · exact extraWords02J6_2
  · exact extraWords02J7_2
  · exact extraWords02J8_2
  · exact extraWords02J9_2

theorem extraWords02_C {j : ℕ} (hj : j ≤ 9) : extraWords02 j 3 = packedExtraCWith (literalHighWeightCache false) j 2 := by
  interval_cases j
  · exact extraWords02J0_3
  · exact extraWords02J1_3
  · exact extraWords02J2_3
  · exact extraWords02J3_3
  · exact extraWords02J4_3
  · exact extraWords02J5_3
  · exact extraWords02J6_3
  · exact extraWords02J7_3
  · exact extraWords02J8_3
  · exact extraWords02J9_3

end LegendreFloor.RedA.Cert

end PartCertExtraWords02

section PartCertExtraWords10

namespace LegendreFloor.RedA.Cert

def extraWords10 : ℕ → ℕ → ℕ
  | 0 => extraWords10J0
  | 1 => extraWords10J1
  | 2 => extraWords10J2
  | 3 => extraWords10J3
  | 4 => extraWords10J4
  | 5 => extraWords10J5
  | 6 => extraWords10J6
  | 7 => extraWords10J7
  | 8 => extraWords10J8
  | 9 => extraWords10J9
  | _ => fun _ => 0

theorem extraWords10_B0 {j : ℕ} (hj : j ≤ 9) : extraWords10 j 0 = packedExtraBWith (literalHighWeightCache true) j 0 0 := by
  interval_cases j
  · exact extraWords10J0_0
  · exact extraWords10J1_0
  · exact extraWords10J2_0
  · exact extraWords10J3_0
  · exact extraWords10J4_0
  · exact extraWords10J5_0
  · exact extraWords10J6_0
  · exact extraWords10J7_0
  · exact extraWords10J8_0
  · exact extraWords10J9_0

theorem extraWords10_B1 {j : ℕ} (hj : j ≤ 9) : extraWords10 j 1 = packedExtraBWith (literalHighWeightCache true) j 0 1 := by
  interval_cases j
  · exact extraWords10J0_1
  · exact extraWords10J1_1
  · exact extraWords10J2_1
  · exact extraWords10J3_1
  · exact extraWords10J4_1
  · exact extraWords10J5_1
  · exact extraWords10J6_1
  · exact extraWords10J7_1
  · exact extraWords10J8_1
  · exact extraWords10J9_1

theorem extraWords10_B2 {j : ℕ} (hj : j ≤ 9) : extraWords10 j 2 = packedExtraBWith (literalHighWeightCache true) j 0 2 := by
  interval_cases j
  · exact extraWords10J0_2
  · exact extraWords10J1_2
  · exact extraWords10J2_2
  · exact extraWords10J3_2
  · exact extraWords10J4_2
  · exact extraWords10J5_2
  · exact extraWords10J6_2
  · exact extraWords10J7_2
  · exact extraWords10J8_2
  · exact extraWords10J9_2

theorem extraWords10_C {j : ℕ} (hj : j ≤ 9) : extraWords10 j 3 = packedExtraCWith (literalHighWeightCache true) j 0 := by
  interval_cases j
  · exact extraWords10J0_3
  · exact extraWords10J1_3
  · exact extraWords10J2_3
  · exact extraWords10J3_3
  · exact extraWords10J4_3
  · exact extraWords10J5_3
  · exact extraWords10J6_3
  · exact extraWords10J7_3
  · exact extraWords10J8_3
  · exact extraWords10J9_3

end LegendreFloor.RedA.Cert

end PartCertExtraWords10

section PartCertExtraWords11

namespace LegendreFloor.RedA.Cert

def extraWords11 : ℕ → ℕ → ℕ
  | 0 => extraWords11J0
  | 1 => extraWords11J1
  | 2 => extraWords11J2
  | 3 => extraWords11J3
  | 4 => extraWords11J4
  | 5 => extraWords11J5
  | 6 => extraWords11J6
  | 7 => extraWords11J7
  | 8 => extraWords11J8
  | 9 => extraWords11J9
  | _ => fun _ => 0

theorem extraWords11_B0 {j : ℕ} (hj : j ≤ 9) : extraWords11 j 0 = packedExtraBWith (literalHighWeightCache true) j 1 0 := by
  interval_cases j
  · exact extraWords11J0_0
  · exact extraWords11J1_0
  · exact extraWords11J2_0
  · exact extraWords11J3_0
  · exact extraWords11J4_0
  · exact extraWords11J5_0
  · exact extraWords11J6_0
  · exact extraWords11J7_0
  · exact extraWords11J8_0
  · exact extraWords11J9_0

theorem extraWords11_B1 {j : ℕ} (hj : j ≤ 9) : extraWords11 j 1 = packedExtraBWith (literalHighWeightCache true) j 1 1 := by
  interval_cases j
  · exact extraWords11J0_1
  · exact extraWords11J1_1
  · exact extraWords11J2_1
  · exact extraWords11J3_1
  · exact extraWords11J4_1
  · exact extraWords11J5_1
  · exact extraWords11J6_1
  · exact extraWords11J7_1
  · exact extraWords11J8_1
  · exact extraWords11J9_1

theorem extraWords11_B2 {j : ℕ} (hj : j ≤ 9) : extraWords11 j 2 = packedExtraBWith (literalHighWeightCache true) j 1 2 := by
  interval_cases j
  · exact extraWords11J0_2
  · exact extraWords11J1_2
  · exact extraWords11J2_2
  · exact extraWords11J3_2
  · exact extraWords11J4_2
  · exact extraWords11J5_2
  · exact extraWords11J6_2
  · exact extraWords11J7_2
  · exact extraWords11J8_2
  · exact extraWords11J9_2

theorem extraWords11_C {j : ℕ} (hj : j ≤ 9) : extraWords11 j 3 = packedExtraCWith (literalHighWeightCache true) j 1 := by
  interval_cases j
  · exact extraWords11J0_3
  · exact extraWords11J1_3
  · exact extraWords11J2_3
  · exact extraWords11J3_3
  · exact extraWords11J4_3
  · exact extraWords11J5_3
  · exact extraWords11J6_3
  · exact extraWords11J7_3
  · exact extraWords11J8_3
  · exact extraWords11J9_3

end LegendreFloor.RedA.Cert

end PartCertExtraWords11

section PartCertExtraWords12

namespace LegendreFloor.RedA.Cert

def extraWords12 : ℕ → ℕ → ℕ
  | 0 => extraWords12J0
  | 1 => extraWords12J1
  | 2 => extraWords12J2
  | 3 => extraWords12J3
  | 4 => extraWords12J4
  | 5 => extraWords12J5
  | 6 => extraWords12J6
  | 7 => extraWords12J7
  | 8 => extraWords12J8
  | 9 => extraWords12J9
  | _ => fun _ => 0

theorem extraWords12_B0 {j : ℕ} (hj : j ≤ 9) : extraWords12 j 0 = packedExtraBWith (literalHighWeightCache true) j 2 0 := by
  interval_cases j
  · exact extraWords12J0_0
  · exact extraWords12J1_0
  · exact extraWords12J2_0
  · exact extraWords12J3_0
  · exact extraWords12J4_0
  · exact extraWords12J5_0
  · exact extraWords12J6_0
  · exact extraWords12J7_0
  · exact extraWords12J8_0
  · exact extraWords12J9_0

theorem extraWords12_B1 {j : ℕ} (hj : j ≤ 9) : extraWords12 j 1 = packedExtraBWith (literalHighWeightCache true) j 2 1 := by
  interval_cases j
  · exact extraWords12J0_1
  · exact extraWords12J1_1
  · exact extraWords12J2_1
  · exact extraWords12J3_1
  · exact extraWords12J4_1
  · exact extraWords12J5_1
  · exact extraWords12J6_1
  · exact extraWords12J7_1
  · exact extraWords12J8_1
  · exact extraWords12J9_1

theorem extraWords12_B2 {j : ℕ} (hj : j ≤ 9) : extraWords12 j 2 = packedExtraBWith (literalHighWeightCache true) j 2 2 := by
  interval_cases j
  · exact extraWords12J0_2
  · exact extraWords12J1_2
  · exact extraWords12J2_2
  · exact extraWords12J3_2
  · exact extraWords12J4_2
  · exact extraWords12J5_2
  · exact extraWords12J6_2
  · exact extraWords12J7_2
  · exact extraWords12J8_2
  · exact extraWords12J9_2

theorem extraWords12_C {j : ℕ} (hj : j ≤ 9) : extraWords12 j 3 = packedExtraCWith (literalHighWeightCache true) j 2 := by
  interval_cases j
  · exact extraWords12J0_3
  · exact extraWords12J1_3
  · exact extraWords12J2_3
  · exact extraWords12J3_3
  · exact extraWords12J4_3
  · exact extraWords12J5_3
  · exact extraWords12J6_3
  · exact extraWords12J7_3
  · exact extraWords12J8_3
  · exact extraWords12J9_3

end LegendreFloor.RedA.Cert

end PartCertExtraWords12

section PartCertExtraLiteral

namespace LegendreFloor.RedA.Cert

def cachedExtra (upper : Bool) (j h b : ℕ) : ℕ :=
  match upper, h with
  | false, 0 => extraWords00 j b
  | false, 1 => extraWords01 j b
  | false, 2 => extraWords02 j b
  | true, 0 => extraWords10 j b
  | true, 1 => extraWords11 j b
  | true, 2 => extraWords12 j b
  | _, _ => 0

def cachedExtraC (upper : Bool) (j h : ℕ) : ℕ := cachedExtra upper j h 3

def cachedExtraB (upper : Bool) (j h b : ℕ) : ℕ := cachedExtra upper j h b

theorem cachedExtraC_eq (upper : Bool) {j h : ℕ} (hj : j ≤ 9) (hh : h ≤ 2) :
    cachedExtraC upper j h = packedExtraC upper j h := by
  rw [← packedExtraCWith_eq, ← literalHighWeightCache_eq]
  cases upper <;> interval_cases h
  · exact extraWords00_C hj
  · exact extraWords01_C hj
  · exact extraWords02_C hj
  · exact extraWords10_C hj
  · exact extraWords11_C hj
  · exact extraWords12_C hj

theorem cachedExtraB_eq (upper : Bool) {j h b : ℕ} (hj : j ≤ 9) (hh : h ≤ 2) (hb : b ≤ 2) :
    cachedExtraB upper j h b = packedExtraB upper j h b := by
  rw [← packedExtraBWith_eq, ← literalHighWeightCache_eq]
  cases upper <;> interval_cases h <;> interval_cases b
  · exact extraWords00_B0 hj
  · exact extraWords00_B1 hj
  · exact extraWords00_B2 hj
  · exact extraWords01_B0 hj
  · exact extraWords01_B1 hj
  · exact extraWords01_B2 hj
  · exact extraWords02_B0 hj
  · exact extraWords02_B1 hj
  · exact extraWords02_B2 hj
  · exact extraWords10_B0 hj
  · exact extraWords10_B1 hj
  · exact extraWords10_B2 hj
  · exact extraWords11_B0 hj
  · exact extraWords11_B1 hj
  · exact extraWords11_B2 hj
  · exact extraWords12_B0 hj
  · exact extraWords12_B1 hj
  · exact extraWords12_B2 hj

end LegendreFloor.RedA.Cert

end PartCertExtraLiteral

section PartCertSliceReady

namespace LegendreFloor.RedA.Cert

def readyCenter (pos : Bool) (h y : ℕ) : ℕ :=
  startCenterWith pos h y (fun i b => cachedExtraB pos i h b)
    (fun i => cachedExtraC (!pos) i h)

theorem readyCenter_covers (pos : Bool) {h : ℕ} (hh : h ≤ 2) (y : ℕ) :
    Covers (readyCenter pos h y)
      (fun i s => if pos then centerField instanceData h y i s else -centerField instanceData h y i s) :=
  startCenterWith_covers pos h y _ _
    (fun _ hi _ hb => cachedExtraB_eq _ hi hh hb) (fun _ hi => cachedExtraC_eq _ hi hh)

def readyCheck (h y : ℕ) : Bool :=
  sliceCheck packedHigh h y (readyCenter true h y) (readyCenter false h y) (startRisk h y)

def CheckedBetween (h a b : ℕ) : Prop :=
  ∀ y : ℕ, a ≤ y → y < b → readyCheck h y = true

theorem checked_join {h a b c : ℕ} (ha : CheckedBetween h a b) (hb : CheckedBetween h b c) :
    CheckedBetween h a c := by
  intro y hy hz
  rcases lt_or_ge y b with he|he
  · exact ha y hy he
  · exact hb y he hz

theorem highCovered_of_ready
    (hall : ∀ h y : ℕ, h*126 ≤ y → y ≤ h*279 → y < 280 → readyCheck h y = true) :
    HighCovered instanceData packedHigh := by
  intro pos h y ha hb hy i s hi hs
  have hh : h ≤ 2 := by omega
  exact sliceCheck_bound (xp := readyCenter true h y) (xm := readyCenter false h y)
    (readyCenter_covers true hh y) (readyCenter_covers false hh y)
    (startRisk_covers h y) (hall h y ha hb hy) pos hi hs

end LegendreFloor.RedA.Cert

end PartCertSliceReady

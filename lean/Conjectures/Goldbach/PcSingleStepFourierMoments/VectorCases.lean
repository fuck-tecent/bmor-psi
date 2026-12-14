import Conjectures.Goldbach.PcSingleStepFourierMoments.CoverT
import Conjectures.Goldbach.PcSingleStepFourierMoments.Vector

namespace PCMom

theorem cert_ve101 {b m : ℕ} (hb : 101 ≤ b) (hu : b ≤ 141)
    (hm : m = b) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 101) (B := 141) (r := 0) (a := 10000000000) (A := 10000000000)
    (q := 3645833333) (J := 6) (Z := 24123079559) (Y := 13190439989) (M := 101)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_ve101 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

theorem cert_ve142 {b m : ℕ} (hb : 142 ≤ b) (hu : b ≤ 239)
    (hm : m = b) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 142) (B := 239) (r := 0) (a := 10000000000) (A := 10000000000)
    (q := 3645833333) (J := 6) (Z := 24227964745) (Y := 13462859103) (M := 142)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_ve142 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

theorem cert_ve240 {b m : ℕ} (hb : 240 ≤ b) (hu : b ≤ 434)
    (hm : m = b) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 240) (B := 434) (r := 0) (a := 10000000000) (A := 10000000000)
    (q := 3125000000) (J := 6) (Z := 28148429586) (Y := 13893532281) (M := 240)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_ve240 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

theorem cert_ve435 {b m : ℕ} (hb : 435 ≤ b)
    (hm : m = b) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 435) (B := 0) (r := 14) (a := 10000000000) (A := 10000000000)
    (q := 3125000000) (J := 6) (Z := 28867227390) (Y := 14398238242) (M := 435)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_ve435 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

set_option maxHeartbeats 900000 in
theorem range_ve {b m : ℕ} (hb : 101 ≤ b) (hm : m = b) (ho : Odd b) (ho' : Odd m) :
    Vector b m := by
  by_cases h0 : b ≤ 141
  · exact cert_ve101 (by omega) h0 hm ho ho'
  by_cases h1 : b ≤ 239
  · exact cert_ve142 (by omega) h1 hm ho ho'
  by_cases h2 : b ≤ 434
  · exact cert_ve240 (by omega) h2 hm ho ho'
  exact cert_ve435 (by omega) hm ho ho'

theorem cert_vo101 {b m : ℕ} (hb : 101 ≤ b) (hu : b ≤ 104)
    (hm : m = b-2) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 101) (B := 104) (r := 0) (a := 9801980198) (A := 9807692308)
    (q := 3854625551) (J := 6) (Z := 23281862284) (Y := 13190439989) (M := 99)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_vo101 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

theorem cert_vo105 {b m : ℕ} (hb : 105 ≤ b) (hu : b ≤ 110)
    (hm : m = b-2) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 105) (B := 110) (r := 0) (a := 9809523809) (A := 9818181819)
    (q := 3854625551) (J := 6) (Z := 23273535928) (Y := 13221214703) (M := 103)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_vo105 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

theorem cert_vo111 {b m : ℕ} (hb : 111 ≤ b) (hu : b ≤ 121)
    (hm : m = b-2) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 111) (B := 121) (r := 0) (a := 9819819819) (A := 9834710744)
    (q := 3854625551) (J := 6) (Z := 23266658128) (Y := 13265370330) (M := 109)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_vo111 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

theorem cert_vo122 {b m : ℕ} (hb : 122 ≤ b) (hu : b ≤ 142)
    (hm : m = b-2) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 122) (B := 142) (r := 0) (a := 9836065573) (A := 9859154930)
    (q := 3854625551) (J := 6) (Z := 23261667507) (Y := 13340791288) (M := 120)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_vo122 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

theorem cert_vo143 {b m : ℕ} (hb : 143 ≤ b) (hu : b ≤ 181)
    (hm : m = b-2) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 143) (B := 181) (r := 0) (a := 9860139860) (A := 9889502763)
    (q := 3854625551) (J := 6) (Z := 23266958200) (Y := 13468528892) (M := 141)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_vo143 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

theorem cert_vo182 {b m : ℕ} (hb : 182 ≤ b) (hu : b ≤ 259)
    (hm : m = b-2) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 182) (B := 259) (r := 0) (a := 9890109890) (A := 9922779923)
    (q := 3854625551) (J := 6) (Z := 23320471033) (Y := 13664831577) (M := 180)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_vo182 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

theorem cert_vo260 {b m : ℕ} (hb : 260 ≤ b) (hu : b ≤ 434)
    (hm : m = b-2) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 260) (B := 434) (r := 0) (a := 9923076923) (A := 9953917051)
    (q := 3854625551) (J := 6) (Z := 23520799528) (Y := 13960417319) (M := 258)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_vo260 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

theorem cert_vo435 {b m : ℕ} (hb : 435 ≤ b)
    (hm : m = b-2) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 435) (B := 0) (r := 14) (a := 9954022988) (A := 10000000000)
    (q := 3125000000) (J := 6) (Z := 28996557645) (Y := 14398238242) (M := 433)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_vo435 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

set_option maxHeartbeats 900000 in
theorem range_vo {b m : ℕ} (hb : 101 ≤ b) (hm : m = b-2) (ho : Odd b) (ho' : Odd m) :
    Vector b m := by
  by_cases h0 : b ≤ 104
  · exact cert_vo101 (by omega) h0 hm ho ho'
  by_cases h1 : b ≤ 110
  · exact cert_vo105 (by omega) h1 hm ho ho'
  by_cases h2 : b ≤ 121
  · exact cert_vo111 (by omega) h2 hm ho ho'
  by_cases h3 : b ≤ 142
  · exact cert_vo122 (by omega) h3 hm ho ho'
  by_cases h4 : b ≤ 181
  · exact cert_vo143 (by omega) h4 hm ho ho'
  by_cases h5 : b ≤ 259
  · exact cert_vo182 (by omega) h5 hm ho ho'
  by_cases h6 : b ≤ 434
  · exact cert_vo260 (by omega) h6 hm ho ho'
  exact cert_vo435 (by omega) hm ho ho'

theorem cert_vm0 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9800000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 10000000000*b) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 4000) (B := 0) (r := 12) (a := 9800000000) (A := 10000000000)
    (q := 3365384615) (J := 6) (Z := 27610800712) (Y := 16448397752) (M := 3920)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_vm0 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

theorem cert_vm1 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9600000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9800000000*b) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 4000) (B := 0) (r := 12) (a := 9600000000) (A := 9800000000)
    (q := 3365384615) (J := 6) (Z := 28163521801) (Y := 16448397752) (M := 3840)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_vm1 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

set_option maxHeartbeats 900000 in
theorem range_vm {b m : ℕ} (hb : 4000 ≤ b) (hm : 24*b ≤ 25*m ∧ m ≤ b) (ho : Odd b) (ho' : Odd m) :
    Vector b m := by
  by_cases h0 : 9800000000*b ≤ m*10000000000
  · exact cert_vm0 (by omega) (by omega) ho ho'
  exact cert_vm1 (by omega) (by omega) ho ho'


end PCMom

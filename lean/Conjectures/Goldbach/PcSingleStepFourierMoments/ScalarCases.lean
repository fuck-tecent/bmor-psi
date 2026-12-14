import Conjectures.Goldbach.PcSingleStepFourierMoments.CoverT
import Conjectures.Goldbach.PcSingleStepFourierMoments.Adjacent

namespace PCMom

theorem cert_eq100 {b m : ℕ} (hb : 100 ≤ b) (hu : b ≤ 204)
    (hm : m = b) : Scalar b m := by
  refine viaScalar (b₀ := 100) (B := 204) (r := 0) (a := 10000000000) (A := 10000000000)
    (q := 3431372549) (J := 6) (Z := 25696972494) (R := 10607181496)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_eq100
  constructor <;> norm_num only [D] <;> omega

theorem cert_eq205 {b m : ℕ} (hb : 205 ≤ b)
    (hm : m = b) : Scalar b m := by
  refine viaScalar (b₀ := 205) (B := 0) (r := 8) (a := 10000000000) (A := 10000000000)
    (q := 3431372549) (J := 6) (Z := 25804397869) (R := 10705093119)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_eq205
  constructor <;> norm_num only [D] <;> omega

set_option maxHeartbeats 900000 in
theorem range_eq {b m : ℕ} (hb : 100 ≤ b) (hm : m = b) :
    Scalar b m := by
  by_cases h0 : b ≤ 204
  · exact cert_eq100 (by omega) h0 hm
  exact cert_eq205 (by omega) hm

theorem cert_one100 {b m : ℕ} (hb : 100 ≤ b) (hu : b ≤ 117)
    (hm : m = b-1) : Scalar b m := by
  refine viaScalar (b₀ := 100) (B := 117) (r := 0) (a := 9900000000) (A := 9914529915)
    (q := 3431372549) (J := 6) (Z := 25894758204) (R := 10607181496)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_one100
  constructor <;> norm_num only [D] <;> omega

theorem cert_one118 {b m : ℕ} (hb : 118 ≤ b) (hu : b ≤ 140)
    (hm : m = b-1) : Scalar b m := by
  refine viaScalar (b₀ := 118) (B := 140) (r := 0) (a := 9915254237) (A := 9928571429)
    (q := 3431372549) (J := 6) (Z := 25863567114) (R := 10629677531)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_one118
  constructor <;> norm_num only [D] <;> omega

theorem cert_one141 {b m : ℕ} (hb : 141 ≤ b) (hu : b ≤ 172)
    (hm : m = b-1) : Scalar b m := by
  refine viaScalar (b₀ := 141) (B := 172) (r := 0) (a := 9929078014) (A := 9941860466)
    (q := 3431372549) (J := 6) (Z := 25842956166) (R := 10653934063)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_one141
  constructor <;> norm_num only [D] <;> omega

theorem cert_one173 {b m : ℕ} (hb : 173 ≤ b) (hu : b ≤ 223)
    (hm : m = b-1) : Scalar b m := by
  refine viaScalar (b₀ := 173) (B := 223) (r := 0) (a := 9942196531) (A := 9955156951)
    (q := 3431372549) (J := 6) (Z := 25837640119) (R := 10681862667)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_one173
  constructor <;> norm_num only [D] <;> omega

theorem cert_one224 {b m : ℕ} (hb : 224 ≤ b) (hu : b ≤ 309)
    (hm : m = b-1) : Scalar b m := by
  refine viaScalar (b₀ := 224) (B := 309) (r := 0) (a := 9955357142) (A := 9967637541)
    (q := 3431372549) (J := 6) (Z := 25856404789) (R := 10717245387)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_one224
  constructor <;> norm_num only [D] <;> omega

theorem cert_one310 {b m : ℕ} (hb : 310 ≤ b) (hu : b ≤ 439)
    (hm : m = b-1) : Scalar b m := by
  refine viaScalar (b₀ := 310) (B := 439) (r := 0) (a := 9967741935) (A := 9977220957)
    (q := 3431372549) (J := 6) (Z := 25908009162) (R := 10761911830)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_one310
  constructor <;> norm_num only [D] <;> omega

theorem cert_one440 {b m : ℕ} (hb : 440 ≤ b) (hu : b ≤ 654)
    (hm : m = b-1) : Scalar b m := by
  refine viaScalar (b₀ := 440) (B := 654) (r := 0) (a := 9977272727) (A := 9984709481)
    (q := 3070175439) (J := 6) (Z := 28791842022) (R := 10810261365)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_one440
  constructor <;> norm_num only [D] <;> omega

theorem cert_one655 {b m : ℕ} (hb : 655 ≤ b)
    (hm : m = b-1) : Scalar b m := by
  refine viaScalar (b₀ := 655) (B := 0) (r := 8) (a := 9984732824) (A := 10000000000)
    (q := 3431372549) (J := 6) (Z := 25821961318) (R := 10865454278)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_one655
  constructor <;> norm_num only [D] <;> omega

set_option maxHeartbeats 900000 in
theorem range_one {b m : ℕ} (hb : 100 ≤ b) (hm : m = b-1) :
    Scalar b m := by
  by_cases h0 : b ≤ 117
  · exact cert_one100 (by omega) h0 hm
  by_cases h1 : b ≤ 140
  · exact cert_one118 (by omega) h1 hm
  by_cases h2 : b ≤ 172
  · exact cert_one141 (by omega) h2 hm
  by_cases h3 : b ≤ 223
  · exact cert_one173 (by omega) h3 hm
  by_cases h4 : b ≤ 309
  · exact cert_one224 (by omega) h4 hm
  by_cases h5 : b ≤ 439
  · exact cert_one310 (by omega) h5 hm
  by_cases h6 : b ≤ 654
  · exact cert_one440 (by omega) h6 hm
  exact cert_one655 (by omega) hm

theorem cert_two115 {b m : ℕ} (hb : 115 ≤ b) (hu : b ≤ 118)
    (hm : m = b-2) : Scalar b m := by
  refine viaScalar (b₀ := 115) (B := 118) (r := 0) (a := 9826086956) (A := 9830508475)
    (q := 3301886792) (J := 7) (Z := 27082845229) (R := 10626174227)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_two115
  constructor <;> norm_num only [D] <;> omega

theorem cert_two119 {b m : ℕ} (hb : 119 ≤ b) (hu : b ≤ 124)
    (hm : m = b-2) : Scalar b m := by
  refine viaScalar (b₀ := 119) (B := 124) (r := 0) (a := 9831932773) (A := 9838709678)
    (q := 3301886792) (J := 7) (Z := 27068472961) (R := 10630825784)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_two119
  constructor <;> norm_num only [D] <;> omega

theorem cert_two125 {b m : ℕ} (hb : 125 ≤ b) (hu : b ≤ 133)
    (hm : m = b-2) : Scalar b m := by
  refine viaScalar (b₀ := 125) (B := 133) (r := 0) (a := 9840000000) (A := 9849624061)
    (q := 3301886792) (J := 7) (Z := 27049039471) (R := 10637521433)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_two125
  constructor <;> norm_num only [D] <;> omega

theorem cert_two134 {b m : ℕ} (hb : 134 ≤ b) (hu : b ≤ 148)
    (hm : m = b-2) : Scalar b m := by
  refine viaScalar (b₀ := 134) (B := 148) (r := 0) (a := 9850746268) (A := 9864864865)
    (q := 3301886792) (J := 7) (Z := 27024787608) (R := 10646992335)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_two134
  constructor <;> norm_num only [D] <;> omega

theorem cert_two149 {b m : ℕ} (hb : 149 ≤ b) (hu : b ≤ 173)
    (hm : m = b-2) : Scalar b m := by
  refine viaScalar (b₀ := 149) (B := 173) (r := 0) (a := 9865771812) (A := 9884393064)
    (q := 3301886792) (J := 7) (Z := 26993071975) (R := 10661462513)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_two149
  constructor <;> norm_num only [D] <;> omega

theorem cert_two174 {b m : ℕ} (hb : 174 ≤ b) (hu : b ≤ 213)
    (hm : m = b-2) : Scalar b m := by
  refine viaScalar (b₀ := 174) (B := 213) (r := 0) (a := 9885057471) (A := 9906103287)
    (q := 3301886792) (J := 7) (Z := 26956642722) (R := 10682650755)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_two174
  constructor <;> norm_num only [D] <;> omega

theorem cert_two214 {b m : ℕ} (hb : 214 ≤ b) (hu : b ≤ 269)
    (hm : m = b-2) : Scalar b m := by
  refine viaScalar (b₀ := 214) (B := 269) (r := 0) (a := 9906542056) (A := 9925650558)
    (q := 3301886792) (J := 7) (Z := 26922193809) (R := 10710982168)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_two214
  constructor <;> norm_num only [D] <;> omega

theorem cert_two270 {b m : ℕ} (hb : 270 ≤ b) (hu : b ≤ 344)
    (hm : m = b-2) : Scalar b m := by
  refine viaScalar (b₀ := 270) (B := 344) (r := 0) (a := 9925925925) (A := 9941860466)
    (q := 3301886792) (J := 7) (Z := 26904152373) (R := 10742898096)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_two270
  constructor <;> norm_num only [D] <;> omega

theorem cert_two345 {b m : ℕ} (hb : 345 ≤ b) (hu : b ≤ 449)
    (hm : m = b-2) : Scalar b m := by
  refine viaScalar (b₀ := 345) (B := 449) (r := 0) (a := 9942028985) (A := 9955456571)
    (q := 3301886792) (J := 7) (Z := 26911890952) (R := 10776657597)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_two345
  constructor <;> norm_num only [D] <;> omega

theorem cert_two450 {b m : ℕ} (hb : 450 ≤ b) (hu : b ≤ 579)
    (hm : m = b-2) : Scalar b m := by
  refine viaScalar (b₀ := 450) (B := 579) (r := 0) (a := 9955555555) (A := 9965457686)
    (q := 3301886792) (J := 7) (Z := 26940598906) (R := 10813371412)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_two450
  constructor <;> norm_num only [D] <;> omega

theorem cert_two580 {b m : ℕ} (hb : 580 ≤ b) (hu : b ≤ 749)
    (hm : m = b-2) : Scalar b m := by
  refine viaScalar (b₀ := 580) (B := 749) (r := 0) (a := 9965517241) (A := 9973297731)
    (q := 3301886792) (J := 7) (Z := 27001312858) (R := 10848554580)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_two580
  constructor <;> norm_num only [D] <;> omega

theorem cert_two750 {b m : ℕ} (hb : 750 ≤ b)
    (hm : m = b-2) : Scalar b m := by
  refine viaScalar (b₀ := 750) (B := 0) (r := 9) (a := 9973333333) (A := 10000000000)
    (q := 3301886792) (J := 7) (Z := 26823229861) (R := 10884307032)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_two750
  constructor <;> norm_num only [D] <;> omega

set_option maxHeartbeats 900000 in
theorem range_two {b m : ℕ} (hb : 115 ≤ b) (hm : m = b-2) :
    Scalar b m := by
  by_cases h0 : b ≤ 118
  · exact cert_two115 (by omega) h0 hm
  by_cases h1 : b ≤ 124
  · exact cert_two119 (by omega) h1 hm
  by_cases h2 : b ≤ 133
  · exact cert_two125 (by omega) h2 hm
  by_cases h3 : b ≤ 148
  · exact cert_two134 (by omega) h3 hm
  by_cases h4 : b ≤ 173
  · exact cert_two149 (by omega) h4 hm
  by_cases h5 : b ≤ 213
  · exact cert_two174 (by omega) h5 hm
  by_cases h6 : b ≤ 269
  · exact cert_two214 (by omega) h6 hm
  by_cases h7 : b ≤ 344
  · exact cert_two270 (by omega) h7 hm
  by_cases h8 : b ≤ 449
  · exact cert_two345 (by omega) h8 hm
  by_cases h9 : b ≤ 579
  · exact cert_two450 (by omega) h9 hm
  by_cases h10 : b ≤ 749
  · exact cert_two580 (by omega) h10 hm
  exact cert_two750 (by omega) hm

theorem cert_multiA00 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9950000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 10000000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 9) (a := 9950000000) (A := 10000000000)
    (q := 3301886792) (J := 6) (Z := 26876601309) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiA00
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiA01 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9910000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9950000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 9) (a := 9910000000) (A := 9950000000)
    (q := 3301886792) (J := 6) (Z := 26984129473) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiA01
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiA1 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9840000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9910000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 10) (a := 9840000000) (A := 9910000000)
    (q := 3070175439) (J := 6) (Z := 29160896545) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiA1
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiA2 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9790000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9840000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 10) (a := 9790000000) (A := 9840000000)
    (q := 3070175439) (J := 6) (Z := 29308856811) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiA2
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiA3 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9750000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9790000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 10) (a := 9750000000) (A := 9790000000)
    (q := 3070175439) (J := 6) (Z := 29428317541) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiA3
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiA4 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9715000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9750000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 10) (a := 9715000000) (A := 9750000000)
    (q := 3070175439) (J := 6) (Z := 29533652940) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiA4
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiB0 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9690000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9715000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 14) (a := 9690000000) (A := 9715000000)
    (q := 2651515152) (J := 12) (Z := 34184174597) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiB0
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiB1 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9670000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9690000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 14) (a := 9670000000) (A := 9690000000)
    (q := 2651515152) (J := 12) (Z := 34254625635) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiB1
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiB2 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9655000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9670000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 14) (a := 9655000000) (A := 9670000000)
    (q := 2651515152) (J := 12) (Z := 34307655214) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiB2
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiB30 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9648000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9655000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 17) (a := 9648000000) (A := 9655000000)
    (q := 2364864865) (J := 16) (Z := 38442443745) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiB30
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiB31 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9642000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9648000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 17) (a := 9642000000) (A := 9648000000)
    (q := 2364864865) (J := 16) (Z := 38466312037) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiB31
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiC0 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9632000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9642000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 19) (a := 9632000000) (A := 9642000000)
    (q := 2215189873) (J := 20) (Z := 41086011568) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiC0
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiC1 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9624000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9632000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 19) (a := 9624000000) (A := 9632000000)
    (q := 2215189873) (J := 20) (Z := 41120107026) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiC1
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiC2 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9618000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9624000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 19) (a := 9618000000) (A := 9624000000)
    (q := 2215189873) (J := 20) (Z := 41145715834) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiC2
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiC3 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9613000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9618000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 19) (a := 9613000000) (A := 9618000000)
    (q := 2215189873) (J := 20) (Z := 41167080123) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiC3
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiC40 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9611000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9613000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 20) (a := 9611000000) (A := 9613000000)
    (q := 2187500000) (J := 20) (Z := 41693211565) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiC40
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiC41 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9609000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9611000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 20) (a := 9609000000) (A := 9611000000)
    (q := 2187500000) (J := 20) (Z := 41701875664) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiC41
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiD0 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9606000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9609000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 29) (a := 9606000000) (A := 9609000000)
    (q := 1804123711) (J := 43) (Z := 50532784605) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiD0
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiD1 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9604000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9606000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 29) (a := 9604000000) (A := 9606000000)
    (q := 1804123711) (J := 43) (Z := 50543300423) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiD1
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiD2 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9602000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9604000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 29) (a := 9602000000) (A := 9604000000)
    (q := 1804123711) (J := 43) (Z := 50553820622) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiD2
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiD3 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9601000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9602000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 29) (a := 9601000000) (A := 9602000000)
    (q := 1804123711) (J := 43) (Z := 50559082365) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiD3
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiD4 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9600000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9601000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 29) (a := 9600000000) (A := 9601000000)
    (q := 1804123711) (J := 43) (Z := 50564345203) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiD4
  constructor <;> norm_num only [D] <;> omega

set_option maxHeartbeats 900000 in
theorem range_multi {b m : ℕ} (hb : 4000 ≤ b) (hm : 24*b ≤ 25*m ∧ m ≤ b) :
    Scalar b m := by
  by_cases h0 : 9950000000*b ≤ m*10000000000
  · exact cert_multiA00 (by omega) (by omega)
  by_cases h1 : 9910000000*b ≤ m*10000000000
  · exact cert_multiA01 (by omega) (by omega)
  by_cases h2 : 9840000000*b ≤ m*10000000000
  · exact cert_multiA1 (by omega) (by omega)
  by_cases h3 : 9790000000*b ≤ m*10000000000
  · exact cert_multiA2 (by omega) (by omega)
  by_cases h4 : 9750000000*b ≤ m*10000000000
  · exact cert_multiA3 (by omega) (by omega)
  by_cases h5 : 9715000000*b ≤ m*10000000000
  · exact cert_multiA4 (by omega) (by omega)
  by_cases h6 : 9690000000*b ≤ m*10000000000
  · exact cert_multiB0 (by omega) (by omega)
  by_cases h7 : 9670000000*b ≤ m*10000000000
  · exact cert_multiB1 (by omega) (by omega)
  by_cases h8 : 9655000000*b ≤ m*10000000000
  · exact cert_multiB2 (by omega) (by omega)
  by_cases h9 : 9648000000*b ≤ m*10000000000
  · exact cert_multiB30 (by omega) (by omega)
  by_cases h10 : 9642000000*b ≤ m*10000000000
  · exact cert_multiB31 (by omega) (by omega)
  by_cases h11 : 9632000000*b ≤ m*10000000000
  · exact cert_multiC0 (by omega) (by omega)
  by_cases h12 : 9624000000*b ≤ m*10000000000
  · exact cert_multiC1 (by omega) (by omega)
  by_cases h13 : 9618000000*b ≤ m*10000000000
  · exact cert_multiC2 (by omega) (by omega)
  by_cases h14 : 9613000000*b ≤ m*10000000000
  · exact cert_multiC3 (by omega) (by omega)
  by_cases h15 : 9611000000*b ≤ m*10000000000
  · exact cert_multiC40 (by omega) (by omega)
  by_cases h16 : 9609000000*b ≤ m*10000000000
  · exact cert_multiC41 (by omega) (by omega)
  by_cases h17 : 9606000000*b ≤ m*10000000000
  · exact cert_multiD0 (by omega) (by omega)
  by_cases h18 : 9604000000*b ≤ m*10000000000
  · exact cert_multiD1 (by omega) (by omega)
  by_cases h19 : 9602000000*b ≤ m*10000000000
  · exact cert_multiD2 (by omega) (by omega)
  by_cases h20 : 9601000000*b ≤ m*10000000000
  · exact cert_multiD3 (by omega) (by omega)
  exact cert_multiD4 (by omega) (by omega)


end PCMom

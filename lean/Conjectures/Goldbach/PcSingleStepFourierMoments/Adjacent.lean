import Conjectures.Goldbach.PcSingleStepFourierMoments.Scalar
import Conjectures.Goldbach.PcSingleStepFourierMoments.CoverS

namespace PCMom

theorem adj100 : Scalar 100 98 :=
  viaDirect (R := 10607181496) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm100

theorem adj101 : Scalar 101 99 :=
  viaDirect (R := 10608532557) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm101

theorem adj102 : Scalar 102 100 :=
  viaDirect (R := 10609870477) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm102

theorem adj103 : Scalar 103 101 :=
  viaDirect (R := 10611195511) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm103

theorem adj104 : Scalar 104 102 :=
  viaDirect (R := 10612507904) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm104

theorem adj105 : Scalar 105 103 :=
  viaDirect (R := 10613807899) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm105

theorem adj106 : Scalar 106 104 :=
  viaDirect (R := 10615095729) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm106

theorem adj107 : Scalar 107 105 :=
  viaDirect (R := 10616371620) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm107

theorem adj108 : Scalar 108 106 :=
  viaDirect (R := 10617635793) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm108

theorem adj109 : Scalar 109 107 :=
  viaDirect (R := 10618888463) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm109

theorem adj110 : Scalar 110 108 :=
  viaDirect (R := 10620129839) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm110

theorem adj111 : Scalar 111 109 :=
  viaDirect (R := 10621360124) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm111

theorem adj112 : Scalar 112 110 :=
  viaDirect (R := 10622579515) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm112

theorem adj113 : Scalar 113 111 :=
  viaDirect (R := 10623788205) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm113

theorem adj114 : Scalar 114 112 :=
  viaDirect (R := 10624986382) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm114

theorem short {b m : ℕ} (hb : 100 ≤ b) (ht : b < 115) (hm : m = b-2) :
    Scalar b m := by
  subst m
  have h : b ≤ 114 := by omega
  interval_cases b
  · exact adj100
  · exact adj101
  · exact adj102
  · exact adj103
  · exact adj104
  · exact adj105
  · exact adj106
  · exact adj107
  · exact adj108
  · exact adj109
  · exact adj110
  · exact adj111
  · exact adj112
  · exact adj113
  · exact adj114

end PCMom

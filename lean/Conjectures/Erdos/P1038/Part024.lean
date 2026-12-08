import Conjectures.Erdos.P1038.Part023

/-
External proof source: Shouqiao Wang; plby/lean-proofs revision 8822f7ddef30fadbd92e1c6ab4ed897af356af5e.
Public snapshot: https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e
MIT License

Copyright (c) 2026 Shouqiao Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk15_certified :
    TailQBox.PositiveCoverCertified 20
      (1 / 10) (3948311479658663252901 / 40000000000000000000000) (positiveBoxes.drop 75) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem negative_cover_mono_start {terms : Nat}
    {finish start start' : Rat} {boxes : List TailQBox}
    (hstart : start ≤ start')
    (hcover : TailQBox.NegativeCoverCertified terms finish start boxes) :
    TailQBox.NegativeCoverCertified terms finish start' boxes := by
  cases boxes with
  | nil => simp [TailQBox.NegativeCoverCertified] at hcover
  | cons B Bs =>
      cases Bs with
      | nil =>
          simp only [TailQBox.NegativeCoverCertified] at hcover ⊢
          exact ⟨hcover.1.trans hstart, hcover.2⟩
      | cons B' Bs =>
          simp only [TailQBox.NegativeCoverCertified] at hcover ⊢
          exact ⟨hcover.1.trans hstart, hcover.2⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem negative_cover_append {terms : Nat}
    {finish mid start : Rat} {left right : List TailQBox}
    (hleft : TailQBox.NegativeCoverCertified terms mid start left)
    (hright : TailQBox.NegativeCoverCertified terms finish mid right) :
    TailQBox.NegativeCoverCertified terms finish start (left ++ right) := by
  induction left generalizing start with
  | nil => simp [TailQBox.NegativeCoverCertified] at hleft
  | cons B Bs ih =>
      cases Bs with
      | nil =>
          cases right with
          | nil => simp [TailQBox.NegativeCoverCertified] at hright
          | cons C Cs =>
              simp only [List.cons_append, List.nil_append,
                TailQBox.NegativeCoverCertified] at hleft ⊢
              exact ⟨hleft.1, hleft.2.1,
                negative_cover_mono_start hleft.2.2 hright⟩
      | cons B' Bs =>
          simp only [List.cons_append,
            TailQBox.NegativeCoverCertified] at hleft ⊢
          exact ⟨hleft.1, hleft.2.1, ih hleft.2.2⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem positive_cover_mono_start {terms : Nat}
    {finish start start' : Rat} {boxes : List TailQBox}
    (hstart : start ≤ start')
    (hcover : TailQBox.PositiveCoverCertified terms finish start boxes) :
    TailQBox.PositiveCoverCertified terms finish start' boxes := by
  cases boxes with
  | nil => simp [TailQBox.PositiveCoverCertified] at hcover
  | cons B Bs =>
      cases Bs with
      | nil =>
          simp only [TailQBox.PositiveCoverCertified] at hcover ⊢
          exact ⟨hcover.1.trans hstart, hcover.2⟩
      | cons B' Bs =>
          simp only [TailQBox.PositiveCoverCertified] at hcover ⊢
          exact ⟨hcover.1.trans hstart, hcover.2⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem positive_cover_append {terms : Nat}
    {finish mid start : Rat} {left right : List TailQBox}
    (hleft : TailQBox.PositiveCoverCertified terms mid start left)
    (hright : TailQBox.PositiveCoverCertified terms finish mid right) :
    TailQBox.PositiveCoverCertified terms finish start (left ++ right) := by
  induction left generalizing start with
  | nil => simp [TailQBox.PositiveCoverCertified] at hleft
  | cons B Bs ih =>
      cases Bs with
      | nil =>
          cases right with
          | nil => simp [TailQBox.PositiveCoverCertified] at hright
          | cons C Cs =>
              simp only [List.cons_append, List.nil_append,
                TailQBox.PositiveCoverCertified] at hleft ⊢
              exact ⟨hleft.1, hleft.2.1,
                positive_cover_mono_start hleft.2.2 hright⟩
      | cons B' Bs =>
          simp only [List.cons_append,
            TailQBox.PositiveCoverCertified] at hleft ⊢
          exact ⟨hleft.1, hleft.2.1, ih hleft.2.2⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem negativeCover_certified :
    TailQBox.NegativeCoverCertified 20
      (240189709838717 / 10 ^ 16) tailQ negativeBoxes := by
  have h := negative_cover_append negativeCoverChunk0_certified
      (negative_cover_append negativeCoverChunk1_certified
      (negative_cover_append negativeCoverChunk2_certified
      (negative_cover_append negativeCoverChunk3_certified
      (negative_cover_append negativeCoverChunk4_certified
      (negative_cover_append negativeCoverChunk5_certified
      (negative_cover_append negativeCoverChunk6_certified
      (negative_cover_append negativeCoverChunk7_certified
      (negative_cover_append negativeCoverChunk8_certified
      (negative_cover_append negativeCoverChunk9_certified
      (negative_cover_append negativeCoverChunk10_certified
      (negative_cover_append negativeCoverChunk11_certified
      (negative_cover_append negativeCoverChunk12_certified
      (negativeCoverChunk13_certified)))))))))))))
  simpa [negativeBoxes] using! h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem positiveCover_certified :
    TailQBox.PositiveCoverCertified 20 (1 / 10)
      (274644706879705 / 10 ^ 16) positiveBoxes := by
  have h := positive_cover_append positiveCoverChunk0_certified
      (positive_cover_append positiveCoverChunk1_certified
      (positive_cover_append positiveCoverChunk2_certified
      (positive_cover_append positiveCoverChunk3_certified
      (positive_cover_append positiveCoverChunk4_certified
      (positive_cover_append positiveCoverChunk5_certified
      (positive_cover_append positiveCoverChunk6_certified
      (positive_cover_append positiveCoverChunk7_certified
      (positive_cover_append positiveCoverChunk8_certified
      (positive_cover_append positiveCoverChunk9_certified
      (positive_cover_append positiveCoverChunk10_certified
      (positive_cover_append positiveCoverChunk11_certified
      (positive_cover_append positiveCoverChunk12_certified
      (positive_cover_append positiveCoverChunk13_certified
      (positive_cover_append positiveCoverChunk14_certified
      (positiveCoverChunk15_certified)))))))))))))))
  simpa [positiveBoxes] using! h
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutRegularSignCover
def negativeStart : Rat := tailQ
def negativeFinish : Rat := 240189709838717 / 10 ^ 16
def positiveStart : Rat := 274644706879705 / 10 ^ 16
def positiveFinish : Rat := 1 / 10
theorem lambdaDerivativeFormula_neg_regular {q : ℝ}
    (hq : (negativeStart : ℝ) ≤ q ∧ q ≤ (negativeFinish : ℝ)) :
    LambdaDerivativeFormula q < 0 := by
  exact TailQBox.derivative_negative_of_cover
    OneCutTailQCandidates.negativeCover_certified hq
theorem lambdaDerivativeFormula_pos_regular {q : ℝ}
    (hq : (positiveStart : ℝ) ≤ q ∧ q ≤ (positiveFinish : ℝ)) :
    0 < LambdaDerivativeFormula q := by
  exact TailQBox.derivative_positive_of_cover
    OneCutTailQCandidates.positiveCover_certified hq
end OneCutRegularSignCover
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutStationaryBox
set_option maxRecDepth 100000 in
def qCenterRat : Rat :=
  2571553686652745032257637166391965344 / 10 ^ 38
set_option maxRecDepth 100000 in
def qRadiusRat : Rat := 1 / 10 ^ 31
set_option maxRecDepth 100000 in
def qLeftRat : Rat := qCenterRat - qRadiusRat
set_option maxRecDepth 100000 in
def qRightRat : Rat := qCenterRat + qRadiusRat
set_option maxRecDepth 100000 in
def stationaryBroad (q : Rat) : BulkBox :=
  { q := RatInterval.point q
    zp :=
      ⟨459328250456373452918215 / 10 ^ 24,
        459328250456373452918216 / 10 ^ 24⟩
    zm :=
      ⟨1425299118949901221706180 / 10 ^ 24,
        1425299118949901221706181 / 10 ^ 24⟩ }
set_option maxRecDepth 100000 in
def leftNewton : NewtonBulkBox :=
  { broad := stationaryBroad qLeftRat
    plus :=
      { center := 459328250456373452918215392771 / 10 ^ 30
        tight :=
          ⟨45932825045637345291821539277060 / 10 ^ 32,
            45932825045637345291821539277061 / 10 ^ 32⟩ }
    minus :=
      { center := 1425299118949901221706180796514 / 10 ^ 30
        tight :=
          ⟨142529911894990122170618079651392 / 10 ^ 32,
            142529911894990122170618079651393 / 10 ^ 32⟩ } }
set_option maxRecDepth 100000 in
def rightNewton : NewtonBulkBox :=
  { broad := stationaryBroad qRightRat
    plus :=
      { center := 459328250456373452918215392770 / 10 ^ 30
        tight :=
          ⟨45932825045637345291821539277024 / 10 ^ 32,
            45932825045637345291821539277025 / 10 ^ 32⟩ }
    minus :=
      { center := 1425299118949901221706180796514 / 10 ^ 30
        tight :=
          ⟨142529911894990122170618079651395 / 10 ^ 32,
            142529911894990122170618079651396 / 10 ^ 32⟩ } }
set_option maxRecDepth 100000 in
def stationaryNewton : NewtonBulkBox :=
  { broad :=
      { q := ⟨qLeftRat, qRightRat⟩
        zp :=
          ⟨459328250456373452918215 / 10 ^ 24,
            459328250456373452918216 / 10 ^ 24⟩
        zm :=
          ⟨1425299118949901221706180 / 10 ^ 24,
            1425299118949901221706181 / 10 ^ 24⟩ }
    plus :=
      { center := 459328250456373452918215392770 / 10 ^ 30
        tight :=
          ⟨459328250456373452918215392770 / 10 ^ 30 - 4 / 10 ^ 32,
            459328250456373452918215392770 / 10 ^ 30 + 90 / 10 ^ 32⟩ }
    minus :=
      { center := 1425299118949901221706180796514 / 10 ^ 30
        tight :=
          ⟨1425299118949901221706180796514 / 10 ^ 30 - 133 / 10 ^ 32,
            1425299118949901221706180796514 / 10 ^ 30 + 121 / 10 ^ 32⟩ } }
set_option maxRecDepth 100000 in
theorem left_certified : leftNewton.Certified 80 6 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem right_certified : rightNewton.Certified 80 6 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem left_derivative_negative :
    leftNewton.TightNegativeCertified 80 6 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem right_derivative_positive :
    rightNewton.TightPositiveCertified 80 6 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem stationary_certified : stationaryNewton.Certified 80 6 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem stationary_value_certified :
    stationaryNewton.LambdaBetweenCertified 80 6
      lambdaLowerRat lambdaUpperRat := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem derivative_negative_at_left :
    LambdaDerivativeFormula (qLeftRat : ℝ) < 0 := by
  apply leftNewton.lambdaDerivativeFormula_neg_of_tight_certified
    left_derivative_negative
  exact RatInterval.point_contains qLeftRat
set_option maxRecDepth 100000 in
theorem derivative_positive_at_right :
    0 < LambdaDerivativeFormula (qRightRat : ℝ) := by
  apply rightNewton.lambdaDerivativeFormula_pos_of_tight_certified
    right_derivative_positive
  exact RatInterval.point_contains qRightRat
set_option maxRecDepth 100000 in
theorem lambda_between_at_stationary_interval {q : ℝ}
    (hq : (qLeftRat : ℝ) ≤ q ∧ q ≤ (qRightRat : ℝ)) :
    (lambdaLowerRat : ℝ) < Lambda q ∧
      Lambda q < (lambdaUpperRat : ℝ) := by
  exact stationaryNewton.lambda_between_of_certified
    stationary_value_certified hq
end OneCutStationaryBox
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
open OneCutStationaryBox
namespace OneCutStationaryPoint
set_option maxRecDepth 100000 in
theorem stationary_second_positive_certified :
    stationaryNewton.SecondPositiveCertified 80 6 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem qLeft_lt_qRight : (qLeftRat : ℝ) < (qRightRat : ℝ) := by
  norm_num [qLeftRat, qRightRat, qCenterRat, qRadiusRat]
set_option maxRecDepth 100000 in
private theorem stationary_contains {q : ℝ}
    (hq : q ∈ Icc (qLeftRat : ℝ) (qRightRat : ℝ)) :
    stationaryNewton.broad.q.Contains q := by
  exact hq
set_option maxRecDepth 100000 in
theorem continuousOn_lambdaDerivativeFormula_stationary :
    ContinuousOn LambdaDerivativeFormula
      (Icc (qLeftRat : ℝ) (qRightRat : ℝ)) := by
  intro q hq
  exact (stationaryNewton.lambdaDerivativeFormula_continuousAt_of_certified
    stationary_second_positive_certified (stationary_contains hq)).continuousWithinAt
set_option maxRecDepth 100000 in
theorem strictMonoOn_lambdaDerivativeFormula_stationary :
    StrictMonoOn LambdaDerivativeFormula
      (Icc (qLeftRat : ℝ) (qRightRat : ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    continuousOn_lambdaDerivativeFormula_stationary
  intro q hq
  exact stationaryNewton.lambdaDerivativeFormula_deriv_pos_of_certified
    stationary_second_positive_certified
    (stationary_contains (interior_subset hq))
set_option maxRecDepth 100000 in
theorem existsUnique_stationaryPoint :
    ∃! c : ℝ,
      c ∈ Ioo (qLeftRat : ℝ) (qRightRat : ℝ) ∧
        LambdaDerivativeFormula c = 0 := by
  have hzeroMem : (0 : ℝ) ∈
      Icc (LambdaDerivativeFormula (qLeftRat : ℝ))
        (LambdaDerivativeFormula (qRightRat : ℝ)) :=
    ⟨OneCutStationaryBox.derivative_negative_at_left.le,
      OneCutStationaryBox.derivative_positive_at_right.le⟩
  obtain ⟨c, hcIcc, hzero⟩ :=
    (intermediate_value_Icc qLeft_lt_qRight.le
      continuousOn_lambdaDerivativeFormula_stationary) hzeroMem
  have hcLeft : (qLeftRat : ℝ) < c := by
    refine lt_of_le_of_ne hcIcc.1 ?_
    intro heq
    rw [← heq] at hzero
    linarith [OneCutStationaryBox.derivative_negative_at_left]
  have hcRight : c < (qRightRat : ℝ) := by
    refine lt_of_le_of_ne hcIcc.2 ?_
    intro heq
    rw [heq] at hzero
    linarith [OneCutStationaryBox.derivative_positive_at_right]
  refine ⟨c, ⟨⟨hcLeft, hcRight⟩, hzero⟩, ?_⟩
  intro d hd
  exact strictMonoOn_lambdaDerivativeFormula_stationary.injOn
    ⟨hd.1.1.le, hd.1.2.le⟩ ⟨hcLeft.le, hcRight.le⟩
    (hd.2.trans hzero.symm)
set_option maxRecDepth 100000 in
def c : ℝ := Classical.choose existsUnique_stationaryPoint
set_option maxRecDepth 100000 in
theorem c_mem : c ∈ Ioo (qLeftRat : ℝ) (qRightRat : ℝ) :=
  (Classical.choose_spec existsUnique_stationaryPoint).1.1
set_option maxRecDepth 100000 in
theorem c_derivative_zero : LambdaDerivativeFormula c = 0 :=
  (Classical.choose_spec existsUnique_stationaryPoint).1.2
set_option maxRecDepth 100000 in
theorem derivative_negative_between_left_c {q : ℝ}
    (hq : q ∈ Ioo (qLeftRat : ℝ) c) :
    LambdaDerivativeFormula q < 0 := by
  have hmono := strictMonoOn_lambdaDerivativeFormula_stationary
    ⟨hq.1.le, hq.2.le.trans c_mem.2.le⟩
    ⟨c_mem.1.le, c_mem.2.le⟩ hq.2
  rwa [c_derivative_zero] at hmono
set_option maxRecDepth 100000 in
theorem derivative_positive_between_c_right {q : ℝ}
    (hq : q ∈ Ioo c (qRightRat : ℝ)) :
    0 < LambdaDerivativeFormula q := by
  have hmono := strictMonoOn_lambdaDerivativeFormula_stationary
    ⟨c_mem.1.le, c_mem.2.le⟩
    ⟨c_mem.1.le.trans hq.1.le, hq.2.le⟩ hq.1
  rwa [c_derivative_zero] at hmono
set_option maxRecDepth 100000 in
theorem c_decimal_box :
    (qStarLowerRat : ℝ) < c ∧ c < (qStarUpperRat : ℝ) := by
  constructor
  · exact (by
      norm_num [qStarLowerRat, qLeftRat, qCenterRat, qRadiusRat] :
        (qStarLowerRat : ℝ) < (qLeftRat : ℝ)).trans c_mem.1
  · exact c_mem.2.trans (by
      norm_num [qStarUpperRat, qRightRat, qCenterRat, qRadiusRat] :
        (qRightRat : ℝ) < (qStarUpperRat : ℝ))
set_option maxRecDepth 100000 in
theorem c_lambda_decimal_box :
    (lambdaLowerRat : ℝ) < Lambda c ∧
      Lambda c < (lambdaUpperRat : ℝ) :=
  OneCutStationaryBox.lambda_between_at_stationary_interval
    ⟨c_mem.1.le, c_mem.2.le⟩
end OneCutStationaryPoint
end
end Erdos1038
end
section
open Filter Set
open scoped Topology
namespace Erdos1038
noncomputable section
def softT (s : ℝ) : ℝ :=
  if s = 0 then 1 else Real.artanh (Real.sqrt s) / Real.sqrt s
def softTPrime (s : ℝ) : ℝ :=
  if s = 0 then 1 / 3 else
    (1 / (1 - s) - softT s) / (2 * s)
def softTLower (n : Nat) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, s ^ i / (2 * (i : ℝ) + 1)
def softTUpper (n : Nat) (s : ℝ) : ℝ :=
  softTLower n s + s ^ n / (1 - s)
private theorem odd_power_div_sqrt {s : ℝ} (hs : 0 < s) (i : Nat) :
    (Real.sqrt s) ^ (2 * i + 1) / (2 * (i : ℝ) + 1) /
        Real.sqrt s =
      s ^ i / (2 * (i : ℝ) + 1) := by
  have ht : Real.sqrt s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have hsq : (Real.sqrt s) ^ 2 = s := by
    nlinarith [Real.sq_sqrt hs.le]
  field_simp [ht]
  rw [show 2 * i + 1 = 2 * i + 1 by rfl, pow_add, pow_mul, hsq]
  ring
private theorem odd_sum_div_sqrt {s : ℝ} (hs : 0 < s) (n : Nat) :
    (∑ i ∈ Finset.range n,
        (Real.sqrt s) ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) /
        Real.sqrt s = softTLower n s := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => odd_power_div_sqrt hs i
private theorem softTLower_zero {n : Nat} (hn : 0 < n) :
    softTLower n 0 = 1 := by
  rw [softTLower, Finset.sum_eq_single 0]
  · norm_num
  · intro i hi hi0
    rw [zero_pow hi0]
    norm_num
  · exact fun h => (h (Finset.mem_range.2 hn)).elim
theorem softT_bounds {n : Nat} (hn : 0 < n) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    softTLower n s ≤ softT s ∧ softT s ≤ softTUpper n s := by
  by_cases hs : s = 0
  · subst s
    rw [softTLower_zero hn]
    simp [softT, softTUpper, softTLower_zero hn,
      zero_pow (Nat.ne_of_gt hn)]
  · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    let t := Real.sqrt s
    have ht0 : 0 ≤ t := Real.sqrt_nonneg s
    have htpos : 0 < t := Real.sqrt_pos.2 hspos
    have htsq : t ^ 2 = s := by
      dsimp [t]
      nlinarith [Real.sq_sqrt hs0]
    have ht1 : t < 1 := by
      nlinarith [sq_lt_sq₀ ht0 (by norm_num : (0 : ℝ) ≤ 1), htsq, hs1]
    have hlo := Real.sum_range_le_log_div ht0 ht1 n
    have hhi := Real.log_div_le_sum_range_add ht0 ht1 n
    have hart : Real.artanh t =
        1 / 2 * Real.log ((1 + t) / (1 - t)) :=
      Real.artanh_eq_half_log ⟨by linarith, ht1.le⟩
    have hsum :
        (∑ i ∈ Finset.range n,
            t ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) / t =
          softTLower n s := by
      simpa [t] using! odd_sum_div_sqrt hspos n
    have htail :
        t ^ (2 * n + 1) / (1 - t ^ 2) / t =
          s ^ n / (1 - s) := by
      have htne : t ≠ 0 := htpos.ne'
      rw [pow_add, pow_mul, htsq]
      field_simp [htne, show 1 - s ≠ 0 by linarith]
    have hlo' := (div_le_div_iff_of_pos_right htpos).2 hlo
    have hhi' := (div_le_div_iff_of_pos_right htpos).2 hhi
    have hleft :
        (1 / 2 * Real.log ((1 + t) / (1 - t))) / t =
          Real.artanh t / t := by rw [hart]
    have hright :
        ((∑ i ∈ Finset.range n,
            t ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) +
            t ^ (2 * n + 1) / (1 - t ^ 2)) / t =
          softTLower n s + s ^ n / (1 - s) := by
      rw [add_div, hsum, htail]
    rw [hsum, hleft] at hlo'
    rw [hleft, hright] at hhi'
    simpa [softT, hs, softTUpper, t] using! And.intro hlo' hhi'
private theorem eventually_artanh_eq_half_log {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) :
    Real.artanh =ᶠ[𝓝 t]
      (fun x : ℝ => 1 / 2 * Real.log ((1 + x) / (1 - x))) := by
  filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
  exact Real.artanh_eq_half_log ⟨hx.1.le, hx.2.le⟩
private theorem hasDerivAt_artanh {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt Real.artanh (1 / (1 - t ^ 2)) t := by
  rcases ht with ⟨htlo, hthi⟩
  have hn : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
    simpa only [Pi.add_apply, id_eq, zero_add] using!
      (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
  have hd : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
    simpa only [Pi.sub_apply, id_eq, zero_sub] using!
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
  have hden : 1 - t ≠ 0 := (sub_pos.2 hthi).ne'
  have hnum : 1 + t ≠ 0 := (by linarith : 0 < 1 + t).ne'
  have hone : 1 - t ^ 2 ≠ 0 := by
    have : 0 < (1 - t) * (1 + t) :=
      mul_pos (sub_pos.2 hthi) (by linarith)
    nlinarith
  have hratio : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x))
      (2 / (1 - t) ^ 2) t := by
    convert! hn.div hd hden using 1
    field_simp [hden]
    ring
  have hratioNe : (1 + t) / (1 - t) ≠ 0 := by
    exact div_ne_zero hnum hden
  have hlog := hratio.log hratioNe
  have hhalf := hlog.const_mul (1 / 2 : ℝ)
  have hformula : HasDerivAt
      (fun x : ℝ => 1 / 2 * Real.log ((1 + x) / (1 - x)))
      (1 / (1 - t ^ 2)) t := by
    convert! hhalf using 1
    · field_simp [hden, hnum, hone]
      ring
  exact hformula.congr_of_eventuallyEq
    (eventually_artanh_eq_half_log ⟨htlo, hthi⟩)
theorem hasDerivAt_softT {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt softT (softTPrime s) s := by
  have hsne : s ≠ 0 := hs0.ne'
  have htpos : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  have htsq : (Real.sqrt s) ^ 2 = s := by
    nlinarith [Real.sq_sqrt hs0.le]
  have ht1 : Real.sqrt s < 1 := by
    nlinarith [sq_lt_sq₀ (Real.sqrt_nonneg s)
      (by norm_num : (0 : ℝ) ≤ 1), htsq, hs1]
  have hsqrt := Real.hasDerivAt_sqrt (ne_of_gt hs0)
  have hart := (hasDerivAt_artanh ⟨by linarith, ht1⟩).comp s hsqrt
  have hquot := hart.div hsqrt (Real.sqrt_ne_zero'.2 hs0)
  have hevent : softT =ᶠ[𝓝 s]
      (fun x => Real.artanh (Real.sqrt x) / Real.sqrt x) := by
    filter_upwards [eventually_ne_nhds hsne] with x hx
    simp [softT, hx]
  have hraw := hquot.congr_of_eventuallyEq (by
    simpa [Function.comp_def, Pi.div_apply] using! hevent)
  simp only [Function.comp_apply] at hraw
  convert! hraw using 1
  simp only [softTPrime, if_neg hsne]
  rw [show softT s = Real.artanh (Real.sqrt s) / Real.sqrt s by
    simp [softT, hsne]]
  field_simp [hsne, htpos.ne', show 1 - s ≠ 0 by linarith]
  rw [htsq]
  ring
theorem softTPrime_bounds {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    (1 / 3 + 2 * s / 5 + 3 * s ^ 2 / 7 : ℝ) ≤ softTPrime s ∧
      softTPrime s ≤
        1 / (2 * (1 - s)) - 1 / 6 - s / 10 - s ^ 2 / 14 := by
  by_cases hs : s = 0
  · subst s
    norm_num [softTPrime]
  · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    have hT4 := softT_bounds (n := 4) (by norm_num) hs0 hs1
    rw [softTPrime, if_neg hs]
    constructor
    · have hu := hT4.2
      simp [softTUpper, softTLower, Finset.sum_range_succ] at hu
      have hden : 0 < 2 * s := by positivity
      apply (le_div_iff₀ hden).2
      have h1s : 0 < 1 - s := sub_pos.2 hs1
      field_simp [h1s.ne'] at hu ⊢
      nlinarith
    · have hl := hT4.1
      simp [softTLower, Finset.sum_range_succ] at hl
      have hden : 0 < 2 * s := by positivity
      apply (div_le_iff₀ hden).2
      have h1s : 0 < 1 - s := sub_pos.2 hs1
      field_simp [h1s.ne'] at hl ⊢
      nlinarith
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
def softKappa (q : ℝ) : ℝ := (1 + q) / (1 - q)
def softKappaPrime (q : ℝ) : ℝ := 2 / (1 - q) ^ 2
def softW (q s : ℝ) : ℝ := softKappa q ^ 2 * s
def softDividedInnerAt (q ts tw : ℝ) : ℝ :=
  A q * softKappa q * tw - ts
def softDividedInnerPartialQAt (q s tw tpw : ℝ) : ℝ :=
  (Aprime q * softKappa q + A q * softKappaPrime q) * tw +
    A q * softKappa q * tpw *
      (2 * softKappa q * softKappaPrime q * s)
def softDividedInnerPartialSAt (q tps tpw : ℝ) : ℝ :=
  A q * softKappa q ^ 3 * tpw - tps
def softC (s : ℝ) : ℝ := (1 + s) / (1 - s)
def softCPrime (s : ℝ) : ℝ := 2 / (1 - s) ^ 2
def softLengthAt (q s zm : ℝ) : ℝ :=
  scaledH q * zm + scaledK q / zm - 2 * H q * softC s
def softLengthPartialQAt (q s zm : ℝ) : ℝ :=
  scaledHprime q * zm + scaledKprime q / zm -
    2 * Hprime q * softC s
def softLengthPartialSAt (q s : ℝ) : ℝ :=
  -2 * H q * softCPrime s
def softLengthPartialZmAt (q zm : ℝ) : ℝ :=
  scaledH q - scaledK q / zm ^ 2
def softLambdaDerivativeAt (q s zm tps tw tpw : ℝ) : ℝ :=
  softLengthPartialQAt q s zm +
    softLengthPartialSAt q s *
      (-softDividedInnerPartialQAt q s tw tpw /
        softDividedInnerPartialSAt q tps tpw) +
    softLengthPartialZmAt q zm * IntervalExpr.scaledZMinusSlopeAt q zm
namespace IntervalExpr
def powExpr {n : Nat} (x : IntervalExpr n) : Nat → IntervalExpr n
  | 0 => eOne
  | k + 1 => .mul (powExpr x k) x
def softTLowerExpr {n : Nat} : Nat → IntervalExpr n → IntervalExpr n
  | 0, _ => eZero
  | k + 1, x =>
      .add (softTLowerExpr k x)
        (.div (powExpr x k) (.rat (2 * k + 1)))
def softTUpperExpr {n : Nat} (terms : Nat) (x : IntervalExpr n) :
    IntervalExpr n :=
  .add (softTLowerExpr terms x)
    (.div (powExpr x terms) (.sub eOne x))
def softTPrimeUpperExpr {n : Nat} (x : IntervalExpr n) :
    IntervalExpr n :=
  .sub
    (.sub (.sub (.div eOne (.mul eTwo (.sub eOne x))) (.rat (1 / 6)))
      (.div x (.rat 10)))
    (.div (.sq x) (.rat 14))
def softTPrimeLowerExpr {n : Nat} (x : IntervalExpr n) :
    IntervalExpr n :=
  .add (.add (.rat (1 / 3)) (.div (.mul eTwo x) (.rat 5)))
    (.div (.mul (.rat 3) (.sq x)) (.rat 7))
@[simp] theorem powExpr_eval {n : Nat} (x : Fin n → ℝ)
    (e : IntervalExpr n) (k : Nat) :
    evalReal x (powExpr e k) = evalReal x e ^ k := by
  induction k with
  | zero => simp [powExpr, eOne, eRat, evalReal]
  | succ k ih => simp [powExpr, evalReal, ih, pow_succ]
@[simp] theorem softTLowerExpr_eval {n : Nat} (x : Fin n → ℝ)
    (terms : Nat) (e : IntervalExpr n) :
    evalReal x (softTLowerExpr terms e) =
      softTLower terms (evalReal x e) := by
  induction terms with
  | zero => simp [softTLowerExpr, softTLower, eZero, eRat, evalReal]
  | succ k ih =>
      simp only [softTLowerExpr, evalReal, ih, div, powExpr_eval,
        Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
      simp only [softTLower, Finset.sum_range_succ]
      have hkcast : (((k : Rat) : ℝ)) = (k : ℝ) := by norm_num
      rw [hkcast]
      simp [div_eq_mul_inv]
@[simp] theorem softTUpperExpr_eval {n : Nat} (x : Fin n → ℝ)
    (terms : Nat) (e : IntervalExpr n) :
    evalReal x (softTUpperExpr terms e) =
      softTUpper terms (evalReal x e) := by
  simp only [softTUpperExpr, evalReal, softTLowerExpr_eval, softTUpper,
    div, powExpr_eval, sub, eOne, eRat]
  ring_nf
@[simp] theorem softTPrimeUpperExpr_eval {n : Nat} (x : Fin n → ℝ)
    (e : IntervalExpr n) :
    evalReal x (softTPrimeUpperExpr e) =
      1 / (2 * (1 - evalReal x e)) - 1 / 6 - evalReal x e / 10 -
        evalReal x e ^ 2 / 14 := by
  simp [softTPrimeUpperExpr, evalReal, eOne, eTwo, eRat, sub, div, sq]
  ring_nf
@[simp] theorem softTPrimeLowerExpr_eval {n : Nat} (x : Fin n → ℝ)
    (e : IntervalExpr n) :
    evalReal x (softTPrimeLowerExpr e) =
      1 / 3 + 2 * evalReal x e / 5 + 3 * evalReal x e ^ 2 / 7 := by
  simp [softTPrimeLowerExpr, evalReal, eTwo, eRat, div, sq]
  ring_nf
def softQExpr : IntervalExpr 7 := .var 0
def softSExpr : IntervalExpr 7 := .var 1
def softZmExpr : IntervalExpr 7 := .var 2
def softTsExpr : IntervalExpr 7 := .var 3
def softTpsExpr : IntervalExpr 7 := .var 4
def softTwExpr : IntervalExpr 7 := .var 5
def softTpwExpr : IntervalExpr 7 := .var 6
def softOnePlusQExpr : IntervalExpr 7 := .add eOne softQExpr
def softOneMinusQExpr : IntervalExpr 7 := .sub eOne softQExpr
def softHExpr : IntervalExpr 7 :=
  .div (.mul eTwo softQExpr) (.sq softOnePlusQExpr)
def softHprimeExpr : IntervalExpr 7 :=
  .div (.mul eTwo (.sub eOne softQExpr)) (.cube softOnePlusQExpr)
def softLogQExpr (terms shift : Nat) : IntervalExpr 7 :=
  .log2Shift terms shift softQExpr
def softLogHExpr (terms shift : Nat) : IntervalExpr 7 :=
  .log2Shift terms shift softHExpr
def softAExpr (terms shift : Nat) : IntervalExpr 7 :=
  .div (softLogHExpr terms shift) (softLogQExpr terms shift)
def softAprimeExpr (terms shift : Nat) : IntervalExpr 7 :=
  .div
    (.sub
      (.mul (.div softHprimeExpr softHExpr) (softLogQExpr terms shift))
      (.mul (softLogHExpr terms shift) (.inv softQExpr)))
    (.sq (softLogQExpr terms shift))
def softKappaExpr : IntervalExpr 7 :=
  .div softOnePlusQExpr softOneMinusQExpr
def softKappaPrimeExpr : IntervalExpr 7 :=
  .div eTwo (.sq softOneMinusQExpr)
def softWExpr : IntervalExpr 7 := .mul (.sq softKappaExpr) softSExpr
def softDividedInnerExpr (terms shift : Nat) : IntervalExpr 7 :=
  .sub (.mul (.mul (softAExpr terms shift) softKappaExpr) softTwExpr)
    softTsExpr
def softDividedInnerPartialQExpr (terms shift : Nat) : IntervalExpr 7 :=
  .add
    (.mul
      (.add (.mul (softAprimeExpr terms shift) softKappaExpr)
        (.mul (softAExpr terms shift) softKappaPrimeExpr))
      softTwExpr)
    (.mul
      (.mul (.mul (softAExpr terms shift) softKappaExpr) softTpwExpr)
      (.mul (.mul eTwo softKappaExpr)
        (.mul softKappaPrimeExpr softSExpr)))
def softDividedInnerPartialSExpr (terms shift : Nat) : IntervalExpr 7 :=
  .sub
    (.mul (.mul (softAExpr terms shift) (.cube softKappaExpr)) softTpwExpr)
    softTpsExpr
def softScaledDExpr (terms : Nat) : IntervalExpr 7 :=
  .log terms (.div eTwo (.sq softOnePlusQExpr))
def softScaledDprimeExpr : IntervalExpr 7 :=
  .neg (.div eTwo softOnePlusQExpr)
def softOuterLogArgumentExpr : IntervalExpr 7 :=
  .div (.sub softZmExpr (.sq softQExpr)) (.sub softZmExpr eOne)
def softOuterResidualExpr (terms shift : Nat) : IntervalExpr 7 :=
  .sub
    (.sub (.mul (softAExpr terms shift)
      (.log terms softOuterLogArgumentExpr)) (.log terms softZmExpr))
    (softScaledDExpr terms)
def softOuterPartialZmExpr (terms shift : Nat) : IntervalExpr 7 :=
  .sub
    (.mul (softAExpr terms shift)
      (.sub (.inv (.sub softZmExpr (.sq softQExpr)))
        (.inv (.sub softZmExpr eOne))))
    (.inv softZmExpr)
def softOuterPartialQExpr (terms shift : Nat) : IntervalExpr 7 :=
  .sub
    (.sub
      (.mul (softAprimeExpr terms shift)
        (.log terms softOuterLogArgumentExpr))
      (.div (.mul (.mul (softAExpr terms shift) eTwo) softQExpr)
        (.sub softZmExpr (.sq softQExpr))))
    softScaledDprimeExpr
def softZmSlopeExpr (terms shift : Nat) : IntervalExpr 7 :=
  .neg (.div (softOuterPartialQExpr terms shift)
    (softOuterPartialZmExpr terms shift))
def softCExpr : IntervalExpr 7 :=
  .div (.add eOne softSExpr) (.sub eOne softSExpr)
def softCPrimeExpr : IntervalExpr 7 :=
  .div eTwo (.sq (.sub eOne softSExpr))
def softScaledHExpr : IntervalExpr 7 :=
  .div eTwo (.sq softOnePlusQExpr)
def softScaledKExpr : IntervalExpr 7 :=
  .div (.mul eTwo (.sq softQExpr)) (.sq softOnePlusQExpr)
def softScaledHprimeExpr : IntervalExpr 7 :=
  .neg (.div eFour (.cube softOnePlusQExpr))
def softScaledKprimeExpr : IntervalExpr 7 :=
  .div (.mul eFour softQExpr) (.cube softOnePlusQExpr)
def softLengthExpr : IntervalExpr 7 :=
  .sub
    (.add (.mul softScaledHExpr softZmExpr)
      (.div softScaledKExpr softZmExpr))
    (.mul (.mul eTwo softHExpr) softCExpr)
def softLengthPartialQExpr : IntervalExpr 7 :=
  .sub
    (.add (.mul softScaledHprimeExpr softZmExpr)
      (.div softScaledKprimeExpr softZmExpr))
    (.mul (.mul eTwo softHprimeExpr) softCExpr)
def softLengthPartialSExpr : IntervalExpr 7 :=
  .neg (.mul (.mul eTwo softHExpr) softCPrimeExpr)
def softLengthPartialZmExpr : IntervalExpr 7 :=
  .sub softScaledHExpr (.div softScaledKExpr (.sq softZmExpr))
def softLambdaDerivativeExpr (terms shift : Nat) : IntervalExpr 7 :=
  .add
    (.add softLengthPartialQExpr
      (.mul softLengthPartialSExpr
        (.neg (.div (softDividedInnerPartialQExpr terms shift)
          (softDividedInnerPartialSExpr terms shift)))))
    (.mul softLengthPartialZmExpr (softZmSlopeExpr terms shift))
@[simp] theorem softQExpr_eval (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw] softQExpr = q := by simp [softQExpr, evalReal]
@[simp] theorem softSExpr_eval (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw] softSExpr = s := by simp [softSExpr, evalReal]
@[simp] theorem softZmExpr_eval (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw] softZmExpr = zm := by simp [softZmExpr, evalReal]
@[simp] theorem softTsExpr_eval (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw] softTsExpr = ts := by simp [softTsExpr, evalReal]
@[simp] theorem softTpsExpr_eval (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw] softTpsExpr = tps := by simp [softTpsExpr, evalReal]
@[simp] theorem softTwExpr_eval (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw] softTwExpr = tw := by simp [softTwExpr, evalReal]
@[simp] theorem softTpwExpr_eval (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw] softTpwExpr = tpw := by simp [softTpwExpr, evalReal]
@[simp] theorem softOnePlusQExpr_eval (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw] softOnePlusQExpr = 1 + q := by
  simp [softOnePlusQExpr, eOne, eRat, evalReal]
@[simp] theorem softOneMinusQExpr_eval (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw] softOneMinusQExpr = 1 - q := by
  simp [softOneMinusQExpr, eOne, eRat, sub, evalReal]
  ring_nf
@[simp] theorem softHExpr_eval (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw] softHExpr = H q := by
  simp only [softHExpr, eTwo, eRat, div, sq, evalReal,
    softQExpr_eval, softOnePlusQExpr_eval, Rat.cast_ofNat]
  rw [H]
  ring_nf
@[simp] theorem softHprimeExpr_eval (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw] softHprimeExpr = Hprime q := by
  simp only [softHprimeExpr, eOne, eTwo, eRat, sub, div, cube, evalReal,
    softQExpr_eval, softOnePlusQExpr_eval, Rat.cast_ofNat]
  rw [Hprime]
  ring_nf
@[simp] theorem softLogQExpr_eval (terms shift : Nat)
    (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw]
      (softLogQExpr terms shift) = Real.log q := by
  simp [softLogQExpr, evalReal]
@[simp] theorem softLogHExpr_eval (terms shift : Nat)
    (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw]
      (softLogHExpr terms shift) = Real.log (H q) := by
  simp [softLogHExpr, evalReal]
@[simp] theorem softAExpr_eval (terms shift : Nat)
    (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw]
      (softAExpr terms shift) = A q := by
  simp [softAExpr, div, evalReal, A]
  ring_nf
@[simp] theorem softAprimeExpr_eval (terms shift : Nat)
    (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw]
      (softAprimeExpr terms shift) = Aprime q := by
  simp only [softAprimeExpr, sub, div, sq, evalReal, softHExpr_eval,
    softHprimeExpr_eval, softLogQExpr_eval, softLogHExpr_eval,
    softQExpr_eval]
  rw [Aprime]
  ring_nf
@[simp] theorem softKappaExpr_eval (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw] softKappaExpr =
      softKappa q := by
  simp [softKappaExpr, softKappa, div, evalReal]
  ring_nf
@[simp] theorem softKappaPrimeExpr_eval (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw] softKappaPrimeExpr =
      softKappaPrime q := by
  simp [softKappaPrimeExpr, softKappaPrime, div, sq, eTwo, eRat,
    evalReal, pow_two]
  simp [div_eq_mul_inv]
@[simp] theorem softDividedInnerPartialQExpr_eval (terms shift : Nat)
    (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw]
        (softDividedInnerPartialQExpr terms shift) =
      softDividedInnerPartialQAt q s tw tpw := by
  simp only [softDividedInnerPartialQExpr, evalReal, softAprimeExpr_eval,
    softKappaExpr_eval, softAExpr_eval, softKappaPrimeExpr_eval,
    softTwExpr_eval, softTpwExpr_eval, softSExpr_eval, eTwo, eRat,
    Rat.cast_ofNat]
  rw [softDividedInnerPartialQAt]
  ring_nf
@[simp] theorem softDividedInnerPartialSExpr_eval (terms shift : Nat)
    (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw]
        (softDividedInnerPartialSExpr terms shift) =
      softDividedInnerPartialSAt q tps tpw := by
  simp only [softDividedInnerPartialSExpr, cube, sub, evalReal,
    softAExpr_eval, softKappaExpr_eval, softTpwExpr_eval,
    softTpsExpr_eval]
  rw [softDividedInnerPartialSAt]
  ring_nf
@[simp] theorem softOuterPartialZmExpr_eval (terms shift : Nat)
    (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw]
        (softOuterPartialZmExpr terms shift) =
      scaledOuterPartialZ q zm := by
  simp only [softOuterPartialZmExpr, sub, sq, evalReal,
    softAExpr_eval, softZmExpr_eval, softQExpr_eval, eOne, eRat]
  rw [scaledOuterPartialZ]
  ring_nf
@[simp] theorem softOuterPartialQExpr_eval (terms shift : Nat)
    (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw]
        (softOuterPartialQExpr terms shift) =
      scaledOuterPartialQ q zm := by
  simp only [softOuterPartialQExpr, softOuterLogArgumentExpr,
    softScaledDprimeExpr, eTwo, eRat, sub, div, sq, evalReal,
    softAExpr_eval, softAprimeExpr_eval, softQExpr_eval, softZmExpr_eval,
    softOnePlusQExpr_eval, eOne, Rat.cast_ofNat]
  rw [scaledOuterPartialQ, scaledDprime]
  ring_nf
@[simp] theorem softZmSlopeExpr_eval (terms shift : Nat)
    (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw]
        (softZmSlopeExpr terms shift) =
      scaledZMinusSlopeAt q zm := by
  simp only [softZmSlopeExpr, div, evalReal, softOuterPartialQExpr_eval,
    softOuterPartialZmExpr_eval]
  rw [scaledZMinusSlopeAt]
  ring_nf
@[simp] theorem softCExpr_eval (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw] softCExpr = softC s := by
  simp [softCExpr, softC, eOne, eRat, sub, div, evalReal]
  ring_nf
@[simp] theorem softCPrimeExpr_eval (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw] softCPrimeExpr =
      softCPrime s := by
  simp [softCPrimeExpr, softCPrime, eOne, eTwo, eRat, sub, div, sq,
    evalReal, pow_two]
  simp [div_eq_mul_inv]
  ring_nf
@[simp] theorem softScaledHExpr_eval (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw] softScaledHExpr =
      scaledH q := by
  simp [softScaledHExpr, scaledH, eTwo, eRat, div, sq, evalReal, pow_two]
  simp [div_eq_mul_inv]
@[simp] theorem softScaledKExpr_eval (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw] softScaledKExpr =
      scaledK q := by
  simp [softScaledKExpr, scaledK, eTwo, eRat, div, sq, evalReal, pow_two]
  simp [div_eq_mul_inv]
@[simp] theorem softScaledHprimeExpr_eval (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw] softScaledHprimeExpr =
      scaledHprime q := by
  simp [softScaledHprimeExpr, scaledHprime, eFour, eRat, div, cube,
    evalReal, pow_succ]
  simp [div_eq_mul_inv]
@[simp] theorem softScaledKprimeExpr_eval (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw] softScaledKprimeExpr =
      scaledKprime q := by
  simp [softScaledKprimeExpr, scaledKprime, eFour, eRat, div, cube,
    evalReal, pow_succ]
  simp [div_eq_mul_inv]
@[simp] theorem softLengthPartialQExpr_eval (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw] softLengthPartialQExpr =
      softLengthPartialQAt q s zm := by
  simp only [softLengthPartialQExpr, sub, div, evalReal,
    softScaledHprimeExpr_eval,
    softZmExpr_eval, softScaledKprimeExpr_eval, softHprimeExpr_eval,
    softCExpr_eval, eTwo, eRat, Rat.cast_ofNat]
  rw [softLengthPartialQAt]
  ring_nf
@[simp] theorem softLengthPartialSExpr_eval (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw] softLengthPartialSExpr =
      softLengthPartialSAt q s := by
  simp only [softLengthPartialSExpr, evalReal, softHExpr_eval,
    softCPrimeExpr_eval, eTwo, eRat, Rat.cast_ofNat]
  rw [softLengthPartialSAt]
  ring_nf
@[simp] theorem softLengthPartialZmExpr_eval (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw] softLengthPartialZmExpr =
      softLengthPartialZmAt q zm := by
  simp only [softLengthPartialZmExpr, sub, div, evalReal,
    softScaledHExpr_eval, softScaledKExpr_eval, softZmExpr_eval, sq]
  rw [softLengthPartialZmAt]
  ring_nf
@[simp] theorem softCoreExprs_eval (terms shift : Nat)
    (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw]
        (softLambdaDerivativeExpr terms shift) =
      softLambdaDerivativeAt q s zm tps tw tpw := by
  simp only [softLambdaDerivativeExpr, div, evalReal,
    softLengthPartialQExpr_eval,
    softLengthPartialSExpr_eval, softDividedInnerPartialQExpr_eval,
    softDividedInnerPartialSExpr_eval, softLengthPartialZmExpr_eval,
    softZmSlopeExpr_eval]
  rw [softLambdaDerivativeAt]
  ring_nf
end IntervalExpr
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
def EvalLowerBound {n : Nat} (X : Fin n → RatInterval)
    (e : IntervalExpr n) (target : RatInterval) : Prop :=
  match evalInterval X e with
  | none => False
  | some I => target.lo ≤ I.lo
def EvalUpperBound {n : Nat} (X : Fin n → RatInterval)
    (e : IntervalExpr n) (target : RatInterval) : Prop :=
  match evalInterval X e with
  | none => False
  | some I => I.hi ≤ target.hi
instance instDecidableEvalLowerBound {n : Nat} (X : Fin n → RatInterval)
    (e : IntervalExpr n) (target : RatInterval) :
    Decidable (EvalLowerBound X e target) := by
  unfold EvalLowerBound
  split <;> infer_instance
instance instDecidableEvalUpperBound {n : Nat} (X : Fin n → RatInterval)
    (e : IntervalExpr n) (target : RatInterval) :
    Decidable (EvalUpperBound X e target) := by
  unfold EvalUpperBound
  split <;> infer_instance
def oneVars (I : RatInterval) : Fin 1 → RatInterval := ![I]
def oneExpr : IntervalExpr 1 := .var 0
def SoftTEnclosed (terms : Nat) (I target : RatInterval) : Prop :=
  EvalLowerBound (oneVars I) (softTLowerExpr terms oneExpr) target ∧
    EvalUpperBound (oneVars I) (softTUpperExpr terms oneExpr) target
def SoftTPrimeEnclosed (I target : RatInterval) : Prop :=
  EvalLowerBound (oneVars I) (softTPrimeLowerExpr oneExpr) target ∧
    EvalUpperBound (oneVars I) (softTPrimeUpperExpr oneExpr) target
instance instDecidableSoftTEnclosed (terms : Nat) (I target : RatInterval) :
    Decidable (SoftTEnclosed terms I target) := by
  unfold SoftTEnclosed
  infer_instance
instance instDecidableSoftTPrimeEnclosed (I target : RatInterval) :
    Decidable (SoftTPrimeEnclosed I target) := by
  unfold SoftTPrimeEnclosed
  infer_instance
theorem evalLowerBound_sound {n : Nat} {X : Fin n → RatInterval}
    {x : Fin n → ℝ} {e : IntervalExpr n} {target : RatInterval}
    (hordered : ∀ i, (X i).Ordered)
    (hcontains : ∀ i, (X i).Contains (x i))
    (hcert : EvalLowerBound X e target) :
    (target.lo : ℝ) ≤ evalReal x e := by
  cases h : evalInterval X e with
  | none => simp [EvalLowerBound, h] at hcert
  | some I =>
      have hle : target.lo ≤ I.lo := by
        simpa [EvalLowerBound, h] using! hcert
      have hs := (evalInterval_sound hordered hcontains e I h).2.1
      exact (by exact_mod_cast hle : (target.lo : ℝ) ≤ (I.lo : ℝ)).trans hs
theorem evalUpperBound_sound {n : Nat} {X : Fin n → RatInterval}
    {x : Fin n → ℝ} {e : IntervalExpr n} {target : RatInterval}
    (hordered : ∀ i, (X i).Ordered)
    (hcontains : ∀ i, (X i).Contains (x i))
    (hcert : EvalUpperBound X e target) :
    evalReal x e ≤ (target.hi : ℝ) := by
  cases h : evalInterval X e with
  | none => simp [EvalUpperBound, h] at hcert
  | some I =>
      have hle : I.hi ≤ target.hi := by
        simpa [EvalUpperBound, h] using! hcert
      have hs := (evalInterval_sound hordered hcontains e I h).2.2
      exact hs.trans (by exact_mod_cast hle : (I.hi : ℝ) ≤ (target.hi : ℝ))
theorem oneVars_ordered {I : RatInterval} (hI : I.Ordered) :
    ∀ i, (oneVars I i).Ordered := by
  intro i
  fin_cases i
  exact hI
theorem oneVars_contains {I : RatInterval} {x : ℝ} (hx : I.Contains x) :
    ∀ i, (oneVars I i).Contains (![x] i) := by
  intro i
  fin_cases i
  exact hx
@[simp] theorem oneExpr_eval (x : ℝ) : evalReal ![x] oneExpr = x := by
  simp [oneExpr, evalReal]
theorem softT_mem_of_enclosed {terms : Nat} {I target : RatInterval}
    (hI : I.Ordered) {x : ℝ} (hxI : I.Contains x)
    (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hcert : SoftTEnclosed terms I target) (hterms : 0 < terms) :
    target.Contains (softT x) := by
  have hlo := evalLowerBound_sound (oneVars_ordered hI)
    (oneVars_contains hxI) hcert.1
  have hhi := evalUpperBound_sound (oneVars_ordered hI)
    (oneVars_contains hxI) hcert.2
  rw [softTLowerExpr_eval, oneExpr_eval] at hlo
  rw [softTUpperExpr_eval, oneExpr_eval] at hhi
  have hb := softT_bounds hterms hx0 hx1
  exact ⟨hlo.trans hb.1, hb.2.trans hhi⟩
theorem softTPrime_mem_of_enclosed {I target : RatInterval}
    (hI : I.Ordered) {x : ℝ} (hxI : I.Contains x)
    (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hcert : SoftTPrimeEnclosed I target) :
    target.Contains (softTPrime x) := by
  have hlo := evalLowerBound_sound (oneVars_ordered hI)
    (oneVars_contains hxI) hcert.1
  have hhi := evalUpperBound_sound (oneVars_ordered hI)
    (oneVars_contains hxI) hcert.2
  rw [softTPrimeLowerExpr_eval, oneExpr_eval] at hlo
  rw [softTPrimeUpperExpr_eval, oneExpr_eval] at hhi
  have hb := softTPrime_bounds hx0 hx1
  exact ⟨hlo.trans hb.1, hb.2.trans hhi⟩
namespace IntervalExpr
def softDividedInnerLowerExpr (terms shift : Nat) : IntervalExpr 7 :=
  .sub
    (.mul (.mul (softAExpr terms shift) softKappaExpr)
      (softTLowerExpr terms softWExpr))
    (softTUpperExpr terms softSExpr)
def softDividedInnerUpperExpr (terms shift : Nat) : IntervalExpr 7 :=
  .sub
    (.mul (.mul (softAExpr terms shift) softKappaExpr)
      (softTUpperExpr terms softWExpr))
    (softTLowerExpr terms softSExpr)
@[simp] theorem softWExpr_eval (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw] softWExpr = softW q s := by
  simp only [softWExpr, sq, evalReal, softKappaExpr_eval, softSExpr_eval]
  rw [softW]
  ring_nf
@[simp] theorem softDividedInnerLowerExpr_eval (terms shift : Nat)
    (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw]
        (softDividedInnerLowerExpr terms shift) =
      A q * softKappa q * softTLower terms (softW q s) -
        softTUpper terms s := by
  simp [softDividedInnerLowerExpr, sub, evalReal]
  ring_nf
@[simp] theorem softDividedInnerUpperExpr_eval (terms shift : Nat)
    (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw]
        (softDividedInnerUpperExpr terms shift) =
      A q * softKappa q * softTUpper terms (softW q s) -
        softTLower terms s := by
  simp [softDividedInnerUpperExpr, sub, evalReal]
  ring_nf
end IntervalExpr
structure SoftBox where
  shift : Nat
  q : RatInterval
  s : RatInterval
  zm : RatInterval
  w : RatInterval
  ts : RatInterval
  tps : RatInterval
  tw : RatInterval
  tpw : RatInterval
deriving DecidableEq, Repr
namespace SoftBox
def vars (B : SoftBox) : Fin 7 → RatInterval :=
  ![B.q, B.s, B.zm, B.ts, B.tps, B.tw, B.tpw]
def innerLowerVars (B : SoftBox) : Fin 7 → RatInterval :=
  ![B.q, RatInterval.point B.s.lo, B.zm, B.ts, B.tps, B.tw, B.tpw]
def innerUpperVars (B : SoftBox) : Fin 7 → RatInterval :=
  ![B.q, RatInterval.point B.s.hi, B.zm, B.ts, B.tps, B.tw, B.tpw]
def outerLowerVars (B : SoftBox) : Fin 7 → RatInterval :=
  ![B.q, B.s, RatInterval.point B.zm.lo, B.ts, B.tps, B.tw, B.tpw]
def outerUpperVars (B : SoftBox) : Fin 7 → RatInterval :=
  ![B.q, B.s, RatInterval.point B.zm.hi, B.ts, B.tps, B.tw, B.tpw]
def GeometryCertified (B : SoftBox) : Prop :=
  B.q.Ordered ∧ B.s.Ordered ∧ B.zm.Ordered ∧ B.w.Ordered ∧
    B.ts.Ordered ∧ B.tps.Ordered ∧ B.tw.Ordered ∧ B.tpw.Ordered ∧
    0 < B.q.lo ∧ B.q.hi < 1 ∧
    0 ≤ B.s.lo ∧ 0 < B.s.hi ∧ B.s.hi < 1 ∧
    0 ≤ B.w.lo ∧ B.w.hi < 1 ∧ 1 < B.zm.lo
def FunctionCertified (terms : Nat) (B : SoftBox) : Prop :=
  OneCutTailCertificate.EvalInside B.vars softWExpr B.w ∧
    SoftTEnclosed terms B.s B.ts ∧
    SoftTPrimeEnclosed B.s B.tps ∧
    SoftTEnclosed terms B.w B.tw ∧
    SoftTPrimeEnclosed B.w B.tpw
def RootsCertified (terms : Nat) (B : SoftBox) : Prop :=
  (B.s.lo = 0 ∨
      EvalNegative B.innerLowerVars
        (softDividedInnerUpperExpr terms B.shift)) ∧
    EvalPositive B.innerUpperVars
      (softDividedInnerLowerExpr terms B.shift) ∧
    EvalPositive B.vars
      (softDividedInnerPartialSExpr terms B.shift) ∧
    EvalPositive B.outerLowerVars
      (softOuterResidualExpr terms B.shift) ∧
    EvalNegative B.outerUpperVars
      (softOuterResidualExpr terms B.shift)
def BaseCertified (terms : Nat) (B : SoftBox) : Prop :=
  GeometryCertified B ∧ FunctionCertified terms B ∧ RootsCertified terms B
def PositiveCertified (terms : Nat) (B : SoftBox) : Prop :=
  BaseCertified terms B ∧
    EvalPositive B.vars (softLambdaDerivativeExpr terms B.shift)
instance instDecidableGeometryCertified (B : SoftBox) :
    Decidable (GeometryCertified B) := by
  unfold GeometryCertified RatInterval.Ordered
  infer_instance
instance instDecidableFunctionCertified (terms : Nat) (B : SoftBox) :
    Decidable (FunctionCertified terms B) := by
  unfold FunctionCertified
  infer_instance
instance instDecidableRootsCertified (terms : Nat) (B : SoftBox) :
    Decidable (RootsCertified terms B) := by
  unfold RootsCertified
  infer_instance
instance instDecidableBaseCertified (terms : Nat) (B : SoftBox) :
    Decidable (BaseCertified terms B) := by
  unfold BaseCertified
  infer_instance
instance instDecidablePositiveCertified (terms : Nat) (B : SoftBox) :
    Decidable (PositiveCertified terms B) := by
  unfold PositiveCertified
  infer_instance
end SoftBox
end
end Erdos1038
end
section
open Filter Set
open scoped Topology
namespace Erdos1038
noncomputable section
def softTanhCoordinate (u : ℝ) : ℝ := (u - 1) / (u + 1)
def oneCutSoftS (q : ℝ) : ℝ := softTanhCoordinate (uPlus q) ^ 2
def softUOfS (s : ℝ) : ℝ := (1 + Real.sqrt s) / (1 - Real.sqrt s)
def softCoordinateSlope (u : ℝ) : ℝ := 4 * (u - 1) / (u + 1) ^ 3
theorem softTanhCoordinate_pos {u : ℝ} (hu : 1 < u) :
    0 < softTanhCoordinate u := by
  rw [softTanhCoordinate]
  exact div_pos (sub_pos.2 hu) (by linarith)
theorem softTanhCoordinate_lt_one {u : ℝ} (hu : 1 < u) :
    softTanhCoordinate u < 1 := by
  rw [softTanhCoordinate]
  exact (div_lt_one (by linarith : 0 < u + 1)).2 (by linarith)
theorem oneCutSoftS_mem_Ioo {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    oneCutSoftS q ∈ Ioo (0 : ℝ) 1 := by
  have hu := (uPlus_spec hq hqs).1
  have ht0 := softTanhCoordinate_pos hu
  have ht1 := softTanhCoordinate_lt_one hu
  rw [oneCutSoftS]
  constructor
  · positivity
  · have hprod : 0 < (1 - softTanhCoordinate (uPlus q)) *
        (1 + softTanhCoordinate (uPlus q)) :=
      mul_pos (sub_pos.2 ht1) (by linarith)
    nlinarith
theorem sqrt_oneCutSoftS {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    Real.sqrt (oneCutSoftS q) = softTanhCoordinate (uPlus q) := by
  rw [oneCutSoftS, Real.sqrt_sq_eq_abs,
    abs_of_pos (softTanhCoordinate_pos (uPlus_spec hq hqs).1)]
theorem softUOfS_oneCutSoftS {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    softUOfS (oneCutSoftS q) = uPlus q := by
  rw [softUOfS, sqrt_oneCutSoftS hq hqs, softTanhCoordinate]
  have hden : uPlus q + 1 ≠ 0 := by
    have := (uPlus_spec hq hqs).1
    linarith
  field_simp [hden]
  ring
theorem softUOfS_gt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 < softUOfS x := by
  have ht0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have htsq : Real.sqrt x ^ 2 = x := by
    nlinarith [Real.sq_sqrt hx0.le]
  have ht1 : Real.sqrt x < 1 := by
    nlinarith [sq_lt_sq₀ (Real.sqrt_nonneg x)
      (by norm_num : (0 : ℝ) ≤ 1), htsq, hx1]
  rw [softUOfS]
  exact (one_lt_div (sub_pos.2 ht1)).2 (by linarith)
theorem softTanhCoordinate_softUOfS {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    softTanhCoordinate (softUOfS x) = Real.sqrt x := by
  have ht0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have htsq : Real.sqrt x ^ 2 = x := by
    nlinarith [Real.sq_sqrt hx0.le]
  have ht1 : Real.sqrt x < 1 := by
    nlinarith [sq_lt_sq₀ (Real.sqrt_nonneg x)
      (by norm_num : (0 : ℝ) ≤ 1), htsq, hx1]
  rw [softTanhCoordinate, softUOfS]
  have hden : 1 - Real.sqrt x ≠ 0 := by linarith
  field_simp [hden]
  ring
theorem softUOfS_lt_inv {q x : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hx0 : 0 < x) (hx1 : x < 1)
    (hw1 : softW q x < 1) : softUOfS x < q⁻¹ := by
  have ht0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have htsq : Real.sqrt x ^ 2 = x := by
    nlinarith [Real.sq_sqrt hx0.le]
  have ht1 : Real.sqrt x < 1 := by
    nlinarith [sq_lt_sq₀ (Real.sqrt_nonneg x)
      (by norm_num : (0 : ℝ) ≤ 1), htsq, hx1]
  have hk : 0 < softKappa q := by
    rw [softKappa]
    exact div_pos (by linarith) (by linarith)
  have hkt0 : 0 < softKappa q * Real.sqrt x := mul_pos hk ht0
  have hktSq : (softKappa q * Real.sqrt x) ^ 2 < 1 := by
    rw [mul_pow, htsq]
    simpa [softW] using! hw1
  have hkt1 : softKappa q * Real.sqrt x < 1 := by nlinarith
  have hqu : q * softUOfS x < 1 := by
    rw [softUOfS]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (sub_pos.2 ht1)).2
    have hkt1' : (1 + q) * Real.sqrt x / (1 - q) < 1 := by
      simpa [softKappa, div_mul_eq_mul_div] using! hkt1
    have hlin := (div_lt_one (by linarith : 0 < 1 - q)).1 hkt1'
    nlinarith
  rw [← one_div]
  exact (lt_div_iff₀ hq).2 (by simpa [mul_comm] using! hqu)
theorem softUOfS_mono {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b < 1) :
    softUOfS a ≤ softUOfS b := by
  have hb0 : 0 ≤ b := ha0.trans hab
  have hta := Real.sqrt_nonneg a
  have htb := Real.sqrt_nonneg b
  have hta1 : Real.sqrt a < 1 := by
    have hasq : Real.sqrt a ^ 2 = a := by
      nlinarith [Real.sq_sqrt ha0]
    nlinarith [hab, hb1, hasq]
  have htb1 : Real.sqrt b < 1 := by
    have hbsq : Real.sqrt b ^ 2 = b := by
      nlinarith [Real.sq_sqrt hb0]
    nlinarith [hb1, hbsq]
  have hroot : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  rw [softUOfS, softUOfS]
  apply (div_le_div_iff₀ (sub_pos.2 hta1) (sub_pos.2 htb1)).2
  nlinarith
theorem one_add_sub_softTanhCoordinate {u : ℝ} (hu : 1 < u) :
    (1 + softTanhCoordinate u) / (1 - softTanhCoordinate u) = u := by
  rw [softTanhCoordinate]
  have hden : u + 1 ≠ 0 := by linarith
  field_simp [hden]
  ring
theorem artanh_softTanhCoordinate {u : ℝ} (hu : 1 < u) :
    Real.artanh (softTanhCoordinate u) = Real.log u / 2 := by
  have ht0 := softTanhCoordinate_pos hu
  have ht1 := softTanhCoordinate_lt_one hu
  rw [Real.artanh_eq_half_log ⟨(by linarith), ht1.le⟩,
    one_add_sub_softTanhCoordinate hu]
  ring
theorem softKappa_mul_tanhCoordinate_pos {q u : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hu : 1 < u) :
    0 < softKappa q * softTanhCoordinate u := by
  apply mul_pos
  · rw [softKappa]
    exact div_pos (by linarith) (by linarith)
  · exact softTanhCoordinate_pos hu
theorem softKappa_mul_tanhCoordinate_lt_one {q u : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hu : 1 < u) (huq : u < q⁻¹) :
    softKappa q * softTanhCoordinate u < 1 := by
  have hqu : q * u < 1 := by
    have hmul := mul_lt_mul_of_pos_left huq hq
    rw [mul_inv_cancel₀ hq.ne'] at hmul
    exact hmul
  rw [softKappa, softTanhCoordinate, div_mul_div_comm]
  apply (div_lt_one (mul_pos (by linarith : 0 < 1 - q)
    (by linarith : 0 < u + 1))).2
  nlinarith
theorem one_add_sub_softKappa_mul_tanhCoordinate {q u : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hu : 1 < u) (huq : u < q⁻¹) :
    (1 + softKappa q * softTanhCoordinate u) /
        (1 - softKappa q * softTanhCoordinate u) =
      (u - q) / (1 - q * u) := by
  have hleftden : 1 - softKappa q * softTanhCoordinate u ≠ 0 :=
    ne_of_gt (sub_pos.2
      (softKappa_mul_tanhCoordinate_lt_one hq hq1 hu huq))
  have hpole : 1 - q * u ≠ 0 := by
    have hqu : q * u < 1 := by
      have hmul := mul_lt_mul_of_pos_left huq hq
      rw [mul_inv_cancel₀ hq.ne'] at hmul
      exact hmul
    linarith
  apply (div_eq_div_iff hleftden hpole).2
  rw [softKappa, softTanhCoordinate]
  have hqden : 1 - q ≠ 0 := by linarith
  have huden : u + 1 ≠ 0 := by linarith
  field_simp [hqden, huden]
  ring
theorem artanh_softKappa_mul_tanhCoordinate {q u : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hu : 1 < u) (huq : u < q⁻¹) :
    Real.artanh (softKappa q * softTanhCoordinate u) =
      Real.log ((u - q) / (1 - q * u)) / 2 := by
  have ht0 := softKappa_mul_tanhCoordinate_pos hq hq1 hu
  have ht1 := softKappa_mul_tanhCoordinate_lt_one hq hq1 hu huq
  rw [Real.artanh_eq_half_log ⟨(by linarith), ht1.le⟩,
    one_add_sub_softKappa_mul_tanhCoordinate hq hq1 hu huq]
  ring
theorem softT_tanhCoordinate_sq {u : ℝ} (hu : 1 < u) :
    softT (softTanhCoordinate u ^ 2) =
      Real.log u / (2 * softTanhCoordinate u) := by
  have ht0 := softTanhCoordinate_pos hu
  rw [softT, if_neg (pow_ne_zero 2 ht0.ne'),
    Real.sqrt_sq_eq_abs, abs_of_pos ht0,
    artanh_softTanhCoordinate hu]
  ring
theorem softW_tanhCoordinate_sq (q u : ℝ) :
    softW q (softTanhCoordinate u ^ 2) =
      (softKappa q * softTanhCoordinate u) ^ 2 := by
  rw [softW]
  ring
theorem softW_oneCutSoftS_mem_Ioo {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    softW q (oneCutSoftS q) ∈ Ioo (0 : ℝ) 1 := by
  have hup := uPlus_spec hq hqs
  have hq1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have ht0 := softKappa_mul_tanhCoordinate_pos hq hq1 hup.1
  have ht1 := softKappa_mul_tanhCoordinate_lt_one hq hq1 hup.1 hup.2.1
  rw [oneCutSoftS, softW_tanhCoordinate_sq]
  constructor
  · positivity
  · have hprod : 0 <
        (1 - softKappa q * softTanhCoordinate (uPlus q)) *
          (1 + softKappa q * softTanhCoordinate (uPlus q)) :=
      mul_pos (sub_pos.2 ht1) (by linarith)
    nlinarith
theorem softT_softW_tanhCoordinate_sq {q u : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hu : 1 < u) (huq : u < q⁻¹) :
    softT (softW q (softTanhCoordinate u ^ 2)) =
      Real.log ((u - q) / (1 - q * u)) /
        (2 * softKappa q * softTanhCoordinate u) := by
  have ht0 := softKappa_mul_tanhCoordinate_pos hq hq1 hu
  rw [softW_tanhCoordinate_sq, softT,
    if_neg (pow_ne_zero 2 ht0.ne'), Real.sqrt_sq_eq_abs,
    abs_of_pos ht0, artanh_softKappa_mul_tanhCoordinate hq hq1 hu huq]
  ring
theorem softDividedInnerAt_tanhCoordinate_sq {q u : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hu : 1 < u) (huq : u < q⁻¹) :
    softDividedInnerAt q (softT (softTanhCoordinate u ^ 2))
        (softT (softW q (softTanhCoordinate u ^ 2))) =
      innerResidual (q, u) / (2 * softTanhCoordinate u) := by
  rw [softDividedInnerAt, softT_tanhCoordinate_sq hu,
    softT_softW_tanhCoordinate_sq hq hq1 hu huq, innerResidual]
  have ht : softTanhCoordinate u ≠ 0 :=
    (softTanhCoordinate_pos hu).ne'
  have hk : softKappa q ≠ 0 := by
    rw [softKappa]
    exact div_ne_zero (by linarith) (by linarith)
  field_simp [ht, hk]
theorem softDividedInnerAt_eq_exteriorFunction_div {q x : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hx0 : 0 < x) (hx1 : x < 1)
    (hw1 : softW q x < 1) :
    softDividedInnerAt q (softT x) (softT (softW q x)) =
      exteriorFunction q (softUOfS x) / (2 * Real.sqrt x) := by
  have hu1 := softUOfS_gt_one hx0 hx1
  have huq := softUOfS_lt_inv hq hq1 hx0 hx1 hw1
  have hcoord := softTanhCoordinate_softUOfS hx0 hx1
  have hxSq : Real.sqrt x ^ 2 = x := by
    nlinarith [Real.sq_sqrt hx0.le]
  have hxform : softTanhCoordinate (softUOfS x) ^ 2 = x := by
    rw [hcoord, hxSq]
  conv_lhs => rw [← hxform]
  rw [softDividedInnerAt_tanhCoordinate_sq hq hq1 hu1 huq,
    innerResidual_eq_exteriorFunction hq huq, hcoord]
theorem softDividedInner_neg_imp_lt_actual {q x : ℝ}
    (hq : 0 < q) (hqs : q < qSoft)
    (hx0 : 0 < x) (hx1 : x < 1) (hw1 : softW q x < 1)
    (hneg : softDividedInnerAt q (softT x) (softT (softW q x)) < 0) :
    x < oneCutSoftS q := by
  have hq1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have hactual := oneCutSoftS_mem_Ioo hq hqs
  have hformula := softDividedInnerAt_eq_exteriorFunction_div
    hq hq1 hx0 hx1 hw1
  have hu1 := softUOfS_gt_one hx0 hx1
  have huq := softUOfS_lt_inv hq hq1 hx0 hx1 hw1
  by_contra hn
  have hle : oneCutSoftS q ≤ x := le_of_not_gt hn
  have hule : uPlus q ≤ softUOfS x := by
    rw [← softUOfS_oneCutSoftS hq hqs]
    exact softUOfS_mono hactual.1.le hle hx1
  rcases hule.eq_or_lt with heq | hlt
  · have hzero : exteriorFunction q (softUOfS x) = 0 := by
      rw [← heq]
      exact exteriorEquation_iff_exteriorFunction_eq_zero.1
        (uPlus_spec hq hqs).2.2
    rw [hformula, hzero, zero_div] at hneg
    exact lt_irrefl 0 hneg
  · have hpos := exteriorFunction_inner_pos_after_uPlus hq hqs huq hlt
    have hden : 0 < 2 * Real.sqrt x :=
      mul_pos (by norm_num) (Real.sqrt_pos.2 hx0)
    rw [hformula] at hneg
    have := div_pos hpos hden
    linarith
theorem softDividedInner_pos_imp_actual_lt {q x : ℝ}
    (hq : 0 < q) (hqs : q < qSoft)
    (hx0 : 0 < x) (hx1 : x < 1) (hw1 : softW q x < 1)
    (hpos : 0 < softDividedInnerAt q (softT x) (softT (softW q x))) :
    oneCutSoftS q < x := by
  have hq1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have hactual := oneCutSoftS_mem_Ioo hq hqs
  have hformula := softDividedInnerAt_eq_exteriorFunction_div
    hq hq1 hx0 hx1 hw1
  have hu1 := softUOfS_gt_one hx0 hx1
  have huq := softUOfS_lt_inv hq hq1 hx0 hx1 hw1
  by_contra hn
  have hle : x ≤ oneCutSoftS q := le_of_not_gt hn
  have hule : softUOfS x ≤ uPlus q := by
    rw [← softUOfS_oneCutSoftS hq hqs]
    exact softUOfS_mono hx0.le hle hactual.2
  rcases hule.eq_or_lt with heq | hlt
  · have hzero : exteriorFunction q (softUOfS x) = 0 := by
      rw [heq]
      exact exteriorEquation_iff_exteriorFunction_eq_zero.1
        (uPlus_spec hq hqs).2.2
    rw [hformula, hzero, zero_div] at hpos
    exact lt_irrefl 0 hpos
  · have hneg := exteriorFunction_inner_neg_before_uPlus hq hqs hu1 huq hlt
    have hden : 0 < 2 * Real.sqrt x :=
      mul_pos (by norm_num) (Real.sqrt_pos.2 hx0)
    rw [hformula] at hpos
    have := div_neg_of_neg_of_pos hneg hden
    linarith
theorem softDividedInner_actual_eq_zero {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    softDividedInnerAt q (softT (oneCutSoftS q))
        (softT (softW q (oneCutSoftS q))) = 0 := by
  have hup := uPlus_spec hq hqs
  have hq1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  rw [oneCutSoftS,
    softDividedInnerAt_tanhCoordinate_sq hq hq1 hup.1 hup.2.1]
  have hres : innerResidual (q, uPlus q) = 0 := by
    rw [innerResidual_eq_exteriorFunction hq hup.2.1]
    exact exteriorEquation_iff_exteriorFunction_eq_zero.1 hup.2.2
  rw [hres, zero_div]
theorem hasDerivAt_softKappa {q : ℝ} (hq1 : q ≠ 1) :
    HasDerivAt softKappa (softKappaPrime q) q := by
  have hn : HasDerivAt (fun r : ℝ => 1 + r) 1 q := by
    simpa using! (hasDerivAt_const q (1 : ℝ)).add (hasDerivAt_id q)
  have hd : HasDerivAt (fun r : ℝ => 1 - r) (-1) q := by
    simpa using! (hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q)
  have hden : 1 - q ≠ 0 := sub_ne_zero.2 hq1.symm
  convert! hn.div hd hden using 1
  rw [softKappaPrime]
  field_simp [hden]
  ring
theorem hasDerivAt_softTanhCoordinate {u : ℝ} (hu : u ≠ -1) :
    HasDerivAt softTanhCoordinate (2 / (u + 1) ^ 2) u := by
  have hn : HasDerivAt (fun v : ℝ => v - 1) 1 u := by
    simpa using! (hasDerivAt_id u).sub_const 1
  have hd : HasDerivAt (fun v : ℝ => v + 1) 1 u := by
    simpa using! (hasDerivAt_id u).add_const 1
  have hden : u + 1 ≠ 0 := by
    intro hzero
    apply hu
    linarith
  unfold softTanhCoordinate
  convert! hn.div hd hden using 1
  field_simp [hden]
  ring
theorem hasDerivAt_softCoordinate_sq {u : ℝ} (hu : u ≠ -1) :
    HasDerivAt (fun v => softTanhCoordinate v ^ 2)
      (softCoordinateSlope u) u := by
  have hden : u + 1 ≠ 0 := by
    intro hzero
    apply hu
    linarith
  have ht := hasDerivAt_softTanhCoordinate hu
  convert! ht.pow 2 using 1
  rw [softCoordinateSlope, softTanhCoordinate]
  have hden' : 1 + u ≠ 0 := by
    intro hzero
    apply hu
    linarith
  field_simp [hden, hden']
  norm_num
  field_simp [hden]
  ring
theorem softCoordinateSlope_pos {u : ℝ} (hu : 1 < u) :
    0 < softCoordinateSlope u := by
  rw [softCoordinateSlope]
  exact div_pos (mul_pos (by norm_num) (sub_pos.2 hu))
    (pow_pos (by linarith) 3)
theorem hasDerivAt_softDividedInner_q {q s : ℝ}
    (hq : 0 < q) (hq1 : q < 1)
    (hw0 : 0 < softW q s) (hw1 : softW q s < 1) :
    HasDerivAt
      (fun r => softDividedInnerAt r (softT s) (softT (softW r s)))
      (softDividedInnerPartialQAt q s (softT (softW q s))
        (softTPrime (softW q s))) q := by
  have hk := hasDerivAt_softKappa (by linarith : q ≠ 1)
  have hA := hasDerivAt_A hq hq1
  have hw : HasDerivAt (fun r => softW r s)
      (2 * softKappa q * softKappaPrime q * s) q := by
    convert! (hk.pow 2).mul_const s using 1
    simp only [Nat.cast_ofNat]
    ring
  have htw := (hasDerivAt_softT hw0 hw1).comp q hw
  have hmain := (hA.mul hk).mul htw
  have hres := hmain.sub_const (softT s)
  convert! hres using 1
  rw [softDividedInnerPartialQAt]
  simp only [Function.comp_apply, Pi.mul_apply]
  ring
theorem hasDerivAt_softDividedInner_s {q s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hw0 : 0 < softW q s) (hw1 : softW q s < 1) :
    HasDerivAt
      (fun x => softDividedInnerAt q (softT x) (softT (softW q x)))
      (softDividedInnerPartialSAt q (softTPrime s)
        (softTPrime (softW q s))) s := by
  have hw : HasDerivAt (fun x => softW q x) (softKappa q ^ 2) s := by
    convert! (hasDerivAt_id s).const_mul (softKappa q ^ 2) using 1
    simp only [mul_one]
  have htw := (hasDerivAt_softT hw0 hw1).comp s hw
  have hts := hasDerivAt_softT hs0 hs1
  have hmain := htw.const_mul (A q * softKappa q)
  have hres := hmain.sub hts
  convert! hres using 1
  rw [softDividedInnerPartialSAt]
  ring
theorem softDividedInnerPartialQ_actual_eq {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    softDividedInnerPartialQAt q (oneCutSoftS q)
        (softT (softW q (oneCutSoftS q)))
        (softTPrime (softW q (oneCutSoftS q))) =
      innerPartialQ q (uPlus q) /
        (2 * softTanhCoordinate (uPlus q)) := by
  have hup := uPlus_spec hq hqs
  have hq1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have hu0 : 0 < uPlus q := (by linarith : 0 < uPlus q)
  have hquMul : q * uPlus q < 1 := by
    have hmul := mul_lt_mul_of_pos_left hup.2.1 hq
    rw [mul_inv_cancel₀ hq.ne'] at hmul
    exact hmul
  have hqInv : q < (uPlus q)⁻¹ := by
    rw [← one_div]
    exact (lt_div_iff₀ hu0).2 (by simpa [mul_comm] using! hquMul)
  have hevent :
      (fun r => softDividedInnerAt r (softT (oneCutSoftS q))
          (softT (softW r (oneCutSoftS q)))) =ᶠ[𝓝 q]
        (fun r => innerResidual (r, uPlus q) /
          (2 * softTanhCoordinate (uPlus q))) := by
    filter_upwards [Ioi_mem_nhds hq, Iio_mem_nhds hqInv] with r hr0 hrInv
    have hr1 : r < 1 :=
      hrInv.trans ((inv_lt_one₀ hu0).2 hup.1)
    have hur : uPlus q < r⁻¹ := by
      rw [← one_div]
      apply (lt_div_iff₀ hr0).2
      have hmul : r * uPlus q < (uPlus q)⁻¹ * uPlus q :=
        mul_lt_mul_of_pos_right (show r < (uPlus q)⁻¹ from hrInv) hu0
      rw [inv_mul_cancel₀ hu0.ne'] at hmul
      simpa [mul_comm] using! hmul
    simpa [oneCutSoftS] using!
      softDividedInnerAt_tanhCoordinate_sq hr0 hr1 hup.1 hur
  have hw := softW_oneCutSoftS_mem_Ioo hq hqs
  have hleft := hasDerivAt_softDividedInner_q hq hq1 hw.1 hw.2
  have hright :=
    (hasDerivAt_innerResidual_left hq hq1 hu0
      (hq1.trans hup.1) hup.2.1).div_const
        (2 * softTanhCoordinate (uPlus q))
  exact hleft.unique (hright.congr_of_eventuallyEq hevent)
theorem softDividedInnerPartialS_actual_mul_slope_eq {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    softDividedInnerPartialSAt q (softTPrime (oneCutSoftS q))
        (softTPrime (softW q (oneCutSoftS q))) *
        softCoordinateSlope (uPlus q) =
      innerPartialU q (uPlus q) /
        (2 * softTanhCoordinate (uPlus q)) := by
  have hup := uPlus_spec hq hqs
  have hq1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have hu0 : 0 < uPlus q := by linarith
  have hs := oneCutSoftS_mem_Ioo hq hqs
  have hw := softW_oneCutSoftS_mem_Ioo hq hqs
  have hDs := hasDerivAt_softDividedInner_s hs.1 hs.2 hw.1 hw.2
  have hcoord := hasDerivAt_softCoordinate_sq
    (by linarith [hup.1] : uPlus q ≠ -1)
  have hleft := hDs.comp (uPlus q) hcoord
  have hnum := hasDerivAt_innerResidual_right hq hu0
    (hq1.trans hup.1) hup.2.1
  have ht := hasDerivAt_softTanhCoordinate
    (by linarith [hup.1] : uPlus q ≠ -1)
  have hden : HasDerivAt
      (fun v => 2 * softTanhCoordinate v)
      (2 * (2 / (uPlus q + 1) ^ 2)) (uPlus q) := by
    simpa using! ht.const_mul 2
  have hdenne : 2 * softTanhCoordinate (uPlus q) ≠ 0 :=
    mul_ne_zero (by norm_num) (softTanhCoordinate_pos hup.1).ne'
  have hrightRaw := hnum.div hden hdenne
  have hres : innerResidual (q, uPlus q) = 0 := by
    rw [innerResidual_eq_exteriorFunction hq hup.2.1]
    exact exteriorEquation_iff_exteriorFunction_eq_zero.1 hup.2.2
  have hright : HasDerivAt
      (fun v => innerResidual (q, v) /
        (2 * softTanhCoordinate v))
      (innerPartialU q (uPlus q) /
        (2 * softTanhCoordinate (uPlus q))) (uPlus q) := by
    convert! hrightRaw using 1
    rw [hres]
    have htne : softTanhCoordinate (uPlus q) ≠ 0 :=
      (softTanhCoordinate_pos hup.1).ne'
    field_simp [htne]
    ring
  have hevent :
      (fun v => softDividedInnerAt q
          (softT (softTanhCoordinate v ^ 2))
          (softT (softW q (softTanhCoordinate v ^ 2)))) =ᶠ[𝓝 (uPlus q)]
        (fun v => innerResidual (q, v) /
          (2 * softTanhCoordinate v)) := by
    filter_upwards [Ioi_mem_nhds hup.1, Iio_mem_nhds hup.2.1] with v hv1 hvq
    exact softDividedInnerAt_tanhCoordinate_sq hq hq1 hv1 hvq
  exact hleft.unique (hright.congr_of_eventuallyEq hevent)
theorem softDividedInnerPartialS_actual_pos {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    0 < softDividedInnerPartialSAt q (softTPrime (oneCutSoftS q))
      (softTPrime (softW q (oneCutSoftS q))) := by
  have hup := uPlus_spec hq hqs
  have hrel := softDividedInnerPartialS_actual_mul_slope_eq hq hqs
  have ht : 0 < softTanhCoordinate (uPlus q) :=
    softTanhCoordinate_pos hup.1
  have hright : 0 < innerPartialU q (uPlus q) /
      (2 * softTanhCoordinate (uPlus q)) :=
    div_pos (innerPartialU_uPlus_pos hq hqs) (mul_pos (by norm_num) ht)
  have hslope := softCoordinateSlope_pos hup.1
  have hprod : 0 <
      softDividedInnerPartialSAt q (softTPrime (oneCutSoftS q))
          (softTPrime (softW q (oneCutSoftS q))) *
        softCoordinateSlope (uPlus q) := by
    rw [hrel]
    exact hright
  nlinarith
theorem hasDerivAt_oneCutSoftS {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    HasDerivAt oneCutSoftS
      (-softDividedInnerPartialQAt q (oneCutSoftS q)
          (softT (softW q (oneCutSoftS q)))
          (softTPrime (softW q (oneCutSoftS q))) /
        softDividedInnerPartialSAt q (softTPrime (oneCutSoftS q))
          (softTPrime (softW q (oneCutSoftS q)))) q := by
  have hup := uPlus_spec hq hqs
  have hcoord := hasDerivAt_softCoordinate_sq
    (by linarith [hup.1] : uPlus q ≠ -1)
  have hu := hasDerivAt_uPlus hq hqs
  have hcomp := hcoord.comp q hu
  have hQ := softDividedInnerPartialQ_actual_eq hq hqs
  have hS := softDividedInnerPartialS_actual_mul_slope_eq hq hqs
  have ht : softTanhCoordinate (uPlus q) ≠ 0 :=
    (softTanhCoordinate_pos hup.1).ne'
  have hU : innerPartialU q (uPlus q) ≠ 0 :=
    (innerPartialU_uPlus_pos hq hqs).ne'
  have hD : softDividedInnerPartialSAt q (softTPrime (oneCutSoftS q))
      (softTPrime (softW q (oneCutSoftS q))) ≠ 0 :=
    (softDividedInnerPartialS_actual_pos hq hqs).ne'
  have hS' := hS
  field_simp [ht] at hS'
  convert! hcomp using 1
  rw [hQ]
  field_simp [ht, hU, hD]
  linear_combination (innerPartialQ q (uPlus q)) * hS'
theorem softC_tanhCoordinate_sq {u : ℝ} (hu0 : u ≠ 0) (hu1 : u ≠ -1) :
    2 * softC (softTanhCoordinate u ^ 2) = reciprocalSum u := by
  unfold softC softTanhCoordinate reciprocalSum
  have hden : u + 1 ≠ 0 := by
    intro hzero
    apply hu1
    linarith
  have htden : 1 - ((u - 1) / (u + 1)) ^ 2 ≠ 0 := by
    intro hzero
    field_simp [hden] at hzero
    apply hu0
    nlinarith
  have hquad : (u + 1) ^ 2 - (u - 1) ^ 2 ≠ 0 := by
    intro hzero
    apply hu0
    nlinarith
  field_simp [hu0, hden, htden]
  ring
theorem softLength_actual_eq_Lambda {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    softLengthAt q (oneCutSoftS q) (zMinus q) = Lambda q := by
  have hup := uPlus_spec hq hqs
  have hum := uMinus_spec hq hqs.le
  have hup0 : uPlus q ≠ 0 := by linarith [hup.1]
  have hupn : uPlus q ≠ -1 := by linarith [hup.1]
  have hum0 : uMinus q ≠ 0 := by
    have := (inv_pos.2 hq).trans hum.1
    linarith
  have hqadd : 1 + q ≠ 0 := by linarith
  have hC : softC (oneCutSoftS q) = reciprocalSum (uPlus q) / 2 := by
    rw [oneCutSoftS]
    nlinarith [softC_tanhCoordinate_sq hup0 hupn]
  rw [softLengthAt, zMinus, scaledH, scaledK, Lambda, H, hC,
    reciprocalSum]
  field_simp [hq.ne', hum0, hup0, hqadd]
  ring
theorem hasDerivAt_softC {s : ℝ} (hs : s ≠ 1) :
    HasDerivAt softC (softCPrime s) s := by
  have hn : HasDerivAt (fun x : ℝ => 1 + x) 1 s := by
    simpa using! (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)
  have hd : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
    simpa using! (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
  have hden : 1 - s ≠ 0 := sub_ne_zero.2 hs.symm
  convert! hn.div hd hden using 1
  rw [softCPrime]
  field_simp [hden]
  ring
theorem hasDerivAt_softLength_actual {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    HasDerivAt
      (fun r => softLengthAt r (oneCutSoftS r) (zMinus r))
      (softLambdaDerivativeAt q (oneCutSoftS q) (zMinus q)
        (softTPrime (oneCutSoftS q))
        (softT (softW q (oneCutSoftS q)))
        (softTPrime (softW q (oneCutSoftS q)))) q := by
  have hsBounds := oneCutSoftS_mem_Ioo hq hqs
  have hs := hasDerivAt_oneCutSoftS hq hqs
  have hc := (hasDerivAt_softC (ne_of_lt hsBounds.2)).comp q hs
  have hzm := hasDerivAt_zMinus hq hqs
  have hzm0 : zMinus q ≠ 0 := by
    have hz := one_lt_zMinus hq hqs.le
    linarith
  have hqadd : 1 + q ≠ 0 := by linarith
  have hD : softDividedInnerPartialSAt q
      (softTPrime (oneCutSoftS q))
      (softTPrime (softW q (oneCutSoftS q))) ≠ 0 :=
    (softDividedInnerPartialS_actual_pos hq hqs).ne'
  have hOuter : scaledOuterPartialZ q (zMinus q) ≠ 0 := by
    rw [scaledOuterPartialZ_zMinus_eq hq hqs.le]
    exact div_ne_zero (outerPartialU_uMinus_neg hq hqs.le).ne hq.ne'
  have hh := hasDerivAt_scaledH (by linarith : q ≠ -1)
  have hk := hasDerivAt_scaledK (by linarith : q ≠ -1)
  have hH := hasDerivAt_H (by linarith : q ≠ -1)
  have htotal := (hh.mul hzm).add (hk.div hzm hzm0) |>.sub
    ((hH.mul hc).const_mul 2)
  convert! htotal using 1
  · funext r
    simp only [softLengthAt, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
      Pi.div_apply, Function.comp_apply]
    ring
  · rw [softLambdaDerivativeAt, softLengthPartialQAt,
      softLengthPartialSAt, softLengthPartialZmAt,
      softCPrime, IntervalExpr.scaledZMinusSlopeAt, scaledZMinusSlope]
    simp only [Function.comp_apply]
    field_simp [hzm0, ne_of_lt hsBounds.2, hqadd, hD, hOuter]
    ring
theorem softLambdaDerivativeAt_actual_eq {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    softLambdaDerivativeAt q (oneCutSoftS q) (zMinus q)
        (softTPrime (oneCutSoftS q))
        (softT (softW q (oneCutSoftS q)))
        (softTPrime (softW q (oneCutSoftS q))) =
      LambdaDerivativeFormula q := by
  have hsoft := hasDerivAt_softLength_actual hq hqs
  have hevent :
      (fun r => softLengthAt r (oneCutSoftS r) (zMinus r)) =ᶠ[𝓝 q]
        Lambda := by
    filter_upwards [Ioi_mem_nhds hq, Iio_mem_nhds hqs] with r hr hrs
    exact softLength_actual_eq_Lambda hr hrs
  have hsoft' := hsoft.congr_of_eventuallyEq hevent.symm
  have hLambda := hasDerivAt_Lambda hq hqs
  rw [LambdaDerivative_eq_formula hq hqs] at hLambda
  exact hsoft'.unique hLambda
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace IntervalExpr
@[simp] theorem softOuterResidualExpr_eval (terms shift : Nat)
    (q s zm ts tps tw tpw : ℝ) :
    evalReal ![q, s, zm, ts, tps, tw, tpw]
        (softOuterResidualExpr terms shift) =
      scaledOuterResidual (q, zm) := by
  simp only [softOuterResidualExpr, softOuterLogArgumentExpr,
    softScaledDExpr, sub, div, sq, evalReal, softAExpr_eval,
    softQExpr_eval, softZmExpr_eval, softOnePlusQExpr_eval,
    eOne, eTwo, eRat, Rat.cast_ofNat]
  rw [scaledOuterResidual, scaledD]
  ring_nf
end IntervalExpr
namespace SoftBox
private theorem geometry_of_base {terms : Nat} {B : SoftBox}
    (hB : B.BaseCertified terms) : B.GeometryCertified := hB.1
private theorem function_of_base {terms : Nat} {B : SoftBox}
    (hB : B.BaseCertified terms) : B.FunctionCertified terms := hB.2.1
private theorem roots_of_base {terms : Nat} {B : SoftBox}
    (hB : B.BaseCertified terms) : B.RootsCertified terms := hB.2.2
theorem vars_ordered {terms : Nat} {B : SoftBox}
    (hB : B.BaseCertified terms) : ∀ i, (B.vars i).Ordered := by
  rcases geometry_of_base hB with
    ⟨hq, hs, hzm, hw, hts, htps, htw, htpw, _⟩
  intro i
  fin_cases i <;> assumption
private theorem interval_lo_contains {I : RatInterval} (hI : I.Ordered) :
    I.Contains (I.lo : ℝ) := by
  constructor
  · exact le_rfl
  · exact_mod_cast hI
private theorem interval_hi_contains {I : RatInterval} (hI : I.Ordered) :
    I.Contains (I.hi : ℝ) := by
  constructor
  · exact_mod_cast hI
  · exact le_rfl
private theorem lowerVars_ordered {terms : Nat} {B : SoftBox}
    (hB : B.BaseCertified terms) :
    (∀ i, (B.innerLowerVars i).Ordered) ∧
      (∀ i, (B.outerLowerVars i).Ordered) := by
  rcases geometry_of_base hB with
    ⟨hq, hs, hzm, hw, hts, htps, htw, htpw, _⟩
  constructor <;> intro i <;> fin_cases i <;>
    simp only [innerLowerVars, outerLowerVars] <;>
    first | assumption | exact RatInterval.point_ordered _
private theorem upperVars_ordered {terms : Nat} {B : SoftBox}
    (hB : B.BaseCertified terms) :
    (∀ i, (B.innerUpperVars i).Ordered) ∧
      (∀ i, (B.outerUpperVars i).Ordered) := by
  rcases geometry_of_base hB with
    ⟨hq, hs, hzm, hw, hts, htps, htw, htpw, _⟩
  constructor <;> intro i <;> fin_cases i <;>
    simp only [innerUpperVars, outerUpperVars] <;>
    first | assumption | exact RatInterval.point_ordered _
private theorem vars_contains_qs_lows {terms : Nat} {B : SoftBox}
    (hB : B.BaseCertified terms) {q x : ℝ}
    (hqB : B.q.Contains q) (hxB : B.s.Contains x) :
    ∀ i, (B.vars i).Contains
      (![q, x, (B.zm.lo : ℝ), (B.ts.lo : ℝ), (B.tps.lo : ℝ),
        (B.tw.lo : ℝ), (B.tpw.lo : ℝ)] i) := by
  rcases geometry_of_base hB with
    ⟨hq, hs, hzm, hw, hts, htps, htw, htpw, _⟩
  intro i
  fin_cases i
  · exact hqB
  · exact hxB
  · exact interval_lo_contains hzm
  · exact interval_lo_contains hts
  · exact interval_lo_contains htps
  · exact interval_lo_contains htw
  · exact interval_lo_contains htpw
private theorem innerLowerVars_contains {terms : Nat} {B : SoftBox}
    (hB : B.BaseCertified terms) {q : ℝ} (hqB : B.q.Contains q) :
    ∀ i, (B.innerLowerVars i).Contains
      (![q, (B.s.lo : ℝ), (B.zm.lo : ℝ), (B.ts.lo : ℝ),
        (B.tps.lo : ℝ), (B.tw.lo : ℝ), (B.tpw.lo : ℝ)] i) := by
  rcases geometry_of_base hB with
    ⟨hq, hs, hzm, hw, hts, htps, htw, htpw, _⟩
  intro i
  fin_cases i
  · exact hqB
  · simpa [innerLowerVars] using! RatInterval.point_contains B.s.lo
  · exact interval_lo_contains hzm
  · exact interval_lo_contains hts
  · exact interval_lo_contains htps
  · exact interval_lo_contains htw
  · exact interval_lo_contains htpw
private theorem innerUpperVars_contains {terms : Nat} {B : SoftBox}
    (hB : B.BaseCertified terms) {q : ℝ} (hqB : B.q.Contains q) :
    ∀ i, (B.innerUpperVars i).Contains
      (![q, (B.s.hi : ℝ), (B.zm.lo : ℝ), (B.ts.lo : ℝ),
        (B.tps.lo : ℝ), (B.tw.lo : ℝ), (B.tpw.lo : ℝ)] i) := by
  rcases geometry_of_base hB with
    ⟨hq, hs, hzm, hw, hts, htps, htw, htpw, _⟩
  intro i
  fin_cases i
  · exact hqB
  · simpa [innerUpperVars] using! RatInterval.point_contains B.s.hi
  · exact interval_lo_contains hzm
  · exact interval_lo_contains hts
  · exact interval_lo_contains htps
  · exact interval_lo_contains htw
  · exact interval_lo_contains htpw
theorem softW_mem {terms : Nat} {B : SoftBox}
    (hB : B.BaseCertified terms) {q x : ℝ}
    (hqB : B.q.Contains q) (hxB : B.s.Contains x) :
    B.w.Contains (softW q x) := by
  have h := OneCutTailCertificate.evalInside_sound
    (B.vars_ordered hB) (vars_contains_qs_lows hB hqB hxB)
    (function_of_base hB).1
  simpa using! h
private theorem softDividedInner_lo_neg {terms : Nat} {B : SoftBox}
    (hterms : 0 < terms) (hB : B.BaseCertified terms)
    {q : ℝ} (hqB : B.q.Contains q) (hqs : q < qSoft)
    (hlo0 : B.s.lo ≠ 0) :
    softDividedInnerAt q (softT (B.s.lo : ℝ))
        (softT (softW q (B.s.lo : ℝ))) < 0 := by
  rcases geometry_of_base hB with
    ⟨hqOrd, hsOrd, hzmOrd, hwOrd, htsOrd, htpsOrd, htwOrd, htpwOrd,
      hqlo, hqhi, hslo, hshi0, hshi1, hwlo, hwhi, hzmlo⟩
  rcases roots_of_base hB with ⟨hlo, hhi, hslope, hmlo, hmhi⟩
  have hloCert : EvalNegative B.innerLowerVars
      (softDividedInnerUpperExpr terms B.shift) := hlo.resolve_left hlo0
  have hupper := evalNegative_sound (lowerVars_ordered hB).1
    (innerLowerVars_contains hB hqB) hloCert
  rw [softDividedInnerUpperExpr_eval] at hupper
  have hqloReal : (0 : ℝ) < (B.q.lo : ℝ) := by exact_mod_cast hqlo
  have hq : 0 < q := hqloReal.trans_le hqB.1
  have hq1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have hx0 : 0 < (B.s.lo : ℝ) := by
    have hx0' : (0 : Rat) < B.s.lo := lt_of_le_of_ne hslo (Ne.symm hlo0)
    exact_mod_cast hx0'
  have hx1 : (B.s.lo : ℝ) < 1 :=
    (by exact_mod_cast hsOrd : (B.s.lo : ℝ) ≤ (B.s.hi : ℝ)).trans_lt
      (by exact_mod_cast hshi1)
  have hxB := interval_lo_contains hsOrd
  have hwB := B.softW_mem hB hqB hxB
  have hwloReal : (0 : ℝ) ≤ (B.w.lo : ℝ) := by exact_mod_cast hwlo
  have hw0 : 0 ≤ softW q (B.s.lo : ℝ) := hwloReal.trans hwB.1
  have hw1 : softW q (B.s.lo : ℝ) < 1 :=
    hwB.2.trans_lt (by exact_mod_cast hwhi)
  have hsBounds := softT_bounds hterms hx0.le hx1
  have hwBounds := softT_bounds hterms hw0 hw1
  have hAk : 0 ≤ A q * softKappa q := by
    exact (mul_pos (A_pos_of_pos_le_qSoft hq hqs.le)
      (by rw [softKappa]; exact div_pos (by linarith) (by linarith))).le
  rw [softDividedInnerAt]
  exact lt_of_le_of_lt
    (sub_le_sub (mul_le_mul_of_nonneg_left hwBounds.2 hAk) hsBounds.1)
    hupper
private theorem softDividedInner_hi_pos {terms : Nat} {B : SoftBox}
    (hterms : 0 < terms) (hB : B.BaseCertified terms)
    {q : ℝ} (hqB : B.q.Contains q) (hqs : q < qSoft) :
    0 < softDividedInnerAt q (softT (B.s.hi : ℝ))
      (softT (softW q (B.s.hi : ℝ))) := by
  rcases geometry_of_base hB with
    ⟨hqOrd, hsOrd, hzmOrd, hwOrd, htsOrd, htpsOrd, htwOrd, htpwOrd,
      hqlo, hqhi, hslo, hshi0, hshi1, hwlo, hwhi, hzmlo⟩
  rcases roots_of_base hB with ⟨hlo, hhi, hslope, hmlo, hmhi⟩
  have hlower := evalPositive_sound (upperVars_ordered hB).1
    (innerUpperVars_contains hB hqB) hhi
  rw [softDividedInnerLowerExpr_eval] at hlower
  have hqloReal : (0 : ℝ) < (B.q.lo : ℝ) := by exact_mod_cast hqlo
  have hq : 0 < q := hqloReal.trans_le hqB.1
  have hq1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have hx0 : 0 < (B.s.hi : ℝ) := by exact_mod_cast hshi0
  have hx1 : (B.s.hi : ℝ) < 1 := by exact_mod_cast hshi1
  have hxB := interval_hi_contains hsOrd
  have hwB := B.softW_mem hB hqB hxB
  have hwloReal : (0 : ℝ) ≤ (B.w.lo : ℝ) := by exact_mod_cast hwlo
  have hw0 : 0 ≤ softW q (B.s.hi : ℝ) := hwloReal.trans hwB.1
  have hw1 : softW q (B.s.hi : ℝ) < 1 :=
    hwB.2.trans_lt (by exact_mod_cast hwhi)
  have hsBounds := softT_bounds hterms hx0.le hx1
  have hwBounds := softT_bounds hterms hw0 hw1
  have hAk : 0 ≤ A q * softKappa q := by
    exact (mul_pos (A_pos_of_pos_le_qSoft hq hqs.le)
      (by rw [softKappa]; exact div_pos (by linarith) (by linarith))).le
  rw [softDividedInnerAt]
  exact lt_of_lt_of_le hlower
    (sub_le_sub (mul_le_mul_of_nonneg_left hwBounds.1 hAk) hsBounds.2)
theorem innerRoot_mem {terms : Nat} {B : SoftBox}
    (hterms : 0 < terms) (hB : B.BaseCertified terms)
    {q : ℝ} (hqB : B.q.Contains q) (hqs : q < qSoft) :
    oneCutSoftS q ∈ Ioo (B.s.lo : ℝ) (B.s.hi : ℝ) := by
  rcases geometry_of_base hB with
    ⟨hqOrd, hsOrd, hzmOrd, hwOrd, htsOrd, htpsOrd, htwOrd, htpwOrd,
      hqlo, hqhi, hslo, hshi0, hshi1, hwlo, hwhi, hzmlo⟩
  have hqloReal : (0 : ℝ) < (B.q.lo : ℝ) := by exact_mod_cast hqlo
  have hq : 0 < q := hqloReal.trans_le hqB.1
  have hq1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have hactual := oneCutSoftS_mem_Ioo hq hqs
  constructor
  · by_cases hlo0 : B.s.lo = 0
    · rw [hlo0]
      norm_num
      exact hactual.1
    · have hx0 : 0 < (B.s.lo : ℝ) := by
        have hx0' : (0 : Rat) < B.s.lo := lt_of_le_of_ne hslo (Ne.symm hlo0)
        exact_mod_cast hx0'
      have hx1 : (B.s.lo : ℝ) < 1 :=
        (by exact_mod_cast hsOrd : (B.s.lo : ℝ) ≤ (B.s.hi : ℝ)).trans_lt
          (by exact_mod_cast hshi1)
      have hwB := B.softW_mem hB hqB (interval_lo_contains hsOrd)
      have hw1 : softW q (B.s.lo : ℝ) < 1 :=
        hwB.2.trans_lt (by exact_mod_cast hwhi)
      exact softDividedInner_neg_imp_lt_actual hq hqs hx0 hx1 hw1
        (softDividedInner_lo_neg hterms hB hqB hqs hlo0)
  · have hx0 : 0 < (B.s.hi : ℝ) := by exact_mod_cast hshi0
    have hx1 : (B.s.hi : ℝ) < 1 := by exact_mod_cast hshi1
    have hwB := B.softW_mem hB hqB (interval_hi_contains hsOrd)
    have hw1 : softW q (B.s.hi : ℝ) < 1 :=
      hwB.2.trans_lt (by exact_mod_cast hwhi)
    exact softDividedInner_pos_imp_actual_lt hq hqs hx0 hx1 hw1
      (softDividedInner_hi_pos hterms hB hqB hqs)
private theorem outerLowerVars_contains {terms : Nat} {B : SoftBox}
    (hB : B.BaseCertified terms) {q : ℝ} (hqB : B.q.Contains q) :
    ∀ i, (B.outerLowerVars i).Contains
      (![q, (B.s.lo : ℝ), (B.zm.lo : ℝ), (B.ts.lo : ℝ),
        (B.tps.lo : ℝ), (B.tw.lo : ℝ), (B.tpw.lo : ℝ)] i) := by
  rcases geometry_of_base hB with
    ⟨hq, hs, hzm, hw, hts, htps, htw, htpw, _⟩
  intro i
  fin_cases i
  · exact hqB
  · exact interval_lo_contains hs
  · simpa [outerLowerVars] using! RatInterval.point_contains B.zm.lo
  · exact interval_lo_contains hts
  · exact interval_lo_contains htps
  · exact interval_lo_contains htw
  · exact interval_lo_contains htpw
private theorem outerUpperVars_contains {terms : Nat} {B : SoftBox}
    (hB : B.BaseCertified terms) {q : ℝ} (hqB : B.q.Contains q) :
    ∀ i, (B.outerUpperVars i).Contains
      (![q, (B.s.lo : ℝ), (B.zm.hi : ℝ), (B.ts.lo : ℝ),
        (B.tps.lo : ℝ), (B.tw.lo : ℝ), (B.tpw.lo : ℝ)] i) := by
  rcases geometry_of_base hB with
    ⟨hq, hs, hzm, hw, hts, htps, htw, htpw, _⟩
  intro i
  fin_cases i
  · exact hqB
  · exact interval_lo_contains hs
  · simpa [outerUpperVars] using! RatInterval.point_contains B.zm.hi
  · exact interval_lo_contains hts
  · exact interval_lo_contains htps
  · exact interval_lo_contains htw
  · exact interval_lo_contains htpw
theorem outerRoot_mem {terms : Nat} {B : SoftBox}
    (hB : B.BaseCertified terms) {q : ℝ}
    (hqB : B.q.Contains q) (hqs : q < qSoft) :
    zMinus q ∈ Ioo (B.zm.lo : ℝ) (B.zm.hi : ℝ) := by
  rcases geometry_of_base hB with
    ⟨hqOrd, hsOrd, hzmOrd, hwOrd, htsOrd, htpsOrd, htwOrd, htpwOrd,
      hqlo, hqhi, hslo, hshi0, hshi1, hwlo, hwhi, hzmlo⟩
  rcases roots_of_base hB with ⟨hlo, hhi, hslope, hmlo, hmhi⟩
  have hqloReal : (0 : ℝ) < (B.q.lo : ℝ) := by exact_mod_cast hqlo
  have hq : 0 < q := hqloReal.trans_le hqB.1
  have hmLo := evalPositive_sound (lowerVars_ordered hB).2
    (outerLowerVars_contains hB hqB) hmlo
  have hmHi := evalNegative_sound (upperVars_ordered hB).2
    (outerUpperVars_contains hB hqB) hmhi
  rw [softOuterResidualExpr_eval] at hmLo hmHi
  have h1lo : (1 : ℝ) < (B.zm.lo : ℝ) := by exact_mod_cast hzmlo
  have h1hi : (1 : ℝ) < (B.zm.hi : ℝ) :=
    h1lo.trans_le (by exact_mod_cast hzmOrd)
  exact ⟨scaledOuterResidual_pos_imp_lt_zMinus hq hqs.le h1lo hmLo,
    scaledOuterResidual_neg_imp_zMinus_lt hq hqs.le
      h1hi hmHi⟩
theorem vars_contains_actual {terms : Nat} {B : SoftBox}
    (hterms : 0 < terms) (hB : B.BaseCertified terms)
    {q : ℝ} (hqB : B.q.Contains q) (hqs : q < qSoft) :
    ∀ i, (B.vars i).Contains
      (![q, oneCutSoftS q, zMinus q, softT (oneCutSoftS q),
        softTPrime (oneCutSoftS q), softT (softW q (oneCutSoftS q)),
        softTPrime (softW q (oneCutSoftS q))] i) := by
  rcases geometry_of_base hB with
    ⟨hqOrd, hsOrd, hzmOrd, hwOrd, htsOrd, htpsOrd, htwOrd, htpwOrd,
      hqlo, hqhi, hslo, hshi0, hshi1, hwlo, hwhi, hzmlo⟩
  rcases function_of_base hB with ⟨hwCert, hTs, hTps, hTw, hTpw⟩
  have hqloReal : (0 : ℝ) < (B.q.lo : ℝ) := by exact_mod_cast hqlo
  have hq : 0 < q := hqloReal.trans_le hqB.1
  have hsRoot := B.innerRoot_mem hterms hB hqB hqs
  have hzmRoot := B.outerRoot_mem hB hqB hqs
  have hsB : B.s.Contains (oneCutSoftS q) :=
    ⟨hsRoot.1.le, hsRoot.2.le⟩
  have hwB := B.softW_mem hB hqB hsB
  have hs0 : 0 ≤ oneCutSoftS q := (oneCutSoftS_mem_Ioo hq hqs).1.le
  have hs1 : oneCutSoftS q < 1 := oneCutSoftS_mem_Ioo hq hqs |>.2
  have hwloReal : (0 : ℝ) ≤ (B.w.lo : ℝ) := by exact_mod_cast hwlo
  have hw0 : 0 ≤ softW q (oneCutSoftS q) := hwloReal.trans hwB.1
  have hw1 : softW q (oneCutSoftS q) < 1 :=
    hwB.2.trans_lt (by exact_mod_cast hwhi)
  have hTsMem := softT_mem_of_enclosed hsOrd hsB hs0 hs1 hTs hterms
  have hTpsMem := softTPrime_mem_of_enclosed hsOrd hsB hs0 hs1 hTps
  have hTwMem := softT_mem_of_enclosed hwOrd hwB hw0 hw1 hTw hterms
  have hTpwMem := softTPrime_mem_of_enclosed hwOrd hwB hw0 hw1 hTpw
  intro i
  fin_cases i
  · exact hqB
  · exact hsB
  · exact ⟨hzmRoot.1.le, hzmRoot.2.le⟩
  · exact hTsMem
  · exact hTpsMem
  · exact hTwMem
  · exact hTpwMem
theorem lambdaDerivativeFormula_pos_of_certified {terms : Nat}
    {B : SoftBox} (hterms : 0 < terms) (hB : B.PositiveCertified terms)
    {q : ℝ} (hqB : B.q.Contains q) (hqs : q < qSoft) :
    0 < LambdaDerivativeFormula q := by
  have hq : 0 < q := by
    rcases geometry_of_base hB.1 with
      ⟨hqOrd, hsOrd, hzmOrd, hwOrd, htsOrd, htpsOrd, htwOrd, htpwOrd,
        hqlo, _⟩
    have hqloReal : (0 : ℝ) < (B.q.lo : ℝ) := by exact_mod_cast hqlo
    exact hqloReal.trans_le hqB.1
  have heval := evalPositive_sound (B.vars_ordered hB.1)
    (B.vars_contains_actual hterms hB.1 hqB hqs) hB.2
  rw [softCoreExprs_eval, softLambdaDerivativeAt_actual_eq hq hqs] at heval
  exact heval
end SoftBox
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace SoftBox
def PositiveCoverCertified (terms : Nat) (finish : Rat) :
    Rat → List SoftBox → Prop
  | _, [] => False
  | start, [B] =>
      B.q.lo ≤ start ∧ B.PositiveCertified terms ∧ finish ≤ B.q.hi
  | start, B :: B' :: Bs =>
      B.q.lo ≤ start ∧ B.PositiveCertified terms ∧
        PositiveCoverCertified terms finish B.q.hi (B' :: Bs)
instance instDecidablePositiveCoverCertified (terms : Nat)
    (finish start : Rat) (boxes : List SoftBox) :
    Decidable (PositiveCoverCertified terms finish start boxes) := by
  induction boxes generalizing start with
  | nil => unfold PositiveCoverCertified; infer_instance
  | cons B Bs ih =>
      cases Bs with
      | nil => unfold PositiveCoverCertified; infer_instance
      | cons B' Bs =>
          unfold PositiveCoverCertified
          letI := ih B.q.hi
          infer_instance
theorem derivative_positive_of_cover {terms : Nat}
    {finish start : Rat} {boxes : List SoftBox}
    (hterms : 0 < terms)
    (hcover : PositiveCoverCertified terms finish start boxes)
    {q : ℝ} (hq : (start : ℝ) ≤ q ∧ q ≤ (finish : ℝ))
    (hqs : q < qSoft) :
    0 < LambdaDerivativeFormula q := by
  induction boxes generalizing start with
  | nil =>
      simp only [PositiveCoverCertified] at hcover
  | cons B Bs ih =>
      cases Bs with
      | nil =>
        simp only [PositiveCoverCertified] at hcover
        apply B.lambdaDerivativeFormula_pos_of_certified hterms hcover.2.1
        · constructor
          · have hlo : (B.q.lo : ℝ) ≤ (start : ℝ) := by
              exact_mod_cast hcover.1
            exact hlo.trans hq.1
          · exact hq.2.trans (by exact_mod_cast hcover.2.2)
        · exact hqs
      | cons B' Bs =>
        simp only [PositiveCoverCertified] at hcover
        by_cases hqhi : q ≤ (B.q.hi : ℝ)
        · apply B.lambdaDerivativeFormula_pos_of_certified hterms hcover.2.1
          · constructor
            · have hlo : (B.q.lo : ℝ) ≤ (start : ℝ) := by
                exact_mod_cast hcover.1
              exact hlo.trans hq.1
            · exact hqhi
          · exact hqs
        · exact ih hcover.2.2 ⟨(lt_of_not_ge hqhi).le, hq.2⟩
end SoftBox
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxRecDepth 100000 in
def mkSoft (shift : Nat)
    (qlo qhi slo shi zmlo zmhi wlo whi tslo tshi tpslo tpshi
      twlo twhi tpwlo tpwhi : Rat) : SoftBox :=
  ⟨shift, ⟨qlo, qhi⟩, ⟨slo, shi⟩, ⟨zmlo, zmhi⟩,
    ⟨wlo, whi⟩, ⟨tslo, tshi⟩, ⟨tpslo, tpshi⟩,
    ⟨twlo, twhi⟩, ⟨tpwlo, tpwhi⟩⟩
set_option maxRecDepth 100000 in
def box0 : SoftBox :=
  mkSoft 3 (1/10) (50229/500000) (99281/500000) (55251/250000) (1467759/1000000) (1470751/1000000) (296617/1000000) (165377/500000) (1075397/1000000) (108531/100000) (85931/200000) (452513/1000000) (1121331/1000000) (569667/500000) (244843/500000) (544497/1000000)
set_option maxRecDepth 100000 in
def box1 : SoftBox :=
  mkSoft 3 (50229/500000) (100927/1000000) (19433/100000) (217317/1000000) (1468119/1000000) (1471177/1000000) (290833/1000000) (325853/1000000) (536783/500000) (1083659/1000000) (427249/1000000) (28127/62500) (1118417/1000000) (113669/100000) (121479/250000) (539887/1000000)
set_option maxRecDepth 100000 in
def box2 : SoftBox :=
  mkSoft 3 (100927/1000000) (50703/500000) (190019/1000000) (213513/1000000) (367123/250000) (1471609/1000000) (7123/25000) (320769/1000000) (33491/31250) (216393/200000) (84963/200000) (447491/1000000) (1115467/1000000) (566987/500000) (120523/250000) (53517/100000)
set_option maxRecDepth 100000 in
def box3 : SoftBox :=
  mkSoft 3 (50703/500000) (12737/125000) (9279/50000) (209637/1000000) (183609/125000) (294411/200000) (69701/250000) (315571/1000000) (133727/125000) (1080249/1000000) (16893/40000) (444937/1000000) (556223/500000) (141403/125000) (59771/125000) (530437/1000000)
set_option maxRecDepth 100000 in
def box4 : SoftBox :=
  mkSoft 3 (12737/125000) (102397/1000000) (22629/125000) (102831/500000) (1469263/1000000) (1472511/1000000) (27251/100000) (62043/200000) (533943/500000) (2157/2000) (419791/1000000) (88469/200000) (138671/125000) (564209/500000) (474163/1000000) (262821/500000)
set_option maxRecDepth 100000 in
def box5 : SoftBox :=
  mkSoft 3 (102397/1000000) (25727/250000) (35281/200000) (6299/31250) (367417/250000) (736487/500000) (266083/1000000) (76167/250000) (213187/200000) (1076709/1000000) (417231/1000000) (219849/500000) (1106257/1000000) (562771/500000) (470109/1000000) (520749/1000000)
set_option maxRecDepth 100000 in
def box6 : SoftBox :=
  mkSoft 3 (25727/250000) (10343/100000) (2682/15625) (98701/500000) (1470079/1000000) (29469/20000) (259443/1000000) (149501/500000) (1063943/1000000) (537449/500000) (414619/1000000) (437041/1000000) (275769/250000) (1122633/1000000) (465957/1000000) (10317/20000)
set_option maxRecDepth 100000 in
def box7 : SoftBox :=
  mkSoft 3 (10343/100000) (51981/500000) (16681/100000) (38623/200000) (183813/125000) (1473933/1000000) (252663/1000000) (146569/500000) (1061931/1000000) (536523/500000) (205991/500000) (108583/250000) (1099863/1000000) (1119653/1000000) (461757/1000000) (510859/1000000)
set_option maxRecDepth 100000 in
def box8 : SoftBox :=
  mkSoft 3 (51981/500000) (20901/200000) (161841/1000000) (94377/500000) (1470937/1000000) (147443/100000) (49133/200000) (71787/250000) (529939/500000) (535587/500000) (81859/200000) (86323/200000) (1096583/1000000) (1116641/1000000) (57183/125000) (63233/125000)
set_option maxRecDepth 100000 in
def box9 : SoftBox :=
  mkSoft 3 (20901/200000) (105059/1000000) (78381/500000) (46073/250000) (1471381/1000000) (737469/500000) (119239/500000) (280989/1000000) (264449/250000) (1069271/1000000) (406569/1000000) (428867/1000000) (1093251/1000000) (1113577/1000000) (226549/500000) (500823/1000000)
set_option maxRecDepth 100000 in
def box10 : SoftBox :=
  mkSoft 3 (105059/1000000) (13203/125000) (151571/1000000) (89863/500000) (367959/250000) (23054/15625) (231099/1000000) (137327/500000) (527841/500000) (133417/125000) (403807/1000000) (53261/125000) (272467/250000) (555229/500000) (448661/1000000) (99147/200000)
set_option maxRecDepth 100000 in
def box11 : SoftBox :=
  mkSoft 3 (13203/125000) (106199/1000000) (73149/500000) (87519/500000) (92019/62500) (737991/500000) (223569/1000000) (268113/1000000) (1053551/1000000) (1065363/1000000) (16041/40000) (13227/31250) (217291/200000) (553637/500000) (222091/500000) (122643/250000)
set_option maxRecDepth 100000 in
def box12 : SoftBox :=
  mkSoft 3 (106199/1000000) (21357/200000) (140891/1000000) (170273/1000000) (1472781/1000000) (1476521/1000000) (3372/15625) (261433/1000000) (525691/500000) (1063371/1000000) (99549/250000) (84087/200000) (1082979/1000000) (1104057/1000000) (6869/15625) (485413/1000000)
set_option maxRecDepth 100000 in
def box13 : SoftBox :=
  mkSoft 3 (21357/200000) (53691/500000) (135371/1000000) (41351/250000) (1473269/1000000) (92317/62500) (41569/200000) (63643/250000) (209837/200000) (21227/20000) (79067/200000) (20879/50000) (539727/500000) (1100789/1000000) (86997/200000) (480219/1000000)
set_option maxRecDepth 100000 in
def box14 : SoftBox :=
  mkSoft 3 (53691/500000) (107989/1000000) (16221/125000) (160409/1000000) (147377/100000) (147763/100000) (49931/250000) (247491/1000000) (1046971/1000000) (1059291/1000000) (392457/1000000) (207341/500000) (537951/500000) (219491/200000) (215159/500000) (118739/250000)
set_option maxRecDepth 100000 in
def box15 : SoftBox :=
  mkSoft 3 (107989/1000000) (108607/1000000) (124029/1000000) (19417/125000) (36857/25000) (739101/500000) (191361/1000000) (48053/200000) (1044721/1000000) (211443/200000) (389537/1000000) (411783/1000000) (33509/31250) (1094091/1000000) (425571/1000000) (234853/500000)
set_option maxRecDepth 100000 in
def box16 : SoftBox :=
  mkSoft 3 (108607/1000000) (27309/250000) (59087/500000) (37539/250000) (737401/500000) (295757/200000) (2856/15625) (46569/200000) (260611/250000) (105511/100000) (386587/1000000) (204431/500000) (267157/250000) (1090677/1000000) (84153/200000) (116107/250000)
set_option maxRecDepth 100000 in
def box17 : SoftBox :=
  mkSoft 3 (27309/250000) (27469/250000) (112203/1000000) (36217/250000) (295067/200000) (73969/50000) (173991/1000000) (225227/1000000) (52007/50000) (1052977/1000000) (38361/100000) (405919/1000000) (532461/500000) (1087213/1000000) (415903/1000000) (459123/1000000)
set_option maxRecDepth 100000 in
def box18 : SoftBox :=
  mkSoft 3 (27469/250000) (110527/1000000) (53057/500000) (139471/1000000) (36897/25000) (739993/500000) (6599/40000) (217409/1000000) (1037809/1000000) (16419/15625) (95151/250000) (100739/250000) (1061171/1000000) (10837/10000) (410987/1000000) (113449/250000)
set_option maxRecDepth 100000 in
def box19 : SoftBox :=
  mkSoft 3 (110527/1000000) (111189/1000000) (24977/250000) (26793/200000) (1476437/1000000) (296121/200000) (155737/1000000) (209387/1000000) (1035453/1000000) (1048629/1000000) (188787/500000) (199987/500000) (1057377/1000000) (1080139/1000000) (203011/500000) (7007/15625)
set_option maxRecDepth 100000 in
def box20 : SoftBox :=
  mkSoft 3 (111189/1000000) (55931/500000) (46791/500000) (32087/250000) (738503/500000) (740617/500000) (36567/250000) (40231/200000) (1033071/1000000) (523207/500000) (374519/1000000) (198487/500000) (1053539/1000000) (1076529/1000000) (401009/1000000) (443083/1000000)
set_option maxRecDepth 100000 in
def box21 : SoftBox :=
  mkSoft 3 (55931/500000) (56273/500000) (17427/200000) (122619/1000000) (738793/500000) (370469/250000) (136563/1000000) (19271/100000) (128833/125000) (261043/250000) (371441/1000000) (98489/250000) (524829/500000) (1072871/1000000) (395951/1000000) (218851/500000)
set_option maxRecDepth 100000 in
def box22 : SoftBox :=
  mkSoft 3 (56273/500000) (113241/1000000) (80567/1000000) (116777/1000000) (1478179/1000000) (1482529/1000000) (126619/1000000) (92023/500000) (1028233/1000000) (65119/62500) (184171/500000) (195461/500000) (522867/500000) (534583/500000) (390851/1000000) (216153/500000)
set_option maxRecDepth 100000 in
def box23 : SoftBox :=
  mkSoft 3 (113241/1000000) (113947/1000000) (73877/1000000) (55411/500000) (295757/200000) (296639/200000) (116433/1000000) (175161/1000000) (512889/500000) (103961/100000) (365223/1000000) (387873/1000000) (104177/100000) (213083/200000) (96429/250000) (426901/1000000)
set_option maxRecDepth 100000 in
def box24 : SoftBox :=
  mkSoft 3 (113947/1000000) (22933/200000) (6703/100000) (26193/250000) (7397/5000) (370969/250000) (13243/125000) (166081/1000000) (1023287/1000000) (1037299/1000000) (36207/100000) (384827/1000000) (64859/62500) (106163/100000) (380521/1000000) (105379/250000)
set_option maxRecDepth 100000 in
def box25 : SoftBox :=
  mkSoft 3 (22933/200000) (57697/500000) (60081/1000000) (49289/500000) (1480031/1000000) (742283/500000) (47619/500000) (6269/40000) (1020781/1000000) (129369/125000) (5608/15625) (381747/1000000) (1033693/1000000) (528891/500000) (75063/200000) (416089/1000000)
set_option maxRecDepth 100000 in
def box26 : SoftBox :=
  mkSoft 3 (57697/500000) (23227/200000) (52973/1000000) (92287/1000000) (1480671/1000000) (1485273/1000000) (84219/1000000) (29433/200000) (1018241/1000000) (1032587/1000000) (14229/40000) (378671/1000000) (514791/500000) (526951/500000) (18503/50000) (82137/200000)
set_option maxRecDepth 100000 in
def box27 : SoftBox :=
  mkSoft 3 (23227/200000) (116887/1000000) (45759/1000000) (10731/125000) (92583/62500) (1485989/1000000) (9121/125000) (27463/200000) (203137/200000) (1030187/1000000) (176267/500000) (375563/1000000) (512723/500000) (524979/500000) (182401/500000) (405243/1000000)
set_option maxRecDepth 100000 in
def box28 : SoftBox :=
  mkSoft 3 (116887/1000000) (117651/1000000) (38383/1000000) (79311/1000000) (296399/200000) (1486721/1000000) (61393/1000000) (127253/1000000) (1013097/1000000) (256943/250000) (349317/1000000) (186231/500000) (255313/250000) (32687/31250) (71901/200000) (399829/1000000)
set_option maxRecDepth 100000 in
def box29 : SoftBox :=
  mkSoft 3 (117651/1000000) (118427/1000000) (15433/500000) (18161/250000) (370669/250000) (1487467/1000000) (49523/1000000) (116923/1000000) (1010483/1000000) (1025329/1000000) (43261/125000) (184673/500000) (127127/125000) (26049/25000) (354193/1000000) (49301/125000)
set_option maxRecDepth 100000 in
def box30 : SoftBox :=
  mkSoft 3 (118427/1000000) (23843/200000) (11603/500000) (32923/500000) (1483371/1000000) (744113/500000) (747/20000) (106321/1000000) (251961/250000) (1022859/1000000) (171423/500000) (183109/500000) (15824/15625) (1037889/1000000) (348871/1000000) (48623/125000)
set_option maxRecDepth 100000 in
def box31 : SoftBox :=
  mkSoft 3 (23843/200000) (24003/200000) (15401/1000000) (14729/250000) (18551/12500) (1488999/1000000) (24867/1000000) (1193/12500) (1005181/1000000) (255091/250000) (67919/200000) (363079/1000000) (504207/500000) (103377/100000) (68709/200000) (191779/500000)
set_option maxRecDepth 100000 in
def box32 : SoftBox :=
  mkSoft 3 (24003/200000) (30207/250000) (7417/1000000) (51873/1000000) (928/625) (1489789/1000000) (2403/200000) (84309/1000000) (1002483/1000000) (20357/20000) (336323/1000000) (44993/125000) (502017/500000) (1029617/1000000) (338201/1000000) (189079/500000)
set_option maxRecDepth 100000 in
def box33 : SoftBox :=
  mkSoft 3 (30207/250000) (60837/500000) (0/1) (45119/1000000) (371371/250000) (298133/200000) (0/1) (4599/62500) (1/1) (1015461/1000000) (333333/1000000) (356959/1000000) (1/1) (128209/125000) (333333/1000000) (46631/125000)
set_option maxRecDepth 100000 in
def box34 : SoftBox :=
  mkSoft 3 (60837/500000) (61337/500000) (0/1) (20327/500000) (1485897/1000000) (1491997/1000000) (0/1) (16643/250000) (1/1) (253473/250000) (333333/1000000) (177261/500000) (1/1) (511561/500000) (333333/1000000) (184497/500000)
set_option maxRecDepth 100000 in
def box35 : SoftBox :=
  mkSoft 3 (61337/500000) (15453835581173/125000000000000) (0/1) (15239/500000) (18587/12500) (1492787/1000000) (0/1) (50103/1000000) (1/1) (20207/20000) (333333/1000000) (87263/250000) (1/1) (508611/500000) (333333/1000000) (359707/1000000)
set_option maxRecDepth 100000 in
def boxes : List SoftBox := [
  box0,
  box1,
  box2,
  box3,
  box4,
  box5,
  box6,
  box7,
  box8,
  box9,
  box10,
  box11,
  box12,
  box13,
  box14,
  box15,
  box16,
  box17,
  box18,
  box19,
  box20,
  box21,
  box22,
  box23,
  box24,
  box25,
  box26,
  box27,
  box28,
  box29,
  box30,
  box31,
  box32,
  box33,
  box34,
  box35]
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk0_certified :
    SoftBox.PositiveCoverCertified 8 (box0.q.hi) (1 / 10) [box0] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk1_certified :
    SoftBox.PositiveCoverCertified 8 (box1.q.hi) (box0.q.hi) [box1] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk2_certified :
    SoftBox.PositiveCoverCertified 8 (box2.q.hi) (box1.q.hi) [box2] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk3_certified :
    SoftBox.PositiveCoverCertified 8 (box3.q.hi) (box2.q.hi) [box3] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk4_certified :
    SoftBox.PositiveCoverCertified 8 (box4.q.hi) (box3.q.hi) [box4] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk5_certified :
    SoftBox.PositiveCoverCertified 8 (box5.q.hi) (box4.q.hi) [box5] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk6_certified :
    SoftBox.PositiveCoverCertified 8 (box6.q.hi) (box5.q.hi) [box6] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk7_certified :
    SoftBox.PositiveCoverCertified 8 (box7.q.hi) (box6.q.hi) [box7] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk8_certified :
    SoftBox.PositiveCoverCertified 8 (box8.q.hi) (box7.q.hi) [box8] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk9_certified :
    SoftBox.PositiveCoverCertified 8 (box9.q.hi) (box8.q.hi) [box9] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk10_certified :
    SoftBox.PositiveCoverCertified 8 (box10.q.hi) (box9.q.hi) [box10] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk11_certified :
    SoftBox.PositiveCoverCertified 8 (box11.q.hi) (box10.q.hi) [box11] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk12_certified :
    SoftBox.PositiveCoverCertified 8 (box12.q.hi) (box11.q.hi) [box12] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk13_certified :
    SoftBox.PositiveCoverCertified 8 (box13.q.hi) (box12.q.hi) [box13] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk14_certified :
    SoftBox.PositiveCoverCertified 8 (box14.q.hi) (box13.q.hi) [box14] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk15_certified :
    SoftBox.PositiveCoverCertified 8 (box15.q.hi) (box14.q.hi) [box15] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk16_certified :
    SoftBox.PositiveCoverCertified 8 (box16.q.hi) (box15.q.hi) [box16] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk17_certified :
    SoftBox.PositiveCoverCertified 8 (box17.q.hi) (box16.q.hi) [box17] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk18_certified :
    SoftBox.PositiveCoverCertified 8 (box18.q.hi) (box17.q.hi) [box18] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk19_certified :
    SoftBox.PositiveCoverCertified 8 (box19.q.hi) (box18.q.hi) [box19] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk20_certified :
    SoftBox.PositiveCoverCertified 8 (box20.q.hi) (box19.q.hi) [box20] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk21_certified :
    SoftBox.PositiveCoverCertified 8 (box21.q.hi) (box20.q.hi) [box21] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk22_certified :
    SoftBox.PositiveCoverCertified 8 (box22.q.hi) (box21.q.hi) [box22] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk23_certified :
    SoftBox.PositiveCoverCertified 8 (box23.q.hi) (box22.q.hi) [box23] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk24_certified :
    SoftBox.PositiveCoverCertified 8 (box24.q.hi) (box23.q.hi) [box24] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk25_certified :
    SoftBox.PositiveCoverCertified 8 (box25.q.hi) (box24.q.hi) [box25] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk26_certified :
    SoftBox.PositiveCoverCertified 8 (box26.q.hi) (box25.q.hi) [box26] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk27_certified :
    SoftBox.PositiveCoverCertified 8 (box27.q.hi) (box26.q.hi) [box27] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk28_certified :
    SoftBox.PositiveCoverCertified 8 (box28.q.hi) (box27.q.hi) [box28] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk29_certified :
    SoftBox.PositiveCoverCertified 8 (box29.q.hi) (box28.q.hi) [box29] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk30_certified :
    SoftBox.PositiveCoverCertified 8 (box30.q.hi) (box29.q.hi) [box30] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk31_certified :
    SoftBox.PositiveCoverCertified 8 (box31.q.hi) (box30.q.hi) [box31] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk32_certified :
    SoftBox.PositiveCoverCertified 8 (box32.q.hi) (box31.q.hi) [box32] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk33_certified :
    SoftBox.PositiveCoverCertified 8 (box33.q.hi) (box32.q.hi) [box33] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk34_certified :
    SoftBox.PositiveCoverCertified 8 (box34.q.hi) (box33.q.hi) [box34] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutSoftCandidates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk35_certified :
    SoftBox.PositiveCoverCertified 8 (qSoftUpperRat) (box34.q.hi) [box35] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutSoftCandidates
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutSoftCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem positive_cover_mono_start {terms : Nat}
    {finish start start' : Rat} {boxes : List SoftBox}
    (hstart : start ≤ start')
    (hcover : SoftBox.PositiveCoverCertified terms finish start boxes) :
    SoftBox.PositiveCoverCertified terms finish start' boxes := by
  cases boxes with
  | nil => simp [SoftBox.PositiveCoverCertified] at hcover
  | cons B Bs =>
      cases Bs with
      | nil =>
          simp only [SoftBox.PositiveCoverCertified] at hcover ⊢
          exact ⟨hcover.1.trans hstart, hcover.2⟩
      | cons B' Bs =>
          simp only [SoftBox.PositiveCoverCertified] at hcover ⊢
          exact ⟨hcover.1.trans hstart, hcover.2⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem positive_cover_append {terms : Nat}
    {finish mid start : Rat} {left right : List SoftBox}
    (hleft : SoftBox.PositiveCoverCertified terms mid start left)
    (hright : SoftBox.PositiveCoverCertified terms finish mid right) :
    SoftBox.PositiveCoverCertified terms finish start (left ++ right) := by
  induction left generalizing start with
  | nil => simp [SoftBox.PositiveCoverCertified] at hleft
  | cons B Bs ih =>
      cases Bs with
      | nil =>
          cases right with
          | nil => simp [SoftBox.PositiveCoverCertified] at hright
          | cons C Cs =>
              simp only [List.cons_append, List.nil_append,
                SoftBox.PositiveCoverCertified] at hleft ⊢
              exact ⟨hleft.1, hleft.2.1,
                positive_cover_mono_start hleft.2.2 hright⟩
      | cons B' Bs =>
          simp only [List.cons_append,
            SoftBox.PositiveCoverCertified] at hleft ⊢
          exact ⟨hleft.1, hleft.2.1, ih hleft.2.2⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem positiveCover_certified :
    SoftBox.PositiveCoverCertified 8 qSoftUpperRat (1 / 10) boxes := by
  have h35 := positiveCoverChunk35_certified
  have h34 := positive_cover_append positiveCoverChunk34_certified h35
  have h33 := positive_cover_append positiveCoverChunk33_certified h34
  have h32 := positive_cover_append positiveCoverChunk32_certified h33
  have h31 := positive_cover_append positiveCoverChunk31_certified h32
  have h30 := positive_cover_append positiveCoverChunk30_certified h31
  have h29 := positive_cover_append positiveCoverChunk29_certified h30
  have h28 := positive_cover_append positiveCoverChunk28_certified h29
  have h27 := positive_cover_append positiveCoverChunk27_certified h28
  have h26 := positive_cover_append positiveCoverChunk26_certified h27
  have h25 := positive_cover_append positiveCoverChunk25_certified h26
  have h24 := positive_cover_append positiveCoverChunk24_certified h25
  have h23 := positive_cover_append positiveCoverChunk23_certified h24
  have h22 := positive_cover_append positiveCoverChunk22_certified h23
  have h21 := positive_cover_append positiveCoverChunk21_certified h22
  have h20 := positive_cover_append positiveCoverChunk20_certified h21
  have h19 := positive_cover_append positiveCoverChunk19_certified h20
  have h18 := positive_cover_append positiveCoverChunk18_certified h19
  have h17 := positive_cover_append positiveCoverChunk17_certified h18
  have h16 := positive_cover_append positiveCoverChunk16_certified h17
  have h15 := positive_cover_append positiveCoverChunk15_certified h16
  have h14 := positive_cover_append positiveCoverChunk14_certified h15
  have h13 := positive_cover_append positiveCoverChunk13_certified h14
  have h12 := positive_cover_append positiveCoverChunk12_certified h13
  have h11 := positive_cover_append positiveCoverChunk11_certified h12
  have h10 := positive_cover_append positiveCoverChunk10_certified h11
  have h9 := positive_cover_append positiveCoverChunk9_certified h10
  have h8 := positive_cover_append positiveCoverChunk8_certified h9
  have h7 := positive_cover_append positiveCoverChunk7_certified h8
  have h6 := positive_cover_append positiveCoverChunk6_certified h7
  have h5 := positive_cover_append positiveCoverChunk5_certified h6
  have h4 := positive_cover_append positiveCoverChunk4_certified h5
  have h3 := positive_cover_append positiveCoverChunk3_certified h4
  have h2 := positive_cover_append positiveCoverChunk2_certified h3
  have h1 := positive_cover_append positiveCoverChunk1_certified h2
  have h0 := positive_cover_append positiveCoverChunk0_certified h1
  simpa [boxes] using! h0
end OneCutSoftCandidates
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
namespace OneCutSoftCandidates
theorem lambdaDerivativeFormula_pos_soft {q : ℝ}
    (hq : (1 / 10 : ℝ) ≤ q) (hqs : q < qSoft) :
    0 < LambdaDerivativeFormula q := by
  apply SoftBox.derivative_positive_of_cover (by norm_num)
    positiveCover_certified
  · constructor
    · norm_num at hq ⊢
      exact hq
    · exact hqs.le.trans qSoft_lt_qSoftUpper.le
  · exact hqs
end OneCutSoftCandidates
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
open OneCutTailCertificate
open OneCutTailCertificate.OneCutRegularSignCover
open OneCutLocalConvexCover20
open OneCutStationaryPoint
private theorem c_mem_local :
    c ∈ Ioo (localStart : ℝ) (localFinish : ℝ) := by
  constructor
  · exact (by
      norm_num [localStart, OneCutStationaryBox.qLeftRat,
        OneCutStationaryBox.qCenterRat, OneCutStationaryBox.qRadiusRat] :
        (localStart : ℝ) < (OneCutStationaryBox.qLeftRat : ℝ)).trans c_mem.1
  · exact c_mem.2.trans (by
      norm_num [localFinish, OneCutStationaryBox.qRightRat,
        OneCutStationaryBox.qCenterRat, OneCutStationaryBox.qRadiusRat] :
        (OneCutStationaryBox.qRightRat : ℝ) < (localFinish : ℝ))
theorem lambdaDerivativeFormula_neg_global {q : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) c) :
    LambdaDerivativeFormula q < 0 := by
  by_cases htail : q ≤ (tailQ : ℝ)
  · exact lambdaDerivativeFormula_neg_of_le_tailQ hq.1 htail
  by_cases hlocal : q ≤ (localStart : ℝ)
  · exact lambdaDerivativeFormula_neg_regular
      ⟨(lt_of_not_ge htail).le, hlocal⟩
  · have hmono := strictMonoOn_lambdaDerivativeFormula_local
      ⟨(lt_of_not_ge hlocal).le, hq.2.le.trans c_mem_local.2.le⟩
      ⟨c_mem_local.1.le, c_mem_local.2.le⟩ hq.2
    rwa [c_derivative_zero] at hmono
theorem lambdaDerivativeFormula_pos_global {q : ℝ}
    (hq : q ∈ Ioo c qSoft) :
    0 < LambdaDerivativeFormula q := by
  by_cases hlocal : q ≤ (localFinish : ℝ)
  · have hmono := strictMonoOn_lambdaDerivativeFormula_local
      ⟨c_mem_local.1.le, c_mem_local.2.le⟩
      ⟨c_mem_local.1.le.trans hq.1.le, hlocal⟩ hq.1
    rwa [c_derivative_zero] at hmono
  by_cases hregular : q ≤ (1 / 10 : ℝ)
  · have hfinish : q ≤ (positiveFinish : ℝ) := by
      norm_num [positiveFinish] at hregular ⊢
      exact hregular
    exact lambdaDerivativeFormula_pos_regular
      ⟨(lt_of_not_ge hlocal).le, hfinish⟩
  · exact OneCutSoftCandidates.lambdaDerivativeFormula_pos_soft
      (lt_of_not_ge hregular).le hq.2
end
end Erdos1038
end

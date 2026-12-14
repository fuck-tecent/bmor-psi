import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsCertDataA
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsCertDataB
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsCertDataC

section PsCertTableScope

namespace PS.DP.Cert

def witness (o : Bool) (k i : ℕ) : ℕ :=
  if k = 280 then 1814 else
    let j := if o then k+80 else k-80
    readVal (if j < 120 then wordsA j else if j < 240 then wordsB j else wordsC j) i

theorem finalRow (o : Bool) (i : ℕ) (_hi : i < 144) : witness o 280 i = 1814 := by
  rfl

theorem bridge (o : Bool) (i : ℕ) (hi : i < 144) : witness o 240 i ≤ 4*1814 := by
  have h : every (fun j => decide (witness o 240 j ≤ 4*1814)) 144 = true := by
    cases o <;> decide +kernel
  exact of_decide_eq_true (every_spec h i hi)

end PS.DP.Cert

end PsCertTableScope

section PsCertEvenScope

namespace PS.DP.Cert

set_option maxHeartbeats 3000000 in
private theorem even80 : Good witness false 80 90 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem even90 : Good witness false 90 100 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem even100 : Good witness false 100 110 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem even110 : Good witness false 110 120 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem even120 : Good witness false 120 130 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem even130 : Good witness false 130 140 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem even140 : Good witness false 140 150 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem even150 : Good witness false 150 160 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem even160 : Good witness false 160 170 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem even170 : Good witness false 170 180 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem even180 : Good witness false 180 190 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem even190 : Good witness false 190 200 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem even200 : Good witness false 200 210 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem even210 : Good witness false 210 220 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem even220 : Good witness false 220 230 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem even230 : Good witness false 230 240 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem even240 : Good witness false 240 250 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem even250 : Good witness false 250 260 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem even260 : Good witness false 260 270 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem even270 : Good witness false 270 280 := by
  apply checked
  decide +kernel

theorem evenSteps : Good witness false 80 280 :=
  (join (join (join (join (join even80 even90) even100) (join even110 even120)) (join (join (join even130 even140) even150) (join even160 even170))) (join (join (join (join even180 even190) even200) (join even210 even220)) (join (join (join even230 even240) even250) (join even260 even270))))

end PS.DP.Cert

end PsCertEvenScope

section PsCertOddScope

namespace PS.DP.Cert

set_option maxHeartbeats 3000000 in
private theorem odd120 : Good witness true 120 130 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem odd130 : Good witness true 130 140 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem odd140 : Good witness true 140 150 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem odd150 : Good witness true 150 160 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem odd160 : Good witness true 160 170 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem odd170 : Good witness true 170 180 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem odd180 : Good witness true 180 190 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem odd190 : Good witness true 190 200 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem odd200 : Good witness true 200 210 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem odd210 : Good witness true 210 220 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem odd220 : Good witness true 220 230 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem odd230 : Good witness true 230 240 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem odd240 : Good witness true 240 250 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem odd250 : Good witness true 250 260 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem odd260 : Good witness true 260 270 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem odd270 : Good witness true 270 280 := by
  apply checked
  decide +kernel

theorem oddSteps : Good witness true 120 280 :=
  (join (join (join (join odd120 odd130) (join odd140 odd150)) (join (join odd160 odd170) (join odd180 odd190))) (join (join (join odd200 odd210) (join odd220 odd230)) (join (join odd240 odd250) (join odd260 odd270))))

end PS.DP.Cert

end PsCertOddScope

section PsCertStartScope

namespace PS.DP.Cert

set_option maxHeartbeats 3000000 in
private theorem part1 : sumRows witness 1 9 = 1569 := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem part9 : sumRows witness 9 17 = 1500 := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem part17 : sumRows witness 17 25 = 1436 := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem part25 : sumRows witness 25 33 = 1372 := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem part33 : sumRows witness 33 41 = 1325 := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem part41 : sumRows witness 41 49 = 2431 := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem part49 : sumRows witness 49 57 = 9247 := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem part57 : sumRows witness 57 65 = 38687 := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem part65 : sumRows witness 65 73 = 110250 := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem part73 : sumRows witness 73 81 = 249766 := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem part81 : sumRows witness 81 89 = 441419 := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem part89 : sumRows witness 89 97 = 537895 := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem part97 : sumRows witness 97 105 = 491993 := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem part105 : sumRows witness 105 113 = 414494 := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem part113 : sumRows witness 113 121 = 369112 := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem part121 : sumRows witness 121 129 = 371096 := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem part129 : sumRows witness 129 136 = 322828 := by decide +kernel

theorem rows1to17 : sumRows witness 1 17 = 3069 :=
  sumRows_join witness (a := 1) (b := 9) (c := 17) (d := 1569) (e := 1500)
    (by decide) (by decide) (by decide) part1 part9

theorem rows17to33 : sumRows witness 17 33 = 2808 :=
  sumRows_join witness (a := 17) (b := 25) (c := 33) (d := 1436) (e := 1372)
    (by decide) (by decide) (by decide) part17 part25

theorem rows1to33 : sumRows witness 1 33 = 5877 :=
  sumRows_join witness (a := 1) (b := 17) (c := 33) (d := 3069) (e := 2808)
    (by decide) (by decide) (by decide) rows1to17 rows17to33

theorem rows33to49 : sumRows witness 33 49 = 3756 :=
  sumRows_join witness (a := 33) (b := 41) (c := 49) (d := 1325) (e := 2431)
    (by decide) (by decide) (by decide) part33 part41

theorem rows49to65 : sumRows witness 49 65 = 47934 :=
  sumRows_join witness (a := 49) (b := 57) (c := 65) (d := 9247) (e := 38687)
    (by decide) (by decide) (by decide) part49 part57

theorem rows33to65 : sumRows witness 33 65 = 51690 :=
  sumRows_join witness (a := 33) (b := 49) (c := 65) (d := 3756) (e := 47934)
    (by decide) (by decide) (by decide) rows33to49 rows49to65

theorem rows1to65 : sumRows witness 1 65 = 57567 :=
  sumRows_join witness (a := 1) (b := 33) (c := 65) (d := 5877) (e := 51690)
    (by decide) (by decide) (by decide) rows1to33 rows33to65

theorem rows65to81 : sumRows witness 65 81 = 360016 :=
  sumRows_join witness (a := 65) (b := 73) (c := 81) (d := 110250) (e := 249766)
    (by decide) (by decide) (by decide) part65 part73

theorem rows81to97 : sumRows witness 81 97 = 979314 :=
  sumRows_join witness (a := 81) (b := 89) (c := 97) (d := 441419) (e := 537895)
    (by decide) (by decide) (by decide) part81 part89

theorem rows65to97 : sumRows witness 65 97 = 1339330 :=
  sumRows_join witness (a := 65) (b := 81) (c := 97) (d := 360016) (e := 979314)
    (by decide) (by decide) (by decide) rows65to81 rows81to97

theorem rows97to113 : sumRows witness 97 113 = 906487 :=
  sumRows_join witness (a := 97) (b := 105) (c := 113) (d := 491993) (e := 414494)
    (by decide) (by decide) (by decide) part97 part105

theorem rows121to136 : sumRows witness 121 136 = 693924 :=
  sumRows_join witness (a := 121) (b := 129) (c := 136) (d := 371096) (e := 322828)
    (by decide) (by decide) (by decide) part121 part129

theorem rows113to136 : sumRows witness 113 136 = 1063036 :=
  sumRows_join witness (a := 113) (b := 121) (c := 136) (d := 369112) (e := 693924)
    (by decide) (by decide) (by decide) part113 rows121to136

theorem rows97to136 : sumRows witness 97 136 = 1969523 :=
  sumRows_join witness (a := 97) (b := 113) (c := 136) (d := 906487) (e := 1063036)
    (by decide) (by decide) (by decide) rows97to113 rows113to136

theorem rows65to136 : sumRows witness 65 136 = 3308853 :=
  sumRows_join witness (a := 65) (b := 97) (c := 136) (d := 1339330) (e := 1969523)
    (by decide) (by decide) (by decide) rows65to97 rows97to136

theorem rows1to136 : sumRows witness 1 136 = 3366420 :=
  sumRows_join witness (a := 1) (b := 65) (c := 136) (d := 57567) (e := 3308853)
    (by decide) (by decide) (by decide) rows1to65 rows65to136

theorem rootChecked : (∑ y ∈ Finset.Ico 1 136, ∑ x ∈ Finset.Ico y 200, rootFee witness x y) ≤ 3366420 := by
  rw [← sumRows_eq witness (by decide) (by decide)]
  exact rows1to136.le

end PS.DP.Cert

end PsCertStartScope

section PsCertScope

/- Integer certificate for both parities and the initial sum. -/
namespace PS.DP

theorem has_table : ∃ t : Table, Checked t := by
  refine ⟨Cert.witness, ?_, Cert.finalRow, Cert.bridge, Cert.rootChecked⟩
  intro o
  cases o with
  | false => exact Cert.evenSteps
  | true => exact Cert.oddSteps

end PS.DP

end PsCertScope

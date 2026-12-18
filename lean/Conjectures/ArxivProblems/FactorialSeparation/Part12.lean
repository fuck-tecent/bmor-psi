import Conjectures.ArxivProblems.FactorialSeparation.Part11

namespace FactorialSeparation
open Real Finset
noncomputable section

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount1600_0 :
    tableA 1600 (cubeChunk 0 48) = 112380813 ∧ tableT 1600 (cubeChunk 0 48) = 3681 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount1600_48 :
    tableA 1600 (cubeChunk 48 58) = 4333450 ∧ tableT 1600 (cubeChunk 48 58) = 704 := by
  constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCountTotal1600 :
    tableA 1600 (cubePrimes 173) = 116714263 ∧ tableT 1600 (cubePrimes 173) = 4385 :=
  (cubeChunk_tableJoin (by decide) (by decide) cubeCount1600_0 cubeCount1600_48)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeScaledCheck1600 : tablePass 1600 12 3 (cubePrimes 173) := by
  unfold tablePass
  rw [cubeCountTotal1600.1,cubeCountTotal1600.2]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount3200_0 :
    tableA 3200 (cubeChunk 0 48) = 112833924 ∧ tableT 3200 (cubeChunk 0 48) = 3931 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount3200_48 :
    tableA 3200 (cubeChunk 48 86) = 13414173 ∧ tableT 3200 (cubeChunk 48 86) = 2692 := by
  constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCountTotal3200 :
    tableA 3200 (cubePrimes 257) = 126248097 ∧ tableT 3200 (cubePrimes 257) = 6623 :=
  (cubeChunk_tableJoin (by decide) (by decide) cubeCount3200_0 cubeCount3200_48)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeScaledCheck3200 : tablePass 3200 13 3 (cubePrimes 257) := by
  unfold tablePass
  rw [cubeCountTotal3200.1,cubeCountTotal3200.2]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount6400_0 :
    tableA 6400 (cubeChunk 0 48) = 113132122 ∧ tableT 6400 (cubeChunk 0 48) = 4228 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount6400_48 :
    tableA 6400 (cubeChunk 48 96) = 16275732 ∧ tableT 6400 (cubeChunk 48 96) = 3467 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount6400_96 :
    tableA 6400 (cubeChunk 96 134) = 6984618 ∧ tableT 6400 (cubeChunk 96 134) = 2426 := by
  constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCountTotal6400 :
    tableA 6400 (cubePrimes 401) = 136392472 ∧ tableT 6400 (cubePrimes 401) = 10121 :=
  (cubeChunk_tableJoin (by decide) (by decide) cubeCount6400_0 (cubeChunk_tableJoin (by decide) (by decide) cubeCount6400_48 cubeCount6400_96))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeScaledCheck6400 : tablePass 6400 14 3 (cubePrimes 401) := by
  unfold tablePass
  rw [cubeCountTotal6400.1,cubeCountTotal6400.2]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount12800_0 :
    tableA 12800 (cubeChunk 0 48) = 113418425 ∧ tableT 12800 (cubeChunk 0 48) = 4865 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount12800_48 :
    tableA 12800 (cubeChunk 48 96) = 16275732 ∧ tableT 12800 (cubeChunk 48 96) = 3467 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount12800_96 :
    tableA 12800 (cubeChunk 96 144) = 8295433 ∧ tableT 12800 (cubeChunk 96 144) = 2983 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount12800_144 :
    tableA 12800 (cubeChunk 144 192) = 6894853 ∧ tableT 12800 (cubeChunk 144 192) = 3434 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount12800_192 :
    tableA 12800 (cubeChunk 192 200) = 1489122 ∧ tableT 12800 (cubeChunk 192 200) = 883 := by
  constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCountTotal12800 :
    tableA 12800 (cubePrimes 599) = 146373565 ∧ tableT 12800 (cubePrimes 599) = 15632 :=
  (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount12800_0 cubeCount12800_48) (cubeChunk_tableJoin (by decide) (by decide) cubeCount12800_96 (cubeChunk_tableJoin (by decide) (by decide) cubeCount12800_144 cubeCount12800_192)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeScaledCheck12800 : tablePass 12800 15 3 (cubePrimes 599) := by
  unfold tablePass
  rw [cubeCountTotal12800.1,cubeCountTotal12800.2]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount25600_0 :
    tableA 25600 (cubeChunk 0 48) = 113545585 ∧ tableT 25600 (cubeChunk 0 48) = 5411 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount25600_48 :
    tableA 25600 (cubeChunk 48 96) = 16275732 ∧ tableT 25600 (cubeChunk 48 96) = 3467 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount25600_96 :
    tableA 25600 (cubeChunk 96 144) = 8295433 ∧ tableT 25600 (cubeChunk 96 144) = 2983 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount25600_144 :
    tableA 25600 (cubeChunk 144 192) = 6894853 ∧ tableT 25600 (cubeChunk 144 192) = 3434 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount25600_192 :
    tableA 25600 (cubeChunk 192 240) = 5542014 ∧ tableT 25600 (cubeChunk 192 240) = 3579 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount25600_240 :
    tableA 25600 (cubeChunk 240 288) = 3819620 ∧ tableT 25600 (cubeChunk 240 288) = 3084 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount25600_288 :
    tableA 25600 (cubeChunk 288 318) = 2392983 ∧ tableT 25600 (cubeChunk 288 318) = 2203 := by
  constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCountTotal25600 :
    tableA 25600 (cubePrimes 953) = 156766220 ∧ tableT 25600 (cubePrimes 953) = 24161 :=
  (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount25600_0 (cubeChunk_tableJoin (by decide) (by decide) cubeCount25600_48 cubeCount25600_96)) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount25600_144 cubeCount25600_192) (cubeChunk_tableJoin (by decide) (by decide) cubeCount25600_240 cubeCount25600_288)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeScaledCheck25600 : tablePass 25600 16 3 (cubePrimes 953) := by
  unfold tablePass
  rw [cubeCountTotal25600.1,cubeCountTotal25600.2]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount51200_0 :
    tableA 51200 (cubeChunk 0 48) = 113673801 ∧ tableT 51200 (cubeChunk 0 48) = 6644 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount51200_48 :
    tableA 51200 (cubeChunk 48 96) = 16275732 ∧ tableT 51200 (cubeChunk 48 96) = 3467 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount51200_96 :
    tableA 51200 (cubeChunk 96 144) = 8295433 ∧ tableT 51200 (cubeChunk 96 144) = 2983 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount51200_144 :
    tableA 51200 (cubeChunk 144 192) = 6894853 ∧ tableT 51200 (cubeChunk 144 192) = 3434 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount51200_192 :
    tableA 51200 (cubeChunk 192 240) = 5542014 ∧ tableT 51200 (cubeChunk 192 240) = 3579 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount51200_240 :
    tableA 51200 (cubeChunk 240 288) = 3819620 ∧ tableT 51200 (cubeChunk 240 288) = 3084 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount51200_288 :
    tableA 51200 (cubeChunk 288 336) = 3366394 ∧ tableT 51200 (cubeChunk 288 336) = 3154 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount51200_336 :
    tableA 51200 (cubeChunk 336 384) = 3002919 ∧ tableT 51200 (cubeChunk 336 384) = 3216 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount51200_384 :
    tableA 51200 (cubeChunk 384 432) = 2940133 ∧ tableT 51200 (cubeChunk 384 432) = 3605 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount51200_432 :
    tableA 51200 (cubeChunk 432 480) = 2427035 ∧ tableT 51200 (cubeChunk 432 480) = 3330 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount51200_480 :
    tableA 51200 (cubeChunk 480 498) = 910773 ∧ tableT 51200 (cubeChunk 480 498) = 1346 := by
  constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCountTotal51200 :
    tableA 51200 (cubePrimes 1493) = 167148707 ∧ tableT 51200 (cubePrimes 1493) = 37842 :=
  (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount51200_0 cubeCount51200_48) (cubeChunk_tableJoin (by decide) (by decide) cubeCount51200_96 (cubeChunk_tableJoin (by decide) (by decide) cubeCount51200_144 cubeCount51200_192))) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount51200_240 (cubeChunk_tableJoin (by decide) (by decide) cubeCount51200_288 cubeCount51200_336)) (cubeChunk_tableJoin (by decide) (by decide) cubeCount51200_384 (cubeChunk_tableJoin (by decide) (by decide) cubeCount51200_432 cubeCount51200_480))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeScaledCheck51200 : tablePass 51200 17 3 (cubePrimes 1493) := by
  unfold tablePass
  rw [cubeCountTotal51200.1,cubeCountTotal51200.2]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount102400_0 :
    tableA 102400 (cubeChunk 0 48) = 113719563 ∧ tableT 102400 (cubeChunk 0 48) = 7467 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount102400_48 :
    tableA 102400 (cubeChunk 48 96) = 16286136 ∧ tableT 102400 (cubeChunk 48 96) = 3698 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount102400_96 :
    tableA 102400 (cubeChunk 96 144) = 8295433 ∧ tableT 102400 (cubeChunk 96 144) = 2983 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount102400_144 :
    tableA 102400 (cubeChunk 144 192) = 6894853 ∧ tableT 102400 (cubeChunk 144 192) = 3434 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount102400_192 :
    tableA 102400 (cubeChunk 192 240) = 5542014 ∧ tableT 102400 (cubeChunk 192 240) = 3579 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount102400_240 :
    tableA 102400 (cubeChunk 240 288) = 3819620 ∧ tableT 102400 (cubeChunk 240 288) = 3084 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount102400_288 :
    tableA 102400 (cubeChunk 288 336) = 3366394 ∧ tableT 102400 (cubeChunk 288 336) = 3154 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount102400_336 :
    tableA 102400 (cubeChunk 336 384) = 3002919 ∧ tableT 102400 (cubeChunk 336 384) = 3216 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount102400_384 :
    tableA 102400 (cubeChunk 384 432) = 2940133 ∧ tableT 102400 (cubeChunk 384 432) = 3605 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount102400_432 :
    tableA 102400 (cubeChunk 432 480) = 2427035 ∧ tableT 102400 (cubeChunk 432 480) = 3330 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount102400_480 :
    tableA 102400 (cubeChunk 480 528) = 2446220 ∧ tableT 102400 (cubeChunk 480 528) = 3714 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount102400_528 :
    tableA 102400 (cubeChunk 528 576) = 1860941 ∧ tableT 102400 (cubeChunk 528 576) = 3073 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount102400_576 :
    tableA 102400 (cubeChunk 576 624) = 1145744 ∧ tableT 102400 (cubeChunk 576 624) = 2075 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount102400_624 :
    tableA 102400 (cubeChunk 624 672) = 1980602 ∧ tableT 102400 (cubeChunk 624 672) = 3837 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount102400_672 :
    tableA 102400 (cubeChunk 672 720) = 1854368 ∧ tableT 102400 (cubeChunk 672 720) = 3876 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount102400_720 :
    tableA 102400 (cubeChunk 720 768) = 1107752 ∧ tableT 102400 (cubeChunk 720 768) = 2490 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount102400_768 :
    tableA 102400 (cubeChunk 768 794) = 915207 ∧ tableT 102400 (cubeChunk 768 794) = 2146 := by
  constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCountTotal102400 :
    tableA 102400 (cubePrimes 2381) = 177604934 ∧ tableT 102400 (cubePrimes 2381) = 58761 :=
  (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount102400_0 cubeCount102400_48) (cubeChunk_tableJoin (by decide) (by decide) cubeCount102400_96 cubeCount102400_144)) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount102400_192 cubeCount102400_240) (cubeChunk_tableJoin (by decide) (by decide) cubeCount102400_288 cubeCount102400_336))) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount102400_384 cubeCount102400_432) (cubeChunk_tableJoin (by decide) (by decide) cubeCount102400_480 cubeCount102400_528)) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount102400_576 cubeCount102400_624) (cubeChunk_tableJoin (by decide) (by decide) cubeCount102400_672 (cubeChunk_tableJoin (by decide) (by decide) cubeCount102400_720 cubeCount102400_768)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeScaledCheck102400 : tablePass 102400 18 3 (cubePrimes 2381) := by
  unfold tablePass
  rw [cubeCountTotal102400.1,cubeCountTotal102400.2]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount204800_0 :
    tableA 204800 (cubeChunk 0 48) = 113720539 ∧ tableT 204800 (cubeChunk 0 48) = 7499 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount204800_48 :
    tableA 204800 (cubeChunk 48 96) = 16322869 ∧ tableT 204800 (cubeChunk 48 96) = 4895 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount204800_96 :
    tableA 204800 (cubeChunk 96 144) = 8295433 ∧ tableT 204800 (cubeChunk 96 144) = 2983 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount204800_144 :
    tableA 204800 (cubeChunk 144 192) = 6894853 ∧ tableT 204800 (cubeChunk 144 192) = 3434 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount204800_192 :
    tableA 204800 (cubeChunk 192 240) = 5542014 ∧ tableT 204800 (cubeChunk 192 240) = 3579 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount204800_240 :
    tableA 204800 (cubeChunk 240 288) = 3819620 ∧ tableT 204800 (cubeChunk 240 288) = 3084 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount204800_288 :
    tableA 204800 (cubeChunk 288 336) = 3366394 ∧ tableT 204800 (cubeChunk 288 336) = 3154 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount204800_336 :
    tableA 204800 (cubeChunk 336 384) = 3002919 ∧ tableT 204800 (cubeChunk 336 384) = 3216 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount204800_384 :
    tableA 204800 (cubeChunk 384 432) = 2940133 ∧ tableT 204800 (cubeChunk 384 432) = 3605 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount204800_432 :
    tableA 204800 (cubeChunk 432 480) = 2427035 ∧ tableT 204800 (cubeChunk 432 480) = 3330 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount204800_480 :
    tableA 204800 (cubeChunk 480 528) = 2446220 ∧ tableT 204800 (cubeChunk 480 528) = 3714 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount204800_528 :
    tableA 204800 (cubeChunk 528 576) = 1860941 ∧ tableT 204800 (cubeChunk 528 576) = 3073 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount204800_576 :
    tableA 204800 (cubeChunk 576 624) = 1145744 ∧ tableT 204800 (cubeChunk 576 624) = 2075 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount204800_624 :
    tableA 204800 (cubeChunk 624 672) = 1980602 ∧ tableT 204800 (cubeChunk 624 672) = 3837 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount204800_672 :
    tableA 204800 (cubeChunk 672 720) = 1854368 ∧ tableT 204800 (cubeChunk 672 720) = 3876 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount204800_720 :
    tableA 204800 (cubeChunk 720 768) = 1107752 ∧ tableT 204800 (cubeChunk 720 768) = 2490 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount204800_768 :
    tableA 204800 (cubeChunk 768 816) = 1954246 ∧ tableT 204800 (cubeChunk 768 816) = 4659 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount204800_816 :
    tableA 204800 (cubeChunk 816 864) = 998420 ∧ tableT 204800 (cubeChunk 816 864) = 2528 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount204800_864 :
    tableA 204800 (cubeChunk 864 912) = 1362688 ∧ tableT 204800 (cubeChunk 864 912) = 3638 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount204800_912 :
    tableA 204800 (cubeChunk 912 960) = 1302406 ∧ tableT 204800 (cubeChunk 912 960) = 3659 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount204800_960 :
    tableA 204800 (cubeChunk 960 1008) = 1371123 ∧ tableT 204800 (cubeChunk 960 1008) = 4050 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount204800_1008 :
    tableA 204800 (cubeChunk 1008 1056) = 715819 ∧ tableT 204800 (cubeChunk 1008 1056) = 2223 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount204800_1056 :
    tableA 204800 (cubeChunk 1056 1104) = 806452 ∧ tableT 204800 (cubeChunk 1056 1104) = 2607 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount204800_1104 :
    tableA 204800 (cubeChunk 1104 1152) = 998243 ∧ tableT 204800 (cubeChunk 1104 1152) = 3370 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount204800_1152 :
    tableA 204800 (cubeChunk 1152 1200) = 961110 ∧ tableT 204800 (cubeChunk 1152 1200) = 3390 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount204800_1200 :
    tableA 204800 (cubeChunk 1200 1248) = 722228 ∧ tableT 204800 (cubeChunk 1200 1248) = 2648 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount204800_1248 :
    tableA 204800 (cubeChunk 1248 1254) = 101036 ∧ tableT 204800 (cubeChunk 1248 1254) = 380 := by
  constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCountTotal204800 :
    tableA 204800 (cubePrimes 3761) = 188021207 ∧ tableT 204800 (cubePrimes 3761) = 90996 :=
  (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount204800_0 (cubeChunk_tableJoin (by decide) (by decide) cubeCount204800_48 cubeCount204800_96)) (cubeChunk_tableJoin (by decide) (by decide) cubeCount204800_144 (cubeChunk_tableJoin (by decide) (by decide) cubeCount204800_192 cubeCount204800_240))) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount204800_288 (cubeChunk_tableJoin (by decide) (by decide) cubeCount204800_336 cubeCount204800_384)) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount204800_432 cubeCount204800_480) (cubeChunk_tableJoin (by decide) (by decide) cubeCount204800_528 cubeCount204800_576)))) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount204800_624 (cubeChunk_tableJoin (by decide) (by decide) cubeCount204800_672 cubeCount204800_720)) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount204800_768 cubeCount204800_816) (cubeChunk_tableJoin (by decide) (by decide) cubeCount204800_864 cubeCount204800_912))) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount204800_960 (cubeChunk_tableJoin (by decide) (by decide) cubeCount204800_1008 cubeCount204800_1056)) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount204800_1104 cubeCount204800_1152) (cubeChunk_tableJoin (by decide) (by decide) cubeCount204800_1200 cubeCount204800_1248)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeScaledCheck204800 : tablePass 204800 19 3 (cubePrimes 3761) := by
  unfold tablePass
  rw [cubeCountTotal204800.1,cubeCountTotal204800.2]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_0 :
    tableA 409600 (cubeChunk 0 48) = 113726011 ∧ tableT 409600 (cubeChunk 0 48) = 7906 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_48 :
    tableA 409600 (cubeChunk 48 96) = 16355248 ∧ tableT 409600 (cubeChunk 48 96) = 6934 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_96 :
    tableA 409600 (cubeChunk 96 144) = 8303850 ∧ tableT 409600 (cubeChunk 96 144) = 3774 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_144 :
    tableA 409600 (cubeChunk 144 192) = 6894853 ∧ tableT 409600 (cubeChunk 144 192) = 3434 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_192 :
    tableA 409600 (cubeChunk 192 240) = 5542014 ∧ tableT 409600 (cubeChunk 192 240) = 3579 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_240 :
    tableA 409600 (cubeChunk 240 288) = 3819620 ∧ tableT 409600 (cubeChunk 240 288) = 3084 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_288 :
    tableA 409600 (cubeChunk 288 336) = 3366394 ∧ tableT 409600 (cubeChunk 288 336) = 3154 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_336 :
    tableA 409600 (cubeChunk 336 384) = 3002919 ∧ tableT 409600 (cubeChunk 336 384) = 3216 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_384 :
    tableA 409600 (cubeChunk 384 432) = 2940133 ∧ tableT 409600 (cubeChunk 384 432) = 3605 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_432 :
    tableA 409600 (cubeChunk 432 480) = 2427035 ∧ tableT 409600 (cubeChunk 432 480) = 3330 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_480 :
    tableA 409600 (cubeChunk 480 528) = 2446220 ∧ tableT 409600 (cubeChunk 480 528) = 3714 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_528 :
    tableA 409600 (cubeChunk 528 576) = 1860941 ∧ tableT 409600 (cubeChunk 528 576) = 3073 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_576 :
    tableA 409600 (cubeChunk 576 624) = 1145744 ∧ tableT 409600 (cubeChunk 576 624) = 2075 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_624 :
    tableA 409600 (cubeChunk 624 672) = 1980602 ∧ tableT 409600 (cubeChunk 624 672) = 3837 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_672 :
    tableA 409600 (cubeChunk 672 720) = 1854368 ∧ tableT 409600 (cubeChunk 672 720) = 3876 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_720 :
    tableA 409600 (cubeChunk 720 768) = 1107752 ∧ tableT 409600 (cubeChunk 720 768) = 2490 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_768 :
    tableA 409600 (cubeChunk 768 816) = 1954246 ∧ tableT 409600 (cubeChunk 768 816) = 4659 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_816 :
    tableA 409600 (cubeChunk 816 864) = 998420 ∧ tableT 409600 (cubeChunk 816 864) = 2528 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_864 :
    tableA 409600 (cubeChunk 864 912) = 1362688 ∧ tableT 409600 (cubeChunk 864 912) = 3638 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_912 :
    tableA 409600 (cubeChunk 912 960) = 1302406 ∧ tableT 409600 (cubeChunk 912 960) = 3659 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_960 :
    tableA 409600 (cubeChunk 960 1008) = 1371123 ∧ tableT 409600 (cubeChunk 960 1008) = 4050 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_1008 :
    tableA 409600 (cubeChunk 1008 1056) = 715819 ∧ tableT 409600 (cubeChunk 1008 1056) = 2223 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_1056 :
    tableA 409600 (cubeChunk 1056 1104) = 806452 ∧ tableT 409600 (cubeChunk 1056 1104) = 2607 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_1104 :
    tableA 409600 (cubeChunk 1104 1152) = 998243 ∧ tableT 409600 (cubeChunk 1104 1152) = 3370 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_1152 :
    tableA 409600 (cubeChunk 1152 1200) = 961110 ∧ tableT 409600 (cubeChunk 1152 1200) = 3390 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_1200 :
    tableA 409600 (cubeChunk 1200 1248) = 722228 ∧ tableT 409600 (cubeChunk 1200 1248) = 2648 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_1248 :
    tableA 409600 (cubeChunk 1248 1296) = 996789 ∧ tableT 409600 (cubeChunk 1248 1296) = 3803 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_1296 :
    tableA 409600 (cubeChunk 1296 1344) = 962616 ∧ tableT 409600 (cubeChunk 1296 1344) = 3817 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_1344 :
    tableA 409600 (cubeChunk 1344 1392) = 747244 ∧ tableT 409600 (cubeChunk 1344 1392) = 3068 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_1392 :
    tableA 409600 (cubeChunk 1392 1440) = 815491 ∧ tableT 409600 (cubeChunk 1392 1440) = 3466 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_1440 :
    tableA 409600 (cubeChunk 1440 1488) = 877971 ∧ tableT 409600 (cubeChunk 1440 1488) = 3867 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_1488 :
    tableA 409600 (cubeChunk 1488 1536) = 514831 ∧ tableT 409600 (cubeChunk 1488 1536) = 2329 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_1536 :
    tableA 409600 (cubeChunk 1536 1584) = 831312 ∧ tableT 409600 (cubeChunk 1536 1584) = 3897 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_1584 :
    tableA 409600 (cubeChunk 1584 1632) = 566318 ∧ tableT 409600 (cubeChunk 1584 1632) = 2737 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_1632 :
    tableA 409600 (cubeChunk 1632 1680) = 788908 ∧ tableT 409600 (cubeChunk 1632 1680) = 3924 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_1680 :
    tableA 409600 (cubeChunk 1680 1728) = 538880 ∧ tableT 409600 (cubeChunk 1680 1728) = 2755 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_1728 :
    tableA 409600 (cubeChunk 1728 1776) = 675134 ∧ tableT 409600 (cubeChunk 1728 1776) = 3554 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_1776 :
    tableA 409600 (cubeChunk 1776 1824) = 660765 ∧ tableT 409600 (cubeChunk 1776 1824) = 3566 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_1824 :
    tableA 409600 (cubeChunk 1824 1872) = 575457 ∧ tableT 409600 (cubeChunk 1824 1872) = 3178 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_1872 :
    tableA 409600 (cubeChunk 1872 1920) = 560636 ∧ tableT 409600 (cubeChunk 1872 1920) = 3187 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount409600_1920 :
    tableA 409600 (cubeChunk 1920 1956) = 548393 ∧ tableT 409600 (cubeChunk 1920 1956) = 3196 := by
  constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCountTotal409600 :
    tableA 409600 (cubePrimes 5867) = 198627184 ∧ tableT 409600 (cubePrimes 5867) = 144197 :=
  (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount409600_0 cubeCount409600_48) (cubeChunk_tableJoin (by decide) (by decide) cubeCount409600_96 (cubeChunk_tableJoin (by decide) (by decide) cubeCount409600_144 cubeCount409600_192))) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount409600_240 cubeCount409600_288) (cubeChunk_tableJoin (by decide) (by decide) cubeCount409600_336 (cubeChunk_tableJoin (by decide) (by decide) cubeCount409600_384 cubeCount409600_432)))) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount409600_480 cubeCount409600_528) (cubeChunk_tableJoin (by decide) (by decide) cubeCount409600_576 (cubeChunk_tableJoin (by decide) (by decide) cubeCount409600_624 cubeCount409600_672))) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount409600_720 cubeCount409600_768) (cubeChunk_tableJoin (by decide) (by decide) cubeCount409600_816 (cubeChunk_tableJoin (by decide) (by decide) cubeCount409600_864 cubeCount409600_912))))) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount409600_960 cubeCount409600_1008) (cubeChunk_tableJoin (by decide) (by decide) cubeCount409600_1056 (cubeChunk_tableJoin (by decide) (by decide) cubeCount409600_1104 cubeCount409600_1152))) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount409600_1200 cubeCount409600_1248) (cubeChunk_tableJoin (by decide) (by decide) cubeCount409600_1296 (cubeChunk_tableJoin (by decide) (by decide) cubeCount409600_1344 cubeCount409600_1392)))) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount409600_1440 cubeCount409600_1488) (cubeChunk_tableJoin (by decide) (by decide) cubeCount409600_1536 (cubeChunk_tableJoin (by decide) (by decide) cubeCount409600_1584 cubeCount409600_1632))) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount409600_1680 (cubeChunk_tableJoin (by decide) (by decide) cubeCount409600_1728 cubeCount409600_1776)) (cubeChunk_tableJoin (by decide) (by decide) cubeCount409600_1824 (cubeChunk_tableJoin (by decide) (by decide) cubeCount409600_1872 cubeCount409600_1920))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeScaledCheck409600 : tablePass 409600 20 3 (cubePrimes 5867) := by
  unfold tablePass
  rw [cubeCountTotal409600.1,cubeCountTotal409600.2]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_0 :
    tableA 819200 (cubeChunk 0 48) = 113729871 ∧ tableT 819200 (cubeChunk 0 48) = 8408 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_48 :
    tableA 819200 (cubeChunk 48 96) = 16355248 ∧ tableT 819200 (cubeChunk 48 96) = 6934 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_96 :
    tableA 819200 (cubeChunk 96 144) = 8318836 ∧ tableT 819200 (cubeChunk 96 144) = 5966 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_144 :
    tableA 819200 (cubeChunk 144 192) = 6897677 ∧ tableT 819200 (cubeChunk 144 192) = 3996 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_192 :
    tableA 819200 (cubeChunk 192 240) = 5542014 ∧ tableT 819200 (cubeChunk 192 240) = 3579 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_240 :
    tableA 819200 (cubeChunk 240 288) = 3819620 ∧ tableT 819200 (cubeChunk 240 288) = 3084 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_288 :
    tableA 819200 (cubeChunk 288 336) = 3366394 ∧ tableT 819200 (cubeChunk 288 336) = 3154 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_336 :
    tableA 819200 (cubeChunk 336 384) = 3002919 ∧ tableT 819200 (cubeChunk 336 384) = 3216 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_384 :
    tableA 819200 (cubeChunk 384 432) = 2940133 ∧ tableT 819200 (cubeChunk 384 432) = 3605 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_432 :
    tableA 819200 (cubeChunk 432 480) = 2427035 ∧ tableT 819200 (cubeChunk 432 480) = 3330 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_480 :
    tableA 819200 (cubeChunk 480 528) = 2446220 ∧ tableT 819200 (cubeChunk 480 528) = 3714 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_528 :
    tableA 819200 (cubeChunk 528 576) = 1860941 ∧ tableT 819200 (cubeChunk 528 576) = 3073 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_576 :
    tableA 819200 (cubeChunk 576 624) = 1145744 ∧ tableT 819200 (cubeChunk 576 624) = 2075 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_624 :
    tableA 819200 (cubeChunk 624 672) = 1980602 ∧ tableT 819200 (cubeChunk 624 672) = 3837 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_672 :
    tableA 819200 (cubeChunk 672 720) = 1854368 ∧ tableT 819200 (cubeChunk 672 720) = 3876 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_720 :
    tableA 819200 (cubeChunk 720 768) = 1107752 ∧ tableT 819200 (cubeChunk 720 768) = 2490 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_768 :
    tableA 819200 (cubeChunk 768 816) = 1954246 ∧ tableT 819200 (cubeChunk 768 816) = 4659 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_816 :
    tableA 819200 (cubeChunk 816 864) = 998420 ∧ tableT 819200 (cubeChunk 816 864) = 2528 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_864 :
    tableA 819200 (cubeChunk 864 912) = 1362688 ∧ tableT 819200 (cubeChunk 864 912) = 3638 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_912 :
    tableA 819200 (cubeChunk 912 960) = 1302406 ∧ tableT 819200 (cubeChunk 912 960) = 3659 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_960 :
    tableA 819200 (cubeChunk 960 1008) = 1371123 ∧ tableT 819200 (cubeChunk 960 1008) = 4050 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_1008 :
    tableA 819200 (cubeChunk 1008 1056) = 715819 ∧ tableT 819200 (cubeChunk 1008 1056) = 2223 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_1056 :
    tableA 819200 (cubeChunk 1056 1104) = 806452 ∧ tableT 819200 (cubeChunk 1056 1104) = 2607 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_1104 :
    tableA 819200 (cubeChunk 1104 1152) = 998243 ∧ tableT 819200 (cubeChunk 1104 1152) = 3370 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_1152 :
    tableA 819200 (cubeChunk 1152 1200) = 961110 ∧ tableT 819200 (cubeChunk 1152 1200) = 3390 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_1200 :
    tableA 819200 (cubeChunk 1200 1248) = 722228 ∧ tableT 819200 (cubeChunk 1200 1248) = 2648 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_1248 :
    tableA 819200 (cubeChunk 1248 1296) = 996789 ∧ tableT 819200 (cubeChunk 1248 1296) = 3803 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_1296 :
    tableA 819200 (cubeChunk 1296 1344) = 962616 ∧ tableT 819200 (cubeChunk 1296 1344) = 3817 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_1344 :
    tableA 819200 (cubeChunk 1344 1392) = 747244 ∧ tableT 819200 (cubeChunk 1344 1392) = 3068 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_1392 :
    tableA 819200 (cubeChunk 1392 1440) = 815491 ∧ tableT 819200 (cubeChunk 1392 1440) = 3466 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_1440 :
    tableA 819200 (cubeChunk 1440 1488) = 877971 ∧ tableT 819200 (cubeChunk 1440 1488) = 3867 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_1488 :
    tableA 819200 (cubeChunk 1488 1536) = 514831 ∧ tableT 819200 (cubeChunk 1488 1536) = 2329 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_1536 :
    tableA 819200 (cubeChunk 1536 1584) = 831312 ∧ tableT 819200 (cubeChunk 1536 1584) = 3897 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_1584 :
    tableA 819200 (cubeChunk 1584 1632) = 566318 ∧ tableT 819200 (cubeChunk 1584 1632) = 2737 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_1632 :
    tableA 819200 (cubeChunk 1632 1680) = 788908 ∧ tableT 819200 (cubeChunk 1632 1680) = 3924 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_1680 :
    tableA 819200 (cubeChunk 1680 1728) = 538880 ∧ tableT 819200 (cubeChunk 1680 1728) = 2755 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_1728 :
    tableA 819200 (cubeChunk 1728 1776) = 675134 ∧ tableT 819200 (cubeChunk 1728 1776) = 3554 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_1776 :
    tableA 819200 (cubeChunk 1776 1824) = 660765 ∧ tableT 819200 (cubeChunk 1776 1824) = 3566 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_1824 :
    tableA 819200 (cubeChunk 1824 1872) = 575457 ∧ tableT 819200 (cubeChunk 1824 1872) = 3178 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_1872 :
    tableA 819200 (cubeChunk 1872 1920) = 560636 ∧ tableT 819200 (cubeChunk 1872 1920) = 3187 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_1920 :
    tableA 819200 (cubeChunk 1920 1968) = 752024 ∧ tableT 819200 (cubeChunk 1920 1968) = 4396 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_1968 :
    tableA 819200 (cubeChunk 1968 2016) = 468733 ∧ tableT 819200 (cubeChunk 1968 2016) = 2807 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_2016 :
    tableA 819200 (cubeChunk 2016 2064) = 460049 ∧ tableT 819200 (cubeChunk 2016 2064) = 2813 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_2064 :
    tableA 819200 (cubeChunk 2064 2112) = 770634 ∧ tableT 819200 (cubeChunk 2064 2112) = 4834 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_2112 :
    tableA 819200 (cubeChunk 2112 2160) = 315569 ∧ tableT 819200 (cubeChunk 2112 2160) = 2021 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_2160 :
    tableA 819200 (cubeChunk 2160 2208) = 432597 ∧ tableT 819200 (cubeChunk 2160 2208) = 2835 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_2208 :
    tableA 819200 (cubeChunk 2208 2256) = 424165 ∧ tableT 819200 (cubeChunk 2208 2256) = 2843 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_2256 :
    tableA 819200 (cubeChunk 2256 2304) = 594769 ∧ tableT 819200 (cubeChunk 2256 2304) = 4070 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_2304 :
    tableA 819200 (cubeChunk 2304 2352) = 584428 ∧ tableT 819200 (cubeChunk 2304 2352) = 4081 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_2352 :
    tableA 819200 (cubeChunk 2352 2400) = 458673 ∧ tableT 819200 (cubeChunk 2352 2400) = 3272 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_2400 :
    tableA 819200 (cubeChunk 2400 2448) = 395007 ∧ tableT 819200 (cubeChunk 2400 2448) = 2870 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_2448 :
    tableA 819200 (cubeChunk 2448 2496) = 331191 ∧ tableT 819200 (cubeChunk 2448 2496) = 2465 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_2496 :
    tableA 819200 (cubeChunk 2496 2544) = 599854 ∧ tableT 819200 (cubeChunk 2496 2544) = 4530 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_2544 :
    tableA 819200 (cubeChunk 2544 2592) = 375466 ∧ tableT 819200 (cubeChunk 2544 2592) = 2888 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_2592 :
    tableA 819200 (cubeChunk 2592 2640) = 578747 ∧ tableT 819200 (cubeChunk 2592 2640) = 4548 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_2640 :
    tableA 819200 (cubeChunk 2640 2688) = 207556 ∧ tableT 819200 (cubeChunk 2640 2688) = 1657 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_2688 :
    tableA 819200 (cubeChunk 2688 2736) = 460488 ∧ tableT 819200 (cubeChunk 2688 2736) = 3735 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_2736 :
    tableA 819200 (cubeChunk 2736 2784) = 352720 ∧ tableT 819200 (cubeChunk 2736 2784) = 2912 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_2784 :
    tableA 819200 (cubeChunk 2784 2832) = 297513 ∧ tableT 819200 (cubeChunk 2784 2832) = 2500 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_2832 :
    tableA 819200 (cubeChunk 2832 2880) = 389960 ∧ tableT 819200 (cubeChunk 2832 2880) = 3339 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_2880 :
    tableA 819200 (cubeChunk 2880 2928) = 431821 ∧ tableT 819200 (cubeChunk 2880 2928) = 3763 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_2928 :
    tableA 819200 (cubeChunk 2928 2976) = 331833 ∧ tableT 819200 (cubeChunk 2928 2976) = 2933 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_2976 :
    tableA 819200 (cubeChunk 2976 3024) = 420013 ∧ tableT 819200 (cubeChunk 2976 3024) = 3778 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_3024 :
    tableA 819200 (cubeChunk 3024 3072) = 229277 ∧ tableT 819200 (cubeChunk 3024 3072) = 2104 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_3072 :
    tableA 819200 (cubeChunk 3072 3120) = 408433 ∧ tableT 819200 (cubeChunk 3072 3120) = 3789 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount819200_3120 :
    tableA 819200 (cubeChunk 3120 3124) = 45032 ∧ tableT 819200 (cubeChunk 3120 3124) = 422 := by
  constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCountTotal819200 :
    tableA 819200 (cubePrimes 9371) = 209217013 ∧ tableT 819200 (cubePrimes 9371) = 226462 :=
  (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_0 cubeCount819200_48) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_96 cubeCount819200_144)) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_192 cubeCount819200_240) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_288 cubeCount819200_336))) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_384 cubeCount819200_432) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_480 cubeCount819200_528)) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_576 cubeCount819200_624) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_672 cubeCount819200_720)))) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_768 cubeCount819200_816) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_864 cubeCount819200_912)) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_960 cubeCount819200_1008) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_1056 cubeCount819200_1104))) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_1152 cubeCount819200_1200) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_1248 cubeCount819200_1296)) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_1344 cubeCount819200_1392) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_1440 (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_1488 cubeCount819200_1536)))))) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_1584 cubeCount819200_1632) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_1680 cubeCount819200_1728)) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_1776 cubeCount819200_1824) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_1872 cubeCount819200_1920))) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_1968 cubeCount819200_2016) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_2064 cubeCount819200_2112)) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_2160 cubeCount819200_2208) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_2256 cubeCount819200_2304)))) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_2352 cubeCount819200_2400) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_2448 cubeCount819200_2496)) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_2544 cubeCount819200_2592) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_2640 cubeCount819200_2688))) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_2736 cubeCount819200_2784) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_2832 cubeCount819200_2880)) (cubeChunk_tableJoin (by decide) (by decide) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_2928 cubeCount819200_2976) (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_3024 (cubeChunk_tableJoin (by decide) (by decide) cubeCount819200_3072 cubeCount819200_3120)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeScaledCheck819200 : tablePass 819200 21 3 (cubePrimes 9371) := by
  unfold tablePass
  rw [cubeCountTotal819200.1,cubeCountTotal819200.2]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount1638400_0 :
    tableA 1638400 (cubeChunk 0 48) = 113732158 ∧ tableT 1638400 (cubeChunk 0 48) = 9042 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount1638400_48 :
    tableA 1638400 (cubeChunk 48 96) = 16355248 ∧ tableT 1638400 (cubeChunk 48 96) = 6934 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount1638400_96 :
    tableA 1638400 (cubeChunk 96 144) = 8318836 ∧ tableT 1638400 (cubeChunk 96 144) = 5966 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount1638400_144 :
    tableA 1638400 (cubeChunk 144 192) = 6908785 ∧ tableT 1638400 (cubeChunk 144 192) = 6868 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount1638400_192 :
    tableA 1638400 (cubeChunk 192 240) = 5545302 ∧ tableT 1638400 (cubeChunk 192 240) = 4758 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount1638400_240 :
    tableA 1638400 (cubeChunk 240 288) = 3819620 ∧ tableT 1638400 (cubeChunk 240 288) = 3084 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount1638400_288 :
    tableA 1638400 (cubeChunk 288 336) = 3366394 ∧ tableT 1638400 (cubeChunk 288 336) = 3154 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount1638400_336 :
    tableA 1638400 (cubeChunk 336 384) = 3002919 ∧ tableT 1638400 (cubeChunk 336 384) = 3216 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount1638400_384 :
    tableA 1638400 (cubeChunk 384 432) = 2940133 ∧ tableT 1638400 (cubeChunk 384 432) = 3605 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount1638400_432 :
    tableA 1638400 (cubeChunk 432 480) = 2427035 ∧ tableT 1638400 (cubeChunk 432 480) = 3330 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount1638400_480 :
    tableA 1638400 (cubeChunk 480 528) = 2446220 ∧ tableT 1638400 (cubeChunk 480 528) = 3714 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount1638400_528 :
    tableA 1638400 (cubeChunk 528 576) = 1860941 ∧ tableT 1638400 (cubeChunk 528 576) = 3073 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount1638400_576 :
    tableA 1638400 (cubeChunk 576 624) = 1145744 ∧ tableT 1638400 (cubeChunk 576 624) = 2075 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount1638400_624 :
    tableA 1638400 (cubeChunk 624 672) = 1980602 ∧ tableT 1638400 (cubeChunk 624 672) = 3837 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount1638400_672 :
    tableA 1638400 (cubeChunk 672 720) = 1854368 ∧ tableT 1638400 (cubeChunk 672 720) = 3876 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount1638400_720 :
    tableA 1638400 (cubeChunk 720 768) = 1107752 ∧ tableT 1638400 (cubeChunk 720 768) = 2490 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount1638400_768 :
    tableA 1638400 (cubeChunk 768 816) = 1954246 ∧ tableT 1638400 (cubeChunk 768 816) = 4659 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount1638400_816 :
    tableA 1638400 (cubeChunk 816 864) = 998420 ∧ tableT 1638400 (cubeChunk 816 864) = 2528 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount1638400_864 :
    tableA 1638400 (cubeChunk 864 912) = 1362688 ∧ tableT 1638400 (cubeChunk 864 912) = 3638 := by
  constructor <;> decide +kernel
end
end FactorialSeparation

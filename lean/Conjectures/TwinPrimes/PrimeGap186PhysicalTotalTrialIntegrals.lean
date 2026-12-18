import Mathlib
import Conjectures.EmberEdisonNumberTheory.PrimeGap186PhysicalIntegralInterface.PhysicalBounds
import Conjectures.Cuts.Refute57bfb80fc7c276946b608163.PrimeGap186.StepI
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.PrimeGap186.StepDot0
import Conjectures.Cuts.Refuteda87b96c2a4b6186e7ad8d2a.PrimeGap186.StepDot1
import Conjectures.Cuts.Refute56e81445306cc24d186fccad.PrimeGap186.StepDot3
import Conjectures.Cuts.Refute9442bb7bfdd53c8a781fd4ac.PrimeGap186.StepDot4

/- Based on OpenAI and contributors, PrimeGaps186, and the Goldbach modules by @yiffyi.
   The 68225 strip follows the four row intervals of StepDot3 (3df7d099).
   All other strips and short intervals use the verified StepDot0–4 tables. -/
namespace Physical186.FaceMatrix
open PrimeGap186 Finset

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
private theorem trialCaps :
    (((∑ k ∈ Ico 0 2, rawLine Raw192.strip0 (FaceCache.quickSeed FaceCache.rho68225) 0 84931 (Fin.ofNat 11 k)) =
    28873851985053672753883873888509394204316876848833900149025757345799282964646730589824803) ∧
    ((∑ k ∈ Ico 0 2, rawLine Raw192.strip0 (FaceCache.quickSeed FaceCache.rho68225) 84931 85162 (Fin.ofNat 11 k)) =
    -179239092102330931630772407400384930463502139137672111031280058734422593767549941270208) ∧
    ((∑ k ∈ Ico 0 2, rawLine Raw192.strip0 (FaceCache.quickSeed FaceCache.rho68225) 85162 98264 (Fin.ofNat 11 k)) =
    -1966406550040015161979447748540890146647913241185674184961401380862440030508944952929278)) ∧
    (((∑ k ∈ Ico 2 4, rawLine Raw192.strip0 (FaceCache.quickSeed FaceCache.rho68225) 0 84931 (Fin.ofNat 11 k)) =
    -36898236416809108033226905214145462646998680883168454436707578488578890816396475157170623) ∧
    ((∑ k ∈ Ico 2 4, rawLine Raw192.strip0 (FaceCache.quickSeed FaceCache.rho68225) 84931 85162 (Fin.ofNat 11 k)) =
    -439298894342884381523386886069391393235991706041844604969777114611696119450238124091280) ∧
    ((∑ k ∈ Ico 2 4, rawLine Raw192.strip0 (FaceCache.quickSeed FaceCache.rho68225) 85162 98264 (Fin.ofNat 11 k)) =
    -3513996266671305649560692975677423082394122794261439973626492801737891980797448366624192)) ∧
    (((∑ k ∈ Ico 4 7, rawLine Raw192.strip0 (FaceCache.quickSeed FaceCache.rho68225) 0 84931 (Fin.ofNat 11 k)) =
    29706126109152128520350854639854650207449829150331006141095506116382887702694098921221052) ∧
    ((∑ k ∈ Ico 4 7, rawLine Raw192.strip0 (FaceCache.quickSeed FaceCache.rho68225) 84931 85162 (Fin.ofNat 11 k)) =
    283736159800441645502776504245197915627430660955787654310842101635252460893727008717069) ∧
    ((∑ k ∈ Ico 4 7, rawLine Raw192.strip0 (FaceCache.quickSeed FaceCache.rho68225) 85162 98264 (Fin.ofNat 11 k)) =
    2071261498144430821909990730619942128851213545329851680561996355511639332366361392907961)) ∧
    (((∑ k ∈ Ico 7 11, rawLine Raw192.strip0 (FaceCache.quickSeed FaceCache.rho68225) 0 84931 (Fin.ofNat 11 k)) =
    25528999740125161895314277066491532624665045334363916274062051210937080641957868273943251) ∧
    ((∑ k ∈ Ico 7 11, rawLine Raw192.strip0 (FaceCache.quickSeed FaceCache.rho68225) 84931 85162 (Fin.ofNat 11 k)) =
    417656790767622792284824959856378099515222111812824949733302250770480259317106526843947) ∧
    ((∑ k ∈ Ico 7 11, rawLine Raw192.strip0 (FaceCache.quickSeed FaceCache.rho68225) 85162 98264 (Fin.ofNat 11 k)) =
    4073982615841988913266916569158029012105563926891997328310199400820750304032372162424283)) := by
  refine ⟨?_ ,?_ ,?_ ,?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem joinRows (f : ℕ → ℤ) {u v w z : ℤ}
    (hu : (∑ k ∈ Ico 0 2, f k) = u) (hv : (∑ k ∈ Ico 2 4, f k) = v)
    (hw : (∑ k ∈ Ico 4 7, f k) = w) (hz : (∑ k ∈ Ico 7 11, f k) = z) :
    (∑ k ∈ Ico 0 11, f k) = u + v + w + z := by
  rw [← hu, ← hv, ← hw, ← hz, sum_Ico_consecutive f (by decide : 0 ≤ 2) (by decide : 2 ≤ 4),
    sum_Ico_consecutive f (by decide : 0 ≤ 4) (by decide : 4 ≤ 7),
    sum_Ico_consecutive f (by decide : 0 ≤ 7) (by decide : 7 ≤ 11)]

private theorem checked68225_0_0 :
    full (inflate Raw192.strip0) (FaceCache.quickSeed FaceCache.rho68225) 0 84931 =
      47210741417521855136322100380710114389433070450360368127475736184540360492902222627818483 := by
  rw [full_raw (M := 68225) (s := 0) (F := Raw192.strip0) (by decide)
    FaceCache.rawSeed68225 (rawStrip_valid 0) (by decide : 0 < 84931) (by decide : 84931 ≤ N)]
  exact (joinRows (fun k => rawLine Raw192.strip0 (FaceCache.quickSeed FaceCache.rho68225) 0 84931 (Fin.ofNat 11 k))
    trialCaps.1.1 trialCaps.2.1.1 trialCaps.2.2.1.1 trialCaps.2.2.2.1).trans (by decide)

private theorem checked68225_0_84931 :
    full (inflate Raw192.strip0) (FaceCache.quickSeed FaceCache.rho68225) 84931 85162 =
      82854964122849124633442170631799691443158927589095888043087179059614006993045470199528 := by
  rw [full_raw (M := 68225) (s := 0) (F := Raw192.strip0) (by decide)
    FaceCache.rawSeed68225 (rawStrip_valid 0) (by decide : 84931 < 85162) (by decide : 85162 ≤ N)]
  exact (joinRows (fun k => rawLine Raw192.strip0 (FaceCache.quickSeed FaceCache.rho68225) 84931 85162 (Fin.ofNat 11 k))
    trialCaps.1.2.1 trialCaps.2.1.2.1 trialCaps.2.2.1.2.1 trialCaps.2.2.2.2.1).trans (by decide)

private theorem checked68225_0_85162 :
    full (inflate Raw192.strip0) (FaceCache.quickSeed FaceCache.rho68225) 85162 98264 =
      664841297275098923636766575559657911914741436774734850284301573732057625092340235778774 := by
  rw [full_raw (M := 68225) (s := 0) (F := Raw192.strip0) (by decide)
    FaceCache.rawSeed68225 (rawStrip_valid 0) (by decide : 85162 < 98264) (by decide : 98264 ≤ N)]
  exact (joinRows (fun k => rawLine Raw192.strip0 (FaceCache.quickSeed FaceCache.rho68225) 85162 98264 (Fin.ofNat 11 k))
    trialCaps.1.2.2 trialCaps.2.1.2.2 trialCaps.2.2.1.2.2 trialCaps.2.2.2.2.2).trans (by decide)

private theorem checked49152_1_0 :
    full (inflate Raw192.strip1) (FaceCache.quickSeed FaceCache.rho49152) 0 84931 =
      52703020828645376398604367467138676284786725753986037284809009230719914794102392473662095 := by
  rw [full_raw (M := 49152) (s := 1) (F := Raw192.strip1) (by decide)
    FaceCache.rawSeed49152 (rawStrip_valid 1) (by decide : 0 < 84931) (by decide : 84931 ≤ N)]
  exact (joinRows (fun k => rawLine Raw192.strip1 (FaceCache.quickSeed FaceCache.rho49152) 0 84931 (Fin.ofNat 11 k))
    quick49152_1_0_2.1 quick49152_1_2_4.1 quick49152_1_4_7.1 quick49152_1_7_11.1).trans (by decide)

private theorem checked49152_1_84931 :
    full (inflate Raw192.strip1) (FaceCache.quickSeed FaceCache.rho49152) 84931 85162 =
      141679056374713197106285173178973533354648653572478016281241663207298440742055020155119 := by
  rw [full_raw (M := 49152) (s := 1) (F := Raw192.strip1) (by decide)
    FaceCache.rawSeed49152 (rawStrip_valid 1) (by decide : 84931 < 85162) (by decide : 85162 ≤ N)]
  exact (joinRows (fun k => rawLine Raw192.strip1 (FaceCache.quickSeed FaceCache.rho49152) 84931 85162 (Fin.ofNat 11 k))
    quick49152_1_0_2.2.1 quick49152_1_2_4.2.1 quick49152_1_4_7.2.1 quick49152_1_7_11.2.1).trans (by decide)

private theorem checked49152_1_85162 :
    full (inflate Raw192.strip1) (FaceCache.quickSeed FaceCache.rho49152) 85162 98264 =
      2574000155095525654749061049420782268086067837157177318544692637308059940002332199911675 := by
  rw [full_raw (M := 49152) (s := 1) (F := Raw192.strip1) (by decide)
    FaceCache.rawSeed49152 (rawStrip_valid 1) (by decide : 85162 < 98264) (by decide : 98264 ≤ N)]
  exact (joinRows (fun k => rawLine Raw192.strip1 (FaceCache.quickSeed FaceCache.rho49152) 85162 98264 (Fin.ofNat 11 k))
    quick49152_1_0_2.2.2 quick49152_1_2_4.2.2 quick49152_1_4_7.2.2 quick49152_1_7_11.2.2).trans (by decide)

private theorem checked49152_0_0 :
    full (inflate Raw192.strip0) (FaceCache.quickSeed FaceCache.rho49152) 0 84931 =
      47209954421024306341630001486442397373947754573802763199462367709664782696276105155885244 := by
  rw [full_raw (M := 49152) (s := 0) (F := Raw192.strip0) (by decide)
    FaceCache.rawSeed49152 (rawStrip_valid 0) (by decide : 0 < 84931) (by decide : 84931 ≤ N)]
  exact (joinRows (fun k => rawLine Raw192.strip0 (FaceCache.quickSeed FaceCache.rho49152) 0 84931 (Fin.ofNat 11 k))
    quick49152_0_0_2.1 quick49152_0_2_4.1 quick49152_0_4_7.1 quick49152_0_7_11.1).trans (by decide)

private theorem checked49152_0_84931 :
    full (inflate Raw192.strip0) (FaceCache.quickSeed FaceCache.rho49152) 84931 85162 =
      82820158894335701516079543172688682986136166725640526106085886094428639482951784554281 := by
  rw [full_raw (M := 49152) (s := 0) (F := Raw192.strip0) (by decide)
    FaceCache.rawSeed49152 (rawStrip_valid 0) (by decide : 84931 < 85162) (by decide : 85162 ≤ N)]
  exact (joinRows (fun k => rawLine Raw192.strip0 (FaceCache.quickSeed FaceCache.rho49152) 84931 85162 (Fin.ofNat 11 k))
    quick49152_0_0_2.2.1 quick49152_0_2_4.2.1 quick49152_0_4_7.2.1 quick49152_0_7_11.2.1).trans (by decide)

private theorem checked49152_0_85162 :
    full (inflate Raw192.strip0) (FaceCache.quickSeed FaceCache.rho49152) 85162 98264 =
      664450056005993812388189999498145919099055454476431416626530514834724139600451455095381 := by
  rw [full_raw (M := 49152) (s := 0) (F := Raw192.strip0) (by decide)
    FaceCache.rawSeed49152 (rawStrip_valid 0) (by decide : 85162 < 98264) (by decide : 98264 ≤ N)]
  exact (joinRows (fun k => rawLine Raw192.strip0 (FaceCache.quickSeed FaceCache.rho49152) 85162 98264 (Fin.ofNat 11 k))
    quick49152_0_0_2.2.2 quick49152_0_2_4.2.2 quick49152_0_4_7.2.2 quick49152_0_7_11.2.2).trans (by decide)

private theorem checked46580_2_0 :
    full (inflate Raw192.strip2) (FaceCache.quickSeed FaceCache.rho46580) 0 84931 =
      54173427448533059041082280817185673833601266425792259483244030018395892477186310125642855 := by
  rw [full_raw (M := 46580) (s := 2) (F := Raw192.strip2) (by decide)
    FaceCache.rawSeed46580 (rawStrip_valid 2) (by decide : 0 < 84931) (by decide : 84931 ≤ N)]
  exact (joinRows (fun k => rawLine Raw192.strip2 (FaceCache.quickSeed FaceCache.rho46580) 0 84931 (Fin.ofNat 11 k))
    quick46580_2_0_2.1 quick46580_2_2_4.1 quick46580_2_4_7.1 quick46580_2_7_11.1).trans (by decide)

private theorem checked46580_2_84931 :
    full (inflate Raw192.strip2) (FaceCache.quickSeed FaceCache.rho46580) 84931 85162 =
      154208675344877217607900990935469726625207710049752005555580933048088048953602425423216 := by
  rw [full_raw (M := 46580) (s := 2) (F := Raw192.strip2) (by decide)
    FaceCache.rawSeed46580 (rawStrip_valid 2) (by decide : 84931 < 85162) (by decide : 85162 ≤ N)]
  exact (joinRows (fun k => rawLine Raw192.strip2 (FaceCache.quickSeed FaceCache.rho46580) 84931 85162 (Fin.ofNat 11 k))
    quick46580_2_0_2.2.1 quick46580_2_2_4.2.1 quick46580_2_4_7.2.1 quick46580_2_7_11.2.1).trans (by decide)

private theorem checked46580_2_85162 :
    full (inflate Raw192.strip2) (FaceCache.quickSeed FaceCache.rho46580) 85162 98264 =
      3242087684301189009585775784254584854373109386608973854864975287414265189852894613804779 := by
  rw [full_raw (M := 46580) (s := 2) (F := Raw192.strip2) (by decide)
    FaceCache.rawSeed46580 (rawStrip_valid 2) (by decide : 85162 < 98264) (by decide : 98264 ≤ N)]
  exact (joinRows (fun k => rawLine Raw192.strip2 (FaceCache.quickSeed FaceCache.rho46580) 85162 98264 (Fin.ofNat 11 k))
    quick46580_2_0_2.2.2 quick46580_2_2_4.2.2 quick46580_2_4_7.2.2 quick46580_2_7_11.2.2).trans (by decide)

private theorem checked46580_1_0 :
    full (inflate Raw192.strip1) (FaceCache.quickSeed FaceCache.rho46580) 0 84931 =
      52701114054017317400547444716603672297876680820599972996141349006679451304300858452608620 := by
  rw [full_raw (M := 46580) (s := 1) (F := Raw192.strip1) (by decide)
    FaceCache.rawSeed46580 (rawStrip_valid 1) (by decide : 0 < 84931) (by decide : 84931 ≤ N)]
  exact (joinRows (fun k => rawLine Raw192.strip1 (FaceCache.quickSeed FaceCache.rho46580) 0 84931 (Fin.ofNat 11 k))
    quick46580_1_0_2.1 quick46580_1_2_4.1 quick46580_1_4_7.1 quick46580_1_7_11.1).trans (by decide)

private theorem checked46580_1_84931 :
    full (inflate Raw192.strip1) (FaceCache.quickSeed FaceCache.rho46580) 84931 85162 =
      141598451710056244883980388056197051353643947647259606933108970027728903910974974651468 := by
  rw [full_raw (M := 46580) (s := 1) (F := Raw192.strip1) (by decide)
    FaceCache.rawSeed46580 (rawStrip_valid 1) (by decide : 84931 < 85162) (by decide : 85162 ≤ N)]
  exact (joinRows (fun k => rawLine Raw192.strip1 (FaceCache.quickSeed FaceCache.rho46580) 84931 85162 (Fin.ofNat 11 k))
    quick46580_1_0_2.2.1 quick46580_1_2_4.2.1 quick46580_1_4_7.2.1 quick46580_1_7_11.2.1).trans (by decide)

private theorem checked46580_1_85162 :
    full (inflate Raw192.strip1) (FaceCache.quickSeed FaceCache.rho46580) 85162 98264 =
      2571232691268678113111402939431837487265785815960363875068619743793717482175115118337611 := by
  rw [full_raw (M := 46580) (s := 1) (F := Raw192.strip1) (by decide)
    FaceCache.rawSeed46580 (rawStrip_valid 1) (by decide : 85162 < 98264) (by decide : 98264 ≤ N)]
  exact (joinRows (fun k => rawLine Raw192.strip1 (FaceCache.quickSeed FaceCache.rho46580) 85162 98264 (Fin.ofNat 11 k))
    quick46580_1_0_2.2.2 quick46580_1_2_4.2.2 quick46580_1_4_7.2.2 quick46580_1_7_11.2.2).trans (by decide)

private def interval (v : ℤ) (x : ℝ) : Prop :=
  (1-1/10^11)*FaceMatrix.convert v - 3/10^24 ≤ x ∧
    x ≤ (1+1/10^11)*FaceMatrix.convert v + 3/10^24

/- Isolate the rational calculation from the definitions of the grid sums. -/
set_option maxHeartbeats 8000000 in
private theorem weightedLower {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 : ℝ}
    (h0 : interval 47210741417521855136322100380710114389433070450360368127475736184540360492902222627818483 x0)
    (h1 : interval 82854964122849124633442170631799691443158927589095888043087179059614006993045470199528 x1)
    (h2 : interval 664841297275098923636766575559657911914741436774734850284301573732057625092340235778774 x2)
    (h3 : interval 52703020828645376398604367467138676284786725753986037284809009230719914794102392473662095 x3)
    (h4 : interval 141679056374713197106285173178973533354648653572478016281241663207298440742055020155119 x4)
    (h5 : interval 2574000155095525654749061049420782268086067837157177318544692637308059940002332199911675 x5)
    (h6 : interval 47209954421024306341630001486442397373947754573802763199462367709664782696276105155885244 x6)
    (h7 : interval 82820158894335701516079543172688682986136166725640526106085886094428639482951784554281 x7)
    (h8 : interval 664450056005993812388189999498145919099055454476431416626530514834724139600451455095381 x8)
    (h9 : interval 54173427448533059041082280817185673833601266425792259483244030018395892477186310125642855 x9)
    (h10 : interval 154208675344877217607900990935469726625207710049752005555580933048088048953602425423216 x10)
    (h11 : interval 3242087684301189009585775784254584854373109386608973854864975287414265189852894613804779 x11)
    (h12 : interval 52701114054017317400547444716603672297876680820599972996141349006679451304300858452608620 x12)
    (h13 : interval 141598451710056244883980388056197051353643947647259606933108970027728903910974974651468 x13)
    (h14 : interval 2571232691268678113111402939431837487265785815960363875068619743793717482175115118337611 x14)
    (h15 : interval 1331936224238239854394201142464554567698975080050275881583609465026006602946531036243514 x15)
    (h16 : interval 934545883098269981594072954707280723804300726756219141627815680717400657305816060860311 x16)
    (h17 : interval 1205332573121046941635998731836788081516180552527893731666745105218572581725824712788737 x17)
    (h18 : interval 1026702369894219973710620273990800715347795408970074976904047324990421766293085052750107 x18) :
    90248755123/10^24 ≤
    (1-1/10^9) * ((1-2479900401/2500000000+843183/1000000000) *
        (x0 + x3 - DickmanNat.factor 1151 * x6 +
          x9 - DickmanNat.factor 1151 * x12 + x15 + x16) +
      (2479900401/2500000000) *
        ((x0 + x1) + (x3 + x4) - DickmanNat.factor 1151 * (x6 + x7) +
          (x9 + x10) - DickmanNat.factor 1151 * (x12 + x13) + x17 + x18)) -
      (1+1/10^9)*(843183/1000000000) *
        (DickmanNat.factor 1151 * (x0 + x1 + x2) + DickmanNat.factor 1151 * (x3 + x4 + x5) -
          (x6 + x7 + x8) + DickmanNat.factor 1151 * (x9 + x10 + x11) - (x12 + x13 + x14)) - 80/10^24 := by
  norm_num [interval, FaceMatrix.convert, trialMesh, ProfileInt.zFixed, FaceMatrix.unit,
    DickmanNat.factor] at *
  linarith only [h0.1, h1.1, h2.2, h3.1, h4.1, h5.2, h6.2, h7.2, h8.1, h9.1, h10.1, h11.2, h12.2, h13.2, h14.1, h15.1, h16.1, h17.1, h18.1]

set_option maxHeartbeats 2000000 in
private theorem trialValue : 90248755123/10^24 ≤ jValue FiberTable.W := by
  unfold jValue baseLo plusLo fullHi gateCoreHi gateCoreLo
  rw [S_join 68225 0 (by decide : 0 ≤ 85162) (by decide : 85162 ≤ N),
    S_join 68225 0 (by decide : 0 ≤ 84931) (by decide : 84931 ≤ 85162),
    S_join 49152 1 (by decide : 0 ≤ 85162) (by decide : 85162 ≤ N),
    S_join 49152 1 (by decide : 0 ≤ 84931) (by decide : 84931 ≤ 85162),
    S_join 49152 0 (by decide : 0 ≤ 85162) (by decide : 85162 ≤ N),
    S_join 49152 0 (by decide : 0 ≤ 84931) (by decide : 84931 ≤ 85162),
    S_join 46580 2 (by decide : 0 ≤ 85162) (by decide : 85162 ≤ N),
    S_join 46580 2 (by decide : 0 ≤ 84931) (by decide : 84931 ≤ 85162),
    S_join 46580 1 (by decide : 0 ≤ 85162) (by decide : 85162 ≤ N),
    S_join 46580 1 (by decide : 0 ≤ 84931) (by decide : 84931 ≤ 85162)]
  exact weightedLower
    (full_bounds (M := 68225) (by decide) FaceCache.rawSeed68225 (rawStrip_valid 0)
      (by decide : 0 < 84931) (by decide : 84931 ≤ N) checked68225_0_0)
    (full_bounds (M := 68225) (by decide) FaceCache.rawSeed68225 (rawStrip_valid 0)
      (by decide : 84931 < 85162) (by decide : 85162 ≤ N) checked68225_0_84931)
    (full_bounds (M := 68225) (by decide) FaceCache.rawSeed68225 (rawStrip_valid 0)
      (by decide : 85162 < 98264) (by decide : 98264 ≤ N) checked68225_0_85162)
    (full_bounds (M := 49152) (by decide) FaceCache.rawSeed49152 (rawStrip_valid 1)
      (by decide : 0 < 84931) (by decide : 84931 ≤ N) checked49152_1_0)
    (full_bounds (M := 49152) (by decide) FaceCache.rawSeed49152 (rawStrip_valid 1)
      (by decide : 84931 < 85162) (by decide : 85162 ≤ N) checked49152_1_84931)
    (full_bounds (M := 49152) (by decide) FaceCache.rawSeed49152 (rawStrip_valid 1)
      (by decide : 85162 < 98264) (by decide : 98264 ≤ N) checked49152_1_85162)
    (full_bounds (M := 49152) (by decide) FaceCache.rawSeed49152 (rawStrip_valid 0)
      (by decide : 0 < 84931) (by decide : 84931 ≤ N) checked49152_0_0)
    (full_bounds (M := 49152) (by decide) FaceCache.rawSeed49152 (rawStrip_valid 0)
      (by decide : 84931 < 85162) (by decide : 85162 ≤ N) checked49152_0_84931)
    (full_bounds (M := 49152) (by decide) FaceCache.rawSeed49152 (rawStrip_valid 0)
      (by decide : 85162 < 98264) (by decide : 98264 ≤ N) checked49152_0_85162)
    (full_bounds (M := 46580) (by decide) FaceCache.rawSeed46580 (rawStrip_valid 2)
      (by decide : 0 < 84931) (by decide : 84931 ≤ N) checked46580_2_0)
    (full_bounds (M := 46580) (by decide) FaceCache.rawSeed46580 (rawStrip_valid 2)
      (by decide : 84931 < 85162) (by decide : 85162 ≤ N) checked46580_2_84931)
    (full_bounds (M := 46580) (by decide) FaceCache.rawSeed46580 (rawStrip_valid 2)
      (by decide : 85162 < 98264) (by decide : 98264 ≤ N) checked46580_2_85162)
    (full_bounds (M := 46580) (by decide) FaceCache.rawSeed46580 (rawStrip_valid 1)
      (by decide : 0 < 84931) (by decide : 84931 ≤ N) checked46580_1_0)
    (full_bounds (M := 46580) (by decide) FaceCache.rawSeed46580 (rawStrip_valid 1)
      (by decide : 84931 < 85162) (by decide : 85162 ≤ N) checked46580_1_84931)
    (full_bounds (M := 46580) (by decide) FaceCache.rawSeed46580 (rawStrip_valid 1)
      (by decide : 85162 < 98264) (by decide : 98264 ≤ N) checked46580_1_85162)
    (full_bounds (M := 44781) (by decide) FaceCache.rawSeed44781 (rawStrip_valid 2)
      (by decide : 84931 < 87195) (by decide : 87195 ≤ N) fastBlock44781_2_84931)
    (full_bounds (M := 35265) (by decide) FaceCache.rawSeed35265 (rawStrip_valid 2)
      (by decide : 87195 < 89525) (by decide : 89525 ≤ N) fastBlock35265_2_87195)
    (full_bounds (M := 44976) (by decide) FaceCache.rawSeed44976 (rawStrip_valid 2)
      (by decide : 85162 < 87250) (by decide : 87250 ≤ N) fastBlock44976_2_85162)
    (full_bounds (M := 35419) (by decide) FaceCache.rawSeed35419 (rawStrip_valid 2)
      (by decide : 87250 < 89915) (by decide : 89915 ≤ N) fastBlock35419_2_87250)

end Physical186.FaceMatrix

theorem Conjectures.TwinPrimes.PrimeGap186PhysicalTotalTrialIntegrals : ((23685317816 : ℝ) / (10 : ℝ) ^ 24 ≤ PrimeGap186.trialIH ∧
  PrimeGap186.trialIH ≤ (23685317890 : ℝ) / (10 : ℝ) ^ 24 ∧
  (90248755123 : ℝ) / (10 : ℝ) ^ 24 ≤ PrimeGap186.trialJLambdaH) := by
  have h := Physical186.ProfileInt.trialIH_bounds
  exact ⟨h.1, h.2, Physical186.FaceMatrix.trialValue.trans
    (Physical186.j_lower Physical186.FiberTable.W_approx h.2)⟩

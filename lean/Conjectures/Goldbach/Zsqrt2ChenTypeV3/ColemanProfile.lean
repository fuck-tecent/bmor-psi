import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-!
Numerical certificates and recurrence bounds for the Coleman sieve.
Adapted from aesisverystrong, AntQgold5HinzObstructionFreeChen
(614d6d9b1), Parts 086, 087, 088, 090 and 091.
These inequalities depend only on the mesh, not on the number field.
-/

section
namespace RootTwoDot.HinzColemanGridCertificate
open scoped BigOperators

def step : ℚ := 1/4
def ratio : ℚ := 5/6

def upperFinite (k : ℕ) : ℚ :=
  step*((∑ j∈Finset.Ico (k-8) 32,ratio^j/(2+step*j))+
    ratio^32/((1-ratio)*(2+step*32)))

def lowerFinite (i : ℕ) : ℚ :=
  step*(∑ k∈Finset.Ico i 32,upperFinite k/(1+step*k))+
    step^2*ratio^24/((1-ratio)^2*(1+step*32)*(2+step*24))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem lowerFinite_lt : ∀ i : Fin 16, lowerFinite i < (4/5:ℚ)*ratio^(i:ℕ) := by
  decide +kernel

theorem lowerGeometric_lt :
    step^2/((1-ratio)^2*ratio^8*(1+step*16)*(2+step*8)) < (4/5:ℚ) := by
  decide +kernel

end RootTwoDot.HinzColemanGridCertificate

end

section
namespace RootTwoDot.HinzColemanDirectCertificate
open scoped BigOperators

def massScale : ℕ := 100000000
def tableSize : ℕ := 288
def upperTailCost : ℕ := 13699
def lowerTailCost : ℕ := 8009

def lowerTable : Array ℕ := #[
  221949254,210704665,200078193,190022291,180494694,171457666,162877374,154723370,146968151,139586793,132556638,125857026,
  119469070,113375455,107560271,102008864,96707707,91644287,86807007,82185099,77768545,73548012,69514787,65660726,
  61978205,58460077,55099632,51890563,48826933,45903148,43113932,40454300,37919540,35505192,33207032,31021053,
  28943452,26970616,25099111,23325668,21647174,20060661,18563300,17152389,15825347,14579708,13413112,12323300,
  11308110,10365469,9500356,8706211,7977081,7307556,6692710,6128056,5609497,5133291,4696016,4294538,
  3925987,3587728,3277345,2992617,2731504,2492128,2272761,2071812,1887815,1719419,1565378,1424543,
  1295854,1178333,1071076,973249,884083,802866,728942,661705,600595,545095,494729,449056,
  407671,370199,336296,305644,277950,252945,230382,210034,191693,175167,160282,146879,
  134811,123947,114166,105358,97426,90281,83844,78044,72817,68105,63856,60023,
  56565,53443,50623,48075,45771,43686,41798,40087,38534,37124,35841,34673,
  33608,32635,31745,30929,30179,29489,28852,28263,27717,27210,26737,26295,
  25881,25492,25126,24780,24452,24141,23845,23562,23291,23031,22782,22542,
  22310,22086,21869,21658,21453,21253,21058,20868,20682,20500,20322,20148,
  19977,19809,19644,19482,19323,19166,19012,18860,18710,18562,18416,18272,
  18130,17990,17852,17716,17581,17448,17317,17187,17059,16932,16806,16682,
  16559,16438,16318,16199,16081,15965,15850,15736,15623,15511,15400,15291,
  15183,15076,14970,14865,14761,14658,14556,14455,14355,14256,14157,14059,
  13962,13866,13771,13677,13584,13491,13399,13308,13218,13129,13040,12952,
  12865,12779,12693,12608,12524,12440,12357,12275,12193,12112,12032,11952,
  11873,11794,11716,11639,11562,11486,11410,11335,11261,11187,11114,11041,
  10969,10897,10826,10755,10685,10615,10546,10477,10409,10341,10274,10207,
  10141,10075,10009,9944,9879,9815,9751,9688,9625,9562,9500,9438,
  9377,9316,9255,9195,9135,9075,9016,8957,8899,8841,8783,8726,
  8669,8612,8556,8500,8444,8389,8334,8279,8225,8171,8117,8063]
def upperTable : Array ℕ := #[
  267198133,263031467,258864800,254698133,250531467,246364800,242198133,238031467,233864800,229698133,225531467,221364800,
  217198133,213031467,208864800,204698133,200531467,196364800,192198133,188031467,183864800,179698133,175531467,171364800,
  167198133,163031467,158864800,154698133,150531467,146364800,142198133,138031467,133864800,129698133,125531467,121364800,
  117198133,113031467,108864800,104698133,100531467,96364800,92198133,88031467,83864800,79698133,75531467,71364800,
  67198133,62527950,58184853,54143273,50380086,46874323,43606922,40560511,37719227,35068551,32595170,30286856,
  28132354,26121291,24244090,22491898,20856517,19330348,17906336,16577925,15339015,14183923,13107350,12104350,
  11170303,10300886,9492054,8740018,8041225,7392340,6790233,6231962,5714761,5236026,4793306,4384292,
  4006806,3658795,3338320,3043551,2772758,2524307,2296652,2088330,1897957,1724222,1565883,1421763,
  1290746,1171775,1063845,965933,877112,796543,723467,657196,597105,542628,493250,448504,
  407966,371250,338005,307913,280682,256049,233774,213638,195442,179004,164161,150762,
  138671,127764,117928,109060,101068,93867,87379,81535,76272,71532,67264,63420,
  59957,56837,54025,51490,49203,47138,45273,43586,42059,40676,39421,38280,
  37242,36296,35432,34642,33918,33253,32641,32076,31553,31069,30619,30200,
  29808,29441,29097,28773,28467,28178,27903,27642,27393,27155,26927,26708,
  26498,26295,26099,25910,25727,25549,25376,25208,25044,24884,24728,24576,
  24427,24281,24138,23998,23861,23726,23594,23464,23336,23210,23086,22964,
  22844,22726,22610,22496,22383,22272,22163,22055,21949,21844,21740,21638,
  21537,21438,21340,21243,21147,21053,20960,20868,20777,20687,20598,20511,
  20425,20340,20256,20173,20091,20010,19930,19851,19773,19696,19619,19543,
  19468,19394,19321,19249,19178,19107,19037,18968,18900,18833,18766,18700,
  18635,18571,18507,18444,18382,18320,18259,18199,18139,18080,18022,17964,
  17907,17851,17795,17740,17685,17631,17577,17524,17472,17420,17369,17318,
  17268,17218,17169,17120,17072,17024,16977,16930,16884,16838,16793,16748,
  16704,16660,16616,16573,16530,16488,16446,16405,16364,16323,16283,16243]

def upperSums : Array ℕ := #[
  67183433,62513250,58170153,54128573,50365386,46859623,43592222,40545811,37704527,35053851,32580470,30272156,
  28117654,26106591,24229390,22477198,20841817,19315648,17891636,16563225,15324315,14169223,13092650,12089650,
  11155603,10286186,9477354,8725318,8026525,7377640,6775533,6217262,5700061,5221326,4778606,4369592,
  3992106,3644095,3323620,3028851,2758058,2509607,2281952,2073630,1883257,1709522,1551183,1407063,
  1276046,1157075,1049145,951233,862412,781843,708767,642496,582405,527928,478550,433804,
  393266,356550,323305,293213,265982,241349,219074,198938,180742,164304,149461,136062,
  123971,113064,103228,94360,86368,79167,72679,66835,61572,56832,52564,48720,
  45257,42137,39325,36790,34503,32438,30573,28886,27359,25976,24721,23580,
  22542,21596,20732,19942,19218,18553,17941,17376,16853,16369,15919,15500,
  15108,14741,14397,14073,13767,13478,13203,12942,12693,12455,12227,12008,
  11798,11595,11399,11210,11027,10849,10676,10508,10344,10184,10028,9876,
  9727,9581,9438,9298,9161,9026,8894,8764,8636,8510,8386,8264,
  8144,8026,7910,7796,7683,7572,7463,7355,7249,7144,7040,6938,
  6837,6738,6640,6543,6447,6353,6260,6168,6077,5987,5898,5811,
  5725,5640,5556,5473,5391,5310,5230,5151,5073,4996,4919,4843,
  4768,4694,4621,4549,4478,4407,4337,4268,4200,4133,4066,4000,
  3935,3871,3807,3744,3682,3620,3559,3499,3439,3380,3322,3264,
  3207,3151,3095,3040,2985,2931,2877,2824,2772,2720,2669,2618,
  2568,2518,2469,2420,2372,2324,2277,2230,2184,2138,2093,2048,
  2004,1960,1916,1873,1830,1788,1746,1705,1664,1623,1583,1543,
  1504,1465,1426,1388,1350,1313,1276,1239,1203,1167,1131,1096,
  1061,1026,992,958,924,891,858,825,793,761,729,698,
  667,636,605,575,545,515,486,457,428,399,371,343,
  315,287,260,233,206,179,153,127,101,75,50,25,
  0]
def lowerSums : Array ℕ := #[
  221941244,210696655,200070183,190014281,180486684,171449656,162869364,154715360,146960141,139578783,132548628,125849016,
  119461060,113367445,107552261,102000854,96699697,91636277,86798997,82177089,77760535,73540002,69506777,65652716,
  61970195,58452067,55091622,51882553,48818923,45895138,43105922,40446290,37911530,35497182,33199022,31013043,
  28935442,26962606,25091101,23317658,21639164,20052651,18555290,17144379,15817337,14571698,13405102,12315290,
  11300100,10357459,9492346,8698201,7969071,7299546,6684700,6120046,5601487,5125281,4688006,4286528,
  3917977,3579718,3269335,2984607,2723494,2484118,2264751,2063802,1879805,1711409,1557368,1416533,
  1287844,1170323,1063066,965239,876073,794856,720932,653695,592585,537085,486719,441046,
  399661,362189,328286,297634,269940,244935,222372,202024,183683,167157,152272,138869,
  126801,115937,106156,97348,89416,82271,75834,70034,64807,60095,55846,52013,
  48555,45433,42613,40065,37761,35676,33788,32077,30524,29114,27831,26663,
  25598,24625,23735,22919,22169,21479,20842,20253,19707,19200,18727,18285,
  17871,17482,17116,16770,16442,16131,15835,15552,15281,15021,14772,14532,
  14300,14076,13859,13648,13443,13243,13048,12858,12672,12490,12312,12138,
  11967,11799,11634,11472,11313,11156,11002,10850,10700,10552,10406,10262,
  10120,9980,9842,9706,9571,9438,9307,9177,9049,8922,8796,8672,
  8549,8428,8308,8189,8071,7955,7840,7726,7613,7501,7390,7281,
  7173,7066,6960,6855,6751,6648,6546,6445,6345,6246,6147,6049,
  5952,5856,5761,5667,5574,5481,5389,5298,5208,5119,5030,4942,
  4855,4769,4683,4598,4514,4430,4347,4265,4183,4102,4022,3942,
  3863,3784,3706,3629,3552,3476,3400,3325,3251,3177,3104,3031,
  2959,2887,2816,2745,2675,2605,2536,2467,2399,2331,2264,2197,
  2131,2065,1999,1934,1869,1805,1741,1678,1615,1552,1490,1428,
  1367,1306,1245,1185,1125,1065,1006,947,889,831,773,716,
  659,602,546,490,434,379,324,269,215,161,107,53,
  0]
def AS (i : ℕ) : ℕ := upperSums[i]?.getD 0
def BS (i : ℕ) : ℕ := lowerSums[i]?.getD 0

def L (i : ℕ) : ℕ := lowerTable[i]?.getD 0
def U (i : ℕ) : ℕ := upperTable[i]?.getD 0

def ceilDiv (a b : ℕ) : ℕ := (a+b-1)/b

def localUpper (i : ℕ) : ℕ := ceilDiv (101*L i) (100*(48+i))
def localLower (i : ℕ) : ℕ := ceilDiv (101*U i) (100*(24+i))

def upperRequired (i : ℕ) : ℕ :=
  ceilDiv (massScale*(48-i)) 24 + 1000 + upperTailCost +
    ∑ j∈Finset.Ico (i-48) tableSize,ceilDiv (101*L j) (100*(48+j))

def lowerRequired (i : ℕ) : ℕ :=
  lowerTailCost +
    ∑ k∈Finset.Ico i tableSize,ceilDiv (101*U k) (100*(24+k))

def Lq (i : ℕ) : ℚ := (L i:ℚ)/massScale
def Uq (i : ℕ) : ℚ := (U i:ℚ)/massScale

def localCertificate (i : ℕ) : Prop :=
    AS i = localUpper i + AS (i+1) ∧
    BS i = localLower i + BS (i+1) ∧
    ceilDiv (massScale*(48-i)) 24 + 1000 + upperTailCost + AS (i-48) ≤ U i ∧
    lowerTailCost + BS i ≤ L i ∧
    Lq i ≤ 8*(5/6:ℚ)^(i/6) ∧
    L (i+1) ≤ L i ∧ U (i+1) ≤ U i

instance (i : ℕ) : Decidable (localCertificate i) := by unfold localCertificate; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cells0 : ∀ j : Fin 24, localCertificate (0+(j:ℕ)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cells1 : ∀ j : Fin 24, localCertificate (24+(j:ℕ)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cells2 : ∀ j : Fin 24, localCertificate (48+(j:ℕ)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cells3 : ∀ j : Fin 24, localCertificate (72+(j:ℕ)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cells4 : ∀ j : Fin 24, localCertificate (96+(j:ℕ)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cells5 : ∀ j : Fin 24, localCertificate (120+(j:ℕ)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cells6 : ∀ j : Fin 24, localCertificate (144+(j:ℕ)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cells7 : ∀ j : Fin 24, localCertificate (168+(j:ℕ)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cells8 : ∀ j : Fin 24, localCertificate (192+(j:ℕ)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cells9 : ∀ j : Fin 24, localCertificate (216+(j:ℕ)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cells10 : ∀ j : Fin 24, localCertificate (240+(j:ℕ)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cells11 : ∀ j : Fin 24, localCertificate (264+(j:ℕ)) := by decide +kernel

theorem localCertificate_all {i : ℕ} (hi : i < tableSize) : localCertificate i := by
  have hde : i=24*(i/24)+i % 24 := by omega
  have hm : i % 24<24 := Nat.mod_lt _ (by decide)
  have hb : i/24<12 := by unfold tableSize at hi; omega
  rw [hde]
  generalize hq : i/24=k at hb ⊢
  interval_cases k
  · exact cells0 ⟨i % 24,hm⟩
  · exact cells1 ⟨i % 24,hm⟩
  · exact cells2 ⟨i % 24,hm⟩
  · exact cells3 ⟨i % 24,hm⟩
  · exact cells4 ⟨i % 24,hm⟩
  · exact cells5 ⟨i % 24,hm⟩
  · exact cells6 ⟨i % 24,hm⟩
  · exact cells7 ⟨i % 24,hm⟩
  · exact cells8 ⟨i % 24,hm⟩
  · exact cells9 ⟨i % 24,hm⟩
  · exact cells10 ⟨i % 24,hm⟩
  · exact cells11 ⟨i % 24,hm⟩

private theorem sums_exact_at (i : ℕ) (hi : i ≤ tableSize) :
    AS i = ∑ j∈Finset.Ico i tableSize,localUpper j ∧
    BS i = ∑ j∈Finset.Ico i tableSize,localLower j := by
  refine @Nat.decreasingInduction tableSize
    (fun n _ => AS n = ∑ j∈Finset.Ico n tableSize,localUpper j ∧
                BS n = ∑ j∈Finset.Ico n tableSize,localLower j) ?_ ?_ i hi
  · intro n hn ih
    obtain ⟨ha,hb,_,_,_,_,_⟩ := localCertificate_all hn
    rw [ha,hb,ih.1,ih.2,
      ←Finset.sum_Ico_consecutive localUpper (show n ≤ n+1 by omega) (Nat.succ_le_of_lt hn),
      ←Finset.sum_Ico_consecutive localLower (show n ≤ n+1 by omega) (Nat.succ_le_of_lt hn)]
    simp
  · simp only [Finset.Ico_self,Finset.sum_empty]
    decide +kernel

theorem upper_certificate (i : Fin tableSize) : upperRequired i≤ U i := by
  obtain ⟨_,_,h,_,_,_,_⟩ := localCertificate_all i.isLt
  unfold upperRequired
  have he := (sums_exact_at ((i:ℕ)-48) (by omega)).1
  change AS ((i:ℕ)-48)=∑ j∈Finset.Ico ((i:ℕ)-48) tableSize,localUpper j at he
  rw [he] at h
  exact h

theorem lower_certificate (i : Fin tableSize) : lowerRequired i≤ L i := by
  obtain ⟨_,_,_,h,_,_,_⟩ := localCertificate_all i.isLt
  unfold lowerRequired
  rw [(sums_exact_at (i:ℕ) i.isLt.le).2] at h
  exact h

theorem lower_under_tail (i : Fin tableSize) : Lq i≤8*(5/6:ℚ)^((i:ℕ)/6) :=
  (localCertificate_all i.isLt).2.2.2.2.1

theorem upperTailCost_valid :
    (101/100:ℚ)*8*(1/4)*(5/6)^48/((1-5/6)*(2+12))≤(upperTailCost:ℚ)/massScale := by
  decide +kernel

theorem lowerTailCost_valid :
    (101/100:ℚ)^2*8*(1/4)^2*(5/6)^40/
      ((1-5/6)^2*(1+12)*(2+10))≤(lowerTailCost:ℚ)/massScale := by
  decide +kernel

def lowerAtFive : ℚ := 1-Lq 71/(5-1/24)
def edgeUpper : ℚ :=
  ∑ i∈Finset.Ico 16 72,(1+Uq (i-1)/(1+((i-1:ℕ):ℚ)/24))/(95-(i:ℚ))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in

theorem direct_scalar_margin :
    (107/100:ℚ) < 10*(14/25)*(lowerAtFive-edgeUpper/2) := by
  decide +kernel

end RootTwoDot.HinzColemanDirectCertificate

end

section
namespace RootTwoDot.HinzColemanMertensScalar
open scoped BigOperators

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
private theorem harmonic256_upper : harmonic 256<(612435/100000:ℚ) := by
  decide +kernel

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem euler_factor_lower : (14/25:ℝ) < Real.exp (-Real.eulerMascheroniConstant) := by
  have h2 := Real.sum_range_le_log_div (x:=1/3) (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at h2
  have hγ := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 256
  rw [Real.eulerMascheroniSeq',ite_eq_right (by decide : (256:ℕ)≠0)] at hγ
  have hh : (harmonic 256:ℝ)<(612435/100000:ℝ) := by
    have h : (harmonic 256:ℝ)<((612435/100000:ℚ):ℝ) := Rat.cast_lt.mpr harmonic256_upper
    simpa only [Rat.cast_div,Rat.cast_ofNat] using h
  have hlog : Real.log ((256:ℕ):ℝ)=8*Real.log 2 := by
    change Real.log (256:ℝ)=8*Real.log 2
    rw [show (256:ℝ)=2^(8:ℕ) by norm_num,Real.log_pow]
    norm_num
  rw [hlog] at hγ
  have hγ' : Real.eulerMascheroniConstant < (5795/10000:ℝ) := by linarith
  have hL := Real.sum_range_le_log_div (x:=11/39) (by norm_num) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at hL
  have he : Real.log (14/25:ℝ) = -Real.log (25/14:ℝ) := by
    rw [show (14/25:ℝ)=(25/14:ℝ)⁻¹ by norm_num,Real.log_inv]
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mp
  rw [he]
  linarith

end RootTwoDot.HinzColemanMertensScalar

end

section
namespace RootTwoDot.HinzColemanDirectWitness
open HinzColemanDirectCertificate
open scoped Classical BigOperators

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
theorem ceilDiv_ge {a b : ℕ} (hb : 0<b) :
    (a:ℝ)/(b:ℝ)≤ ceilDiv a b := by
  apply (div_le_iff₀ (by exact_mod_cast hb : (0:ℝ)<b)).mpr
  have h := Nat.div_add_mod (a+b-1) b
  have hm := Nat.mod_lt (a+b-1) hb
  have he : a≤ b*((a+b-1)/b) := by omega
  unfold ceilDiv
  exact_mod_cast (he.trans_eq (Nat.mul_comm _ _))

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
noncomputable def lReal (i : ℕ) : ℝ := (L i:ℝ)/massScale
set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
noncomputable def uReal (i : ℕ) : ℝ := (U i:ℝ)/massScale
set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
noncomputable def seed (i : ℕ) : ℝ := max 0 (2-(i:ℝ)/24)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
theorem seed_bound (i : ℕ) : seed i≤(ceilDiv (massScale*(48-i)) 24:ℝ)/massScale := by
  have hM : (0:ℝ)<(massScale:ℝ) := by norm_num [massScale]
  apply (le_div_iff₀ hM).mpr
  unfold seed
  by_cases hi : i≤48
  · have hi' : (i:ℝ)≤48 := by exact_mod_cast hi
    rw [max_eq_right (by linarith)]
    refine (ceilDiv_ge (a:=massScale*(48-i)) (b:=24) (by decide)).trans_eq' ?_
    push_cast [Nat.cast_sub hi]
    ring
  · have hi' : (48:ℝ)≤ i := by exact_mod_cast (le_of_not_ge hi)
    rw [max_eq_left (by linarith),zero_mul]
    positivity

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
theorem witness_upper_real (i : Fin tableSize) :
    seed i+1/100000+(upperTailCost:ℝ)/massScale +
      (101/100:ℝ)*(1/24)*(∑ j∈Finset.Ico ((i:ℕ)-48) tableSize,lReal j/(2+(j:ℝ)/24))
      ≤ uReal i := by
  have hM : (0:ℝ)<(massScale:ℝ) := by norm_num [massScale]
  have hseed := seed_bound (i:ℕ)
  let f (j : ℕ) := (101/100:ℝ)*(1/24)*(lReal j/(2+(j:ℝ)/24))
  have hF (j : ℕ) : f j≤(localUpper j:ℝ)/massScale := by
    have h := div_le_div_of_nonneg_right (ceilDiv_ge (a:=101*L j) (b:=100*(48+j)) (by positivity)) hM.le
    unfold f lReal localUpper
    push_cast at h
    refine h.trans_eq' ?_
    have hj : 0<(48:ℝ)+j := by positivity
    have hj' : 0<(2:ℝ)+j/24 := by positivity
    field_simp [hM.ne',hj.ne',hj'.ne']
    ring
  have hU := upper_certificate i
  unfold upperRequired at hU
  have hU' : ((ceilDiv (massScale*(48-(i:ℕ))) 24:ℝ)+1000+upperTailCost+
      ∑ j∈Finset.Ico ((i:ℕ)-48) tableSize,(localUpper j:ℝ))≤ U i := by
    exact_mod_cast hU
  have hB := div_le_div_of_nonneg_right hU' hM.le
  simp_rw [add_div,Finset.sum_div] at hB
  have hd : (1000:ℝ)/massScale=1/100000 := by norm_num [massScale]
  rw [hd] at hB
  rw [Finset.mul_sum]
  exact (add_le_add (add_le_add (add_le_add hseed le_rfl) le_rfl)
    (Finset.sum_le_sum (fun j _=>hF j))).trans hB

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
theorem witness_lower_real (i : Fin tableSize) :
    (lowerTailCost:ℝ)/massScale +
      (101/100:ℝ)*(1/24)*(∑ k∈Finset.Ico (i:ℕ) tableSize,uReal k/(1+(k:ℝ)/24))
      ≤ lReal i := by
  have hM : (0:ℝ)<(massScale:ℝ) := by norm_num [massScale]
  let f (k : ℕ) := (101/100:ℝ)*(1/24)*(uReal k/(1+(k:ℝ)/24))
  have hF (k : ℕ) : f k≤(localLower k:ℝ)/massScale := by
    have h := div_le_div_of_nonneg_right (ceilDiv_ge (a:=101*U k) (b:=100*(24+k)) (by positivity)) hM.le
    unfold f uReal localLower
    push_cast at h
    refine h.trans_eq' ?_
    have hk : 0<(24:ℝ)+k := by positivity
    have hk' : 0<(1:ℝ)+k/24 := by positivity
    field_simp [hM.ne',hk.ne',hk'.ne']
  have hL := lower_certificate i
  unfold lowerRequired at hL
  have hL' : ((lowerTailCost:ℝ)+ ∑ k∈Finset.Ico (i:ℕ) tableSize,(localLower k:ℝ))≤ L i := by
    exact_mod_cast hL
  have hB := div_le_div_of_nonneg_right hL' hM.le
  simp_rw [add_div,Finset.sum_div] at hB
  rw [Finset.mul_sum]
  exact (add_le_add le_rfl (Finset.sum_le_sum (fun k _=>hF k))).trans hB

end RootTwoDot.HinzColemanDirectWitness

end

section
namespace RootTwoDot.HinzColemanGridContraction
open HinzColemanGridCertificate
open scoped BigOperators

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
noncomputable def h : ℝ := (step:ℝ)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
noncomputable def q : ℝ := (ratio:ℝ)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private theorem hh : (0:ℝ)<h := by norm_num [h,step]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private theorem hq : (0:ℝ)<q := by norm_num [q,ratio]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private theorem hq1 : q<1 := by norm_num [q,ratio]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
noncomputable def upperRows (N k : ℕ) : ℝ :=
  h*∑ j∈Finset.Ico (k-8) N,q^j/(2+h*j)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
noncomputable def lowerRows (N i : ℕ) : ℝ :=
  h*∑ k∈Finset.Ico i N, upperRows N k/(1+h*k)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private theorem geometric_range (N : ℕ) :
    (∑ j∈Finset.range N,q^j)≤(1-q)⁻¹ := by
  rw [←tsum_geometric_of_lt_one hq.le hq1]
  exact (summable_geometric_of_lt_one hq.le hq1).sum_le_tsum _ (fun n _=>pow_nonneg hq.le _)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private theorem geometric_block (a b : ℕ) :
    (∑ j∈Finset.Ico a b,q^j)≤ q^a/(1-q) := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [pow_add,←Finset.mul_sum,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (geometric_range _) (pow_nonneg hq.le _)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private theorem geometric_block_shifted (i N : ℕ) (hi : 8 ≤ i) :
    (∑ k∈Finset.Ico i N,q^(k-8))≤ q^(i-8)/(1-q) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have he : ∀ n : ℕ,i+n-8=(i-8)+n := by omega
  simp only [he,pow_add,←Finset.mul_sum,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (geometric_range _) (pow_nonneg hq.le _)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem upperRows_geometric (N k : ℕ) :
    upperRows N k≤ h*q^(k-8)/((1-q)*(2+h*((k - 8 : ℕ) : ℝ))) := by
  have h₀ := hh
  let a := k-8
  have hp : 0<2+h*(a:ℝ) := by positivity
  calc
    _ ≤ h*∑ j∈Finset.Ico a N,q^j/(2+h*(a:ℝ)) := by
      unfold upperRows
      apply mul_le_mul_of_nonneg_left _ hh.le
      apply Finset.sum_le_sum
      intro j hj
      apply div_le_div_of_nonneg_left (pow_nonneg hq.le _) hp
      have hj' : (a:ℝ)≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
      gcongr
    _ ≤ h*((q^a/(1-q))/(2+h*(a:ℝ))) := by
      rw [←Finset.sum_div]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (geometric_block a N) hp.le) hh.le
    _ = _ := by dsimp [a] at hp ⊢; rw [div_div,←mul_div_assoc]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem lowerRows_geometric (N i : ℕ) (hi : 8 ≤ i) :
    lowerRows N i≤ h^2*q^(i-8)/((1-q)^2*(1+h*i)*(2+h*((i - 8 : ℕ) : ℝ))) := by
  have h₀ := hh
  have hq₀ := hq
  have hq' := sub_pos.mpr hq1
  let E := (1-q)*(1+h*(i:ℝ))*(2+h*((i - 8 : ℕ) : ℝ))
  have hE : 0<E := by dsimp [E]; positivity
  calc
    _ ≤ h*∑ k∈Finset.Ico i N,h*q^(k-8)/E := by
      unfold lowerRows
      apply mul_le_mul_of_nonneg_left _ hh.le
      apply Finset.sum_le_sum
      intro k hk
      have hik := (Finset.mem_Ico.mp hk).1
      have h1 : (i:ℝ)≤ k := by exact_mod_cast hik
      have h2 : ((i - 8 : ℕ) : ℝ)≤((k - 8 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le_sub_right hik 8
      have hN : 0≤ h*q^(k-8) := by positivity
      refine (div_le_div_of_nonneg_right (upperRows_geometric N k) (by positivity)).trans ?_
      rw [div_div]
      apply div_le_div_of_nonneg_left hN hE
      dsimp [E]
      rw [mul_right_comm]
      gcongr
    _ ≤ h*(h*(q^(i-8)/(1-q))/E) := by
      rw [←Finset.sum_div,←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (geometric_block_shifted i N hi) hh.le) hE.le) hh.le
    _ = _ := by
      dsimp [E] at hE ⊢
      field_simp [ne_of_gt (sub_pos.mpr hq1),ne_of_gt (show 0<1+h*(i:ℝ) by positivity),
        ne_of_gt (show 0<2+h*((i - 8 : ℕ) : ℝ) by positivity)]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private theorem upperFinite_cast (k : ℕ) :
    (upperFinite k:ℝ)=upperRows 32 k +
      h*q^32/((1-q)*(2+h*32)) := by
  unfold upperFinite upperRows h q
  push_cast
  ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private theorem lowerFinite_cast (i : ℕ) :
    (lowerFinite i:ℝ)=h*(∑ k∈Finset.Ico i 32,(upperFinite k:ℝ)/(1+h*k))+
    h^2*q^24/((1-q)^2*(1+h*32)*(2+h*24)) := by
  unfold lowerFinite h q
  push_cast
  rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem upperRows_small (N k : ℕ) (hN : 32≤ N) (hk : k<32) :
    upperRows N k≤(upperFinite k:ℝ) := by
  have h₀ := hh
  unfold upperRows
  rw [←Finset.sum_Ico_consecutive _ (show k-8≤32 by omega) hN]
  rw [upperFinite_cast,upperRows,mul_add]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ h*(∑ j∈Finset.Ico 32 N,q^j/(2+h*32)) := by
      apply mul_le_mul_of_nonneg_left _ hh.le
      apply Finset.sum_le_sum
      intro j hj
      have hJ : (32:ℝ)≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
      exact div_le_div_of_nonneg_left (pow_nonneg hq.le _) (by positivity)
        (by gcongr)
    _ ≤ h*((q^32/(1-q))/(2+h*32)) := by
      rw [←Finset.sum_div]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (geometric_block 32 N) (by positivity)) hh.le
    _ = _ := by rw [div_div,←mul_div_assoc]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem lowerRows_small (N i : ℕ) (hN : 32≤ N) (hi : i<16) :
    lowerRows N i≤(lowerFinite i:ℝ) := by
  have h₀ := hh
  unfold lowerRows
  rw [←Finset.sum_Ico_consecutive _ (show i≤32 by omega) hN,mul_add,lowerFinite_cast]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hh.le
    exact Finset.sum_le_sum (fun k hk=>div_le_div_of_nonneg_right
      (upperRows_small N k hN (Finset.mem_Ico.mp hk).2) (by positivity))
  · exact lowerRows_geometric N 32 (by decide)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem lowerRows_contractive (N i : ℕ) (hN : 32≤ N) :
    lowerRows N i≤(4/5:ℝ)*q^i := by
  have h₀ := hh
  have hq₀ := hq
  have hq' := sub_pos.mpr hq1
  by_cases hi : i<16
  · have hn : (lowerFinite i:ℝ)<(4/5:ℝ)*q^i := by
      unfold q
      have hn := lowerFinite_lt ⟨i,hi⟩
      change lowerFinite i < (4/5:ℚ)*ratio^i at hn
      have hcast : (lowerFinite i:ℝ)<(((4/5:ℚ)*ratio^i:ℚ):ℝ) := Rat.cast_lt.mpr hn
      simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat] using hcast
    exact (lowerRows_small N i hN hi).trans hn.le
  · have hI : 16 ≤ i := le_of_not_gt hi
    have hi8 : 8 ≤ i := (by decide : (8:ℕ)≤16).trans hI
    have h1 : (16:ℝ)≤ i := by exact_mod_cast hI
    have h2 : (8:ℝ)≤((i - 8 : ℕ) : ℝ) := by exact_mod_cast (show 8 ≤ i-8 by omega)
    have hcert : h^2/((1-q)^2*q^8*(1+h*16)*(2+h*8))<(4/5:ℝ) := by
      unfold h q
      have hc : ((step^2/((1-ratio)^2*ratio^8*(1+step*16)*(2+step*8)) : ℚ):ℝ)<((4/5:ℚ):ℝ) :=
        Rat.cast_lt.mpr lowerGeometric_lt
      push_cast at hc
      exact hc
    have hGe := lowerRows_geometric N i hi8
    refine hGe.trans ?_
    have he : q^i=q^(i-8)*q^8 := by rw [←pow_add,Nat.sub_add_cancel hi8]
    rw [he]
    calc
      _ = (h^2/((1-q)^2*q^8*(1+h*i)*(2+h*((i - 8 : ℕ) : ℝ))))*(q^(i-8)*q^8) := by
        field_simp [hq.ne']
      _ ≤ (h^2/((1-q)^2*q^8*(1+h*16)*(2+h*8)))*(q^(i-8)*q^8) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right hcert.le (by positivity)

end RootTwoDot.HinzColemanGridContraction

end

section
namespace RootTwoDot.HinzColemanFineContraction
open HinzColemanGridCertificate HinzColemanGridContraction
open scoped Classical BigOperators

set_option maxHeartbeats 850000 in
theorem six_cell_group (a N : ℕ) (F G : ℕ→ℝ)
    (hG : ∀ j,0≤G j) (hF : ∀ j∈Finset.Ico a N,F j≤G (j/6)) :
    (1/24:ℝ)*(∑ j∈Finset.Ico a N,F j)≤
       (1/4:ℝ)*(∑ j∈Finset.Ico (a/6) ((N+5)/6),G j) := by
  let A := Finset.Ico a N
  let B := Finset.Ico (a/6) ((N+5)/6)
  let E (k : ℕ) := (k/6,k % 6)
  have hE : Function.Injective E := by
    intro i j he
    have hh : i/6=j/6 := congrArg Prod.fst he
    have hm : i % 6=j % 6 := congrArg Prod.snd he
    omega
  have hSub : A.image E⊆B.product (Finset.range 6) := by
    intro v hv
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hv
    have hm := Finset.mem_Ico.mp hk
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_Ico.mpr ⟨Nat.div_le_div_right hm.1,by change k/6<(N+5)/6; omega⟩,
      Finset.mem_range.mpr (Nat.mod_lt _ (by decide))⟩
  have hL := Finset.sum_le_sum_of_injOn E hE.injOn hSub hF (fun z _ _=>hG z.1)
  refine (mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ)≤1/24)).trans_eq ?_
  change (1/24:ℝ)*(∑ z∈B ×ˢ Finset.range 6,G z.1)=_
  rw [Finset.sum_product B (Finset.range 6) (fun z : ℕ×ℕ=>G z.1)]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←Finset.mul_sum]
  ring

set_option maxHeartbeats 850000 in
noncomputable def fineUpper (N k : ℕ) : ℝ :=
  (1/24:ℝ)*∑ j∈Finset.Ico (k-48) N,q^(j/6)/(2+(j:ℝ)/24)

set_option maxHeartbeats 850000 in
noncomputable def fineLower (N i : ℕ) : ℝ :=
  (1/24:ℝ)*∑ k∈Finset.Ico i N,fineUpper N k/(1+(k:ℝ)/24)

set_option maxHeartbeats 850000 in
theorem fineUpper_nonneg (N k : ℕ) : 0≤fineUpper N k := by
  have hq : 0≤q := by norm_num [q,ratio]
  unfold fineUpper
  positivity

set_option maxHeartbeats 850000 in
theorem fineUpper_le_coarse (N k : ℕ) :
    fineUpper N k≤upperRows ((N+5)/6) (k/6) := by
  have hq : 0≤q := by norm_num [q,ratio]
  have he : (k-48)/6=k/6-8 := by omega
  have h := six_cell_group (k-48) N (fun j=>q^(j/6)/(2+(j:ℝ)/24))
    (fun j=>q^j/(2+h*j)) (fun j=>by unfold h step; positivity) (fun j _=>by
      apply div_le_div_of_nonneg_left (pow_nonneg hq _) (by unfold h step; positivity)
      have hJ : (((j/6:ℕ):ℝ)*6)≤(j:ℝ) := by exact_mod_cast Nat.div_mul_le_self j 6
      norm_num [h,step] at *
      linarith)
  rw [he] at h
  simpa only [fineUpper,upperRows,HinzColemanGridContraction.h,step,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h

set_option maxHeartbeats 850000 in
theorem fineLower_le_coarse (N i : ℕ) :
    fineLower N i≤lowerRows ((N+5)/6) (i/6) := by
  have hϕ (j : ℕ) : 0≤upperRows ((N+5)/6) j := by
    have hq : 0≤q := by norm_num [q,ratio]
    unfold upperRows h step
    positivity
  have h := six_cell_group i N (fun k=>fineUpper N k/(1+(k:ℝ)/24))
    (fun k=>upperRows ((N+5)/6) k/(1+h*k)) (fun k=>div_nonneg (hϕ k) (by unfold h step; positivity)) (fun k _=>by
      refine (div_le_div_of_nonneg_right (fineUpper_le_coarse N k) (by positivity)).trans ?_
      apply div_le_div_of_nonneg_left (hϕ _) (by unfold h step; positivity)
      have hK : (((k/6:ℕ):ℝ)*6)≤(k:ℝ) := by exact_mod_cast Nat.div_mul_le_self k 6
      norm_num [h,step] at *
      linarith)
  simpa only [fineLower,lowerRows,HinzColemanGridContraction.h,step,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h

set_option maxHeartbeats 850000 in
theorem fineLower_contractive (N i : ℕ) (hN : 192≤N) :
    fineLower N i≤(4/5:ℝ)*q^(i/6) :=
  (fineLower_le_coarse N i).trans (lowerRows_contractive _ _ (by omega))

end RootTwoDot.HinzColemanFineContraction

end

section
namespace RootTwoDot.HinzColemanProfile
open HinzColemanDirectWitness HinzColemanDirectCertificate
open HinzColemanFineContraction HinzColemanGridContraction HinzColemanGridCertificate
open scoped Classical BigOperators

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
noncomputable def tilt : ℝ := 101/100

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
private theorem tilt0 : 0<tilt := by norm_num [tilt]
set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
private theorem hh : 0<h := by norm_num [h,step]
set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
private theorem hq : 0<q := by norm_num [q,ratio]
set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
private theorem hq' : q<1 := by norm_num [q,ratio]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
noncomputable def lProfile (i : ℕ) : ℝ :=
  if i<tableSize then lReal i else 8*q^(i/6)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
noncomputable def uTail (j : ℕ) : ℝ :=
  tilt*8*h*q^(j-8)/((1-q)*(2+h*((j - 8 : ℕ):ℝ)))

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
noncomputable def uProfile (k : ℕ) : ℝ :=
  if k<tableSize then uReal k else uTail (k/6)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
theorem lProfile_upper (i : ℕ) : lProfile i≤8*q^(i/6) := by
  unfold lProfile
  split
  · rename_i hi
    have hr := lower_under_tail ⟨i,hi⟩
    change Lq i≤8*(5/6:ℚ)^(i/6) at hr
    have hh : (Lq i:ℝ)≤((8*(5/6:ℚ)^(i/6):ℚ):ℝ) := Rat.cast_le.mpr hr
    simpa only [Lq,lReal,q,ratio,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_pow,
      Rat.cast_div,Rat.cast_mul] using hh
  · rfl

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
private theorem geom_shift (N i : ℕ) (hi : 8 ≤ i) :
    (∑ k∈Finset.Ico i N,q^(k-8))≤ q^(i-8)/(1-q) := by
  have hh : ∀ n : ℕ,i+n-8=(i-8)+n := by omega
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [hh,pow_add,←Finset.mul_sum,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq.le _)
  rw [←tsum_geometric_of_lt_one hq.le hq']
  exact (summable_geometric_of_lt_one hq.le hq').sum_le_tsum _ (fun n _=>pow_nonneg hq.le _)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
theorem upperTail_bound (N k : ℕ) :
    tilt*(1/24)*(∑ j∈Finset.Ico (k-48) N,lProfile j/(2+(j:ℝ)/24)) ≤ uTail (k/6) := by
  have ht := tilt0
  have h1 : tilt*(1/24)*(∑ j∈Finset.Ico (k-48) N,lProfile j/(2+(j:ℝ)/24))≤
      tilt*8*fineUpper N k := by
    calc
      _ ≤ tilt*(1/24)*(∑ j∈Finset.Ico (k-48) N,(8*q^(j/6))/(2+(j:ℝ)/24)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro j hj
        exact div_le_div_of_nonneg_right (lProfile_upper j) (by positivity)
      _ = _ := by
        unfold fineUpper
        simp_rw [mul_div_assoc,←Finset.mul_sum]
        ring
  exact h1.trans ((mul_le_mul_of_nonneg_left
    ((fineUpper_le_coarse N k).trans (upperRows_geometric _ _)) (by positivity)).trans_eq (by
      unfold uTail; ring))

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
theorem lowerTail_bound (N a : ℕ) (ha : tableSize≤ a) :
    tilt*(1/24)*(∑ k∈Finset.Ico a N,uProfile k/(1+(k:ℝ)/24))≤
      tilt^2*8*h^2*q^(a/6-8)/((1-q)^2*(1+h*((a/6:ℕ):ℝ))*(2+h*((a/6-8 : ℕ):ℝ))) := by
  have ht := tilt0
  have hh0 := hh
  have hq0 := hq
  have hq1 := sub_pos.mpr hq'
  let I := a/6
  let B := (N+5)/6
  have hi8 : 8 ≤ I := by dsimp [I]; unfold tableSize at ha; omega
  let E := (1-q)*(1+h*(I:ℝ))*(2+h*((I - 8 : ℕ):ℝ))
  have hE : 0<E := by dsimp [E]; positivity
  have hF (k : ℕ) (hk : k∈Finset.Ico a N) :
      uProfile k/(1+(k:ℝ)/24) ≤ uTail (k/6)/(1+h*((k/6:ℕ):ℝ)) := by
    have hK := ha.trans (Finset.mem_Ico.mp hk).1
    rw [uProfile,ite_eq_right (not_lt.mpr hK)]
    apply div_le_div_of_nonneg_left (by unfold uTail; positivity) (by positivity)
    have hG : (((k/6:ℕ):ℝ)*6)≤(k:ℝ) := by exact_mod_cast Nat.div_mul_le_self k 6
    norm_num [h,step] at *
    linarith
  have h6 := six_cell_group a N (fun k=>uProfile k/(1+(k:ℝ)/24))
    (fun k=>uTail k/(1+h*k)) (fun k=>by unfold uTail; positivity) hF
  have h4 : tilt*((1/4:ℝ)*(∑ k∈Finset.Ico I B,uTail k/(1+h*k)))≤
      tilt*h*(∑ k∈Finset.Ico I B,tilt*8*h*q^(k-8)/E) := by
    rw [show (1/4:ℝ)=h by norm_num [h,step],←mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro k hk
    have hik := (Finset.mem_Ico.mp hk).1
    have h1 : (I:ℝ)≤ k := by exact_mod_cast hik
    have h2 : ((I - 8 : ℕ):ℝ)≤((k - 8 : ℕ):ℝ) := by exact_mod_cast Nat.sub_le_sub_right hik 8
    unfold uTail
    rw [div_div]
    apply div_le_div_of_nonneg_left (by positivity) hE
    dsimp [E]
    rw [mul_right_comm]
    gcongr
  refine ((by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h6 ht.le :
    _≤ tilt*((1/4:ℝ)*(∑ k∈Finset.Ico I B,uTail k/(1+h*k)))).trans h4).trans ?_
  calc
    _ = tilt*h*(tilt*8*h*((∑ k∈Finset.Ico I B,q^(k-8))/E)) := by
      rw [←Finset.sum_div,←Finset.mul_sum,mul_div_assoc]
    _ ≤ tilt*h*(tilt*8*h*((q^(I-8)/(1-q))/E)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (geom_shift B I hi8) hE.le)
          (by positivity)) (by positivity)
    _ = _ := by
      dsimp [E,I]
      field_simp [hq1.ne']


set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
theorem upperTailCost_real : uTail 56≤(upperTailCost:ℝ)/massScale := by
  have ht : (((101/100:ℚ)*8*(1/4)*(5/6)^48/((1-5/6)*(2+12)):ℚ):ℝ)≤
      (((upperTailCost:ℚ)/massScale:ℚ):ℝ) := Rat.cast_le.mpr upperTailCost_valid
  push_cast at ht
  norm_num [uTail,tilt,h,q,step,ratio] at ht ⊢
  exact ht

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
theorem lowerTailCost_real (N : ℕ) :
    tilt*(1/24)*(∑ k∈Finset.Ico tableSize N,uProfile k/(1+(k:ℝ)/24))≤
      (lowerTailCost:ℝ)/massScale := by
  refine (lowerTail_bound N tableSize le_rfl).trans ?_
  have ht : (((101/100:ℚ)^2*8*(1/4)^2*(5/6)^40/
      ((1-5/6)^2*(1+12)*(2+10)):ℚ):ℝ)≤
      (((lowerTailCost:ℚ)/massScale:ℚ):ℝ) := Rat.cast_le.mpr lowerTailCost_valid
  push_cast at ht
  norm_num [tilt,h,q,step,ratio,tableSize] at ht ⊢
  exact ht

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
theorem upperProfile_verified (N k : ℕ) (hN : tableSize≤ N) :
    seed k+(if k<tableSize then 1/100000 else 0)+tilt*(1/24)*(∑ j∈Finset.Ico (k-48) N,lProfile j/(2+(j:ℝ)/24)) ≤
      uProfile k := by
  by_cases hk : k<tableSize
  · rw [uProfile,ite_eq_left hk,ite_eq_left hk]
    have hT : k-48≤ tableSize := by omega
    rw [←Finset.sum_Ico_consecutive _ hT hN,mul_add]
    have hmain :
        (∑ j∈Finset.Ico (k-48) tableSize,lProfile j/(2+(j:ℝ)/24)) =
        ∑ j∈Finset.Ico (k-48) tableSize,lReal j/(2+(j:ℝ)/24) := by
      refine Finset.sum_congr rfl fun j hj=>?_
      rw [lProfile,ite_eq_left (Finset.mem_Ico.mp hj).2]
    rw [hmain]
    have htail := (upperTail_bound N 336).trans upperTailCost_real
    have hv := witness_upper_real ⟨k,hk⟩
    change tilt*(1/24)*(∑ j∈Finset.Ico tableSize N,lProfile j/(2+(j:ℝ)/24))≤_ at htail
    change seed k + 1 / 100000 + ↑upperTailCost / ↑massScale +
      (101/100:ℝ)*(1/24)*(∑ j∈Finset.Ico (k-48) tableSize,lReal j/(2+(j:ℝ)/24))
       ≤ uReal k at hv
    unfold tilt at htail ⊢
    linarith only [htail,hv]
  · rw [uProfile,ite_eq_right hk,ite_eq_right hk,seed,max_eq_left (by
      have hh : (48:ℝ)≤ k := by exact_mod_cast (show 48≤ k by unfold tableSize at hk; omega)
      linarith),zero_add,zero_add]
    exact upperTail_bound N k

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
theorem lowerProfile_verified (N i : ℕ) (hN : tableSize≤ N) :
    tilt*(1/24)*(∑ k∈Finset.Ico i N,uProfile k/(1+(k:ℝ)/24)) ≤ lProfile i := by
  by_cases hi : i<tableSize
  · rw [lProfile,ite_eq_left hi,←Finset.sum_Ico_consecutive _ hi.le hN,mul_add]
    have hmain :
        (∑ k∈Finset.Ico i tableSize,uProfile k/(1+(k:ℝ)/24)) =
        ∑ k∈Finset.Ico i tableSize,uReal k/(1+(k:ℝ)/24) := by
      refine Finset.sum_congr rfl fun j hj=>?_
      rw [uProfile,ite_eq_left (Finset.mem_Ico.mp hj).2]
    rw [hmain]
    have htail := lowerTailCost_real N
    have hv := witness_lower_real ⟨i,hi⟩
    change ↑lowerTailCost / ↑massScale +
      (101/100:ℝ)*(1/24)*(∑ k∈Finset.Ico i tableSize,uReal k/(1+(k:ℝ)/24))
      ≤ lReal i at hv
    unfold tilt at htail ⊢
    linarith only [htail,hv]
  · rw [lProfile,ite_eq_right hi]
    have hi' := le_of_not_gt hi
    refine (lowerTail_bound N i hi').trans ?_
    let a := i/6
    have ha : 48≤ a := by unfold tableSize at hi'; dsimp [a]; omega
    have ha8 : 8≤ a := (by decide : (8:ℕ)≤48).trans ha
    have ha1 : (48:ℝ)≤ a := by exact_mod_cast ha
    have ha2 : (40:ℝ)≤((a - 8 : ℕ):ℝ) := by exact_mod_cast (show 40≤ a-8 by omega)
    have hh0 := hh
    have hq0 := hq
    have ht := tilt0
    have hd := sub_pos.mpr hq'
    have he : q^a=q^(a-8)*q^8 := by rw [←pow_add,Nat.sub_add_cancel ha8]
    change tilt^2*8*h^2*q^(a-8)/((1-q)^2*(1+h*a)*(2+h*((a - 8 : ℕ):ℝ)))≤8*q^a
    apply (div_le_iff₀ (by positivity)).mpr
    rw [he]
    have hc : tilt^2*h^2≤ q^8*((1-q)^2*(1+h*(a:ℝ))*(2+h*((a - 8 : ℕ):ℝ))) := by
      have he : tilt^2*h^2≤ q^8*((1-q)^2*(1+h*48)*(2+h*40)) := by norm_num [tilt,h,q,step,ratio]
      refine he.trans ?_
      gcongr
    convert mul_le_mul_of_nonneg_left hc (show 0≤8*q^(a-8) by positivity) using 1 <;> ring

end RootTwoDot.HinzColemanProfile

end

section
namespace RootTwoDot.HinzColemanProfileFloor
open HinzColemanProfile HinzColemanDirectWitness HinzColemanDirectCertificate
open HinzColemanGridContraction HinzColemanGridCertificate
open scoped Classical BigOperators

set_option maxHeartbeats 700000 in
theorem grid_exp_floor (i : ℕ) : Real.exp (-(i:ℝ)/30)≤ q^(i/6) := by
  have hq : 0<q := by norm_num [q,ratio]
  have hh : -(1/5:ℝ)≤ Real.log q := by
    have he := Real.one_sub_inv_le_log_of_pos hq
    norm_num [q,ratio] at he ⊢
    exact he
  rw [←Real.rpow_natCast,Real.rpow_def_of_pos hq]
  apply Real.exp_le_exp.mpr
  have hi : (((i/6:ℕ):ℝ)*6)≤(i:ℝ) := by exact_mod_cast Nat.div_mul_le_self i 6
  have hL := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (i/6))
  linarith only [hi,hL]

set_option maxHeartbeats 700000 in
theorem lProfile_positive_floor (i : ℕ) :
    (1/100000:ℝ)*Real.exp (-(i:ℝ)/30)/(2+(i:ℝ)/24)≤ lProfile i := by
  have hden : 1≤2+(i:ℝ)/24 := by linarith [Nat.cast_nonneg (α:=ℝ) i]
  by_cases hi : i<tableSize
  · rw [lProfile,ite_eq_left hi]
    have h := witness_lower_real ⟨i,hi⟩
    have ht : 0≤(101/100:ℝ)*(1/24)*(∑ k∈Finset.Ico i tableSize,uReal k/(1+(k:ℝ)/24)) := by
      unfold uReal
      positivity
    have he : Real.exp (-(i:ℝ)/30)≤1 := Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) i])
    refine (div_le_self (by positivity) hden).trans ?_
    have hc : (1/100000:ℝ)≤(lowerTailCost:ℝ)/massScale := by norm_num [lowerTailCost,massScale]
    exact ((mul_le_mul_of_nonneg_left he (by norm_num)).trans_eq (mul_one _)).trans (hc.trans (by linarith))
  · rw [lProfile,ite_eq_right hi]
    refine (div_le_self (by positivity) hden).trans ?_
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1/100000:ℝ)≤8) (Real.exp_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (grid_exp_floor i) (by norm_num))

set_option maxHeartbeats 700000 in
theorem uProfile_positive_floor (i : ℕ) :
    (1/100000:ℝ)*Real.exp (-(i:ℝ)/30)/(2+(i:ℝ)/24)≤ uProfile i := by
  have hden : 1≤2+(i:ℝ)/24 := by linarith [Nat.cast_nonneg (α:=ℝ) i]
  by_cases hi : i<tableSize
  · rw [uProfile,ite_eq_left hi]
    have h := witness_upper_real ⟨i,hi⟩
    have ht : 0≤(101/100:ℝ)*(1/24)*(∑ j∈Finset.Ico (i-48) tableSize,lReal j/(2+(j:ℝ)/24)) := by
      unfold lReal
      positivity
    have hs : 0≤ seed i := le_max_left _ _
    have he : Real.exp (-(i:ℝ)/30)≤1 := Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) i])
    refine (div_le_self (by positivity) hden).trans ?_
    have hc : (1/100000:ℝ)≤(upperTailCost:ℝ)/massScale := by norm_num [upperTailCost,massScale]
    exact ((mul_le_mul_of_nonneg_left he (by norm_num)).trans_eq (mul_one _)).trans (hc.trans (by linarith))
  · rw [uProfile,ite_eq_right hi,uTail]
    have hq : (0:ℝ)≤ q := by norm_num [q,ratio]
    have hq1 : q≤1 := by norm_num [q,ratio]
    have hpow := pow_le_pow_of_le_one hq hq1 (Nat.sub_le (i/6) 8)
    have hi : ((((i/6-8 : ℕ):ℝ))*6)≤(i:ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right 6 (Nat.sub_le (i/6) 8)).trans (Nat.div_mul_le_self i 6)
    have hDen : (1-q)*(2+h*((i/6-8 : ℕ):ℝ))≤2+(i:ℝ)/24 := by
      norm_num [q,ratio,h,step]
      linarith
    have hPos : 0<(1-q)*(2+h*((i/6-8 : ℕ):ℝ)) := by
      norm_num [q,ratio,h,step]
      positivity
    have hp : (1/100000:ℝ)≤ tilt*8*h := by norm_num [tilt,h,step]
    exact (div_le_div_of_nonneg_left (by positivity) hPos hDen).trans
      (div_le_div_of_nonneg_right (mul_le_mul hp ((grid_exp_floor i).trans hpow)
        (Real.exp_nonneg _) (by positivity)) hPos.le)

end RootTwoDot.HinzColemanProfileFloor

end

section
namespace RootTwoDot.HinzColemanTailAbsorption
open HinzColemanProfile HinzColemanProfileFloor

set_option maxHeartbeats 380000 in
theorem exponential_tail_floor {H C ε : ℝ} (hH : 1≤H) (hC : 0≤C) (hε : 0<ε)
    (hK : 150*C≤ε*(1/100000)*H)
    (i : ℕ) (hi : (i:ℝ)≤24*H) :
    C*Real.exp (-H)≤ε*lProfile i ∧
    C*Real.exp (-H)≤ε*uProfile i := by
  have hH0 := zero_lt_one.trans_le hH
  let δ : ℝ := 1/100000
  have hδ : 0<δ := by norm_num [δ]
  have hExp : H^2/50≤Real.exp (H/5) := by
    have h := Real.pow_div_factorial_le_exp (H/5) (by positivity) 2
    norm_num at h
    nlinarith only [h]
  have hMaj : C*(2+H)≤ε*δ*Real.exp (H/5) := by
    calc
      _ ≤ C*(3*H) := mul_le_mul_of_nonneg_left (by linarith) hC
      _ ≤ ε*δ*(H^2/50) := by
        have he := mul_le_mul_of_nonneg_right hK (by positivity : 0≤H/50)
        dsimp only [δ] at *
        nlinarith only [he]
      _ ≤ _ := mul_le_mul_of_nonneg_left hExp (by positivity)
  have he : C*Real.exp (-H)≤ε*δ*Real.exp (-(4/5)*H)/(2+H) := by
    rw [show -H= -(4/5)*H-H/5 by ring,Real.exp_sub,←mul_div_assoc]
    apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_right hMaj (Real.exp_nonneg (-(4/5)*H))
    linarith only [h]
  have hf : C*Real.exp (-H)≤ε*(δ*Real.exp (-(i:ℝ)/30)/(2+(i:ℝ)/24)) := by
    refine he.trans ?_
    change ε*δ*Real.exp (-(4/5:ℝ)*H)/(2+H)≤_
    have hX : Real.exp (-(4/5:ℝ)*H)≤Real.exp (-(i:ℝ)/30) :=
      Real.exp_le_exp.mpr (by linarith only [hi])
    have hDen : 2+(i:ℝ)/24≤2+H := by linarith only [hi]
    have hD : 0<2+(i:ℝ)/24 := by positivity
    have hN : 0≤ε*δ*Real.exp (-(i:ℝ)/30) := by positivity
    calc
      _ ≤ (ε*δ)*Real.exp (-(i:ℝ)/30)/(2+H) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by positivity)) (by positivity)
      _ ≤ ε*δ*Real.exp (-(i:ℝ)/30)/(2+(i:ℝ)/24) := div_le_div_of_nonneg_left hN hD hDen
      _ = _ := by ring
  exact ⟨hf.trans (mul_le_mul_of_nonneg_left (lProfile_positive_floor i) hε.le),
         hf.trans (mul_le_mul_of_nonneg_left (uProfile_positive_floor i) hε.le)⟩

end RootTwoDot.HinzColemanTailAbsorption

end

import Conjectures.Cuts.Refute50dedb139308a54a51ea6c26.LaurentBound

section
namespace OeisA113258.ChainVerify
open PackedCompute BookCheck

def m0 : TimedBook := [(101,[(607,100)]),(103,[(619,100)]),(107,[(643,100)]),(109,[(1091,100)]),(113,[(227,100),(1583,100)]),(127,[(509,100)]),(131,[(263,100)]),(137,[(823,100)]),(139,[(557,100)]),(149,[(1193,100)]),(151,[(907,150)]),(157,[(1571,150)]),(163,[(653,150)]),(167,[(2339,150),(5011,100)]),(173,[(347,150),(1039,100)]),(179,[(359,150)]),(181,[(1087,150)]),(191,[(383,150),(2293,100)]),(193,[(773,150),(1931,100)]),(197,[(3547,150)]),(199,[(797,150)]),(211,[(2111,200),(4643,150)]),(223,[(2677,200)]),(227,[(5449,200)]),(229,[(2749,200)]),(233,[(467,200),(1399,100)]),(239,[(479,200)]),(241,[(1447,239)]),(251,[(503,239),(4519,200)]),(257,[(1543,239)]),(263,[(1579,239)]),(269,[(2153,239),(3229,150)]),(271,[(1627,239),(2711,239)]),(277,[(1109,272)]),(281,[(563,272),(3373,150)]),(283,[(1699,272)]),(293,[(587,272),(1759,239)]),(307,[(1229,301),(5527,100)]),(311,[(1867,301),(3733,200)]),(313,[(1879,301)])]
def m1 : TimedBook := [(317,[(8243,301)]),(331,[(1987,327),(5297,100)]),(337,[(3371,327),(5393,200)]),(347,[(2083,327),(2777,239)]),(349,[(3491,327),(8377,327)]),(353,[(4943,351),(14827,272)]),(359,[(719,351),(10771,200)]),(367,[(2203,351)]),(373,[(1493,351)]),(379,[(4549,373)]),(383,[(4597,373)]),(389,[(9337,373)]),(397,[(2383,394),(6353,351)]),(401,[(3209,394)]),(409,[(1637,394),(4091,272)]),(419,[(839,414),(5867,351)]),(421,[(4211,414)]),(431,[(863,414),(3449,414)]),(433,[(1733,414),(5197,394)]),(439,[(4391,433),(13171,414)]),(443,[(887,433),(2659,301)]),(449,[(3593,433),(6287,373)]),(457,[(13711,451),(16453,373)]),(461,[(2767,451),(9221,351)]),(463,[(5557,451),(11113,373)]),(467,[(2803,451)]),(479,[(3833,468),(5749,373)]),(487,[(1949,485),(4871,150)]),(491,[(983,485)]),(499,[(1997,485),(10979,327)]),(503,[(3019,501)]),(509,[(1019,501),(4073,394)]),(521,[(16673,516)]),(523,[(5231,516)]),(541,[(9739,531)]),(547,[(5471,546)]),(557,[(3343,546),(4457,485)]),(563,[(7883,560),(11261,150)]),(569,[(6829,560),(10243,546)]),(571,[(5711,560),(9137,150)])]
def m2 : TimedBook := [(577,[(2309,574),(3463,373)]),(587,[(8219,574)]),(593,[(1187,587)]),(599,[(4793,587)]),(601,[(3607,600),(6011,451)]),(607,[(3643,600),(18211,485)]),(613,[(6131,600)]),(617,[(4937,613),(23447,560)]),(619,[(2477,613)]),(631,[(6311,626)]),(641,[(1283,638),(3847,516)]),(643,[(7717,638),(10289,150)]),(647,[(9059,638),(12941,546)]),(653,[(1307,650),(3919,516)]),(659,[(1319,650),(5273,638)]),(661,[(3967,650),(7933,239)]),(673,[(2693,662),(24229,574)]),(677,[(5417,674),(9479,560)]),(683,[(1367,674),(4099,546)]),(691,[(6911,685),(8293,200)]),(701,[(12619,696),(21031,100)]),(709,[(2837,707),(12763,272)]),(719,[(1439,718)]),(727,[(2909,718),(4363,516)]),(733,[(7331,729),(16127,327)]),(739,[(2957,729),(17737,200)]),(743,[(1487,739),(19319,516)]),(751,[(4507,749)]),(757,[(12113,749)]),(761,[(1523,759),(4567,200)]),(769,[(7691,759)]),(773,[(4639,769),(9277,100),(15461,451)]),(787,[(4723,779)]),(797,[(4783,789),(11159,546)]),(809,[(1619,799)]),(811,[(8111,809),(9733,739)]),(821,[(6569,818),(14779,100)]),(823,[(8231,818),(19753,433)]),(827,[(11579,818),(14887,809)]),(829,[(8291,827),(9949,587)])]
def m3 : TimedBook := [(839,[(10069,836),(25171,809)]),(853,[(3413,845)]),(857,[(6857,854)]),(859,[(18899,854),(25771,301)]),(863,[(5179,854),(10357,818)]),(877,[(14033,872)]),(881,[(15859,872),(22907,818)]),(883,[(3533,881)]),(887,[(5323,881)]),(907,[(5443,906),(27211,301)]),(911,[(1823,906),(23687,150)]),(919,[(3677,914),(20219,351)]),(929,[(7433,922),(11149,696)]),(937,[(5623,930),(9371,872)]),(941,[(5647,938),(7529,239)]),(947,[(5683,946)]),(953,[(1907,946),(11437,718)]),(967,[(15473,962),(23209,779)]),(971,[(5827,970),(19421,638)]),(977,[(7817,970),(13679,100)]),(983,[(13763,978)]),(991,[(17839,986),(21803,818)]),(997,[(3989,994),(23929,239)]),(1009,[(10091,1002)]),(1013,[(2027,1009)]),(1019,[(2039,1016),(32609,930)]),(1021,[(10211,1016),(12253,100)]),(1031,[(2063,1030)]),(1033,[(4133,1030),(6199,946)]),(1039,[(4157,1037)]),(1049,[(2099,1044)]),(1051,[(12613,1044),(18919,485)]),(1061,[(6367,1058),(21221,574)]),(1063,[(4253,1058)]),(1069,[(10691,1065),(12829,516)]),(1087,[(4349,1086),(17393,468)]),(1091,[(6547,1086)]),(1093,[(4373,1086),(17489,946)]),(1097,[(15359,1093),(32911,749)]),(1103,[(2207,1100),(6619,587)])]
def m4 : TimedBook := [(1109,[(13309,1107)]),(1117,[(6703,1114)]),(1123,[(4493,1121),(13477,531)]),(1129,[(4517,1128)]),(1151,[(6907,1148),(9209,516)]),(1153,[(25367,1148),(27673,200)]),(1163,[(37217,1160),(48847,1016)]),(1171,[(7027,1166),(25763,994)]),(1181,[(14173,1178)]),(1187,[(9497,1184),(16619,150)]),(1193,[(7159,1190),(16703,1023)]),(1201,[(7207,1196),(12011,872)]),(1213,[(14557,1208)]),(1217,[(29209,1214)]),(1223,[(2447,1220),(17123,1196)]),(1229,[(2459,1226)]),(1231,[(19697,1226)]),(1237,[(19793,1232),(44533,239)]),(1249,[(12491,1244),(22483,759)]),(1259,[(17627,1256)]),(1277,[(25541,1274)]),(1279,[(12791,1274),(15349,200)]),(1283,[(7699,1280)]),(1289,[(2579,1286),(10313,1079)]),(1291,[(12911,1286),(15493,501)]),(1297,[(5189,1292),(20753,685)])]
def masterBook : TimedBook := m0 ++ m1 ++ m2 ++ m3 ++ m4

def bookModulusTimed (tb : TimedBook) : Nat :=
  listProdAcc 1 (tb.flatMap fun e => e.2.map Prod.fst)

theorem bookModulusTimed_eq (tb : TimedBook) : bookModulusTimed tb = bookModulus (toBook tb) := by
  simp [bookModulusTimed, bookModulus, toBook, List.flatMap_map]

def runSeg : TimedBook → Nat → State → List Nat → Option (TimedBook × Nat × State)
  | tb, n0, s, [] => some (tb, n0, s)
  | tb, n0, s, k :: ks =>
    match pruneBook tb n0 with
    | [] => none
    | e :: es =>
      let tb' := e :: es
      match bookModulusTimed tb' with
      | 0 => none
      | m + 1 =>
        match reduceStateStrict (m + 1) s with
        | (f0, xs0) =>
          match runRowsTimed tb' (m + 1) k n0 (f0, xs0) with
          | none => none
          | some s' => runSeg tb' (Nat.add n0 k) s' ks

def SegInv (tb : TimedBook) (n0 : Nat) (s : State) : Prop :=
  100 ≤ n0 ∧
  Chain1300.Prefix n0 (bookModulus (toBook tb)) s ∧
  validBookNoMod (toBook tb) = true ∧
  (∀ p : ℕ, p.Prime → n0 + 1 ≤ p → p < 1300 → p ∈ (toBook tb).map Prod.fst)

theorem runSeg_sound {tb tb' : TimedBook} {n0 n0' : Nat} {s s' : State} {ks : List Nat}
    (hinv : SegInv tb n0 s)
    (hrun : runSeg tb n0 s ks = some (tb', n0', s')) :
    SegInv tb' n0' s' := by
  induction ks generalizing tb n0 s with
  | nil =>
    simp only [runSeg, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl, rfl⟩ := hrun
    exact hinv
  | cons k ks ih =>
    obtain ⟨hn, hpref, hval, hcov⟩ := hinv
    simp only [runSeg] at hrun
    cases hpr : pruneBook tb n0 with
    | nil => rw [hpr] at hrun; cases hrun
    | cons e es =>
      rw [hpr] at hrun
      dsimp only at hrun
      set tb1 : TimedBook := e :: es
      have htb_eq : tb1 = pruneBook tb n0 := hpr.symm
      cases hm : bookModulusTimed tb1 with
      | zero => rw [hm] at hrun; cases hrun
      | succ m =>
        rw [hm] at hrun
        dsimp only at hrun
        have hm_eq : m + 1 = bookModulus (toBook tb1) := by rw [← hm, bookModulusTimed_eq]
        have hd : m + 1 ∣ bookModulus (toBook tb) := by
          rw [hm_eq, htb_eq]; exact bookModulus_prune_dvd n0 hval
        have hst : reduceStateStrict (m + 1) s = state (m + 1) n0 := by
          rw [reduceStateStrict_eq, ← hpref.1, reduceState_correct hd]
        simp only [Prod.mk.eta] at hrun
        cases hrr : runRowsTimed tb1 (m + 1) k n0 (reduceStateStrict (m + 1) s) with
        | none => rw [hrr] at hrun; cases hrun
        | some s1 =>
          rw [hrr] at hrun
          rw [hst, runRowsTimed_eq] at hrr
          have hvalb : validBookNoMod (toBook tb1) = true := by
            rw [htb_eq]; exact validBookNoMod_prune n0 hval
          have hcovb : ∀ p : ℕ, p.Prime → n0 + 1 ≤ p → p < 1300 → p ∈ (toBook tb1).map Prod.fst :=
            fun p hp hlo hhi => by rw [htb_eq]; exact mem_prune_keys (hcov p hp hlo hhi) hlo
          obtain ⟨hst', hwit⟩ := runRows_sound (toBook tb1) (m + 1)
            (hm_eq ▸ validBook_of_noMod hvalb) k n0 s1 hrr
          have hpref' : Chain1300.Prefix (n0 + k) (bookModulus (toBook tb1)) s1 := by
            rw [← hm_eq]
            refine ⟨hst', fun j p h9 hj hp hjp h6 h3 => ?_⟩
            by_cases hprev : j ≤ n0
            · exact hpref.2 j p h9 hprev hp hjp h6 h3
            · have hp13 : p < 1300 := h3.resolve_right (by omega)
              exact hwit j p (by omega) hj h9 hjp (hcovb p hp (by omega) hp13)
          exact ih ⟨by omega, hpref', hvalb, fun p hp hlo hhi => hcovb p hp (by omega) hhi⟩ hrun

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem validMaster : validBookNoMod (toBook masterBook) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem keysMaster : (toBook masterBook).map Prod.fst = gcdPrimeKeys 101 1300 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg0 :
    {r : State // advance (bookModulusTimed masterBook) 100 0 (1 % (bookModulusTimed masterBook), []) = r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg1 : {r : TimedBook × Nat × State // runSeg masterBook 100 seg0.val [50] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg2 : {r : TimedBook × Nat × State // runSeg seg1.val.1 seg1.val.2.1 seg1.val.2.2 [50] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg3 : {r : TimedBook × Nat × State // runSeg seg2.val.1 seg2.val.2.1 seg2.val.2.2 [39] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg4 : {r : TimedBook × Nat × State // runSeg seg3.val.1 seg3.val.2.1 seg3.val.2.2 [33] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg5 : {r : TimedBook × Nat × State // runSeg seg4.val.1 seg4.val.2.1 seg4.val.2.2 [29] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg6 : {r : TimedBook × Nat × State // runSeg seg5.val.1 seg5.val.2.1 seg5.val.2.2 [26] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg7 : {r : TimedBook × Nat × State // runSeg seg6.val.1 seg6.val.2.1 seg6.val.2.2 [24, 22] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg8 : {r : TimedBook × Nat × State // runSeg seg7.val.1 seg7.val.2.1 seg7.val.2.2 [21, 20] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg9 : {r : TimedBook × Nat × State // runSeg seg8.val.1 seg8.val.2.1 seg8.val.2.2 [19, 18] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg10 : {r : TimedBook × Nat × State // runSeg seg9.val.1 seg9.val.2.1 seg9.val.2.2 [17, 17] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg11 : {r : TimedBook × Nat × State // runSeg seg10.val.1 seg10.val.2.1 seg10.val.2.2 [16, 15] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg12 : {r : TimedBook × Nat × State // runSeg seg11.val.1 seg11.val.2.1 seg11.val.2.2 [15, 15] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg13 : {r : TimedBook × Nat × State // runSeg seg12.val.1 seg12.val.2.1 seg12.val.2.2 [14, 14] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg14 : {r : TimedBook × Nat × State // runSeg seg13.val.1 seg13.val.2.1 seg13.val.2.2 [13, 13, 13] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg15 : {r : TimedBook × Nat × State // runSeg seg14.val.1 seg14.val.2.1 seg14.val.2.2 [13, 12, 12] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg16 : {r : TimedBook × Nat × State // runSeg seg15.val.1 seg15.val.2.1 seg15.val.2.2 [12, 12, 11] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg17 : {r : TimedBook × Nat × State // runSeg seg16.val.1 seg16.val.2.1 seg16.val.2.2 [11, 11, 11] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg18 : {r : TimedBook × Nat × State // runSeg seg17.val.1 seg17.val.2.1 seg17.val.2.2 [11, 10, 10, 10] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg19 : {r : TimedBook × Nat × State // runSeg seg18.val.1 seg18.val.2.1 seg18.val.2.2 [10, 10, 10, 10] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg20 : {r : TimedBook × Nat × State // runSeg seg19.val.1 seg19.val.2.1 seg19.val.2.2 [10, 9, 9, 9] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg21 : {r : TimedBook × Nat × State // runSeg seg20.val.1 seg20.val.2.1 seg20.val.2.2 [9, 9, 9, 9] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg22 : {r : TimedBook × Nat × State // runSeg seg21.val.1 seg21.val.2.1 seg21.val.2.2 [9, 9, 8, 8] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg23 : {r : TimedBook × Nat × State // runSeg seg22.val.1 seg22.val.2.1 seg22.val.2.2 [8, 8, 8, 8] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg24 : {r : TimedBook × Nat × State // runSeg seg23.val.1 seg23.val.2.1 seg23.val.2.2 [8, 8, 8, 8] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg25 : {r : TimedBook × Nat × State // runSeg seg24.val.1 seg24.val.2.1 seg24.val.2.2 [8, 8, 8, 8, 7] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg26 : {r : TimedBook × Nat × State // runSeg seg25.val.1 seg25.val.2.1 seg25.val.2.2 [7, 7, 7, 7, 7] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg27 : {r : TimedBook × Nat × State // runSeg seg26.val.1 seg26.val.2.1 seg26.val.2.2 [7, 7, 7, 7, 7] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg28 : {r : TimedBook × Nat × State // runSeg seg27.val.1 seg27.val.2.1 seg27.val.2.2 [7, 7, 7, 7, 7] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg29 : {r : TimedBook × Nat × State // runSeg seg28.val.1 seg28.val.2.1 seg28.val.2.2 [7, 7, 7, 7, 6] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg30 : {r : TimedBook × Nat × State // runSeg seg29.val.1 seg29.val.2.1 seg29.val.2.2 [6, 6, 6, 6, 6] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg31 : {r : TimedBook × Nat × State // runSeg seg30.val.1 seg30.val.2.1 seg30.val.2.2 [6, 6, 6, 6, 6] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg32 : {r : TimedBook × Nat × State // runSeg seg31.val.1 seg31.val.2.1 seg31.val.2.2 [6, 6, 6, 6, 6] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg33 : {r : TimedBook × Nat × State // runSeg seg32.val.1 seg32.val.2.1 seg32.val.2.2 [6, 6, 6, 6, 6] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg34 : {r : TimedBook × Nat × State // runSeg seg33.val.1 seg33.val.2.1 seg33.val.2.2 [6, 6, 6, 6, 7] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

private theorem inv0_aux {m : Nat} {s : State} (hm : m = bookModulus (toBook masterBook))
    (hs : advance m 100 0 (1 % m, []) = s) : SegInv masterBook 100 s := by
  subst hm
  have ha := advance_eq (bookModulus (toBook masterBook)) 100 0
  change advance _ 100 0 (1 % _, []) = _ at ha
  rw [Nat.zero_add] at ha
  refine ⟨le_refl 100, ⟨ha.symm.trans hs, fun k p h9 h100 hp hkp h6 _ =>
    Interval9To100.certificates_up_to_100 k p h9 h100 hp hkp h6⟩, validMaster, fun p hp hlo hhi => ?_⟩
  rw [keysMaster, gcdPrimeKeys_eq, mem_primeKeys]
  exact ⟨hlo, hhi, hp⟩

theorem inv0 : SegInv masterBook 100 seg0.val :=
  inv0_aux (bookModulusTimed_eq masterBook) seg0.property

theorem inv_all : SegInv seg34.val.1 seg34.val.2.1 seg34.val.2.2 := by
  have h := inv0
  have h := runSeg_sound h seg1.property
  have h := runSeg_sound h seg2.property
  have h := runSeg_sound h seg3.property
  have h := runSeg_sound h seg4.property
  have h := runSeg_sound h seg5.property
  have h := runSeg_sound h seg6.property
  have h := runSeg_sound h seg7.property
  have h := runSeg_sound h seg8.property
  have h := runSeg_sound h seg9.property
  have h := runSeg_sound h seg10.property
  have h := runSeg_sound h seg11.property
  have h := runSeg_sound h seg12.property
  have h := runSeg_sound h seg13.property
  have h := runSeg_sound h seg14.property
  have h := runSeg_sound h seg15.property
  have h := runSeg_sound h seg16.property
  have h := runSeg_sound h seg17.property
  have h := runSeg_sound h seg18.property
  have h := runSeg_sound h seg19.property
  have h := runSeg_sound h seg20.property
  have h := runSeg_sound h seg21.property
  have h := runSeg_sound h seg22.property
  have h := runSeg_sound h seg23.property
  have h := runSeg_sound h seg24.property
  have h := runSeg_sound h seg25.property
  have h := runSeg_sound h seg26.property
  have h := runSeg_sound h seg27.property
  have h := runSeg_sound h seg28.property
  have h := runSeg_sound h seg29.property
  have h := runSeg_sound h seg30.property
  have h := runSeg_sound h seg31.property
  have h := runSeg_sound h seg32.property
  have h := runSeg_sound h seg33.property
  exact runSeg_sound h seg34.property

theorem seg_end_n : seg34.val.2.1 = 1299 := rfl

theorem exists_prefix1300 : ∃ m s', Chain1300.Prefix 1299 m s' :=
  ⟨bookModulus (toBook seg34.val.1), seg34.val.2.2,
    Eq.mp (congrArg (fun n => Chain1300.Prefix n (bookModulus (toBook seg34.val.1)) seg34.val.2.2) seg_end_n) inv_all.2.1⟩

end OeisA113258.ChainVerify
end

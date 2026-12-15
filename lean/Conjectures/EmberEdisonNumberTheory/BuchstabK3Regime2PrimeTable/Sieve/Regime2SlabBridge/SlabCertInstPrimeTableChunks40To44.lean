import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTableChecks

namespace BuchstabSwitching.SieveInst.PrimeTable

def chunk40Part0 : List ℕ := [
  21391, 21397, 21401, 21407, 21419, 21433, 21467, 21481, 21487
]

private lemma chunk40Part0_ok :
    checkPrimesLoop 21383 chunk40Part0 = (true, 21487) := by decide

def chunk40Part1 : List ℕ := [
  21491, 21493, 21499, 21503, 21517, 21521, 21523, 21529, 21557, 21559, 21563, 21569,
  21577, 21587, 21589
]

private lemma chunk40Part1_ok :
    checkPrimesLoop 21487 chunk40Part1 = (true, 21589) := by decide

def chunk40Part2 : List ℕ := [
  21599, 21601, 21611, 21613, 21617, 21647, 21649, 21661, 21673, 21683, 21701, 21713,
  21727, 21737, 21739
]

private lemma chunk40Part2_ok :
    checkPrimesLoop 21589 chunk40Part2 = (true, 21739) := by decide

def chunk40Part3 : List ℕ := [
  21751, 21757, 21767, 21773, 21787, 21799, 21803, 21817, 21821, 21839, 21841, 21851,
  21859, 21863, 21871
]

private lemma chunk40Part3_ok :
    checkPrimesLoop 21739 chunk40Part3 = (true, 21871) := by decide

def chunk40Part4 : List ℕ := [
  21881
]

private lemma chunk40Part4_ok :
    checkPrimesLoop 21871 chunk40Part4 = (true, 21881) := by decide

def chunk40Part5 : List ℕ := [
  21893, 21911, 21929, 21937, 21943
]

private lemma chunk40Part5_ok :
    checkPrimesLoop 21881 chunk40Part5 = (true, 21943) := by decide

def chunk40 : List ℕ :=
  chunk40Part0 ++ chunk40Part1 ++ chunk40Part2 ++ chunk40Part3 ++ chunk40Part4 ++ chunk40Part5

private lemma chunk40_ok :
    checkPrimesLoop 21383 chunk40 = (true, 21943) := by
  unfold chunk40
  exact checkPrimesLoop_append_ok (xs := chunk40Part0 ++ chunk40Part1 ++ chunk40Part2 ++ chunk40Part3 ++ chunk40Part4) (ys := chunk40Part5)
      (checkPrimesLoop_append_ok (xs := chunk40Part0 ++ chunk40Part1 ++ chunk40Part2 ++ chunk40Part3) (ys := chunk40Part4)
      (checkPrimesLoop_append_ok (xs := chunk40Part0 ++ chunk40Part1 ++ chunk40Part2) (ys := chunk40Part3)
      (checkPrimesLoop_append_ok (xs := chunk40Part0 ++ chunk40Part1) (ys := chunk40Part2)
      (checkPrimesLoop_append_ok (xs := chunk40Part0) (ys := chunk40Part1)
      (chunk40Part0_ok) chunk40Part1_ok) chunk40Part2_ok) chunk40Part3_ok) chunk40Part4_ok) chunk40Part5_ok

def chunk41Part0 : List ℕ := [
  21961, 21977, 21991, 21997, 22003, 22013, 22027, 22031, 22037, 22039, 22051, 22063,
  22067, 22073, 22079
]

private lemma chunk41Part0_ok :
    checkPrimesLoop 21943 chunk41Part0 = (true, 22079) := by decide

def chunk41Part1 : List ℕ := [
  22091, 22093, 22109, 22111, 22123, 22129, 22133, 22147, 22153, 22157, 22159, 22171,
  22189, 22193, 22229
]

private lemma chunk41Part1_ok :
    checkPrimesLoop 22079 chunk41Part1 = (true, 22229) := by decide

def chunk41Part2 : List ℕ := [
  22247, 22259, 22271, 22273, 22277, 22279, 22283, 22291, 22303, 22307, 22343
]

private lemma chunk41Part2_ok :
    checkPrimesLoop 22229 chunk41Part2 = (true, 22343) := by decide

def chunk41Part3 : List ℕ := [
  22349, 22367, 22369, 22381, 22391, 22397, 22409, 22433, 22441, 22447, 22453, 22469,
  22481, 22483, 22501
]

private lemma chunk41Part3_ok :
    checkPrimesLoop 22343 chunk41Part3 = (true, 22501) := by decide

def chunk41Part4 : List ℕ := [
  22511, 22531, 22541, 22543
]

private lemma chunk41Part4_ok :
    checkPrimesLoop 22501 chunk41Part4 = (true, 22543) := by decide

def chunk41 : List ℕ :=
  chunk41Part0 ++ chunk41Part1 ++ chunk41Part2 ++ chunk41Part3 ++ chunk41Part4

private lemma chunk41_ok :
    checkPrimesLoop 21943 chunk41 = (true, 22543) := by
  unfold chunk41
  exact checkPrimesLoop_append_ok (xs := chunk41Part0 ++ chunk41Part1 ++ chunk41Part2 ++ chunk41Part3) (ys := chunk41Part4)
      (checkPrimesLoop_append_ok (xs := chunk41Part0 ++ chunk41Part1 ++ chunk41Part2) (ys := chunk41Part3)
      (checkPrimesLoop_append_ok (xs := chunk41Part0 ++ chunk41Part1) (ys := chunk41Part2)
      (checkPrimesLoop_append_ok (xs := chunk41Part0) (ys := chunk41Part1)
      (chunk41Part0_ok) chunk41Part1_ok) chunk41Part2_ok) chunk41Part3_ok) chunk41Part4_ok

def chunk42Part0 : List ℕ := [
  22549, 22567, 22571, 22573, 22613, 22619, 22621, 22637, 22639, 22643, 22651, 22669,
  22679, 22691, 22697
]

private lemma chunk42Part0_ok :
    checkPrimesLoop 22543 chunk42Part0 = (true, 22697) := by decide

def chunk42Part1 : List ℕ := [
  22699, 22709, 22717, 22721, 22727, 22739, 22741, 22751, 22769, 22777, 22783, 22787
]

private lemma chunk42Part1_ok :
    checkPrimesLoop 22697 chunk42Part1 = (true, 22787) := by decide

def chunk42Part2 : List ℕ := [
  22807, 22811, 22817, 22853, 22859, 22861, 22871, 22877, 22901, 22907, 22921, 22937,
  22943, 22961, 22963
]

private lemma chunk42Part2_ok :
    checkPrimesLoop 22787 chunk42Part2 = (true, 22963) := by decide

def chunk42Part3 : List ℕ := [
  22973, 22993, 23003, 23011, 23017, 23021, 23027, 23029, 23039, 23041, 23053, 23057,
  23059, 23063, 23071
]

private lemma chunk42Part3_ok :
    checkPrimesLoop 22963 chunk42Part3 = (true, 23071) := by decide

def chunk42Part4 : List ℕ := [
  23081, 23087, 23099
]

private lemma chunk42Part4_ok :
    checkPrimesLoop 23071 chunk42Part4 = (true, 23099) := by decide

def chunk42 : List ℕ :=
  chunk42Part0 ++ chunk42Part1 ++ chunk42Part2 ++ chunk42Part3 ++ chunk42Part4

private lemma chunk42_ok :
    checkPrimesLoop 22543 chunk42 = (true, 23099) := by
  unfold chunk42
  exact checkPrimesLoop_append_ok (xs := chunk42Part0 ++ chunk42Part1 ++ chunk42Part2 ++ chunk42Part3) (ys := chunk42Part4)
      (checkPrimesLoop_append_ok (xs := chunk42Part0 ++ chunk42Part1 ++ chunk42Part2) (ys := chunk42Part3)
      (checkPrimesLoop_append_ok (xs := chunk42Part0 ++ chunk42Part1) (ys := chunk42Part2)
      (checkPrimesLoop_append_ok (xs := chunk42Part0) (ys := chunk42Part1)
      (chunk42Part0_ok) chunk42Part1_ok) chunk42Part2_ok) chunk42Part3_ok) chunk42Part4_ok

def chunk43Part0 : List ℕ := [
  23117, 23131, 23143, 23159, 23167, 23173, 23189, 23197, 23201, 23203, 23209, 23227,
  23251
]

private lemma chunk43Part0_ok :
    checkPrimesLoop 23099 chunk43Part0 = (true, 23251) := by decide

def chunk43Part1 : List ℕ := [
  23269, 23279, 23291, 23293, 23297, 23311, 23321, 23327, 23333, 23339, 23357, 23369,
  23371, 23399, 23417
]

private lemma chunk43Part1_ok :
    checkPrimesLoop 23251 chunk43Part1 = (true, 23417) := by decide

def chunk43Part2 : List ℕ := [
  23431, 23447, 23459, 23473, 23497, 23509, 23531, 23537, 23539, 23549, 23557, 23561,
  23563, 23567, 23581
]

private lemma chunk43Part2_ok :
    checkPrimesLoop 23417 chunk43Part2 = (true, 23581) := by decide

def chunk43Part3 : List ℕ := [
  23593, 23599, 23603, 23609, 23623, 23627, 23629, 23633, 23663, 23669, 23671, 23677,
  23687, 23689, 23719
]

private lemma chunk43Part3_ok :
    checkPrimesLoop 23581 chunk43Part3 = (true, 23719) := by decide

def chunk43Part4 : List ℕ := [
  23741
]

private lemma chunk43Part4_ok :
    checkPrimesLoop 23719 chunk43Part4 = (true, 23741) := by decide

def chunk43Part5 : List ℕ := [
  23743
]

private lemma chunk43Part5_ok :
    checkPrimesLoop 23741 chunk43Part5 = (true, 23743) := by decide

def chunk43 : List ℕ :=
  chunk43Part0 ++ chunk43Part1 ++ chunk43Part2 ++ chunk43Part3 ++ chunk43Part4 ++ chunk43Part5

private lemma chunk43_ok :
    checkPrimesLoop 23099 chunk43 = (true, 23743) := by
  unfold chunk43
  exact checkPrimesLoop_append_ok (xs := chunk43Part0 ++ chunk43Part1 ++ chunk43Part2 ++ chunk43Part3 ++ chunk43Part4) (ys := chunk43Part5)
      (checkPrimesLoop_append_ok (xs := chunk43Part0 ++ chunk43Part1 ++ chunk43Part2 ++ chunk43Part3) (ys := chunk43Part4)
      (checkPrimesLoop_append_ok (xs := chunk43Part0 ++ chunk43Part1 ++ chunk43Part2) (ys := chunk43Part3)
      (checkPrimesLoop_append_ok (xs := chunk43Part0 ++ chunk43Part1) (ys := chunk43Part2)
      (checkPrimesLoop_append_ok (xs := chunk43Part0) (ys := chunk43Part1)
      (chunk43Part0_ok) chunk43Part1_ok) chunk43Part2_ok) chunk43Part3_ok) chunk43Part4_ok) chunk43Part5_ok

def chunk44Part0 : List ℕ := [
  23747, 23753, 23761, 23767, 23773, 23789, 23801, 23813, 23819, 23827, 23831, 23833,
  23857, 23869, 23873
]

private lemma chunk44Part0_ok :
    checkPrimesLoop 23743 chunk44Part0 = (true, 23873) := by decide

def chunk44Part1 : List ℕ := [
  23879, 23887, 23893, 23899, 23909, 23911, 23917, 23929, 23957, 23971, 23977, 23981,
  23993, 24001, 24007
]

private lemma chunk44Part1_ok :
    checkPrimesLoop 23873 chunk44Part1 = (true, 24007) := by decide

def chunk44Part2 : List ℕ := [
  24019, 24023, 24029, 24043, 24049, 24061, 24071, 24077, 24083, 24091, 24097, 24103,
  24107, 24109, 24113
]

private lemma chunk44Part2_ok :
    checkPrimesLoop 24007 chunk44Part2 = (true, 24113) := by decide

def chunk44Part3 : List ℕ := [
  24121, 24133, 24137, 24151, 24169, 24179, 24181, 24197, 24203, 24223, 24229, 24239,
  24247, 24251, 24281
]

private lemma chunk44Part3_ok :
    checkPrimesLoop 24113 chunk44Part3 = (true, 24281) := by decide

def chunk44 : List ℕ :=
  chunk44Part0 ++ chunk44Part1 ++ chunk44Part2 ++ chunk44Part3

private lemma chunk44_ok :
    checkPrimesLoop 23743 chunk44 = (true, 24281) := by
  unfold chunk44
  exact checkPrimesLoop_append_ok (xs := chunk44Part0 ++ chunk44Part1 ++ chunk44Part2) (ys := chunk44Part3)
      (checkPrimesLoop_append_ok (xs := chunk44Part0 ++ chunk44Part1) (ys := chunk44Part2)
      (checkPrimesLoop_append_ok (xs := chunk44Part0) (ys := chunk44Part1)
      (chunk44Part0_ok) chunk44Part1_ok) chunk44Part2_ok) chunk44Part3_ok

def chunks40To44 : List (List ℕ) :=
  [chunk40, chunk41, chunk42, chunk43, chunk44]

lemma chunks40To44_ok (rest : List (List ℕ))
    (hrest : checkPrimesChunks 24281 rest = true) :
    checkPrimesChunks 21383 (chunks40To44 ++ rest) = true :=
  checkPrimesChunks_cons_ok chunk40_ok <|
  checkPrimesChunks_cons_ok chunk41_ok <|
  checkPrimesChunks_cons_ok chunk42_ok <|
  checkPrimesChunks_cons_ok chunk43_ok <|
  checkPrimesChunks_cons_ok chunk44_ok <|
  hrest

end BuchstabSwitching.SieveInst.PrimeTable

import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTableChecks

namespace BuchstabSwitching.SieveInst.PrimeTable

def chunk25Part0 : List ℕ := [
  12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653,
  12659, 12671, 12689
]

private lemma chunk25Part0_ok :
    checkPrimesLoop 12553 chunk25Part0 = (true, 12689) := by decide

def chunk25Part1 : List ℕ := [
  12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763, 12781, 12791, 12799, 12809,
  12821, 12823, 12829
]

private lemma chunk25Part1_ok :
    checkPrimesLoop 12689 chunk25Part1 = (true, 12829) := by decide

def chunk25Part2 : List ℕ := [
  12841, 12853, 12889, 12893, 12899
]

private lemma chunk25Part2_ok :
    checkPrimesLoop 12829 chunk25Part2 = (true, 12899) := by decide

def chunk25Part3 : List ℕ := [
  12907, 12911, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983,
  13001, 13003, 13007
]

private lemma chunk25Part3_ok :
    checkPrimesLoop 12899 chunk25Part3 = (true, 13007) := by decide

def chunk25Part4 : List ℕ := [
  13009, 13033, 13037, 13043, 13049, 13063, 13093, 13099, 13103, 13109
]

private lemma chunk25Part4_ok :
    checkPrimesLoop 13007 chunk25Part4 = (true, 13109) := by decide

def chunk25 : List ℕ :=
  chunk25Part0 ++ chunk25Part1 ++ chunk25Part2 ++ chunk25Part3 ++ chunk25Part4

private lemma chunk25_ok :
    checkPrimesLoop 12553 chunk25 = (true, 13109) := by
  unfold chunk25
  exact checkPrimesLoop_append_ok (xs := chunk25Part0 ++ chunk25Part1 ++ chunk25Part2 ++ chunk25Part3) (ys := chunk25Part4)
      (checkPrimesLoop_append_ok (xs := chunk25Part0 ++ chunk25Part1 ++ chunk25Part2) (ys := chunk25Part3)
      (checkPrimesLoop_append_ok (xs := chunk25Part0 ++ chunk25Part1) (ys := chunk25Part2)
      (checkPrimesLoop_append_ok (xs := chunk25Part0) (ys := chunk25Part1)
      (chunk25Part0_ok) chunk25Part1_ok) chunk25Part2_ok) chunk25Part3_ok) chunk25Part4_ok

def chunk26Part0 : List ℕ := [
  13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219,
  13229, 13241, 13249
]

private lemma chunk26Part0_ok :
    checkPrimesLoop 13109 chunk26Part0 = (true, 13249) := by decide

def chunk26Part1 : List ℕ := [
  13259, 13267, 13291, 13297, 13309, 13313
]

private lemma chunk26Part1_ok :
    checkPrimesLoop 13249 chunk26Part1 = (true, 13313) := by decide

def chunk26Part2 : List ℕ := [
  13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441,
  13451, 13457, 13463
]

private lemma chunk26Part2_ok :
    checkPrimesLoop 13313 chunk26Part2 = (true, 13463) := by decide

def chunk26Part3 : List ℕ := [
  13469, 13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567, 13577, 13591, 13597,
  13613, 13619, 13627
]

private lemma chunk26Part3_ok :
    checkPrimesLoop 13463 chunk26Part3 = (true, 13627) := by decide

def chunk26Part4 : List ℕ := [
  13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693, 13697
]

private lemma chunk26Part4_ok :
    checkPrimesLoop 13627 chunk26Part4 = (true, 13697) := by decide

def chunk26 : List ℕ :=
  chunk26Part0 ++ chunk26Part1 ++ chunk26Part2 ++ chunk26Part3 ++ chunk26Part4

private lemma chunk26_ok :
    checkPrimesLoop 13109 chunk26 = (true, 13697) := by
  unfold chunk26
  exact checkPrimesLoop_append_ok (xs := chunk26Part0 ++ chunk26Part1 ++ chunk26Part2 ++ chunk26Part3) (ys := chunk26Part4)
      (checkPrimesLoop_append_ok (xs := chunk26Part0 ++ chunk26Part1 ++ chunk26Part2) (ys := chunk26Part3)
      (checkPrimesLoop_append_ok (xs := chunk26Part0 ++ chunk26Part1) (ys := chunk26Part2)
      (checkPrimesLoop_append_ok (xs := chunk26Part0) (ys := chunk26Part1)
      (chunk26Part0_ok) chunk26Part1_ok) chunk26Part2_ok) chunk26Part3_ok) chunk26Part4_ok

def chunk27Part0 : List ℕ := [
  13709, 13711, 13721, 13723, 13729, 13751, 13757
]

private lemma chunk27Part0_ok :
    checkPrimesLoop 13697 chunk27Part0 = (true, 13757) := by decide

def chunk27Part1 : List ℕ := [
  13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13873, 13877,
  13879, 13883, 13901
]

private lemma chunk27Part1_ok :
    checkPrimesLoop 13757 chunk27Part1 = (true, 13901) := by decide

def chunk27Part2 : List ℕ := [
  13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011,
  14029, 14033, 14051
]

private lemma chunk27Part2_ok :
    checkPrimesLoop 13901 chunk27Part2 = (true, 14051) := by decide

def chunk27Part3 : List ℕ := [
  14057, 14071, 14081, 14083, 14087, 14107, 14143, 14149, 14153, 14159, 14173, 14177,
  14197, 14207, 14221
]

private lemma chunk27Part3_ok :
    checkPrimesLoop 14051 chunk27Part3 = (true, 14221) := by decide

def chunk27Part4 : List ℕ := [
  14243
]

private lemma chunk27Part4_ok :
    checkPrimesLoop 14221 chunk27Part4 = (true, 14243) := by decide

def chunk27Part5 : List ℕ := [
  14249, 14251, 14281, 14293, 14303, 14321, 14323
]

private lemma chunk27Part5_ok :
    checkPrimesLoop 14243 chunk27Part5 = (true, 14323) := by decide

def chunk27 : List ℕ :=
  chunk27Part0 ++ chunk27Part1 ++ chunk27Part2 ++ chunk27Part3 ++ chunk27Part4 ++ chunk27Part5

private lemma chunk27_ok :
    checkPrimesLoop 13697 chunk27 = (true, 14323) := by
  unfold chunk27
  exact checkPrimesLoop_append_ok (xs := chunk27Part0 ++ chunk27Part1 ++ chunk27Part2 ++ chunk27Part3 ++ chunk27Part4) (ys := chunk27Part5)
      (checkPrimesLoop_append_ok (xs := chunk27Part0 ++ chunk27Part1 ++ chunk27Part2 ++ chunk27Part3) (ys := chunk27Part4)
      (checkPrimesLoop_append_ok (xs := chunk27Part0 ++ chunk27Part1 ++ chunk27Part2) (ys := chunk27Part3)
      (checkPrimesLoop_append_ok (xs := chunk27Part0 ++ chunk27Part1) (ys := chunk27Part2)
      (checkPrimesLoop_append_ok (xs := chunk27Part0) (ys := chunk27Part1)
      (chunk27Part0_ok) chunk27Part1_ok) chunk27Part2_ok) chunk27Part3_ok) chunk27Part4_ok) chunk27Part5_ok

def chunk28Part0 : List ℕ := [
  14327, 14341, 14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431,
  14437, 14447, 14449
]

private lemma chunk28Part0_ok :
    checkPrimesLoop 14323 chunk28Part0 = (true, 14449) := by decide

def chunk28Part1 : List ℕ := [
  14461, 14479, 14489, 14503, 14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561,
  14563, 14591, 14593
]

private lemma chunk28Part1_ok :
    checkPrimesLoop 14449 chunk28Part1 = (true, 14593) := by decide

def chunk28Part2 : List ℕ := [
  14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669, 14683
]

private lemma chunk28Part2_ok :
    checkPrimesLoop 14593 chunk28Part2 = (true, 14683) := by decide

def chunk28Part3 : List ℕ := [
  14699, 14713, 14717, 14723, 14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771,
  14779, 14783, 14797
]

private lemma chunk28Part3_ok :
    checkPrimesLoop 14683 chunk28Part3 = (true, 14797) := by decide

def chunk28Part4 : List ℕ := [
  14813, 14821, 14827, 14831, 14843, 14851
]

private lemma chunk28Part4_ok :
    checkPrimesLoop 14797 chunk28Part4 = (true, 14851) := by decide

def chunk28 : List ℕ :=
  chunk28Part0 ++ chunk28Part1 ++ chunk28Part2 ++ chunk28Part3 ++ chunk28Part4

private lemma chunk28_ok :
    checkPrimesLoop 14323 chunk28 = (true, 14851) := by
  unfold chunk28
  exact checkPrimesLoop_append_ok (xs := chunk28Part0 ++ chunk28Part1 ++ chunk28Part2 ++ chunk28Part3) (ys := chunk28Part4)
      (checkPrimesLoop_append_ok (xs := chunk28Part0 ++ chunk28Part1 ++ chunk28Part2) (ys := chunk28Part3)
      (checkPrimesLoop_append_ok (xs := chunk28Part0 ++ chunk28Part1) (ys := chunk28Part2)
      (checkPrimesLoop_append_ok (xs := chunk28Part0) (ys := chunk28Part1)
      (chunk28Part0_ok) chunk28Part1_ok) chunk28Part2_ok) chunk28Part3_ok) chunk28Part4_ok

def chunk29Part0 : List ℕ := [
  14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957,
  14969, 14983, 15013
]

private lemma chunk29Part0_ok :
    checkPrimesLoop 14851 chunk29Part0 = (true, 15013) := by decide

def chunk29Part1 : List ℕ := [
  15017, 15031, 15053, 15061, 15073, 15077, 15083, 15091, 15101, 15107
]

private lemma chunk29Part1_ok :
    checkPrimesLoop 15013 chunk29Part1 = (true, 15107) := by decide

def chunk29Part2 : List ℕ := [
  15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227,
  15233, 15241, 15259
]

private lemma chunk29Part2_ok :
    checkPrimesLoop 15107 chunk29Part2 = (true, 15259) := by decide

def chunk29Part3 : List ℕ := [
  15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319, 15329, 15331,
  15349, 15359, 15361
]

private lemma chunk29Part3_ok :
    checkPrimesLoop 15259 chunk29Part3 = (true, 15361) := by decide

def chunk29Part4 : List ℕ := [
  15373, 15377, 15383, 15391, 15401
]

private lemma chunk29Part4_ok :
    checkPrimesLoop 15361 chunk29Part4 = (true, 15401) := by decide

def chunk29 : List ℕ :=
  chunk29Part0 ++ chunk29Part1 ++ chunk29Part2 ++ chunk29Part3 ++ chunk29Part4

private lemma chunk29_ok :
    checkPrimesLoop 14851 chunk29 = (true, 15401) := by
  unfold chunk29
  exact checkPrimesLoop_append_ok (xs := chunk29Part0 ++ chunk29Part1 ++ chunk29Part2 ++ chunk29Part3) (ys := chunk29Part4)
      (checkPrimesLoop_append_ok (xs := chunk29Part0 ++ chunk29Part1 ++ chunk29Part2) (ys := chunk29Part3)
      (checkPrimesLoop_append_ok (xs := chunk29Part0 ++ chunk29Part1) (ys := chunk29Part2)
      (checkPrimesLoop_append_ok (xs := chunk29Part0) (ys := chunk29Part1)
      (chunk29Part0_ok) chunk29Part1_ok) chunk29Part2_ok) chunk29Part3_ok) chunk29Part4_ok

def chunks25To29 : List (List ℕ) :=
  [chunk25, chunk26, chunk27, chunk28, chunk29]

lemma chunks25To29_ok (rest : List (List ℕ))
    (hrest : checkPrimesChunks 15401 rest = true) :
    checkPrimesChunks 12553 (chunks25To29 ++ rest) = true :=
  checkPrimesChunks_cons_ok chunk25_ok <|
  checkPrimesChunks_cons_ok chunk26_ok <|
  checkPrimesChunks_cons_ok chunk27_ok <|
  checkPrimesChunks_cons_ok chunk28_ok <|
  checkPrimesChunks_cons_ok chunk29_ok <|
  hrest

end BuchstabSwitching.SieveInst.PrimeTable

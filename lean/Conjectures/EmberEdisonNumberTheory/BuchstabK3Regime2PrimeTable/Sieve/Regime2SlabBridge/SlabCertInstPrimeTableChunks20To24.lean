import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTableChecks

namespace BuchstabSwitching.SieveInst.PrimeTable

def chunk20Part0 : List ℕ := [
  9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829,
  9833
]

private lemma chunk20Part0_ok :
    checkPrimesLoop 9733 chunk20Part0 = (true, 9833) := by decide

def chunk20Part1 : List ℕ := [
  9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931,
  9941, 9949, 9967
]

private lemma chunk20Part1_ok :
    checkPrimesLoop 9833 chunk20Part1 = (true, 9967) := by decide

def chunk20Part2 : List ℕ := [
  9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099,
  10103, 10111, 10133
]

private lemma chunk20Part2_ok :
    checkPrimesLoop 9967 chunk20Part2 = (true, 10133) := by decide

def chunk20Part3 : List ℕ := [
  10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243,
  10247, 10253, 10259
]

private lemma chunk20Part3_ok :
    checkPrimesLoop 10133 chunk20Part3 = (true, 10259) := by decide

def chunk20Part4 : List ℕ := [
  10267
]

private lemma chunk20Part4_ok :
    checkPrimesLoop 10259 chunk20Part4 = (true, 10267) := by decide

def chunk20Part5 : List ℕ := [
  10271
]

private lemma chunk20Part5_ok :
    checkPrimesLoop 10267 chunk20Part5 = (true, 10271) := by decide

def chunk20 : List ℕ :=
  chunk20Part0 ++ chunk20Part1 ++ chunk20Part2 ++ chunk20Part3 ++ chunk20Part4 ++ chunk20Part5

private lemma chunk20_ok :
    checkPrimesLoop 9733 chunk20 = (true, 10271) := by
  unfold chunk20
  exact checkPrimesLoop_append_ok (xs := chunk20Part0 ++ chunk20Part1 ++ chunk20Part2 ++ chunk20Part3 ++ chunk20Part4) (ys := chunk20Part5)
      (checkPrimesLoop_append_ok (xs := chunk20Part0 ++ chunk20Part1 ++ chunk20Part2 ++ chunk20Part3) (ys := chunk20Part4)
      (checkPrimesLoop_append_ok (xs := chunk20Part0 ++ chunk20Part1 ++ chunk20Part2) (ys := chunk20Part3)
      (checkPrimesLoop_append_ok (xs := chunk20Part0 ++ chunk20Part1) (ys := chunk20Part2)
      (checkPrimesLoop_append_ok (xs := chunk20Part0) (ys := chunk20Part1)
      (chunk20Part0_ok) chunk20Part1_ok) chunk20Part2_ok) chunk20Part3_ok) chunk20Part4_ok) chunk20Part5_ok

def chunk21Part0 : List ℕ := [
  10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369,
  10391, 10399, 10427
]

private lemma chunk21Part0_ok :
    checkPrimesLoop 10271 chunk21Part0 = (true, 10427) := by decide

def chunk21Part1 : List ℕ := [
  10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499, 10501, 10513, 10529,
  10531, 10559, 10567
]

private lemma chunk21Part1_ok :
    checkPrimesLoop 10427 chunk21Part1 = (true, 10567) := by decide

def chunk21Part2 : List ℕ := [
  10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667,
  10687, 10691, 10709
]

private lemma chunk21Part2_ok :
    checkPrimesLoop 10567 chunk21Part2 = (true, 10709) := by decide

def chunk21Part3 : List ℕ := [
  10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837,
  10847, 10853, 10859
]

private lemma chunk21Part3_ok :
    checkPrimesLoop 10709 chunk21Part3 = (true, 10859) := by decide

def chunk21 : List ℕ :=
  chunk21Part0 ++ chunk21Part1 ++ chunk21Part2 ++ chunk21Part3

private lemma chunk21_ok :
    checkPrimesLoop 10271 chunk21 = (true, 10859) := by
  unfold chunk21
  exact checkPrimesLoop_append_ok (xs := chunk21Part0 ++ chunk21Part1 ++ chunk21Part2) (ys := chunk21Part3)
      (checkPrimesLoop_append_ok (xs := chunk21Part0 ++ chunk21Part1) (ys := chunk21Part2)
      (checkPrimesLoop_append_ok (xs := chunk21Part0) (ys := chunk21Part1)
      (chunk21Part0_ok) chunk21Part1_ok) chunk21Part2_ok) chunk21Part3_ok

def chunk22Part0 : List ℕ := [
  10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949, 10957, 10973,
  10979, 10987, 10993
]

private lemma chunk22Part0_ok :
    checkPrimesLoop 10859 chunk22Part0 = (true, 10993) := by decide

def chunk22Part1 : List ℕ := [
  11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117,
  11119, 11131, 11149
]

private lemma chunk22Part1_ok :
    checkPrimesLoop 10993 chunk22Part1 = (true, 11149) := by decide

def chunk22Part2 : List ℕ := [
  11159
]

private lemma chunk22Part2_ok :
    checkPrimesLoop 11149 chunk22Part2 = (true, 11159) := by decide

def chunk22Part3 : List ℕ := [
  11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273,
  11279, 11287, 11299
]

private lemma chunk22Part3_ok :
    checkPrimesLoop 11159 chunk22Part3 = (true, 11299) := by decide

def chunk22Part4 : List ℕ := [
  11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423,
  11437, 11443
]

private lemma chunk22Part4_ok :
    checkPrimesLoop 11299 chunk22Part4 = (true, 11443) := by decide

def chunk22 : List ℕ :=
  chunk22Part0 ++ chunk22Part1 ++ chunk22Part2 ++ chunk22Part3 ++ chunk22Part4

private lemma chunk22_ok :
    checkPrimesLoop 10859 chunk22 = (true, 11443) := by
  unfold chunk22
  exact checkPrimesLoop_append_ok (xs := chunk22Part0 ++ chunk22Part1 ++ chunk22Part2 ++ chunk22Part3) (ys := chunk22Part4)
      (checkPrimesLoop_append_ok (xs := chunk22Part0 ++ chunk22Part1 ++ chunk22Part2) (ys := chunk22Part3)
      (checkPrimesLoop_append_ok (xs := chunk22Part0 ++ chunk22Part1) (ys := chunk22Part2)
      (checkPrimesLoop_append_ok (xs := chunk22Part0) (ys := chunk22Part1)
      (chunk22Part0_ok) chunk22Part1_ok) chunk22Part2_ok) chunk22Part3_ok) chunk22Part4_ok

def chunk23Part0 : List ℕ := [
  11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551,
  11579, 11587, 11593
]

private lemma chunk23Part0_ok :
    checkPrimesLoop 11443 chunk23Part0 = (true, 11593) := by decide

def chunk23Part1 : List ℕ := [
  11597, 11617
]

private lemma chunk23Part1_ok :
    checkPrimesLoop 11593 chunk23Part1 = (true, 11617) := by decide

def chunk23Part2 : List ℕ := [
  11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743,
  11777, 11779, 11783
]

private lemma chunk23Part2_ok :
    checkPrimesLoop 11617 chunk23Part2 = (true, 11783) := by decide

def chunk23Part3 : List ℕ := [
  11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887,
  11897, 11903, 11909
]

private lemma chunk23Part3_ok :
    checkPrimesLoop 11783 chunk23Part3 = (true, 11909) := by decide

def chunk23Part4 : List ℕ := [
  11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007,
  12011
]

private lemma chunk23Part4_ok :
    checkPrimesLoop 11909 chunk23Part4 = (true, 12011) := by decide

def chunk23 : List ℕ :=
  chunk23Part0 ++ chunk23Part1 ++ chunk23Part2 ++ chunk23Part3 ++ chunk23Part4

private lemma chunk23_ok :
    checkPrimesLoop 11443 chunk23 = (true, 12011) := by
  unfold chunk23
  exact checkPrimesLoop_append_ok (xs := chunk23Part0 ++ chunk23Part1 ++ chunk23Part2 ++ chunk23Part3) (ys := chunk23Part4)
      (checkPrimesLoop_append_ok (xs := chunk23Part0 ++ chunk23Part1 ++ chunk23Part2) (ys := chunk23Part3)
      (checkPrimesLoop_append_ok (xs := chunk23Part0 ++ chunk23Part1) (ys := chunk23Part2)
      (checkPrimesLoop_append_ok (xs := chunk23Part0) (ys := chunk23Part1)
      (chunk23Part0_ok) chunk23Part1_ok) chunk23Part2_ok) chunk23Part3_ok) chunk23Part4_ok

def chunk24Part0 : List ℕ := [
  12037, 12041, 12043
]

private lemma chunk24Part0_ok :
    checkPrimesLoop 12011 chunk24Part0 = (true, 12043) := by decide

def chunk24Part1 : List ℕ := [
  12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157,
  12161, 12163, 12197
]

private lemma chunk24Part1_ok :
    checkPrimesLoop 12043 chunk24Part1 = (true, 12197) := by decide

def chunk24Part2 : List ℕ := [
  12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289,
  12301, 12323, 12329
]

private lemma chunk24Part2_ok :
    checkPrimesLoop 12197 chunk24Part2 = (true, 12329) := by decide

def chunk24Part3 : List ℕ := [
  12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437,
  12451, 12457, 12473
]

private lemma chunk24Part3_ok :
    checkPrimesLoop 12329 chunk24Part3 = (true, 12473) := by decide

def chunk24Part4 : List ℕ := [
  12479
]

private lemma chunk24Part4_ok :
    checkPrimesLoop 12473 chunk24Part4 = (true, 12479) := by decide

def chunk24Part5 : List ℕ := [
  12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553
]

private lemma chunk24Part5_ok :
    checkPrimesLoop 12479 chunk24Part5 = (true, 12553) := by decide

def chunk24 : List ℕ :=
  chunk24Part0 ++ chunk24Part1 ++ chunk24Part2 ++ chunk24Part3 ++ chunk24Part4 ++ chunk24Part5

private lemma chunk24_ok :
    checkPrimesLoop 12011 chunk24 = (true, 12553) := by
  unfold chunk24
  exact checkPrimesLoop_append_ok (xs := chunk24Part0 ++ chunk24Part1 ++ chunk24Part2 ++ chunk24Part3 ++ chunk24Part4) (ys := chunk24Part5)
      (checkPrimesLoop_append_ok (xs := chunk24Part0 ++ chunk24Part1 ++ chunk24Part2 ++ chunk24Part3) (ys := chunk24Part4)
      (checkPrimesLoop_append_ok (xs := chunk24Part0 ++ chunk24Part1 ++ chunk24Part2) (ys := chunk24Part3)
      (checkPrimesLoop_append_ok (xs := chunk24Part0 ++ chunk24Part1) (ys := chunk24Part2)
      (checkPrimesLoop_append_ok (xs := chunk24Part0) (ys := chunk24Part1)
      (chunk24Part0_ok) chunk24Part1_ok) chunk24Part2_ok) chunk24Part3_ok) chunk24Part4_ok) chunk24Part5_ok

def chunks20To24 : List (List ℕ) :=
  [chunk20, chunk21, chunk22, chunk23, chunk24]

lemma chunks20To24_ok (rest : List (List ℕ))
    (hrest : checkPrimesChunks 12553 rest = true) :
    checkPrimesChunks 9733 (chunks20To24 ++ rest) = true :=
  checkPrimesChunks_cons_ok chunk20_ok <|
  checkPrimesChunks_cons_ok chunk21_ok <|
  checkPrimesChunks_cons_ok chunk22_ok <|
  checkPrimesChunks_cons_ok chunk23_ok <|
  checkPrimesChunks_cons_ok chunk24_ok <|
  hrest

end BuchstabSwitching.SieveInst.PrimeTable

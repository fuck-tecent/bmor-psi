import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTableChecks

namespace BuchstabSwitching.SieveInst.PrimeTable

def chunk45Part0 : List ℕ := [
  24317, 24329, 24337, 24359, 24371, 24373, 24379, 24391, 24407, 24413, 24419, 24421,
  24439, 24443, 24469
]

private lemma chunk45Part0_ok :
    checkPrimesLoop 24281 chunk45Part0 = (true, 24469) := by decide

def chunk45Part1 : List ℕ := [
  24473, 24481, 24499, 24509, 24517, 24527, 24533, 24547, 24551, 24571, 24593, 24611,
  24623, 24631, 24659
]

private lemma chunk45Part1_ok :
    checkPrimesLoop 24469 chunk45Part1 = (true, 24659) := by decide

def chunk45Part2 : List ℕ := [
  24671
]

private lemma chunk45Part2_ok :
    checkPrimesLoop 24659 chunk45Part2 = (true, 24671) := by decide

def chunk45Part3 : List ℕ := [
  24677, 24683, 24691, 24697, 24709, 24733, 24749, 24763, 24767, 24781, 24793, 24799,
  24809, 24821, 24841
]

private lemma chunk45Part3_ok :
    checkPrimesLoop 24671 chunk45Part3 = (true, 24841) := by decide

def chunk45Part4 : List ℕ := [
  24847, 24851, 24859, 24877, 24889, 24907, 24917, 24919, 24923, 24943, 24953, 24967,
  24971, 24977
]

private lemma chunk45Part4_ok :
    checkPrimesLoop 24841 chunk45Part4 = (true, 24977) := by decide

def chunk45 : List ℕ :=
  chunk45Part0 ++ chunk45Part1 ++ chunk45Part2 ++ chunk45Part3 ++ chunk45Part4

private lemma chunk45_ok :
    checkPrimesLoop 24281 chunk45 = (true, 24977) := by
  unfold chunk45
  exact checkPrimesLoop_append_ok (xs := chunk45Part0 ++ chunk45Part1 ++ chunk45Part2 ++ chunk45Part3) (ys := chunk45Part4)
      (checkPrimesLoop_append_ok (xs := chunk45Part0 ++ chunk45Part1 ++ chunk45Part2) (ys := chunk45Part3)
      (checkPrimesLoop_append_ok (xs := chunk45Part0 ++ chunk45Part1) (ys := chunk45Part2)
      (checkPrimesLoop_append_ok (xs := chunk45Part0) (ys := chunk45Part1)
      (chunk45Part0_ok) chunk45Part1_ok) chunk45Part2_ok) chunk45Part3_ok) chunk45Part4_ok

def chunk46Part0 : List ℕ := [
  24979, 24989, 25013, 25031, 25033, 25037, 25057, 25073, 25087, 25097, 25111, 25117,
  25121, 25127, 25147
]

private lemma chunk46Part0_ok :
    checkPrimesLoop 24977 chunk46Part0 = (true, 25147) := by decide

def chunk46Part1 : List ℕ := [
  25153, 25163
]

private lemma chunk46Part1_ok :
    checkPrimesLoop 25147 chunk46Part1 = (true, 25163) := by decide

def chunk46Part2 : List ℕ := [
  25169, 25171, 25183, 25189, 25219, 25229, 25237, 25243, 25247, 25253, 25261, 25301,
  25303, 25307, 25309
]

private lemma chunk46Part2_ok :
    checkPrimesLoop 25163 chunk46Part2 = (true, 25309) := by decide

def chunk46Part3 : List ℕ := [
  25321, 25339, 25343, 25349, 25357, 25367, 25373, 25391, 25409, 25411, 25423, 25439,
  25447, 25453, 25457
]

private lemma chunk46Part3_ok :
    checkPrimesLoop 25309 chunk46Part3 = (true, 25457) := by decide

def chunk46Part4 : List ℕ := [
  25463, 25469, 25471, 25523, 25537, 25541, 25561, 25577, 25579, 25583, 25589, 25601,
  25603
]

private lemma chunk46Part4_ok :
    checkPrimesLoop 25457 chunk46Part4 = (true, 25603) := by decide

def chunk46 : List ℕ :=
  chunk46Part0 ++ chunk46Part1 ++ chunk46Part2 ++ chunk46Part3 ++ chunk46Part4

private lemma chunk46_ok :
    checkPrimesLoop 24977 chunk46 = (true, 25603) := by
  unfold chunk46
  exact checkPrimesLoop_append_ok (xs := chunk46Part0 ++ chunk46Part1 ++ chunk46Part2 ++ chunk46Part3) (ys := chunk46Part4)
      (checkPrimesLoop_append_ok (xs := chunk46Part0 ++ chunk46Part1 ++ chunk46Part2) (ys := chunk46Part3)
      (checkPrimesLoop_append_ok (xs := chunk46Part0 ++ chunk46Part1) (ys := chunk46Part2)
      (checkPrimesLoop_append_ok (xs := chunk46Part0) (ys := chunk46Part1)
      (chunk46Part0_ok) chunk46Part1_ok) chunk46Part2_ok) chunk46Part3_ok) chunk46Part4_ok

def chunk47Part0 : List ℕ := [
  25609, 25621, 25633
]

private lemma chunk47Part0_ok :
    checkPrimesLoop 25603 chunk47Part0 = (true, 25633) := by decide

def chunk47Part1 : List ℕ := [
  25639, 25643, 25657, 25667, 25673, 25679, 25693, 25703, 25717, 25733, 25741, 25747,
  25759, 25763, 25771
]

private lemma chunk47Part1_ok :
    checkPrimesLoop 25633 chunk47Part1 = (true, 25771) := by decide

def chunk47Part2 : List ℕ := [
  25793, 25799, 25801, 25819, 25841, 25847, 25849, 25867, 25873, 25889, 25903, 25913,
  25919, 25931, 25933
]

private lemma chunk47Part2_ok :
    checkPrimesLoop 25771 chunk47Part2 = (true, 25933) := by decide

def chunk47Part3 : List ℕ := [
  25939, 25943, 25951, 25969, 25981, 25997, 25999, 26003, 26017, 26021, 26029, 26041,
  26053, 26083, 26099
]

private lemma chunk47Part3_ok :
    checkPrimesLoop 25933 chunk47Part3 = (true, 26099) := by decide

def chunk47Part4 : List ℕ := [
  26107
]

private lemma chunk47Part4_ok :
    checkPrimesLoop 26099 chunk47Part4 = (true, 26107) := by decide

def chunk47Part5 : List ℕ := [
  26111, 26113, 26119, 26141, 26153, 26161, 26171, 26177, 26183, 26189, 26203
]

private lemma chunk47Part5_ok :
    checkPrimesLoop 26107 chunk47Part5 = (true, 26203) := by decide

def chunk47 : List ℕ :=
  chunk47Part0 ++ chunk47Part1 ++ chunk47Part2 ++ chunk47Part3 ++ chunk47Part4 ++ chunk47Part5

private lemma chunk47_ok :
    checkPrimesLoop 25603 chunk47 = (true, 26203) := by
  unfold chunk47
  exact checkPrimesLoop_append_ok (xs := chunk47Part0 ++ chunk47Part1 ++ chunk47Part2 ++ chunk47Part3 ++ chunk47Part4) (ys := chunk47Part5)
      (checkPrimesLoop_append_ok (xs := chunk47Part0 ++ chunk47Part1 ++ chunk47Part2 ++ chunk47Part3) (ys := chunk47Part4)
      (checkPrimesLoop_append_ok (xs := chunk47Part0 ++ chunk47Part1 ++ chunk47Part2) (ys := chunk47Part3)
      (checkPrimesLoop_append_ok (xs := chunk47Part0 ++ chunk47Part1) (ys := chunk47Part2)
      (checkPrimesLoop_append_ok (xs := chunk47Part0) (ys := chunk47Part1)
      (chunk47Part0_ok) chunk47Part1_ok) chunk47Part2_ok) chunk47Part3_ok) chunk47Part4_ok) chunk47Part5_ok

def chunk48Part0 : List ℕ := [
  26209, 26227, 26237, 26249, 26251, 26261, 26263, 26267, 26293, 26297, 26309, 26317,
  26321, 26339, 26347
]

private lemma chunk48Part0_ok :
    checkPrimesLoop 26203 chunk48Part0 = (true, 26347) := by decide

def chunk48Part1 : List ℕ := [
  26357, 26371, 26387, 26393, 26399, 26407, 26417, 26423, 26431, 26437, 26449, 26459,
  26479, 26489, 26497
]

private lemma chunk48Part1_ok :
    checkPrimesLoop 26347 chunk48Part1 = (true, 26497) := by decide

def chunk48Part2 : List ℕ := [
  26501, 26513, 26539, 26557, 26561
]

private lemma chunk48Part2_ok :
    checkPrimesLoop 26497 chunk48Part2 = (true, 26561) := by decide

def chunk48Part3 : List ℕ := [
  26573, 26591, 26597, 26627, 26633, 26641, 26647, 26669, 26681, 26683, 26687, 26693,
  26699, 26701, 26711
]

private lemma chunk48Part3_ok :
    checkPrimesLoop 26561 chunk48Part3 = (true, 26711) := by decide

def chunk48Part4 : List ℕ := [
  26713, 26717, 26723, 26729, 26731, 26737, 26759, 26777, 26783, 26801
]

private lemma chunk48Part4_ok :
    checkPrimesLoop 26711 chunk48Part4 = (true, 26801) := by decide

def chunk48 : List ℕ :=
  chunk48Part0 ++ chunk48Part1 ++ chunk48Part2 ++ chunk48Part3 ++ chunk48Part4

private lemma chunk48_ok :
    checkPrimesLoop 26203 chunk48 = (true, 26801) := by
  unfold chunk48
  exact checkPrimesLoop_append_ok (xs := chunk48Part0 ++ chunk48Part1 ++ chunk48Part2 ++ chunk48Part3) (ys := chunk48Part4)
      (checkPrimesLoop_append_ok (xs := chunk48Part0 ++ chunk48Part1 ++ chunk48Part2) (ys := chunk48Part3)
      (checkPrimesLoop_append_ok (xs := chunk48Part0 ++ chunk48Part1) (ys := chunk48Part2)
      (checkPrimesLoop_append_ok (xs := chunk48Part0) (ys := chunk48Part1)
      (chunk48Part0_ok) chunk48Part1_ok) chunk48Part2_ok) chunk48Part3_ok) chunk48Part4_ok

def chunk49Part0 : List ℕ := [
  26813, 26821, 26833, 26839, 26849, 26861, 26863, 26879, 26881, 26891, 26893, 26903,
  26921, 26927, 26947
]

private lemma chunk49Part0_ok :
    checkPrimesLoop 26801 chunk49Part0 = (true, 26947) := by decide

def chunk49Part1 : List ℕ := [
  26951, 26953, 26959, 26981, 26987, 26993
]

private lemma chunk49Part1_ok :
    checkPrimesLoop 26947 chunk49Part1 = (true, 26993) := by decide

def chunk49 : List ℕ :=
  chunk49Part0 ++ chunk49Part1

private lemma chunk49_ok :
    checkPrimesLoop 26801 chunk49 = (true, 26993) := by
  unfold chunk49
  exact checkPrimesLoop_append_ok (xs := chunk49Part0) (ys := chunk49Part1)
      (chunk49Part0_ok) chunk49Part1_ok

def chunks45To49 : List (List ℕ) :=
  [chunk45, chunk46, chunk47, chunk48, chunk49]

lemma chunks45To49_ok (rest : List (List ℕ))
    (hrest : checkPrimesChunks 26993 rest = true) :
    checkPrimesChunks 24281 (chunks45To49 ++ rest) = true :=
  checkPrimesChunks_cons_ok chunk45_ok <|
  checkPrimesChunks_cons_ok chunk46_ok <|
  checkPrimesChunks_cons_ok chunk47_ok <|
  checkPrimesChunks_cons_ok chunk48_ok <|
  checkPrimesChunks_cons_ok chunk49_ok <|
  hrest

end BuchstabSwitching.SieveInst.PrimeTable

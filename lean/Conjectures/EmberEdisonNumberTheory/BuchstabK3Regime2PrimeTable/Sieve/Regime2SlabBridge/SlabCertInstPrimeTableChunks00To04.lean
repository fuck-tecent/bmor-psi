import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTableChecks

namespace BuchstabSwitching.SieveInst.PrimeTable

def chunk00Part0 : List ℕ := [
  2
]

private lemma chunk00Part0_ok :
    checkPrimesLoop 1 chunk00Part0 = (true, 2) := by decide

def chunk00Part1 : List ℕ := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
  43, 47, 53
]

private lemma chunk00Part1_ok :
    checkPrimesLoop 2 chunk00Part1 = (true, 53) := by decide

def chunk00Part2 : List ℕ := [
  59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
  109, 113, 127
]

private lemma chunk00Part2_ok :
    checkPrimesLoop 53 chunk00Part2 = (true, 127) := by decide

def chunk00Part3 : List ℕ := [
  131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
  193, 197, 199
]

private lemma chunk00Part3_ok :
    checkPrimesLoop 127 chunk00Part3 = (true, 199) := by decide

def chunk00Part4 : List ℕ := [
  211, 223
]

private lemma chunk00Part4_ok :
    checkPrimesLoop 199 chunk00Part4 = (true, 223) := by decide

def chunk00Part5 : List ℕ := [
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281
]

private lemma chunk00Part5_ok :
    checkPrimesLoop 223 chunk00Part5 = (true, 281) := by decide

def chunk00 : List ℕ :=
  chunk00Part0 ++ chunk00Part1 ++ chunk00Part2 ++ chunk00Part3 ++ chunk00Part4 ++ chunk00Part5

private lemma chunk00_ok :
    checkPrimesLoop 1 chunk00 = (true, 281) := by
  unfold chunk00
  exact checkPrimesLoop_append_ok (xs := chunk00Part0 ++ chunk00Part1 ++ chunk00Part2 ++ chunk00Part3 ++ chunk00Part4) (ys := chunk00Part5)
      (checkPrimesLoop_append_ok (xs := chunk00Part0 ++ chunk00Part1 ++ chunk00Part2 ++ chunk00Part3) (ys := chunk00Part4)
      (checkPrimesLoop_append_ok (xs := chunk00Part0 ++ chunk00Part1 ++ chunk00Part2) (ys := chunk00Part3)
      (checkPrimesLoop_append_ok (xs := chunk00Part0 ++ chunk00Part1) (ys := chunk00Part2)
      (checkPrimesLoop_append_ok (xs := chunk00Part0) (ys := chunk00Part1)
      (chunk00Part0_ok) chunk00Part1_ok) chunk00Part2_ok) chunk00Part3_ok) chunk00Part4_ok) chunk00Part5_ok

def chunk01Part0 : List ℕ := [
  283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
  367, 373, 379
]

private lemma chunk01Part0_ok :
    checkPrimesLoop 281 chunk01Part0 = (true, 379) := by decide

def chunk01Part1 : List ℕ := [
  383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449,
  457, 461, 463
]

private lemma chunk01Part1_ok :
    checkPrimesLoop 379 chunk01Part1 = (true, 463) := by decide

def chunk01Part2 : List ℕ := [
  467, 479, 487, 491, 499
]

private lemma chunk01Part2_ok :
    checkPrimesLoop 463 chunk01Part2 = (true, 499) := by decide

def chunk01Part3 : List ℕ := [
  503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587,
  593, 599, 601
]

private lemma chunk01Part3_ok :
    checkPrimesLoop 499 chunk01Part3 = (true, 601) := by decide

def chunk01Part4 : List ℕ := [
  607, 613, 617, 619, 631, 641, 643, 647, 653, 659
]

private lemma chunk01Part4_ok :
    checkPrimesLoop 601 chunk01Part4 = (true, 659) := by decide

def chunk01 : List ℕ :=
  chunk01Part0 ++ chunk01Part1 ++ chunk01Part2 ++ chunk01Part3 ++ chunk01Part4

private lemma chunk01_ok :
    checkPrimesLoop 281 chunk01 = (true, 659) := by
  unfold chunk01
  exact checkPrimesLoop_append_ok (xs := chunk01Part0 ++ chunk01Part1 ++ chunk01Part2 ++ chunk01Part3) (ys := chunk01Part4)
      (checkPrimesLoop_append_ok (xs := chunk01Part0 ++ chunk01Part1 ++ chunk01Part2) (ys := chunk01Part3)
      (checkPrimesLoop_append_ok (xs := chunk01Part0 ++ chunk01Part1) (ys := chunk01Part2)
      (checkPrimesLoop_append_ok (xs := chunk01Part0) (ys := chunk01Part1)
      (chunk01Part0_ok) chunk01Part1_ok) chunk01Part2_ok) chunk01Part3_ok) chunk01Part4_ok

def chunk02Part0 : List ℕ := [
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743,
  751, 757, 761
]

private lemma chunk02Part0_ok :
    checkPrimesLoop 659 chunk02Part0 = (true, 761) := by decide

def chunk02Part1 : List ℕ := [
  769, 773, 787, 797, 809, 811, 821
]

private lemma chunk02Part1_ok :
    checkPrimesLoop 761 chunk02Part1 = (true, 821) := by decide

def chunk02Part2 : List ℕ := [
  823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887,
  907, 911, 919
]

private lemma chunk02Part2_ok :
    checkPrimesLoop 821 chunk02Part2 = (true, 919) := by decide

def chunk02Part3 : List ℕ := [
  929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009,
  1013, 1019, 1021
]

private lemma chunk02Part3_ok :
    checkPrimesLoop 919 chunk02Part3 = (true, 1021) := by decide

def chunk02Part4 : List ℕ := [
  1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069
]

private lemma chunk02Part4_ok :
    checkPrimesLoop 1021 chunk02Part4 = (true, 1069) := by decide

def chunk02 : List ℕ :=
  chunk02Part0 ++ chunk02Part1 ++ chunk02Part2 ++ chunk02Part3 ++ chunk02Part4

private lemma chunk02_ok :
    checkPrimesLoop 659 chunk02 = (true, 1069) := by
  unfold chunk02
  exact checkPrimesLoop_append_ok (xs := chunk02Part0 ++ chunk02Part1 ++ chunk02Part2 ++ chunk02Part3) (ys := chunk02Part4)
      (checkPrimesLoop_append_ok (xs := chunk02Part0 ++ chunk02Part1 ++ chunk02Part2) (ys := chunk02Part3)
      (checkPrimesLoop_append_ok (xs := chunk02Part0 ++ chunk02Part1) (ys := chunk02Part2)
      (checkPrimesLoop_append_ok (xs := chunk02Part0) (ys := chunk02Part1)
      (chunk02Part0_ok) chunk02Part1_ok) chunk02Part2_ok) chunk02Part3_ok) chunk02Part4_ok

def chunk03Part0 : List ℕ := [
  1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129
]

private lemma chunk03Part0_ok :
    checkPrimesLoop 1069 chunk03Part0 = (true, 1129) := by decide

def chunk03Part1 : List ℕ := [
  1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229,
  1231, 1237, 1249
]

private lemma chunk03Part1_ok :
    checkPrimesLoop 1129 chunk03Part1 = (true, 1249) := by decide

def chunk03Part2 : List ℕ := [
  1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321,
  1327, 1361, 1367
]

private lemma chunk03Part2_ok :
    checkPrimesLoop 1249 chunk03Part2 = (true, 1367) := by decide

def chunk03Part3 : List ℕ := [
  1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453,
  1459, 1471, 1481
]

private lemma chunk03Part3_ok :
    checkPrimesLoop 1367 chunk03Part3 = (true, 1481) := by decide

def chunk03Part4 : List ℕ := [
  1483, 1487
]

private lemma chunk03Part4_ok :
    checkPrimesLoop 1481 chunk03Part4 = (true, 1487) := by decide

def chunk03Part5 : List ℕ := [
  1489, 1493, 1499, 1511
]

private lemma chunk03Part5_ok :
    checkPrimesLoop 1487 chunk03Part5 = (true, 1511) := by decide

def chunk03 : List ℕ :=
  chunk03Part0 ++ chunk03Part1 ++ chunk03Part2 ++ chunk03Part3 ++ chunk03Part4 ++ chunk03Part5

private lemma chunk03_ok :
    checkPrimesLoop 1069 chunk03 = (true, 1511) := by
  unfold chunk03
  exact checkPrimesLoop_append_ok (xs := chunk03Part0 ++ chunk03Part1 ++ chunk03Part2 ++ chunk03Part3 ++ chunk03Part4) (ys := chunk03Part5)
      (checkPrimesLoop_append_ok (xs := chunk03Part0 ++ chunk03Part1 ++ chunk03Part2 ++ chunk03Part3) (ys := chunk03Part4)
      (checkPrimesLoop_append_ok (xs := chunk03Part0 ++ chunk03Part1 ++ chunk03Part2) (ys := chunk03Part3)
      (checkPrimesLoop_append_ok (xs := chunk03Part0 ++ chunk03Part1) (ys := chunk03Part2)
      (checkPrimesLoop_append_ok (xs := chunk03Part0) (ys := chunk03Part1)
      (chunk03Part0_ok) chunk03Part1_ok) chunk03Part2_ok) chunk03Part3_ok) chunk03Part4_ok) chunk03Part5_ok

def chunk04Part0 : List ℕ := [
  1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601,
  1607, 1609, 1613
]

private lemma chunk04Part0_ok :
    checkPrimesLoop 1511 chunk04Part0 = (true, 1613) := by decide

def chunk04Part1 : List ℕ := [
  1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709,
  1721, 1723, 1733
]

private lemma chunk04Part1_ok :
    checkPrimesLoop 1613 chunk04Part1 = (true, 1733) := by decide

def chunk04Part2 : List ℕ := [
  1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831,
  1847
]

private lemma chunk04Part2_ok :
    checkPrimesLoop 1733 chunk04Part2 = (true, 1847) := by decide

def chunk04Part3 : List ℕ := [
  1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933,
  1949, 1951, 1973
]

private lemma chunk04Part3_ok :
    checkPrimesLoop 1847 chunk04Part3 = (true, 1973) := by decide

def chunk04Part4 : List ℕ := [
  1979, 1987
]

private lemma chunk04Part4_ok :
    checkPrimesLoop 1973 chunk04Part4 = (true, 1987) := by decide

def chunk04 : List ℕ :=
  chunk04Part0 ++ chunk04Part1 ++ chunk04Part2 ++ chunk04Part3 ++ chunk04Part4

private lemma chunk04_ok :
    checkPrimesLoop 1511 chunk04 = (true, 1987) := by
  unfold chunk04
  exact checkPrimesLoop_append_ok (xs := chunk04Part0 ++ chunk04Part1 ++ chunk04Part2 ++ chunk04Part3) (ys := chunk04Part4)
      (checkPrimesLoop_append_ok (xs := chunk04Part0 ++ chunk04Part1 ++ chunk04Part2) (ys := chunk04Part3)
      (checkPrimesLoop_append_ok (xs := chunk04Part0 ++ chunk04Part1) (ys := chunk04Part2)
      (checkPrimesLoop_append_ok (xs := chunk04Part0) (ys := chunk04Part1)
      (chunk04Part0_ok) chunk04Part1_ok) chunk04Part2_ok) chunk04Part3_ok) chunk04Part4_ok

def chunks00To04 : List (List ℕ) :=
  [chunk00, chunk01, chunk02, chunk03, chunk04]

lemma chunks00To04_ok (rest : List (List ℕ))
    (hrest : checkPrimesChunks 1987 rest = true) :
    checkPrimesChunks 1 (chunks00To04 ++ rest) = true :=
  checkPrimesChunks_cons_ok chunk00_ok <|
  checkPrimesChunks_cons_ok chunk01_ok <|
  checkPrimesChunks_cons_ok chunk02_ok <|
  checkPrimesChunks_cons_ok chunk03_ok <|
  checkPrimesChunks_cons_ok chunk04_ok <|
  hrest

end BuchstabSwitching.SieveInst.PrimeTable

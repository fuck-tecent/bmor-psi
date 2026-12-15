import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTableChecks

namespace BuchstabSwitching.SieveInst.PrimeTable

def chunk35Part0 : List ℕ := [
  18329, 18341, 18353, 18367, 18371, 18379, 18397, 18401, 18413, 18427, 18433, 18439,
  18443, 18451, 18457
]

private lemma chunk35Part0_ok :
    checkPrimesLoop 18313 chunk35Part0 = (true, 18457) := by decide

def chunk35Part1 : List ℕ := [
  18461, 18481, 18493, 18503, 18517, 18521, 18523, 18539, 18541, 18553, 18583, 18587,
  18593, 18617, 18637
]

private lemma chunk35Part1_ok :
    checkPrimesLoop 18457 chunk35Part1 = (true, 18637) := by decide

def chunk35Part2 : List ℕ := [
  18661, 18671, 18679
]

private lemma chunk35Part2_ok :
    checkPrimesLoop 18637 chunk35Part2 = (true, 18679) := by decide

def chunk35Part3 : List ℕ := [
  18691, 18701, 18713, 18719, 18731, 18743, 18749, 18757, 18773, 18787, 18793, 18797,
  18803, 18839, 18859
]

private lemma chunk35Part3_ok :
    checkPrimesLoop 18679 chunk35Part3 = (true, 18859) := by decide

def chunk35Part4 : List ℕ := [
  18869, 18899, 18911, 18913, 18917, 18919, 18947, 18959, 18973, 18979, 19001, 19009
]

private lemma chunk35Part4_ok :
    checkPrimesLoop 18859 chunk35Part4 = (true, 19009) := by decide

def chunk35 : List ℕ :=
  chunk35Part0 ++ chunk35Part1 ++ chunk35Part2 ++ chunk35Part3 ++ chunk35Part4

private lemma chunk35_ok :
    checkPrimesLoop 18313 chunk35 = (true, 19009) := by
  unfold chunk35
  exact checkPrimesLoop_append_ok (xs := chunk35Part0 ++ chunk35Part1 ++ chunk35Part2 ++ chunk35Part3) (ys := chunk35Part4)
      (checkPrimesLoop_append_ok (xs := chunk35Part0 ++ chunk35Part1 ++ chunk35Part2) (ys := chunk35Part3)
      (checkPrimesLoop_append_ok (xs := chunk35Part0 ++ chunk35Part1) (ys := chunk35Part2)
      (checkPrimesLoop_append_ok (xs := chunk35Part0) (ys := chunk35Part1)
      (chunk35Part0_ok) chunk35Part1_ok) chunk35Part2_ok) chunk35Part3_ok) chunk35Part4_ok

def chunk36Part0 : List ℕ := [
  19013, 19031, 19037, 19051, 19069, 19073, 19079, 19081, 19087, 19121, 19139, 19141,
  19157, 19163, 19181
]

private lemma chunk36Part0_ok :
    checkPrimesLoop 19009 chunk36Part0 = (true, 19181) := by decide

def chunk36Part1 : List ℕ := [
  19183, 19207, 19211, 19213
]

private lemma chunk36Part1_ok :
    checkPrimesLoop 19181 chunk36Part1 = (true, 19213) := by decide

def chunk36Part2 : List ℕ := [
  19219, 19231, 19237, 19249, 19259, 19267, 19273, 19289, 19301, 19309, 19319, 19333,
  19373, 19379, 19381
]

private lemma chunk36Part2_ok :
    checkPrimesLoop 19213 chunk36Part2 = (true, 19381) := by decide

def chunk36Part3 : List ℕ := [
  19387, 19391, 19403, 19417, 19421, 19423, 19427, 19429, 19433, 19441, 19447, 19457,
  19463, 19469, 19471
]

private lemma chunk36Part3_ok :
    checkPrimesLoop 19381 chunk36Part3 = (true, 19471) := by decide

def chunk36Part4 : List ℕ := [
  19477, 19483, 19489, 19501, 19507, 19531, 19541, 19543, 19553, 19559, 19571
]

private lemma chunk36Part4_ok :
    checkPrimesLoop 19471 chunk36Part4 = (true, 19571) := by decide

def chunk36 : List ℕ :=
  chunk36Part0 ++ chunk36Part1 ++ chunk36Part2 ++ chunk36Part3 ++ chunk36Part4

private lemma chunk36_ok :
    checkPrimesLoop 19009 chunk36 = (true, 19571) := by
  unfold chunk36
  exact checkPrimesLoop_append_ok (xs := chunk36Part0 ++ chunk36Part1 ++ chunk36Part2 ++ chunk36Part3) (ys := chunk36Part4)
      (checkPrimesLoop_append_ok (xs := chunk36Part0 ++ chunk36Part1 ++ chunk36Part2) (ys := chunk36Part3)
      (checkPrimesLoop_append_ok (xs := chunk36Part0 ++ chunk36Part1) (ys := chunk36Part2)
      (checkPrimesLoop_append_ok (xs := chunk36Part0) (ys := chunk36Part1)
      (chunk36Part0_ok) chunk36Part1_ok) chunk36Part2_ok) chunk36Part3_ok) chunk36Part4_ok

def chunk37Part0 : List ℕ := [
  19577, 19583, 19597, 19603, 19609
]

private lemma chunk37Part0_ok :
    checkPrimesLoop 19571 chunk37Part0 = (true, 19609) := by decide

def chunk37Part1 : List ℕ := [
  19661, 19681, 19687, 19697, 19699, 19709, 19717, 19727, 19739, 19751, 19753, 19759,
  19763, 19777, 19793
]

private lemma chunk37Part1_ok :
    checkPrimesLoop 19609 chunk37Part1 = (true, 19793) := by decide

def chunk37Part2 : List ℕ := [
  19801, 19813, 19819, 19841, 19843, 19853, 19861, 19867, 19889, 19891, 19913, 19919,
  19927, 19937, 19949
]

private lemma chunk37Part2_ok :
    checkPrimesLoop 19793 chunk37Part2 = (true, 19949) := by decide

def chunk37Part3 : List ℕ := [
  19961, 19963, 19973, 19979, 19991, 19993, 19997, 20011, 20021, 20023, 20029, 20047,
  20051, 20063, 20071
]

private lemma chunk37Part3_ok :
    checkPrimesLoop 19949 chunk37Part3 = (true, 20071) := by decide

def chunk37Part4 : List ℕ := [
  20089
]

private lemma chunk37Part4_ok :
    checkPrimesLoop 20071 chunk37Part4 = (true, 20089) := by decide

def chunk37Part5 : List ℕ := [
  20101, 20107, 20113, 20117, 20123, 20129, 20143, 20147, 20149
]

private lemma chunk37Part5_ok :
    checkPrimesLoop 20089 chunk37Part5 = (true, 20149) := by decide

def chunk37 : List ℕ :=
  chunk37Part0 ++ chunk37Part1 ++ chunk37Part2 ++ chunk37Part3 ++ chunk37Part4 ++ chunk37Part5

private lemma chunk37_ok :
    checkPrimesLoop 19571 chunk37 = (true, 20149) := by
  unfold chunk37
  exact checkPrimesLoop_append_ok (xs := chunk37Part0 ++ chunk37Part1 ++ chunk37Part2 ++ chunk37Part3 ++ chunk37Part4) (ys := chunk37Part5)
      (checkPrimesLoop_append_ok (xs := chunk37Part0 ++ chunk37Part1 ++ chunk37Part2 ++ chunk37Part3) (ys := chunk37Part4)
      (checkPrimesLoop_append_ok (xs := chunk37Part0 ++ chunk37Part1 ++ chunk37Part2) (ys := chunk37Part3)
      (checkPrimesLoop_append_ok (xs := chunk37Part0 ++ chunk37Part1) (ys := chunk37Part2)
      (checkPrimesLoop_append_ok (xs := chunk37Part0) (ys := chunk37Part1)
      (chunk37Part0_ok) chunk37Part1_ok) chunk37Part2_ok) chunk37Part3_ok) chunk37Part4_ok) chunk37Part5_ok

def chunk38Part0 : List ℕ := [
  20161, 20173, 20177, 20183, 20201, 20219, 20231, 20233, 20249, 20261, 20269, 20287,
  20297, 20323, 20327
]

private lemma chunk38Part0_ok :
    checkPrimesLoop 20149 chunk38Part0 = (true, 20327) := by decide

def chunk38Part1 : List ℕ := [
  20333, 20341, 20347, 20353, 20357, 20359, 20369, 20389, 20393, 20399, 20407, 20411,
  20431, 20441, 20443
]

private lemma chunk38Part1_ok :
    checkPrimesLoop 20327 chunk38Part1 = (true, 20443) := by decide

def chunk38Part2 : List ℕ := [
  20477, 20479, 20483, 20507, 20509, 20521, 20533
]

private lemma chunk38Part2_ok :
    checkPrimesLoop 20443 chunk38Part2 = (true, 20533) := by decide

def chunk38Part3 : List ℕ := [
  20543, 20549, 20551, 20563, 20593, 20599, 20611, 20627, 20639, 20641, 20663, 20681,
  20693, 20707, 20717
]

private lemma chunk38Part3_ok :
    checkPrimesLoop 20533 chunk38Part3 = (true, 20717) := by decide

def chunk38Part4 : List ℕ := [
  20719, 20731, 20743, 20747, 20749, 20753, 20759, 20771
]

private lemma chunk38Part4_ok :
    checkPrimesLoop 20717 chunk38Part4 = (true, 20771) := by decide

def chunk38 : List ℕ :=
  chunk38Part0 ++ chunk38Part1 ++ chunk38Part2 ++ chunk38Part3 ++ chunk38Part4

private lemma chunk38_ok :
    checkPrimesLoop 20149 chunk38 = (true, 20771) := by
  unfold chunk38
  exact checkPrimesLoop_append_ok (xs := chunk38Part0 ++ chunk38Part1 ++ chunk38Part2 ++ chunk38Part3) (ys := chunk38Part4)
      (checkPrimesLoop_append_ok (xs := chunk38Part0 ++ chunk38Part1 ++ chunk38Part2) (ys := chunk38Part3)
      (checkPrimesLoop_append_ok (xs := chunk38Part0 ++ chunk38Part1) (ys := chunk38Part2)
      (checkPrimesLoop_append_ok (xs := chunk38Part0) (ys := chunk38Part1)
      (chunk38Part0_ok) chunk38Part1_ok) chunk38Part2_ok) chunk38Part3_ok) chunk38Part4_ok

def chunk39Part0 : List ℕ := [
  20773, 20789, 20807, 20809, 20849, 20857, 20873, 20879, 20887, 20897, 20899, 20903,
  20921, 20929, 20939
]

private lemma chunk39Part0_ok :
    checkPrimesLoop 20771 chunk39Part0 = (true, 20939) := by decide

def chunk39Part1 : List ℕ := [
  20947, 20959, 20963, 20981, 20983, 21001, 21011, 21013
]

private lemma chunk39Part1_ok :
    checkPrimesLoop 20939 chunk39Part1 = (true, 21013) := by decide

def chunk39Part2 : List ℕ := [
  21017, 21019, 21023, 21031, 21059, 21061, 21067, 21089, 21101, 21107, 21121, 21139,
  21143, 21149, 21157
]

private lemma chunk39Part2_ok :
    checkPrimesLoop 21013 chunk39Part2 = (true, 21157) := by decide

def chunk39Part3 : List ℕ := [
  21163, 21169, 21179, 21187, 21191, 21193, 21211, 21221, 21227, 21247, 21269, 21277,
  21283, 21313, 21317
]

private lemma chunk39Part3_ok :
    checkPrimesLoop 21157 chunk39Part3 = (true, 21317) := by decide

def chunk39Part4 : List ℕ := [
  21319, 21323, 21341, 21347, 21377, 21379, 21383
]

private lemma chunk39Part4_ok :
    checkPrimesLoop 21317 chunk39Part4 = (true, 21383) := by decide

def chunk39 : List ℕ :=
  chunk39Part0 ++ chunk39Part1 ++ chunk39Part2 ++ chunk39Part3 ++ chunk39Part4

private lemma chunk39_ok :
    checkPrimesLoop 20771 chunk39 = (true, 21383) := by
  unfold chunk39
  exact checkPrimesLoop_append_ok (xs := chunk39Part0 ++ chunk39Part1 ++ chunk39Part2 ++ chunk39Part3) (ys := chunk39Part4)
      (checkPrimesLoop_append_ok (xs := chunk39Part0 ++ chunk39Part1 ++ chunk39Part2) (ys := chunk39Part3)
      (checkPrimesLoop_append_ok (xs := chunk39Part0 ++ chunk39Part1) (ys := chunk39Part2)
      (checkPrimesLoop_append_ok (xs := chunk39Part0) (ys := chunk39Part1)
      (chunk39Part0_ok) chunk39Part1_ok) chunk39Part2_ok) chunk39Part3_ok) chunk39Part4_ok

def chunks35To39 : List (List ℕ) :=
  [chunk35, chunk36, chunk37, chunk38, chunk39]

lemma chunks35To39_ok (rest : List (List ℕ))
    (hrest : checkPrimesChunks 21383 rest = true) :
    checkPrimesChunks 18313 (chunks35To39 ++ rest) = true :=
  checkPrimesChunks_cons_ok chunk35_ok <|
  checkPrimesChunks_cons_ok chunk36_ok <|
  checkPrimesChunks_cons_ok chunk37_ok <|
  checkPrimesChunks_cons_ok chunk38_ok <|
  checkPrimesChunks_cons_ok chunk39_ok <|
  hrest

end BuchstabSwitching.SieveInst.PrimeTable

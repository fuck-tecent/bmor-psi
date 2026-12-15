import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTableChecks

namespace BuchstabSwitching.SieveInst.PrimeTable

def chunk30Part0 : List ℕ := [
  15413, 15427, 15439, 15443, 15451, 15461, 15467, 15473, 15493, 15497, 15511
]

private lemma chunk30Part0_ok :
    checkPrimesLoop 15401 chunk30Part0 = (true, 15511) := by decide

def chunk30Part1 : List ℕ := [
  15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641,
  15643, 15647, 15649
]

private lemma chunk30Part1_ok :
    checkPrimesLoop 15511 chunk30Part1 = (true, 15649) := by decide

def chunk30Part2 : List ℕ := [
  15661, 15667, 15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761,
  15767, 15773, 15787
]

private lemma chunk30Part2_ok :
    checkPrimesLoop 15649 chunk30Part2 = (true, 15787) := by decide

def chunk30Part3 : List ℕ := [
  15791, 15797, 15803, 15809, 15817, 15823, 15859, 15877, 15881, 15887, 15889, 15901,
  15907, 15913, 15919
]

private lemma chunk30Part3_ok :
    checkPrimesLoop 15787 chunk30Part3 = (true, 15919) := by decide

def chunk30Part4 : List ℕ := [
  15923
]

private lemma chunk30Part4_ok :
    checkPrimesLoop 15919 chunk30Part4 = (true, 15923) := by decide

def chunk30Part5 : List ℕ := [
  15937, 15959, 15971
]

private lemma chunk30Part5_ok :
    checkPrimesLoop 15923 chunk30Part5 = (true, 15971) := by decide

def chunk30 : List ℕ :=
  chunk30Part0 ++ chunk30Part1 ++ chunk30Part2 ++ chunk30Part3 ++ chunk30Part4 ++ chunk30Part5

private lemma chunk30_ok :
    checkPrimesLoop 15401 chunk30 = (true, 15971) := by
  unfold chunk30
  exact checkPrimesLoop_append_ok (xs := chunk30Part0 ++ chunk30Part1 ++ chunk30Part2 ++ chunk30Part3 ++ chunk30Part4) (ys := chunk30Part5)
      (checkPrimesLoop_append_ok (xs := chunk30Part0 ++ chunk30Part1 ++ chunk30Part2 ++ chunk30Part3) (ys := chunk30Part4)
      (checkPrimesLoop_append_ok (xs := chunk30Part0 ++ chunk30Part1 ++ chunk30Part2) (ys := chunk30Part3)
      (checkPrimesLoop_append_ok (xs := chunk30Part0 ++ chunk30Part1) (ys := chunk30Part2)
      (checkPrimesLoop_append_ok (xs := chunk30Part0) (ys := chunk30Part1)
      (chunk30Part0_ok) chunk30Part1_ok) chunk30Part2_ok) chunk30Part3_ok) chunk30Part4_ok) chunk30Part5_ok

def chunk31Part0 : List ℕ := [
  15973, 15991, 16001, 16007, 16033, 16057, 16061, 16063, 16067, 16069, 16073, 16087,
  16091, 16097, 16103
]

private lemma chunk31Part0_ok :
    checkPrimesLoop 15971 chunk31Part0 = (true, 16103) := by decide

def chunk31Part1 : List ℕ := [
  16111, 16127, 16139, 16141, 16183, 16187, 16189, 16193, 16217, 16223, 16229, 16231,
  16249, 16253, 16267
]

private lemma chunk31Part1_ok :
    checkPrimesLoop 16103 chunk31Part1 = (true, 16267) := by decide

def chunk31Part2 : List ℕ := [
  16273, 16301, 16319, 16333, 16339, 16349, 16361, 16363, 16369, 16381, 16411, 16417,
  16421
]

private lemma chunk31Part2_ok :
    checkPrimesLoop 16267 chunk31Part2 = (true, 16421) := by decide

def chunk31Part3 : List ℕ := [
  16427, 16433, 16447, 16451, 16453, 16477, 16481, 16487, 16493, 16519, 16529, 16547,
  16553, 16561, 16567
]

private lemma chunk31Part3_ok :
    checkPrimesLoop 16421 chunk31Part3 = (true, 16567) := by decide

def chunk31Part4 : List ℕ := [
  16573, 16603
]

private lemma chunk31Part4_ok :
    checkPrimesLoop 16567 chunk31Part4 = (true, 16603) := by decide

def chunk31 : List ℕ :=
  chunk31Part0 ++ chunk31Part1 ++ chunk31Part2 ++ chunk31Part3 ++ chunk31Part4

private lemma chunk31_ok :
    checkPrimesLoop 15971 chunk31 = (true, 16603) := by
  unfold chunk31
  exact checkPrimesLoop_append_ok (xs := chunk31Part0 ++ chunk31Part1 ++ chunk31Part2 ++ chunk31Part3) (ys := chunk31Part4)
      (checkPrimesLoop_append_ok (xs := chunk31Part0 ++ chunk31Part1 ++ chunk31Part2) (ys := chunk31Part3)
      (checkPrimesLoop_append_ok (xs := chunk31Part0 ++ chunk31Part1) (ys := chunk31Part2)
      (checkPrimesLoop_append_ok (xs := chunk31Part0) (ys := chunk31Part1)
      (chunk31Part0_ok) chunk31Part1_ok) chunk31Part2_ok) chunk31Part3_ok) chunk31Part4_ok

def chunk32Part0 : List ℕ := [
  16607, 16619, 16631, 16633, 16649, 16651, 16657, 16661, 16673, 16691, 16693, 16699,
  16703, 16729, 16741
]

private lemma chunk32Part0_ok :
    checkPrimesLoop 16603 chunk32Part0 = (true, 16741) := by decide

def chunk32Part1 : List ℕ := [
  16747, 16759, 16763, 16787, 16811, 16823, 16829, 16831, 16843, 16871, 16879, 16883,
  16889, 16901
]

private lemma chunk32Part1_ok :
    checkPrimesLoop 16741 chunk32Part1 = (true, 16901) := by decide

def chunk32Part2 : List ℕ := [
  16903, 16921, 16927, 16931, 16937, 16943, 16963, 16979, 16981, 16987, 16993, 17011,
  17021, 17027, 17029
]

private lemma chunk32Part2_ok :
    checkPrimesLoop 16901 chunk32Part2 = (true, 17029) := by decide

def chunk32Part3 : List ℕ := [
  17033, 17041, 17047, 17053, 17077, 17093, 17099, 17107, 17117, 17123, 17137, 17159,
  17167, 17183, 17189
]

private lemma chunk32Part3_ok :
    checkPrimesLoop 17029 chunk32Part3 = (true, 17189) := by decide

def chunk32Part4 : List ℕ := [
  17191
]

private lemma chunk32Part4_ok :
    checkPrimesLoop 17189 chunk32Part4 = (true, 17191) := by decide

def chunk32 : List ℕ :=
  chunk32Part0 ++ chunk32Part1 ++ chunk32Part2 ++ chunk32Part3 ++ chunk32Part4

private lemma chunk32_ok :
    checkPrimesLoop 16603 chunk32 = (true, 17191) := by
  unfold chunk32
  exact checkPrimesLoop_append_ok (xs := chunk32Part0 ++ chunk32Part1 ++ chunk32Part2 ++ chunk32Part3) (ys := chunk32Part4)
      (checkPrimesLoop_append_ok (xs := chunk32Part0 ++ chunk32Part1 ++ chunk32Part2) (ys := chunk32Part3)
      (checkPrimesLoop_append_ok (xs := chunk32Part0 ++ chunk32Part1) (ys := chunk32Part2)
      (checkPrimesLoop_append_ok (xs := chunk32Part0) (ys := chunk32Part1)
      (chunk32Part0_ok) chunk32Part1_ok) chunk32Part2_ok) chunk32Part3_ok) chunk32Part4_ok

def chunk33Part0 : List ℕ := [
  17203, 17207, 17209, 17231, 17239, 17257, 17291, 17293, 17299, 17317, 17321, 17327,
  17333, 17341, 17351
]

private lemma chunk33Part0_ok :
    checkPrimesLoop 17191 chunk33Part0 = (true, 17351) := by decide

def chunk33Part1 : List ℕ := [
  17359, 17377, 17383, 17387, 17389, 17393, 17401, 17417, 17419, 17431, 17443, 17449,
  17467, 17471, 17477
]

private lemma chunk33Part1_ok :
    checkPrimesLoop 17351 chunk33Part1 = (true, 17477) := by decide

def chunk33Part2 : List ℕ := [
  17483, 17489, 17491, 17497, 17509, 17519, 17539, 17551, 17569, 17573, 17579, 17581,
  17597, 17599, 17609
]

private lemma chunk33Part2_ok :
    checkPrimesLoop 17477 chunk33Part2 = (true, 17609) := by decide

def chunk33Part3 : List ℕ := [
  17623, 17627, 17657, 17659, 17669, 17681, 17683, 17707, 17713, 17729, 17737, 17747,
  17749, 17761, 17783
]

private lemma chunk33Part3_ok :
    checkPrimesLoop 17609 chunk33Part3 = (true, 17783) := by decide

def chunk33 : List ℕ :=
  chunk33Part0 ++ chunk33Part1 ++ chunk33Part2 ++ chunk33Part3

private lemma chunk33_ok :
    checkPrimesLoop 17191 chunk33 = (true, 17783) := by
  unfold chunk33
  exact checkPrimesLoop_append_ok (xs := chunk33Part0 ++ chunk33Part1 ++ chunk33Part2) (ys := chunk33Part3)
      (checkPrimesLoop_append_ok (xs := chunk33Part0 ++ chunk33Part1) (ys := chunk33Part2)
      (checkPrimesLoop_append_ok (xs := chunk33Part0) (ys := chunk33Part1)
      (chunk33Part0_ok) chunk33Part1_ok) chunk33Part2_ok) chunk33Part3_ok

def chunk34Part0 : List ℕ := [
  17789
]

private lemma chunk34Part0_ok :
    checkPrimesLoop 17783 chunk34Part0 = (true, 17789) := by decide

def chunk34Part1 : List ℕ := [
  17791, 17807, 17827, 17837, 17839, 17851, 17863, 17881, 17891, 17903, 17909, 17911,
  17921, 17923, 17929
]

private lemma chunk34Part1_ok :
    checkPrimesLoop 17789 chunk34Part1 = (true, 17929) := by decide

def chunk34Part2 : List ℕ := [
  17939, 17957, 17959, 17971, 17977, 17981, 17987, 17989, 18013, 18041, 18043, 18047,
  18049, 18059, 18061
]

private lemma chunk34Part2_ok :
    checkPrimesLoop 17929 chunk34Part2 = (true, 18061) := by decide

def chunk34Part3 : List ℕ := [
  18077, 18089, 18097, 18119, 18121, 18127, 18131, 18133, 18143, 18149, 18169, 18181,
  18191, 18199, 18211
]

private lemma chunk34Part3_ok :
    checkPrimesLoop 18061 chunk34Part3 = (true, 18211) := by decide

def chunk34Part4 : List ℕ := [
  18217
]

private lemma chunk34Part4_ok :
    checkPrimesLoop 18211 chunk34Part4 = (true, 18217) := by decide

def chunk34Part5 : List ℕ := [
  18223, 18229, 18233, 18251, 18253, 18257, 18269, 18287, 18289, 18301, 18307, 18311,
  18313
]

private lemma chunk34Part5_ok :
    checkPrimesLoop 18217 chunk34Part5 = (true, 18313) := by decide

def chunk34 : List ℕ :=
  chunk34Part0 ++ chunk34Part1 ++ chunk34Part2 ++ chunk34Part3 ++ chunk34Part4 ++ chunk34Part5

private lemma chunk34_ok :
    checkPrimesLoop 17783 chunk34 = (true, 18313) := by
  unfold chunk34
  exact checkPrimesLoop_append_ok (xs := chunk34Part0 ++ chunk34Part1 ++ chunk34Part2 ++ chunk34Part3 ++ chunk34Part4) (ys := chunk34Part5)
      (checkPrimesLoop_append_ok (xs := chunk34Part0 ++ chunk34Part1 ++ chunk34Part2 ++ chunk34Part3) (ys := chunk34Part4)
      (checkPrimesLoop_append_ok (xs := chunk34Part0 ++ chunk34Part1 ++ chunk34Part2) (ys := chunk34Part3)
      (checkPrimesLoop_append_ok (xs := chunk34Part0 ++ chunk34Part1) (ys := chunk34Part2)
      (checkPrimesLoop_append_ok (xs := chunk34Part0) (ys := chunk34Part1)
      (chunk34Part0_ok) chunk34Part1_ok) chunk34Part2_ok) chunk34Part3_ok) chunk34Part4_ok) chunk34Part5_ok

def chunks30To34 : List (List ℕ) :=
  [chunk30, chunk31, chunk32, chunk33, chunk34]

lemma chunks30To34_ok (rest : List (List ℕ))
    (hrest : checkPrimesChunks 18313 rest = true) :
    checkPrimesChunks 15401 (chunks30To34 ++ rest) = true :=
  checkPrimesChunks_cons_ok chunk30_ok <|
  checkPrimesChunks_cons_ok chunk31_ok <|
  checkPrimesChunks_cons_ok chunk32_ok <|
  checkPrimesChunks_cons_ok chunk33_ok <|
  checkPrimesChunks_cons_ok chunk34_ok <|
  hrest

end BuchstabSwitching.SieveInst.PrimeTable

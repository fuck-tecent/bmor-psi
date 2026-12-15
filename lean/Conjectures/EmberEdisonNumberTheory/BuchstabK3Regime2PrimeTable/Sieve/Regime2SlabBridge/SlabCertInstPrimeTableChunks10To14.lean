import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTableChecks

namespace BuchstabSwitching.SieveInst.PrimeTable

def chunk10Part0 : List ℕ := [
  4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513
]

private lemma chunk10Part0_ok :
    checkPrimesLoop 4409 chunk10Part0 = (true, 4513) := by decide

def chunk10Part1 : List ℕ := [
  4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621,
  4637, 4639, 4643
]

private lemma chunk10Part1_ok :
    checkPrimesLoop 4513 chunk10Part1 = (true, 4643) := by decide

def chunk10Part2 : List ℕ := [
  4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733,
  4751, 4759, 4783
]

private lemma chunk10Part2_ok :
    checkPrimesLoop 4643 chunk10Part2 = (true, 4783) := by decide

def chunk10Part3 : List ℕ := [
  4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889,
  4903, 4909, 4919
]

private lemma chunk10Part3_ok :
    checkPrimesLoop 4783 chunk10Part3 = (true, 4919) := by decide

def chunk10Part4 : List ℕ := [
  4931, 4933
]

private lemma chunk10Part4_ok :
    checkPrimesLoop 4919 chunk10Part4 = (true, 4933) := by decide

def chunk10Part5 : List ℕ := [
  4937
]

private lemma chunk10Part5_ok :
    checkPrimesLoop 4933 chunk10Part5 = (true, 4937) := by decide

def chunk10 : List ℕ :=
  chunk10Part0 ++ chunk10Part1 ++ chunk10Part2 ++ chunk10Part3 ++ chunk10Part4 ++ chunk10Part5

private lemma chunk10_ok :
    checkPrimesLoop 4409 chunk10 = (true, 4937) := by
  unfold chunk10
  exact checkPrimesLoop_append_ok (xs := chunk10Part0 ++ chunk10Part1 ++ chunk10Part2 ++ chunk10Part3 ++ chunk10Part4) (ys := chunk10Part5)
      (checkPrimesLoop_append_ok (xs := chunk10Part0 ++ chunk10Part1 ++ chunk10Part2 ++ chunk10Part3) (ys := chunk10Part4)
      (checkPrimesLoop_append_ok (xs := chunk10Part0 ++ chunk10Part1 ++ chunk10Part2) (ys := chunk10Part3)
      (checkPrimesLoop_append_ok (xs := chunk10Part0 ++ chunk10Part1) (ys := chunk10Part2)
      (checkPrimesLoop_append_ok (xs := chunk10Part0) (ys := chunk10Part1)
      (chunk10Part0_ok) chunk10Part1_ok) chunk10Part2_ok) chunk10Part3_ok) chunk10Part4_ok) chunk10Part5_ok

def chunk11Part0 : List ℕ := [
  4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011,
  5021, 5023, 5039
]

private lemma chunk11Part0_ok :
    checkPrimesLoop 4937 chunk11Part0 = (true, 5039) := by decide

def chunk11Part1 : List ℕ := [
  5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153,
  5167, 5171, 5179
]

private lemma chunk11Part1_ok :
    checkPrimesLoop 5039 chunk11Part1 = (true, 5179) := by decide

def chunk11Part2 : List ℕ := [
  5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297,
  5303, 5309, 5323
]

private lemma chunk11Part2_ok :
    checkPrimesLoop 5179 chunk11Part2 = (true, 5323) := by decide

def chunk11Part3 : List ℕ := [
  5333
]

private lemma chunk11Part3_ok :
    checkPrimesLoop 5323 chunk11Part3 = (true, 5333) := by decide

def chunk11Part4 : List ℕ := [
  5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437,
  5441, 5443
]

private lemma chunk11Part4_ok :
    checkPrimesLoop 5333 chunk11Part4 = (true, 5443) := by decide

def chunk11 : List ℕ :=
  chunk11Part0 ++ chunk11Part1 ++ chunk11Part2 ++ chunk11Part3 ++ chunk11Part4

private lemma chunk11_ok :
    checkPrimesLoop 4937 chunk11 = (true, 5443) := by
  unfold chunk11
  exact checkPrimesLoop_append_ok (xs := chunk11Part0 ++ chunk11Part1 ++ chunk11Part2 ++ chunk11Part3) (ys := chunk11Part4)
      (checkPrimesLoop_append_ok (xs := chunk11Part0 ++ chunk11Part1 ++ chunk11Part2) (ys := chunk11Part3)
      (checkPrimesLoop_append_ok (xs := chunk11Part0 ++ chunk11Part1) (ys := chunk11Part2)
      (checkPrimesLoop_append_ok (xs := chunk11Part0) (ys := chunk11Part1)
      (chunk11Part0_ok) chunk11Part1_ok) chunk11Part2_ok) chunk11Part3_ok) chunk11Part4_ok

def chunk12Part0 : List ℕ := [
  5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531,
  5557, 5563, 5569
]

private lemma chunk12Part0_ok :
    checkPrimesLoop 5443 chunk12Part0 = (true, 5569) := by decide

def chunk12Part1 : List ℕ := [
  5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669,
  5683, 5689, 5693
]

private lemma chunk12Part1_ok :
    checkPrimesLoop 5569 chunk12Part1 = (true, 5693) := by decide

def chunk12Part2 : List ℕ := [
  5701, 5711, 5717
]

private lemma chunk12Part2_ok :
    checkPrimesLoop 5693 chunk12Part2 = (true, 5717) := by decide

def chunk12Part3 : List ℕ := [
  5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827,
  5839, 5843, 5849
]

private lemma chunk12Part3_ok :
    checkPrimesLoop 5717 chunk12Part3 = (true, 5849) := by decide

def chunk12Part4 : List ℕ := [
  5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939
]

private lemma chunk12Part4_ok :
    checkPrimesLoop 5849 chunk12Part4 = (true, 5939) := by decide

def chunk12 : List ℕ :=
  chunk12Part0 ++ chunk12Part1 ++ chunk12Part2 ++ chunk12Part3 ++ chunk12Part4

private lemma chunk12_ok :
    checkPrimesLoop 5443 chunk12 = (true, 5939) := by
  unfold chunk12
  exact checkPrimesLoop_append_ok (xs := chunk12Part0 ++ chunk12Part1 ++ chunk12Part2 ++ chunk12Part3) (ys := chunk12Part4)
      (checkPrimesLoop_append_ok (xs := chunk12Part0 ++ chunk12Part1 ++ chunk12Part2) (ys := chunk12Part3)
      (checkPrimesLoop_append_ok (xs := chunk12Part0 ++ chunk12Part1) (ys := chunk12Part2)
      (checkPrimesLoop_append_ok (xs := chunk12Part0) (ys := chunk12Part1)
      (chunk12Part0_ok) chunk12Part1_ok) chunk12Part2_ok) chunk12Part3_ok) chunk12Part4_ok

def chunk13Part0 : List ℕ := [
  5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073,
  6079, 6089, 6091
]

private lemma chunk13Part0_ok :
    checkPrimesLoop 5939 chunk13Part0 = (true, 6091) := by decide

def chunk13Part1 : List ℕ := [
  6101, 6113, 6121, 6131
]

private lemma chunk13Part1_ok :
    checkPrimesLoop 6091 chunk13Part1 = (true, 6131) := by decide

def chunk13Part2 : List ℕ := [
  6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229,
  6247, 6257, 6263
]

private lemma chunk13Part2_ok :
    checkPrimesLoop 6131 chunk13Part2 = (true, 6263) := by decide

def chunk13Part3 : List ℕ := [
  6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343,
  6353, 6359, 6361
]

private lemma chunk13Part3_ok :
    checkPrimesLoop 6263 chunk13Part3 = (true, 6361) := by decide

def chunk13Part4 : List ℕ := [
  6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473
]

private lemma chunk13Part4_ok :
    checkPrimesLoop 6361 chunk13Part4 = (true, 6473) := by decide

def chunk13 : List ℕ :=
  chunk13Part0 ++ chunk13Part1 ++ chunk13Part2 ++ chunk13Part3 ++ chunk13Part4

private lemma chunk13_ok :
    checkPrimesLoop 5939 chunk13 = (true, 6473) := by
  unfold chunk13
  exact checkPrimesLoop_append_ok (xs := chunk13Part0 ++ chunk13Part1 ++ chunk13Part2 ++ chunk13Part3) (ys := chunk13Part4)
      (checkPrimesLoop_append_ok (xs := chunk13Part0 ++ chunk13Part1 ++ chunk13Part2) (ys := chunk13Part3)
      (checkPrimesLoop_append_ok (xs := chunk13Part0 ++ chunk13Part1) (ys := chunk13Part2)
      (checkPrimesLoop_append_ok (xs := chunk13Part0) (ys := chunk13Part1)
      (chunk13Part0_ok) chunk13Part1_ok) chunk13Part2_ok) chunk13Part3_ok) chunk13Part4_ok

def chunk14Part0 : List ℕ := [
  6481, 6491, 6521, 6529, 6547
]

private lemma chunk14Part0_ok :
    checkPrimesLoop 6473 chunk14Part0 = (true, 6547) := by decide

def chunk14Part1 : List ℕ := [
  6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653,
  6659, 6661, 6673
]

private lemma chunk14Part1_ok :
    checkPrimesLoop 6547 chunk14Part1 = (true, 6673) := by decide

def chunk14Part2 : List ℕ := [
  6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779,
  6781, 6791, 6793
]

private lemma chunk14Part2_ok :
    checkPrimesLoop 6673 chunk14Part2 = (true, 6793) := by decide

def chunk14Part3 : List ℕ := [
  6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899,
  6907, 6911, 6917
]

private lemma chunk14Part3_ok :
    checkPrimesLoop 6793 chunk14Part3 = (true, 6917) := by decide

def chunk14Part4 : List ℕ := [
  6947
]

private lemma chunk14Part4_ok :
    checkPrimesLoop 6917 chunk14Part4 = (true, 6947) := by decide

def chunk14Part5 : List ℕ := [
  6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997
]

private lemma chunk14Part5_ok :
    checkPrimesLoop 6947 chunk14Part5 = (true, 6997) := by decide

def chunk14 : List ℕ :=
  chunk14Part0 ++ chunk14Part1 ++ chunk14Part2 ++ chunk14Part3 ++ chunk14Part4 ++ chunk14Part5

private lemma chunk14_ok :
    checkPrimesLoop 6473 chunk14 = (true, 6997) := by
  unfold chunk14
  exact checkPrimesLoop_append_ok (xs := chunk14Part0 ++ chunk14Part1 ++ chunk14Part2 ++ chunk14Part3 ++ chunk14Part4) (ys := chunk14Part5)
      (checkPrimesLoop_append_ok (xs := chunk14Part0 ++ chunk14Part1 ++ chunk14Part2 ++ chunk14Part3) (ys := chunk14Part4)
      (checkPrimesLoop_append_ok (xs := chunk14Part0 ++ chunk14Part1 ++ chunk14Part2) (ys := chunk14Part3)
      (checkPrimesLoop_append_ok (xs := chunk14Part0 ++ chunk14Part1) (ys := chunk14Part2)
      (checkPrimesLoop_append_ok (xs := chunk14Part0) (ys := chunk14Part1)
      (chunk14Part0_ok) chunk14Part1_ok) chunk14Part2_ok) chunk14Part3_ok) chunk14Part4_ok) chunk14Part5_ok

def chunks10To14 : List (List ℕ) :=
  [chunk10, chunk11, chunk12, chunk13, chunk14]

lemma chunks10To14_ok (rest : List (List ℕ))
    (hrest : checkPrimesChunks 6997 rest = true) :
    checkPrimesChunks 4409 (chunks10To14 ++ rest) = true :=
  checkPrimesChunks_cons_ok chunk10_ok <|
  checkPrimesChunks_cons_ok chunk11_ok <|
  checkPrimesChunks_cons_ok chunk12_ok <|
  checkPrimesChunks_cons_ok chunk13_ok <|
  checkPrimesChunks_cons_ok chunk14_ok <|
  hrest

end BuchstabSwitching.SieveInst.PrimeTable

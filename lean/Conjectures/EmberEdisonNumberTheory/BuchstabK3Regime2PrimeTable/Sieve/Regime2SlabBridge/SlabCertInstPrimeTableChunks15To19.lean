import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTableChecks

namespace BuchstabSwitching.SieveInst.PrimeTable

def chunk15Part0 : List ℕ := [
  7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121,
  7127, 7129, 7151
]

private lemma chunk15Part0_ok :
    checkPrimesLoop 6997 chunk15Part0 = (true, 7151) := by decide

def chunk15Part1 : List ℕ := [
  7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247,
  7253, 7283, 7297
]

private lemma chunk15Part1_ok :
    checkPrimesLoop 7151 chunk15Part1 = (true, 7297) := by decide

def chunk15Part2 : List ℕ := [
  7307, 7309, 7321, 7331, 7333, 7349, 7351
]

private lemma chunk15Part2_ok :
    checkPrimesLoop 7297 chunk15Part2 = (true, 7351) := by decide

def chunk15Part3 : List ℕ := [
  7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489,
  7499, 7507, 7517
]

private lemma chunk15Part3_ok :
    checkPrimesLoop 7351 chunk15Part3 = (true, 7517) := by decide

def chunk15Part4 : List ℕ := [
  7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561
]

private lemma chunk15Part4_ok :
    checkPrimesLoop 7517 chunk15Part4 = (true, 7561) := by decide

def chunk15 : List ℕ :=
  chunk15Part0 ++ chunk15Part1 ++ chunk15Part2 ++ chunk15Part3 ++ chunk15Part4

private lemma chunk15_ok :
    checkPrimesLoop 6997 chunk15 = (true, 7561) := by
  unfold chunk15
  exact checkPrimesLoop_append_ok (xs := chunk15Part0 ++ chunk15Part1 ++ chunk15Part2 ++ chunk15Part3) (ys := chunk15Part4)
      (checkPrimesLoop_append_ok (xs := chunk15Part0 ++ chunk15Part1 ++ chunk15Part2) (ys := chunk15Part3)
      (checkPrimesLoop_append_ok (xs := chunk15Part0 ++ chunk15Part1) (ys := chunk15Part2)
      (checkPrimesLoop_append_ok (xs := chunk15Part0) (ys := chunk15Part1)
      (chunk15Part0_ok) chunk15Part1_ok) chunk15Part2_ok) chunk15Part3_ok) chunk15Part4_ok

def chunk16Part0 : List ℕ := [
  7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669,
  7673, 7681, 7687
]

private lemma chunk16Part0_ok :
    checkPrimesLoop 7561 chunk16Part0 = (true, 7687) := by decide

def chunk16Part1 : List ℕ := [
  7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753
]

private lemma chunk16Part1_ok :
    checkPrimesLoop 7687 chunk16Part1 = (true, 7753) := by decide

def chunk16Part2 : List ℕ := [
  7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877,
  7879, 7883, 7901
]

private lemma chunk16Part2_ok :
    checkPrimesLoop 7753 chunk16Part2 = (true, 7901) := by decide

def chunk16Part3 : List ℕ := [
  7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017,
  8039, 8053, 8059
]

private lemma chunk16Part3_ok :
    checkPrimesLoop 7901 chunk16Part3 = (true, 8059) := by decide

def chunk16Part4 : List ℕ := [
  8069, 8081, 8087, 8089, 8093, 8101, 8111
]

private lemma chunk16Part4_ok :
    checkPrimesLoop 8059 chunk16Part4 = (true, 8111) := by decide

def chunk16 : List ℕ :=
  chunk16Part0 ++ chunk16Part1 ++ chunk16Part2 ++ chunk16Part3 ++ chunk16Part4

private lemma chunk16_ok :
    checkPrimesLoop 7561 chunk16 = (true, 8111) := by
  unfold chunk16
  exact checkPrimesLoop_append_ok (xs := chunk16Part0 ++ chunk16Part1 ++ chunk16Part2 ++ chunk16Part3) (ys := chunk16Part4)
      (checkPrimesLoop_append_ok (xs := chunk16Part0 ++ chunk16Part1 ++ chunk16Part2) (ys := chunk16Part3)
      (checkPrimesLoop_append_ok (xs := chunk16Part0 ++ chunk16Part1) (ys := chunk16Part2)
      (checkPrimesLoop_append_ok (xs := chunk16Part0) (ys := chunk16Part1)
      (chunk16Part0_ok) chunk16Part1_ok) chunk16Part2_ok) chunk16Part3_ok) chunk16Part4_ok

def chunk17Part0 : List ℕ := [
  8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209
]

private lemma chunk17Part0_ok :
    checkPrimesLoop 8111 chunk17Part0 = (true, 8209) := by decide

def chunk17Part1 : List ℕ := [
  8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293,
  8297, 8311, 8317
]

private lemma chunk17Part1_ok :
    checkPrimesLoop 8209 chunk17Part1 = (true, 8317) := by decide

def chunk17Part2 : List ℕ := [
  8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443,
  8447, 8461, 8467
]

private lemma chunk17Part2_ok :
    checkPrimesLoop 8317 chunk17Part2 = (true, 8467) := by decide

def chunk17Part3 : List ℕ := [
  8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599,
  8609, 8623, 8627
]

private lemma chunk17Part3_ok :
    checkPrimesLoop 8467 chunk17Part3 = (true, 8627) := by decide

def chunk17Part4 : List ℕ := [
  8629
]

private lemma chunk17Part4_ok :
    checkPrimesLoop 8627 chunk17Part4 = (true, 8629) := by decide

def chunk17Part5 : List ℕ := [
  8641, 8647, 8663, 8669, 8677
]

private lemma chunk17Part5_ok :
    checkPrimesLoop 8629 chunk17Part5 = (true, 8677) := by decide

def chunk17 : List ℕ :=
  chunk17Part0 ++ chunk17Part1 ++ chunk17Part2 ++ chunk17Part3 ++ chunk17Part4 ++ chunk17Part5

private lemma chunk17_ok :
    checkPrimesLoop 8111 chunk17 = (true, 8677) := by
  unfold chunk17
  exact checkPrimesLoop_append_ok (xs := chunk17Part0 ++ chunk17Part1 ++ chunk17Part2 ++ chunk17Part3 ++ chunk17Part4) (ys := chunk17Part5)
      (checkPrimesLoop_append_ok (xs := chunk17Part0 ++ chunk17Part1 ++ chunk17Part2 ++ chunk17Part3) (ys := chunk17Part4)
      (checkPrimesLoop_append_ok (xs := chunk17Part0 ++ chunk17Part1 ++ chunk17Part2) (ys := chunk17Part3)
      (checkPrimesLoop_append_ok (xs := chunk17Part0 ++ chunk17Part1) (ys := chunk17Part2)
      (checkPrimesLoop_append_ok (xs := chunk17Part0) (ys := chunk17Part1)
      (chunk17Part0_ok) chunk17Part1_ok) chunk17Part2_ok) chunk17Part3_ok) chunk17Part4_ok) chunk17Part5_ok

def chunk18Part0 : List ℕ := [
  8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753,
  8761, 8779, 8783
]

private lemma chunk18Part0_ok :
    checkPrimesLoop 8677 chunk18Part0 = (true, 8783) := by decide

def chunk18Part1 : List ℕ := [
  8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887,
  8893, 8923, 8929
]

private lemma chunk18Part1_ok :
    checkPrimesLoop 8783 chunk18Part1 = (true, 8929) := by decide

def chunk18Part2 : List ℕ := [
  8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013
]

private lemma chunk18Part2_ok :
    checkPrimesLoop 8929 chunk18Part2 = (true, 9013) := by decide

def chunk18Part3 : List ℕ := [
  9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137,
  9151, 9157, 9161
]

private lemma chunk18Part3_ok :
    checkPrimesLoop 9013 chunk18Part3 = (true, 9161) := by decide

def chunk18Part4 : List ℕ := [
  9173, 9181, 9187, 9199
]

private lemma chunk18Part4_ok :
    checkPrimesLoop 9161 chunk18Part4 = (true, 9199) := by decide

def chunk18 : List ℕ :=
  chunk18Part0 ++ chunk18Part1 ++ chunk18Part2 ++ chunk18Part3 ++ chunk18Part4

private lemma chunk18_ok :
    checkPrimesLoop 8677 chunk18 = (true, 9199) := by
  unfold chunk18
  exact checkPrimesLoop_append_ok (xs := chunk18Part0 ++ chunk18Part1 ++ chunk18Part2 ++ chunk18Part3) (ys := chunk18Part4)
      (checkPrimesLoop_append_ok (xs := chunk18Part0 ++ chunk18Part1 ++ chunk18Part2) (ys := chunk18Part3)
      (checkPrimesLoop_append_ok (xs := chunk18Part0 ++ chunk18Part1) (ys := chunk18Part2)
      (checkPrimesLoop_append_ok (xs := chunk18Part0) (ys := chunk18Part1)
      (chunk18Part0_ok) chunk18Part1_ok) chunk18Part2_ok) chunk18Part3_ok) chunk18Part4_ok

def chunk19Part0 : List ℕ := [
  9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311,
  9319, 9323, 9337
]

private lemma chunk19Part0_ok :
    checkPrimesLoop 9199 chunk19Part0 = (true, 9337) := by decide

def chunk19Part1 : List ℕ := [
  9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431
]

private lemma chunk19Part1_ok :
    checkPrimesLoop 9337 chunk19Part1 = (true, 9431) := by decide

def chunk19Part2 : List ℕ := [
  9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521,
  9533, 9539, 9547
]

private lemma chunk19Part2_ok :
    checkPrimesLoop 9431 chunk19Part2 = (true, 9547) := by decide

def chunk19Part3 : List ℕ := [
  9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677,
  9679, 9689, 9697
]

private lemma chunk19Part3_ok :
    checkPrimesLoop 9547 chunk19Part3 = (true, 9697) := by decide

def chunk19Part4 : List ℕ := [
  9719, 9721, 9733
]

private lemma chunk19Part4_ok :
    checkPrimesLoop 9697 chunk19Part4 = (true, 9733) := by decide

def chunk19 : List ℕ :=
  chunk19Part0 ++ chunk19Part1 ++ chunk19Part2 ++ chunk19Part3 ++ chunk19Part4

private lemma chunk19_ok :
    checkPrimesLoop 9199 chunk19 = (true, 9733) := by
  unfold chunk19
  exact checkPrimesLoop_append_ok (xs := chunk19Part0 ++ chunk19Part1 ++ chunk19Part2 ++ chunk19Part3) (ys := chunk19Part4)
      (checkPrimesLoop_append_ok (xs := chunk19Part0 ++ chunk19Part1 ++ chunk19Part2) (ys := chunk19Part3)
      (checkPrimesLoop_append_ok (xs := chunk19Part0 ++ chunk19Part1) (ys := chunk19Part2)
      (checkPrimesLoop_append_ok (xs := chunk19Part0) (ys := chunk19Part1)
      (chunk19Part0_ok) chunk19Part1_ok) chunk19Part2_ok) chunk19Part3_ok) chunk19Part4_ok

def chunks15To19 : List (List ℕ) :=
  [chunk15, chunk16, chunk17, chunk18, chunk19]

lemma chunks15To19_ok (rest : List (List ℕ))
    (hrest : checkPrimesChunks 9733 rest = true) :
    checkPrimesChunks 6997 (chunks15To19 ++ rest) = true :=
  checkPrimesChunks_cons_ok chunk15_ok <|
  checkPrimesChunks_cons_ok chunk16_ok <|
  checkPrimesChunks_cons_ok chunk17_ok <|
  checkPrimesChunks_cons_ok chunk18_ok <|
  checkPrimesChunks_cons_ok chunk19_ok <|
  hrest

end BuchstabSwitching.SieveInst.PrimeTable

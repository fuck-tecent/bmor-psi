import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTableChecks

namespace BuchstabSwitching.SieveInst.PrimeTable

def chunk05Part0 : List ℕ := [
  1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069,
  2081, 2083, 2087
]

private lemma chunk05Part0_ok :
    checkPrimesLoop 1987 chunk05Part0 = (true, 2087) := by decide

def chunk05Part1 : List ℕ := [
  2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179,
  2203, 2207, 2213
]

private lemma chunk05Part1_ok :
    checkPrimesLoop 2087 chunk05Part1 = (true, 2213) := by decide

def chunk05Part2 : List ℕ := [
  2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297,
  2309, 2311, 2333
]

private lemma chunk05Part2_ok :
    checkPrimesLoop 2213 chunk05Part2 = (true, 2333) := by decide

def chunk05Part3 : List ℕ := [
  2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399,
  2411, 2417, 2423
]

private lemma chunk05Part3_ok :
    checkPrimesLoop 2333 chunk05Part3 = (true, 2423) := by decide

def chunk05 : List ℕ :=
  chunk05Part0 ++ chunk05Part1 ++ chunk05Part2 ++ chunk05Part3

private lemma chunk05_ok :
    checkPrimesLoop 1987 chunk05 = (true, 2423) := by
  unfold chunk05
  exact checkPrimesLoop_append_ok (xs := chunk05Part0 ++ chunk05Part1 ++ chunk05Part2) (ys := chunk05Part3)
      (checkPrimesLoop_append_ok (xs := chunk05Part0 ++ chunk05Part1) (ys := chunk05Part2)
      (checkPrimesLoop_append_ok (xs := chunk05Part0) (ys := chunk05Part1)
      (chunk05Part0_ok) chunk05Part1_ok) chunk05Part2_ok) chunk05Part3_ok

def chunk06Part0 : List ℕ := [
  2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543,
  2549, 2551, 2557
]

private lemma chunk06Part0_ok :
    checkPrimesLoop 2423 chunk06Part0 = (true, 2557) := by decide

def chunk06Part1 : List ℕ := [
  2579, 2591
]

private lemma chunk06Part1_ok :
    checkPrimesLoop 2557 chunk06Part1 = (true, 2591) := by decide

def chunk06Part2 : List ℕ := [
  2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683,
  2687, 2689, 2693
]

private lemma chunk06Part2_ok :
    checkPrimesLoop 2591 chunk06Part2 = (true, 2693) := by decide

def chunk06Part3 : List ℕ := [
  2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777,
  2789, 2791, 2797
]

private lemma chunk06Part3_ok :
    checkPrimesLoop 2693 chunk06Part3 = (true, 2797) := by decide

def chunk06Part4 : List ℕ := [
  2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897,
  2903
]

private lemma chunk06Part4_ok :
    checkPrimesLoop 2797 chunk06Part4 = (true, 2903) := by decide

def chunk06 : List ℕ :=
  chunk06Part0 ++ chunk06Part1 ++ chunk06Part2 ++ chunk06Part3 ++ chunk06Part4

private lemma chunk06_ok :
    checkPrimesLoop 2423 chunk06 = (true, 2903) := by
  unfold chunk06
  exact checkPrimesLoop_append_ok (xs := chunk06Part0 ++ chunk06Part1 ++ chunk06Part2 ++ chunk06Part3) (ys := chunk06Part4)
      (checkPrimesLoop_append_ok (xs := chunk06Part0 ++ chunk06Part1 ++ chunk06Part2) (ys := chunk06Part3)
      (checkPrimesLoop_append_ok (xs := chunk06Part0 ++ chunk06Part1) (ys := chunk06Part2)
      (checkPrimesLoop_append_ok (xs := chunk06Part0) (ys := chunk06Part1)
      (chunk06Part0_ok) chunk06Part1_ok) chunk06Part2_ok) chunk06Part3_ok) chunk06Part4_ok

def chunk07Part0 : List ℕ := [
  2909, 2917, 2927, 2939
]

private lemma chunk07Part0_ok :
    checkPrimesLoop 2903 chunk07Part0 = (true, 2939) := by decide

def chunk07Part1 : List ℕ := [
  2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041,
  3049, 3061, 3067
]

private lemma chunk07Part1_ok :
    checkPrimesLoop 2939 chunk07Part1 = (true, 3067) := by decide

def chunk07Part2 : List ℕ := [
  3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187,
  3191, 3203, 3209
]

private lemma chunk07Part2_ok :
    checkPrimesLoop 3067 chunk07Part2 = (true, 3209) := by decide

def chunk07Part3 : List ℕ := [
  3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313,
  3319, 3323, 3329
]

private lemma chunk07Part3_ok :
    checkPrimesLoop 3209 chunk07Part3 = (true, 3329) := by decide

def chunk07Part4 : List ℕ := [
  3331, 3343
]

private lemma chunk07Part4_ok :
    checkPrimesLoop 3329 chunk07Part4 = (true, 3343) := by decide

def chunk07Part5 : List ℕ := [
  3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413
]

private lemma chunk07Part5_ok :
    checkPrimesLoop 3343 chunk07Part5 = (true, 3413) := by decide

def chunk07 : List ℕ :=
  chunk07Part0 ++ chunk07Part1 ++ chunk07Part2 ++ chunk07Part3 ++ chunk07Part4 ++ chunk07Part5

private lemma chunk07_ok :
    checkPrimesLoop 2903 chunk07 = (true, 3413) := by
  unfold chunk07
  exact checkPrimesLoop_append_ok (xs := chunk07Part0 ++ chunk07Part1 ++ chunk07Part2 ++ chunk07Part3 ++ chunk07Part4) (ys := chunk07Part5)
      (checkPrimesLoop_append_ok (xs := chunk07Part0 ++ chunk07Part1 ++ chunk07Part2 ++ chunk07Part3) (ys := chunk07Part4)
      (checkPrimesLoop_append_ok (xs := chunk07Part0 ++ chunk07Part1 ++ chunk07Part2) (ys := chunk07Part3)
      (checkPrimesLoop_append_ok (xs := chunk07Part0 ++ chunk07Part1) (ys := chunk07Part2)
      (checkPrimesLoop_append_ok (xs := chunk07Part0) (ys := chunk07Part1)
      (chunk07Part0_ok) chunk07Part1_ok) chunk07Part2_ok) chunk07Part3_ok) chunk07Part4_ok) chunk07Part5_ok

def chunk08Part0 : List ℕ := [
  3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527,
  3529, 3533, 3539
]

private lemma chunk08Part0_ok :
    checkPrimesLoop 3413 chunk08Part0 = (true, 3539) := by decide

def chunk08Part1 : List ℕ := [
  3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623,
  3631, 3637, 3643
]

private lemma chunk08Part1_ok :
    checkPrimesLoop 3539 chunk08Part1 = (true, 3643) := by decide

def chunk08Part2 : List ℕ := [
  3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709
]

private lemma chunk08Part2_ok :
    checkPrimesLoop 3643 chunk08Part2 = (true, 3709) := by decide

def chunk08Part3 : List ℕ := [
  3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821,
  3823, 3833, 3847
]

private lemma chunk08Part3_ok :
    checkPrimesLoop 3709 chunk08Part3 = (true, 3847) := by decide

def chunk08Part4 : List ℕ := [
  3851, 3853, 3863, 3877, 3881, 3889, 3907
]

private lemma chunk08Part4_ok :
    checkPrimesLoop 3847 chunk08Part4 = (true, 3907) := by decide

def chunk08 : List ℕ :=
  chunk08Part0 ++ chunk08Part1 ++ chunk08Part2 ++ chunk08Part3 ++ chunk08Part4

private lemma chunk08_ok :
    checkPrimesLoop 3413 chunk08 = (true, 3907) := by
  unfold chunk08
  exact checkPrimesLoop_append_ok (xs := chunk08Part0 ++ chunk08Part1 ++ chunk08Part2 ++ chunk08Part3) (ys := chunk08Part4)
      (checkPrimesLoop_append_ok (xs := chunk08Part0 ++ chunk08Part1 ++ chunk08Part2) (ys := chunk08Part3)
      (checkPrimesLoop_append_ok (xs := chunk08Part0 ++ chunk08Part1) (ys := chunk08Part2)
      (checkPrimesLoop_append_ok (xs := chunk08Part0) (ys := chunk08Part1)
      (chunk08Part0_ok) chunk08Part1_ok) chunk08Part2_ok) chunk08Part3_ok) chunk08Part4_ok

def chunk09Part0 : List ℕ := [
  3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003,
  4007, 4013, 4019
]

private lemma chunk09Part0_ok :
    checkPrimesLoop 3907 chunk09Part0 = (true, 4019) := by decide

def chunk09Part1 : List ℕ := [
  4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099
]

private lemma chunk09Part1_ok :
    checkPrimesLoop 4019 chunk09Part1 = (true, 4099) := by decide

def chunk09Part2 : List ℕ := [
  4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217,
  4219, 4229, 4231
]

private lemma chunk09Part2_ok :
    checkPrimesLoop 4099 chunk09Part2 = (true, 4231) := by decide

def chunk09Part3 : List ℕ := [
  4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337,
  4339, 4349, 4357
]

private lemma chunk09Part3_ok :
    checkPrimesLoop 4231 chunk09Part3 = (true, 4357) := by decide

def chunk09Part4 : List ℕ := [
  4363, 4373, 4391, 4397, 4409
]

private lemma chunk09Part4_ok :
    checkPrimesLoop 4357 chunk09Part4 = (true, 4409) := by decide

def chunk09 : List ℕ :=
  chunk09Part0 ++ chunk09Part1 ++ chunk09Part2 ++ chunk09Part3 ++ chunk09Part4

private lemma chunk09_ok :
    checkPrimesLoop 3907 chunk09 = (true, 4409) := by
  unfold chunk09
  exact checkPrimesLoop_append_ok (xs := chunk09Part0 ++ chunk09Part1 ++ chunk09Part2 ++ chunk09Part3) (ys := chunk09Part4)
      (checkPrimesLoop_append_ok (xs := chunk09Part0 ++ chunk09Part1 ++ chunk09Part2) (ys := chunk09Part3)
      (checkPrimesLoop_append_ok (xs := chunk09Part0 ++ chunk09Part1) (ys := chunk09Part2)
      (checkPrimesLoop_append_ok (xs := chunk09Part0) (ys := chunk09Part1)
      (chunk09Part0_ok) chunk09Part1_ok) chunk09Part2_ok) chunk09Part3_ok) chunk09Part4_ok

def chunks05To09 : List (List ℕ) :=
  [chunk05, chunk06, chunk07, chunk08, chunk09]

lemma chunks05To09_ok (rest : List (List ℕ))
    (hrest : checkPrimesChunks 4409 rest = true) :
    checkPrimesChunks 1987 (chunks05To09 ++ rest) = true :=
  checkPrimesChunks_cons_ok chunk05_ok <|
  checkPrimesChunks_cons_ok chunk06_ok <|
  checkPrimesChunks_cons_ok chunk07_ok <|
  checkPrimesChunks_cons_ok chunk08_ok <|
  checkPrimesChunks_cons_ok chunk09_ok <|
  hrest

end BuchstabSwitching.SieveInst.PrimeTable

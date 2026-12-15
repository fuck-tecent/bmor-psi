import Mathlib

-- In the right half, write x = 32768 + u. The sieve uses bit 2*u.
private def spread (p r : ℕ) : ℕ → ℕ
  | 0 => 2^r
  | k+1 =>
    let a := spread p r k
    if p*2^k < 65536 then a ||| (a <<< (p*2^k)) else a

private theorem spread_sound (p r k i : ℕ) (h : (spread p r k).testBit i = true) :
    ∃ t, i = r + p*t := by
  induction k generalizing i with
  | zero =>
    simp only [spread, Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact ⟨0, by simpa using h.symm⟩
  | succ k ih =>
    rw [spread] at h
    split at h
    · simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨hle, h⟩
      · exact ih _ h
      obtain ⟨t, ht⟩ := ih _ h
      exact ⟨t+2^k, by rw [Nat.mul_add]; omega⟩
    · exact ih _ h

private def strike (p : ℕ) : ℕ :=
  let r := p - 65537 % p
  let s := 254985 % p
  if 2 ≤ p ∧ p ≤ 510 ∧ p ∣ 65537+r ∧ p ∣ 254985-s then
    spread p r 15 ||| spread p s 15
  else 0

private def sieve : List ℕ → ℕ
  | [] => 0
  | p :: ps => strike p ||| sieve ps

private def bad := sieve [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509]

private def Good (u : ℕ) : Prop :=
  u < 32768 ∧ Nat.Prime (65537+2*u) ∧ Nat.Prime (254985-2*u)

private theorem survives {u : ℕ} (hu : Good u) (ps : List ℕ) :
    (sieve ps).testBit (2*u) = false := by
  obtain ⟨hlt, hp, hq⟩ := hu
  induction ps with
  | nil => simp [sieve]
  | cons p ps ih =>
    rw [sieve, Nat.testBit_or, ih, Bool.or_false]
    unfold strike
    dsimp only
    split
    · next cond =>
        obtain ⟨ha,hb,hc,hd⟩ := cond
        apply Bool.eq_false_iff.mpr
        rw [ne_eq, Nat.testBit_or, Bool.or_eq_true]
        rintro (h|h)
        · obtain ⟨t, ht⟩ := spread_sound _ _ _ _ h
          have dvd : p ∣ 65537+2*u := by
            rw [ht, ← Nat.add_assoc]
            exact Nat.dvd_add hc (dvd_mul_right p t)
          have := hp.eq_one_or_self_of_dvd p dvd
          omega
        · obtain ⟨t, ht⟩ := spread_sound _ _ _ _ h
          have dvd : p ∣ 254985-2*u := by
            rw [ht, ← Nat.sub_sub]
            exact Nat.dvd_sub hd (dvd_mul_right p t)
          have := hq.eq_one_or_self_of_dvd p dvd
          omega
    · exact Nat.zero_testBit _

private def bits (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: as => (2^(d*a)) ||| bits d as

private theorem bits_iff (d u : ℕ) (hd : 0 < d) (xs : List ℕ) :
    (bits d xs).testBit (d*u) = true ↔ u ∈ xs := by
  induction xs with
  | nil => simp [bits]
  | cons a as ih =>
    rw [bits, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons, Nat.mul_left_cancel_iff hd, eq_comm (a := a)]

private def sums : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: as, b => (b <<< a) ||| sums as b

private theorem inSums {a b : ℕ} {xs ys : List ℕ} (ha : a ∈ xs) (hb : b ∈ ys) :
    (sums xs (bits 1 ys)).testBit (a+b) = true := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rw [sums, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp ha with rfl|h
    · left
      have hy := (bits_iff 1 b (by decide) ys).mpr hb
      simpa [Nat.testBit_shiftLeft] using hy
    · exact Or.inr (ih h)

private def Covers (m : ℕ) (xs : List ℕ) : Prop :=
  (m &&& (bad ||| bits 2 xs)) = m

private theorem useCover {m u : ℕ} {xs : List ℕ} (hu : Good u)
    (hm : m.testBit (2*u) = true) (hc : Covers m xs) : u ∈ xs := by
  have h := congrArg (fun z : ℕ => z.testBit (2*u)) hc
  change (m &&& (bad ||| bits 2 xs)).testBit (2*u) = m.testBit (2*u) at h
  have hs : bad.testBit (2*u) = false := survives hu _
  rw [Nat.testBit_and, Nat.testBit_or, hm, hs, Bool.false_or, Bool.true_and] at h
  exact (bits_iff 2 u (by decide) xs).mp h

private def window (j : ℕ) : ℕ := (2^8192-1 : ℕ) <<< (8192*j)

private theorem atLeaf (u j : ℕ) {xs : List ℕ} (hu : Good u)
    (hj : u / 4096 = j) (hc : Covers (window j) xs) : u ∈ xs := by
  apply useCover hu _ hc
  simp only [window, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem atFork (u : ℕ) {a b : ℕ} {xs ys zs : List ℕ} (hu : Good u)
    (ha : a ∈ xs) (hb : b ∈ ys) (he : 2*u = a+b)
    (hc : Covers (sums xs (bits 1 ys)) zs) : u ∈ zs := by
  apply useCover hu _ hc
  rw [he]
  exact inSums ha hb

private def row24 : List ℕ := [7, 13, 22, 91, 97, 136, 181, 196, 286, 403, 412, 433, 493, 496, 508, 517, 553, 592, 598, 652, 673, 676, 706, 742, 802, 808, 916, 1081, 1198, 1201, 1252, 1261, 1288, 1336, 1351, 1396, 1417, 1453, 1492, 1501, 1522, 1588, 1642, 1681, 1747, 1813, 1861, 1921, 1963, 2086, 2146, 2281, 2506, 2563, 2722, 2743, 2761, 2776, 2878, 2902, 2926, 2941, 2953, 3007, 3067, 3142, 3172, 3277, 3343, 3346, 3472, 3553, 3556, 3613, 3667, 3676, 3697, 3802, 3853, 3958, 4036]
private def row25 : List ℕ := [4123, 4231, 4297, 4312, 4333, 4456, 4537, 4543, 4666, 4696, 4711, 4798, 4843, 4858, 4927, 5023, 5071, 5086, 5158, 5173, 5281, 5293, 5296, 5347, 5362, 5383, 5491, 5557, 5608, 5641, 5782, 5863, 5947, 5977, 6007, 6037, 6061, 6103, 6163, 6178, 6247, 6328, 6451, 6502, 6517, 6523, 6556, 6691, 6721, 6811, 6832, 6847, 6868, 7021, 7036, 7066, 7078, 7318, 7351, 7357, 7363, 7456, 7468, 7546, 7567, 7636, 7648, 7687, 7732, 7738, 7903, 8131, 8173]
private def row26 : List ℕ := [8197, 8233, 8257, 8308, 8323, 8347, 8362, 8407, 8473, 8506, 8611, 8677, 8683, 8833, 8842, 8947, 8956, 9052, 9058, 9118, 9166, 9262, 9331, 9346, 9388, 9547, 9568, 9661, 9736, 9772, 9838, 9913, 9937, 9958, 9988, 10087, 10186, 10198, 10237, 10312, 10321, 10363, 10387, 10402, 10501, 10531, 10693, 10738, 10783, 10807, 10822, 11011, 11047, 11092, 11137, 11158, 11197, 11218, 11467, 11557, 11563, 11572, 11638, 11662, 11707, 11728, 11752, 11788, 11938, 11953, 11977, 11992, 12013, 12061, 12076, 12121, 12151, 12211, 12223, 12268]
private def row27 : List ℕ := [12376, 12418, 12421, 12523, 12541, 12583, 12586, 12643, 12652, 12697, 12781, 12796, 12886, 12916, 13042, 13051, 13117, 13192, 13342, 13387, 13423, 13441, 13462, 13621, 13678, 13702, 13783, 13807, 13852, 14083, 14101, 14182, 14188, 14377, 14392, 14431, 14512, 14518, 14533, 14557, 14578, 14617, 14626, 14683, 14728, 14731, 14848, 14938, 14953, 14962, 15187, 15211, 15271, 15343, 15376, 15457, 15508, 15532, 15613, 15616, 15718, 15721, 15772, 15847, 15883, 15943, 15961, 16036, 16096, 16153, 16171, 16237, 16303]
private def row28 : List ℕ := [16393, 16471, 16498, 16636, 16666, 16681, 16738, 16786, 16852, 16876, 16906, 16951, 17053, 17062, 17098, 17143, 17161, 17308, 17326, 17371, 17398, 17461, 17482, 17527, 17578, 17581, 17632, 17731, 17776, 17788, 17812, 17836, 17842, 17941, 17983, 17998, 18022, 18031, 18232, 18238, 18253, 18262, 18283, 18292, 18568, 18652, 18778, 18817, 18823, 19006, 19072, 19153, 19207, 19216, 19306, 19348, 19387, 19543, 19561, 19666, 19711, 19741, 19897, 19912, 19921, 19996, 20068, 20077, 20098, 20107, 20167, 20173, 20293, 20338, 20371, 20383, 20458]
private def row29 : List ℕ := [20482, 20542, 20563, 20632, 20866, 21031, 21052, 21067, 21151, 21262, 21301, 21508, 21547, 21553, 21556, 21631, 21673, 21706, 21883, 21967, 22021, 22036, 22042, 22177, 22183, 22243, 22291, 22312, 22372, 22477, 22483, 22513, 22516, 22642, 22663, 22681, 22726, 22777, 22792, 22837, 22858, 22882, 22978, 23188, 23296, 23338, 23362, 23377, 23611, 23653, 23737, 23752, 23776, 23923, 24091, 24181, 24361, 24391, 24403, 24517, 24553]
private def row30 : List ℕ := [24661, 24676, 24718, 24781, 24793, 24823, 24886, 24892, 24961, 25063, 25102, 25117, 25252, 25327, 25411, 25417, 25498, 25672, 25708, 25711, 25981, 25987, 26002, 26053, 26173, 26218, 26257, 26272, 26338, 26443, 26503, 26506, 26533, 26548, 26662, 26887, 26911, 26998, 27007, 27058, 27136, 27157, 27208, 27271, 27292, 27322, 27328, 27331, 27397, 27427, 27577, 27586, 27601, 27691, 27742, 27751, 27793, 27916, 27952, 27982, 28021, 28042, 28087, 28126, 28186, 28207, 28228, 28258, 28297, 28318, 28336, 28363, 28381, 28456, 28486, 28591, 28603, 28648, 28651]
private def row31 : List ℕ := [28708, 28717, 28732, 28846, 28876, 28948, 28951, 28981, 29218, 29221, 29242, 29347, 29407, 29413, 29467, 29476, 29617, 29623, 29722, 29746, 29758, 29866, 29896, 30061, 30073, 30163, 30202, 30232, 30271, 30307, 30331, 30442, 30523, 30547, 30598, 30607, 30622, 30661, 30706, 30772, 30862, 30892, 31027, 31063, 31066, 31087, 31192, 31207, 31333, 31426, 31447, 31486, 31606, 31648, 31693, 31711, 31717, 31756, 31762, 31816, 31843, 31912, 31921, 31933, 32047, 32113, 32116, 32158, 32257, 32323, 32332, 32362, 32371, 32413, 32542, 32581, 32761]
private def row12 : List ℕ := [2722, 2878, 2902, 2926, 3007, 3067, 3142, 3172, 3277, 3343, 3346, 3472, 3553, 3556, 3667, 3676, 3697, 3802, 3958, 4036, 4123, 4231, 4297, 4312, 4333, 4537, 4543, 4666, 4696, 4858, 4927, 5071, 5158, 5173, 5281, 5296, 5347, 5491, 5557, 5608, 5863]
private def row13 : List ℕ := [10363, 10387, 10738, 10807, 10822, 11047, 11092, 11137, 11158, 11197, 11218, 11467, 11557, 11572, 11638, 11662, 11707, 11752, 11788, 11938, 11953, 11977, 11992, 12013, 12061, 12076, 12211, 12223, 12268, 12376, 12418, 12421, 12523, 12586, 12643, 12652, 12697, 12781, 12796, 12886, 12916, 13042, 13117, 13192, 13342, 13387, 13423, 13441, 13462, 13678, 13702, 13783, 13852, 14083, 14182, 14188]
private def row14 : List ℕ := [19072, 19207, 19216, 19306, 19348, 19387, 19543, 19666, 19711, 19741, 19897, 19912, 19921, 20068, 20077, 20107, 20167, 20293, 20371, 20383, 20458, 20482, 20542, 20563, 20632, 20866, 21052, 21067, 21151, 21262, 21301, 21967, 22036, 22177, 22312, 22372]
private def row15 : List ℕ := [26887, 27007, 27208, 27271, 27292, 27322, 27328, 27331, 27397, 27427, 27577, 27601, 27691, 27742, 27793, 27952, 27982, 28021, 28042, 28087, 28126, 28186, 28207, 28258, 28297, 28318, 28336, 28363, 28381, 28456, 28486, 28591, 28603, 28651, 28708, 28717, 28732, 28846, 28876, 28948, 28951, 28981, 29218, 29221, 29242, 29347, 29407, 29413, 29467, 29476, 29617, 29623, 29722, 29746, 29866, 29896, 30061, 30202, 30232, 30307, 30706]
private def row6 : List ℕ := [6832, 7357, 7567, 7648, 7687, 7732, 8131, 8173, 8197, 8257, 8323, 8347, 8407, 8473, 8506, 8677, 8842, 8956, 9058, 9262]
private def row7 : List ℕ := [23338, 23737, 23752, 23776, 24091, 24181, 24361, 24391, 24517, 24661, 24676, 24781, 24886, 24892, 24961, 25102, 25252, 25417, 26257, 26272]
private def row3 : List ℕ := []

set_option maxHeartbeats 4000000 in
private theorem check24 : Covers (window 0) row24 := by
  unfold Covers
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check25 : Covers (window 1) row25 := by
  unfold Covers
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check26 : Covers (window 2) row26 := by
  unfold Covers
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check27 : Covers (window 3) row27 := by
  unfold Covers
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check28 : Covers (window 4) row28 := by
  unfold Covers
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check29 : Covers (window 5) row29 := by
  unfold Covers
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check30 : Covers (window 6) row30 := by
  unfold Covers
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check31 : Covers (window 7) row31 := by
  unfold Covers
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check12 : Covers (sums row24 (bits 1 row25)) row12 := by
  unfold Covers
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check13 : Covers (sums row26 (bits 1 row27)) row13 := by
  unfold Covers
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check14 : Covers (sums row28 (bits 1 row29)) row14 := by
  unfold Covers
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check15 : Covers (sums row30 (bits 1 row31)) row15 := by
  unfold Covers
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check6 : Covers (sums row12 (bits 1 row13)) row6 := by
  unfold Covers
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check7 : Covers (sums row14 (bits 1 row15)) row7 := by
  unfold Covers
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check3 : Covers (sums row6 (bits 1 row7)) row3 := by
  unfold Covers
  decide +kernel


theorem Conjectures.Cuts.Refute1bff06ad75577ecf5dd200f8 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let b := k-2
      let X := (Finset.range (2^b)).filter (fun x => Nat.Prime (2*x+1) ∧ Nat.Prime (n-(2*x+1)))
      let d := Nat.log 2 k
      ∃ f : ℕ → ℕ → ℕ,
        (∀ i : ℕ, i ≤ d → ∀ j : ℕ, j < 2^i →
          f i j ∈ X ∧ f i j / 2^(b-i) = j) ∧
        ∀ i : ℕ, i < d → ∀ j : ℕ, j < 2^i →
          2*f i j = f (i+1) (2*j) + f (i+1) (2*j+1)) := by
  intro hall
  obtain ⟨f, hf, hm⟩ := hall 320522 (by decide) ⟨160261, rfl⟩
  change ∀ i : ℕ, i ≤ 4 → ∀ j : ℕ, j < 2^i →
    f i j ∈ (Finset.range 65536).filter (fun x => Nat.Prime (2*x+1) ∧ Nat.Prime (320522-(2*x+1))) ∧
    f i j / 2^(16-i) = j at hf
  change ∀ i : ℕ, i < 4 → ∀ j : ℕ, j < 2^i →
    2*f i j = f (i+1) (2*j) + f (i+1) (2*j+1) at hm
  let u := fun i j => f i j - 32768
  have loc (i j : ℕ) (hi : i ≤ 4) (hj : j < 2^i) := (hf i hi j hj).2
  have bound (i j : ℕ) (hi : i ≤ 4) (hj : j < 2^i) (hr : 32768 ≤ j * 2^(16-i)) :
      32768 ≤ f i j := by
    rw [← loc i j hi hj] at hr
    exact hr.trans (Nat.div_mul_le_self _ _)
  have good (i j : ℕ) (hi : i ≤ 4) (hj : j < 2^i) (hr : 32768 ≤ j * 2^(16-i)) :
      Good (u i j) := by
    have h := bound i j hi hj hr
    obtain ⟨hx,hp,hq⟩ := Finset.mem_filter.mp (hf i hi j hj).1
    rw [Finset.mem_range] at hx
    unfold Good u
    exact ⟨by omega, by rwa [show 65537 + 2*(f i j-32768) = 2*f i j+1 by omega],
      by rwa [show 254985 - 2*(f i j-32768) = 320522-(2*f i j+1) by omega]⟩
  have step (i j : ℕ) (hi : i < 4) (hj : j < 2^i)
      (hr : 32768 ≤ (2*j) * 2^(16-(i+1))) :
      2*u i j = u (i+1) (2*j) + u (i+1) (2*j+1) := by
    have h := hm i hi j hj
    have hl := bound (i+1) (2*j) hi (by rw [pow_succ]; omega) hr
    have hrr := bound (i+1) (2*j+1) hi (by rw [pow_succ]; omega)
      (by rw [Nat.add_mul]; omega)
    unfold u
    omega
  have m24 := atLeaf (u 4 8) 0 (good 4 8 (by decide) (by decide) (by decide)) (by have h : f 4 8 / 4096 = 8 := loc 4 8 (by decide) (by decide); unfold u; omega) check24
  have m25 := atLeaf (u 4 9) 1 (good 4 9 (by decide) (by decide) (by decide)) (by have h : f 4 9 / 4096 = 9 := loc 4 9 (by decide) (by decide); unfold u; omega) check25
  have m26 := atLeaf (u 4 10) 2 (good 4 10 (by decide) (by decide) (by decide)) (by have h : f 4 10 / 4096 = 10 := loc 4 10 (by decide) (by decide); unfold u; omega) check26
  have m27 := atLeaf (u 4 11) 3 (good 4 11 (by decide) (by decide) (by decide)) (by have h : f 4 11 / 4096 = 11 := loc 4 11 (by decide) (by decide); unfold u; omega) check27
  have m28 := atLeaf (u 4 12) 4 (good 4 12 (by decide) (by decide) (by decide)) (by have h : f 4 12 / 4096 = 12 := loc 4 12 (by decide) (by decide); unfold u; omega) check28
  have m29 := atLeaf (u 4 13) 5 (good 4 13 (by decide) (by decide) (by decide)) (by have h : f 4 13 / 4096 = 13 := loc 4 13 (by decide) (by decide); unfold u; omega) check29
  have m30 := atLeaf (u 4 14) 6 (good 4 14 (by decide) (by decide) (by decide)) (by have h : f 4 14 / 4096 = 14 := loc 4 14 (by decide) (by decide); unfold u; omega) check30
  have m31 := atLeaf (u 4 15) 7 (good 4 15 (by decide) (by decide) (by decide)) (by have h : f 4 15 / 4096 = 15 := loc 4 15 (by decide) (by decide); unfold u; omega) check31
  have m12 := atFork (u 3 4) (good 3 4 (by decide) (by decide) (by decide)) m24 m25 (step 3 4 (by decide) (by decide) (by decide)) check12
  have m13 := atFork (u 3 5) (good 3 5 (by decide) (by decide) (by decide)) m26 m27 (step 3 5 (by decide) (by decide) (by decide)) check13
  have m14 := atFork (u 3 6) (good 3 6 (by decide) (by decide) (by decide)) m28 m29 (step 3 6 (by decide) (by decide) (by decide)) check14
  have m15 := atFork (u 3 7) (good 3 7 (by decide) (by decide) (by decide)) m30 m31 (step 3 7 (by decide) (by decide) (by decide)) check15
  have m6 := atFork (u 2 2) (good 2 2 (by decide) (by decide) (by decide)) m12 m13 (step 2 2 (by decide) (by decide) (by decide)) check6
  have m7 := atFork (u 2 3) (good 2 3 (by decide) (by decide) (by decide)) m14 m15 (step 2 3 (by decide) (by decide) (by decide)) check7
  have m3 := atFork (u 1 1) (good 1 1 (by decide) (by decide) (by decide)) m6 m7 (step 1 1 (by decide) (by decide) (by decide)) check3
  exact List.not_mem_nil m3

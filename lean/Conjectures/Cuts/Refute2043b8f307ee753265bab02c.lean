import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat


namespace FastBitmaskSieve

def repMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let w := repMask d k
    w ||| (w <<< (d * 2 ^ k))

theorem testBit_repMask (d : ℕ) (hd : 0 < d) :
    ∀ k t : ℕ, (repMask d k).testBit t = decide (d ∣ t ∧ t < d * 2 ^ k)
  | 0, t => by
    simp only [repMask, Nat.pow_zero, mul_one]
    by_cases ht : t = 0
    · subst ht; simp [hd]
    · have hb : (1 : ℕ).testBit t = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have h1 : 1 < 2 ^ t := Nat.one_lt_two_pow ht
        rw [Nat.div_eq_of_lt h1]
        rfl
      rw [hb]
      symm
      rw [decide_eq_false_iff_not]
      intro ⟨hdiv, hlt⟩
      exact ht (Nat.eq_zero_of_dvd_of_lt hdiv hlt)
  | k + 1, t => by
    simp only [repMask, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_repMask d hd k]
    by_cases hle : d * 2 ^ k ≤ t
    · have hlt_false : ¬ (t < d * 2 ^ k) := Nat.not_lt.mpr hle
      simp only [hlt_false, and_false, decide_false, Bool.false_or, ge_iff_le, hle, decide_true, Bool.true_and]
      have hsub : d ∣ t - d * 2 ^ k ↔ d ∣ t := by
        have hmul : d ∣ d * 2 ^ k := dvd_mul_right d _
        exact Nat.dvd_sub_iff_left hle hmul
      have hpow : d * 2 ^ (k + 1) = d * 2 ^ k + d * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
      simp only [hsub, hpow]
      have hlt_iff : t - d * 2 ^ k < d * 2 ^ k ↔ t < d * 2 ^ k + d * 2 ^ k := by omega
      simp [hlt_iff]
    · have hlt : t < d * 2 ^ k := Nat.lt_of_not_ge hle
      have hlt2 : t < d * 2 ^ (k + 1) := by
        have : d * 2 ^ k ≤ d * 2 ^ (k + 1) := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      simp [hle, hlt, hlt2]

def compRow (B d : ℕ) : ℕ :=
  (repMask d (Nat.log 2 (B / d) + 1)) <<< (2 * d)

theorem not_prime_of_testBit_compRow {B d t : ℕ} (hd : 2 ≤ d)
    (h : (compRow B d).testBit t = true) : ¬ Nat.Prime t := by
  simp only [compRow, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hle, hbit⟩ := h
  rw [testBit_repMask d (by omega)] at hbit
  simp only [decide_eq_true_eq] at hbit
  have hdvd : d ∣ t := by
    obtain ⟨m, hm⟩ := hbit.1
    refine ⟨m + 2, ?_⟩
    rw [Nat.mul_add]
    omega
  exact Nat.not_prime_of_dvd_of_lt hdvd hd (by omega)

def compMask (B : ℕ) : ℕ → ℕ
  | 0 => 3
  | j + 1 => compMask B j ||| compRow B (j + 2)

theorem not_prime_of_testBit_compMask {B t : ℕ} :
    ∀ j : ℕ, (compMask B j).testBit t = true → ¬ Nat.Prime t
  | 0, h => by
    have : t < 2 := by
      by_contra hge
      have hdiv : 3 / 2 ^ t = 0 := Nat.div_eq_of_lt (by
        have : 2 ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
      simp [compMask, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv] at h
    intro hp
    have := hp.two_le
    omega
  | j + 1, h => by
    simp only [compMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact not_prime_of_testBit_compMask j h1
    · exact not_prime_of_testBit_compRow (by omega) h2


def shiftCompRow (B M d : ℕ) : ℕ :=
  (repMask d (Nat.log 2 (B / d) + 1)) <<< (M % d)

theorem dvd_sub_of_testBit_shiftCompRow {B M d x : ℕ} (hd : 2 ≤ d) (hx : x ≤ M)
    (h : (shiftCompRow B M d).testBit x = true) : d ∣ (M - x) := by
  simp only [shiftCompRow, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hle, hbit⟩ := h
  rw [testBit_repMask d (by omega)] at hbit
  simp only [decide_eq_true_eq] at hbit
  obtain ⟨q, hq⟩ := hbit.1
  refine ⟨M / d - q, ?_⟩
  have hdiv : d * (M / d) + M % d = M := Nat.div_add_mod M d
  have hle_q : q ≤ M / d := by
    have : d * q ≤ d * (M / d) := by omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  rw [Nat.mul_sub]
  omega


theorem not_prime_sub_of_testBit_shiftCompRow {B M d x : ℕ} (hd : 2 ≤ d)
    (hx : x + 2 * d ≤ M) (h : (shiftCompRow B M d).testBit x = true) :
    ¬ Nat.Prime (M - x) := by
  have hdvd := dvd_sub_of_testBit_shiftCompRow hd (by omega) h
  exact Nat.not_prime_of_dvd_of_lt hdvd hd (by omega)


def rows : List ℕ → ℕ
  | [] => 0
  | d :: ds => (compRow 132274 d ||| shiftCompRow 132274 264548 d) ||| rows ds

theorem noRow (p : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime (264548-p))
    (hlt : p < 132274) (ds : List ℕ) (hb : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ 515) :
    (rows ds).testBit p = false := by
  induction ds with
  | nil => simp [rows]
  | cons d ds ih =>
    simp only [List.forall_mem_cons] at hb
    rw [rows, Nat.testBit_or, ih hb.2, Bool.or_false, Nat.testBit_or]
    apply Bool.eq_false_iff.mpr
    rw [Ne, Bool.or_eq_true]
    rintro (h|h)
    · exact not_prime_of_testBit_compRow hb.1.1 h hp
    · have := hb.1.2
      exact not_prime_sub_of_testBit_shiftCompRow hb.1.1 (by omega) h hq

def revAux (x k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => revAux x k i + (x / 10^i % 10)*10^(k-i)

theorem auxSum (x k i : ℕ) : revAux x k i =
    ∑ j ∈ Finset.range i, (x / 10^j % 10)*10^(k-j) := by
  induction i with
  | zero => simp [revAux]
  | succ i ih => rw [revAux, ih, Finset.sum_range_succ]

def rev (x : ℕ) := revAux x (Nat.log 10 x) (Nat.log 10 x + 1)
def hit (x : ℕ) : Bool :=
  let a := rev x
  let y := x + a
  let b := rev y
  let z := y + b
  let c := rev z
  let w := z + c
  x != a && y != b && z != c && w == rev w

def marks : List ℕ → ℕ
  | [] => 0
  | p :: ps => (if hit p && hit (264548-p) then 0 else 1 <<< p) ||| marks ps

theorem noMark {p : ℕ} (hp : hit p = true) (hq : hit (264548-p) = true)
    (ps : List ℕ) : (marks ps).testBit p = false := by
  induction ps with
  | nil => simp [marks]
  | cons a ps ih =>
    rw [marks, Nat.testBit_or, ih, Bool.or_false]
    split
    · simp
    · rename_i h
      have ha : p ≠ a := by rintro rfl; simp [hp,hq] at h
      rw [Nat.testBit_shiftLeft]
      by_cases hle : a ≤ p
      · have hn : p - a ≠ 0 := by omega
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.one_lt_two_pow hn)]
      · simp [hle]

def divs0 : List ℕ := [2, 31, 73, 127, 179, 233, 283, 353, 419, 467]
theorem bounds0 : ∀ d ∈ divs0, 2 ≤ d ∧ d ≤ 515 := by
  have h : divs0.all (fun d => decide (2 ≤ d ∧ d ≤ 515)) = true := by rfl
  simpa only [List.all_eq_true, decide_eq_true_eq] using h
def divs1 : List ℕ := [3, 37, 79, 131, 181, 239, 293, 359, 421, 479]
theorem bounds1 : ∀ d ∈ divs1, 2 ≤ d ∧ d ≤ 515 := by
  have h : divs1.all (fun d => decide (2 ≤ d ∧ d ≤ 515)) = true := by rfl
  simpa only [List.all_eq_true, decide_eq_true_eq] using h
def divs2 : List ℕ := [5, 41, 83, 137, 191, 241, 307, 367, 431, 487]
theorem bounds2 : ∀ d ∈ divs2, 2 ≤ d ∧ d ≤ 515 := by
  have h : divs2.all (fun d => decide (2 ≤ d ∧ d ≤ 515)) = true := by rfl
  simpa only [List.all_eq_true, decide_eq_true_eq] using h
def divs3 : List ℕ := [7, 43, 89, 139, 193, 251, 311, 373, 433, 491]
theorem bounds3 : ∀ d ∈ divs3, 2 ≤ d ∧ d ≤ 515 := by
  have h : divs3.all (fun d => decide (2 ≤ d ∧ d ≤ 515)) = true := by rfl
  simpa only [List.all_eq_true, decide_eq_true_eq] using h
def divs4 : List ℕ := [11, 47, 97, 149, 197, 257, 313, 379, 439, 499]
theorem bounds4 : ∀ d ∈ divs4, 2 ≤ d ∧ d ≤ 515 := by
  have h : divs4.all (fun d => decide (2 ≤ d ∧ d ≤ 515)) = true := by rfl
  simpa only [List.all_eq_true, decide_eq_true_eq] using h
def divs5 : List ℕ := [13, 53, 101, 151, 199, 263, 317, 383, 443, 503]
theorem bounds5 : ∀ d ∈ divs5, 2 ≤ d ∧ d ≤ 515 := by
  have h : divs5.all (fun d => decide (2 ≤ d ∧ d ≤ 515)) = true := by rfl
  simpa only [List.all_eq_true, decide_eq_true_eq] using h
def divs6 : List ℕ := [17, 59, 103, 157, 211, 269, 331, 389, 449, 509]
theorem bounds6 : ∀ d ∈ divs6, 2 ≤ d ∧ d ≤ 515 := by
  have h : divs6.all (fun d => decide (2 ≤ d ∧ d ≤ 515)) = true := by rfl
  simpa only [List.all_eq_true, decide_eq_true_eq] using h
def divs7 : List ℕ := [19, 61, 107, 163, 223, 271, 337, 397, 457]
theorem bounds7 : ∀ d ∈ divs7, 2 ≤ d ∧ d ≤ 515 := by
  have h : divs7.all (fun d => decide (2 ≤ d ∧ d ≤ 515)) = true := by rfl
  simpa only [List.all_eq_true, decide_eq_true_eq] using h
def divs8 : List ℕ := [23, 67, 109, 167, 227, 277, 347, 401, 461]
theorem bounds8 : ∀ d ∈ divs8, 2 ≤ d ∧ d ≤ 515 := by
  have h : divs8.all (fun d => decide (2 ≤ d ∧ d ≤ 515)) = true := by rfl
  simpa only [List.all_eq_true, decide_eq_true_eq] using h
def divs9 : List ℕ := [29, 71, 113, 173, 229, 281, 349, 409, 463]
theorem bounds9 : ∀ d ∈ divs9, 2 ≤ d ∧ d ≤ 515 := by
  have h : divs9.all (fun d => decide (2 ≤ d ∧ d ≤ 515)) = true := by rfl
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

def bits : List ℕ → ℕ
  | [] => 0
  | p :: ps => (1 <<< p) ||| bits ps

def ps0 : List ℕ := [19, 61, 157, 199, 337, 379, 409, 421, 457, 541, 607, 727, 787, 811, 937, 1279, 1291, 1321, 1381, 1429, 1447, 1459, 1471, 1567, 1741, 1801, 1867, 1951, 2029, 2089, 2137, 2161]
theorem cert0 : marks ps0 = bits ps0 := by rfl
def ps32 : List ℕ := [2179, 2287, 2311, 2437, 2521, 2749, 2791, 2851, 2917, 2971, 3019, 3109, 3121, 3169, 3307, 3319, 3517, 3607, 3691, 3739, 3877, 3919, 3967, 4021, 4129, 4219, 4231, 4339, 4357, 4831, 4909, 5011]
theorem cert32 : marks ps32 = bits ps32 := by rfl
def ps64 : List ℕ := [5119, 5167, 5209, 5227, 5347, 5449, 5557, 5581, 5701, 5827, 5851, 5857, 6079, 6211, 6217, 6229, 6271, 6337, 6421, 6481, 6529, 6679, 6691, 6841, 7177, 7237, 7309, 7591, 7717, 8059, 8179, 8269]
theorem cert64 : marks ps64 = bits ps64 := by rfl
def ps96 : List ℕ := [8329, 8419, 8431, 8527, 8629, 8641, 8689, 8707, 8839, 9049, 9091, 9187, 9199, 9421, 9619, 9649, 9661, 9679, 9721, 9817, 9901, 10111, 10141, 10159, 10267, 10369, 10429, 10477, 10501, 10597, 10639, 10729]
theorem cert96 : marks ps96 = bits ps96 := by rfl
def ps128 : List ℕ := [10771, 10831, 10867, 10909, 10939, 11047, 11131, 11161, 11467, 11719, 11731, 11821, 11839, 11941, 11959, 12007, 12157, 12379, 12391, 12409, 12511, 12547, 12577, 12601, 12739, 12757, 12841, 13009, 13291, 13327, 13399, 13477]
theorem cert128 : marks ps128 = bits ps128 := by rfl
def ps160 : List ℕ := [13597, 13681, 13711, 13807, 14107, 14281, 14401, 14737, 14821, 14827, 15031, 15121, 15319, 15331, 15349, 15361, 15451, 15511, 15661, 15679, 15727, 15907, 16087, 16141, 16231, 16249, 16369, 16381, 16411, 16477, 16831, 17029]
theorem cert160 : marks ps160 = bits ps160 := by rfl
def ps192 : List ℕ := [17047, 17167, 17209, 17239, 17299, 17449, 17569, 17659, 17737, 17761, 17839, 17911, 17971, 18199, 18229, 18301, 18307, 18397, 18427, 18451, 18637, 18919, 19141, 19231, 19249, 19417, 19441, 19477, 19609, 19687, 19801, 19861]
theorem cert192 : marks ps192 = bits ps192 := by rfl
def ps224 : List ℕ := [20149, 20287, 20389, 20407, 20719, 20749, 20959, 21031, 21061, 21157, 21247, 21391, 21517, 21559, 21577, 21661, 21751, 21817, 21859, 21871, 21997, 22027, 22039, 22129, 22171, 22291, 22447, 22567, 22741, 22777, 22861, 23011]
theorem cert224 : marks ps224 = bits ps224 := by rfl
def ps256 : List ℕ := [23059, 23227, 23371, 23431, 23497, 23581, 23689, 23719, 23917, 23977, 24169, 24229, 24379, 24439, 24499, 24571, 24691, 24697, 24859, 24877, 24907, 25087, 25117, 25219, 25261, 25411, 25609, 25747, 25759, 25801, 25819, 25867]
theorem cert256 : marks ps256 = bits ps256 := by rfl
def ps288 : List ℕ := [26017, 26029, 26209, 26227, 26347, 26407, 26449, 26539, 26647, 27061, 27271, 27277, 27397, 27457, 27481, 27529, 27631, 27799, 27847, 28069, 28087, 28099, 28219, 28597, 28621, 28657, 28759, 28927, 29059, 29101, 29179, 29389]
theorem cert288 : marks ps288 = bits ps288 := by rfl
def ps320 : List ℕ := [29437, 29569, 29581, 29587, 29641, 29959, 30091, 30187, 30367, 30427, 30631, 30637, 30697, 30859, 30931, 30949, 31039, 31177, 31219, 31327, 31387, 31477, 31657, 31687, 31729, 31771, 31849, 31957, 31981, 32089, 32191, 32341]
theorem cert320 : marks ps320 = bits ps320 := by rfl
def ps352 : List ℕ := [32359, 32377, 32467, 32497, 32587, 32647, 32707, 32749, 32839, 32887, 32917, 32941, 33181, 33199, 33469, 33529, 33547, 33589, 33619, 33721, 33769, 33829, 33937, 33997, 34159, 34267, 34327, 34471, 34501, 34651, 34729, 34849]
theorem cert352 : marks ps352 = bits ps352 := by rfl
def ps384 : List ℕ := [35089, 35149, 35227, 35281, 35311, 35521, 35797, 35911, 36037, 36097, 36217, 36241, 36451, 36559, 36571, 36721, 36877, 36919, 36979, 37117, 37171, 37357, 37537, 37879, 38167, 38281, 38317, 38449, 38461, 38629, 38677, 38767]
theorem cert384 : marks ps384 = bits ps384 := by rfl
def ps416 : List ℕ := [38851, 39019, 39199, 39241, 39439, 39511, 39619, 39667, 39679, 39937, 39979, 40087, 40099, 40189, 40231, 40351, 40507, 40609, 40627, 40699, 40801, 40867, 40927, 41257, 41341, 41539, 41617, 41761, 41947, 42169, 42181, 42187]
theorem cert416 : marks ps416 = bits ps416 := by rfl
def ps448 : List ℕ := [42349, 42397, 42751, 42829, 42841, 42961, 42967, 43051, 43237, 43321, 43609, 43651, 43669, 43759, 43777, 43801, 43867, 43969, 44101, 44179, 44221, 44257, 44269, 44371, 44491, 44617, 44701, 44971, 45139, 45247, 45361, 45691]
theorem cert448 : marks ps448 = bits ps448 := by rfl
def ps480 : List ℕ := [45751, 45949, 46021, 46027, 46147, 46261, 46399, 46411, 46441, 46471, 46567, 46639, 46831, 46861, 46867, 47059, 47119, 47137, 47161, 47431, 47491, 47521, 47581, 47629, 47791, 47797, 47869, 47977, 48259, 48337, 48487, 48589]
theorem cert480 : marks ps480 = bits ps480 := by rfl
def ps512 : List ℕ := [48649, 48751, 48781, 48859, 48889, 49369, 49681, 49741, 49789, 49807, 49891, 50311, 50329, 50359, 50461, 50497, 50527, 50539, 50599, 50647, 50821, 51151, 51157, 51199, 51229, 51241, 51481, 51631, 51679, 51721, 51871, 51991]
theorem cert512 : marks ps512 = bits ps512 := by rfl
def ps544 : List ℕ := [52069, 52081, 52267, 52321, 52387, 52579, 52747, 52807, 52837, 52951, 53047, 53419, 53917, 54049, 54319, 54361, 54409, 54421, 54517, 54577, 54631, 54727, 54829, 54979, 55051, 55117, 55147, 55201, 55249, 55291, 55621, 55711]
theorem cert544 : marks ps544 = bits ps544 := by rfl
def ps576 : List ℕ := [55819, 55849, 55921, 56239, 56269, 56359, 56401, 56437, 56671, 56701, 56737, 56779, 56827, 56929, 57037, 57139, 57241, 57349, 57427, 57487, 57637, 57727, 58129, 58207, 58369, 58567, 58711, 58789, 58897, 58921, 59011, 59029]
theorem cert576 : marks ps576 = bits ps576 := by rfl
def ps608 : List ℕ := [59107, 59149, 59209, 59221, 59281, 59377, 59407, 59419, 59467, 59617, 59797, 60037, 60217, 60397, 60601, 60637, 60679, 60727, 60889, 61099, 61129, 61231, 61339, 61561, 61627, 61819, 61909, 61927, 61981, 62191, 62347, 62659]
theorem cert608 : marks ps608 = bits ps608 := by rfl
def ps640 : List ℕ := [62701, 62761, 62791, 62971, 63031, 63097, 63211, 63241, 63337, 63397, 63409, 63499, 63541, 63559, 63577, 63649, 63667, 64081, 64627, 64717, 64879, 64891, 64927, 65101, 65119, 65287, 65551, 65581, 65647, 65707, 65719, 65731]
theorem cert640 : marks ps640 = bits ps640 := by rfl
def ps672 : List ℕ := [66109, 66271, 66457, 66601, 66949, 67129, 67189, 67411, 67447, 67489, 67777, 67867, 67891, 67987, 68071, 68161, 68371, 68389, 68437, 68581, 68767, 69427, 69499, 69709, 69739, 69877, 70117, 70177, 70309, 70351, 70381, 70429]
theorem cert672 : marks ps672 = bits ps672 := by rfl
def ps704 : List ℕ := [70657, 70687, 70951, 70999, 71161, 71167, 71191, 71287, 71347, 71359, 71569, 71671, 71881, 71917, 71947, 72019, 72229, 72277, 72649, 72859, 72871, 72949, 72997, 73039, 73387, 73459, 73477, 73849, 74077, 74161, 74209, 74287]
theorem cert704 : marks ps704 = bits ps704 := by rfl
def ps736 : List ℕ := [74419, 74521, 74551, 74587, 74731, 74857, 74887, 74929, 75109, 75211, 75277, 75679, 75721, 75781, 76147, 76159, 76231, 76249, 76369, 76441, 76519, 76537, 76561, 76597, 76651, 76837, 77017, 77041, 77359, 77377, 77419, 77479]
theorem cert736 : marks ps736 = bits ps736 := by rfl
def ps768 : List ℕ := [77521, 77659, 77689, 77839, 77899, 77929, 78079, 78157, 78277, 78301, 78511, 78541, 78577, 78781, 78979, 79147, 79399, 79411, 79549, 79579, 79669, 79861, 79939, 80071, 80107, 80239, 80317, 80491, 80599, 80629, 80671, 80677]
theorem cert768 : marks ps768 = bits ps768 := by rfl
def ps800 : List ℕ := [80911, 81049, 81097, 81199, 81457, 81619, 81649, 81727, 81769, 81847, 81931, 82039, 82207, 82339, 82507, 82567, 82591, 82657, 82759, 82837, 82939, 83047, 83089, 83407, 83641, 83701, 83737, 83869, 84211, 84307, 84559, 84631]
theorem cert800 : marks ps800 = bits ps800 := by rfl
def ps832 : List ℕ := [84649, 84811, 84859, 84967, 85021, 85087, 85381, 85429, 85597, 85627, 85639, 85717, 85909, 86011, 86017, 86131, 86197, 86287, 86341, 86509, 86599, 86857, 86869, 86959, 87037, 87121, 87211, 87337, 87421, 87541, 87559, 87649]
theorem cert832 : marks ps832 = bits ps832 := by rfl
def ps864 : List ℕ := [87691, 87739, 87751, 87991, 88117, 88129, 88321, 88327, 88609, 88651, 88657, 88789, 88861, 89101, 89137, 89671, 89689, 89899, 89917, 89977, 90067, 90217, 90289, 90379, 90469, 90481, 90499, 90529, 90631, 90697, 90709, 90841]
theorem cert864 : marks ps864 = bits ps864 := by rfl
def ps896 : List ℕ := [90901, 90931, 91009, 91411, 91807, 91867, 91951, 92041, 92107, 92227, 92251, 92269, 92377, 92401, 92479, 92671, 92737, 92791, 93739, 93787, 93901, 93997, 94009, 94201, 94207, 94309, 94321, 94351, 94447, 94561, 94597, 94771]
theorem cert896 : marks ps896 = bits ps896 := by rfl
def ps928 : List ℕ := [95419, 95479, 95539, 95917, 95947, 95989, 96097, 96157, 96337, 96661, 96739, 96769, 96907, 97231, 97327, 97429, 97441, 97501, 97561, 97687, 97879, 97987, 98251, 98467, 98731, 98737, 98947, 99079, 99181, 99367, 99469, 99667]
theorem cert928 : marks ps928 = bits ps928 := by rfl
def ps960 : List ℕ := [99709, 99871, 99961, 100129, 100207, 100297, 100357, 100459, 100537, 100621, 100927, 100981, 100987, 101197, 101221, 101377, 101419, 101527, 101611, 101641, 101701, 101719, 101797, 101839, 102019, 102031, 102259, 102667, 102679, 102769, 103087, 103141]
theorem cert960 : marks ps960 = bits ps960 := by rfl
def ps992 : List ℕ := [103171, 103399, 103567, 103669, 103687, 103837, 103867, 103969, 104107, 104161, 104239, 104347, 104677, 104761, 104779, 104827, 104851, 104917, 104959, 105199, 105211, 105229, 105379, 105607, 105667, 105817, 105967, 105997, 106129, 106189, 106207, 106219]
theorem cert992 : marks ps992 = bits ps992 := by rfl
def ps1024 : List ℕ := [106279, 106321, 106501, 106531, 106681, 106801, 106921, 107071, 107119, 107137, 107197, 107227, 107269, 107467, 107581, 107647, 107857, 107971, 108037, 108061, 108127, 108187, 108289, 108421, 108439, 108529, 108541, 108727, 108739, 108751, 108877, 108949]
theorem cert1024 : marks ps1024 = bits ps1024 := by rfl
def ps1056 : List ℕ := [108967, 108991, 109171, 109279, 109297, 109357, 109387, 109567, 109621, 109741, 109849, 110161, 110269, 110281, 110437, 110491, 110557, 110731, 110899, 111049, 111091, 111121, 111127, 111211, 111229, 111271, 111301, 111697, 111781, 111919, 111949, 112087]
theorem cert1056 : marks ps1056 = bits ps1056 := by rfl
def ps1088 : List ℕ := [112129, 112237, 112261, 112507, 112831, 112939, 112951, 113011, 113017, 113041, 113167, 113209, 113359, 113497, 113539, 113557, 113647, 113779, 113899, 113989, 114031, 114451, 114487, 114547, 114577, 114649, 114757, 114781, 114799, 114859, 114997, 115057]
theorem cert1088 : marks ps1088 = bits ps1088 := by rfl
def ps1120 : List ℕ := [115279, 115309, 115429, 115471, 115657, 115837, 115879, 116047, 116167, 116269, 116341, 116689, 117259, 117319, 117517, 117571, 118189, 118249, 118387, 118471, 118669, 118687, 118861, 119047, 119089, 119107, 119131, 119617, 119659, 119701, 119797, 119839]
theorem cert1120 : marks ps1120 = bits ps1120 := by rfl
def ps1152 : List ℕ := [119881, 119971, 120067, 120097, 120121, 120199, 120277, 120511, 120577, 120721, 120829, 120871, 120919, 120997, 121021, 121039, 121081, 121267, 121291, 121309, 121351, 121441, 121579, 121609, 121711, 121789, 122011, 122167, 122251, 122389, 122449, 122509]
theorem cert1152 : marks ps1152 = bits ps1152 := by rfl
def ps1184 : List ℕ := [122557, 122611, 122719, 122839, 122869, 122929, 123049, 123229, 123307, 123427, 123619, 123787, 123817, 123931, 123997, 124021, 124147, 124231, 124351, 124477, 124561, 124567, 124717, 124819, 124951, 125119, 125371, 125527, 125659, 125707, 125821, 125887]
theorem cert1184 : marks ps1184 = bits ps1184 := by rfl
def ps1216 : List ℕ := [126001, 126031, 126037, 126079, 126097, 126199, 126211, 126229, 126307, 126541, 126601, 126757, 126961, 127189, 127207, 127297, 127549, 127597, 127669, 127837, 128047, 128119, 128221, 128239, 128287, 128311, 128341, 128437, 128449, 128521, 128749, 128761]
theorem cert1216 : marks ps1216 = bits ps1216 := by rfl
def ps1248 : List ℕ := [128767, 128941, 128959, 129037, 129121, 129229, 129277, 129499, 129529, 129631, 129841, 129967, 130147, 130261, 130279, 130489, 131101, 131221, 131431, 131479, 131497, 131581, 131731, 131797, 131839, 131941, 131959, 132001, 132019, 132049, 132109]
theorem cert1248 : marks ps1248 = bits ps1248 := by rfl
def covered : ℕ := (((((rows divs0 ||| (rows divs1 ||| rows divs2)) ||| (rows divs3 ||| (rows divs4 ||| rows divs5))) ||| ((rows divs6 ||| (rows divs7 ||| rows divs8)) ||| (rows divs9 ||| (bits ps0 ||| bits ps32)))) ||| (((bits ps64 ||| (bits ps96 ||| bits ps128)) ||| (bits ps160 ||| (bits ps192 ||| bits ps224))) ||| ((bits ps256 ||| (bits ps288 ||| bits ps320)) ||| ((bits ps352 ||| bits ps384) ||| (bits ps416 ||| bits ps448))))) ||| ((((bits ps480 ||| (bits ps512 ||| bits ps544)) ||| (bits ps576 ||| (bits ps608 ||| bits ps640))) ||| ((bits ps672 ||| (bits ps704 ||| bits ps736)) ||| (bits ps768 ||| (bits ps800 ||| bits ps832)))) ||| (((bits ps864 ||| (bits ps896 ||| bits ps928)) ||| (bits ps960 ||| (bits ps992 ||| bits ps1024))) ||| ((bits ps1056 ||| (bits ps1088 ||| bits ps1120)) ||| ((bits ps1152 ||| bits ps1184) ||| (bits ps1216 ||| bits ps1248))))))
theorem full : covered &&& ((1 <<< 132274)-1) = (1 <<< 132274)-1 := by rfl

theorem impossible (p : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime (264548-p))
    (hlt : p < 132274) (a : hit p = true) (b : hit (264548-p) = true) : False := by
  have hc := congrArg (fun n : ℕ => n.testBit p) full
  simp only [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, hlt, decide_true, Bool.and_true] at hc

  simp only [covered, Nat.testBit_or, noRow p hp hq hlt divs0 bounds0, noRow p hp hq hlt divs1 bounds1, noRow p hp hq hlt divs2 bounds2, noRow p hp hq hlt divs3 bounds3, noRow p hp hq hlt divs4 bounds4, noRow p hp hq hlt divs5 bounds5, noRow p hp hq hlt divs6 bounds6, noRow p hp hq hlt divs7 bounds7, noRow p hp hq hlt divs8 bounds8, noRow p hp hq hlt divs9 bounds9, ← cert0, ← cert32, ← cert64, ← cert96, ← cert128, ← cert160, ← cert192, ← cert224, ← cert256, ← cert288, ← cert320, ← cert352, ← cert384, ← cert416, ← cert448, ← cert480, ← cert512, ← cert544, ← cert576, ← cert608, ← cert640, ← cert672, ← cert704, ← cert736, ← cert768, ← cert800, ← cert832, ← cert864, ← cert896, ← cert928, ← cert960, ← cert992, ← cert1024, ← cert1056, ← cert1088, ← cert1120, ← cert1152, ← cert1184, ← cert1216, ← cert1248, noMark a b, Bool.or_false] at hc
  contradiction

theorem good (x : ℕ) (h :
    let R := fun y : ℕ => ∑ i ∈ Finset.range (Nat.log 10 y + 1),
      (y/10^i % 10)*10^(Nat.log 10 y-i)
    let T := fun y => y + R y
    (T^[3]) x = R ((T^[3]) x) ∧ ∀ j < 3, (T^[j]) x ≠ R ((T^[j]) x)) :
    hit x = true := by
  simp only [← auxSum] at h
  simp only [hit, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  exact ⟨⟨⟨h.2 0 (by decide), h.2 1 (by decide)⟩, h.2 2 (by decide)⟩, h.1⟩

end FastBitmaskSieve
open FastBitmaskSieve



theorem Conjectures.Cuts.Refute2043b8f307ee753265bab02c : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let R := fun x : ℕ => ∑ i ∈ Finset.range (Nat.log 10 x + 1),
        (x/10^i % 10)*10^(Nat.log 10 x-i)
      let T := fun x : ℕ => x + R x
      let H := fun x t : ℕ => (T^[t]) x = R ((T^[t]) x) ∧
        ∀ j < t, (T^[j]) x ≠ R ((T^[j]) x)
      ∀ t ∈ Finset.Icc 2 3, ∃ p q : ℕ, p < q ∧ p+q=n ∧ Nat.Prime p ∧ Nat.Prime q ∧ H p t ∧ H q t) := by
  intro h
  obtain ⟨p,q,hl,he,hp,hq,ha,hb⟩ := h 264548 (by omega) ⟨132274, by omega⟩ 3
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have eq : 264548 - p = q := by omega
  exact impossible p hp (eq.symm ▸ hq) (by omega) (good p ha) (by rw [eq]; exact good q hb)

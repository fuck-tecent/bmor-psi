import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

namespace Park262268

open Finset

private def N : ℕ := 262268
private def HALF : ℕ := 131134

private def pat (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => let w := pat d k; w ||| (w <<< (d * 2 ^ k))

private def rowP (d : ℕ) : ℕ :=
  pat d (18 - Nat.log 2 d) <<< (2 * d)

private def rowQ (d : ℕ) : ℕ :=
  pat d (18 - Nat.log 2 d) <<< (N % d)

private def badP : ℕ → ℕ
  | 0 => 3
  | j + 1 => badP j ||| rowP (j + 2)

private def badQ : ℕ → ℕ
  | 0 => 0
  | j + 1 => badQ j ||| rowQ (j + 2)

private def bitsP : ℕ :=
  (2 ^ HALF - 1) ^^^ ((badP 362) &&& (2 ^ HALF - 1))

private def bitsQ : ℕ :=
  (2 ^ HALF - 1) ^^^ ((badQ 511) &&& (2 ^ HALF - 1))

private def cBit : ℕ := bitsP &&& bitsQ

private def golds : List ℕ := [
  7, 31, 37, 157, 199, 241, 421, 547, 571, 631, 691, 739, 829, 967, 997, 1039,
  1237, 1327, 1459, 1597, 1621, 1699, 1741, 1801, 1951, 1999, 2089, 2131, 2179, 2221, 2251, 2467,
  2551, 2647, 2731, 2857, 2887, 3049, 3067, 3109, 3169, 3259, 3301, 3319, 3547, 3571, 3631, 3637,
  3769, 3847, 3931, 4027, 4057, 4111, 4159, 4201, 4561, 4597, 4657, 4729, 4831, 4861, 4957, 4987,
  5107, 5437, 5569, 5581, 5659, 5689, 5701, 5779, 5827, 6079, 6121, 6151, 6211, 6247, 6361, 6421,
  6427, 6619, 6679, 6781, 6907, 7219, 7297, 7309, 7369, 7411, 7477, 7537, 7621, 7879, 8011, 8059,
  8089, 8221, 8269, 8317, 8389, 8467, 8527, 8629, 8731, 8737, 8761, 8821, 8887, 9109, 9187, 9319,
  9349, 9391, 9439, 9601, 9661, 9679, 9787, 9811, 9859, 9949, 10099, 10111, 10267, 10321, 10459, 10477,
  10531, 10567, 10657, 10729, 10831, 10837, 10909, 11047, 11071, 11119, 11197, 11299, 11317, 11491, 11527, 11587,
  11779, 11827, 12211, 12241, 12301, 12409, 12457, 12541, 12547, 12829, 12841, 13171, 13297, 13381, 13399, 13417,
  13441, 13567, 13627, 13681, 13759, 13807, 13879, 14011, 14107, 14149, 14197, 14389, 14551, 14557, 14737, 14767,
  14887, 14929, 15199, 15289, 15331, 15349, 15361, 15451, 15559, 15607, 15661, 15877, 15907, 15919, 15991, 16369,
  16417, 16447, 16741, 16747, 16831, 16879, 17011, 17137, 17239, 17431, 17509, 17581, 17599, 17707, 17761, 17839,
  17911, 17929, 17971, 17977, 18049, 18121, 18127, 18181, 18379, 18397, 18439, 18481, 18637, 18679, 18691, 19009,
  19237, 19381, 19471, 19489, 19609, 19717, 19759, 19777, 19801, 19819, 19891, 20011, 20071, 20107, 20149, 20287,
  20347, 20407, 20707, 20731, 20947, 21019, 21061, 21499, 21529, 21661, 21751, 21997, 22129, 22159, 22291, 22531,
  22741, 22807, 22921, 23017, 23131, 23251, 23371, 23431, 23509, 23539, 23629, 23677, 23899, 23929, 23977, 24001,
  24007, 24061, 24097, 24109, 24169, 24229, 24391, 24697, 24781, 24859, 24889, 24907, 24967, 25111, 25117, 25321,
  25561, 25609, 25741, 25819, 25939, 25981, 26161, 26251, 26317, 26479, 26647, 26731, 26821, 26959, 27091, 27109,
  27211, 27259, 27337, 27361, 27457, 27487, 27541, 27697, 27739, 27997, 28051, 28057, 28081, 28087, 28201, 28351,
  28387, 28579, 28627, 28669, 28711, 28759, 28921, 28927, 29017, 29527, 29569, 29587, 29599, 29671, 29851, 30097,
  30139, 30187, 30307, 30367, 30391, 30427, 30469, 30559, 30637, 30661, 30697, 30859, 30937, 31159, 31189, 31237,
  31249, 31267, 31327, 31489, 31657, 31729, 31957, 32029, 32119, 32191, 32251, 32371, 32491, 32497, 32569, 32587,
  32707, 32719, 32749, 32869, 32917, 33409, 33427, 33469, 33751, 33757, 33811, 33931, 33937, 33961, 33967, 34057,
  34129, 34141, 34171, 34471, 34549, 34687, 34849, 34897, 35257, 35449, 35491, 35527, 35911, 36037, 36067, 36241,
  36307, 36319, 36571, 36739, 36919, 36979, 37159, 37189, 37201, 37321, 37339, 37357, 37591, 37657, 37699, 37951,
  38047, 38119, 38167, 38197, 38299, 38329, 38431, 38557, 38839, 38977, 39139, 39181, 39217, 39301, 39667, 39769,
  39901, 39979, 40471, 40531, 40591, 40597, 40609, 40759, 40771, 40867, 41017, 41221, 41389, 41479, 41521, 41911,
  41941, 42331, 42337, 42379, 42397, 42589, 42649, 42751, 42859, 42967, 43051, 43177, 43237, 43321, 43411, 43591,
  43627, 43669, 43717, 43759, 43789, 43867, 44041, 44119, 44131, 44221, 44497, 44587, 44839, 44917, 44959, 45061,
  45427, 45439, 45481, 45589, 45691, 45697, 45817, 45949, 45979, 46051, 46141, 46309, 46411, 46441, 46471, 46681,
  46747, 46771, 46807, 47419, 47497, 47527, 47629, 47737, 47869, 47917, 48049, 48079, 48091, 48121, 48247, 48259,
  48409, 48541, 48619, 48679, 48787, 48871, 48907, 49171, 49177, 49201, 49417, 49477, 49597, 49681, 49711, 49789,
  49801, 49807, 49831, 50101, 50341, 50377, 50527, 50587, 50671, 50767, 50929, 50971, 51217, 51229, 51307, 51361,
  51637, 51769, 51787, 51907, 51949, 51991, 52021, 52027, 52081, 52237, 52249, 52291, 52501, 52561, 52567, 52609,
  52837, 52951, 52957, 52999, 53047, 53089, 53197, 53239, 53377, 53569, 53611, 53881, 53959, 54037, 54121, 54139,
  54421, 54469, 54499, 54547, 54559, 54679, 54721, 54727, 54751, 54787, 54799, 55147, 55207, 55351, 55381, 55441,
  55717, 55807, 55849, 55921, 55927, 55987, 56311, 56431, 56509, 56611, 56731, 56827, 56911, 56929, 56941, 57097,
  57139, 57397, 57487, 57601, 57667, 57751, 57781, 57787, 57829, 57901, 58321, 58411, 58699, 59281, 59539, 59629,
  59797, 59887, 59929, 60037, 60139, 60169, 60271, 60289, 60331, 60601, 60607, 60679, 60757, 60961, 61057, 61129,
  61231, 61261, 61297, 61339, 61471, 61681, 61861, 61927, 62011, 62137, 62347, 62539, 62581, 62701, 62851, 62869,
  63247, 63331, 63367, 63409, 63439, 63499, 63697, 63799, 63841, 64171, 64237, 64381, 64489, 64579, 64591, 64621,
  64627, 64717, 64747, 64849, 64879, 64921, 64927, 64969, 65011, 65167, 65179, 65437, 65497, 65551, 65581, 65587,
  65707, 65719, 65809, 65839, 65881, 66067, 66109, 66271, 66301, 66337, 66361, 66529, 66571, 66841, 66949, 67141,
  67219, 67369, 67399, 67429, 67699, 67741, 67789, 67891, 68071, 68311, 68329, 68821, 68881, 69067, 69259, 69337,
  69379, 69457, 69697, 69739, 69877, 69997, 70009, 70039, 70177, 70717, 70969, 71347, 71359, 71551, 71569, 71761,
  71881, 71899, 71947, 71971, 72019, 72109, 72139, 72271, 72307, 72367, 72469, 72577, 72649, 72739, 72907, 72931,
  72997, 73039, 73141, 73327, 73477, 73561, 73867, 73951, 74071, 74131, 74161, 74257, 74317, 74761, 74797, 74827,
  74929, 75079, 75391, 75511, 75541, 75619, 75787, 75967, 75997, 76039, 76081, 76231, 76249, 76261, 76471, 76519,
  76561, 76717, 76777, 76801, 77047, 77101, 77137, 77191, 77269, 77431, 77491, 77557, 77617, 77641, 77659, 77899,
  77977, 78079, 78157, 78229, 78439, 78571, 78577, 78607, 78691, 78697, 78781, 78919, 78979, 79201, 79231, 79411,
  79609, 79627, 79669, 79801, 80167, 80209, 80221, 80239, 80287, 80341, 80491, 80557, 80599, 80629, 80809, 81049,
  81181, 81421, 81457, 81517, 81727, 81931, 81937, 82009, 82021, 82171, 82261, 82267, 82279, 82351, 82531, 82549,
  82609, 82981, 83059, 83101, 83227, 83437, 83449, 83641, 83701, 83737, 84061, 84127, 84199, 84229, 84247, 84319,
  84457, 84481, 84589, 84787, 84859, 84967, 85159, 85369, 85381, 85411, 85627, 85639, 85669, 85711, 85717, 85837,
  86077, 86179, 86371, 86509, 86857, 86959, 87187, 87277, 87337, 87547, 87589, 87631, 87697, 87811, 87931, 88177,
  88261, 88609, 88651, 88729, 88771, 89119, 89209, 89269, 89527, 89611, 89671, 89779, 89917, 89989, 90121, 90199,
  90247, 90379, 90469, 90511, 90631, 90697, 90709, 90787, 90841, 90997, 91099, 91297, 91369, 91381, 91387, 91411,
  91459, 91621, 91711, 91771, 91921, 91969, 92041, 92221, 92311, 92317, 92377, 92431, 92479, 92641, 92737, 92767,
  92779, 92899, 92941, 93139, 93199, 93487, 93637, 93787, 93811, 93937, 94057, 94117, 94201, 94351, 94747, 94777,
  94819, 94951, 94999, 95071, 95191, 95401, 95419, 95461, 95527, 95701, 95707, 95869, 95911, 95917, 95971, 96079,
  96337, 96451, 96457, 96469, 96601, 96667, 96757, 96799, 97021, 97039, 97231, 97387, 97429, 97459, 97501, 97561,
  97651, 97687, 97849, 97927, 98017, 98179, 98257, 98407, 98479, 98641, 98947, 99139, 99241, 99367, 99409, 99439,
  99529, 99559, 99577, 99667, 99817, 99829, 99877, 99991, 100189, 100291, 100297, 100357, 100537, 100609, 100669, 100699,
  100741, 100747, 100927, 100987, 101119, 101197, 101209, 101221, 101287, 101581, 101599, 101641, 102061, 102181, 102259, 102337,
  102397, 102481, 102499, 102547, 102679, 102769, 102811, 102931, 103069, 103099, 103171, 103387, 103651, 103657, 103687, 104059,
  104107, 104239, 104707, 104779, 104917, 104947, 105037, 105211, 105367, 105541, 105649, 105667, 105691, 105907, 106129, 106207,
  106261, 106417, 106537, 106669, 106699, 106747, 106759, 107077, 107101, 107251, 107599, 107647, 107881, 108109, 108187, 108211,
  108271, 108379, 108529, 108739, 108769, 108799, 108949, 108991, 109201, 109267, 109279, 109321, 109597, 109639, 109807, 109849,
  109891, 110251, 110359, 110419, 110581, 110587, 110731, 110989, 111031, 111127, 111211, 111217, 111301, 111697, 111751, 111829,
  112207, 112297, 112429, 112501, 112771, 112927, 113011, 113017, 113149, 113167, 113209, 113341, 113557, 113719, 113731, 113797,
  113989, 114067, 114319, 114661, 114781, 114859, 115057, 115117, 115237, 115279, 115327, 115741, 115831, 115861, 115879, 116047,
  116107, 116191, 116257, 116371, 116461, 116491, 116719, 116791, 116797, 116827, 117259, 117307, 117511, 117517, 117679, 117727,
  117757, 117787, 117841, 117889, 117979, 118297, 118387, 118471, 118549, 118717, 118801, 119131, 119299, 119557, 119569, 119611,
  119659, 119677, 119701, 119971, 120079, 120157, 120277, 120331, 120397, 120619, 120739, 120829, 120871, 121189, 121291, 121441,
  121507, 121579, 121591, 121609, 121711, 121867, 121951, 122041, 122299, 122347, 122509, 122839, 122929, 122971, 123001, 123091,
  123379, 123427, 123439, 123631, 123757, 123817, 123931, 123979, 124021, 124087, 124477, 124561, 124777, 124909, 125017, 125029,
  125149, 125269, 125371, 125407, 125617, 125731, 125737, 125821, 125941, 125959, 126031, 126079, 126199, 126211, 126241, 126481,
  126487, 126541, 126547, 126631, 126757, 126859, 126949, 126967, 127219, 127249, 127261, 127321, 127591, 127681, 127867, 128221,
  128287, 128437, 128467, 128551, 128599, 128749, 128941, 129229, 129517, 129529, 129589, 129607, 129631, 129757, 129769, 129901,
  129937, 130021, 130027, 130069, 130099, 130267, 130369, 130489, 130651, 130657, 130687, 130957
]

private def listMask : List ℕ → ℕ
  | [] => 0
  | p :: ps => (1 <<< p) ||| listMask ps

private def isSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isSorted (b :: rest)

private def winPref (w : List ℕ) (i : ℕ) : ℕ :=
  w.countP (fun p => decide (p / 2 % 16 < i))

private def winOk (w : List ℕ) : Bool :=
  (List.range 15).all (fun t => decide (t + 1 < winPref w (t + 1))) &&
  let W := ((List.range 16).map (fun t => winPref w (t + 1) - (t + 1))).sum
  decide (16 ≤ W ∧ W ^ 2 ≤ 4096)

private def checkAllWindows : ℕ → List ℕ → Bool
  | _, [] => true
  | j, a :: rest =>
    if (a :: rest).length < 16 then true
    else
      (decide (208 ≤ j ∧ j ≤ 223) || !winOk ((a :: rest).take 16)) &&
      checkAllWindows (j + 1) rest

-- Part 1: Exact two-direction bit-sieve on [0, HALF)

private lemma pat_testBit_true (d : ℕ) : ∀ k m, (pat d k).testBit m = true → d ∣ m := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have : m = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp (by simpa [pat] using hm)
    subst this
    exact dvd_zero d
  | succ k ih =>
    intro m hm
    simp only [pat, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hm
    rcases hm with h1 | ⟨hge, h2⟩
    · exact ih m h1
    · have hd1 : d ∣ m - d * 2 ^ k := ih (m - d * 2 ^ k) h2
      have heq : m = (m - d * 2 ^ k) + d * 2 ^ k := by omega
      rw [heq]
      exact dvd_add hd1 (dvd_mul_right d _)

private lemma pat_testBit_of_dvd (d : ℕ) (hd : 0 < d) :
    ∀ k m, d ∣ m → m < d * 2 ^ k → (pat d k).testBit m = true := by
  intro k
  induction k with
  | zero =>
    intro m hdvd hlt
    have hm0 : m = 0 := by
      rcases hdvd with ⟨c, rfl⟩
      have : c = 0 := by nlinarith
      simp [this]
    subst hm0
    simp [pat]
  | succ k ih =>
    intro m hdvd hlt
    simp only [pat, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    by_cases hsmall : m < d * 2 ^ k
    · exact Or.inl (ih m hdvd hsmall)
    · right
      refine ⟨by omega, ih (m - d * 2 ^ k) ?_ ?_⟩
      · rcases hdvd with ⟨c, rfl⟩
        refine ⟨c - 2 ^ k, ?_⟩
        have hc : 2 ^ k ≤ c := by nlinarith
        rw [Nat.mul_sub_left_distrib]
      · have : d * 2 ^ (k + 1) = d * 2 ^ k + d * 2 ^ k := by
          rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two]
        omega

private lemma d_mul_pow_gt (d : ℕ) (hd : 2 ≤ d) (hdle : d ≤ 512) :
    HALF < d * 2 ^ (18 - Nat.log 2 d) := by
  have hlog : Nat.log 2 d < 10 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    omega
  have hpow : 2 ^ Nat.log 2 d ≤ d := Nat.pow_log_le_self 2 (by omega)
  have hmul : 2 ^ 18 ≤ d * 2 ^ (18 - Nat.log 2 d) := by
    calc 2 ^ 18 = 2 ^ Nat.log 2 d * 2 ^ (18 - Nat.log 2 d) := by
          rw [← pow_add]; congr 1; omega
      _ ≤ d * 2 ^ (18 - Nat.log 2 d) := Nat.mul_le_mul_right _ hpow
  dsimp [HALF]
  omega

private lemma rowP_iff (d p : ℕ) (hd : 2 ≤ d) (hdle : d ≤ 363) (hp : p < HALF) :
    (rowP d).testBit p = true ↔ 2 * d ≤ p ∧ d ∣ p := by
  simp only [rowP, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hge, ht⟩
    refine ⟨hge, ?_⟩
    have hd1 : d ∣ p - 2 * d := pat_testBit_true d _ _ ht
    have heq : p = (p - 2 * d) + 2 * d := by omega
    rw [heq]
    exact dvd_add hd1 (dvd_mul_left d 2)
  · rintro ⟨hge, hdvd⟩
    refine ⟨hge, pat_testBit_of_dvd d (by omega) _ (p - 2 * d) ?_ ?_⟩
    · rcases hdvd with ⟨c, rfl⟩
      refine ⟨c - 2, ?_⟩
      have : 2 ≤ c := by nlinarith
      rw [Nat.mul_sub_left_distrib]
      omega
    · have := d_mul_pow_gt d hd (by omega)
      omega

private lemma rowQ_iff (d p : ℕ) (hd : 2 ≤ d) (hdle : d ≤ 512) (hp : p < HALF) :
    (rowQ d).testBit p = true ↔ d ∣ (N - p) := by
  simp only [rowQ, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  have hpN : p ≤ N := by dsimp [N, HALF] at hp ⊢; omega
  constructor
  · rintro ⟨hge, ht⟩
    have hd1 : d ∣ p - N % d := pat_testBit_true d _ _ ht
    have hmod : p % d = N % d := by
      rcases hd1 with ⟨c, hc⟩
      have hpeq : p = N % d + d * c := by omega
      rw [hpeq, Nat.add_mul_mod_self_left, Nat.mod_mod]
    exact (Nat.modEq_iff_dvd' hpN).mp hmod
  · intro hdvd
    have hmod : p % d = N % d := (Nat.modEq_iff_dvd' hpN).mpr hdvd
    have hge : N % d ≤ p := by rw [← hmod]; exact Nat.mod_le p d
    refine ⟨hge, pat_testBit_of_dvd d (by omega) _ (p - N % d) ?_ ?_⟩
    · have : p % d = (N % d) % d := by rw [Nat.mod_mod]; exact hmod
      exact (Nat.modEq_iff_dvd' hge).mp this.symm
    · have := d_mul_pow_gt d hd hdle
      omega

private lemma badP_iff (j p : ℕ) (hj : j ≤ 362) (hp : p < HALF) :
    (badP j).testBit p = true ↔ p < 2 ∨ ∃ d, 2 ≤ d ∧ d ≤ j + 1 ∧ 2 * d ≤ p ∧ d ∣ p := by
  induction j with
  | zero =>
    simp only [badP]
    constructor
    · intro h
      left
      by_contra hge
      have h3 : (3 : ℕ) < 2 ^ p := lt_of_lt_of_le (by decide : 3 < 2 ^ 2)
        (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow h3] at h
      exact Bool.false_ne_true h
    · rintro (hlt | ⟨d, hd, hle, _⟩)
      · have : p = 0 ∨ p = 1 := by omega
        rcases this with rfl | rfl <;> decide
      · omega
  | succ j ih =>
    simp only [badP, Nat.testBit_or, Bool.or_eq_true]
    rw [ih (by omega), rowP_iff (j + 2) p (by omega) (by omega) hp]
    constructor
    · rintro ((hlt | ⟨d, hd1, hd2, h2d, hdvd⟩) | ⟨h2d, hdvd⟩)
      · exact Or.inl hlt
      · exact Or.inr ⟨d, hd1, by omega, h2d, hdvd⟩
      · exact Or.inr ⟨j + 2, by omega, by omega, h2d, hdvd⟩
    · rintro (hlt | ⟨d, hd1, hd2, h2d, hdvd⟩)
      · exact Or.inl (Or.inl hlt)
      · by_cases heq : d = j + 2
        · subst heq; exact Or.inr ⟨h2d, hdvd⟩
        · exact Or.inl (Or.inr ⟨d, hd1, by omega, h2d, hdvd⟩)

private lemma badQ_iff (j p : ℕ) (hj : j ≤ 511) (hp : p < HALF) :
    (badQ j).testBit p = true ↔ ∃ d, 2 ≤ d ∧ d ≤ j + 1 ∧ d ∣ (N - p) := by
  induction j with
  | zero =>
    simp only [badQ, Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨d, hd, hle, _⟩
    omega
  | succ j ih =>
    simp only [badQ, Nat.testBit_or, Bool.or_eq_true]
    rw [ih (by omega), rowQ_iff (j + 2) p (by omega) (by omega) hp]
    constructor
    · rintro (⟨d, hd1, hd2, hdvd⟩ | hdvd)
      · exact ⟨d, hd1, by omega, hdvd⟩
      · exact ⟨j + 2, by omega, by omega, hdvd⟩
    · rintro ⟨d, hd1, hd2, hdvd⟩
      by_cases heq : d = j + 2
      · subst heq; exact Or.inr hdvd
      · exact Or.inl ⟨d, hd1, by omega, hdvd⟩

private lemma bitsP_iff (p : ℕ) : bitsP.testBit p = true ↔ p < HALF ∧ Nat.Prime p := by
  by_cases hp : p < HALF
  · simp only [bitsP, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      hp, decide_true, Bool.and_true]
    rw [Bool.true_xor, Bool.not_eq_true', ← Bool.not_eq_true, badP_iff 362 p (by omega) hp]
    constructor
    · intro hnot
      push Not at hnot
      rcases hnot with ⟨h2, hnodvd⟩
      refine ⟨trivial, ?_⟩
      rw [Nat.prime_def_le_sqrt]
      refine ⟨h2, fun d hd hsq hdvd => ?_⟩
      have hle : d ≤ 363 := by
        have : Nat.sqrt p < 364 := by
          rw [Nat.sqrt_lt]
          dsimp [HALF] at hp
          omega
        omega
      have hdd : d * d ≤ p := Nat.le_sqrt.mp hsq
      have h2d : 2 * d ≤ p := by nlinarith
      exact hnodvd d hd (by omega) h2d hdvd
    · rintro ⟨_, hpr⟩
      push Not
      refine ⟨hpr.two_le, fun d hd _ h2d hdvd => ?_⟩
      rcases hpr.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
  · simp only [bitsP, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      hp, decide_false, Bool.and_false, Bool.xor_self, Bool.false_eq_true, false_iff]
    tauto

private lemma bitsQ_iff (p : ℕ) : bitsQ.testBit p = true ↔ p < HALF ∧ Nat.Prime (N - p) := by
  by_cases hp : p < HALF
  · simp only [bitsQ, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      hp, decide_true, Bool.and_true]
    rw [Bool.true_xor, Bool.not_eq_true', ← Bool.not_eq_true, badQ_iff 511 p (by omega) hp]
    have hqge : 131134 < N - p := by dsimp [N, HALF] at hp ⊢; omega
    have hqle : N - p ≤ 262268 := by dsimp [N]; omega
    constructor
    · intro hnot
      push Not at hnot
      refine ⟨trivial, ?_⟩
      rw [Nat.prime_def_le_sqrt]
      refine ⟨by omega, fun d hd hsq hdvd => ?_⟩
      have hle : d ≤ 512 := by
        have : Nat.sqrt (N - p) < 513 := by
          rw [Nat.sqrt_lt]
          omega
        omega
      exact hnot d hd (by omega) hdvd
    · rintro ⟨_, hpr⟩
      push Not
      intro d hd hle hdvd
      rcases hpr.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
  · simp only [bitsQ, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      hp, decide_false, Bool.and_false, Bool.xor_self, Bool.false_eq_true, false_iff]
    tauto

private lemma listMask_iff (L : List ℕ) (p : ℕ) :
    (listMask L).testBit p = true ↔ p ∈ L := by
  induction L with
  | nil => simp [listMask]
  | cons a as ih =>
    simp only [listMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, List.mem_cons]
    rw [ih]
    constructor
    · rintro (⟨hge, h1⟩ | hrest)
      · left
        have h0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h1
        omega
      · exact Or.inr hrest
    · rintro (rfl | hrest)
      · left; refine ⟨le_refl _, ?_⟩; rw [Nat.sub_self]; rfl
      · exact Or.inr hrest

private lemma cBit_eq_listMask : cBit = listMask golds := by
  decide +kernel

private lemma golds_valid :
    isSorted golds = true ∧ checkAllWindows 0 golds = true := by
  decide +kernel

private lemma mem_golds_iff (p : ℕ) :
    p ∈ golds ↔ p < HALF ∧ Nat.Prime p ∧ Nat.Prime (N - p) := by
  rw [← listMask_iff, ← cBit_eq_listMask]
  simp only [cBit, Nat.testBit_and, Bool.and_eq_true, bitsP_iff, bitsQ_iff]
  tauto

-- Part 2: Sorted list properties & window correspondence

private lemma sorted_getElem_lt : ∀ (L : List ℕ), isSorted L = true →
    ∀ i j (hi : i < L.length) (hj : j < L.length), i < j → L[i] < L[j] := by
  intro L
  induction L with
  | nil => intro _ i j hi; simp at hi
  | cons a as ih =>
    cases as with
    | nil => intro _ i j hi hj hij; simp at hi hj; omega
    | cons b bs =>
      intro hs i j hi hj hij
      simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq] at hs
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          cases j' with
          | zero => exact hs.1
          | succ j'' =>
            have h1 : b < (b :: bs)[j'' + 1]'(by simpa using hj) :=
              ih hs.2 0 (j'' + 1) (by simp) (by simpa using hj) (by omega)
            exact lt_trans hs.1 h1
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact ih hs.2 i' j' (by simpa using hi) (by simpa using hj) (by omega)

private lemma nodup_of_sorted (L : List ℕ) (hs : isSorted L = true) : L.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  dsimp only at hij
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have := sorted_getElem_lt L hs i.val j.val i.isLt j.isLt hlt
    omega
  · have := sorted_getElem_lt L hs j.val i.val j.isLt i.isLt hgt
    omega

private lemma checkAllWindows_sound : ∀ (L : List ℕ) (j0 k : ℕ),
    checkAllWindows j0 L = true → k + 16 ≤ L.length →
    (208 ≤ j0 + k ∧ j0 + k ≤ 223) ∨ winOk ((L.drop k).take 16) = false := by
  intro L
  induction L with
  | nil => intro _ _ _ hlen; simp at hlen
  | cons a rest ih =>
    intro j0 k hchk hlen
    have hge16 : ¬ ((a :: rest).length < 16) := by omega
    simp only [checkAllWindows, hge16, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, Bool.not_eq_true'] at hchk
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.drop_zero]
      exact hchk.1
    | succ k' =>
      simp only [List.drop_succ_cons]
      have h1 := ih (j0 + 1) k' hchk.2 (by simpa using hlen)
      have hadd : j0 + 1 + k' = j0 + (k' + 1) := by omega
      rw [hadd] at h1
      exact h1

private lemma log2_N : Nat.log 2 N = 18 := by
  rw [Nat.log_eq_iff (by decide)]
  dsimp [N]
  omega

private lemma log2_18 : Nat.log 2 18 = 4 := by
  decide

end Park262268

theorem Conjectures.Cuts.Refuteb65bf9314c2dda44078eb8d5 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let d : ℕ := 2 ^ (Nat.log 2 k)
      let C := (Finset.range (n/2)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p))
      let R := fun p : ℕ => (C.filter (fun q => q < p)).card
      let H := fun j : ℕ =>
        let S := C.filter (fun p => j ≤ R p ∧ R p < j+d)
        let F := fun i : ℕ => (S.filter (fun p => p / 2 % d < i)).card
        let W := ∑ i ∈ Finset.Icc 1 d, (F i - i)
        S.card = d ∧ (∀ i ∈ Finset.Ico 1 d, i < F i) ∧ d ≤ W ∧ W^2 ≤ d^3
      ∃ x y : ℕ, x+d ≤ y ∧ H x ∧ H y) := by
  intro h
  classical
  have hN := h Park262268.N (by dsimp [Park262268.N]; omega) ⟨131134, rfl⟩
  dsimp only at hN
  rw [Park262268.log2_N, Park262268.log2_18] at hN
  have hd16 : (2 : ℕ) ^ 4 = 16 := by decide
  rw [hd16] at hN
  have hhalf : Park262268.N / 2 = Park262268.HALF := rfl
  rw [hhalf] at hN
  let C := (Finset.range Park262268.HALF).filter (fun p => Nat.Prime p ∧ Nat.Prime (Park262268.N - p))
  let R := fun p : ℕ => (C.filter (fun q => q < p)).card
  have hC_eq : C = Park262268.golds.toFinset := by
    ext p
    rw [List.mem_toFinset, Park262268.mem_golds_iff]
    simp only [C, Finset.mem_filter, Finset.mem_range]
  have hsorted : Park262268.isSorted Park262268.golds = true := Park262268.golds_valid.1
  have hnodup : Park262268.golds.Nodup := Park262268.nodup_of_sorted _ hsorted
  have hR_get : ∀ k (hk : k < Park262268.golds.length), R Park262268.golds[k] = k := by
    intro k hk
    have hfilt : C.filter (fun q => q < Park262268.golds[k]) = (Park262268.golds.take k).toFinset := by
      ext q
      rw [Finset.mem_filter, hC_eq, List.mem_toFinset, List.mem_toFinset]
      constructor
      · rintro ⟨hqg, hqlt⟩
        rcases List.mem_iff_getElem.mp hqg with ⟨j, hj, rfl⟩
        have hjk : j < k := by
          by_contra hge
          have hkj : k ≤ j := by omega
          rcases eq_or_lt_of_le hkj with rfl | hlt
          · omega
          · have := Park262268.sorted_getElem_lt _ hsorted k j hk hj hlt
            omega
        rw [List.mem_iff_getElem]
        refine ⟨j, by rw [List.length_take]; omega, ?_⟩
        rw [List.getElem_take]
      · intro hqt
        rcases List.mem_iff_getElem.mp hqt with ⟨j, hj, rfl⟩
        have hjk : j < k := by rw [List.length_take] at hj; omega
        have hjlen : j < Park262268.golds.length := by omega
        rw [List.getElem_take]
        exact ⟨List.getElem_mem hjlen, Park262268.sorted_getElem_lt _ hsorted j k hjlen hk hjk⟩
    dsimp only [R]
    rw [hfilt, List.toFinset_card_of_nodup (hnodup.take)]
    rw [List.length_take]
    omega
  have hH_bounds : ∀ j : ℕ,
      let S := C.filter (fun p => j ≤ R p ∧ R p < j + 16)
      let F := fun i : ℕ => (S.filter (fun p => p / 2 % 16 < i)).card
      let W := ∑ i ∈ Finset.Icc 1 16, (F i - i)
      S.card = 16 ∧ (∀ i ∈ Finset.Ico 1 16, i < F i) ∧ 16 ≤ W ∧ W ^ 2 ≤ 16 ^ 3 →
      208 ≤ j ∧ j ≤ 223 := by
    intro j S F W ⟨hScard, hFgt, hWlo, hWhi⟩
    -- Express S as ((golds.drop j).take 16).toFinset
    have hS_eq : S = ((Park262268.golds.drop j).take 16).toFinset := by
      ext p
      rw [Finset.mem_filter, hC_eq, List.mem_toFinset, List.mem_toFinset]
      constructor
      · rintro ⟨hpg, hlo, hhi⟩
        rcases List.mem_iff_getElem.mp hpg with ⟨idx, hidx, rfl⟩
        rw [hR_get idx hidx] at hlo hhi
        rw [List.mem_iff_getElem]
        refine ⟨idx - j, ?_, ?_⟩
        · rw [List.length_take, List.length_drop]; omega
        · rw [List.getElem_take, List.getElem_drop]
          have hadd : j + (idx - j) = idx := by omega
          simp only [hadd]
      · intro hpm
        rcases List.mem_iff_getElem.mp hpm with ⟨t, ht, rfl⟩
        rw [List.length_take, List.length_drop] at ht
        have hidx : j + t < Park262268.golds.length := by omega
        rw [List.getElem_take, List.getElem_drop]
        refine ⟨List.getElem_mem hidx, ?_⟩
        rw [hR_get (j + t) hidx]
        omega
    have hw_nodup : ((Park262268.golds.drop j).take 16).Nodup := (hnodup.drop).take
    have hlen16 : j + 16 ≤ Park262268.golds.length := by
      rw [hS_eq, List.toFinset_card_of_nodup hw_nodup, List.length_take, List.length_drop] at hScard
      omega
    have hF_eq : ∀ i, F i = Park262268.winPref ((Park262268.golds.drop j).take 16) i := by
      intro i
      dsimp only [F, Park262268.winPref]
      rw [hS_eq]
      have hfeq : ((Park262268.golds.drop j).take 16).toFinset.filter (fun p => p / 2 % 16 < i) =
          (((Park262268.golds.drop j).take 16).filter (fun p => decide (p / 2 % 16 < i))).toFinset := by
        ext p
        simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      rw [hfeq, List.toFinset_card_of_nodup (hw_nodup.filter _), List.countP_eq_length_filter]
    have hW_eq : W = ((List.range 16).map (fun t =>
        Park262268.winPref ((Park262268.golds.drop j).take 16) (t + 1) - (t + 1))).sum := by
      dsimp only [W]
      have hIcc : (Finset.Icc 1 16 : Finset ℕ) = (Finset.range 16).image (fun t => t + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro hx; exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨t, ht, rfl⟩; omega
      rw [hIcc, Finset.sum_image (fun a _ b _ hab => by omega)]
      simp only [hF_eq]
      -- Direct evaluation over List.range 16
      have hsum_range : ∀ (m : ℕ) (f : ℕ → ℕ),
          (∑ t ∈ Finset.range m, f t) = ((List.range m).map f).sum := by
        intro m f
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton, ih]
      exact hsum_range 16 _
    have hwin : Park262268.winOk ((Park262268.golds.drop j).take 16) = true := by
      simp only [Park262268.winOk, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        decide_eq_true_eq]
      refine ⟨fun t ht => ?_, ?_, ?_⟩
      · rw [← hF_eq]
        exact hFgt (t + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      · rw [← hW_eq]; exact hWlo
      · rw [← hW_eq]; exact hWhi
    have hchk := Park262268.checkAllWindows_sound Park262268.golds 0 j Park262268.golds_valid.2 hlen16
    simp only [Nat.zero_add] at hchk
    rcases hchk with hbd | hfalse
    · exact hbd
    · rw [hwin] at hfalse
      exact absurd hfalse (by decide)
  rcases hN with ⟨x, y, hxy, hHx, hHy⟩
  have hbx := hH_bounds x hHx
  have hby := hH_bounds y hHy
  omega

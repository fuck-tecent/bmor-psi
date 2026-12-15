import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat






namespace GnLane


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



def N : ℕ := 266564

def tree (g : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => g a
  | k+1 => tree g a k ||| tree g (a+2^k) k
termination_by structural k => k

theorem tree_bit {g : ℕ → ℕ} {a t k : ℕ} :
    (tree g a k).testBit t = true ↔ ∃ d, a ≤ d ∧ d < a+2^k ∧ (g d).testBit t = true := by
  induction k generalizing a with
  | zero =>
    rw [tree, pow_zero]
    constructor
    · exact fun h => ⟨a, le_rfl, by omega, h⟩
    · rintro ⟨d,hd,hu,h⟩
      rwa [show a = d by omega]
  | succ k ih =>
    rw [tree, Nat.testBit_or, Bool.or_eq_true, ih, ih, pow_succ]
    constructor
    · rintro (⟨d,hl,hu,h⟩|⟨d,hl,hu,h⟩) <;> exact ⟨d,by omega,by omega,h⟩
    · rintro ⟨d,hl,hu,h⟩
      by_cases he : d < a+2^k
      · exact Or.inl ⟨d,hl,he,h⟩
      · exact Or.inr ⟨d,by omega,by omega,h⟩

def low (k : ℕ) : ℕ := (1 <<< k) - 1

theorem low_bit (k t : ℕ) : (low k).testBit t = decide (t < k) := by
  rw [low, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

def back := tree (fun d => shiftCompRow N N d &&& low (N+1-2*d)) 2 10

theorem back_sound {t : ℕ} (hp : Nat.Prime (N-t)) :
    back.testBit t = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨d,hd,_,hh⟩ := tree_bit.mp h
  rw [Nat.testBit_and, low_bit, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact not_prime_sub_of_testBit_shiftCompRow hd (by omega) hh.1 hp

def C := tree (compRow N) 2 10

theorem covered {t : ℕ} (hl : 5 ≤ t) (ht : t < N) (h : ¬ Nat.Prime t) :
    C.testBit t = true := by
  let d := t.minFac
  have hd : 2 ≤ d := (Nat.minFac_prime (by omega : t ≠ 1)).two_le
  have hs : d^2 ≤ t := Nat.minFac_sq_le_self (by omega) h
  have hu : d ≤ 515+1 := by
    by_contra hn
    have hh : 517^2 ≤ d^2 := Nat.pow_le_pow_left (by omega) _
    unfold N at ht
    omega
  have h2 : 2*d ≤ t := by
    have hv := Nat.mul_le_mul_right d hd
    rw [pow_two] at hs
    omega
  refine tree_bit.mpr ⟨d, hd, by omega, ?_⟩
  rw [compRow, Nat.testBit_shiftLeft, testBit_repMask d (by omega)]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨h2, (Nat.dvd_sub_iff_left h2 (dvd_mul_left d 2)).mpr (Nat.minFac_dvd t), ?_⟩
  have hb := Nat.lt_pow_succ_log_self (b := 2) (by omega) (N / d)
  have hg := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mp hb
  rw [Nat.mul_comm] at hg
  exact lt_trans (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ht) hg

def A := let u := low (N-4) ^^^ low 5
         u ^^^ (u &&& (C ||| back))

def PairAt (t : ℕ) : Prop :=
  5 ≤ t ∧ t+5 ≤ N ∧ Nat.Prime t ∧ Nat.Prime (N-t)

theorem marked {t : ℕ} (h : PairAt t) : A.testBit t = true := by
  obtain ⟨hl,hu,hp,hq⟩ := h
  have hc : C.testBit t = false := by
    apply Bool.eq_false_iff.mpr
    intro hm
    obtain ⟨d,hd,_,hh⟩ := tree_bit.mp hm
    exact not_prime_of_testBit_compRow hd hh hp
  have hb := back_sound hq
  simp only [A, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or,
    low_bit, hc, hb, show t < N-4 by omega, show ¬t < 5 by omega]
  rfl

def F := ((C ||| A) + A) ^^^ C

def ends : List (List ℕ) := [[757, 2557, 7873, 7933, 9091, 11317, 11443, 11593, 12517, 13183, 14281, 14407, 15373, 16417, 17383, 17881], [17977, 20173, 20347, 22003, 22783, 23143, 24697, 24793, 25243, 28597, 29683, 29863, 32377, 32653, 33223, 33403], [33997, 34693, 37831, 38053, 41953, 44497, 44893, 46027, 47041, 48487, 49003, 49537, 51913, 53887, 57637, 59233], [60223, 60607, 60913, 62053, 63241, 63247, 63337, 69427, 71293, 71443, 72493, 74527, 76603, 77047, 78163, 80173], [81343, 81937, 84463, 84691, 88657, 89083, 90523, 91303, 92083, 92107, 92233, 92647, 95713, 95923, 100213, 103567], [103837, 104113, 106363, 107773, 111103, 112831, 115327, 115663, 116047, 118033, 118093, 121357, 122533, 123667, 125803, 126037], [126421, 127297, 128053, 129127, 130171, 130957, 134857, 134947, 135781, 137443, 138517, 139273, 139831, 140533, 140773, 142903], [144037, 144061, 145213, 147481, 148483, 150523, 150907, 150967, 154927, 155473, 156253, 156967, 157393, 158803, 160207, 162457], [163003, 163771, 164953, 166081, 166357, 170647, 170857, 173773, 173923, 174337, 174487, 175267, 177913, 179161, 182107, 182353], [185233, 186397, 186877, 188011, 188407, 189523, 189967, 191173, 191353, 192043, 192307, 194083, 195127, 195277, 203233, 204517], [205963, 206233, 206347, 206593, 207367, 210037, 210643, 210961, 211543, 212683, 214657, 216061, 217033, 217573, 220543, 221677], [222073, 222613, 224113, 224617, 227827, 228517, 229027, 229777, 230767, 231877, 232987, 233173, 233917, 235177, 235747, 241117], [241327, 241873, 243391, 243787, 244033, 244291, 244567, 244837, 245083, 246223, 246241, 246403, 247183, 248593, 248701, 249187], [250153, 251257, 251347, 252013, 252163, 253387, 253417, 254053, 254593, 254623, 254977, 255127, 257053, 257287, 257437, 258277], [258637, 258697, 259801, 260017, 261463, 262621, 262981, 263047, 264013, 265117, 265813, 265921, 265957, 266521]]

def small (g : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: as => (1 <<< g a) ||| small g as

def bits (g : ℕ → ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | a :: as => small g a ||| bits g as

theorem closure : ((A ||| (C &&& F)) <<< 1) = F := by rfl
theorem landing : F &&& A = bits id ends := by rfl
theorem separate : bits id ends &&& bits (fun a => N-a) ends = 0 := by rfl

theorem advance {t : ℕ} (h : A.testBit t = true ∨
    (C.testBit t = true ∧ F.testBit t = true)) : F.testBit (t+1) = true := by
  have hh := congrArg (fun m : ℕ => m.testBit (t+1)) closure
  change Nat.testBit _ _ = Nat.testBit F _ at hh
  rw [← hh, Nat.testBit_shiftLeft, Nat.testBit_or, Nat.testBit_and]
  simpa [Bool.or_eq_true, Bool.and_eq_true] using h

theorem reachable {x y : ℕ} (hx : PairAt x) (hy : PairAt y) (hlt : x < y)
    (gap : ∀ t, x < t → t < y → ¬ Nat.Prime t) :
    (bits id ends).testBit y = true := by
  rw [← landing, Nat.testBit_and, Bool.and_eq_true]
  refine ⟨?_, marked hy⟩
  suffices ∀ t, x < t → t ≤ y → F.testBit t = true from this y hlt le_rfl
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    intro h1 h2
    apply advance
    by_cases h : t = x
    · exact Or.inl (h.symm ▸ marked hx)
    · have := hx.1
      have := hy.2.1
      exact Or.inr ⟨covered (by omega) (by omega) (gap t (by omega) h2),
        ih (by omega) (by omega)⟩

theorem mirrorOne {t : ℕ} (ht : t ≤ N) (l : List ℕ)
    (h : (small id l).testBit (N-t) = true) :
    (small (fun a => N-a) l).testBit t = true := by
  induction l with
  | nil => simp [small] at h
  | cons a l ih =>
    simp only [small, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq, id_eq] at h ⊢
    rcases h with h | h
    · left; omega
    · exact Or.inr (ih h)

theorem mirror {t : ℕ} (ht : t ≤ N) (l : List (List ℕ))
    (h : (bits id l).testBit (N-t) = true) :
    (bits (fun a => N-a) l).testBit t = true := by
  induction l with
  | nil => simp [bits] at h
  | cons a l ih =>
    simp only [bits, Nat.testBit_or, Bool.or_eq_true] at h ⊢
    exact h.imp (mirrorOne ht a) ih

end GnLane

open GnLane

theorem Conjectures.Cuts.Refute1cdc2e04ae76acb596110e65 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let Q := P.image (fun p => n-p)
      let d := Nat.log 2 k
      ∀ w : ℕ → Bool, ∃ f : ℕ → ℕ, ∀ i : ℕ, i < d →
        let S := if w i then Q else P
        f i ∈ S ∧ f (i+1) ∈ S ∧ f i < f (i+1) ∧
        ∀ z ∈ S, f i < z → f (i+1) ≤ z) := by
  intro claim
  have depth : 4 ≤ Nat.log 2 (Nat.log 2 N) := by
    apply Nat.le_log_of_pow_le (by omega)
    apply Nat.le_log_of_pow_le (by omega)
    unfold N
    omega
  obtain ⟨f, hf⟩ := claim N (by unfold N; omega) ⟨133282, rfl⟩
    (fun i => i == 0 || i == 2)
  let P := (Finset.range N).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
  let Q := P.image (fun p => N-p)
  have pair {t : ℕ} (hp : t ∈ P) (hq : t ∈ Q) : PairAt t := by
    simp only [P, Q, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hp hq
    obtain ⟨u,⟨hu,hu5,hpu⟩,he⟩ := hq
    exact ⟨hp.2.1, by omega, hp.2.2, (show u = N-t by omega) ▸ hpu⟩
  have h0 := hf 0 (by omega)
  have h1 := hf 1 (by omega)
  have h2 := hf 2 (by omega)
  have h3 := hf 3 (by omega)
  have hx := pair (t := f 1) h1.1 h0.2.1
  have hy := pair (t := f 2) h1.2.1 h2.1
  have hz := pair (t := f 3) h3.1 h2.2.1
  have hxy : f 1 < f 2 := h1.2.2.1
  have hyz : f 2 < f 3 := h2.2.2.1
  have flip {t : ℕ} (h : PairAt t) : PairAt (N-t) := by
    obtain ⟨a,b,c,d⟩ := h
    exact ⟨by omega, by omega, d, by rwa [Nat.sub_sub_self (by omega : t ≤ N)]⟩
  have a := hx.1
  have b := hy.2.1
  have c := hz.2.1
  have left := reachable hx hy hxy (by
    intro t ht hu hp
    have hm : t ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hp⟩
    exact Nat.not_le_of_lt hu (h1.2.2.2 t hm ht))
  have right := reachable (flip hz) (flip hy) (by omega) (by
    intro t ht hu hp
    have hm : t ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hp⟩
    have hq : N-t ∈ Q := Finset.mem_image.mpr ⟨t,hm,rfl⟩
    have hg : f 3 ≤ N-t := h2.2.2.2 (N-t) hq (by omega)
    omega)
  have reflected := mirror (by omega : f 2 ≤ N) ends right
  have he := congrArg (fun m : ℕ => m.testBit (f 2)) separate
  simp only [Nat.testBit_and, left, reflected, Nat.zero_testBit] at he
  contradiction

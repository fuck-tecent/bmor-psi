import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat






import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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


def rows : List (ℕ × ℕ) := [(16067, 251390), (16069, 190592), (16111, 89054), (16189, 56008), (16267, 231702), (16301, 62152), (16451, 111998), (16477, 136808), (16519, 66870), (16529, 51328), (16567, 83894), (16661, 0), (16699, 68374), (16921, 55496), (16931, 78686), (16979, 218078), (17047, 84374), (17077, 33824), (17117, 65256), (17159, 247222), (17191, 115606), (17317, 167456), (17387, 200502), (17477, 0), (17491, 94686), (17581, 30920), (17599, 235390), (17669, 0), (17729, 0), (17807, 204158), (17837, 20680), (17891, 103262), (17957, 148640), (18041, 64744), (18059, 74518), (18061, 13416)]
def ds : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607]

def marks : List ℕ → ℕ
  | [] => 0
  | d :: t => (compRow 18061 d ||| shiftCompRow 18061 387138 d) ||| marks t

theorem clean (p : ℕ) (hp : p ≤ 18061) (a : Nat.Prime p) (b : Nat.Prime (387138-p))
    (t : List ℕ) (ht : ∀ d ∈ t, 2 ≤ d ∧ d ≤ 610) : (marks t).testBit p = false := by
  induction t with
  | nil => simp [marks]
  | cons d t ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at ht
    rw [marks, Nat.testBit_or, Nat.testBit_or, ih ht.2]
    have ha : (compRow 18061 d).testBit p = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact not_prime_of_testBit_compRow ht.1.1 h a
    have hb : (shiftCompRow 18061 387138 d).testBit p = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact not_prime_sub_of_testBit_shiftCompRow ht.1.1 (by omega) h b
    rw [ha,hb]
    rfl

def bits : List (ℕ × ℕ) → ℕ
  | [] => 0
  | x :: t => 2 ^ x.1 ||| bits t

theorem listed (p : ℕ) (t : List (ℕ × ℕ)) (h : (bits t).testBit p = true) :
    ∃ m, (p,m) ∈ t := by
  induction t with
  | nil => simp [bits] at h
  | cons x t ih =>
    simp only [bits, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at h
    rcases h with h | h
    · simp at h
      exact ⟨x.2, List.mem_cons.mpr (.inl (by cases x; simp_all))⟩
    · obtain ⟨m,hm⟩ := ih h
      exact ⟨m,List.mem_cons_of_mem _ hm⟩

theorem cover (p : ℕ) (lo : 16067 ≤ p) (hi : p ≤ 18061)
    (a : Nat.Prime p) (b : Nat.Prime (387138-p)) : ∃ m, (p,m) ∈ rows := by
  have eq : ((marks ds ||| bits rows ||| (2 ^ 16067 - 1)) &&& (2 ^ 18062 - 1) : ℕ) =
      2 ^ 18062 - 1 := by decide +kernel
  have h := congrArg (fun n : ℕ => n.testBit p) eq
  have hd : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ 610 := by decide +kernel
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    clean p hi a b ds hd, show ¬p < 16067 by omega, show p < 18062 by omega] at h
  apply listed
  simpa using h

theorem primeCert (p : ℕ) (lo : 2 ≤ p) (hi : p ≤ 371071)
    (h : Nat.gcd p (Nat.factorial 610) = 1) : Nat.Prime p := by
  refine Nat.prime_def_le_sqrt.mpr ⟨lo, ?_⟩
  intro d hd hs hdiv
  have hs' : Nat.sqrt 371071 < 611 := Nat.sqrt_lt.mpr (by omega)
  have := Nat.sqrt_le_sqrt hi
  have g := Nat.dvd_gcd hdiv (Nat.dvd_factorial (by omega) (show d ≤ 610 by omega))
  rw [h, Nat.dvd_one] at g
  omega

def bitN (p i : ℕ) := p / 2^i % 2
def J : Finset ℕ := {1,5,11,13,15,17}


def conv (p m i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => conv p m i j + bitN p (j+1) * bitN m (i-(j+1))

theorem conv_eq (p m i j : ℕ) :
    ∑ a ∈ Finset.Icc 1 j, bitN p a * bitN m (i-a) = conv p m i j := by
  induction j with
  | zero => simp [conv]
  | succ j ih =>
    have e : Finset.Icc 1 (j+1) = insert (j+1) (Finset.Icc 1 j) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [e, Finset.sum_insert (by simp), ih, conv, Nat.add_comm]

def valid (x : ℕ × ℕ) : Prop :=
  let p := x.1
  let m := x.2
  (16067 ≤ p ∧ p ≤ 18061) ∧
  Nat.gcd p (Nat.factorial 610) = 1 ∧ Nat.gcd (387138-p) (Nat.factorial 610) = 1 ∧
  bitN m 0 = 0 ∧
  (∀ i ∈ List.range 18, bitN m i = (i * bitN p i + conv p m i i) % 2) ∧
  (bitN m 1 + (bitN m 5 + (bitN m 11 + (bitN m 13 + (bitN m 15 + bitN m 17))))) % 2 = 0

instance (x : ℕ × ℕ) : Decidable (valid x) := by unfold valid; dsimp only; infer_instance

theorem cert : ∀ x ∈ rows, valid x := by decide +kernel

def win := (rows.map Prod.fst).toFinset
theorem size : win.card = 36 := by decide +kernel

end FastBitmaskSieve
open FastBitmaskSieve

theorem Conjectures.Cuts.Refute9c128cd624f38fc142e41044 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let D := P.filter (fun p => 2*p<n ∧ n-p ∈ P)
      let r := fun p : ℕ => (D.filter (fun q => q<p)).card
      let c := fun p i : ℕ => p / 2^i % 2
      2*k ≤ D.card ∧ ∃ L : ℕ → ℕ → ℕ,
        (∀ p ∈ D, L p 0 = 0 ∧ ∀ i < k,
          L p i = (i*c p i + ∑ j ∈ Finset.Icc 1 i, c p j * L p (i-j)) % 2) ∧
        ∀ s : ℕ, s+2*k ≤ D.card →
          ∀ J : Finset ℕ, J.Nonempty → (∀ j ∈ J, j<k ∧ Odd j) →
            ∃ p ∈ D, s ≤ r p ∧ r p < s+2*k ∧ (∑ j ∈ J, L p j) % 2=1) := by
  intro h
  have e := h 387138 (by omega) ⟨193569, by omega⟩
  clear h
  have hk : Nat.log 2 387138 = 18 := Nat.log_eq_of_pow_le_of_lt_pow (by decide +kernel) (by decide +kernel)
  rw [hk] at e
  let P := (Finset.range 387138).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
  let D := P.filter (fun p => 2*p<387138 ∧ 387138-p ∈ P)
  let A := D.filter (fun p => p < 16067)
  obtain ⟨_, L, recL, good⟩ := e
  have hw : ∀ p ∈ win, p ∈ D ∧ 16067 ≤ p ∧ p ≤ 18061 := by
    intro p hp
    obtain ⟨⟨q,m⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    obtain ⟨⟨lo,hi⟩,a,b,_⟩ := cert (q,m) hm
    change 16067 ≤ q at lo
    change q ≤ 18061 at hi
    refine ⟨?_,lo,hi⟩
    simp only [D, P, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨by omega, by omega, primeCert q (by omega) (by omega) a⟩,
      by omega, by omega, by omega, primeCert (387138-q) (by omega) (by omega) b⟩
  have hj : Disjoint A win := by
    apply Finset.disjoint_left.mpr
    intro p ha hb
    exact Nat.not_lt.mpr (hw p hb).2.1 (Finset.mem_filter.mp ha).2
  have sub : A ∪ win ⊆ D :=
    Finset.union_subset (Finset.filter_subset _ _) (fun p hp => (hw p hp).1)
  have count := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint hj, size] at count
  have oddJ : ∀ j ∈ J, j < 18 ∧ Odd j := by
    simp [J, Nat.odd_iff]
  obtain ⟨p,hp,hl,hr,par⟩ := good A.card count J ⟨1, by simp [J]⟩ oddJ
  change p ∈ D at hp
  let R := D.filter (fun q => q < p)
  change A.card ≤ R.card at hl
  change R.card < A.card + 36 at hr
  have lo : 16067 ≤ p := by
    by_contra! hn
    apply Nat.not_lt.mpr hl
    apply Finset.card_lt_card
    constructor
    · intro q hq
      obtain ⟨u,v⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨u, lt_trans v hn⟩
    · intro he
      exact (Nat.lt_irrefl p) (Finset.mem_filter.mp (he (Finset.mem_filter.mpr ⟨hp,hn⟩))).2
  have hi : p ≤ 18061 := by
    by_contra! hn
    have t : A ∪ win ⊆ R := by
      intro q hq
      refine Finset.mem_filter.mpr ⟨sub hq,?_⟩
      rcases Finset.mem_union.mp hq with u | u
      · exact lt_of_lt_of_le (Finset.mem_filter.mp u).2 lo
      · exact lt_of_le_of_lt (hw q u).2.2 hn
    have t' := Finset.card_le_card t
    rw [Finset.card_union_of_disjoint hj, size] at t'
    exact Nat.not_lt.mpr t' hr
  obtain ⟨a,_,b⟩ := Finset.mem_filter.mp hp
  obtain ⟨m,hm⟩ := cover p lo hi (Finset.mem_filter.mp a).2.2 (Finset.mem_filter.mp b).2.2
  obtain ⟨_,_,_,_,hc,hz⟩ := cert (p,m) hm
  have eq : ∀ i < 18, L p i = bitN m i := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hlt
      rw [(recL p hp).2 i hlt]
      change (i * bitN p i + ∑ j ∈ Finset.Icc 1 i, bitN p j * L p (i-j)) % 2 = bitN m i
      have t : bitN m i = (i * bitN p i + conv p m i i) % 2 := hc i (List.mem_range.mpr hlt)
      rw [t, ← conv_eq]
      congr 2
      apply Finset.sum_congr rfl
      intro j hj'
      obtain ⟨u,v⟩ := Finset.mem_Icc.mp hj'
      rw [ih (i-j) (by omega) (by omega)]
  have t : ∑ j ∈ J, L p j = ∑ j ∈ J, bitN m j :=
    Finset.sum_congr rfl (fun j hj' => eq j (oddJ j hj').1)
  rw [t] at par
  simp [J, Finset.sum_insert] at par
  exact Nat.zero_ne_one (hz.symm.trans par)

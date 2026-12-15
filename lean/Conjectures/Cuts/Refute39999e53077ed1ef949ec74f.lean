import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Dist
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
  (repMask d (B)) <<< (2 * d)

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


def shiftCompRow (B M d : ℕ) : ℕ :=
  (repMask d (B)) <<< (M % d)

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



def sieve : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a,b)::l => (compRow b (a+2) ||| shiftCompRow b 303292 (a+2)) ||| sieve l

theorem sieved (p : ℕ) (hp : p.Prime) (hq : (303292-p).Prime) (hi : p ≤ 143221)
    (l : List (ℕ × ℕ)) (hl : ∀ x ∈ l, x.1 ≤ 410) :
    (sieve l).testBit p = false := by
  induction l with
  | nil => simp [sieve]
  | cons x l ih =>
    obtain ⟨a,b⟩ := x
    have ha : a ≤ 410 := hl (a,b) (by simp)
    rw [sieve, Nat.testBit_or, Nat.testBit_or, ih (fun x h => hl x (by simp [h]))]
    simp only [Bool.or_false, Bool.or_eq_false_iff]
    constructor
    · apply Bool.eq_false_iff.mpr
      intro h
      exact not_prime_of_testBit_compRow (by omega) h hp
    · apply Bool.eq_false_iff.mpr
      intro h
      exact not_prime_sub_of_testBit_shiftCompRow (by omega) (by omega) h hq

def squares : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a,b)::l =>
    let v := a*(303292-a)
    (if b^2+17496 < v ∧ v+17496 < (b+1)^2 then 1 <<< a else 0) ||| squares l

theorem far (p z : ℕ) (l : List (ℕ × ℕ)) (h : (squares l).testBit p = true) :
    17496 < Nat.dist (p*(303292-p)) (z^2) := by
  induction l with
  | nil => simp [squares] at h
  | cons x l ih =>
    obtain ⟨a,b⟩ := x
    simp only [squares, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · split at h
      · simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
          Nat.testBit_one_eq_true_iff_self_eq_zero] at h
        have he : p = a := by omega
        subst a
        unfold Nat.dist
        by_cases hz : z ≤ b
        · have := Nat.pow_le_pow_left hz 2
          omega
        · have := Nat.pow_le_pow_left (show b+1 ≤ z by omega) 2
          omega
      · simp at h
    · exact ih h

def ds : List (ℕ × ℕ) := [(0, 17), (1, 16), (3, 15), (5, 15), (9, 14), (11, 14), (15, 14), (17, 13), (21, 13), (27, 13), (29, 13), (35, 12), (39, 12), (41, 12), (45, 12), (51, 12), (57, 12), (59, 12), (65, 12), (69, 11), (71, 11), (77, 11), (81, 11), (87, 11), (95, 11), (99, 11), (101, 11), (105, 11), (107, 11), (111, 11), (125, 11), (129, 11), (135, 11), (137, 11), (147, 10), (149, 10), (155, 10), (161, 10), (165, 10), (171, 10), (177, 10), (179, 10), (189, 10), (191, 10), (195, 10), (197, 10), (209, 10), (221, 10), (225, 10), (227, 10), (231, 10), (237, 10), (239, 10), (249, 10), (255, 10), (261, 10), (267, 10), (269, 10), (275, 10), (279, 9), (281, 9), (291, 9), (305, 9), (309, 9), (311, 9), (315, 9), (329, 9), (335, 9), (345, 9), (347, 9), (351, 9), (357, 9), (365, 9), (371, 9), (377, 9), (381, 9), (387, 9), (395, 9), (399, 9), (407, 9)]
def es : List (ℕ × ℕ) := [(134999, 150729), (135029, 150732), (135209, 150752), (135221, 150753), (135431, 150776), (135533, 150787), (135581, 150792), (135671, 150802), (135851, 150821), (135899, 150826), (135911, 150827), (136043, 150841), (136133, 150850), (136193, 150856), (136319, 150869), (136343, 150871), (136361, 150873), (136373, 150874), (136421, 150879), (136511, 150888), (136649, 150902), (136691, 150906), (136751, 150912), (136883, 150925), (136889, 150926), (136943, 150931), (136973, 150934), (136991, 150936), (137279, 150963), (137573, 150991), (137639, 150997), (137723, 151005), (137849, 151017), (137909, 151022), (137999, 151030), (138059, 151036), (138209, 151049), (138251, 151053), (138461, 151071), (138563, 151080), (138629, 151086), (138821, 151102), (138863, 151106), (139091, 151125), (139109, 151126), (139199, 151134), (139241, 151137), (139301, 151142), (139313, 151143), (139409, 151151), (139439, 151153), (139511, 151159), (139619, 151168), (139883, 151189), (140069, 151203), (140111, 151206), (140123, 151207), (140321, 151222), (140411, 151229), (140453, 151232), (140663, 151247), (140681, 151249), (140729, 151252), (141023, 151273), (141041, 151274), (141233, 151288), (141371, 151297), (141413, 151300), (141461, 151303), (141509, 151306), (141539, 151308), (141551, 151309), (141653, 151316), (141719, 151320), (141731, 151321), (141761, 151323), (141833, 151328), (141959, 151336), (142151, 151348), (142169, 151349), (142553, 151373), (142673, 151380), (142811, 151388), (142949, 151396), (142973, 151397), (142979, 151398)]

theorem cover :
    (sieve ds ||| squares es ||| ((1 <<< 134797)-1)) &&& ((1 <<< 143222)-1) = (1 <<< 143222)-1 := by
  rfl

theorem small : ∀ x ∈ ds, x.1 ≤ 410 := by
  have h : ds.all (fun x => x.1 ≤ 410) = true := by rfl
  simpa using List.all_eq_true.mp h

end FastBitmaskSieve

open FastBitmaskSieve

theorem Conjectures.Cuts.Refute39999e53077ed1ef949ec74f : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      ∃ p ∈ P, ∃ q ∈ P, p+q=n ∧ p<q ∧
        n ≤ k*(q-p) ∧ k*(q-p) ≤ 2*n ∧
        ∃ z : ℕ, Nat.dist (p*q) (z^2) ≤ 3*k^3) := by
  intro H
  have hk : Nat.log 2 303292 = 18 := Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
  specialize H 303292 (by omega) ⟨151646, by omega⟩
  rw [hk] at H
  obtain ⟨p,hp,q,hq,hs,hl,ha,hb,z,hz⟩ := H
  have hpp := (Finset.mem_filter.mp hp).2.2
  have hqq := (Finset.mem_filter.mp hq).2.2
  change 303292 ≤ 18*(q-p) at ha
  change 18*(q-p) ≤ 2*303292 at hb
  have lo : 134797 ≤ p := by omega
  have hi : p ≤ 143221 := by omega
  have eq : q = 303292-p := by omega
  rw [eq] at hqq hz
  have h := congrArg (fun x : ℕ => x.testBit p) cover
  simp only [Nat.shiftLeft_eq, one_mul, Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    sieved p hpp hqq hi ds small, show ¬p < 134797 by omega, show p < 143222 by omega,
    decide_false, decide_true, Bool.false_or, Bool.or_false, Bool.and_true] at h
  exact Nat.not_le.mpr (far p z es h) hz

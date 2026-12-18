import Conjectures.Cuts.Refute931d2a922c93b609ed2c6e52.Base
import Mathlib.Data.Nat.Log

namespace PairedWin

-- Multiples by doubling, adapted from fast_refute_kit.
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

def row (u : ℕ) : ℕ :=
  let d := u % 1000 + 2
  repMask d (Nat.log 2 (529439 / d) + 1) ||| shiftCompRow 529439 1058878 d

theorem row_sound {p : ℕ} (hl : 209715 < p) (hu : p < 529439)
    (hp : Nat.Prime p) (hq : Nat.Prime (1058878 - p)) (u : ℕ) :
    (row u).testBit p ≠ true := by
  let d := u % 1000 + 2
  have hd : 2 ≤ d := by unfold d; omega
  have he : d ≤ 1001 := by unfold d; omega
  unfold row
  rw [Ne, Nat.testBit_or, Bool.or_eq_true]
  rintro (h | h)
  · rw [testBit_repMask d (by omega), decide_eq_true_eq] at h
    exact Nat.not_prime_of_dvd_of_lt h.1 hd (by omega) hp
  · exact Nat.not_prime_of_dvd_of_lt
      (dvd_sub_of_testBit_shiftCompRow hd (by omega) h) hd (by omega) hq

def bits {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | a :: as => f a ||| bits f as

theorem bits_spec {α : Type} (f : α → ℕ) (xs : List α) {p : ℕ}
    (h : (bits f xs).testBit p = true) : ∃ x ∈ xs, (f x).testBit p = true := by
  induction xs with
  | nil => simp [bits] at h
  | cons x xs ih =>
    rw [bits, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨x, List.mem_cons_self, h⟩
    · obtain ⟨y, hy, hb⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem _ hy, hb⟩

def flag (x : ℕ) : ℕ := 1 <<< x

def zone : ℕ := ((1 <<< 319723) - 1) <<< 209716

theorem zone_spec {p : ℕ} (hl : 209715 < p) (hu : p < 529439) :
    zone.testBit p = true := by
  rw [zone, Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  omega

theorem exhaust (ds : List ℕ) (ps : List (List ℕ))
    (hcover : ((bits row ds ||| bits (bits flag) ps) &&& zone) = zone)
    (hs : ps.any scan = false)
    {p : ℕ} (hl : 209715 < p) (hu : p < 529439)
    (hp : Nat.Prime p) (hq : Nat.Prime (1058878 - p)) : found p ≠ true := by
  have ht := zone_spec hl hu
  have h := congrArg (fun x : ℕ => x.testBit p) hcover
  change ((bits row ds ||| bits (bits flag) ps) &&& zone).testBit p = zone.testBit p at h
  rw [Nat.testBit_and, Nat.testBit_or, ht, Bool.and_true, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨u, _, hu'⟩ := bits_spec _ _ h
    exact False.elim (row_sound hl hu hp hq u hu')
  · obtain ⟨xs, hx, hb⟩ := bits_spec _ _ h
    obtain ⟨x, hmem, hbit⟩ := bits_spec _ _ hb
    rw [flag, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hbit
    subst x
    intro hf
    exact List.any_eq_false.mp hs xs hx (List.any_eq_true.mpr ⟨p, hmem, hf⟩)

def divisors : List ℕ := [0, 1, 3, 5, 9, 11, 15, 17, 21, 27, 29, 35, 39, 41, 45, 51, 57, 59, 65, 69, 71, 77, 81, 87, 95, 99, 101, 105, 107, 111, 125, 129, 135, 137, 147, 149, 155, 161, 165, 171, 177, 179, 189, 191, 195, 197, 209, 221, 225, 227, 231, 237, 239, 249, 255, 261, 267, 269, 275, 279, 281, 291, 305, 309, 311, 315, 329, 335, 345, 347, 351, 357, 365, 371, 377, 381, 387, 395, 399, 407, 417, 419, 429, 431, 437, 441, 447, 455, 459, 461, 465, 477, 485, 489, 497, 501, 507, 519, 521, 539, 545, 555, 561, 567, 569, 575, 585, 591, 597, 599, 605, 611, 615, 617, 629, 639, 641, 645, 651, 657, 659, 671, 675, 681, 689, 699, 707, 717, 725, 731, 737, 741, 749, 755, 759, 767, 771, 785, 795, 807, 809, 819, 821, 825, 827, 837, 851, 855, 857, 861, 875, 879, 881, 885, 905, 909, 917]

end PairedWin

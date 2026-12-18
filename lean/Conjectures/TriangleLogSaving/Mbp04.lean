import Mathlib

open Finset

namespace Mbp04Aux

noncomputable section

lemma sum_range_choose_real (m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), ((m.choose i : ℕ) : ℝ)) = (2 : ℝ) ^ m := by
  have h := Nat.sum_range_choose m
  exact_mod_cast h

lemma sum_Icc_one_eq_sum_range_sub (m : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.Icc 1 m, f j) = (∑ j ∈ Finset.range (m + 1), f j) - f 0 := by
  have hset : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hset, Finset.sum_insert (by simp)]
  ring

lemma sum_Icc_choose_real (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, ((m.choose j : ℕ) : ℝ)) = (2 : ℝ) ^ m - 1 := by
  rw [sum_Icc_one_eq_sum_range_sub]
  rw [sum_range_choose_real]
  simp

lemma sum_range_three (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ j * ((m.choose j : ℕ) : ℝ)) = (3 : ℝ) ^ m := by
  have h := add_pow (2 : ℝ) (1 : ℝ) m
  simp only [one_pow, mul_one] at h
  have h' : ((2 : ℝ) + 1) ^ m = ∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ j * ((m.choose j : ℕ) : ℝ) := by
    simpa using h
  rw [show (2 : ℝ) + 1 = 3 by norm_num] at h'
  exact h'.symm

lemma sum_range_choose_pow (m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), ((m.choose i : ℕ) : ℝ) * (2 : ℝ) ^ (m - i)) = (3 : ℝ) ^ m := by
  have h := add_pow (1 : ℝ) (2 : ℝ) m
  simp only [one_pow, one_mul] at h
  have h' : ((1 : ℝ) + 2) ^ m = ∑ i ∈ Finset.range (m + 1), (2 : ℝ) ^ (m - i) * ((m.choose i : ℕ) : ℝ) := by
    simpa using h
  have h2 : ((1 : ℝ) + 2) ^ m = (3 : ℝ) ^ m := by norm_num
  rw [h2] at h'
  trans (∑ i ∈ Finset.range (m + 1), (2 : ℝ) ^ (m - i) * ((m.choose i : ℕ) : ℝ))
  · exact Finset.sum_congr rfl fun i hi => by ring
  · exact h'.symm

lemma alt_choose_zero {i : ℕ} (hi : i ≠ 0) :
    (∑ j ∈ Finset.range (i + 1), ((-1 : ℝ) ^ j * ((i.choose j : ℕ) : ℝ))) = 0 := by
  have h := add_pow (-1 : ℝ) (1 : ℝ) i
  have h0 : ((-1 : ℝ) + 1) ^ i = 0 := by
    rw [show (-1 : ℝ) + 1 = 0 by ring, zero_pow hi]
  rw [h0] at h
  simp only [one_pow, mul_one] at h
  exact h.symm

lemma alt_choose_sum_Icc_one (i : ℕ) (hi : 1 ≤ i) :
    (∑ j ∈ Finset.Icc 1 i, ((-1 : ℝ) ^ j * ((i.choose j : ℕ) : ℝ))) = -1 := by
  have h := sum_Icc_one_eq_sum_range_sub i (fun j => (-1 : ℝ) ^ j * ((i.choose j : ℕ) : ℝ))
  rw [h]
  have hz := alt_choose_zero (i := i) (by omega)
  rw [hz]
  simp

lemma alt_two_choose (i : ℕ) :
    (∑ j ∈ Finset.range (i + 1), ((-2 : ℝ) ^ j * ((i.choose j : ℕ) : ℝ))) = (-1 : ℝ) ^ i := by
  have h := add_pow (-2 : ℝ) (1 : ℝ) i
  simp only [one_pow, mul_one] at h
  have hbase : ((-2 : ℝ) + 1) ^ i = (-1 : ℝ) ^ i := by
    rw [show (-2 : ℝ) + 1 = -1 by ring]
  rw [hbase] at h
  exact h.symm

lemma sum_choose_shift (m j : ℕ) (hj : j ≤ m) :
    (∑ i ∈ Finset.range (m + 1),
      ((i.choose j : ℕ) : ℝ) * ((-1 : ℝ) ^ i * ((m.choose i : ℕ) : ℝ) * (2 : ℝ) ^ (m - i)))
    = (-1 : ℝ) ^ j * ((m.choose j : ℕ) : ℝ) := by
  let f : ℕ → ℝ := fun i =>
    ((i.choose j : ℕ) : ℝ) * ((-1 : ℝ) ^ i * ((m.choose i : ℕ) : ℝ) * (2 : ℝ) ^ (m - i))
  have hsub : (∑ i ∈ Finset.range (m + 1), f i) =
      (∑ i ∈ Finset.Ico j (m + 1), f i) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro x hx
      simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    · intro x hx hxnot
      simp only [Finset.mem_range] at hx
      simp only [Finset.mem_Ico] at hxnot
      have hlt : x < j := by omega
      have hz : x.choose j = 0 := Nat.choose_eq_zero_of_lt hlt
      simp [f, hz]
  rw [hsub]
  have hshift : (∑ i ∈ Finset.Ico j (m + 1), f i) =
      (∑ r ∈ Finset.range (m - j + 1), f (j + r)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hlen : m + 1 - j = m - j + 1 := by omega
    rw [hlen]
  rw [hshift]
  have hterm : ∀ r ∈ Finset.range (m - j + 1),
      f (j + r) = (-1 : ℝ) ^ j * ((m.choose j : ℕ) : ℝ) *
        ((-1 : ℝ) ^ r * (((m - j).choose r : ℕ) : ℝ) * (2 : ℝ) ^ (m - j - r)) := by
    intro r hr
    have hrle : r ≤ m - j := by
      simp only [Finset.mem_range] at hr
      omega
    have hij : j ≤ j + r := Nat.le_add_right j r
    have hmj : (j + r) ≤ m := by omega
    have hprod : (((j + r).choose j : ℕ) : ℝ) * ((m.choose (j + r) : ℕ) : ℝ) =
        ((m.choose j : ℕ) : ℝ) * (((m - j).choose r : ℕ) : ℝ) := by
      have hnat := Nat.choose_mul (n := m) (k := j + r) (s := j) hij
      have hnat' : m.choose (j + r) * (j + r).choose j = m.choose j * (m - j).choose r := by
        simpa [show (j + r) - j = r by omega] using hnat
      have hreal : ((m.choose (j + r) : ℝ) * ((j + r).choose j : ℝ)) =
          ((m.choose j : ℝ) * ((m - j).choose r : ℝ)) := by
        exact_mod_cast hnat'
      simpa [mul_comm] using hreal
    have hpow : (2 : ℝ) ^ (m - (j + r)) = (2 : ℝ) ^ (m - j - r) := by
      congr 1
      omega
    have hsign : (-1 : ℝ) ^ (j + r) = (-1 : ℝ) ^ j * (-1 : ℝ) ^ r := pow_add _ _ _
    calc
      f (j + r) = ((((j + r).choose j : ℕ) : ℝ) * ((m.choose (j + r) : ℕ) : ℝ)) *
          ((-1 : ℝ) ^ j * (-1 : ℝ) ^ r * (2 : ℝ) ^ (m - j - r)) := by
            simp only [f]
            rw [hpow, hsign]
            ring
      _ = (((m.choose j : ℕ) : ℝ) * (((m - j).choose r : ℕ) : ℝ)) *
          ((-1 : ℝ) ^ j * (-1 : ℝ) ^ r * (2 : ℝ) ^ (m - j - r)) := by rw [hprod]
      _ = (-1 : ℝ) ^ j * ((m.choose j : ℕ) : ℝ) *
          ((-1 : ℝ) ^ r * (((m - j).choose r : ℕ) : ℝ) * (2 : ℝ) ^ (m - j - r)) := by ring
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.mul_sum]
  have hinner : (∑ r ∈ Finset.range (m - j + 1),
      ((-1 : ℝ) ^ r * (((m - j).choose r : ℕ) : ℝ) * (2 : ℝ) ^ (m - j - r))) = 1 := by
    have h := add_pow (-1 : ℝ) (2 : ℝ) (m - j)
    have hbase : ((-1 : ℝ) + 2) ^ (m - j) = 1 := by
      rw [show (-1 : ℝ) + 2 = 1 by ring, one_pow]
    rw [hbase] at h
    have h' : (∑ r ∈ Finset.range (m - j + 1),
        (-1 : ℝ) ^ r * (2 : ℝ) ^ (m - j - r) * (((m - j).choose r : ℕ) : ℝ)) = 1 := h.symm
    trans (∑ r ∈ Finset.range (m - j + 1),
        (-1 : ℝ) ^ r * (2 : ℝ) ^ (m - j - r) * (((m - j).choose r : ℕ) : ℝ))
    · exact Finset.sum_congr rfl fun r hr => by ring
    · exact h'
  rw [hinner, mul_one]

end

end Mbp04Aux

namespace Mbp04Aux

lemma sum_range_eq_zero_add_Icc_one (m : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range (m + 1), f i) = f 0 + ∑ i ∈ Finset.Icc 1 m, f i := by
  have hset : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hset, Finset.sum_insert (by simp)]

lemma sum_Icc_choose_tail_zero (m i : ℕ) (hi : i ≤ m) :
    (∑ j ∈ Finset.Icc 1 m, ((-1 : ℝ) ^ j * ((i.choose j : ℕ) : ℝ))) =
    (∑ j ∈ Finset.Icc 1 i, ((-1 : ℝ) ^ j * ((i.choose j : ℕ) : ℝ))) := by
  symm
  refine Finset.sum_subset ?_ ?_
  · intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  · intro x hx hxnot
    simp only [Finset.mem_Icc] at hx hxnot
    have hlt : i < x := by omega
    have hz : i.choose x = 0 := Nat.choose_eq_zero_of_lt hlt
    simp [hz]

lemma sum_Icc_two_choose_tail_zero (m i : ℕ) (hi : i ≤ m) :
    (∑ j ∈ Finset.Icc 1 m, ((-2 : ℝ) ^ j * ((i.choose j : ℕ) : ℝ))) =
    (∑ j ∈ Finset.Icc 1 i, ((-2 : ℝ) ^ j * ((i.choose j : ℕ) : ℝ))) := by
  symm
  refine Finset.sum_subset ?_ ?_
  · intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  · intro x hx hxnot
    simp only [Finset.mem_Icc] at hx hxnot
    have hlt : i < x := by omega
    have hz : i.choose x = 0 := Nat.choose_eq_zero_of_lt hlt
    simp [hz]

lemma d0_from_t (m : ℕ) (d : ℕ → ℝ)
    (hsum : (∑ i ∈ Finset.range (m + 1), d i) = 0) :
    d 0 = (∑ j ∈ Finset.Icc 1 m,
      (-1 : ℝ) ^ j * (∑ i ∈ Finset.range (m + 1), d i * ((i.choose j : ℕ) : ℝ))) := by
  have hinner : ∀ i ∈ Finset.range (m + 1),
      (∑ j ∈ Finset.Icc 1 m, ((-1 : ℝ) ^ j * ((i.choose j : ℕ) : ℝ))) =
      if i = 0 then 0 else -1 := by
    intro i hi
    have him : i ≤ m := by
      simp only [Finset.mem_range] at hi
      omega
    rw [sum_Icc_choose_tail_zero m i him]
    by_cases hiz : i = 0
    · subst hiz
      simp
    · have hi1 : 1 ≤ i := by omega
      rw [alt_choose_sum_Icc_one i hi1]
      simp [hiz]
  calc
    d 0 = d 0 - (∑ i ∈ Finset.range (m + 1), d i) := by rw [hsum]; ring
    _ = -∑ i ∈ Finset.Icc 1 m, d i := by
      have hsplit := sum_range_eq_zero_add_Icc_one m d
      linarith
    _ = (∑ i ∈ Finset.range (m + 1), d i * (if i = 0 then (0 : ℝ) else -1)) := by
      have hsplit := sum_range_eq_zero_add_Icc_one m
        (fun i => d i * (if i = 0 then (0 : ℝ) else -1))
      have hnot : ∀ i ∈ Finset.Icc 1 m, i ≠ 0 := by
        intro i hi
        simp only [Finset.mem_Icc] at hi
        omega
      have hsum2 : (∑ i ∈ Finset.Icc 1 m, d i * (if i = 0 then (0 : ℝ) else -1)) =
          -∑ i ∈ Finset.Icc 1 m, d i := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [if_neg (hnot i hi)]
        ring
      rw [hsplit, hsum2]
      simp
    _ = (∑ i ∈ Finset.range (m + 1), d i *
          (∑ j ∈ Finset.Icc 1 m, ((-1 : ℝ) ^ j * ((i.choose j : ℕ) : ℝ)))) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hinner i hi]
    _ = (∑ i ∈ Finset.range (m + 1),
          ∑ j ∈ Finset.Icc 1 m, d i * ((-1 : ℝ) ^ j * ((i.choose j : ℕ) : ℝ))) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum]
    _ = (∑ j ∈ Finset.Icc 1 m,
          ∑ i ∈ Finset.range (m + 1), d i * ((-1 : ℝ) ^ j * ((i.choose j : ℕ) : ℝ))) := by
      rw [Finset.sum_comm]
    _ = (∑ j ∈ Finset.Icc 1 m,
          (-1 : ℝ) ^ j * (∑ i ∈ Finset.range (m + 1), d i * ((i.choose j : ℕ) : ℝ))) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      ring

lemma parity_from_t (m : ℕ) (d : ℕ → ℝ)
    (hsum : (∑ i ∈ Finset.range (m + 1), d i) = 0) :
    (∑ j ∈ Finset.Icc 1 m,
      (-2 : ℝ) ^ j * (∑ i ∈ Finset.range (m + 1), d i * ((i.choose j : ℕ) : ℝ))) =
    (∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * d i) := by
  have hinner : ∀ i ∈ Finset.range (m + 1),
      (∑ j ∈ Finset.Icc 1 m, ((-2 : ℝ) ^ j * ((i.choose j : ℕ) : ℝ))) =
      if i = 0 then 0 else (-1 : ℝ) ^ i - 1 := by
    intro i hi
    have him : i ≤ m := by
      simp only [Finset.mem_range] at hi
      omega
    rw [sum_Icc_two_choose_tail_zero m i him]
    by_cases hiz : i = 0
    · subst hiz
      simp
    · have hi1 : 1 ≤ i := by omega
      rw [if_neg hiz]
      have hI := sum_Icc_one_eq_sum_range_sub i (fun j => (-2 : ℝ) ^ j * ((i.choose j : ℕ) : ℝ))
      rw [hI]
      have h0term : (-2 : ℝ) ^ 0 * ((i.choose 0 : ℕ) : ℝ) = 1 := by simp
      rw [h0term, alt_two_choose i]
  calc
    (∑ j ∈ Finset.Icc 1 m,
      (-2 : ℝ) ^ j * (∑ i ∈ Finset.range (m + 1), d i * ((i.choose j : ℕ) : ℝ)))
      = ∑ j ∈ Finset.Icc 1 m,
          ∑ i ∈ Finset.range (m + 1), d i * ((-2 : ℝ) ^ j * ((i.choose j : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        ring
    _ = (∑ i ∈ Finset.range (m + 1),
          ∑ j ∈ Finset.Icc 1 m, d i * ((-2 : ℝ) ^ j * ((i.choose j : ℕ) : ℝ))) := by
      rw [Finset.sum_comm]
    _ = (∑ i ∈ Finset.range (m + 1), d i *
          (∑ j ∈ Finset.Icc 1 m, ((-2 : ℝ) ^ j * ((i.choose j : ℕ) : ℝ)))) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum]
    _ = (∑ i ∈ Finset.range (m + 1), d i * (if i = 0 then (0 : ℝ) else (-1 : ℝ) ^ i - 1)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hinner i hi]
    _ = (∑ i ∈ Finset.range (m + 1), ((-1 : ℝ) ^ i * d i - d i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      by_cases hiz : i = 0
      · subst hiz
        simp
      · simp [hiz]
        ring
    _ = (∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * d i) -
        ∑ i ∈ Finset.range (m + 1), d i := by
      rw [Finset.sum_sub_distrib]
    _ = (∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * d i) := by
      rw [hsum]
      ring

end Mbp04Aux

namespace Mbp04Aux

lemma max_zero_eq (x : ℝ) : max x 0 = (x + |x|) / 2 := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, abs_of_nonneg h]; ring
  · rw [max_eq_right h, abs_of_nonpos h]; ring

lemma max_sub_max_neg (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rw [max_zero_eq x, max_zero_eq (-x), abs_neg]
  ring

lemma sum_ite_zero_eq (n : ℕ) (hn : 0 < n) (s : ℝ) :
    (∑ i ∈ Finset.range n, if i = 0 then s else 0) = s := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i hi hne
    simp [hne]
  · intro h0not
    exfalso
    exact h0not (by simp; omega)

end Mbp04Aux

namespace Mbp04Aux

lemma oriented_threshold (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 ≤ ε)
    (p q : ℕ → ℝ)
    (hp_nonneg : ∀ i ∈ Finset.range (m + 1), 0 ≤ p i)
    (hp_sum : (∑ i ∈ Finset.range (m + 1), p i) = 1)
    (hq_nonneg : ∀ i ∈ Finset.range (m + 1), 0 ≤ q i)
    (hq_sum : (∑ i ∈ Finset.range (m + 1), q i) = 1)
    (hbound : ∀ j ∈ Finset.Icc 1 m,
      |(∑ i ∈ Finset.range (m + 1), p i * ((i.choose j : ℕ) : ℝ)) -
       (∑ i ∈ Finset.range (m + 1), q i * ((i.choose j : ℕ) : ℝ))| ≤
       ε * ((m.choose j : ℕ) : ℝ))
    (hd0 : p 0 - q 0 = ((2 : ℝ) ^ m - 1) * ε) :
    ε * ((3 : ℝ) ^ m - 1) ≤ 2 := by
  let d : ℕ → ℝ := fun i => p i - q i
  let t : ℕ → ℝ := fun j => ∑ i ∈ Finset.range (m + 1), d i * ((i.choose j : ℕ) : ℝ)
  have hdsum : (∑ i ∈ Finset.range (m + 1), d i) = 0 := by
    simp only [d]
    rw [Finset.sum_sub_distrib, hp_sum, hq_sum]
    norm_num
  have ht_eq : ∀ j : ℕ, t j =
      (∑ i ∈ Finset.range (m + 1), p i * ((i.choose j : ℕ) : ℝ)) -
      (∑ i ∈ Finset.range (m + 1), q i * ((i.choose j : ℕ) : ℝ)) := by
    intro j
    simp only [t, d]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    ring
  have hd0_t : d 0 = (∑ j ∈ Finset.Icc 1 m, (-1 : ℝ) ^ j * t j) := by
    rw [d0_from_t m d hdsum]
  have hd0val : d 0 = ((2 : ℝ) ^ m - 1) * ε := by simpa [d] using hd0
  have hy_sum : (∑ j ∈ Finset.Icc 1 m, ε * ((m.choose j : ℕ) : ℝ)) =
      ((2 : ℝ) ^ m - 1) * ε := by
    rw [← Finset.mul_sum, sum_Icc_choose_real]
    ring
  have hsum_eq : (∑ j ∈ Finset.Icc 1 m, (-1 : ℝ) ^ j * t j) =
      ∑ j ∈ Finset.Icc 1 m, ε * ((m.choose j : ℕ) : ℝ) := by
    rw [← hd0_t, hd0val, hy_sum]
  have hx_le : ∀ j ∈ Finset.Icc 1 m,
      (-1 : ℝ) ^ j * t j ≤ ε * ((m.choose j : ℕ) : ℝ) := by
    intro j hj
    have htbound : |t j| ≤ ε * ((m.choose j : ℕ) : ℝ) := by
      rw [ht_eq j]
      exact hbound j hj
    have h1 : (-1 : ℝ) ^ j * t j ≤ |(-1 : ℝ) ^ j * t j| := le_abs_self _
    have h2 : |(-1 : ℝ) ^ j * t j| = |t j| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    linarith
  have hdiff_nonneg : ∀ j ∈ Finset.Icc 1 m,
      0 ≤ ε * ((m.choose j : ℕ) : ℝ) - (-1 : ℝ) ^ j * t j := by
    intro j hj
    linarith [hx_le j hj]
  have hdiff_sum : (∑ j ∈ Finset.Icc 1 m,
      (ε * ((m.choose j : ℕ) : ℝ) - (-1 : ℝ) ^ j * t j)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_eq]
    ring
  have heach : ∀ j ∈ Finset.Icc 1 m,
      ε * ((m.choose j : ℕ) : ℝ) - (-1 : ℝ) ^ j * t j = 0 := by
    intro j hj
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => hdiff_nonneg i hi)).mp hdiff_sum j hj
  have htj : ∀ j ∈ Finset.Icc 1 m,
      t j = (-1 : ℝ) ^ j * (ε * ((m.choose j : ℕ) : ℝ)) := by
    intro j hj
    have h1 : (-1 : ℝ) ^ j * t j = ε * ((m.choose j : ℕ) : ℝ) := by
      linarith [heach j hj]
    have hsq : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
      rw [← pow_mul]
      have h2 : j * 2 = 2 * j := by omega
      rw [h2, pow_mul]
      norm_num
    calc
      t j = ((-1 : ℝ) ^ j) ^ 2 * t j := by rw [hsq, one_mul]
      _ = (-1 : ℝ) ^ j * ((-1 : ℝ) ^ j * t j) := by ring
      _ = (-1 : ℝ) ^ j * (ε * ((m.choose j : ℕ) : ℝ)) := by rw [h1]
  have hthree_Icc : (∑ j ∈ Finset.Icc 1 m,
      (2 : ℝ) ^ j * ((m.choose j : ℕ) : ℝ)) = (3 : ℝ) ^ m - 1 := by
    rw [sum_Icc_one_eq_sum_range_sub, sum_range_three]
    simp
  have hpar := parity_from_t m d hdsum
  have hpar_left : (∑ j ∈ Finset.Icc 1 m, (-2 : ℝ) ^ j * t j) =
      ε * ((3 : ℝ) ^ m - 1) := by
    calc
      (∑ j ∈ Finset.Icc 1 m, (-2 : ℝ) ^ j * t j)
        = ∑ j ∈ Finset.Icc 1 m,
            (-2 : ℝ) ^ j * ((-1 : ℝ) ^ j * (ε * ((m.choose j : ℕ) : ℝ))) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [htj j hj]
      _ = ∑ j ∈ Finset.Icc 1 m,
            ε * ((2 : ℝ) ^ j * ((m.choose j : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hsign : (-2 : ℝ) ^ j * (-1 : ℝ) ^ j = (2 : ℝ) ^ j := by
            rw [← mul_pow]
            norm_num
          rw [← hsign]
          ring
      _ = ε * (∑ j ∈ Finset.Icc 1 m,
            (2 : ℝ) ^ j * ((m.choose j : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]
      _ = ε * ((3 : ℝ) ^ m - 1) := by rw [hthree_Icc]
  have hpar_t : (∑ j ∈ Finset.Icc 1 m, (-2 : ℝ) ^ j * t j) =
      (∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * d i) := by
    simpa only [t] using hpar
  have htri : (∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * d i) ≤
      (∑ i ∈ Finset.range (m + 1), |d i|) := by
    calc
      (∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * d i)
        ≤ ∑ i ∈ Finset.range (m + 1), |(-1 : ℝ) ^ i * d i| := by
          refine Finset.sum_le_sum fun i hi => le_abs_self _
      _ = ∑ i ∈ Finset.range (m + 1), |d i| := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hd_abs_le : (∑ i ∈ Finset.range (m + 1), |d i|) ≤ 2 := by
    have h1 : ∀ i ∈ Finset.range (m + 1), |d i| ≤ p i + q i := by
      intro i hi
      simp only [d]
      rw [abs_le]
      constructor <;> linarith [hp_nonneg i hi, hq_nonneg i hi]
    calc
      (∑ i ∈ Finset.range (m + 1), |d i|)
        ≤ ∑ i ∈ Finset.range (m + 1), (p i + q i) := Finset.sum_le_sum h1
      _ = (∑ i ∈ Finset.range (m + 1), p i) + (∑ i ∈ Finset.range (m + 1), q i) := by
          rw [Finset.sum_add_distrib]
      _ = 2 := by rw [hp_sum, hq_sum]; norm_num
  calc
    ε * ((3 : ℝ) ^ m - 1) = ∑ j ∈ Finset.Icc 1 m, (-2 : ℝ) ^ j * t j := hpar_left.symm
    _ = ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * d i := hpar_t
    _ ≤ 2 := le_trans htri hd_abs_le

end Mbp04Aux

namespace Mbp04Aux

lemma exists_extremal (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 ≤ ε)
    (hthr : ε * ((3 : ℝ) ^ m - 1) ≤ 2) :
    ∃ p q : ℕ → ℝ,
      ((∀ i ∈ Finset.range (m + 1), 0 ≤ p i) ∧
        (∑ i ∈ Finset.range (m + 1), p i) = 1) ∧
      ((∀ i ∈ Finset.range (m + 1), 0 ≤ q i) ∧
        (∑ i ∈ Finset.range (m + 1), q i) = 1) ∧
      (∀ j ∈ Finset.Icc 1 m,
        |(∑ i ∈ Finset.range (m + 1), p i * ((i.choose j : ℕ) : ℝ)) -
         (∑ i ∈ Finset.range (m + 1), q i * ((i.choose j : ℕ) : ℝ))| ≤
         ε * ((m.choose j : ℕ) : ℝ)) ∧
      |p 0 - q 0| = ((2 : ℝ) ^ m - 1) * ε := by
  let dform : ℕ → ℝ := fun i =>
    ε * ((-1 : ℝ) ^ i * ((m.choose i : ℕ) : ℝ) * (2 : ℝ) ^ (m - i))
  let d : ℕ → ℝ := fun i =>
    if i = 0 then ε * ((2 : ℝ) ^ m - 1) else dform i
  let M : ℝ := ε * ((3 : ℝ) ^ m - 1) / 2
  let s : ℝ := 1 - M
  have h2m1 : 0 ≤ (2 : ℝ) ^ m - 1 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    linarith
  have h3m1 : 0 ≤ (3 : ℝ) ^ m - 1 := by
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    linarith
  have hM_nonneg : 0 ≤ M := by
    dsimp only [M]
    exact div_nonneg (mul_nonneg hε h3m1) (by norm_num)
  have hM_le : M ≤ 1 := by
    dsimp only [M]
    linarith
  have hs_nonneg : 0 ≤ s := by
    dsimp only [s]
    linarith
  let p : ℕ → ℝ := fun i => max (d i) 0 + if i = 0 then s else 0
  let q : ℕ → ℝ := fun i => max (-(d i)) 0 + if i = 0 then s else 0
  have hsum_dform : (∑ i ∈ Finset.range (m + 1), dform i) = ε := by
    have h := add_pow (-1 : ℝ) (2 : ℝ) m
    have hbase : ((-1 : ℝ) + 2) ^ m = 1 := by
      rw [show (-1 : ℝ) + 2 = 1 by ring, one_pow]
    rw [hbase] at h
    have h' : (∑ i ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ i * (2 : ℝ) ^ (m - i) * ((m.choose i : ℕ) : ℝ)) = 1 := h.symm
    have hsum : (∑ i ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ i * ((m.choose i : ℕ) : ℝ) * (2 : ℝ) ^ (m - i))) = 1 := by
      trans (∑ i ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ i * (2 : ℝ) ^ (m - i) * ((m.choose i : ℕ) : ℝ))
      · refine Finset.sum_congr rfl fun i hi => ?_
        ring
      · exact h'
    calc
      (∑ i ∈ Finset.range (m + 1), dform i)
        = ∑ i ∈ Finset.range (m + 1),
            ε * ((-1 : ℝ) ^ i * ((m.choose i : ℕ) : ℝ) * (2 : ℝ) ^ (m - i)) := rfl
      _ = ε * (∑ i ∈ Finset.range (m + 1),
            ((-1 : ℝ) ^ i * ((m.choose i : ℕ) : ℝ) * (2 : ℝ) ^ (m - i))) := by
          rw [Finset.mul_sum]
      _ = ε := by rw [hsum, mul_one]
  have hIcc_d_eq : (∑ i ∈ Finset.Icc 1 m, d i) =
      ∑ i ∈ Finset.Icc 1 m, dform i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ 0 := by
      simp only [Finset.mem_Icc] at hi
      omega
    simp [d, hne]
  have hsplit_d := sum_range_eq_zero_add_Icc_one m d
  have hsplit_f := sum_range_eq_zero_add_Icc_one m dform
  have hd0expr : d 0 = ε * ((2 : ℝ) ^ m - 1) := by
    simp [d]
  have hdf0expr : dform 0 = ε * ((2 : ℝ) ^ m) := by
    simp [dform]
  have hIcc_d_val : (∑ i ∈ Finset.Icc 1 m, d i) = ε - dform 0 := by
    rw [hIcc_d_eq]
    have hf := hsplit_f
    rw [hsum_dform] at hf
    linarith
  have hdsum : (∑ i ∈ Finset.range (m + 1), d i) = 0 := by
    rw [hsplit_d, hIcc_d_val, hd0expr, hdf0expr]
    ring
  have habs_each : ∀ i ∈ Finset.range (m + 1),
      |dform i| = ε * (((m.choose i : ℕ) : ℝ) * (2 : ℝ) ^ (m - i)) := by
    intro i hi
    have hCnonneg : 0 ≤ ((m.choose i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hpow : 0 ≤ (2 : ℝ) ^ (m - i) := by positivity
    have hsign_abs : |(-1 : ℝ) ^ i| = 1 := by
      rw [abs_pow, abs_neg, abs_one, one_pow]
    simp only [dform]
    rw [abs_mul, abs_of_nonneg hε]
    rw [abs_mul, abs_mul, hsign_abs, abs_of_nonneg hCnonneg, abs_of_nonneg hpow]
    ring
  have habs_dform_sum : (∑ i ∈ Finset.range (m + 1), |dform i|) =
      ε * (3 : ℝ) ^ m := by
    calc
      (∑ i ∈ Finset.range (m + 1), |dform i|)
        = ∑ i ∈ Finset.range (m + 1),
            ε * (((m.choose i : ℕ) : ℝ) * (2 : ℝ) ^ (m - i)) :=
          Finset.sum_congr rfl habs_each
      _ = ε * (∑ i ∈ Finset.range (m + 1),
            ((m.choose i : ℕ) : ℝ) * (2 : ℝ) ^ (m - i)) := by
          rw [Finset.mul_sum]
      _ = ε * (3 : ℝ) ^ m := by rw [sum_range_choose_pow]
  have hIcc_abs_eq : (∑ i ∈ Finset.Icc 1 m, |d i|) =
      ∑ i ∈ Finset.Icc 1 m, |dform i| := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ 0 := by
      simp only [Finset.mem_Icc] at hi
      omega
    simp [d, hne]
  have hsplit_ad := sum_range_eq_zero_add_Icc_one m (fun i => |d i|)
  have hsplit_af := sum_range_eq_zero_add_Icc_one m (fun i => |dform i|)
  have hIcc_abs_val : (∑ i ∈ Finset.Icc 1 m, |d i|) =
      ε * (3 : ℝ) ^ m - |dform 0| := by
    rw [hIcc_abs_eq]
    have hf := hsplit_af
    rw [habs_dform_sum] at hf
    linarith
  have hd0abs : |d 0| = ε * ((2 : ℝ) ^ m - 1) := by
    rw [hd0expr, abs_of_nonneg (mul_nonneg hε h2m1)]
  have hdf0abs : |dform 0| = ε * ((2 : ℝ) ^ m) := by
    rw [hdf0expr, abs_of_nonneg (mul_nonneg hε (by positivity))]
  have habs_d_sum : (∑ i ∈ Finset.range (m + 1), |d i|) =
      ε * ((3 : ℝ) ^ m - 1) := by
    rw [hsplit_ad, hIcc_abs_val, hd0abs, hdf0abs]
    ring
  have hsum_max_d : (∑ i ∈ Finset.range (m + 1), max (d i) 0) = M := by
    calc
      (∑ i ∈ Finset.range (m + 1), max (d i) 0)
        = ∑ i ∈ Finset.range (m + 1), (d i + |d i|) / 2 := by
          refine Finset.sum_congr rfl fun i hi => max_zero_eq (d i)
      _ = (∑ i ∈ Finset.range (m + 1), (d i + |d i|)) / 2 := by
          rw [Finset.sum_div]
      _ = ((∑ i ∈ Finset.range (m + 1), d i) +
            (∑ i ∈ Finset.range (m + 1), |d i|)) / 2 := by
          rw [Finset.sum_add_distrib]
      _ = M := by
          rw [hdsum, habs_d_sum]
          dsimp only [M]
          ring
  have hsum_max_neg : (∑ i ∈ Finset.range (m + 1), max (-(d i)) 0) = M := by
    calc
      (∑ i ∈ Finset.range (m + 1), max (-(d i)) 0)
        = ∑ i ∈ Finset.range (m + 1), (-(d i) + |-(d i)|) / 2 := by
          refine Finset.sum_congr rfl fun i hi => max_zero_eq (-(d i))
      _ = (∑ i ∈ Finset.range (m + 1), (-(d i) + |-(d i)|)) / 2 := by
          rw [Finset.sum_div]
      _ = ((∑ i ∈ Finset.range (m + 1), -(d i)) +
            (∑ i ∈ Finset.range (m + 1), |-(d i)|)) / 2 := by
          rw [Finset.sum_add_distrib]
      _ = M := by
          rw [Finset.sum_neg_distrib]
          simp_rw [abs_neg]
          rw [hdsum, habs_d_sum]
          dsimp only [M]
          ring
  have hp_nonneg : ∀ i ∈ Finset.range (m + 1), 0 ≤ p i := by
    intro i hi
    have hmax : 0 ≤ max (d i) 0 := le_max_right _ _
    dsimp only [p]
    by_cases hiz : i = 0
    · subst hiz
      simp only [if_true]
      linarith
    · simp only [if_neg hiz, add_zero]
      exact hmax
  have hp_sum : (∑ i ∈ Finset.range (m + 1), p i) = 1 := by
    dsimp only [p]
    rw [Finset.sum_add_distrib, hsum_max_d]
    have hite := sum_ite_zero_eq (m + 1) (by omega) s
    rw [hite]
    dsimp only [s]
    linarith
  have hq_nonneg : ∀ i ∈ Finset.range (m + 1), 0 ≤ q i := by
    intro i hi
    have hmax : 0 ≤ max (-(d i)) 0 := le_max_right _ _
    dsimp only [q]
    by_cases hiz : i = 0
    · subst hiz
      simp only [if_true]
      linarith
    · simp only [if_neg hiz, add_zero]
      exact hmax
  have hq_sum : (∑ i ∈ Finset.range (m + 1), q i) = 1 := by
    dsimp only [q]
    rw [Finset.sum_add_distrib, hsum_max_neg]
    have hite := sum_ite_zero_eq (m + 1) (by omega) s
    rw [hite]
    dsimp only [s]
    linarith
  have hpqd : ∀ i : ℕ, p i - q i = d i := by
    intro i
    dsimp only [p, q]
    calc
      max (d i) 0 + (if i = 0 then s else 0) -
          (max (-(d i)) 0 + (if i = 0 then s else 0))
        = max (d i) 0 - max (-(d i)) 0 := by ring
      _ = d i := max_sub_max_neg (d i)
  have hdform_eq : ∀ i : ℕ, i ≠ 0 → d i = dform i := by
    intro i hiz
    simp [d, hiz]
  have hbound : ∀ j ∈ Finset.Icc 1 m,
      |(∑ i ∈ Finset.range (m + 1), p i * ((i.choose j : ℕ) : ℝ)) -
       (∑ i ∈ Finset.range (m + 1), q i * ((i.choose j : ℕ) : ℝ))| ≤
       ε * ((m.choose j : ℕ) : ℝ) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
    have hdiff : (∑ i ∈ Finset.range (m + 1), p i * ((i.choose j : ℕ) : ℝ)) -
        (∑ i ∈ Finset.range (m + 1), q i * ((i.choose j : ℕ) : ℝ)) =
        ∑ i ∈ Finset.range (m + 1), d i * ((i.choose j : ℕ) : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← sub_mul, hpqd i]
    have hreplace : (∑ i ∈ Finset.range (m + 1),
        d i * ((i.choose j : ℕ) : ℝ)) =
        ε * (∑ i ∈ Finset.range (m + 1),
          ((i.choose j : ℕ) : ℝ) *
            ((-1 : ℝ) ^ i * ((m.choose i : ℕ) : ℝ) * (2 : ℝ) ^ (m - i))) := by
      calc
        (∑ i ∈ Finset.range (m + 1), d i * ((i.choose j : ℕ) : ℝ))
          = ∑ i ∈ Finset.range (m + 1),
              dform i * ((i.choose j : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            by_cases hiz : i = 0
            · subst hiz
              have hC0 : ((0 : ℕ).choose j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
              simp [d, dform, hC0]
            · rw [hdform_eq i hiz]
        _ = ∑ i ∈ Finset.range (m + 1),
              ε * (((i.choose j : ℕ) : ℝ) *
                ((-1 : ℝ) ^ i * ((m.choose i : ℕ) : ℝ) * (2 : ℝ) ^ (m - i))) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            simp only [dform]
            ring
        _ = ε * (∑ i ∈ Finset.range (m + 1),
              ((i.choose j : ℕ) : ℝ) *
                ((-1 : ℝ) ^ i * ((m.choose i : ℕ) : ℝ) * (2 : ℝ) ^ (m - i))) := by
            rw [Finset.mul_sum]
    have hval : (∑ i ∈ Finset.range (m + 1), p i * ((i.choose j : ℕ) : ℝ)) -
        (∑ i ∈ Finset.range (m + 1), q i * ((i.choose j : ℕ) : ℝ)) =
        ε * ((-1 : ℝ) ^ j * ((m.choose j : ℕ) : ℝ)) := by
      rw [hdiff, hreplace, sum_choose_shift m j hjm]
    rw [hval, abs_mul, abs_of_nonneg hε]
    have hCnonneg : 0 ≤ ((m.choose j : ℕ) : ℝ) := Nat.cast_nonneg _
    have hsign_abs : |(-1 : ℝ) ^ j * ((m.choose j : ℕ) : ℝ)| =
        ((m.choose j : ℕ) : ℝ) := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hCnonneg]
    rw [hsign_abs]
  have heq : |p 0 - q 0| = ((2 : ℝ) ^ m - 1) * ε := by
    rw [hpqd 0, hd0expr, abs_of_nonneg (mul_nonneg hε h2m1)]
    ring
  refine ⟨p, q, ?_⟩
  exact ⟨⟨hp_nonneg, hp_sum⟩, ⟨hq_nonneg, hq_sum⟩, hbound, heq⟩

end Mbp04Aux

open Mbp04Aux

theorem Conjectures.TriangleLogSaving.Mbp04 : (open scoped Classical in
∀ m : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 ≤ ε →
let I := Finset.range (m+1)
let law := fun p : ℕ → ℝ => (∀ i ∈ I, 0 ≤ p i) ∧ ∑ i ∈ I, p i = 1
let obs := fun (p : ℕ → ℝ) (j : ℕ) => ∑ i ∈ I, p i * (i.choose j : ℝ)
let ok := fun p q => law p ∧ law q ∧ ∀ j ∈ Finset.Icc 1 m,
 |obs p j-obs q j| ≤ ε*(m.choose j:ℝ)
let K := (2:ℝ)^m-1
(∀ p q, ok p q → |p 0-q 0| ≤ K*ε) ∧
((∃ p q, ok p q ∧ |p 0-q 0| = K*ε) ↔ ε*((3:ℝ)^m-1) ≤ 2)) := by
  classical
  intro m hm ε hε
  dsimp only
  constructor
  · intro p q hok
    rcases hok with ⟨hp, hq, hbound⟩
    let d : ℕ → ℝ := fun i => p i - q i
    let t : ℕ → ℝ := fun j => ∑ i ∈ Finset.range (m + 1), d i * ((i.choose j : ℕ) : ℝ)
    have hdsum : (∑ i ∈ Finset.range (m + 1), d i) = 0 := by
      simp only [d]
      rw [Finset.sum_sub_distrib, hp.2, hq.2]
      norm_num
    have ht_eq : ∀ j : ℕ, t j =
        (∑ i ∈ Finset.range (m + 1), p i * ((i.choose j : ℕ) : ℝ)) -
        (∑ i ∈ Finset.range (m + 1), q i * ((i.choose j : ℕ) : ℝ)) := by
      intro j
      simp only [t, d]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      ring
    have hd0 : d 0 = (∑ j ∈ Finset.Icc 1 m,
        (-1 : ℝ) ^ j *
          ((∑ i ∈ Finset.range (m + 1), p i * ((i.choose j : ℕ) : ℝ)) -
           (∑ i ∈ Finset.range (m + 1), q i * ((i.choose j : ℕ) : ℝ)))) := by
      rw [d0_from_t m d hdsum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have htj : (∑ i ∈ Finset.range (m + 1), d i * ((i.choose j : ℕ) : ℝ)) =
          (∑ i ∈ Finset.range (m + 1), p i * ((i.choose j : ℕ) : ℝ)) -
          (∑ i ∈ Finset.range (m + 1), q i * ((i.choose j : ℕ) : ℝ)) := by
        simpa only [t] using ht_eq j
      rw [htj]
    have hbound0 : |d 0| ≤ ((2 : ℝ) ^ m - 1) * ε := by
      calc
        |d 0| = |∑ j ∈ Finset.Icc 1 m,
            (-1 : ℝ) ^ j *
              ((∑ i ∈ Finset.range (m + 1), p i * ((i.choose j : ℕ) : ℝ)) -
               (∑ i ∈ Finset.range (m + 1), q i * ((i.choose j : ℕ) : ℝ)))| := by
              rw [hd0]
        _ ≤ ∑ j ∈ Finset.Icc 1 m, |(-1 : ℝ) ^ j *
              ((∑ i ∈ Finset.range (m + 1), p i * ((i.choose j : ℕ) : ℝ)) -
               (∑ i ∈ Finset.range (m + 1), q i * ((i.choose j : ℕ) : ℝ)))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.Icc 1 m,
              |(∑ i ∈ Finset.range (m + 1), p i * ((i.choose j : ℕ) : ℝ)) -
               (∑ i ∈ Finset.range (m + 1), q i * ((i.choose j : ℕ) : ℝ))| := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        _ ≤ ∑ j ∈ Finset.Icc 1 m, ε * ((m.choose j : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun j hj => ?_
              exact hbound j hj
        _ = ((2 : ℝ) ^ m - 1) * ε := by
              rw [← Finset.mul_sum, sum_Icc_choose_real]
              ring
    simpa [d] using hbound0
  · constructor
    · intro hex
      rcases hex with ⟨p, q, hok, habs⟩
      rcases hok with ⟨hp, hq, hbound⟩
      by_cases hsign : 0 ≤ p 0 - q 0
      · have hd0 : p 0 - q 0 = ((2 : ℝ) ^ m - 1) * ε := by
          rw [← habs, abs_of_nonneg hsign]
        exact oriented_threshold m hm ε hε p q hp.1 hp.2 hq.1 hq.2 hbound hd0
      · have hlt : p 0 - q 0 < 0 := lt_of_not_ge hsign
        have hd0 : q 0 - p 0 = ((2 : ℝ) ^ m - 1) * ε := by
          have ha := habs
          rw [abs_of_neg hlt] at ha
          linarith
        have hbound_swap : ∀ j ∈ Finset.Icc 1 m,
            |(∑ i ∈ Finset.range (m + 1), q i * ((i.choose j : ℕ) : ℝ)) -
             (∑ i ∈ Finset.range (m + 1), p i * ((i.choose j : ℕ) : ℝ))| ≤
             ε * ((m.choose j : ℕ) : ℝ) := by
          intro j hj
          rw [abs_sub_comm]
          exact hbound j hj
        exact oriented_threshold m hm ε hε q p hq.1 hq.2 hp.1 hp.2 hbound_swap hd0
    · intro hthr
      rcases exists_extremal m hm ε hε hthr with ⟨p, q, hp, hq, hbound, heq⟩
      exact ⟨p, q, ⟨hp, hq, hbound⟩, heq⟩

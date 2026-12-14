import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
New formalization of the square-sieve identity with the unit term for Visio-Vanitas.
Upstream repository: https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit
Upstream revision: 45d84ca2e8d1cbf91c205cdf0f42d087002edae4
Upstream file: verification/pkg3_typeI_and_obstructions/verify_w18_hb3_typeI.py
The upstream repository carries only the Python certificate for six finite values of H.
-/

open scoped BigOperators

namespace VisioW18SquareSieveUnitTerm

def lamConv (n : ℕ) : ℤ := ∑ d ∈ n.divisors, (ArithmeticFunction.liouville d : ℤ)

lemma lam_mul_prime {p e : ℕ} (hp : p.Prime) :
    (ArithmeticFunction.liouville (p * e) : ℤ) = -(ArithmeticFunction.liouville e : ℤ) := by
  rw [ArithmeticFunction.liouville_apply_mul, ArithmeticFunction.liouville_apply hp.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp, pow_one]
  ring

lemma lam_dvd_prime {p d : ℕ} (hp : p.Prime) (hpd : p ∣ d) :
    (ArithmeticFunction.liouville d : ℤ) = -(ArithmeticFunction.liouville (d / p) : ℤ) := by
  obtain ⟨k, rfl⟩ := hpd
  have hk : p * k / p = k := Nat.mul_div_cancel_left k hp.pos
  rw [hk]
  exact lam_mul_prime hp

lemma sum_divisors_filter_dvd {p n : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hn : n ≠ 0) :
    (∑ d ∈ n.divisors.filter (fun d => p ∣ d), (ArithmeticFunction.liouville d : ℤ)) =
      - ∑ e ∈ (n / p).divisors, (ArithmeticFunction.liouville e : ℤ) := by
  have hn' : n / p ≠ 0 := by
    intro h0
    have h : p * (n / p) = n := Nat.mul_div_cancel' hpn
    rw [h0, mul_zero] at h
    exact hn h.symm
  have hbij : (∑ d ∈ n.divisors.filter (fun d => p ∣ d), (ArithmeticFunction.liouville d : ℤ)) =
      ∑ e ∈ (n / p).divisors, -(ArithmeticFunction.liouville e : ℤ) := by
    refine Finset.sum_bij (fun d _ => d / p) ?_ ?_ ?_ ?_
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdn, hpd⟩
      have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hdn
      have hdiv : d / p ∣ n / p :=
        (Nat.mul_dvd_mul_iff_left hp.pos).mp
          (by rw [Nat.mul_div_cancel' hpd, Nat.mul_div_cancel' hpn]; exact hdvd)
      exact Nat.mem_divisors.mpr ⟨hdiv, hn'⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      have hpd₁ : p ∣ d₁ := (Finset.mem_filter.mp hd₁).2
      have hpd₂ : p ∣ d₂ := (Finset.mem_filter.mp hd₂).2
      rw [← Nat.mul_div_cancel' hpd₁, ← Nat.mul_div_cancel' hpd₂, heq]
    · intro e he
      have hen : e ∣ n / p := Nat.dvd_of_mem_divisors he
      refine ⟨p * e, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hn⟩, dvd_mul_right p e⟩, ?_⟩
      · have h1 : p * e ∣ p * (n / p) := Nat.mul_dvd_mul_left p hen
        rwa [Nat.mul_div_cancel' hpn] at h1
      · exact Nat.mul_div_cancel_left e hp.pos
    · intro d hd
      have hpd : p ∣ d := (Finset.mem_filter.mp hd).2
      exact lam_dvd_prime hp hpd
  rw [hbij, Finset.sum_neg_distrib]

lemma sum_divisors_filter_not_dvd {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    (∑ d ∈ (p * m).divisors.filter (fun d => ¬ p ∣ d), (ArithmeticFunction.liouville d : ℤ)) =
      ∑ d ∈ m.divisors.filter (fun d => ¬ p ∣ d), (ArithmeticFunction.liouville d : ℤ) := by
  have hset : (p * m).divisors.filter (fun d => ¬ p ∣ d) =
      m.divisors.filter (fun d => ¬ p ∣ d) := by
    ext d
    rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors]
    have hpm : p * m ≠ 0 := mul_ne_zero hp.ne_zero hm
    constructor
    · rintro ⟨⟨hd, _⟩, hnp⟩
      have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hnp).symm
      exact ⟨⟨hcop.dvd_of_dvd_mul_left hd, hm⟩, hnp⟩
    · rintro ⟨⟨hd, _⟩, hnp⟩
      exact ⟨⟨dvd_mul_of_dvd_right hd p, hpm⟩, hnp⟩
  rw [hset]

lemma conv_mul_prime_dvd {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hpm : p ∣ m) :
    lamConv (p * m) = lamConv (m / p) := by
  have h1 := (Finset.sum_filter_add_sum_filter_not (p * m).divisors (fun d => p ∣ d)
    (fun d => (ArithmeticFunction.liouville d : ℤ)))
  have h2 := (Finset.sum_filter_add_sum_filter_not m.divisors (fun d => p ∣ d)
    (fun d => (ArithmeticFunction.liouville d : ℤ)))
  have hA : (∑ d ∈ (p * m).divisors.filter (fun d => p ∣ d), (ArithmeticFunction.liouville d : ℤ)) =
      - lamConv m := by
    have h := sum_divisors_filter_dvd hp (dvd_mul_right p m) (mul_ne_zero hp.ne_zero hm)
    rwa [Nat.mul_div_cancel_left m hp.pos] at h
  have hB : (∑ d ∈ (p * m).divisors.filter (fun d => ¬ p ∣ d), (ArithmeticFunction.liouville d : ℤ)) =
      ∑ d ∈ m.divisors.filter (fun d => ¬ p ∣ d), (ArithmeticFunction.liouville d : ℤ) :=
    sum_divisors_filter_not_dvd hp hm
  have hC : (∑ d ∈ m.divisors.filter (fun d => p ∣ d), (ArithmeticFunction.liouville d : ℤ)) =
      - lamConv (m / p) := sum_divisors_filter_dvd hp hpm hm
  unfold lamConv at hA hC ⊢
  rw [← h1, hA, hB, ← h2, hC]
  ring

lemma conv_mul_prime_ndvd {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hpm : ¬ p ∣ m) :
    lamConv (p * m) = 0 := by
  have h1 := (Finset.sum_filter_add_sum_filter_not (p * m).divisors (fun d => p ∣ d)
    (fun d => (ArithmeticFunction.liouville d : ℤ)))
  have h2 := (Finset.sum_filter_add_sum_filter_not m.divisors (fun d => p ∣ d)
    (fun d => (ArithmeticFunction.liouville d : ℤ)))
  have hA : (∑ d ∈ (p * m).divisors.filter (fun d => p ∣ d), (ArithmeticFunction.liouville d : ℤ)) =
      - lamConv m := by
    have h := sum_divisors_filter_dvd hp (dvd_mul_right p m) (mul_ne_zero hp.ne_zero hm)
    rwa [Nat.mul_div_cancel_left m hp.pos] at h
  have hB : (∑ d ∈ (p * m).divisors.filter (fun d => ¬ p ∣ d), (ArithmeticFunction.liouville d : ℤ)) =
      ∑ d ∈ m.divisors.filter (fun d => ¬ p ∣ d), (ArithmeticFunction.liouville d : ℤ) :=
    sum_divisors_filter_not_dvd hp hm
  have hC : (∑ d ∈ m.divisors.filter (fun d => p ∣ d), (ArithmeticFunction.liouville d : ℤ)) = 0 := by
    apply Finset.sum_eq_zero
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdm, hpd⟩
    exact False.elim (hpm (dvd_trans hpd (Nat.dvd_of_mem_divisors hdm)))
  unfold lamConv at hA ⊢
  rw [← h1, hA, hB, ← h2, hC]
  ring

lemma conv_eq_ite :
    ∀ n : ℕ, 1 ≤ n → lamConv n = if IsSquare n then 1 else 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1
      have hc : lamConv 1 = 1 := by simp [lamConv, ArithmeticFunction.liouville_apply_one]
      have hs : IsSquare 1 := ⟨1, by norm_num⟩
      rw [if_pos hs, hc]
    · have hn2 : 2 ≤ n := by omega
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      have hpd : p ∣ n := Nat.minFac_dvd n
      let m := n / p
      have hm0 : m ≠ 0 := by
        have hle : p ≤ n := Nat.minFac_le (by omega : 0 < n)
        have hpos : 0 < m := Nat.div_pos hle hp.pos
        omega
      have hn_eq : n = p * m := (Nat.mul_div_cancel' hpd).symm
      by_cases hpm : p ∣ m
      · have hrec : lamConv n = lamConv (m / p) := by
          rw [hn_eq]
          exact conv_mul_prime_dvd hp hm0 hpm
        have hmp0 : m / p ≠ 0 := by
          intro h0
          have h : p * (m / p) = m := Nat.mul_div_cancel' hpm
          rw [h0, mul_zero] at h
          exact hm0 h.symm
        have hlt : m / p < n := by
          have h1' : m / p ≤ m := Nat.div_le_self m p
          have h2' : m < n := by
            have hp2 : 2 ≤ p := hp.two_le
            have := Nat.div_lt_self (by omega : 0 < n) (by omega : 1 < p)
            exact this
          omega
        have hih : lamConv (m / p) = if IsSquare (m / p) then 1 else 0 :=
          ih (m / p) hlt (Nat.pos_of_ne_zero hmp0)
        have hsq : IsSquare n ↔ IsSquare (m / p) := by
          constructor
          · rintro ⟨t, ht⟩
            have hpt : p ∣ t := by
              have h : p ∣ t * t := by rw [← ht]; exact hpd
              exact (hp.dvd_mul.mp h).elim id id
            obtain ⟨s, rfl⟩ := hpt
            have hm_eq : m = p * (s * s) := by
              have h : p * m = p * (p * (s * s)) := by
                calc p * m = n := hn_eq.symm
                  _ = (p * s) * (p * s) := ht
                  _ = p * (p * (s * s)) := by ring
              exact Nat.eq_of_mul_eq_mul_left hp.pos h
            exact ⟨s, by rw [hm_eq]; exact Nat.mul_div_cancel_left (s * s) hp.pos⟩
          · rintro ⟨s, hs⟩
            have h1' : p * (m / p) = m := Nat.mul_div_cancel' hpm
            have h2' : p * (s * s) = m := by rw [← hs]; exact h1'
            exact ⟨p * s, by rw [hn_eq, ← h2']; ring⟩
        rw [hrec, hih]
        by_cases hs : IsSquare n
        · rw [if_pos hs, if_pos (hsq.mp hs)]
        · rw [if_neg hs, if_neg (fun hh => hs (hsq.mpr hh))]
      · have hrec : lamConv n = 0 := by
          rw [hn_eq]
          exact conv_mul_prime_ndvd hp hm0 hpm
        have hnsq : ¬ IsSquare n := by
          rintro ⟨t, ht⟩
          have hpt : p ∣ t := by
            have h : p ∣ t * t := by rw [← ht]; exact hpd
            exact (hp.dvd_mul.mp h).elim id id
          obtain ⟨s, rfl⟩ := hpt
          have hm_eq : m = p * (s * s) := by
            have h : p * m = p * (p * (s * s)) := by
              calc p * m = n := hn_eq.symm
                _ = (p * s) * (p * s) := ht
                _ = p * (p * (s * s)) := by ring
            exact Nat.eq_of_mul_eq_mul_left hp.pos h
          exact hpm ⟨s * s, hm_eq⟩
        rw [hrec, if_neg hnsq]

lemma weighted_conv_eq_squares (H : ℕ) (W b : ℕ → ℤ) :
    (∑ n ∈ Finset.Icc 1 (H - 1), W n * b n * lamConv n) =
      ∑ t ∈ Finset.Icc 1 (Nat.sqrt (H - 1)), W (t * t) * b (t * t) := by
  have hconv : ∀ n ∈ Finset.Icc 1 (H - 1), W n * b n * lamConv n =
      if IsSquare n then W n * b n else 0 := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hite : lamConv n = if IsSquare n then 1 else 0 := conv_eq_ite n hn1
    rw [hite]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hconv, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun t _ => t * t) ?_ ?_ ?_ ?_
  · intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htle : t ≤ Nat.sqrt (H - 1) := (Finset.mem_Icc.mp ht).2
    have hsq : t * t ≤ H - 1 := Nat.le_sqrt.mp htle
    have hpos : 1 ≤ t * t := by simpa using Nat.mul_le_mul ht1 ht1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hsq⟩, ⟨t, rfl⟩⟩
  · intro t₁ _ t₂ _ heq
    exact Nat.pow_left_injective (by norm_num : 2 ≠ 0)
      (by simpa only [pow_two] using heq)
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, ⟨t, rfl⟩⟩
    have hn1 : 1 ≤ t * t := (Finset.mem_Icc.mp hnI).1
    have hnle : t * t ≤ H - 1 := (Finset.mem_Icc.mp hnI).2
    have ht1 : 1 ≤ t := by
      by_contra h0
      have hz : t = 0 := by omega
      subst hz
      simp at hn1
    have htle : t ≤ Nat.sqrt (H - 1) := Nat.le_sqrt.mpr hnle
    exact ⟨t, Finset.mem_Icc.mpr ⟨ht1, htle⟩, rfl⟩
  · intro _ _
    rfl

lemma conv_split {n : ℕ} (hn : 2 ≤ n) :
    lamConv n = 1 + (ArithmeticFunction.liouville n : ℤ) +
      ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n), (ArithmeticFunction.liouville d : ℤ) := by
  have hn0 : n ≠ 0 := by omega
  have hsplit := (Finset.sum_filter_add_sum_filter_not n.divisors (fun d => 1 < d ∧ d < n)
    (fun d => (ArithmeticFunction.liouville d : ℤ))).symm
  have hrest : (∑ d ∈ n.divisors.filter (fun d => ¬ (1 < d ∧ d < n)),
      (ArithmeticFunction.liouville d : ℤ)) = 1 + (ArithmeticFunction.liouville n : ℤ) := by
    have hset : n.divisors.filter (fun d => ¬ (1 < d ∧ d < n)) = {1, n} := by
      ext d
      rw [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hdn, _⟩, hnot⟩
        have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hdn, hn0⟩)
        have hle : d ≤ n := Nat.le_of_dvd (by omega) hdn
        by_cases hd : d = 1
        · exact Or.inl hd
        · by_cases hdn' : d = n
          · exact Or.inr hdn'
          · exfalso
            exact hnot ⟨by omega, by omega⟩
      · rintro (rfl | rfl)
        · exact ⟨⟨one_dvd n, hn0⟩, by simp⟩
        · exact ⟨⟨dvd_rfl, hn0⟩, by simp⟩
    rw [hset, Finset.sum_pair (by omega : (1 : ℕ) ≠ n)]
    have hl1 : (ArithmeticFunction.liouville 1 : ℤ) = 1 := ArithmeticFunction.liouville_apply_one
    rw [hl1]
  unfold lamConv at hsplit ⊢
  rw [hsplit, hrest]
  ring

lemma weighted_conv_split {H : ℕ} (hH : 2 ≤ H) (W b : ℕ → ℤ) :
    (∑ n ∈ Finset.Icc 1 (H - 1), W n * b n * (1 + (ArithmeticFunction.liouville n : ℤ))) +
      (∑ n ∈ Finset.Icc 1 (H - 1), ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n),
        W n * (ArithmeticFunction.liouville d : ℤ) * b n) =
    (∑ n ∈ Finset.Icc 1 (H - 1), W n * b n * lamConv n) + W 1 * b 1 := by
  have hterm : ∀ n ∈ Finset.Icc 1 (H - 1),
      W n * b n * (1 + (ArithmeticFunction.liouville n : ℤ)) +
        (∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n),
          W n * (ArithmeticFunction.liouville d : ℤ) * b n) =
      W n * b n * lamConv n + (if n = 1 then W 1 * b 1 else 0) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hinner : (∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n),
        W n * (ArithmeticFunction.liouville d : ℤ) * b n) =
      W n * b n * (∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n),
        (ArithmeticFunction.liouville d : ℤ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hinner]
    by_cases h1 : n = 1
    · subst h1
      have hl1 : (ArithmeticFunction.liouville 1 : ℤ) = 1 := ArithmeticFunction.liouville_apply_one
      have hc : lamConv 1 = 1 := by simp [lamConv, ArithmeticFunction.liouville_apply_one]
      have hempty : (1 : ℕ).divisors.filter (fun d => 1 < d ∧ d < 1) = ∅ := by decide
      rw [hempty, hc, hl1]
      simp only [Finset.sum_empty, ↓reduceIte]
      ring
    · have hn2 : 2 ≤ n := by omega
      rw [conv_split hn2]
      simp only [h1, ↓reduceIte]
      ring
  have hsum := Finset.sum_congr rfl hterm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hite : (∑ n ∈ Finset.Icc 1 (H - 1), if n = 1 then W 1 * b 1 else 0) = W 1 * b 1 := by
    have hmem : (1 : ℕ) ∈ Finset.Icc 1 (H - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    simpa [hmem] using
      (Finset.sum_ite_eq' (Finset.Icc 1 (H - 1)) (1 : ℕ) (fun _ => W 1 * b 1))
  rw [hite] at hsum
  exact hsum

end VisioW18SquareSieveUnitTerm

theorem Conjectures.EmberEdisonNumberTheory.VisioW18SquareSieveUnitTerm :
    (∀ (H : ℕ) (W b : ℕ → ℤ), 2 ≤ H →
      (∀ n : ℕ, 1 ≤ n →
        (∑ d ∈ n.divisors, (ArithmeticFunction.liouville d : ℤ)) =
          if IsSquare n then 1 else 0) ∧
      (∑ n ∈ Finset.Icc 1 (H - 1),
          W n * b n * (∑ d ∈ n.divisors, (ArithmeticFunction.liouville d : ℤ)) =
        ∑ t ∈ Finset.Icc 1 (Nat.sqrt (H - 1)), W (t * t) * b (t * t)) ∧
      ((∑ n ∈ Finset.Icc 1 (H - 1), W n * b n * (1 + (ArithmeticFunction.liouville n : ℤ))) +
        (∑ n ∈ Finset.Icc 1 (H - 1), ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n),
          W n * (ArithmeticFunction.liouville d : ℤ) * b n) =
        (∑ t ∈ Finset.Icc 1 (Nat.sqrt (H - 1)), W (t * t) * b (t * t)) + W 1 * b 1)) := by
  intro H W b hH
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    exact VisioW18SquareSieveUnitTerm.conv_eq_ite n hn
  · exact VisioW18SquareSieveUnitTerm.weighted_conv_eq_squares H W b
  · have h := VisioW18SquareSieveUnitTerm.weighted_conv_split hH W b
    rw [VisioW18SquareSieveUnitTerm.weighted_conv_eq_squares H W b] at h
    exact h

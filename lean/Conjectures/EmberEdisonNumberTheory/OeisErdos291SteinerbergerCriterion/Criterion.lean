import Conjectures.EmberEdisonNumberTheory.OeisErdos291SteinerbergerCriterion.Defs

/-
SPDX-License-Identifier: Apache-2.0
From Alexander Wilms’s Apache-2.0 formalization. Imports and namespaces adapted for Goldbach.
https://github.com/8xp4jtb47i5h/erdos291-lean/blob/15c8d6a0caa0a09f4bc324d0c4a33d4f33aa1aed/E291/Proof.lean
-/

/-!
# Steinerberger's criterion for Erdős Problem 291

For a prime `p ≤ n` with leading base-`p` digit `k`, `p ∣ gcd(a_n, L_n)` iff `p` divides the
numerator of `H_k = 1 + 1/2 + ⋯ + 1/k`. With `q = p^⌊log_p n⌋`, the terms `L_n / i` with
`q ∤ i` are divisible by `p`, and the terms `i = j q` (`1 ≤ j ≤ k`) contribute `(L_n / q) / j`.
-/

namespace EmberEdison.WuYan.Steinerberger

open Finset

open EmberEdison.WuYan

lemma dvd_L {i n : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) : i ∣ L n :=
  Finset.dvd_lcm (f := fun x ↦ x) (mem_Icc.2 ⟨h1, h2⟩)

lemma L_ne_zero (n : ℕ) : L n ≠ 0 := by
  unfold L
  rw [Ne, Finset.lcm_eq_zero_iff]
  simp

/-- The exponent of `p` in an lcm is bounded by the exponents of the elements. -/
lemma lcm_factorization_le (p e : ℕ) :
    ∀ s : Finset ℕ, (∀ i ∈ s, i ≠ 0 ∧ i.factorization p ≤ e) →
      (s.lcm (fun x ↦ x)).factorization p ≤ e := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert i s hi ih =>
    intro h
    rw [Finset.lcm_insert]
    have hi0 := (h i (mem_insert_self _ _)).1
    have hs : ∀ j ∈ s, j ≠ 0 ∧ j.factorization p ≤ e := fun j hj => h j (mem_insert_of_mem hj)
    have hs0 : s.lcm (fun x ↦ x) ≠ 0 := by
      rw [Ne, Finset.lcm_eq_zero_iff]; simp only [not_exists, not_and]
      intro x hx; exact (hs x hx).1
    change (Nat.lcm i (s.lcm (fun x ↦ x))).factorization p ≤ e
    rw [Nat.factorization_lcm hi0 hs0]
    exact sup_le (h i (mem_insert_self _ _)).2 (ih hs)

lemma not_pow_dvd_L {p m n : ℕ} (hp : p.Prime) (hm0 : 0 < m) (hn : n < p ^ m) : ¬ p ^ m ∣ L n := by
  intro hdvd
  have hle : (L n).factorization p ≤ m - 1 := by
    apply lcm_factorization_le
    intro i hi
    obtain ⟨h1, h2⟩ := mem_Icc.1 hi
    refine ⟨by omega, ?_⟩
    have h3 : p ^ i.factorization p ≤ i := Nat.ordProj_le p (by omega)
    have h4 : p ^ i.factorization p < p ^ m := lt_of_le_of_lt h3 (by omega)
    have := (Nat.pow_lt_pow_iff_right hp.one_lt).1 h4
    omega
  have hm : m ≤ (L n).factorization p :=
    (hp.pow_dvd_iff_le_factorization (L_ne_zero n)).1 hdvd
  omega


theorem steinerberger (n p : ℕ) (hp : p.Prime) (hpn : p ≤ n) :
    let k := n / p ^ Nat.log p n;
    p ∣ Nat.gcd (a n) (L n) ↔ (p : ℤ) ∣ (∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / i).num := by
  intro k
  have hp1 := hp.one_lt
  have hn0 : n ≠ 0 := by omega
  set e := Nat.log p n with he_def
  set q := p ^ e with hq_def
  have hq_le : q ≤ n := Nat.pow_log_le_self p hn0
  have hn_lt : n < p ^ (e + 1) := Nat.lt_pow_succ_log_self hp1 n
  have he1 : 0 < e := Nat.log_pos hp1 hpn
  have hq_pos : 0 < q := pow_pos hp.pos e
  have hk1 : 1 ≤ k := Nat.div_pos hq_le hq_pos
  have hkp : k < p := by
    have : n < p * q := by rw [hq_def, ← pow_succ']; exact hn_lt
    exact (Nat.div_lt_iff_lt_mul hq_pos).2 this
  have hkn : k ≤ n := Nat.div_le_self n q
  have hpL : p ∣ L n := dvd_L (by omega) hpn
  have hqL : q ∣ L n := dvd_L (by omega) hq_le
  set M := L n / q with hM_def
  have hLM : L n = q * M := (Nat.mul_div_cancel' hqL).symm
  have hpM : ¬ p ∣ M := by
    intro h
    apply not_pow_dvd_L hp (by omega) hn_lt
    rw [pow_succ, hLM]; exact Nat.mul_dvd_mul_left q h
  have hcop : ∀ j, ¬ p ∣ j → Nat.Coprime q j := fun j hj =>
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 hj)
  -- split `a n`
  have hsplit : a n = (∑ i ∈ (Icc 1 n).filter (fun i => ¬ q ∣ i), L n / i) +
      ∑ i ∈ (Icc 1 n).filter (fun i => q ∣ i), L n / i := by
    unfold a; rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  have hP1 : p ∣ ∑ i ∈ (Icc 1 n).filter (fun i => ¬ q ∣ i), L n / i := by
    apply Finset.dvd_sum
    intro i hi
    obtain ⟨hi1, hiq⟩ := mem_filter.1 hi
    obtain ⟨h1, h2⟩ := mem_Icc.1 hi1
    by_contra hpt
    have hiL : i ∣ L n := dvd_L h1 h2
    have : q ∣ i * (L n / i) := by rw [Nat.mul_div_cancel' hiL]; exact hqL
    exact hiq ((hcop _ hpt).dvd_of_dvd_mul_right this)
  set X := ∑ j ∈ Icc 1 k, M / j with hX_def
  have hP2 : ∑ i ∈ (Icc 1 n).filter (fun i => q ∣ i), L n / i = X := by
    apply Finset.sum_nbij' (fun i => i / q) (fun j => j * q)
    · intro i hi
      simp only [mem_filter, mem_Icc] at hi ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hi
      exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) h3) hq_pos, Nat.div_le_div_right h2⟩
    · intro j hj
      simp only [mem_filter, mem_Icc] at hj ⊢
      refine ⟨⟨by nlinarith, le_trans (Nat.mul_le_mul_right q hj.2) (Nat.div_mul_le_self n q)⟩,
        dvd_mul_left q j⟩
    · intro i hi
      simp only [mem_filter] at hi
      exact Nat.div_mul_cancel hi.2
    · intro j _
      exact Nat.mul_div_cancel j hq_pos
    · intro i hi
      simp only [mem_filter] at hi
      obtain ⟨j, rfl⟩ := hi.2
      rw [hLM, Nat.mul_div_cancel_left _ hq_pos, Nat.mul_div_mul_left _ _ hq_pos]
  have ha_iff : p ∣ a n ↔ p ∣ X := by
    rw [hsplit, hP2]; exact (Nat.dvd_add_right hP1)
  -- compare with `A = ∑ K / j`, `K = k!`
  set K := k.factorial with hK_def
  set A := ∑ j ∈ Icc 1 k, K / j with hA_def
  have hpK : ¬ p ∣ K := by rw [hK_def, hp.dvd_factorial]; omega
  have hjM : ∀ j ∈ Icc 1 k, j ∣ M := by
    intro j hj
    obtain ⟨h1, h2⟩ := mem_Icc.1 hj
    have hjL : j ∣ q * M := hLM ▸ dvd_L h1 (by omega)
    have hpj : ¬ p ∣ j := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    exact (hcop j hpj).symm.dvd_of_dvd_mul_left hjL
  have hjK : ∀ j ∈ Icc 1 k, j ∣ K := fun j hj =>
    Nat.dvd_factorial (mem_Icc.1 hj).1 (mem_Icc.1 hj).2
  have hXK : X * K = M * A := by
    rw [hX_def, hA_def, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨u, hu⟩ := hjM j hj
    obtain ⟨v, hv⟩ := hjK j hj
    have hj0 : 0 < j := (mem_Icc.1 hj).1
    rw [hu, hv, Nat.mul_div_cancel_left _ hj0, Nat.mul_div_cancel_left _ hj0]; ring
  have hX_iff : p ∣ X ↔ p ∣ A := by
    constructor
    · intro h
      have : p ∣ M * A := hXK ▸ Dvd.dvd.mul_right h K
      exact ((Nat.Prime.dvd_mul hp).1 this).resolve_left hpM
    · intro h
      have : p ∣ X * K := hXK ▸ Dvd.dvd.mul_left h M
      exact ((Nat.Prime.dvd_mul hp).1 this).resolve_right hpK
  -- the harmonic number
  set H : ℚ := ∑ i ∈ Icc 1 k, (1 : ℚ) / i with hH_def
  have hK0 : (K : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hHA : H = (A : ℚ) / K := by
    rw [hH_def, hA_def, Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    have hj0 : (j : ℚ) ≠ 0 := by have := (mem_Icc.1 hj).1; exact_mod_cast (show j ≠ 0 by omega)
    rw [Nat.cast_div (hjK j hj) hj0]; field_simp
  have hden : (H.den : ℤ) ∣ (K : ℤ) := by
    have h := Rat.den_dvd (A : ℤ) (K : ℤ)
    rwa [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast, ← hHA] at h
  have hcross : H.num * (K : ℤ) = (A : ℤ) * H.den := by
    have h1 : (H.num : ℚ) / H.den = (A : ℚ) / K := by rw [Rat.num_div_den, hHA]
    have hd : (H.den : ℚ) ≠ 0 := by exact_mod_cast H.den_nz
    rw [div_eq_div_iff hd hK0] at h1
    exact_mod_cast h1
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpKZ : ¬ (p : ℤ) ∣ (K : ℤ) := by exact_mod_cast hpK
  have hpden : ¬ (p : ℤ) ∣ (H.den : ℤ) := fun h => hpKZ (h.trans hden)
  have hnum_iff : (p : ℤ) ∣ H.num ↔ p ∣ A := by
    rw [← Int.natCast_dvd_natCast]
    constructor
    · intro h
      have : (p : ℤ) ∣ (A : ℤ) * H.den := hcross ▸ Dvd.dvd.mul_right h _
      exact (hpZ.dvd_or_dvd this).resolve_right hpden
    · intro h
      have : (p : ℤ) ∣ H.num * (K : ℤ) := hcross ▸ Dvd.dvd.mul_right h _
      exact (hpZ.dvd_or_dvd this).resolve_right hpKZ
  rw [Nat.dvd_gcd_iff, hnum_iff, ← hX_iff, ← ha_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, hpL⟩⟩

end EmberEdison.WuYan.Steinerberger

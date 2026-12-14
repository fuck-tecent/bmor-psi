import Conjectures.Goldbach.Wieferich1909FltFirstCaseCriterion.Basic

open Ideal NumberField NumberField.RingOfIntegers

namespace Wieferich1909

/-! ### Section 3B: Base-ℓ Digits, Lucas Valuation Bound, and Stickelberger Ideal Factorization -/

/-- Sum of base-`ℓ` digits of `n` in positions `0, ..., f - 1`. -/
def digitSum (ℓ f n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range f, (n / ℓ ^ i) % ℓ

private lemma nat_eq_sum_digits {ℓ f n : ℕ} (hℓ : 2 ≤ ℓ) (hn : n < ℓ ^ f) :
    n = ∑ i ∈ Finset.range f, ((n / ℓ ^ i) % ℓ) * ℓ ^ i := by
  induction f generalizing n with
  | zero => simp at hn; simp [hn]
  | succ f ih =>
    have hℓ0 : 0 < ℓ := by omega
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, mul_one]
    have hdiv_lt : n / ℓ < ℓ ^ f := by
      rw [Nat.div_lt_iff_lt_mul hℓ0, ← pow_succ]
      exact hn
    have hrec := ih hdiv_lt
    have hsum : ∑ i ∈ Finset.range f, ((n / ℓ ^ (i + 1)) % ℓ) * ℓ ^ (i + 1) =
        ℓ * ∑ i ∈ Finset.range f, (((n / ℓ) / ℓ ^ i) % ℓ) * ℓ ^ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ', Nat.div_div_eq_div_mul, mul_comm ℓ (ℓ ^ i)]
      ring
    rw [hsum, ← hrec, add_comm]
    exact (Nat.div_add_mod n ℓ).symm.trans (add_comm _ _)

private lemma digit_of_sum_digits {ℓ f : ℕ} (hℓ : 2 ≤ ℓ) (d : ℕ → ℕ)
    (hd : ∀ i < f, d i < ℓ) {j : ℕ} (hj : j < f) :
    ((∑ i ∈ Finset.range f, d i * ℓ ^ i) / ℓ ^ j) % ℓ = d j := by
  have hℓ0 : 0 < ℓ := by omega
  have hsplit : ∑ i ∈ Finset.range f, d i * ℓ ^ i =
      (∑ i ∈ Finset.range j, d i * ℓ ^ i) + d j * ℓ ^ j +
        (∑ i ∈ Finset.Ico (j + 1) f, d i * ℓ ^ i) := by
    have h1 := (Finset.sum_range_add_sum_Ico (fun i => d i * ℓ ^ i) (by omega : j + 1 ≤ f)).symm
    rw [h1, Finset.sum_range_succ]
  have hlow_lt : ∑ i ∈ Finset.range j, d i * ℓ ^ i < ℓ ^ j := by
    clear hsplit
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hih := ih (by omega)
      have hdj : d j ≤ ℓ - 1 := Nat.le_sub_one_of_lt (hd j (by omega))
      calc (∑ i ∈ Finset.range j, d i * ℓ ^ i) + d j * ℓ ^ j
          < ℓ ^ j + d j * ℓ ^ j := Nat.add_lt_add_right hih _
        _ ≤ ℓ ^ j + (ℓ - 1) * ℓ ^ j := Nat.add_le_add_left (Nat.mul_le_mul_right _ hdj) _
        _ = ℓ ^ j * ℓ := by
            have : 1 + (ℓ - 1) = ℓ := by omega
            calc ℓ ^ j + (ℓ - 1) * ℓ ^ j = (1 + (ℓ - 1)) * ℓ ^ j := by ring
              _ = ℓ * ℓ ^ j := by rw [this]
              _ = ℓ ^ j * ℓ := mul_comm _ _
  have hhigh_dvd : ℓ ^ (j + 1) ∣ ∑ i ∈ Finset.Ico (j + 1) f, d i * ℓ ^ i := by
    apply Finset.dvd_sum
    intro i hi
    rw [Finset.mem_Ico] at hi
    exact dvd_mul_of_dvd_right (pow_dvd_pow ℓ hi.1) _
  obtain ⟨q, hq⟩ := hhigh_dvd
  have htotal : ∑ i ∈ Finset.range f, d i * ℓ ^ i =
      (∑ i ∈ Finset.range j, d i * ℓ ^ i) + (d j + q * ℓ) * ℓ ^ j := by
    rw [hsplit, hq, pow_succ]
    ring
  rw [htotal, Nat.add_mul_div_right _ _ (pow_pos hℓ0 j), Nat.div_eq_of_lt hlow_lt, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hd j hj)]

private lemma digitSum_pow {ℓ f j : ℕ} (hℓ : 2 ≤ ℓ) (hj : j < f) :
    digitSum ℓ f (ℓ ^ j) = 1 := by
  unfold digitSum
  have hterm : ∀ i ∈ Finset.range f, (ℓ ^ j / ℓ ^ i) % ℓ = if i = j then 1 else 0 := by
    intro i _
    have hℓ0 : 0 < ℓ := by omega
    split_ifs with h
    · subst h
      rw [Nat.div_self (pow_pos hℓ0 i), Nat.mod_eq_of_lt (by omega)]
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · have hdvd : ℓ ^ i * ℓ ∣ ℓ ^ j := by
          rw [← pow_succ]
          exact pow_dvd_pow ℓ hlt
        obtain ⟨k, hk⟩ := hdvd
        rw [hk, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hℓ0 i), Nat.mul_mod_right]
      · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega) hgt), Nat.zero_mod]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [hj]

private lemma digitSum_sub_pow {ℓ f n j : ℕ} (hℓ : 2 ≤ ℓ) (hn : n < ℓ ^ f) (hj : j < f)
    (hdj : 1 ≤ (n / ℓ ^ j) % ℓ) :
    ℓ ^ j ≤ n ∧
      (∀ i < f, ((n - ℓ ^ j) / ℓ ^ i) % ℓ =
        if i = j then (n / ℓ ^ j) % ℓ - 1 else (n / ℓ ^ i) % ℓ) ∧
      digitSum ℓ f (n - ℓ ^ j) + 1 = digitSum ℓ f n ∧
      (∀ i < f, (ℓ ^ j / ℓ ^ i) % ℓ + ((n - ℓ ^ j) / ℓ ^ i) % ℓ ≤ ℓ - 1) := by
  have hℓ0 : 0 < ℓ := by omega
  have hle : ℓ ^ j ≤ n := by
    have hpos : 0 < n / ℓ ^ j := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, Nat.zero_mod] at hdj
      omega
    exact (Nat.div_pos_iff.mp hpos).2
  let d' : ℕ → ℕ := fun i => if i = j then (n / ℓ ^ j) % ℓ - 1 else (n / ℓ ^ i) % ℓ
  have hd'_lt : ∀ i < f, d' i < ℓ := by
    intro i _
    simp only [d']
    split_ifs
    · have := Nat.mod_lt (n / ℓ ^ j) hℓ0; omega
    · exact Nat.mod_lt _ hℓ0
  have hsum_d' : ∑ i ∈ Finset.range f, d' i * ℓ ^ i = n - ℓ ^ j := by
    have h1 : (∑ i ∈ Finset.range f, d' i * ℓ ^ i) + ℓ ^ j =
        ∑ i ∈ Finset.range f, ((n / ℓ ^ i) % ℓ) * ℓ ^ i := by
      have hmem : j ∈ Finset.range f := Finset.mem_range.mpr hj
      rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
      have herase : ∑ x ∈ (Finset.range f).erase j, d' x * ℓ ^ x =
          ∑ x ∈ (Finset.range f).erase j, ((n / ℓ ^ x) % ℓ) * ℓ ^ x := by
        apply Finset.sum_congr rfl
        intro x hx
        simp only [d', Finset.ne_of_mem_erase hx, ↓reduceIte]
      rw [herase]
      have hdj_eq : d' j * ℓ ^ j + ℓ ^ j = ((n / ℓ ^ j) % ℓ) * ℓ ^ j := by
        simp only [d', ↓reduceIte]
        have : ((n / ℓ ^ j) % ℓ - 1) + 1 = (n / ℓ ^ j) % ℓ := by omega
        calc ((n / ℓ ^ j) % ℓ - 1) * ℓ ^ j + ℓ ^ j
            = (((n / ℓ ^ j) % ℓ - 1) + 1) * ℓ ^ j := by ring
          _ = ((n / ℓ ^ j) % ℓ) * ℓ ^ j := by rw [this]
      linarith
    rw [← nat_eq_sum_digits hℓ hn] at h1
    omega
  have hdigits : ∀ i < f, ((n - ℓ ^ j) / ℓ ^ i) % ℓ = d' i := by
    intro i hi
    rw [← hsum_d']
    exact digit_of_sum_digits hℓ d' hd'_lt hi
  refine ⟨hle, hdigits, ?_, ?_⟩
  · unfold digitSum
    rw [Finset.sum_congr rfl (fun i hi => hdigits i (Finset.mem_range.mp hi))]
    have hmem : j ∈ Finset.range f := Finset.mem_range.mpr hj
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
    have herase : ∑ x ∈ (Finset.range f).erase j, d' x =
        ∑ x ∈ (Finset.range f).erase j, (n / ℓ ^ x) % ℓ := by
      apply Finset.sum_congr rfl
      intro x hx
      simp only [d', Finset.ne_of_mem_erase hx, ↓reduceIte]
    rw [herase]
    simp only [↓reduceIte]
    omega
  · intro i hi
    rw [hdigits i hi]
    by_cases hij : i = j
    · subst hij
      rw [Nat.div_self (pow_pos hℓ0 i), Nat.mod_eq_of_lt (by omega)]
      simp only [d', ↓reduceIte]
      have := Nat.mod_lt (n / ℓ ^ i) hℓ0
      omega
    · have h0 : (ℓ ^ j / ℓ ^ i) % ℓ = 0 := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hdvd : ℓ ^ i * ℓ ∣ ℓ ^ j := by rw [← pow_succ]; exact pow_dvd_pow ℓ hlt
          obtain ⟨k, hk⟩ := hdvd
          rw [hk, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hℓ0 i), Nat.mul_mod_right]
        · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega) hgt), Nat.zero_mod]
      rw [h0, zero_add]
      simp only [d', hij, ↓reduceIte]
      have := Nat.mod_lt (n / ℓ ^ i) hℓ0
      omega

private lemma exists_digit_pos {ℓ f n : ℕ} (hℓ : 2 ≤ ℓ) (hn0 : 1 ≤ n) (hn : n < ℓ ^ f) :
    ∃ j < f, 1 ≤ (n / ℓ ^ j) % ℓ := by
  by_contra hall
  push Not at hall
  have hzero : ∀ i ∈ Finset.range f, ((n / ℓ ^ i) % ℓ) * ℓ ^ i = 0 := by
    intro i hi
    have hlt := hall i (Finset.mem_range.mp hi)
    have : (n / ℓ ^ i) % ℓ = 0 := by omega
    rw [this, zero_mul]
  have hsum := nat_eq_sum_digits hℓ hn
  rw [Finset.sum_eq_zero hzero] at hsum
  omega

private lemma eq_pow_of_digitSum_eq_one {ℓ f n : ℕ} (hℓ : 2 ≤ ℓ) (hn0 : 1 ≤ n) (hn : n < ℓ ^ f)
    (hs : digitSum ℓ f n = 1) :
    ∃ j < f, n = ℓ ^ j := by
  obtain ⟨j, hj, hdj⟩ := exists_digit_pos hℓ hn0 hn
  refine ⟨j, hj, ?_⟩
  have hmem : j ∈ Finset.range f := Finset.mem_range.mpr hj
  have hs' := hs
  unfold digitSum at hs'
  rw [← Finset.add_sum_erase _ _ hmem] at hs'
  have hdj1 : (n / ℓ ^ j) % ℓ = 1 := by omega
  have hrest0 : ∑ i ∈ (Finset.range f).erase j, (n / ℓ ^ i) % ℓ = 0 := by omega
  have hall0 : ∀ i ∈ (Finset.range f).erase j, (n / ℓ ^ i) % ℓ = 0 :=
    (Finset.sum_eq_zero_iff).mp hrest0
  rw [nat_eq_sum_digits hℓ hn, ← Finset.add_sum_erase _ _ hmem, hdj1, one_mul]
  have hsum0 : ∑ i ∈ (Finset.range f).erase j, ((n / ℓ ^ i) % ℓ) * ℓ ^ i = 0 :=
    Finset.sum_eq_zero (fun i hi => by rw [hall0 i hi, zero_mul])
  rw [hsum0, add_zero]

private lemma choose_not_dvd_of_no_carry {ℓ f m₁ m₂ : ℕ} [hℓ : Fact (Nat.Prime ℓ)]
    (hm : m₁ + m₂ < ℓ ^ f)
    (hnocarry : ∀ i < f, (m₁ / ℓ ^ i) % ℓ + (m₂ / ℓ ^ i) % ℓ ≤ ℓ - 1) :
    ¬ (ℓ ∣ Nat.choose (ℓ ^ f - 1 - m₂) m₁) := by
  have hℓ2 : 2 ≤ ℓ := hℓ.out.two_le
  have hℓ0 : 0 < ℓ := hℓ.out.pos
  have hf_pos : 1 ≤ ℓ ^ f := Nat.one_le_pow f ℓ hℓ0
  have hm₁_lt : m₁ < ℓ ^ f := by omega
  have hm₂_lt : m₂ < ℓ ^ f := by omega
  have hsub_lt : ℓ ^ f - 1 - m₂ < ℓ ^ f := by omega
  -- Base-ℓ digits of ℓ^f - 1 - m₂ are (ℓ - 1) - (m₂ / ℓ^i) % ℓ
  let c : ℕ → ℕ := fun i => (ℓ - 1) - (m₂ / ℓ ^ i) % ℓ
  have hc_lt : ∀ i < f, c i < ℓ := by
    intro i _; simp only [c]; omega
  have hsum_c : ∑ i ∈ Finset.range f, c i * ℓ ^ i = ℓ ^ f - 1 - m₂ := by
    have hsum_max : ∑ i ∈ Finset.range f, (ℓ - 1) * ℓ ^ i = ℓ ^ f - 1 := by
      clear hc_lt hsub_lt hm₂_lt hm₁_lt hm hnocarry
      induction f with
      | zero => simp
      | succ f ih =>
        rw [Finset.sum_range_succ, ih (Nat.one_le_pow f ℓ hℓ0), pow_succ]
        have h1 : 1 ≤ ℓ ^ f := Nat.one_le_pow f ℓ hℓ0
        have h2 : (ℓ - 1) * ℓ ^ f + ℓ ^ f = ℓ ^ f * ℓ := by
          have : (ℓ - 1) + 1 = ℓ := by omega
          calc (ℓ - 1) * ℓ ^ f + ℓ ^ f = ((ℓ - 1) + 1) * ℓ ^ f := by ring
            _ = ℓ * ℓ ^ f := by rw [this]
            _ = ℓ ^ f * ℓ := mul_comm _ _
        omega
    have hadd : (∑ i ∈ Finset.range f, c i * ℓ ^ i) + m₂ = ℓ ^ f - 1 := by
      conv_lhs => rw [nat_eq_sum_digits hℓ2 hm₂_lt, ← Finset.sum_add_distrib]
      rw [← hsum_max]
      apply Finset.sum_congr rfl
      intro i _
      simp only [c]
      have hle : (m₂ / ℓ ^ i) % ℓ ≤ ℓ - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hℓ0)
      calc ((ℓ - 1) - (m₂ / ℓ ^ i) % ℓ) * ℓ ^ i + ((m₂ / ℓ ^ i) % ℓ) * ℓ ^ i
          = (((ℓ - 1) - (m₂ / ℓ ^ i) % ℓ) + (m₂ / ℓ ^ i) % ℓ) * ℓ ^ i := by ring
        _ = (ℓ - 1) * ℓ ^ i := by rw [Nat.sub_add_cancel hle]
    omega
  have hc_digits : ∀ i < f, ((ℓ ^ f - 1 - m₂) / ℓ ^ i) % ℓ = c i := by
    intro i hi
    rw [← hsum_c]
    exact digit_of_sum_digits hℓ2 c hc_lt hi
  have hlucas := Choose.choose_modEq_prod_range_choose_nat (p := ℓ) hsub_lt hm₁_lt
  intro hdvd
  have hprod_dvd : ℓ ∣ ∏ i ∈ Finset.range f,
      Nat.choose (((ℓ ^ f - 1 - m₂) / ℓ ^ i) % ℓ) ((m₁ / ℓ ^ i) % ℓ) := by
    rw [Nat.dvd_iff_mod_eq_zero] at hdvd ⊢
    exact Eq.trans hlucas.symm hdvd
  have hprod_prime_dvd : ∀ (s : Finset ℕ) (g : ℕ → ℕ),
      ℓ ∣ ∏ i ∈ s, g i → ∃ i ∈ s, ℓ ∣ g i := by
    intro s g
    induction s using Finset.induction_on with
    | empty =>
      intro h; simp at h; exact absurd h hℓ.out.ne_one
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx]
      intro h
      rcases hℓ.out.dvd_mul.mp h with h1 | h2
      · exact ⟨x, Finset.mem_insert_self x s, h1⟩
      · obtain ⟨i, hi, hid⟩ := ih h2
        exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩
  obtain ⟨i, hi, hi_dvd⟩ := hprod_prime_dvd _ _ hprod_dvd
  have hi' : i < f := Finset.mem_range.mp hi
  rw [hc_digits i hi'] at hi_dvd
  set a := c i
  set b := (m₁ / ℓ ^ i) % ℓ
  have ha_lt : a < ℓ := hc_lt i hi'
  have hba : b ≤ a := by
    have := hnocarry i hi'
    simp only [a, b, c]; omega
  have hfact : b.factorial * (a - b).factorial * Nat.choose a b = a.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial hba
    linarith
  have hℓ_dvd_fact : ℓ ∣ a.factorial := by
    rw [← hfact]
    exact dvd_mul_of_dvd_right hi_dvd _
  exact absurd (hℓ.out.dvd_factorial.mp hℓ_dvd_fact) (by omega)

private lemma isOfFinOrder_zmod_of_coprime {n a : ℕ} [NeZero n] (hcop : a.Coprime n) :
    IsOfFinOrder (a : ZMod n) := by
  have hfin := isOfFinOrder_of_finite (ZMod.unitOfCoprime a hcop)
  rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
  obtain ⟨k, hk, hpow⟩ := hfin
  refine ⟨k, hk, ?_⟩
  have := congrArg Units.val hpow
  simpa using this

private lemma p_mul_digitSum_stickelberger {p ℓ : ℕ} [hp : Fact (Nat.Prime p)]
    [hℓ : Fact (Nat.Prime ℓ)] (hne : ℓ ≠ p) {t : ℕ} (ht1 : 1 ≤ t) (htp : t < p) :
    let f : ℕ := orderOf (ℓ : ZMod p)
    let m : ℕ := t * (ℓ ^ f - 1) / p
    1 ≤ m ∧ m < ℓ ^ f - 1 ∧
      p * digitSum ℓ f m = (ℓ - 1) * ∑ j ∈ Finset.range f, (t * ℓ ^ j) % p := by
  intro f m
  have hℓ2 : 2 ≤ ℓ := hℓ.out.two_le
  have hℓ0 : 0 < ℓ := hℓ.out.pos
  have hp0 : 0 < p := hp.out.pos
  have hcop : ℓ.Coprime p :=
    (hℓ.out.coprime_iff_not_dvd.mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq hℓ.out hp.out).mp h)))
  have hℓu : IsUnit (ℓ : ZMod p) := (ZMod.isUnit_iff_coprime ℓ p).mpr hcop
  have hf_pos : 0 < f := orderOf_pos_iff.mpr (isOfFinOrder_zmod_of_coprime hcop)
  have hf_dvd : p ∣ ℓ ^ f - 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hpow : (ℓ : ZMod p) ^ f = 1 := pow_orderOf_eq_one (ℓ : ZMod p)
    have h1le : 1 ≤ ℓ ^ f := Nat.one_le_pow f ℓ hℓ0
    rw [Nat.cast_sub h1le, Nat.cast_pow, hpow, Nat.cast_one, sub_self]
  have h1le : 1 ≤ ℓ ^ f := Nat.one_le_pow f ℓ hℓ0
  have hℓf_gt1 : 1 < ℓ ^ f := one_lt_pow₀ hℓ.out.one_lt hf_pos.ne'
  have hm_mul : p * m = t * (ℓ ^ f - 1) :=
    Nat.mul_div_cancel' (dvd_mul_of_dvd_right hf_dvd t)
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by
    have : 0 < t * (ℓ ^ f - 1) := Nat.mul_pos (by omega) (by omega)
    rw [h0, mul_zero] at hm_mul
    omega
  have hm_lt : m < ℓ ^ f - 1 := by
    have hlt : t * (ℓ ^ f - 1) < p * (ℓ ^ f - 1) :=
      Nat.mul_lt_mul_of_pos_right htp (by omega)
    rw [← hm_mul] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  let r : ℕ → ℕ := fun j => (t * ℓ ^ j) % p
  let q : ℕ → ℕ := fun j => (ℓ * r j) / p
  have hr_step : ∀ j : ℕ, ℓ * r j = p * q j + r (j + 1) := by
    intro j
    have hmod : (ℓ * r j) % p = r (j + 1) := by
      simp only [r, pow_succ, ← mul_assoc]
      rw [Nat.mul_mod_mod, mul_comm]
    rw [← hmod]
    exact (Nat.div_add_mod (ℓ * r j) p).symm
  have hr0 : r 0 = t := by
    simp only [r, pow_zero, mul_one]
    exact Nat.mod_eq_of_lt htp
  have hrf : r f = t := by
    simp only [r]
    have hmod : t * ℓ ^ f ≡ t [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [pow_orderOf_eq_one, mul_one]
    exact Eq.trans hmod (Nat.mod_eq_of_lt htp)
  have hq_lt : ∀ j : ℕ, q j < ℓ := by
    intro j
    rw [Nat.div_lt_iff_lt_mul hp0]
    have hrlt : r j < p := Nat.mod_lt _ hp0
    calc ℓ * r j < ℓ * p := Nat.mul_lt_mul_of_pos_left hrlt hℓ0
      _ = ℓ * p := rfl
  -- Telescoping sum 1: p * ∑ q j = (ℓ - 1) * ∑ r j
  have htel1 : p * (∑ j ∈ Finset.range f, q j) = (ℓ - 1) * (∑ j ∈ Finset.range f, r j) := by
    have hsum_eq : ∑ j ∈ Finset.range f, (ℓ * r j) =
        ∑ j ∈ Finset.range f, (p * q j + r (j + 1)) :=
      Finset.sum_congr rfl (fun j _ => hr_step j)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_eq
    have hshift : ∑ j ∈ Finset.range f, r (j + 1) = ∑ j ∈ Finset.range f, r j := by
      have h1 := Finset.sum_range_succ' r f
      have h2 := Finset.sum_range_succ r f
      rw [hr0] at h1
      rw [hrf] at h2
      omega
    rw [hshift] at hsum_eq
    have hsub : ℓ * (∑ j ∈ Finset.range f, r j) =
        (ℓ - 1) * (∑ j ∈ Finset.range f, r j) + ∑ j ∈ Finset.range f, r j := by
      have : (ℓ - 1) + 1 = ℓ := by omega
      calc ℓ * (∑ j ∈ Finset.range f, r j)
          = ((ℓ - 1) + 1) * (∑ j ∈ Finset.range f, r j) := by rw [this]
        _ = (ℓ - 1) * (∑ j ∈ Finset.range f, r j) + ∑ j ∈ Finset.range f, r j := by ring
    omega
  -- Telescoping sum 2: p * ∑ q j * ℓ^(f - 1 - j) = t * (ℓ^f - 1)
  have htel2 : p * (∑ j ∈ Finset.range f, q j * ℓ ^ (f - 1 - j)) = t * (ℓ ^ f - 1) := by
    have hsum_eq : ∑ j ∈ Finset.range f, (ℓ * r j) * ℓ ^ (f - 1 - j) =
        ∑ j ∈ Finset.range f, (p * q j + r (j + 1)) * ℓ ^ (f - 1 - j) :=
      Finset.sum_congr rfl (fun j _ => by rw [hr_step j])
    have hlhs : ∑ j ∈ Finset.range f, (ℓ * r j) * ℓ ^ (f - 1 - j) =
        ∑ j ∈ Finset.range f, r j * ℓ ^ (f - j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjf : j < f := Finset.mem_range.mp hj
      have hexp : f - 1 - j + 1 = f - j := by omega
      calc (ℓ * r j) * ℓ ^ (f - 1 - j) = r j * (ℓ ^ (f - 1 - j) * ℓ) := by ring
        _ = r j * ℓ ^ (f - 1 - j + 1) := by rw [pow_succ]
        _ = r j * ℓ ^ (f - j) := by rw [hexp]
    have hrhs : ∑ j ∈ Finset.range f, (p * q j + r (j + 1)) * ℓ ^ (f - 1 - j) =
        p * (∑ j ∈ Finset.range f, q j * ℓ ^ (f - 1 - j)) +
          ∑ j ∈ Finset.range f, r (j + 1) * ℓ ^ (f - (j + 1)) := by
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      have : f - 1 - j = f - (j + 1) := by omega
      rw [this]
    rw [hlhs, hrhs] at hsum_eq
    have htel_diff : (∑ j ∈ Finset.range f, r j * ℓ ^ (f - j)) + r f =
        r 0 * ℓ ^ f + ∑ j ∈ Finset.range f, r (j + 1) * ℓ ^ (f - (j + 1)) := by
      have h1 := Finset.sum_range_succ' (fun j => r j * ℓ ^ (f - j)) f
      have h2 := Finset.sum_range_succ (fun j => r j * ℓ ^ (f - j)) f
      simp only [Nat.sub_zero, Nat.sub_self, pow_zero, mul_one] at h1 h2
      omega
    rw [hr0, hrf] at htel_diff
    have hsub : t * (ℓ ^ f - 1) + t = t * ℓ ^ f := by
      rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right t h1le)]
    omega
  have hm_eq : m = ∑ i ∈ Finset.range f, q (f - 1 - i) * ℓ ^ i := by
    apply Nat.eq_of_mul_eq_mul_left hp0
    rw [hm_mul, ← htel2]
    congr 1
    rw [← Finset.sum_range_reflect (fun j => q j * ℓ ^ (f - 1 - j)) f]
    apply Finset.sum_congr rfl
    intro i hi
    have hif : i < f := Finset.mem_range.mp hi
    have hinv : f - 1 - (f - 1 - i) = i := by omega
    rw [hinv]
  have hds : digitSum ℓ f m = ∑ j ∈ Finset.range f, q j := by
    unfold digitSum
    have hdig : ∀ i ∈ Finset.range f, (m / ℓ ^ i) % ℓ = q (f - 1 - i) := by
      intro i hi
      rw [hm_eq]
      exact digit_of_sum_digits hℓ2 (fun k => q (f - 1 - k)) (fun k _ => hq_lt _)
        (Finset.mem_range.mp hi)
    rw [Finset.sum_congr rfl hdig]
    exact Finset.sum_range_reflect q f
  exact ⟨hm1, hm_lt, by rw [hds]; exact htel1⟩

private lemma finiteField_sum_pow {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 2 * (Fintype.card F - 1)) :
    ∑ x : F, x ^ k = if k = Fintype.card F - 1 then (-1 : F) else 0 := by
  classical
  set N := Fintype.card F
  have hN2 : 2 ≤ N := Fintype.one_lt_card
  split_ifs with h
  · subst h
    have hsplit := Finset.add_sum_erase Finset.univ (fun x : F => x ^ (N - 1)) (Finset.mem_univ (0 : F))
    rw [zero_pow (by omega : N - 1 ≠ 0), zero_add] at hsplit
    rw [← hsplit]
    have h1 : ∀ x ∈ Finset.univ.erase (0 : F), x ^ (N - 1) = (1 : F) := by
      intro x hx
      exact FiniteField.pow_card_sub_one_eq_one x (Finset.ne_of_mem_erase hx)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have hN0 : (N : F) = 0 := by
      obtain ⟨e, hq_pr, hcard⟩ := FiniteField.card F (ringChar F)
      have hchar0 : (ringChar F : F) = 0 := ringChar.Nat.cast_ringChar
      show (Fintype.card F : F) = 0
      rw [hcard, Nat.cast_pow, hchar0, zero_pow (by positivity)]
    rw [hN0, zero_sub]
  · have hndvd : ¬ (N - 1 ∣ k) := by
      intro ⟨c, hc⟩
      rcases c with _ | _ | c
      · simp at hc; omega
      · simp at hc; exact h hc
      · have hle : 2 * (N - 1) ≤ (N - 1) * (c + 2) := by
          rw [mul_comm (N - 1)]
          exact Nat.mul_le_mul_right _ (by omega)
        have : (N - 1) * (c + 1 + 1) = (N - 1) * (c + 2) := rfl
        omega
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf g = N - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
    have hgk_ne1 : (g : F) ^ k ≠ 1 := by
      intro h1
      have hgu : g ^ k = 1 := Units.ext (by simpa using h1)
      exact hndvd (hord ▸ orderOf_dvd_of_pow_eq_one hgu)
    have hmul : (g : F) ^ k * (∑ x : F, x ^ k) = ∑ x : F, x ^ k := by
      rw [Finset.mul_sum]
      conv_lhs => enter [2, x]; rw [← mul_pow]
      exact Equiv.sum_comp (Equiv.mulLeft₀ (g : F) g.ne_zero) (fun x : F => x ^ k)
    have hzero : ((g : F) ^ k - 1) * (∑ x : F, x ^ k) = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hgk_ne1)

private lemma map_jacobiSum_teichmuller {F R : Type*} [Field F] [Fintype F] [CommRing R]
    (π : R →+* F) (ω : MulChar F R) (hω : ∀ x : F, π (ω x) = x)
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hsum : m₁ + m₂ < Fintype.card F - 1) :
    π (jacobiSum (ω ^ (Fintype.card F - 1 - m₁)) (ω ^ (Fintype.card F - 1 - m₂))) =
      -((-1 : F) ^ m₁) * (Nat.choose (Fintype.card F - 1 - m₂) m₁ : F) := by
  classical
  set N := Fintype.card F
  have h1_pos : N - 1 - m₁ ≠ 0 := by omega
  have h2_pos : N - 1 - m₂ ≠ 0 := by omega
  have hmap : π (jacobiSum (ω ^ (N - 1 - m₁)) (ω ^ (N - 1 - m₂))) =
      ∑ x : F, x ^ (N - 1 - m₁) * (1 - x) ^ (N - 1 - m₂) := by
    simp only [jacobiSum, map_sum, map_mul, MulChar.pow_apply' _ h1_pos,
      MulChar.pow_apply' _ h2_pos, map_pow, hω]
  rw [hmap]
  have hexp : ∀ x : F, x ^ (N - 1 - m₁) * (1 - x) ^ (N - 1 - m₂) =
      ∑ j ∈ Finset.range (N - 1 - m₂ + 1),
        (-1 : F) ^ j * (Nat.choose (N - 1 - m₂) j : F) * x ^ (N - 1 - m₁ + j) := by
    intro x
    have hbin : (1 - x) ^ (N - 1 - m₂) =
        ∑ j ∈ Finset.range (N - 1 - m₂ + 1),
          (-x) ^ j * (1 : F) ^ (N - 1 - m₂ - j) * (Nat.choose (N - 1 - m₂) j : F) := by
      rw [sub_eq_add_neg, add_comm, add_pow]
    rw [hbin, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, pow_add]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range (N - 1 - m₂ + 1),
      ∑ x : F, (-1 : F) ^ j * (Nat.choose (N - 1 - m₂) j : F) * x ^ (N - 1 - m₁ + j) =
        if j = m₁ then -((-1 : F) ^ m₁) * (Nat.choose (N - 1 - m₂) m₁ : F) else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← Finset.mul_sum, finiteField_sum_pow (by omega) (by omega)]
    have hiff : N - 1 - m₁ + j = N - 1 ↔ j = m₁ := by omega
    rw [if_congr hiff rfl rfl]
    split_ifs with h
    · subst h; ring
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp [show m₁ < N - 1 - m₂ + 1 by omega]

section StickelbergerMain

open scoped Pointwise

variable {p : ℕ} [hp : Fact (Nat.Prime p)]
variable {K : Type*} [Field K] [NumberField K] [hK : IsCyclotomicExtension {p} ℚ K]

open Classical in
/-- Galois automorphism `σ_t ∈ Gal(K/ℚ)` sending `ζ ↦ ζ^t` when `t.Coprime p`. -/
noncomputable def galOfNat (t : ℕ) : Gal(K/ℚ) :=
  if h : t.Coprime p then
    have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
    (IsCyclotomicExtension.Rat.galEquivZMod p K).symm (ZMod.unitOfCoprime t h)
  else 1

lemma galEquivZMod_galOfNat {t : ℕ} (ht : t.Coprime p) :
    haveI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
    IsCyclotomicExtension.Rat.galEquivZMod p K (galOfNat (p := p) (K := K) t) =
      ZMod.unitOfCoprime t ht := by
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  unfold galOfNat
  split_ifs
  exact MulEquiv.apply_symm_apply _ _

lemma galOfNat_apply_zeta {t : ℕ} (ht : t.Coprime p) :
    (galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)) (zetaO p K) = zetaO p K ^ t := by
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  apply FaithfulSMul.algebraMap_injective (𝓞 K) K
  rw [algebraMap_galRestrict_apply, map_pow, coe_zetaO]
  rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq p K _ (zetaK_spec p K).pow_eq_one]
  rw [galEquivZMod_galOfNat ht, ZMod.coe_unitOfCoprime]
  have hmod : (t : ZMod p).val ≡ t [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  rw [((zetaK_spec p K).isOfFinOrder hp.out.ne_zero).pow_eq_pow_iff_modEq, ← (zetaK_spec p K).eq_orderOf]
  exact hmod

lemma galOfNat_inv_apply_zeta {t : ℕ} (ht : t.Coprime p) (r : ℕ) :
    (galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹) (zetaO p K ^ r) ^ t =
      zetaO p K ^ r := by
  set σ := galOfNat (p := p) (K := K) t
  have h1 : (galRestrict ℤ ℚ K (𝓞 K) σ)
      ((galRestrict ℤ ℚ K (𝓞 K) σ⁻¹) (zetaO p K ^ r)) = zetaO p K ^ r := by
    rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]
  have h2 : (galRestrict ℤ ℚ K (𝓞 K) σ)
      ((galRestrict ℤ ℚ K (𝓞 K) σ⁻¹) (zetaO p K ^ r)) =
      ((galRestrict ℤ ℚ K (𝓞 K) σ⁻¹) (zetaO p K ^ r)) ^ t := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (galRestrict ℤ ℚ K (𝓞 K) σ⁻¹) (zetaO p K ^ r) = zetaO p K ^ m := by
      have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
      refine ⟨(IsCyclotomicExtension.Rat.galEquivZMod p K σ⁻¹).val.val * r, ?_⟩
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      rw [algebraMap_galRestrict_apply, map_pow, map_pow, map_pow, coe_zetaO,
        IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq p K σ⁻¹ (zetaK_spec p K).pow_eq_one,
        ← pow_mul]
    rw [hm, map_pow, galOfNat_apply_zeta ht, ← pow_mul, mul_comm, pow_mul]
  rw [← h2, h1]

/-- The Stickelberger ideal `∏_{t=1}^{p-1} (σ_t⁻¹ • I)^(p - t)`. -/
noncomputable def stickelbergerIdeal (I : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  ∏ t ∈ Finset.Ico 1 p,
    (Ideal.map (galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹) I) ^ (p - t)

private lemma gal_PhiPrime (hp_odd : Odd p)
    {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPp : (p : 𝓞 K) ∉ P) (hP2 : (2 : 𝓞 K) ∉ P)
    [Fintype (𝓞 K ⧸ P)]
    {a : ℕ} (ha1 : 1 ≤ a) (hap : a < p)
    {E : Type*} [CommRing E] [IsDomain E]
    (f : 𝓞 K →+* E) (hfζ : f (zetaO p K) ≠ 1)
    (ψ : AddChar (𝓞 K ⧸ P) E) (hψ : ψ.IsPrimitive) :
    letI : P.IsMaximal := hP.isMaximal hP0
    letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
    f ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) a)) (PhiPrime (p := p) P)) =
      gaussSum (((charPrime (p := p) P hP hP0 hPp).ringHomComp f) ^ a) ψ ^ p := by
  have : P.IsMaximal := hP.isMaximal hP0
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  set σ := galOfNat (p := p) (K := K) a
  set e := galRestrict ℤ ℚ K (𝓞 K) σ
  have ha_cop : a.Coprime p :=
    (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hap)).symm
  have heζ : e (zetaO p K) = zetaO p K ^ a := galOfNat_apply_zeta ha_cop
  set g : 𝓞 K →+* E := f.comp (e : 𝓞 K →+* 𝓞 K)
  have hgζ : g (zetaO p K) ≠ 1 := by
    intro h
    have hpow : f (zetaO p K) ^ p = 1 := by rw [← map_pow, (zetaO_spec p K).pow_eq_one, map_one]
    have hf_prim : IsPrimitiveRoot (f (zetaO p K)) p := by
      rw [IsPrimitiveRoot.iff_orderOf]
      exact ((Nat.Prime.dvd_iff_eq hp.out (orderOf_eq_one_iff.not.mpr hfζ)).mp
        (orderOf_dvd_of_pow_eq_one hpow)).symm
    have h1 : f (zetaO p K) ^ a = 1 := by
      simpa [g, heζ, map_pow] using h
    exact Nat.not_dvd_of_pos_of_lt (by omega) hap (hf_prim.dvd_of_pow_eq_one a h1)
  have hcomp_eq : (charPrime (p := p) P hP hP0 hPp).ringHomComp g =
      ((charPrime (p := p) P hP hP0 hPp).ringHomComp f) ^ a := by
    ext x
    rw [MulChar.pow_apply' _ (by omega : a ≠ 0)]
    change f (e (charPrime (p := p) P hP hP0 hPp x)) = f (charPrime (p := p) P hP hP0 hPp x) ^ a
    obtain ⟨γ, hγ_eq⟩ := Ideal.Quotient.mk_surjective (x : 𝓞 K ⧸ P)
    have hγ : γ ∉ P := fun h => x.ne_zero (hγ_eq ▸ (Ideal.Quotient.eq_zero_iff_mem).mpr h)
    rw [← hγ_eq, charPrime_apply_mk hP hP0 hPp hγ]
    obtain ⟨r, hr⟩ := powerResPrime_exists_pow (p := p) P γ
    rw [hr, map_pow, heζ, ← pow_mul, mul_comm, pow_mul, map_pow, map_pow]
  rw [← hcomp_eq]
  exact gaussSum_pow_p_eq_PhiPrime hp_odd hP hP0 hPp hP2 g hgζ ψ hψ

set_option maxHeartbeats 800000 in
private lemma emultiplicity_gal_PhiPrime_ge (hp_odd : Odd p)
    {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPp : (p : 𝓞 K) ∉ P) (hP2 : (2 : 𝓞 K) ∉ P)
    {a : ℕ} (ha1 : 1 ≤ a) (hap : a < p) :
    letI : P.IsMaximal := hP.isMaximal hP0
    letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
    let ℓ := ringChar (𝓞 K ⧸ P)
    let f := orderOf (ℓ : ZMod p)
    ((∑ j ∈ Finset.range f, ((p - a) * ℓ ^ j) % p : ℕ) : ℕ∞) ≤
      emultiplicity P
        (span {(galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) a)) (PhiPrime (p := p) P)}) := by
  classical
  have : P.IsMaximal := hP.isMaximal hP0
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  have : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP0
  let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite (𝓞 K ⧸ P)
  set ℓ := ringChar (𝓞 K ⧸ P)
  obtain ⟨e_card, hℓ_prime, hcard_F⟩ := FiniteField.card (𝓞 K ⧸ P) ℓ
  have : Fact (Nat.Prime ℓ) := ⟨hℓ_prime⟩
  have hℓ_ne_p : ℓ ≠ p := ringChar_quot_ne_p hPp
  have hℓ_ne_2 : ℓ ≠ 2 := by
    intro h
    apply hP2
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_ofNat]
    have hc := ringChar.Nat.cast_ringChar (R := 𝓞 K ⧸ P)
    rw [show ℓ = ringChar (𝓞 K ⧸ P) from rfl] at h
    rw [h, Nat.cast_ofNat] at hc
    exact hc
  have hℓ_ge3 : 3 ≤ ℓ := by
    have := hℓ_prime.two_le; omega
  have hP_over_ℓ : P.LiesOver (span {(ℓ : ℤ)}) := by
    have : P.IsPrime := hP
    rw [Ideal.liesOver_iff]
    refine IsMaximal.eq_of_le (Int.ideal_span_isMaximal_of_prime ℓ)
      (Ideal.IsPrime.comap (algebraMap ℤ (𝓞 K))).ne_top ?_
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, algebraMap_int_eq, map_natCast]
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact ringChar.Nat.cast_ringChar
  have : P.IsPrime := hP
  have : P.LiesOver (span {(ℓ : ℤ)}) := hP_over_ℓ
  have hℓ_ndvd_p : ¬ ℓ ∣ p := fun h => hℓ_ne_p ((Nat.prime_dvd_prime_iff_eq hℓ_prime hp.out).mp h)
  set f : ℕ := orderOf (ℓ : ZMod p)
  have hf_eq : P.inertiaDeg ℤ = f :=
    IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd ℓ K P hℓ_ndvd_p
  have he_P : P.ramificationIdx ℤ = 1 :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd ℓ K P hℓ_ndvd_p
  have hN_eq : Ideal.absNorm P = ℓ ^ f := by
    rw [← Ideal.pow_inertiaDeg ℓ P, hf_eq]
  have hcard_eq : Fintype.card (𝓞 K ⧸ P) = ℓ ^ f := by
    rw [← Nat.card_eq_fintype_card, card_quot_eq_absNorm hP0, hN_eq]
  have hℓ_cop_p : ℓ.Coprime p := hℓ_prime.coprime_iff_not_dvd.mpr hℓ_ndvd_p
  have hf_pos : 0 < f := orderOf_pos_iff.mpr (isOfFinOrder_zmod_of_coprime hℓ_cop_p)
  have hℓf_gt1 : 1 < ℓ ^ f := one_lt_pow₀ hℓ_prime.one_lt hf_pos.ne'
  have hp_dvd_N : p ∣ ℓ ^ f - 1 := by
    rw [← hN_eq]; exact dvd_absNorm_sub_one hP hP0 hPp
  have hℓ_ndvd_N : ¬ ℓ ∣ (ℓ ^ f - 1) := by
    intro h
    have h1 : ℓ ∣ ℓ ^ f := dvd_pow_self ℓ hf_pos.ne'
    have h2 : ℓ ∣ ℓ ^ f - (ℓ ^ f - 1) := Nat.dvd_sub h1 h
    have h3 : ℓ ^ f - (ℓ ^ f - 1) = 1 := by omega
    rw [h3] at h2
    exact hℓ_prime.not_dvd_one h2
  -- Work in CyclotomicField m ℚ where m = ℓ * (ℓ^f - 1)
  set m : ℕ := ℓ * (ℓ ^ f - 1)
  have hm_pos : 0 < m := Nat.mul_pos hℓ_prime.pos (by omega)
  have : NeZero m := ⟨hm_pos.ne'⟩
  have : NeZero (m : ℚ) := ⟨Nat.cast_ne_zero.mpr hm_pos.ne'⟩
  have : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  have hη_K : IsPrimitiveRoot (IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ)) m :=
    IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)
  let η : 𝓞 (CyclotomicField m ℚ) := hη_K.toInteger
  have hη : IsPrimitiveRoot η m := hη_K.toInteger_isPrimitiveRoot
  have hp_dvd_m : p ∣ m := dvd_mul_of_dvd_right hp_dvd_N ℓ
  let ζ_ℓ : 𝓞 (CyclotomicField m ℚ) := η ^ (ℓ ^ f - 1)
  have hζ_ℓ : IsPrimitiveRoot ζ_ℓ ℓ := hη.pow hm_pos (mul_comm ℓ (ℓ ^ f - 1))
  let ζ_N : 𝓞 (CyclotomicField m ℚ) := η ^ ℓ
  have hζ_N : IsPrimitiveRoot ζ_N (ℓ ^ f - 1) := hη.pow hm_pos rfl
  let ζ_p : 𝓞 (CyclotomicField m ℚ) := η ^ (m / p)
  have hζ_p : IsPrimitiveRoot ζ_p p :=
    hη.pow hm_pos (Nat.div_mul_cancel hp_dvd_m).symm
  -- Embed K →ₐ[ℚ] CyclotomicField m ℚ sending zetaK p K ↦ ζ_p
  let pb := (zetaK_spec p K).powerBasis ℚ
  have hpb_gen : pb.gen = zetaK p K := (zetaK_spec p K).powerBasis_gen ℚ
  have hroot_minpoly : Polynomial.aeval ((ζ_p : 𝓞 (CyclotomicField m ℚ)) : CyclotomicField m ℚ)
      (minpoly ℚ pb.gen) = 0 := by
    rw [hpb_gen, ← Polynomial.cyclotomic_eq_minpoly_rat (zetaK_spec p K) hp.out.pos]
    have hζ_p_M : IsPrimitiveRoot ((ζ_p : 𝓞 (CyclotomicField m ℚ)) : CyclotomicField m ℚ) p :=
      hζ_p.map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 (CyclotomicField m ℚ)) (CyclotomicField m ℚ))
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hζ_p_M.isRoot_cyclotomic hp.out.pos
  let ι : K →ₐ[ℚ] CyclotomicField m ℚ :=
    pb.lift ((ζ_p : 𝓞 (CyclotomicField m ℚ)) : CyclotomicField m ℚ) hroot_minpoly
  have hι_zeta : ι (zetaK p K) = ((ζ_p : 𝓞 (CyclotomicField m ℚ)) : CyclotomicField m ℚ) := by
    rw [← hpb_gen]; exact pb.lift_gen _ _
  let ι₀ : 𝓞 K →+* 𝓞 (CyclotomicField m ℚ) := NumberField.RingOfIntegers.mapRingHom ι.toRingHom
  have hι₀_inj : Function.Injective ι₀ := by
    intro x y hxy
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    apply ι.injective
    have h1 := congrArg (algebraMap (𝓞 (CyclotomicField m ℚ)) (CyclotomicField m ℚ)) hxy
    simpa [ι₀] using h1
  have hι₀_zeta : ι₀ (zetaO p K) = ζ_p := by
    apply FaithfulSMul.algebraMap_injective (𝓞 (CyclotomicField m ℚ)) (CyclotomicField m ℚ)
    change ι (zetaK p K) = ((ζ_p : 𝓞 (CyclotomicField m ℚ)) : CyclotomicField m ℚ)
    exact hι_zeta
  -- Pick maximal ideal 𝔇 of 𝓞 (CyclotomicField m ℚ) lying over P along ι₀
  let : Algebra (𝓞 K) (𝓞 (CyclotomicField m ℚ)) := ι₀.toAlgebra
  have : IsScalarTower ℤ (𝓞 K) (𝓞 (CyclotomicField m ℚ)) :=
    IsScalarTower.of_algebraMap_eq fun z => by
      change (z : 𝓞 (CyclotomicField m ℚ)) = ι₀ (z : 𝓞 K)
      simp
  have : FaithfulSMul (𝓞 K) (𝓞 (CyclotomicField m ℚ)) :=
    (faithfulSMul_iff_algebraMap_injective (𝓞 K) (𝓞 (CyclotomicField m ℚ))).mpr hι₀_inj
  have : Algebra.IsIntegral (𝓞 K) (𝓞 (CyclotomicField m ℚ)) := by
    refine ⟨fun x => ?_⟩
    have hx : IsIntegral ℤ x := NumberField.RingOfIntegers.isIntegral x
    exact hx.tower_top
  obtain ⟨𝔇, h𝔇_max, h𝔇_over_P⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral P (S := 𝓞 (CyclotomicField m ℚ))
  have h𝔇_comap : Ideal.comap ι₀ 𝔇 = P :=
    ((Ideal.liesOver_iff 𝔇 P).mp h𝔇_over_P).symm
  have h𝔇_ne0 : 𝔇 ≠ ⊥ := by
    intro hbot
    apply hP0
    rw [← h𝔇_comap, hbot, Ideal.comap_bot_of_injective ι₀ hι₀_inj]
  have h𝔇_over_ℓ : 𝔇.LiesOver (span {(ℓ : ℤ)}) := by
    rw [Ideal.liesOver_iff]
    have hcomp : algebraMap ℤ (𝓞 (CyclotomicField m ℚ)) = ι₀.comp (algebraMap ℤ (𝓞 K)) :=
      RingHom.ext fun z => by simp [ι₀]
    rw [Ideal.under_def, hcomp, ← Ideal.comap_comap, h𝔇_comap]
    exact (Ideal.liesOver_iff P (span {(ℓ : ℤ)})).mp hP_over_ℓ
  have : 𝔇.IsPrime := h𝔇_max.isPrime
  have : 𝔇.LiesOver (span {(ℓ : ℤ)}) := h𝔇_over_ℓ
  -- Ramification index and inertia degree of 𝔇 over ℤ
  have he_𝔇 : 𝔇.ramificationIdx ℤ = ℓ - 1 := by
    have h := IsCyclotomicExtension.Rat.ramificationIdx_eq (n := m) (m := ℓ ^ f - 1) (p := ℓ)
      (k := 0) (CyclotomicField m ℚ) 𝔇 (by simp [m]) hℓ_ndvd_N
    simpa using h
  have hord_ℓ_N : orderOf (ℓ : ZMod (ℓ ^ f - 1)) = f := by
    have : NeZero (ℓ ^ f - 1) := ⟨by omega⟩
    have hpow1 : (ℓ : ZMod (ℓ ^ f - 1)) ^ f = 1 := by
      rw [← Nat.cast_pow, ← sub_eq_zero]
      have h1 : ((ℓ ^ f : ℕ) : ZMod (ℓ ^ f - 1)) - 1 = ((ℓ ^ f - 1 : ℕ) : ZMod (ℓ ^ f - 1)) := by
        rw [Nat.cast_sub (by omega : 1 ≤ ℓ ^ f), Nat.cast_one]
      rw [h1]
      exact ZMod.natCast_self _
    have hdvd := orderOf_dvd_of_pow_eq_one hpow1
    have hpos : 0 < orderOf (ℓ : ZMod (ℓ ^ f - 1)) := by
      have hcop : ℓ.Coprime (ℓ ^ f - 1) := hℓ_prime.coprime_iff_not_dvd.mpr hℓ_ndvd_N
      exact orderOf_pos_iff.mpr (isOfFinOrder_zmod_of_coprime hcop)
    apply le_antisymm (Nat.le_of_dvd hf_pos hdvd)
    by_contra hlt
    push Not at hlt
    have hpow_k : (ℓ : ZMod (ℓ ^ f - 1)) ^ orderOf (ℓ : ZMod (ℓ ^ f - 1)) = 1 :=
      pow_orderOf_eq_one _
    have h1le_k : 1 ≤ ℓ ^ orderOf (ℓ : ZMod (ℓ ^ f - 1)) := Nat.one_le_pow _ ℓ hℓ_prime.pos
    have hdvd_k : ℓ ^ f - 1 ∣ ℓ ^ orderOf (ℓ : ZMod (ℓ ^ f - 1)) - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1le_k, Nat.cast_pow, hpow_k, Nat.cast_one,
        sub_self]
    have hpos_k : 0 < ℓ ^ orderOf (ℓ : ZMod (ℓ ^ f - 1)) - 1 := by
      have : 1 < ℓ ^ orderOf (ℓ : ZMod (ℓ ^ f - 1)) := one_lt_pow₀ hℓ_prime.one_lt hpos.ne'
      omega
    have hle_k := Nat.le_of_dvd hpos_k hdvd_k
    have hstrict : ℓ ^ orderOf (ℓ : ZMod (ℓ ^ f - 1)) < ℓ ^ f :=
      Nat.pow_lt_pow_right hℓ_prime.one_lt hlt
    omega
  have hf_𝔇 : 𝔇.inertiaDeg ℤ = f := by
    have h := IsCyclotomicExtension.Rat.inertiaDeg_eq (n := m) (m := ℓ ^ f - 1) (p := ℓ)
      (k := 0) (CyclotomicField m ℚ) 𝔇 (by simp [m]) hℓ_ndvd_N
    rwa [hord_ℓ_N] at h
  -- Residue field isomorphism e_res : 𝓞 K ⧸ P ≃+* 𝓞 (CyclotomicField m ℚ) ⧸ 𝔇
  let : Field (𝓞 (CyclotomicField m ℚ) ⧸ 𝔇) := Ideal.Quotient.field 𝔇
  have : Finite (𝓞 (CyclotomicField m ℚ) ⧸ 𝔇) := Ring.HasFiniteQuotients.finiteQuotient h𝔇_ne0
  let : Fintype (𝓞 (CyclotomicField m ℚ) ⧸ 𝔇) := Fintype.ofFinite (𝓞 (CyclotomicField m ℚ) ⧸ 𝔇)
  let φ_res : (𝓞 K ⧸ P) →+* (𝓞 (CyclotomicField m ℚ) ⧸ 𝔇) :=
    Ideal.quotientMap 𝔇 ι₀ (by rw [← h𝔇_comap])
  have hcard_𝔇 : Fintype.card (𝓞 (CyclotomicField m ℚ) ⧸ 𝔇) = ℓ ^ f := by
    rw [← Nat.card_eq_fintype_card]
    have h1 : Ideal.absNorm 𝔇 = Nat.card (𝓞 (CyclotomicField m ℚ) ⧸ 𝔇) := by
      rw [Ideal.absNorm_of_ne_bot h𝔇_ne0, Submodule.cardQuot_apply]
    rw [← h1, ← Ideal.pow_inertiaDeg ℓ 𝔇, hf_𝔇]
  have hbij : Function.Bijective φ_res :=
    (Fintype.bijective_iff_injective_and_card φ_res).mpr
      ⟨φ_res.injective, by rw [hcard_eq, hcard_𝔇]⟩
  let e_res : (𝓞 K ⧸ P) ≃+* (𝓞 (CyclotomicField m ℚ) ⧸ 𝔇) := RingEquiv.ofBijective φ_res hbij
  let π : 𝓞 (CyclotomicField m ℚ) →+* (𝓞 K ⧸ P) := e_res.symm.toRingHom.comp (Ideal.Quotient.mk 𝔇)
  have hπ_ι₀ : ∀ x : 𝓞 K, π (ι₀ x) = Ideal.Quotient.mk P x := by
    intro x
    apply e_res.injective
    change e_res (e_res.symm (Ideal.Quotient.mk 𝔇 (ι₀ x))) = e_res (Ideal.Quotient.mk P x)
    rw [e_res.apply_symm_apply]
    rfl
  have hπ_ker : ∀ y : 𝓞 (CyclotomicField m ℚ), π y = 0 ↔ y ∈ 𝔇 := by
    intro y
    change e_res.symm (Ideal.Quotient.mk 𝔇 y) = 0 ↔ y ∈ 𝔇
    rw [map_eq_zero_iff _ e_res.symm.injective, Ideal.Quotient.eq_zero_iff_mem]
  -- Define Teichmüller character ω : MulChar (𝓞 K ⧸ P) (𝓞 (CyclotomicField m ℚ))
  have : NeZero (ℓ ^ f - 1) := ⟨by omega⟩
  have hπ_ζN : IsPrimitiveRoot (π ζ_N) (ℓ ^ f - 1) := by
    have hcop_N : (Ideal.absNorm 𝔇).Coprime (ℓ ^ f - 1) := by
      rw [← Ideal.pow_inertiaDeg ℓ 𝔇, hf_𝔇]
      exact (hℓ_prime.coprime_iff_not_dvd.mpr hℓ_ndvd_N).pow_left f
    have hmk : IsPrimitiveRoot (Ideal.Quotient.mk 𝔇 ζ_N) (ℓ ^ f - 1) :=
      hζ_N.idealQuotient_mk (by simpa using h𝔇_max.ne_top) hcop_N
    exact hmk.map_of_injective e_res.symm.injective
  have hex_teich : ∀ x : 𝓞 K ⧸ P, x ≠ 0 → ∃! j : Fin (ℓ ^ f - 1), π (ζ_N ^ j.val) = x := by
    intro x hx
    have hcard_u : Fintype.card (𝓞 K ⧸ P)ˣ = ℓ ^ f - 1 := by
      rw [Fintype.card_units, hcard_eq]
    have hgen : ∀ u : (𝓞 K ⧸ P)ˣ, ∃ j : Fin (ℓ ^ f - 1),
        (Units.mk0 (π ζ_N) (hπ_ζN.ne_zero (by omega))) ^ j.val = u := by
      set g := Units.mk0 (π ζ_N) (hπ_ζN.ne_zero (by omega))
      have hsurj : Function.Surjective (fun j : Fin (ℓ ^ f - 1) => g ^ j.val) := by
        refine ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩).2
        · intro i j hij
          apply Fin.ext
          have hval : (π ζ_N) ^ i.val = (π ζ_N) ^ j.val := by
            simpa [g] using congrArg Units.val hij
          exact hπ_ζN.pow_inj i.isLt j.isLt hval
        · rw [Fintype.card_fin, hcard_u]
      intro u; exact hsurj u
    obtain ⟨j, hj⟩ := hgen (Units.mk0 x hx)
    have hval_j : π (ζ_N ^ j.val) = x := by
      have := congrArg Units.val hj
      simpa [map_pow] using this
    refine ⟨j, hval_j, fun j' hj' => ?_⟩
    apply Fin.ext
    have heq : (π ζ_N) ^ j'.val = (π ζ_N) ^ j.val := by
      rw [← map_pow, ← map_pow, hj', hval_j]
    exact hπ_ζN.pow_inj j'.isLt j.isLt heq
  let ω : MulChar (𝓞 K ⧸ P) (𝓞 (CyclotomicField m ℚ)) :=
    { toFun := fun x => if hx : x = 0 then 0 else ζ_N ^ (hex_teich x hx).choose.val
      map_one' := by
        have h10 : (1 : 𝓞 K ⧸ P) ≠ 0 := one_ne_zero
        simp only [h10, ↓reduceDIte]
        have hu := (hex_teich 1 h10).choose_spec.2 ⟨0, by omega⟩ (by simp)
        rw [← hu, pow_zero]
      map_mul' := fun x y => by
        by_cases hx : x = 0
        · simp [hx]
        · by_cases hy : y = 0
          · simp [hy]
          · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
            simp only [hxy, hx, hy, ↓reduceDIte]
            set j₁ := (hex_teich x hx).choose
            set j₂ := (hex_teich y hy).choose
            have h1 := (hex_teich x hx).choose_spec.1
            have h2 := (hex_teich y hy).choose_spec.1
            let j₃ : Fin (ℓ ^ f - 1) := ⟨(j₁.val + j₂.val) % (ℓ ^ f - 1), Nat.mod_lt _ (by omega)⟩
            have hpow_eq : ζ_N ^ j₃.val = ζ_N ^ j₁.val * ζ_N ^ j₂.val := by
              rw [← pow_add]
              have hmod := Nat.div_add_mod (j₁.val + j₂.val) (ℓ ^ f - 1)
              conv_rhs => rw [← hmod, pow_add, pow_mul, hζ_N.pow_eq_one, one_pow, one_mul]
            have h3 : π (ζ_N ^ j₃.val) = x * y := by
              rw [hpow_eq, map_mul, h1, h2]
            have hu := (hex_teich (x * y) hxy).choose_spec.2 j₃ h3
            rw [← hu, hpow_eq]
      map_nonunit' := fun x hx => by
        have hx0 : x = 0 := by by_contra hne; exact hx (isUnit_iff_ne_zero.mpr hne)
        simp [hx0] }
  have hω_π : ∀ x : 𝓞 K ⧸ P, π (ω x) = x := by
    intro x
    by_cases hx : x = 0
    · simp [ω, hx]
    · simp only [ω, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hx, ↓reduceDIte]
      exact (hex_teich x hx).choose_spec.1
  have hω_pow_N : ω ^ (ℓ ^ f - 1) = 1 := by
    ext u
    rw [MulChar.pow_apply' _ (by omega : ℓ ^ f - 1 ≠ 0), MulChar.one_apply u.isUnit]
    simp only [ω, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, u.ne_zero, ↓reduceDIte]
    rw [← pow_mul, mul_comm, pow_mul, hζ_N.pow_eq_one, one_pow]
  -- Relate charPrime.ringHomComp ι₀ to ω ^ ((ℓ^f - 1)/p)
  have hχ_eq_ω : (charPrime (p := p) P hP hP0 hPp).ringHomComp ι₀ = ω ^ ((ℓ ^ f - 1) / p) := by
    have hdiv_pos : (ℓ ^ f - 1) / p ≠ 0 := by
      have : p ≤ ℓ ^ f - 1 := Nat.le_of_dvd (by omega) hp_dvd_N
      exact (Nat.div_pos this hp.out.pos).ne'
    ext u
    rw [MulChar.ringHomComp_apply, MulChar.pow_apply' _ hdiv_pos]
    obtain ⟨γ, hγ_eq⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 K ⧸ P)
    have hγ : γ ∉ P := fun h => u.ne_zero (hγ_eq ▸ (Ideal.Quotient.eq_zero_iff_mem).mpr h)
    rw [← hγ_eq, charPrime_apply_mk hP hP0 hPp hγ]
    obtain ⟨r, hr⟩ := powerResPrime_exists_pow (p := p) P γ
    have hπ_lhs : π (ι₀ (powerResPrime (p := p) P γ)) =
        (u : 𝓞 K ⧸ P) ^ ((ℓ ^ f - 1) / p) := by
      rw [hπ_ι₀, powerResPrime_mk hP hP0 hPp hγ, hN_eq, hγ_eq]
    have hπ_rhs : π (ω (u : 𝓞 K ⧸ P) ^ ((ℓ ^ f - 1) / p)) =
        (u : 𝓞 K ⧸ P) ^ ((ℓ ^ f - 1) / p) := by
      rw [map_pow, hω_π]
    -- Both sides are powers of ζ_p, and π is injective on {ζ_p^i | i < p}
    have hlhs_pow : ι₀ (powerResPrime (p := p) P γ) = ζ_p ^ r.val := by
      rw [hr, map_pow, hι₀_zeta]
    have hrhs_pow : ∃ s : Fin p, ω (u : 𝓞 K ⧸ P) ^ ((ℓ ^ f - 1) / p) = ζ_p ^ s.val := by
      simp only [ω, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, u.ne_zero, ↓reduceDIte]
      set j := (hex_teich (u : 𝓞 K ⧸ P) u.ne_zero).choose.val
      have hζN_pow : ζ_N ^ ((ℓ ^ f - 1) / p) = ζ_p := by
        simp only [ζ_N, ζ_p, ← pow_mul]
        congr 1
        rw [Nat.mul_div_assoc ℓ hp_dvd_N]
      rw [← pow_mul, mul_comm j _, pow_mul, hζN_pow]
      refine ⟨⟨j % p, Nat.mod_lt _ hp.out.pos⟩, ?_⟩
      have hmod := Nat.div_add_mod j p
      conv_lhs => rw [← hmod, pow_add, pow_mul, hζ_p.pow_eq_one, one_pow, one_mul]
    obtain ⟨s, hs⟩ := hrhs_pow
    have hπ_ζp : IsPrimitiveRoot (π ζ_p) p := by
      rw [← hι₀_zeta, hπ_ι₀]
      exact isPrimitiveRoot_mk_zeta hP hP0 hPp
    rw [hγ_eq, hlhs_pow, hs]
    have hπ_eq : (π ζ_p) ^ r.val = (π ζ_p) ^ s.val := by
      rw [← map_pow, ← map_pow, ← hlhs_pow, ← hs, hπ_lhs, hπ_rhs]
    rw [hπ_ζp.pow_inj r.isLt s.isLt hπ_eq]
  -- Additive character ψ_M = AddChar.traceChar (𝓞 K ⧸ P) hζ_ℓ
  have : CharP (𝓞 K ⧸ P) ℓ := ringChar.of_eq rfl
  let : Algebra (ZMod ℓ) (𝓞 K ⧸ P) := ZMod.algebra (𝓞 K ⧸ P) ℓ
  let ψ_M : AddChar (𝓞 K ⧸ P) (𝓞 (CyclotomicField m ℚ)) := AddChar.traceChar (𝓞 K ⧸ P) hζ_ℓ
  have hψ_prim : ψ_M.IsPrimitive := AddChar.isPrimitive_traceChar hζ_ℓ
  -- ζ_ℓ - 1 ∈ 𝔇
  have hζℓ_sub_mem : ζ_ℓ - 1 ∈ 𝔇 := by
    have hℓ_mem : (ℓ : 𝓞 (CyclotomicField m ℚ)) ∈ 𝔇 := by
      rw [← hπ_ker, map_natCast]
      exact ringChar.Nat.cast_ringChar
    have hprod_eq : (ℓ : 𝓞 (CyclotomicField m ℚ)) = ∏ i ∈ Finset.Ico 1 ℓ, (1 - ζ_ℓ ^ i) := by
      have h1 := Polynomial.eval_one_cyclotomic_prime (R := 𝓞 (CyclotomicField m ℚ)) (p := ℓ)
      rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ_ℓ, Polynomial.eval_prod] at h1
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
      rw [← h1]
      symm
      refine Finset.prod_bij (fun i _ => ζ_ℓ ^ i) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i hi
        rw [Finset.mem_Ico] at hi
        rw [mem_primitiveRoots hℓ_prime.pos]
        exact hζ_ℓ.pow_of_coprime i
          ((hℓ_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hi.2)).symm)
      · intro i hi j hj heq
        rw [Finset.mem_Ico] at hi hj
        exact hζ_ℓ.pow_inj hi.2 hj.2 heq
      · intro z hz
        rw [mem_primitiveRoots hℓ_prime.pos] at hz
        obtain ⟨i, hi_lt, hi_eq⟩ := hζ_ℓ.eq_pow_of_pow_eq_one hz.pow_eq_one
        have hi_pos : 1 ≤ i := by
          by_contra h0
          have hi0 : i = 0 := by omega
          rw [hi0, pow_zero] at hi_eq
          exact hz.ne_one hℓ_prime.one_lt hi_eq.symm
        exact ⟨i, Finset.mem_Ico.mpr ⟨hi_pos, hi_lt⟩, hi_eq⟩
    rw [hprod_eq] at hℓ_mem
    obtain ⟨i, hi, hi_mem⟩ := (h𝔇_max.isPrime.prod_mem_iff).mp hℓ_mem
    rw [Finset.mem_Ico] at hi
    have hcop_i : i.Coprime ℓ :=
      (hℓ_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hi.2)).symm
    have hass := hζ_ℓ.associated_sub_one_pow_sub_one_of_coprime hcop_i
    obtain ⟨u, hu⟩ := hass
    have hmem' : ζ_ℓ ^ i - 1 ∈ 𝔇 := by
      have : ζ_ℓ ^ i - 1 = -(1 - ζ_ℓ ^ i) := by ring
      rw [this]; exact 𝔇.neg_mem hi_mem
    rw [← hu] at hmem'
    exact (𝔇.unit_mul_mem_iff_mem u.isUnit).mp (by simpa [mul_comm] using hmem')
  -- Base bound: for ALL 1 ≤ k < ℓ^f - 1, gaussSum (ω^(ℓ^f - 1 - k)) ψ_M ∈ 𝔇
  have h𝔇_prime : Prime 𝔇 := Ideal.prime_of_isPrime h𝔇_ne0 h𝔇_max.isPrime
  have hω_pow_ne1 : ∀ k : ℕ, 1 ≤ k → k < ℓ ^ f - 1 → ω ^ (ℓ ^ f - 1 - k) ≠ 1 := by
    intro k hk1 hklt h1
    have hu := congrArg (fun χ => χ (π ζ_N)) h1
    rw [MulChar.pow_apply' _ (by omega : ℓ ^ f - 1 - k ≠ 0),
      MulChar.one_apply (isUnit_iff_ne_zero.mpr (hπ_ζN.ne_zero (by omega)))] at hu
    have hπu := congrArg π hu
    rw [map_pow, hω_π, map_one] at hπu
    have hdvd := hπ_ζN.dvd_of_pow_eq_one _ hπu
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
  have hgs_ge_one : ∀ k : ℕ, 1 ≤ k → k < ℓ ^ f - 1 →
      (1 : ℕ∞) ≤ emultiplicity 𝔇 (span {gaussSum (ω ^ (ℓ ^ f - 1 - k)) ψ_M}) := by
    intro k hk1 hklt
    have hgs_mem : gaussSum (ω ^ (ℓ ^ f - 1 - k)) ψ_M ∈ 𝔇 := by
      rw [← hπ_ker]
      have hmk_gs : Ideal.Quotient.mk 𝔇 (gaussSum (ω ^ (ℓ ^ f - 1 - k)) ψ_M) = 0 := by
        simp only [gaussSum, map_sum, map_mul]
        have htr : ∀ x : 𝓞 K ⧸ P, Ideal.Quotient.mk 𝔇 (ψ_M x) = 1 :=
          fun x => AddChar.mk_traceChar_apply_eq_one hζ_ℓ hζℓ_sub_mem x
        simp only [htr, mul_one]
        rw [← map_sum, MulChar.sum_eq_zero_of_ne_one (hω_pow_ne1 k hk1 hklt), map_zero]
      simp [π, hmk_gs]
    have hdvd : 𝔇 ^ 1 ∣ span {gaussSum (ω ^ (ℓ ^ f - 1 - k)) ψ_M} := by
      rw [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact hgs_mem
    simpa using le_emultiplicity_of_pow_dvd hdvd
  -- Lucas induction on digitSum ℓ f k for 1 ≤ k ≤ ℓ^f - 2
  have hval_ge : ∀ s : ℕ, ∀ k : ℕ, 1 ≤ k → k < ℓ ^ f - 1 → digitSum ℓ f k = s →
      (s : ℕ∞) ≤ emultiplicity 𝔇 (span {gaussSum (ω ^ (ℓ ^ f - 1 - k)) ψ_M}) := by
    intro s
    induction s with
    | zero =>
      intro k _ _ _; simp
    | succ s ih =>
      intro k hk1 hklt hds
      by_cases hs0 : s = 0
      · subst hs0
        simpa using hgs_ge_one k hk1 hklt
      · have hk_lt_N : k < ℓ ^ f := Nat.lt_of_lt_pred hklt
        obtain ⟨j, hj, hdj⟩ := exists_digit_pos hℓ_prime.two_le hk1 hk_lt_N
        obtain ⟨hle, _, hds_sub, hnocarry⟩ := digitSum_sub_pow hℓ_prime.two_le hk_lt_N hj hdj
        set k' := k - ℓ ^ j
        have hk'_pos : 1 ≤ k' := Nat.pos_of_ne_zero fun hk0 => by
          rw [hk0] at hds_sub
          have : digitSum ℓ f 0 = 0 := by simp [digitSum]
          rw [this, zero_add] at hds_sub
          exact hs0 (by omega)
        have hk'_lt : k' < ℓ ^ f - 1 :=
          Nat.sub_lt_left_of_lt_add hle (lt_trans hklt (Nat.lt_add_of_pos_left (pow_pos hℓ_prime.pos j)))
        have hds_k' : digitSum ℓ f k' = s := by
          have : digitSum ℓ f k' + 1 = s + 1 := hds_sub.trans hds
          exact Nat.add_right_cancel this
        have hℓj_pos : 1 ≤ ℓ ^ j := Nat.one_le_pow j ℓ hℓ_prime.pos
        have hℓj_lt : ℓ ^ j < ℓ ^ f - 1 := lt_of_le_of_lt hle hklt
        have hih_k' := ih k' hk'_pos hk'_lt hds_k'
        have hpow_1 := hgs_ge_one (ℓ ^ j) hℓj_pos hℓj_lt
        have hsum_k : ℓ ^ j + k' = k := Nat.add_sub_cancel' hle
        have hmul_char : ω ^ (ℓ ^ f - 1 - ℓ ^ j) * ω ^ (ℓ ^ f - 1 - k') = ω ^ (ℓ ^ f - 1 - k) := by
          rw [← pow_add]
          have hexp : (ℓ ^ f - 1 - ℓ ^ j) + (ℓ ^ f - 1 - k') = (ℓ ^ f - 1) + (ℓ ^ f - 1 - k) := by
            have h1 : ℓ ^ j ≤ ℓ ^ f - 1 := hℓj_lt.le
            have h2 : k' ≤ ℓ ^ f - 1 := hk'_lt.le
            have h3 : k ≤ ℓ ^ f - 1 := hklt.le
            zify [h1, h2, h3]
            have hsumZ : ((ℓ ^ j : ℕ) : ℤ) + (k' : ℤ) = (k : ℤ) := by exact_mod_cast hsum_k
            linarith
          rw [hexp, pow_add, hω_pow_N, one_mul]
        have hmul_ne1 : ω ^ (ℓ ^ f - 1 - ℓ ^ j) * ω ^ (ℓ ^ f - 1 - k') ≠ 1 := by
          rw [hmul_char]; exact hω_pow_ne1 k hk1 hklt
        have hjac := jacobiSum_mul_nontrivial hmul_ne1 ψ_M
        rw [hmul_char] at hjac
        -- Show jacobiSum (ω^(ℓ^f-1-ℓ^j)) (ω^(ℓ^f-1-k')) ∉ 𝔇 via Lucas's theorem
        have hJ_notMem : jacobiSum (ω ^ (ℓ ^ f - 1 - ℓ ^ j)) (ω ^ (ℓ ^ f - 1 - k')) ∉ 𝔇 := by
          rw [← hπ_ker]
          have hmap := map_jacobiSum_teichmuller π ω hω_π hℓj_pos hk'_pos
            (by rw [hcard_eq, hsum_k]; exact hklt)
          rw [hcard_eq] at hmap
          rw [hmap]
          have hndvd := choose_not_dvd_of_no_carry (ℓ := ℓ) (f := f) (m₁ := ℓ ^ j) (m₂ := k')
            (by rw [hsum_k]; exact hk_lt_N) hnocarry
          have hch_ne0 : (Nat.choose (ℓ ^ f - 1 - k') (ℓ ^ j) : 𝓞 K ⧸ P) ≠ 0 := by
            intro h0
            exact hndvd ((CharP.cast_eq_zero_iff (𝓞 K ⧸ P) ℓ _).mp h0)
          have hsign_ne0 : -((-1 : 𝓞 K ⧸ P) ^ (ℓ ^ j)) ≠ 0 := by
            simp
          exact mul_ne_zero hsign_ne0 hch_ne0
        have hJ_mult0 : emultiplicity 𝔇
            (span {jacobiSum (ω ^ (ℓ ^ f - 1 - ℓ ^ j)) (ω ^ (ℓ ^ f - 1 - k'))}) = 0 := by
          apply emultiplicity_eq_zero.mpr
          rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
          exact hJ_notMem
        have hspan_eq : span {gaussSum (ω ^ (ℓ ^ f - 1 - k)) ψ_M} *
              span {jacobiSum (ω ^ (ℓ ^ f - 1 - ℓ ^ j)) (ω ^ (ℓ ^ f - 1 - k'))} =
            span {gaussSum (ω ^ (ℓ ^ f - 1 - ℓ ^ j)) ψ_M} *
              span {gaussSum (ω ^ (ℓ ^ f - 1 - k')) ψ_M} := by
          rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton, hjac]
        have hemult := congrArg (emultiplicity 𝔇) hspan_eq
        rw [emultiplicity_mul h𝔇_prime, emultiplicity_mul h𝔇_prime, hJ_mult0, add_zero] at hemult
        rw [hemult, Nat.cast_succ, add_comm (s : ℕ∞) 1]
        exact add_le_add hpow_1 hih_k'
  -- Apply hval_ge to m_t = (p - a) * (ℓ^f - 1) / p
  have ht1 : 1 ≤ p - a := by omega
  have htp : p - a < p := by omega
  obtain ⟨hm1, hmlt, htel⟩ := p_mul_digitSum_stickelberger (p := p) (ℓ := ℓ) hℓ_ne_p ht1 htp
  set m_t : ℕ := (p - a) * (ℓ ^ f - 1) / p
  have hval_mt := hval_ge (digitSum ℓ f m_t) m_t hm1 hmlt rfl
  have hι₀_ζ_ne1 : ι₀ (zetaO p K) ≠ 1 := by
    rw [hι₀_zeta]; exact hζ_p.ne_one hp.out.one_lt
  have hgal_eq := gal_PhiPrime hp_odd hP hP0 hPp hP2 ha1 hap ι₀ hι₀_ζ_ne1 ψ_M hψ_prim
  have hchar_pow_eq : ((charPrime (p := p) P hP hP0 hPp).ringHomComp ι₀) ^ a =
      ω ^ (ℓ ^ f - 1 - m_t) := by
    rw [hχ_eq_ω, ← pow_mul]
    congr 1
    have hmul1 : p * ((ℓ ^ f - 1) / p) = ℓ ^ f - 1 := Nat.mul_div_cancel' hp_dvd_N
    have hmul2 : p * m_t = (p - a) * (ℓ ^ f - 1) :=
      Nat.mul_div_cancel' (dvd_mul_of_dvd_right hp_dvd_N (p - a))
    have hmul3 : p * ((ℓ ^ f - 1) / p * a + m_t) = p * (ℓ ^ f - 1) := by
      calc p * ((ℓ ^ f - 1) / p * a + m_t)
          = (p * ((ℓ ^ f - 1) / p)) * a + p * m_t := by ring
        _ = (ℓ ^ f - 1) * a + (p - a) * (ℓ ^ f - 1) := by rw [hmul1, hmul2]
        _ = (a + (p - a)) * (ℓ ^ f - 1) := by ring
        _ = p * (ℓ ^ f - 1) := by rw [Nat.add_sub_cancel' hap.le]
    have hadd_eq : (ℓ ^ f - 1) / p * a + m_t = ℓ ^ f - 1 :=
      Nat.eq_of_mul_eq_mul_left hp.out.pos hmul3
    omega
  rw [hchar_pow_eq] at hgal_eq
  set x : 𝓞 K := (galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) a)) (PhiPrime (p := p) P)
  have hval_ι₀x : (((ℓ - 1) * ∑ j ∈ Finset.range f, ((p - a) * ℓ ^ j) % p : ℕ) : ℕ∞) ≤
      emultiplicity 𝔇 (span {ι₀ x}) := by
    rw [hgal_eq, ← Ideal.span_singleton_pow, emultiplicity_pow h𝔇_prime, ← htel, Nat.cast_mul]
    gcongr
  -- Relate emultiplicity 𝔇 (span {ι₀ x}) to (ℓ - 1) * emultiplicity P (span {x})
  have hP_prime : Prime P := Ideal.prime_of_isPrime hP0 hP
  have hfin_K : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → FiniteMultiplicity P I := fun I hI0 => by
    rw [finiteMultiplicity_iff_emultiplicity_ne_top]
    rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hP_prime.irreducible hI0]
    exact ENat.natCast_ne_top _
  have hfin_M : ∀ I : Ideal (𝓞 (CyclotomicField m ℚ)), I ≠ ⊥ → FiniteMultiplicity 𝔇 I := fun I hI0 => by
    rw [finiteMultiplicity_iff_emultiplicity_ne_top]
    rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors h𝔇_prime.irreducible hI0]
    exact ENat.natCast_ne_top _
  have hmap_P_mult : emultiplicity 𝔇 (Ideal.map ι₀ P) = ((ℓ - 1 : ℕ) : ℕ∞) := by
    have hℓK_ne0 : span {(ℓ : 𝓞 K)} ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hℓ_prime.ne_zero
    have hℓM_ne0 : span {(ℓ : 𝓞 (CyclotomicField m ℚ))} ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hℓ_prime.ne_zero
    have hℓ_over_K : Ideal.map (algebraMap ℤ (𝓞 K)) (span {(ℓ : ℤ)}) = span {(ℓ : 𝓞 K)} := by
      rw [Ideal.map_span, Set.image_singleton, algebraMap_int_eq, map_natCast]
    have hℓ_over_M : Ideal.map (algebraMap ℤ (𝓞 (CyclotomicField m ℚ))) (span {(ℓ : ℤ)}) =
        span {(ℓ : 𝓞 (CyclotomicField m ℚ))} := by
      rw [Ideal.map_span, Set.image_singleton, algebraMap_int_eq, map_natCast]
    have hmult_P_ℓ : multiplicity P (span {(ℓ : 𝓞 K)}) = 1 := by
      have h1 := IsDedekindDomain.ramificationIdx_eq_multiplicity (span {(ℓ : ℤ)}) P
        (by rw [← hℓ_over_K] at hℓK_ne0; exact hℓK_ne0)
      rw [he_P, hℓ_over_K] at h1
      exact h1.symm
    have hmult_𝔇_ℓ : multiplicity 𝔇 (span {(ℓ : 𝓞 (CyclotomicField m ℚ))}) = ℓ - 1 := by
      have h1 := IsDedekindDomain.ramificationIdx_eq_multiplicity (span {(ℓ : ℤ)}) 𝔇
        (by rw [← hℓ_over_M] at hℓM_ne0; exact hℓM_ne0)
      rw [he_𝔇, hℓ_over_M] at h1
      exact h1.symm
    have hfin_P : FiniteMultiplicity P (span {(ℓ : 𝓞 K)}) := hfin_K _ hℓK_ne0
    have hfin_𝔇 : FiniteMultiplicity 𝔇 (span {(ℓ : 𝓞 (CyclotomicField m ℚ))}) :=
      hfin_M _ hℓM_ne0
    have hP_dvd_ℓ : P ∣ span {(ℓ : 𝓞 K)} := by
      have := pow_multiplicity_dvd P (span {(ℓ : 𝓞 K)})
      rwa [hmult_P_ℓ, pow_one] at this
    obtain ⟨J, hJ_eq⟩ := hP_dvd_ℓ
    have hP_ndvd_J : ¬ P ∣ J := by
      intro hPJ
      have hP2 : P ^ 2 ∣ span {(ℓ : 𝓞 K)} := by
        rw [hJ_eq, pow_two]; exact mul_dvd_mul_left P hPJ
      have hle : ((2 : ℕ) : ℕ∞) ≤ emultiplicity P (span {(ℓ : 𝓞 K)}) :=
        le_emultiplicity_of_pow_dvd hP2
      rw [hfin_P.emultiplicity_eq_multiplicity, hmult_P_ℓ, Nat.cast_le] at hle
      omega
    have hJ_not_le : ¬ J ≤ P := fun h => hP_ndvd_J (Ideal.dvd_iff_le.mpr h)
    have hmapJ_not_le : ¬ Ideal.map ι₀ J ≤ 𝔇 := by
      intro hle
      apply hJ_not_le
      intro y hy
      rw [← h𝔇_comap, Ideal.mem_comap]
      exact hle (Ideal.mem_map_of_mem ι₀ hy)
    have hmapJ_mult0 : emultiplicity 𝔇 (Ideal.map ι₀ J) = 0 := by
      apply emultiplicity_eq_zero.mpr
      rw [Ideal.dvd_iff_le]; exact hmapJ_not_le
    have hmap_eq : span {(ℓ : 𝓞 (CyclotomicField m ℚ))} = Ideal.map ι₀ P * Ideal.map ι₀ J := by
      rw [← Ideal.map_mul, ← hJ_eq, Ideal.map_span, Set.image_singleton, map_natCast]
    have hmult_eq := congrArg (emultiplicity 𝔇) hmap_eq
    rw [hfin_𝔇.emultiplicity_eq_multiplicity, hmult_𝔇_ℓ, emultiplicity_mul h𝔇_prime,
      hmapJ_mult0, add_zero] at hmult_eq
    exact hmult_eq.symm
  have hx_ne0 : x ≠ 0 := by
    have hPhi_ne0 : PhiPrime (p := p) P ≠ 0 := by
      have hcop := (PhiPrime_notMem_and_powerRes_two hp_odd hP hP0 hPp hP2).1
      intro h0
      rw [h0, Ideal.span_singleton_zero, Ideal.isCoprime_iff_sup_eq, bot_sup_eq] at hcop
      have h2u : IsUnit (2 : 𝓞 K) := Ideal.span_singleton_eq_top.mp hcop
      have h2_le_P : ¬ IsUnit (2 : 𝓞 K) := by
        intro hu
        have hfin : Module.finrank ℚ K = p - 1 := by
          rw [IsCyclotomicExtension.Rat.finrank p K, Nat.totient_prime hp.out]
        have hnormZ : Algebra.norm ℤ (2 : 𝓞 K) = (2 : ℤ) ^ (p - 1) := by
          have h1 : (Algebra.norm ℤ (2 : 𝓞 K) : ℚ) = Algebra.norm ℚ (algebraMap ℚ K 2) := by
            convert Algebra.coe_norm_int (K := K) (2 : 𝓞 K)
            simp [map_ofNat]
          rw [Algebra.norm_algebraMap (R := ℚ) (S := K) (2 : ℚ), hfin] at h1
          exact_mod_cast h1
        have hunitZ : IsUnit ((2 : ℤ) ^ (p - 1)) := by
          rw [← hnormZ]; exact hu.map (Algebra.norm ℤ)
        have h2_pow : (2 : ℤ) ^ (p - 1) = 1 ∨ (2 : ℤ) ^ (p - 1) = -1 := Int.isUnit_iff.mp hunitZ
        have hge2 : (2 : ℤ) ≤ (2 : ℤ) ^ (p - 1) := by
          have hp2 : 1 ≤ p - 1 := by have := hp.out.two_le; omega
          calc (2 : ℤ) = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (p - 1) := pow_le_pow_right₀ (by norm_num) hp2
        omega
      exact h2_le_P h2u
    intro h0
    apply hPhi_ne0
    exact (galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) a)).injective (by simpa [x] using h0)
  have hx_span0 : span {x} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hfin_x : FiniteMultiplicity P (span {x}) := hfin_K _ hx_span0
  set k_val := multiplicity P (span {x})
  obtain ⟨I_rem, hI_rem⟩ := pow_multiplicity_dvd P (span {x})
  have hP_ndvd_rem : ¬ P ∣ I_rem := by
    intro hPr
    have hpow : P ^ (k_val + 1) ∣ span {x} := by
      rw [hI_rem, pow_succ]; exact mul_dvd_mul_left _ hPr
    have hle : ((k_val + 1 : ℕ) : ℕ∞) ≤ emultiplicity P (span {x}) :=
      le_emultiplicity_of_pow_dvd hpow
    rw [hfin_x.emultiplicity_eq_multiplicity, Nat.cast_le] at hle
    omega
  have hmap_rem0 : emultiplicity 𝔇 (Ideal.map ι₀ I_rem) = 0 := by
    apply emultiplicity_eq_zero.mpr
    rw [Ideal.dvd_iff_le]
    intro hle
    apply hP_ndvd_rem
    rw [Ideal.dvd_iff_le]
    intro y hy
    rw [← h𝔇_comap, Ideal.mem_comap]
    exact hle (Ideal.mem_map_of_mem ι₀ hy)
  have hmap_x : span {ι₀ x} = Ideal.map ι₀ P ^ k_val * Ideal.map ι₀ I_rem := by
    rw [← Ideal.map_pow, ← Ideal.map_mul, ← hI_rem, Ideal.map_span, Set.image_singleton]
  have hmult_ι₀x : emultiplicity 𝔇 (span {ι₀ x}) = ((k_val * (ℓ - 1) : ℕ) : ℕ∞) := by
    rw [hmap_x, emultiplicity_mul h𝔇_prime, emultiplicity_pow h𝔇_prime, hmap_P_mult,
      hmap_rem0, add_zero, Nat.cast_mul]
  rw [hmult_ι₀x, Nat.cast_le] at hval_ι₀x
  have hle_nat : ∑ j ∈ Finset.range f, ((p - a) * ℓ ^ j) % p ≤ k_val := by
    rw [mul_comm k_val (ℓ - 1)] at hval_ι₀x
    exact Nat.le_of_mul_le_mul_left hval_ι₀x (by omega)
  rw [hfin_x.emultiplicity_eq_multiplicity, Nat.cast_le]
  exact hle_nat

/-- Stickelberger ideal factorization: `span {PhiPrime P} = ∏_{t=1}^{p-1} (σ_t⁻¹ • P)^(p - t)`. -/
theorem span_PhiPrime_eq_stickelbergerIdeal (hp5 : 5 ≤ p) (hp_odd : Odd p)
    {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPp : (p : 𝓞 K) ∉ P) (hP2 : (2 : 𝓞 K) ∉ P) :
    span {PhiPrime (p := p) P} = stickelbergerIdeal (p := p) (K := K) P := by
  classical
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  have : P.IsMaximal := hP.isMaximal hP0
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  have : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP0
  let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite (𝓞 K ⧸ P)
  set ℓ := ringChar (𝓞 K ⧸ P)
  obtain ⟨_, hℓ_prime, _⟩ := FiniteField.card (𝓞 K ⧸ P) ℓ
  have : Fact (Nat.Prime ℓ) := ⟨hℓ_prime⟩
  have hℓ_ne_p : ℓ ≠ p := ringChar_quot_ne_p hPp
  have hℓ_ndvd_p : ¬ ℓ ∣ p := fun h => hℓ_ne_p ((Nat.prime_dvd_prime_iff_eq hℓ_prime hp.out).mp h)
  have hℓ_cop_p : ℓ.Coprime p := hℓ_prime.coprime_iff_not_dvd.mpr hℓ_ndvd_p
  have hP_over_ℓ : P.LiesOver (span {(ℓ : ℤ)}) := by
    have : P.IsPrime := hP
    rw [Ideal.liesOver_iff]
    refine IsMaximal.eq_of_le (Int.ideal_span_isMaximal_of_prime ℓ)
      (Ideal.IsPrime.comap (algebraMap ℤ (𝓞 K))).ne_top ?_
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, algebraMap_int_eq, map_natCast]
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact ringChar.Nat.cast_ringChar
  have : P.IsPrime := hP
  have : P.LiesOver (span {(ℓ : ℤ)}) := hP_over_ℓ
  set f : ℕ := orderOf (ℓ : ZMod p)
  -- Helper: map of prime ideal by galRestrict is prime and nonzero with same absNorm
  have hmap_prime : ∀ σ : Gal(K/ℚ),
      let e := galRestrict ℤ ℚ K (𝓞 K) σ
      (Ideal.map e P).IsPrime ∧ Ideal.map e P ≠ ⊥ ∧ Ideal.absNorm (Ideal.map e P) = Ideal.absNorm P := by
    intro σ
    set e := galRestrict ℤ ℚ K (𝓞 K) σ
    have hpr : (Ideal.map e P).IsPrime := Ideal.map_isPrime_of_equiv e.toRingEquiv
    have hne0 : Ideal.map e P ≠ ⊥ := by
      intro hbot
      apply hP0
      rw [Submodule.eq_bot_iff]
      intro x hx
      apply e.injective
      rw [map_zero]
      exact (Submodule.eq_bot_iff _).mp hbot (e x) (Ideal.mem_map_of_mem e hx)
    have hnorm : Ideal.absNorm (Ideal.map e P) = Ideal.absNorm P := by
      rw [← card_quot_eq_absNorm hne0, ← card_quot_eq_absNorm hP0]
      exact Nat.card_congr (Ideal.quotientEquiv P (Ideal.map e P) e.toRingEquiv rfl).toEquiv.symm
    exact ⟨hpr, hne0, hnorm⟩
  -- Step 1: Divisibility stickelbergerIdeal P ∣ span {PhiPrime P}
  have hPhi_ne0 : PhiPrime (p := p) P ≠ 0 := by
    intro h0
    have hnorm := norm_embed_PhiPrime_sq hp5 hP hP0 hPp hP2 (Classical.arbitrary (K →+* ℂ))
    rw [h0, map_zero, map_zero, norm_zero, zero_pow two_ne_zero] at hnorm
    have hpos : 0 < Ideal.absNorm P := by
      rw [← card_quot_eq_absNorm hP0, Nat.card_eq_fintype_card]; exact Fintype.card_pos
    have hpow_pos : (0 : ℝ) < (Ideal.absNorm P : ℝ) ^ p := by positivity
    linarith
  have hPhi_span0 : span {PhiPrime (p := p) P} ≠ ⊥ := by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hstick_ne0 : stickelbergerIdeal (p := p) (K := K) P ≠ ⊥ := by
    unfold stickelbergerIdeal
    rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
    intro t _
    exact pow_ne_zero _ (hmap_prime _).2.1
  -- Compare emultiplicity at every prime ideal Q
  have hdvd_stick : stickelbergerIdeal (p := p) (K := K) P ∣ span {PhiPrime (p := p) P} := by
    -- Suffices to show count Q (nf stick) ≤ count Q (nf span{PhiPrime}) for every Q
    have hprod_stick := associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hstick_ne0)
    have hprod_Phi := associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hPhi_span0)
    rw [← hprod_stick, ← hprod_Phi]
    apply Multiset.prod_dvd_prod_of_le
    rw [Multiset.le_iff_count]
    intro Q
    by_cases hQ_mem : Q ∈ UniqueFactorizationMonoid.normalizedFactors (stickelbergerIdeal (p := p) (K := K) P)
    · have hQ_prime : Prime Q := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ_mem
      have hQ_isPrime : Q.IsPrime := Ideal.isPrime_of_prime hQ_prime
      have hQ_ne0 : Q ≠ ⊥ := hQ_prime.ne_zero
      -- Relate count Q (nf I) to emultiplicity Q I
      have hcount_eq : ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
          ((Multiset.count Q (UniqueFactorizationMonoid.normalizedFactors I) : ℕ) : ℕ∞) =
            emultiplicity Q I := by
        intro I hI0
        rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hQ_prime.irreducible hI0]
        simp [normalize_eq]
      rw [← Nat.cast_le (α := ℕ∞), hcount_eq _ hstick_ne0, hcount_eq _ hPhi_span0]
      -- Compute emultiplicity Q (stickelbergerIdeal P)
      have hQ_emult_stick : emultiplicity Q (stickelbergerIdeal (p := p) (K := K) P) =
          ((∑ t ∈ (Finset.Ico 1 p).filter (fun t =>
            Ideal.map (galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹) P = Q),
            (p - t) : ℕ) : ℕ∞) := by
        unfold stickelbergerIdeal
        have hprod_emult : ∀ (s : Finset ℕ) (g : ℕ → Ideal (𝓞 K)),
            emultiplicity Q (∏ t ∈ s, g t) = ∑ t ∈ s, emultiplicity Q (g t) := by
          intro s g
          induction s using Finset.induction_on with
          | empty =>
            rw [Finset.prod_empty, Finset.sum_empty,
              emultiplicity_of_one_right hQ_prime.not_isUnit]
          | @insert x s hx ih =>
            rw [Finset.prod_insert hx, Finset.sum_insert hx, emultiplicity_mul hQ_prime, ih]
        rw [hprod_emult]
        have hterm : ∀ t ∈ Finset.Ico 1 p,
            emultiplicity Q
              ((Ideal.map (galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹) P) ^ (p - t)) =
            if Ideal.map (galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹) P = Q
            then ((p - t : ℕ) : ℕ∞) else 0 := by
          intro t _
          rw [emultiplicity_pow hQ_prime]
          set Qt := Ideal.map (galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹) P
          split_ifs with heq
          · have hself : emultiplicity Q Q = 1 := by
              simpa using emultiplicity_pow_self_of_prime hQ_prime 1
            rw [heq, hself, mul_one]
          · have hQt_pr : Prime Qt := Ideal.prime_of_isPrime (hmap_prime _).2.1 (hmap_prime _).1
            have hndvd : ¬ Q ∣ Qt := by
              intro hdvd
              have hass := hQ_prime.irreducible.associated_of_dvd hQt_pr.irreducible hdvd
              exact heq (associated_iff_eq.mp hass).symm
            rw [emultiplicity_eq_zero.mpr hndvd, mul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Nat.cast_sum]
      rw [hQ_emult_stick]
      -- Since Q ∈ nf(stickelbergerIdeal P), Q = map (galOfNat a)⁻¹ P for some a ∈ Ico 1 p
      have hex_a : ∃ a ∈ Finset.Ico 1 p,
          Ideal.map (galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) a)⁻¹) P = Q := by
        by_contra hnone
        push Not at hnone
        have hfilt_empty : (Finset.Ico 1 p).filter (fun t =>
            Ideal.map (galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹) P = Q) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; exact hnone
        rw [hfilt_empty, Finset.sum_empty, Nat.cast_zero] at hQ_emult_stick
        have hc := hcount_eq _ hstick_ne0
        rw [hQ_emult_stick, Nat.cast_eq_zero] at hc
        exact absurd hc (Multiset.count_pos.mpr hQ_mem).ne'
      obtain ⟨a, ha_ico, ha_eq⟩ := hex_a
      rw [Finset.mem_Ico] at ha_ico
      -- Compute emultiplicity Q (span {PhiPrime P}) = emultiplicity P (span {galOfNat a (PhiPrime P)})
      have hQ_emult_Phi : emultiplicity Q (span {PhiPrime (p := p) P}) =
          emultiplicity P
            (span {(galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) a)) (PhiPrime (p := p) P)}) := by
        set e := galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) a)
        have he_Q : Ideal.map (e : 𝓞 K →+* 𝓞 K) Q = P := by
          have ha_eq' : Ideal.map ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) a)⁻¹) : 𝓞 K →+* 𝓞 K) P = Q :=
            ha_eq
          rw [← ha_eq', Ideal.map_map]
          have hcomp : (e : 𝓞 K →+* 𝓞 K).comp
              ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) a)⁻¹) : 𝓞 K →+* 𝓞 K) =
              RingHom.id _ :=
            RingHom.ext fun x => by
              change (galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) a))
                ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) a)⁻¹) x) = x
              rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]
          rw [hcomp, Ideal.map_id]
        have he_Phi : Ideal.map (e : 𝓞 K →+* 𝓞 K) (span {PhiPrime (p := p) P}) =
            span {e (PhiPrime (p := p) P)} := by
          rw [Ideal.map_span, Set.image_singleton]
          rfl
        have hiff_pow : ∀ n : ℕ, Q ^ n ∣ span {PhiPrime (p := p) P} ↔
            P ^ n ∣ span {e (PhiPrime (p := p) P)} := by
          intro n
          rw [Ideal.dvd_iff_le, Ideal.dvd_iff_le]
          have hrhs_eq : (span {e (PhiPrime (p := p) P)} ≤ P ^ n) =
              (Ideal.map (e : 𝓞 K →+* 𝓞 K) (span {PhiPrime (p := p) P}) ≤
                Ideal.map (e : 𝓞 K →+* 𝓞 K) (Q ^ n)) := by
            rw [he_Phi, Ideal.map_pow, he_Q]
          rw [hrhs_eq]
          constructor
          · exact Ideal.map_mono
          · intro hle
            have h1 := Ideal.map_mono (f := (e.symm : 𝓞 K →+* 𝓞 K)) hle
            have hcomp : (e.symm : 𝓞 K →+* 𝓞 K).comp (e : 𝓞 K →+* 𝓞 K) = RingHom.id _ :=
              RingHom.ext fun x => e.symm_apply_apply x
            rw [Ideal.map_map, Ideal.map_map, hcomp, Ideal.map_id, Ideal.map_id] at h1
            exact h1
        have hle_of_nat : ∀ u v : ℕ∞, (∀ n : ℕ, (n : ℕ∞) ≤ u → (n : ℕ∞) ≤ v) → u ≤ v := by
          intro u v h
          cases u with
          | top =>
            cases v with
            | top => exact le_rfl
            | coe m =>
              have := h (m + 1) le_top
              rw [Nat.cast_le] at this; omega
          | coe m => exact h m le_rfl
        apply le_antisymm
        · apply hle_of_nat
          intro n hn
          rw [← pow_dvd_iff_le_emultiplicity] at hn ⊢
          exact (hiff_pow n).mp hn
        · apply hle_of_nat
          intro n hn
          rw [← pow_dvd_iff_le_emultiplicity] at hn ⊢
          exact (hiff_pow n).mpr hn
      rw [hQ_emult_Phi]
      -- Helper: pointwise Galois action σ • I equals Ideal.map (galRestrict σ) I
      have hsmul_ideal : ∀ (σ : Gal(K/ℚ)) (I : Ideal (𝓞 K)),
          σ • I = Ideal.map ((galRestrict ℤ ℚ K (𝓞 K) σ) : 𝓞 K →+* 𝓞 K) I := by
        intro σ I
        rw [Ideal.pointwise_smul_def]
        congr 1
        exact RingHom.ext fun x => FaithfulSMul.algebraMap_injective (𝓞 K) K (by
          change algebraMap (𝓞 K) K (σ • x) = algebraMap (𝓞 K) K ((galRestrict ℤ ℚ K (𝓞 K) σ) x)
          rw [algebraMap_galRestrict_apply]
          rfl)
      -- Identify the filtered sum using galEquivZMod_stabilizer!
      have hsum_eq : ∑ t ∈ (Finset.Ico 1 p).filter (fun t =>
            Ideal.map (galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹) P = Q), (p - t) =
          ∑ j ∈ Finset.range f, ((p - a) * ℓ ^ j) % p := by
        symm
        refine Finset.sum_bij (fun j _ => (a * ℓ ^ j) % p) ?_ ?_ ?_ ?_
        · intro j hj
          have hjf : j < f := Finset.mem_range.mp hj
          set t := (a * ℓ ^ j) % p
          have ht_pos : 1 ≤ t := by
            by_contra h0
            have ht0 : t = 0 := by omega
            have hdvd : p ∣ a * ℓ ^ j := Nat.dvd_of_mod_eq_zero ht0
            rcases hp.out.dvd_mul.mp hdvd with hpa | hpℓ
            · exact Nat.not_dvd_of_pos_of_lt (by omega) ha_ico.2 hpa
            · exact hℓ_ne_p ((Nat.prime_dvd_prime_iff_eq hp.out hℓ_prime).mp (hp.out.dvd_of_dvd_pow hpℓ)).symm
          have ht_lt : t < p := Nat.mod_lt _ hp.out.pos
          rw [Finset.mem_filter, Finset.mem_Ico]
          refine ⟨⟨ht_pos, ht_lt⟩, ?_⟩
          rw [← ha_eq]
          have hcop_t : t.Coprime p :=
            (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) ht_lt)).symm
          have hcop_a : a.Coprime p :=
            (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) ha_ico.2)).symm
          have hgal_a := galEquivZMod_galOfNat (p := p) (K := K) hcop_a
          have hgal_t := galEquivZMod_galOfNat (p := p) (K := K) hcop_t
          have hstab_eq := IsCyclotomicExtension.Rat.galEquivZMod_stabilizer p K ℓ P hℓ_cop_p
          have hprod_in_zpow : IsCyclotomicExtension.Rat.galEquivZMod p K
              (galOfNat (p := p) (K := K) a * (galOfNat (p := p) (K := K) t)⁻¹) ∈
              Subgroup.zpowers (ZMod.unitOfCoprime ℓ hℓ_cop_p) := by
            refine ⟨-(j : ℤ), ?_⟩
            rw [map_mul, map_inv, hgal_a, hgal_t]
            apply Units.ext
            simp only [Units.val_mul, ZMod.coe_unitOfCoprime]
            have hinv_eq : (ZMod.unitOfCoprime ℓ hℓ_cop_p ^ (-(j : ℤ)) : (ZMod p)ˣ).val *
                (ZMod.unitOfCoprime t hcop_t : (ZMod p)ˣ).val = (a : ZMod p) := by
              rw [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
                ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]
              have ht_zmod : (t : ZMod p) = (a : ZMod p) * (ℓ : ZMod p) ^ j := by
                simp only [t, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_mod]
              rw [ht_zmod, mul_comm (a : ZMod p), ← mul_assoc, inv_mul_cancel₀, one_mul]
              exact pow_ne_zero j (by
                intro h0
                exact hℓ_ne_p ((Nat.prime_dvd_prime_iff_eq hp.out hℓ_prime).mp
                  ((ZMod.natCast_eq_zero_iff ℓ p).mp h0)).symm)
            have hmul_cancel : ((ZMod.unitOfCoprime t hcop_t)⁻¹ : (ZMod p)ˣ).val *
                (ZMod.unitOfCoprime t hcop_t : (ZMod p)ˣ).val = 1 := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
            calc (ZMod.unitOfCoprime ℓ hℓ_cop_p ^ (-(j : ℤ)) : (ZMod p)ˣ).val
                = (ZMod.unitOfCoprime ℓ hℓ_cop_p ^ (-(j : ℤ)) : (ZMod p)ˣ).val *
                    ((ZMod.unitOfCoprime t hcop_t : (ZMod p)ˣ).val *
                      ((ZMod.unitOfCoprime t hcop_t)⁻¹ : (ZMod p)ˣ).val) := by
                    rw [mul_comm ((ZMod.unitOfCoprime t hcop_t : (ZMod p)ˣ).val), hmul_cancel, mul_one]
              _ = (a : ZMod p) * ((ZMod.unitOfCoprime t hcop_t)⁻¹ : (ZMod p)ˣ).val := by
                    rw [← mul_assoc, hinv_eq]
          have hmem_stab : galOfNat (p := p) (K := K) a * (galOfNat (p := p) (K := K) t)⁻¹ ∈
              MulAction.stabilizer Gal(K/ℚ) P := by
            rw [← hstab_eq] at hprod_in_zpow
            rcases hprod_in_zpow with ⟨σ, hσ, hσ_eq⟩
            exact (IsCyclotomicExtension.Rat.galEquivZMod p K).injective hσ_eq ▸ hσ
          have hstab_map : Ideal.map ((galRestrict ℤ ℚ K (𝓞 K)
              (galOfNat (p := p) (K := K) a * (galOfNat (p := p) (K := K) t)⁻¹)) : 𝓞 K →+* 𝓞 K) P = P := by
            rw [← hsmul_ideal]; exact hmem_stab
          have happly := congrArg (Ideal.map ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) a)⁻¹) : 𝓞 K →+* 𝓞 K)) hstab_map
          rw [Ideal.map_map] at happly
          have hcomp : ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) a)⁻¹) : 𝓞 K →+* 𝓞 K).comp
              ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) a * (galOfNat (p := p) (K := K) t)⁻¹)) :
                𝓞 K →+* 𝓞 K) =
              ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹) : 𝓞 K →+* 𝓞 K) :=
            RingHom.ext fun x => by
              change (galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) a)⁻¹)
                ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) a * (galOfNat (p := p) (K := K) t)⁻¹)) x) = _
              rw [← AlgEquiv.mul_apply, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul]
              rfl
          rwa [hcomp] at happly
        · intro j₁ hj₁ j₂ hj₂ heq
          rw [Finset.mem_range] at hj₁ hj₂
          have hzmod : (a : ZMod p) * (ℓ : ZMod p) ^ j₁ = (a : ZMod p) * (ℓ : ZMod p) ^ j₂ := by
            have := congrArg (Nat.cast (R := ZMod p)) heq
            simpa [ZMod.natCast_mod] using this
          have ha_ne0 : (a : ZMod p) ≠ 0 := by
            intro h0
            exact Nat.not_dvd_of_pos_of_lt (by omega) ha_ico.2 ((ZMod.natCast_eq_zero_iff a p).mp h0)
          have hpow_eq : (ℓ : ZMod p) ^ j₁ = (ℓ : ZMod p) ^ j₂ := mul_left_cancel₀ ha_ne0 hzmod
          have hfin : IsOfFinOrder (ℓ : ZMod p) := isOfFinOrder_zmod_of_coprime hℓ_cop_p
          have hmod : j₁ % f = j₂ % f := (hfin.pow_eq_pow_iff_modEq).mp hpow_eq
          exact Eq.trans (Nat.mod_eq_of_lt hj₁).symm (Eq.trans hmod (Nat.mod_eq_of_lt hj₂))
        · intro t ht
          rw [Finset.mem_filter, Finset.mem_Ico] at ht
          obtain ⟨⟨ht1, htp⟩, ht_eq⟩ := ht
          have hcop_t : t.Coprime p :=
            (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) htp)).symm
          have hcop_a : a.Coprime p :=
            (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) ha_ico.2)).symm
          have hmem_stab : galOfNat (p := p) (K := K) t * (galOfNat (p := p) (K := K) a)⁻¹ ∈
              MulAction.stabilizer Gal(K/ℚ) P := by
            rw [MulAction.mem_stabilizer_iff, hsmul_ideal]
            have h1 : Ideal.map ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) a)⁻¹) : 𝓞 K →+* 𝓞 K) P =
                Ideal.map ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹) : 𝓞 K →+* 𝓞 K) P :=
              ha_eq.trans ht_eq.symm
            have h2 := congrArg (Ideal.map ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)) : 𝓞 K →+* 𝓞 K)) h1
            rw [Ideal.map_map, Ideal.map_map] at h2
            have hcomp1 : ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)) : 𝓞 K →+* 𝓞 K).comp
                ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) a)⁻¹) : 𝓞 K →+* 𝓞 K) =
                ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t * (galOfNat (p := p) (K := K) a)⁻¹)) :
                  𝓞 K →+* 𝓞 K) :=
              RingHom.ext fun x => by
                change (galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t))
                  ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) a)⁻¹) x) = _
                rw [← AlgEquiv.mul_apply, ← map_mul]
                rfl
            have hcomp2 : ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)) : 𝓞 K →+* 𝓞 K).comp
                ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹) : 𝓞 K →+* 𝓞 K) =
                RingHom.id _ :=
              RingHom.ext fun x => by
                change (galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t))
                  ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹) x) = x
                rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]
            rwa [hcomp1, hcomp2, Ideal.map_id] at h2
          have hstab_eq := IsCyclotomicExtension.Rat.galEquivZMod_stabilizer p K ℓ P hℓ_cop_p
          have hin : IsCyclotomicExtension.Rat.galEquivZMod p K
              (galOfNat (p := p) (K := K) t * (galOfNat (p := p) (K := K) a)⁻¹) ∈
              Subgroup.zpowers (ZMod.unitOfCoprime ℓ hℓ_cop_p) := by
            rw [← hstab_eq]
            exact ⟨_, hmem_stab, rfl⟩
          obtain ⟨k, hk⟩ := hin
          dsimp only at hk
          have hf_pos : 0 < f := orderOf_pos_iff.mpr (isOfFinOrder_zmod_of_coprime hℓ_cop_p)
          set j := (k % (f : ℤ)).toNat
          have hj_lt : j < f := by
            have h1 := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hf_pos.ne')
            have h2 := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hf_pos)
            omega
          refine ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
          have hord_u : orderOf (ZMod.unitOfCoprime ℓ hℓ_cop_p) = f := by
            rw [← orderOf_injective _ Units.coeHom_injective]; simp [f]
          have hzpow_eq : (ZMod.unitOfCoprime ℓ hℓ_cop_p) ^ k = (ZMod.unitOfCoprime ℓ hℓ_cop_p) ^ j := by
            rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, hord_u]
            have h1 := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hf_pos.ne')
            have hj_int : (j : ℤ) = k % (f : ℤ) := Int.toNat_of_nonneg h1
            rw [hj_int]
            exact (Int.mod_modEq k (f : ℤ)).symm
          have hgal_a := galEquivZMod_galOfNat (p := p) (K := K) hcop_a
          have hgal_t := galEquivZMod_galOfNat (p := p) (K := K) hcop_t
          rw [hzpow_eq, map_mul, map_inv, hgal_t, hgal_a] at hk
          have hval_hk := congrArg Units.val hk
          simp only [Units.val_pow_eq_pow_val, Units.val_mul, ZMod.coe_unitOfCoprime] at hval_hk
          have ht_zmod : (t : ZMod p) = (a : ZMod p) * (ℓ : ZMod p) ^ j := by
            have hmul := congrArg (· * (a : ZMod p)) hval_hk
            simp only [mul_assoc] at hmul
            have hinv : ((ZMod.unitOfCoprime a hcop_a)⁻¹ : (ZMod p)ˣ).val * (a : ZMod p) = 1 := by
              have : (a : ZMod p) = (ZMod.unitOfCoprime a hcop_a).val := by simp
              rw [this, ← Units.val_mul, inv_mul_cancel, Units.val_one]
            rw [hinv, mul_one, mul_comm] at hmul
            exact hmul.symm
          have hmod_nat : (a * ℓ ^ j) % p = t := by
            have h1 : (((a * ℓ ^ j) % p : ℕ) : ZMod p) = (t : ZMod p) := by
              rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ht_zmod]
            have h2 : ((a * ℓ ^ j) % p) % p = t % p := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
            exact Eq.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ hp.out.pos)).symm
              (Eq.trans h2 (Nat.mod_eq_of_lt htp))
          exact hmod_nat
        · intro j _
          set t := (a * ℓ ^ j) % p
          have ht_pos : 1 ≤ t := by
            by_contra h0
            have ht0 : t = 0 := by omega
            have hdvd : p ∣ a * ℓ ^ j := Nat.dvd_of_mod_eq_zero ht0
            rcases hp.out.dvd_mul.mp hdvd with hpa | hpℓ
            · exact Nat.not_dvd_of_pos_of_lt (by omega) ha_ico.2 hpa
            · exact hℓ_ne_p ((Nat.prime_dvd_prime_iff_eq hp.out hℓ_prime).mp (hp.out.dvd_of_dvd_pow hpℓ)).symm
          have ht_lt : t < p := Nat.mod_lt _ hp.out.pos
          have hzmod : ((p - t : ℕ) : ZMod p) = (((p - a) * ℓ ^ j % p : ℕ) : ZMod p) := by
            rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub ht_lt.le,
              Nat.cast_sub ha_ico.2.le, ZMod.natCast_self, zero_sub, zero_sub]
            have ht_eq : (t : ZMod p) = (a : ZMod p) * (ℓ : ZMod p) ^ j := by
              simp only [t, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow]
            rw [ht_eq]; ring
          have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hzmod
          exact ((Nat.mod_eq_of_lt (by omega : p - t < p)).symm.trans
            (hmod.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ hp.out.pos)))).symm
      rw [hsum_eq]
      exact emultiplicity_gal_PhiPrime_ge hp_odd hP hP0 hPp hP2 ha_ico.1 ha_ico.2
    · rw [Multiset.count_eq_zero_of_notMem hQ_mem]; exact Nat.zero_le _
  -- Step 2: Norm equality Ideal.absNorm (span {PhiPrime P}) = Ideal.absNorm (stickelbergerIdeal P)
  have hnorm_stick : Ideal.absNorm (stickelbergerIdeal (p := p) (K := K) P) =
      Ideal.absNorm P ^ (p * (p - 1) / 2) := by
    unfold stickelbergerIdeal
    rw [map_prod]
    have hterm : ∀ t ∈ Finset.Ico 1 p,
        Ideal.absNorm ((Ideal.map (galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹) P) ^ (p - t)) =
          Ideal.absNorm P ^ (p - t) := by
      intro t _
      rw [map_pow, (hmap_prime _).2.2]
    rw [Finset.prod_congr rfl hterm, Finset.prod_pow_eq_pow_sum]
    congr 1
    have hsum_t : ∑ t ∈ Finset.Ico 1 p, (p - t) = p * (p - 1) / 2 := by
      have h1 : ∑ t ∈ Finset.Ico 1 p, (p - t) = ∑ k ∈ Finset.range p, k := by
        have hp_succ : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.one_le).symm
        conv_rhs => rw [hp_succ, Finset.sum_range_succ']
        simp only [add_zero]
        symm
        refine Finset.sum_bij (fun k _ => p - 1 - k) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_range] at hk
          rw [Finset.mem_Ico]; omega
        · intro k₁ hk₁ k₂ hk₂ heq
          rw [Finset.mem_range] at hk₁ hk₂; omega
        · intro t ht
          rw [Finset.mem_Ico] at ht
          refine ⟨p - 1 - t, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k hk
          rw [Finset.mem_range] at hk; omega
      rw [h1, Finset.sum_range_id]
    exact hsum_t
  have hnorm_Phi : Ideal.absNorm (span {PhiPrime (p := p) P}) =
      Ideal.absNorm P ^ (p * (p - 1) / 2) := by
    have hsq_real : (Ideal.absNorm (span {PhiPrime (p := p) P}) : ℝ) ^ 2 =
        ((Ideal.absNorm P ^ (p * (p - 1) / 2) : ℕ) : ℝ) ^ 2 := by
      rw [Ideal.absNorm_span_singleton]
      have hnorm_emb : (Algebra.norm ℤ (PhiPrime (p := p) P) : ℂ) =
          ∏ φ : K →+* ℂ, φ (algebraMap (𝓞 K) K (PhiPrime (p := p) P)) := by
        have h1 : (Algebra.norm ℤ (PhiPrime (p := p) P) : ℚ) =
            Algebra.norm ℚ (algebraMap (𝓞 K) K (PhiPrime (p := p) P)) :=
          Algebra.coe_norm_int (K := K) (PhiPrime (p := p) P)
        have h2 : (Algebra.norm ℤ (PhiPrime (p := p) P) : ℂ) =
            algebraMap ℚ ℂ (Algebra.norm ℚ (algebraMap (𝓞 K) K (PhiPrime (p := p) P))) := by
          rw [← h1]; simp
        rw [h2, Algebra.norm_eq_prod_embeddings ℚ ℂ (algebraMap (𝓞 K) K (PhiPrime (p := p) P))]
        exact Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ).symm _ _ (fun _ => rfl)
      have habs : ((Algebra.norm ℤ (PhiPrime (p := p) P)).natAbs : ℝ) =
          ∏ φ : K →+* ℂ, ‖φ (algebraMap (𝓞 K) K (PhiPrime (p := p) P))‖ := by
        have h1 : ((Algebra.norm ℤ (PhiPrime (p := p) P)).natAbs : ℝ) =
            ‖(Algebra.norm ℤ (PhiPrime (p := p) P) : ℂ)‖ := by
          rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
          simp
        rw [h1, hnorm_emb, norm_prod]
      rw [habs, ← Finset.prod_pow]
      have hterm : ∀ φ : K →+* ℂ,
          ‖φ (algebraMap (𝓞 K) K (PhiPrime (p := p) P))‖ ^ 2 = (Ideal.absNorm P : ℝ) ^ p :=
        fun φ => norm_embed_PhiPrime_sq hp5 hP hP0 hPp hP2 φ
      rw [Finset.prod_congr rfl (fun φ _ => hterm φ), Finset.prod_const, Finset.card_univ,
        NumberField.Embeddings.card K ℂ, IsCyclotomicExtension.Rat.finrank p K,
        Nat.totient_prime hp.out, ← pow_mul, Nat.cast_pow, ← pow_mul]
      congr 1
      have heven : 2 ∣ p - 1 := by
        obtain ⟨k, hk⟩ := hp_odd; exact ⟨k, by omega⟩
      have : p * (p - 1) / 2 * 2 = p * (p - 1) :=
        Nat.div_mul_cancel (dvd_mul_of_dvd_right heven p)
      exact this.symm
    have hreal : (Ideal.absNorm (span {PhiPrime (p := p) P}) : ℝ) =
        ((Ideal.absNorm P ^ (p * (p - 1) / 2) : ℕ) : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Ideal.absNorm (span {PhiPrime (p := p) P})),
        Nat.cast_nonneg (α := ℝ) (Ideal.absNorm P ^ (p * (p - 1) / 2))]
    exact_mod_cast hreal
  -- Step 3: Divisibility + equal absNorm implies equality of ideals
  obtain ⟨J, hJ⟩ := hdvd_stick
  have hnorm_J : Ideal.absNorm J = 1 := by
    have h1 := congrArg Ideal.absNorm hJ
    rw [map_mul, hnorm_Phi, hnorm_stick] at h1
    have hpos : 0 < Ideal.absNorm P ^ (p * (p - 1) / 2) := by
      have hP_pos : 0 < Ideal.absNorm P := by
        rw [← card_quot_eq_absNorm hP0, Nat.card_eq_fintype_card]; exact Fintype.card_pos
      exact pow_pos hP_pos _
    have h2 : Ideal.absNorm P ^ (p * (p - 1) / 2) * 1 =
        Ideal.absNorm P ^ (p * (p - 1) / 2) * Ideal.absNorm J := by simpa using h1
    exact (Nat.mul_left_cancel hpos h2).symm
  have hJ_top : J = ⊤ := Ideal.absNorm_eq_one_iff.mp hnorm_J
  rw [hJ, hJ_top, Ideal.mul_top]

end StickelbergerMain

end Wieferich1909

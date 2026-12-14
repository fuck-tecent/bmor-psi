import Mathlib
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanCutoffGap.Helpers
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanCutoffGap.Inner

namespace AlpogeAquilaRightGap

open AlpogeAquilaCutoffGap

/-! ### Part 1: Prime-power splitting, Moebius cancellation, and coprime divisor factoring -/

lemma pow_dvd_iff_le_fact {p e l : ℕ} (hp : p.Prime) (hl : l ≠ 0) :
    p ^ e ∣ l ↔ e ≤ l.factorization p := by
  have hpe : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  rw [← Nat.factorization_le_iff_dvd hpe hl]
  constructor
  · intro h
    have hp' := h p
    rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization, Finsupp.single_eq_same,
        smul_eq_mul, mul_one] at hp'
    exact hp'
  · intro h q
    rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization, Finsupp.single_apply]
    by_cases hqp : p = q
    · subst hqp
      simp [h]
    · simp [hqp]

lemma splitM1_eq_prod_not_pow_dvd {m l : ℕ} (hl : l ≠ 0) :
    splitM1 m l =
      ∏ p ∈ m.primeFactors.filter (fun p => ¬ p ^ m.factorization p ∣ l),
        p ^ m.factorization p := by
  unfold splitM1
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hp, hnot⟩
    refine ⟨hp, ?_⟩
    rw [pow_dvd_iff_le_fact (Nat.prime_of_mem_primeFactors hp) hl]
    exact hnot
  · rintro ⟨hp, hnot⟩
    refine ⟨hp, ?_⟩
    rwa [← pow_dvd_iff_le_fact (Nat.prime_of_mem_primeFactors hp) hl]

lemma coprime_factorization_eq_zero_or_zero {a b : ℕ} (hcop : a.Coprime b) (q : ℕ) :
    a.factorization q = 0 ∨ b.factorization q = 0 := by
  by_contra h
  push_neg at h
  have hqa : q ∈ a.primeFactors := by
    have hsupp : q ∈ a.factorization.support := Finsupp.mem_support_iff.mpr h.1
    simpa [Nat.support_factorization] using hsupp
  have hqb : q ∈ b.primeFactors := by
    have hsupp : q ∈ b.factorization.support := Finsupp.mem_support_iff.mpr h.2
    simpa [Nat.support_factorization] using hsupp
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqa
  have hdvd : q ∣ a.gcd b :=
    Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqa) (Nat.dvd_of_mem_primeFactors hqb)
  rw [hcop.gcd_eq_one] at hdvd
  exact hqp.not_dvd_one hdvd

lemma splitM1_ne_zero {m : ℕ} (hm : m ≠ 0) (l : ℕ) : splitM1 m l ≠ 0 := by
  intro h0
  have := splitM1_mul_splitM2 hm l
  rw [h0, zero_mul] at this
  exact hm this.symm

lemma splitM2_ne_zero {m : ℕ} (hm : m ≠ 0) (l : ℕ) : splitM2 m l ≠ 0 := by
  intro h0
  have := splitM1_mul_splitM2 hm l
  rw [h0, mul_zero] at this
  exact hm this.symm

lemma factorization_splitM1 (m l q : ℕ) :
    (splitM1 m l).factorization q =
      if q ∈ m.primeFactors ∧ ¬ m.factorization q ≤ l.factorization q
      then m.factorization q else 0 := by
  unfold splitM1
  rw [factorization_prod_prime_pow _ (fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)]
  simp only [Finset.mem_filter]

lemma splitM1_self_of_dvd_lcm {m k l : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0) :
    splitM1 (splitM1 m l) (k.gcd l) = splitM1 m l := by
  have hm1 : splitM1 m l ≠ 0 := splitM1_ne_zero hm l
  apply Nat.eq_of_factorization_eq (splitM1_ne_zero hm1 (k.gcd l)) hm1
  intro q
  rw [factorization_splitM1, factorization_splitM1]
  by_cases hcond : q ∈ m.primeFactors ∧ ¬ m.factorization q ≤ l.factorization q
  · rw [if_pos hcond]
    have hq_in : q ∈ (splitM1 m l).primeFactors := by
      have hpos : (splitM1 m l).factorization q ≠ 0 := by
        rw [factorization_splitM1, if_pos hcond]
        have hmem := Nat.mem_primeFactors.mp hcond.1
        exact ne_of_gt (Nat.Prime.factorization_pos_of_dvd hmem.1 hm hmem.2.1)
      have hsupp : q ∈ (splitM1 m l).factorization.support := Finsupp.mem_support_iff.mpr hpos
      simpa [Nat.support_factorization] using hsupp
    have hnot : ¬ m.factorization q ≤ (k.gcd l).factorization q := by
      rw [Nat.factorization_gcd hk hl, Finsupp.inf_apply]
      intro hle
      exact hcond.2 (le_trans hle (min_le_right _ _))
    rw [if_pos ⟨hq_in, hnot⟩]
  · rw [if_neg hcond]
    have hzero : (splitM1 m l).factorization q = 0 := by
      rw [factorization_splitM1, if_neg hcond]
    simp [hzero]

lemma splitM1_mul_eq_left {m₁ m₂ k l : ℕ}
    (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0)
    (hcop : m₁.Coprime m₂) (hm1k : m₁ ∣ k) (hm2l : m₂ ∣ l)
    (hself : splitM1 m₁ (k.gcd l) = m₁) :
    splitM1 (m₁ * m₂) l = m₁ := by
  have hmul : m₁ * m₂ ≠ 0 := mul_ne_zero hm₁ hm₂
  apply Nat.eq_of_factorization_eq (splitM1_ne_zero hmul l) hm₁
  intro q
  rw [factorization_splitM1]
  have hfac_mul : (m₁ * m₂).factorization q = m₁.factorization q + m₂.factorization q := by
    rw [Nat.factorization_mul hm₁ hm₂, Finsupp.add_apply]
  rcases coprime_factorization_eq_zero_or_zero hcop q with h1z | h2z
  · have hle : (m₁ * m₂).factorization q ≤ l.factorization q := by
      rw [hfac_mul, h1z, zero_add]
      exact (Nat.factorization_le_iff_dvd hm₂ hl).mpr hm2l q
    rw [if_neg (fun h => h.2 hle), h1z]
  · by_cases h1z : m₁.factorization q = 0
    · have hle : (m₁ * m₂).factorization q ≤ l.factorization q := by
        rw [hfac_mul, h1z, h2z]
        exact Nat.zero_le _
      rw [if_neg (fun h => h.2 hle), h1z]
    · have hfm : (m₁ * m₂).factorization q = m₁.factorization q := by
        rw [hfac_mul, h2z, add_zero]
      have hq_m1 : q ∈ m₁.primeFactors := by
        have hsupp : q ∈ m₁.factorization.support := Finsupp.mem_support_iff.mpr h1z
        simpa [Nat.support_factorization] using hsupp
      have hq_mul : q ∈ (m₁ * m₂).primeFactors := by
        have hsupp : q ∈ (m₁ * m₂).factorization.support :=
          Finsupp.mem_support_iff.mpr (by rw [hfm]; exact h1z)
        simpa [Nat.support_factorization] using hsupp
      have hnot_g : ¬ m₁.factorization q ≤ (k.gcd l).factorization q := by
        intro hle
        have heq := congr_arg (fun n => n.factorization q) hself
        rw [factorization_splitM1, if_neg (fun h => h.2 hle)] at heq
        exact h1z heq.symm
      have hle_k : m₁.factorization q ≤ k.factorization q :=
        (Nat.factorization_le_iff_dvd hm₁ hk).mpr hm1k q
      have hnot_l : ¬ (m₁ * m₂).factorization q ≤ l.factorization q := by
        rw [hfm]
        intro hle_l
        apply hnot_g
        rw [Nat.factorization_gcd hk hl, Finsupp.inf_apply]
        exact le_min hle_k hle_l
      rw [if_pos ⟨hq_mul, hnot_l⟩, hfm]

lemma splitM1_mul_eq_right {m₁ m₂ k l : ℕ}
    (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0)
    (hcop : m₁.Coprime m₂) (hm1k : m₁ ∣ k) (hm2l : m₂ ∣ l) :
    splitM1 (m₁ * m₂) k = splitM1 m₂ (k.gcd l) := by
  have hmul : m₁ * m₂ ≠ 0 := mul_ne_zero hm₁ hm₂
  apply Nat.eq_of_factorization_eq (splitM1_ne_zero hmul k) (splitM1_ne_zero hm₂ (k.gcd l))
  intro q
  rw [factorization_splitM1, factorization_splitM1]
  have hfac_mul : (m₁ * m₂).factorization q = m₁.factorization q + m₂.factorization q := by
    rw [Nat.factorization_mul hm₁ hm₂, Finsupp.add_apply]
  rcases coprime_factorization_eq_zero_or_zero hcop q with h1z | h2z
  · have hfm : (m₁ * m₂).factorization q = m₂.factorization q := by
      rw [hfac_mul, h1z, zero_add]
    by_cases h2z' : m₂.factorization q = 0
    · have hle1 : (m₁ * m₂).factorization q ≤ k.factorization q := by
        rw [hfm, h2z']; exact Nat.zero_le _
      have hle2 : m₂.factorization q ≤ (k.gcd l).factorization q := by
        rw [h2z']; exact Nat.zero_le _
      rw [if_neg (fun h => h.2 hle1), if_neg (fun h => h.2 hle2)]
    · have hq_m2 : q ∈ m₂.primeFactors := by
        have hsupp : q ∈ m₂.factorization.support := Finsupp.mem_support_iff.mpr h2z'
        simpa [Nat.support_factorization] using hsupp
      have hq_mul : q ∈ (m₁ * m₂).primeFactors := by
        have hsupp : q ∈ (m₁ * m₂).factorization.support :=
          Finsupp.mem_support_iff.mpr (by rw [hfm]; exact h2z')
        simpa [Nat.support_factorization] using hsupp
      have hle_l : m₂.factorization q ≤ l.factorization q :=
        (Nat.factorization_le_iff_dvd hm₂ hl).mpr hm2l q
      have hiff : m₂.factorization q ≤ k.factorization q ↔
          m₂.factorization q ≤ (k.gcd l).factorization q := by
        rw [Nat.factorization_gcd hk hl, Finsupp.inf_apply, le_min_iff]
        exact ⟨fun h => ⟨h, hle_l⟩, fun h => h.1⟩
      by_cases hle : m₂.factorization q ≤ k.factorization q
      · rw [if_neg (fun h => h.2 (by rw [hfm]; exact hle)),
            if_neg (fun h => h.2 (hiff.mp hle))]
      · rw [if_pos ⟨hq_mul, by rw [hfm]; exact hle⟩,
            if_pos ⟨hq_m2, fun h => hle (hiff.mpr h)⟩, hfm]
  · have hle1 : (m₁ * m₂).factorization q ≤ k.factorization q := by
      rw [hfac_mul, h2z, add_zero]
      exact (Nat.factorization_le_iff_dvd hm₁ hk).mpr hm1k q
    have hle2 : m₂.factorization q ≤ (k.gcd l).factorization q := by
      rw [h2z]; exact Nat.zero_le _
    rw [if_neg (fun h => h.2 hle1), if_neg (fun h => h.2 hle2)]

lemma lcm_le_mul_of_splitM1_le {m₂ g B₁ G : ℕ}
    (hm₂ : 1 ≤ m₂) (hg : 1 ≤ g) (hgG : g ≤ G) (hsp : splitM1 m₂ g ≤ B₁) :
    m₂.lcm g ≤ B₁ * G := by
  have hm20 : m₂ ≠ 0 := by omega
  have hg0 : g ≠ 0 := by omega
  have hmul : splitM1 m₂ g * splitM2 m₂ g = m₂ := splitM1_mul_splitM2 hm20 g
  have hsp1_pos : 1 ≤ splitM1 m₂ g := Nat.pos_of_ne_zero (splitM1_ne_zero hm20 g)
  have hsp2_dvd : splitM2 m₂ g ∣ g := splitM2_dvd hm20 hg0
  have hm2_dvd : m₂ ∣ splitM1 m₂ g * g := by
    conv_lhs => rw [← hmul]
    exact Nat.mul_dvd_mul_left (splitM1 m₂ g) hsp2_dvd
  have hlcm_dvd : m₂.lcm g ∣ splitM1 m₂ g * g :=
    Nat.lcm_dvd hm2_dvd (dvd_mul_left g (splitM1 m₂ g))
  have hle : m₂.lcm g ≤ splitM1 m₂ g * g :=
    Nat.le_of_dvd (Nat.mul_pos hsp1_pos hg) hlcm_dvd
  exact le_trans hle (Nat.mul_le_mul hsp hgG)

lemma sum_moebius_div_eq_zero {m : ℕ} (hm : 2 ≤ m) :
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius (m / d) : ℝ) = 0 := by
  have hm0 : m ≠ 0 := by omega
  have hbij : ∑ d ∈ m.divisors, (ArithmeticFunction.moebius (m / d) : ℝ) =
      ∑ e ∈ m.divisors, (ArithmeticFunction.moebius e : ℝ) := by
    refine Finset.sum_bij (fun d _ => m / d) ?_ ?_ ?_ ?_
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hm0⟩
    · intro d₁ hd₁ d₂ hd₂ h
      have h1 : d₁ * (m / d₁) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)
      have h2 : d₂ * (m / d₂) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂)
      have hpos : 0 < m / d₁ := Nat.div_pos (Nat.le_of_dvd (by omega)
        (Nat.dvd_of_mem_divisors hd₁)) (Nat.pos_of_mem_divisors hd₁)
      rw [h] at h1
      exact Nat.eq_of_mul_eq_mul_right (by rw [← h]; exact hpos) (h1.trans h2.symm)
    · intro e he
      refine ⟨m / e, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors he), hm0⟩, ?_⟩
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors he) hm0
    · intro _ _; rfl
  rw [hbij]
  have hcoe : (∑ e ∈ m.divisors, (ArithmeticFunction.moebius e : ℤ)) = 0 := by
    have h := ArithmeticFunction.moebius_mul_coe_zeta
    have happly := congr_arg (fun f => f m) h
    simp only [ArithmeticFunction.coe_mul, ArithmeticFunction.mul_apply,
      ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
      ArithmeticFunction.one_apply] at happly
    have hsum : ∑ x ∈ m.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * (if x.2 = 0 then (0 : ℤ) else 1) =
        ∑ e ∈ m.divisors, ArithmeticFunction.moebius e := by
      rw [Nat.sum_divisorsAntidiagonal (f := fun a b =>
        ArithmeticFunction.moebius a * (if b = 0 then (0 : ℤ) else 1))]
      refine Finset.sum_congr rfl ?_
      intro e he
      have hpos : m / e ≠ 0 := by
        have := Nat.div_pos (Nat.le_of_dvd (by omega)
          (Nat.dvd_of_mem_divisors he)) (Nat.pos_of_mem_divisors he)
        omega
      simp [hpos]
    rw [← hsum]
    have hm1 : m ≠ 1 := by omega
    simpa [hm1] using happly
  exact_mod_cast hcoe

lemma gcd_mul_gcd_eq_of_dvd_mul_coprime {d m₁ m₂ : ℕ}
    (hd : d ≠ 0) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hcop : m₁.Coprime m₂) (hdvd : d ∣ m₁ * m₂) :
    d.gcd m₁ * d.gcd m₂ = d := by
  have hg1 : d.gcd m₁ ≠ 0 := ne_of_gt (Nat.gcd_pos_of_pos_left m₁ (Nat.pos_of_ne_zero hd))
  have hg2 : d.gcd m₂ ≠ 0 := ne_of_gt (Nat.gcd_pos_of_pos_left m₂ (Nat.pos_of_ne_zero hd))
  apply Nat.eq_of_factorization_eq (mul_ne_zero hg1 hg2) hd
  intro q
  rw [Nat.factorization_mul hg1 hg2, Finsupp.add_apply,
      Nat.factorization_gcd hd hm₁, Nat.factorization_gcd hd hm₂,
      Finsupp.inf_apply, Finsupp.inf_apply]
  have hle : d.factorization q ≤ m₁.factorization q + m₂.factorization q := by
    have h := (Nat.factorization_le_iff_dvd hd (mul_ne_zero hm₁ hm₂)).mpr hdvd q
    rwa [Nat.factorization_mul hm₁ hm₂, Finsupp.add_apply] at h
  rcases coprime_factorization_eq_zero_or_zero hcop q with h1z | h2z
  · rw [h1z] at hle ⊢
    omega
  · rw [h2z] at hle ⊢
    omega

lemma sum_divisors_mul_of_coprime {m₁ m₂ : ℕ}
    (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hcop : m₁.Coprime m₂) (f : ℕ → ℝ) :
    ∑ d ∈ (m₁ * m₂).divisors, f d =
      ∑ d₁ ∈ m₁.divisors, ∑ d₂ ∈ m₂.divisors, f (d₁ * d₂) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun d _ => (d.gcd m₁, d.gcd m₂)) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_product, Nat.mem_divisors]
    exact ⟨⟨Nat.gcd_dvd_right d m₁, hm₁⟩, ⟨Nat.gcd_dvd_right d m₂, hm₂⟩⟩
  · intro a ha b hb h
    simp only [Prod.mk.injEq] at h
    have ha0 : a ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors ha)
    have hb0 : b ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors hb)
    have ha_eq := gcd_mul_gcd_eq_of_dvd_mul_coprime ha0 hm₁ hm₂ hcop (Nat.dvd_of_mem_divisors ha)
    have hb_eq := gcd_mul_gcd_eq_of_dvd_mul_coprime hb0 hm₁ hm₂ hcop (Nat.dvd_of_mem_divisors hb)
    rw [← ha_eq, h.1, h.2, hb_eq]
  · intro ⟨d₁, d₂⟩ hpair
    simp only [Finset.mem_product, Nat.mem_divisors] at hpair
    refine ⟨d₁ * d₂, Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul hpair.1.1 hpair.2.1, mul_ne_zero hm₁ hm₂⟩, ?_⟩
    have hcop21 : d₂.Coprime m₁ := Nat.Coprime.coprime_dvd_left hpair.2.1 hcop.symm
    have hcop12 : d₁.Coprime m₂ := Nat.Coprime.coprime_dvd_left hpair.1.1 hcop
    refine Prod.ext ?_ ?_
    · rw [hcop21.gcd_mul_right_cancel d₁, Nat.gcd_eq_left hpair.1.1]
    · rw [mul_comm d₁ d₂, hcop12.gcd_mul_right_cancel d₂, Nat.gcd_eq_left hpair.2.1]
  · intro d hd
    have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors hd)
    rw [gcd_mul_gcd_eq_of_dvd_mul_coprime hd0 hm₁ hm₂ hcop (Nat.dvd_of_mem_divisors hd)]

lemma sum_divisors_ite_dvd {m A : ℕ} (hm : m ≠ 0) (hA : A ≠ 0) (f : ℕ → ℝ) :
    (∑ d ∈ m.divisors, if d ∣ A then f d else 0) =
      ∑ d ∈ A.divisors, if d ∣ m then f d else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  tauto

lemma mul_div_mul_of_dvd {m₁ m₂ d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (h1 : d₁ ∣ m₁) (h2 : d₂ ∣ m₂) :
    (m₁ * m₂) / (d₁ * d₂) = (m₁ / d₁) * (m₂ / d₂) := by
  have hd12 : 0 < d₁ * d₂ := Nat.mul_pos hd₁ hd₂
  have hmul_dvd : d₁ * d₂ ∣ m₁ * m₂ := Nat.mul_dvd_mul h1 h2
  apply Nat.eq_of_mul_eq_mul_left hd12
  rw [Nat.mul_div_cancel' hmul_dvd]
  calc m₁ * m₂ = (d₁ * (m₁ / d₁)) * (d₂ * (m₂ / d₂)) := by
        rw [Nat.mul_div_cancel' h1, Nat.mul_div_cancel' h2]
    _ = d₁ * d₂ * (m₁ / d₁ * (m₂ / d₂)) := by ring

lemma mod_eq_iff_dvd_sub {N c k d r b : ℕ}
    (hdk : d ∣ k) (hcopk : k.Coprime c) (hb : (c * b) % k = N % k) (hle : c * r ≤ N) :
    r % d = b % d ↔ d ∣ N - c * r := by
  have hcop_d : d.Coprime c := Nat.Coprime.coprime_dvd_left hdk hcopk
  have hb_d : c * b ≡ N [MOD d] := Nat.ModEq.of_dvd hdk hb
  have hsub_cast : ((N - c * r : ℕ) : ℤ) = (N : ℤ) - ((c * r : ℕ) : ℤ) := Nat.cast_sub hle
  constructor
  · intro hrb
    have h1 : c * r ≡ c * b [MOD d] := Nat.ModEq.mul_left c hrb
    have h2 : c * r ≡ N [MOD d] := h1.trans hb_d
    have h3 : ((c * r : ℕ) : ℤ) ≡ (N : ℤ) [ZMOD (d : ℤ)] := Int.natCast_modEq_iff.mpr h2
    have h4 : (d : ℤ) ∣ (N : ℤ) - ((c * r : ℕ) : ℤ) := Int.modEq_iff_dvd.mp h3
    rw [← hsub_cast] at h4
    exact_mod_cast h4
  · intro hdvd
    have h4 : (d : ℤ) ∣ ((N - c * r : ℕ) : ℤ) := by exact_mod_cast hdvd
    rw [hsub_cast] at h4
    have h3 : ((c * r : ℕ) : ℤ) ≡ (N : ℤ) [ZMOD (d : ℤ)] := Int.modEq_iff_dvd.mpr h4
    have h2 : c * r ≡ N [MOD d] := Int.natCast_modEq_iff.mp h3
    have h1 : c * r ≡ c * b [MOD d] := h2.trans hb_d.symm
    exact Nat.ModEq.cancel_left_of_coprime hcop_d h1

lemma sum_div_harmonic_le (d M N : ℕ) (hd : 1 ≤ d) (hMN : M ≤ N) (hN : 3 ≤ N) :
    ∑ m ∈ (Finset.Icc 1 M).filter (fun m => d ∣ m), (d : ℝ) / (m : ℝ) ≤
      2 * Real.log (N : ℝ) := by
  have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h3 : Real.exp 1 ≤ (N : ℝ) := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hbij : ∑ m ∈ (Finset.Icc 1 M).filter (fun m => d ∣ m), (d : ℝ) / (m : ℝ) =
      ∑ u ∈ Finset.Icc 1 (M / d), (1 : ℝ) / (u : ℝ) := by
    refine Finset.sum_bij (fun m _ => m / d) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      exact ⟨Nat.div_pos (Nat.le_of_dvd hm.1.1 hm.2) hd, Nat.div_le_div_right hm.1.2⟩
    · intro a ha b hb h
      rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2,
          ← Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2, h]
    · intro u hu
      simp only [Finset.mem_Icc] at hu
      refine ⟨d * u, ?_, Nat.mul_div_cancel_left u hd⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.mul_pos hd hu.1, le_trans (Nat.mul_le_mul_left d hu.2) (Nat.mul_div_le M d)⟩,
        dvd_mul_right d u⟩
    · intro m hm
      have hdm := (Finset.mem_filter.mp hm).2
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hu1 : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd hm1 hdm) hd
      have hmul : (m : ℝ) = (d : ℝ) * ((m / d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdm).symm
      rw [hmul]
      have hd0 : (d : ℝ) ≠ 0 := by positivity
      have hu0 : ((m / d : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hd0, hu0]
  rw [hbij]
  have hsub : Finset.Icc 1 (M / d) ⊆ Finset.Icc 1 N :=
    Finset.Icc_subset_Icc_right (le_trans (Nat.div_le_self M d) hMN)
  calc ∑ u ∈ Finset.Icc 1 (M / d), (1 : ℝ) / (u : ℝ)
      ≤ ∑ u ∈ Finset.Icc 1 N, (1 : ℝ) / (u : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 + Real.log (N : ℝ) := harmonic_sum_le N (by omega)
    _ ≤ 2 * Real.log (N : ℝ) := by linarith

/-! ### Part 2: Exact rewrite of the right-gap discrepancy sum `F_right` -/

noncomputable def F_right (N a q t D k l B : ℕ) (I : Finset ℕ) : ℝ :=
  let s := k.lcm l
  (∑ b ∈ (Finset.range s).filter (fun b : ℕ =>
      (a * q * b) % k = N % k ∧ (a * t * b) % l = N % l),
    ∑ m ∈ s.divisors.filter (fun m =>
      B < m ∧
        ⌊(N : ℝ) ^ (21/200000 : ℝ)⌋₊ <
          (∏ p ∈ m.primeFactors.filter (fun p => ¬ p ^ m.factorization p ∣ l),
            p ^ m.factorization p) ∧
        (∏ p ∈ m.primeFactors.filter (fun p => ¬ p ^ m.factorization p ∣ k),
            p ^ m.factorization p) ≤ ⌊(N : ℝ) ^ (21/200000 : ℝ)⌋₊),
      ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
        (((I.filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ) -
          ((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ)))) / (s : ℝ)

lemma F_right_eq_sum_r (N a q t D k l G B : ℕ) (I : Finset ℕ)
    (hD : 1 ≤ D) (hk : 1 ≤ k) (hkN : k ≤ N) (hl : 1 ≤ l) (hG : 1 ≤ G)
    (hB1_pos : 1 ≤ ⌊(N : ℝ) ^ (21/200000 : ℝ)⌋₊)
    (hB1_le_B : ⌊(N : ℝ) ^ (21/200000 : ℝ)⌋₊ ≤ B)
    (hcopk : k.Coprime (a * q)) (hcopl : l.Coprime (a * t))
    (hdvd : k.gcd l ∣ max q t - min q t) (hgG : k.gcd l ≤ G)
    (hI : ∀ r ∈ I, a * r * q < N ∧ a * r * t < N) :
    let B₁ := ⌊(N : ℝ) ^ (21/200000 : ℝ)⌋₊
    let g := k.gcd l
    F_right N a q t D k l B I =
      ((g : ℝ) / ((k : ℝ) * (l : ℝ))) *
        ∑ r ∈ I.filter (fun r => r.Coprime D),
          ∑ d₁ ∈ (N - a * q * r).divisors,
            ∑ d₂ ∈ (N - a * t * r).divisors,
              ∑ m₁ ∈ (Finset.Icc 1 N).filter (fun m₁ =>
                  d₁ ∣ m₁ ∧ B₁ < m₁ ∧ splitM1 m₁ g = m₁),
                ∑ m₂ ∈ (Finset.Icc 1 (B₁ * G)).filter (fun m₂ =>
                    d₂ ∣ m₂ ∧ m₁.Coprime m₂ ∧ B < m₁ * m₂ ∧ splitM1 m₂ g ≤ B₁),
                  if m₁ ∣ k ∧ m₂ ∣ l then
                    (d₁ : ℝ) * (d₂ : ℝ) *
                      (ArithmeticFunction.moebius (m₁ / d₁) : ℝ) *
                      (ArithmeticFunction.moebius (m₂ / d₂) : ℝ)
                  else 0 := by
  dsimp only
  set B₁ := ⌊(N : ℝ) ^ (21/200000 : ℝ)⌋₊
  set g := k.gcd l
  unfold F_right
  dsimp only
  have hk0 : k ≠ 0 := by omega
  have hl0 : l ≠ 0 := by omega
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left l hk
  obtain ⟨b₀, hb₀, huniq⟩ := crt_system_unique_and_exists N a q t k l hk hl hcopk hcopl hdvd
  have hb_sing : (Finset.range (k.lcm l)).filter (fun b : ℕ =>
      (a * q * b) % k = N % k ∧ (a * t * b) % l = N % l) = {b₀} := by
    ext b
    simp only [Finset.mem_singleton]
    exact ⟨huniq b, fun h => h ▸ hb₀⟩
  rw [hb_sing, Finset.sum_singleton]
  have hb₀' := (Finset.mem_filter.mp hb₀).2
  set MSet := (k.lcm l).divisors.filter (fun m =>
    B < m ∧ B₁ < splitM1 m l ∧ splitM1 m k ≤ B₁)
  have hMSet_eq : (k.lcm l).divisors.filter (fun m =>
        B < m ∧
          B₁ < (∏ p ∈ m.primeFactors.filter (fun p => ¬ p ^ m.factorization p ∣ l),
            p ^ m.factorization p) ∧
          (∏ p ∈ m.primeFactors.filter (fun p => ¬ p ^ m.factorization p ∣ k),
            p ^ m.factorization p) ≤ B₁) = MSet := by
    ext m
    simp only [MSet, Finset.mem_filter, splitM1_eq_prod_not_pow_dvd hl0,
      splitM1_eq_prod_not_pow_dvd hk0]
  rw [hMSet_eq]
  have hdrop_main : ∑ m ∈ MSet,
        ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
          (((I.filter (fun r => r.Coprime D ∧ r % d = b₀ % d)).card : ℝ) -
            ((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ))) =
      ∑ r ∈ I.filter (fun r => r.Coprime D),
        ∑ m ∈ MSet,
          ∑ d ∈ m.divisors,
            if r % d = b₀ % d then (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) else 0 := by
    have h1 : ∑ m ∈ MSet,
          ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
            (((I.filter (fun r => r.Coprime D ∧ r % d = b₀ % d)).card : ℝ) -
              ((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ))) =
        ∑ m ∈ MSet,
          ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
            ((I.filter (fun r => r.Coprime D ∧ r % d = b₀ % d)).card : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro m hm
      have hm2 : 2 ≤ m := by
        have hBm : B < m := (Finset.mem_filter.mp hm).2.1
        omega
      have hsplit : ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
            (((I.filter (fun r => r.Coprime D ∧ r % d = b₀ % d)).card : ℝ) -
              ((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ))) =
          (∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
            ((I.filter (fun r => r.Coprime D ∧ r % d = b₀ % d)).card : ℝ)) -
          ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
            (((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun d _ => by ring)
      rw [hsplit]
      have hzero : ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
            (((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ))) = 0 := by
        have hrew : ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
              (((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ))) =
            (((I.card : ℝ) * (D.totient : ℝ)) / (D : ℝ)) *
              ∑ d ∈ m.divisors, (ArithmeticFunction.moebius (m / d) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro d hd
          have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt (Nat.pos_of_mem_divisors hd)
          have hD0 : (D : ℝ) ≠ 0 := by positivity
          field_simp [hd0, hD0]
        rw [hrew, sum_moebius_div_eq_zero hm2, mul_zero]
      rw [hzero, sub_zero]
    rw [h1]
    have h2 : ∑ m ∈ MSet,
          ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
            ((I.filter (fun r => r.Coprime D ∧ r % d = b₀ % d)).card : ℝ) =
        ∑ m ∈ MSet, ∑ r ∈ I.filter (fun r => r.Coprime D),
          ∑ d ∈ m.divisors,
            if r % d = b₀ % d then (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro m _
      have h3 : ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
            ((I.filter (fun r => r.Coprime D ∧ r % d = b₀ % d)).card : ℝ) =
          ∑ d ∈ m.divisors, ∑ r ∈ I.filter (fun r => r.Coprime D),
            if r % d = b₀ % d then (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro d _
        have hcard : ((I.filter (fun r => r.Coprime D ∧ r % d = b₀ % d)).card : ℝ) =
            ∑ r ∈ I.filter (fun r => r.Coprime D), if r % d = b₀ % d then (1 : ℝ) else 0 := by
          rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hcard, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro r _
        split_ifs <;> ring
      rw [h3, Finset.sum_comm]
    rw [h2, Finset.sum_comm]
  rw [hdrop_main]
  have hinner_r : ∀ r ∈ I.filter (fun r => r.Coprime D),
      (∑ m ∈ MSet, ∑ d ∈ m.divisors,
        if r % d = b₀ % d then (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) else 0) =
      ∑ d₁ ∈ (N - a * q * r).divisors,
        ∑ d₂ ∈ (N - a * t * r).divisors,
          ∑ m₁ ∈ (Finset.Icc 1 N).filter (fun m₁ =>
              d₁ ∣ m₁ ∧ B₁ < m₁ ∧ splitM1 m₁ g = m₁),
            ∑ m₂ ∈ (Finset.Icc 1 (B₁ * G)).filter (fun m₂ =>
                d₂ ∣ m₂ ∧ m₁.Coprime m₂ ∧ B < m₁ * m₂ ∧ splitM1 m₂ g ≤ B₁),
              if m₁ ∣ k ∧ m₂ ∣ l then
                (d₁ : ℝ) * (d₂ : ℝ) *
                  (ArithmeticFunction.moebius (m₁ / d₁) : ℝ) *
                  (ArithmeticFunction.moebius (m₂ / d₂) : ℝ)
              else 0 := by
    intro r hr
    have hrI : r ∈ I := (Finset.mem_filter.mp hr).1
    have ⟨hraq, hrat⟩ := hI r hrI
    have haqr_lt : a * q * r < N := by linarith
    have hatr_lt : a * t * r < N := by linarith
    have hAr_ne : N - a * q * r ≠ 0 := by omega
    have hBr_ne : N - a * t * r ≠ 0 := by omega
    set M1Full := (Finset.Icc 1 N).filter (fun m₁ => B₁ < m₁ ∧ splitM1 m₁ g = m₁)
    set M2Full : ℕ → Finset ℕ := fun m₁ =>
      (Finset.Icc 1 (B₁ * G)).filter (fun m₂ =>
        m₁.Coprime m₂ ∧ B < m₁ * m₂ ∧ splitM1 m₂ g ≤ B₁)
    set MPairs := (M1Full.sigma M2Full).filter (fun p => p.1 ∣ k ∧ p.2 ∣ l)
    have hbij_m : (∑ m ∈ MSet, ∑ d ∈ m.divisors,
          if r % d = b₀ % d then (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) else 0) =
        ∑ p ∈ MPairs, ∑ d ∈ (p.1 * p.2).divisors,
          if r % d = b₀ % d then
            (d : ℝ) * (ArithmeticFunction.moebius ((p.1 * p.2) / d) : ℝ)
          else 0 := by
      refine Finset.sum_bij (fun m _ => ⟨splitM1 m l, splitM2 m l⟩) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [MSet, Finset.mem_filter, Nat.mem_divisors] at hm
        rcases hm with ⟨⟨hmdvd, _⟩, hBm, hB1m1, hsp_k⟩
        have hm0 : m ≠ 0 := by omega
        set m₁ := splitM1 m l
        set m₂ := splitM2 m l
        have hmul : m₁ * m₂ = m := splitM1_mul_splitM2 hm0 l
        have hm10 : m₁ ≠ 0 := splitM1_ne_zero hm0 l
        have hm20 : m₂ ≠ 0 := splitM2_ne_zero hm0 l
        have hm1k : m₁ ∣ k := (dvd_lcm_iff_splitM1_dvd hm0 hk0 hl0).mp hmdvd
        have hm2l : m₂ ∣ l := splitM2_dvd hm0 hl0
        have hcop12 : m₁.Coprime m₂ := splitM1_coprime_splitM2 m l
        have hself1 : splitM1 m₁ g = m₁ := splitM1_self_of_dvd_lcm hm0 hk0 hl0
        have hsp2 : splitM1 m₂ g ≤ B₁ := by
          have hrew := splitM1_mul_eq_right hm10 hm20 hk0 hl0 hcop12 hm1k hm2l
          rw [hmul] at hrew
          rwa [← hrew]
        have hm2_le : m₂ ≤ B₁ * G := by
          have hlcm_le := lcm_le_mul_of_splitM1_le (Nat.pos_of_ne_zero hm20) hg_pos hgG hsp2
          exact le_trans (Nat.le_of_dvd (Nat.lcm_pos (Nat.pos_of_ne_zero hm20) hg_pos)
            (Nat.dvd_lcm_left m₂ g)) hlcm_le
        have hm1_le : m₁ ≤ N := le_trans (Nat.le_of_dvd hk hm1k) hkN
        simp only [MPairs, M1Full, M2Full, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc]
        exact ⟨⟨⟨⟨Nat.pos_of_ne_zero hm10, hm1_le⟩, hB1m1, hself1⟩,
          ⟨⟨Nat.pos_of_ne_zero hm20, hm2_le⟩, hcop12, by rwa [hmul], hsp2⟩⟩, hm1k, hm2l⟩
      · intro m₁ hm₁ m₂ hm₂ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        have h1 : m₁ ≠ 0 := by have := (Finset.mem_filter.mp hm₁).2.1; omega
        have h2 : m₂ ≠ 0 := by have := (Finset.mem_filter.mp hm₂).2.1; omega
        rw [← splitM1_mul_splitM2 h1 l, h.1, h.2, splitM1_mul_splitM2 h2 l]
      · intro ⟨m₁, m₂⟩ hp
        simp only [MPairs, M1Full, M2Full, Finset.mem_filter, Finset.mem_sigma,
          Finset.mem_Icc] at hp
        rcases hp with ⟨⟨⟨⟨hm1_pos, _⟩, hB1m1, hself1⟩, ⟨⟨hm2_pos, _⟩, hcop12, hBm, hsp2⟩⟩,
          hm1k, hm2l⟩
        have hm10 : m₁ ≠ 0 := by omega
        have hm20 : m₂ ≠ 0 := by omega
        have hsp1_eq : splitM1 (m₁ * m₂) l = m₁ :=
          splitM1_mul_eq_left hm10 hm20 hk0 hl0 hcop12 hm1k hm2l hself1
        have hsp2_eq : splitM2 (m₁ * m₂) l = m₂ := by
          have h1 := splitM1_mul_splitM2 (mul_ne_zero hm10 hm20) l
          rw [hsp1_eq] at h1
          exact Nat.eq_of_mul_eq_mul_left hm1_pos h1
        have hspk_eq : splitM1 (m₁ * m₂) k = splitM1 m₂ g :=
          splitM1_mul_eq_right hm10 hm20 hk0 hl0 hcop12 hm1k hm2l
        refine ⟨m₁ * m₂, ?_, ?_⟩
        · simp only [MSet, Finset.mem_filter, Nat.mem_divisors]
          refine ⟨⟨?_, Nat.lcm_ne_zero hk0 hl0⟩, hBm, by rwa [hsp1_eq], by rwa [hspk_eq]⟩
          exact hcop12.mul_dvd_of_dvd_of_dvd
            (dvd_trans hm1k (Nat.dvd_lcm_left k l))
            (dvd_trans hm2l (Nat.dvd_lcm_right k l))
        · exact Sigma.ext hsp1_eq (heq_of_eq hsp2_eq)
      · intro m hm
        have hm0 : m ≠ 0 := by have := (Finset.mem_filter.mp hm).2.1; omega
        rw [splitM1_mul_splitM2 hm0 l]
    rw [hbij_m]
    have hfactor_d : ∑ p ∈ MPairs, ∑ d ∈ (p.1 * p.2).divisors,
          (if r % d = b₀ % d then
            (d : ℝ) * (ArithmeticFunction.moebius ((p.1 * p.2) / d) : ℝ)
          else 0) =
        ∑ p ∈ MPairs,
          ∑ d₁ ∈ (N - a * q * r).divisors,
            ∑ d₂ ∈ (N - a * t * r).divisors,
              if d₁ ∣ p.1 ∧ d₂ ∣ p.2 then
                (d₁ : ℝ) * (d₂ : ℝ) *
                  (ArithmeticFunction.moebius (p.1 / d₁) : ℝ) *
                  (ArithmeticFunction.moebius (p.2 / d₂) : ℝ)
              else 0 := by
      refine Finset.sum_congr rfl ?_
      intro ⟨m₁, m₂⟩ hp
      simp only [MPairs, M1Full, M2Full, Finset.mem_filter, Finset.mem_sigma,
        Finset.mem_Icc] at hp
      rcases hp with ⟨⟨⟨⟨hm1_pos, _⟩, _, _⟩, ⟨⟨hm2_pos, _⟩, hcop12, _, _⟩⟩, hm1k, hm2l⟩
      have hm10 : m₁ ≠ 0 := by omega
      have hm20 : m₂ ≠ 0 := by omega
      rw [sum_divisors_mul_of_coprime hm10 hm20 hcop12]
      have hstep1 : ∑ d₁ ∈ m₁.divisors, ∑ d₂ ∈ m₂.divisors,
            (if r % (d₁ * d₂) = b₀ % (d₁ * d₂) then
              ((d₁ * d₂ : ℕ) : ℝ) * (ArithmeticFunction.moebius ((m₁ * m₂) / (d₁ * d₂)) : ℝ)
            else 0) =
          ∑ d₁ ∈ m₁.divisors, if d₁ ∣ N - a * q * r then
            ∑ d₂ ∈ m₂.divisors, if d₂ ∣ N - a * t * r then
              (d₁ : ℝ) * (d₂ : ℝ) *
                (ArithmeticFunction.moebius (m₁ / d₁) : ℝ) *
                (ArithmeticFunction.moebius (m₂ / d₂) : ℝ)
            else 0
          else 0 := by
        refine Finset.sum_congr rfl ?_
        intro d₁ hd₁
        have hd1m1 : d₁ ∣ m₁ := Nat.dvd_of_mem_divisors hd₁
        have hd1_pos : 1 ≤ d₁ := Nat.pos_of_mem_divisors hd₁
        have hd1k : d₁ ∣ k := dvd_trans hd1m1 hm1k
        have hiff1 : r % d₁ = b₀ % d₁ ↔ d₁ ∣ N - a * q * r :=
          mod_eq_iff_dvd_sub hd1k hcopk hb₀'.1 (le_of_lt haqr_lt)
        by_cases h1 : d₁ ∣ N - a * q * r
        · rw [if_pos h1]
          refine Finset.sum_congr rfl ?_
          intro d₂ hd₂
          have hd2m2 : d₂ ∣ m₂ := Nat.dvd_of_mem_divisors hd₂
          have hd2_pos : 1 ≤ d₂ := Nat.pos_of_mem_divisors hd₂
          have hd2l : d₂ ∣ l := dvd_trans hd2m2 hm2l
          have hcop_d : d₁.Coprime d₂ :=
            Nat.Coprime.coprime_dvd_left hd1m1 (Nat.Coprime.coprime_dvd_right hd2m2 hcop12)
          have hiff2 : r % d₂ = b₀ % d₂ ↔ d₂ ∣ N - a * t * r :=
            mod_eq_iff_dvd_sub hd2l hcopl hb₀'.2 (le_of_lt hatr_lt)
          have hmod_iff : r % (d₁ * d₂) = b₀ % (d₁ * d₂) ↔ d₂ ∣ N - a * t * r := by
            have hcrt : r ≡ b₀ [MOD d₁ * d₂] ↔ r ≡ b₀ [MOD d₁] ∧ r ≡ b₀ [MOD d₂] :=
              (Nat.modEq_and_modEq_iff_modEq_mul hcop_d).symm
            change r ≡ b₀ [MOD d₁ * d₂] ↔ _
            rw [hcrt]
            change r % d₁ = b₀ % d₁ ∧ r % d₂ = b₀ % d₂ ↔ _
            rw [hiff1, hiff2]
            exact ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩
          by_cases h2 : d₂ ∣ N - a * t * r
          · rw [if_pos (hmod_iff.mpr h2), if_pos h2]
            have hdiv_eq : (m₁ * m₂) / (d₁ * d₂) = (m₁ / d₁) * (m₂ / d₂) :=
              mul_div_mul_of_dvd hd1_pos hd2_pos hd1m1 hd2m2
            have hcop_q : (m₁ / d₁).Coprime (m₂ / d₂) :=
              Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hd1m1)
                (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hd2m2) hcop12)
            rw [hdiv_eq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_q]
            push_cast
            ring
          · rw [if_neg (fun h => h2 (hmod_iff.mp h)), if_neg h2]
        · rw [if_neg h1]
          refine Finset.sum_eq_zero ?_
          intro d₂ hd₂
          have hd2m2 : d₂ ∣ m₂ := Nat.dvd_of_mem_divisors hd₂
          have hcop_d : d₁.Coprime d₂ :=
            Nat.Coprime.coprime_dvd_left hd1m1 (Nat.Coprime.coprime_dvd_right hd2m2 hcop12)
          have hnot : ¬ r % (d₁ * d₂) = b₀ % (d₁ * d₂) := by
            intro hmod
            have h1' : r ≡ b₀ [MOD d₁] := Nat.ModEq.of_mul_right d₂ hmod
            exact h1 (hiff1.mp h1')
          rw [if_neg hnot]
      rw [hstep1, sum_divisors_ite_dvd hm10 hAr_ne]
      refine Finset.sum_congr rfl ?_
      intro d₁ _
      by_cases h1 : d₁ ∣ m₁
      · rw [if_pos h1, sum_divisors_ite_dvd hm20 hBr_ne]
        refine Finset.sum_congr rfl ?_
        intro d₂ _
        by_cases h2 : d₂ ∣ m₂
        · simp [h1, h2]
        · simp [h1, h2]
      · rw [if_neg h1]
        symm
        refine Finset.sum_eq_zero ?_
        intro d₂ _
        simp [h1]
    rw [hfactor_d]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro d₁ _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro d₂ _
    rw [Finset.sum_filter, Finset.sum_sigma]
    have hsplit_ite : (∑ m₁ ∈ M1Full, ∑ m₂ ∈ M2Full m₁,
          if m₁ ∣ k ∧ m₂ ∣ l then
            if d₁ ∣ m₁ ∧ d₂ ∣ m₂ then
              (d₁ : ℝ) * (d₂ : ℝ) *
                (ArithmeticFunction.moebius (m₁ / d₁) : ℝ) *
                (ArithmeticFunction.moebius (m₂ / d₂) : ℝ)
            else 0
          else 0) =
        ∑ m₁ ∈ M1Full.filter (fun m₁ => d₁ ∣ m₁),
          ∑ m₂ ∈ (M2Full m₁).filter (fun m₂ => d₂ ∣ m₂),
            if m₁ ∣ k ∧ m₂ ∣ l then
              (d₁ : ℝ) * (d₂ : ℝ) *
                (ArithmeticFunction.moebius (m₁ / d₁) : ℝ) *
                (ArithmeticFunction.moebius (m₂ / d₂) : ℝ)
            else 0 := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro m₁ _
      by_cases h1 : d₁ ∣ m₁
      · rw [if_pos h1]
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro m₂ _
        by_cases h2 : d₂ ∣ m₂ <;> by_cases hkl : m₁ ∣ k ∧ m₂ ∣ l <;> simp [h1, h2, hkl]
      · rw [if_neg h1]
        refine Finset.sum_eq_zero ?_
        intro m₂ _
        by_cases hkl : m₁ ∣ k ∧ m₂ ∣ l <;> simp [h1, hkl]
    rw [hsplit_ite]
    refine Finset.sum_congr ?_ ?_
    · ext m₁; simp only [M1Full, Finset.mem_filter]; tauto
    · intro m₁ _
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m₂; simp only [M2Full, Finset.mem_filter]; tauto
  have hr_all : (∑ r ∈ I.filter (fun r => r.Coprime D),
        ∑ m ∈ MSet, ∑ d ∈ m.divisors,
          if r % d = b₀ % d then (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) else 0) =
      ∑ r ∈ I.filter (fun r => r.Coprime D),
        ∑ d₁ ∈ (N - a * q * r).divisors,
          ∑ d₂ ∈ (N - a * t * r).divisors,
            ∑ m₁ ∈ (Finset.Icc 1 N).filter (fun m₁ =>
                d₁ ∣ m₁ ∧ B₁ < m₁ ∧ splitM1 m₁ g = m₁),
              ∑ m₂ ∈ (Finset.Icc 1 (B₁ * G)).filter (fun m₂ =>
                  d₂ ∣ m₂ ∧ m₁.Coprime m₂ ∧ B < m₁ * m₂ ∧ splitM1 m₂ g ≤ B₁),
                if m₁ ∣ k ∧ m₂ ∣ l then
                  (d₁ : ℝ) * (d₂ : ℝ) *
                    (ArithmeticFunction.moebius (m₁ / d₁) : ℝ) *
                    (ArithmeticFunction.moebius (m₂ / d₂) : ℝ)
                else 0 :=
    Finset.sum_congr rfl hinner_r
  rw [hr_all]
  have hgl : ((g : ℝ) * (k.lcm l : ℝ)) = (k : ℝ) * (l : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm k l
  have hs_pos : (0 : ℝ) < (k.lcm l : ℝ) := by exact_mod_cast Nat.lcm_pos hk hl
  have hkl_pos : (0 : ℝ) < (k : ℝ) * (l : ℝ) := by positivity
  rw [div_eq_mul_inv, mul_comm]
  congr 1
  rw [inv_eq_one_div, div_eq_div_iff (ne_of_gt hs_pos) (ne_of_gt hkl_pos)]
  linarith

/-! ### Part 3: Inner `(x, y)` bilinear bound for `F_right` -/

lemma y_sum_bound_right {K_M C_E C_div δ : ℝ}
    (hKM : 0 < K_M) (hCE : 0 < C_E) (hCdiv : 0 < C_div) (hδ : 0 < δ)
    (hM : ∀ X : ℕ, |∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      K_M * (X : ℝ) ^ (53/100 : ℝ))
    (hEuler : ∀ P : ℕ, 1 ≤ P →
      (∏ p ∈ P.primeFactors, (1 - (p : ℝ) ^ (-(53/100 : ℝ)))⁻¹) ≤ C_E * (P : ℝ) ^ δ)
    (hDiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ δ)
    (N a t J K G R B₁ k g m₂ : ℕ)
    (hN : 3 ≤ N) (ha : 1 ≤ a) (ht : 1 ≤ t) (hG : 1 ≤ G) (hR : 1 ≤ R)
    (hk : 1 ≤ k) (hkN : k ≤ N) (hg : 1 ≤ g) (hgk : g ∣ k) (hm₂ : 1 ≤ m₂)
    (hM2_le : m₂.lcm g ≤ B₁ * G) (hJ : 2 * (B₁ * G) ≤ J) :
    |∑ y ∈ ((S_fn N a t J).filter (fun y : ℕ × ℕ => K < y.1 * y.2)).filter (fun y : ℕ × ℕ =>
          R ≤ G * (y.1 * y.2).lcm k ∧ (y.1 * y.2).gcd k = g ∧ m₂ ∣ y.1 * y.2),
        w_fn y / ((y.1 * y.2 : ℕ) : ℝ)| ≤
      ((C_div * ((B₁ * G : ℕ) : ℝ) ^ δ) * (2 * (Real.log (N : ℝ)) ^ 2) / ((m₂.lcm g : ℕ) : ℝ)) *
        (7 * K_M * C_E * (((B₁ * G : ℕ) * (a * t * N) * N : ℕ) : ℝ) ^ δ *
          ((J : ℝ) / (2 * ((B₁ * G : ℕ) : ℝ))) ^ (-(47/100 : ℝ))) := by
  have hM2_pos : 1 ≤ m₂.lcm g := Nat.lcm_pos hm₂ hg
  have hB1G_pos : 1 ≤ B₁ * G := le_trans hM2_pos hM2_le
  have hJ1 : 1 ≤ J := by omega
  set Y0 := (S_fn N a t J).filter (fun y : ℕ × ℕ => K < y.1 * y.2)
  have hsplit_y : ∑ y ∈ Y0.filter (fun y : ℕ × ℕ =>
          R ≤ G * (y.1 * y.2).lcm k ∧ (y.1 * y.2).gcd k = g ∧ m₂ ∣ y.1 * y.2),
        w_fn y / ((y.1 * y.2 : ℕ) : ℝ) =
      ∑ y₂ ∈ (Finset.Icc (J + 1) N).filter (fun y₂ =>
          y₂.Coprime (a * t * N) ∧ y₂.gcd k ∣ g),
        (ArithmeticFunction.vonMangoldt y₂ / (y₂ : ℝ)) *
          ∑ y₁ ∈ (Finset.Icc (J + 1) N).filter (fun y₁ : ℕ =>
            y₁ * y₂ ≤ N ∧ y₁.Coprime (a * t * N) ∧ K < y₁ * y₂ ∧
            R * g ≤ G * (y₁ * y₂ * k) ∧ (y₁ * y₂).gcd k = g ∧ m₂ ∣ y₁ * y₂),
            (ArithmeticFunction.moebius y₁ : ℝ) / (y₁ : ℝ) := by
    have hset_eq : Y0.filter (fun y : ℕ × ℕ =>
          R ≤ G * (y.1 * y.2).lcm k ∧ (y.1 * y.2).gcd k = g ∧ m₂ ∣ y.1 * y.2) =
        ((Finset.Icc (J + 1) N) ×ˢ (Finset.Icc (J + 1) N)).filter (fun y : ℕ × ℕ =>
          (y.2.Coprime (a * t * N) ∧ y.2.gcd k ∣ g) ∧
          (y.1 * y.2 ≤ N ∧ y.1.Coprime (a * t * N) ∧ K < y.1 * y.2 ∧
           R * g ≤ G * (y.1 * y.2 * k) ∧ (y.1 * y.2).gcd k = g ∧ m₂ ∣ y.1 * y.2)) := by
      ext y
      simp only [Y0, S_fn, Finset.mem_filter]
      constructor
      · rintro ⟨⟨⟨hyP, hyN, hcop⟩, hKy⟩, hRy, hgy, hm2y⟩
        have hcop12 := Nat.coprime_mul_iff_left.mp hcop
        have hy2g : y.2.gcd k ∣ g := by
          rw [← hgy]
          exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (dvd_mul_left y.2 y.1))
            (Nat.gcd_dvd_right _ _)
        have hRg : R * g ≤ G * (y.1 * y.2 * k) := by
          have hglcm : g * (y.1 * y.2).lcm k = y.1 * y.2 * k := by
            rw [← hgy]; exact Nat.gcd_mul_lcm _ _
          have hmul := Nat.mul_le_mul_right g hRy
          calc R * g ≤ G * (y.1 * y.2).lcm k * g := hmul
            _ = G * (g * (y.1 * y.2).lcm k) := by ring
            _ = G * (y.1 * y.2 * k) := by rw [hglcm]
        exact ⟨hyP, ⟨hcop12.2, hy2g⟩, hyN, hcop12.1, hKy, hRg, hgy, hm2y⟩
      · rintro ⟨hyP, ⟨hcop2, _⟩, hyN, hcop1, hKy, hRg, hgy, hm2y⟩
        have hRy : R ≤ G * (y.1 * y.2).lcm k := by
          have hglcm : g * (y.1 * y.2).lcm k = y.1 * y.2 * k := by
            rw [← hgy]; exact Nat.gcd_mul_lcm _ _
          have hmul : R * g ≤ (G * (y.1 * y.2).lcm k) * g := by
            calc R * g ≤ G * (y.1 * y.2 * k) := hRg
              _ = G * (g * (y.1 * y.2).lcm k) := by rw [hglcm]
              _ = (G * (y.1 * y.2).lcm k) * g := by ring
          exact Nat.le_of_mul_le_mul_right hmul hg
        exact ⟨⟨⟨hyP, hyN, Nat.Coprime.mul_left hcop1 hcop2⟩, hKy⟩, hRy, hgy, hm2y⟩
    rw [hset_eq, Finset.sum_filter, Finset.sum_product_right, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro y₂ _
    by_cases hy2c : y₂.Coprime (a * t * N) ∧ y₂.gcd k ∣ g
    · rw [if_pos hy2c, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro y₁ _
      by_cases hy1c : y₁ * y₂ ≤ N ∧ y₁.Coprime (a * t * N) ∧ K < y₁ * y₂ ∧
          R * g ≤ G * (y₁ * y₂ * k) ∧ (y₁ * y₂).gcd k = g ∧ m₂ ∣ y₁ * y₂
      · rw [if_pos ⟨hy2c, hy1c⟩, if_pos hy1c]
        unfold w_fn; push_cast; ring
      · rw [if_neg (fun h => hy1c h.2), if_neg hy1c]
    · rw [if_neg hy2c]
      refine Finset.sum_eq_zero ?_
      intro y₁ _
      rw [if_neg (fun h => hy2c h.1)]
  rw [hsplit_y]
  set C_y1 : ℝ := 7 * K_M * C_E * (((B₁ * G : ℕ) * (a * t * N) * N : ℕ) : ℝ) ^ δ *
      ((J : ℝ) / (2 * ((B₁ * G : ℕ) : ℝ))) ^ (-(47/100 : ℝ))
  have hCy1_nn : 0 ≤ C_y1 := by positivity
  have h1 : |∑ y₂ ∈ (Finset.Icc (J + 1) N).filter (fun y₂ =>
          y₂.Coprime (a * t * N) ∧ y₂.gcd k ∣ g),
        (ArithmeticFunction.vonMangoldt y₂ / (y₂ : ℝ)) *
          ∑ y₁ ∈ (Finset.Icc (J + 1) N).filter (fun y₁ : ℕ =>
            y₁ * y₂ ≤ N ∧ y₁.Coprime (a * t * N) ∧ K < y₁ * y₂ ∧
            R * g ≤ G * (y₁ * y₂ * k) ∧ (y₁ * y₂).gcd k = g ∧ m₂ ∣ y₁ * y₂),
            (ArithmeticFunction.moebius y₁ : ℝ) / (y₁ : ℝ)| ≤
      (∑ y₂ ∈ Finset.Icc 1 N,
        (ArithmeticFunction.vonMangoldt y₂ / (y₂ : ℝ)) *
          (((m₂.lcm g).gcd y₂ : ℝ) / (m₂.lcm g : ℝ))) * C_y1 := by
    calc |∑ y₂ ∈ (Finset.Icc (J + 1) N).filter (fun y₂ =>
            y₂.Coprime (a * t * N) ∧ y₂.gcd k ∣ g), _|
        ≤ ∑ y₂ ∈ (Finset.Icc (J + 1) N).filter (fun y₂ =>
            y₂.Coprime (a * t * N) ∧ y₂.gcd k ∣ g),
          |(ArithmeticFunction.vonMangoldt y₂ / (y₂ : ℝ)) *
            ∑ y₁ ∈ (Finset.Icc (J + 1) N).filter (fun y₁ : ℕ =>
              y₁ * y₂ ≤ N ∧ y₁.Coprime (a * t * N) ∧ K < y₁ * y₂ ∧
              R * g ≤ G * (y₁ * y₂ * k) ∧ (y₁ * y₂).gcd k = g ∧ m₂ ∣ y₁ * y₂),
              (ArithmeticFunction.moebius y₁ : ℝ) / (y₁ : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y₂ ∈ (Finset.Icc (J + 1) N).filter (fun y₂ =>
            y₂.Coprime (a * t * N) ∧ y₂.gcd k ∣ g),
          ((ArithmeticFunction.vonMangoldt y₂ / (y₂ : ℝ)) *
            (((m₂.lcm g).gcd y₂ : ℝ) / (m₂.lcm g : ℝ))) * C_y1 := by
          refine Finset.sum_le_sum ?_
          intro y₂ hy₂
          have hy₂_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hy₂).1
          have hy₂_pos : 1 ≤ y₂ := by omega
          have hy₂g : y₂.gcd k ∣ g := (Finset.mem_filter.mp hy₂).2.2
          rw [abs_mul, abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))]
          have hstrip := x1_sum_strip_and_bound hKM hCE hδ hM hEuler
            N a t J K G R k g m₂ y₂ (by omega) ha ht hG hR hk hg hgk hm₂ hy₂_pos hy₂g
            (le_trans (Nat.mul_le_mul_left 2 hM2_le) hJ)
          have hP_le : ((m₂.lcm g * (a * t * N) * k : ℕ) : ℝ) ^ δ ≤
              (((B₁ * G : ℕ) * (a * t * N) * N : ℕ) : ℝ) ^ δ :=
            Real.rpow_le_rpow (by positivity)
              (by exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_right _ hM2_le) hkN)
              (le_of_lt hδ)
          have hJ_le : ((J : ℝ) / (2 * (m₂.lcm g : ℝ))) ^ (-(47/100 : ℝ)) ≤
              ((J : ℝ) / (2 * ((B₁ * G : ℕ) : ℝ))) ^ (-(47/100 : ℝ)) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
            refine inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) ?_ (by norm_num))
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left (by exact_mod_cast hM2_le) (by norm_num))
          have hstrip' : |∑ y₁ ∈ (Finset.Icc (J + 1) N).filter (fun y₁ : ℕ =>
                y₁ * y₂ ≤ N ∧ y₁.Coprime (a * t * N) ∧ K < y₁ * y₂ ∧
                R * g ≤ G * (y₁ * y₂ * k) ∧ (y₁ * y₂).gcd k = g ∧ m₂ ∣ y₁ * y₂),
                (ArithmeticFunction.moebius y₁ : ℝ) / (y₁ : ℝ)| ≤
              (((m₂.lcm g).gcd y₂ : ℝ) / (m₂.lcm g : ℝ)) * C_y1 := by
            refine le_trans hstrip (mul_le_mul_of_nonneg_left ?_ (by positivity))
            exact mul_le_mul (mul_le_mul_of_nonneg_left hP_le (by positivity))
              hJ_le (by positivity) (by positivity)
          calc (ArithmeticFunction.vonMangoldt y₂ / (y₂ : ℝ)) *
                  |∑ y₁ ∈ (Finset.Icc (J + 1) N).filter (fun y₁ : ℕ =>
                    y₁ * y₂ ≤ N ∧ y₁.Coprime (a * t * N) ∧ K < y₁ * y₂ ∧
                    R * g ≤ G * (y₁ * y₂ * k) ∧ (y₁ * y₂).gcd k = g ∧ m₂ ∣ y₁ * y₂),
                    (ArithmeticFunction.moebius y₁ : ℝ) / (y₁ : ℝ)|
              ≤ (ArithmeticFunction.vonMangoldt y₂ / (y₂ : ℝ)) *
                  ((((m₂.lcm g).gcd y₂ : ℝ) / (m₂.lcm g : ℝ)) * C_y1) :=
                mul_le_mul_of_nonneg_left hstrip'
                  (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
            _ = ((ArithmeticFunction.vonMangoldt y₂ / (y₂ : ℝ)) *
                  (((m₂.lcm g).gcd y₂ : ℝ) / (m₂.lcm g : ℝ))) * C_y1 := by ring
      _ = (∑ y₂ ∈ (Finset.Icc (J + 1) N).filter (fun y₂ =>
            y₂.Coprime (a * t * N) ∧ y₂.gcd k ∣ g),
          (ArithmeticFunction.vonMangoldt y₂ / (y₂ : ℝ)) *
            (((m₂.lcm g).gcd y₂ : ℝ) / (m₂.lcm g : ℝ))) * C_y1 := by
          rw [← Finset.sum_mul]
      _ ≤ (∑ y₂ ∈ Finset.Icc 1 N,
            (ArithmeticFunction.vonMangoldt y₂ / (y₂ : ℝ)) *
              (((m₂.lcm g).gcd y₂ : ℝ) / (m₂.lcm g : ℝ))) * C_y1 := by
          refine mul_le_mul_of_nonneg_right ?_ hCy1_nn
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y₂ _ _ =>
            mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
              (by positivity))
          intro y₂ hy₂
          have := Finset.mem_Icc.mp (Finset.mem_filter.mp hy₂).1
          exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  have h2 := sum_x2_gcd_vonMangoldt_le (m₂.lcm g) N hM2_pos hN
  have h3 : (((m₂.lcm g).divisors.card : ℝ) * (2 * (Real.log (N : ℝ)) ^ 2) / (m₂.lcm g : ℝ)) ≤
      (C_div * ((B₁ * G : ℕ) : ℝ) ^ δ) * (2 * (Real.log (N : ℝ)) ^ 2) / ((m₂.lcm g : ℕ) : ℝ) := by
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
    calc ((m₂.lcm g).divisors.card : ℝ) ≤ C_div * ((m₂.lcm g : ℕ) : ℝ) ^ δ := hDiv _ hM2_pos
      _ ≤ C_div * ((B₁ * G : ℕ) : ℝ) ^ δ :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hM2_le) (le_of_lt hδ))
            (le_of_lt hCdiv)
  exact le_trans h1 (mul_le_mul_of_nonneg_right (le_trans h2 h3) hCy1_nn)

set_option maxHeartbeats 800000 in
lemma inner_xy_sum_bound_right {K_M C_E C_div δ : ℝ}
    (hKM : 0 < K_M) (hCE : 0 < C_E) (hCdiv : 0 < C_div) (hδ : 0 < δ)
    (hM : ∀ X : ℕ, |∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      K_M * (X : ℝ) ^ (53/100 : ℝ))
    (hEuler : ∀ P : ℕ, 1 ≤ P →
      (∏ p ∈ P.primeFactors, (1 - (p : ℝ) ^ (-(53/100 : ℝ)))⁻¹) ≤ C_E * (P : ℝ) ^ δ)
    (hDiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ δ)
    (N a h q t J K G R B : ℕ) (I : Finset ℕ)
    (hN : 3 ≤ N) (ha : 1 ≤ a) (hh : 1 ≤ h) (ht : 1 ≤ t) (hqt : q ≠ t)
    (hG : 1 ≤ G) (hR : 1 ≤ R)
    (hB1_pos : 1 ≤ ⌊(N : ℝ) ^ (21/200000 : ℝ)⌋₊)
    (hB1_le_B : ⌊(N : ℝ) ^ (21/200000 : ℝ)⌋₊ ≤ B)
    (hB1G_le_N : ⌊(N : ℝ) ^ (21/200000 : ℝ)⌋₊ * G ≤ N)
    (hJ : 2 * (⌊(N : ℝ) ^ (21/200000 : ℝ)⌋₊ * G) ≤ J)
    (hI_card : I.card ≤ R)
    (hI : ∀ r ∈ I, a * r * q < N ∧ a * r * t < N) :
    let B₁ := ⌊(N : ℝ) ^ (21/200000 : ℝ)⌋₊
    |∑ x ∈ (S_fn N a q J).filter (fun x : ℕ × ℕ => K < x.1 * x.2),
      ∑ y ∈ (S_fn N a t J).filter (fun y : ℕ × ℕ =>
        K < y.1 * y.2 ∧ R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
        (x.1 * x.2).gcd (y.1 * y.2) ≤ G ∧
        (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t),
        w_fn x * w_fn y *
          F_right N a q t (h * N) (x.1 * x.2) (y.1 * y.2) B I| ≤
      ((max q t - min q t).divisors.card : ℝ) * (R : ℝ) *
        (C_div * (N : ℝ) ^ δ) * (C_div * (N : ℝ) ^ δ) *
        (2 * Real.log (N : ℝ)) * (2 * Real.log (N : ℝ)) *
        (2 * (Real.log (N : ℝ)) ^ 2) *
        (C_div * ((B₁ * G : ℕ) : ℝ) ^ δ) * (2 * (Real.log (N : ℝ)) ^ 2) *
        (7 * K_M * C_E * (((B₁ * G : ℕ) * (a * t * N) * N : ℕ) : ℝ) ^ δ *
          ((J : ℝ) / (2 * ((B₁ * G : ℕ) : ℝ))) ^ (-(47/100 : ℝ))) := by
  dsimp only
  set B₁ := ⌊(N : ℝ) ^ (21/200000 : ℝ)⌋₊
  set X0 := (S_fn N a q J).filter (fun x : ℕ × ℕ => K < x.1 * x.2)
  set Y0 := (S_fn N a t J).filter (fun y : ℕ × ℕ => K < y.1 * y.2)
  set GSet := (max q t - min q t).divisors.filter (fun g => g ≤ G)
  set IR := I.filter (fun r => r.Coprime (h * N))
  have hqt_pos : 1 ≤ max q t - min q t := by
    rcases lt_or_gt_of_ne hqt with hlt | hgt
    · rw [max_eq_right (le_of_lt hlt), min_eq_left (le_of_lt hlt)]; omega
    · rw [max_eq_left (le_of_lt hgt), min_eq_right (le_of_lt hgt)]; omega
  have hB1G_pos : 1 ≤ B₁ * G := Nat.mul_pos hB1_pos hG
  have hD_pos : 1 ≤ h * N := Nat.mul_pos hh (by omega)
  have hswap : (∑ x ∈ X0,
        ∑ y ∈ (S_fn N a t J).filter (fun y : ℕ × ℕ =>
          K < y.1 * y.2 ∧ R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
          (x.1 * x.2).gcd (y.1 * y.2) ≤ G ∧
          (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t),
          w_fn x * w_fn y * F_right N a q t (h * N) (x.1 * x.2) (y.1 * y.2) B I) =
      ∑ g ∈ GSet, ∑ r ∈ IR,
        ∑ d₁ ∈ (N - a * q * r).divisors, ∑ d₂ ∈ (N - a * t * r).divisors,
          ∑ m₁ ∈ (Finset.Icc 1 N).filter (fun m₁ =>
              d₁ ∣ m₁ ∧ B₁ < m₁ ∧ splitM1 m₁ g = m₁),
            ∑ m₂ ∈ (Finset.Icc 1 (B₁ * G)).filter (fun m₂ =>
                d₂ ∣ m₂ ∧ m₁.Coprime m₂ ∧ B < m₁ * m₂ ∧ splitM1 m₂ g ≤ B₁),
              (g : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) *
                (ArithmeticFunction.moebius (m₁ / d₁) : ℝ) *
                (ArithmeticFunction.moebius (m₂ / d₂) : ℝ) *
                ∑ x ∈ X0.filter (fun x : ℕ × ℕ => m₁ ∣ x.1 * x.2 ∧ g ∣ x.1 * x.2),
                  (w_fn x / ((x.1 * x.2 : ℕ) : ℝ)) *
                    ∑ y ∈ Y0.filter (fun y : ℕ × ℕ =>
                      R ≤ G * (y.1 * y.2).lcm (x.1 * x.2) ∧
                      (y.1 * y.2).gcd (x.1 * x.2) = g ∧ m₂ ∣ y.1 * y.2),
                      w_fn y / ((y.1 * y.2 : ℕ) : ℝ) := by
    have hfib : (∑ x ∈ X0,
          ∑ y ∈ (S_fn N a t J).filter (fun y : ℕ × ℕ =>
            K < y.1 * y.2 ∧ R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
            (x.1 * x.2).gcd (y.1 * y.2) ≤ G ∧
            (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t),
            w_fn x * w_fn y * F_right N a q t (h * N) (x.1 * x.2) (y.1 * y.2) B I) =
        ∑ g ∈ GSet, ∑ x ∈ X0,
          ∑ y ∈ Y0.filter (fun y : ℕ × ℕ =>
            R ≤ G * (y.1 * y.2).lcm (x.1 * x.2) ∧ (y.1 * y.2).gcd (x.1 * x.2) = g),
            w_fn x * w_fn y * F_right N a q t (h * N) (x.1 * x.2) (y.1 * y.2) B I := by
      have h1 : ∀ x ∈ X0,
          (∑ y ∈ (S_fn N a t J).filter (fun y : ℕ × ℕ =>
              K < y.1 * y.2 ∧ R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
              (x.1 * x.2).gcd (y.1 * y.2) ≤ G ∧
              (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t),
              w_fn x * w_fn y * F_right N a q t (h * N) (x.1 * x.2) (y.1 * y.2) B I) =
          ∑ g ∈ GSet,
            ∑ y ∈ Y0.filter (fun y : ℕ × ℕ =>
              R ≤ G * (y.1 * y.2).lcm (x.1 * x.2) ∧ (y.1 * y.2).gcd (x.1 * x.2) = g),
              w_fn x * w_fn y * F_right N a q t (h * N) (x.1 * x.2) (y.1 * y.2) B I := by
        intro x _
        rw [← Finset.sum_fiberwise_of_maps_to
              (g := fun y : ℕ × ℕ => (x.1 * x.2).gcd (y.1 * y.2)) (t := GSet)]
        · refine Finset.sum_congr rfl ?_
          intro g hg
          congr 1
          ext y
          simp only [Y0, GSet, Finset.mem_filter, Nat.mem_divisors] at hg ⊢
          constructor
          · rintro ⟨⟨hyS, hKy, hRy, _, _⟩, hgy⟩
            exact ⟨⟨hyS, hKy⟩, by rwa [Nat.lcm_comm], by rwa [Nat.gcd_comm]⟩
          · rintro ⟨⟨hyS, hKy⟩, hRy, hgy⟩
            have hgy' : (x.1 * x.2).gcd (y.1 * y.2) = g := by rwa [Nat.gcd_comm]
            exact ⟨⟨hyS, hKy, by rwa [Nat.lcm_comm], hgy' ▸ hg.2, hgy' ▸ hg.1.1⟩, hgy'⟩
        · intro y hy
          simp only [GSet, Finset.mem_filter, Nat.mem_divisors] at hy ⊢
          exact ⟨⟨hy.2.2.2.2, by omega⟩, hy.2.2.2.1⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [hfib]
    refine Finset.sum_congr rfl ?_
    intro g hg
    have hg_le : g ≤ G := (Finset.mem_filter.mp hg).2
    have hg_dvd : g ∣ max q t - min q t := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hg).1
    have hstep_g : (∑ x ∈ X0,
          ∑ y ∈ Y0.filter (fun y : ℕ × ℕ =>
            R ≤ G * (y.1 * y.2).lcm (x.1 * x.2) ∧ (y.1 * y.2).gcd (x.1 * x.2) = g),
            w_fn x * w_fn y * F_right N a q t (h * N) (x.1 * x.2) (y.1 * y.2) B I) =
        ∑ x ∈ X0,
          ∑ y ∈ Y0.filter (fun y : ℕ × ℕ =>
            R ≤ G * (y.1 * y.2).lcm (x.1 * x.2) ∧ (y.1 * y.2).gcd (x.1 * x.2) = g),
            ∑ r ∈ IR,
              ∑ d₁ ∈ (N - a * q * r).divisors, ∑ d₂ ∈ (N - a * t * r).divisors,
                ∑ m₁ ∈ (Finset.Icc 1 N).filter (fun m₁ =>
                    d₁ ∣ m₁ ∧ B₁ < m₁ ∧ splitM1 m₁ g = m₁),
                  ∑ m₂ ∈ (Finset.Icc 1 (B₁ * G)).filter (fun m₂ =>
                      d₂ ∣ m₂ ∧ m₁.Coprime m₂ ∧ B < m₁ * m₂ ∧ splitM1 m₂ g ≤ B₁),
                    if m₁ ∣ x.1 * x.2 ∧ m₂ ∣ y.1 * y.2 then
                      (g : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) *
                        (ArithmeticFunction.moebius (m₁ / d₁) : ℝ) *
                        (ArithmeticFunction.moebius (m₂ / d₂) : ℝ) *
                        (w_fn x / ((x.1 * x.2 : ℕ) : ℝ)) *
                        (w_fn y / ((y.1 * y.2 : ℕ) : ℝ))
                    else 0 := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      have hxP := Finset.mem_filter.mp (Finset.mem_filter.mp hx).1
      have hx12 := Finset.mem_product.mp hxP.1
      have hk_pos : 1 ≤ x.1 * x.2 :=
        Nat.mul_pos (by have := (Finset.mem_Icc.mp hx12.1).1; omega)
          (by have := (Finset.mem_Icc.mp hx12.2).1; omega)
      have hk_le : x.1 * x.2 ≤ N := hxP.2.1
      have hcopk : (x.1 * x.2).Coprime (a * q) :=
        Nat.Coprime.coprime_dvd_right (dvd_mul_right (a * q) N) hxP.2.2
      refine Finset.sum_congr rfl ?_
      intro y hy
      have hy_f := Finset.mem_filter.mp hy
      have hyP := Finset.mem_filter.mp (Finset.mem_filter.mp hy_f.1).1
      have hy12 := Finset.mem_product.mp hyP.1
      have hl_pos : 1 ≤ y.1 * y.2 :=
        Nat.mul_pos (by have := (Finset.mem_Icc.mp hy12.1).1; omega)
          (by have := (Finset.mem_Icc.mp hy12.2).1; omega)
      have hcopl : (y.1 * y.2).Coprime (a * t) :=
        Nat.Coprime.coprime_dvd_right (dvd_mul_right (a * t) N) hyP.2.2
      have hgcd_eq : (x.1 * x.2).gcd (y.1 * y.2) = g := by
        rw [Nat.gcd_comm]; exact hy_f.2.2
      rw [F_right_eq_sum_r N a q t (h * N) (x.1 * x.2) (y.1 * y.2) G B I
            hD_pos hk_pos hk_le hl_pos hG hB1_pos hB1_le_B hcopk hcopl
            (hgcd_eq ▸ hg_dvd) (hgcd_eq ▸ hg_le) hI,
          hgcd_eq]
      have hrw : ∀ (S : ℝ),
          w_fn x * w_fn y * (((g : ℝ) / (((x.1 * x.2 : ℕ) : ℝ) * ((y.1 * y.2 : ℕ) : ℝ))) * S) =
            ((g : ℝ) * (w_fn x / ((x.1 * x.2 : ℕ) : ℝ)) * (w_fn y / ((y.1 * y.2 : ℕ) : ℝ))) * S := by
        intro S; ring
      rw [hrw]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d₁ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d₂ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m₁ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m₂ _ => ?_)
      split_ifs <;> ring
    rw [hstep_g]
    have hcomm_xy : ∀ (s : Finset ℕ) (f : ℕ × ℕ → ℕ × ℕ → ℕ → ℝ),
        (∑ x ∈ X0, ∑ y ∈ Y0.filter (fun y : ℕ × ℕ =>
            R ≤ G * (y.1 * y.2).lcm (x.1 * x.2) ∧ (y.1 * y.2).gcd (x.1 * x.2) = g),
          ∑ a ∈ s, f x y a) =
        ∑ a ∈ s, ∑ x ∈ X0, ∑ y ∈ Y0.filter (fun y : ℕ × ℕ =>
            R ≤ G * (y.1 * y.2).lcm (x.1 * x.2) ∧ (y.1 * y.2).gcd (x.1 * x.2) = g),
          f x y a := by
      intro s f
      calc ∑ x ∈ X0, ∑ y ∈ Y0.filter _, ∑ a ∈ s, f x y a
          = ∑ x ∈ X0, ∑ a ∈ s, ∑ y ∈ Y0.filter _, f x y a :=
            Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
        _ = ∑ a ∈ s, ∑ x ∈ X0, ∑ y ∈ Y0.filter _, f x y a := Finset.sum_comm
    refine (hcomm_xy IR _).trans (Finset.sum_congr rfl (fun r _ => ?_))
    refine (hcomm_xy (N - a * q * r).divisors _).trans (Finset.sum_congr rfl (fun d₁ _ => ?_))
    refine (hcomm_xy (N - a * t * r).divisors _).trans (Finset.sum_congr rfl (fun d₂ _ => ?_))
    refine (hcomm_xy _ _).trans (Finset.sum_congr rfl (fun m₁ _ => ?_))
    refine (hcomm_xy _ _).trans (Finset.sum_congr rfl (fun m₂ _ => ?_))
    conv_rhs => rw [Finset.mul_sum]
    have hadd_g : (∑ x ∈ X0,
          ∑ y ∈ Y0.filter (fun y : ℕ × ℕ =>
            R ≤ G * (y.1 * y.2).lcm (x.1 * x.2) ∧ (y.1 * y.2).gcd (x.1 * x.2) = g),
            if m₁ ∣ x.1 * x.2 ∧ m₂ ∣ y.1 * y.2 then
              (g : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) *
                (ArithmeticFunction.moebius (m₁ / d₁) : ℝ) *
                (ArithmeticFunction.moebius (m₂ / d₂) : ℝ) *
                (w_fn x / ((x.1 * x.2 : ℕ) : ℝ)) *
                (w_fn y / ((y.1 * y.2 : ℕ) : ℝ))
            else 0) =
        ∑ x ∈ X0.filter (fun x : ℕ × ℕ => m₁ ∣ x.1 * x.2 ∧ g ∣ x.1 * x.2),
          ((g : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) *
            (ArithmeticFunction.moebius (m₁ / d₁) : ℝ) *
            (ArithmeticFunction.moebius (m₂ / d₂) : ℝ)) *
          ((w_fn x / ((x.1 * x.2 : ℕ) : ℝ)) *
            ∑ y ∈ Y0.filter (fun y : ℕ × ℕ =>
              R ≤ G * (y.1 * y.2).lcm (x.1 * x.2) ∧
              (y.1 * y.2).gcd (x.1 * x.2) = g ∧ m₂ ∣ y.1 * y.2),
              w_fn y / ((y.1 * y.2 : ℕ) : ℝ)) := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro x _
      by_cases hxk : m₁ ∣ x.1 * x.2 ∧ g ∣ x.1 * x.2
      · rw [if_pos hxk, Finset.mul_sum, Finset.mul_sum]
        have hy_filt : Y0.filter (fun y : ℕ × ℕ =>
              R ≤ G * (y.1 * y.2).lcm (x.1 * x.2) ∧
              (y.1 * y.2).gcd (x.1 * x.2) = g ∧ m₂ ∣ y.1 * y.2) =
            (Y0.filter (fun y : ℕ × ℕ =>
              R ≤ G * (y.1 * y.2).lcm (x.1 * x.2) ∧
              (y.1 * y.2).gcd (x.1 * x.2) = g)).filter (fun y : ℕ × ℕ => m₂ ∣ y.1 * y.2) := by
          ext y; simp only [Finset.mem_filter]; tauto
        conv_rhs => rw [hy_filt, Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro y _
        by_cases hm2y : m₂ ∣ y.1 * y.2
        · rw [if_pos ⟨hxk.1, hm2y⟩, if_pos hm2y]; ring
        · rw [if_neg (fun h => hm2y h.2), if_neg hm2y]
      · rw [if_neg hxk]
        refine Finset.sum_eq_zero ?_
        intro y hy
        have hgy : (y.1 * y.2).gcd (x.1 * x.2) = g := (Finset.mem_filter.mp hy).2.2
        have hgk : g ∣ x.1 * x.2 := hgy ▸ Nat.gcd_dvd_right (y.1 * y.2) (x.1 * x.2)
        have hnot : ¬ (m₁ ∣ x.1 * x.2 ∧ m₂ ∣ y.1 * y.2) := fun h => hxk ⟨h.1, hgk⟩
        rw [if_neg hnot]
    exact hadd_g
  rw [hswap]
  set K_y : ℝ := (C_div * ((B₁ * G : ℕ) : ℝ) ^ δ) * (2 * (Real.log (N : ℝ)) ^ 2) *
      (7 * K_M * C_E * (((B₁ * G : ℕ) * (a * t * N) * N : ℕ) : ℝ) ^ δ *
        ((J : ℝ) / (2 * ((B₁ * G : ℕ) : ℝ))) ^ (-(47/100 : ℝ)))
  have hKy_nn : 0 ≤ K_y := by positivity
  have hbound_inner : ∀ g ∈ GSet, ∀ r ∈ IR,
      ∀ d₁ ∈ (N - a * q * r).divisors, ∀ d₂ ∈ (N - a * t * r).divisors,
      ∀ m₁ ∈ (Finset.Icc 1 N).filter (fun m₁ => d₁ ∣ m₁ ∧ B₁ < m₁ ∧ splitM1 m₁ g = m₁),
      ∀ m₂ ∈ (Finset.Icc 1 (B₁ * G)).filter (fun m₂ =>
          d₂ ∣ m₂ ∧ m₁.Coprime m₂ ∧ B < m₁ * m₂ ∧ splitM1 m₂ g ≤ B₁),
      |(g : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) *
        (ArithmeticFunction.moebius (m₁ / d₁) : ℝ) *
        (ArithmeticFunction.moebius (m₂ / d₂) : ℝ) *
        ∑ x ∈ X0.filter (fun x : ℕ × ℕ => m₁ ∣ x.1 * x.2 ∧ g ∣ x.1 * x.2),
          (w_fn x / ((x.1 * x.2 : ℕ) : ℝ)) *
            ∑ y ∈ Y0.filter (fun y : ℕ × ℕ =>
              R ≤ G * (y.1 * y.2).lcm (x.1 * x.2) ∧
              (y.1 * y.2).gcd (x.1 * x.2) = g ∧ m₂ ∣ y.1 * y.2),
              w_fn y / ((y.1 * y.2 : ℕ) : ℝ)| ≤
        ((d₁ : ℝ) / (m₁ : ℝ)) * ((d₂ : ℝ) / (m₂ : ℝ)) *
          (2 * (Real.log (N : ℝ)) ^ 2) * K_y := by
    intro g hg r _ d₁ hd₁ d₂ hd₂ m₁ hm₁ m₂ hm₂
    have hg_pos : 1 ≤ g := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hg).1
    have hg_le : g ≤ G := (Finset.mem_filter.mp hg).2
    have hm₁_f := Finset.mem_filter.mp hm₁
    have hm₁_pos : 1 ≤ m₁ := (Finset.mem_Icc.mp hm₁_f.1).1
    have hm₂_f := Finset.mem_filter.mp hm₂
    have hm₂_pos : 1 ≤ m₂ := (Finset.mem_Icc.mp hm₂_f.1).1
    have hcop12 : m₁.Coprime m₂ := hm₂_f.2.2.1
    have hsp2 : splitM1 m₂ g ≤ B₁ := hm₂_f.2.2.2.2
    have hM1_pos : 1 ≤ m₁.lcm g := Nat.lcm_pos hm₁_pos hg_pos
    have hM2_pos : 1 ≤ m₂.lcm g := Nat.lcm_pos hm₂_pos hg_pos
    have hM2_le : m₂.lcm g ≤ B₁ * G := lcm_le_mul_of_splitM1_le hm₂_pos hg_pos hg_le hsp2
    have hx_sum : |∑ x ∈ X0.filter (fun x : ℕ × ℕ => m₁ ∣ x.1 * x.2 ∧ g ∣ x.1 * x.2),
          (w_fn x / ((x.1 * x.2 : ℕ) : ℝ)) *
            ∑ y ∈ Y0.filter (fun y : ℕ × ℕ =>
              R ≤ G * (y.1 * y.2).lcm (x.1 * x.2) ∧
              (y.1 * y.2).gcd (x.1 * x.2) = g ∧ m₂ ∣ y.1 * y.2),
              w_fn y / ((y.1 * y.2 : ℕ) : ℝ)| ≤
        ((2 * (Real.log (N : ℝ)) ^ 2) / ((m₁.lcm g : ℕ) : ℝ)) *
          (K_y / ((m₂.lcm g : ℕ) : ℝ)) := by
      calc |∑ x ∈ X0.filter (fun x : ℕ × ℕ => m₁ ∣ x.1 * x.2 ∧ g ∣ x.1 * x.2), _|
          ≤ ∑ x ∈ X0.filter (fun x : ℕ × ℕ => m₁ ∣ x.1 * x.2 ∧ g ∣ x.1 * x.2),
              |(w_fn x / ((x.1 * x.2 : ℕ) : ℝ)) *
                ∑ y ∈ Y0.filter (fun y : ℕ × ℕ =>
                  R ≤ G * (y.1 * y.2).lcm (x.1 * x.2) ∧
                  (y.1 * y.2).gcd (x.1 * x.2) = g ∧ m₂ ∣ y.1 * y.2),
                  w_fn y / ((y.1 * y.2 : ℕ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x ∈ X0.filter (fun x : ℕ × ℕ => m₁ ∣ x.1 * x.2 ∧ g ∣ x.1 * x.2),
              (|w_fn x| / ((x.1 * x.2 : ℕ) : ℝ)) * (K_y / ((m₂.lcm g : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum ?_
            intro x hx
            have hx_f := Finset.mem_filter.mp hx
            have hxP := Finset.mem_filter.mp (Finset.mem_filter.mp hx_f.1).1
            have hx12 := Finset.mem_product.mp hxP.1
            have hk_pos : 1 ≤ x.1 * x.2 :=
              Nat.mul_pos (by have := (Finset.mem_Icc.mp hx12.1).1; omega)
                (by have := (Finset.mem_Icc.mp hx12.2).1; omega)
            have hk_le : x.1 * x.2 ≤ N := hxP.2.1
            rw [abs_mul, abs_div,
                abs_of_pos (by exact_mod_cast hk_pos : (0 : ℝ) < ((x.1 * x.2 : ℕ) : ℝ))]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hyb := y_sum_bound_right hKM hCE hCdiv hδ hM hEuler hDiv
              N a t J K G R B₁ (x.1 * x.2) g m₂ hN ha ht hG hR hk_pos hk_le hg_pos
              hx_f.2.2 hm₂_pos hM2_le hJ
            refine le_trans hyb (le_of_eq ?_)
            simp only [K_y]; ring
        _ = (∑ x ∈ X0.filter (fun x : ℕ × ℕ => m₁ ∣ x.1 * x.2 ∧ g ∣ x.1 * x.2),
              |w_fn x| / ((x.1 * x.2 : ℕ) : ℝ)) * (K_y / ((m₂.lcm g : ℕ) : ℝ)) := by
            rw [← Finset.sum_mul]
        _ ≤ ((2 * (Real.log (N : ℝ)) ^ 2) / ((m₁.lcm g : ℕ) : ℝ)) *
              (K_y / ((m₂.lcm g : ℕ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hsub_x : X0.filter (fun x : ℕ × ℕ => m₁ ∣ x.1 * x.2 ∧ g ∣ x.1 * x.2) ⊆
                ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun x : ℕ × ℕ =>
                  x.1 * x.2 ≤ N ∧ m₁.lcm g ∣ x.1 * x.2) := by
              intro x hx
              simp only [X0, S_fn, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx ⊢
              rcases hx with ⟨⟨⟨⟨hx1, hx2⟩, hxN, _⟩, _⟩, hm1x, hgx⟩
              exact ⟨⟨⟨by omega, hx1.2⟩, ⟨by omega, hx2.2⟩⟩, hxN, Nat.lcm_dvd hm1x hgx⟩
            calc ∑ x ∈ X0.filter (fun x : ℕ × ℕ => m₁ ∣ x.1 * x.2 ∧ g ∣ x.1 * x.2),
                    |w_fn x| / ((x.1 * x.2 : ℕ) : ℝ)
                ≤ ∑ x ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun x : ℕ × ℕ =>
                    x.1 * x.2 ≤ N ∧ m₁.lcm g ∣ x.1 * x.2),
                    |w_fn x| / ((x.1 * x.2 : ℕ) : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub_x (fun _ _ _ => by positivity)
              _ ≤ (2 * (Real.log (N : ℝ)) ^ 2) / ((m₁.lcm g : ℕ) : ℝ) :=
                  sum_y_dvd_w_le (m₁.lcm g) N hM1_pos hN
    have hμ1 : |(ArithmeticFunction.moebius (m₁ / d₁) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m₁ / d₁)
    have hμ2 : |(ArithmeticFunction.moebius (m₂ / d₂) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m₂ / d₂)
    have hcancel : (g : ℝ) / (((m₁.lcm g : ℕ) : ℝ) * ((m₂.lcm g : ℕ) : ℝ)) ≤
        1 / ((m₁ : ℝ) * (m₂ : ℝ)) := by
      have hle : m₁ * m₂ * g ≤ m₁.lcm g * m₂.lcm g := mul_le_lcm_mul_lcm hg_pos hcop12
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hle' : ((m₁ * m₂ * g : ℕ) : ℝ) ≤ ((m₁.lcm g * m₂.lcm g : ℕ) : ℝ) := by
        exact_mod_cast hle
      push_cast at hle'
      linarith
    have hcoeff : |(g : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) *
          (ArithmeticFunction.moebius (m₁ / d₁) : ℝ) *
          (ArithmeticFunction.moebius (m₂ / d₂) : ℝ)| ≤
        (g : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg g),
          abs_of_nonneg (Nat.cast_nonneg d₁),
          abs_of_nonneg (Nat.cast_nonneg d₂)]
      calc (g : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) *
              |(ArithmeticFunction.moebius (m₁ / d₁) : ℝ)| *
              |(ArithmeticFunction.moebius (m₂ / d₂) : ℝ)|
          ≤ (g : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) * 1 * 1 := by
            refine mul_le_mul ?_ hμ2 (abs_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left hμ1 (by positivity)
        _ = (g : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) := by ring
    rw [abs_mul]
    calc |(g : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) *
            (ArithmeticFunction.moebius (m₁ / d₁) : ℝ) *
            (ArithmeticFunction.moebius (m₂ / d₂) : ℝ)| *
          |∑ x ∈ X0.filter (fun x : ℕ × ℕ => m₁ ∣ x.1 * x.2 ∧ g ∣ x.1 * x.2), _|
        ≤ ((g : ℝ) * (d₁ : ℝ) * (d₂ : ℝ)) *
            (((2 * (Real.log (N : ℝ)) ^ 2) / ((m₁.lcm g : ℕ) : ℝ)) *
              (K_y / ((m₂.lcm g : ℕ) : ℝ))) :=
          mul_le_mul hcoeff hx_sum (abs_nonneg _) (by positivity)
      _ = ((d₁ : ℝ) * (d₂ : ℝ) * (2 * (Real.log (N : ℝ)) ^ 2) * K_y) *
            ((g : ℝ) / (((m₁.lcm g : ℕ) : ℝ) * ((m₂.lcm g : ℕ) : ℝ))) := by ring
      _ ≤ ((d₁ : ℝ) * (d₂ : ℝ) * (2 * (Real.log (N : ℝ)) ^ 2) * K_y) *
            (1 / ((m₁ : ℝ) * (m₂ : ℝ))) :=
          mul_le_mul_of_nonneg_left hcancel (by positivity)
      _ = ((d₁ : ℝ) / (m₁ : ℝ)) * ((d₂ : ℝ) / (m₂ : ℝ)) *
            (2 * (Real.log (N : ℝ)) ^ 2) * K_y := by ring
  have hsum_m1m2 : ∀ g ∈ GSet, ∀ r ∈ IR,
      ∀ d₁ ∈ (N - a * q * r).divisors, ∀ d₂ ∈ (N - a * t * r).divisors,
      |∑ m₁ ∈ (Finset.Icc 1 N).filter (fun m₁ => d₁ ∣ m₁ ∧ B₁ < m₁ ∧ splitM1 m₁ g = m₁),
        ∑ m₂ ∈ (Finset.Icc 1 (B₁ * G)).filter (fun m₂ =>
            d₂ ∣ m₂ ∧ m₁.Coprime m₂ ∧ B < m₁ * m₂ ∧ splitM1 m₂ g ≤ B₁),
          (g : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) *
            (ArithmeticFunction.moebius (m₁ / d₁) : ℝ) *
            (ArithmeticFunction.moebius (m₂ / d₂) : ℝ) *
            ∑ x ∈ X0.filter (fun x : ℕ × ℕ => m₁ ∣ x.1 * x.2 ∧ g ∣ x.1 * x.2),
              (w_fn x / ((x.1 * x.2 : ℕ) : ℝ)) *
                ∑ y ∈ Y0.filter (fun y : ℕ × ℕ =>
                  R ≤ G * (y.1 * y.2).lcm (x.1 * x.2) ∧
                  (y.1 * y.2).gcd (x.1 * x.2) = g ∧ m₂ ∣ y.1 * y.2),
                  w_fn y / ((y.1 * y.2 : ℕ) : ℝ)| ≤
        (2 * Real.log (N : ℝ)) * (2 * Real.log (N : ℝ)) *
          (2 * (Real.log (N : ℝ)) ^ 2) * K_y := by
    intro g hg r hr d₁ hd₁ d₂ hd₂
    have hd1_pos : 1 ≤ d₁ := Nat.pos_of_mem_divisors hd₁
    have hd2_pos : 1 ≤ d₂ := Nat.pos_of_mem_divisors hd₂
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ m₁ ∈ (Finset.Icc 1 N).filter (fun m₁ => d₁ ∣ m₁ ∧ B₁ < m₁ ∧ splitM1 m₁ g = m₁), |∑ m₂ ∈ _, _|
        ≤ ∑ m₁ ∈ (Finset.Icc 1 N).filter (fun m₁ => d₁ ∣ m₁ ∧ B₁ < m₁ ∧ splitM1 m₁ g = m₁),
            ∑ m₂ ∈ (Finset.Icc 1 (B₁ * G)).filter (fun m₂ =>
                d₂ ∣ m₂ ∧ m₁.Coprime m₂ ∧ B < m₁ * m₂ ∧ splitM1 m₂ g ≤ B₁),
              ((d₁ : ℝ) / (m₁ : ℝ)) * ((d₂ : ℝ) / (m₂ : ℝ)) *
                (2 * (Real.log (N : ℝ)) ^ 2) * K_y := by
          refine Finset.sum_le_sum (fun m₁ hm₁ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          exact Finset.sum_le_sum (fun m₂ hm₂ => hbound_inner g hg r hr d₁ hd₁ d₂ hd₂ m₁ hm₁ m₂ hm₂)
      _ ≤ ∑ m₁ ∈ (Finset.Icc 1 N).filter (fun m₁ => d₁ ∣ m₁ ∧ B₁ < m₁ ∧ splitM1 m₁ g = m₁),
            ((d₁ : ℝ) / (m₁ : ℝ)) * (2 * Real.log (N : ℝ)) *
              (2 * (Real.log (N : ℝ)) ^ 2) * K_y := by
          refine Finset.sum_le_sum (fun m₁ _ => ?_)
          have hsub2 : (Finset.Icc 1 (B₁ * G)).filter (fun m₂ =>
                d₂ ∣ m₂ ∧ m₁.Coprime m₂ ∧ B < m₁ * m₂ ∧ splitM1 m₂ g ≤ B₁) ⊆
              (Finset.Icc 1 (B₁ * G)).filter (fun m₂ => d₂ ∣ m₂) := by
            intro m₂ hm₂
            simp only [Finset.mem_filter] at hm₂ ⊢
            exact ⟨hm₂.1, hm₂.2.1⟩
          calc ∑ m₂ ∈ (Finset.Icc 1 (B₁ * G)).filter (fun m₂ =>
                  d₂ ∣ m₂ ∧ m₁.Coprime m₂ ∧ B < m₁ * m₂ ∧ splitM1 m₂ g ≤ B₁),
                ((d₁ : ℝ) / (m₁ : ℝ)) * ((d₂ : ℝ) / (m₂ : ℝ)) *
                  (2 * (Real.log (N : ℝ)) ^ 2) * K_y
              ≤ ∑ m₂ ∈ (Finset.Icc 1 (B₁ * G)).filter (fun m₂ => d₂ ∣ m₂),
                  ((d₁ : ℝ) / (m₁ : ℝ)) * ((d₂ : ℝ) / (m₂ : ℝ)) *
                    (2 * (Real.log (N : ℝ)) ^ 2) * K_y :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)
            _ = (((d₁ : ℝ) / (m₁ : ℝ)) * (2 * (Real.log (N : ℝ)) ^ 2) * K_y) *
                  ∑ m₂ ∈ (Finset.Icc 1 (B₁ * G)).filter (fun m₂ => d₂ ∣ m₂),
                    (d₂ : ℝ) / (m₂ : ℝ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun _ _ => by ring)
            _ ≤ (((d₁ : ℝ) / (m₁ : ℝ)) * (2 * (Real.log (N : ℝ)) ^ 2) * K_y) *
                  (2 * Real.log (N : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (sum_div_harmonic_le d₂ (B₁ * G) N hd2_pos hB1G_le_N hN) (by positivity)
            _ = ((d₁ : ℝ) / (m₁ : ℝ)) * (2 * Real.log (N : ℝ)) *
                  (2 * (Real.log (N : ℝ)) ^ 2) * K_y := by ring
      _ ≤ ∑ m₁ ∈ (Finset.Icc 1 N).filter (fun m₁ => d₁ ∣ m₁),
            ((d₁ : ℝ) / (m₁ : ℝ)) * (2 * Real.log (N : ℝ)) *
              (2 * (Real.log (N : ℝ)) ^ 2) * K_y := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro m₁ hm₁
          simp only [Finset.mem_filter] at hm₁ ⊢
          exact ⟨hm₁.1, hm₁.2.1⟩
      _ = (∑ m₁ ∈ (Finset.Icc 1 N).filter (fun m₁ => d₁ ∣ m₁), (d₁ : ℝ) / (m₁ : ℝ)) *
            ((2 * Real.log (N : ℝ)) * (2 * (Real.log (N : ℝ)) ^ 2) * K_y) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ (2 * Real.log (N : ℝ)) *
            ((2 * Real.log (N : ℝ)) * (2 * (Real.log (N : ℝ)) ^ 2) * K_y) :=
          mul_le_mul_of_nonneg_right
            (sum_div_harmonic_le d₁ N N hd1_pos le_rfl hN) (by positivity)
      _ = (2 * Real.log (N : ℝ)) * (2 * Real.log (N : ℝ)) *
            (2 * (Real.log (N : ℝ)) ^ 2) * K_y := by ring
  set M_bound : ℝ := (2 * Real.log (N : ℝ)) * (2 * Real.log (N : ℝ)) *
      (2 * (Real.log (N : ℝ)) ^ 2) * K_y
  have hM_nn : 0 ≤ M_bound := by positivity
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc ∑ g ∈ GSet, |∑ r ∈ IR, _|
      ≤ ∑ _g ∈ GSet, (R : ℝ) * (C_div * (N : ℝ) ^ δ) * (C_div * (N : ℝ) ^ δ) * M_bound := by
        refine Finset.sum_le_sum (fun g hg => ?_)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        calc ∑ r ∈ IR, |∑ d₁ ∈ _, _|
            ≤ ∑ _r ∈ IR, (C_div * (N : ℝ) ^ δ) * (C_div * (N : ℝ) ^ δ) * M_bound := by
              refine Finset.sum_le_sum (fun r hr => ?_)
              have hrI : r ∈ I := (Finset.mem_filter.mp hr).1
              have ⟨hraq, hrat⟩ := hI r hrI
              have hAr_pos : 1 ≤ N - a * q * r := by
                have : a * q * r < N := by linarith
                omega
              have hBr_pos : 1 ≤ N - a * t * r := by
                have : a * t * r < N := by linarith
                omega
              have hd1_card : ((N - a * q * r).divisors.card : ℝ) ≤ C_div * (N : ℝ) ^ δ :=
                le_trans (hDiv _ hAr_pos)
                  (mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.sub_le N _) (le_of_lt hδ))
                    (le_of_lt hCdiv))
              have hd2_card : ((N - a * t * r).divisors.card : ℝ) ≤ C_div * (N : ℝ) ^ δ :=
                le_trans (hDiv _ hBr_pos)
                  (mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.sub_le N _) (le_of_lt hδ))
                    (le_of_lt hCdiv))
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
              calc ∑ d₁ ∈ (N - a * q * r).divisors, |∑ d₂ ∈ _, _|
                  ≤ ∑ _d₁ ∈ (N - a * q * r).divisors,
                      ((N - a * t * r).divisors.card : ℝ) * M_bound := by
                    refine Finset.sum_le_sum (fun d₁ hd₁ => ?_)
                    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
                    calc ∑ d₂ ∈ (N - a * t * r).divisors, |∑ m₁ ∈ _, _|
                        ≤ ∑ _d₂ ∈ (N - a * t * r).divisors, M_bound :=
                          Finset.sum_le_sum (fun d₂ hd₂ => hsum_m1m2 g hg r hr d₁ hd₁ d₂ hd₂)
                      _ = ((N - a * t * r).divisors.card : ℝ) * M_bound := by
                          rw [Finset.sum_const, nsmul_eq_mul]
                _ = ((N - a * q * r).divisors.card : ℝ) *
                      (((N - a * t * r).divisors.card : ℝ) * M_bound) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (C_div * (N : ℝ) ^ δ) * ((C_div * (N : ℝ) ^ δ) * M_bound) :=
                    mul_le_mul hd1_card (mul_le_mul_of_nonneg_right hd2_card hM_nn)
                      (by positivity) (by positivity)
                _ = (C_div * (N : ℝ) ^ δ) * (C_div * (N : ℝ) ^ δ) * M_bound := by ring
          _ = (IR.card : ℝ) * ((C_div * (N : ℝ) ^ δ) * (C_div * (N : ℝ) ^ δ) * M_bound) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (R : ℝ) * ((C_div * (N : ℝ) ^ δ) * (C_div * (N : ℝ) ^ δ) * M_bound) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hIR_le : IR.card ≤ R := le_trans (Finset.card_filter_le _ _) hI_card
              exact_mod_cast hIR_le
          _ = (R : ℝ) * (C_div * (N : ℝ) ^ δ) * (C_div * (N : ℝ) ^ δ) * M_bound := by ring
    _ = (GSet.card : ℝ) * ((R : ℝ) * (C_div * (N : ℝ) ^ δ) * (C_div * (N : ℝ) ^ δ) * M_bound) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((max q t - min q t).divisors.card : ℝ) *
          ((R : ℝ) * (C_div * (N : ℝ) ^ δ) * (C_div * (N : ℝ) ^ δ) * M_bound) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Finset.card_filter_le _ _
    _ = ((max q t - min q t).divisors.card : ℝ) * (R : ℝ) *
          (C_div * (N : ℝ) ^ δ) * (C_div * (N : ℝ) ^ δ) *
          (2 * Real.log (N : ℝ)) * (2 * Real.log (N : ℝ)) *
          (2 * (Real.log (N : ℝ)) ^ 2) *
          (C_div * ((B₁ * G : ℕ) : ℝ) ^ δ) * (2 * (Real.log (N : ℝ)) ^ 2) *
          (7 * K_M * C_E * (((B₁ * G : ℕ) * (a * t * N) * N : ℕ) : ℝ) ^ δ *
            ((J : ℝ) / (2 * ((B₁ * G : ℕ) : ℝ))) ^ (-(47/100 : ℝ))) := by
        dsimp only [M_bound, K_y]; ring

end AlpogeAquilaRightGap

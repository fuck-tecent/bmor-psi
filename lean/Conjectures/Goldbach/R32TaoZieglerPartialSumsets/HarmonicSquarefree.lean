import Conjectures.Goldbach.R32TaoZieglerPartialSumsets.ArithmeticPrep

open Finset BigOperators

namespace TZPS

noncomputable def sqfHarmonic (W u : ℕ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 u).filter (fun d => Squarefree d ∧ Nat.Coprime d W), (1 : ℝ) / (d.totient : ℝ)

/-- Multiplicative convolution kernel `hConv W`: `h(p) = 1/(p(p-1))`, `h(p^2) = -1/(p(p-1))`,
`h(p^e) = 0` for `e >= 3`, supported on integers coprime to `W`. -/
noncomputable def hConv (W b : ℕ) : ℝ :=
  if b = 0 ∨ ¬ Nat.Coprime b W ∨ ∃ p ∈ b.primeFactors, 3 ≤ b.factorization p then 0
  else ∏ p ∈ b.primeFactors,
    if b.factorization p = 1 then 1 / ((p : ℝ) * ((p : ℝ) - 1))
    else -1 / ((p : ℝ) * ((p : ℝ) - 1))

lemma hConv_one (W : ℕ) : hConv W 1 = 1 := by
  unfold hConv
  simp

lemma hConv_prime_pow {W p e : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p W) :
    hConv W (p ^ e) =
      if e = 0 then 1
      else if e = 1 then 1 / ((p : ℝ) * ((p : ℝ) - 1))
      else if e = 2 then -1 / ((p : ℝ) * ((p : ℝ) - 1))
      else 0 := by
  rcases e with _ | _ | _ | e
  · simp [hConv_one]
  · show hConv W (p ^ 1) = _
    unfold hConv
    have hp0 : p ^ 1 ≠ 0 := by simp [hp.ne_zero]
    have hpf : (p ^ 1).primeFactors = {p} := by simp [hp.primeFactors]
    have hfac : (p ^ 1).factorization p = 1 := by
      rw [pow_one]; exact hp.factorization_self
    have hno3 : ¬ ∃ q ∈ (p ^ 1).primeFactors, 3 ≤ (p ^ 1).factorization q := by
      rw [hpf]; rintro ⟨q, hq, h3⟩; rw [mem_singleton.mp hq, hfac] at h3; omega
    have hcop1 : Nat.Coprime (p ^ 1) W := by simpa using hcop
    have hnc : ¬ (p ^ 1 = 0 ∨ ¬ (p ^ 1).Coprime W ∨ ∃ q ∈ (p ^ 1).primeFactors, 3 ≤ (p ^ 1).factorization q) := by
      rintro (h | h | h)
      · exact hp0 h
      · exact h hcop1
      · exact hno3 h
    simp only [hnc, ↓reduceIte]
    rw [hpf, Finset.prod_singleton, hfac]
    simp
  · show hConv W (p ^ 2) = _
    unfold hConv
    have hp0 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
    have hpf : (p ^ 2).primeFactors = {p} := by
      rw [Nat.primeFactors_pow p (by omega : 2 ≠ 0), hp.primeFactors]
    have hfac : (p ^ 2).factorization p = 2 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]
    have hno3 : ¬ ∃ q ∈ (p ^ 2).primeFactors, 3 ≤ (p ^ 2).factorization q := by
      rw [hpf]; rintro ⟨q, hq, h3⟩; rw [mem_singleton.mp hq, hfac] at h3; omega
    have hcop2 : Nat.Coprime (p ^ 2) W := hcop.pow_left 2
    have hnc : ¬ (p ^ 2 = 0 ∨ ¬ (p ^ 2).Coprime W ∨ ∃ q ∈ (p ^ 2).primeFactors, 3 ≤ (p ^ 2).factorization q) := by
      rintro (h | h | h)
      · exact hp0 h
      · exact h hcop2
      · exact hno3 h
    simp only [hnc, ↓reduceIte]
    rw [hpf, Finset.prod_singleton, hfac]
    simp
  · unfold hConv
    have h3 : ∃ q ∈ (p ^ (e + 3)).primeFactors, 3 ≤ (p ^ (e + 3)).factorization q := by
      refine ⟨p, ?_, ?_⟩
      · rw [Nat.primeFactors_pow p (by omega), hp.primeFactors]; simp
      · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]; omega
    have hc : p ^ (e + 3) = 0 ∨ ¬ (p ^ (e + 3)).Coprime W ∨ ∃ q ∈ (p ^ (e + 3)).primeFactors, 3 ≤ (p ^ (e + 3)).factorization q :=
      Or.inr (Or.inr h3)
    simp only [hc, ↓reduceIte]
    simp

lemma hConv_mul_coprime {W a b : ℕ} (hcop : Nat.Coprime a b) :
    hConv W (a * b) = hConv W a * hConv W b := by
  by_cases ha : a = 0
  · subst ha; simp [hConv]
  by_cases hb : b = 0
  · subst hb; simp [hConv]
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have hdisj : Disjoint a.primeFactors b.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpa hpb
    exact (Nat.prime_of_mem_primeFactors hpa).not_dvd_one
      (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb))
  have hfac_a : ∀ p ∈ a.primeFactors, (a * b).factorization p = a.factorization p := by
    intro p hp
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
    have hnb : p ∉ b.primeFactors := Finset.disjoint_left.mp hdisj hp
    have h0 : b.factorization p = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    omega
  have hfac_b : ∀ p ∈ b.primeFactors, (a * b).factorization p = b.factorization p := by
    intro p hp
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
    have hna : p ∉ a.primeFactors := Finset.disjoint_right.mp hdisj hp
    have h0 : a.factorization p = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    omega
  have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors := Nat.primeFactors_mul ha hb
  by_cases hcW : Nat.Coprime a W ∧ Nat.Coprime b W
  · have hcWab : Nat.Coprime (a * b) W := hcW.1.mul_left hcW.2
    by_cases h3a : ∃ p ∈ a.primeFactors, 3 ≤ a.factorization p
    · have h3ab : ∃ p ∈ (a * b).primeFactors, 3 ≤ (a * b).factorization p := by
        obtain ⟨p, hp, h3⟩ := h3a
        exact ⟨p, hpf ▸ mem_union_left _ hp, by rw [hfac_a p hp]; exact h3⟩
      unfold hConv
      have hc1 : a * b = 0 ∨ ¬ (a * b).Coprime W ∨ ∃ p ∈ (a * b).primeFactors, 3 ≤ (a * b).factorization p :=
        Or.inr (Or.inr h3ab)
      have hc2 : a = 0 ∨ ¬ a.Coprime W ∨ ∃ p ∈ a.primeFactors, 3 ≤ a.factorization p :=
        Or.inr (Or.inr h3a)
      simp only [hc1, hc2, ↓reduceIte, zero_mul]
    · by_cases h3b : ∃ p ∈ b.primeFactors, 3 ≤ b.factorization p
      · have h3ab : ∃ p ∈ (a * b).primeFactors, 3 ≤ (a * b).factorization p := by
          obtain ⟨p, hp, h3⟩ := h3b
          exact ⟨p, hpf ▸ mem_union_right _ hp, by rw [hfac_b p hp]; exact h3⟩
        unfold hConv
        have hc1 : a * b = 0 ∨ ¬ (a * b).Coprime W ∨ ∃ p ∈ (a * b).primeFactors, 3 ≤ (a * b).factorization p :=
          Or.inr (Or.inr h3ab)
        have hc2 : b = 0 ∨ ¬ b.Coprime W ∨ ∃ p ∈ b.primeFactors, 3 ≤ b.factorization p :=
          Or.inr (Or.inr h3b)
        simp only [hc1, hc2, ↓reduceIte, mul_zero]
      · have h3ab : ¬ ∃ p ∈ (a * b).primeFactors, 3 ≤ (a * b).factorization p := by
          rintro ⟨p, hp, h3⟩
          rw [hpf, mem_union] at hp
          rcases hp with hpa | hpb
          · exact h3a ⟨p, hpa, by rw [← hfac_a p hpa]; exact h3⟩
          · exact h3b ⟨p, hpb, by rw [← hfac_b p hpb]; exact h3⟩
        unfold hConv
        have hnc1 : ¬ (a * b = 0 ∨ ¬ (a * b).Coprime W ∨ ∃ p ∈ (a * b).primeFactors, 3 ≤ (a * b).factorization p) := by
          rintro (h | h | h); exact hab h; exact h hcWab; exact h3ab h
        have hnc2 : ¬ (a = 0 ∨ ¬ a.Coprime W ∨ ∃ p ∈ a.primeFactors, 3 ≤ a.factorization p) := by
          rintro (h | h | h); exact ha h; exact h hcW.1; exact h3a h
        have hnc3 : ¬ (b = 0 ∨ ¬ b.Coprime W ∨ ∃ p ∈ b.primeFactors, 3 ≤ b.factorization p) := by
          rintro (h | h | h); exact hb h; exact h hcW.2; exact h3b h
        simp only [hnc1, hnc2, hnc3, ↓reduceIte]
        rw [hpf, Finset.prod_union hdisj]
        congr 1
        · refine Finset.prod_congr rfl fun p hp => by rw [hfac_a p hp]
        · refine Finset.prod_congr rfl fun p hp => by rw [hfac_b p hp]
  · have hnc : ¬ Nat.Coprime (a * b) W := fun h =>
      hcW ⟨h.coprime_dvd_left (dvd_mul_right a b), h.coprime_dvd_left (dvd_mul_left b a)⟩
    unfold hConv
    have hc1 : a * b = 0 ∨ ¬ (a * b).Coprime W ∨ ∃ p ∈ (a * b).primeFactors, 3 ≤ (a * b).factorization p :=
      Or.inr (Or.inl hnc)
    simp only [hc1, ↓reduceIte]
    by_cases hca : Nat.Coprime a W
    · have hcb : ¬ Nat.Coprime b W := fun h => hcW ⟨hca, h⟩
      have hc2 : b = 0 ∨ ¬ b.Coprime W ∨ ∃ p ∈ b.primeFactors, 3 ≤ b.factorization p := Or.inr (Or.inl hcb)
      simp only [hc2, ↓reduceIte, mul_zero]
    · have hc2 : a = 0 ∨ ¬ a.Coprime W ∨ ∃ p ∈ a.primeFactors, 3 ≤ a.factorization p := Or.inr (Or.inl hca)
      simp only [hc2, ↓reduceIte, zero_mul]

lemma sum_divisors_hConv_prime_pow {W p e : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p W) :
    (∑ b ∈ (p ^ e).divisors, hConv W b / (((p ^ e / b : ℕ) : ℝ))) =
      if e ≤ 1 then 1 / ((p ^ e).totient : ℝ) else 0 := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hterm : ∀ i ∈ Finset.range (e + 1),
      hConv W (p ^ i) / (((p ^ e / p ^ i : ℕ) : ℝ)) =
      hConv W (p ^ i) / ((p : ℝ) ^ (e - i)) := by
    intro i hi
    have hie : i ≤ e := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [Nat.pow_div hie hp.pos, Nat.cast_pow]
  rw [Finset.sum_congr rfl hterm]
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1R : (p : ℝ) - 1 ≠ 0 := by linarith
  rcases e with _ | _ | e
  · simp [hConv_one]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, hConv_prime_pow hp hcop,
      Nat.totient_prime hp, le_refl, ↓reduceIte, one_ne_zero]
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    field_simp [hpR, hp1R]
    ring
  · have hsplit : ∀ f : ℕ → ℝ, (∀ i, 3 ≤ i → f i = 0) →
        (∑ i ∈ Finset.range (e + 3), f i) = f 0 + f 1 + f 2 := by
      intro f hf
      have hsub : Finset.range 3 ⊆ Finset.range (e + 3) := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub (fun i _ hi => hf i (by simp only [mem_range] at hi; omega))]
      simp [Finset.sum_range_succ]
    rw [hsplit _ (fun i hi => by
      rw [hConv_prime_pow hp hcop]
      split_ifs with h0 h1 h2
      · omega
      · omega
      · omega
      · simp)]
    simp only [hConv_prime_pow hp hcop, Nat.sub_zero, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero,
      Nat.reduceEqDiff, show ¬ e + 2 ≤ 1 by omega]
    have hpow1 : (p : ℝ) ^ (e + 2) = (p : ℝ) ^ 2 * (p : ℝ) ^ e := by rw [← pow_add, add_comm]
    have hpow2 : (p : ℝ) ^ (e + 2 - 1) = (p : ℝ) * (p : ℝ) ^ e := by
      rw [show e + 2 - 1 = 1 + e by omega, pow_add, pow_one]
    have hpow3 : (p : ℝ) ^ (e + 2 - 2) = (p : ℝ) ^ e := by rw [show e + 2 - 2 = e by omega]
    rw [hpow1, hpow2, hpow3]
    have hpe : (p : ℝ) ^ e ≠ 0 := pow_ne_zero e hpR
    field_simp [hpR, hp1R, hpe]
    ring

lemma sum_divisors_hConv {W n : ℕ} (hn : 1 ≤ n) (hcop : Nat.Coprime n W) :
    (∑ b ∈ n.divisors, hConv W b / (((n / b : ℕ) : ℝ))) =
      if Squarefree n then (1 : ℝ) / (n.totient : ℝ) else 0 := by
  have hn0 : n ≠ 0 := by omega
  induction hcard : n.primeFactors.card generalizing n with
  | zero =>
    have hpf : n.primeFactors = ∅ := Finset.card_eq_zero.mp hcard
    have hn1 : n = 1 := by
      have h := Nat.prod_factorization_pow_eq_self hn0
      simp only [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_empty] at h
      exact h.symm
    subst hn1; simp [hConv_one]
  | succ k ih =>
    have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hne
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    set e := n.factorization p
    have he_pos : 1 ≤ e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
    have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
    set m := n / p ^ e
    have hmul : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
    have hm0 : m ≠ 0 := by intro h; rw [h, mul_zero] at hmul; exact hn0 hmul.symm
    have hpm_cop : Nat.Coprime (p ^ e) m := by
      refine Nat.Coprime.pow_left e ?_
      rw [hpp.coprime_iff_not_dvd]
      intro hpm
      have hd1 : p ^ (e + 1) ∣ n := by
        rw [← hmul, pow_succ]
        exact Nat.mul_dvd_mul_left (p ^ e) hpm
      have hle := (hpp.pow_dvd_iff_le_factorization hn0).mp hd1
      omega
    have hcop_p : Nat.Coprime p W := hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
    have hcop_m : Nat.Coprime m W := hcop.coprime_dvd_left ⟨p ^ e, by rw [mul_comm]; exact hmul.symm⟩
    have hpf_pe : (p ^ e).primeFactors = {p} := by
      rw [Nat.primeFactors_pow p (by omega), hpp.primeFactors]
    have hp_not_m : p ∉ m.primeFactors := by
      intro hmem
      have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hmem
      have h1 : p ∣ p ^ e := dvd_pow_self p (by omega)
      exact hpp.not_dvd_one (hpm_cop.gcd_eq_one ▸ Nat.dvd_gcd h1 hpm)
    have hcard_m : m.primeFactors.card = k := by
      have hpf_eq : n.primeFactors = insert p m.primeFactors := by
        rw [← hmul, Nat.primeFactors_mul (pow_ne_zero e hpp.ne_zero) hm0, hpf_pe, singleton_union]
      rw [hpf_eq, Finset.card_insert_of_notMem hp_not_m] at hcard
      omega
    -- Factor divisor sum over `n = p^e * m` using `Nat.Coprime (p^e) m`
    have hdiv_prod : n.divisors = ((p ^ e).divisors ×ˢ m.divisors).image (fun x => x.1 * x.2) := by
      rw [← hmul]
      ext d
      simp only [Nat.mem_divisors, mem_image, mem_product]
      constructor
      · rintro ⟨hd, _⟩
        refine ⟨(Nat.gcd d (p ^ e), Nat.gcd d m),
          ⟨⟨Nat.gcd_dvd_right _ _, pow_ne_zero e hpp.ne_zero⟩, ⟨Nat.gcd_dvd_right _ _, hm0⟩⟩, ?_⟩
        exact (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hpm_cop).mpr hd
      · rintro ⟨⟨a, b⟩, ⟨⟨ha, _⟩, ⟨hb, _⟩⟩, rfl⟩
        exact ⟨Nat.mul_dvd_mul ha hb, mul_ne_zero (pow_ne_zero e hpp.ne_zero) hm0⟩
    have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ↑((p ^ e).divisors ×ˢ m.divisors) := by
      intro x hx y hy heq
      obtain ⟨hx1, hx2⟩ := mem_product.mp (Finset.mem_coe.mp hx)
      obtain ⟨hy1, hy2⟩ := mem_product.mp (Finset.mem_coe.mp hy)
      dsimp only at heq
      have hax : Nat.Coprime x.1 y.2 := hpm_cop.coprime_dvd_left (Nat.dvd_of_mem_divisors hx1) |>.coprime_dvd_right (Nat.dvd_of_mem_divisors hy2)
      have hay : Nat.Coprime y.1 x.2 := hpm_cop.coprime_dvd_left (Nat.dvd_of_mem_divisors hy1) |>.coprime_dvd_right (Nat.dvd_of_mem_divisors hx2)
      have h1 : x.1 ∣ y.1 := hax.dvd_of_dvd_mul_right ⟨x.2, heq.symm⟩
      have h2 : y.1 ∣ x.1 := hay.dvd_of_dvd_mul_right ⟨y.2, heq⟩
      have hfst : x.1 = y.1 := Nat.dvd_antisymm h1 h2
      have hsnd : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hx1) (by rw [← hfst] at heq; exact heq)
      exact Prod.ext hfst hsnd
    rw [hdiv_prod, Finset.sum_image hinj, Finset.sum_product]
    have hterm : ∀ a ∈ (p ^ e).divisors, ∀ b ∈ m.divisors,
        hConv W (a * b) / (((n / (a * b) : ℕ) : ℝ)) =
        (hConv W a / (((p ^ e / a : ℕ) : ℝ))) * (hConv W b / (((m / b : ℕ) : ℝ))) := by
      intro a ha b hb
      have had := Nat.dvd_of_mem_divisors ha
      have hbd := Nat.dvd_of_mem_divisors hb
      have hab_cop : Nat.Coprime a b := hpm_cop.coprime_dvd_left had |>.coprime_dvd_right hbd
      have hdiv_eq : n / (a * b) = (p ^ e / a) * (m / b) := by
        have h1 : a * b * ((p ^ e / a) * (m / b)) = n := by
          calc
            a * b * ((p ^ e / a) * (m / b)) = (a * (p ^ e / a)) * (b * (m / b)) := by ring
            _ = p ^ e * m := by rw [Nat.mul_div_cancel' had, Nat.mul_div_cancel' hbd]
            _ = n := hmul
        exact (Nat.div_eq_of_eq_mul_right (Nat.mul_pos (Nat.pos_of_mem_divisors ha) (Nat.pos_of_mem_divisors hb)) h1.symm)
      rw [hConv_mul_coprime hab_cop, hdiv_eq, Nat.cast_mul]
      ring
    have hsum_eq : (∑ a ∈ (p ^ e).divisors, ∑ b ∈ m.divisors, hConv W (a * b) / (((n / (a * b) : ℕ) : ℝ))) =
        (∑ a ∈ (p ^ e).divisors, hConv W a / (((p ^ e / a : ℕ) : ℝ))) *
          (∑ b ∈ m.divisors, hConv W b / (((m / b : ℕ) : ℝ))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b hb => hterm a ha b hb
    rw [hsum_eq, sum_divisors_hConv_prime_pow hpp hcop_p, ih (Nat.pos_of_ne_zero hm0) hcop_m hm0 hcard_m]
    have hsq_iff : Squarefree n ↔ e ≤ 1 ∧ Squarefree m := by
      rw [← hmul, Nat.squarefree_mul_iff]
      constructor
      · rintro ⟨_, hsq_pe, hsqm⟩
        refine ⟨?_, hsqm⟩
        by_contra h2
        have hpp2 : p * p ∣ p ^ e := by
          rw [← sq]; exact Nat.pow_dvd_pow p (by omega)
        exact (Nat.squarefree_iff_prime_squarefree.mp hsq_pe p hpp) hpp2
      · rintro ⟨he1, hsqm⟩
        refine ⟨hpm_cop, ?_, hsqm⟩
        have : e = 1 := by omega
        rw [this, pow_one]
        exact hpp.squarefree
    by_cases hsq : Squarefree n
    · obtain ⟨he1, hsqm⟩ := hsq_iff.mp hsq
      simp only [hsq, he1, hsqm, ↓reduceIte]
      rw [← hmul, Nat.totient_mul hpm_cop, Nat.cast_mul]
      ring
    · simp only [hsq, ↓reduceIte]
      by_cases he1 : e ≤ 1
      · have hnsqm : ¬ Squarefree m := fun h => hsq (hsq_iff.mpr ⟨he1, h⟩)
        simp only [he1, hnsqm, ↓reduceIte, mul_zero]
      · simp only [he1, ↓reduceIte, zero_mul]

/-- Tail bound `∑_{b} |hConv W b| * b^(1/4) <= exp 16` over any finite set of `b` with `b <= B`. -/
lemma sum_abs_hConv_rpow_le (W : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∑ s ∈ P.powerset, ∑ t ∈ (P \ s).powerset,
      |hConv W ((∏ p ∈ s, p) * (∏ p ∈ t, p ^ 2))| *
        (((∏ p ∈ s, p) * (∏ p ∈ t, p ^ 2) : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ≤ Real.exp 16 := by
  have hprod_eq : (∑ s ∈ P.powerset, ∑ t ∈ (P \ s).powerset,
      |hConv W ((∏ p ∈ s, p) * (∏ p ∈ t, p ^ 2))| *
        (((∏ p ∈ s, p) * (∏ p ∈ t, p ^ 2) : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ≤
      ∏ p ∈ P, (1 + (p : ℝ) ^ (1 / 4 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) +
        (p : ℝ) ^ (1 / 2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
    -- Express RHS via trinomial expansion over `s ⊆ P` and `t ⊆ P \ s`
    have htrinom : ∀ (Q : Finset ℕ) (f g : ℕ → ℝ),
        (∏ p ∈ Q, (1 + f p + g p)) =
        ∑ s ∈ Q.powerset, ∑ t ∈ (Q \ s).powerset, (∏ p ∈ s, f p) * (∏ p ∈ t, g p) := by
      intro Q f g
      induction Q using Finset.induction_on with
      | empty => simp
      | insert a Q ha ih =>
        rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
        · rw [Finset.sum_image]
          · have h1 : ∀ s ∈ Q.powerset,
                (∑ t ∈ (insert a Q \ s).powerset, (∏ p ∈ s, f p) * (∏ p ∈ t, g p)) =
                (∑ t ∈ (Q \ s).powerset, (∏ p ∈ s, f p) * (∏ p ∈ t, g p)) +
                g a * (∑ t ∈ (Q \ s).powerset, (∏ p ∈ s, f p) * (∏ p ∈ t, g p)) := by
              intro s hs
              have has : a ∉ s := fun h => ha (Finset.mem_powerset.mp hs h)
              have hsd : insert a Q \ s = insert a (Q \ s) := by
                ext x; simp only [mem_sdiff, mem_insert]
                by_cases hxa : x = a <;> simp [hxa, has]
              have han : a ∉ Q \ s := fun h => ha (mem_sdiff.mp h).1
              rw [hsd, Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
              · congr 1
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t ht => ?_
                have hat : a ∉ t := fun h => han (Finset.mem_powerset.mp ht h)
                rw [Finset.prod_insert hat]; ring
              · intro t1 ht1 t2 ht2 heq
                have h1 := congrArg (fun u => u.erase a) heq
                simpa [Finset.erase_insert (fun h => han (Finset.mem_powerset.mp ht1 h)),
                       Finset.erase_insert (fun h => han (Finset.mem_powerset.mp ht2 h))] using h1
              · rw [Finset.disjoint_left]; intro t ht1 ht2
                obtain ⟨u, _, rfl⟩ := mem_image.mp ht2
                exact han (Finset.mem_powerset.mp ht1 (mem_insert_self a u))
            have h2 : ∀ s ∈ Q.powerset,
                (∑ t ∈ (insert a Q \ insert a s).powerset, (∏ p ∈ insert a s, f p) * (∏ p ∈ t, g p)) =
                f a * (∑ t ∈ (Q \ s).powerset, (∏ p ∈ s, f p) * (∏ p ∈ t, g p)) := by
              intro s hs
              have has : a ∉ s := fun h => ha (Finset.mem_powerset.mp hs h)
              have hsd : insert a Q \ insert a s = Q \ s := by
                ext x; simp only [mem_sdiff, mem_insert]; constructor
                · rintro ⟨rfl | hxQ, hna⟩; · exact absurd (Or.inl rfl) hna
                  · exact ⟨hxQ, fun hxs => hna (Or.inr hxs)⟩
                · rintro ⟨hxQ, hxs⟩; refine ⟨Or.inr hxQ, ?_⟩
                  rintro (rfl | h); · exact ha hxQ
                  · exact hxs h
              rw [hsd, Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.prod_insert has]; ring
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum,
                Finset.sum_congr rfl h2, ← Finset.mul_sum]
            ring
          · intro s1 hs1 s2 hs2 heq
            have h1 := congrArg (fun u => u.erase a) heq
            simpa [Finset.erase_insert (fun h => ha (Finset.mem_powerset.mp hs1 h)),
                   Finset.erase_insert (fun h => ha (Finset.mem_powerset.mp hs2 h))] using h1
        · rw [Finset.disjoint_left]; intro s hs1 hs2
          obtain ⟨u, _, rfl⟩ := mem_image.mp hs2
          exact ha (Finset.mem_powerset.mp hs1 (mem_insert_self a u))
    rw [htrinom]
    refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => ?_
    have hsP : s ⊆ P := Finset.mem_powerset.mp hs
    have htP : t ⊆ P \ s := Finset.mem_powerset.mp ht
    have hst_disj : Disjoint s t := by
      rw [Finset.disjoint_left]; intro p hps hpt; exact (mem_sdiff.mp (htP hpt)).2 hps
    have hcop_st : Nat.Coprime (∏ p ∈ s, p) (∏ p ∈ t, p ^ 2) := by
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      have hpp := hP p (hsP hp)
      have hqp := hP q (mem_sdiff.mp (htP hq)).1
      have hne : p ≠ q := fun h => Finset.disjoint_left.mp hst_disj hp (h ▸ hq)
      exact ((Nat.coprime_primes hpp hqp).mpr hne).pow_right 2
    rw [hConv_mul_coprime hcop_st, abs_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have hmul_s : |hConv W (∏ p ∈ s, p)| * ((∏ p ∈ s, p : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤
        ∏ p ∈ s, ((p : ℝ) ^ (1 / 4 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      have hs_ind : ∀ u : Finset ℕ, (∀ p ∈ u, p.Prime) →
          |hConv W (∏ p ∈ u, p)| * ((∏ p ∈ u, p : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤
            ∏ p ∈ u, ((p : ℝ) ^ (1 / 4 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
        intro u hu
        induction u using Finset.induction_on with
        | empty => simp [hConv_one]
        | insert a u ha ih =>
          have hap := hu a (mem_insert_self a u)
          have hu' : ∀ p ∈ u, p.Prime := fun p hp => hu p (mem_insert_of_mem hp)
          have hcop : Nat.Coprime a (∏ p ∈ u, p) :=
            Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hap (hu' q hq)).mpr (fun h => ha (h ▸ hq))
          rw [Finset.prod_insert ha, Finset.prod_insert ha, hConv_mul_coprime hcop, abs_mul,
              Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
          have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hap.two_le
          have ha_bd : |hConv W a| * (a : ℝ) ^ (1 / 4 : ℝ) ≤ (a : ℝ) ^ (1 / 4 : ℝ) / ((a : ℝ) * ((a : ℝ) - 1)) := by
            by_cases hcW : Nat.Coprime a W
            · have h1 := hConv_prime_pow (e := 1) hap hcW
              simp only [pow_one, one_ne_zero, ↓reduceIte] at h1
              have hnn : (0 : ℝ) ≤ 1 / ((a : ℝ) * ((a : ℝ) - 1)) := by
                have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by linarith
                positivity
              rw [h1, abs_of_nonneg hnn]
              ring_nf; exact le_rfl
            · have hc : a = 0 ∨ ¬ a.Coprime W ∨ ∃ p ∈ a.primeFactors, 3 ≤ a.factorization p := Or.inr (Or.inl hcW)
              have h0 : hConv W a = 0 := by unfold hConv; simp only [hc, ↓reduceIte]
              rw [h0, abs_zero, zero_mul]
              have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by linarith
              positivity
          have hre : |hConv W a| * |hConv W (∏ p ∈ u, p)| * ((a : ℝ) ^ (1 / 4 : ℝ) * ((∏ p ∈ u, p : ℕ) : ℝ) ^ (1 / 4 : ℝ)) =
              (|hConv W a| * (a : ℝ) ^ (1 / 4 : ℝ)) * (|hConv W (∏ p ∈ u, p)| * ((∏ p ∈ u, p : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by ring
          rw [hre]
          have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by linarith
          exact mul_le_mul ha_bd (ih hu') (by positivity) (by positivity)
      exact hs_ind s (fun p hp => hP p (hsP hp))
    have hmul_t : |hConv W (∏ p ∈ t, p ^ 2)| * ((∏ p ∈ t, p ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤
        ∏ p ∈ t, ((p : ℝ) ^ (1 / 2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      have ht_ind : ∀ u : Finset ℕ, (∀ p ∈ u, p.Prime) →
          |hConv W (∏ p ∈ u, p ^ 2)| * ((∏ p ∈ u, p ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤
            ∏ p ∈ u, ((p : ℝ) ^ (1 / 2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
        intro u hu
        induction u using Finset.induction_on with
        | empty => simp [hConv_one]
        | insert a u ha ih =>
          have hap := hu a (mem_insert_self a u)
          have hu' : ∀ p ∈ u, p.Prime := fun p hp => hu p (mem_insert_of_mem hp)
          have hcop : Nat.Coprime (a ^ 2) (∏ p ∈ u, p ^ 2) :=
            Nat.Coprime.prod_right fun q hq => ((Nat.coprime_primes hap (hu' q hq)).mpr (fun h => ha (h ▸ hq))).pow_left 2 |>.pow_right 2
          rw [Finset.prod_insert ha, Finset.prod_insert ha, hConv_mul_coprime hcop, abs_mul,
              Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
          have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hap.two_le
          have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by linarith
          have ha_bd : |hConv W (a ^ 2)| * ((a ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤
              (a : ℝ) ^ (1 / 2 : ℝ) / ((a : ℝ) * ((a : ℝ) - 1)) := by
            have hpow : ((a ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) = (a : ℝ) ^ (1 / 2 : ℝ) := by
              rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg a)]; norm_num
            rw [hpow]
            by_cases hcW : Nat.Coprime a W
            · have h2 := hConv_prime_pow (e := 2) hap hcW
              simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte] at h2
              rw [h2, neg_div, abs_neg, abs_of_nonneg (by positivity)]
              ring_nf; exact le_rfl
            · have hnc2 : ¬ (a ^ 2).Coprime W := fun h => hcW (h.coprime_dvd_left (dvd_pow_self a (by omega)))
              have hc : a ^ 2 = 0 ∨ ¬ (a ^ 2).Coprime W ∨ ∃ p ∈ (a ^ 2).primeFactors, 3 ≤ (a ^ 2).factorization p :=
                Or.inr (Or.inl hnc2)
              have h0 : hConv W (a ^ 2) = 0 := by unfold hConv; simp only [hc, ↓reduceIte]
              rw [h0, abs_zero, zero_mul]
              positivity
          have hre : |hConv W (a ^ 2)| * |hConv W (∏ p ∈ u, p ^ 2)| *
              (((a ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((∏ p ∈ u, p ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) =
              (|hConv W (a ^ 2)| * ((a ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) *
                (|hConv W (∏ p ∈ u, p ^ 2)| * ((∏ p ∈ u, p ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by ring
          rw [hre]
          exact mul_le_mul ha_bd (ih hu') (by positivity) (by positivity)
      exact ht_ind t (fun p hp => hP p (mem_sdiff.mp (htP hp)).1)
    have hre : |hConv W (∏ p ∈ s, p)| * |hConv W (∏ p ∈ t, p ^ 2)| *
        (((∏ p ∈ s, p : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((∏ p ∈ t, p ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) =
        (|hConv W (∏ p ∈ s, p)| * ((∏ p ∈ s, p : ℕ) : ℝ) ^ (1 / 4 : ℝ)) *
          (|hConv W (∏ p ∈ t, p ^ 2)| * ((∏ p ∈ t, p ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by ring
    rw [hre]
    exact mul_le_mul hmul_s hmul_t (by positivity)
      (Finset.prod_nonneg fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p (hsP hp)).two_le
        have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity)
  refine hprod_eq.trans ?_
  have h1 : (∏ p ∈ P, (1 + (p : ℝ) ^ (1 / 4 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) +
      (p : ℝ) ^ (1 / 2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) ≤
      Real.exp (∑ p ∈ P, ((p : ℝ) ^ (1 / 4 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) +
        (p : ℝ) ^ (1 / 2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) := by
    rw [Real.exp_sum]
    refine prod_le_prod_nonneg (fun p hp => ?_) (fun p _ => ?_)
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    · linarith [Real.add_one_le_exp ((p : ℝ) ^ (1 / 4 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) +
        (p : ℝ) ^ (1 / 2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))]
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  -- Bound each term by `4 / p^(3/2) <= 8 * (1/√(p-1) - 1/√p)` (Wait: `1/√(p-1) - 1/√p >= 1/(2 p^(3/2))`!)
  set M := P.sup id
  have hPsub : P ⊆ Finset.Icc 2 M := fun p hp => mem_Icc.mpr ⟨(hP p hp).two_le, Finset.le_sup (f := id) hp⟩
  have hpt : ∀ p ∈ P, (p : ℝ) ^ (1 / 4 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) +
      (p : ℝ) ^ (1 / 2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      8 * (1 / Real.sqrt ((p : ℝ) - 1) - 1 / Real.sqrt (p : ℝ)) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
    have h14 : (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hnum : (p : ℝ) ^ (1 / 4 : ℝ) + (p : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
      rw [Real.sqrt_eq_rpow]; linarith
    have hden : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
    have hlhs : (p : ℝ) ^ (1 / 4 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) +
        (p : ℝ) ^ (1 / 2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      rw [← add_div]
      have hpos1 : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith only [hp2]
      have hpos2 : 0 < (p : ℝ) * Real.sqrt (p : ℝ) := mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
      rw [div_le_div_iff₀ hpos1 hpos2]
      have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt (by linarith)
      have h3 : ((p : ℝ) ^ (1 / 4 : ℝ) + (p : ℝ) ^ (1 / 2 : ℝ)) * ((p : ℝ) * Real.sqrt (p : ℝ)) ≤
          (2 * Real.sqrt (p : ℝ)) * ((p : ℝ) * Real.sqrt (p : ℝ)) :=
        mul_le_mul_of_nonneg_right hnum hpos2.le
      have h4 : (2 * Real.sqrt (p : ℝ)) * ((p : ℝ) * Real.sqrt (p : ℝ)) = 2 * (p : ℝ) ^ 2 := by
        calc
          (2 * Real.sqrt (p : ℝ)) * ((p : ℝ) * Real.sqrt (p : ℝ)) =
              2 * (p : ℝ) * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) := by ring
          _ = 2 * (p : ℝ) ^ 2 := by rw [hsq]; ring
      nlinarith only [h3, h4, hp2]
    have hrhs : 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ 8 * (1 / Real.sqrt ((p : ℝ) - 1) - 1 / Real.sqrt (p : ℝ)) := by
      have hs1 : 0 < Real.sqrt ((p : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
      have hs2 : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by linarith)
      have hle_s : Real.sqrt ((p : ℝ) - 1) ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt (by linarith)
      have hdiff : Real.sqrt (p : ℝ) - Real.sqrt ((p : ℝ) - 1) =
          1 / (Real.sqrt (p : ℝ) + Real.sqrt ((p : ℝ) - 1)) := by
        have hsum_pos : 0 < Real.sqrt (p : ℝ) + Real.sqrt ((p : ℝ) - 1) := by linarith
        rw [eq_div_iff hsum_pos.ne']
        have h1 : (Real.sqrt (p : ℝ) - Real.sqrt ((p : ℝ) - 1)) * (Real.sqrt (p : ℝ) + Real.sqrt ((p : ℝ) - 1)) =
            (Real.sqrt (p : ℝ)) ^ 2 - (Real.sqrt ((p : ℝ) - 1)) ^ 2 := by ring
        rw [h1, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
      have heq : 1 / Real.sqrt ((p : ℝ) - 1) - 1 / Real.sqrt (p : ℝ) =
          (Real.sqrt (p : ℝ) - Real.sqrt ((p : ℝ) - 1)) / (Real.sqrt ((p : ℝ) - 1) * Real.sqrt (p : ℝ)) := by
        field_simp [hs1.ne', hs2.ne']
      rw [heq, hdiff, div_div]
      have hden_le : (Real.sqrt (p : ℝ) + Real.sqrt ((p : ℝ) - 1)) * (Real.sqrt ((p : ℝ) - 1) * Real.sqrt (p : ℝ)) ≤
          2 * (p : ℝ) * Real.sqrt (p : ℝ) := by
        have hsum_le : Real.sqrt (p : ℝ) + Real.sqrt ((p : ℝ) - 1) ≤ 2 * Real.sqrt (p : ℝ) := by linarith
        have hprod_le : Real.sqrt ((p : ℝ) - 1) * Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
          have := mul_le_mul_of_nonneg_right hle_s hs2.le
          rwa [Real.mul_self_sqrt (by linarith)] at this
        have := mul_le_mul hsum_le hprod_le (mul_nonneg hs1.le hs2.le) (by linarith)
        linarith
      have hden_pos : 0 < (Real.sqrt (p : ℝ) + Real.sqrt ((p : ℝ) - 1)) * (Real.sqrt ((p : ℝ) - 1) * Real.sqrt (p : ℝ)) := by
        positivity
      have hdiv := div_le_div_of_nonneg_left zero_le_one hden_pos hden_le
      have hre : 8 * (1 / (2 * (p : ℝ) * Real.sqrt (p : ℝ))) = 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
      linarith
    exact hlhs.trans hrhs
  have hsum1 := Finset.sum_le_sum hpt
  have hsum2 : (∑ p ∈ P, 8 * (1 / Real.sqrt ((p : ℝ) - 1) - 1 / Real.sqrt (p : ℝ))) ≤
      ∑ m ∈ Finset.Icc 2 M, 8 * (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hPsub fun m hm _ => ?_
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
    have hle : Real.sqrt ((m : ℝ) - 1) ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have hdiv : 1 / Real.sqrt (m : ℝ) ≤ 1 / Real.sqrt ((m : ℝ) - 1) :=
      div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (by linarith)) hle
    linarith
  have htel : (∑ m ∈ Finset.Icc 2 M, 8 * (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ))) ≤ 16 := by
    rw [← Finset.mul_sum]
    by_cases hM2 : 2 ≤ M
    · have hrec : ∀ k : ℕ, (∑ m ∈ Finset.Icc 2 (2 + k), (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ))) =
          1 - 1 / Real.sqrt ((2 + k : ℕ) : ℝ) := by
        intro k
        induction k with
        | zero => norm_num
        | succ k ih =>
          have heq : Finset.Icc 2 (2 + (k + 1)) = insert (2 + k + 1) (Finset.Icc 2 (2 + k)) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          have hnm : 2 + k + 1 ∉ Finset.Icc 2 (2 + k) := by simp only [mem_Icc]; omega
          rw [heq, Finset.sum_insert hnm, ih]
          have hsub : (((2 + k + 1 : ℕ) : ℝ) - 1) = ((2 + k : ℕ) : ℝ) := by push_cast; ring
          rw [hsub]; ring
      have hMk : M = 2 + (M - 2) := by omega
      rw [hMk, hrec (M - 2)]
      have : (0 : ℝ) ≤ 1 / Real.sqrt ((2 + (M - 2) : ℕ) : ℝ) := by positivity
      linarith
    · have hemp : Finset.Icc 2 M = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]; norm_num
  exact (hsum1.trans hsum2).trans htel

/-- Exact identity `∑_{s ⊆ P, t ⊆ P \ s} hConv W (∏ s * ∏ t^2) = 1` for primes `P`. -/
lemma sum_hConv_powerset_eq_one (W : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∑ s ∈ P.powerset, ∑ t ∈ (P \ s).powerset,
      hConv W ((∏ p ∈ s, p) * (∏ p ∈ t, p ^ 2))) = 1 := by
  induction P using Finset.induction_on with
  | empty => simp [hConv_one]
  | insert a P ha ih =>
    have hap := hP a (mem_insert_self a P)
    have hP' : ∀ p ∈ P, p.Prime := fun p hp => hP p (mem_insert_of_mem hp)
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · have h1 : ∀ s ∈ P.powerset,
          (∑ t ∈ (insert a P \ s).powerset, hConv W ((∏ p ∈ s, p) * (∏ p ∈ t, p ^ 2))) =
          (1 + hConv W (a ^ 2)) *
            ∑ t ∈ (P \ s).powerset, hConv W ((∏ p ∈ s, p) * (∏ p ∈ t, p ^ 2)) := by
        intro s hs
        have has : a ∉ s := fun h => ha (Finset.mem_powerset.mp hs h)
        have hsd : insert a P \ s = insert a (P \ s) := by
          ext x; simp only [mem_sdiff, mem_insert]
          by_cases hxa : x = a <;> simp [hxa, has]
        have han : a ∉ P \ s := fun h => ha (mem_sdiff.mp h).1
        rw [hsd, Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
        · rw [one_add_mul]; congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t ht => ?_
          have hat : a ∉ t := fun h => han (Finset.mem_powerset.mp ht h)
          have hcop : Nat.Coprime (a ^ 2) ((∏ p ∈ s, p) * (∏ p ∈ t, p ^ 2)) := by
            refine Nat.Coprime.mul_right ?_ ?_
            · exact (Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hap (hP' q (Finset.mem_powerset.mp hs hq))).mpr (fun h => ha (h ▸ Finset.mem_powerset.mp hs hq))).pow_left 2
            · exact (Nat.Coprime.prod_right fun q hq => ((Nat.coprime_primes hap (hP' q (mem_sdiff.mp (Finset.mem_powerset.mp ht hq)).1)).mpr (fun h => ha (h ▸ (mem_sdiff.mp (Finset.mem_powerset.mp ht hq)).1))).pow_right 2).pow_left 2
          rw [Finset.prod_insert hat, show (∏ p ∈ s, p) * (a ^ 2 * ∏ p ∈ t, p ^ 2) =
              a ^ 2 * ((∏ p ∈ s, p) * (∏ p ∈ t, p ^ 2)) by ring, hConv_mul_coprime hcop]
        · intro t1 ht1 t2 ht2 heq
          have := congrArg (fun u => u.erase a) heq
          simpa [Finset.erase_insert (fun h => han (Finset.mem_powerset.mp ht1 h)),
                 Finset.erase_insert (fun h => han (Finset.mem_powerset.mp ht2 h))] using this
        · rw [Finset.disjoint_left]; intro t ht1 ht2
          obtain ⟨u, _, rfl⟩ := mem_image.mp ht2
          exact han (Finset.mem_powerset.mp ht1 (mem_insert_self a u))
      have h2 : ∀ s ∈ P.powerset,
          (∑ t ∈ (insert a P \ insert a s).powerset, hConv W ((∏ p ∈ insert a s, p) * (∏ p ∈ t, p ^ 2))) =
          hConv W a * ∑ t ∈ (P \ s).powerset, hConv W ((∏ p ∈ s, p) * (∏ p ∈ t, p ^ 2)) := by
        intro s hs
        have has : a ∉ s := fun h => ha (Finset.mem_powerset.mp hs h)
        have hsd : insert a P \ insert a s = P \ s := by
          ext x; simp only [mem_sdiff, mem_insert]; constructor
          · rintro ⟨rfl | hxP, hna⟩; · exact absurd (Or.inl rfl) hna
            · exact ⟨hxP, fun hxs => hna (Or.inr hxs)⟩
          · rintro ⟨hxP, hxs⟩; refine ⟨Or.inr hxP, ?_⟩
            rintro (rfl | h); · exact ha hxP
            · exact hxs h
        rw [hsd, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hcop : Nat.Coprime a ((∏ p ∈ s, p) * (∏ p ∈ t, p ^ 2)) := by
          refine Nat.Coprime.mul_right ?_ ?_
          · exact Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hap (hP' q (Finset.mem_powerset.mp hs hq))).mpr (fun h => ha (h ▸ Finset.mem_powerset.mp hs hq))
          · exact Nat.Coprime.prod_right fun q hq => ((Nat.coprime_primes hap (hP' q (mem_sdiff.mp (Finset.mem_powerset.mp ht hq)).1)).mpr (fun h => ha (h ▸ (mem_sdiff.mp (Finset.mem_powerset.mp ht hq)).1))).pow_right 2
        rw [Finset.prod_insert has, mul_assoc, hConv_mul_coprime hcop]
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_congr rfl h2, ← Finset.mul_sum, ih hP']
      have hcancel : hConv W a + hConv W (a ^ 2) = 0 := by
        by_cases hcW : Nat.Coprime a W
        · have h1 := hConv_prime_pow (e := 1) hap hcW
          have h2 := hConv_prime_pow (e := 2) hap hcW
          simp only [pow_one, one_ne_zero, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte] at h1 h2
          rw [h1, h2]; ring
        · have hca : a = 0 ∨ ¬ a.Coprime W ∨ ∃ p ∈ a.primeFactors, 3 ≤ a.factorization p := Or.inr (Or.inl hcW)
          have h0a : hConv W a = 0 := by unfold hConv; simp only [hca, ↓reduceIte]
          have hnc2 : ¬ (a ^ 2).Coprime W := fun h => hcW (h.coprime_dvd_left (dvd_pow_self a (by omega)))
          have hca2 : a ^ 2 = 0 ∨ ¬ (a ^ 2).Coprime W ∨ ∃ p ∈ (a ^ 2).primeFactors, 3 ≤ (a ^ 2).factorization p :=
            Or.inr (Or.inl hnc2)
          have h0a2 : hConv W (a ^ 2) = 0 := by unfold hConv; simp only [hca2, ↓reduceIte]
          rw [h0a, h0a2]; ring
      linarith only [hcancel]
    · intro s1 hs1 s2 hs2 heq
      have := congrArg (fun u => u.erase a) heq
      simpa [Finset.erase_insert (fun h => ha (Finset.mem_powerset.mp hs1 h)),
             Finset.erase_insert (fun h => ha (Finset.mem_powerset.mp hs2 h))] using this
    · rw [Finset.disjoint_left]; intro s hs1 hs2
      obtain ⟨u, _, rfl⟩ := mem_image.mp hs2
      exact ha (Finset.mem_powerset.mp hs1 (mem_insert_self a u))

/-- Every cubefree `b ∈ Icc 1 u` uniquely corresponds to `(s, t)` with `s ⊆ P, t ⊆ P \ s`
where `P = (Icc 2 u).filter Prime`. -/
lemma hConv_support_sum_bounds (W u : ℕ) (hu : 1 ≤ u) :
    |(∑ b ∈ Finset.Icc 1 u, hConv W b) - 1| ≤ Real.exp 16 / (u : ℝ) ^ (1 / 4 : ℝ) ∧
    (∑ b ∈ Finset.Icc 1 u, |hConv W b|) ≤ Real.exp 16 ∧
    (∑ b ∈ Finset.Icc 1 u, |hConv W b| * Real.log (b : ℝ)) ≤ 4 * Real.exp 16 := by
  set P := (Finset.Icc 2 u).filter Nat.Prime
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (mem_filter.mp hp).2
  let pairs : Finset (Finset ℕ × Finset ℕ) :=
    P.powerset.sigma (fun s => (P \ s).powerset) |>.map
      ⟨fun x => (x.1, x.2), fun a b h => by cases a; cases b; simp_all⟩
  let val : Finset ℕ × Finset ℕ → ℕ := fun x => (∏ p ∈ x.1, p) * (∏ p ∈ x.2, p ^ 2)
  have hval_inj : Set.InjOn val (pairs : Set (Finset ℕ × Finset ℕ)) := by
    intro x hx y hy heq
    have hx' : x.1 ⊆ P ∧ x.2 ⊆ P \ x.1 := by
      simp only [pairs, Finset.mem_coe, mem_map, mem_sigma, Finset.mem_powerset] at hx
      obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, hst⟩ := hx
      cases hst; exact ⟨hs, ht⟩
    have hy' : y.1 ⊆ P ∧ y.2 ⊆ P \ y.1 := by
      simp only [pairs, Finset.mem_coe, mem_map, mem_sigma, Finset.mem_powerset] at hy
      obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, hst⟩ := hy
      cases hst; exact ⟨hs, ht⟩
    have hval_fac : ∀ (z : Finset ℕ × Finset ℕ), z.1 ⊆ P → z.2 ⊆ P \ z.1 → ∀ p : ℕ,
        (val z).factorization p = if p ∈ z.1 then 1 else if p ∈ z.2 then 2 else 0 := by
      intro z hz1 hz2 p
      dsimp only [val]
      have hz1_pos : (∏ q ∈ z.1, q) ≠ 0 := (Finset.prod_pos fun q hq => (hP q (hz1 hq)).pos).ne'
      have hz2_pos : (∏ q ∈ z.2, q ^ 2) ≠ 0 := (Finset.prod_pos fun q hq => pow_pos (hP q (mem_sdiff.mp (hz2 hq)).1).pos 2).ne'
      have hsum_app : ∀ (s : Finset ℕ) (f : ℕ → ℕ →₀ ℕ) (q : ℕ), (∑ x ∈ s, f x) q = ∑ x ∈ s, f x q := by
        intro s f q
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
      rw [Nat.factorization_mul hz1_pos hz2_pos, Finsupp.add_apply,
          Nat.factorization_prod (fun q hq => (hP q (hz1 hq)).ne_zero),
          Nat.factorization_prod (fun q hq => pow_ne_zero 2 (hP q (mem_sdiff.mp (hz2 hq)).1).ne_zero),
          hsum_app, hsum_app]
      have hs1 : (∑ q ∈ z.1, q.factorization p) = if p ∈ z.1 then 1 else 0 := by
        have hpt : ∀ q ∈ z.1, q.factorization p = if q = p then 1 else 0 := fun q hq => by
          rw [(hP q (hz1 hq)).factorization]; simp [Finsupp.single_apply]
        rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq']
      have hs2 : (∑ q ∈ z.2, (q ^ 2).factorization p) = if p ∈ z.2 then 2 else 0 := by
        have hpt : ∀ q ∈ z.2, (q ^ 2).factorization p = if q = p then 2 else 0 := fun q hq => by
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              (hP q (mem_sdiff.mp (hz2 hq)).1).factorization, Finsupp.single_apply]
          split_ifs <;> omega
        rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq']
      rw [hs1, hs2]
      by_cases hp1 : p ∈ z.1
      · have hp2 : p ∉ z.2 := fun h => (mem_sdiff.mp (hz2 h)).2 hp1
        simp [hp1, hp2]
      · simp [hp1]
    have h1 : x.1 = y.1 := by
      ext p
      have hfac := congrArg (fun m => m.factorization p) heq
      rw [hval_fac x hx'.1 hx'.2 p, hval_fac y hy'.1 hy'.2 p] at hfac
      split_ifs at hfac <;> simp_all
    have h2 : x.2 = y.2 := by
      ext p
      by_cases hp1 : p ∈ y.1
      · have hnx2 : p ∉ x.2 := fun h => (mem_sdiff.mp (hx'.2 h)).2 (h1.symm ▸ hp1)
        have hny2 : p ∉ y.2 := fun h => (mem_sdiff.mp (hy'.2 h)).2 hp1
        simp [hnx2, hny2]
      · have hfac := congrArg (fun m => m.factorization p) heq
        rw [hval_fac x hx'.1 hx'.2 p, hval_fac y hy'.1 hy'.2 p, h1] at hfac
        simp only [hp1, ↓reduceIte] at hfac
        split_ifs at hfac <;> simp_all
    exact Prod.ext h1 h2
  have hsum_pairs : (∑ x ∈ pairs, hConv W (val x)) = 1 := by
    simp only [pairs, Finset.sum_map, Finset.sum_sigma]
    exact sum_hConv_powerset_eq_one W P hP
  have hsum_abs_rpow : (∑ x ∈ pairs, |hConv W (val x)| * (val x : ℝ) ^ (1 / 4 : ℝ)) ≤ Real.exp 16 := by
    simp only [pairs, Finset.sum_map, Finset.sum_sigma]
    exact sum_abs_hConv_rpow_le W P hP
  -- Show `(Icc 1 u).filter (fun b => hConv W b ≠ 0) ⊆ pairs.image val`
  have hsub_img : (Finset.Icc 1 u).filter (fun b => hConv W b ≠ 0) ⊆ pairs.image val := by
    intro b hb
    obtain ⟨hI, hne⟩ := mem_filter.mp hb
    have hb1 : 1 ≤ b := (mem_Icc.mp hI).1
    have hbu : b ≤ u := (mem_Icc.mp hI).2
    have hno3 : ∀ p ∈ b.primeFactors, b.factorization p ≤ 2 := by
      intro p hp
      by_contra hgt
      have hc : b = 0 ∨ ¬ b.Coprime W ∨ ∃ q ∈ b.primeFactors, 3 ≤ b.factorization q :=
        Or.inr (Or.inr ⟨p, hp, by omega⟩)
      have : hConv W b = 0 := by unfold hConv; simp only [hc, ↓reduceIte]
      exact hne this
    set s := b.primeFactors.filter (fun p => b.factorization p = 1)
    set t := b.primeFactors.filter (fun p => b.factorization p = 2)
    have hpfP : b.primeFactors ⊆ P := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.two_le, (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hbu⟩, hpp⟩
    have hsP : s ⊆ P := (Finset.filter_subset _ _).trans hpfP
    have htPs : t ⊆ P \ s := by
      intro p hp
      have h1 := mem_filter.mp hp
      exact mem_sdiff.mpr ⟨hpfP h1.1, by simp only [s, mem_filter]; omega⟩
    have hmem_p : (s, t) ∈ pairs := by
      simp only [pairs, mem_map, mem_sigma, Finset.mem_powerset]
      exact ⟨⟨s, t⟩, ⟨hsP, htPs⟩, rfl⟩
    refine mem_image.mpr ⟨(s, t), hmem_p, ?_⟩
    dsimp only [val]
    have hpart : b.primeFactors = s ∪ t := by
      ext p; simp only [s, t, mem_union, mem_filter]
      constructor
      · intro hp
        have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization b ▸ hp))
        have hle := hno3 p hp
        by_cases h1 : b.factorization p = 1
        · left; exact ⟨hp, h1⟩
        · right; exact ⟨hp, by omega⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hst_disj : Disjoint s t := by
      rw [Finset.disjoint_left]; intro p h1 h2; simp only [s, t, mem_filter] at h1 h2; omega
    have hfac_b := Nat.prod_factorization_pow_eq_self (by omega : b ≠ 0)
    simp only [Finsupp.prod, Nat.support_factorization] at hfac_b
    rw [hpart, Finset.prod_union hst_disj] at hfac_b
    have hp1 : (∏ p ∈ s, p ^ b.factorization p) = ∏ p ∈ s, p :=
      Finset.prod_congr rfl fun p hp => by rw [(mem_filter.mp hp).2, pow_one]
    have hp2 : (∏ p ∈ t, p ^ b.factorization p) = ∏ p ∈ t, p ^ 2 :=
      Finset.prod_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
    rw [hp1, hp2] at hfac_b
    exact hfac_b
  have hval_pos : ∀ x ∈ pairs, 1 ≤ val x := by
    intro x hx
    simp only [pairs, mem_map, mem_sigma, Finset.mem_powerset] at hx
    obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ := hx
    dsimp only [val]
    exact Nat.mul_pos (Finset.prod_pos fun p hp => (hP p (hs hp)).pos)
      (Finset.prod_pos fun p hp => pow_pos (hP p (mem_sdiff.mp (ht hp)).1).pos 2)
  have himg_eq : (∑ b ∈ Finset.Icc 1 u, hConv W b) = ∑ x ∈ pairs.filter (fun x => val x ≤ u), hConv W (val x) := by
    have h1 : (∑ b ∈ Finset.Icc 1 u, hConv W b) = ∑ b ∈ (Finset.Icc 1 u).filter (fun b => hConv W b ≠ 0), hConv W b := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun b _ => by split_ifs with h <;> simp_all
    have h2 : (∑ x ∈ pairs.filter (fun x => val x ≤ u), hConv W (val x)) =
        ∑ b ∈ (pairs.filter (fun x => val x ≤ u)).image val, hConv W b := by
      rw [Finset.sum_image (hval_inj.mono (Finset.filter_subset _ _))]
    have h3 : (∑ b ∈ (pairs.filter (fun x => val x ≤ u)).image val, hConv W b) =
        ∑ b ∈ ((pairs.filter (fun x => val x ≤ u)).image val).filter (fun b => hConv W b ≠ 0), hConv W b := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun b _ => by split_ifs with h <;> simp_all
    rw [h1, h2, h3]
    congr 1
    ext b; simp only [mem_filter, mem_image, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hne⟩
      obtain ⟨x, hxp, rfl⟩ := mem_image.mp (hsub_img (mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, h2⟩, hne⟩))
      exact ⟨⟨x, ⟨hxp, h2⟩, rfl⟩, hne⟩
    · rintro ⟨⟨x, ⟨hxp, hle⟩, rfl⟩, hne⟩
      exact ⟨⟨hval_pos x hxp, hle⟩, hne⟩
  have hdiff : (∑ b ∈ Finset.Icc 1 u, hConv W b) - 1 =
      -(∑ x ∈ pairs.filter (fun x => ¬ val x ≤ u), hConv W (val x)) := by
    rw [himg_eq, ← hsum_pairs]
    have hs := Finset.sum_filter_add_sum_filter_not pairs (fun x => val x ≤ u) (fun x => hConv W (val x))
    linarith only [hs]
  have hpart1 : |(∑ b ∈ Finset.Icc 1 u, hConv W b) - 1| ≤ Real.exp 16 / (u : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hdiff, abs_neg]
    have h1 := Finset.abs_sum_le_sum_abs (fun x => hConv W (val x)) (pairs.filter (fun x => ¬ val x ≤ u))
    have h2 : (∑ x ∈ pairs.filter (fun x => ¬ val x ≤ u), |hConv W (val x)|) ≤
        (1 / (u : ℝ) ^ (1 / 4 : ℝ)) *
          ∑ x ∈ pairs.filter (fun x => ¬ val x ≤ u), |hConv W (val x)| * (val x : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      have hgt : u < val x := by have := (mem_filter.mp hx).2; omega
      have hru : (u : ℝ) ^ (1 / 4 : ℝ) ≤ (val x : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg u) (by exact_mod_cast hgt.le) (by norm_num)
      have hupos : (0 : ℝ) < (u : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hu) _
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hupos]
      exact mul_le_mul_of_nonneg_left hru (abs_nonneg _)
    have h3 : (∑ x ∈ pairs.filter (fun x => ¬ val x ≤ u), |hConv W (val x)| * (val x : ℝ) ^ (1 / 4 : ℝ)) ≤
        Real.exp 16 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans hsum_abs_rpow
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 1 / (u : ℝ) ^ (1 / 4 : ℝ))
    exact (h1.trans h2).trans (h4.trans_eq (one_div_mul_eq_div _ _))
  have hpart2 : (∑ b ∈ Finset.Icc 1 u, |hConv W b|) ≤ Real.exp 16 := by
    have h1 : (∑ b ∈ Finset.Icc 1 u, |hConv W b|) = ∑ b ∈ (Finset.Icc 1 u).filter (fun b => hConv W b ≠ 0), |hConv W b| := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun b _ => by split_ifs with h <;> simp_all
    rw [h1]
    have h2 : (∑ b ∈ (Finset.Icc 1 u).filter (fun b => hConv W b ≠ 0), |hConv W b|) ≤
        ∑ b ∈ pairs.image val, |hConv W b| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ => abs_nonneg _
    rw [Finset.sum_image hval_inj] at h2
    refine h2.trans ((Finset.sum_le_sum fun x hx => ?_).trans hsum_abs_rpow)
    have h1r : (1 : ℝ) ≤ (val x : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by exact_mod_cast hval_pos x hx) (by norm_num)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h1r (abs_nonneg _)
  have hpart3 : (∑ b ∈ Finset.Icc 1 u, |hConv W b| * Real.log (b : ℝ)) ≤ 4 * Real.exp 16 := by
    have h1 : (∑ b ∈ Finset.Icc 1 u, |hConv W b| * Real.log (b : ℝ)) =
        ∑ b ∈ (Finset.Icc 1 u).filter (fun b => hConv W b ≠ 0), |hConv W b| * Real.log (b : ℝ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun b _ => by split_ifs with h <;> simp_all
    rw [h1]
    have h2 : (∑ b ∈ (Finset.Icc 1 u).filter (fun b => hConv W b ≠ 0), |hConv W b| * Real.log (b : ℝ)) ≤
        ∑ b ∈ pairs.image val, |hConv W b| * Real.log (b : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun b hb _ => by
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
        exact mul_nonneg (abs_nonneg _) (Real.log_nonneg (by exact_mod_cast hval_pos x hx))
    rw [Finset.sum_image hval_inj] at h2
    have hlog4 : ∀ y : ℝ, 1 ≤ y → Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := by
      intro y hy
      have hpos : 0 < y := by linarith
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos (1 / 4 : ℝ))
      rw [Real.log_rpow hpos] at h
      linarith
    have h3 : (∑ x ∈ pairs, |hConv W (val x)| * Real.log (val x : ℝ)) ≤
        4 * ∑ x ∈ pairs, |hConv W (val x)| * (val x : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      have hm := mul_le_mul_of_nonneg_left (hlog4 (val x : ℝ) (by exact_mod_cast hval_pos x hx)) (abs_nonneg (hConv W (val x)))
      linarith
    exact (h2.trans h3).trans (mul_le_mul_of_nonneg_left hsum_abs_rpow (by norm_num))
  exact ⟨hpart1, hpart2, hpart3⟩

/-- Elementary harmonic number approximation `|∑_{1 ≤ n ≤ m} 1/n - log m| <= 1` for `m ≥ 1`. -/
lemma harmonic_approx (m : ℕ) (hm : 1 ≤ m) :
    |(∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / (n : ℝ)) - Real.log (m : ℝ)| ≤ 1 := by
  have hlo : Real.log ((m + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / (n : ℝ) := by
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        norm_num at h ⊢; linarith
      · have heq : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [heq, Finset.sum_insert (by simp only [mem_Icc]; omega)]
        have hih := ih hm_pos
        have hstep : Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
          rw [← Real.log_div (by positivity) (by positivity)]
          have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))
          have h2 : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = 1 / ((m + 1 : ℕ) : ℝ) := by
            push_cast; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; ring
          linarith
        linarith
  have hlo' : Real.log (m : ℝ) ≤ ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / (n : ℝ) :=
    (Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast Nat.le_succ m)).trans hlo
  have hhi : (∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / (n : ℝ)) ≤ Real.log (m : ℝ) + 1 := by
    clear hlo hlo'
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · simp
      · have heq : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [heq, Finset.sum_insert (by simp only [mem_Icc]; omega)]
        have hih := ih hm_pos
        have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
          rw [← Real.log_div (by positivity) (by positivity)]
          have h1 := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / (m : ℝ))
          have h2 : 1 - (((m + 1 : ℕ) : ℝ) / (m : ℝ))⁻¹ = 1 / ((m + 1 : ℕ) : ℝ) := by
            push_cast; field_simp [(by positivity : (m : ℝ) ≠ 0), (by positivity : (m : ℝ) + 1 ≠ 0)]; ring
          linarith
        linarith
  rw [abs_le]
  constructor <;> linarith

lemma sum_moebius_div_eq_totient_div {W : ℕ} (hW : 1 ≤ W) :
    (∑ e ∈ W.divisors, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) = (W.totient : ℝ) / (W : ℝ) := by
  have hW0 : W ≠ 0 := by omega
  have hWR : (W : ℝ) ≠ 0 := by exact_mod_cast hW0
  -- Prove `∑ e ∈ W.divisors, μ(e) * (W / e) = W.totient` by double counting `Icc 1 W`
  have hcnt : (∑ e ∈ W.divisors, (ArithmeticFunction.moebius e : ℝ) * ((W / e : ℕ) : ℝ)) = (W.totient : ℝ) := by
    have hcard_tot : ((Finset.Icc 1 W).filter (fun x => Nat.Coprime x W)).card = W.totient := by
      rw [Nat.totient]
      have hbij : (Finset.Icc 1 W).filter (fun x => Nat.Coprime x W) =
          ((Finset.range W).filter (fun x => Nat.Coprime W x)).image (fun x => if x = 0 then W else x) := by
        ext x
        simp only [mem_filter, mem_Icc, mem_image, mem_range]
        constructor
        · rintro ⟨⟨hx1, hxW⟩, hcop⟩
          rcases eq_or_lt_of_le hxW with rfl | hlt
          · refine ⟨0, ⟨by omega, ?_⟩, by simp⟩
            have hW1 : x = 1 := by simpa [Nat.coprime_iff_gcd_eq_one] using hcop
            rw [hW1]; simp
          · exact ⟨x, ⟨hlt, hcop.symm⟩, by simp [show x ≠ 0 by omega]⟩
        · rintro ⟨y, ⟨hyW, hcop⟩, rfl⟩
          split_ifs with hy0
          · subst hy0
            simp only [Nat.coprime_zero_right] at hcop
            subst hcop; simp
          · exact ⟨⟨by omega, by omega⟩, hcop.symm⟩
      rw [hbij, Finset.card_image_of_injOn]
      intro a ha b hb heq
      have ha' := mem_range.mp (mem_filter.mp (Finset.mem_coe.mp ha)).1
      have hb' := mem_range.mp (mem_filter.mp (Finset.mem_coe.mp hb)).1
      dsimp only at heq
      split_ifs at heq with ha0 hb0 hb0 <;> omega
    have hind : ∀ x ∈ Finset.Icc 1 W,
        (∑ e ∈ W.divisors, if e ∣ x then (ArithmeticFunction.moebius e : ℝ) else 0) =
        if Nat.Coprime x W then 1 else 0 := by
      intro x hx
      rw [← Finset.sum_filter]
      have hfeq : W.divisors.filter (fun e => e ∣ x) = (Nat.gcd x W).divisors := by
        ext e
        simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨heW, _⟩, hex⟩; exact ⟨⟨hex, heW⟩, Nat.gcd_ne_zero_right hW0⟩
        · rintro ⟨⟨hex, heW⟩, _⟩; exact ⟨⟨heW, hW0⟩, hex⟩
      rw [hfeq]
      have hmz := ArithmeticFunction.moebius_mul_coe_zeta
      have hval := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd x W)) hmz
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hval
      rw [Nat.sum_divisorsAntidiagonal (f := fun a b => ArithmeticFunction.moebius a * (↑(ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) b)] at hval
      have hsum_int : (∑ e ∈ (Nat.gcd x W).divisors, ArithmeticFunction.moebius e) =
          if Nat.gcd x W = 1 then 1 else 0 := by
        rw [← hval]
        refine Finset.sum_congr rfl fun e he => ?_
        have hpos : 0 < Nat.gcd x W / e :=
          Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right hW0)) (Nat.dvd_of_mem_divisors he))
            (Nat.pos_of_mem_divisors he)
        simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hpos.ne']
      have hcast : (∑ e ∈ (Nat.gcd x W).divisors, (ArithmeticFunction.moebius e : ℝ)) =
          ((∑ e ∈ (Nat.gcd x W).divisors, ArithmeticFunction.moebius e : ℤ) : ℝ) := by push_cast; rfl
      rw [hcast, hsum_int]
      by_cases hc : Nat.Coprime x W
      · simp [hc, Nat.coprime_iff_gcd_eq_one.mp hc]
      · simp [hc, show Nat.gcd x W ≠ 1 from fun h => hc h]
    have hsum1 : (∑ x ∈ Finset.Icc 1 W, ∑ e ∈ W.divisors, if e ∣ x then (ArithmeticFunction.moebius e : ℝ) else 0) =
        (W.totient : ℝ) := by
      rw [Finset.sum_congr rfl hind, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_tot]
    rw [Finset.sum_comm] at hsum1
    rw [← hsum1]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have he_dvd : e ∣ W := Nat.dvd_of_mem_divisors he
    have he_pos : 0 < e := Nat.pos_of_mem_divisors he
    have hcard_mul : ((Finset.Icc 1 W).filter (fun x => e ∣ x)).card = W / e := by
      have hbij : (Finset.Icc 1 W).filter (fun x => e ∣ x) = (Finset.Icc 1 (W / e)).image (fun m => e * m) := by
        ext x
        simp only [mem_filter, mem_Icc, mem_image]
        constructor
        · rintro ⟨⟨hx1, hxW⟩, ⟨m, rfl⟩⟩
          have hm1 : 1 ≤ m := by
            by_contra h0; have hm0 : m = 0 := by omega
            subst hm0; simp at hx1
          have hmW : m ≤ W / e := (Nat.le_div_iff_mul_le he_pos).mpr (by rw [mul_comm]; exact hxW)
          exact ⟨m, ⟨hm1, hmW⟩, rfl⟩
        · rintro ⟨m, ⟨hm1, hmW⟩, rfl⟩
          exact ⟨⟨by nlinarith, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le he_pos).mp hmW⟩, dvd_mul_right e m⟩
      rw [hbij, Finset.card_image_of_injOn (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left he_pos h), Nat.card_Icc]
      have hq1 : 1 ≤ W / e := Nat.div_pos (Nat.le_of_dvd hW he_dvd) he_pos
      omega
    exact_mod_cast hcard_mul.symm
  rw [eq_div_iff hWR, Finset.sum_mul, ← hcnt]
  refine Finset.sum_congr rfl fun e he => ?_
  have he_dvd : e ∣ W := Nat.dvd_of_mem_divisors he
  have heR : (e : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors he).ne'
  have hmul : (e : ℝ) * ((W / e : ℕ) : ℝ) = (W : ℝ) := by exact_mod_cast Nat.mul_div_cancel' he_dvd
  field_simp [heR]
  rw [← hmul]; ring

/-- Coprime harmonic sum asymptotic:
`|∑_{1 ≤ a ≤ u, (a, W) = 1} 1/a - (φ(W)/W) log u| <= W.divisors.card * (log W + 2)`. -/
lemma sum_inv_coprime_approx {W u : ℕ} (hW : 1 ≤ W) (hu : 1 ≤ u) :
    |(∑ a ∈ (Finset.Icc 1 u).filter (fun a => Nat.Coprime a W), (1 : ℝ) / (a : ℝ)) -
      ((W.totient : ℝ) / (W : ℝ)) * Real.log (u : ℝ)| ≤
      (W.divisors.card : ℝ) * (Real.log (W : ℝ) + 2) := by
  have hW0 : W ≠ 0 := by omega
  have hrew : (∑ a ∈ (Finset.Icc 1 u).filter (fun a => Nat.Coprime a W), (1 : ℝ) / (a : ℝ)) =
      ∑ e ∈ W.divisors, ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) *
        (∑ m ∈ Finset.Icc 1 (u / e), (1 : ℝ) / (m : ℝ)) := by
    have hind : ∀ a ∈ Finset.Icc 1 u,
        (if Nat.Coprime a W then (1 : ℝ) / (a : ℝ) else 0) =
        ∑ e ∈ W.divisors, if e ∣ a then (ArithmeticFunction.moebius e : ℝ) / (a : ℝ) else 0 := by
      intro a _
      rw [← Finset.sum_filter]
      have hfeq : W.divisors.filter (fun e => e ∣ a) = (Nat.gcd a W).divisors := by
        ext e; simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨heW, _⟩, hea⟩; exact ⟨⟨hea, heW⟩, Nat.gcd_ne_zero_right hW0⟩
        · rintro ⟨⟨hea, heW⟩, _⟩; exact ⟨⟨heW, hW0⟩, hea⟩
      rw [hfeq]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
      have hmz := ArithmeticFunction.moebius_mul_coe_zeta
      have hval := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd a W)) hmz
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hval
      rw [Nat.sum_divisorsAntidiagonal (f := fun x y => ArithmeticFunction.moebius x * (↑(ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) y)] at hval
      have hsum_int : (∑ e ∈ (Nat.gcd a W).divisors, ArithmeticFunction.moebius e) =
          if Nat.gcd a W = 1 then 1 else 0 := by
        rw [← hval]
        refine Finset.sum_congr rfl fun e he => ?_
        have hpos : 0 < Nat.gcd a W / e :=
          Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right hW0)) (Nat.dvd_of_mem_divisors he))
            (Nat.pos_of_mem_divisors he)
        simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hpos.ne']
      have hcast : (∑ e ∈ (Nat.gcd a W).divisors, (ArithmeticFunction.moebius e : ℝ)) =
          ((∑ e ∈ (Nat.gcd a W).divisors, ArithmeticFunction.moebius e : ℤ) : ℝ) := by push_cast; rfl
      rw [hcast, hsum_int]
      by_cases hc : Nat.Coprime a W
      · simp [hc, Nat.coprime_iff_gcd_eq_one.mp hc]
      · simp [hc, show Nat.gcd a W ≠ 1 from fun h => hc h]
    rw [Finset.sum_filter, Finset.sum_congr rfl hind, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    have he_pos : 0 < e := Nat.pos_of_mem_divisors he
    have hbij : (Finset.Icc 1 u).filter (fun a => e ∣ a) = (Finset.Icc 1 (u / e)).image (fun m => e * m) := by
      ext a; simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨ha1, hau⟩, ⟨m, rfl⟩⟩
        have hm1 : 1 ≤ m := by
          by_contra h0; have hm0 : m = 0 := by omega
          subst hm0; simp at ha1
        exact ⟨m, ⟨hm1, (Nat.le_div_iff_mul_le he_pos).mpr (by rw [mul_comm]; exact hau)⟩, rfl⟩
      · rintro ⟨m, ⟨hm1, hmu⟩, rfl⟩
        exact ⟨⟨by nlinarith, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le he_pos).mp hmu⟩, dvd_mul_right e m⟩
    rw [← Finset.sum_filter, hbij,
        Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left he_pos h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Nat.cast_mul]; ring
  rw [hrew, ← sum_moebius_div_eq_totient_div hW, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ e ∈ W.divisors,
      |((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) * (∑ m ∈ Finset.Icc 1 (u / e), (1 : ℝ) / (m : ℝ)) -
        ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) * Real.log (u : ℝ)| ≤
      Real.log (W : ℝ) + 2 := by
    intro e he
    have he_pos : 0 < e := Nat.pos_of_mem_divisors he
    have he_le_W : e ≤ W := Nat.le_of_dvd hW (Nat.dvd_of_mem_divisors he)
    rw [← mul_sub, abs_mul]
    have hmob : |(ArithmeticFunction.moebius e : ℝ) / (e : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < (e : ℝ) by exact_mod_cast he_pos)]
      have h1 : |(ArithmeticFunction.moebius e : ℝ)| ≤ 1 := by
        by_cases hsq : Squarefree e
        · have h2 := moebius_sq_of_squarefree hsq
          nlinarith only [sq_abs (ArithmeticFunction.moebius e : ℝ), h2, abs_nonneg (ArithmeticFunction.moebius e : ℝ)]
        · rw [moebius_eq_zero_of_not_squarefree hsq]; norm_num
      have h2 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_pos
      rw [div_le_one (by linarith)]
      linarith
    have hdiff : |(∑ m ∈ Finset.Icc 1 (u / e), (1 : ℝ) / (m : ℝ)) - Real.log (u : ℝ)| ≤ Real.log (W : ℝ) + 2 := by
      by_cases heu : e ≤ u
      · have hq1 : 1 ≤ u / e := Nat.div_pos heu he_pos
        have h1 := harmonic_approx (u / e) hq1
        have hq_le : ((u / e : ℕ) : ℝ) ≤ (u : ℝ) / (e : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast he_pos)]
          exact_mod_cast Nat.div_mul_le_self u e
        have hq_ge : (u : ℝ) / (2 * (e : ℝ)) ≤ ((u / e : ℕ) : ℝ) := by
          have hlt : u < (u / e + 1) * e := by
            have := Nat.lt_div_mul_add he_pos (a := u); linarith
          have h2q : u / e + 1 ≤ 2 * (u / e) := by omega
          have hle : u ≤ 2 * (u / e) * e := by nlinarith
          rw [div_le_iff₀ (by positivity)]
          have : (u : ℝ) ≤ ((2 * (u / e) * e : ℕ) : ℝ) := by exact_mod_cast hle
          push_cast at this; linarith
        have hlog_hi : Real.log ((u / e : ℕ) : ℝ) ≤ Real.log (u : ℝ) - Real.log (e : ℝ) := by
          have := Real.log_le_log (by exact_mod_cast hq1) hq_le
          rwa [Real.log_div (by positivity) (by positivity)] at this
        have hlog_lo : Real.log (u : ℝ) - Real.log (e : ℝ) - 1 ≤ Real.log ((u / e : ℕ) : ℝ) := by
          have h2 := Real.log_le_log (by positivity) hq_ge
          rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)] at h2
          have hlog2 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
          linarith
        have hloge : 0 ≤ Real.log (e : ℝ) := Real.log_nonneg (by exact_mod_cast he_pos)
        have hlogeW : Real.log (e : ℝ) ≤ Real.log (W : ℝ) := Real.log_le_log (by exact_mod_cast he_pos) (by exact_mod_cast he_le_W)
        rw [abs_le] at h1 ⊢
        constructor <;> linarith
      · have hq0 : u / e = 0 := Nat.div_eq_of_lt (by omega)
        rw [hq0, Finset.Icc_eq_empty (by omega), Finset.sum_empty, zero_sub, abs_neg,
            abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hu))]
        have hlu : Real.log (u : ℝ) ≤ Real.log (W : ℝ) :=
          Real.log_le_log (by exact_mod_cast hu) (by exact_mod_cast (show u ≤ W by omega))
        linarith
    exact (mul_le_mul hmob hdiff (abs_nonneg _) zero_le_one).trans (by linarith)
  exact (Finset.sum_le_sum hterm).trans (by rw [Finset.sum_const, nsmul_eq_mul])

/-- Exact asymptotic for the squarefree harmonic sum:
`|sqfHarmonic W u - (φ(W)/W) * log u| <= C_W` uniformly for all `u ≥ 1`. -/
lemma sqfHarmonic_approx {W : ℕ} (hW : 1 ≤ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℕ, 1 ≤ u →
      |sqfHarmonic W u - ((W.totient : ℝ) / (W : ℝ)) * Real.log (u : ℝ)| ≤ C := by
  set C1 : ℝ := (W.divisors.card : ℝ) * (Real.log (W : ℝ) + 2)
  have hC1_nn : 0 ≤ C1 := by
    have hlogW : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (show (1 : ℝ) ≤ (W : ℝ) by exact_mod_cast hW)
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  refine ⟨(C1 + 10) * Real.exp 16 + 1, by positivity, fun u hu => ?_⟩
  have hswap : sqfHarmonic W u =
      ∑ b ∈ Finset.Icc 1 u, hConv W b *
        ∑ a ∈ (Finset.Icc 1 (u / b)).filter (fun a => Nat.Coprime a W), (1 : ℝ) / (a : ℝ) := by
    unfold sqfHarmonic
    have h1 : (∑ d ∈ (Finset.Icc 1 u).filter (fun d => Squarefree d ∧ Nat.Coprime d W), (1 : ℝ) / (d.totient : ℝ)) =
        ∑ n ∈ (Finset.Icc 1 u).filter (fun n => Nat.Coprime n W),
          ∑ b ∈ n.divisors, hConv W b / (((n / b : ℕ) : ℝ)) := by
      have hfl : (Finset.Icc 1 u).filter (fun d => Squarefree d ∧ Nat.Coprime d W) =
          ((Finset.Icc 1 u).filter (fun n => Nat.Coprime n W)).filter Squarefree := by
        ext x; simp only [mem_filter]; tauto
      rw [hfl, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n hn => ?_
      have h1n := (mem_Icc.mp (mem_filter.mp hn).1).1
      have hcn := (mem_filter.mp hn).2
      exact (sum_divisors_hConv h1n hcn).symm
    rw [h1]
    have h2 : (∑ n ∈ (Finset.Icc 1 u).filter (fun n => Nat.Coprime n W),
        ∑ b ∈ n.divisors, hConv W b / (((n / b : ℕ) : ℝ))) =
        ∑ n ∈ (Finset.Icc 1 u).filter (fun n => Nat.Coprime n W),
          ∑ b ∈ Finset.Icc 1 u, if b ∣ n then hConv W b / (((n / b : ℕ) : ℝ)) else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnI := mem_Icc.mp (mem_filter.mp hn).1
      rw [← Finset.sum_filter]
      congr 1
      ext b; simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨hbn, hn0⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hbn (by omega), (Nat.le_of_dvd (by omega) hbn).trans hnI.2⟩, hbn⟩
      · rintro ⟨_, hbn⟩; exact ⟨hbn, by omega⟩
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbI := mem_Icc.mp hb
    have hb_pos : 0 < b := by omega
    by_cases hcb : Nat.Coprime b W
    · have hbij : ((Finset.Icc 1 u).filter (fun n => Nat.Coprime n W)).filter (fun n => b ∣ n) =
          ((Finset.Icc 1 (u / b)).filter (fun a => Nat.Coprime a W)).image (fun a => b * a) := by
        ext n; simp only [mem_filter, mem_Icc, mem_image]
        constructor
        · rintro ⟨⟨⟨hn1, hnu⟩, hcn⟩, ⟨a, rfl⟩⟩
          have ha1 : 1 ≤ a := by
            by_contra h0; have ha0 : a = 0 := by omega
            subst ha0; simp at hn1
          have hau : a ≤ u / b := (Nat.le_div_iff_mul_le hb_pos).mpr (by rw [mul_comm]; exact hnu)
          exact ⟨a, ⟨⟨ha1, hau⟩, hcn.coprime_dvd_left (dvd_mul_left a b)⟩, rfl⟩
        · rintro ⟨a, ⟨⟨ha1, hau⟩, hca⟩, rfl⟩
          exact ⟨⟨⟨by nlinarith, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hb_pos).mp hau⟩,
            hcb.mul_left hca⟩, dvd_mul_right b a⟩
      rw [← Finset.sum_filter, hbij,
          Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hb_pos h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Nat.mul_div_cancel_left a hb_pos]; ring
    · have hc : b = 0 ∨ ¬ b.Coprime W ∨ ∃ p ∈ b.primeFactors, 3 ≤ b.factorization p := Or.inr (Or.inl hcb)
      have h0 : hConv W b = 0 := by unfold hConv; simp only [hc, ↓reduceIte]
      simp [h0]
  rw [hswap]
  have hphiW_le1 : (W.totient : ℝ) / (W : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hW)]; exact_mod_cast Nat.totient_le W
  have hphiW_nn : (0 : ℝ) ≤ (W.totient : ℝ) / (W : ℝ) := by positivity
  obtain ⟨hB1, hB2, hB3⟩ := hConv_support_sum_bounds W u hu
  -- Write `∑ b ∈ Icc 1 u, hConv W b * A(u/b) - (φ(W)/W) log u`
  have hsplit : (∑ b ∈ Finset.Icc 1 u, hConv W b *
        ∑ a ∈ (Finset.Icc 1 (u / b)).filter (fun a => Nat.Coprime a W), (1 : ℝ) / (a : ℝ)) -
      ((W.totient : ℝ) / (W : ℝ)) * Real.log (u : ℝ) =
      (∑ b ∈ Finset.Icc 1 u, hConv W b *
        ((∑ a ∈ (Finset.Icc 1 (u / b)).filter (fun a => Nat.Coprime a W), (1 : ℝ) / (a : ℝ)) -
          ((W.totient : ℝ) / (W : ℝ)) * (Real.log (u : ℝ) - Real.log (b : ℝ)))) -
      ((W.totient : ℝ) / (W : ℝ)) * (∑ b ∈ Finset.Icc 1 u, hConv W b * Real.log (b : ℝ)) +
      ((∑ b ∈ Finset.Icc 1 u, hConv W b) - 1) * (((W.totient : ℝ) / (W : ℝ)) * Real.log (u : ℝ)) := by
    have h1 : ∀ b ∈ Finset.Icc 1 u,
        hConv W b * ((∑ a ∈ (Finset.Icc 1 (u / b)).filter (fun a => Nat.Coprime a W), (1 : ℝ) / (a : ℝ)) -
          ((W.totient : ℝ) / (W : ℝ)) * (Real.log (u : ℝ) - Real.log (b : ℝ))) =
        hConv W b * (∑ a ∈ (Finset.Icc 1 (u / b)).filter (fun a => Nat.Coprime a W), (1 : ℝ) / (a : ℝ)) -
        hConv W b * (((W.totient : ℝ) / (W : ℝ)) * Real.log (u : ℝ)) +
        ((W.totient : ℝ) / (W : ℝ)) * (hConv W b * Real.log (b : ℝ)) := fun b _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [hsplit]
  have hT1 : |∑ b ∈ Finset.Icc 1 u, hConv W b *
      ((∑ a ∈ (Finset.Icc 1 (u / b)).filter (fun a => Nat.Coprime a W), (1 : ℝ) / (a : ℝ)) -
        ((W.totient : ℝ) / (W : ℝ)) * (Real.log (u : ℝ) - Real.log (b : ℝ)))| ≤
      (C1 + 1) * Real.exp 16 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ b ∈ Finset.Icc 1 u,
        |hConv W b * ((∑ a ∈ (Finset.Icc 1 (u / b)).filter (fun a => Nat.Coprime a W), (1 : ℝ) / (a : ℝ)) -
          ((W.totient : ℝ) / (W : ℝ)) * (Real.log (u : ℝ) - Real.log (b : ℝ)))| ≤
        (C1 + 1) * |hConv W b| := by
      intro b hb
      have hbI := mem_Icc.mp hb
      have hb_pos : 0 < b := by omega
      have hq1 : 1 ≤ u / b := Nat.div_pos hbI.2 hb_pos
      rw [abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hap := sum_inv_coprime_approx hW hq1
      have hq_le : ((u / b : ℕ) : ℝ) ≤ (u : ℝ) / (b : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hb_pos)]; exact_mod_cast Nat.div_mul_le_self u b
      have hq_ge : (u : ℝ) / (2 * (b : ℝ)) ≤ ((u / b : ℕ) : ℝ) := by
        have hlt : u < (u / b + 1) * b := by have := Nat.lt_div_mul_add hb_pos (a := u); linarith
        have hle : u ≤ 2 * (u / b) * b := by nlinarith
        rw [div_le_iff₀ (by positivity)]
        have : (u : ℝ) ≤ ((2 * (u / b) * b : ℕ) : ℝ) := by exact_mod_cast hle
        push_cast at this; linarith
      have hlog_hi : Real.log ((u / b : ℕ) : ℝ) ≤ Real.log (u : ℝ) - Real.log (b : ℝ) := by
        have := Real.log_le_log (by exact_mod_cast hq1) hq_le
        rwa [Real.log_div (by positivity) (by positivity)] at this
      have hlog_lo : Real.log (u : ℝ) - Real.log (b : ℝ) - 1 ≤ Real.log ((u / b : ℕ) : ℝ) := by
        have h2 := Real.log_le_log (by positivity) hq_ge
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)] at h2
        have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
        linarith
      have hmul_hi := mul_le_mul_of_nonneg_left hlog_hi hphiW_nn
      have hmul_lo := mul_le_mul_of_nonneg_left hlog_lo hphiW_nn
      rw [abs_le] at hap ⊢
      constructor <;> nlinarith only [hap.1, hap.2, hmul_hi, hmul_lo, hphiW_le1, hphiW_nn]
    exact (Finset.sum_le_sum hpt).trans (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hB2 (by linarith))
  have hT2 : |((W.totient : ℝ) / (W : ℝ)) * (∑ b ∈ Finset.Icc 1 u, hConv W b * Real.log (b : ℝ))| ≤
      4 * Real.exp 16 := by
    rw [abs_mul, abs_of_nonneg hphiW_nn]
    have h1 : |∑ b ∈ Finset.Icc 1 u, hConv W b * Real.log (b : ℝ)| ≤ 4 * Real.exp 16 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpt : ∀ b ∈ Finset.Icc 1 u, |hConv W b * Real.log (b : ℝ)| = |hConv W b| * Real.log (b : ℝ) := fun b hb => by
        rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (mem_Icc.mp hb).1))]
      rw [Finset.sum_congr rfl hpt]; exact hB3
    nlinarith only [h1, hphiW_le1, hphiW_nn, Real.exp_pos 16]
  have hT3 : |((∑ b ∈ Finset.Icc 1 u, hConv W b) - 1) * (((W.totient : ℝ) / (W : ℝ)) * Real.log (u : ℝ))| ≤
      4 * Real.exp 16 := by
    have hlu_nn : 0 ≤ Real.log (u : ℝ) := Real.log_nonneg (show (1 : ℝ) ≤ (u : ℝ) by exact_mod_cast hu)
    rw [abs_mul, abs_of_nonneg (mul_nonneg hphiW_nn hlu_nn)]
    have hlog4 : Real.log (u : ℝ) ≤ 4 * (u : ℝ) ^ (1 / 4 : ℝ) := by
      have hpos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos (1 / 4 : ℝ))
      rw [Real.log_rpow hpos] at h; linarith
    have hlu : ((W.totient : ℝ) / (W : ℝ)) * Real.log (u : ℝ) ≤ 4 * (u : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hphiW_le1 hlu_nn
      linarith
    have hm := mul_le_mul hB1 hlu (mul_nonneg hphiW_nn hlu_nn) (by positivity)
    have hupos : (0 : ℝ) < (u : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hu) _
    have hre : Real.exp 16 / (u : ℝ) ^ (1 / 4 : ℝ) * (4 * (u : ℝ) ^ (1 / 4 : ℝ)) = 4 * Real.exp 16 := by
      field_simp [hupos.ne']
    exact hm.trans_eq hre
  set X1 := ∑ b ∈ Finset.Icc 1 u, hConv W b *
      ((∑ a ∈ (Finset.Icc 1 (u / b)).filter (fun a => Nat.Coprime a W), (1 : ℝ) / (a : ℝ)) -
        ((W.totient : ℝ) / (W : ℝ)) * (Real.log (u : ℝ) - Real.log (b : ℝ)))
  set X2 := ((W.totient : ℝ) / (W : ℝ)) * (∑ b ∈ Finset.Icc 1 u, hConv W b * Real.log (b : ℝ))
  set X3 := ((∑ b ∈ Finset.Icc 1 u, hConv W b) - 1) * (((W.totient : ℝ) / (W : ℝ)) * Real.log (u : ℝ))
  have htri : |X1 - X2 + X3| ≤ |X1 - X2| + |X3| := abs_add_le (X1 - X2) X3
  have htri2 : |X1 - X2| ≤ |X1| + |X2| := abs_sub X1 X2
  have hpos16 := Real.exp_pos 16
  linarith only [htri, htri2, hT1, hT2, hT3, hpos16]

/-- Elementary upper bound `d / φ(d) <= log d + C0` for squarefree `d >= 1`,
and `sqfHarmonic 1 u <= log u + C0`. -/
lemma exists_sqf_div_totient_bound :
    ∃ C0 : ℝ, 1 ≤ C0 ∧
      (∀ u : ℕ, 1 ≤ u → sqfHarmonic 1 u ≤ Real.log (u : ℝ) + C0) ∧
      (∀ d : ℕ, 1 ≤ d → Squarefree d → (d : ℝ) / (d.totient : ℝ) ≤ Real.log (d : ℝ) + C0) := by
  obtain ⟨C, hC, happrox⟩ := sqfHarmonic_approx (W := 1) le_rfl
  refine ⟨max C 1, le_max_right _ _, ?_, ?_⟩
  · intro u hu
    have h := happrox u hu
    simp only [Nat.totient_one, Nat.cast_one, div_one, one_mul] at h
    rw [abs_le] at h
    linarith [le_max_left C 1]
  · intro d hd hsq
    have hrad : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hsq
    have htot : d.totient = ∏ p ∈ d.primeFactors, (p - 1) := totient_eq_prod_primeFactors hsq (by omega)
    have hprod_eq : (d : ℝ) / (d.totient : ℝ) = ∑ b ∈ d.divisors, (1 : ℝ) / (b.totient : ℝ) := by
      have h1 : (d : ℝ) / (d.totient : ℝ) = ∏ p ∈ d.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
        calc
          (d : ℝ) / (d.totient : ℝ)
              = ((∏ p ∈ d.primeFactors, p : ℕ) : ℝ) / ((∏ p ∈ d.primeFactors, (p - 1) : ℕ) : ℝ) := by
                rw [hrad, htot]
          _ = (∏ p ∈ d.primeFactors, (p : ℝ)) / (∏ p ∈ d.primeFactors, ((p - 1 : ℕ) : ℝ)) := by
                push_cast; rfl
          _ = ∏ p ∈ d.primeFactors, (p : ℝ) / ((p - 1 : ℕ) : ℝ) := (Finset.prod_div_distrib _ _).symm
          _ = ∏ p ∈ d.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
                refine Finset.prod_congr rfl fun p hp => ?_
                have hpp := Nat.prime_of_mem_primeFactors hp
                have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hpp.one_le, Nat.cast_one]
                have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
                have hne : (p : ℝ) - 1 ≠ 0 := by linarith
                rw [hp1]; field_simp [hne]; ring
      rw [h1, prod_one_add_eq_sum_powerset]
      have hbij : d.divisors = d.primeFactors.powerset.image (fun s => ∏ p ∈ s, p) := by
        ext b; simp only [Nat.mem_divisors, mem_image, Finset.mem_powerset]
        constructor
        · rintro ⟨hbd, _⟩
          have hb_sq : Squarefree b := squarefree_of_dvd hsq hbd
          refine ⟨b.primeFactors, Nat.primeFactors_mono hbd (by omega), Nat.prod_primeFactors_of_squarefree hb_sq⟩
        · rintro ⟨s, hs, rfl⟩
          refine ⟨?_, by omega⟩
          rw [← hrad]
          exact Finset.prod_dvd_prod_of_subset s d.primeFactors id hs
      have hinj : Set.InjOn (fun s => ∏ p ∈ s, p) (d.primeFactors.powerset : Set (Finset ℕ)) := by
        intro s1 hs1 s2 hs2 heq
        have hpf1 : (∏ p ∈ s1, p).primeFactors = s1 := by
          have hsub := Finset.mem_powerset.mp (Finset.mem_coe.mp hs1)
          have hsq1 : Squarefree (∏ p ∈ s1, p) := squarefree_of_dvd hsq (hrad ▸ Finset.prod_dvd_prod_of_subset _ _ id hsub)
          ext p; rw [Nat.mem_primeFactors]
          constructor
          · rintro ⟨hpp, hpd, _⟩
            obtain ⟨q, hqs, hqp⟩ := (prime_dvd_finset_prod_iff hpp _ _).mp hpd
            have heqp : p = q := (Nat.prime_dvd_prime_iff_eq hpp (Nat.prime_of_mem_primeFactors (hsub hqs))).mp hqp
            exact heqp ▸ hqs
          · intro hp
            have hpp := Nat.prime_of_mem_primeFactors (hsub hp)
            exact ⟨hpp, Finset.dvd_prod_of_mem id hp, hsq1.ne_zero⟩
        have hpf2 : (∏ p ∈ s2, p).primeFactors = s2 := by
          have hsub := Finset.mem_powerset.mp (Finset.mem_coe.mp hs2)
          have hsq2 : Squarefree (∏ p ∈ s2, p) := squarefree_of_dvd hsq (hrad ▸ Finset.prod_dvd_prod_of_subset _ _ id hsub)
          ext p; rw [Nat.mem_primeFactors]
          constructor
          · rintro ⟨hpp, hpd, _⟩
            obtain ⟨q, hqs, hqp⟩ := (prime_dvd_finset_prod_iff hpp _ _).mp hpd
            have heqp : p = q := (Nat.prime_dvd_prime_iff_eq hpp (Nat.prime_of_mem_primeFactors (hsub hqs))).mp hqp
            exact heqp ▸ hqs
          · intro hp
            have hpp := Nat.prime_of_mem_primeFactors (hsub hp)
            exact ⟨hpp, Finset.dvd_prod_of_mem id hp, hsq2.ne_zero⟩
        dsimp only at heq
        rw [← hpf1, ← hpf2, heq]
      rw [hbij, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsub := Finset.mem_powerset.mp hs
      have hsq_s : Squarefree (∏ p ∈ s, p) := squarefree_of_dvd hsq (hrad ▸ Finset.prod_dvd_prod_of_subset _ _ id hsub)
      have hpf_s : (∏ p ∈ s, p).primeFactors = s := by
        ext p; rw [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hpp, hpd, _⟩
          obtain ⟨q, hqs, hqp⟩ := (prime_dvd_finset_prod_iff hpp _ _).mp hpd
          exact ((Nat.prime_dvd_prime_iff_eq hpp (Nat.prime_of_mem_primeFactors (hsub hqs))).mp hqp) ▸ hqs
        · intro hp
          exact ⟨Nat.prime_of_mem_primeFactors (hsub hp), Finset.dvd_prod_of_mem id hp, hsq_s.ne_zero⟩
      rw [totient_eq_prod_primeFactors hsq_s hsq_s.ne_zero, hpf_s]
      push_cast; rw [one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors (hsub hp)
      rw [Nat.cast_sub hpp.one_le, Nat.cast_one, one_div]
    rw [hprod_eq]
    have hsub : d.divisors ⊆ (Finset.Icc 1 d).filter (fun b => Squarefree b ∧ Nat.Coprime b 1) := by
      intro b hb
      have hbd := Nat.dvd_of_mem_divisors hb
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hb, Nat.le_of_dvd hd hbd⟩,
        squarefree_of_dvd hsq hbd, Nat.coprime_one_right b⟩
    have hle : (∑ b ∈ d.divisors, (1 : ℝ) / (b.totient : ℝ)) ≤ sqfHarmonic 1 d :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have h := happrox d hd
    simp only [Nat.totient_one, Nat.cast_one, div_one, one_mul] at h
    rw [abs_le] at h
    linarith [le_max_left C 1]

/-! ### 1D Maynard weight `wt1` and its three elementary sums `I1`, `J1`, `M1` -/


end TZPS

import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.BasicSetup

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-!
# Prime Power and Coprime Reduction

Proves:
1. For every odd prime `p`, `fiRep p = fiOddRep p`.
2. Higher prime powers `p^k` (`k >= 2`) and `p = 2` contribute `o(x^(3/4))` to the
   von Mangoldt sum weighted by `fiRep`.
3. Consequently, the asymptotic formula for `sum_{n <= x} fiOddRep n * Lambda n`
   implies both Part B (full von Mangoldt sum) and Part C (prime pair count)
   of the frozen Friedlander-Iwaniec theorem with the exact same constant `cFI`.
-/

/-- For any odd prime `p`, every positive representation `p = a^2 + b^4` is coprime and odd. -/
theorem fiRep_eq_fiOddRep_of_odd_prime {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p) :
    fiRep p = fiOddRep p := by
  unfold fiRep fiOddRep fiOddRepSet
  congr 1
  ext ab
  simp only [Finset.mem_filter]
  refine ⟨fun hab => ⟨hab, ?_⟩, fun hab => hab.1⟩
  rw [mem_fiRepSet_iff] at hab
  rcases hab with ⟨ha1, hb1, heq⟩
  refine ⟨?_, heq.symm ▸ hodd⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set g : ℕ := Nat.gcd ab.1 ab.2
  have hg1 : 1 < g := by
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left ab.2 (by omega)
    omega
  have hg2 : g ^ 2 ∣ p := by
    have ha : g ∣ ab.1 := Nat.gcd_dvd_left ab.1 ab.2
    have hb : g ∣ ab.2 := Nat.gcd_dvd_right ab.1 ab.2
    have ha2 : g ^ 2 ∣ ab.1 ^ 2 := pow_dvd_pow_of_dvd ha 2
    have hb2 : g ^ 2 ∣ ab.2 ^ 4 := by
      have h1 : g ^ 4 ∣ ab.2 ^ 4 := pow_dvd_pow_of_dvd hb 4
      exact dvd_trans (pow_dvd_pow g (by decide : 2 ≤ 4)) h1
    rw [← heq]
    exact dvd_add ha2 hb2
  have hg_dvd_p : g ∣ p := dvd_trans (dvd_pow_self g (by decide : 2 ≠ 0)) hg2
  rcases (Nat.dvd_prime hp).mp hg_dvd_p with h1 | hgp
  · omega
  · rw [hgp] at hg2
    have hp2 : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hg2
    have hlt : p < p ^ 2 := by nlinarith [hp.two_le]
    omega

/-- Pointwise upper bound `fiRep n <= floor(sqrt(sqrt(n)))`. -/
lemma fiRep_le_fourth_root (n : ℕ) :
    fiRep n ≤ ⌊Real.sqrt (Real.sqrt (n : ℝ))⌋₊ := by
  unfold fiRep
  let S : Finset ℕ := Finset.Icc 1 ⌊Real.sqrt (Real.sqrt (n : ℝ))⌋₊
  have hcard : (fiRepSet n).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (fun ab => ab.2) ?_ ?_
    · intro ab hab
      rw [Finset.mem_coe, mem_fiRepSet_iff] at hab
      rw [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨hab.2.1, Nat.le_floor ?_⟩
      have hb4 : ((ab.2 : ℝ) ^ 4) ≤ (n : ℝ) := by
        have h1 : ab.2 ^ 4 ≤ n := by omega
        exact_mod_cast h1
      have hb2 : ((ab.2 : ℝ) ^ 2) ≤ Real.sqrt (n : ℝ) := by
        apply Real.le_sqrt_of_sq_le
        have : ((ab.2 : ℝ) ^ 2) ^ 2 = (ab.2 : ℝ) ^ 4 := by ring
        rw [this]
        exact hb4
      exact Real.le_sqrt_of_sq_le hb2
    · intro ab₁ h1 ab₂ h2 hbeq
      rw [Finset.mem_coe, mem_fiRepSet_iff] at h1 h2
      have hsq : ab₁.1 ^ 2 = ab₂.1 ^ 2 := by
        dsimp only at hbeq
        have : ab₁.1 ^ 2 + ab₁.2 ^ 4 = ab₂.1 ^ 2 + ab₂.2 ^ 4 := h1.2.2.trans h2.2.2.symm
        rw [hbeq] at this
        omega
      have haeq : ab₁.1 = ab₂.1 := by
        nlinarith
      exact Prod.ext haeq hbeq
  have hS : S.card = ⌊Real.sqrt (Real.sqrt (n : ℝ))⌋₊ := by
    simp [S]
  omega

/-- Helper: if `x * y = c ^ 4` and `Coprime x y`, then `x` and `y` are 4th powers. -/
private lemma exists_fourth_powers_of_mul_eq_pow4 {x y c : ℕ}
    (hcop : Nat.Coprime x y) (hmul : x * y = c ^ 4) :
    ∃ u v : ℕ, x = u ^ 4 ∧ y = v ^ 4 ∧ u * v = c := by
  by_cases hx0 : x = 0
  · subst hx0
    have hc0 : c = 0 := by
      have : c ^ 4 = 0 := by simpa using hmul.symm
      exact eq_zero_of_pow_eq_zero this
    subst hc0
    have hy1 : y = 1 := by simpa using hcop
    subst hy1
    exact ⟨0, 1, by decide, by decide, by decide⟩
  · by_cases hy0 : y = 0
    · subst hy0
      have hc0 : c = 0 := by
        have : c ^ 4 = 0 := by simpa using hmul.symm
        exact eq_zero_of_pow_eq_zero this
      subst hc0
      have hx1 : x = 1 := by simpa using hcop
      subst hx1
      exact ⟨1, 0, by decide, by decide, by decide⟩
    · have hc0 : c ≠ 0 := by
        intro hc
        subst hc
        have : x * y = 0 := by simpa using hmul
        rcases mul_eq_zero.mp this with h | h <;> contradiction
      let u : ℕ := ∏ p ∈ x.primeFactors, p ^ (x.factorization p / 4)
      let v : ℕ := ∏ p ∈ y.primeFactors, p ^ (y.factorization p / 4)
      have hdiv : ∀ p : ℕ, 4 ∣ x.factorization p ∧ 4 ∣ y.factorization p := by
        intro p
        have hfac : (x * y).factorization p = (c ^ 4).factorization p := by rw [hmul]
        rw [Nat.factorization_mul hx0 hy0, Finsupp.add_apply, Nat.factorization_pow,
          Finsupp.smul_apply, smul_eq_mul] at hfac
        by_cases hxp : x.factorization p = 0
        · rw [hxp, zero_add] at hfac
          exact ⟨by rw [hxp]; exact dvd_zero 4, ⟨c.factorization p, hfac⟩⟩
        · have hyp : y.factorization p = 0 := by
            by_contra hyp0
            have hpmx : p ∈ x.primeFactors := by
              rw [Nat.mem_primeFactors]
              exact ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hxp),
                Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hxp), hx0⟩
            have hpx : p ∣ x := Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hxp)
            have hpy : p ∣ y := Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hyp0)
            have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hxp)
            have hdvd1 : p ∣ 1 := by
              rw [← Nat.coprime_iff_gcd_eq_one.mp hcop]
              exact Nat.dvd_gcd hpx hpy
            have := Nat.le_of_dvd (by decide) hdvd1
            have := hp_prime.two_le
            omega
          rw [hyp, add_zero] at hfac
          exact ⟨⟨c.factorization p, hfac⟩, by rw [hyp]; exact dvd_zero 4⟩
      have hu : u ^ 4 = x := by
        dsimp [u]
        rw [← Finset.prod_pow]
        have hcongr : ∏ p ∈ x.primeFactors, (p ^ (x.factorization p / 4)) ^ 4 =
            ∏ p ∈ x.primeFactors, p ^ (x.factorization p) := by
          refine Finset.prod_congr rfl ?_
          intro p _
          rw [← pow_mul, Nat.div_mul_cancel (hdiv p).1]
        rw [hcongr]
        exact (Nat.prod_primeFactors_pow_factorization hx0).symm
      have hv : v ^ 4 = y := by
        dsimp [v]
        rw [← Finset.prod_pow]
        have hcongr : ∏ p ∈ y.primeFactors, (p ^ (y.factorization p / 4)) ^ 4 =
            ∏ p ∈ y.primeFactors, p ^ (y.factorization p) := by
          refine Finset.prod_congr rfl ?_
          intro p _
          rw [← pow_mul, Nat.div_mul_cancel (hdiv p).2]
        rw [hcongr]
        exact (Nat.prod_primeFactors_pow_factorization hy0).symm
      refine ⟨u, v, hu.symm, hv.symm, ?_⟩
      have hpow : (u * v) ^ 4 = c ^ 4 := by
        rw [mul_pow, hu, hv, hmul]
      exact Nat.pow_left_injective (by decide : 4 ≠ 0) hpow

/-- Elementary upper bound on the number of pairs `(a, b)` with `a^2 + b^4 = p^2 <= N` for `p` prime. -/
lemma card_prime_sq_pairs_le (N : ℕ) :
    (∑ p ∈ (Finset.Icc 2 N).filter (fun p => Nat.Prime p ∧ p ^ 2 ≤ N), fiRep (p ^ 2)) ≤
      3 * (⌊Real.sqrt (Real.sqrt (N : ℝ))⌋₊) ^ 2 := by
  classical
  set B : ℕ := ⌊Real.sqrt (Real.sqrt (N : ℝ))⌋₊
  set P2 : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 B)).filter
      (fun ab => ∃ p : ℕ, Nat.Prime p ∧ ab.1 ^ 2 + ab.2 ^ 4 = p ^ 2 ∧ p ^ 2 ≤ N)
  have hsum_eq :
      (∑ p ∈ (Finset.Icc 2 N).filter (fun p => Nat.Prime p ∧ p ^ 2 ≤ N), fiRep (p ^ 2)) =
        P2.card := by
    have hdisj :
        ((Finset.Icc 2 N).filter (fun p => Nat.Prime p ∧ p ^ 2 ≤ N)).biUnion
          (fun p => fiRepSet (p ^ 2)) = P2 := by
      ext ab
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc, mem_fiRepSet_iff,
        Finset.mem_product, P2]
      constructor
      · rintro ⟨p, ⟨⟨hp2, _⟩, hpr, hpN⟩, ha1, hb1, heq⟩
        have haN : ab.1 ≤ N := by
          have h1 : ab.1 ≤ ab.1 ^ 2 := Nat.le_self_pow (by decide) ab.1
          omega
        have hbB : ab.2 ≤ B := by
          apply Nat.le_floor
          have hb4 : ((ab.2 : ℝ) ^ 4) ≤ (N : ℝ) := by
            have h1 : ab.2 ^ 4 ≤ N := by omega
            exact_mod_cast h1
          have hb2 : ((ab.2 : ℝ) ^ 2) ≤ Real.sqrt (N : ℝ) := by
            apply Real.le_sqrt_of_sq_le
            have : ((ab.2 : ℝ) ^ 2) ^ 2 = (ab.2 : ℝ) ^ 4 := by ring
            rw [this]
            exact hb4
          exact Real.le_sqrt_of_sq_le hb2
        exact ⟨⟨⟨ha1, haN⟩, ⟨hb1, hbB⟩⟩, ⟨p, hpr, heq, hpN⟩⟩
      · rintro ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, ⟨p, hpr, heq, hpN⟩⟩
        have hp_le_N : p ≤ N := le_trans (Nat.le_self_pow (by decide) p) hpN
        exact ⟨p, ⟨⟨hpr.two_le, hp_le_N⟩, hpr, hpN⟩, ha1, hb1, heq⟩
    rw [← hdisj, Finset.card_biUnion]
    · rfl
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ab h1 h2
      rw [mem_fiRepSet_iff] at h1 h2
      have hsq : p₁ ^ 2 = p₂ ^ 2 := h1.2.2.symm.trans h2.2.2
      exact hne (Nat.pow_left_injective (by decide : 2 ≠ 0) hsq)
  rw [hsum_eq]
  -- Map each `(a, b) ∈ P2` injectively into `Fin 3 × Icc 1 B × Icc 1 B`
  let T : Finset (Fin 3 × ℕ × ℕ) :=
    (Finset.univ : Finset (Fin 3)) ×ˢ ((Finset.Icc 1 B) ×ˢ (Finset.Icc 1 B))
  have hTcard : T.card = 3 * B ^ 2 := by
    simp [T, sq]
  rw [← hTcard]
  have hex : ∀ ab ∈ P2, ∃ t ∈ T,
      (t.1 = 0 ∧ t.2.1 * t.2.2 = ab.2 ∧ 2 * ab.1 + t.2.1 ^ 4 = t.2.2 ^ 4) ∨
      (t.1 = 1 ∧ 2 * (t.2.1 * t.2.2) = ab.2 ∧ ab.1 + t.2.1 ^ 4 = 4 * t.2.2 ^ 4) ∨
      (t.1 = 2 ∧ 2 * (t.2.1 * t.2.2) = ab.2 ∧ ab.1 + 4 * t.2.1 ^ 4 = t.2.2 ^ 4) := by
    intro ab hab
    simp only [P2, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
    rcases hab with ⟨⟨⟨ha1, _⟩, ⟨hb1, hbB⟩⟩, ⟨p, hpr, heq, _⟩⟩
    have ha_lt_p : ab.1 < p := by
      have : ab.1 ^ 2 < p ^ 2 := by
        have hb4 : 0 < ab.2 ^ 4 := by positivity
        omega
      nlinarith
    have hprod : (p - ab.1) * (p + ab.1) = ab.2 ^ 4 := by
      have : (p - ab.1) * (p + ab.1) + ab.1 ^ 2 = p ^ 2 := by
        zify [le_of_lt ha_lt_p]
        ring
      omega
    have hp_ndvd_b : ¬ p ∣ ab.2 := by
      intro hdvd
      have h4 : p ^ 4 ∣ ab.2 ^ 4 := pow_dvd_pow_of_dvd hdvd 4
      have hle : p ^ 4 ≤ ab.2 ^ 4 := Nat.le_of_dvd (by positivity) h4
      have h2 : 2 ≤ p := hpr.two_le
      have hp2 : 4 ≤ p ^ 2 := by nlinarith
      have hlt : p ^ 2 < p ^ 4 := by
        have hsq : p ^ 4 = p ^ 2 * p ^ 2 := by ring
        nlinarith
      omega
    have hp_ne_2 : p ≠ 2 := by
      intro hp2
      subst hp2
      have : ab.1 ^ 2 + ab.2 ^ 4 = 4 := heq
      have ha_le : ab.1 ≤ 1 := by
        by_contra h
        have h2 : 2 ≤ ab.1 := by omega
        have : 4 ≤ ab.1 ^ 2 := by nlinarith
        have : 1 ≤ ab.2 ^ 4 := one_le_pow₀ hb1
        omega
      have hb_le : ab.2 ≤ 1 := by
        by_contra h
        have h2 : 2 ≤ ab.2 := by omega
        have : 2 ^ 4 ≤ ab.2 ^ 4 := Nat.pow_le_pow_left h2 4
        omega
      have ha1' : ab.1 = 1 := by omega
      have hb1' : ab.2 = 1 := by omega
      rw [ha1', hb1'] at this
      omega
    have hp_odd : Odd p := hpr.odd_of_ne_two hp_ne_2
    rcases Nat.even_or_odd ab.2 with hb_even | hb_odd
    · -- Even `b = 2 * c`
      rcases hb_even with ⟨c, hc⟩
      have hb_eq : ab.2 = 2 * c := by omega
      have hc1 : 1 ≤ c := by omega
      have hcB : c ≤ B := by omega
      have hpar : Even (p - ab.1) ∧ Even (p + ab.1) := by
        have hpa_even : Even ((p - ab.1) * (p + ab.1)) := by
          rw [hprod, hb_eq]
          exact ⟨8 * c ^ 4, by ring⟩
        have hsum_even : Even ((p - ab.1) + (p + ab.1)) := by
          have : (p - ab.1) + (p + ab.1) = 2 * p := by omega
          rw [this]
          exact even_two_mul p
        rcases Nat.even_mul.mp hpa_even with h1 | h2
        · refine ⟨h1, ?_⟩
          rcases h1 with ⟨k, hk⟩
          rcases hsum_even with ⟨m, hm⟩
          exact ⟨m - k, by omega⟩
        · refine ⟨?_, h2⟩
          rcases h2 with ⟨k, hk⟩
          rcases hsum_even with ⟨m, hm⟩
          exact ⟨m - k, by omega⟩
      rcases hpar.1 with ⟨x1, hx1⟩
      rcases hpar.2 with ⟨x2, hx2⟩
      have hx1_eq : p - ab.1 = 2 * x1 := by omega
      have hx2_eq : p + ab.1 = 2 * x2 := by omega
      have hmul : x1 * x2 = 4 * c ^ 4 := by
        have : (2 * x1) * (2 * x2) = (2 * c) ^ 4 := by
          rw [← hx1_eq, ← hx2_eq, ← hb_eq, hprod]
        linarith
      have hcop : Nat.Coprime x1 x2 := by
        rw [Nat.coprime_iff_gcd_eq_one]
        set g := Nat.gcd x1 x2
        have hg_dvd_p : g ∣ p := by
          have h1 : g ∣ x1 + x2 := dvd_add (Nat.gcd_dvd_left x1 x2) (Nat.gcd_dvd_right x1 x2)
          have hsum : x1 + x2 = p := by omega
          rwa [hsum] at h1
        rcases (Nat.dvd_prime hpr).mp hg_dvd_p with h1 | hgp
        · exact h1
        · exfalso
          have h1 : p ∣ x1 := hgp ▸ Nat.gcd_dvd_left x1 x2
          have h2 : p ∣ 4 * c ^ 4 := hmul ▸ dvd_mul_of_dvd_left h1 x2
          rcases hpr.dvd_mul.mp h2 with h4 | hc4
          · have h2p : p ∣ 2 ^ 2 := h4
            have h2p' : p ∣ 2 := hpr.dvd_of_dvd_pow h2p
            have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) h2p'
            have hge2 : 2 ≤ p := hpr.two_le
            omega
          · exact hp_ndvd_b (hb_eq ▸ dvd_mul_of_dvd_right (hpr.dvd_of_dvd_pow hc4) 2)
      -- One of x1, x2 is divisible by 4, and the other is odd
      have h4dvd : 4 ∣ x1 * x2 := ⟨c ^ 4, hmul⟩
      have hcases : 4 ∣ x1 ∨ 4 ∣ x2 := by
        by_cases h2x1 : 2 ∣ x1
        · left
          have h2ndvd : ¬ 2 ∣ x2 := by
            intro h2x2
            have h2g : 2 ∣ Nat.gcd x1 x2 := Nat.dvd_gcd h2x1 h2x2
            rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at h2g
            omega
          have hcop4 : Nat.Coprime 4 x2 := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide]
            exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2ndvd |>.pow_left 2
          exact hcop4.dvd_of_dvd_mul_right h4dvd
        · right
          have hcop4 : Nat.Coprime 4 x1 := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide]
            exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2x1 |>.pow_left 2
          exact hcop4.dvd_of_dvd_mul_left h4dvd
      rcases hcases with ⟨y1, hy1⟩ | ⟨y2, hy2⟩
      · have hcop' : Nat.Coprime y1 x2 := by
          have h1 : Nat.Coprime (4 * y1) x2 := hy1 ▸ hcop
          exact (Nat.coprime_mul_iff_left.mp h1).2
        have hmul' : y1 * x2 = c ^ 4 := by
          have h4 : 4 * (y1 * x2) = 4 * c ^ 4 := by
            have : (4 * y1) * x2 = 4 * c ^ 4 := hy1 ▸ hmul
            linarith
          exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) h4
        rcases exists_fourth_powers_of_mul_eq_pow4 hcop' hmul' with ⟨u, v, hu, hv, huv⟩
        have hu1 : 1 ≤ u := by
          by_contra h0
          have : u = 0 := by omega
          rw [this, zero_mul] at huv; omega
        have hv1 : 1 ≤ v := by
          by_contra h0
          have : v = 0 := by omega
          rw [this, mul_zero] at huv; omega
        have huB : u ≤ B := le_trans (Nat.le_mul_of_pos_right u (by omega : 0 < v)) (huv.le.trans hcB)
        have hvB : v ≤ B := le_trans (Nat.le_mul_of_pos_left v (by omega : 0 < u)) (huv.le.trans hcB)
        have hrel1 : 2 * (u * v) = ab.2 := by rw [huv, hb_eq]
        have hrel2 : ab.1 + 4 * u ^ 4 = v ^ 4 := by
          have hsum : 2 * ab.1 = 2 * x2 - 2 * x1 := by omega
          have hsub : ab.1 + x1 = x2 := by omega
          rw [hy1, hu, hv] at hsub
          exact hsub
        refine ⟨(2, u, v), ?_, Or.inr (Or.inr ⟨rfl, hrel1, hrel2⟩)⟩
        simp only [T, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
        exact ⟨⟨hu1, huB⟩, ⟨hv1, hvB⟩⟩
      · have hcop' : Nat.Coprime x1 y2 := by
          have h1 : Nat.Coprime x1 (4 * y2) := hy2 ▸ hcop
          exact (Nat.coprime_mul_iff_right.mp h1).2
        have hmul' : x1 * y2 = c ^ 4 := by
          have h4 : 4 * (x1 * y2) = 4 * c ^ 4 := by
            have : x1 * (4 * y2) = 4 * c ^ 4 := hy2 ▸ hmul
            linarith
          exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) h4
        rcases exists_fourth_powers_of_mul_eq_pow4 hcop' hmul' with ⟨u, v, hu, hv, huv⟩
        have hu1 : 1 ≤ u := by
          by_contra h0
          have : u = 0 := by omega
          rw [this, zero_mul] at huv; omega
        have hv1 : 1 ≤ v := by
          by_contra h0
          have : v = 0 := by omega
          rw [this, mul_zero] at huv; omega
        have huB : u ≤ B := le_trans (Nat.le_mul_of_pos_right u (by omega : 0 < v)) (huv.le.trans hcB)
        have hvB : v ≤ B := le_trans (Nat.le_mul_of_pos_left v (by omega : 0 < u)) (huv.le.trans hcB)
        have hrel1 : 2 * (u * v) = ab.2 := by rw [huv, hb_eq]
        have hrel2 : ab.1 + u ^ 4 = 4 * v ^ 4 := by
          have hsub : ab.1 + x1 = x2 := by omega
          rw [hy2, hu, hv] at hsub
          exact hsub
        refine ⟨(1, u, v), ?_, Or.inr (Or.inl ⟨rfl, hrel1, hrel2⟩)⟩
        simp only [T, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
        exact ⟨⟨hu1, huB⟩, ⟨hv1, hvB⟩⟩
    · -- Odd `b`
      have hcop : Nat.Coprime (p - ab.1) (p + ab.1) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        set g := Nat.gcd (p - ab.1) (p + ab.1)
        have hg_dvd_2p : g ∣ 2 * p := by
          have h1 : g ∣ (p - ab.1) + (p + ab.1) :=
            dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
          have hsum : (p - ab.1) + (p + ab.1) = 2 * p := by omega
          rwa [hsum] at h1
        have hg_odd : Odd g := by
          have hg_dvd_b4 : g ∣ ab.2 ^ 4 :=
            hprod ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) (p + ab.1)
          have hb4_odd : Odd (ab.2 ^ 4) := Odd.pow hb_odd
          by_contra hnot
          rw [Nat.not_odd_iff_even] at hnot
          rcases hnot with ⟨r, hr⟩
          rcases hg_dvd_b4 with ⟨m, hm⟩
          have hb4_even : Even (ab.2 ^ 4) := ⟨r * m, by rw [hm, hr]; ring⟩
          exact (Nat.not_even_iff_odd.mpr hb4_odd) hb4_even
        have hcop2 : Nat.Coprime g 2 := by
          rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
          intro h2g
          rcases hg_odd with ⟨k, hk⟩
          rcases h2g with ⟨m, hm⟩
          omega
        have hg_dvd_p : g ∣ p := hcop2.dvd_of_dvd_mul_left hg_dvd_2p
        rcases (Nat.dvd_prime hpr).mp hg_dvd_p with h1 | hgp
        · exact h1
        · exfalso
          have hgd : g ∣ p - ab.1 := Nat.gcd_dvd_left (p - ab.1) (p + ab.1)
          rw [hgp] at hgd
          have h1 : p ∣ ab.2 ^ 4 := hprod ▸ dvd_mul_of_dvd_left hgd (p + ab.1)
          exact hp_ndvd_b (hpr.dvd_of_dvd_pow h1)
      rcases exists_fourth_powers_of_mul_eq_pow4 hcop hprod with ⟨u, v, hu, hv, huv⟩
      have hu1 : 1 ≤ u := by
        by_contra h0
        have : u = 0 := by omega
        rw [this, zero_mul] at huv; omega
      have hv1 : 1 ≤ v := by
        by_contra h0
        have : v = 0 := by omega
        rw [this, mul_zero] at huv; omega
      have huB : u ≤ B := le_trans (Nat.le_mul_of_pos_right u (by omega : 0 < v)) (huv.le.trans hbB)
      have hvB : v ≤ B := le_trans (Nat.le_mul_of_pos_left v (by omega : 0 < u)) (huv.le.trans hbB)
      have hrel : 2 * ab.1 + u ^ 4 = v ^ 4 := by
        have hsub : 2 * ab.1 + (p - ab.1) = p + ab.1 := by omega
        rw [hu, hv] at hsub
        exact hsub
      refine ⟨(0, u, v), ?_, Or.inl ⟨rfl, huv, hrel⟩⟩
      simp only [T, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
      exact ⟨⟨hu1, huB⟩, ⟨hv1, hvB⟩⟩
  choose f hfT hfprop using fun (ab : P2) => hex ab.1 ab.2
  refine Finset.card_le_card_of_injOn (fun ab => if h : ab ∈ P2 then f ⟨ab, h⟩ else (0, 0, 0)) ?_ ?_
  · intro ab hab
    rw [Finset.mem_coe] at hab ⊢
    simpa [hab] using hfT ⟨ab, hab⟩
  · intro ab₁ h1 ab₂ h2 hfeq
    rw [Finset.mem_coe] at h1 h2
    simp only [h1, h2, ↓reduceDIte] at hfeq
    have hp1 := hfprop ⟨ab₁, h1⟩
    have hp2 := hfprop ⟨ab₂, h2⟩
    rw [hfeq] at hp1
    rcases hp1 with ⟨hc1, hb1, ha1⟩ | ⟨hc1, hb1, ha1⟩ | ⟨hc1, hb1, ha1⟩ <;>
    rcases hp2 with ⟨hc2, hb2, ha2⟩ | ⟨hc2, hb2, ha2⟩ | ⟨hc2, hb2, ha2⟩ <;>
    first
      | (exfalso; rw [hc1] at hc2; exact absurd hc2 (by decide))
      | (exact Prod.ext (by linarith) (by linarith))

/-- Sum of `fiRep n` over all prime powers `p^k <= N` with `k >= 3`. -/
lemma sum_fiRep_prime_ge_cube_le (N : ℕ) (hN : 2 ≤ N) :
    letI := Classical.propDecidable;
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∃ p k : ℕ, Nat.Prime p ∧ 3 ≤ k ∧ n = p ^ k),
      (fiRep n : ℝ)) ≤
      ((N : ℝ) ^ ((1 : ℝ) / 3)) * (Real.log (N : ℝ) / Real.log 2 + 1) *
        ((N : ℝ) ^ ((1 : ℝ) / 4)) := by
  classical
  set S3 : Finset ℕ :=
    (Finset.Icc 1 N).filter (fun n => ∃ p k : ℕ, Nat.Prime p ∧ 3 ≤ k ∧ n = p ^ k)
  set Pmax : ℕ := ⌊(N : ℝ) ^ ((1 : ℝ) / 3)⌋₊
  set Kmax : ℕ := ⌊Real.log (N : ℝ) / Real.log 2⌋₊
  have hS3_sub : S3 ⊆ ((Finset.Icc 1 Pmax) ×ˢ (Finset.Icc 0 Kmax)).image (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    simp only [S3, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨_, hnN⟩, ⟨p, k, hpr, hk3, rfl⟩⟩
    rw [Finset.mem_image]
    refine ⟨(p, k), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_Icc]
    have hp1 : 1 ≤ p := le_trans (by decide : 1 ≤ 2) hpr.two_le
    have hpP : p ≤ Pmax := by
      apply Nat.le_floor
      have hp3 : (p : ℝ) ^ (3 : ℕ) ≤ (N : ℝ) := by
        have h1 : p ^ 3 ≤ p ^ k := Nat.pow_le_pow_right hp1 hk3
        exact_mod_cast le_trans h1 hnN
      have hpos : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      have h1 : ((p : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) hp3 (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos] at h1
      norm_num at h1
      exact h1
    have hkK : k ≤ Kmax := by
      apply Nat.le_floor
      have h2k : (2 : ℝ) ^ k ≤ (N : ℝ) := by
        have h1 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hpr.two_le k
        exact_mod_cast le_trans h1 hnN
      have hlog : Real.log ((2 : ℝ) ^ k) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by positivity) h2k
      rw [Real.log_pow] at hlog
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      exact (le_div_iff₀ hlog2).mpr hlog
    exact ⟨⟨hp1, hpP⟩, ⟨Nat.zero_le k, hkK⟩⟩
  have hcard : (S3.card : ℝ) ≤ ((N : ℝ) ^ ((1 : ℝ) / 3)) * (Real.log (N : ℝ) / Real.log 2 + 1) := by
    have h1 : S3.card ≤ Pmax * (Kmax + 1) := by
      have hc := le_trans (Finset.card_le_card hS3_sub) Finset.card_image_le
      simpa [Finset.card_product] using hc
    have h2 : (S3.card : ℝ) ≤ (Pmax : ℝ) * ((Kmax : ℝ) + 1) := by exact_mod_cast h1
    have hP : (Pmax : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
    have hK : (Kmax : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
      apply Nat.floor_le
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      exact div_nonneg (Real.log_nonneg hN1) (le_of_lt (Real.log_pos (by norm_num)))
    have hP0 : (0 : ℝ) ≤ (Pmax : ℝ) := Nat.cast_nonneg Pmax
    have hK0 : (0 : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 + 1 := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have := div_nonneg (Real.log_nonneg hN1) (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
      linarith
    exact le_trans h2 (mul_le_mul hP (by linarith) (by positivity) (by positivity))
  have hpt : ∀ n ∈ S3, (fiRep n : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    intro n hn
    simp only [S3, Finset.mem_filter, Finset.mem_Icc] at hn
    have h1 : (fiRep n : ℝ) ≤ (⌊Real.sqrt (Real.sqrt (n : ℝ))⌋₊ : ℝ) :=
      Nat.cast_le.mpr (fiRep_le_fourth_root n)
    have h2 : (⌊Real.sqrt (Real.sqrt (n : ℝ))⌋₊ : ℝ) ≤ Real.sqrt (Real.sqrt (n : ℝ)) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have h3 : Real.sqrt (Real.sqrt (n : ℝ)) ≤ Real.sqrt (Real.sqrt (N : ℝ)) :=
      Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (Nat.cast_le.mpr hn.1.2))
    have h4 : Real.sqrt (Real.sqrt (N : ℝ)) = (N : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg N)]
      norm_num
    linarith
  calc
    (∑ n ∈ S3, (fiRep n : ℝ))
      ≤ ∑ _n ∈ S3, (N : ℝ) ^ ((1 : ℝ) / 4) := Finset.sum_le_sum hpt
    _ = (S3.card : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 4)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((N : ℝ) ^ ((1 : ℝ) / 3)) * (Real.log (N : ℝ) / Real.log 2 + 1)) *
          ((N : ℝ) ^ ((1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)

/-- Bound on the difference between the full von Mangoldt sum and the odd-prime weighted sum. -/
theorem sum_fiRep_vonMangoldt_nonprime_le {x : ℝ} (hx : 4 ≤ x) :
    (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n),
      (fiRep n : ℝ) * ArithmeticFunction.vonMangoldt n) ≤
      (3 * (x ^ ((1 : ℝ) / 2)) +
        (x ^ ((7 : ℝ) / 12)) * (Real.log x / Real.log 2 + 1)) * Real.log x := by
  classical
  set N : ℕ := ⌊x⌋₊
  have hN4 : 4 ≤ N := Nat.le_floor hx
  have hN2 : 2 ≤ N := by omega
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  set S2 : Finset ℕ := (Finset.Icc 2 N).filter (fun p => Nat.Prime p ∧ p ^ 2 ≤ N)
  set S3 : Finset ℕ :=
    (Finset.Icc 1 N).filter (fun n => ∃ p k : ℕ, Nat.Prime p ∧ 3 ≤ k ∧ n = p ^ k)
  have hstep1 :
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
        (fiRep n : ℝ) * ArithmeticFunction.vonMangoldt n) ≤
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n ∧ IsPrimePow n),
        (fiRep n : ℝ)) * Real.log x := by
    rw [Finset.sum_mul]
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum ?_
    intro n hn
    rw [Finset.mem_Icc] at hn
    by_cases hnp : ¬ Nat.Prime n
    · by_cases hpp : IsPrimePow n
      · simp only [hnp, hpp]
        have hlam : ArithmeticFunction.vonMangoldt n ≤ Real.log x := by
          have h1 : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
            ArithmeticFunction.vonMangoldt_le_log
          have h2 : Real.log (n : ℝ) ≤ Real.log x :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < n))
              (le_trans (Nat.cast_le.mpr hn.2) hNx)
          linarith
        exact mul_le_mul_of_nonneg_left hlam (Nat.cast_nonneg _)
      · have hzero : ArithmeticFunction.vonMangoldt n = 0 := by
          rw [ArithmeticFunction.vonMangoldt_eq_zero_iff]
          exact hpp
        simp [hnp, hpp, hzero]
    · simp only [hnp, false_and, ↓reduceIte, le_refl]
  have hsub :
      (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n ∧ IsPrimePow n) ⊆
        S2.image (fun p => p ^ 2) ∪ S3 := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnN⟩, hnp, hpp⟩
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨p, k, hpr, hk0, rfl⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      simp only [pow_one] at hnp
      exact hnp hpr
    rw [Finset.mem_union]
    by_cases hk_eq2 : k = 2
    · left
      subst hk_eq2
      rw [Finset.mem_image]
      refine ⟨p, ?_, rfl⟩
      simp only [S2, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hpr.two_le, le_trans (Nat.le_self_pow (by decide) p) hnN⟩, hpr, hnN⟩
    · right
      simp only [S3, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hn1, hnN⟩, ⟨p, k, hpr, by omega, rfl⟩⟩
  have hsum_union :
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n ∧ IsPrimePow n), (fiRep n : ℝ)) ≤
        (∑ n ∈ S2.image (fun p => p ^ 2), (fiRep n : ℝ)) + (∑ n ∈ S3, (fiRep n : ℝ)) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ => (Nat.cast_nonneg (fiRep n) : (0 : ℝ) ≤ (fiRep n : ℝ)))
    have h2 := Finset.sum_union_inter (s₁ := S2.image (fun p => p ^ 2)) (s₂ := S3)
      (f := fun n => (fiRep n : ℝ))
    have h3 : 0 ≤ ∑ n ∈ S2.image (fun p => p ^ 2) ∩ S3, (fiRep n : ℝ) :=
      Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    linarith
  have hS2_bound : (∑ n ∈ S2.image (fun p => p ^ 2), (fiRep n : ℝ)) ≤ 3 * (x ^ ((1 : ℝ) / 2)) := by
    rw [Finset.sum_image (fun p₁ _ p₂ _ h => Nat.pow_left_injective (by decide : 2 ≠ 0) h)]
    have h1 : (∑ p ∈ S2, (fiRep (p ^ 2) : ℝ)) ≤
        3 * ((⌊Real.sqrt (Real.sqrt (N : ℝ))⌋₊ : ℝ) ^ 2) := by
      have hc := card_prime_sq_pairs_le N
      exact_mod_cast hc
    have h2 : (⌊Real.sqrt (Real.sqrt (N : ℝ))⌋₊ : ℝ) ^ 2 ≤ x ^ ((1 : ℝ) / 2) := by
      have ha : (⌊Real.sqrt (Real.sqrt (N : ℝ))⌋₊ : ℝ) ≤ Real.sqrt (Real.sqrt (N : ℝ)) :=
        Nat.floor_le (Real.sqrt_nonneg _)
      have hb : Real.sqrt (Real.sqrt (N : ℝ)) ≤ Real.sqrt (Real.sqrt x) :=
        Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hNx)
      have hc : (⌊Real.sqrt (Real.sqrt (N : ℝ))⌋₊ : ℝ) ^ 2 ≤ (Real.sqrt (Real.sqrt x)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (le_trans ha hb) 2
      have hsqx : (Real.sqrt (Real.sqrt x)) ^ 2 = x ^ ((1 : ℝ) / 2) := by
        rw [Real.sq_sqrt (Real.sqrt_nonneg x), Real.sqrt_eq_rpow]
      exact le_trans hc hsqx.le
    linarith
  have hS3_bound :
      (∑ n ∈ S3, (fiRep n : ℝ)) ≤
        (x ^ ((7 : ℝ) / 12)) * (Real.log x / Real.log 2 + 1) := by
    have h1 := sum_fiRep_prime_ge_cube_le N hN2
    have hmul : ((N : ℝ) ^ ((1 : ℝ) / 3)) * ((N : ℝ) ^ ((1 : ℝ) / 4)) = (N : ℝ) ^ ((7 : ℝ) / 12) := by
      rw [← Real.rpow_add hNpos]
      norm_num
    have hrew : ((N : ℝ) ^ ((1 : ℝ) / 3)) * (Real.log (N : ℝ) / Real.log 2 + 1) *
        ((N : ℝ) ^ ((1 : ℝ) / 4)) =
        ((N : ℝ) ^ ((7 : ℝ) / 12)) * (Real.log (N : ℝ) / Real.log 2 + 1) := by
      rw [← hmul]
      ring
    rw [hrew] at h1
    have hpow : (N : ℝ) ^ ((7 : ℝ) / 12) ≤ x ^ ((7 : ℝ) / 12) :=
      Real.rpow_le_rpow (le_of_lt hNpos) hNx (by norm_num)
    have hlog : Real.log (N : ℝ) / Real.log 2 + 1 ≤ Real.log x / Real.log 2 + 1 := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hl : Real.log (N : ℝ) ≤ Real.log x := Real.log_le_log hNpos hNx
      have hd : Real.log (N : ℝ) / Real.log 2 ≤ Real.log x / Real.log 2 :=
        div_le_div_of_nonneg_right hl (le_of_lt hlog2)
      linarith
    have hpos1 : 0 ≤ Real.log (N : ℝ) / Real.log 2 + 1 := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have := div_nonneg (Real.log_nonneg hN1) (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
      linarith
    exact le_trans h1 (mul_le_mul hpow hlog hpos1 (by positivity))
  have htot :
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n ∧ IsPrimePow n), (fiRep n : ℝ)) ≤
        3 * (x ^ ((1 : ℝ) / 2)) + (x ^ ((7 : ℝ) / 12)) * (Real.log x / Real.log 2 + 1) :=
    le_trans hsum_union (add_le_add hS2_bound hS3_bound)
  exact le_trans hstep1 (mul_le_mul_of_nonneg_right htot hlogx)

/-- Difference between the full `fiRep` von Mangoldt sum and the `fiOddRep` von Mangoldt sum. -/
theorem abs_sum_fiRep_sub_fiOddRep_vonMangoldt_le {x : ℝ} (hx : 4 ≤ x) :
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiRep n : ℝ) * ArithmeticFunction.vonMangoldt n) -
     (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiOddRep n : ℝ) * ArithmeticFunction.vonMangoldt n)| ≤
      Real.log 2 +
      (3 * (x ^ ((1 : ℝ) / 2)) +
        (x ^ ((7 : ℝ) / 12)) * (Real.log x / Real.log 2 + 1)) * Real.log x := by
  classical
  set N : ℕ := ⌊x⌋₊
  have hge : ∀ n : ℕ, fiOddRep n ≤ fiRep n := by
    intro n
    unfold fiOddRep fiRep fiOddRepSet
    exact Finset.card_le_card (fun ab hab => (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hab |>.1)
  have hdiff_nonneg :
      0 ≤ (∑ n ∈ Finset.Icc 1 N, (fiRep n : ℝ) * ArithmeticFunction.vonMangoldt n) -
          (∑ n ∈ Finset.Icc 1 N, (fiOddRep n : ℝ) * ArithmeticFunction.vonMangoldt n) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg ?_
    intro n _
    have hle : (fiOddRep n : ℝ) ≤ (fiRep n : ℝ) := Nat.cast_le.mpr (hge n)
    have hlam : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    nlinarith
  rw [abs_of_nonneg hdiff_nonneg, ← Finset.sum_sub_distrib]
  have hsplit :
      (∑ n ∈ Finset.Icc 1 N,
        ((fiRep n : ℝ) * ArithmeticFunction.vonMangoldt n -
         (fiOddRep n : ℝ) * ArithmeticFunction.vonMangoldt n)) ≤
      (if 2 ∈ Finset.Icc 1 N then (fiRep 2 : ℝ) * ArithmeticFunction.vonMangoldt 2 else 0) +
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
        (fiRep n : ℝ) * ArithmeticFunction.vonMangoldt n) := by
    rw [Finset.sum_filter]
    have h2 :
        (if 2 ∈ Finset.Icc 1 N then (fiRep 2 : ℝ) * ArithmeticFunction.vonMangoldt 2 else 0) =
          ∑ n ∈ Finset.Icc 1 N,
            if n = 2 then (fiRep n : ℝ) * ArithmeticFunction.vonMangoldt n else 0 := by
      rw [Finset.sum_ite_eq']
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro n _
    by_cases hp : Nat.Prime n
    · by_cases h2n : n = 2
      · subst h2n
        simp only [hp, not_true_eq_false, ↓reduceIte, add_zero]
        have h0 : 0 ≤ (fiOddRep 2 : ℝ) * ArithmeticFunction.vonMangoldt 2 :=
          mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
        linarith
      · have hodd : Odd n := hp.odd_of_ne_two h2n
        rw [fiRep_eq_fiOddRep_of_odd_prime hp hodd]
        simp [hp, h2n]
    · simp only [hp, not_false_eq_true, ↓reduceIte]
      have h0 : 0 ≤ (fiOddRep n : ℝ) * ArithmeticFunction.vonMangoldt n :=
        mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
      have hite0 : 0 ≤ (if n = 2 then (fiRep n : ℝ) * ArithmeticFunction.vonMangoldt n else 0) := by
        split_ifs
        · exact mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
        · exact le_refl 0
      linarith
  have hfi2 : fiRep 2 ≤ 1 := by
    have h := fiRep_le_fourth_root 2
    have hlt : Real.sqrt (Real.sqrt (2 : ℝ)) < 2 := by
      have h1 : Real.sqrt (2 : ℝ) < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      have h2 : Real.sqrt (Real.sqrt (2 : ℝ)) < Real.sqrt 2 :=
        Real.sqrt_lt_sqrt (Real.sqrt_nonneg 2) h1
      linarith
    have hfl : ⌊Real.sqrt (Real.sqrt (2 : ℝ))⌋₊ ≤ 1 := by
      have : ⌊Real.sqrt (Real.sqrt (2 : ℝ))⌋₊ < 2 := (Nat.floor_lt (Real.sqrt_nonneg _)).mpr hlt
      omega
    norm_num at h
    omega
  have hterm2 :
      (if 2 ∈ Finset.Icc 1 N then (fiRep 2 : ℝ) * ArithmeticFunction.vonMangoldt 2 else 0) ≤
        Real.log 2 := by
    split_ifs
    · rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
      have h1 : (fiRep 2 : ℝ) ≤ 1 := by exact_mod_cast hfi2
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      norm_num
      nlinarith
    · exact Real.log_nonneg (by norm_num)
  exact le_trans hsplit (add_le_add hterm2 (sum_fiRep_vonMangoldt_nonprime_le hx))

/-- Helper: `log x / x^a -> 0` implies the prime-power error is `o(x^(3/4))`. -/
lemma prime_power_error_little_o (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      Real.log 2 +
        (3 * (x ^ ((1 : ℝ) / 2)) +
          (x ^ ((7 : ℝ) / 12)) * (Real.log x / Real.log 2 + 1)) * Real.log x ≤
        ε * (x ^ ((3 : ℝ) / 4)) := by
  have ht1 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / 24)) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 24)).tendsto_div_nhds_zero
  have ht2 : Filter.Tendsto (fun x : ℝ => (x ^ ((1 : ℝ) / 24))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num))
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hbound_eventually :
      ∀ᶠ x : ℝ in Filter.atTop,
        Real.log x ≤ x ^ ((1 : ℝ) / 24) ∧
        (1 : ℝ) ≤ x ^ ((1 : ℝ) / 24) ∧
        (Real.log 2 + (3 + (1 / Real.log 2 + 1))) * (x ^ ((1 : ℝ) / 24))⁻¹ ≤ ε := by
    have h1 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x / x ^ ((1 : ℝ) / 24) ≤ 1 :=
      (ht1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono (fun _ h => le_of_lt h)
    have h2 : ∀ᶠ x : ℝ in Filter.atTop, (4 : ℝ) ≤ x := Filter.eventually_ge_atTop 4
    have hCpos : 0 < Real.log 2 + (3 + (1 / Real.log 2 + 1)) := by positivity
    have h3 : ∀ᶠ x : ℝ in Filter.atTop,
        (x ^ ((1 : ℝ) / 24))⁻¹ ≤ ε / (Real.log 2 + (3 + (1 / Real.log 2 + 1))) :=
      (ht2.eventually (gt_mem_nhds (div_pos hε hCpos))).mono (fun _ h => le_of_lt h)
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    have hxpos : 0 < x := by linarith
    have hppos : 0 < x ^ ((1 : ℝ) / 24) := Real.rpow_pos_of_pos hxpos _
    have h1' : Real.log x ≤ x ^ ((1 : ℝ) / 24) := by
      rwa [div_le_one hppos] at hx1
    have h2' : 1 ≤ x ^ ((1 : ℝ) / 24) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have h3' : (Real.log 2 + (3 + (1 / Real.log 2 + 1))) * (x ^ ((1 : ℝ) / 24))⁻¹ ≤ ε := by
      rwa [le_div_iff₀' hCpos] at hx3
    exact ⟨h1', h2', h3'⟩
  rw [Filter.eventually_atTop] at hbound_eventually
  rcases hbound_eventually with ⟨X₁, hX₁⟩
  refine ⟨max 4 X₁, le_max_left 4 X₁, ?_⟩
  intro x hx
  have hx4 : 4 ≤ x := le_trans (le_max_left 4 X₁) hx
  have hxpos : 0 < x := by linarith
  rcases hX₁ x (le_trans (le_max_right 4 X₁) hx) with ⟨hlog_le, hone_le, hC_le⟩
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hp1 : x ^ ((1 : ℝ) / 2) ≤ x ^ ((7 : ℝ) / 12) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hp2 : x ^ ((1 : ℝ) / 24) ≤ x ^ ((1 : ℝ) / 12) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have htermA : Real.log 2 ≤ Real.log 2 * x ^ ((17 : ℝ) / 24) := by
    have h1 : 1 ≤ x ^ ((17 : ℝ) / 24) := Real.one_le_rpow (by linarith) (by norm_num)
    nlinarith [hlog2pos]
  have htermB : 3 * x ^ ((1 : ℝ) / 2) * Real.log x ≤ 3 * x ^ ((17 : ℝ) / 24) := by
    have h1 : x ^ ((1 : ℝ) / 2) * Real.log x ≤ x ^ ((7 : ℝ) / 12) * x ^ ((1 : ℝ) / 8) := by
      have hlog18 : Real.log x ≤ x ^ ((1 : ℝ) / 8) :=
        le_trans hlog_le (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      exact mul_le_mul hp1 hlog18 hlog_nonneg (by positivity)
    have h2 : x ^ ((7 : ℝ) / 12) * x ^ ((1 : ℝ) / 8) = x ^ ((17 : ℝ) / 24) := by
      rw [← Real.rpow_add hxpos]
      norm_num
    linarith
  have htermC :
      x ^ ((7 : ℝ) / 12) * (Real.log x / Real.log 2 + 1) * Real.log x ≤
        (1 / Real.log 2 + 1) * x ^ ((17 : ℝ) / 24) := by
    have h1 : Real.log x / Real.log 2 + 1 ≤ (1 / Real.log 2 + 1) * x ^ ((1 : ℝ) / 24) := by
      have hdiv : Real.log x / Real.log 2 ≤ (1 / Real.log 2) * x ^ ((1 : ℝ) / 24) := by
        rw [div_eq_mul_inv, one_div, mul_comm]
        exact mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr (le_of_lt hlog2pos))
      linarith
    have h2 : (Real.log x / Real.log 2 + 1) * Real.log x ≤
        (1 / Real.log 2 + 1) * (x ^ ((1 : ℝ) / 24) * x ^ ((1 : ℝ) / 24)) := by
      have h3 := mul_le_mul h1 hlog_le hlog_nonneg (by positivity)
      linarith
    have h3 : x ^ ((1 : ℝ) / 24) * x ^ ((1 : ℝ) / 24) ≤ x ^ ((1 : ℝ) / 8) := by
      rw [← Real.rpow_add hxpos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h4 : x ^ ((7 : ℝ) / 12) * ((Real.log x / Real.log 2 + 1) * Real.log x) ≤
        x ^ ((7 : ℝ) / 12) * ((1 / Real.log 2 + 1) * x ^ ((1 : ℝ) / 8)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact le_trans h2 (mul_le_mul_of_nonneg_left h3 (by positivity))
    have h5 : x ^ ((7 : ℝ) / 12) * x ^ ((1 : ℝ) / 8) = x ^ ((17 : ℝ) / 24) := by
      rw [← Real.rpow_add hxpos]
      norm_num
    calc
      x ^ ((7 : ℝ) / 12) * (Real.log x / Real.log 2 + 1) * Real.log x
        = x ^ ((7 : ℝ) / 12) * ((Real.log x / Real.log 2 + 1) * Real.log x) := by ring
      _ ≤ x ^ ((7 : ℝ) / 12) * ((1 / Real.log 2 + 1) * x ^ ((1 : ℝ) / 8)) := h4
      _ = (1 / Real.log 2 + 1) * (x ^ ((7 : ℝ) / 12) * x ^ ((1 : ℝ) / 8)) := by ring
      _ = (1 / Real.log 2 + 1) * x ^ ((17 : ℝ) / 24) := by rw [h5]
  have hsum_le :
      Real.log 2 +
        (3 * (x ^ ((1 : ℝ) / 2)) +
          (x ^ ((7 : ℝ) / 12)) * (Real.log x / Real.log 2 + 1)) * Real.log x ≤
        (Real.log 2 + (3 + (1 / Real.log 2 + 1))) * x ^ ((17 : ℝ) / 24) := by
    have hexp :
        (3 * (x ^ ((1 : ℝ) / 2)) +
          (x ^ ((7 : ℝ) / 12)) * (Real.log x / Real.log 2 + 1)) * Real.log x =
          3 * x ^ ((1 : ℝ) / 2) * Real.log x +
            x ^ ((7 : ℝ) / 12) * (Real.log x / Real.log 2 + 1) * Real.log x := by ring
    rw [hexp]
    linarith
  have hfinal :
      (Real.log 2 + (3 + (1 / Real.log 2 + 1))) * x ^ ((17 : ℝ) / 24) ≤
        ε * x ^ ((3 : ℝ) / 4) := by
    have hsplit : x ^ ((17 : ℝ) / 24) = (x ^ ((1 : ℝ) / 24))⁻¹ * x ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_neg (le_of_lt hxpos), ← Real.rpow_add hxpos]
      norm_num
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hC_le (by positivity)
  exact le_trans hsum_le hfinal

/-- Main reduction: the odd-coprime von Mangoldt asymptotic implies both Part B and Part C
of the frozen Friedlander-Iwaniec theorem. -/
theorem frozen_parts_B_and_C_of_odd_vonMangoldt_asymptotic
    (hodd : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiOddRep n : ℝ) * ArithmeticFunction.vonMangoldt n) -
        cFI * (x ^ ((3 : ℝ) / 4))| ≤ ε * (x ^ ((3 : ℝ) / 4))) :
    letI := Classical.propDecidable;
    (∀ ε : ℝ, 0 < ε →
      ∃ X₀ : ℝ, 4 ≤ X₀ ∧
        ∀ x : ℝ, X₀ ≤ x →
          |(∑ a ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
              ∑ b ∈ (Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x)⌋₊).filter
                (fun b : ℕ => (((a ^ 2 + b ^ 4 : ℕ) : ℝ) ≤ x)),
                ArithmeticFunction.vonMangoldt (a ^ 2 + b ^ 4)) -
           cFI * (x ^ ((3 : ℝ) / 4))| ≤
            ε * (x ^ ((3 : ℝ) / 4))) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ X₁ : ℝ, 4 ≤ X₁ ∧
        ∀ x : ℝ, X₁ ≤ x →
          |(∑ a ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
              (((Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x)⌋₊).filter
                  (fun b : ℕ =>
                    (((a ^ 2 + b ^ 4 : ℕ) : ℝ) ≤ x) ∧ (a ^ 2 + b ^ 4).Prime)).card : ℝ)) -
           cFI * (x ^ ((3 : ℝ) / 4)) / Real.log x| ≤
            ε * (x ^ ((3 : ℝ) / 4)) / Real.log x) := by
  classical
  -- First establish the full von Mangoldt asymptotic
  have hfull : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiRep n : ℝ) * ArithmeticFunction.vonMangoldt n) -
        cFI * (x ^ ((3 : ℝ) / 4))| ≤ ε * (x ^ ((3 : ℝ) / 4)) := by
    intro ε hε
    rcases hodd (ε / 2) (by linarith) with ⟨X₁, hX₁4, hX₁⟩
    rcases prime_power_error_little_o (ε / 2) (by linarith) with ⟨X₂, hX₂4, hX₂⟩
    refine ⟨max X₁ X₂, le_trans hX₁4 (le_max_left X₁ X₂), ?_⟩
    intro x hx
    have hx4 : 4 ≤ x := le_trans hX₁4 (le_trans (le_max_left X₁ X₂) hx)
    have h1 := hX₁ x (le_trans (le_max_left X₁ X₂) hx)
    have h2 := le_trans (abs_sum_fiRep_sub_fiOddRep_vonMangoldt_le hx4)
      (hX₂ x (le_trans (le_max_right X₁ X₂) hx))
    have htri :
        |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiRep n : ℝ) * ArithmeticFunction.vonMangoldt n) -
          cFI * (x ^ ((3 : ℝ) / 4))| ≤
        |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiRep n : ℝ) * ArithmeticFunction.vonMangoldt n) -
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiOddRep n : ℝ) * ArithmeticFunction.vonMangoldt n)| +
        |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiOddRep n : ℝ) * ArithmeticFunction.vonMangoldt n) -
          cFI * (x ^ ((3 : ℝ) / 4))| := by
      have hrew :
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiRep n : ℝ) * ArithmeticFunction.vonMangoldt n) -
            cFI * (x ^ ((3 : ℝ) / 4)) =
          ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiRep n : ℝ) * ArithmeticFunction.vonMangoldt n) -
            (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiOddRep n : ℝ) * ArithmeticFunction.vonMangoldt n)) +
          ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiOddRep n : ℝ) * ArithmeticFunction.vonMangoldt n) -
            cFI * (x ^ ((3 : ℝ) / 4))) := by ring
      rw [hrew]
      exact abs_add_le _ _
    linarith
  -- Next establish the prime-only theta asymptotic
  have htheta : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (fiRep n : ℝ) * Real.log (n : ℝ)) -
        cFI * (x ^ ((3 : ℝ) / 4))| ≤ ε * (x ^ ((3 : ℝ) / 4)) := by
    intro ε hε
    rcases hfull (ε / 2) (by linarith) with ⟨X₁, hX₁4, hX₁⟩
    rcases prime_power_error_little_o (ε / 2) (by linarith) with ⟨X₂, hX₂4, hX₂⟩
    refine ⟨max X₁ X₂, le_trans hX₁4 (le_max_left X₁ X₂), ?_⟩
    intro x hx
    have hx4 : 4 ≤ x := le_trans hX₁4 (le_trans (le_max_left X₁ X₂) hx)
    have hsplit :
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiRep n : ℝ) * ArithmeticFunction.vonMangoldt n) =
        (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (fiRep n : ℝ) * Real.log (n : ℝ)) +
        (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n),
          (fiRep n : ℝ) * ArithmeticFunction.vonMangoldt n) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊x⌋₊) Nat.Prime
        (fun n => (fiRep n : ℝ) * ArithmeticFunction.vonMangoldt n)]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro n hn
      rw [Finset.mem_filter] at hn
      rw [ArithmeticFunction.vonMangoldt_apply_prime hn.2]
    have hnonp_nonneg :
        0 ≤ ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n),
          (fiRep n : ℝ) * ArithmeticFunction.vonMangoldt n :=
      Finset.sum_nonneg (fun n _ => mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg)
    have hnonp_le :
        (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n),
          (fiRep n : ℝ) * ArithmeticFunction.vonMangoldt n) ≤ (ε / 2) * (x ^ ((3 : ℝ) / 4)) := by
      have h1 := sum_fiRep_vonMangoldt_nonprime_le hx4
      have h2 := hX₂ x (le_trans (le_max_right X₁ X₂) hx)
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    have h1 := hX₁ x (le_trans (le_max_left X₁ X₂) hx)
    rw [hsplit] at h1
    rw [abs_le] at h1 ⊢
    constructor <;> linarith
  constructor
  · -- Part B
    intro ε hε
    rcases hfull ε hε with ⟨X₀, hX₀4, hX₀⟩
    refine ⟨X₀, hX₀4, ?_⟩
    intro x hx
    have hx0 : 0 ≤ x := by linarith
    have heq := frozen_vonMangoldt_sum_eq hx0
    have hmain := hX₀ x hx
    rw [← heq] at hmain
    exact hmain
  · -- Part C via elementary upper/lower cutoff
    intro ε hε
    set δ : ℝ := min (1 / 4 : ℝ) (ε / (4 * (cFI + 1)))
    have hδpos : 0 < δ := by
      have hcpos : 0 < cFI := cFI_pos
      exact lt_min (by norm_num) (div_pos hε (by linarith))
    have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
    have h1mδ_pos : 0 < 1 - δ := by linarith
    rcases htheta (min (ε / 2) (δ * (cFI + 1))) (lt_min (by linarith) (mul_pos hδpos (by linarith [cFI_pos]))) with
      ⟨X_th, hX_th4, hX_th⟩
    -- Need `x^(1 - δ) >= X_th` and `(cFI + 1) * x^(-(3/4) * δ) * log x / log 2 <= ε / 4`
    have htail : Filter.Tendsto
        (fun x : ℝ => Real.log x / x ^ ((3 : ℝ) / 4 * δ)) Filter.atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < (3 : ℝ) / 4 * δ)).tendsto_div_nhds_zero
    have hgrow : Filter.Tendsto (fun x : ℝ => x ^ (1 - δ)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop h1mδ_pos
    have hev : ∀ᶠ x : ℝ in Filter.atTop,
        X_th ≤ x ∧ X_th ≤ x ^ (1 - δ) ∧
        ((cFI + 1) / Real.log 2) * (Real.log x / x ^ ((3 : ℝ) / 4 * δ)) ≤ ε / 4 := by
      have h1 : ∀ᶠ x : ℝ in Filter.atTop, X_th ≤ x := Filter.eventually_ge_atTop X_th
      have h2 : ∀ᶠ x : ℝ in Filter.atTop, X_th ≤ x ^ (1 - δ) :=
        hgrow.eventually (Filter.eventually_ge_atTop X_th)
      have hCpos : 0 < (cFI + 1) / Real.log 2 :=
        div_pos (by linarith [cFI_pos]) (Real.log_pos (by norm_num))
      have h3 : ∀ᶠ x : ℝ in Filter.atTop,
          Real.log x / x ^ ((3 : ℝ) / 4 * δ) ≤ (ε / 4) / ((cFI + 1) / Real.log 2) :=
        (htail.eventually (gt_mem_nhds (div_pos (by linarith) hCpos))).mono (fun _ h => le_of_lt h)
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      exact ⟨hx1, hx2, (le_div_iff₀' hCpos).mp hx3⟩
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨X₁, hX₁⟩
    refine ⟨max 4 X₁, le_max_left 4 X₁, ?_⟩
    intro x hx
    have hx4 : 4 ≤ x := le_trans (le_max_left 4 X₁) hx
    have hx0 : 0 ≤ x := by linarith
    have hxpos : 0 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    rcases hX₁ x (le_trans (le_max_right 4 X₁) hx) with ⟨hxX, hxdX, htail_le⟩
    have hPeq := frozen_prime_count_eq hx0
    suffices hcore :
        |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (fiRep n : ℝ)) -
          cFI * (x ^ ((3 : ℝ) / 4)) / Real.log x| ≤
          ε * (x ^ ((3 : ℝ) / 4)) / Real.log x by
      have hcore' :
          |(∑ n ∈ @Finset.filter ℕ Nat.Prime (fun n => Classical.propDecidable _) (Finset.Icc 1 ⌊x⌋₊),
              (fiRep n : ℝ)) -
            cFI * (x ^ ((3 : ℝ) / 4)) / Real.log x| ≤
            ε * (x ^ ((3 : ℝ) / 4)) / Real.log x := by
        convert hcore using 2
        congr 2
        ext n
        simp
      rw [← hPeq] at hcore'
      exact hcore'
    -- Lower bound: `sum fiRep p >= theta(x) / log x`
    have hth_x := hX_th x hxX
    have hth_eps :
        |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (fiRep n : ℝ) * Real.log (n : ℝ)) -
          cFI * (x ^ ((3 : ℝ) / 4))| ≤ (ε / 2) * (x ^ ((3 : ℝ) / 4)) :=
      le_trans hth_x (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    have hth_del :
        |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (fiRep n : ℝ) * Real.log (n : ℝ)) -
          cFI * (x ^ ((3 : ℝ) / 4))| ≤ δ * (cFI + 1) * (x ^ ((3 : ℝ) / 4)) :=
      le_trans hth_x (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    have hlower :
        cFI * (x ^ ((3 : ℝ) / 4)) / Real.log x - ε * (x ^ ((3 : ℝ) / 4)) / Real.log x ≤
          ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (fiRep n : ℝ) := by
      have h1 :
          (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (fiRep n : ℝ) * Real.log (n : ℝ)) ≤
            (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (fiRep n : ℝ)) * Real.log x := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum ?_
        intro n hn
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hn_le : (n : ℝ) ≤ x := le_trans (Nat.cast_le.mpr hn.1.2) (Nat.floor_le hx0)
        exact mul_le_mul_of_nonneg_left (Real.log_le_log hn_pos hn_le) (Nat.cast_nonneg _)
      have h2 : (cFI - ε) * (x ^ ((3 : ℝ) / 4)) ≤
          ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (fiRep n : ℝ) * Real.log (n : ℝ) := by
        rw [abs_le] at hth_eps
        have : 0 ≤ (ε / 2) * (x ^ ((3 : ℝ) / 4)) := by positivity
        linarith
      have h3 : (cFI - ε) * (x ^ ((3 : ℝ) / 4)) / Real.log x ≤
          ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (fiRep n : ℝ) :=
        (div_le_iff₀ hlogx).mpr (le_trans h2 h1)
      have hrew : cFI * (x ^ ((3 : ℝ) / 4)) / Real.log x - ε * (x ^ ((3 : ℝ) / 4)) / Real.log x =
          (cFI - ε) * (x ^ ((3 : ℝ) / 4)) / Real.log x := by ring
      rw [hrew]
      exact h3
    -- Upper bound: split at `y = x^(1 - δ)`
    set y : ℝ := x ^ (1 - δ)
    have hy0 : 0 ≤ y := by positivity
    have hy_le_x : y ≤ x := by
      have : x ^ (1 - δ) ≤ x ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      simpa using this
    have hupper :
        (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (fiRep n : ℝ)) ≤
          cFI * (x ^ ((3 : ℝ) / 4)) / Real.log x + ε * (x ^ ((3 : ℝ) / 4)) / Real.log x := by
      have hsplit :
          (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (fiRep n : ℝ)) =
          (∑ n ∈ ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).filter (fun n => n ≤ ⌊y⌋₊), (fiRep n : ℝ)) +
          (∑ n ∈ ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).filter (fun n => ¬ n ≤ ⌊y⌋₊), (fiRep n : ℝ)) := by
        rw [Finset.sum_filter_add_sum_filter_not]
      have hsmall :
          (∑ n ∈ ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).filter (fun n => n ≤ ⌊y⌋₊), (fiRep n : ℝ)) ≤
            ((cFI + 1) / Real.log 2) * (y ^ ((3 : ℝ) / 4)) := by
        have hsub : ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).filter (fun n => n ≤ ⌊y⌋₊) ⊆
            (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime := by
          intro n hn
          simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
          exact ⟨⟨hn.1.1.1, hn.2⟩, hn.1.2⟩
        have h1 :
            (∑ n ∈ ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).filter (fun n => n ≤ ⌊y⌋₊), (fiRep n : ℝ)) ≤
              ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (fiRep n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
        have h2 :
            (∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (fiRep n : ℝ)) * Real.log 2 ≤
              ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (fiRep n : ℝ) * Real.log (n : ℝ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum ?_
          intro n hn
          rw [Finset.mem_filter] at hn
          have h2n : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn.2.two_le
          exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) h2n) (Nat.cast_nonneg _)
        have hth_y := hX_th y hxdX
        have hth_y_le :
            (∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (fiRep n : ℝ) * Real.log (n : ℝ)) ≤
              (cFI + 1) * (y ^ ((3 : ℝ) / 4)) := by
          have hmin : min (ε / 2) (δ * (cFI + 1)) ≤ 1 := by
            have h1 : δ * (cFI + 1) ≤ (1 / 4) * (cFI + 1) := by
              nlinarith [hδ_le_quarter, cFI_pos]
            have h2 : min (ε / 2) (δ * (cFI + 1)) ≤ δ * (cFI + 1) := min_le_right _ _
            have h3 : δ ≤ ε / (4 * (cFI + 1)) := min_le_right _ _
            -- Better: bound directly using `δ <= 1/4` is not <= 1 if cFI > 3, so use `cFI` bound
            -- Wait: cFI <= 4/pi <= 2, let's check!
            have hc_le : cFI ≤ 4 / Real.pi := by
              have hup := (cFI_riemann_bounds 1 (by decide)).2
              simpa using hup
            have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
            have hc2 : cFI ≤ 2 := by
              have : 4 / Real.pi ≤ 4 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hpi)
              linarith
            linarith
          rw [abs_le] at hth_y
          have : min (ε / 2) (δ * (cFI + 1)) * y ^ ((3 : ℝ) / 4) ≤ 1 * y ^ ((3 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right hmin (by positivity)
          linarith
        have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have h3 : (∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (fiRep n : ℝ)) ≤
            ((cFI + 1) / Real.log 2) * (y ^ ((3 : ℝ) / 4)) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog2pos]
          exact le_trans h2 hth_y_le
        exact le_trans h1 h3
      have hsmall' :
          (∑ n ∈ ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).filter (fun n => n ≤ ⌊y⌋₊), (fiRep n : ℝ)) ≤
            (ε / 4) * (x ^ ((3 : ℝ) / 4)) / Real.log x := by
        have hy_pow : y ^ ((3 : ℝ) / 4) = (x ^ ((3 : ℝ) / 4)) / (x ^ ((3 : ℝ) / 4 * δ)) := by
          dsimp [y]
          rw [← Real.rpow_mul hx0, ← Real.rpow_sub hxpos]
          congr 1
          ring
        have h1 : ((cFI + 1) / Real.log 2) * (y ^ ((3 : ℝ) / 4)) =
            (((cFI + 1) / Real.log 2) * (Real.log x / x ^ ((3 : ℝ) / 4 * δ))) *
              ((x ^ ((3 : ℝ) / 4)) / Real.log x) := by
          rw [hy_pow]
          field_simp [ne_of_gt hlogx]
        have h2 : (((cFI + 1) / Real.log 2) * (Real.log x / x ^ ((3 : ℝ) / 4 * δ))) *
              ((x ^ ((3 : ℝ) / 4)) / Real.log x) ≤
            (ε / 4) * ((x ^ ((3 : ℝ) / 4)) / Real.log x) :=
          mul_le_mul_of_nonneg_right htail_le (by positivity)
        have h3 : (ε / 4) * ((x ^ ((3 : ℝ) / 4)) / Real.log x) =
            (ε / 4) * (x ^ ((3 : ℝ) / 4)) / Real.log x := by ring
        linarith
      have hlarge :
          (∑ n ∈ ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).filter (fun n => ¬ n ≤ ⌊y⌋₊), (fiRep n : ℝ)) ≤
            (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (fiRep n : ℝ) * Real.log (n : ℝ)) /
              ((1 - δ) * Real.log x) := by
        have hden : 0 < (1 - δ) * Real.log x := mul_pos h1mδ_pos hlogx
        rw [le_div_iff₀ hden, Finset.sum_mul]
        have hsub : ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).filter (fun n => ¬ n ≤ ⌊y⌋₊) ⊆
            (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime := Finset.filter_subset _ _
        have h1 :
            (∑ n ∈ ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).filter (fun n => ¬ n ≤ ⌊y⌋₊),
              (fiRep n : ℝ) * ((1 - δ) * Real.log x)) ≤
            ∑ n ∈ ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).filter (fun n => ¬ n ≤ ⌊y⌋₊),
              (fiRep n : ℝ) * Real.log (n : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro n hn
          rw [Finset.mem_filter] at hn
          have hy_lt : y < (n : ℝ) := by
            have hlt : ⌊y⌋₊ < n := Nat.lt_of_not_ge hn.2
            exact lt_of_lt_of_le (Nat.lt_floor_add_one y) (by exact_mod_cast hlt)
          have hlogy : Real.log y = (1 - δ) * Real.log x := by
            dsimp [y]
            rw [Real.log_rpow hxpos]
          have hlog_le : (1 - δ) * Real.log x ≤ Real.log (n : ℝ) := by
            rw [← hlogy]
            exact Real.log_le_log (Real.rpow_pos_of_pos hxpos _) (le_of_lt hy_lt)
          exact mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)
        have h2 :
            (∑ n ∈ ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).filter (fun n => ¬ n ≤ ⌊y⌋₊),
              (fiRep n : ℝ) * Real.log (n : ℝ)) ≤
            ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (fiRep n : ℝ) * Real.log (n : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
          intro n hn _
          rw [Finset.mem_filter] at hn
          have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.2.one_le
          exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h1n)
        exact le_trans h1 h2
      have hlarge' :
          (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (fiRep n : ℝ) * Real.log (n : ℝ)) /
              ((1 - δ) * Real.log x) ≤
            (cFI + 3 * ε / 4) * (x ^ ((3 : ℝ) / 4)) / Real.log x := by
        have hth_up :
            (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (fiRep n : ℝ) * Real.log (n : ℝ)) ≤
              (cFI + δ * (cFI + 1)) * (x ^ ((3 : ℝ) / 4)) := by
          rw [abs_le] at hth_del
          linarith
        have hrat : (cFI + δ * (cFI + 1)) / (1 - δ) ≤ cFI + 3 * ε / 4 := by
          rw [div_le_iff₀ h1mδ_pos]
          have hδ_le_eps : δ * (4 * (cFI + 1)) ≤ ε := by
            have h1 : δ ≤ ε / (4 * (cFI + 1)) := min_le_right _ _
            exact (le_div_iff₀ (by linarith [cFI_pos])).mp h1
          have hcpos : 0 < cFI := cFI_pos
          nlinarith [hδ_le_quarter, hδpos, hδ_le_eps]
        have hstepA :
            (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (fiRep n : ℝ) * Real.log (n : ℝ)) /
                ((1 - δ) * Real.log x) ≤
              ((cFI + δ * (cFI + 1)) / (1 - δ)) * ((x ^ ((3 : ℝ) / 4)) / Real.log x) := by
          have hrew : ((cFI + δ * (cFI + 1)) / (1 - δ)) * ((x ^ ((3 : ℝ) / 4)) / Real.log x) =
              ((cFI + δ * (cFI + 1)) * (x ^ ((3 : ℝ) / 4))) / ((1 - δ) * Real.log x) := by
            field_simp [ne_of_gt h1mδ_pos, ne_of_gt hlogx]
          rw [hrew]
          exact div_le_div_of_nonneg_right hth_up (le_of_lt (mul_pos h1mδ_pos hlogx))
        have hstepB :
            ((cFI + δ * (cFI + 1)) / (1 - δ)) * ((x ^ ((3 : ℝ) / 4)) / Real.log x) ≤
              (cFI + 3 * ε / 4) * ((x ^ ((3 : ℝ) / 4)) / Real.log x) :=
          mul_le_mul_of_nonneg_right hrat (by positivity)
        have hrew2 : (cFI + 3 * ε / 4) * ((x ^ ((3 : ℝ) / 4)) / Real.log x) =
            (cFI + 3 * ε / 4) * (x ^ ((3 : ℝ) / 4)) / Real.log x := by ring
        linarith
      have hcomb :
          (ε / 4) * (x ^ ((3 : ℝ) / 4)) / Real.log x +
            (cFI + 3 * ε / 4) * (x ^ ((3 : ℝ) / 4)) / Real.log x =
          cFI * (x ^ ((3 : ℝ) / 4)) / Real.log x + ε * (x ^ ((3 : ℝ) / 4)) / Real.log x := by
        ring
      linarith
    rw [abs_le]
    constructor <;> linarith

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

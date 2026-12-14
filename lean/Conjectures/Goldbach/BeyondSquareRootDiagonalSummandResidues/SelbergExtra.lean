import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.SelbergWeights

namespace GBDiag

open GreenTao Finset
open scoped BigOperators

private theorem selbergSupp_mul_of_dvd {W k Z : ℕ} (hk : k ∣ W) :
    selbergSupp (W * k) Z = selbergSupp W Z := by
  ext d
  simp only [selbergSupp, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hI, hsq, hcop⟩
    exact ⟨hI, hsq, hcop.coprime_mul_right_right⟩
  · rintro ⟨hI, hsq, hcop⟩
    exact ⟨hI, hsq, hcop.mul_right (hcop.coprime_dvd_right hk)⟩

/-- Multiplying the sieve modulus by a divisor of `W` leaves `selbergG` unchanged. -/
theorem selbergG_mul_of_dvd {W k Z : ℕ} (hk : k ∣ W) :
    selbergG (W * k) Z = selbergG W Z := by
  show ∑ d ∈ selbergSupp (W * k) Z, (1 : ℝ) / (d.totient : ℝ) =
    ∑ d ∈ selbergSupp W Z, (1 : ℝ) / (d.totient : ℝ)
  rw [selbergSupp_mul_of_dvd hk]

/-- Adding a prime factor `p` to the modulus reduces `selbergG` by at most `1 + 1 / (p - 1)`. -/
theorem selbergG_le_mul_prime {W Z p : ℕ} (hp : p.Prime) :
    selbergG W Z ≤ (1 + 1 / ((p : ℝ) - 1)) * selbergG (W * p) Z := by
  set S := (selbergSupp W Z).filter (fun d => p ∣ d) with hS
  have hsplit : selbergG W Z =
      (∑ d ∈ S, (1 : ℝ) / (d.totient : ℝ)) +
        ∑ d ∈ (selbergSupp W Z).filter (fun d => ¬ p ∣ d), (1 : ℝ) / (d.totient : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not (selbergSupp W Z) (fun d => p ∣ d)
      (fun d => (1 : ℝ) / (d.totient : ℝ))).symm
  have hnot : (selbergSupp W Z).filter (fun d => ¬ p ∣ d) = selbergSupp (W * p) Z := by
    ext d
    simp only [selbergSupp, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hI, hsq, hcop⟩, hndvd⟩
      exact ⟨hI, hsq, hcop.mul_right (hp.coprime_iff_not_dvd.mpr hndvd).symm⟩
    · rintro ⟨hI, hsq, hcop⟩
      refine ⟨⟨hI, hsq, hcop.coprime_mul_right_right⟩, ?_⟩
      exact hp.coprime_iff_not_dvd.mp hcop.coprime_mul_left_right.symm
  have hdvd_term : ∀ d ∈ S,
      (1 : ℝ) / (d.totient : ℝ) = (1 / ((p : ℝ) - 1)) * ((1 : ℝ) / ((d / p).totient : ℝ)) := by
    intro d hd
    simp only [hS, selbergSupp, Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨⟨_, hdsq, _⟩, hpd⟩ := hd
    have hmul : p * (d / p) = d := Nat.mul_div_cancel' hpd
    have hcop : Nat.Coprime p (d / p) :=
      (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hdsq)).1
    have htot : d.totient = (p - 1) * (d / p).totient := by
      calc d.totient = (p * (d / p)).totient := by rw [hmul]
        _ = p.totient * (d / p).totient := Nat.totient_mul hcop
        _ = (p - 1) * (d / p).totient := by rw [Nat.totient_prime hp]
    rw [htot, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one, one_div_mul_one_div]
  have hinj : Set.InjOn (fun d => d / p) (S : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ heq
    dsimp only at heq
    have h1 : p ∣ d₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hd₁)).2
    have h2 : p ∣ d₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hd₂)).2
    rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
  have hsub : S.image (fun d => d / p) ⊆ selbergSupp (W * p) Z := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨d, hd, rfl⟩
    simp only [hS, selbergSupp, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
    obtain ⟨⟨⟨hd1, hdZ⟩, hdsq, hdcop⟩, hpd⟩ := hd
    have hmul : p * (d / p) = d := Nat.mul_div_cancel' hpd
    have hq_ne : d / p ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      omega
    have hsq_parts := Nat.squarefree_mul_iff.mp (hmul.symm ▸ hdsq)
    have hq_dvd : d / p ∣ d := ⟨p, by rw [mul_comm]; exact hmul.symm⟩
    refine ⟨⟨Nat.one_le_iff_ne_zero.mpr hq_ne, le_trans (Nat.div_le_self d p) hdZ⟩,
      hsq_parts.2.2, ?_⟩
    exact (hdcop.coprime_dvd_left hq_dvd).mul_right hsq_parts.1.symm
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hfac_nonneg : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := by
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  have hdvd_le : ∑ d ∈ S, (1 : ℝ) / (d.totient : ℝ) ≤
      (1 / ((p : ℝ) - 1)) * selbergG (W * p) Z := by
    rw [Finset.sum_congr rfl hdvd_term, ← Finset.mul_sum,
      ← Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / (m.totient : ℝ)) hinj]
    refine mul_le_mul_of_nonneg_left ?_ hfac_nonneg
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)
  calc selbergG W Z
      = (∑ d ∈ S, (1 : ℝ) / (d.totient : ℝ)) +
          ∑ d ∈ (selbergSupp W Z).filter (fun d => ¬ p ∣ d), (1 : ℝ) / (d.totient : ℝ) := hsplit
    _ = (∑ d ∈ S, (1 : ℝ) / (d.totient : ℝ)) + selbergG (W * p) Z := by
          rw [hnot]; rfl
    _ ≤ (1 / ((p : ℝ) - 1)) * selbergG (W * p) Z + selbergG (W * p) Z := by
          linarith
    _ = (1 + 1 / ((p : ℝ) - 1)) * selbergG (W * p) Z := by ring

/-- Weakened single-prime loss factor using `1 / (p - 1) ≤ 2 / p`. -/
theorem selbergG_le_mul_prime_two {W Z p : ℕ} (hp : p.Prime) :
    selbergG W Z ≤ (1 + 2 / (p : ℝ)) * selbergG (W * p) Z := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hfrac : (1 : ℝ) / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  calc selbergG W Z
      ≤ (1 + 1 / ((p : ℝ) - 1)) * selbergG (W * p) Z := selbergG_le_mul_prime hp
    _ ≤ (1 + 2 / (p : ℝ)) * selbergG (W * p) Z :=
          mul_le_mul_of_nonneg_right (by linarith) (selbergG_nonneg (W * p) Z)

/-- Comparing `selbergG W Z` with `selbergG (W * N) Z` via prime factors of `N` not dividing `W`. -/
theorem selbergG_mul_bad_le {W N Z : ℕ} (hW : 0 < W) (hN : 0 < N) :
    selbergG W Z ≤
      (∏ p ∈ N.primeFactors.filter (fun p => ¬ p ∣ W), (1 + 2 / (p : ℝ))) * selbergG (W * N) Z := by
  induction N using Nat.strong_induction_on generalizing W with
  | _ N ih =>
    by_cases hN1 : N = 1
    · subst hN1
      simp
    · set p := N.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpN : p ∣ N := Nat.minFac_dvd N
      set M := N / p
      have hmul : p * M = N := Nat.mul_div_cancel' hpN
      have hM_pos : 0 < M := Nat.div_pos (Nat.le_of_dvd hN hpN) hp.pos
      have hM_lt : M < N := Nat.div_lt_self hN hp.one_lt
      have hWp_pos : 0 < W * p := mul_pos hW hp.pos
      have hIH := ih M hM_lt hWp_pos hM_pos
      have hassoc : W * p * M = W * N := by rw [mul_assoc, hmul]
      rw [hassoc] at hIH
      have hfilt : M.primeFactors.filter (fun q => ¬ q ∣ W * p) =
          (N.primeFactors.filter (fun q => ¬ q ∣ W)).erase p := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, ne_eq]
        constructor
        · rintro ⟨⟨hq, hqM, _⟩, hndvd⟩
          have hqp : q ≠ p := fun h => hndvd (h ▸ dvd_mul_left p W)
          have hqW : ¬ q ∣ W := fun h => hndvd (dvd_mul_of_dvd_left h p)
          exact ⟨hqp, ⟨hq, dvd_trans hqM ⟨p, by rw [mul_comm]; exact hmul.symm⟩, hN.ne'⟩, hqW⟩
        · rintro ⟨hqp, ⟨hq, hqN, _⟩, hqW⟩
          have hqM : q ∣ M := by
            rw [← hmul] at hqN
            rcases hq.dvd_mul.mp hqN with h | h
            · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp h) hqp
            · exact h
          have hndvd : ¬ q ∣ W * p := by
            intro h
            rcases hq.dvd_mul.mp h with h1 | h2
            · exact hqW h1
            · exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h2)
          exact ⟨⟨hq, hqM, hM_pos.ne'⟩, hndvd⟩
      rw [hfilt] at hIH
      by_cases hpW : p ∣ W
      · have hp_not : p ∉ N.primeFactors.filter (fun q => ¬ q ∣ W) := by
          simp [hpW]
        rw [Finset.erase_eq_of_notMem hp_not] at hIH
        rw [← selbergG_mul_of_dvd hpW]
        exact hIH
      · have hp_mem : p ∈ N.primeFactors.filter (fun q => ¬ q ∣ W) := by
          simp only [Finset.mem_filter, Nat.mem_primeFactors]
          exact ⟨⟨hp, hpN, hN.ne'⟩, hpW⟩
        have hfac_nn : 0 ≤ (1 : ℝ) + 2 / (p : ℝ) := by positivity
        calc selbergG W Z
            ≤ (1 + 2 / (p : ℝ)) * selbergG (W * p) Z := selbergG_le_mul_prime_two hp
          _ ≤ (1 + 2 / (p : ℝ)) *
                ((∏ q ∈ (N.primeFactors.filter (fun q => ¬ q ∣ W)).erase p, (1 + 2 / (q : ℝ))) *
                  selbergG (W * N) Z) := mul_le_mul_of_nonneg_left hIH hfac_nn
          _ = ((1 + 2 / (p : ℝ)) *
                ∏ q ∈ (N.primeFactors.filter (fun q => ¬ q ∣ W)).erase p, (1 + 2 / (q : ℝ))) *
                selbergG (W * N) Z := by ring
          _ = (∏ q ∈ N.primeFactors.filter (fun q => ¬ q ∣ W), (1 + 2 / (q : ℝ))) *
                selbergG (W * N) Z := by
                rw [Finset.mul_prod_erase _ (fun q : ℕ => (1 : ℝ) + 2 / (q : ℝ)) hp_mem]

end GBDiag

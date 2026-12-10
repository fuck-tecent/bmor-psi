import Mathlib

private lemma my_sigma_eq (n : ℕ) : n.divisors.sum id = ArithmeticFunction.sigma 1 n := by
  simp [ArithmeticFunction.sigma_apply]

private lemma my_sigma_mul_of_coprime {a b : ℕ} (h : a.Coprime b) :
    (a * b).divisors.sum id = a.divisors.sum id * b.divisors.sum id := by
  rw [my_sigma_eq, my_sigma_eq, my_sigma_eq]
  exact (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

private lemma my_sigma_prime_sq {z : ℕ} (hz : z.Prime) :
    (z ^ 2).divisors.sum id = z ^ 2 + z + 1 := by
  rw [Nat.divisors_prime_pow hz]
  simp [Finset.sum_range_succ]
  ring

private lemma my_coprime_two_of_odd {a : ℕ} (ha : Odd a) : a.Coprime 2 := by
  rw [Nat.coprime_comm]
  refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_
  intro h2
  obtain ⟨k, hk⟩ := ha
  obtain ⟨m, hm⟩ := h2
  omega

private lemma my_coprime_sq_add_self_add_one (z : ℕ) : z.Coprime (z ^ 2 + z + 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  refine Nat.eq_one_of_dvd_one ?_
  set d := Nat.gcd z (z ^ 2 + z + 1)
  have h1 : d ∣ z := Nat.gcd_dvd_left z (z ^ 2 + z + 1)
  have h2 : d ∣ z ^ 2 + z + 1 := Nat.gcd_dvd_right z (z ^ 2 + z + 1)
  have h3 : d ∣ z * (z + 1) := dvd_mul_of_dvd_left h1 (z + 1)
  have h4 : z ^ 2 + z + 1 = z * (z + 1) + 1 := by ring
  rw [h4] at h2
  exact (Nat.dvd_add_right h3).mp h2

private lemma my_b_eq_s_mul_R (s : ℕ) (hs : 0 < s)
    [DecidablePred (fun q : ℕ => Odd (s.factorization q))] :
    (∏ q ∈ s.primeFactors, q ^ (2 * ((s.factorization q + 1) / 2))) =
      s * (∏ q ∈ s.primeFactors.filter (fun q => Odd (s.factorization q)), q) := by
  have hs_prod : ∏ q ∈ s.primeFactors, q ^ (s.factorization q) = s := by
    have h := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hs)
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact h
  symm
  calc
    s * (∏ q ∈ s.primeFactors.filter (fun q => Odd (s.factorization q)), q)
        = (∏ q ∈ s.primeFactors, q ^ (s.factorization q)) *
            (∏ q ∈ s.primeFactors, if Odd (s.factorization q) then q else 1) := by
          rw [hs_prod, Finset.prod_filter]
    _ = ∏ q ∈ s.primeFactors,
          (q ^ (s.factorization q) * (if Odd (s.factorization q) then q else 1)) := by
          rw [← Finset.prod_mul_distrib]
    _ = ∏ q ∈ s.primeFactors, q ^ (2 * ((s.factorization q + 1) / 2)) := by
          refine Finset.prod_congr rfl ?_
          intro q _
          by_cases hodd : Odd (s.factorization q)
          · simp only [hodd, ↓reduceIte]
            obtain ⟨k, hk⟩ := hodd
            have hexp : 2 * ((s.factorization q + 1) / 2) = s.factorization q + 1 := by omega
            rw [hexp, pow_succ]
          · simp only [hodd, ↓reduceIte]
            have heven : Even (s.factorization q) := Nat.not_odd_iff_even.mp hodd
            obtain ⟨k, hk⟩ := heven
            have hexp : 2 * ((s.factorization q + 1) / 2) = s.factorization q := by omega
            rw [hexp, mul_one]

theorem Conjectures.OddPerfect.RedASquareRepairDivisibilityCriterion : (
by
  classical
  exact
    let sigma := fun n : ℕ => n.divisors.sum id
    ∀ n r s z : ℕ, 0 < n → Odd n → 0 < s → Odd s →
      r.Prime → Odd r → z.Prime → Odd z → r ∣ n →
      s.Coprime n → z.Coprime (n*s) → sigma n = 2*(n/r)*s →
      let b := ∏ q ∈ s.primeFactors, q^(2*((s.factorization q + 1)/2))
      let R := ∏ q ∈ s.primeFactors.filter (fun q => Odd (s.factorization q)), q
      let v := b*z^2
      (v ∣ sigma (n*v)) ↔ (z^2 ∣ sigma b) ∧ (R ∣ sigma b*(z^2+z+1))
) := by
  intro sigma n r s z _ _ hs hsodd _ _ hz hzodd hrn hsn hzns hsigman b R v
  have hb_eq : b = s * R := my_b_eq_s_mul_R s hs
  have hzn : z.Coprime n := hzns.coprime_dvd_right (dvd_mul_right n s)
  have hzs : z.Coprime s := hzns.coprime_dvd_right (dvd_mul_left s n)
  have hbn : b.Coprime n := by
    refine Nat.Coprime.prod_left ?_
    intro q hq
    exact (hsn.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hq)).pow_left _
  have hzb : z.Coprime b := by
    refine Nat.Coprime.prod_right ?_
    intro q hq
    exact (hzs.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hq)).pow_right _
  have hbz2 : b.Coprime (z ^ 2) := hzb.symm.pow_right 2
  have hnv_cop : n.Coprime v := hbn.symm.mul_right (hzn.symm.pow_right 2)
  have hsig_nv : sigma (n * v) = 2 * (n / r) * s * sigma b * (z ^ 2 + z + 1) := by
    change (n * v).divisors.sum id = _
    rw [my_sigma_mul_of_coprime hnv_cop]
    change sigma n * (b * z ^ 2).divisors.sum id = _
    rw [my_sigma_mul_of_coprime hbz2, my_sigma_prime_sq hz, hsigman]
    change 2 * (n / r) * s * (sigma b * (z ^ 2 + z + 1)) = _
    ring
  have hndiv : n / r ∣ n := Nat.div_dvd_of_dvd hrn
  have hz_two : z.Coprime 2 := my_coprime_two_of_odd hzodd
  have hz_nr : z.Coprime (n / r) := hzn.coprime_dvd_right hndiv
  have hz_quad : z.Coprime (z ^ 2 + z + 1) := my_coprime_sq_add_self_add_one z
  have hz2_other : (z ^ 2).Coprime (2 * (n / r) * s * (z ^ 2 + z + 1)) := by
    exact (((hz_two.mul_right hz_nr).mul_right hzs).mul_right hz_quad).pow_left 2
  have hRs : R ∣ s := by
    refine dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)) ?_
    exact Nat.prod_primeFactors_dvd s
  have hR_two : R.Coprime 2 := (my_coprime_two_of_odd hsodd).coprime_dvd_left hRs
  have hR_nr : R.Coprime (n / r) := (hsn.coprime_dvd_left hRs).coprime_dvd_right hndiv
  have hR_other : R.Coprime (2 * (n / r)) := hR_two.mul_right hR_nr
  have hpart1 : (z ^ 2 ∣ sigma (n * v)) ↔ (z ^ 2 ∣ sigma b) := by
    rw [hsig_nv]
    have hrearr : 2 * (n / r) * s * sigma b * (z ^ 2 + z + 1) =
        (2 * (n / r) * s * (z ^ 2 + z + 1)) * sigma b := by ring
    rw [hrearr]
    exact hz2_other.dvd_mul_left
  have hpart2 : (b ∣ sigma (n * v)) ↔ (R ∣ sigma b * (z ^ 2 + z + 1)) := by
    rw [hsig_nv]
    have hrearr : 2 * (n / r) * s * sigma b * (z ^ 2 + z + 1) =
        s * (2 * (n / r) * (sigma b * (z ^ 2 + z + 1))) := by ring
    rw [hrearr]
    conv_lhs => arg 1; rw [hb_eq]
    rw [mul_dvd_mul_iff_left (Nat.ne_of_gt hs)]
    exact hR_other.dvd_mul_left
  constructor
  · intro hv
    have hb_dvd : b ∣ sigma (n * v) := dvd_trans (dvd_mul_right b (z ^ 2)) hv
    have hz2_dvd : z ^ 2 ∣ sigma (n * v) := dvd_trans (dvd_mul_left (z ^ 2) b) hv
    exact ⟨hpart1.mp hz2_dvd, hpart2.mp hb_dvd⟩
  · rintro ⟨hz2_dvd, hR_dvd⟩
    exact hbz2.mul_dvd_of_dvd_of_dvd (hpart2.mpr hR_dvd) (hpart1.mpr hz2_dvd)

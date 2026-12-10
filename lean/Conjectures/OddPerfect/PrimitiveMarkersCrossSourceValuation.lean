import Mathlib

theorem Conjectures.OddPerfect.PrimitiveMarkersCrossSourceValuation : (by
  classical
  exact
    ∀ N : ℕ, Odd N → N.Perfect →
      let J := fun r : ℕ => (N.factorization r+1).divisors.filter (fun j => 2<j)
      let R := N.primeFactors
      ∀ mark : ℕ → ℕ → ℕ,
        (∀ r ∈ R, ∀ j ∈ J r, mark r j ∈ R.erase r ∧
          mark r j ∣ (r^(j-1)).divisors.sum id ∧ orderOf (r : ZMod (mark r j)) = j) →
        ∀ q ∈ R,
          let m := ((R.sigma J).filter (fun rj => mark rj.1 rj.2 = q)).card
          let sources := ((R.erase q).filter (fun r =>
            q ∣ (r^(N.factorization r)).divisors.sum id)).card
          m ≤ sources ∧ sources ≤ N.factorization q) := by
  classical
  intro N hodd hperf J R mark hmark q hq m sources
  have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
  letI : Fact q.Prime := ⟨hqP⟩
  let σ (r : ℕ) := (r^(N.factorization r)).divisors.sum id
  let S := (R.erase q).filter (fun r => q ∣ σ r)
  have hmem {r j : ℕ} (hr : r ∈ R) (hj : j ∈ J r) (h : mark r j = q) :
      r ∈ S ∧ orderOf (r : ZMod q) = j := by
    obtain ⟨hne,_,hord⟩ := hmark r hr j hj
    rw [h] at hne hord
    have hgt := (Finset.mem_filter.mp hj).2
    have hdiv := (Nat.mem_divisors.mp (Finset.mem_filter.mp hj).1).1
    have hx : (r : ZMod q) ≠ 1 := by
      intro he
      rw [he,orderOf_one] at hord
      omega
    have he : (r : ZMod q)^(N.factorization r+1) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hord.symm ▸ hdiv)
    have hz := geom_sum_mul (r : ZMod q) (N.factorization r+1)
    rw [he,sub_self] at hz
    have hz' := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hx)
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hne).1.symm,hr⟩,?_⟩,hord⟩
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    dsimp [σ]
    rw [Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hr)]
    simpa [Nat.cast_sum, Nat.cast_pow] using hz'
  constructor
  · apply Finset.card_le_card_of_injOn (fun z => z.1)
    · intro z hz
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
      obtain ⟨hr,hj⟩ := Finset.mem_sigma.mp hm
      exact (hmem hr hj he).1
    · rintro ⟨r,j⟩ hx ⟨r',j'⟩ hy eq
      change r=r' at eq
      subst r'
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp hx
      obtain ⟨hm',he'⟩ := Finset.mem_filter.mp hy
      obtain ⟨hr,hj⟩ := Finset.mem_sigma.mp hm
      obtain ⟨hr',hj'⟩ := Finset.mem_sigma.mp hm'
      have h : j = j' := (hmem hr hj he).2.symm.trans (hmem hr' hj' he').2
      subst j'
      rfl
  · have hN0 := hperf.2.ne'
    have total : (∏ r ∈ R, σ r) = 2*N := by
      have hf := ArithmeticFunction.isMultiplicative_sigma (k:=1) |>.map_prod
        (fun r => r ^ N.factorization r) R (by
          intro r hr t ht hrt
          exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hr)
            (Nat.prime_of_mem_primeFactors ht)).mpr hrt).pow _ _)
      rw [show (∏ r ∈ R, r ^ N.factorization r) = N from (Nat.prod_primeFactors_pow_factorization hN0).symm] at hf
      simpa [σ,ArithmeticFunction.sigma_one_apply] using
        hf.symm.trans (show ArithmeticFunction.sigma 1 N = 2*N by
          simpa [ArithmeticFunction.sigma_one_apply] using (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf)
    have hd : q^S.card ∣ 2*N := by
      rw [← total,← Finset.prod_const]
      exact (Finset.prod_dvd_prod_of_dvd (fun _ => q) σ (fun r hr => (Finset.mem_filter.mp hr).2)).trans
        (Finset.prod_dvd_prod_of_subset _ _ _ (fun r hr => Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1))
    have hf := (hqP.pow_dvd_iff_le_factorization (by omega : 2*N ≠ 0)).mp hd
    have hq2 : q ≠ 2 := by
      intro h
      subst q
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hq))
    simpa [Nat.factorization_mul (by decide : 2≠0) hN0,Nat.prime_two.factorization,
      Finsupp.single_apply,hq2,Ne.symm hq2] using hf

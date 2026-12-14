import Mathlib

private lemma component_rad_bound {N p : ℕ} (hN : N.Perfect) (hp : p ∈ N.primeFactors) :
    (∏ q ∈ ((p ^ (N.factorization p + 1) - 1) * p ^ (N.factorization p + 1)).primeFactors, q)
      ≤ 2 * p * (∏ q ∈ N.primeFactors, q) := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have hs : (∑ k ∈ Finset.range (N.factorization p + 1), p ^ k) ∣ 2 * N := by
    rw [← (Nat.perfect_iff_sum_divisors_eq_two_mul hN.2).mp hN, Nat.sum_divisors hN.2.ne']
    exact Finset.dvd_prod_of_mem
      (fun r : ℕ => ∑ k ∈ Finset.range (N.factorization r + 1), r ^ k) hp
  have hd : p ^ (N.factorization p + 1) - 1 ∣ 2 * N * (p - 1) := by
    rw [← geom_sum_mul_of_one_le pp.one_lt.le]
    exact mul_dvd_mul_right hs _
  let R := ∏ q ∈ N.primeFactors, q
  have hR : 0 < R := Finset.prod_pos fun _ h => Nat.pos_of_mem_primeFactors h
  have hpos : 0 < 2 * R * (p - 1) :=
    Nat.mul_pos (Nat.mul_pos (by decide) hR) (Nat.sub_pos_of_lt pp.one_lt)
  have hsub : N.primeFactors ⊆ R.primeFactors :=
    by
      intro q hq
      unfold R
      rwa [Nat.primeFactors_prod_primeFactors]
  have hsmall : 2 * R * (p - 1) ≤ 2 * p * R := by
    rw [mul_right_comm 2 R]
    exact Nat.mul_le_mul_right R (Nat.mul_le_mul_left 2 (Nat.sub_le _ _))
  refine le_trans (Nat.le_of_dvd hpos ((Nat.prod_primeFactors_dvd_iff hpos.ne').mpr ?_)) hsmall
  intro q hq
  obtain ⟨pq, hdiv, _⟩ := Nat.mem_primeFactors.mp hq
  apply pq.mem_primeFactors _ hpos.ne'
  rw [pq.dvd_mul]
  rcases pq.dvd_mul.mp hdiv with hy | hz
  · rcases pq.dvd_mul.mp (hy.trans hd) with h2N | hm
    · rcases pq.dvd_mul.mp h2N with h2 | hn
      · exact Or.inl (pq.dvd_mul.mpr (Or.inl h2))
      · exact Or.inl (pq.dvd_mul.mpr (Or.inr
          (Nat.dvd_of_mem_primeFactors (hsub (pq.mem_primeFactors hn hN.2.ne')))))
    · exact Or.inr hm
  · have heq := (Nat.prime_dvd_prime_iff_eq pq pp).mp (pq.dvd_of_dvd_pow hz)
    subst q
    exact Or.inl (pp.dvd_mul.mpr (Or.inr (Nat.dvd_of_mem_primeFactors (hsub hp))))

private lemma component_absorb {p R C δ : ℝ} {e : ℕ} (hp : 0 < p) (hR : p ≤ R)
    (hC : 0 < C) (hδ : 0 < δ)
    (h : p ^ (e + 1) ≤ C * (2 * p * R) ^ (1 + δ / 2)) :
    p ^ e ≤ C * (2 : ℝ) ^ (1 + δ / 2) * R ^ (1 + δ) := by
  have hr := hp.trans_le hR
  apply le_of_mul_le_mul_right _ hp
  rw [← pow_succ]
  refine h.trans ?_
  rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * p) hr.le,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hp.le,
    Real.rpow_add hp 1 (δ / 2), Real.rpow_one]
  calc
    _ ≤ C * (2 ^ (1 + δ / 2) * (p * R ^ (δ / 2)) * R ^ (1 + δ / 2)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hp.le hR (by positivity)) hp.le) (by positivity))
        (by positivity)) hC.le
    _ = _ := by
      rw [show 1 + δ = δ / 2 + (1 + δ / 2) by ring,
        Real.rpow_add hr (δ / 2) (1 + δ / 2)]
      ring

theorem Conjectures.OddPerfect.PerfectUniformComponentRadical : (by
  classical
  exact
    let rad : ℕ → ℕ := fun n => n.primeFactors.prod (fun p => p)
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x y : ℕ,
      0 < x → 0 < y → Nat.Coprime x y →
        ((x+y : ℕ) : ℝ) ≤ C * (rad (x*y*(x+y)) : ℝ)^(1+ε)) →
    ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, Odd N → N.Perfect →
      ∀ p ∈ N.primeFactors,
        (p : ℝ)^(N.factorization p) ≤ K * (rad N : ℝ)^(1+δ)) := by
  classical
  refine fun habc δ hδ => ?_
  obtain ⟨C, hC, hbound⟩ := habc (δ / 2) (by positivity)
  refine ⟨C * (2 : ℝ) ^ (1 + δ / 2), by positivity, ?_⟩
  intro N _ hN p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  let R := ∏ q ∈ N.primeFactors, q
  have hR : 0 < R := Finset.prod_pos fun _ h => Nat.pos_of_mem_primeFactors h
  have hle : p ≤ R := Nat.le_of_dvd hR (Finset.dvd_prod_of_mem (fun q : ℕ => q) hp)
  have hpow : 1 < p ^ (N.factorization p + 1) := one_lt_pow₀ pp.one_lt (Nat.succ_ne_zero _)
  have hb := hbound 1 (p ^ (N.factorization p + 1) - 1) Nat.one_pos
    (Nat.sub_pos_of_lt hpow) (Nat.coprime_one_left _)
  rw [one_mul, Nat.add_sub_of_le hpow.le, Nat.cast_pow] at hb
  refine component_absorb (p := (p : ℝ)) (R := (R : ℝ)) (by exact_mod_cast pp.pos)
    (by exact_mod_cast hle) hC hδ (hb.trans ?_)
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (by positivity)
  exact_mod_cast component_rad_bound hN hp

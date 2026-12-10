import Mathlib
import Conjectures.Goldbach.AlpogeRouteWeightedConductorBudget

namespace AlpogeWeightedAdjustable

open Finset

noncomputable section

private lemma totient_ratio_eq {N : ℕ} (hN : 0 < N) :
    (N : ℝ) / (N.totient : ℝ) = ∏ p ∈ N.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : ∀ p ∈ N.primeFactors, 1 < p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).one_lt
  have hphi : (N.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hN).ne'
  have hP : (∏ p ∈ N.primeFactors, ((p : ℝ) - 1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    have h : (1 : ℝ) < p := by exact_mod_cast hp1 p hp
    linarith
  have hD : ∏ p ∈ N.primeFactors, ((p - 1 : ℕ) : ℝ) = ∏ p ∈ N.primeFactors, ((p : ℝ) - 1) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_ge1 : 1 ≤ p := (hp1 p hp).le
    rw [Nat.cast_sub hp_ge1, Nat.cast_one]
  have h : (N.totient : ℝ) * (∏ p ∈ N.primeFactors, (p : ℝ)) =
      (N : ℝ) * (∏ p ∈ N.primeFactors, ((p : ℝ) - 1)) := by
    rw [← hD]
    simpa only [Nat.cast_mul, Nat.cast_prod] using
      congrArg (fun n : ℕ => (n : ℝ)) (Nat.totient_mul_prod_primeFactors N)
  rw [Finset.prod_div_distrib, div_eq_div_iff hphi hP]
  linarith only [h]

private lemma primePower_prod_rpow {N : ℕ} (hN : 0 < N) (τ : ℝ) :
    (∏ p ∈ N.primeFactors, ((p : ℝ) ^ τ) ^ (N.factorization p)) = (N : ℝ) ^ τ := by
  calc
    (∏ p ∈ N.primeFactors, ((p : ℝ) ^ τ) ^ (N.factorization p))
        = ∏ p ∈ N.primeFactors, ((p : ℝ) ^ (N.factorization p)) ^ τ := by
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),
            ← Real.rpow_natCast_mul (Nat.cast_nonneg _), mul_comm]
    _ = (∏ p ∈ N.primeFactors, (p : ℝ) ^ (N.factorization p)) ^ τ :=
          Real.finsetProd_rpow _ _ (fun _ _ => by positivity) _
    _ = (N : ℝ) ^ τ := by
          congr 1
          exact_mod_cast (show (∏ p ∈ N.primeFactors, p ^ (N.factorization p)) = N by
            simpa only [Finsupp.prod, Nat.support_factorization] using
              Nat.prod_factorization_pow_eq_self hN.ne')

private lemma local_geom_le {p e : ℕ} (hp : p.Prime) :
    (∑ k ∈ Finset.range (e + 1), ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ k) ≤
      1 / (1 - 1 / Real.sqrt (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hsqrt_gt1 : 1 < Real.sqrt (p : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hr_eq : (p : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (p : ℝ) := by
    rw [Real.rpow_neg hp0.le, ← Real.sqrt_eq_rpow, one_div]
  rw [hr_eq]
  set r : ℝ := 1 / Real.sqrt (p : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := (div_lt_one (by linarith)).mpr hsqrt_gt1
  have hpos : 0 < 1 - r := sub_pos.mpr hr1
  have hmul : (∑ k ∈ Finset.range (e + 1), r ^ k) * (1 - r) ≤ 1 := by
    nlinarith [geom_sum_mul r (e + 1), pow_nonneg hr0 (e + 1)]
  exact (le_div_iff₀ hpos).mpr hmul

private lemma local_factor_ge_one {p : ℕ} (hp : p.Prime) :
    1 ≤ ((p : ℝ) / ((p : ℝ) - 1)) / (1 - 1 / Real.sqrt (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hsqrt_gt1 : 1 < Real.sqrt (p : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have h1 : 1 ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hden1 : 0 < 1 - 1 / Real.sqrt (p : ℝ) :=
    sub_pos.mpr ((div_lt_one (by linarith)).mpr hsqrt_gt1)
  have hden2 : 1 - 1 / Real.sqrt (p : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / Real.sqrt (p : ℝ) := by positivity
    linarith
  rw [le_div_iff₀ hden1]
  nlinarith

private lemma local_factor_le_rpow {p P : ℕ} {τ : ℝ} (hP : 4 ≤ P) (hpP : P ≤ p)
    (hτ : 0 < τ) (hτP : 4 ≤ τ * Real.sqrt (P : ℝ)) :
    ((p : ℝ) / ((p : ℝ) - 1)) / (1 - 1 / Real.sqrt (p : ℝ)) ≤ (p : ℝ) ^ τ := by
  have hp4 : (4 : ℝ) ≤ p := by exact_mod_cast (hP.trans hpP)
  have hp0 : (0 : ℝ) < p := by linarith
  have hP0 : (0 : ℝ) ≤ P := by positivity
  set x : ℝ := Real.sqrt (p : ℝ)
  have hx2 : x ^ 2 = p := Real.sq_sqrt hp0.le
  have hx_ge2 : 2 ≤ x := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith : (2 : ℝ) ^ 2 ≤ p)
  have hx0 : 0 < x := by linarith
  have hx_ge_sqrtP : Real.sqrt (P : ℝ) ≤ x :=
    Real.sqrt_le_sqrt (by exact_mod_cast hpP)
  have hτx : 4 ≤ τ * x := hτP.trans (mul_le_mul_of_nonneg_left hx_ge_sqrtP hτ.le)
  have h4x_le_τ : 4 / x ≤ τ := (div_le_iff₀ hx0).mpr hτx
  have hpart1 : (p : ℝ) / ((p : ℝ) - 1) ≤ 1 + 2 / (3 * x) := by
    rw [div_le_iff₀ (by linarith)]
    have hnonneg : 0 ≤ (2 * x + 1) * (x - 2) := mul_nonneg (by linarith) (by linarith)
    have hquad : 3 * x ≤ 2 * (p : ℝ) - 2 := by
      rw [← hx2]
      nlinarith
    calc (p : ℝ) = ((p : ℝ) - 1) + 1 := by ring
      _ ≤ ((p : ℝ) - 1) + ((2 * (p : ℝ) - 2) / (3 * x)) := by
            have : (3 * x : ℝ) > 0 := by linarith
            gcongr
            exact (le_div_iff₀ (by linarith)).mpr (by linarith)
      _ = (1 + 2 / (3 * x)) * ((p : ℝ) - 1) := by
            field_simp [hx0.ne']
  have hden_pos : 0 < 1 - 1 / x := by
    have : 1 / x < 1 := (div_lt_one hx0).mpr (by linarith)
    linarith
  have hpart2 : 1 / (1 - 1 / x) ≤ 1 + 2 / x := by
    rw [div_le_iff₀ hden_pos]
    have hcalc : (1 + 2 / x) * (1 - 1 / x) = 1 + (x - 2) / x ^ 2 := by
      field_simp [hx0.ne']
      ring
    rw [hcalc]
    have hge0 : 0 ≤ (x - 2) / x ^ 2 := div_nonneg (by linarith) (sq_nonneg x)
    linarith
  have hprod : ((p : ℝ) / ((p : ℝ) - 1)) / (1 - 1 / x) ≤ 1 + 4 / x := by
    rw [div_eq_mul_one_div]
    have hmul := mul_le_mul hpart1 hpart2 (by positivity) (by positivity)
    have hrem : (1 + 2 / (3 * x)) * (1 + 2 / x) ≤ 1 + 4 / x := by
      have hexp : (1 + 2 / (3 * x)) * (1 + 2 / x) = 1 + 8 / (3 * x) + 4 / (3 * x ^ 2) := by
        field_simp [hx0.ne']
        ring
      rw [hexp]
      have hcmp : 4 / (3 * x ^ 2) ≤ 4 / (3 * x) := by
        gcongr
        nlinarith
      rw [show (4 : ℝ) / x = 8 / (3 * x) + 4 / (3 * x) by ring]
      linarith
    exact hmul.trans hrem
  have hlog4 : 1 < Real.log 4 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  have hlogp : 1 ≤ Real.log (p : ℝ) :=
    hlog4.le.trans (Real.log_le_log (by norm_num) hp4)
  have hexp_ge : 1 + τ * Real.log (p : ℝ) ≤ (p : ℝ) ^ τ := by
    rw [Real.rpow_def_of_pos hp0, mul_comm (Real.log (p : ℝ)) τ]
    linarith [Real.add_one_le_exp (τ * Real.log (p : ℝ))]
  have hlin : 1 + 4 / x ≤ 1 + τ * Real.log (p : ℝ) := by
    have : τ ≤ τ * Real.log (p : ℝ) := le_mul_of_one_le_right hτ.le hlogp
    linarith
  exact hprod.trans (hlin.trans hexp_ge)

end

end AlpogeWeightedAdjustable

theorem Conjectures.Goldbach.AlpogeRouteWeightedConductorAdjustableLoss : (by
  classical
  exact
    let K := fun P : ℕ => ∏ p ∈ (Finset.range P).filter Nat.Prime,
      (((p : ℝ)/(p-1))/(1-1/Real.sqrt p))
    ∀ (τ : ℝ), 0 < τ → ∀ P : ℕ, 4 ≤ P → 4 ≤ τ*Real.sqrt P →
      ∀ N : ℕ, 2 ≤ N → ∀ s : ℝ, 1/2 ≤ s →
        (N : ℝ)/(N.totient : ℝ) * (∑ q ∈ N.divisors, ((q : ℝ)/N)^s) ≤ K P * (N : ℝ)^τ) := by
  classical
  dsimp only
  intro τ hτ P hP hτP N hN s hs
  have hNpos : 0 < N := by omega
  let f : ℕ → ℝ := fun p => ((p : ℝ) / ((p : ℝ) - 1)) / (1 - 1 / Real.sqrt (p : ℝ))
  have hdivSum := WeightedConductor.weighted_sum N hN s hs
  have hprod_ge : ∏ p ∈ N.primeFactors, f p ≥
      (N : ℝ) / (N.totient : ℝ) * (∑ q ∈ N.divisors, ((q : ℝ) / (N : ℝ)) ^ s) := by
    calc (N : ℝ) / (N.totient : ℝ) * (∑ q ∈ N.divisors, ((q : ℝ) / (N : ℝ)) ^ s)
        ≤ (N : ℝ) / (N.totient : ℝ) *
            ∏ p ∈ N.primeFactors, ∑ k ∈ Finset.range (N.factorization p + 1),
              ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ k :=
          mul_le_mul_of_nonneg_left hdivSum (by positivity)
      _ = ∏ p ∈ N.primeFactors,
            ((p : ℝ) / ((p : ℝ) - 1)) *
              (∑ k ∈ Finset.range (N.factorization p + 1), ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ k) := by
          rw [AlpogeWeightedAdjustable.totient_ratio_eq hNpos, ← Finset.prod_mul_distrib]
      _ ≤ ∏ p ∈ N.primeFactors, f p := by
          refine Finset.prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_
          · have hp_pr := Nat.prime_of_mem_primeFactors hp
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.two_le
            exact mul_nonneg (div_nonneg (by linarith) (by linarith))
              (Finset.sum_nonneg fun _ _ => by positivity)
          · have hp_pr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.two_le
            have hden : 0 ≤ (p : ℝ) / ((p : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
            simpa only [f, div_eq_mul_inv, one_div] using
              (mul_le_mul_of_nonneg_left (AlpogeWeightedAdjustable.local_geom_le hp_pr) hden).trans_eq
                (by ring)
  let S₁ := N.primeFactors.filter (fun p => p < P)
  let S₂ := N.primeFactors.filter (fun p => ¬ p < P)
  have hS_split : ∏ p ∈ N.primeFactors, f p = (∏ p ∈ S₁, f p) * (∏ p ∈ S₂, f p) :=
    (Finset.prod_filter_mul_prod_filter_not N.primeFactors (fun p => p < P) f).symm
  have hS₁_le : ∏ p ∈ S₁, f p ≤
      ∏ p ∈ (Finset.range P).filter Nat.Prime, f p := by
    have hsub1 : S₁ ⊆ (Finset.range P).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpf, hp_lt⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt, Nat.prime_of_mem_primeFactors hpf⟩
    have hdiff1 : (1 : ℝ) ≤ ∏ p ∈ ((Finset.range P).filter Nat.Prime) \ S₁, f p := by
      calc (1 : ℝ) = ∏ _p ∈ ((Finset.range P).filter Nat.Prime) \ S₁, (1 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp =>
            AlpogeWeightedAdjustable.local_factor_ge_one
              (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    have hS₁_nn : 0 ≤ ∏ p ∈ S₁, f p := Finset.prod_nonneg fun p hp =>
      zero_le_one.trans
        (AlpogeWeightedAdjustable.local_factor_ge_one
          (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1))
    calc ∏ p ∈ S₁, f p
        ≤ (∏ p ∈ ((Finset.range P).filter Nat.Prime) \ S₁, f p) * (∏ p ∈ S₁, f p) :=
            le_mul_of_one_le_left hS₁_nn hdiff1
      _ = ∏ p ∈ (Finset.range P).filter Nat.Prime, f p := Finset.prod_sdiff hsub1
  have hS₂_le : ∏ p ∈ S₂, f p ≤ (N : ℝ) ^ τ := by
    have h1 : ∏ p ∈ S₂, f p ≤ ∏ p ∈ S₂, ((p : ℝ) ^ τ) ^ (N.factorization p) := by
      refine Finset.prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_
      · have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        exact zero_le_one.trans (AlpogeWeightedAdjustable.local_factor_ge_one hp_pr)
      · rcases Finset.mem_filter.mp hp with ⟨hpf, hnp⟩
        have hp_pr := Nat.prime_of_mem_primeFactors hpf
        have hpP : P ≤ p := Nat.le_of_not_lt hnp
        have hloc := AlpogeWeightedAdjustable.local_factor_le_rpow hP hpP hτ hτP
        have he1 : 1 ≤ N.factorization p :=
          hp_pr.factorization_pos_of_dvd hNpos.ne' (Nat.dvd_of_mem_primeFactors hpf)
        have hpow_ge1 : 1 ≤ (p : ℝ) ^ τ := by
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp_pr.one_lt.le
          exact Real.one_le_rpow hp1 hτ.le
        exact hloc.trans (le_self_pow₀ hpow_ge1 (by omega))
    have h2 : ∏ p ∈ S₂, ((p : ℝ) ^ τ) ^ (N.factorization p) ≤
        ∏ p ∈ N.primeFactors, ((p : ℝ) ^ τ) ^ (N.factorization p) := by
      have hsub2 : S₂ ⊆ N.primeFactors := Finset.filter_subset _ _
      have hdiff2 : (1 : ℝ) ≤ ∏ p ∈ N.primeFactors \ S₂, ((p : ℝ) ^ τ) ^ (N.factorization p) := by
        calc (1 : ℝ) = ∏ _p ∈ N.primeFactors \ S₂, (1 : ℝ) := by simp
          _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => by
              have hp1 : (1 : ℝ) ≤ p :=
                by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).one_lt.le
              exact one_le_pow₀ (Real.one_le_rpow hp1 hτ.le)
      have hS₂p_nn : 0 ≤ ∏ p ∈ S₂, ((p : ℝ) ^ τ) ^ (N.factorization p) :=
        Finset.prod_nonneg fun p _ => pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
      calc ∏ p ∈ S₂, ((p : ℝ) ^ τ) ^ (N.factorization p)
          ≤ (∏ p ∈ N.primeFactors \ S₂, ((p : ℝ) ^ τ) ^ (N.factorization p)) *
              (∏ p ∈ S₂, ((p : ℝ) ^ τ) ^ (N.factorization p)) :=
              le_mul_of_one_le_left hS₂p_nn hdiff2
        _ = ∏ p ∈ N.primeFactors, ((p : ℝ) ^ τ) ^ (N.factorization p) := Finset.prod_sdiff hsub2
    exact h1.trans (h2.trans_eq (AlpogeWeightedAdjustable.primePower_prod_rpow hNpos τ))
  have hK_nonneg : 0 ≤ ∏ p ∈ (Finset.range P).filter Nat.Prime, f p :=
    Finset.prod_nonneg fun p hp =>
      zero_le_one.trans (AlpogeWeightedAdjustable.local_factor_ge_one (Finset.mem_filter.mp hp).2)
  have hS₂_nonneg : 0 ≤ ∏ p ∈ S₂, f p :=
    Finset.prod_nonneg fun p hp =>
      zero_le_one.trans
        (AlpogeWeightedAdjustable.local_factor_ge_one
          (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1))
  calc (N : ℝ) / (N.totient : ℝ) * (∑ q ∈ N.divisors, ((q : ℝ) / (N : ℝ)) ^ s)
      ≤ (∏ p ∈ S₁, f p) * (∏ p ∈ S₂, f p) := hprod_ge.trans_eq hS_split
    _ ≤ (∏ p ∈ (Finset.range P).filter Nat.Prime, f p) * (N : ℝ) ^ τ :=
        mul_le_mul hS₁_le hS₂_le hS₂_nonneg hK_nonneg

import Mathlib

namespace PortLocalSieveDensityAux

private lemma telescoping_inv_diff (K L : ℕ) (hK : 2 ≤ K) (hKL : K ≤ L) :
    ∑ n ∈ Finset.Icc K L, ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
      1 / ((K : ℝ) - 1) - 1 / (L : ℝ) := by
  induction L with
  | zero => omega
  | succ m ih =>
    by_cases hKm : K ≤ m
    · have hmem : m + 1 ∉ Finset.Icc K m := by simp
      have hIcc : Finset.Icc K (m + 1) = insert (m + 1) (Finset.Icc K m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert hmem, ih hKm]
      have hcast : (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) := by
        push_cast
        ring
      rw [hcast]
      ring
    · have hEq : K = m + 1 := by omega
      subst hEq
      simp

private lemma sum_inv_diff_le (T : Finset ℕ) (K : ℕ) (hK : 2 ≤ K) (hT : ∀ n ∈ T, K ≤ n) :
    ∑ n ∈ T, ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)) ≤ 1 / ((K : ℝ) - 1) := by
  set L := max K (T.sup id)
  have hKL : K ≤ L := le_max_left _ _
  have hsub : T ⊆ Finset.Icc K L := by
    intro n hn
    rw [Finset.mem_Icc]
    refine ⟨hT n hn, le_trans ?_ (le_max_right K (T.sup id))⟩
    exact Finset.le_sup (f := id) hn
  have hle : ∑ n ∈ T, ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)) ≤
      ∑ n ∈ Finset.Icc K L, ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro n hn _
    have hnK : K ≤ n := (Finset.mem_Icc.mp hn).1
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hK hnK
    have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have h2 : (n : ℝ) - 1 ≤ (n : ℝ) := by linarith
    have h3 : (1 : ℝ) / (n : ℝ) ≤ 1 / ((n : ℝ) - 1) := one_div_le_one_div_of_le h1 h2
    linarith
  rw [telescoping_inv_diff K L hK hKL] at hle
  have hL_nonneg : (0 : ℝ) ≤ 1 / (L : ℝ) := by positivity
  linarith

private lemma prod_rpow_le_prod (D : Finset ℕ) (x : ℝ) (hx : 0 ≤ x) (hD : ∀ p ∈ D, x ≤ (p : ℝ)) :
    x ^ D.card ≤ ∏ p ∈ D, (p : ℝ) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
    have ha_le : x ≤ (a : ℝ) := hD a (Finset.mem_insert_self a s)
    have hs_le : x ^ s.card ≤ ∏ p ∈ s, (p : ℝ) :=
      ih (fun p hp => hD p (Finset.mem_insert_of_mem hp))
    exact mul_le_mul ha_le hs_le (pow_nonneg hx _) (le_trans hx ha_le)

end PortLocalSieveDensityAux

theorem Conjectures.Goldbach.PortLocalSieveDensityReplacementError : (by
  classical
  exact
    let localDensity : ℕ → ℕ → ℝ := fun N p =>
        if p.Prime ∧ 2 < p ∧ ¬ p ∣ N then 1 / ((p : ℝ) - 1) else 0
    show Prop from
      ∀ (S : ℕ → Finset ℕ) (t : ℝ), 0 < t →
      (∀ N p, p ∈ S N → p.Prime) →
      (∀ N p, p ∈ S N → (N : ℝ) ^ t ≤ p) →
      Filter.Tendsto (fun N => ∑ p ∈ S N, |localDensity N p - 1 / (p : ℝ)|)
        Filter.atTop (nhds (0 : ℝ))) := by
  classical
  dsimp only
  intro S t ht hprime hge
  set localDensity : ℕ → ℕ → ℝ := fun N p =>
    if p.Prime ∧ 2 < p ∧ ¬ p ∣ N then 1 / ((p : ℝ) - 1) else 0
  have hpow_atTop : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ t) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop
  have hupper_tendsto :
      Filter.Tendsto (fun N : ℕ => (2 + 1 / t) / (N : ℝ) ^ t) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop hpow_atTop
  have hev_pow : ∀ᶠ N : ℕ in Filter.atTop, (4 : ℝ) ≤ (N : ℝ) ^ t :=
    hpow_atTop.eventually (Filter.eventually_ge_atTop (4 : ℝ))
  have hev_N : ∀ᶠ N : ℕ in Filter.atTop, 2 ≤ N := Filter.eventually_ge_atTop 2
  refine squeeze_zero' ?_ ?_ hupper_tendsto
  · exact Filter.Eventually.of_forall (fun N => Finset.sum_nonneg (fun p _ => abs_nonneg _))
  · filter_upwards [hev_pow, hev_N] with N hNpow hN2
    have hsplit :
        ∑ p ∈ S N, |localDensity N p - 1 / (p : ℝ)| =
          (∑ p ∈ (S N).filter (fun p => ¬ p ∣ N), |localDensity N p - 1 / (p : ℝ)|) +
          (∑ p ∈ (S N).filter (fun p => p ∣ N), |localDensity N p - 1 / (p : ℝ)|) := by
      have h1 := Finset.sum_filter_add_sum_filter_not (S N) (fun p => p ∣ N)
        (fun p => |localDensity N p - 1 / (p : ℝ)|)
      linarith
    rw [hsplit]
    have hpart1 :
        ∑ p ∈ (S N).filter (fun p => ¬ p ∣ N), |localDensity N p - 1 / (p : ℝ)| ≤
          2 / (N : ℝ) ^ t := by
      set T := (S N).filter (fun p => ¬ p ∣ N)
      set K := ⌊(N : ℝ) ^ t⌋₊
      have hK_ge4 : 4 ≤ K := Nat.le_floor hNpow
      have hK_ge2 : 2 ≤ K := by omega
      have hT_ge : ∀ p ∈ T, K ≤ p := by
        intro p hp
        have hpS : p ∈ S N := (Finset.mem_filter.mp hp).1
        exact Nat.floor_le_of_le (hge N p hpS)
      have heq_terms :
          ∑ p ∈ T, |localDensity N p - 1 / (p : ℝ)| =
            ∑ p ∈ T, ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
        apply Finset.sum_congr rfl
        intro p hp
        have hp_mem := Finset.mem_filter.mp hp
        have hp_prime : p.Prime := hprime N p hp_mem.1
        have hp_notdvd : ¬ p ∣ N := hp_mem.2
        have hp_gt2 : 2 < p := by
          have hpK : K ≤ p := hT_ge p hp
          omega
        have hld : localDensity N p = 1 / ((p : ℝ) - 1) := by
          simp only [localDensity]
          rw [if_pos ⟨hp_prime, hp_gt2, hp_notdvd⟩]
        rw [hld]
        have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by
          have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_gt2
          linarith
        have hdiff_nonneg : 0 ≤ 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := by
          have hle : (1 : ℝ) / (p : ℝ) ≤ 1 / ((p : ℝ) - 1) :=
            one_div_le_one_div_of_le hp_pos (by linarith)
          linarith
        exact abs_of_nonneg hdiff_nonneg
      rw [heq_terms]
      have htele := PortLocalSieveDensityAux.sum_inv_diff_le T K hK_ge2 hT_ge
      have hK_sub : (N : ℝ) ^ t / 2 ≤ (K : ℝ) - 1 := by
        have hlt : (N : ℝ) ^ t - 1 < (K : ℝ) := Nat.sub_one_lt_floor ((N : ℝ) ^ t)
        linarith
      have hhalf_pos : (0 : ℝ) < (N : ℝ) ^ t / 2 := by linarith
      have hinv_le : (1 : ℝ) / ((K : ℝ) - 1) ≤ 1 / ((N : ℝ) ^ t / 2) :=
        one_div_le_one_div_of_le hhalf_pos hK_sub
      have hsimp : (1 : ℝ) / ((N : ℝ) ^ t / 2) = 2 / (N : ℝ) ^ t := by
        field_simp [ne_of_gt (by linarith : (0 : ℝ) < (N : ℝ) ^ t)]
      linarith
    have hpart2 :
        ∑ p ∈ (S N).filter (fun p => p ∣ N), |localDensity N p - 1 / (p : ℝ)| ≤
          (1 / t) / (N : ℝ) ^ t := by
      set D := (S N).filter (fun p => p ∣ N)
      have hD_sub : D ⊆ N.primeFactors := by
        intro p hp
        have hp_mem := Finset.mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨hprime N p hp_mem.1, hp_mem.2, by omega⟩
      have hprod_le_N : ∏ p ∈ D, p ≤ N := by
        have hdvd1 : ∏ p ∈ D, p ∣ ∏ p ∈ N.primeFactors, p :=
          Finset.prod_dvd_prod_of_subset D N.primeFactors id hD_sub
        have hdvd2 : ∏ p ∈ N.primeFactors, p ∣ N := Nat.prod_primeFactors_dvd N
        exact Nat.le_of_dvd (by omega) (dvd_trans hdvd1 hdvd2)
      have hpow_le_N : ((N : ℝ) ^ t) ^ D.card ≤ (N : ℝ) := by
        calc ((N : ℝ) ^ t) ^ D.card
            ≤ ∏ p ∈ D, (p : ℝ) :=
              PortLocalSieveDensityAux.prod_rpow_le_prod D ((N : ℝ) ^ t) (by linarith)
                (fun p hp => hge N p (Finset.mem_filter.mp hp).1)
          _ = ((∏ p ∈ D, p : ℕ) : ℝ) := by rw [Nat.cast_prod]
          _ ≤ (N : ℝ) := by exact_mod_cast hprod_le_N
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hlogN_pos : 0 < Real.log (N : ℝ) := by
        apply Real.log_pos
        exact_mod_cast (by omega : 1 < N)
      have hcard_le : (D.card : ℝ) ≤ 1 / t := by
        have hlog_le : Real.log (((N : ℝ) ^ t) ^ D.card) ≤ Real.log (N : ℝ) :=
          Real.log_le_log (pow_pos (by linarith) _) hpow_le_N
        rw [Real.log_pow, Real.log_rpow hN_pos] at hlog_le
        have h1 : (D.card : ℝ) * t ≤ 1 := by nlinarith
        exact (le_div_iff₀ ht).mpr h1
      have hsum_le :
          ∑ p ∈ D, |localDensity N p - 1 / (p : ℝ)| ≤ (D.card : ℝ) * (1 / (N : ℝ) ^ t) := by
        calc ∑ p ∈ D, |localDensity N p - 1 / (p : ℝ)|
            ≤ ∑ _p ∈ D, (1 : ℝ) / (N : ℝ) ^ t := by
              apply Finset.sum_le_sum
              intro p hp
              have hp_mem := Finset.mem_filter.mp hp
              have hld : localDensity N p = 0 := by
                simp only [localDensity]
                have hnot : ¬(p.Prime ∧ 2 < p ∧ ¬ p ∣ N) := fun h => h.2.2 hp_mem.2
                rw [ite_eq_right (fun h => absurd h hnot)]
              rw [hld, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
              exact one_div_le_one_div_of_le (by linarith) (hge N p hp_mem.1)
          _ = (D.card : ℝ) * (1 / (N : ℝ) ^ t) := by simp
      have hmul : (D.card : ℝ) * (1 / (N : ℝ) ^ t) ≤ (1 / t) * (1 / (N : ℝ) ^ t) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
      have hsimp : (1 / t) * (1 / (N : ℝ) ^ t) = (1 / t) / (N : ℝ) ^ t := by ring
      linarith
    have hcomb : 2 / (N : ℝ) ^ t + (1 / t) / (N : ℝ) ^ t = (2 + 1 / t) / (N : ℝ) ^ t := by ring
    linarith

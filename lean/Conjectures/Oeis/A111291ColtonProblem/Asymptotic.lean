import Conjectures.Oeis.A111291ColtonProblem.Families

namespace ColtonTail
open Finset Real Chebyshev OeisA111291 ColtonChebyshev ColtonSieve ColtonSmall ColtonFactor ColtonPiAbel ColtonTables

/- ### Part 5: Analytic soundness connecting integer checks to real bounds -/

private lemma nat_div_cast_le {a b : Nat} (hb : 0 < b) :
    ((a / b : Nat) : ℝ) ≤ (a : ℝ) / b := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma ceilDiv_cast_ge {a b : Nat} (hb : 0 < b) :
    (a : ℝ) / b ≤ ((ceilDiv a b : Nat) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  unfold ceilDiv
  have h : a ≤ ((a + b - 1) / b) * b := by
    have hmod := Nat.div_add_mod (a + b - 1) b
    have hlt := Nat.mod_lt (a + b - 1) hb
    rw [Nat.mul_comm] at hmod
    omega
  exact_mod_cast h

private lemma nat_sub_cast_ge (a b : Nat) : (a : ℝ) - b ≤ ((a - b : Nat) : ℝ) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]
  · push Not at h
    have : a - b = 0 := Nat.sub_eq_zero_of_le h.le
    rw [this, Nat.cast_zero]
    have : (a : ℝ) ≤ b := by exact_mod_cast h.le
    linarith

private lemma nat_sub_cast_le_of_le {a b : Nat} {X : ℝ} (h0 : 0 ≤ X) (h : (a : ℝ) - b ≤ X) :
    ((a - b : Nat) : ℝ) ≤ X := by
  by_cases hle : b ≤ a
  · rwa [Nat.cast_sub hle]
  · push Not at hle
    have : a - b = 0 := Nat.sub_eq_zero_of_le hle.le
    rw [this, Nat.cast_zero]
    exact h0

private lemma floor_nat_div_eq (n k : Nat) : ⌊(n : ℝ) / (k : ℝ)⌋₊ = n / k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hk0 : 0 < k := Nat.pos_of_ne_zero hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le hk0]
    have h1 : (⌊(n : ℝ) / k⌋₊ : ℝ) * k ≤ n := (le_div_iff₀ hkR).mp (Nat.floor_le (by positivity))
    exact_mod_cast h1
  · apply Nat.le_floor
    rw [le_div_iff₀ hkR]
    exact_mod_cast Nat.div_mul_le_self n k

private lemma logNatLo_pos {m : Nat} (hm : 10 ≤ m) : 0 < logNatLo m := by
  have h1 : 3 ≤ m.log2 := by
    have h8 : 2 ^ 3 ≤ m := by omega
    exact (Nat.le_log2 (by omega : m ≠ 0)).mpr h8
  unfold logNatLo logRatLo logRatBounds
  dsimp only
  rw [Nat.div_one]
  exact Nat.add_pos_left (Nat.add_pos_left (by omega) _) _

private lemma lhsHi_sound {Na n : Nat} (hNa : 10000000 ≤ Na) (hn : Na ≤ n) :
    (n.primeCounting : ℝ) / ((n : ℝ) / Real.log n) ≤ (lhsHi Na : ℝ) / ratioScale := by
  have hn10M : (10 ^ 7 : ℝ) ≤ n := by
    have : (10000000 : ℝ) ≤ n := by exact_mod_cast (hNa.trans hn)
    norm_num; linarith
  have hpi := pi_upper_10M_full hn10M
  rw [Nat.floor_natCast] at hpi
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hlogNa_lo := (logRatBounds_correct (a := Na) (b := 1) le_rfl (by omega)).1
  simp only [Nat.cast_one, div_one] at hlogNa_lo
  have hla_pos : 0 < logNatLo Na := logNatLo_pos (by omega)
  have hS_pos : (0 : ℝ) < logScale := by norm_num [logScale]
  have hlaR_pos : (0 : ℝ) < (logNatLo Na : ℝ) / logScale := by positivity
  have hlogn_ge : (logNatLo Na : ℝ) / logScale ≤ Real.log n :=
    hlogNa_lo.trans (Real.log_le_log (by exact_mod_cast (show 0 < Na by omega)) (by exact_mod_cast hn))
  have hdiv : (n.primeCounting : ℝ) / ((n : ℝ) / Real.log n) ≤
      1.0562 * (1 + 1 / Real.log n + 3 / (Real.log n) ^ 2) := by
    rw [div_le_iff₀ (div_pos hn_pos hlogn_pos)]
    have heq : 1.0562 * (1 + 1 / Real.log n + 3 / (Real.log n) ^ 2) * ((n : ℝ) / Real.log n) =
        1.0562 * ((n : ℝ) / Real.log n + (n : ℝ) / (Real.log n) ^ 2 + 3 * (n : ℝ) / (Real.log n) ^ 3) := by
      field_simp
    rw [heq]; exact hpi
  have hinv1 : 1 / Real.log n ≤ 1 / ((logNatLo Na : ℝ) / logScale) :=
    div_le_div_of_nonneg_left (by norm_num) hlaR_pos hlogn_ge
  have hinv2 : 3 / (Real.log n) ^ 2 ≤ 3 / ((logNatLo Na : ℝ) / logScale) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hlaR_pos.le hlogn_ge 2)
  have hW_pos : (0 : ℝ) < ratioScale := by norm_num [ratioScale]
  have hceil := ceilDiv_cast_ge (a := 10562 * ratioScale * (logNatLo Na * logNatLo Na + logNatLo Na * logScale + 3 * logScale * logScale))
    (b := 10000 * logNatLo Na * logNatLo Na) (by positivity)
  have hceil' : (10562 * (ratioScale : ℝ) * ((logNatLo Na : ℝ) * logNatLo Na + logNatLo Na * logScale + 3 * logScale * logScale)) /
      (10000 * (logNatLo Na : ℝ) * logNatLo Na) / ratioScale ≤ (lhsHi Na : ℝ) / ratioScale := by
    apply div_le_div_of_nonneg_right _ hW_pos.le
    have hcast : (((10562 * ratioScale * (logNatLo Na * logNatLo Na + logNatLo Na * logScale + 3 * logScale * logScale) : Nat) : ℝ) /
        ((10000 * logNatLo Na * logNatLo Na : Nat) : ℝ)) =
        (10562 * (ratioScale : ℝ) * ((logNatLo Na : ℝ) * logNatLo Na + logNatLo Na * logScale + 3 * logScale * logScale)) /
          (10000 * (logNatLo Na : ℝ) * logNatLo Na) := by push_cast; ring
    rw [← hcast]
    exact hceil
  have halg : 1.0562 * (1 + 1 / ((logNatLo Na : ℝ) / logScale) + 3 / ((logNatLo Na : ℝ) / logScale) ^ 2) =
      (10562 * (ratioScale : ℝ) * ((logNatLo Na : ℝ) * logNatLo Na + logNatLo Na * logScale + 3 * logScale * logScale)) /
        (10000 * (logNatLo Na : ℝ) * logNatLo Na) / ratioScale := by
    have hla_ne : (logNatLo Na : ℝ) ≠ 0 := (by exact_mod_cast hla_pos : (0 : ℝ) < logNatLo Na).ne'
    have hS_ne : (logScale : ℝ) ≠ 0 := hS_pos.ne'
    have hW_ne : (ratioScale : ℝ) ≠ 0 := hW_pos.ne'
    field_simp; ring
  linarith

private lemma g1Bucket_valid_props {klo khi S_i E_i : Nat} {ks : List Nat}
    (hchk : checkG1Bucket klo khi S_i E_i ks = true) :
    0 < klo ∧ khi ≤ 200000 ∧ ks.Nodup ∧
    (∀ k ∈ ks, klo ≤ k ∧ k ≤ khi ∧ 0 < k ∧ k ≤ 200000 ∧ 2 * k.divisors.card ∣ k) ∧
    (S_i : ℝ) / harmScale ≤ ∑ k ∈ ks.toFinset, (1 : ℝ) / k ∧
    ∑ k ∈ ks.toFinset, ((k.primeFactors.sup id).primeCounting : ℝ) ≤ (E_i : ℝ) := by
  unfold checkG1Bucket at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hklo, hkhi⟩, hch⟩, hall⟩, hS⟩, hE⟩ := hchk
  have hnd : ks.Nodup := nodup_of_isStrictSorted hch
  have hmem : ∀ k ∈ ks, klo ≤ k ∧ k ≤ khi ∧ 0 < k ∧ k ≤ 200000 ∧ 2 * k.divisors.card ∣ k ∧
      (fastTauTop 18 primesLe448 k).2 = k.primeFactors.sup id := by
    intro k hk
    have h1 := decide_eq_true_eq.mp (List.all_eq_true.mp hall k hk)
    have hk0 : 0 < k := by omega
    have hspec := fastTauTop_spec primesLe448_prime primesLe448_nodup primesLe448_cov
      hk0 (by omega : k < 2 ^ 18) (by omega : k < 448 * 448)
    rw [hspec.1] at h1
    exact ⟨h1.1, h1.2.1, hk0, by omega, Nat.dvd_of_mod_eq_zero h1.2.2, hspec.2⟩
  refine ⟨hklo, hkhi, hnd, fun k hk => ⟨(hmem k hk).1, (hmem k hk).2.1, (hmem k hk).2.2.1,
    (hmem k hk).2.2.2.1, (hmem k hk).2.2.2.2.1⟩, ?_, ?_⟩
  · rw [← hS]
    exact list_harmonic_le hnd (fun k hk => (hmem k hk).2.2.1)
  · rw [← hE]
    have hsum_nat : ∑ k ∈ ks.toFinset, (k.primeFactors.sup id).primeCounting ≤
        (ks.map (fun k => piHiTblFast (fastTauTop 18 primesLe448 k).2)).sum := by
      have haux : ∀ (L : List Nat), L.Nodup →
          (∀ k ∈ L, 0 < k ∧ k ≤ 200000 ∧ (fastTauTop 18 primesLe448 k).2 = k.primeFactors.sup id) →
          ∑ k ∈ L.toFinset, (k.primeFactors.sup id).primeCounting ≤
            (L.map (fun k => piHiTblFast (fastTauTop 18 primesLe448 k).2)).sum := by
        intro L
        induction L with
        | nil => intros; simp
        | cons x xs ih =>
          intro hnd' hp'
          obtain ⟨hx, hnd''⟩ := List.nodup_cons.mp hnd'
          obtain ⟨hx0, hx200, hxtop⟩ := hp' x (by simp)
          simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
          rw [Finset.sum_insert (by simp [hx])]
          have htop_le : x.primeFactors.sup id ≤ 14090240 := by
            have : x.primeFactors.sup id ≤ x := by
              apply Finset.sup_le; intro p hp
              exact Nat.le_of_dvd hx0 (Nat.dvd_of_mem_primeFactors hp)
            omega
          have h1 : (x.primeFactors.sup id).primeCounting ≤ piHiTblFast (fastTauTop 18 primesLe448 x).2 := by
            rw [hxtop]; exact le_piHiTblFast htop_le
          exact Nat.add_le_add h1 (ih hnd'' (fun k hk => hp' k (List.mem_cons_of_mem _ hk)))
      exact haux ks hnd (fun k hk => ⟨(hmem k hk).2.2.1, (hmem k hk).2.2.2.1, (hmem k hk).2.2.2.2.2⟩)
    exact_mod_cast hsum_nat

private lemma g1BucketTerm_sound {Na Nb n klo khi S_i E_i : Nat} {ks : List Nat}
    (hchk : checkG1Bucket klo khi S_i E_i ks = true)
    (hNa : 10000000 ≤ Na) (hn1 : Na ≤ n) (hn2 : n ≤ Nb) :
    (g1BucketTerm Na Nb klo khi S_i E_i : ℝ) / ratioScale ≤
      2 * (f1Count n ks.toFinset : ℝ) / ((n : ℝ) / Real.log n) := by
  have hW_pos : (0 : ℝ) < ratioScale := by norm_num [ratioScale]
  have hS_pos : (0 : ℝ) < logScale := by norm_num [logScale]
  have hH_pos : (0 : ℝ) < harmScale := by norm_num [harmScale]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hdenom_pos : 0 < (n : ℝ) / Real.log n := div_pos hn_pos hlogn_pos
  have hrhs_nn : 0 ≤ 2 * (f1Count n ks.toFinset : ℝ) / ((n : ℝ) / Real.log n) := by positivity
  unfold g1BucketTerm
  dsimp only
  split_ifs with hlt hsieve
  · simp; exact hrhs_nn
  · -- Sieve mode: 2000 * khi ≤ Na ∧ Nb ≤ 10000000 * klo
    obtain ⟨hklo, hkhi, _, hmem, hharm, hE⟩ := g1Bucket_valid_props hchk
    obtain ⟨hs1, hs2⟩ := hsieve
    by_cases hke : ks = []
    · subst hke
      have hS0 : S_i = 0 := by
        unfold checkG1Bucket at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.map_nil, List.sum_nil] at hchk
        exact hchk.1.2.symm
      simp [hS0]; exact hrhs_nn
    obtain ⟨k0, hk0⟩ := List.exists_mem_of_ne_nil ks hke
    have hklo_le_khi : klo ≤ khi := (hmem k0 hk0).1.trans (hmem k0 hk0).2.1
    have hnb_klo : 2000 ≤ Nb / klo := by
      have : 2000 * klo ≤ Nb := by nlinarith
      exact (Nat.le_div_iff_mul_le hklo).mpr (by linarith)
    have hlb_lo := (logRatBounds_correct (a := Nb) (b := 1) le_rfl (by omega)).1
    simp only [Nat.cast_one, div_one] at hlb_lo
    have hla_hi := (logRatBounds_correct (a := Na) (b := 1) le_rfl (by omega)).2
    simp only [Nat.cast_one, div_one] at hla_hi
    have hlnk_hi := (logRatBounds_correct (a := Nb) (b := klo) hklo (by nlinarith)).2
    have hlog_ge2 : (2 : ℝ) < Real.log ((Nb : ℝ) / klo) := by
      have h2000 : (8 : ℝ) ≤ (Nb : ℝ) / klo := by
        rw [le_div_iff₀ (by exact_mod_cast hklo)]
        have : 8 * klo ≤ Nb := by
          have : klo ≤ Nb / 2000 := by
            have := Nat.div_le_div_right (show 2000 * klo ≤ Nb by
              by_cases hke : ks = []
              · omega
              · obtain ⟨k0, hk0⟩ := List.exists_mem_of_ne_nil ks hke
                have := hmem k0 hk0; nlinarith) (c := 2000)
            omega
          omega
        exact_mod_cast this
      have hlog8 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
      have := Real.log_two_gt_d9
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 8) h2000
      linarith
    have hlnk_gt_S : logScale < logRatHi Nb klo := by
      have h1 : (2 : ℝ) < (logRatHi Nb klo : ℝ) / logScale := lt_of_lt_of_le hlog_ge2 hlnk_hi
      have h2 : (2 : ℝ) * logScale < logRatHi Nb klo := (lt_div_iff₀ hS_pos).mp h1
      have h3 : 2 * logScale < logRatHi Nb klo := by exact_mod_cast h2
      omega
    have hlb_lo' : (logNatLo Nb : ℝ) / logScale ≤ Real.log Nb := hlb_lo
    have hla_hi' : Real.log Na ≤ (logNatHi Na : ℝ) / logScale := hla_hi
    clear hlb_lo hla_hi
    generalize hlb_eq : logNatLo Nb = lb at hlb_lo' ⊢
    generalize hla_eq : logNatHi Na = la at hla_hi' ⊢
    generalize hlnk_eq : logRatHi Nb klo = lnk at hlnk_hi hlnk_gt_S ⊢
    clear hlb_eq hla_eq hlnk_eq
    generalize hldiff_eq : lnk - logScale = ldiff
    have hldiff_pos : 0 < ldiff := by omega
    have hldiffR_pos : (0 : ℝ) < ldiff := Nat.cast_pos.mpr hldiff_pos
    have hsub_cast : (ldiff : ℝ) / logScale = (lnk : ℝ) / logScale - 1 := by
      rw [← hldiff_eq, Nat.cast_sub (by omega), sub_div, div_self hS_pos.ne']
    clear hldiff_eq
    have hratio_nn : (0 : ℝ) ≤ (lb : ℝ) / (ldiff : ℝ) := div_nonneg (Nat.cast_nonneg _) hldiffR_pos.le
    -- Step 1: lower bound f1Count
    have hf1_ge : ∑ k ∈ ks.toFinset, (((n / k).primeCounting : ℝ) - ((k.primeFactors.sup id).primeCounting : ℝ)) ≤
        (f1Count n ks.toFinset : ℝ) := by
      unfold f1Count
      push_cast
      exact Finset.sum_le_sum fun k _ => nat_sub_cast_ge _ _
    rw [Finset.sum_sub_distrib] at hf1_ge
    -- Step 2: lower bound each (n/k).primeCounting using pi_lower_sieve_2000_10M
    have hsum_pi : 0.990 * ((n : ℝ) / Real.log n) * ((lb : ℝ) / (ldiff : ℝ)) *
        ((S_i : ℝ) / harmScale) ≤ ∑ k ∈ ks.toFinset, ((n / k).primeCounting : ℝ) := by
      have hterm : ∀ k ∈ ks.toFinset,
          0.990 * ((n : ℝ) / Real.log n) * ((lb : ℝ) / (ldiff : ℝ)) *
            ((1 : ℝ) / k) ≤ ((n / k).primeCounting : ℝ) := by
        intro k hk
        obtain ⟨hk1, hk2, hk0, _, _⟩ := hmem k (List.mem_toFinset.mp hk)
        have hkR_pos : (0 : ℝ) < k := by exact_mod_cast hk0
        have hxk_lo : (2000 : ℝ) ≤ (n : ℝ) / k := by
          rw [le_div_iff₀ hkR_pos]
          exact_mod_cast (show 2000 * k ≤ n by
            exact (Nat.mul_le_mul_left 2000 hk2).trans (hs1.trans hn1))
        have hxk_hi : (n : ℝ) / k ≤ (10 ^ 7 : ℝ) := by
          rw [div_le_iff₀ hkR_pos]
          have : n ≤ 10000000 * k := hn2.trans (hs2.trans (Nat.mul_le_mul_left 10000000 hk1))
          have hR : (n : ℝ) ≤ 10000000 * (k : ℝ) := by exact_mod_cast this
          norm_num; linarith
        have hpi := pi_lower_sieve_2000_10M hxk_lo hxk_hi
        rw [floor_nat_div_eq] at hpi
        have hlog_nk_gt1 : 1 < Real.log ((n : ℝ) / k) := by
          have : Real.log 2000 ≤ Real.log ((n : ℝ) / k) := Real.log_le_log (by norm_num) hxk_lo
          have h3 : (3 : ℝ) ≤ 2000 := by norm_num
          have := Real.log_three_gt_d9
          have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3
          linarith
        have hkloR_pos : (0 : ℝ) < klo := Nat.cast_pos.mpr hklo
        have hk1R : (klo : ℝ) ≤ k := Nat.cast_le.mpr hk1
        have hnk_pos : (0 : ℝ) < (n : ℝ) / k := div_pos hn_pos hkR_pos
        have hlog_nklo_gt1 : 1 < Real.log ((n : ℝ) / klo) :=
          lt_of_lt_of_le hlog_nk_gt1 (Real.log_le_log hnk_pos
            (div_le_div_of_nonneg_left hn_pos.le hkloR_pos hk1R))
        have hanti := log_div_log_div_sub_one_antitone (c := (klo : ℝ)) (a := (n : ℝ)) (b := (Nb : ℝ))
          (by exact_mod_cast hklo) hn_pos hlog_nklo_gt1 (by exact_mod_cast hn2)
        have hmono_k : Real.log n / (Real.log ((n : ℝ) / klo) - 1) ≤ Real.log n / (Real.log ((n : ℝ) / k) - 1) := by
          apply div_le_div_of_nonneg_left hlogn_pos.le (by linarith)
          linarith [Real.log_le_log hnk_pos
            (div_le_div_of_nonneg_left hn_pos.le hkloR_pos hk1R)]
        have hratio_ge : (lb : ℝ) / (ldiff : ℝ) ≤
            Real.log Nb / (Real.log ((Nb : ℝ) / klo) - 1) := by
          have hden_le : Real.log ((Nb : ℝ) / klo) - 1 ≤ (ldiff : ℝ) / logScale := by linarith
          have h1 : (lb : ℝ) / (ldiff : ℝ) = ((lb : ℝ) / logScale) / ((ldiff : ℝ) / logScale) := by
            have hSne := hS_pos.ne'
            have hne := hldiffR_pos.ne'
            field_simp
          rw [h1]
          calc ((lb : ℝ) / logScale) / ((ldiff : ℝ) / logScale)
              ≤ Real.log Nb / ((ldiff : ℝ) / logScale) :=
                div_le_div_of_nonneg_right hlb_lo' (div_pos hldiffR_pos hS_pos).le
            _ ≤ Real.log Nb / (Real.log ((Nb : ℝ) / klo) - 1) :=
                div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast (show 1 ≤ Nb by omega)))
                  (by linarith) hden_le
        have hcomb : (lb : ℝ) / (ldiff : ℝ) ≤ Real.log n / (Real.log ((n : ℝ) / k) - 1) :=
          hratio_ge.trans (hanti.trans hmono_k)
        have hrew : 0.990 * ((n : ℝ) / Real.log n) * (Real.log n / (Real.log ((n : ℝ) / k) - 1)) * ((1 : ℝ) / k) =
            0.990 * (((n : ℝ) / k) / (Real.log ((n : ℝ) / k) - 1)) := by
          have hne1 := hlogn_pos.ne'
          have hne2 : Real.log ((n : ℝ) / k) - 1 ≠ 0 := by linarith
          have hne3 := hkR_pos.ne'
          field_simp
        calc 0.990 * ((n : ℝ) / Real.log n) * ((lb : ℝ) / (ldiff : ℝ)) * ((1 : ℝ) / k)
            ≤ 0.990 * ((n : ℝ) / Real.log n) * (Real.log n / (Real.log ((n : ℝ) / k) - 1)) * ((1 : ℝ) / k) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hcomb (mul_nonneg (by norm_num) hdenom_pos.le))
                (div_nonneg (by norm_num) hkR_pos.le)
          _ = 0.990 * (((n : ℝ) / k) / (Real.log ((n : ℝ) / k) - 1)) := hrew
          _ ≤ ((n / k).primeCounting : ℝ) := hpi
      calc _ ≤ 0.990 * ((n : ℝ) / Real.log n) * ((lb : ℝ) / (ldiff : ℝ)) *
              ∑ k ∈ ks.toFinset, (1 : ℝ) / k := by
            exact mul_le_mul_of_nonneg_left hharm (mul_nonneg (mul_nonneg (by norm_num) hdenom_pos.le) hratio_nn)
        _ = ∑ k ∈ ks.toFinset, (0.990 * ((n : ℝ) / Real.log n) *
              ((lb : ℝ) / (ldiff : ℝ)) * ((1 : ℝ) / k)) := by
            rw [Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum hterm
    -- Step 3: combine main and err bounds!
    apply (div_le_iff₀ hW_pos).mpr
    apply nat_sub_cast_le_of_le (mul_nonneg hrhs_nn hW_pos.le)
    have hmain_le : (((2 * 990 * ratioScale * S_i * lb) / (1000 * harmScale * ldiff) : Nat) : ℝ) ≤
        2 * 0.990 * ((lb : ℝ) / (ldiff : ℝ)) * ((S_i : ℝ) / harmScale) * ratioScale := by
      have hdiv := nat_div_cast_le (a := 2 * 990 * ratioScale * S_i * lb)
        (b := 1000 * harmScale * ldiff) (Nat.mul_pos (by decide) hldiff_pos)
      have heq : ((2 * 990 * ratioScale * S_i * lb : Nat) : ℝ) /
          ((1000 * harmScale * ldiff : Nat) : ℝ) =
          2 * 0.990 * ((lb : ℝ) / (ldiff : ℝ)) * ((S_i : ℝ) / harmScale) * ratioScale := by
        have hne1 := hH_pos.ne'
        have hne2 := hldiffR_pos.ne'
        push_cast; field_simp; ring
      linarith
    have herr_ge : 2 * (E_i : ℝ) / ((n : ℝ) / Real.log n) * ratioScale ≤
        ((ceilDiv (2 * ratioScale * E_i * la) (logScale * Na) : Nat) : ℝ) := by
      have hceil := ceilDiv_cast_ge (a := 2 * ratioScale * E_i * la)
        (b := logScale * Na) (Nat.mul_pos (by decide) (by omega))
      have hanti := log_div_self_antitone (a := (Na : ℝ)) (b := (n : ℝ))
        (by exact_mod_cast (show 3 ≤ Na by omega)) (by exact_mod_cast hn1)
      have h1 : 2 * (E_i : ℝ) / ((n : ℝ) / Real.log n) * ratioScale =
          2 * (ratioScale : ℝ) * E_i * (Real.log n / n) := by field_simp
      have h2 : 2 * (ratioScale : ℝ) * E_i * (Real.log n / n) ≤
          2 * (ratioScale : ℝ) * E_i * ((la : ℝ) / logScale / Na) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (by norm_num) hW_pos.le) (Nat.cast_nonneg _))
        exact hanti.trans (div_le_div_of_nonneg_right hla_hi' (Nat.cast_nonneg _))
      have h3 : 2 * (ratioScale : ℝ) * E_i * ((la : ℝ) / logScale / Na) =
          ((2 * ratioScale * E_i * la : Nat) : ℝ) / ((logScale * Na : Nat) : ℝ) := by
        have hne1 := hS_pos.ne'
        have hne2 : (Na : ℝ) ≠ 0 := (by exact_mod_cast (show 0 < Na by omega) : (0 : ℝ) < Na).ne'
        push_cast; field_simp
      linarith
    have hdiv_all : 2 * 0.990 * ((lb : ℝ) / (ldiff : ℝ)) * ((S_i : ℝ) / harmScale) -
        2 * (E_i : ℝ) / ((n : ℝ) / Real.log n) ≤
        2 * (f1Count n ks.toFinset : ℝ) / ((n : ℝ) / Real.log n) := by
      have h1 : 2 * (0.990 * ((n : ℝ) / Real.log n) * ((lb : ℝ) / (ldiff : ℝ)) *
          ((S_i : ℝ) / harmScale) - E_i) ≤ 2 * (f1Count n ks.toFinset : ℝ) := by linarith
      have h2 := div_le_div_of_nonneg_right h1 hdenom_pos.le
      have heq : 2 * (0.990 * ((n : ℝ) / Real.log n) * ((lb : ℝ) / (ldiff : ℝ)) *
          ((S_i : ℝ) / harmScale) - E_i) / ((n : ℝ) / Real.log n) =
          2 * 0.990 * ((lb : ℝ) / (ldiff : ℝ)) * ((S_i : ℝ) / harmScale) -
            2 * (E_i : ℝ) / ((n : ℝ) / Real.log n) := by
        have hne1 := hn_pos.ne'
        have hne2 := hlogn_pos.ne'
        field_simp
      linarith
    have hmul_all := mul_le_mul_of_nonneg_right hdiv_all hW_pos.le
    rw [sub_mul] at hmul_all
    linarith
  · -- Standard mode: 101 * khi ≤ Na
    obtain ⟨hklo, hkhi, _, hmem, hharm, hE⟩ := g1Bucket_valid_props hchk
    by_cases hke : ks = []
    · subst hke
      have hS0 : S_i = 0 := by
        unfold checkG1Bucket at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.map_nil, List.sum_nil] at hchk
        exact hchk.1.2.symm
      simp [hS0]; exact hrhs_nn
    obtain ⟨k0, hk0⟩ := List.exists_mem_of_ne_nil ks hke
    have hklo_le_khi : klo ≤ khi := (hmem k0 hk0).1.trans (hmem k0 hk0).2.1
    have hlb_lo := (logRatBounds_correct (a := Nb) (b := 1) le_rfl (by omega)).1
    simp only [Nat.cast_one, div_one] at hlb_lo
    have hla_hi := (logRatBounds_correct (a := Na) (b := 1) le_rfl (by omega)).2
    simp only [Nat.cast_one, div_one] at hla_hi
    have hlnk_hi := (logRatBounds_correct (a := Nb) (b := klo) hklo (by nlinarith)).2
    have hlnk_pos : 0 < logRatHi Nb klo := by
      have h1 : (0 : ℝ) < Real.log ((Nb : ℝ) / klo) :=
        Real.log_pos ((one_lt_div (by exact_mod_cast hklo)).mpr (by exact_mod_cast (show klo < Nb by nlinarith)))
      have h2 : (0 : ℝ) < (logRatHi Nb klo : ℝ) / logScale := lt_of_lt_of_le h1 hlnk_hi
      have h3 : (0 : ℝ) < logRatHi Nb klo := (div_pos_iff_of_pos_right hS_pos).mp h2
      exact_mod_cast h3
    have hlb_lo' : (logNatLo Nb : ℝ) / logScale ≤ Real.log Nb := hlb_lo
    have hla_hi' : Real.log Na ≤ (logNatHi Na : ℝ) / logScale := hla_hi
    clear hlb_lo hla_hi
    generalize hlb_eq : logNatLo Nb = lb at hlb_lo' ⊢
    generalize hla_eq : logNatHi Na = la at hla_hi' ⊢
    generalize hlnk_eq : logRatHi Nb klo = lnk at hlnk_hi hlnk_pos ⊢
    clear hlb_eq hla_eq hlnk_eq
    have hlnkR_pos : (0 : ℝ) < lnk := Nat.cast_pos.mpr hlnk_pos
    have hfac_nn : (0 : ℝ) ≤ (lb : ℝ) * ((lnk : ℝ) + logScale) / ((lnk : ℝ) ^ 2) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hlnkR_pos.le hS_pos.le)) (sq_nonneg _)
    have hf1_ge : ∑ k ∈ ks.toFinset, (((n / k).primeCounting : ℝ) - ((k.primeFactors.sup id).primeCounting : ℝ)) ≤
        (f1Count n ks.toFinset : ℝ) := by
      unfold f1Count; push_cast
      exact Finset.sum_le_sum fun k _ => nat_sub_cast_ge _ _
    rw [Finset.sum_sub_distrib] at hf1_ge
    have hsum_pi : 0.9400 * ((n : ℝ) / Real.log n) *
        ((lb : ℝ) * ((lnk : ℝ) + logScale) / ((lnk : ℝ) ^ 2)) *
        ((S_i : ℝ) / harmScale) ≤ ∑ k ∈ ks.toFinset, ((n / k).primeCounting : ℝ) := by
      have hterm : ∀ k ∈ ks.toFinset,
          0.9400 * ((n : ℝ) / Real.log n) *
            ((lb : ℝ) * ((lnk : ℝ) + logScale) / ((lnk : ℝ) ^ 2)) *
            ((1 : ℝ) / k) ≤ ((n / k).primeCounting : ℝ) := by
        intro k hk
        obtain ⟨hk1, hk2, hk0, _, _⟩ := hmem k (List.mem_toFinset.mp hk)
        have hkR_pos : (0 : ℝ) < k := by exact_mod_cast hk0
        have hxk_lo : (101 : ℝ) ≤ (n : ℝ) / k := by
          rw [le_div_iff₀ hkR_pos]
          exact_mod_cast (show 101 * k ≤ n by
            exact (Nat.mul_le_mul_left 101 hk2).trans ((show 101 * khi ≤ Na by omega).trans hn1))
        have hpi := pi_lower_all hxk_lo
        rw [floor_nat_div_eq] at hpi
        have hnk_pos : (0 : ℝ) < (n : ℝ) / k := div_pos hn_pos hkR_pos
        have hlog_nk_pos : 0 < Real.log ((n : ℝ) / k) := Real.log_pos (by linarith)
        have hlog_nk_le : Real.log ((n : ℝ) / k) ≤ Real.log ((Nb : ℝ) / klo) := by
          apply Real.log_le_log hnk_pos
          exact div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast hn2) (by exact_mod_cast hklo) (by exact_mod_cast hk1)
        have hanti := log_div_log_div_antitone (c := (klo : ℝ)) (a := (n : ℝ)) (b := (Nb : ℝ))
          (by exact_mod_cast hklo) (by exact_mod_cast (show klo < n by nlinarith)) (by exact_mod_cast hn2)
        have hmono_k : Real.log n / Real.log ((n : ℝ) / klo) ≤ Real.log n / Real.log ((n : ℝ) / k) := by
          apply div_le_div_of_nonneg_left hlogn_pos.le hlog_nk_pos
          exact Real.log_le_log hnk_pos
            (div_le_div_of_nonneg_left hn_pos.le (by exact_mod_cast hklo) (by exact_mod_cast hk1))
        have hlog_nbklo_pos : 0 < Real.log ((Nb : ℝ) / klo) := lt_of_lt_of_le hlog_nk_pos hlog_nk_le
        have hrat1 : (lb : ℝ) / (lnk : ℝ) ≤ Real.log n / Real.log ((n : ℝ) / k) := by
          have h1 : (lb : ℝ) / (lnk : ℝ) = ((lb : ℝ) / logScale) / ((lnk : ℝ) / logScale) := by
            have hne1 := hS_pos.ne'; have hne2 := hlnkR_pos.ne'; field_simp
          have h2 : ((lb : ℝ) / logScale) / ((lnk : ℝ) / logScale) ≤
              Real.log Nb / Real.log ((Nb : ℝ) / klo) := by
            calc _ ≤ Real.log Nb / ((lnk : ℝ) / logScale) :=
                  div_le_div_of_nonneg_right hlb_lo' (div_pos hlnkR_pos hS_pos).le
              _ ≤ Real.log Nb / Real.log ((Nb : ℝ) / klo) :=
                  div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast (show 1 ≤ Nb by omega)))
                    hlog_nbklo_pos hlnk_hi
          exact h1.le.trans (h2.trans (hanti.trans hmono_k))
        have hrat2 : ((lnk : ℝ) + logScale) / (lnk : ℝ) ≤ 1 + 1 / Real.log ((n : ℝ) / k) := by
          have h1 : ((lnk : ℝ) + logScale) / (lnk : ℝ) = 1 + 1 / ((lnk : ℝ) / logScale) := by
            have hne1 := hlnkR_pos.ne'; have hne2 := hS_pos.ne'; field_simp
          rw [h1]
          exact add_le_add le_rfl (div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num) hlog_nk_pos (hlog_nk_le.trans hlnk_hi))
        have hmul_rat : (lb : ℝ) * ((lnk : ℝ) + logScale) / ((lnk : ℝ) ^ 2) ≤
            (Real.log n / Real.log ((n : ℝ) / k)) * (1 + 1 / Real.log ((n : ℝ) / k)) := by
          have heq : (lb : ℝ) * ((lnk : ℝ) + logScale) / ((lnk : ℝ) ^ 2) =
              ((lb : ℝ) / (lnk : ℝ)) * (((lnk : ℝ) + logScale) / (lnk : ℝ)) := by ring
          rw [heq]
          exact mul_le_mul hrat1 hrat2
            (div_nonneg (add_nonneg hlnkR_pos.le hS_pos.le) hlnkR_pos.le)
            (div_nonneg hlogn_pos.le hlog_nk_pos.le)
        have hrew : 0.9400 * ((n : ℝ) / Real.log n) *
            ((Real.log n / Real.log ((n : ℝ) / k)) * (1 + 1 / Real.log ((n : ℝ) / k))) * ((1 : ℝ) / k) =
            0.9400 * (((n : ℝ) / k) / Real.log ((n : ℝ) / k) + ((n : ℝ) / k) / (Real.log ((n : ℝ) / k)) ^ 2) := by
          have hne1 := hlogn_pos.ne'; have hne2 := hlog_nk_pos.ne'; have hne3 := hkR_pos.ne'
          field_simp
        calc _ ≤ 0.9400 * ((n : ℝ) / Real.log n) *
              ((Real.log n / Real.log ((n : ℝ) / k)) * (1 + 1 / Real.log ((n : ℝ) / k))) * ((1 : ℝ) / k) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hmul_rat (mul_nonneg (by norm_num) hdenom_pos.le))
                (div_nonneg (by norm_num) hkR_pos.le)
          _ = _ := hrew
          _ ≤ ((n / k).primeCounting : ℝ) := hpi
      calc _ ≤ 0.9400 * ((n : ℝ) / Real.log n) *
              ((lb : ℝ) * ((lnk : ℝ) + logScale) / ((lnk : ℝ) ^ 2)) *
              ∑ k ∈ ks.toFinset, (1 : ℝ) / k := by
            exact mul_le_mul_of_nonneg_left hharm (mul_nonneg (mul_nonneg (by norm_num) hdenom_pos.le) hfac_nn)
        _ = ∑ k ∈ ks.toFinset, (0.9400 * ((n : ℝ) / Real.log n) *
              ((lb : ℝ) * ((lnk : ℝ) + logScale) / ((lnk : ℝ) ^ 2)) *
              ((1 : ℝ) / k)) := by rw [Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum hterm
    apply (div_le_iff₀ hW_pos).mpr
    apply nat_sub_cast_le_of_le (mul_nonneg hrhs_nn hW_pos.le)
    have hmain_le : (((2 * 9400 * ratioScale * S_i * lb * (lnk + logScale)) /
          (10000 * harmScale * lnk * lnk) : Nat) : ℝ) ≤
        2 * 0.9400 * ((lb : ℝ) * ((lnk : ℝ) + logScale) / ((lnk : ℝ) ^ 2)) *
          ((S_i : ℝ) / harmScale) * ratioScale := by
      have hdiv := nat_div_cast_le (a := 2 * 9400 * ratioScale * S_i * lb * (lnk + logScale))
        (b := 10000 * harmScale * lnk * lnk)
        (Nat.mul_pos (Nat.mul_pos (by decide) hlnk_pos) hlnk_pos)
      have heq : ((2 * 9400 * ratioScale * S_i * lb * (lnk + logScale) : Nat) : ℝ) /
          ((10000 * harmScale * lnk * lnk : Nat) : ℝ) =
          2 * 0.9400 * ((lb : ℝ) * ((lnk : ℝ) + logScale) / ((lnk : ℝ) ^ 2)) *
            ((S_i : ℝ) / harmScale) * ratioScale := by
        have hne1 := hH_pos.ne'; have hne2 := hlnkR_pos.ne'
        push_cast; field_simp; ring
      linarith
    have herr_ge : 2 * (E_i : ℝ) / ((n : ℝ) / Real.log n) * ratioScale ≤
        ((ceilDiv (2 * ratioScale * E_i * la) (logScale * Na) : Nat) : ℝ) := by
      have hceil := ceilDiv_cast_ge (a := 2 * ratioScale * E_i * la)
        (b := logScale * Na) (Nat.mul_pos (by decide) (by omega))
      have hanti := log_div_self_antitone (a := (Na : ℝ)) (b := (n : ℝ))
        (by exact_mod_cast (show 3 ≤ Na by omega)) (by exact_mod_cast hn1)
      have h1 : 2 * (E_i : ℝ) / ((n : ℝ) / Real.log n) * ratioScale =
          2 * (ratioScale : ℝ) * E_i * (Real.log n / n) := by field_simp
      have h2 : 2 * (ratioScale : ℝ) * E_i * (Real.log n / n) ≤
          2 * (ratioScale : ℝ) * E_i * ((la : ℝ) / logScale / Na) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (by norm_num) hW_pos.le) (Nat.cast_nonneg _))
        exact hanti.trans (div_le_div_of_nonneg_right hla_hi' (Nat.cast_nonneg _))
      have h3 : 2 * (ratioScale : ℝ) * E_i * ((la : ℝ) / logScale / Na) =
          ((2 * ratioScale * E_i * la : Nat) : ℝ) / ((logScale * Na : Nat) : ℝ) := by
        have hne1 := hS_pos.ne'
        have hne2 : (Na : ℝ) ≠ 0 := (by exact_mod_cast (show 0 < Na by omega) : (0 : ℝ) < Na).ne'
        push_cast; field_simp
      linarith
    have hdiv_all : 2 * 0.9400 * ((lb : ℝ) * ((lnk : ℝ) + logScale) / ((lnk : ℝ) ^ 2)) *
        ((S_i : ℝ) / harmScale) - 2 * (E_i : ℝ) / ((n : ℝ) / Real.log n) ≤
        2 * (f1Count n ks.toFinset : ℝ) / ((n : ℝ) / Real.log n) := by
      have h1 : 2 * (0.9400 * ((n : ℝ) / Real.log n) *
          ((lb : ℝ) * ((lnk : ℝ) + logScale) / ((lnk : ℝ) ^ 2)) *
          ((S_i : ℝ) / harmScale) - E_i) ≤ 2 * (f1Count n ks.toFinset : ℝ) := by linarith
      have h2 := div_le_div_of_nonneg_right h1 hdenom_pos.le
      have heq : 2 * (0.9400 * ((n : ℝ) / Real.log n) *
          ((lb : ℝ) * ((lnk : ℝ) + logScale) / ((lnk : ℝ) ^ 2)) *
          ((S_i : ℝ) / harmScale) - E_i) / ((n : ℝ) / Real.log n) =
          2 * 0.9400 * ((lb : ℝ) * ((lnk : ℝ) + logScale) / ((lnk : ℝ) ^ 2)) *
            ((S_i : ℝ) / harmScale) - 2 * (E_i : ℝ) / ((n : ℝ) / Real.log n) := by
        have hne1 := hn_pos.ne'; have hne2 := hlogn_pos.ne'
        field_simp
      linarith
    have hmul_all := mul_le_mul_of_nonneg_right hdiv_all hW_pos.le
    rw [sub_mul] at hmul_all
    linarith

private lemma g4PiUHi_sound {U : Nat} (hU : 1 ≤ U) : (U.primeCounting : ℝ) ≤ (g4PiUHi U : ℝ) := by
  unfold g4PiUHi
  split_ifs with hle
  · exact_mod_cast le_piHiTblFast hle
  · push Not at hle
    have h10M : (10 ^ 7 : ℝ) ≤ U := by
      have : (10000000 : ℝ) ≤ U := by exact_mod_cast (show 10000000 ≤ U by omega)
      norm_num; linarith
    have hpi := pi_upper_10M_full h10M
    rw [Nat.floor_natCast] at hpi
    have hlu_lo := (logRatBounds_correct (a := U) (b := 1) le_rfl hU).1
    simp only [Nat.cast_one, div_one] at hlu_lo
    have hlu_pos : 0 < logNatLo U := logNatLo_pos (by omega)
    have hS_pos : (0 : ℝ) < logScale := by norm_num [logScale]
    have hluR_pos : (0 : ℝ) < (logNatLo U : ℝ) / logScale := by positivity
    have h1 : (U : ℝ) / Real.log U ≤ (U : ℝ) / ((logNatLo U : ℝ) / logScale) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg U) hluR_pos hlu_lo
    have h2 : (U : ℝ) / (Real.log U) ^ 2 ≤ (U : ℝ) / ((logNatLo U : ℝ) / logScale) ^ 2 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg U) (by positivity) (pow_le_pow_left₀ hluR_pos.le hlu_lo 2)
    have h3 : 3 * (U : ℝ) / (Real.log U) ^ 3 ≤ 3 * (U : ℝ) / ((logNatLo U : ℝ) / logScale) ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hluR_pos.le hlu_lo 3)
    have hceil := ceilDiv_cast_ge
      (a := 10562 * U * logScale * (logNatLo U * logNatLo U + logNatLo U * logScale + 3 * logScale * logScale))
      (b := 10000 * logNatLo U * logNatLo U * logNatLo U) (by positivity)
    have halg : 1.0562 * ((U : ℝ) / ((logNatLo U : ℝ) / logScale) +
        (U : ℝ) / ((logNatLo U : ℝ) / logScale) ^ 2 + 3 * (U : ℝ) / ((logNatLo U : ℝ) / logScale) ^ 3) =
        ((10562 * U * logScale * (logNatLo U * logNatLo U + logNatLo U * logScale + 3 * logScale * logScale) : Nat) : ℝ) /
          ((10000 * logNatLo U * logNatLo U * logNatLo U : Nat) : ℝ) := by
      have hne1 : (logNatLo U : ℝ) ≠ 0 := (by exact_mod_cast hlu_pos : (0 : ℝ) < logNatLo U).ne'
      have hne2 : (logScale : ℝ) ≠ 0 := hS_pos.ne'
      push_cast; field_simp; ring
    linarith

private lemma g4HpLo_sound {L piL U : Nat} (hL : 100 ≤ L) (hLU : L < U) (hpiL : piL = L.primeCounting) :
    (g4HpLo L piL U : ℝ) / ratioScale ≤ ∑ p ∈ (Ioc L U).filter Nat.Prime, (1 : ℝ) / p := by
  have hW_pos : (0 : ℝ) < ratioScale := by norm_num [ratioScale]
  have hS_pos : (0 : ℝ) < logScale := by norm_num [logScale]
  have hsum_nn : 0 ≤ ∑ p ∈ (Ioc L U).filter Nat.Prime, (1 : ℝ) / p := Finset.sum_nonneg fun _ _ => by positivity
  unfold g4HpLo
  dsimp only
  split_ifs with hle
  · rw [Nat.cast_zero, zero_div]; exact hsum_nn
  · push Not at hle
    have habel := sum_inv_primes_lower (fun m hm => pi_lower_nat hm) hL hLU
    have hpiU := pi_lower_nat (by omega : 101 ≤ U)
    have hU_pos : (0 : ℝ) < U := by exact_mod_cast (show 0 < U by omega)
    have hpiU_div : 0.9400 * (1 / Real.log U + 1 / (Real.log U) ^ 2) ≤ (U.primeCounting : ℝ) / U := by
      have h1 := div_le_div_of_nonneg_right hpiU hU_pos.le
      have heq : 0.9400 * ((U : ℝ) / Real.log U + (U : ℝ) / (Real.log U) ^ 2) / U =
          0.9400 * (1 / Real.log U + 1 / (Real.log U) ^ 2) := by field_simp
      linarith
    obtain ⟨hlu_lo, hlu_hi⟩ := logRatBounds_correct (a := U) (b := 1) le_rfl (by omega)
    simp only [Nat.cast_one, div_one] at hlu_lo hlu_hi
    have hlL1_hi := (logRatBounds_correct (a := L + 1) (b := 1) le_rfl (by omega)).2
    simp only [Nat.cast_one, div_one] at hlL1_hi
    have hlu_pos : 0 < logNatLo U := logNatLo_pos (by omega)
    have hlu_hi_pos : 0 < logNatHi U := by
      have h1 : (0 : ℝ) < Real.log U := Real.log_pos (by exact_mod_cast (show 1 < U by omega))
      have h2 : (0 : ℝ) < (logNatHi U : ℝ) / logScale := lt_of_lt_of_le h1 hlu_hi
      exact_mod_cast ((div_pos_iff_of_pos_right hS_pos).mp h2)
    have hlL1_pos : 0 < logNatHi (L + 1) := by
      have h1 : (0 : ℝ) < Real.log ((L + 1 : Nat) : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L + 1 by omega))
      have h2 : (0 : ℝ) < (logNatHi (L + 1) : ℝ) / logScale := lt_of_lt_of_le h1 hlL1_hi
      exact_mod_cast ((div_pos_iff_of_pos_right hS_pos).mp h2)
    have hll_lo := (logRatBounds_correct (a := logNatLo U) (b := logNatHi (L + 1)) hlL1_pos (by omega)).1
    have hlu_lo' : (logNatLo U : ℝ) / logScale ≤ Real.log U := hlu_lo
    have hlu_hi' : Real.log U ≤ (logNatHi U : ℝ) / logScale := hlu_hi
    have hlL1_hi' : Real.log ((L + 1 : Nat) : ℝ) ≤ (logNatHi (L + 1) : ℝ) / logScale := hlL1_hi
    clear hlu_lo hlu_hi hlL1_hi
    generalize h1eq : logNatLo U = lu_lo at hlu_lo' hlu_pos hll_lo hle ⊢
    generalize h2eq : logNatHi U = lu_hi at hlu_hi' hlu_hi_pos ⊢
    generalize h3eq : logNatHi (L + 1) = lL1_hi at hlL1_hi' hlL1_pos hll_lo hle ⊢
    generalize h4eq : logRatLo lu_lo lL1_hi = llog_lo at hll_lo ⊢
    clear h1eq h2eq h3eq h4eq
    have hluR_pos : (0 : ℝ) < lu_lo := Nat.cast_pos.mpr hlu_pos
    have hluHiR_pos : (0 : ℝ) < lu_hi := Nat.cast_pos.mpr hlu_hi_pos
    have hlL1R_pos : (0 : ℝ) < lL1_hi := Nat.cast_pos.mpr hlL1_pos
    have hlog_log_ge : (llog_lo : ℝ) / logScale ≤
        Real.log (Real.log U / Real.log ((L + 1 : Nat) : ℝ)) := by
      have hratio : (lu_lo : ℝ) / (lL1_hi : ℝ) ≤ Real.log U / Real.log ((L + 1 : Nat) : ℝ) := by
        have h1 : (lu_lo : ℝ) / (lL1_hi : ℝ) =
            ((lu_lo : ℝ) / logScale) / ((lL1_hi : ℝ) / logScale) := by
          have hne1 := hS_pos.ne'; have hne2 := hlL1R_pos.ne'; field_simp
        rw [h1]
        calc _ ≤ Real.log U / ((lL1_hi : ℝ) / logScale) :=
              div_le_div_of_nonneg_right hlu_lo' (div_pos hlL1R_pos hS_pos).le
          _ ≤ Real.log U / Real.log ((L + 1 : Nat) : ℝ) :=
              div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast (show 1 ≤ U by omega)))
                (Real.log_pos (by exact_mod_cast (show 1 < L + 1 by omega))) hlL1_hi'
      exact hll_lo.trans (Real.log_le_log (div_pos hluR_pos hlL1R_pos) hratio)
    have htu : (((9400 * ratioScale * logScale * (lu_hi + logScale)) /
          (10000 * lu_hi * lu_hi) : Nat) : ℝ) / ratioScale ≤
        0.9400 * (1 / Real.log U + 1 / (Real.log U) ^ 2) := by
      have hdiv := nat_div_cast_le (a := 9400 * ratioScale * logScale * (lu_hi + logScale))
        (b := 10000 * lu_hi * lu_hi) (Nat.mul_pos (Nat.mul_pos (by decide) hlu_hi_pos) hlu_hi_pos)
      have h1 : (((9400 * ratioScale * logScale * (lu_hi + logScale) : Nat) : ℝ) /
          ((10000 * lu_hi * lu_hi : Nat) : ℝ)) / ratioScale =
          0.9400 * (1 / ((lu_hi : ℝ) / logScale) + 1 / ((lu_hi : ℝ) / logScale) ^ 2) := by
        have hne1 := hluHiR_pos.ne'
        have hne2 := hS_pos.ne'
        have hne3 := hW_pos.ne'
        push_cast; field_simp; ring
      have hlogU_pos : 0 < Real.log U := Real.log_pos (by exact_mod_cast (show 1 < U by omega))
      have h2 : 1 / ((lu_hi : ℝ) / logScale) ≤ 1 / Real.log U :=
        div_le_div_of_nonneg_left (by norm_num) hlogU_pos hlu_hi'
      have h3 : 1 / ((lu_hi : ℝ) / logScale) ^ 2 ≤ 1 / (Real.log U) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hlogU_pos) (pow_le_pow_left₀ hlogU_pos.le hlu_hi' 2)
      have hdiv' := div_le_div_of_nonneg_right hdiv hW_pos.le
      linarith
    have htll : (((9400 * ratioScale * llog_lo) /
          (10000 * logScale) : Nat) : ℝ) / ratioScale ≤
        0.9400 * Real.log (Real.log U / Real.log ((L + 1 : Nat) : ℝ)) := by
      have hdiv := nat_div_cast_le (a := 9400 * ratioScale * llog_lo)
        (b := 10000 * logScale) (by decide)
      have h1 : (((9400 * ratioScale * llog_lo : Nat) : ℝ) /
          ((10000 * logScale : Nat) : ℝ)) / ratioScale =
          0.9400 * ((llog_lo : ℝ) / logScale) := by
        have hne2 := hS_pos.ne'
        have hne3 := hW_pos.ne'
        push_cast; field_simp; ring
      have hdiv' := div_le_div_of_nonneg_right hdiv hW_pos.le
      linarith
    have htL : (L.primeCounting : ℝ) / L ≤ ((ceilDiv (ratioScale * piL) L : Nat) : ℝ) / ratioScale := by
      rw [← hpiL]
      have hceil := ceilDiv_cast_ge (a := ratioScale * piL) (b := L) (by omega)
      have h1 : (piL : ℝ) / L = ((ratioScale * piL : Nat) : ℝ) / L / ratioScale := by
        have hne3 := hW_pos.ne'
        push_cast; field_simp
      rw [h1]
      exact div_le_div_of_nonneg_right hceil hW_pos.le
    apply (div_le_iff₀ hW_pos).mpr
    apply nat_sub_cast_le_of_le (mul_nonneg hsum_nn hW_pos.le)
    push_cast
    have hsum' : ((9400 * ratioScale * logScale * (lu_hi + logScale)) / (10000 * lu_hi * lu_hi) : Nat) +
        ((9400 * ratioScale * llog_lo) / (10000 * logScale) : Nat) -
        ((ceilDiv (ratioScale * piL) L : Nat) : ℝ) ≤
        (∑ p ∈ (Ioc L U).filter Nat.Prime, (1 : ℝ) / p) * ratioScale := by
      have hcomb : ((9400 * ratioScale * logScale * (lu_hi + logScale)) / (10000 * lu_hi * lu_hi) : Nat) / (ratioScale : ℝ) +
          ((9400 * ratioScale * llog_lo) / (10000 * logScale) : Nat) / (ratioScale : ℝ) -
          ((ceilDiv (ratioScale * piL) L : Nat) : ℝ) / ratioScale ≤
          ∑ p ∈ (Ioc L U).filter Nat.Prime, (1 : ℝ) / p := by linarith
      have hmul := mul_le_mul_of_nonneg_right hcomb hW_pos.le
      have heq : (((9400 * ratioScale * logScale * (lu_hi + logScale)) / (10000 * lu_hi * lu_hi) : Nat) / (ratioScale : ℝ) +
          ((9400 * ratioScale * llog_lo) / (10000 * logScale) : Nat) / (ratioScale : ℝ) -
          ((ceilDiv (ratioScale * piL) L : Nat) : ℝ) / ratioScale) * ratioScale =
          ((9400 * ratioScale * logScale * (lu_hi + logScale)) / (10000 * lu_hi * lu_hi) : Nat) +
          ((9400 * ratioScale * llog_lo) / (10000 * logScale) : Nat) -
          ((ceilDiv (ratioScale * piL) L : Nat) : ℝ) := by
        have hne3 := hW_pos.ne'
        field_simp
      linarith
    exact hsum'

private lemma g4Group_valid_props {mlo mhi cnt S4 L piL : Nat} {ms : List Nat}
    (hchk : checkG4Group mlo mhi cnt S4 L piL ms = true) :
    0 < mlo ∧ mhi ≤ 10000 ∧ 100 ≤ L ∧ L ≤ 8192 ∧ piL = L.primeCounting ∧ ms.Nodup ∧
    ms.toFinset.card = cnt ∧
    (∀ m ∈ ms, mlo ≤ m ∧ m ≤ mhi ∧ 0 < m ∧ 4 * m.divisors.card ∣ m ∧
      m.primeFactors.sup id ≤ L ∧ 200000 / m ≤ L) ∧
    (S4 : ℝ) / harmScale ≤ ∑ m ∈ ms.toFinset, (1 : ℝ) / m := by
  unfold checkG4Group at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨hmlo, hmhi, hL100, hL8k, hpiL, hlen⟩, hch⟩, hall⟩, hS4⟩ := hchk
  have hnd : ms.Nodup := nodup_of_isStrictSorted hch
  have hpiL' : piL = L.primeCounting := by rw [hpiL, exactPiSmall_correct hL8k]
  have hcard : ms.toFinset.card = cnt := by rw [List.toFinset_card_of_nodup hnd, hlen]
  have hmem : ∀ m ∈ ms, mlo ≤ m ∧ m ≤ mhi ∧ 0 < m ∧ 4 * m.divisors.card ∣ m ∧
      m.primeFactors.sup id ≤ L ∧ 200000 / m ≤ L := by
    intro m hm
    have h1 := decide_eq_true_eq.mp (List.all_eq_true.mp hall m hm)
    have hm0 : 0 < m := by omega
    have hspec := fastTauTop_spec primesLe100_prime' primesLe100_nodup' primesLe100_cov'
      hm0 (by omega : m < 2 ^ 14) (by omega : m < 101 * 101)
    rw [hspec.1, hspec.2] at h1
    exact ⟨h1.1, h1.2.1, hm0, Nat.dvd_of_mod_eq_zero h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
  refine ⟨hmlo, hmhi, hL100, hL8k, hpiL', hnd, hcard, hmem, ?_⟩
  rw [← hS4]
  exact list_harmonic_le hnd (fun m hm => (hmem m hm).2.2.1)

private lemma sum_pi_primes_le_sq (L U : Nat) :
    ∑ p ∈ (Ioc L U).filter Nat.Prime, (p.primeCounting : ℝ) ≤ (U.primeCounting : ℝ) ^ 2 := by
  have hsub : (Ioc L U).filter Nat.Prime ⊆ Nat.primesLE U := by
    intro p hp
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Ioc.mp hpI).2, hpp⟩
  have hcard : ((Ioc L U).filter Nat.Prime).card ≤ U.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_le_card hsub
  calc ∑ p ∈ (Ioc L U).filter Nat.Prime, (p.primeCounting : ℝ)
      ≤ ∑ _p ∈ (Ioc L U).filter Nat.Prime, (U.primeCounting : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        exact_mod_cast Nat.monotone_primeCounting (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    _ = (((Ioc L U).filter Nat.Prime).card : ℝ) * (U.primeCounting : ℝ) := by simp
    _ ≤ (U.primeCounting : ℝ) * (U.primeCounting : ℝ) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
    _ = (U.primeCounting : ℝ) ^ 2 := by ring

private lemma g4GroupTerm_sound {Na Nb n mlo mhi cnt S4 L piL : Nat} {ms : List Nat}
    (hchk : checkG4Group mlo mhi cnt S4 L piL ms = true)
    (hNa : 10000000 ≤ Na) (hn1 : Na ≤ n) (hn2 : n ≤ Nb) :
    (g4GroupTerm Na Nb mlo mhi cnt S4 L piL : ℝ) / ratioScale ≤
      2 * (f2Count n ms.toFinset L (Nat.sqrt (Na / (20 * mhi))) : ℝ) / ((n : ℝ) / Real.log n) := by
  have hW_pos : (0 : ℝ) < ratioScale := by norm_num [ratioScale]
  have hS_pos : (0 : ℝ) < logScale := by norm_num [logScale]
  have hH_pos : (0 : ℝ) < harmScale := by norm_num [harmScale]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hdenom_pos : 0 < (n : ℝ) / Real.log n := div_pos hn_pos hlogn_pos
  have hrhs_nn : 0 ≤ 2 * (f2Count n ms.toFinset L (Nat.sqrt (Na / (20 * mhi))) : ℝ) / ((n : ℝ) / Real.log n) := by
    positivity
  unfold g4GroupTerm
  dsimp only
  set U := Nat.sqrt (Na / (20 * mhi))
  split_ifs with hskip hHp0
  · simp; exact hrhs_nn
  · simp; exact hrhs_nn
  · push Not at hskip
    obtain ⟨hLU, h101U⟩ := hskip
    obtain ⟨hmlo, hmhi, hL100, _, hpiL, _, hcard, hmem, hharm⟩ := g4Group_valid_props hchk
    by_cases hme : ms = []
    · subst hme
      have : S4 = 0 := by
        unfold checkG4Group at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.map_nil, List.sum_nil] at hchk
        exact hchk.2.symm
      simp [this]; exact hrhs_nn
    obtain ⟨m0, hm0⟩ := List.exists_mem_of_ne_nil ms hme
    have hmlo_le_mhi : mlo ≤ mhi := (hmem m0 hm0).1.trans (hmem m0 hm0).2.1
    have hlb_lo := (logRatBounds_correct (a := Nb) (b := 1) le_rfl (by omega)).1
    simp only [Nat.cast_one, div_one] at hlb_lo
    have hla_hi := (logRatBounds_correct (a := Na) (b := 1) le_rfl (by omega)).2
    simp only [Nat.cast_one, div_one] at hla_hi
    have hmloL_pos : 1 ≤ mlo * L := by nlinarith
    have hmloL_lt_Nb : mlo * L < Nb := by nlinarith
    have hlnmp_hi := (logRatBounds_correct (a := Nb) (b := mlo * L) hmloL_pos hmloL_lt_Nb.le).2
    have hlnmp_pos : 0 < logRatHi Nb (mlo * L) := by
      have h1 : (0 : ℝ) < Real.log ((Nb : ℝ) / ((mlo * L : Nat) : ℝ)) :=
        Real.log_pos ((one_lt_div (by exact_mod_cast hmloL_pos)).mpr (by exact_mod_cast hmloL_lt_Nb))
      have h2 : (0 : ℝ) < (logRatHi Nb (mlo * L) : ℝ) / logScale := lt_of_lt_of_le h1 hlnmp_hi
      exact_mod_cast ((div_pos_iff_of_pos_right hS_pos).mp h2)
    have hHp := g4HpLo_sound hL100 hLU hpiL
    have hpiU_le := g4PiUHi_sound (by omega : 1 ≤ U)
    have hlb_lo' : (logNatLo Nb : ℝ) / logScale ≤ Real.log Nb := hlb_lo
    have hla_hi' : Real.log Na ≤ (logNatHi Na : ℝ) / logScale := hla_hi
    clear hlb_lo hla_hi
    generalize hlb_eq : logNatLo Nb = lb at hlb_lo' ⊢
    generalize hla_eq : logNatHi Na = la at hla_hi' ⊢
    generalize hlnmp_eq : logRatHi Nb (mlo * L) = lnmp at hlnmp_hi hlnmp_pos ⊢
    generalize hHp_eq : g4HpLo L piL U = Hp at hHp hHp0 ⊢
    generalize hpiU_eq : g4PiUHi U = piU at hpiU_le ⊢
    clear hlb_eq hla_eq hlnmp_eq hHp_eq hpiU_eq
    have hlnmpR_pos : (0 : ℝ) < lnmp := Nat.cast_pos.mpr hlnmp_pos
    have hfac_nn : (0 : ℝ) ≤ (lb : ℝ) * ((lnmp : ℝ) + logScale) / ((lnmp : ℝ) ^ 2) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hlnmpR_pos.le hS_pos.le)) (sq_nonneg _)
    -- Lower bound f2Count
    have hf2_ge : (∑ m ∈ ms.toFinset, ∑ p ∈ (Ioc L U).filter Nat.Prime, ((n / (m * p)).primeCounting : ℝ)) -
        (cnt : ℝ) * (piU : ℝ) ^ 2 ≤ (f2Count n ms.toFinset L U : ℝ) := by
      have h1 : ∑ m ∈ ms.toFinset, ∑ p ∈ (Ioc L U).filter Nat.Prime,
          (((n / (m * p)).primeCounting : ℝ) - (p.primeCounting : ℝ)) ≤ (f2Count n ms.toFinset L U : ℝ) := by
        unfold f2Count; push_cast
        exact Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun p _ => nat_sub_cast_ge _ _
      simp_rw [Finset.sum_sub_distrib] at h1
      have hsub : ∑ m ∈ ms.toFinset, ∑ p ∈ (Ioc L U).filter Nat.Prime, (p.primeCounting : ℝ) ≤
          (cnt : ℝ) * (piU : ℝ) ^ 2 := by
        calc ∑ m ∈ ms.toFinset, ∑ p ∈ (Ioc L U).filter Nat.Prime, (p.primeCounting : ℝ)
            ≤ ∑ _m ∈ ms.toFinset, (piU : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun _ _ => ?_
              exact (sum_pi_primes_le_sq L U).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hpiU_le 2)
          _ = (ms.toFinset.card : ℝ) * (piU : ℝ) ^ 2 := by simp
          _ = (cnt : ℝ) * (piU : ℝ) ^ 2 := by rw [hcard]
      linarith
    -- Lower bound the double sum of π(n/(mp))
    have hdouble : 0.9400 * ((n : ℝ) / Real.log n) *
        ((lb : ℝ) * ((lnmp : ℝ) + logScale) / ((lnmp : ℝ) ^ 2)) *
        ((S4 : ℝ) / harmScale) * ((Hp : ℝ) / ratioScale) ≤
        ∑ m ∈ ms.toFinset, ∑ p ∈ (Ioc L U).filter Nat.Prime, ((n / (m * p)).primeCounting : ℝ) := by
      have hterm : ∀ m ∈ ms.toFinset, ∀ p ∈ (Ioc L U).filter Nat.Prime,
          0.9400 * ((n : ℝ) / Real.log n) *
            ((lb : ℝ) * ((lnmp : ℝ) + logScale) / ((lnmp : ℝ) ^ 2)) *
            ((1 : ℝ) / m) * ((1 : ℝ) / p) ≤ ((n / (m * p)).primeCounting : ℝ) := by
        intro m hm p hp
        obtain ⟨hm1, hm2, hmpos, _, _, _⟩ := hmem m (List.mem_toFinset.mp hm)
        obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpL, hpU⟩ := Finset.mem_Ioc.mp hpI
        have hmp_pos : 0 < m * p := Nat.mul_pos hmpos hpp.pos
        have hmp_le : m * p ≤ mhi * U := Nat.mul_le_mul hm2 hpU
        have hmp_ge : mlo * L ≤ m * p := Nat.mul_le_mul hm1 hpL.le
        have hmpR_pos : (0 : ℝ) < ((m * p : Nat) : ℝ) := Nat.cast_pos.mpr hmp_pos
        have hxmp : (101 : ℝ) ≤ (n : ℝ) / ((m * p : Nat) : ℝ) := by
          rw [le_div_iff₀ hmpR_pos]
          exact_mod_cast (show 101 * (m * p) ≤ n by
            have h1 : 101 * (m * p) ≤ 101 * (mhi * U) := Nat.mul_le_mul_left 101 hmp_le
            have h2 : 101 * (mhi * U) = 101 * mhi * U := by ring
            omega)
        have hpi := pi_lower_all hxmp
        rw [floor_nat_div_eq] at hpi
        have hnmp_pos : (0 : ℝ) < (n : ℝ) / ((m * p : Nat) : ℝ) := div_pos hn_pos hmpR_pos
        have hlog_nmp_pos : 0 < Real.log ((n : ℝ) / ((m * p : Nat) : ℝ)) := Real.log_pos (by linarith)
        have hlog_le : Real.log ((n : ℝ) / ((m * p : Nat) : ℝ)) ≤ Real.log ((Nb : ℝ) / ((mlo * L : Nat) : ℝ)) := by
          apply Real.log_le_log hnmp_pos
          exact div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast hn2) (by exact_mod_cast hmloL_pos) (by exact_mod_cast hmp_ge)
        have hanti := log_div_log_div_antitone (c := ((mlo * L : Nat) : ℝ)) (a := (n : ℝ)) (b := (Nb : ℝ))
          (by exact_mod_cast hmloL_pos) (by exact_mod_cast (show mlo * L < n by
            have hlt1 : mlo * L < mhi * U := Nat.mul_lt_mul_of_le_of_lt hmlo_le_mhi hLU (by omega)
            have hle2 : mhi * U ≤ 101 * mhi * U := Nat.mul_le_mul_right U (Nat.le_mul_of_pos_left mhi (by decide))
            exact lt_of_lt_of_le hlt1 (hle2.trans (h101U.trans hn1)))) (by exact_mod_cast hn2)
        have hmono_mp : Real.log n / Real.log ((n : ℝ) / ((mlo * L : Nat) : ℝ)) ≤
            Real.log n / Real.log ((n : ℝ) / ((m * p : Nat) : ℝ)) := by
          apply div_le_div_of_nonneg_left hlogn_pos.le hlog_nmp_pos
          exact Real.log_le_log hnmp_pos
            (div_le_div_of_nonneg_left hn_pos.le (by exact_mod_cast hmloL_pos) (by exact_mod_cast hmp_ge))
        have hlog_nb_pos : 0 < Real.log ((Nb : ℝ) / ((mlo * L : Nat) : ℝ)) := lt_of_lt_of_le hlog_nmp_pos hlog_le
        have hrat1 : (lb : ℝ) / (lnmp : ℝ) ≤ Real.log n / Real.log ((n : ℝ) / ((m * p : Nat) : ℝ)) := by
          have h1 : (lb : ℝ) / (lnmp : ℝ) = ((lb : ℝ) / logScale) / ((lnmp : ℝ) / logScale) := by
            have hne1 := hS_pos.ne'; have hne2 := hlnmpR_pos.ne'; field_simp
          have h2 : ((lb : ℝ) / logScale) / ((lnmp : ℝ) / logScale) ≤
              Real.log Nb / Real.log ((Nb : ℝ) / ((mlo * L : Nat) : ℝ)) := by
            calc _ ≤ Real.log Nb / ((lnmp : ℝ) / logScale) :=
                  div_le_div_of_nonneg_right hlb_lo' (div_pos hlnmpR_pos hS_pos).le
              _ ≤ _ := div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast (show 1 ≤ Nb by omega)))
                  hlog_nb_pos hlnmp_hi
          exact h1.le.trans (h2.trans (hanti.trans hmono_mp))
        have hrat2 : ((lnmp : ℝ) + logScale) / (lnmp : ℝ) ≤ 1 + 1 / Real.log ((n : ℝ) / ((m * p : Nat) : ℝ)) := by
          have h1 : ((lnmp : ℝ) + logScale) / (lnmp : ℝ) = 1 + 1 / ((lnmp : ℝ) / logScale) := by
            have hne1 := hlnmpR_pos.ne'; have hne2 := hS_pos.ne'; field_simp
          rw [h1]
          exact add_le_add le_rfl (div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num) hlog_nmp_pos (hlog_le.trans hlnmp_hi))
        have hmul_rat : (lb : ℝ) * ((lnmp : ℝ) + logScale) / ((lnmp : ℝ) ^ 2) ≤
            (Real.log n / Real.log ((n : ℝ) / ((m * p : Nat) : ℝ))) * (1 + 1 / Real.log ((n : ℝ) / ((m * p : Nat) : ℝ))) := by
          have heq : (lb : ℝ) * ((lnmp : ℝ) + logScale) / ((lnmp : ℝ) ^ 2) =
              ((lb : ℝ) / (lnmp : ℝ)) * (((lnmp : ℝ) + logScale) / (lnmp : ℝ)) := by ring
          rw [heq]
          exact mul_le_mul hrat1 hrat2
            (div_nonneg (add_nonneg hlnmpR_pos.le hS_pos.le) hlnmpR_pos.le)
            (div_nonneg hlogn_pos.le hlog_nmp_pos.le)
        have hrew : 0.9400 * ((n : ℝ) / Real.log n) *
            ((Real.log n / Real.log ((n : ℝ) / ((m * p : Nat) : ℝ))) *
              (1 + 1 / Real.log ((n : ℝ) / ((m * p : Nat) : ℝ)))) * ((1 : ℝ) / m) * ((1 : ℝ) / p) =
            0.9400 * (((n : ℝ) / ((m * p : Nat) : ℝ)) / Real.log ((n : ℝ) / ((m * p : Nat) : ℝ)) +
              ((n : ℝ) / ((m * p : Nat) : ℝ)) / (Real.log ((n : ℝ) / ((m * p : Nat) : ℝ))) ^ 2) := by
          have hmR : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hmpos).ne'
          have hpR : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hpp.pos).ne'
          have hln : Real.log n ≠ 0 := hlogn_pos.ne'
          have hlmp : Real.log ((n : ℝ) / ((m * p : Nat) : ℝ)) ≠ 0 := hlog_nmp_pos.ne'
          rw [Nat.cast_mul] at hlmp ⊢
          field_simp
        have hmR_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hmpos
        have hpR_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpp.pos
        calc _ ≤ 0.9400 * ((n : ℝ) / Real.log n) *
              ((Real.log n / Real.log ((n : ℝ) / ((m * p : Nat) : ℝ))) *
                (1 + 1 / Real.log ((n : ℝ) / ((m * p : Nat) : ℝ)))) * ((1 : ℝ) / m) * ((1 : ℝ) / p) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hmul_rat (mul_nonneg (by norm_num) hdenom_pos.le))
                  (div_nonneg (by norm_num) hmR_pos.le))
                (div_nonneg (by norm_num) hpR_pos.le)
          _ = _ := hrew
          _ ≤ ((n / (m * p)).primeCounting : ℝ) := hpi
      have hC_nn : 0 ≤ 0.9400 * ((n : ℝ) / Real.log n) *
          ((lb : ℝ) * ((lnmp : ℝ) + logScale) / ((lnmp : ℝ) ^ 2)) :=
        mul_nonneg (mul_nonneg (by norm_num) hdenom_pos.le) hfac_nn
      calc _ ≤ 0.9400 * ((n : ℝ) / Real.log n) *
              ((lb : ℝ) * ((lnmp : ℝ) + logScale) / ((lnmp : ℝ) ^ 2)) *
              (∑ m ∈ ms.toFinset, (1 : ℝ) / m) * (∑ p ∈ (Ioc L U).filter Nat.Prime, (1 : ℝ) / p) := by
            have h1 := mul_le_mul hharm hHp (div_nonneg (Nat.cast_nonneg _) hW_pos.le)
              (Finset.sum_nonneg fun _ _ => div_nonneg (by norm_num) (Nat.cast_nonneg _))
            have h2 := mul_le_mul_of_nonneg_left h1 hC_nn
            simpa only [mul_assoc] using h2
        _ = ∑ m ∈ ms.toFinset, ∑ p ∈ (Ioc L U).filter Nat.Prime,
              (0.9400 * ((n : ℝ) / Real.log n) *
                ((lb : ℝ) * ((lnmp : ℝ) + logScale) / ((lnmp : ℝ) ^ 2)) *
                ((1 : ℝ) / m) * ((1 : ℝ) / p)) := by
            rw [show 0.9400 * ((n : ℝ) / Real.log n) *
                  ((lb : ℝ) * ((lnmp : ℝ) + logScale) / ((lnmp : ℝ) ^ 2)) *
                  (∑ m ∈ ms.toFinset, (1 : ℝ) / m) =
                ∑ m ∈ ms.toFinset, (0.9400 * ((n : ℝ) / Real.log n) *
                  ((lb : ℝ) * ((lnmp : ℝ) + logScale) / ((lnmp : ℝ) ^ 2)) * ((1 : ℝ) / m)) by
              rw [Finset.mul_sum]]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun p hp => hterm m hm p hp
    -- Combine main2 and err2
    apply (div_le_iff₀ hW_pos).mpr
    apply nat_sub_cast_le_of_le (mul_nonneg hrhs_nn hW_pos.le)
    have hmain2 : (((2 * 9400 * S4 * Hp * lb * (lnmp + logScale)) /
          (10000 * harmScale * lnmp * lnmp) : Nat) : ℝ) ≤
        2 * 0.9400 * ((lb : ℝ) * ((lnmp : ℝ) + logScale) / ((lnmp : ℝ) ^ 2)) *
          ((S4 : ℝ) / harmScale) * ((Hp : ℝ) / ratioScale) * ratioScale := by
      have hdiv := nat_div_cast_le
        (a := 2 * 9400 * S4 * Hp * lb * (lnmp + logScale))
        (b := 10000 * harmScale * lnmp * lnmp)
        (Nat.mul_pos (Nat.mul_pos (by decide) hlnmp_pos) hlnmp_pos)
      have heq : ((2 * 9400 * S4 * Hp * lb * (lnmp + logScale) : Nat) : ℝ) /
          ((10000 * harmScale * lnmp * lnmp : Nat) : ℝ) =
          2 * 0.9400 * ((lb : ℝ) * ((lnmp : ℝ) + logScale) / ((lnmp : ℝ) ^ 2)) *
            ((S4 : ℝ) / harmScale) * ((Hp : ℝ) / ratioScale) * ratioScale := by
        have hneW := hW_pos.ne'; have hneH := hH_pos.ne'; have hneL := hlnmpR_pos.ne'
        push_cast; field_simp; ring
      linarith
    have herr2 : 2 * ((cnt : ℝ) * (piU : ℝ) ^ 2) / ((n : ℝ) / Real.log n) * ratioScale ≤
        ((ceilDiv (2 * ratioScale * cnt * piU * piU * la) (logScale * Na) : Nat) : ℝ) := by
      have hceil := ceilDiv_cast_ge (a := 2 * ratioScale * cnt * piU * piU * la)
        (b := logScale * Na) (Nat.mul_pos (by decide) (by omega))
      have hanti := log_div_self_antitone (a := (Na : ℝ)) (b := (n : ℝ))
        (by exact_mod_cast (show 3 ≤ Na by omega)) (by exact_mod_cast hn1)
      have h1 : 2 * ((cnt : ℝ) * (piU : ℝ) ^ 2) / ((n : ℝ) / Real.log n) * ratioScale =
          2 * (ratioScale : ℝ) * cnt * (piU : ℝ) ^ 2 * (Real.log n / n) := by
        have hne1 := hn_pos.ne'; have hne2 := hlogn_pos.ne'
        field_simp
      have h2 : 2 * (ratioScale : ℝ) * cnt * (piU : ℝ) ^ 2 * (Real.log n / n) ≤
          2 * (ratioScale : ℝ) * cnt * (piU : ℝ) ^ 2 * ((la : ℝ) / logScale / Na) := by
        apply mul_le_mul_of_nonneg_left _
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hW_pos.le) (Nat.cast_nonneg _)) (sq_nonneg _))
        exact hanti.trans (div_le_div_of_nonneg_right hla_hi' (Nat.cast_nonneg _))
      have h3 : 2 * (ratioScale : ℝ) * cnt * (piU : ℝ) ^ 2 * ((la : ℝ) / logScale / Na) =
          ((2 * ratioScale * cnt * piU * piU * la : Nat) : ℝ) /
            ((logScale * Na : Nat) : ℝ) := by
        have hne1 := hS_pos.ne'
        have hne2 : (Na : ℝ) ≠ 0 := (by exact_mod_cast (show 0 < Na by omega) : (0 : ℝ) < Na).ne'
        push_cast; field_simp
      linarith
    have hdiv_all : 2 * 0.9400 * ((lb : ℝ) * ((lnmp : ℝ) + logScale) / ((lnmp : ℝ) ^ 2)) *
        ((S4 : ℝ) / harmScale) * ((Hp : ℝ) / ratioScale) -
        2 * ((cnt : ℝ) * (piU : ℝ) ^ 2) / ((n : ℝ) / Real.log n) ≤
        2 * (f2Count n ms.toFinset L U : ℝ) / ((n : ℝ) / Real.log n) := by
      have h1 : 2 * (0.9400 * ((n : ℝ) / Real.log n) *
          ((lb : ℝ) * ((lnmp : ℝ) + logScale) / ((lnmp : ℝ) ^ 2)) *
          ((S4 : ℝ) / harmScale) * ((Hp : ℝ) / ratioScale) - (cnt : ℝ) * (piU : ℝ) ^ 2) ≤
          2 * (f2Count n ms.toFinset L U : ℝ) := by linarith
      have h2 := div_le_div_of_nonneg_right h1 hdenom_pos.le
      have heq : 2 * (0.9400 * ((n : ℝ) / Real.log n) *
          ((lb : ℝ) * ((lnmp : ℝ) + logScale) / ((lnmp : ℝ) ^ 2)) *
          ((S4 : ℝ) / harmScale) * ((Hp : ℝ) / ratioScale) - (cnt : ℝ) * (piU : ℝ) ^ 2) /
          ((n : ℝ) / Real.log n) =
          2 * 0.9400 * ((lb : ℝ) * ((lnmp : ℝ) + logScale) / ((lnmp : ℝ) ^ 2)) *
            ((S4 : ℝ) / harmScale) * ((Hp : ℝ) / ratioScale) -
          2 * ((cnt : ℝ) * (piU : ℝ) ^ 2) / ((n : ℝ) / Real.log n) := by
        have hne1 := hn_pos.ne'; have hne2 := hlogn_pos.ne'
        field_simp
      linarith
    have hmul_all := mul_le_mul_of_nonneg_right hdiv_all hW_pos.le
    rw [sub_mul] at hmul_all
    linarith

/- ### Part 6: Disjointness of our 14 G1 buckets and 5 G4 groups, interval coverage, and 10^32 tail -/

private lemma disjoint_of_range {A B : Finset Nat} {a_hi b_lo : Nat}
    (hA : ∀ x ∈ A, x ≤ a_hi) (hB : ∀ y ∈ B, b_lo ≤ y) (hlt : a_hi < b_lo) :
    Disjoint A B := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  have := hA x hxA
  have := hB x hxB
  omega

private def g1Finsets : List (Finset Nat) :=
  g1Buckets.map (fun b => b.2.2.2.2.toFinset)

private lemma g1Buckets_all_ok :
    ∀ b ∈ g1Buckets, checkG1Bucket b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2 = true := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := g1CheckA.down
  have h11 := g1CheckB.down
  have h12 := g1CheckC.down
  have h13 := g1CheckD.down
  intro b hb
  simp only [g1Buckets, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13

private lemma g4Groups_all_ok :
    ∀ g ∈ g4Groups, checkG4Group g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 g.2.2.2.2.2.2 = true := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := g4CheckAll.down
  intro g hg
  simp only [g4Groups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private lemma g1Finsets_disjoint : g1Finsets.Pairwise Disjoint := by
  have hmem := fun b hb => (g1Bucket_valid_props (g1Buckets_all_ok b hb)).2.2.2.1
  have hrange : ∀ b ∈ g1Buckets, ∀ x ∈ b.2.2.2.2.toFinset, b.1 ≤ x ∧ x ≤ b.2.1 := fun b hb x hx =>
    ⟨(hmem b hb x (List.mem_toFinset.mp hx)).1, (hmem b hb x (List.mem_toFinset.mp hx)).2.1⟩
  have hpw_hi : g1Buckets.Pairwise (fun b1 b2 => b1.2.1 < b2.1) := by
    have hpw_meta : g1Meta.Pairwise (fun b1 b2 => b1.2.1 < b2.1) := by decide +kernel
    have hmap : g1Buckets.map (fun b => (b.1, b.2.1, b.2.2.1, b.2.2.2.1)) = g1Meta := rfl
    rw [← hmap, List.pairwise_map] at hpw_meta
    exact hpw_meta
  unfold g1Finsets
  rw [List.pairwise_map]
  exact hpw_hi.imp_of_mem fun {b1 b2} hb1 hb2 hlt =>
    disjoint_of_range (fun x hx => (hrange b1 hb1 x hx).2) (fun y hy => (hrange b2 hb2 y hy).1) hlt

private lemma g1Finsets_good : ∀ B ∈ g1Finsets, ∀ k ∈ B, 0 < k ∧ k ≤ 200000 ∧ 2 * k.divisors.card ∣ k := by
  intro B hB k hk
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hB
  have h := (g1Bucket_valid_props (g1Buckets_all_ok b hb)).2.2.2.1 k (List.mem_toFinset.mp hk)
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private lemma g4Finsets_disjoint (Na : Nat) :
    ((g4Groups.map (fun g => (g.2.2.2.2.2.2.toFinset, g.2.2.2.2.1, Nat.sqrt (Na / (20 * g.2.1))))).map Prod.fst).Pairwise Disjoint := by
  rw [List.map_map]
  have hmem := fun g hg => (g4Group_valid_props (g4Groups_all_ok g hg)).2.2.2.2.2.2.2.1
  have hrange : ∀ g ∈ g4Groups, ∀ x ∈ g.2.2.2.2.2.2.toFinset, g.1 ≤ x ∧ x ≤ g.2.1 := fun g hg x hx =>
    ⟨(hmem g hg x (List.mem_toFinset.mp hx)).1, (hmem g hg x (List.mem_toFinset.mp hx)).2.1⟩
  have hpw_hi : g4Groups.Pairwise (fun g1 g2 => g1.2.1 < g2.1) := by
    simp only [g4Groups, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, forall_eq_or_imp, forall_eq, false_imp_iff, forall_const, and_true]
    decide
  rw [List.pairwise_map]
  exact hpw_hi.imp_of_mem fun {g1 g2} hg1 hg2 hlt =>
    disjoint_of_range (fun x hx => (hrange g1 hg1 x hx).2) (fun y hy => (hrange g2 hg2 y hy).1) hlt

private lemma g4Finsets_good (Na : Nat) :
    ∀ d ∈ g4Groups.map (fun g => (g.2.2.2.2.2.2.toFinset, g.2.2.2.2.1, Nat.sqrt (Na / (20 * g.2.1)))),
      ∀ m ∈ d.1, 0 < m ∧ 4 * m.divisors.card ∣ m ∧ m.primeFactors.sup id ≤ d.2.1 ∧ 200000 / m ≤ d.2.1 := by
  intro d hd m hm
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hd
  have h := (g4Group_valid_props (g4Groups_all_ok g hg)).2.2.2.2.2.2.2.1 m (List.mem_toFinset.mp hm)
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

private lemma list_sum_div (L : List ℝ) (c : ℝ) : L.sum / c = (L.map (· / c)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [add_div, ih]

private lemma list_mul_sum (c : ℝ) (L : List ℝ) : c * L.sum = (L.map (c * ·)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

private lemma list_sum_real_le {α : Type*} (L : List α) (f g : α → ℝ)
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private lemma interval_colton_sound {Na Nb : Nat} (hNa : 10000000 ≤ Na)
    (hchk : lhsHi Na ≤ rhs1Int Na Nb + rhs2Int Na Nb) :
    ∀ n, Na ≤ n → n ≤ Nb → n.primeCounting ≤ 2 * countRefactorableNat n := by
  intro n hn1 hn2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hdenom_pos : 0 < (n : ℝ) / Real.log n := div_pos hn_pos hlogn_pos
  have hW_pos : (0 : ℝ) < ratioScale := by norm_num [ratioScale]
  let Dgroups := g4Groups.map (fun g => (g.2.2.2.2.2.2.toFinset, g.2.2.2.2.1, Nat.sqrt (Na / (20 * g.2.1))))
  have hdisj := disjoint_F1_F2_count n g1Finsets g1Finsets_disjoint g1Finsets_good
    Dgroups (g4Finsets_disjoint Na) (g4Finsets_good Na)
  have hlhs := lhsHi_sound hNa hn1
  have hr1 : (rhs1Int Na Nb : ℝ) / ratioScale ≤
      2 * ((g1Finsets.map (f1Count n)).sum : ℝ) / ((n : ℝ) / Real.log n) := by
    have hmeta_eq : rhs1Int Na Nb =
        (g1Buckets.map (fun b => g1BucketTerm Na Nb b.1 b.2.1 b.2.2.1 b.2.2.2.1)).sum := rfl
    rw [hmeta_eq, Nat.cast_list_sum, list_sum_div, List.map_map, List.map_map]
    have hsum2 : 2 * ((g1Finsets.map (f1Count n)).sum : ℝ) / ((n : ℝ) / Real.log n) =
        (g1Buckets.map (fun b => 2 * (f1Count n b.2.2.2.2.toFinset : ℝ) / ((n : ℝ) / Real.log n))).sum := by
      unfold g1Finsets
      rw [List.map_map, Nat.cast_list_sum, list_mul_sum, list_sum_div, List.map_map, List.map_map, List.map_map]
      rfl
    rw [hsum2]
    refine list_sum_real_le g1Buckets _ _ fun b hb => ?_
    dsimp only [Function.comp_apply]
    exact g1BucketTerm_sound (g1Buckets_all_ok b hb) hNa hn1 hn2
  have hr2 : (rhs2Int Na Nb : ℝ) / ratioScale ≤
      2 * ((Dgroups.map (fun g => f2Count n g.1 g.2.1 g.2.2)).sum : ℝ) / ((n : ℝ) / Real.log n) := by
    have hmeta_eq : rhs2Int Na Nb =
        (g4Groups.map (fun g => g4GroupTerm Na Nb g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1)).sum := rfl
    rw [hmeta_eq, Nat.cast_list_sum, list_sum_div, List.map_map, List.map_map]
    have hsum2 : 2 * ((Dgroups.map (fun g => f2Count n g.1 g.2.1 g.2.2)).sum : ℝ) / ((n : ℝ) / Real.log n) =
        (g4Groups.map (fun g => 2 * (f2Count n g.2.2.2.2.2.2.toFinset g.2.2.2.2.1 (Nat.sqrt (Na / (20 * g.2.1))) : ℝ) /
          ((n : ℝ) / Real.log n))).sum := by
      dsimp only [Dgroups]
      rw [List.map_map, Nat.cast_list_sum, list_mul_sum, list_sum_div, List.map_map, List.map_map, List.map_map]
      rfl
    rw [hsum2]
    refine list_sum_real_le g4Groups _ _ fun g hg => ?_
    dsimp only [Function.comp_apply]
    exact g4GroupTerm_sound (g4Groups_all_ok g hg) hNa hn1 hn2
  have hchkR : (lhsHi Na : ℝ) / ratioScale ≤ (rhs1Int Na Nb : ℝ) / ratioScale + (rhs2Int Na Nb : ℝ) / ratioScale := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hchk) hW_pos.le
  have htot : (n.primeCounting : ℝ) / ((n : ℝ) / Real.log n) ≤
      2 * ((countRefactorableNat n : Nat) : ℝ) / ((n : ℝ) / Real.log n) := by
    have hdisjR : ((g1Finsets.map (f1Count n)).sum : ℝ) +
        ((Dgroups.map (fun g => f2Count n g.1 g.2.1 g.2.2)).sum : ℝ) ≤ (countRefactorableNat n : ℝ) := by
      exact_mod_cast hdisj
    have hdiv_disj : 2 * ((g1Finsets.map (f1Count n)).sum : ℝ) / ((n : ℝ) / Real.log n) +
        2 * ((Dgroups.map (fun g => f2Count n g.1 g.2.1 g.2.2)).sum : ℝ) / ((n : ℝ) / Real.log n) ≤
        2 * (countRefactorableNat n : ℝ) / ((n : ℝ) / Real.log n) := by
      rw [← add_div, ← mul_add]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdisjR (by norm_num)) hdenom_pos.le
    linarith
  have hfinal : (n.primeCounting : ℝ) ≤ 2 * (countRefactorableNat n : ℝ) :=
    (div_le_div_iff_of_pos_right hdenom_pos).mp htot
  exact_mod_cast hfinal

private lemma intervals430_all :
    ∀ j < 430,
      intervals430[j]! ≤ intervals430[j + 1]! ∧
      lhsHi intervals430[j]! ≤ rhs1Int intervals430[j]! intervals430[j + 1]! +
        rhs2Int intervals430[j]! intervals430[j + 1]! := by
  intro j hj
  have hcases : (0 ≤ j ∧ j < 72) ∨ (72 ≤ j ∧ j < 144) ∨ (144 ≤ j ∧ j < 216) ∨ (216 ≤ j ∧ j < 288) ∨ (288 ≤ j ∧ j < 360) ∨ (360 ≤ j ∧ j < 430) := by omega
  rcases hcases with h | h | h | h | h | h
  · exact checkIntRange_at intBatch0.down (by omega) (by omega)
  · exact checkIntRange_at intBatch1.down (by omega) (by omega)
  · exact checkIntRange_at intBatch2.down (by omega) (by omega)
  · exact checkIntRange_at intBatch3.down (by omega) (by omega)
  · exact checkIntRange_at intBatch4.down (by omega) (by omega)
  · exact checkIntRange_at intBatch5.down (by omega) (by omega)

private lemma intervals430_mono : ∀ i j, i ≤ j → j ≤ 430 → intervals430[i]! ≤ intervals430[j]! := by
  intro i j hij hj
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
  clear hij
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := (intervals430_all (i + d) (by omega)).1
    exact h1.trans (by simpa [Nat.add_assoc] using h2)

theorem colton_mid_14M_1e32 : ∀ n, 14090240 ≤ n → n ≤ Ntail →
    n.primeCounting ≤ 2 * countRefactorableNat n := by
  have hstart : intervals430[0]! = 14090240 := by decide +kernel
  have hend : intervals430[430]! = Ntail := by decide +kernel
  suffices h : ∀ k ≤ 430, ∀ n, 14090240 ≤ n → n ≤ intervals430[k]! →
      n.primeCounting ≤ 2 * countRefactorableNat n by
    intro n hn1 hn2
    exact h 430 le_rfl n hn1 (hend ▸ hn2)
  intro k
  induction k with
  | zero =>
    intro _ n hn1 hn2
    rw [hstart] at hn2
    have : n = 14090240 := by omega
    subst this
    exact colton_le_14M 14090240 le_rfl
  | succ k ih =>
    intro hk n hn1 hn2
    by_cases hle : n ≤ intervals430[k]!
    · exact ih (by omega) n hn1 hle
    · push Not at hle
      have hge14M : 14090240 ≤ intervals430[k]! := by
        rw [← hstart]; exact intervals430_mono 0 k (Nat.zero_le k) (by omega)
      exact interval_colton_sound (by omega : 10000000 ≤ intervals430[k]!)
        (intervals430_all k (by omega)).2 n hle.le hn2

/- ### Constant-`U0` tail `[10^32, ∞)` -/

theorem colton_ge_1e32 : ∀ n, Ntail ≤ n → n.primeCounting ≤ 2 * countRefactorableNat n := by
  intro n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by unfold Ntail at hn; omega)
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by unfold Ntail at hn; omega))
  have hdenom_pos : 0 < (n : ℝ) / Real.log n := div_pos hn_pos hlogn_pos
  have hW_pos : (0 : ℝ) < ratioScale := by norm_num [ratioScale]
  have hS_pos : (0 : ℝ) < logScale := by norm_num [logScale]
  have hH_pos : (0 : ℝ) < harmScale := by norm_num [harmScale]
  have hNt10M : 10000000 ≤ Ntail := by decide
  have hlhs := lhsHi_sound hNt10M hn
  have hlt_hi := (logRatBounds_correct (a := Ntail) (b := 1) le_rfl (by decide)).2
  simp only [Nat.cast_one, div_one] at hlt_hi
  have hanti_t := log_div_self_antitone (a := (Ntail : ℝ)) (b := (n : ℝ))
    (by exact_mod_cast (show 3 ≤ Ntail by decide)) (by exact_mod_cast hn)
  let Dgroups := g4Groups.map (fun g => (g.2.2.2.2.2.2.toFinset, g.2.2.2.2.1, Nat.sqrt (Ntail / (20 * g.2.1))))
  have hdisj := disjoint_F1_F2_count n g1Finsets g1Finsets_disjoint g1Finsets_good
    Dgroups (g4Finsets_disjoint Ntail) (g4Finsets_good Ntail)
  -- Family 1 tail lower bound: drop all log(n)/log(n/k) ≥ 1 and 1/log(n/k) ≥ 0
  have hr1 : (g1TailSum : ℝ) / ratioScale ≤
      2 * ((g1Finsets.map (f1Count n)).sum : ℝ) / ((n : ℝ) / Real.log n) := by
    have hbucket : ∀ b ∈ g1Buckets,
        0.9400 * ((n : ℝ) / Real.log n) * ((b.2.2.1 : ℝ) / harmScale) - (b.2.2.2.1 : ℝ) ≤
          (f1Count n b.2.2.2.2.toFinset : ℝ) := by
      intro b hb
      obtain ⟨hklo, hkhi, _, hmem, hharm, hE⟩ := g1Bucket_valid_props (g1Buckets_all_ok b hb)
      have hf1_ge : (∑ k ∈ b.2.2.2.2.toFinset, ((n / k).primeCounting : ℝ)) -
          (∑ k ∈ b.2.2.2.2.toFinset, ((k.primeFactors.sup id).primeCounting : ℝ)) ≤
          (f1Count n b.2.2.2.2.toFinset : ℝ) := by
        unfold f1Count; push_cast
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun k _ => nat_sub_cast_ge _ _
      have hsum_pi : 0.9400 * ((n : ℝ) / Real.log n) * ((b.2.2.1 : ℝ) / harmScale) ≤
          ∑ k ∈ b.2.2.2.2.toFinset, ((n / k).primeCounting : ℝ) := by
        have hterm : ∀ k ∈ b.2.2.2.2.toFinset,
            0.9400 * ((n : ℝ) / Real.log n) * ((1 : ℝ) / k) ≤ ((n / k).primeCounting : ℝ) := by
          intro k hk
          obtain ⟨_, _, hk0, hk200, _⟩ := hmem k (List.mem_toFinset.mp hk)
          have hkR_pos : (0 : ℝ) < k := by exact_mod_cast hk0
          have hxk : (101 : ℝ) ≤ (n : ℝ) / k := by
            rw [le_div_iff₀ hkR_pos]
            have : 101 * k ≤ n := by unfold Ntail at hn; omega
            exact_mod_cast this
          have hpi := pi_lower_all hxk
          rw [floor_nat_div_eq] at hpi
          have hlog_nk_pos : 0 < Real.log ((n : ℝ) / k) := Real.log_pos (by linarith)
          have hlog_le : Real.log ((n : ℝ) / k) ≤ Real.log n :=
            Real.log_le_log (by positivity) (div_le_self hn_pos.le (by exact_mod_cast hk0))
          have h1 : ((n : ℝ) / k) / Real.log n ≤ ((n : ℝ) / k) / Real.log ((n : ℝ) / k) :=
            div_le_div_of_nonneg_left (by positivity) hlog_nk_pos hlog_le
          have h2 : 0 ≤ ((n : ℝ) / k) / (Real.log ((n : ℝ) / k)) ^ 2 := by positivity
          have heq : 0.9400 * ((n : ℝ) / Real.log n) * ((1 : ℝ) / k) = 0.9400 * (((n : ℝ) / k) / Real.log n) := by
            field_simp
          linarith
        calc _ ≤ 0.9400 * ((n : ℝ) / Real.log n) * ∑ k ∈ b.2.2.2.2.toFinset, (1 : ℝ) / k :=
              mul_le_mul_of_nonneg_left hharm (by positivity)
          _ = ∑ k ∈ b.2.2.2.2.toFinset, (0.9400 * ((n : ℝ) / Real.log n) * ((1 : ℝ) / k)) := by
              rw [Finset.mul_sum]
          _ ≤ _ := Finset.sum_le_sum hterm
      linarith
    have hsum_b := list_sum_real_le g1Buckets
      (fun b => 0.9400 * ((n : ℝ) / Real.log n) * ((b.2.2.1 : ℝ) / harmScale) - (b.2.2.2.1 : ℝ))
      (fun b => (f1Count n b.2.2.2.2.toFinset : ℝ)) hbucket
    have hsum_lhs : (g1Buckets.map (fun b =>
        0.9400 * ((n : ℝ) / Real.log n) * ((b.2.2.1 : ℝ) / harmScale) - (b.2.2.2.1 : ℝ))).sum =
        0.9400 * ((n : ℝ) / Real.log n) * (((g1Meta.map (fun b => b.2.2.1)).sum : Nat) : ℝ) / harmScale -
          (((g1Meta.map (fun b => b.2.2.2)).sum : Nat) : ℝ) := by
      have h1 : (g1Buckets.map (fun b => b.2.2.1)).sum = (g1Meta.map (fun b => b.2.2.1)).sum := rfl
      have h2 : (g1Buckets.map (fun b => b.2.2.2.1)).sum = (g1Meta.map (fun b => b.2.2.2)).sum := rfl
      rw [← h1, ← h2]
      clear h1 h2 hsum_b hbucket
      induction g1Buckets with
      | nil => simp
      | cons b bs ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        rw [ih]; ring
    have hsum_rhs : (g1Buckets.map (fun b => (f1Count n b.2.2.2.2.toFinset : ℝ))).sum =
        ((g1Finsets.map (f1Count n)).sum : ℝ) := by
      unfold g1Finsets; rw [List.map_map, Nat.cast_list_sum, List.map_map]; rfl
    rw [hsum_lhs, hsum_rhs] at hsum_b
    unfold g1TailSum
    apply (div_le_iff₀ hW_pos).mpr
    apply nat_sub_cast_le_of_le (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hdenom_pos.le) hW_pos.le)
    set S_tot := (g1Meta.map (fun b => b.2.2.1)).sum
    set E_tot := (g1Meta.map (fun b => b.2.2.2)).sum
    set lt := logNatHi Ntail
    have hNt_posR : (0 : ℝ) < Ntail := by exact_mod_cast (by decide : 0 < Ntail)
    have hmain : (((2 * 9400 * ratioScale * S_tot) / (10000 * harmScale) : Nat) : ℝ) ≤
        2 * 0.9400 * ((S_tot : ℝ) / harmScale) * ratioScale := by
      have hdiv := nat_div_cast_le (a := 2 * 9400 * ratioScale * S_tot) (b := 10000 * harmScale)
        (by decide)
      have heq : ((2 * 9400 * ratioScale * S_tot : Nat) : ℝ) / ((10000 * harmScale : Nat) : ℝ) =
          2 * 0.9400 * ((S_tot : ℝ) / harmScale) * ratioScale := by
        have hneH := hH_pos.ne'
        push_cast; field_simp; ring
      linarith
    have herr : 2 * (E_tot : ℝ) / ((n : ℝ) / Real.log n) * ratioScale ≤
        ((ceilDiv (2 * ratioScale * E_tot * lt) (logScale * Ntail) : Nat) : ℝ) := by
      have hceil := ceilDiv_cast_ge (a := 2 * ratioScale * E_tot * lt)
        (b := logScale * Ntail) (by decide)
      have h1 : 2 * (E_tot : ℝ) / ((n : ℝ) / Real.log n) * ratioScale =
          2 * (ratioScale : ℝ) * E_tot * (Real.log n / n) := by field_simp
      have h2 : 2 * (ratioScale : ℝ) * E_tot * (Real.log n / n) ≤
          2 * (ratioScale : ℝ) * E_tot * ((lt : ℝ) / logScale / Ntail) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (by norm_num) hW_pos.le) (Nat.cast_nonneg _))
        exact hanti_t.trans (div_le_div_of_nonneg_right hlt_hi hNt_posR.le)
      have h3 : 2 * (ratioScale : ℝ) * E_tot * ((lt : ℝ) / logScale / Ntail) =
          ((2 * ratioScale * E_tot * lt : Nat) : ℝ) / ((logScale * Ntail : Nat) : ℝ) := by
        have hneS := hS_pos.ne'; have hneNt := hNt_posR.ne'
        push_cast; field_simp
      linarith
    have hdiv_b : 2 * 0.9400 * ((S_tot : ℝ) / harmScale) - 2 * (E_tot : ℝ) / ((n : ℝ) / Real.log n) ≤
        2 * ((g1Finsets.map (f1Count n)).sum : ℝ) / ((n : ℝ) / Real.log n) := by
      have h1 : 2 * (0.9400 * ((n : ℝ) / Real.log n) * (S_tot : ℝ) / harmScale - E_tot) ≤
          2 * ((g1Finsets.map (f1Count n)).sum : ℝ) := by linarith
      have h2 := div_le_div_of_nonneg_right h1 hdenom_pos.le
      have heq : 2 * (0.9400 * ((n : ℝ) / Real.log n) * (S_tot : ℝ) / harmScale - E_tot) / ((n : ℝ) / Real.log n) =
          2 * 0.9400 * ((S_tot : ℝ) / harmScale) - 2 * (E_tot : ℝ) / ((n : ℝ) / Real.log n) := by
        have hne1 := hn_pos.ne'; have hne2 := hlogn_pos.ne'
        field_simp
      linarith
    have hmul_b := mul_le_mul_of_nonneg_right hdiv_b hW_pos.le
    rw [sub_mul] at hmul_b
    linarith
  -- Family 2 tail lower bound: fixed U0_g = sqrt(Ntail / (20 * mhi))
  have hr2 : (g4TailSum : ℝ) / ratioScale ≤
      2 * ((Dgroups.map (fun g => f2Count n g.1 g.2.1 g.2.2)).sum : ℝ) / ((n : ℝ) / Real.log n) := by
    have hmeta_eq : g4TailSum =
        (g4Groups.map (fun g => g4TailTerm g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1)).sum := rfl
    rw [hmeta_eq, Nat.cast_list_sum, list_sum_div, List.map_map, List.map_map]
    have hsum2 : 2 * ((Dgroups.map (fun g => f2Count n g.1 g.2.1 g.2.2)).sum : ℝ) / ((n : ℝ) / Real.log n) =
        (g4Groups.map (fun g => 2 * (f2Count n g.2.2.2.2.2.2.toFinset g.2.2.2.2.1 (Nat.sqrt (Ntail / (20 * g.2.1))) : ℝ) /
          ((n : ℝ) / Real.log n))).sum := by
      dsimp only [Dgroups]
      rw [List.map_map, Nat.cast_list_sum, list_mul_sum, list_sum_div, List.map_map, List.map_map, List.map_map]
      rfl
    rw [hsum2]
    refine list_sum_real_le g4Groups _ _ fun g hg => ?_
    dsimp only [Function.comp_apply]
    obtain ⟨hmlo, hmhi, hL100, hL8k, hpiL, _, hcard, hmem, hharm⟩ := g4Group_valid_props (g4Groups_all_ok g hg)
    have hmhi_pos : 0 < g.2.1 := by
      simp only [g4Groups, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with h | h | h | h | h <;> (rw [h]; decide)
    have hU0_sq_le : Nat.sqrt (Ntail / (20 * g.2.1)) * Nat.sqrt (Ntail / (20 * g.2.1)) ≤ Ntail / (20 * g.2.1) :=
      Nat.sqrt_le (Ntail / (20 * g.2.1))
    have hU0_gt_L : g.2.2.2.2.1 < Nat.sqrt (Ntail / (20 * g.2.1)) := by
      have h1 : (8193 : Nat) * 8193 ≤ Ntail / (20 * 10000) := by decide
      have h2 : Ntail / (20 * 10000) ≤ Ntail / (20 * g.2.1) :=
        Nat.div_le_div_left (by omega) (by omega)
      have h3 : 8193 ≤ Nat.sqrt (Ntail / (20 * g.2.1)) := Nat.le_sqrt.mpr (h1.trans h2)
      omega
    have h101_U0 : 101 * g.2.1 * Nat.sqrt (Ntail / (20 * g.2.1)) ≤ Ntail := by
      have h1 : Nat.sqrt (Ntail / (20 * g.2.1)) ≤ 10 ^ 16 := by
        have hdiv_le : Ntail / (20 * g.2.1) ≤ 10 ^ 32 :=
          (Nat.div_le_self Ntail (20 * g.2.1)).trans (by decide : Ntail ≤ 10 ^ 32)
        have hsq : Nat.sqrt (Ntail / (20 * g.2.1)) * Nat.sqrt (Ntail / (20 * g.2.1)) ≤ 10 ^ 16 * 10 ^ 16 :=
          hU0_sq_le.trans (hdiv_le.trans (by decide : 10 ^ 32 ≤ 10 ^ 16 * 10 ^ 16))
        by_contra hbig; push Not at hbig
        have : 10 ^ 16 * 10 ^ 16 < Nat.sqrt (Ntail / (20 * g.2.1)) * Nat.sqrt (Ntail / (20 * g.2.1)) :=
          Nat.mul_lt_mul'' hbig hbig
        omega
      have hnt_big : 101 * 10000 * 10 ^ 16 ≤ Ntail := by decide
      exact (Nat.mul_le_mul (Nat.mul_le_mul_left 101 hmhi) h1).trans hnt_big
    have hHp := g4HpLo_sound hL100 hU0_gt_L hpiL
    have hpiU_le := g4PiUHi_sound (by omega : 1 ≤ Nat.sqrt (Ntail / (20 * g.2.1)))
    have hNt_posR : (0 : ℝ) < Ntail := by exact_mod_cast (by decide : 0 < Ntail)
    have hlt_hi' : Real.log (Ntail : ℝ) ≤ (logNatHi Ntail : ℝ) / logScale := hlt_hi
    unfold g4TailTerm
    dsimp only
    generalize hU0_eq : Nat.sqrt (Ntail / (20 * g.2.1)) = U0 at hU0_gt_L h101_U0 hHp hpiU_le ⊢
    generalize hHp_eq : g4HpLo g.2.2.2.2.1 g.2.2.2.2.2.1 U0 = Hp at hHp ⊢
    generalize hpiU_eq : g4PiUHi U0 = piU at hpiU_le ⊢
    generalize hlt_eq : logNatHi Ntail = lt at hlt_hi' ⊢
    clear hU0_eq hHp_eq hpiU_eq hlt_eq hU0_sq_le
    have hf2_ge : (∑ m ∈ g.2.2.2.2.2.2.toFinset, ∑ p ∈ (Ioc g.2.2.2.2.1 U0).filter Nat.Prime,
        ((n / (m * p)).primeCounting : ℝ)) - (g.2.2.1 : ℝ) * (piU : ℝ) ^ 2 ≤
        (f2Count n g.2.2.2.2.2.2.toFinset g.2.2.2.2.1 U0 : ℝ) := by
      have h1 : ∑ m ∈ g.2.2.2.2.2.2.toFinset, ∑ p ∈ (Ioc g.2.2.2.2.1 U0).filter Nat.Prime,
          (((n / (m * p)).primeCounting : ℝ) - (p.primeCounting : ℝ)) ≤
          (f2Count n g.2.2.2.2.2.2.toFinset g.2.2.2.2.1 U0 : ℝ) := by
        unfold f2Count; push_cast
        exact Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun p _ => nat_sub_cast_ge _ _
      simp_rw [Finset.sum_sub_distrib] at h1
      have hsub : ∑ m ∈ g.2.2.2.2.2.2.toFinset, ∑ p ∈ (Ioc g.2.2.2.2.1 U0).filter Nat.Prime, (p.primeCounting : ℝ) ≤
          (g.2.2.1 : ℝ) * (piU : ℝ) ^ 2 := by
        calc _ ≤ ∑ _m ∈ g.2.2.2.2.2.2.toFinset, (piU : ℝ) ^ 2 :=
              Finset.sum_le_sum fun _ _ => (sum_pi_primes_le_sq _ _).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hpiU_le 2)
          _ = (g.2.2.2.2.2.2.toFinset.card : ℝ) * (piU : ℝ) ^ 2 := by simp
          _ = (g.2.2.1 : ℝ) * (piU : ℝ) ^ 2 := by rw [hcard]
      linarith
    have hdouble : 0.9400 * ((n : ℝ) / Real.log n) * ((g.2.2.2.1 : ℝ) / harmScale) *
        ((Hp : ℝ) / ratioScale) ≤
        ∑ m ∈ g.2.2.2.2.2.2.toFinset, ∑ p ∈ (Ioc g.2.2.2.2.1 U0).filter Nat.Prime, ((n / (m * p)).primeCounting : ℝ) := by
      have hterm : ∀ m ∈ g.2.2.2.2.2.2.toFinset, ∀ p ∈ (Ioc g.2.2.2.2.1 U0).filter Nat.Prime,
          0.9400 * ((n : ℝ) / Real.log n) * ((1 : ℝ) / m) * ((1 : ℝ) / p) ≤ ((n / (m * p)).primeCounting : ℝ) := by
        intro m hm p hp
        obtain ⟨_, hm2, hmpos, _, _, _⟩ := hmem m (List.mem_toFinset.mp hm)
        obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, hpU⟩ := Finset.mem_Ioc.mp hpI
        have hmp_pos : 0 < m * p := Nat.mul_pos hmpos hpp.pos
        have hmpR_pos : (0 : ℝ) < ((m * p : Nat) : ℝ) := Nat.cast_pos.mpr hmp_pos
        have hxmp : (101 : ℝ) ≤ (n : ℝ) / ((m * p : Nat) : ℝ) := by
          rw [le_div_iff₀ hmpR_pos]
          have h1 : m * p ≤ g.2.1 * U0 := Nat.mul_le_mul hm2 hpU
          have h2 : 101 * (m * p) ≤ 101 * g.2.1 * U0 := by
            rw [Nat.mul_assoc]
            exact Nat.mul_le_mul_left 101 h1
          exact_mod_cast (h2.trans (h101_U0.trans hn))
        have hpi := pi_lower_all hxmp
        rw [floor_nat_div_eq] at hpi
        have hnmp_pos : (0 : ℝ) < (n : ℝ) / ((m * p : Nat) : ℝ) := div_pos hn_pos hmpR_pos
        have hlog_nmp_pos : 0 < Real.log ((n : ℝ) / ((m * p : Nat) : ℝ)) := Real.log_pos (by linarith)
        have hlog_le : Real.log ((n : ℝ) / ((m * p : Nat) : ℝ)) ≤ Real.log n :=
          Real.log_le_log hnmp_pos (div_le_self hn_pos.le (by exact_mod_cast hmp_pos))
        have h1 : ((n : ℝ) / ((m * p : Nat) : ℝ)) / Real.log n ≤
            ((n : ℝ) / ((m * p : Nat) : ℝ)) / Real.log ((n : ℝ) / ((m * p : Nat) : ℝ)) :=
          div_le_div_of_nonneg_left hnmp_pos.le hlog_nmp_pos hlog_le
        have h2 : 0 ≤ ((n : ℝ) / ((m * p : Nat) : ℝ)) / (Real.log ((n : ℝ) / ((m * p : Nat) : ℝ))) ^ 2 :=
          div_nonneg hnmp_pos.le (sq_nonneg _)
        have heq : 0.9400 * ((n : ℝ) / Real.log n) * ((1 : ℝ) / m) * ((1 : ℝ) / p) =
            0.9400 * (((n : ℝ) / ((m * p : Nat) : ℝ)) / Real.log n) := by
          have hmR : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hmpos).ne'
          have hpR : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hpp.pos).ne'
          have hln : Real.log n ≠ 0 := hlogn_pos.ne'
          rw [Nat.cast_mul]; field_simp
        linarith
      calc _ ≤ 0.9400 * ((n : ℝ) / Real.log n) * (∑ m ∈ g.2.2.2.2.2.2.toFinset, (1 : ℝ) / m) *
              (∑ p ∈ (Ioc g.2.2.2.2.1 U0).filter Nat.Prime, (1 : ℝ) / p) := by
            have h1 := mul_le_mul hharm hHp (div_nonneg (Nat.cast_nonneg _) hW_pos.le)
              (Finset.sum_nonneg fun _ _ => div_nonneg (by norm_num) (Nat.cast_nonneg _))
            have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (show (0 : ℝ) ≤ 0.9400 by norm_num) hdenom_pos.le)
            simpa only [mul_assoc] using h2
        _ = ∑ m ∈ g.2.2.2.2.2.2.toFinset, ∑ p ∈ (Ioc g.2.2.2.2.1 U0).filter Nat.Prime,
              (0.9400 * ((n : ℝ) / Real.log n) * ((1 : ℝ) / m) * ((1 : ℝ) / p)) := by
            rw [show 0.9400 * ((n : ℝ) / Real.log n) * (∑ m ∈ g.2.2.2.2.2.2.toFinset, (1 : ℝ) / m) =
                ∑ m ∈ g.2.2.2.2.2.2.toFinset, (0.9400 * ((n : ℝ) / Real.log n) * ((1 : ℝ) / m)) by
              rw [Finset.mul_sum]]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun p hp => hterm m hm p hp
    apply (div_le_iff₀ hW_pos).mpr
    apply nat_sub_cast_le_of_le (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hdenom_pos.le) hW_pos.le)
    have hmain : (((2 * 9400 * g.2.2.2.1 * Hp) / (10000 * harmScale) : Nat) : ℝ) ≤
        2 * 0.9400 * ((g.2.2.2.1 : ℝ) / harmScale) * ((Hp : ℝ) / ratioScale) * ratioScale := by
      have hdiv := nat_div_cast_le (a := 2 * 9400 * g.2.2.2.1 * Hp)
        (b := 10000 * harmScale) (by decide)
      have heq : ((2 * 9400 * g.2.2.2.1 * Hp : Nat) : ℝ) / ((10000 * harmScale : Nat) : ℝ) =
          2 * 0.9400 * ((g.2.2.2.1 : ℝ) / harmScale) * ((Hp : ℝ) / ratioScale) * ratioScale := by
        have hneW := hW_pos.ne'; have hneH := hH_pos.ne'
        push_cast; field_simp; ring
      linarith
    have herr : 2 * ((g.2.2.1 : ℝ) * (piU : ℝ) ^ 2) / ((n : ℝ) / Real.log n) * ratioScale ≤
        ((ceilDiv (2 * ratioScale * g.2.2.1 * piU * piU * lt) (logScale * Ntail) : Nat) : ℝ) := by
      have hceil := ceilDiv_cast_ge (a := 2 * ratioScale * g.2.2.1 * piU * piU * lt)
        (b := logScale * Ntail) (by decide)
      have h1 : 2 * ((g.2.2.1 : ℝ) * (piU : ℝ) ^ 2) / ((n : ℝ) / Real.log n) * ratioScale =
          2 * (ratioScale : ℝ) * g.2.2.1 * (piU : ℝ) ^ 2 * (Real.log n / n) := by
        have hne1 := hn_pos.ne'; have hne2 := hlogn_pos.ne'
        field_simp
      have h2 : 2 * (ratioScale : ℝ) * g.2.2.1 * (piU : ℝ) ^ 2 * (Real.log n / n) ≤
          2 * (ratioScale : ℝ) * g.2.2.1 * (piU : ℝ) ^ 2 * ((lt : ℝ) / logScale / Ntail) := by
        apply mul_le_mul_of_nonneg_left _
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hW_pos.le) (Nat.cast_nonneg _)) (sq_nonneg _))
        exact hanti_t.trans (div_le_div_of_nonneg_right hlt_hi' hNt_posR.le)
      have h3 : 2 * (ratioScale : ℝ) * g.2.2.1 * (piU : ℝ) ^ 2 * ((lt : ℝ) / logScale / Ntail) =
          ((2 * ratioScale * g.2.2.1 * piU * piU * lt : Nat) : ℝ) /
            ((logScale * Ntail : Nat) : ℝ) := by
        have hneS := hS_pos.ne'; have hneNt := hNt_posR.ne'
        push_cast; field_simp
      linarith
    have hdiv_g : 2 * 0.9400 * ((g.2.2.2.1 : ℝ) / harmScale) * ((Hp : ℝ) / ratioScale) -
        2 * ((g.2.2.1 : ℝ) * (piU : ℝ) ^ 2) / ((n : ℝ) / Real.log n) ≤
        2 * (f2Count n g.2.2.2.2.2.2.toFinset g.2.2.2.2.1 U0 : ℝ) / ((n : ℝ) / Real.log n) := by
      have h1 : 2 * (0.9400 * ((n : ℝ) / Real.log n) * ((g.2.2.2.1 : ℝ) / harmScale) *
          ((Hp : ℝ) / ratioScale) - (g.2.2.1 : ℝ) * (piU : ℝ) ^ 2) ≤
          2 * (f2Count n g.2.2.2.2.2.2.toFinset g.2.2.2.2.1 U0 : ℝ) := by linarith
      have h2 := div_le_div_of_nonneg_right h1 hdenom_pos.le
      have heq : 2 * (0.9400 * ((n : ℝ) / Real.log n) * ((g.2.2.2.1 : ℝ) / harmScale) *
          ((Hp : ℝ) / ratioScale) - (g.2.2.1 : ℝ) * (piU : ℝ) ^ 2) /
          ((n : ℝ) / Real.log n) =
          2 * 0.9400 * ((g.2.2.2.1 : ℝ) / harmScale) * ((Hp : ℝ) / ratioScale) -
          2 * ((g.2.2.1 : ℝ) * (piU : ℝ) ^ 2) / ((n : ℝ) / Real.log n) := by
        have hne1 := hn_pos.ne'; have hne2 := hlogn_pos.ne'
        field_simp
      linarith
    have hmul_g := mul_le_mul_of_nonneg_right hdiv_g hW_pos.le
    rw [sub_mul] at hmul_g
    linarith
  have hchkR : (lhsHi Ntail : ℝ) / ratioScale ≤ (g1TailSum : ℝ) / ratioScale + (g4TailSum : ℝ) / ratioScale := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast tailCheck.down) hW_pos.le
  have htot : (n.primeCounting : ℝ) / ((n : ℝ) / Real.log n) ≤
      2 * ((countRefactorableNat n : Nat) : ℝ) / ((n : ℝ) / Real.log n) := by
    have hdisjR : ((g1Finsets.map (f1Count n)).sum : ℝ) +
        ((Dgroups.map (fun g => f2Count n g.1 g.2.1 g.2.2)).sum : ℝ) ≤ (countRefactorableNat n : ℝ) := by
      exact_mod_cast hdisj
    have hdiv_disj : 2 * ((g1Finsets.map (f1Count n)).sum : ℝ) / ((n : ℝ) / Real.log n) +
        2 * ((Dgroups.map (fun g => f2Count n g.1 g.2.1 g.2.2)).sum : ℝ) / ((n : ℝ) / Real.log n) ≤
        2 * (countRefactorableNat n : ℝ) / ((n : ℝ) / Real.log n) := by
      rw [← add_div, ← mul_add]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdisjR (by norm_num)) hdenom_pos.le
    linarith
  have hfinal : (n.primeCounting : ℝ) ≤ 2 * (countRefactorableNat n : ℝ) :=
    (div_le_div_iff_of_pos_right hdenom_pos).mp htot
  exact_mod_cast hfinal

theorem colton_all : ∀ n : Nat, n.primeCounting ≤ 2 * countRefactorableNat n := by
  intro n
  by_cases h1 : n ≤ 14090240
  · exact colton_le_14M n h1
  · by_cases h2 : n ≤ Ntail
    · exact colton_mid_14M_1e32 n (by omega) h2
    · exact colton_ge_1e32 n (by omega)

end ColtonTail

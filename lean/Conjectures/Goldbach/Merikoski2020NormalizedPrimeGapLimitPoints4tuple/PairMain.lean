import Conjectures.Goldbach.Merikoski2020NormalizedPrimeGapLimitPoints4tuple.S2Gen

open Finset BigOperators

namespace Merikoski4

/-!
Selberg leftover inequality (`selberg_leftover_pointwise`) and `T_main` upper bound for the
sub-4 pair upper sieve `S3^{(i, j)}`.
Fixed sieve parameters: `b = 11/50`, `a0 = 1/25`, `a1 = 9/200`, `δ = 1/10^7`, `c0_wt = (39/1000)^2`.
-/

/-- Selberg weight squared on `m` at level `R0` and modulus `W'`. -/
noncomputable def selbergSq (W' R0 m : ℕ) : ℝ :=
  (∑ a ∈ TZPS.CoordSqf R0 W', if a ∣ m then selbergPhi W' R0 a else 0) ^ 2

lemma selbergSq_nonneg (W' R0 m : ℕ) : 0 ≤ selbergSq W' R0 m := sq_nonneg _

lemma selbergSq_eq_one_of_prime {W' R0 m : ℕ} (hW2 : 2 ∣ W') (hR0 : 1 ≤ R0) (hm : m.Prime) (hgt : R0 < m) :
    selbergSq W' R0 m = 1 := by
  unfold selbergSq
  have h1 : (1 : ℕ) ∈ TZPS.CoordSqf R0 W' :=
    TZPS.mem_CoordSqf_iff.mpr ⟨le_rfl, hR0, squarefree_one, Nat.coprime_one_left W'⟩
  rw [Finset.sum_eq_single 1]
  · simp [selbergPhi_one hW2 hR0]
  · intro a ha hne
    have ha_le := (TZPS.mem_CoordSqf_iff.mp ha).2.1
    have hnd : ¬ a ∣ m := fun hd => by rcases (Nat.dvd_prime hm).mp hd with h | h; exact hne h; omega
    simp [hnd]
  · intro hnot; exact absurd h1 hnot

/-- Exact lower bound `H2 W' u ≥ (φ(W') / W') * log u`. -/
lemma H2_ge_totient_div_mul_log {W' u : ℕ} (hW1 : 1 ≤ W') (hW2 : 2 ∣ W') (hu : 1 ≤ u) :
    ((W'.totient : ℝ) / (W' : ℝ)) * Real.log (u : ℝ) ≤ H2 W' u := by
  have h1 := H2_ge_sqfHarmonic_of_even (W := W') (Z := u) hW2
  have hsq : TZPS.sqfHarmonic W' u = roughHarmonic W'.primeFactors u := by
    unfold TZPS.sqfHarmonic roughHarmonic
    rw [roughSqf_primeFactors_eq hW1]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d; simp [TZPS.mem_CoordSqf_iff, and_assoc]
  rw [hsq] at h1
  have h2 := roughHarmonic_ge (S := W'.primeFactors) (fun p hp => Nat.prime_of_mem_primeFactors hp) hu
  rw [eulerInv_primeFactors_eq hW1] at h2
  have hW_ne : (W' : ℝ) ≠ 0 := by exact_mod_cast (show W' ≠ 0 by omega)
  have hphi_ne : (W'.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hW1).ne'
  have hre : Real.log (u : ℝ) / ((W' : ℝ) / (W'.totient : ℝ)) = ((W'.totient : ℝ) / (W' : ℝ)) * Real.log (u : ℝ) := by
    field_simp [hW_ne, hphi_ne]
  linarith [h1, h2, hre]

/-- Monotonicity of `H2` in modulus: multiplying `W'` by `p` shrinks `CoordSqf` so `H2 (p * W') u ≤ H2 W' u`. -/
lemma H2_mul_le {p W' u : ℕ} : H2 (p * W') u ≤ H2 W' u := by
  unfold H2
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) fun _ _ _ => by positivity
  obtain ⟨h1, h2, hsq, hcop⟩ := TZPS.mem_CoordSqf_iff.mp hc
  exact TZPS.mem_CoordSqf_iff.mpr ⟨h1, h2, hsq, hcop.coprime_dvd_right (dvd_mul_left W' p)⟩

/-- Uniform upper bound on `H2 W' u` for all `1 ≤ u ≤ X` via Rankin's trick (`WAsymp.roughHarmonic_le`). -/
lemma H2_le_asymp {W' D Zmax u v : ℕ} (hW1 : 1 ≤ W') (hD : 4 ≤ D) (hZmax : 4 ≤ Zmax)
    (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hW_lo : ∀ p : ℕ, p.Prime → p ≤ D → p ∣ W')
    (hW_hi : ∀ p ∈ W'.primeFactors, p ≤ Zmax)
    (hlog_small : 3 * Real.log (u : ℝ) / ((D : ℝ) * Real.log (D : ℝ)) ≤ 1 / (10 ^ 5 : ℝ))
    (hrank_small : (W'.primeFactors.card : ℝ) / (2 : ℝ) ^ v +
      (v : ℝ) ^ (-(1 / (4 * Real.log (Zmax : ℝ)))) *
        Real.exp (6 * (1 / (4 * Real.log (Zmax : ℝ))) * (Real.log (Zmax : ℝ) + 6)) ≤ 1 / (10 ^ 5 : ℝ)) :
    H2 W' u ≤ (1 + 1 / (10 ^ 4 : ℝ)) * ((W'.totient : ℝ) / (W' : ℝ)) * (Real.log (u : ℝ) + Real.log (v : ℝ) + 1) := by
  have hS_pr : ∀ p ∈ W'.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hS_lo : ∀ p : ℕ, p.Prime → p ≤ D → p ∈ W'.primeFactors := fun p hp hle =>
    Nat.mem_primeFactors.mpr ⟨hp, hW_lo p hp hle, by omega⟩
  have hZmaxR : (4 : ℝ) ≤ (Zmax : ℝ) := by exact_mod_cast hZmax
  have hlogZ_pos : 0 < Real.log (Zmax : ℝ) := Real.log_pos (by linarith)
  have h1 := H2_le_exp_mul_sqfHarmonic (W := W') (Z := u) (Z0 := D) hu (by omega) hW_lo
  have hsq : TZPS.sqfHarmonic W' u = roughHarmonic W'.primeFactors u := by
    unfold TZPS.sqfHarmonic roughHarmonic; rw [roughSqf_primeFactors_eq hW1]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d; simp [TZPS.mem_CoordSqf_iff, and_assoc]
  rw [hsq] at h1
  have h2 := roughHarmonic_le hS_pr (Z0 := D) (Zmax := Zmax) (u := u) (v := v) (by omega) hZmax hu hv hS_lo hW_hi
    (σ := 1 / (4 * Real.log (Zmax : ℝ))) (δ := 1 / (10 ^ 5 : ℝ)) (by positivity) le_rfl (by norm_num) hrank_small
  rw [eulerInv_primeFactors_eq hW1] at h2
  have hW_ne : (W' : ℝ) ≠ 0 := by exact_mod_cast (show W' ≠ 0 by omega)
  have hphi_ne : (W'.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hW1).ne'
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hcomb : H2 W' u ≤
      (Real.exp (3 * Real.log (u : ℝ) / ((D : ℝ) * Real.log (D : ℝ))) / (1 - 1 / (10 ^ 5 : ℝ))) *
        ((W'.totient : ℝ) / (W' : ℝ)) * (Real.log (u : ℝ) + Real.log (v : ℝ) + 1) := by
    have hmul := h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
    refine hmul.trans_eq ?_
    rw [Real.log_mul hu_pos.ne' hv_pos.ne']
    have hexp_mul : Real.exp (2 * Real.log (u : ℝ) / ((D : ℝ) * Real.log (D : ℝ))) *
        Real.exp (Real.log (u : ℝ) / ((D : ℝ) * Real.log (D : ℝ))) =
        Real.exp (3 * Real.log (u : ℝ) / ((D : ℝ) * Real.log (D : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (2 * Real.log (u : ℝ) / ((D : ℝ) * Real.log (D : ℝ))) *
          (Real.exp (Real.log (u : ℝ) / ((D : ℝ) * Real.log (D : ℝ))) *
            (Real.log (u : ℝ) + Real.log (v : ℝ) + 1) / ((1 - 1 / (10 ^ 5 : ℝ)) * ((W' : ℝ) / (W'.totient : ℝ))))
        = (Real.exp (2 * Real.log (u : ℝ) / ((D : ℝ) * Real.log (D : ℝ))) *
            Real.exp (Real.log (u : ℝ) / ((D : ℝ) * Real.log (D : ℝ)))) *
          (Real.log (u : ℝ) + Real.log (v : ℝ) + 1) / ((1 - 1 / (10 ^ 5 : ℝ)) * ((W' : ℝ) / (W'.totient : ℝ))) := by ring
      _ = (Real.exp (3 * Real.log (u : ℝ) / ((D : ℝ) * Real.log (D : ℝ))) / (1 - 1 / (10 ^ 5 : ℝ))) *
          ((W'.totient : ℝ) / (W' : ℝ)) * (Real.log (u : ℝ) + Real.log (v : ℝ) + 1) := by
          rw [hexp_mul]; field_simp [hW_ne, hphi_ne, (show (1 : ℝ) - 1 / (10 ^ 5 : ℝ) ≠ 0 by norm_num)]
  have hcoef_le : Real.exp (3 * Real.log (u : ℝ) / ((D : ℝ) * Real.log (D : ℝ))) / (1 - 1 / (10 ^ 5 : ℝ)) ≤
      1 + 1 / (10 ^ 4 : ℝ) := by
    have he1 : Real.exp (1 / (10 ^ 5 : ℝ)) ≤ 1 + 2 / (10 ^ 5 : ℝ) := by
      have h1 := Real.add_one_le_exp (-(1 / (10 ^ 5 : ℝ)))
      have heinv : 1 - 1 / (10 ^ 5 : ℝ) ≤ (Real.exp (1 / (10 ^ 5 : ℝ)))⁻¹ := by rw [← Real.exp_neg]; linarith
      have hm := mul_le_mul_of_nonneg_left heinv (Real.exp_pos (1 / (10 ^ 5 : ℝ))).le
      rw [mul_inv_cancel₀ (Real.exp_pos (1 / (10 ^ 5 : ℝ))).ne'] at hm; linarith
    have he2 := (Real.exp_le_exp.mpr hlog_small).trans he1
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 - 1 / (10 ^ 5 : ℝ))]; linarith
  have hlog_nn : 0 ≤ Real.log (u : ℝ) + Real.log (v : ℝ) + 1 := by
    have : 0 ≤ Real.log (u : ℝ) := Real.log_nonneg (by exact_mod_cast hu)
    have : 0 ≤ Real.log (v : ℝ) := Real.log_nonneg (by exact_mod_cast hv)
    linarith
  exact hcomb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef_le (by positivity)) hlog_nn)

/-- Pointwise Selberg-leftover lower bound: if `m ∈ [X, 3 X]` is squarefree, coprime to `W'`,
divisible by `q1 ∈ (X^{1/25}, X^{9/200}]` prime, with `P^-(m / q1) > ⌊X^{11/50}⌋₊` and
at most 1 prime factor of `m / q1` in `(⌊X^{11/50}⌋₊, R0]`, then `selbergSq W' R0 m ≥ (39 / 1000)^2`. -/
lemma selberg_leftover_lower {W' R0 X q1 m : ℕ}
    (hW1 : 1 ≤ W') (hW2 : 2 ∣ W') (hR0 : 1 ≤ R0) (hX : 10 ^ 6 ≤ X)
    (hR0_hi : (R0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4))
    (hH2_lo : (24999 / 100000 : ℝ) * ((W'.totient : ℝ) / (W' : ℝ)) * Real.log (X : ℝ) ≤ H2 W' R0)
    (hH2_hi : ∀ u : ℕ, 1 ≤ u → u ≤ R0 →
      H2 W' u ≤ (1 + 1 / (10 ^ 4 : ℝ)) * ((W'.totient : ℝ) / (W' : ℝ)) * (Real.log (u : ℝ) + Real.log (X : ℝ) / (10 ^ 5 : ℝ) + 1))
    (hq1_pr : q1.Prime) (hq1_lo : (X : ℝ) ^ ((1 : ℝ) / 25) < (q1 : ℝ)) (hq1_le : q1 ≤ R0) (hq1_big : 20000 ≤ q1)
    (hXb_big : (20000 : ℝ) ≤ (X : ℝ) ^ ((11 : ℝ) / 50))
    (hlogX_big : (10 ^ 6 : ℝ) ≤ Real.log (X : ℝ))
    (hm_sqf : Squarefree m) (hm_cop : Nat.Coprime m W')
    (hq1_dvd : q1 ∣ m)
    (hrough : ∀ p ∈ (m / q1).primeFactors, (X : ℝ) ^ ((11 : ℝ) / 50) < (p : ℝ))
    (hsmall_card : ((m / q1).primeFactors.filter (fun p => p ≤ R0)).card ≤ 1) :
    ((39 : ℝ) / 1000) ^ 2 ≤ selbergSq W' R0 m := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_sqf.ne_zero
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hW_rat_pos : 0 < (W'.totient : ℝ) / (W' : ℝ) := by
    exact div_pos (by exact_mod_cast Nat.totient_pos.mpr hW1) (by exact_mod_cast hW1)
  have hH2_pos : 0 < H2 W' R0 := lt_of_lt_of_le (by positivity) hH2_lo
  -- Step 1: Any divisor `a ∈ CoordSqf R0 W'` of `m` has at most 1 prime factor (since `q1 * p > X^{13/50} > R0` and `p1 * p2 > X^{22/50} > R0`).
  have ha_prime_or_one : ∀ a ∈ TZPS.CoordSqf R0 W', a ∣ m → a = 1 ∨ a = q1 ∨ a ∈ (m / q1).primeFactors.filter (fun p => p ≤ R0) := by
    intro a ha ham
    have ha' := TZPS.mem_CoordSqf_iff.mp ha
    by_cases ha1 : a = 1
    · exact Or.inl ha1
    · have hcard_ge1 : 1 ≤ a.primeFactors.card := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
      have hcard_le1 : a.primeFactors.card ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ a.primeFactors.card := by omega
        obtain ⟨p1, hp1, p2, hp2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < a.primeFactors.card)
        have hp1_pr := Nat.prime_of_mem_primeFactors hp1
        have hp2_pr := Nat.prime_of_mem_primeFactors hp2
        have hp1_m : p1 ∣ m := (Nat.dvd_of_mem_primeFactors hp1).trans ham
        have hp2_m : p2 ∣ m := (Nat.dvd_of_mem_primeFactors hp2).trans ham
        have hmul_dvd : p1 * p2 ∣ a := ((Nat.coprime_primes hp1_pr hp2_pr).mpr hne).mul_dvd_of_dvd_of_dvd
          (Nat.dvd_of_mem_primeFactors hp1) (Nat.dvd_of_mem_primeFactors hp2)
        have hmul_le : (p1 : ℝ) * (p2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
          (by exact_mod_cast (Nat.le_of_dvd ha'.1 hmul_dvd).trans ha'.2.1 : ((p1 * p2 : ℕ) : ℝ) ≤ (R0 : ℝ)).trans hR0_hi |>
            fun h => by push_cast at h; exact h
        have hmq_ne : m / q1 ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hm_pos hq1_dvd) hq1_pr.pos).ne'
        have hgt_p : ∀ p : ℕ, p.Prime → p ∣ m → (p = q1 → (X : ℝ) ^ ((1 : ℝ) / 25) < (p : ℝ)) ∧
            (p ≠ q1 → (X : ℝ) ^ ((11 : ℝ) / 50) < (p : ℝ)) := fun p hpp hpm => by
          refine ⟨fun h => h ▸ hq1_lo, fun hne' => hrough p (Nat.mem_primeFactors.mpr ⟨hpp, ?_, hmq_ne⟩)⟩
          have hcop := (Nat.coprime_primes hpp hq1_pr).mpr hne'
          exact hcop.dvd_of_dvd_mul_left ((Nat.mul_div_cancel' hq1_dvd).symm ▸ hpm)
        have hgt_prod : (X : ℝ) ^ ((13 : ℝ) / 50) < (p1 : ℝ) * (p2 : ℝ) := by
          by_cases h1q : p1 = q1
          · have h2ne : p2 ≠ q1 := fun h => hne (h1q.trans h.symm)
            have b1 := (hgt_p p1 hp1_pr hp1_m).1 h1q
            have b2 := (hgt_p p2 hp2_pr hp2_m).2 h2ne
            calc (X : ℝ) ^ ((13 : ℝ) / 50) = (X : ℝ) ^ ((1 : ℝ) / 25) * (X : ℝ) ^ ((11 : ℝ) / 50) := by
                  rw [← Real.rpow_add hXpos]; norm_num
              _ < (p1 : ℝ) * (p2 : ℝ) := mul_lt_mul'' b1 b2 (Real.rpow_nonneg hXpos.le _) (Real.rpow_nonneg hXpos.le _)
          · by_cases h2q : p2 = q1
            · have b1 := (hgt_p p1 hp1_pr hp1_m).2 h1q
              have b2 := (hgt_p p2 hp2_pr hp2_m).1 h2q
              calc (X : ℝ) ^ ((13 : ℝ) / 50) = (X : ℝ) ^ ((11 : ℝ) / 50) * (X : ℝ) ^ ((1 : ℝ) / 25) := by
                    rw [← Real.rpow_add hXpos]; norm_num
                _ < (p1 : ℝ) * (p2 : ℝ) := mul_lt_mul'' b1 b2 (Real.rpow_nonneg hXpos.le _) (Real.rpow_nonneg hXpos.le _)
            · have b1 := (hgt_p p1 hp1_pr hp1_m).2 h1q
              have b2 := (hgt_p p2 hp2_pr hp2_m).2 h2q
              have hle2 : (X : ℝ) ^ ((13 : ℝ) / 50) ≤ (X : ℝ) ^ ((22 : ℝ) / 50) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
              calc (X : ℝ) ^ ((13 : ℝ) / 50) ≤ (X : ℝ) ^ ((22 : ℝ) / 50) := hle2
                _ = (X : ℝ) ^ ((11 : ℝ) / 50) * (X : ℝ) ^ ((11 : ℝ) / 50) := by rw [← Real.rpow_add hXpos]; norm_num
                _ < (p1 : ℝ) * (p2 : ℝ) := mul_lt_mul'' b1 b2 (Real.rpow_nonneg hXpos.le _) (Real.rpow_nonneg hXpos.le _)
        have hlt_exp : (X : ℝ) ^ ((1 : ℝ) / 4) < (X : ℝ) ^ ((13 : ℝ) / 50) :=
          Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (show 1 < X by omega)) (by norm_num)
        linarith
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp (le_antisymm hcard_le1 hcard_ge1)
      have ha_eq_p : a = p := by
        rw [← Nat.prod_primeFactors_of_squarefree ha'.2.2.1, hp_eq, Finset.prod_singleton]
      subst ha_eq_p
      have hpp : a.Prime := Nat.prime_of_mem_primeFactors (by rw [hp_eq]; exact Finset.mem_singleton_self a)
      by_cases haq : a = q1
      · exact Or.inr (Or.inl haq)
      · right; right
        have hcop := (Nat.coprime_primes hpp hq1_pr).mpr haq
        have hdvd_mq : a ∣ m / q1 := hcop.dvd_of_dvd_mul_left ((Nat.mul_div_cancel' hq1_dvd).symm ▸ ham)
        exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hdvd_mq, (Nat.div_pos (Nat.le_of_dvd hm_pos hq1_dvd) hq1_pr.pos).ne'⟩, ha'.2.1⟩
  -- Step 2: Bound `selbergPhi W' R0 p` for any prime `p ∈ CoordSqf R0 W'` with `p > X^c` and `p ≥ 20000`
  have hphi_bound : ∀ {p : ℕ} {c : ℝ}, 0 < c → c < 1 / 4 → p.Prime → p ∈ TZPS.CoordSqf R0 W' →
      (X : ℝ) ^ c < (p : ℝ) → 20000 ≤ p →
      -(1 - 4 * c + 4 / (10 ^ 4 : ℝ)) ≤ selbergPhi W' R0 p := by
    intro p c hc0 hc4 hpp hp_mem hp_lo hp_big
    rw [selbergPhi_prime_eq hW2 hp_mem hpp]
    have hp_le : p ≤ R0 := (TZPS.mem_CoordSqf_iff.mp hp_mem).2.1
    have hu_pos : 1 ≤ R0 / p := Nat.div_pos hp_le hpp.pos
    have hu_le : R0 / p ≤ R0 := Nat.div_le_self R0 p
    have hH2_num : H2 (p * W') (R0 / p) ≤
        (1 + 1 / (10 ^ 4 : ℝ)) * ((W'.totient : ℝ) / (W' : ℝ)) * (((1 / 4 - c) + 2 / (10 ^ 5 : ℝ)) * Real.log (X : ℝ)) := by
      have h1 := H2_mul_le (p := p) (W' := W') (u := R0 / p)
      have h2 := hH2_hi (R0 / p) hu_pos hu_le
      have hdiv_le : ((R0 / p : ℕ) : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4 - c) := by
        have hnat : ((R0 / p : ℕ) : ℝ) * (p : ℝ) ≤ (R0 : ℝ) := by exact_mod_cast Nat.div_mul_le_self R0 p
        have h3 : ((R0 / p : ℕ) : ℝ) ≤ (R0 : ℝ) / (p : ℝ) := (le_div_iff₀ (by exact_mod_cast hpp.pos)).mpr hnat
        calc ((R0 / p : ℕ) : ℝ) ≤ (R0 : ℝ) / (p : ℝ) := h3
          _ ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / (X : ℝ) ^ c :=
              div_le_div₀ (Real.rpow_nonneg hXpos.le _) hR0_hi (Real.rpow_pos_of_pos hXpos c) hp_lo.le
          _ = (X : ℝ) ^ ((1 : ℝ) / 4 - c) := (Real.rpow_sub hXpos _ _).symm
      have hlog_u : Real.log ((R0 / p : ℕ) : ℝ) ≤ (1 / 4 - c) * Real.log (X : ℝ) := by
        have h3 := Real.log_le_log (by exact_mod_cast hu_pos) hdiv_le
        rwa [Real.log_rpow hXpos] at h3
      have h1_le : (1 : ℝ) ≤ Real.log (X : ℝ) / (10 ^ 5 : ℝ) := by linarith
      refine (h1.trans h2).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      linarith
    have hratio : H2 (p * W') (R0 / p) / H2 W' R0 ≤ (1 + 1 / (10 ^ 4 : ℝ)) * ((1 / 4 - c) + 2 / (10 ^ 5 : ℝ)) / (24999 / 100000 : ℝ) := by
      have hden_pos : (0 : ℝ) < (24999 / 100000 : ℝ) * ((W'.totient : ℝ) / (W' : ℝ)) * Real.log (X : ℝ) := by positivity
      have h1 := div_le_div₀ (by positivity) hH2_num hden_pos hH2_lo
      refine h1.trans_eq ?_
      field_simp [hW_rat_pos.ne', hlogX_pos.ne']
    have hp_rat : (p.totient : ℝ) / (TZPS.totient2 p : ℝ) ≤ 1 + 1 / (10 ^ 4 : ℝ) := by
      rw [Nat.totient_prime hpp]
      have ht2 : TZPS.totient2 p = p - 2 := by unfold TZPS.totient2; rw [hpp.primeFactors, Finset.prod_singleton]
      rw [ht2, Nat.cast_sub hpp.one_le, Nat.cast_sub hpp.two_le, Nat.cast_one, Nat.cast_two]
      have hpR : (20000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_big
      rw [div_le_iff₀ (by linarith)]; linarith
    have hH2_nn : 0 ≤ H2 (p * W') (R0 / p) / H2 W' R0 :=
      div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hH2_pos.le
    have hprod := mul_le_mul hp_rat hratio hH2_nn (by positivity)
    have hnum_le : (1 + 1 / (10 ^ 4 : ℝ)) * ((1 + 1 / (10 ^ 4 : ℝ)) * (1 / 4 - c + 2 / (10 ^ 5 : ℝ)) / (24999 / 100000 : ℝ)) ≤
        1 - 4 * c + 4 / (10 ^ 4 : ℝ) := by
      have h1 : (1 / 4 : ℝ) - c ≤ 1 / 4 := by linarith
      nlinarith
    linarith
  -- Step 3: Evaluate the divisor sum over `{1, q1}` or `{1, q1, p1}`
  have h1_mem : (1 : ℕ) ∈ TZPS.CoordSqf R0 W' :=
    TZPS.mem_CoordSqf_iff.mpr ⟨le_rfl, hR0, squarefree_one, Nat.coprime_one_left W'⟩
  have hq1_mem : q1 ∈ TZPS.CoordSqf R0 W' :=
    TZPS.mem_CoordSqf_iff.mpr ⟨hq1_pr.one_le, hq1_le, hq1_pr.squarefree, hm_cop.coprime_dvd_left hq1_dvd⟩
  have hq1_ne1 : q1 ≠ 1 := hq1_pr.ne_one
  have hq1_bd := hphi_bound (c := 1 / 25) (by norm_num) (by norm_num) hq1_pr hq1_mem hq1_lo hq1_big
  have hsum_ge : (39 : ℝ) / 1000 ≤ ∑ a ∈ TZPS.CoordSqf R0 W', if a ∣ m then selbergPhi W' R0 a else 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsmall_card with h0 | h1
    · have hemp := Finset.card_eq_zero.mp h0
      have hsub : (TZPS.CoordSqf R0 W').filter (fun a => a ∣ m) = {1, q1} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨ha, ham⟩
          rcases ha_prime_or_one a ha ham with rfl | rfl | hp
          · exact Or.inl rfl
          · exact Or.inr rfl
          · rw [hemp] at hp; exact absurd hp (Finset.notMem_empty a)
        · rintro (rfl | rfl)
          · exact ⟨h1_mem, one_dvd m⟩
          · exact ⟨hq1_mem, hq1_dvd⟩
      rw [← Finset.sum_filter, hsub, Finset.sum_pair hq1_ne1.symm, selbergPhi_one hW2 hR0]
      linarith
    · obtain ⟨p1, hp1_eq⟩ := Finset.card_eq_one.mp h1
      have hp1_in : p1 ∈ (m / q1).primeFactors.filter (fun p => p ≤ R0) := by rw [hp1_eq]; exact Finset.mem_singleton_self p1
      have hp1_pf := (Finset.mem_filter.mp hp1_in).1
      have hp1_pr : p1.Prime := Nat.prime_of_mem_primeFactors hp1_pf
      have hp1_le : p1 ≤ R0 := (Finset.mem_filter.mp hp1_in).2
      have hp1_lo : (X : ℝ) ^ ((11 : ℝ) / 50) < (p1 : ℝ) := hrough p1 hp1_pf
      have hp1_dvd : p1 ∣ m := (Nat.dvd_of_mem_primeFactors hp1_pf).trans ⟨q1, by rw [mul_comm, Nat.mul_div_cancel' hq1_dvd]⟩
      have hp1_mem : p1 ∈ TZPS.CoordSqf R0 W' :=
        TZPS.mem_CoordSqf_iff.mpr ⟨hp1_pr.one_le, hp1_le, hp1_pr.squarefree, hm_cop.coprime_dvd_left hp1_dvd⟩
      have hp1_ne1 : p1 ≠ 1 := hp1_pr.ne_one
      have hp1_neq1 : p1 ≠ q1 := fun heq => by
        subst heq
        have hcop := TZPS.coprime_div_of_squarefree hm_sqf hq1_dvd
        exact hq1_pr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl _) (Nat.dvd_of_mem_primeFactors hp1_pf))
      have hp1_big : 20000 ≤ p1 := by
        have : (20000 : ℝ) < (p1 : ℝ) := lt_of_le_of_lt hXb_big hp1_lo
        exact_mod_cast this.le
      have hp1_bd := hphi_bound (c := 11 / 50) (by norm_num) (by norm_num) hp1_pr hp1_mem hp1_lo hp1_big
      have hsub : (TZPS.CoordSqf R0 W').filter (fun a => a ∣ m) = {1, q1, p1} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨ha, ham⟩
          rcases ha_prime_or_one a ha ham with rfl | rfl | hp
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · rw [hp1_eq, Finset.mem_singleton] at hp; exact Or.inr (Or.inr hp)
        · rintro (rfl | rfl | rfl)
          · exact ⟨h1_mem, one_dvd m⟩
          · exact ⟨hq1_mem, hq1_dvd⟩
          · exact ⟨hp1_mem, hp1_dvd⟩
      rw [← Finset.sum_filter, hsub, Finset.sum_insert (by simp [hq1_ne1.symm, hp1_ne1.symm]),
          Finset.sum_pair hp1_neq1.symm, selbergPhi_one hW2 hR0]
      linarith
  unfold selbergSq
  exact pow_le_pow_left₀ (by norm_num) hsum_ge 2

private lemma sum_inv_totient_lcm_CoordSqf_le {W' R0 D : ℕ}
    (hW1 : 1 ≤ W') (hW2 : 2 ∣ W') (hR0 : 1 ≤ R0) (hD : 4 ≤ D)
    (hW_lo : ∀ p : ℕ, p.Prime → p ≤ D → p ∣ W')
    (hlog_small : Real.log (R0 : ℝ) / ((D : ℝ) * Real.log (D : ℝ)) ≤ 1 / 2) :
    (∑ a1 ∈ TZPS.CoordSqf R0 W', ∑ a2 ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / ((Nat.lcm a1 a2).totient : ℝ)) ≤
      8 * (Real.log (R0 : ℝ) + 1) ^ 3 := by
  -- Bound `∑_{x ∈ CoordSqf R0 W'} 1/φ(x) ≤ 2 * (log R0 + 1)`
  have hS1 : (∑ x ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / (x.totient : ℝ)) ≤ 2 * (Real.log (R0 : ℝ) + 1) := by
    have hpt : ∀ x ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / (x.totient : ℝ) ≤ 2 * ((1 : ℝ) / (x : ℝ)) := fun x hx => by
      obtain ⟨hx1, hxR, _, hcopx⟩ := TZPS.mem_CoordSqf_iff.mp hx
      have hrough : ∀ p ∈ x.primeFactors, D < p := fun p hp => by
        by_contra hle
        exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
          (hcopx.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (hW_lo p (Nat.prime_of_mem_primeFactors hp) (by omega)))
      have h1 := self_div_totient_le_exp hx1 hxR (by omega : 2 ≤ D) hrough
      have hexp2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have ha := Real.add_one_le_exp (-(1 / 2 : ℝ))
        have heinv : 1 / 2 ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by rw [← Real.exp_neg]; linarith
        have hm := mul_le_mul_of_nonneg_left heinv (Real.exp_pos (1 / 2 : ℝ)).le
        rw [mul_inv_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne'] at hm; linarith
      have hrat : (x : ℝ) / (x.totient : ℝ) ≤ 2 := h1.trans ((Real.exp_le_exp.mpr hlog_small).trans hexp2)
      have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
      have hphi_pos : (0 : ℝ) < (x.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hx1
      rw [mul_one_div, div_le_div_iff₀ hphi_pos hx_pos, one_mul]
      exact (div_le_iff₀ hphi_pos).mp hrat
    have hsub : TZPS.CoordSqf R0 W' ⊆ Finset.Icc 1 R0 := fun x hx => by
      obtain ⟨h1, h2, _, _⟩ := TZPS.mem_CoordSqf_iff.mp hx; exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    calc (∑ x ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / (x.totient : ℝ))
        ≤ ∑ x ∈ TZPS.CoordSqf R0 W', 2 * ((1 : ℝ) / (x : ℝ)) := Finset.sum_le_sum hpt
      _ = 2 * ∑ x ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / (x : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑ x ∈ Finset.Icc 1 R0, (1 : ℝ) / (x : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
      _ ≤ 2 * (Real.log (R0 : ℝ) + 1) := mul_le_mul_of_nonneg_left (harmonic_le_log_add_one hR0) (by norm_num)
  -- Expand `1 / φ(lcm(a1, a2)) = (∑_{g | a1, g | a2} φ₂(g)) / (φ(a1) * φ(a2))` and swap `g` outside
  have hexp : ∀ a1 ∈ TZPS.CoordSqf R0 W', ∀ a2 ∈ TZPS.CoordSqf R0 W',
      (1 : ℝ) / ((Nat.lcm a1 a2).totient : ℝ) =
        ∑ g ∈ TZPS.CoordSqf R0 W', if g ∣ a1 ∧ g ∣ a2 then
          (TZPS.totient2 g : ℝ) / (((a1.totient : ℝ) * (a2.totient : ℝ))) else 0 := fun a1 ha1 a2 ha2 => by
    have h1 := TZPS.mem_CoordSqf_iff.mp ha1
    have h2 := TZPS.mem_CoordSqf_iff.mp ha2
    rw [← Finset.sum_filter, ← Finset.sum_div]
    have hfeq : (TZPS.CoordSqf R0 W').filter (fun g => g ∣ a1 ∧ g ∣ a2) = (Nat.gcd a1 a2).divisors := by
      ext g; simp only [Finset.mem_filter, TZPS.mem_CoordSqf_iff, Nat.mem_divisors, Nat.dvd_gcd_iff]
      have hgpos : 0 < Nat.gcd a1 a2 := Nat.gcd_pos_of_pos_left a2 h1.1
      constructor
      · rintro ⟨_, h1g, h2g⟩; exact ⟨⟨h1g, h2g⟩, hgpos.ne'⟩
      · rintro ⟨⟨h1g, h2g⟩, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h1g h1.1, (Nat.le_of_dvd h1.1 h1g).trans h1.2.1,
          TZPS.squarefree_of_dvd h1.2.2.1 h1g, h1.2.2.2.coprime_dvd_left h1g⟩, h1g, h2g⟩
    rw [hfeq]
    have hsqg : Squarefree (Nat.gcd a1 a2) := TZPS.squarefree_of_dvd h1.2.2.1 (Nat.gcd_dvd_left a1 a2)
    have hge3 : ∀ p ∈ (Nat.gcd a1 a2).primeFactors, 3 ≤ p := fun p hp => by
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpa1 : p ∣ a1 := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left a1 a2)
      have hne2 : p ≠ 2 := fun h => by
        subst h; exact Nat.prime_two.not_dvd_one (h1.2.2.2.gcd_eq_one ▸ Nat.dvd_gcd hpa1 hW2)
      have := hpp.two_le; omega
    have hsum_t2 : (∑ g ∈ (Nat.gcd a1 a2).divisors, (TZPS.totient2 g : ℝ)) = ((Nat.gcd a1 a2).totient : ℝ) := by
      exact_mod_cast TZPS.sum_divisors_totient2 hsqg hge3
    rw [hsum_t2]
    -- `φ(gcd) * φ(lcm) = φ(a1) * φ(a2)` for squarefree `a1, a2`
    have hgl : ((Nat.gcd a1 a2).totient : ℝ) * ((Nat.lcm a1 a2).totient : ℝ) = (a1.totient : ℝ) * (a2.totient : ℝ) := by
      set g := Nat.gcd a1 a2
      have hga : g ∣ a1 := Nat.gcd_dvd_left a1 a2
      have hgb : g ∣ a2 := Nat.gcd_dvd_right a1 a2
      have hca : Nat.Coprime g (a1 / g) := TZPS.coprime_div_of_squarefree h1.2.2.1 hga
      have hcb : Nat.Coprime g (a2 / g) := TZPS.coprime_div_of_squarefree h2.2.2.1 hgb
      have hab : Nat.Coprime (a1 / g) (a2 / g) := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left a2 h1.1)
      have hlcm : Nat.lcm a1 a2 = g * ((a1 / g) * (a2 / g)) := by
        have hm1 := Nat.gcd_mul_lcm a1 a2
        have hm2 : g * (g * ((a1 / g) * (a2 / g))) = a1 * a2 := by
          calc g * (g * ((a1 / g) * (a2 / g))) = (g * (a1 / g)) * (g * (a2 / g)) := by ring
            _ = a1 * a2 := by rw [Nat.mul_div_cancel' hga, Nat.mul_div_cancel' hgb]
        exact Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left a2 h1.1) (hm1.trans hm2.symm)
      have hnat : g.totient * (Nat.lcm a1 a2).totient = a1.totient * a2.totient := by
        rw [hlcm, Nat.totient_mul (hca.mul_right hcb), Nat.totient_mul hab]
        have hta : a1.totient = g.totient * (a1 / g).totient := by conv_lhs => rw [← Nat.mul_div_cancel' hga]; exact Nat.totient_mul hca
        have htb : a2.totient = g.totient * (a2 / g).totient := by conv_lhs => rw [← Nat.mul_div_cancel' hgb]; exact Nat.totient_mul hcb
        rw [hta, htb]; ring
      exact_mod_cast hnat
    have ha1_ne : (a1.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr h1.1).ne'
    have ha2_ne : (a2.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr h2.1).ne'
    have hl_ne : ((Nat.lcm a1 a2).totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero h1.2.2.1.ne_zero h2.2.2.1.ne_zero))).ne'
    field_simp [ha1_ne, ha2_ne, hl_ne]; linarith
  rw [Finset.sum_congr rfl fun a1 ha1 => Finset.sum_congr rfl fun a2 ha2 => hexp a1 ha1 a2 ha2]
  have hswap : (∑ a1 ∈ TZPS.CoordSqf R0 W', ∑ a2 ∈ TZPS.CoordSqf R0 W', ∑ g ∈ TZPS.CoordSqf R0 W',
        if g ∣ a1 ∧ g ∣ a2 then (TZPS.totient2 g : ℝ) / ((a1.totient : ℝ) * (a2.totient : ℝ)) else 0) =
      ∑ g ∈ TZPS.CoordSqf R0 W', (TZPS.totient2 g : ℝ) *
        (∑ a ∈ (TZPS.CoordSqf R0 W').filter (fun a => g ∣ a), (1 : ℝ) / (a.totient : ℝ)) ^ 2 := by
    have h1 : (∑ a1 ∈ TZPS.CoordSqf R0 W', ∑ a2 ∈ TZPS.CoordSqf R0 W', ∑ g ∈ TZPS.CoordSqf R0 W',
          if g ∣ a1 ∧ g ∣ a2 then (TZPS.totient2 g : ℝ) / ((a1.totient : ℝ) * (a2.totient : ℝ)) else 0) =
        ∑ a1 ∈ TZPS.CoordSqf R0 W', ∑ g ∈ TZPS.CoordSqf R0 W', ∑ a2 ∈ TZPS.CoordSqf R0 W',
          if g ∣ a1 ∧ g ∣ a2 then (TZPS.totient2 g : ℝ) / ((a1.totient : ℝ) * (a2.totient : ℝ)) else 0 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    have hstep : (∑ a1 ∈ TZPS.CoordSqf R0 W', ∑ a2 ∈ TZPS.CoordSqf R0 W',
          if g ∣ a1 ∧ g ∣ a2 then (TZPS.totient2 g : ℝ) / ((a1.totient : ℝ) * (a2.totient : ℝ)) else 0) =
        ∑ a1 ∈ (TZPS.CoordSqf R0 W').filter (fun a => g ∣ a),
          ∑ a2 ∈ (TZPS.CoordSqf R0 W').filter (fun a => g ∣ a),
            (TZPS.totient2 g : ℝ) / ((a1.totient : ℝ) * (a2.totient : ℝ)) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a1 _ => ?_
      by_cases hg1 : g ∣ a1
      · simp only [hg1, true_and, ↓reduceIte, ← Finset.sum_filter]
      · simp [hg1]
    rw [hstep]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun a2 _ => by ring
  rw [hswap]
  have hinner_le : ∀ g ∈ TZPS.CoordSqf R0 W',
      (∑ a ∈ (TZPS.CoordSqf R0 W').filter (fun a => g ∣ a), (1 : ℝ) / (a.totient : ℝ)) ≤
        (1 / (g.totient : ℝ)) * ∑ b ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / (b.totient : ℝ) := fun g hg => by
    have hg' := TZPS.mem_CoordSqf_iff.mp hg
    have hpt : ∀ a ∈ (TZPS.CoordSqf R0 W').filter (fun a => g ∣ a),
        (1 : ℝ) / (a.totient : ℝ) = (1 / (g.totient : ℝ)) * ((1 : ℝ) / ((a / g).totient : ℝ)) := fun a ha => by
      have ha' := TZPS.mem_CoordSqf_iff.mp (Finset.mem_filter.mp ha).1
      have hga := (Finset.mem_filter.mp ha).2
      have hcop := TZPS.coprime_div_of_squarefree ha'.2.2.1 hga
      have htot : (a.totient : ℝ) = (g.totient : ℝ) * ((a / g).totient : ℝ) := by
        conv_lhs => rw [← Nat.mul_div_cancel' hga]
        exact_mod_cast Nat.totient_mul hcop
      rw [htot, one_div_mul_one_div]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub : ((TZPS.CoordSqf R0 W').filter (fun a => g ∣ a)).image (fun a => a / g) ⊆ TZPS.CoordSqf R0 W' := by
      intro b hb; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      have ha' := TZPS.mem_CoordSqf_iff.mp (Finset.mem_filter.mp ha).1
      have hga := (Finset.mem_filter.mp ha).2
      have hdvd : a / g ∣ a := ⟨g, by rw [mul_comm, Nat.mul_div_cancel' hga]⟩
      exact TZPS.mem_CoordSqf_iff.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha'.1 hga) hg'.1,
        (Nat.div_le_self _ _).trans ha'.2.1, TZPS.squarefree_of_dvd ha'.2.2.1 hdvd, ha'.2.2.2.coprime_dvd_left hdvd⟩
    have hinj : Set.InjOn (fun a : ℕ => a / g) (((TZPS.CoordSqf R0 W').filter (fun a => g ∣ a)) : Set ℕ) := by
      intro a1 ha1 a2 ha2 heq; dsimp only at heq
      rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp (Finset.mem_coe.mp ha1)).2,
          ← Nat.mul_div_cancel' (Finset.mem_filter.mp (Finset.mem_coe.mp ha2)).2, heq]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun b : ℕ => (1 : ℝ) / (b.totient : ℝ)) fun _ _ _ => by positivity
    rwa [Finset.sum_image hinj] at hle
  have hS1_nn : 0 ≤ ∑ b ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / (b.totient : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have hsum_le : (∑ g ∈ TZPS.CoordSqf R0 W', (TZPS.totient2 g : ℝ) *
        (∑ a ∈ (TZPS.CoordSqf R0 W').filter (fun a => g ∣ a), (1 : ℝ) / (a.totient : ℝ)) ^ 2) ≤
      (∑ b ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / (b.totient : ℝ)) ^ 3 := by
    calc _ ≤ ∑ g ∈ TZPS.CoordSqf R0 W', (1 / (g.totient : ℝ)) * (∑ b ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / (b.totient : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun g hg => ?_
          have hg' := TZPS.mem_CoordSqf_iff.mp hg
          have ht2_le : (TZPS.totient2 g : ℝ) ≤ (g.totient : ℝ) := by exact_mod_cast TZPS.totient2_le_totient hg'.2.2.1
          have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (hinner_le g hg) 2
          rw [mul_pow, one_div_pow] at hsq
          have h1 := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) (TZPS.totient2 g))
          have hphi_pos : (0 : ℝ) < (g.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hg'.1
          have hrat : (TZPS.totient2 g : ℝ) * (1 / (g.totient : ℝ) ^ 2) ≤ 1 / (g.totient : ℝ) := by
            rw [mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hphi_pos) hphi_pos, one_mul, sq]
            exact mul_le_mul_of_nonneg_right ht2_le hphi_pos.le
          have h2 := mul_le_mul_of_nonneg_right hrat (sq_nonneg (∑ b ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / (b.totient : ℝ)))
          linarith only [h1, h2,
            show (TZPS.totient2 g : ℝ) * (1 / (g.totient : ℝ) ^ 2 * (∑ b ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / (b.totient : ℝ)) ^ 2) =
              ((TZPS.totient2 g : ℝ) * (1 / (g.totient : ℝ) ^ 2)) * (∑ b ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / (b.totient : ℝ)) ^ 2 by ring]
      _ = (∑ b ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / (b.totient : ℝ)) ^ 3 := by rw [← Finset.sum_mul]; ring
  have hpow := pow_le_pow_left₀ hS1_nn hS1 3
  linarith only [hsum_le, hpow, show (2 * (Real.log (R0 : ℝ) + 1)) ^ 3 = 8 * (Real.log (R0 : ℝ) + 1) ^ 3 by ring]

/-- Upper bound on `T_main = ∑ Λ(n + h i) * wPair(n) * selbergSq W' R0 (n + h j)` using
`wij_sum_vonMangoldt_mod_approx`, `Q2Gen_cop_diff_le`, and `WAsymp.selbergPhi_quad_eq`. -/
lemma T_main_upper_bound {K R zStar Wbad W' R0 D X v0 : ℕ} {h : Fin K → ℕ} {i j : Fin K}
    (hij : i ≠ j) (hWb : 1 ≤ Wbad) (hR : 1 ≤ R) (hX3 : 3 ≤ X) (hhX : h i ≤ X)
    (hW'_pos : 1 ≤ W') (hW2 : 2 ∣ W') (hW3 : 3 ∣ W') (hW'_dvd : W' ∣ Wz zStar Wbad)
    (hR0 : 2 ≤ R0) (hD : 4 ≤ D)
    (hW_lo : ∀ p : ℕ, p.Prime → p ≤ D → p ∣ W')
    (hlog_small : Real.log (R0 : ℝ) / ((D : ℝ) * Real.log (D : ℝ)) ≤ 1 / 2)
    (hz : 10 ^ 10 * (K * K + 1) ≤ zStar)
    (hzR : (10 ^ 9 : ℝ) * Real.log (R : ℝ) ≤ (zStar : ℝ))
    (hPq_R0 : 100 * (K + 1) * (Nat.log 2 (R0 ^ 2) + 1) ≤ zStar)
    (hv0_cop : Nat.Coprime (v0 + h i) W')
    (hdiff : ∀ u v : Fin K, u ≠ v → ∀ p : ℕ, p.Prime → p ∣ Int.natAbs ((h u : ℤ) - (h v : ℤ)) → p ∣ W')
    {C_grh : ℝ} (hC_grh : 0 < C_grh)
    (hgrh : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (y : (Fin K → ℕ) → ℝ)
    (hy_supp : ∀ r, r ∉ TZPS.TupleBox K R (Wz zStar Wbad) → y r = 0)
    (hy_nn : ∀ r, 0 ≤ y r)
    (hy_dec : ∀ r c : Fin K → ℕ, (∀ ℓ, 1 ≤ c ℓ) → y (fun ℓ => r ℓ * c ℓ) ≤ y r)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ d ∈ TZPS.TupleBox K R (Wz zStar Wbad), |TZPS.lambdaOfY K R (Wz zStar Wbad) y d| ≤ B) :
    (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W'),
        ArithmeticFunction.vonMangoldt (n + h i) * wPair R (Wz zStar Wbad) h i j (TZPS.lambdaOfY K R (Wz zStar Wbad) y) n *
          selbergSq W' R0 (n + h j)) ≤
      ((X : ℝ) / ((W'.totient : ℝ) * H2 W' R0)) *
        Q2Gen R (Wz zStar Wbad) ({i, j} : Finset (Fin K)) 1 (TZPS.lambdaOfY K R (Wz zStar Wbad) y) +
      ((X : ℝ) / (W'.totient : ℝ)) *
        (663552 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) * (Real.log (R0 : ℝ) + 1) ^ 7 / (zStar : ℝ)) *
        D2_pair R (Wz zStar Wbad) i j y +
      81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 * ((TZPS.TupleBox K R (Wz zStar Wbad)).card : ℝ) ^ 2 * B ^ 2 *
        (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (R0 : ℝ) ^ 2 * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) := by
  set W := Wz zStar Wbad
  set lam := TZPS.lambdaOfY K R W y
  set Qpair := Q2Gen R W ({i, j} : Finset (Fin K)) 1 lam
  -- Step 1: Expand `selbergSq` and swap sums
  have hexp : (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W'),
        ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n * selbergSq W' R0 (n + h j)) =
      ∑ a1 ∈ TZPS.CoordSqf R0 W', ∑ a2 ∈ TZPS.CoordSqf R0 W',
        selbergPhi W' R0 a1 * selbergPhi W' R0 a2 *
          ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ Nat.lcm a1 a2 ∣ n + h j),
            ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n := by
    have hpt : ∀ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W'),
        ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n * selbergSq W' R0 (n + h j) =
        ∑ a1 ∈ TZPS.CoordSqf R0 W', ∑ a2 ∈ TZPS.CoordSqf R0 W',
          if Nat.lcm a1 a2 ∣ n + h j then
            selbergPhi W' R0 a1 * selbergPhi W' R0 a2 * (ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n)
          else 0 := fun n _ => by
      unfold selbergSq; rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a1 _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a2 _ => ?_
      have hiff : (a1 ∣ n + h j ∧ a2 ∣ n + h j) ↔ Nat.lcm a1 a2 ∣ n + h j :=
        ⟨fun ⟨h1, h2⟩ => Nat.lcm_dvd h1 h2, fun h => ⟨(Nat.dvd_lcm_left _ _).trans h, (Nat.dvd_lcm_right _ _).trans h⟩⟩
      by_cases h1 : a1 ∣ n + h j <;> by_cases h2 : a2 ∣ n + h j
      · rw [if_pos h1, if_pos h2, if_pos (hiff.mp ⟨h1, h2⟩)]; ring
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (hiff.mpr h).2)]; ring
      · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h).1)]; ring
      · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h).1)]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a1 _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n; simp only [Finset.mem_filter]; tauto
  rw [hexp]
  -- Step 2: Apply `wij_sum_vonMangoldt_mod_approx` + `Q2Gen_cop_diff_le` termwise
  set ErrG := ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
    (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (R0 : ℝ) ^ 2 * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2)
  set ErrP := 1024 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) / (zStar : ℝ) * D2_pair R W i j y
  have hterm : ∀ a1 ∈ TZPS.CoordSqf R0 W', ∀ a2 ∈ TZPS.CoordSqf R0 W',
      selbergPhi W' R0 a1 * selbergPhi W' R0 a2 *
        (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ Nat.lcm a1 a2 ∣ n + h j),
          ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n) ≤
      ((X : ℝ) / (W'.totient : ℝ)) * Qpair * (selbergPhi W' R0 a1 * selbergPhi W' R0 a2 / ((Nat.lcm a1 a2).totient : ℝ)) +
      ((X : ℝ) / (W'.totient : ℝ)) * ErrP * (81 * (Real.log (R0 : ℝ) + 1) ^ 4) * (1 / ((Nat.lcm a1 a2).totient : ℝ)) +
      81 * (Real.log (R0 : ℝ) + 1) ^ 4 * ErrG := fun a1 ha1 a2 ha2 => by
    have h1 := TZPS.mem_CoordSqf_iff.mp ha1
    have h2 := TZPS.mem_CoordSqf_iff.mp ha2
    set q := Nat.lcm a1 a2
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (Nat.lcm_ne_zero h1.2.2.1.ne_zero h2.2.2.1.ne_zero)
    have hqW' : Nat.Coprime q W' :=
      (h1.2.2.2.mul_left h2.2.2.2).coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    have hq_le : q ≤ R0 ^ 2 := by
      have hd := Nat.le_of_dvd (Nat.mul_pos h1.1 h2.1) (Nat.lcm_dvd (dvd_mul_right a1 a2) (dvd_mul_left a2 a1))
      rw [sq]; exact hd.trans (Nat.mul_le_mul h1.2.1 h2.2.1)
    have hgrh_q := wij_sum_vonMangoldt_mod_approx hij hX3 hhX hW'_pos hW'_dvd hq_pos hqW' hv0_cop hdiff hC_grh hgrh lam hB_nn hB
    have hgrh_le : ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
          (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (q : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) ≤ ErrG := by
      dsimp only [ErrG]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hlog_le : Real.log (6 * (W' : ℝ) * (q : ℝ) * (R : ℝ) ^ 2 * (X : ℝ)) ≤
          Real.log (6 * (W' : ℝ) * (R0 : ℝ) ^ 2 * (R : ℝ) ^ 2 * (X : ℝ)) := by
        refine Real.log_le_log (by positivity) ?_
        have hqR : (q : ℝ) ≤ (R0 : ℝ) ^ 2 := by exact_mod_cast hq_le
        have hfac : 0 ≤ 6 * (W' : ℝ) * ((R : ℝ) ^ 2 * (X : ℝ)) := by positivity
        nlinarith only [mul_le_mul_of_nonneg_right hqR hfac]
      have hlog_nn : 0 ≤ Real.log (6 * (W' : ℝ) * (q : ℝ) * (R : ℝ) ^ 2 * (X : ℝ)) := by
        have h1W : (1 : ℝ) ≤ (W' : ℝ) := by exact_mod_cast hW'_pos
        have h1q : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
        have h1R : (1 : ℝ) ≤ (R : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hR)
        have h1X : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
        have hp1 : (1 : ℝ) ≤ (W' : ℝ) * (q : ℝ) := one_le_mul_of_one_le_of_one_le h1W h1q
        have hp2 : (1 : ℝ) ≤ (W' : ℝ) * (q : ℝ) * (R : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hp1 h1R
        exact Real.log_nonneg (by nlinarith)
      have hsq := pow_le_pow_left₀ hlog_nn hlog_le 2
      linarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * C_grh * Real.sqrt (3 * (X : ℝ)))]
    -- Bound `(q.primeFactors.filter (zStar < ·)).card ≤ Nat.log 2 (R0 ^ 2) + 1`
    have hPq_le : (q.primeFactors.filter (fun p => zStar < p)).card ≤ Nat.log 2 (R0 ^ 2) + 1 := by
      have hsub := Finset.card_le_card (Finset.filter_subset (fun p => zStar < p) q.primeFactors)
      have hpow : 2 ^ q.primeFactors.card ≤ q := by
        calc 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by simp
          _ ≤ ∏ p ∈ q.primeFactors, p := Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
          _ ≤ q := Nat.le_of_dvd hq_pos (Nat.prod_primeFactors_dvd q)
      have hlog2 : q.primeFactors.card ≤ Nat.log 2 (R0 ^ 2) :=
        Nat.le_log_of_pow_le (by decide) (hpow.trans hq_le)
      omega
    have hPq_cond : 100 * (K + 1) * (q.primeFactors.filter (fun p => zStar < p)).card ≤ zStar :=
      (Nat.mul_le_mul_left (100 * (K + 1)) hPq_le).trans hPq_R0
    have hQdiff := Q2Gen_cop_diff_le hWb hR hz hzR hq_pos hPq_cond ({i, j} : Finset (Fin K)) y hy_supp hy_nn hy_dec
    rw [D2Gen_pair hij] at hQdiff
    have hQdiff_le : |Q2Gen R W ({i, j} : Finset (Fin K)) q lam - Qpair| ≤ ErrP := by
      refine hQdiff.trans ?_; dsimp only [ErrP]
      have hD_nn : 0 ≤ D2_pair R W i j y := by rw [← D2Gen_pair hij]; exact Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      have hcle : ((q.primeFactors.filter (fun p => zStar < p)).card : ℝ) ≤ ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) := by exact_mod_cast hPq_le
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcle (by positivity)) (Nat.cast_nonneg zStar)) hD_nn
    have hphi_prod_abs : |selbergPhi W' R0 a1 * selbergPhi W' R0 a2| ≤ 81 * (Real.log (R0 : ℝ) + 1) ^ 4 := by
      have ha1_b := abs_selbergPhi_le hW2 hR0 hW3 a1
      have ha2_b := abs_selbergPhi_le hW2 hR0 hW3 a2
      rw [abs_mul]
      have hm := mul_le_mul ha1_b ha2_b (abs_nonneg _) (by positivity)
      linarith only [hm, show (9 * (Real.log (R0 : ℝ) + 1) ^ 2) * (9 * (Real.log (R0 : ℝ) + 1) ^ 2) = 81 * (Real.log (R0 : ℝ) + 1) ^ 4 by ring]
    set S_q := ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ q ∣ n + h j),
      ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n
    have hS_diff : |S_q - ((X : ℝ) / ((W'.totient : ℝ) * (q.totient : ℝ))) * Qpair| ≤
        ((X : ℝ) / ((W'.totient : ℝ) * (q.totient : ℝ))) * ErrP + ErrG := by
      have htri := abs_sub_le S_q (((X : ℝ) / ((W'.totient : ℝ) * (q.totient : ℝ))) * Q2Gen R W ({i, j} : Finset (Fin K)) q lam)
        (((X : ℝ) / ((W'.totient : ℝ) * (q.totient : ℝ))) * Qpair)
      have h2 : |((X : ℝ) / ((W'.totient : ℝ) * (q.totient : ℝ))) * Q2Gen R W ({i, j} : Finset (Fin K)) q lam -
          ((X : ℝ) / ((W'.totient : ℝ) * (q.totient : ℝ))) * Qpair| ≤ ((X : ℝ) / ((W'.totient : ℝ) * (q.totient : ℝ))) * ErrP := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hQdiff_le (by positivity)
      linarith
    have hmul_abs : |selbergPhi W' R0 a1 * selbergPhi W' R0 a2 * S_q -
        selbergPhi W' R0 a1 * selbergPhi W' R0 a2 * (((X : ℝ) / ((W'.totient : ℝ) * (q.totient : ℝ))) * Qpair)| ≤
        (81 * (Real.log (R0 : ℝ) + 1) ^ 4) * (((X : ℝ) / ((W'.totient : ℝ) * (q.totient : ℝ))) * ErrP + ErrG) := by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul hphi_prod_abs hS_diff (abs_nonneg _) (by positivity)
    have hle := (le_abs_self _).trans hmul_abs
    linarith only [hle,
      show selbergPhi W' R0 a1 * selbergPhi W' R0 a2 * (((X : ℝ) / ((W'.totient : ℝ) * (q.totient : ℝ))) * Qpair) =
        ((X : ℝ) / (W'.totient : ℝ)) * Qpair * (selbergPhi W' R0 a1 * selbergPhi W' R0 a2 / (q.totient : ℝ)) by ring,
      show (81 * (Real.log (R0 : ℝ) + 1) ^ 4) * (((X : ℝ) / ((W'.totient : ℝ) * (q.totient : ℝ))) * ErrP + ErrG) =
        ((X : ℝ) / (W'.totient : ℝ)) * ErrP * (81 * (Real.log (R0 : ℝ) + 1) ^ 4) * (1 / (q.totient : ℝ)) +
        81 * (Real.log (R0 : ℝ) + 1) ^ 4 * ErrG by ring]
  -- Step 3: Sum over `a1, a2 ∈ CoordSqf R0 W'` and apply `selbergPhi_quad_eq` + `sum_inv_totient_lcm_CoordSqf_le`
  have hsum := Finset.sum_le_sum fun a1 ha1 => Finset.sum_le_sum fun a2 ha2 => hterm a1 ha1 a2 ha2
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [selbergPhi_quad_eq hW2 (by omega)] at hsum
  have hinv_lcm := sum_inv_totient_lcm_CoordSqf_le hW'_pos hW2 (by omega) hD hW_lo hlog_small
  have hcard_le : ((TZPS.CoordSqf R0 W').card : ℝ) ≤ (R0 : ℝ) := by
    have hsub : TZPS.CoordSqf R0 W' ⊆ Finset.Icc 1 R0 := fun x hx => by
      obtain ⟨h1, h2, _, _⟩ := TZPS.mem_CoordSqf_iff.mp hx; exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc
    have : (TZPS.CoordSqf R0 W').card ≤ R0 := by omega
    exact_mod_cast this
  have hD_nn : 0 ≤ D2_pair R W i j y := by
    rw [← D2Gen_pair hij]; exact Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  have hErrP_nn : 0 ≤ ErrP := by dsimp only [ErrP]; positivity
  have hErrG_nn : 0 ≤ ErrG := by dsimp only [ErrG]; positivity
  have hterm2_le : ((X : ℝ) / (W'.totient : ℝ)) * ErrP * (81 * (Real.log (R0 : ℝ) + 1) ^ 4) *
        (∑ a1 ∈ TZPS.CoordSqf R0 W', ∑ a2 ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / ((Nat.lcm a1 a2).totient : ℝ)) ≤
      ((X : ℝ) / (W'.totient : ℝ)) *
        (663552 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) * (Real.log (R0 : ℝ) + 1) ^ 7 / (zStar : ℝ)) *
        D2_pair R W i j y := by
    have hm := mul_le_mul_of_nonneg_left hinv_lcm (by positivity : 0 ≤ ((X : ℝ) / (W'.totient : ℝ)) * ErrP * (81 * (Real.log (R0 : ℝ) + 1) ^ 4))
    refine hm.trans_eq ?_; dsimp only [ErrP]; ring
  have hterm3_le : 81 * (Real.log (R0 : ℝ) + 1) ^ 4 * (∑ _a1 ∈ TZPS.CoordSqf R0 W', ∑ _a2 ∈ TZPS.CoordSqf R0 W', ErrG) ≤
      81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 * ErrG := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le 2
    have hm := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ 81 * (Real.log (R0 : ℝ) + 1) ^ 4 * ErrG)
    linarith only [hm,
      show 81 * (Real.log (R0 : ℝ) + 1) ^ 4 * (((TZPS.CoordSqf R0 W').card : ℝ) * (((TZPS.CoordSqf R0 W').card : ℝ) * ErrG)) =
        ((TZPS.CoordSqf R0 W').card : ℝ) ^ 2 * (81 * (Real.log (R0 : ℝ) + 1) ^ 4 * ErrG) by ring,
      show (R0 : ℝ) ^ 2 * (81 * (Real.log (R0 : ℝ) + 1) ^ 4 * ErrG) = 81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 * ErrG by ring]
  have hterm1_eq : ((X : ℝ) / (W'.totient : ℝ)) * Qpair * (1 / H2 W' R0) =
      ((X : ℝ) / ((W'.totient : ℝ) * H2 W' R0)) * Qpair := by ring
  have hterm3_unfold : 81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 * ErrG =
      81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 * ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
        (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (R0 : ℝ) ^ 2 * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) := by
    dsimp only [ErrG]; ring
  linarith only [hsum, hterm1_eq, hterm2_le, hterm3_le, hterm3_unfold]

end Merikoski4

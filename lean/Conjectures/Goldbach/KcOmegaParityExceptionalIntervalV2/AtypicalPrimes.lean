import Mathlib
import Conjectures.Goldbach.KcOmegaFundamentalSieve
import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation
import Conjectures.Goldbach.KcOmegaParityExceptionalIntervalV2.MertensPnt

/-!
# Atypical primes bound via the Fundamental Sieve

Using `MertensPnt` and `KcOmegaFundamentalSieve`, we bound the number of primes
`p < N` for which `N - p` hits fewer than `3 * k` dyadic prime pools.
-/

namespace KcOmegaParityExceptionalIntervalV2.AtypicalPrimes

open Finset ArithmeticFunction KcOmegaParityExceptionalIntervalV2.MertensPnt
open scoped BigOperators Classical

/-- CRT residue count modulo a squarefree integer `d`. -/
lemma crt_residue_card (d : ℕ) (hd : Squarefree d) (Cls : ℕ → Finset ℕ) (ρ : ℕ → ℕ)
    (hCls : ∀ p ∈ d.primeFactors, (Cls p).card = ρ p ∧ ∀ c ∈ Cls p, c < p) :
    ((Finset.range d).filter (fun r => ∀ p ∈ d.primeFactors, r % p ∈ Cls p)).card =
      ∏ p ∈ d.primeFactors, ρ p := by
  induction n_pf : d.primeFactors.card generalizing d with
  | zero =>
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
    have hd1 : d = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
      have hmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hd.ne_zero⟩
      have hpos := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    subst hd1
    simp
  | succ m ih =>
    have hne : d.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp_mem⟩ := hne
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpdvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp_mem
    obtain ⟨d', hd_eq⟩ := hpdvd
    have hnotdvd : ¬ p ∣ d' := by
      intro hpd'
      have hsq : p * p ∣ d := by rw [hd_eq]; exact mul_dvd_mul_left p hpd'
      exact hp.ne_one (Nat.isUnit_iff.mp (hd p hsq))
    have hcop : p.Coprime d' := hp.coprime_iff_not_dvd.mpr hnotdvd
    have hd'_sq : Squarefree d' := (hd_eq ▸ hd : Squarefree (p * d')).of_mul_right
    have hpf_eq : d.primeFactors = insert p d'.primeFactors := by
      rw [hd_eq, Nat.primeFactors_mul hp.ne_zero hd'_sq.ne_zero, hp.primeFactors]
      simp
    have hp_not_d' : p ∉ d'.primeFactors := fun h => hnotdvd (Nat.dvd_of_mem_primeFactors h)
    have hcard_d' : d'.primeFactors.card = m := by
      rw [hpf_eq, Finset.card_insert_of_notMem hp_not_d'] at n_pf
      omega
    have hCls_d' : ∀ q ∈ d'.primeFactors, (Cls q).card = ρ q ∧ ∀ c ∈ Cls q, c < q := by
      intro q hq
      exact hCls q (by rw [hpf_eq]; exact Finset.mem_insert_of_mem hq)
    have ih_d' := ih d' hd'_sq hCls_d' hcard_d'
    -- Bijection between filtered range d and (Cls p) ×ˢ (filtered range d')
    set S_d := (Finset.range d).filter (fun r => ∀ q ∈ d.primeFactors, r % q ∈ Cls q)
    set S_d' := (Finset.range d').filter (fun r => ∀ q ∈ d'.primeFactors, r % q ∈ Cls q)
    have hbij : S_d.card = ((Cls p) ×ˢ S_d').card := by
      refine Finset.card_bij (fun r _ => (r % p, r % d')) ?_ ?_ ?_
      · intro r hr
        rcases Finset.mem_filter.mp hr with ⟨_, hcond⟩
        refine Finset.mem_product.mpr ⟨hcond p hp_mem, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Nat.mod_lt r (Nat.pos_of_ne_zero hd'_sq.ne_zero)), fun q hq => ?_⟩⟩
        have hqd' : q ∣ d' := Nat.dvd_of_mem_primeFactors hq
        rw [Nat.mod_mod_of_dvd r hqd']
        exact hcond q (by rw [hpf_eq]; exact Finset.mem_insert_of_mem hq)
      · intro r₁ hr₁ r₂ hr₂ heq
        have hr₁_lt : r₁ < p * d' := by rw [← hd_eq]; exact Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
        have hr₂_lt : r₂ < p * d' := by rw [← hd_eq]; exact Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
        have h1 : r₁ ≡ r₂ [MOD p] := (Prod.mk.inj heq).1
        have h2 : r₁ ≡ r₂ [MOD d'] := (Prod.mk.inj heq).2
        have h3 : r₁ ≡ r₂ [MOD p * d'] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
        change r₁ % (p * d') = r₂ % (p * d') at h3
        rwa [Nat.mod_eq_of_lt hr₁_lt, Nat.mod_eq_of_lt hr₂_lt] at h3
      · intro ab hab
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        rcases Finset.mem_filter.mp hb with ⟨hb_lt, hb_cond⟩
        have ha_lt : ab.1 < p := (hCls p hp_mem).2 ab.1 ha
        have hcrt := Nat.chineseRemainder hcop ab.1 ab.2
        set r := hcrt.1 % (p * d')
        refine ⟨r, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, fun q hq => ?_⟩
          · rw [hd_eq]; exact Nat.mod_lt _ (Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hd'_sq.ne_zero))
          · rw [hpf_eq] at hq
            rcases Finset.mem_insert.mp hq with hqp | hqd'
            · rw [hqp]
              have hmod : r % p = ab.1 := by
                have h1 : r % p = hcrt.1 % p := Nat.mod_mod_of_dvd _ (dvd_mul_right p d')
                rw [h1, hcrt.2.1, Nat.mod_eq_of_lt ha_lt]
              rwa [hmod]
            · have hmod : r % q = ab.2 % q := by
                have h1 : r % d' = hcrt.1 % d' := Nat.mod_mod_of_dvd _ (dvd_mul_left d' p)
                have h2 : r % d' = ab.2 := by
                  rw [h1, hcrt.2.2, Nat.mod_eq_of_lt (Finset.mem_range.mp hb_lt)]
                rw [← Nat.mod_mod_of_dvd r (Nat.dvd_of_mem_primeFactors hqd'), h2]
              rw [hmod]
              exact hb_cond q hqd'
        · ext
          · dsimp only
            have h1 : r % p = hcrt.1 % p := Nat.mod_mod_of_dvd _ (dvd_mul_right p d')
            rw [h1, hcrt.2.1, Nat.mod_eq_of_lt ha_lt]
          · dsimp only
            have h1 : r % d' = hcrt.1 % d' := Nat.mod_mod_of_dvd _ (dvd_mul_left d' p)
            rw [h1, hcrt.2.2, Nat.mod_eq_of_lt (Finset.mem_range.mp hb_lt)]
    rw [hbij, Finset.card_product, (hCls p hp_mem).1, ih_d', hpf_eq,
      Finset.prod_insert hp_not_d']

/-- Exact count of `k ∈ Finset.range N` with `k % d = r` deviates from `N / d` by at most `1`. -/
lemma card_range_mod_err (N d r : ℕ) (hd : 0 < d) (hr : r < d) :
    |(((Finset.range N).filter (fun k => k % d = r)).card : ℝ) - (N : ℝ) / (d : ℝ)| ≤ 1 := by
  set q := N / d
  set rem := N % d
  have hN : N = q * d + rem := (Nat.div_add_mod' N d).symm
  have hrem_lt : rem < d := Nat.mod_lt N hd
  have hcard : ((Finset.range N).filter (fun k => k % d = r)).card =
      if r < rem then q + 1 else q := by
    set S := (Finset.range N).filter (fun k => k % d = r)
    set T := Finset.range (if r < rem then q + 1 else q)
    have hbij : S.card = T.card := by
      refine Finset.card_bij (fun k _ => k / d) ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkN, hkmod⟩
        have hklt : k < N := Finset.mem_range.mp hkN
        have hkd : k = (k / d) * d + r := by
          have := (Nat.div_add_mod' k d).symm; rwa [hkmod] at this
        refine Finset.mem_range.mpr ?_
        split_ifs with hrr
        · by_contra hge
          have : q + 1 ≤ k / d := by omega
          have : (q + 1) * d ≤ (k / d) * d := Nat.mul_le_mul_right d this
          nlinarith
        · by_contra hge
          have : q ≤ k / d := by omega
          have : q * d ≤ (k / d) * d := Nat.mul_le_mul_right d this
          nlinarith
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := (Finset.mem_filter.mp hk₁).2
        have h2 := (Finset.mem_filter.mp hk₂).2
        have e1 := (Nat.div_add_mod' k₁ d).symm
        have e2 := (Nat.div_add_mod' k₂ d).symm
        nlinarith
      · intro j hj
        refine ⟨j * d + r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
        · have hjlt := Finset.mem_range.mp hj
          split_ifs at hjlt with hrr
          · have h1 : j ≤ q := by omega
            by_cases hjq : j = q
            · subst hjq; omega
            · have : j + 1 ≤ q := by omega
              have : (j + 1) * d ≤ q * d := Nat.mul_le_mul_right d this
              linarith
          · have : j + 1 ≤ q := by omega
            have : (j + 1) * d ≤ q * d := Nat.mul_le_mul_right d this
            linarith
        · rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hr]
        · rw [Nat.mul_comm j d, Nat.mul_add_div hd, Nat.div_eq_of_lt hr, add_zero]
    rw [hbij, Finset.card_range]
  rw [hcard]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hN_div : (N : ℝ) / (d : ℝ) = (q : ℝ) + (rem : ℝ) / (d : ℝ) := by
    have hcast : (N : ℝ) = (q : ℝ) * (d : ℝ) + (rem : ℝ) := by exact_mod_cast hN
    rw [hcast]; field_simp [hd_pos.ne']
  have hrem_nn : 0 ≤ (rem : ℝ) / (d : ℝ) := by positivity
  have hrem_le : (rem : ℝ) / (d : ℝ) ≤ 1 := by
    rw [div_le_one hd_pos]; exact_mod_cast hrem_lt.le
  rw [hN_div]
  split_ifs
  · push_cast
    rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

/-- Sieve level-of-distribution hypothesis for `K = Finset.Ico (0 : ℤ) (N : ℤ)` and `X = N`. -/
lemma ico_sieve_level (N d : ℕ) (hd : Squarefree d) (Cls : ℕ → Finset ℕ) (ρ : ℕ → ℕ)
    (hCls : ∀ p ∈ d.primeFactors, (Cls p).card = ρ p ∧ ∀ c ∈ Cls p, c < p) :
    ∃ rd : ℝ, |rd| ≤ (∏ p ∈ d.primeFactors, (ρ p : ℝ)) ∧
      ((((Finset.Ico (0 : ℤ) (N : ℤ)).filter
        (fun m => ∀ p ∈ d.primeFactors, Int.toNat (m % (p : ℤ)) ∈ Cls p)).card : ℝ) =
        (N : ℝ) * (∏ p ∈ d.primeFactors, (ρ p : ℝ)) / (d : ℝ) + rd) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  set K := Finset.Ico (0 : ℤ) (N : ℤ)
  set S_int := K.filter (fun m => ∀ p ∈ d.primeFactors, Int.toNat (m % (p : ℤ)) ∈ Cls p)
  set S_nat := (Finset.range N).filter (fun k => ∀ p ∈ d.primeFactors, k % p ∈ Cls p)
  have hcard_eq : S_int.card = S_nat.card := by
    refine Finset.card_bij (fun m _ => m.toNat) ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmK, hcond⟩
      rcases Finset.mem_Ico.mp hmK with ⟨hm0, hmN⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun p hp => ?_⟩
      have hcast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm0
      have hmod : (m.toNat % p : ℕ) = Int.toNat (m % (p : ℤ)) := by
        rw [← hcast]
        norm_cast
      rw [hmod]
      exact hcond p hp
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm₁).1).1
      have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm₂).1).1
      omega
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkN, hcond⟩
      refine ⟨(k : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by
        exact_mod_cast Finset.mem_range.mp hkN⟩, fun p hp => ?_⟩, Int.toNat_natCast k⟩
      have hmod : Int.toNat ((k : ℤ) % (p : ℤ)) = k % p := by norm_cast
      rw [hmod]
      exact hcond p hp
  set R_d := (Finset.range d).filter (fun r => ∀ p ∈ d.primeFactors, r % p ∈ Cls p)
  have hpart : S_nat.card = ∑ r ∈ R_d, ((Finset.range N).filter (fun k => k % d = r)).card := by
    have hdisj : S_nat = R_d.biUnion (fun r => (Finset.range N).filter (fun k => k % d = r)) := by
      ext k
      simp only [S_nat, R_d, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨hkN, hcond⟩
        refine ⟨k % d, ⟨Nat.mod_lt k hd_pos, fun p hp => ?_⟩, ⟨hkN, rfl⟩⟩
        rw [Nat.mod_mod_of_dvd k (Nat.dvd_of_mem_primeFactors hp)]
        exact hcond p hp
      · rintro ⟨r, ⟨_, hrcond⟩, ⟨hkN, hkr⟩⟩
        refine ⟨hkN, fun p hp => ?_⟩
        rw [← Nat.mod_mod_of_dvd k (Nat.dvd_of_mem_primeFactors hp), hkr]
        exact hrcond p hp
    rw [hdisj, Finset.card_biUnion]
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun k hk₁ hk₂ => hne ?_
    rw [← (Finset.mem_filter.mp hk₁).2, (Finset.mem_filter.mp hk₂).2]
  have hRcard : R_d.card = ∏ p ∈ d.primeFactors, ρ p := crt_residue_card d hd Cls ρ hCls
  let rd : ℝ := (S_int.card : ℝ) - (N : ℝ) * (∏ p ∈ d.primeFactors, (ρ p : ℝ)) / (d : ℝ)
  refine ⟨rd, ?_, by dsimp [rd]; ring⟩
  dsimp [rd]
  rw [hcard_eq, hpart, Nat.cast_sum]
  have hRcard_R : (R_d.card : ℝ) = ∏ p ∈ d.primeFactors, (ρ p : ℝ) := by
    rw [← Nat.cast_prod]; exact_mod_cast hRcard
  have hmain : (N : ℝ) * (∏ p ∈ d.primeFactors, (ρ p : ℝ)) / (d : ℝ) =
      ∑ _r ∈ R_d, (N : ℝ) / (d : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, hRcard_R]; ring
  rw [hmain, ← Finset.sum_sub_distrib]
  calc |∑ r ∈ R_d, ((((Finset.range N).filter (fun k => k % d = r)).card : ℝ) - (N : ℝ) / (d : ℝ))|
      ≤ ∑ r ∈ R_d, |(((Finset.range N).filter (fun k => k % d = r)).card : ℝ) - (N : ℝ) / (d : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ R_d, (1 : ℝ) :=
        Finset.sum_le_sum fun r hr => card_range_mod_err N d r hd_pos (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    _ = (R_d.card : ℝ) := by simp
    _ = ∏ p ∈ d.primeFactors, (ρ p : ℝ) := hRcard_R

/-- Count of subsets of `range B` of cardinality strictly less than `m`. -/
lemma card_powerset_lt_le (B m : ℕ) :
    (((Finset.range B).powerset.filter (fun S => S.card < m)).card : ℝ) ≤
      (m : ℝ) * ((B + 1 : ℕ) : ℝ) ^ m := by
  have hsub : (Finset.range B).powerset.filter (fun S => S.card < m) ⊆
      (Finset.range m).biUnion (fun j => (Finset.range B).powersetCard j) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSp, hSc⟩
    exact Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_range.mpr hSc,
      Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hSp, rfl⟩⟩
  have hcard : ((Finset.range B).powerset.filter (fun S => S.card < m)).card ≤
      ∑ j ∈ Finset.range m, ((Finset.range B).powersetCard j).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hterm : ∀ j ∈ Finset.range m, ((Finset.range B).powersetCard j).card ≤ (B + 1) ^ m := by
    intro j hj
    rw [Finset.card_powersetCard, Finset.card_range]
    calc B.choose j ≤ B ^ j := Nat.choose_le_pow B j
      _ ≤ (B + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ B) j
      _ ≤ (B + 1) ^ m := Nat.pow_le_pow_right (by omega) (Finset.mem_range.mp hj).le
  have hnat : ((Finset.range B).powerset.filter (fun S => S.card < m)).card ≤ m * (B + 1) ^ m := by
    calc _ ≤ ∑ _j ∈ Finset.range m, (B + 1) ^ m := hcard.trans (Finset.sum_le_sum hterm)
      _ = m * (B + 1) ^ m := by simp
  exact_mod_cast hnat

set_option maxHeartbeats 1200000 in
/-- Main theorem of this module: under GRH, the number of primes `p < N` for which `N - p`
is atypical (hits fewer than `3 * k` prime pools) is `O(pi(N) / (log N)^(1/2 - ε))`. -/
theorem atypical_primes_bound (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let B : ℕ := ChowlaPoolTypeI.poolB ε N
      let typ : ℕ → Prop := fun v =>
        3 * k ≤ ((Finset.range B).filter (fun j => ChowlaPoolTypeI.hitH ε N j v)).card
      (((Finset.range N).filter (fun p => p.Prime ∧ ¬ typ (N - p))).card : ℝ) ≤
        C * (piNat N : ℝ) / (Real.log (N : ℝ)) ^ (1 / 2 - ε) := by
  obtain ⟨Cs, hCs, hSieve⟩ := Conjectures.Goldbach.KcOmegaFundamentalSieve
  obtain ⟨Cm, hCm, hMpre⟩ := mertens_upto_lower
  obtain ⟨N_m, hNm100, hMpool⟩ := mertens_poolH_sdiff_lower hε0 hε1
  obtain ⟨N_pi, hNpi4, hPiLo⟩ := piNat_lower_bound
  -- Thresholds for L = log N
  -- 1) L^(ε/8) ≥ 2 (so exp(L^(ε/8)) ≥ 7 > 4)
  -- 2) L^(1/2 - ε/8) ≤ L / 10 (so all poolH primes ≤ z0 = N^(1/10))
  -- 3) (log L + 1)^(3*k) ≤ L^(ε/4)
  -- 4) N^(1/4) * log N * (3*k * (L+1)^(3*k)) ≤ N / L^2
  obtain ⟨L_exp1, _, hL_exp1⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := (1 : ℝ)) (α := (3 * k + 3 : ℝ)) (c := 1 / 2) (β := 1)
    (by positivity) (by norm_num) (by norm_num)
  obtain ⟨L_poly, _, hL_poly⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := (2 : ℝ) ^ (3 * k)) (α := (3 * k : ℝ)) (c := ε / 4) (β := 1)
    (by positivity) (by positivity) (by norm_num)
  let L₀ : ℝ := max (max 1000 L_exp1) (max (Real.exp L_poly) ((4 : ℝ) ^ (8 / ε)))
  let N₀ : ℕ := max (max (max 100 N_m) N_pi) (max 1024 (⌈Real.exp L₀⌉₊ + 1))
  let C_V : ℝ := 10 * Real.exp (Cm + 4) * (2 : ℝ) ^ (3 * k + 1)
  let C_tot : ℝ := 2 * (3 * (k : ℝ)) * ((1 + Cs) * C_V + Cs + 1) + 4
  refine ⟨C_tot, by positivity, N₀, le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro N hN
  dsimp only
  have hN100 : 100 ≤ N := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hN
  have hN_m : N_m ≤ N := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hN
  have hN_pi : N_pi ≤ N := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hN
  have hN1024 : 1024 ≤ N := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hN
  set L : ℝ := Real.log (N : ℝ)
  set B : ℕ := ChowlaPoolTypeI.poolB ε N
  set typ : ℕ → Prop := fun v =>
    3 * k ≤ ((Finset.range B).filter (fun j => ChowlaPoolTypeI.hitH ε N j v)).card
  have hL_ge : L₀ ≤ L := by
    have h1 : Real.exp L₀ ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp L₀⌉₊ ≤ N by
        have := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hN; omega))
    calc L₀ = Real.log (Real.exp L₀) := (Real.log_exp L₀).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos L₀) h1
  have hL1000 : 1000 ≤ L := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hL_ge
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Key parameter checks
  set z0 : ℝ := (N : ℝ) ^ (1 / 10 : ℝ)
  set y : ℝ := (N : ℝ) ^ (1 / 4 : ℝ)
  have hz0_eq : z0 = Real.exp (L / 10) := by
    dsimp [z0, L]; rw [Real.rpow_def_of_pos hN_pos]; congr 1; ring
  have hy_eq : y = Real.exp (L / 4) := by
    dsimp [y, L]; rw [Real.rpow_def_of_pos hN_pos]; congr 1; ring
  have hz0_ge4 : 4 ≤ z0 := by
    rw [hz0_eq]
    have h1 : (4 : ℝ) ≤ Real.exp 100 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have : (4 : ℝ) ≤ Real.exp 2 := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) ‹_› 2
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      exact this.trans (Real.exp_le_exp.mpr (by norm_num))
    exact h1.trans (Real.exp_le_exp.mpr (by linarith))
  have hz0_lt_y : z0 < y := by
    rw [hz0_eq, hy_eq]; exact Real.exp_lt_exp.mpr (by linarith)
  have hL_eps8 : 4 ≤ L ^ (ε / 8) := by
    have h1 : (4 : ℝ) ^ (8 / ε) ≤ L := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hL_ge
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ ε / 8 by positivity)
    rw [← Real.rpow_mul (by norm_num), show (8 / ε) * (ε / 8) = 1 by field_simp [hε0.ne'],
      Real.rpow_one] at h2
    exact h2
  -- All primes in poolH ε N j (j < B) satisfy 4 < p ≤ z0
  have hpool_bounds : ∀ j < B, ∀ p ∈ ChowlaPoolTypeI.poolH ε N j,
      p.Prime ∧ ¬ p ∣ N ∧ 4 < p ∧ (p : ℝ) ≤ z0 := by
    intro j hj p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hnd⟩
    rcases Finset.mem_Ioc.mp hI with ⟨hlo, hhi⟩
    have hu_lo : 4 ≤ ChowlaPoolTypeI.poolBound ε N j := by
      unfold ChowlaPoolTypeI.poolBound
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    have hp_gt4 : 4 < p := by
      have h1 : (4 : ℝ) < Real.exp (ChowlaPoolTypeI.poolBound ε N j) := by
        have : (4 : ℝ) < Real.exp 4 := by
          have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h3 : (2 : ℝ) ^ 4 < Real.exp 1 ^ 4 := pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
          rw [← Real.exp_nat_mul] at h3; norm_num at h3; linarith
        exact this.trans_le (Real.exp_le_exp.mpr hu_lo)
      have h2 : 4 ≤ ⌊Real.exp (ChowlaPoolTypeI.poolBound ε N j)⌋₊ := Nat.le_floor h1.le
      omega
    have h2u_le : 2 * ChowlaPoolTypeI.poolBound ε N j ≤ L / 10 := by
      unfold ChowlaPoolTypeI.poolBound
      have hj1 : (j + 1 : ℕ) ≤ B := hj
      have h2pow : (2 : ℝ) ^ (j + 1) ≤ L ^ (1 / 2 - ε / 4) := by
        have hB_le : (B : ℝ) ≤ (1 / 2 - ε / 4) * Real.log L / Real.log 2 :=
          Nat.floor_le (by
            have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
            have hlog2 : 0 < Real.log 2 := by linarith [log_two_gt_half]
            have : 0 ≤ 1 / 2 - ε / 4 := by linarith
            positivity)
        have h1 : ((j + 1 : ℕ) : ℝ) * Real.log 2 ≤ (1 / 2 - ε / 4) * Real.log L := by
          have h2 : ((j + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hj1
          have hlog2 : 0 < Real.log 2 := by linarith [log_two_gt_half]
          have h3 := (le_div_iff₀ hlog2).mp (h2.trans hB_le)
          exact h3
        calc (2 : ℝ) ^ (j + 1) = Real.exp (((j + 1 : ℕ) : ℝ) * Real.log 2) := by
              rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
          _ ≤ Real.exp ((1 / 2 - ε / 4) * Real.log L) := Real.exp_le_exp.mpr h1
          _ = L ^ (1 / 2 - ε / 4) := by rw [Real.rpow_def_of_pos hL_pos]; congr 1; ring
      have hprod : 2 * ((2 : ℝ) ^ j * L ^ (ε / 8)) ≤ L ^ (1 / 2 - ε / 8) := by
        have heq : 2 * ((2 : ℝ) ^ j * L ^ (ε / 8)) = (2 : ℝ) ^ (j + 1) * L ^ (ε / 8) := by
          rw [pow_succ]; ring
        rw [heq]
        calc (2 : ℝ) ^ (j + 1) * L ^ (ε / 8)
            ≤ L ^ (1 / 2 - ε / 4) * L ^ (ε / 8) :=
              mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hL_pos.le _)
          _ = L ^ (1 / 2 - ε / 8) := by rw [← Real.rpow_add hL_pos]; congr 1; ring
      have h10 : (10 : ℝ) ≤ L ^ (1 / 2 + ε / 8) := by
        calc (10 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
              have hsq : (10 : ℝ) ^ 2 ≤ L := by linarith
              have := Real.rpow_le_rpow (by positivity) hsq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
              norm_num at this; exact this
          _ ≤ L ^ (1 / 2 + ε / 8) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have hmul := mul_le_mul_of_nonneg_left h10 (Real.rpow_nonneg hL_pos.le (1 / 2 - ε / 8))
      rw [← Real.rpow_add hL_pos, show (1 / 2 - ε / 8) + (1 / 2 + ε / 8) = 1 by ring, Real.rpow_one] at hmul
      linarith
    have hp_le_z0 : (p : ℝ) ≤ z0 := by
      rw [hz0_eq]
      calc (p : ℝ) ≤ (⌊Real.exp (2 * ChowlaPoolTypeI.poolBound ε N j)⌋₊ : ℝ) := by exact_mod_cast hhi
        _ ≤ Real.exp (2 * ChowlaPoolTypeI.poolBound ε N j) := Nat.floor_le (Real.exp_nonneg _)
        _ ≤ Real.exp (L / 10) := Real.exp_le_exp.mpr h2u_le
    exact ⟨hpr, hnd, hp_gt4, hp_le_z0⟩
  -- Bound on B: 2^(-B) ≤ 2 * L^(-(1/2 - ε/4))
  have h2negB : Real.exp (-(B : ℝ) * Real.log 2) ≤ 2 * L ^ (-(1 / 2 - ε / 4)) := by
    have hB_gt : (1 / 2 - ε / 4) * Real.log L / Real.log 2 - 1 < (B : ℝ) := by
      unfold B ChowlaPoolTypeI.poolB
      linarith [Nat.lt_floor_add_one ((1 / 2 - ε / 4) * Real.log L / Real.log 2)]
    have hlog2 : 0 < Real.log 2 := by linarith [log_two_gt_half]
    have h1 : (1 / 2 - ε / 4) * Real.log L - Real.log 2 ≤ (B : ℝ) * Real.log 2 := by
      have hmul := mul_le_mul_of_nonneg_right hB_gt.le hlog2.le
      rw [sub_mul, div_mul_cancel₀ _ hlog2.ne', one_mul] at hmul
      exact hmul
    calc Real.exp (-(B : ℝ) * Real.log 2)
        ≤ Real.exp (Real.log 2 - (1 / 2 - ε / 4) * Real.log L) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (Real.log 2) * Real.exp (-(1 / 2 - ε / 4) * Real.log L) := by
          rw [← Real.exp_add]; congr 1; ring
      _ = 2 * L ^ (-(1 / 2 - ε / 4)) := by
          rw [Real.exp_log (by norm_num), Real.rpow_def_of_pos hL_pos]; congr 2; ring
  -- Bound on number of small subsets S ⊆ range B with S.card < 3*k
  set SmallSets := (Finset.range B).powerset.filter (fun S => S.card < 3 * k)
  have hSmall_card : (SmallSets.card : ℝ) ≤ (3 * (k : ℝ)) * L ^ (ε / 4) := by
    have h1 := card_powerset_lt_le B (3 * k)
    have hB_le_logL : (B : ℝ) + 1 ≤ 2 * Real.log L := by
      unfold B ChowlaPoolTypeI.poolB
      have hlogL : 1 ≤ Real.log L := by
        rw [Real.le_log_iff_exp_le hL_pos]; linarith [Real.exp_one_lt_d9]
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := log_two_gt_half
      have h2 : (1 / 2 - ε / 4) * Real.log L / Real.log 2 ≤ Real.log L := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have hnn : 0 ≤ (1 / 2 - ε / 4) * Real.log L / Real.log 2 := by
        have : 0 ≤ 1 / 2 - ε / 4 := by linarith
        positivity
      have hfl : (⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊ : ℝ) ≤ Real.log L :=
        (Nat.floor_le hnn).trans h2
      linarith
    have hlogL_ge : L_poly ≤ Real.log L := by
      have h2 : Real.exp L_poly ≤ L := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hL_ge
      calc L_poly = Real.log (Real.exp L_poly) := (Real.log_exp L_poly).symm
        _ ≤ Real.log L := Real.log_le_log (Real.exp_pos _) h2
    have hpow_le : ((B + 1 : ℕ) : ℝ) ^ (3 * k) ≤ L ^ (ε / 4) := by
      have h2 := hL_poly (Real.log L) hlogL_ge
      rw [Real.rpow_one, show (3 * (k : ℝ)) = ((3 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h2
      have h3 : ((B + 1 : ℕ) : ℝ) ^ (3 * k) ≤ (2 : ℝ) ^ (3 * k) * (Real.log L) ^ (3 * k) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith) (3 * k)
      have h4 : Real.exp ((ε / 4) * Real.log L) = L ^ (ε / 4) := by
        rw [Real.rpow_def_of_pos hL_pos]; congr 1; ring
      linarith [h3.trans h2]
    calc (SmallSets.card : ℝ)
        ≤ ((3 * k : ℕ) : ℝ) * ((B + 1 : ℕ) : ℝ) ^ (3 * k) := h1
      _ ≤ ((3 * k : ℕ) : ℝ) * L ^ (ε / 4) := mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
      _ = (3 * (k : ℝ)) * L ^ (ε / 4) := by push_cast; ring
  -- For each S ∈ SmallSets, apply Fundamental Sieve to count primes p ∈ (z0, N) avoiding poolH j for j ∉ S
  have hper_S : ∀ S ∈ SmallSets,
      (((Finset.range N).filter (fun p : ℕ =>
          p.Prime ∧ z0 < (p : ℝ) ∧ ∀ j ∈ Finset.range B \ S, ¬ ChowlaPoolTypeI.hitH ε N j (N - p))).card : ℝ) ≤
        ((1 + Cs) * C_V) * ((N : ℝ) / L) * L ^ (-(1 / 2 - ε / 4)) + Cs * (y * Real.log y) := by
    intro S hS
    have hS_sub : S ⊆ Finset.range B := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hS_card : S.card < 3 * k := (Finset.mem_filter.mp hS).2
    let U_S : Finset ℕ := (Finset.range B \ S).biUnion (fun j => ChowlaPoolTypeI.poolH ε N j)
    let Cls : ℕ → Finset ℕ := fun l => if l ∈ U_S then {0, N % l} else {0}
    let ρ : ℕ → ℕ := fun l => if l ∈ U_S then 2 else 1
    have hCls_ok : ∀ l : ℕ, Nat.Prime l → (l : ℝ) ≤ z0 →
        (Cls l).card = ρ l ∧ ρ l ≤ min 2 (l - 1) ∧ ∀ c ∈ Cls l, c < l := by
      intro l hl _
      dsimp only [Cls, ρ]
      split_ifs with hlU
      · rcases Finset.mem_biUnion.mp hlU with ⟨j, hj, hlj⟩
        have hjB : j < B := Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1
        have hpb := hpool_bounds j hjB l hlj
        have hmod_ne : (0 : ℕ) ≠ N % l := by
          intro h0; exact hpb.2.1 (Nat.dvd_of_mod_eq_zero h0.symm)
        refine ⟨Finset.card_pair hmod_ne, le_min (le_refl 2) (by omega), fun c hc => ?_⟩
        rcases Finset.mem_insert.mp hc with rfl | hc2
        · exact hl.pos
        · rw [Finset.mem_singleton.mp hc2]; exact Nat.mod_lt N hl.pos
      · refine ⟨Finset.card_singleton 0, le_min (by norm_num) (by have := hl.two_le; omega), fun c hc => ?_⟩
        rw [Finset.mem_singleton.mp hc]; exact hl.pos
    have hLevel : ∀ d : ℕ, Squarefree d → (∀ p ∈ d.primeFactors, (p : ℝ) ≤ z0) → (d : ℝ) < y →
        ∃ rd : ℝ, |rd| ≤ (∏ p ∈ d.primeFactors, (ρ p : ℝ)) ∧
          ((((Finset.Ico (0 : ℤ) (N : ℤ)).filter
            (fun m => ∀ p ∈ d.primeFactors, Int.toNat (m % (p : ℤ)) ∈ Cls p)).card : ℝ) =
            (N : ℝ) * (∏ p ∈ d.primeFactors, (ρ p : ℝ)) / (d : ℝ) + rd) := by
      intro d hd hpf _
      exact ico_sieve_level N d hd Cls ρ fun p hp =>
        ⟨(hCls_ok p (Nat.prime_of_mem_primeFactors hp) (hpf p hp)).1,
         (hCls_ok p (Nat.prime_of_mem_primeFactors hp) (hpf p hp)).2.2⟩
    have hsieve := hSieve z0 y ρ Cls (Finset.Ico (0 : ℤ) (N : ℤ)) (N : ℝ)
      (by linarith) hz0_lt_y hN_pos hCls_ok hLevel
    dsimp only at hsieve
    set Pz := (Finset.range (⌊z0⌋₊ + 1)).filter Nat.Prime
    set V : ℝ := ∏ l ∈ Pz, (1 - (ρ l : ℝ) / (l : ℝ))
    set Scount : ℝ := (((Finset.Ico (0 : ℤ) (N : ℤ)).filter
      (fun m => ∀ l ∈ Pz, Int.toNat (m % (l : ℤ)) ∉ Cls l)).card : ℝ)
    -- Every prime p ∈ (z0, N) avoiding poolH j for j ∉ S survives the sieve
    have hsurv :
        (((Finset.range N).filter (fun p : ℕ =>
          p.Prime ∧ z0 < (p : ℝ) ∧ ∀ j ∈ Finset.range B \ S, ¬ ChowlaPoolTypeI.hitH ε N j (N - p))).card : ℝ) ≤
        Scount := by
      dsimp only [Scount]
      exact_mod_cast Finset.card_le_card_of_injOn (fun p : ℕ => (p : ℤ))
        (fun p hp => by
          rcases Finset.mem_filter.mp hp with ⟨hpN, hpr, hpz, havoid⟩
          have hp_lt_N : p < N := Finset.mem_range.mp hpN
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Int.natCast_nonneg p, Int.ofNat_lt.mpr hp_lt_N⟩, ?_⟩)
          intro l hl
          have hmod : Int.toNat ((p : ℤ) % (l : ℤ)) = p % l := by norm_cast
          rw [hmod]
          have hl_pr : l.Prime := (Finset.mem_filter.mp hl).2
          have hl_le_z0 : (l : ℝ) ≤ z0 := by
            have : l ≤ ⌊z0⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hl).1)
            exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by linarith))
          have hl_lt_p : l < p := by exact_mod_cast lt_of_le_of_lt hl_le_z0 hpz
          have hnot0 : p % l ≠ 0 := by
            intro h0
            have hldvd : l ∣ p := Nat.dvd_of_mod_eq_zero h0
            have heq := (Nat.prime_dvd_prime_iff_eq hl_pr hpr).mp hldvd
            omega
          dsimp only [Cls]
          split_ifs with hlU
          · intro hmem
            rcases Finset.mem_insert.mp hmem with h0 | hNmod
            · exact hnot0 h0
            · have hmod_eq : p % l = N % l := Finset.mem_singleton.mp hNmod
              rcases Finset.mem_biUnion.mp hlU with ⟨j, hj, hlj⟩
              have hdvd : l ∣ (N - p) := by
                have h1 : (N - p + p) % l = p % l := by
                  rw [Nat.sub_add_cancel hp_lt_N.le, hmod_eq]
                have h2 : (N - p) % l = 0 := by
                  have h3 := Nat.add_mod (N - p) p l
                  rw [h1] at h3
                  have hlt1 : (N - p) % l < l := Nat.mod_lt _ hl_pr.pos
                  have hlt2 : p % l < l := Nat.mod_lt _ hl_pr.pos
                  by_cases hsum : (N - p) % l + p % l < l
                  · rw [Nat.mod_eq_of_lt hsum] at h3; omega
                  · have hge : l ≤ (N - p) % l + p % l := Nat.le_of_not_lt hsum
                    have hlt3 : (N - p) % l + p % l - l < l := by omega
                    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt3] at h3
                    omega
                exact Nat.dvd_of_mod_eq_zero h2
              exact havoid j hj ((ChowlaPoolTypeI.hitH_iff_exists_poolH ε N j (N - p)).mpr ⟨l, hlj, hdvd⟩)
          · intro hmem
            exact hnot0 (Finset.mem_singleton.mp hmem))
        (fun _ _ _ _ h => Int.ofNat.inj h)
    -- Bound V using Mertens initial-segment and Mertens poolH sum
    have hV_le : V ≤ C_V * (1 / L) * L ^ (-(1 / 2 - ε / 4)) := by
      have hU_sub : U_S ⊆ Pz := by
        intro l hl
        rcases Finset.mem_biUnion.mp hl with ⟨j, hj, hlj⟩
        have hpb := hpool_bounds j (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1) l hlj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hpb.2.2.2)), hpb.1⟩
      have hV_exp : V ≤ Real.exp (-(∑ l ∈ Pz, (ρ l : ℝ) / (l : ℝ))) := by
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
        refine Finset.prod_le_prod₀ (fun l hl => ?_) (fun l _ => ?_)
        · have hl_pr : l.Prime := (Finset.mem_filter.mp hl).2
          have hl_le : (l : ℝ) ≤ z0 := by
            have : l ≤ ⌊z0⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hl).1)
            exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by linarith))
          have hrho : ρ l ≤ l - 1 := (hCls_ok l hl_pr hl_le).2.1.trans (min_le_right _ _)
          have hle1 : (ρ l : ℝ) / (l : ℝ) ≤ 1 := by
            rw [div_le_one (Nat.cast_pos.mpr hl_pr.pos)]
            exact_mod_cast (by omega : ρ l ≤ l)
          linarith
        · linarith [Real.add_one_le_exp (-((ρ l : ℝ) / (l : ℝ)))]
      have hsum_rho : ∑ l ∈ Pz, (ρ l : ℝ) / (l : ℝ) =
          (∑ l ∈ Pz, (1 : ℝ) / (l : ℝ)) + ∑ l ∈ U_S, (1 : ℝ) / (l : ℝ) := by
        have h1 : ∀ l ∈ Pz, (ρ l : ℝ) / (l : ℝ) =
            (1 : ℝ) / (l : ℝ) + (if l ∈ U_S then (1 : ℝ) / (l : ℝ) else 0) := by
          intro l _
          dsimp only [ρ]
          split_ifs <;> ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hU_sub]
      have hU_disj : ∑ l ∈ U_S, (1 : ℝ) / (l : ℝ) =
          ∑ j ∈ Finset.range B \ S, ∑ p ∈ ChowlaPoolTypeI.poolH ε N j, (1 : ℝ) / (p : ℝ) := by
        dsimp only [U_S]
        refine Finset.sum_biUnion fun j₁ _ j₂ _ hne => ?_
        exact ChowlaPoolTypeI.poolH_disjoint (by omega) hne
      have hpre := hMpre z0 hz0_ge4
      have hlogz0 : Real.log (Real.log z0) = Real.log L - Real.log 10 := by
        rw [hz0_eq, Real.log_exp, Real.log_div hL_pos.ne' (by norm_num)]
      have hpool_lo := hMpool N hN_m S hS_sub
      have hBS_cast : ((B - S.card : ℕ) : ℝ) = (B : ℝ) - (S.card : ℝ) := by
        have hle : S.card ≤ B := (Finset.card_le_card hS_sub).trans_eq (Finset.card_range B)
        exact Nat.cast_sub hle
      have hS_le_3k : (S.card : ℝ) ≤ (3 * k : ℝ) := by exact_mod_cast hS_card.le
      have hsum_lo : Real.log L - Real.log 10 - Cm + ((B : ℝ) - (3 * k : ℝ)) * Real.log 2 - 4 ≤
          ∑ l ∈ Pz, (ρ l : ℝ) / (l : ℝ) := by
        rw [hsum_rho, hU_disj]
        rw [hlogz0] at hpre
        rw [hBS_cast] at hpool_lo
        have hlog2_pos : 0 < Real.log 2 := by linarith [log_two_gt_half]
        nlinarith
      calc V ≤ Real.exp (-(∑ l ∈ Pz, (ρ l : ℝ) / (l : ℝ))) := hV_exp
        _ ≤ Real.exp (-(Real.log L - Real.log 10 - Cm + ((B : ℝ) - (3 * k : ℝ)) * Real.log 2 - 4)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (Real.log 10) * Real.exp (Cm + 4) * Real.exp ((3 * k : ℝ) * Real.log 2) *
            Real.exp (-Real.log L) * Real.exp (-(B : ℝ) * Real.log 2) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1; ring
        _ = 10 * Real.exp (Cm + 4) * (2 : ℝ) ^ (3 * k) * (1 / L) * Real.exp (-(B : ℝ) * Real.log 2) := by
            rw [Real.exp_log (by norm_num), Real.exp_neg, Real.exp_log hL_pos, one_div]
            have h23k : Real.exp ((3 * k : ℝ) * Real.log 2) = (2 : ℝ) ^ (3 * k) := by
              rw [show (3 * k : ℝ) = ((3 * k : ℕ) : ℝ) by push_cast; ring,
                Real.exp_nat_mul, Real.exp_log (by norm_num)]
            rw [h23k]
        _ ≤ 10 * Real.exp (Cm + 4) * (2 : ℝ) ^ (3 * k) * (1 / L) * (2 * L ^ (-(1 / 2 - ε / 4))) := by
            exact mul_le_mul_of_nonneg_left h2negB (by positivity)
        _ = C_V * (1 / L) * L ^ (-(1 / 2 - ε / 4)) := by
            dsimp only [C_V]; rw [pow_succ]; ring
    have hexp_s_le : Real.exp (-(Real.log y / Real.log z0)) ≤ 1 := by
      have hpos : 0 ≤ Real.log y / Real.log z0 :=
        div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith))
      exact Real.exp_le_one_iff.mpr (by linarith)
    have hV_nn : 0 ≤ V := by
      refine Finset.prod_nonneg fun l hl => ?_
      have hl_pr : l.Prime := (Finset.mem_filter.mp hl).2
      have hl_le : (l : ℝ) ≤ z0 := by
        have : l ≤ ⌊z0⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hl).1)
        exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by linarith))
      have hrho : ρ l ≤ l - 1 := (hCls_ok l hl_pr hl_le).2.1.trans (min_le_right _ _)
      have hle1 : (ρ l : ℝ) / (l : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr hl_pr.pos)]
        exact_mod_cast (by omega : ρ l ≤ l)
      linarith
    have hScount_le : Scount ≤ (1 + Cs) * ((N : ℝ) * V) + Cs * (y * Real.log y) := by
      have hup := (abs_le.mp hsieve).2
      have hmul : (N : ℝ) * V * Real.exp (-(Real.log y / Real.log z0)) ≤ (N : ℝ) * V :=
        mul_le_of_le_one_right (mul_nonneg hN_pos.le hV_nn) hexp_s_le
      nlinarith
    calc _ ≤ Scount := hsurv
      _ ≤ (1 + Cs) * ((N : ℝ) * V) + Cs * (y * Real.log y) := hScount_le
      _ ≤ (1 + Cs) * ((N : ℝ) * (C_V * (1 / L) * L ^ (-(1 / 2 - ε / 4)))) + Cs * (y * Real.log y) := by
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV_le hN_pos.le) (by positivity : (0 : ℝ) ≤ 1 + Cs)
          linarith
      _ = ((1 + Cs) * C_V) * ((N : ℝ) / L) * L ^ (-(1 / 2 - ε / 4)) + Cs * (y * Real.log y) := by ring
  -- Combine small primes (p ≤ z0) and large atypical primes (z0 < p < N)
  set Atyp : Finset ℕ := (Finset.range N).filter (fun p : ℕ => p.Prime ∧ ¬ typ (N - p))
  set Atyp_sm : Finset ℕ := Atyp.filter (fun p : ℕ => (p : ℝ) ≤ z0)
  set Atyp_lg : Finset ℕ := Atyp.filter (fun p : ℕ => ¬ (p : ℝ) ≤ z0)
  have hsplit : Atyp.card = Atyp_sm.card + Atyp_lg.card := by
    have h1 := (Finset.sum_filter_add_sum_filter_not Atyp (fun p : ℕ => (p : ℝ) ≤ z0) (fun _ => (1 : ℕ))).symm
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h1
  have hsm_le : (Atyp_sm.card : ℝ) ≤ z0 + 1 := by
    have hsub : Atyp_sm ⊆ Finset.range (⌊z0⌋₊ + 1) := by
      intro p hp
      have hpz : (p : ℝ) ≤ z0 := (Finset.mem_filter.mp hp).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hpz))
    have hc : Atyp_sm.card ≤ ⌊z0⌋₊ + 1 := (Finset.card_le_card hsub).trans (by simp)
    have hfl : (⌊z0⌋₊ : ℝ) ≤ z0 := Nat.floor_le (by linarith)
    have : (Atyp_sm.card : ℝ) ≤ (⌊z0⌋₊ : ℝ) + 1 := by exact_mod_cast hc
    linarith
  have hlg_sub : Atyp_lg ⊆ SmallSets.biUnion (fun S =>
      (Finset.range N).filter (fun p : ℕ =>
        p.Prime ∧ z0 < (p : ℝ) ∧ ∀ j ∈ Finset.range B \ S, ¬ ChowlaPoolTypeI.hitH ε N j (N - p))) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpA, hpnotz⟩
    rcases Finset.mem_filter.mp hpA with ⟨hpN, hpr, hntyp⟩
    set S_p := (Finset.range B).filter (fun j => ChowlaPoolTypeI.hitH ε N j (N - p))
    have hSp_mem : S_p ∈ SmallSets := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), Nat.lt_of_not_le hntyp⟩
    refine Finset.mem_biUnion.mpr ⟨S_p, hSp_mem, Finset.mem_filter.mpr ⟨hpN, hpr, not_le.mp hpnotz, ?_⟩⟩
    intro j hj hhit
    rcases Finset.mem_sdiff.mp hj with ⟨hjB, hjnot⟩
    exact hjnot (Finset.mem_filter.mpr ⟨hjB, hhit⟩)
  have hlg_le : (Atyp_lg.card : ℝ) ≤
      (SmallSets.card : ℝ) * (((1 + Cs) * C_V) * ((N : ℝ) / L) * L ^ (-(1 / 2 - ε / 4)) + Cs * (y * Real.log y)) := by
    have hc : (Atyp_lg.card : ℝ) ≤ ∑ S ∈ SmallSets,
        (((Finset.range N).filter (fun p : ℕ =>
          p.Prime ∧ z0 < (p : ℝ) ∧ ∀ j ∈ Finset.range B \ S, ¬ ChowlaPoolTypeI.hitH ε N j (N - p))).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hlg_sub).trans Finset.card_biUnion_le
    calc _ ≤ ∑ _S ∈ SmallSets,
            (((1 + Cs) * C_V) * ((N : ℝ) / L) * L ^ (-(1 / 2 - ε / 4)) + Cs * (y * Real.log y)) :=
          hc.trans (Finset.sum_le_sum hper_S)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Bound y * log y and z0 + 1 by (N / L) * L^(-(1/2 - ε/4))
  have hylog_small : y * Real.log y ≤ ((N : ℝ) / L) * L ^ (-(1 / 2 - ε / 4)) := by
    have h1 : Real.log y = L / 4 := by rw [hy_eq, Real.log_exp]
    have h2 : L ^ (3 : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * L) := by
      have h3 := hL_exp1 L ((le_trans (le_max_right _ _) (le_max_left _ _)).trans hL_ge)
      rw [one_mul, Real.rpow_one] at h3
      have h4 : L ^ (3 : ℝ) ≤ L ^ (3 * k + 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [Nat.cast_nonneg (α := ℝ) k])
      exact h4.trans h3
    have h3 : y * (L / 4) * L ^ (2 : ℝ) ≤ (N : ℝ) := by
      have hN_eq : (N : ℝ) = Real.exp L := (Real.exp_log hN_pos).symm
      rw [hN_eq, hy_eq]
      have h4 : L * L ^ (2 : ℝ) = L ^ (3 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hL_pos]; norm_num
      calc Real.exp (L / 4) * (L / 4) * L ^ (2 : ℝ)
          = Real.exp (L / 4) * ((L / 4) * L ^ (2 : ℝ)) := by ring
        _ ≤ Real.exp (L / 4) * (L * L ^ (2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hL_pos.le (2 : ℝ))) (Real.exp_nonneg _)
        _ = Real.exp (L / 4) * L ^ (3 : ℝ) := by rw [h4]
        _ ≤ Real.exp (L / 4) * Real.exp ((1 / 2 : ℝ) * L) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
        _ = Real.exp (3 / 4 * L) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
    rw [h1]
    have hpow : L ^ (1 / 2 - ε / 4) ≤ L := by
      calc L ^ (1 / 2 - ε / 4) ≤ L ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        _ = L := Real.rpow_one L
    have hneg : L ^ (-(1 / 2 - ε / 4)) = 1 / L ^ (1 / 2 - ε / 4) := by
      rw [Real.rpow_neg hL_pos.le, ← one_div]
    rw [hneg, mul_one_div, div_div, le_div_iff₀ (by positivity)]
    have hmul : L * L ^ (1 / 2 - ε / 4) ≤ L ^ (2 : ℝ) := by
      calc L * L ^ (1 / 2 - ε / 4) ≤ L * L := mul_le_mul_of_nonneg_left hpow hL_pos.le
        _ = L ^ (2 : ℝ) := by rw [← sq, ← Real.rpow_natCast L 2]; norm_num
    calc y * (L / 4) * (L * L ^ (1 / 2 - ε / 4))
        ≤ y * (L / 4) * L ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left hmul (by rw [hy_eq]; positivity)
      _ ≤ (N : ℝ) := h3
  have hz0_small : z0 + 1 ≤ ((N : ℝ) / L) / L ^ (1 / 2 - ε) := by
    have h1 : z0 + 1 ≤ y * Real.log y := by
      have hlogy : 1 ≤ Real.log y := by
        rw [hy_eq, Real.log_exp]; linarith
      have h2 : z0 + 1 ≤ y := by
        rw [hz0_eq, hy_eq]
        have : Real.exp (L / 10) * 2 ≤ Real.exp (L / 4) := by
          have h2e : (2 : ℝ) ≤ Real.exp (3 / 20 * L) := by
            have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            exact this.trans (Real.exp_le_exp.mpr (by linarith))
          calc Real.exp (L / 10) * 2 ≤ Real.exp (L / 10) * Real.exp (3 / 20 * L) :=
                mul_le_mul_of_nonneg_left h2e (Real.exp_nonneg _)
            _ = Real.exp (L / 4) := by rw [← Real.exp_add]; congr 1; ring
        linarith [hz0_ge4, hz0_eq]
      nlinarith
    have h2 : L ^ (-(1 / 2 - ε / 4)) ≤ 1 / L ^ (1 / 2 - ε) := by
      rw [Real.rpow_neg hL_pos.le, ← one_div]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hL_pos _)
        (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
    calc z0 + 1 ≤ y * Real.log y := h1
      _ ≤ ((N : ℝ) / L) * L ^ (-(1 / 2 - ε / 4)) := hylog_small
      _ ≤ ((N : ℝ) / L) * (1 / L ^ (1 / 2 - ε)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((N : ℝ) / L) / L ^ (1 / 2 - ε) := by rw [mul_one_div]
  -- Final assembly with piNat_lower_bound
  have hpi_lo : (N : ℝ) / L ≤ 2 * (piNat N : ℝ) := by
    have h := hPiLo N hN_pi
    rw [div_le_iff₀ (by positivity)] at h
    rw [div_le_iff₀ hL_pos]
    linarith
  have hpow_comb : L ^ (ε / 4) * L ^ (-(1 / 2 - ε / 4)) ≤ 1 / L ^ (1 / 2 - ε) := by
    have h1 : 1 / L ^ (1 / 2 - ε) = L ^ (-(1 / 2 - ε)) := by
      rw [Real.rpow_neg hL_pos.le, ← one_div]
    rw [← Real.rpow_add hL_pos, h1]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have htot : (Atyp.card : ℝ) ≤
      (3 * (k : ℝ)) * ((1 + Cs) * C_V + Cs) * ((N : ℝ) / L) / L ^ (1 / 2 - ε) +
      ((N : ℝ) / L) / L ^ (1 / 2 - ε) := by
    have hcast : (Atyp.card : ℝ) = (Atyp_sm.card : ℝ) + (Atyp_lg.card : ℝ) := by exact_mod_cast hsplit
    rw [hcast]
    have hlg2 : (Atyp_lg.card : ℝ) ≤
        (3 * (k : ℝ)) * ((1 + Cs) * C_V + Cs) * ((N : ℝ) / L) / L ^ (1 / 2 - ε) := by
      have hinner : ((1 + Cs) * C_V) * ((N : ℝ) / L) * L ^ (-(1 / 2 - ε / 4)) + Cs * (y * Real.log y) ≤
          ((1 + Cs) * C_V + Cs) * ((N : ℝ) / L) * L ^ (-(1 / 2 - ε / 4)) := by
        have := mul_le_mul_of_nonneg_left hylog_small hCs.le
        linarith
      calc (Atyp_lg.card : ℝ)
          ≤ (SmallSets.card : ℝ) * (((1 + Cs) * C_V + Cs) * ((N : ℝ) / L) * L ^ (-(1 / 2 - ε / 4))) :=
            hlg_le.trans (mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _))
        _ ≤ ((3 * (k : ℝ)) * L ^ (ε / 4)) * (((1 + Cs) * C_V + Cs) * ((N : ℝ) / L) * L ^ (-(1 / 2 - ε / 4))) :=
            mul_le_mul_of_nonneg_right hSmall_card (by positivity)
        _ = (3 * (k : ℝ)) * ((1 + Cs) * C_V + Cs) * ((N : ℝ) / L) * (L ^ (ε / 4) * L ^ (-(1 / 2 - ε / 4))) := by ring
        _ ≤ (3 * (k : ℝ)) * ((1 + Cs) * C_V + Cs) * ((N : ℝ) / L) * (1 / L ^ (1 / 2 - ε)) :=
            mul_le_mul_of_nonneg_left hpow_comb (by positivity)
        _ = _ := by rw [mul_one_div]
    linarith [hsm_le.trans hz0_small]
  calc (Atyp.card : ℝ)
      ≤ ((3 * (k : ℝ)) * ((1 + Cs) * C_V + Cs) + 1) * (((N : ℝ) / L) / L ^ (1 / 2 - ε)) := by
        linarith [show (3 * (k : ℝ)) * ((1 + Cs) * C_V + Cs) * ((N : ℝ) / L) / L ^ (1 / 2 - ε) +
          ((N : ℝ) / L) / L ^ (1 / 2 - ε) =
          ((3 * (k : ℝ)) * ((1 + Cs) * C_V + Cs) + 1) * (((N : ℝ) / L) / L ^ (1 / 2 - ε)) by ring]
    _ ≤ ((3 * (k : ℝ)) * ((1 + Cs) * C_V + Cs) + 1) * ((2 * (piNat N : ℝ)) / L ^ (1 / 2 - ε)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact div_le_div_of_nonneg_right hpi_lo (Real.rpow_pos_of_pos hL_pos _).le
    _ = (2 * ((3 * (k : ℝ)) * ((1 + Cs) * C_V + Cs) + 1)) * (piNat N : ℝ) / L ^ (1 / 2 - ε) := by ring
    _ ≤ C_tot * (piNat N : ℝ) / L ^ (1 / 2 - ε) := by
        refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hL_pos _).le
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        dsimp only [C_tot]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith

end KcOmegaParityExceptionalIntervalV2.AtypicalPrimes

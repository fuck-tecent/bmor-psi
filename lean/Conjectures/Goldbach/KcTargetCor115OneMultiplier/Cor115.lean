import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.Stmts
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.SupOfStrong
import Conjectures.Goldbach.KcTargetCor115OneMultiplier.Ii
import Conjectures.Goldbach.KcTargetCor115OneMultiplier.Primes
import Conjectures.Goldbach.KcTargetCor115OneMultiplier.Count
import Conjectures.Goldbach.KcTargetCor115OneMultiplier.Astar

/-! Corollary 1.15 (one multiplier for many targets, on shorter intervals) from the strong form
of Theorem 1.14 and the sieve bound, through Theorem 1.14(ii) (`thm114ii_of_strong`); proof of
Corollary 1.15 in the paper.  Owner KPC (block cor115). -/

namespace KcCor115

open KcThm114

open Finset C115

/-- The conditions on `ℓ = log X` that hold for all large `ℓ`. -/
lemma C115.ev_ell (k : ℕ) (B C Z₀ s E : ℝ) (N₀ : ℕ) (hB : 0 < B) (hC : 0 < C) (hs : 0 < s)
    (D₀ : ℝ) (hD₀ : 0 < D₀) :
    ∀ᶠ ℓ : ℝ in Filter.atTop, 4 ≤ ℓ ∧ Z₀ ≤ ℓ ^ B ∧ D₀ ≤ ℓ ∧
      2 * C * D₀ ^ k * Real.log (ℓ + 1) ^ (k + 2) < ℓ ^ s ∧
      2 * ℓ ^ (2 * E) ≤ Real.exp ℓ ∧ (N₀ : ℝ) ≤ Real.exp ℓ := by
  have h2 := (tendsto_rpow_atTop hB).eventually (Filter.eventually_ge_atTop Z₀)
  have hK : (0 : ℝ) < 2 ^ (k + 2) * (4 * C * D₀ ^ k) := by positivity
  have h5 := (isLittleO_log_rpow_rpow_atTop ((k + 2 : ℕ) : ℝ) hs).bound
    (show (0 : ℝ) < 1 / (2 ^ (k + 2) * (4 * C * D₀ ^ k)) by positivity)
  have h6 := (isLittleO_rpow_exp_pos_mul_atTop (2 * E) (show (0 : ℝ) < 1 by norm_num)).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have h7 := Real.tendsto_exp_atTop.eventually (Filter.eventually_ge_atTop (N₀ : ℝ))
  filter_upwards [Filter.eventually_ge_atTop (4 : ℝ), Filter.eventually_ge_atTop D₀, h2, h5, h6,
    h7] with ℓ h4 hD h2' h5' h6' h7'
  have hℓ0 : 0 < ℓ := by linarith
  refine ⟨h4, h2', hD, ?_, ?_, h7'⟩
  · have hl1 : 0 ≤ Real.log ℓ := Real.log_nonneg (by linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl1 _),
      abs_of_nonneg (Real.rpow_nonneg hℓ0.le _), Real.rpow_natCast] at h5'
    have hlog : Real.log (ℓ + 1) ≤ 2 * Real.log ℓ := by
      rw [← Real.log_rpow hℓ0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact Real.log_le_log (by linarith) (by nlinarith)
    have hlog0 : 0 ≤ Real.log (ℓ + 1) := Real.log_nonneg (by linarith)
    have hp : Real.log (ℓ + 1) ^ (k + 2) ≤ (2 * Real.log ℓ) ^ (k + 2) :=
      pow_le_pow_left₀ hlog0 hlog _
    rw [mul_pow] at hp
    have hs0 : 0 < ℓ ^ s := Real.rpow_pos_of_pos hℓ0 _
    have hA : 0 < 2 * C * D₀ ^ k := by positivity
    have h2p : (0 : ℝ) < 2 ^ (k + 2) := by positivity
    calc 2 * C * D₀ ^ k * Real.log (ℓ + 1) ^ (k + 2)
        ≤ 2 * C * D₀ ^ k * (2 ^ (k + 2) * Real.log ℓ ^ (k + 2)) :=
          mul_le_mul_of_nonneg_left hp hA.le
      _ ≤ 2 * C * D₀ ^ k * (2 ^ (k + 2) * (1 / (2 ^ (k + 2) * (4 * C * D₀ ^ k)) * ℓ ^ s)) := by
          gcongr
      _ = ℓ ^ s / 2 := by field_simp; ring
      _ < ℓ ^ s := by linarith
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hℓ0.le _),
      abs_of_nonneg (Real.exp_pos _).le, one_mul] at h6'
    linarith

set_option maxHeartbeats 16000000 in
/-- Corollary 1.15 from the strong first assertion of Theorem 1.14 and the sieve bound. -/
theorem cor115_of_strong (hS : SupStrongStmt) (hU : SieveUpperStmt) : Cor115Stmt := by
  classical
  intro h11 γ β μ σ hγ hβ hμ hσ hsum k hk
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set K : ℕ := k' + 1 with hKdef
  have hK0 : (0 : ℝ) < (K : ℝ) := by positivity
  obtain ⟨B₁, hB₁, hii⟩ := thm114ii_of_strong hS hU (hyp11w_of_hyp11 h11) γ hγ K hk
  set s : ℝ := (γ - σ - β - μ) / 2 with hsdef
  have hs : 0 < s := by rw [hsdef]; linarith
  set σ' : ℝ := σ + s with hσ'def
  set B : ℝ := max B₁ (4 * μ + β + 4) with hBdef
  have hBB₁ : B₁ ≤ B := le_max_left _ _
  have hB4 : 4 * μ + β + 4 ≤ B := le_max_right _ _
  have hB2 : 2 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  obtain ⟨C, hC, N₀, hE⟩ := hii B hBB₁ σ' (by rw [hσ'def]; linarith)
    (by rw [hσ'def, hsdef]; linarith)
  choose! E hEsub hEmass hEpt using hE
  obtain ⟨Z₀, _, hP⟩ := primes_in_class K hk1
  set Emax : ℝ := (7 : ℝ) ^ K * B with hEmax
  have h7K : (1 : ℝ) ≤ (7 : ℝ) ^ K := one_le_pow₀ (by norm_num)
  have hEmax1 : 1 ≤ Emax := by rw [hEmax]; nlinarith
  set Ex : ℝ := B * ((7 : ℝ) ^ K - 1) / 6 with hExdef
  have hEx0 : 0 ≤ Ex := by rw [hExdef]; have : 0 ≤ (7 : ℝ) ^ K - 1 := by linarith
                           positivity
  set D₀ : ℝ := 24 * (K : ℝ) * Emax with hD₀
  have hD₀0 : 0 < D₀ := by positivity
  obtain ⟨ℓ₀, hℓ₀⟩ := Filter.eventually_atTop.mp
    (C115.ev_ell K B C Z₀ s Ex N₀ hB0 hC hs D₀ hD₀0)
  refine ⟨2 * B, by linarith, Real.exp (max ℓ₀ 0), ?_⟩
  intro X hX Ts hTs hTcard b m hm hmX hbm
  set ℓ := Real.log X with hℓdef
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hℓge : ℓ₀ ≤ ℓ := by
    have := Real.log_le_log (Real.exp_pos _) hX
    rw [Real.log_exp] at this
    exact le_trans (le_max_left _ _) this
  obtain ⟨hℓ4, hℓZ, hℓD, hℓfin, hℓexp, hℓN₀⟩ := hℓ₀ ℓ hℓge
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hXe : Real.exp ℓ = X := Real.exp_log hXpos
  have hlog1 : Real.log (ℓ + 1) ≤ ℓ := by
    have := Real.log_le_sub_one_of_pos (show 0 < ℓ + 1 by linarith); linarith
  have hlog1p : 0 < Real.log (ℓ + 1) := Real.log_pos (by linarith)
  have hm0 : 0 < m := by omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hℓμ : (m : ℝ) ≤ ℓ ^ μ := hmX
  have hℓμB : ℓ ^ μ ≤ ℓ ^ B := Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
  -- facts on the targets
  have hNfacts : ∀ N ∈ Ts, Even N ∧ X ≤ (N : ℝ) ∧ (N : ℝ) ≤ 2 * X ∧ 1 ≤ N ∧ N₀ ≤ N ∧
      ℓ ≤ Real.log (N : ℝ) ∧ Real.log (N : ℝ) ≤ ℓ + 1 := by
    intro N hN
    obtain ⟨hev, h1, h2⟩ := hTs N hN
    have hNpos : (0 : ℝ) < N := by linarith
    refine ⟨hev, h1, h2, ?_, ?_, Real.log_le_log hXpos h1, ?_⟩
    · have : (1 : ℝ) ≤ N := by
        by_contra hc
        push Not at hc
        have : (N : ℝ) = 0 := by
          have h0 : N = 0 := by
            by_contra hn
            have : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
            linarith
          rw [h0]; simp
        linarith
      exact_mod_cast this
    · have : (N₀ : ℝ) ≤ N := by rw [← hXe] at h1; linarith
      exact_mod_cast this
    · have h3 := Real.log_le_log hNpos h2
      rw [Real.log_mul (by norm_num) hXpos.ne'] at h3
      have := Real.log_two_lt_d9
      linarith
  -- the intervals
  set c : ℝ := 1 + 1 / (2 * (K : ℝ)) with hcdef
  have hc1 : 1 ≤ c := by rw [hcdef]; have : 0 ≤ 1 / (2 * (K : ℝ)) := by positivity
                         linarith
  have hc2 : c ≤ 2 := by
    rw [hcdef]
    have : 1 / (2 * (K : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ K := by exact_mod_cast hk1
      linarith
    linarith
  set Z : ℕ → ℝ := fun i => (ℓ + 1) ^ ((7 : ℝ) ^ i * B) with hZdef
  have hZpos : ∀ i, 0 < Z i := fun i => by simp only [hZdef]; positivity
  have he1 : ∀ i : ℕ, 1 ≤ (7 : ℝ) ^ i * B := fun i => by
    have : (1 : ℝ) ≤ (7 : ℝ) ^ i := one_le_pow₀ (by norm_num)
    nlinarith
  have hZB : ∀ i, ℓ ^ B ≤ Z i := by
    intro i
    simp only [hZdef]
    calc ℓ ^ B ≤ (ℓ + 1) ^ B := Real.rpow_le_rpow hℓ0.le (by linarith) hB0.le
      _ ≤ (ℓ + 1) ^ ((7 : ℝ) ^ i * B) := Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by have : (1 : ℝ) ≤ (7 : ℝ) ^ i := one_le_pow₀ (by norm_num)
              nlinarith)
  have hlogZ : ∀ i, i < K → Real.log (Z i) ≤ Emax * Real.log (ℓ + 1) ∧ 0 < Real.log (Z i) := by
    intro i hi
    simp only [hZdef]
    rw [Real.log_rpow (by linarith)]
    have h7 : (7 : ℝ) ^ i ≤ (7 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hi.le
    refine ⟨?_, ?_⟩
    · rw [hEmax]; exact mul_le_mul_of_nonneg_right (by nlinarith) hlog1p.le
    · have := he1 i; positivity
  -- the excluded primes
  set Excl := Ts.biUnion Nat.primeFactors with hExcl
  have hExclc : (Excl.card : ℝ) ≤ 3 * ℓ ^ (1 + β) := by
    have h1 : Excl.card ≤ ∑ N ∈ Ts, N.primeFactors.card := Finset.card_biUnion_le
    have h2 : ∀ N ∈ Ts, (N.primeFactors.card : ℝ) ≤ 2 * (ℓ + 1) := by
      intro N hN
      obtain ⟨_, _, _, hN1, _, _, hL2⟩ := hNfacts N hN
      have := card_primeFactors_le N hN1
      linarith
    have h3 : (Excl.card : ℝ) ≤ (Ts.card : ℝ) * (2 * (ℓ + 1)) := by
      have : (Excl.card : ℝ) ≤ ∑ N ∈ Ts, (N.primeFactors.card : ℝ) := by exact_mod_cast h1
      refine le_trans this ?_
      calc ∑ N ∈ Ts, (N.primeFactors.card : ℝ) ≤ ∑ _N ∈ Ts, 2 * (ℓ + 1) := Finset.sum_le_sum h2
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h4 : ℓ ^ (1 + β) = ℓ * ℓ ^ β := by
      rw [Real.rpow_add hℓ0, Real.rpow_one]
    have hb0 : 0 ≤ ℓ ^ β := Real.rpow_nonneg hℓ0.le _
    rw [h4]
    calc (Excl.card : ℝ) ≤ (Ts.card : ℝ) * (2 * (ℓ + 1)) := h3
      _ ≤ ℓ ^ β * (2 * (ℓ + 1)) := mul_le_mul_of_nonneg_right hTcard (by linarith)
      _ ≤ 3 * (ℓ * ℓ ^ β) := by nlinarith
  -- the sets of primes
  set G : Fin K → Finset ℕ := fun i =>
    (Finset.Ioc ⌊Z i⌋₊ ⌊c * Z i⌋₊).filter (fun p => p.Prime ∧ p ∉ Excl) with hGdef
  have hGfacts : ∀ i : Fin K, ∀ p ∈ G i, p.Prime ∧ p ∉ Excl ∧ Z i < (p : ℝ) ∧
      (p : ℝ) ≤ ℓ ^ (2 * ((7 : ℝ) ^ (i : ℕ) * B)) := by
    intro i p hp
    simp only [hGdef, Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    refine ⟨h3, h4, (Nat.floor_lt (hZpos _).le).mp h1, ?_⟩
    have h5 : (p : ℝ) ≤ c * Z i := (Nat.le_floor_iff (by have := hZpos i; positivity)).mp h2
    exact le_trans h5 (upper_interval ℓ _ c hℓ4 (he1 i) (by linarith) hc2)
  have hdisj : ∀ i j : Fin K, ∀ p, p ∈ G i → p ∈ G j → i = j := by
    intro i j p hi hj
    obtain ⟨_, _, hi1, hi2⟩ := hGfacts i p hi
    obtain ⟨_, _, hj1, hj2⟩ := hGfacts j p hj
    have key := interval_mark ℓ ℓ B hB0 hℓ1 le_rfl (by linarith) (i : ℕ) (j : ℕ) (p : ℝ) hj1 hj2
    have hcond : ℓ ^ ((7 : ℝ) ^ (i : ℕ) * B) < (p : ℝ) ∧
        (p : ℝ) ≤ ℓ ^ (2 * ((7 : ℝ) ^ (i : ℕ) * B)) := by
      refine ⟨lt_of_le_of_lt ?_ hi1, hi2⟩
      exact Real.rpow_le_rpow hℓ0.le (by linarith) (by have := he1 i; linarith)
    exact Fin.ext (key.mp hcond)
  have hprime : ∀ i, ∀ p ∈ G i, p.Prime := fun i p hp => (hGfacts i p hp).1
  have hcop : ∀ i, ∀ p ∈ G i, Nat.Coprime p m := by
    intro i p hp
    obtain ⟨hpp, _, hp1, _⟩ := hGfacts i p hp
    have hmp : (m : ℝ) < p := by
      have := hZB i
      linarith
    have hmp' : m < p := by exact_mod_cast hmp
    rw [Nat.Prime.coprime_iff_not_dvd hpp]
    intro hd
    have := Nat.le_of_dvd hm0 hd
    omega
  -- the count of the primes of a class
  have hcnt : ∀ i : ℕ, i < K → ∀ m' r' : ℕ, 1 ≤ m' → (m' : ℝ) ≤ ℓ ^ μ → Nat.Coprime r' m' →
      Z i / (8 * (K : ℝ) * (m' : ℝ) * Real.log (Z i)) ≤
        ((((Finset.Ioc ⌊Z i⌋₊ ⌊c * Z i⌋₊).filter (fun p => p.Prime ∧ p ∉ Excl)).filter
          (fun p => p % m' = r' % m')).card : ℝ) := by
    intro i hi m' r' hm' hm'ℓ hr'
    have hm'R : (1 : ℝ) ≤ m' := by exact_mod_cast hm'
    have hm4 : (m' : ℝ) ^ 4 ≤ Z i := by
      have h1 : (m' : ℝ) ^ 4 ≤ (ℓ ^ μ) ^ 4 := pow_le_pow_left₀ (by positivity) hm'ℓ 4
      have h2 : (ℓ ^ μ) ^ 4 = ℓ ^ (4 * μ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le]; norm_num; ring_nf
      have h3 : ℓ ^ (4 * μ) ≤ ℓ ^ B := Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
      linarith [hZB i]
    have hZ0i : Z₀ ≤ Z i := le_trans hℓZ (hZB i)
    have hPi := hP (Z i) hZ0i m' r' hm' hm4 hr'
    set P := (Finset.Ioc ⌊Z i⌋₊ ⌊(1 + 1 / (2 * (K : ℝ))) * Z i⌋₊).filter
      (fun p => p.Prime ∧ p % m' = r' % m') with hPdef
    have hsub : P.filter (fun p => p ∉ Excl) ⊆
        ((Finset.Ioc ⌊Z i⌋₊ ⌊c * Z i⌋₊).filter (fun p => p.Prime ∧ p ∉ Excl)).filter
          (fun p => p % m' = r' % m') := by
      intro p hp
      simp only [hPdef, Finset.mem_filter] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2.1, hp.2⟩, hp.1.2.2⟩
    have hsplit := Finset.card_filter_add_card_filter_not (s := P) (fun p => p ∈ Excl)
    have hin : (P.filter (fun p => p ∈ Excl)).card ≤ Excl.card := by
      apply Finset.card_le_card
      intro p hp
      exact (Finset.mem_filter.mp hp).2
    have hcard : (P.card : ℝ) - (Excl.card : ℝ) ≤
        ((((Finset.Ioc ⌊Z i⌋₊ ⌊c * Z i⌋₊).filter (fun p => p.Prime ∧ p ∉ Excl)).filter
          (fun p => p % m' = r' % m')).card : ℝ) := by
      have h1 : (P.filter (fun p => ¬ p ∈ Excl)).card ≤
          (((Finset.Ioc ⌊Z i⌋₊ ⌊c * Z i⌋₊).filter (fun p => p.Prime ∧ p ∉ Excl)).filter
            (fun p => p % m' = r' % m')).card := Finset.card_le_card hsub
      have h2 : (P.card : ℝ) = ((P.filter (fun p => p ∈ Excl)).card : ℝ) +
          ((P.filter (fun p => ¬ p ∈ Excl)).card : ℝ) := by exact_mod_cast hsplit.symm
      have h3 : ((P.filter (fun p => p ∈ Excl)).card : ℝ) ≤ (Excl.card : ℝ) := by
        exact_mod_cast hin
      have h4 : ((P.filter (fun p => ¬ p ∈ Excl)).card : ℝ) ≤
          ((((Finset.Ioc ⌊Z i⌋₊ ⌊c * Z i⌋₊).filter (fun p => p.Prime ∧ p ∉ Excl)).filter
            (fun p => p % m' = r' % m')).card : ℝ) := by exact_mod_cast h1
      linarith
    obtain ⟨hlZ, hlZ0⟩ := hlogZ i hi
    -- `3 ℓ^(1+β) ≤ Z / (8 K m' log Z)`
    have hsmall : 3 * ℓ ^ (1 + β) ≤ Z i / (8 * (K : ℝ) * (m' : ℝ) * Real.log (Z i)) := by
      rw [le_div_iff₀ (by positivity)]
      have e1 : ℓ ^ (1 + β) * ℓ ^ μ * ℓ * ℓ = ℓ ^ (3 + β + μ) := by
        rw [← Real.rpow_add hℓ0, show ℓ ^ (1 + β + μ) * ℓ = ℓ ^ (1 + β + μ) * ℓ ^ (1 : ℝ) by
          rw [Real.rpow_one], ← Real.rpow_add hℓ0, show ℓ ^ (1 + β + μ + 1) * ℓ =
            ℓ ^ (1 + β + μ + 1) * ℓ ^ (1 : ℝ) by rw [Real.rpow_one], ← Real.rpow_add hℓ0]
        ring_nf
      have e2 : ℓ ^ (3 + β + μ) ≤ ℓ ^ B := Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
      have hb0 : 0 ≤ ℓ ^ (1 + β) := Real.rpow_nonneg hℓ0.le _
      have hlogZ' : Real.log (Z i) ≤ Emax * ℓ := le_trans hlZ
        (mul_le_mul_of_nonneg_left hlog1 (by linarith))
      calc 3 * ℓ ^ (1 + β) * (8 * (K : ℝ) * (m' : ℝ) * Real.log (Z i))
          = 24 * (K : ℝ) * ℓ ^ (1 + β) * (m' : ℝ) * Real.log (Z i) := by ring
        _ ≤ 24 * (K : ℝ) * ℓ ^ (1 + β) * ℓ ^ μ * (Emax * ℓ) := by gcongr
        _ = D₀ * (ℓ ^ (1 + β) * ℓ ^ μ * ℓ) := by rw [hD₀]; ring
        _ ≤ ℓ * (ℓ ^ (1 + β) * ℓ ^ μ * ℓ) := by
            apply mul_le_mul_of_nonneg_right hℓD; positivity
        _ = ℓ ^ (3 + β + μ) := by rw [← e1]; ring
        _ ≤ ℓ ^ B := e2
        _ ≤ Z i := hZB i
    have hhalf : Z i / (8 * (K : ℝ) * (m' : ℝ) * Real.log (Z i)) =
        Z i / (4 * (K : ℝ) * (m' : ℝ) * Real.log (Z i)) -
          Z i / (8 * (K : ℝ) * (m' : ℝ) * Real.log (Z i)) := by
      field_simp; ring
    have hPi' : Z i / (4 * (K : ℝ) * (m' : ℝ) * Real.log (Z i)) ≤ (P.card : ℝ) := by
      rw [hPdef]; exact hPi
    linarith
  -- the set of good tuples and its size
  set D : ℝ := 8 * (K : ℝ) * Emax * Real.log (ℓ + 1) with hDdef
  have hD0 : 0 < D := by positivity
  have hZD : ∀ i : ℕ, i < K → ∀ m' : ℕ, 1 ≤ m' →
      Z i / ((m' : ℝ) * D) ≤ Z i / (8 * (K : ℝ) * (m' : ℝ) * Real.log (Z i)) := by
    intro i hi m' hm'
    obtain ⟨hlZ, hlZ0⟩ := hlogZ i hi
    have hm'R : (1 : ℝ) ≤ m' := by exact_mod_cast hm'
    apply div_le_div_of_nonneg_left (hZpos i).le (by positivity)
    rw [hDdef]
    have : 8 * (K : ℝ) * (m' : ℝ) * Real.log (Z i) ≤
        8 * (K : ℝ) * (m' : ℝ) * (Emax * Real.log (ℓ + 1)) :=
      mul_le_mul_of_nonneg_left hlZ (by positivity)
    linarith
  set good := (Fintype.piFinset G).filter (fun t => (∏ i, t i) % m = b % m) with hgood
  have hG0 : ∀ r : ℕ, Nat.Coprime r m →
      Z 0 / ((m : ℝ) * D) ≤ (((G 0).filter (fun p => p % m = r % m)).card : ℝ) := by
    intro r hr
    have := hcnt 0 (by omega) m r hm hℓμ hr
    exact le_trans (hZD 0 (by omega) m hm) this
  have hGs : ∀ i : Fin k', Z ((i : ℕ) + 1) / D ≤ ((G i.succ).card : ℝ) := by
    intro i
    have h1 := hcnt ((i : ℕ) + 1) (by have := i.isLt; omega) 1 0 le_rfl
      (Real.one_le_rpow hℓ1 hμ) (Nat.coprime_one_right 0)
    have h2 := hZD ((i : ℕ) + 1) (by have := i.isLt; omega) 1 le_rfl
    have e : ((Finset.Ioc ⌊Z ((i : ℕ) + 1)⌋₊ ⌊c * Z ((i : ℕ) + 1)⌋₊).filter
        (fun p => p.Prime ∧ p ∉ Excl)).filter (fun p => p % 1 = 0 % 1) = G i.succ := by
      rw [Finset.filter_true_of_mem (fun p _ => by rw [Nat.mod_one, Nat.mod_one])]
      simp only [hGdef, Fin.val_succ]
    rw [e] at h1
    simp only [Nat.cast_one, one_mul] at h2
    linarith
  have hcount := count_class k' G m b hm0 hbm hcop (Z 0 / ((m : ℝ) * D)) hG0
  set Astar : ℝ := ∏ i : Fin K, Z (i : ℕ) with hAstar
  have hApos : 0 < Astar := Finset.prod_pos (fun i _ => hZpos _)
  have hAeq : Astar = (ℓ + 1) ^ Ex := by
    rw [hAstar, hExdef]
    exact prod_Z ℓ B (by linarith) K
  have hgoodlow : Astar / ((m : ℝ) * D ^ K) ≤ (good.card : ℝ) := by
    refine le_trans ?_ hcount
    have hprod : ∏ i : Fin k', (Z ((i : ℕ) + 1) / D) ≤ ∏ i : Fin k', ((G i.succ).card : ℝ) :=
      Finset.prod_le_prod₀ (fun i _ => by have := hZpos ((i : ℕ) + 1); positivity)
        (fun i _ => hGs i)
    have e1 : ∏ i : Fin k', (Z ((i : ℕ) + 1) / D) = (∏ i : Fin k', Z ((i : ℕ) + 1)) / D ^ k' := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have e2 : Astar = Z 0 * ∏ i : Fin k', Z ((i : ℕ) + 1) := by
      rw [hAstar, Fin.prod_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ]
    have hc0 : 0 ≤ Z 0 / ((m : ℝ) * D) := by have := hZpos 0; positivity
    calc Astar / ((m : ℝ) * D ^ K) = Z 0 / ((m : ℝ) * D) *
          ((∏ i : Fin k', Z ((i : ℕ) + 1)) / D ^ k') := by
          rw [e2, hKdef, pow_succ]; field_simp
      _ = Z 0 / ((m : ℝ) * D) * ∏ i : Fin k', (Z ((i : ℕ) + 1) / D) := by rw [e1]
      _ ≤ Z 0 / ((m : ℝ) * D) * ∏ i : Fin k', ((G i.succ).card : ℝ) :=
          mul_le_mul_of_nonneg_left hprod hc0
  -- products are at most `2 A*`
  have hprod_le : ∀ t ∈ Fintype.piFinset G, (((∏ i, t i : ℕ)) : ℝ) ≤ 2 * Astar := by
    intro t ht
    have h1 : ∀ i, (t i : ℝ) ≤ c * Z i := by
      intro i
      have hti := Fintype.mem_piFinset.mp ht i
      simp only [hGdef, Finset.mem_filter, Finset.mem_Ioc] at hti
      exact (Nat.le_floor_iff (by have := hZpos i; positivity)).mp hti.1.2
    push_cast
    calc ∏ i, (t i : ℝ) ≤ ∏ i : Fin K, (c * Z i) :=
          Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => h1 i)
      _ = c ^ K * Astar := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ 2 * Astar := mul_le_mul_of_nonneg_right (one_add_pow_le_two K hk1) hApos.le
  have hgoodsub : good ⊆ Fintype.piFinset G := Finset.filter_subset _ _
  -- the exceptional tuples
  set W : ℝ := C * ℓ ^ (-(γ - σ')) * Real.log (ℓ + 1) ^ 2 with hW
  have hEN : ∀ N ∈ Ts, ∑ a ∈ E N, (1 : ℝ) / (a : ℝ) ≤ W := by
    intro N hN
    obtain ⟨hev, _, _, _, hN₀N, hL1, hL2⟩ := hNfacts N hN
    refine le_trans (hEmass N hN₀N hev) ?_
    have hL0 : 0 < Real.log (N : ℝ) := by linarith
    have hgs : 0 < γ - σ' := by rw [hσ'def, hsdef]; linarith
    have h1 : Real.log (N : ℝ) ^ (-(γ - σ')) ≤ ℓ ^ (-(γ - σ')) := by
      rw [Real.rpow_neg hL0.le, Real.rpow_neg hℓ0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hℓ0 _)
        (Real.rpow_le_rpow hℓ0.le hL1 hgs.le)
    have h2 : Real.log (Real.log (N : ℝ)) ^ 2 ≤ Real.log (ℓ + 1) ^ 2 := by
      have a1 : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg (by linarith)
      have a2 : Real.log (Real.log (N : ℝ)) ≤ Real.log (ℓ + 1) := Real.log_le_log hL0 hL2
      nlinarith
    rw [hW]
    have : 0 ≤ Real.log (Real.log (N : ℝ)) ^ 2 := sq_nonneg _
    have : 0 ≤ ℓ ^ (-(γ - σ')) := Real.rpow_nonneg hℓ0.le _
    calc C * Real.log (N : ℝ) ^ (-(γ - σ')) * Real.log (Real.log (N : ℝ)) ^ 2
        ≤ C * ℓ ^ (-(γ - σ')) * Real.log (Real.log (N : ℝ)) ^ 2 := by gcongr
      _ ≤ C * ℓ ^ (-(γ - σ')) * Real.log (ℓ + 1) ^ 2 := by gcongr
  set bad := good.filter (fun t => ∃ N ∈ Ts, (∏ i, t i) ∈ E N) with hbad
  have hbadN : ∀ N ∈ Ts, ((good.filter (fun t => (∏ i, t i) ∈ E N)).card : ℝ) ≤ 2 * Astar * W := by
    intro N hN
    have hinj := prod_injOn G hprime hdisj
    have h1 : (good.filter (fun t => (∏ i, t i) ∈ E N)).card ≤
        ((E N).filter (fun a : ℕ => (a : ℝ) ≤ 2 * Astar)).card := by
      apply Finset.card_le_card_of_injOn (fun t => ∏ i, t i)
      · intro t ht
        obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨ht2, hprod_le t (hgoodsub ht1)⟩
      · intro t₁ h₁ t₂ h₂ h
        exact hinj (hgoodsub (Finset.mem_filter.mp h₁).1) (hgoodsub (Finset.mem_filter.mp h₂).1) h
    have h2 : (((E N).filter (fun a : ℕ => (a : ℝ) ≤ 2 * Astar)).card : ℝ) ≤
        2 * Astar * ∑ a ∈ E N, (1 : ℝ) / (a : ℝ) := by
      obtain ⟨hev, _, _, _, hN₀N, _, _⟩ := hNfacts N hN
      have hpos : ∀ a ∈ E N, (0 : ℝ) < a := by
        intro a ha
        have := hEsub N hN₀N hev ha
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp this).1).1
        exact_mod_cast h1
      rw [Finset.mul_sum, Finset.card_eq_sum_ones]
      push_cast
      calc ∑ a ∈ (E N).filter (fun a : ℕ => (a : ℝ) ≤ 2 * Astar), (1 : ℝ)
          ≤ ∑ a ∈ (E N).filter (fun a : ℕ => (a : ℝ) ≤ 2 * Astar), 2 * Astar * (1 / (a : ℝ)) := by
            refine Finset.sum_le_sum (fun a ha => ?_)
            obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
            have := hpos a ha1
            rw [mul_one_div, le_div_iff₀ this]
            linarith
        _ ≤ ∑ a ∈ E N, 2 * Astar * (1 / (a : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun a ha _ => by have := hpos a ha; positivity)
    have h3 := hEN N hN
    have h1' : ((good.filter (fun t => (∏ i, t i) ∈ E N)).card : ℝ) ≤
        (((E N).filter (fun a : ℕ => (a : ℝ) ≤ 2 * Astar)).card : ℝ) := by exact_mod_cast h1
    calc _ ≤ _ := h1'
      _ ≤ 2 * Astar * ∑ a ∈ E N, (1 : ℝ) / (a : ℝ) := h2
      _ ≤ 2 * Astar * W := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hbadc : (bad.card : ℝ) ≤ ℓ ^ β * (2 * Astar * W) := by
    have hsub : bad ⊆ Ts.biUnion (fun N => good.filter (fun t => (∏ i, t i) ∈ E N)) := by
      intro t ht
      obtain ⟨ht1, N, hN, hNt⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_biUnion.mpr ⟨N, hN, Finset.mem_filter.mpr ⟨ht1, hNt⟩⟩
    have h1 : bad.card ≤ ∑ N ∈ Ts, (good.filter (fun t => (∏ i, t i) ∈ E N)).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have h1' : (bad.card : ℝ) ≤ ∑ N ∈ Ts, ((good.filter (fun t => (∏ i, t i) ∈ E N)).card : ℝ) := by
      exact_mod_cast h1
    have hW0 : 0 ≤ W := by rw [hW]; have := Real.rpow_nonneg hℓ0.le (-(γ - σ')); positivity
    calc (bad.card : ℝ) ≤ ∑ N ∈ Ts, ((good.filter (fun t => (∏ i, t i) ∈ E N)).card : ℝ) := h1'
      _ ≤ ∑ _N ∈ Ts, 2 * Astar * W := Finset.sum_le_sum hbadN
      _ = (Ts.card : ℝ) * (2 * Astar * W) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ℓ ^ β * (2 * Astar * W) := mul_le_mul_of_nonneg_right hTcard (by positivity)
  have hlt : (bad.card : ℝ) < (good.card : ℝ) := by
    refine lt_of_le_of_lt hbadc (lt_of_lt_of_le ?_ hgoodlow)
    -- `ℓ^β 2 W m D^K < 1`
    have hDK : D ^ K ≤ D₀ ^ K * Real.log (ℓ + 1) ^ K := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ hD0.le
      rw [hDdef, hD₀]
      have : 0 ≤ Emax * Real.log (ℓ + 1) := by positivity
      nlinarith
    have hrp : ℓ ^ β * ℓ ^ (-(γ - σ')) * ℓ ^ μ = ℓ ^ (-s) := by
      rw [← Real.rpow_add hℓ0, ← Real.rpow_add hℓ0]
      congr 1
      rw [hσ'def, hsdef]; ring
    have hsinv : ℓ ^ (-s) * ℓ ^ s = 1 := by rw [← Real.rpow_add hℓ0]; simp
    have hs0 : 0 < ℓ ^ s := Real.rpow_pos_of_pos hℓ0 _
    have hkey : ℓ ^ β * (2 * W) * ((m : ℝ) * D ^ K) < 1 := by
      have hb0 : 0 ≤ ℓ ^ β := Real.rpow_nonneg hℓ0.le _
      have hg0 : 0 ≤ ℓ ^ (-(γ - σ')) := Real.rpow_nonneg hℓ0.le _
      have hl2 : 0 ≤ Real.log (ℓ + 1) ^ 2 := sq_nonneg _
      calc ℓ ^ β * (2 * W) * ((m : ℝ) * D ^ K)
          ≤ ℓ ^ β * (2 * W) * (ℓ ^ μ * (D₀ ^ K * Real.log (ℓ + 1) ^ K)) := by
            apply mul_le_mul_of_nonneg_left _ (by rw [hW]; positivity)
            exact mul_le_mul hℓμ hDK (by positivity) (by positivity)
        _ = (ℓ ^ β * ℓ ^ (-(γ - σ')) * ℓ ^ μ) *
              (2 * C * D₀ ^ K * Real.log (ℓ + 1) ^ (K + 2)) := by rw [hW]; ring
        _ = ℓ ^ (-s) * (2 * C * D₀ ^ K * Real.log (ℓ + 1) ^ (K + 2)) := by rw [hrp]
        _ < ℓ ^ (-s) * ℓ ^ s := mul_lt_mul_of_pos_left hℓfin (Real.rpow_pos_of_pos hℓ0 _)
        _ = 1 := hsinv
    have hmD : 0 < (m : ℝ) * D ^ K := by positivity
    rw [lt_div_iff₀ hmD]
    calc ℓ ^ β * (2 * Astar * W) * ((m : ℝ) * D ^ K)
        = Astar * (ℓ ^ β * (2 * W) * ((m : ℝ) * D ^ K)) := by ring
      _ < Astar * 1 := mul_lt_mul_of_pos_left hkey hApos
      _ = Astar := mul_one _
  have hlt' : bad.card < good.card := by exact_mod_cast hlt
  obtain ⟨t, htgood, htbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt'
  have htG : t ∈ Fintype.piFinset G := hgoodsub htgood
  have htmem : ∀ i, t i ∈ G i := Fintype.mem_piFinset.mp htG
  have htinj : Function.Injective t := tuple_injective G hdisj t htG
  have htpr : ∀ i, (t i).Prime := fun i => hprime i (t i) (htmem i)
  have hnotE : ∀ N ∈ Ts, (∏ i, t i) ∉ E N := by
    intro N hN hE'
    exact htbad (Finset.mem_filter.mpr ⟨htgood, N, hN, hE'⟩)
  have hmod : (∏ i, t i) % m = b % m := (Finset.mem_filter.mp htgood).2
  obtain ⟨hpf, hsqf⟩ := primeFactors_tuple t htpr htinj
  have ha1 : 1 ≤ ∏ i, t i := Finset.prod_pos (fun i _ => (htpr i).pos)
  have haA : ((∏ i, t i : ℕ) : ℝ) ≤ 2 * ℓ ^ (2 * Ex) := by
    refine le_trans (hprod_le t htG) ?_
    rw [hAeq]
    have : (ℓ + 1) ^ Ex ≤ ℓ ^ (2 * Ex) := by
      rw [Real.rpow_mul hℓ0.le]
      apply Real.rpow_le_rpow (by linarith) _ hEx0
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith
    linarith
  refine ⟨∏ i, t i, t, rfl, htpr, htinj, ?_, ?_, hmod, ?_⟩
  · intro N hN i hdvd
    obtain ⟨_, _, _, hN1, _, _, _⟩ := hNfacts N hN
    have : t i ∈ Excl := Finset.mem_biUnion.mpr
      ⟨N, hN, Nat.mem_primeFactors.mpr ⟨htpr i, hdvd, by omega⟩⟩
    exact (hGfacts i (t i) (htmem i)).2.1 this
  · refine le_trans haA (le_of_eq ?_)
    rw [hExdef, Real.rpow_natCast]
    congr 2
    ring
  · intro S R Sa N hN x y hx hxy hy hd
    obtain ⟨hev, hXN, hN2X, hN1, hN₀N, hL1, hL2⟩ := hNfacts N hN
    have hL0 : 0 < Real.log (N : ℝ) := by linarith
    -- the multiplier is admissible for `N`
    have hmark : ∀ i j : Fin K, t j ∈ KcThm26.markSet N K (stdLam N B) i ↔ i = j := by
      intro i j
      rw [mem_markSet_stdLam N K B hL0 i (t j), Real.rpow_natCast]
      obtain ⟨_, hjE, hj1, hj2⟩ := hGfacts j (t j) (htmem j)
      have key := interval_mark ℓ (Real.log (N : ℝ)) B hB0 hℓ1 hL1 hL2 (i : ℕ) (j : ℕ)
        ((t j : ℕ) : ℝ) hj1 hj2
      have hdvd : ¬ t j ∣ N := by
        intro hdvd
        exact hjE (Finset.mem_biUnion.mpr
          ⟨N, hN, Nat.mem_primeFactors.mpr ⟨htpr j, hdvd, by omega⟩⟩)
      have htjN : t j ≤ N := by
        have h1 : t j ≤ ∏ i, t i := Nat.le_of_dvd ha1 (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
        have h2 : ((∏ i, t i : ℕ) : ℝ) ≤ N := by
          have := hℓexp; rw [hXe] at this; linarith
        have h3 : ∏ i, t i ≤ N := by exact_mod_cast h2
        omega
      have e2 : 2 * (7 : ℝ) ^ (i : ℕ) * B = 2 * ((7 : ℝ) ^ (i : ℕ) * B) := by ring
      rw [e2, key, Fin.val_inj]
      constructor
      · rintro ⟨_, _, _, h⟩; exact h
      · intro h
        exact ⟨Finset.mem_Icc.mpr ⟨(htpr j).one_lt.le, htjN⟩, htpr j, hdvd, h⟩
    have haAset : (∏ i, t i) ∈ Aset N K (stdLam N B) := by
      unfold Aset
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, ?_⟩, hsqf, ?_, ?_⟩
      · have h2 : ((∏ i, t i : ℕ) : ℝ) ≤ N := by
          have := hℓexp; rw [hXe] at this; linarith
        exact_mod_cast h2
      · rw [hpf, Finset.card_image_of_injective _ htinj, Finset.card_univ, Fintype.card_fin]
      · intro i
        rw [hpf, Finset.card_eq_one]
        refine ⟨t i, ?_⟩
        ext p
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨j, rfl⟩, hj⟩
          rw [(hmark i j).mp hj]
        · rintro rfl
          exact ⟨⟨i, rfl⟩, (hmark i i).mpr rfl⟩
    have key := hEpt N hN₀N hev (∏ i, t i) haAset (hnotE N hN) x y hx hxy hy hd
    have hpow : Real.log (N : ℝ) ^ (-σ') ≤ ℓ ^ (-σ) := by
      have h1 : Real.log (N : ℝ) ^ (-σ') ≤ ℓ ^ (-σ') := by
        rw [Real.rpow_neg hL0.le, Real.rpow_neg hℓ0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hℓ0 _)
          (Real.rpow_le_rpow hℓ0.le hL1 (by rw [hσ'def]; linarith))
      have h2 : ℓ ^ (-σ') ≤ ℓ ^ (-σ) :=
        Real.rpow_le_rpow_of_exponent_le hℓ1 (by rw [hσ'def]; linarith)
      linarith
    have hSa0 : 0 ≤ KcThm114.Sa N (∏ i, t i) / ((∏ i, t i : ℕ) : ℝ) := by
      have : 0 ≤ KcThm114.Sa N (∏ i, t i) := by
        unfold KcThm114.Sa
        have h1 := KcThm114.Sing_pos N
        have h2 := KcThm114.prod_a_one_le (∏ i, t i) (fun p hp => by
          rw [hpf] at hp
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
          have h3 := (hGfacts j (t j) (htmem j)).2.2.1
          have h4 : ℓ ≤ ℓ ^ B := by
            have := Real.rpow_le_rpow_of_exponent_le hℓ1 (show (1 : ℝ) ≤ B by linarith)
            rwa [Real.rpow_one] at this
          have h2 : (2 : ℝ) < t j := by linarith [hZB j]
          exact_mod_cast h2)
        exact mul_nonneg h1.le (by linarith)
      exact div_nonneg this (Nat.cast_nonneg _)
    have hrest : 0 ≤ KcThm114.Sa N (∏ i, t i) / ((∏ i, t i : ℕ) : ℝ) *
        ((N : ℝ) * min y ((N : ℝ) - x)) ^ ((1 : ℝ) / 4) * Real.sqrt (y - x) := by
      have : 0 ≤ ((N : ℝ) * min y ((N : ℝ) - x)) ^ ((1 : ℝ) / 4) := by
        apply Real.rpow_nonneg
        have : 0 ≤ min y ((N : ℝ) - x) := le_min (by linarith) (by linarith)
        positivity
      exact mul_nonneg (mul_nonneg hSa0 this) (Real.sqrt_nonneg _)
    have key2 : |Delta N (∏ i, t i) x y| ≤ ℓ ^ (-σ) * KcThm114.Sa N (∏ i, t i) / ((∏ i, t i : ℕ) : ℝ) *
        ((N : ℝ) * min y ((N : ℝ) - x)) ^ ((1 : ℝ) / 4) * Real.sqrt (y - x) := by
      refine le_trans key ?_
      have e1 : ∀ u : ℝ, u * KcThm114.Sa N (∏ i, t i) / ((∏ i, t i : ℕ) : ℝ) *
          ((N : ℝ) * min y ((N : ℝ) - x)) ^ ((1 : ℝ) / 4) * Real.sqrt (y - x) =
          u * (KcThm114.Sa N (∏ i, t i) / ((∏ i, t i : ℕ) : ℝ) *
          ((N : ℝ) * min y ((N : ℝ) - x)) ^ ((1 : ℝ) / 4) * Real.sqrt (y - x)) := by
        intro u; ring
      rw [e1, e1]
      exact mul_le_mul_of_nonneg_right hpow hrest
    exact key2

end KcCor115

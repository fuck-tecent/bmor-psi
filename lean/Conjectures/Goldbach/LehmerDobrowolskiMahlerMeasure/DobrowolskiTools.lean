import Mathlib

namespace LehmerDobrowolski

/-! ## Pillar 4: Dobrowolski (1979) Asymptotic Lower Bound -/


/-! ### Chunk 4a: Elementary Chebyshev Prime Count in `(L, 10 * L]` -/

def primorial' (n : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Iic n).filter Nat.Prime, p

lemma primorial'_le_four_pow (n : ℕ) : primorial' n ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | k
    · have h0 : (Finset.Iic 0).filter Nat.Prime = ∅ := by decide
      unfold primorial'; rw [h0]; simp
    · have h1 : (Finset.Iic 1).filter Nat.Prime = ∅ := by decide
      unfold primorial'; rw [h1]; simp
    · have h2 : (Finset.Iic 2).filter Nat.Prime = {2} := by decide
      unfold primorial'; rw [h2]; simp
    · set n := k + 3
      by_cases heven : Even n
      · rcases heven with ⟨m, hm⟩
        have hnotp : ¬ Nat.Prime n := by
          intro hp
          have h2dvd : 2 ∣ n := ⟨m, by omega⟩
          rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
        have hset : (Finset.Iic n).filter Nat.Prime = (Finset.Iic (n - 1)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Iic]
          constructor
          · rintro ⟨hle, hp⟩
            refine ⟨?_, hp⟩
            by_contra hlt
            have heq : p = n := by omega
            exact hnotp (heq ▸ hp)
          · rintro ⟨hle, hp⟩; exact ⟨by omega, hp⟩
        have hprev : primorial' (n - 1) ≤ 4 ^ (n - 1) := ih (n - 1) (by omega)
        calc primorial' n = primorial' (n - 1) := by simp [primorial', hset]
          _ ≤ 4 ^ (n - 1) := hprev
          _ ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      · have hodd : n % 2 = 1 := by
          rw [Nat.even_iff] at heven; omega
        set m := n / 2
        have hn_eq : n = 2 * m + 1 := by omega
        have hm1 : 1 ≤ m := by omega
        have hsplit : (Finset.Iic n).filter Nat.Prime =
            (Finset.Iic (m + 1)).filter Nat.Prime ∪ (Finset.Ioc (m + 1) n).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioc]
          have hm_le : m + 1 ≤ n := by omega
          constructor
          · rintro ⟨hle, hp⟩
            rcases le_or_gt p (m + 1) with h | h
            · exact Or.inl ⟨h, hp⟩
            · exact Or.inr ⟨⟨h, hle⟩, hp⟩
          · rintro (⟨hle, hp⟩ | ⟨⟨_, hle⟩, hp⟩)
            · exact ⟨by omega, hp⟩
            · exact ⟨hle, hp⟩
        have hdisj : Disjoint ((Finset.Iic (m + 1)).filter Nat.Prime)
            ((Finset.Ioc (m + 1) n).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioc] at hp1 hp2
          omega
        have hprod_eq : primorial' n =
            primorial' (m + 1) * ∏ p ∈ (Finset.Ioc (m + 1) n).filter Nat.Prime, p := by
          simp only [primorial', hsplit, Finset.prod_union hdisj]
        have hih : primorial' (m + 1) ≤ 4 ^ (m + 1) := ih (m + 1) (by omega)
        -- Every prime p ∈ (m+1, 2m+1] divides choose (2m+1) m
        have hdvd_each : ∀ p ∈ (Finset.Ioc (m + 1) n).filter Nat.Prime, p ∣ n.choose m := by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
          rcases hp with ⟨⟨hgt, hle⟩, hprime⟩
          have hfact : p ∣ n.factorial := hprime.dvd_factorial.mpr hle
          have hmul : n.choose m * m.factorial * (n - m).factorial = n.factorial := by
            have := Nat.choose_mul_factorial_mul_factorial (show m ≤ n by omega)
            simpa [mul_assoc] using this
          rw [← hmul] at hfact
          have hnd1 : ¬ p ∣ m.factorial := by
            rw [hprime.dvd_factorial]; omega
          have hnd2 : ¬ p ∣ (n - m).factorial := by
            rw [hprime.dvd_factorial]; omega
          have h1 : p ∣ n.choose m * m.factorial :=
            (hprime.dvd_mul.mp hfact).resolve_right hnd2
          exact (hprime.dvd_mul.mp h1).resolve_right hnd1
        have hprod_dvd : (∏ p ∈ (Finset.Ioc (m + 1) n).filter Nat.Prime, p) ∣ n.choose m := by
          have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ p ∣ n.choose m) → (∏ p ∈ s, p) ∣ n.choose m := by
            intro s
            induction s using Finset.induction_on with
            | empty => intro _; simp
            | @insert a s ha ihs =>
              intro h
              rw [Finset.prod_insert ha]
              have ha' := h a (Finset.mem_insert_self a s)
              have hs' : (∏ p ∈ s, p) ∣ n.choose m := ihs fun p hp => h p (Finset.mem_insert_of_mem hp)
              have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
                refine Nat.Coprime.prod_right fun p hp => ?_
                have hp' := h p (Finset.mem_insert_of_mem hp)
                exact (Nat.coprime_primes ha'.1 hp'.1).mpr (fun heq => ha (heq ▸ hp))
              exact hcop.mul_dvd_of_dvd_of_dvd ha'.2 hs'
          exact hgen _ fun p hp => ⟨(Finset.mem_filter.mp hp).2, hdvd_each p hp⟩
        have hch_pos : 0 < n.choose m := Nat.choose_pos (by omega)
        have hprod_le_ch : (∏ p ∈ (Finset.Ioc (m + 1) n).filter Nat.Prime, p) ≤ n.choose m :=
          Nat.le_of_dvd hch_pos hprod_dvd
        have hch_le : n.choose m ≤ 4 ^ m := by
          have hsym : n.choose m = n.choose (m + 1) := by
            have h1 : n - m = m + 1 := by omega
            rw [← h1, Nat.choose_symm (by omega)]
          have hsum_le : n.choose m + n.choose (m + 1) ≤ ∑ r ∈ Finset.range (n + 1), n.choose r := by
            have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
              intro r hr
              simp only [Finset.mem_insert, Finset.mem_singleton] at hr
              exact Finset.mem_range.mpr (by omega)
            have h2 := Finset.sum_le_sum_of_subset (f := fun r => n.choose r) hsub
            rw [Finset.sum_pair (by omega)] at h2
            exact h2
          rw [Nat.sum_range_choose] at hsum_le
          have hpow : 2 ^ n = 2 * 4 ^ m := by
            calc 2 ^ n = 2 ^ (2 * m + 1) := by rw [hn_eq]
              _ = 2 * 2 ^ (2 * m) := by ring
              _ = 2 * (2 ^ 2) ^ m := by rw [pow_mul]
              _ = 2 * 4 ^ m := by norm_num
          omega
        calc primorial' n = primorial' (m + 1) * ∏ p ∈ (Finset.Ioc (m + 1) n).filter Nat.Prime, p := hprod_eq
          _ ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul hih (hprod_le_ch.trans hch_le)
          _ = 4 ^ n := by rw [← pow_add, hn_eq]; congr 1; omega

lemma exists_many_primes_in_Ioc (L : ℕ) (hL : 1000000 ≤ L) :
    (L : ℝ) / Real.log (10 * (L : ℝ)) ≤
      (((Finset.Ioc L (10 * L)).filter Nat.Prime).card : ℝ) := by
  set n := 5 * L
  have h2n : 2 * n = 10 * L := by omega
  have hn_pos : 0 < 2 * n := by omega
  set cb := n.centralBinom
  have hcb_pos : 0 < cb := Nat.centralBinom_pos n
  have hlb : 4 ^ n ≤ (2 * n + 1) * cb := Nat.four_pow_le_two_mul_add_one_mul_centralBinom n
  -- Factor cb = ∏ p ∈ cb.primeFactors, p ^ (cb.factorization p)
  have hcb_fac : cb = ∏ p ∈ cb.primeFactors, p ^ (cb.factorization p) := by
    have h1 := Nat.prod_factorization_pow_eq_self hcb_pos.ne'
    simpa [Finsupp.prod, Nat.support_factorization] using h1.symm
  have hpp_le : ∀ p, p ^ (cb.factorization p) ≤ 2 * n := fun p => by
    simpa [cb, Nat.centralBinom] using Nat.pow_factorization_choose_le (p := p) (n := 2 * n) (k := n) hn_pos
  have hp_le_2n : ∀ p ∈ cb.primeFactors, p ≤ 2 * n := by
    intro p hp
    have h1 : 1 ≤ cb.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (cb.factorization p) := Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos h1
      _ ≤ 2 * n := hpp_le p
  -- Partition cb.primeFactors into S1 (p ≤ sqrt(2n)), S2 (sqrt(2n) < p ≤ L), S3 (L < p ≤ 2n)
  set S := cb.primeFactors
  set sq2n := Nat.sqrt (2 * n)
  set S1 := S.filter (fun p => p ≤ sq2n)
  set S2 := S.filter (fun p => sq2n < p ∧ p ≤ L)
  set S3 := S.filter (fun p => L < p)
  have hS_eq : S = S1 ∪ (S2 ∪ S3) := by
    ext p
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      by_cases h1 : p ≤ sq2n
      · exact Or.inl ⟨hp, h1⟩
      · by_cases h2 : p ≤ L
        · exact Or.inr (Or.inl ⟨hp, by omega, h2⟩)
        · exact Or.inr (Or.inr ⟨hp, by omega⟩)
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hsq2n_le_L : sq2n ≤ L := by
    have h1 : sq2n * sq2n ≤ 2 * n := Nat.sqrt_le (2 * n)
    by_contra hgt
    have hge : L + 1 ≤ sq2n := by omega
    nlinarith
  have hd1 : Disjoint S1 (S2 ∪ S3) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter] at hp1 hp2
    rcases hp2 with ⟨_, hgt, _⟩ | ⟨_, hgt⟩ <;> omega
  have hd2 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S2, S3, Finset.mem_filter] at hp1 hp2
    omega
  have hcb_split : cb = (∏ p ∈ S1, p ^ cb.factorization p) *
      ((∏ p ∈ S2, p ^ cb.factorization p) * (∏ p ∈ S3, p ^ cb.factorization p)) := by
    conv_lhs => rw [hcb_fac]
    rw [hS_eq, Finset.prod_union hd1, Finset.prod_union hd2]
  -- Bound S1: each factor ≤ 2n, |S1| ≤ sq2n
  have hS1_sub : S1 ⊆ Finset.Icc 1 sq2n := by
    intro p hp
    simp only [S1, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨(Nat.prime_of_mem_primeFactors hp.1).pos, hp.2⟩
  have hS1_card : S1.card ≤ sq2n := by
    calc S1.card ≤ (Finset.Icc 1 sq2n).card := Finset.card_le_card hS1_sub
      _ = sq2n := by simp
  have hS1_bound : (∏ p ∈ S1, p ^ cb.factorization p) ≤ (2 * n) ^ sq2n := by
    calc (∏ p ∈ S1, p ^ cb.factorization p)
        ≤ ∏ _p ∈ S1, (2 * n) := Finset.prod_le_prod fun p _ => hpp_le p
      _ = (2 * n) ^ S1.card := by simp
      _ ≤ (2 * n) ^ sq2n := Nat.pow_le_pow_right hn_pos hS1_card
  -- Bound S2: for p > sqrt(2n), p^2 > 2n, so factorization p ≤ 1, hence p^v ≤ p; prod ≤ primorial' L ≤ 4^L
  have hS2_sub : S2 ⊆ (Finset.Iic L).filter Nat.Prime := by
    intro p hp
    simp only [S2, Finset.mem_filter, Finset.mem_Iic] at hp ⊢
    exact ⟨hp.2.2, Nat.prime_of_mem_primeFactors hp.1⟩
  have hS2_bound : (∏ p ∈ S2, p ^ cb.factorization p) ≤ 4 ^ L := by
    have h1 : ∀ p ∈ S2, p ^ cb.factorization p ≤ p := by
      intro p hp
      simp only [S2, Finset.mem_filter] at hp
      have hp_sq : 2 * n < p * p := by
        have := Nat.lt_succ_sqrt (2 * n)
        have hlt : sq2n < p := hp.2.1
        nlinarith
      have hv_le1 : cb.factorization p ≤ 1 := by
        by_contra h2
        have hge2 : 2 ≤ cb.factorization p := by omega
        have hle := hpp_le p
        have hpow : p * p ≤ p ^ cb.factorization p := by
          calc p * p = p ^ 2 := by ring
            _ ≤ p ^ cb.factorization p := Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp.1).pos hge2
        omega
      calc p ^ cb.factorization p ≤ p ^ 1 :=
            Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp.1).pos hv_le1
        _ = p := pow_one p
    calc (∏ p ∈ S2, p ^ cb.factorization p)
        ≤ ∏ p ∈ S2, p := Finset.prod_le_prod h1
      _ ≤ ∏ p ∈ (Finset.Iic L).filter Nat.Prime, p :=
            Finset.prod_le_prod_of_subset_of_one_le hS2_sub fun p hp _ =>
              (Finset.mem_filter.mp hp).2.pos
      _ = primorial' L := rfl
      _ ≤ 4 ^ L := primorial'_le_four_pow L
  -- Bound S3: S3 ⊆ (Ioc L (10*L)).filter Prime, each factor ≤ 2n
  set M := ((Finset.Ioc L (10 * L)).filter Nat.Prime).card
  have hS3_sub : S3 ⊆ (Finset.Ioc L (10 * L)).filter Nat.Prime := by
    intro p hp
    simp only [S3, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨hp.2, h2n ▸ hp_le_2n p hp.1⟩, Nat.prime_of_mem_primeFactors hp.1⟩
  have hS3_bound : (∏ p ∈ S3, p ^ cb.factorization p) ≤ (2 * n) ^ M := by
    calc (∏ p ∈ S3, p ^ cb.factorization p)
        ≤ ∏ _p ∈ S3, (2 * n) := Finset.prod_le_prod fun p _ => hpp_le p
      _ = (2 * n) ^ S3.card := by simp
      _ ≤ (2 * n) ^ M := Nat.pow_le_pow_right hn_pos (Finset.card_le_card hS3_sub)
  -- Combine natural number inequality: 4^(5L) ≤ (10L + 1) * (10L)^sq2n * 4^L * (10L)^M
  have hnat : 4 ^ (4 * L) ≤ (10 * L + 1) * (10 * L) ^ (sq2n + M) := by
    have hcb_mul := congrArg ((2 * n + 1) * ·) hcb_split
    have hcomb : 4 ^ (5 * L) ≤ (10 * L + 1) * ((10 * L) ^ sq2n * (4 ^ L * (10 * L) ^ M)) := by
      calc 4 ^ (5 * L) = 4 ^ n := rfl
        _ ≤ (2 * n + 1) * cb := hlb
        _ = (2 * n + 1) * ((∏ p ∈ S1, p ^ cb.factorization p) *
            ((∏ p ∈ S2, p ^ cb.factorization p) * (∏ p ∈ S3, p ^ cb.factorization p))) := hcb_mul
        _ ≤ (2 * n + 1) * ((2 * n) ^ sq2n * (4 ^ L * (2 * n) ^ M)) := by
            gcongr
        _ = (10 * L + 1) * ((10 * L) ^ sq2n * (4 ^ L * (10 * L) ^ M)) := by rw [h2n]
    have hpow_split : 4 ^ (5 * L) = 4 ^ L * 4 ^ (4 * L) := by
      rw [← pow_add]; congr 1; omega
    have hrhs_eq : (10 * L + 1) * ((10 * L) ^ sq2n * (4 ^ L * (10 * L) ^ M)) =
        4 ^ L * ((10 * L + 1) * (10 * L) ^ (sq2n + M)) := by
      rw [pow_add]; ring
    rw [hpow_split, hrhs_eq] at hcomb
    exact Nat.le_of_mul_le_mul_left hcomb (by positivity)
  -- Convert to ℝ and take log
  have hL_R : (1000000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have h10L_gt1 : (1 : ℝ) < 10 * (L : ℝ) := by linarith
  have hlog10L_pos : 0 < Real.log (10 * (L : ℝ)) := Real.log_pos h10L_gt1
  have hreal : ((4 : ℝ) ^ (4 * L)) ≤ (10 * (L : ℝ) + 1) * (10 * (L : ℝ)) ^ (sq2n + M) := by
    exact_mod_cast hnat
  have hlog_ineq : (4 * (L : ℝ)) * Real.log 4 ≤
      Real.log (10 * (L : ℝ) + 1) + ((sq2n : ℝ) + (M : ℝ)) * Real.log (10 * (L : ℝ)) := by
    have h1 := Real.log_le_log (by positivity) hreal
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    push_cast at h1 ⊢
    linarith
  have hlog4_gt : (1.3 : ℝ) < Real.log 4 := by
    have h2 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h2, Real.log_pow]
    have := Real.log_two_gt_d9
    push_cast; linarith
  have hlog_plus1 : Real.log (10 * (L : ℝ) + 1) ≤ 2 * Real.log (10 * (L : ℝ)) := by
    have h1 : 10 * (L : ℝ) + 1 ≤ (10 * (L : ℝ)) ^ 2 := by nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    push_cast at h2; linarith
  set X := 10 * (L : ℝ)
  have hX_pos : 0 < X := by positivity
  have hlogX_le : Real.log X ≤ 4 * X ^ ((1 : ℝ) / 4) := by
    have h1 : Real.log (X ^ ((1 : ℝ) / 4)) ≤ X ^ ((1 : ℝ) / 4) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos _)).trans (by linarith)
    rw [Real.log_rpow hX_pos] at h1
    linarith
  have hsq_le : (sq2n : ℝ) ≤ X ^ ((1 : ℝ) / 2) := by
    have h1 : sq2n ^ 2 ≤ 10 * L := by
      have h0 : sq2n * sq2n ≤ 2 * n := Nat.sqrt_le (2 * n)
      rw [h2n] at h0; nlinarith
    have h1R : (sq2n : ℝ) ^ 2 ≤ X := by dsimp only [X]; exact_mod_cast h1
    have h2 : (sq2n : ℝ) = ((sq2n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h2]
    exact Real.rpow_le_rpow (by positivity) h1R (by positivity)
  have hX34_le : 8 * X ^ ((3 : ℝ) / 4) ≤ 4 * (L : ℝ) := by
    have hpow4 : (2 * X ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) ≤ (L : ℝ) ^ (4 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast (X ^ _), ← Real.rpow_mul hX_pos.le]
      norm_num
      have hXeq : X = 10 * (L : ℝ) := rfl
      rw [hXeq]
      have hmul : 16 * (10 * (L : ℝ)) ^ 3 = 16000 * (L : ℝ) ^ 3 := by ring
      rw [hmul]
      have hL3 : 0 ≤ (L : ℝ) ^ 3 := by positivity
      calc 16000 * (L : ℝ) ^ 3 ≤ (L : ℝ) * (L : ℝ) ^ 3 := by nlinarith
        _ = (L : ℝ) ^ 4 := by ring
    have hle : 2 * X ^ ((3 : ℝ) / 4) ≤ (L : ℝ) := by
      by_contra h
      push Not at h
      have : (L : ℝ) ^ (4 : ℕ) < (2 * X ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) :=
        pow_lt_pow_left₀ h hL_pos.le (by norm_num)
      linarith
    linarith
  have hsq2_le : ((sq2n : ℝ) + 2) * Real.log X ≤ 4 * (L : ℝ) := by
    have h2_le : (2 : ℝ) ≤ X ^ ((1 : ℝ) / 2) := by
      have h1 : (4 : ℝ) ≤ X := by dsimp [X]; linarith
      calc (2 : ℝ) = (4 : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ X ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) h1 (by positivity)
    have hprod : X ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 4) = X ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    calc ((sq2n : ℝ) + 2) * Real.log X
        ≤ (2 * X ^ ((1 : ℝ) / 2)) * (4 * X ^ ((1 : ℝ) / 4)) := by
          gcongr; linarith
      _ = 8 * (X ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 4)) := by ring
      _ = 8 * X ^ ((3 : ℝ) / 4) := by rw [hprod]
      _ ≤ 4 * (L : ℝ) := hX34_le
  have hM_mul : (L : ℝ) ≤ (M : ℝ) * Real.log X := by
    have h4L : 5.2 * (L : ℝ) ≤ 4 * (L : ℝ) * Real.log 4 := by nlinarith
    nlinarith
  exact (div_le_iff₀ hlog10L_pos).mpr hM_mul

/-! ### Chunk 4b: Hadamard's Inequality over `ℂ` -/

lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

lemma gram_det_hadamard :
    ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin m) ℂ),
      ((A * A.conjTranspose).det).im = 0 ∧
      0 ≤ ((A * A.conjTranspose).det).re ∧
      ((A * A.conjTranspose).det).re ≤ ∏ i : Fin n, ∑ j : Fin m, ‖A i j‖ ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro m A
    simp
  | succ n ih =>
    intro m A
    set d0 : ℝ := ∑ j : Fin m, ‖A 0 j‖ ^ 2
    have hd0_nonneg : 0 ≤ d0 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hAA00 : (A * A.conjTranspose) 0 0 = (d0 : ℂ) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, d0, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => mul_star_eq_norm_sq (A 0 j)
    by_cases hd0 : d0 = 0
    · -- Row 0 is zero, so row 0 of A * Aᴴ is zero, hence det = 0
      have hrow0 : ∀ j : Fin m, A 0 j = 0 := by
        intro j
        have hsq : ‖A 0 j‖ ^ 2 = 0 := by
          have hle : ‖A 0 j‖ ^ 2 ≤ d0 :=
            Finset.single_le_sum (fun k _ => sq_nonneg ‖A 0 k‖) (Finset.mem_univ j)
          linarith [sq_nonneg ‖A 0 j‖]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      have hG0 : ∀ k : Fin (n + 1), (A * A.conjTranspose) 0 k = 0 := by
        intro k
        simp [Matrix.mul_apply, hrow0]
      have hdet0 : (A * A.conjTranspose).det = 0 :=
        Matrix.det_eq_zero_of_row_eq_zero 0 hG0
      rw [hdet0]
      refine ⟨by simp, by simp, Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _⟩
    · have hd0_pos : 0 < d0 := lt_of_le_of_ne hd0_nonneg (Ne.symm hd0)
      have hd0C_ne : (d0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd0_pos.ne'
      -- Gram-Schmidt projection coefficients c i = ⟨row (i+1), row 0⟩ / d0
      let c : Fin n → ℂ := fun i => (∑ j : Fin m, A i.succ j * star (A 0 j)) / (d0 : ℂ)
      let B : Matrix (Fin n) (Fin m) ℂ := Matrix.of fun i j => A i.succ j - c i * A 0 j
      -- Lower unitriangular matrix L such that (L * A) 0 = A 0 and (L * A) (i.succ) = B i
      let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun r s =>
        Fin.cases (if s = 0 then 1 else 0)
          (fun i => Fin.cases (-c i) (fun k => if i = k then 1 else 0) s) r
      have hL_lower : L.IsLowerTriangular := by
        intro r s hrs
        rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i, rfl⟩
        · have hs0 : s ≠ 0 := ne_of_gt hrs
          simp [L, hs0]
        · rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨k, rfl⟩
          · exact absurd hrs (not_lt.mpr (Fin.zero_le _))
          · have hik : i ≠ k := ne_of_lt (Fin.succ_lt_succ_iff.mp hrs)
            simp [L, hik]
      have hL_det : L.det = 1 := by
        rw [Matrix.det_of_isLowerTriangular L hL_lower]
        refine Finset.prod_eq_one fun r _ => ?_
        rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i, rfl⟩
        · simp [L]
        · simp [L]
      -- Compute L * A
      have hLA0 : ∀ j : Fin m, (L * A) 0 j = A 0 j := by
        intro j
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp [L]
      have hLAsucc : ∀ (i : Fin n) (j : Fin m), (L * A) i.succ j = B i j := by
        intro i j
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp [L, B, sub_eq_add_neg, add_comm]
      -- Orthogonality of B i to A 0
      have horth : ∀ i : Fin n, ∑ j : Fin m, B i j * star (A 0 j) = 0 := by
        intro i
        have h1 : ∑ j : Fin m, B i j * star (A 0 j) =
            (∑ j : Fin m, A i.succ j * star (A 0 j)) - c i * ∑ j : Fin m, A 0 j * star (A 0 j) := by
          simp only [B, Matrix.of_apply, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have h2 : ∑ j : Fin m, A 0 j * star (A 0 j) = (d0 : ℂ) := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hAA00
        rw [h1, h2]
        dsimp only [c]
        rw [div_mul_cancel₀ _ hd0C_ne, sub_self]
      -- Compute M' := (L * A) * (L * A)ᴴ
      set M' := (L * A) * (L * A).conjTranspose
      have hM'00 : M' 0 0 = (d0 : ℂ) := by
        simp only [M', Matrix.mul_apply, Matrix.conjTranspose_apply, hLA0]
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hAA00
      have hM'0s : ∀ k : Fin n, M' 0 k.succ = 0 := by
        intro k
        simp only [M', Matrix.mul_apply, Matrix.conjTranspose_apply, hLA0, hLAsucc]
        have hconj := congrArg star (horth k)
        rw [star_sum, star_zero] at hconj
        rw [← hconj]
        refine Finset.sum_congr rfl fun j _ => by rw [star_mul, star_star]
      have hM'sub : M'.submatrix Fin.succ Fin.succ = B * B.conjTranspose := by
        ext i k
        rw [Matrix.submatrix_apply]
        dsimp only [M']
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, hLAsucc, hLAsucc]
      have hM'_det : M'.det = (d0 : ℂ) * (B * B.conjTranspose).det := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, one_mul, hM'00, Fin.succAbove_zero]
        have htail : ∑ i : Fin n, (-1 : ℂ) ^ i.succ.val * M' 0 i.succ *
            (M'.submatrix Fin.succ (Fin.succAbove i.succ)).det = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [hM'0s i]
        rw [htail, add_zero]
        congr 1
        exact congrArg Matrix.det hM'sub
      have hdet_eq : (A * A.conjTranspose).det = (d0 : ℂ) * (B * B.conjTranspose).det := by
        have h1 : M' = L * (A * A.conjTranspose) * L.conjTranspose := by
          simp [M', Matrix.conjTranspose_mul, Matrix.mul_assoc]
        have h2 : M'.det = (A * A.conjTranspose).det := by
          rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hL_det]
          simp
        rw [← h2, hM'_det]
      -- Norm reduction: ∑ ‖B i j‖^2 ≤ ∑ ‖A i.succ j‖^2
      have hnorm_le : ∀ i : Fin n, ∑ j : Fin m, ‖B i j‖ ^ 2 ≤ ∑ j : Fin m, ‖A i.succ j‖ ^ 2 := by
        intro i
        have hpyth : ∑ j : Fin m, (A i.succ j * star (A i.succ j)) =
            (∑ j : Fin m, B i j * star (B i j)) + c i * star (c i) * (d0 : ℂ) := by
          have hstep : ∀ j : Fin m, A i.succ j * star (A i.succ j) =
              B i j * star (B i j) + c i * A 0 j * star (B i j) +
              B i j * star (c i * A 0 j) + (c i * star (c i)) * (A 0 j * star (A 0 j)) := by
            intro j
            have hAeq : A i.succ j = B i j + c i * A 0 j := by simp [B]
            rw [hAeq, star_add, star_mul]
            ring
          simp_rw [hstep, Finset.sum_add_distrib]
          have hcross1 : ∑ j : Fin m, B i j * star (c i * A 0 j) = 0 := by
            have : ∑ j : Fin m, B i j * star (c i * A 0 j) =
                star (c i) * ∑ j : Fin m, B i j * star (A 0 j) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [star_mul]; ring
            rw [this, horth i, mul_zero]
          have hcross2 : ∑ j : Fin m, c i * A 0 j * star (B i j) = 0 := by
            have h := congrArg star hcross1
            rw [star_sum, star_zero] at h
            rw [← h]
            refine Finset.sum_congr rfl fun j _ => by rw [star_mul, star_star]
          have hlast : ∑ j : Fin m, c i * star (c i) * (A 0 j * star (A 0 j)) =
              c i * star (c i) * (d0 : ℂ) := by
            rw [← Finset.mul_sum]
            congr 1
          rw [hcross1, hcross2, hlast]
          ring
        simp_rw [mul_star_eq_norm_sq] at hpyth
        have hre := congrArg Complex.re hpyth
        simp only [Complex.add_re, Complex.re_sum, Complex.ofReal_re, Complex.mul_re,
          Complex.ofReal_im, mul_zero, sub_zero] at hre
        have hnonneg : 0 ≤ ‖c i‖ ^ 2 * d0 := by positivity
        linarith
      -- Apply IH to B
      obtain ⟨hB_im, hB_re_nn, hB_re_le⟩ := ih m B
      rw [hdet_eq]
      have him : ((d0 : ℂ) * (B * B.conjTranspose).det).im = 0 := by
        simp [Complex.mul_im, hB_im]
      have hre : ((d0 : ℂ) * (B * B.conjTranspose).det).re = d0 * ((B * B.conjTranspose).det).re := by
        simp [Complex.mul_re]
      refine ⟨him, ?_, ?_⟩
      · rw [hre]; exact mul_nonneg hd0_nonneg hB_re_nn
      · rw [hre, Fin.prod_univ_succ]
        have hprod_le : ∏ i : Fin n, ∑ j : Fin m, ‖B i j‖ ^ 2 ≤
            ∏ i : Fin n, ∑ j : Fin m, ‖A i.succ j‖ ^ 2 := by
          have hgen : ∀ s : Finset (Fin n),
              ∏ i ∈ s, ∑ j : Fin m, ‖B i j‖ ^ 2 ≤ ∏ i ∈ s, ∑ j : Fin m, ‖A i.succ j‖ ^ 2 := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ihs =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul (hnorm_le a) ihs
                (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
                (Finset.sum_nonneg fun j _ => sq_nonneg _)
          exact hgen Finset.univ
        calc d0 * ((B * B.conjTranspose).det).re
            ≤ d0 * ∏ i : Fin n, ∑ j : Fin m, ‖B i j‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hB_re_le hd0_nonneg
          _ ≤ d0 * ∏ i : Fin n, ∑ j : Fin m, ‖A i.succ j‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hprod_le hd0_nonneg

lemma hadamard_det_bound (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖M.det‖ ^ 2 ≤ ∏ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2 := by
  have ⟨_, _, hle⟩ := gram_det_hadamard n n M
  have hdet : ((M * M.conjTranspose).det).re = ‖M.det‖ ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, mul_star_eq_norm_sq, Complex.ofReal_re]
  rwa [hdet] at hle

/-! ### Chunk 4c: Confluent Vandermonde Determinant -/

lemma hasseDeriv_X_sub_C_pow (z : ℂ) :
    ∀ (r p : ℕ),
      Polynomial.hasseDeriv p ((Polynomial.X - Polynomial.C z) ^ r) =
        Polynomial.C ((Nat.choose r p : ℕ) : ℂ) * (Polynomial.X - Polynomial.C z) ^ (r - p) := by
  intro r
  induction r with
  | zero =>
    intro p
    cases p with
    | zero => simp
    | succ p =>
      rw [pow_zero, Nat.choose_zero_succ, Nat.cast_zero, map_zero, zero_mul]
      exact Polynomial.hasseDeriv_eq_zero_of_lt_natDegree _ _ (by simp)
  | succ r ih =>
    intro p
    rw [pow_succ', Polynomial.hasseDeriv_mul]
    have hlin0 : Polynomial.hasseDeriv 0 (Polynomial.X - Polynomial.C z) = Polynomial.X - Polynomial.C z := by
      simp
    have hlin1 : Polynomial.hasseDeriv 1 (Polynomial.X - Polynomial.C z) = 1 := by
      simp [Polynomial.hasseDeriv_one]
    have hlin2 : ∀ a ≥ 2, Polynomial.hasseDeriv a (Polynomial.X - Polynomial.C z) = 0 := by
      intro a ha
      exact Polynomial.hasseDeriv_eq_zero_of_lt_natDegree _ _ (by rw [Polynomial.natDegree_X_sub_C]; omega)
    cases p with
    | zero => simp [Nat.choose_zero_right, pow_succ']
    | succ p =>
      have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal (p + 1),
          Polynomial.hasseDeriv x.1 (Polynomial.X - Polynomial.C z) *
            Polynomial.hasseDeriv x.2 ((Polynomial.X - Polynomial.C z) ^ r) =
          if x = (0, p + 1) then
            (Polynomial.X - Polynomial.C z) * Polynomial.hasseDeriv (p + 1) ((Polynomial.X - Polynomial.C z) ^ r)
          else if x = (1, p) then
            Polynomial.hasseDeriv p ((Polynomial.X - Polynomial.C z) ^ r)
          else 0 := by
        intro x hx
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rcases x with ⟨a, b⟩
        rcases a with _ | _ | a
        · have hb : b = p + 1 := by omega
          subst hb; simp
        · have hb : b = p := by omega
          subst hb; simp
        · have hne0 : (a + 2, b) ≠ (0, p + 1) := by simp
          have hne1 : (a + 2, b) ≠ (1, p) := by simp
          simp [hne0, hne1, hlin2 (a + 2) (by omega)]
      rw [Finset.sum_congr rfl hterm]
      have hsplit : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (p + 1),
          (if x = (0, p + 1) then
            (Polynomial.X - Polynomial.C z) * Polynomial.hasseDeriv (p + 1) ((Polynomial.X - Polynomial.C z) ^ r)
          else if x = (1, p) then
            Polynomial.hasseDeriv p ((Polynomial.X - Polynomial.C z) ^ r)
          else 0) =
          (Polynomial.X - Polynomial.C z) * Polynomial.hasseDeriv (p + 1) ((Polynomial.X - Polynomial.C z) ^ r) +
          Polynomial.hasseDeriv p ((Polynomial.X - Polynomial.C z) ^ r) := by
        have h1 : (0, p + 1) ∈ Finset.HasAntidiagonal.antidiagonal (p + 1) := by rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
        have h2 : (1, p) ∈ (Finset.HasAntidiagonal.antidiagonal (p + 1)).erase (0, p + 1) := by
          rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal]; exact ⟨by simp, by omega⟩
        rw [← Finset.add_sum_erase _ _ h1]
        simp only [↓reduceIte]
        congr 1
        rw [← Finset.add_sum_erase _ _ h2]
        have hne : (1, p) ≠ (0, p + 1) := by simp
        simp only [hne, ↓reduceIte]
        have hrest : ∑ x ∈ ((Finset.HasAntidiagonal.antidiagonal (p + 1)).erase (0, p + 1)).erase (1, p),
            (if x = (0, p + 1) then
              (Polynomial.X - Polynomial.C z) * Polynomial.hasseDeriv (p + 1) ((Polynomial.X - Polynomial.C z) ^ r)
            else if x = (1, p) then
              Polynomial.hasseDeriv p ((Polynomial.X - Polynomial.C z) ^ r)
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hx
          simp [hx.1, hx.2.1]
        rw [hrest, add_zero]
      rw [hsplit, ih (p + 1), ih p]
      by_cases hle : p + 1 ≤ r
      · have hexp : r - p = (r - (p + 1)) + 1 := by omega
        have hexp2 : r + 1 - (p + 1) = r - p := by omega
        rw [hexp2, Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.cast_add, map_add, add_mul,
          hexp, pow_succ']
        ring
      · have hgt : r < p + 1 := not_le.mp hle
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, map_zero, zero_mul, mul_zero, zero_add]
        have hsub : r + 1 - (p + 1) = r - p := by omega
        rw [hsub, Nat.choose_succ_succ, Nat.choose_eq_zero_of_lt hgt, add_zero]

lemma hasseDeriv_X_sub_C_pow_eval_zero (z : ℂ) (r p : ℕ) (hp : p < r) :
    (Polynomial.hasseDeriv p ((Polynomial.X - Polynomial.C z) ^ r)).eval z = 0 := by
  simp [hasseDeriv_X_sub_C_pow, zero_pow (by omega : r - p ≠ 0)]

lemma hasseDeriv_X_sub_C_pow_eval_self (z : ℂ) (r : ℕ) :
    (Polynomial.hasseDeriv r ((Polynomial.X - Polynomial.C z) ^ r)).eval z = 1 := by
  rw [hasseDeriv_X_sub_C_pow, Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
    Nat.cast_one, map_one, Polynomial.eval_one]

lemma pow_X_sub_C_dvd_of_hasseDeriv_eq_zero (P : Polynomial ℂ) (z : ℂ) :
    ∀ m : ℕ, (∀ r < m, (Polynomial.hasseDeriv r P).eval z = 0) →
      (Polynomial.X - Polynomial.C z) ^ m ∣ P := by
  intro m
  induction m generalizing P with
  | zero => intro _; simp
  | succ m ih =>
    intro h
    have h0 : P.eval z = 0 := by
      have := h 0 (Nat.zero_lt_succ m)
      simp at this
      exact this
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr h0
    rw [hQ]
    have hQ_hasse : ∀ r < m, (Polynomial.hasseDeriv r Q).eval z = 0 := by
      intro r hr
      have hr1 := h (r + 1) (Nat.succ_lt_succ hr)
      rw [hQ, Polynomial.hasseDeriv_mul] at hr1
      change (Polynomial.evalRingHom z) _ = 0 at hr1
      rw [map_sum] at hr1
      have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal (r + 1),
          ((Polynomial.hasseDeriv x.1 (Polynomial.X - Polynomial.C z)).eval z) *
          ((Polynomial.hasseDeriv x.2 Q).eval z) =
          if x = (1, r) then (Polynomial.hasseDeriv r Q).eval z else 0 := by
        intro x hx
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        split_ifs with h1
        · subst h1
          have h1' : (Polynomial.hasseDeriv 1 ((Polynomial.X - Polynomial.C z) ^ 1)).eval z = 1 :=
            hasseDeriv_X_sub_C_pow_eval_self z 1
          simpa using h1'
        · rcases x with ⟨a, b⟩
          by_cases ha0 : a = 0
          · subst ha0; simp
          · have ha2 : 2 ≤ a := by
              by_contra hlt
              have ha1 : a = 1 := by omega
              have hb : b = r := by omega
              exact h1 (Prod.ext ha1 hb)
            have hdeg : (Polynomial.X - Polynomial.C z).natDegree < a := by
              rw [Polynomial.natDegree_X_sub_C]; omega
            rw [Polynomial.hasseDeriv_eq_zero_of_lt_natDegree _ _ hdeg, Polynomial.eval_zero, zero_mul]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul] at hr1
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hr1
      have hmem : (1, r) ∈ Finset.HasAntidiagonal.antidiagonal (r + 1) := by
        rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
      simp [hmem] at hr1
      exact hr1
    obtain ⟨R, hR⟩ := ih Q hQ_hasse
    refine ⟨R, ?_⟩
    rw [hR]; ring

lemma hasseDeriv_eval_eq_sum (P : Polynomial ℂ) (N : ℕ) (hdeg : P.natDegree < N)
    (r : ℕ) (z : ℂ) :
    (Polynomial.hasseDeriv r P).eval z =
      ∑ j : Fin N, (Nat.choose j.1 r : ℂ) * z ^ (j.1 - r) * P.coeff j.1 := by
  have hdeg' : (Polynomial.hasseDeriv r P).natDegree < N :=
    lt_of_le_of_lt (Polynomial.natDegree_hasseDeriv_le P r) (lt_of_le_of_lt (Nat.sub_le _ _) hdeg)
  rw [Polynomial.eval_eq_sum_range' (n := N) hdeg']
  rw [← Fin.sum_univ_eq_sum_range]
  -- Reindex n ↦ j = n + r
  have h1 : ∑ n : Fin N, (Polynomial.hasseDeriv r P).coeff n.1 * z ^ n.1 =
      ∑ n : Fin N, (Nat.choose (n.1 + r) r : ℂ) * P.coeff (n.1 + r) * z ^ n.1 := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Polynomial.hasseDeriv_coeff]
  rw [h1]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N => r ≤ j.1)]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin N => ¬ r ≤ j.1),
      (Nat.choose j.1 r : ℂ) * z ^ (j.1 - r) * P.coeff j.1 = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hlt : j.1 < r := not_le.mp (Finset.mem_filter.mp hj).2
    rw [Nat.choose_eq_zero_of_lt hlt]; simp
  rw [hzero, add_zero]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun n : Fin N => n.1 + r < N)]
  have hzero2 : ∑ n ∈ Finset.univ.filter (fun n : Fin N => ¬ n.1 + r < N),
      (Nat.choose (n.1 + r) r : ℂ) * P.coeff (n.1 + r) * z ^ n.1 = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    have hge : N ≤ n.1 + r := not_lt.mp (Finset.mem_filter.mp hn).2
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  rw [hzero2, add_zero]
  refine Finset.sum_bij (fun j hj => ⟨j.1 - r, by omega⟩) ?_ ?_ ?_ ?_
  · intro j hj
    have hle := (Finset.mem_filter.mp hj).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    have hval : j₁.1 - r = j₂.1 - r := congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro n hn
    have hlt := (Finset.mem_filter.mp hn).2
    refine ⟨⟨n.1 + r, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
    exact Fin.ext (by dsimp only; omega)
  · intro j hj
    have hle := (Finset.mem_filter.mp hj).2
    have hadd : j.1 - r + r = j.1 := Nat.sub_add_cancel hle
    dsimp only
    rw [hadd]
    ring

lemma confluent_vandermonde_norm_det_sq :
    ∀ (N : ℕ) (pts : Fin N → ℂ) (ord : Fin N → ℕ),
      Function.Injective (fun i => (pts i, ord i)) →
      (∀ i r, r < ord i → ∃ j, pts j = pts i ∧ ord j = r) →
      ‖(Matrix.of fun i j : Fin N => (Nat.choose j.1 (ord i) : ℂ) * (pts i) ^ (j.1 - ord i)).det‖ ^ 2 =
        ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => pts i ≠ pts j), ‖pts i - pts j‖ := by
  intro N
  induction N with
  | zero =>
    intro pts ord _ _
    simp
  | succ N ih =>
    intro pts ord hinj hdown
    -- Pick i0 maximizing ord i0
    obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ ord Finset.univ_nonempty
    -- Permute i0 to Fin.last N
    let σ : Equiv.Perm (Fin (N + 1)) := Equiv.swap i0 (Fin.last N)
    let pts' : Fin (N + 1) → ℂ := pts ∘ σ
    let ord' : Fin (N + 1) → ℕ := ord ∘ σ
    let W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
      Matrix.of fun i j => (Nat.choose j.1 (ord i) : ℂ) * (pts i) ^ (j.1 - ord i)
    let W' : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
      Matrix.of fun i j => (Nat.choose j.1 (ord' i) : ℂ) * (pts' i) ^ (j.1 - ord' i)
    have hW'_eq : W' = W.submatrix σ id := by ext i j; rfl
    have hdet_norm_eq : ‖W.det‖ = ‖W'.det‖ := by
      have hT : W'.transpose = W.transpose.submatrix id σ := by
        ext i j; simp [W', W, pts', ord']
      rw [← Matrix.det_transpose W', hT, Matrix.det_permute' σ W.transpose, Matrix.det_transpose, norm_mul]
      have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsign, one_mul]
    have hrhs_eq : (∏ i : Fin (N + 1), ∏ j ∈ Finset.univ.filter (fun j => pts i ≠ pts j), ‖pts i - pts j‖) =
        (∏ i : Fin (N + 1), ∏ j ∈ Finset.univ.filter (fun j => pts' i ≠ pts' j), ‖pts' i - pts' j‖) := by
      rw [← Equiv.prod_comp σ]
      refine Finset.prod_congr rfl fun i _ => ?_
      refine Finset.prod_bij (fun j _ => σ.symm j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, pts', Function.comp_apply,
          Equiv.apply_symm_apply] at hj ⊢
        exact hj
      · intro j₁ _ j₂ _ h; exact σ.symm.injective h
      · intro j hj
        refine ⟨σ j, ?_, σ.symm_apply_apply j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, pts', Function.comp_apply] at hj ⊢
        exact hj
      · intro j _; simp [pts']
    rw [hdet_norm_eq, hrhs_eq]
    -- Now work with pts', ord', where Fin.last N maximizes ord'
    have hinj' : Function.Injective (fun i => (pts' i, ord' i)) := by
      intro a b h
      exact σ.injective (hinj h)
    have hdown' : ∀ i r, r < ord' i → ∃ j, pts' j = pts' i ∧ ord' j = r := by
      intro i r hr
      obtain ⟨j, hj1, hj2⟩ := hdown (σ i) r hr
      exact ⟨σ.symm j, by simp [pts', hj1], by simp [ord', hj2]⟩
    have hlast_max : ∀ i : Fin (N + 1), ord' i ≤ ord' (Fin.last N) := by
      intro i
      have : ord' (Fin.last N) = ord i0 := by simp [ord', σ]
      rw [this]; exact hi0_max (σ i) (Finset.mem_univ _)
    -- Restrict to first N rows
    let pts0 : Fin N → ℂ := fun k => pts' k.castSucc
    let ord0 : Fin N → ℕ := fun k => ord' k.castSucc
    have hinj0 : Function.Injective (fun k => (pts0 k, ord0 k)) :=
      fun a b h => Fin.castSucc_injective N (hinj' h)
    have hdown0 : ∀ k r, r < ord0 k → ∃ l : Fin N, pts0 l = pts0 k ∧ ord0 l = r := by
      intro k r hr
      obtain ⟨j, hj1, hj2⟩ := hdown' k.castSucc r hr
      have hj_ne : j ≠ Fin.last N := by
        intro hlast
        subst hlast
        have hle := hlast_max k.castSucc
        dsimp only [ord0] at hr
        omega
      obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.mpr hj_ne
      exact ⟨l, hj1, hj2⟩
    let W0 : Matrix (Fin N) (Fin N) ℂ :=
      Matrix.of fun i j => (Nat.choose j.1 (ord0 i) : ℂ) * (pts0 i) ^ (j.1 - ord0 i)
    -- Construct the determinant polynomial D(X) replacing row (Fin.last N) of W' by (1, X, ..., X^N)
    let Mpoly : Matrix (Fin (N + 1)) (Fin (N + 1)) (Polynomial ℂ) := Matrix.of fun i j =>
      if i = Fin.last N then Polynomial.X ^ j.1 else Polynomial.C (W' i j)
    let D : Polynomial ℂ := Mpoly.det
    -- For any row vector v : Fin (N+1) → ℂ, replacing row last N by v gives det = ∑_j v j * (D.coeff j)
    -- Better: expand D along row Fin.last N via Matrix.det_succ_row!
    let cof : Fin (N + 1) → ℂ := fun j =>
      (-1 : ℂ) ^ (N + j.1) * (W'.submatrix Fin.castSucc (Fin.succAbove j)).det
    have hD_eq : D = ∑ j : Fin (N + 1), Polynomial.C (cof j) * Polynomial.X ^ j.1 := by
      dsimp only [D]
      rw [Matrix.det_succ_row Mpoly (Fin.last N)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hrow : Mpoly (Fin.last N) j = Polynomial.X ^ j.1 := by simp [Mpoly]
      have hsub : Mpoly.submatrix (Fin.succAbove (Fin.last N)) (Fin.succAbove j) =
          Polynomial.C.mapMatrix (W'.submatrix Fin.castSucc (Fin.succAbove j)) := by
        ext a b
        simp [Mpoly, Fin.succAbove_last]
      rw [hrow, hsub, ← RingHom.map_det Polynomial.C]
      dsimp only [cof]
      simp only [Fin.val_last, map_mul, map_pow, map_neg, map_one]
      ring
    have hD_deg : D.natDegree < N + 1 := by
      rw [hD_eq]
      have hle : (∑ j : Fin (N + 1), Polynomial.C (cof j) * Polynomial.X ^ j.1).natDegree ≤ N := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        rw [Polynomial.natDegree_X_pow]
        exact Nat.lt_succ_iff.mp j.2
      omega
    have hD_coeff : ∀ j : Fin (N + 1), D.coeff j.1 = cof j := by
      intro j
      rw [hD_eq]
      change (Polynomial.lcoeff ℂ j.1) _ = cof j
      rw [map_sum, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [show j.1 ≠ k.1 from fun h => hkj (Fin.ext h).symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hD_eval_hasse : ∀ (r : ℕ) (z : ℂ),
        (Polynomial.hasseDeriv r D).eval z =
          (Matrix.of fun i j : Fin (N + 1) =>
            if i = Fin.last N then (Nat.choose j.1 r : ℂ) * z ^ (j.1 - r) else W' i j).det := by
      intro r z
      rw [hasseDeriv_eval_eq_sum D (N + 1) hD_deg r z]
      symm
      rw [Matrix.det_succ_row _ (Fin.last N)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsub : (Matrix.of fun i k : Fin (N + 1) =>
            if i = Fin.last N then (Nat.choose k.1 r : ℂ) * z ^ (k.1 - r) else W' i k).submatrix
          (Fin.succAbove (Fin.last N)) (Fin.succAbove j) =
          W'.submatrix Fin.castSucc (Fin.succAbove j) := by
        ext a b
        simp [Fin.succAbove_last]
      rw [hsub, hD_coeff j]
      dsimp only [cof]
      simp only [Matrix.of_apply, ↓reduceIte, Fin.val_last]
      ring
    -- In particular, W'.det = (hasseDeriv (ord' (Fin.last N)) D).eval (pts' (Fin.last N))
    have hW'_det_eq : W'.det = (Polynomial.hasseDeriv (ord' (Fin.last N)) D).eval (pts' (Fin.last N)) := by
      rw [hD_eval_hasse]
      congr 1
      ext i j
      by_cases h : i = Fin.last N
      · subst h; simp [W']
      · simp [h]
    -- And coeff N D = cof (Fin.last N) = W0.det!
    have hD_top : D.coeff N = W0.det := by
      have h := hD_coeff (Fin.last N)
      rw [Fin.val_last] at h
      rw [h]
      dsimp only [cof]
      rw [Fin.val_last]
      have hsign : (-1 : ℂ) ^ (N + N) = 1 := by
        rw [show N + N = 2 * N by omega, pow_mul]; norm_num
      rw [hsign, one_mul]
      congr 1
      ext a b
      simp [W', W0, pts0, ord0, Fin.succAbove_last]
    -- Vanishing of D at every (pts0 k, ord0 k)
    have hD_zero : ∀ k : Fin N, (Polynomial.hasseDeriv (ord0 k) D).eval (pts0 k) = 0 := by
      intro k
      rw [hD_eval_hasse]
      refine Matrix.det_zero_of_row_eq (i := k.castSucc) (j := Fin.last N) (Fin.castSucc_ne_last k) ?_
      ext j
      simp [Fin.castSucc_ne_last k, W', pts0, ord0]
    -- For every z in image of pts0, let mult z = #{k : Fin N | pts0 k = z}; then (X - C z)^(mult z) ∣ D
    set Zset := Finset.univ.image pts0
    let mult : ℂ → ℕ := fun z => (Finset.univ.filter (fun k : Fin N => pts0 k = z)).card
    have hmult_ords : ∀ z ∈ Zset, ∀ r < mult z, ∃ k : Fin N, pts0 k = z ∧ ord0 k = r := by
      intro z _ r hr
      -- The image of {k | pts0 k = z} under ord0 has size mult z and is downward closed, hence contains r
      let S := Finset.univ.filter (fun k : Fin N => pts0 k = z)
      have hinj_S : Set.InjOn ord0 (S : Set (Fin N)) := by
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        exact hinj0 (Prod.ext (ha'.trans hb'.symm) hab)
      have hcard_img : (S.image ord0).card = mult z := Finset.card_image_of_injOn hinj_S
      by_contra hnone
      push Not at hnone
      have hsub : S.image ord0 ⊆ Finset.range r := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨k, hk, rfl⟩
        have hkz := (Finset.mem_filter.mp hk).2
        refine Finset.mem_range.mpr ?_
        by_contra hge
        have hle : r ≤ ord0 k := not_lt.mp hge
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact hnone k hkz heq.symm
        · obtain ⟨l, hl1, hl2⟩ := hdown0 k r hlt
          exact hnone l (hl1.trans hkz) hl2
      have hle_card := Finset.card_le_card hsub
      rw [hcard_img, Finset.card_range] at hle_card
      omega
    have hdiv_each : ∀ z ∈ Zset, (Polynomial.X - Polynomial.C z) ^ mult z ∣ D := by
      intro z hz
      refine pow_X_sub_C_dvd_of_hasseDeriv_eq_zero D z (mult z) fun r hr => ?_
      obtain ⟨k, hkz, hkr⟩ := hmult_ords z hz r hr
      rw [← hkz, ← hkr]
      exact hD_zero k
    -- Pairwise coprime ⇒ product G = ∏ z ∈ Zset, (X - C z)^(mult z) divides D
    let G : Polynomial ℂ := ∏ z ∈ Zset, (Polynomial.X - Polynomial.C z) ^ mult z
    have hG_dvd : G ∣ D := by
      refine Finset.prod_dvd_of_coprime ?_ hdiv_each
      intro z₁ _ z₂ _ hne
      refine IsCoprime.pow ?_
      have hne' : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hne.symm
      refine ⟨Polynomial.C ((z₂ - z₁)⁻¹), Polynomial.C (-(z₂ - z₁)⁻¹), ?_⟩
      have : Polynomial.C ((z₂ - z₁)⁻¹) * (Polynomial.X - Polynomial.C z₁) +
          Polynomial.C (-(z₂ - z₁)⁻¹) * (Polynomial.X - Polynomial.C z₂) =
          Polynomial.C ((z₂ - z₁)⁻¹ * (z₂ - z₁)) := by
        simp only [map_mul, map_sub, map_neg]; ring
      rw [this, inv_mul_cancel₀ hne', map_one]
    -- G equals ∏ k : Fin N, (X - C (pts0 k))!
    have hG_eq_prod : G = ∏ k : Fin N, (Polynomial.X - Polynomial.C (pts0 k)) := by
      symm
      rw [← Finset.prod_fiberwise_of_maps_to (g := pts0) (t := Zset)
        (fun k _ => Finset.mem_image_of_mem pts0 (Finset.mem_univ k))]
      refine Finset.prod_congr rfl fun z _ => ?_
      have hconst : ∏ k ∈ Finset.univ.filter (fun k : Fin N => pts0 k = z),
          (Polynomial.X - Polynomial.C (pts0 k)) =
          ∏ _k ∈ Finset.univ.filter (fun k : Fin N => pts0 k = z), (Polynomial.X - Polynomial.C z) :=
        Finset.prod_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
      rw [hconst, Finset.prod_const]
    have hG_monic : G.Monic := by
      rw [hG_eq_prod]
      exact Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _
    have hG_deg : G.natDegree = N := by
      rw [hG_eq_prod, Polynomial.natDegree_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C _)]
      simp
    -- Deduce D = C (W0.det) * G
    have hD_factor : D = Polynomial.C W0.det * G := by
      obtain ⟨Q, hQ⟩ := hG_dvd
      have hQ_deg : Q.natDegree = 0 := by
        by_cases hQ0 : Q = 0
        · simp [hQ0]
        · have h1 := Polynomial.natDegree_mul hG_monic.ne_zero hQ0
          rw [← hQ, hG_deg] at h1
          omega
      have hQ_C : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg
      have hQ0_val : Q.coeff 0 = W0.det := by
        have h := hD_top
        conv_lhs at h => rw [hQ, hQ_C, ← hG_deg, Polynomial.coeff_mul_C, hG_monic.coeff_natDegree, one_mul]
        exact h
      rw [hQ, hQ_C, hQ0_val, mul_comm]
    -- Identify ord' (Fin.last N) = mult (pts' (Fin.last N))!
    set z0 := pts' (Fin.last N)
    set r0 := ord' (Fin.last N)
    have hr0_eq : r0 = mult z0 := by
      let S := Finset.univ.filter (fun k : Fin N => pts0 k = z0)
      have hinj_S : Set.InjOn ord0 (S : Set (Fin N)) := by
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        exact hinj0 (Prod.ext (ha'.trans hb'.symm) hab)
      have himg : S.image ord0 = Finset.range r0 := by
        ext r
        simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨k, hkz, rfl⟩
          have hle : ord0 k ≤ r0 := hlast_max k.castSucc
          have hne : ord0 k ≠ r0 := by
            intro heq
            have h := hinj' (Prod.ext hkz heq)
            exact Fin.castSucc_ne_last k h
          omega
        · intro hr
          obtain ⟨j, hj1, hj2⟩ := hdown' (Fin.last N) r hr
          have hj_ne : j ≠ Fin.last N := by
            intro hlast; subst hlast; omega
          obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj_ne
          exact ⟨k, hj1, hj2⟩
      have hcard := Finset.card_image_of_injOn hinj_S
      rw [himg, Finset.card_range] at hcard
      exact hcard
    -- Factor G = (X - C z0)^r0 * H where H = ∏_{k : Fin N, pts0 k ≠ z0} (X - C (pts0 k))
    let H : Polynomial ℂ := ∏ k ∈ Finset.univ.filter (fun k : Fin N => pts0 k ≠ z0),
      (Polynomial.X - Polynomial.C (pts0 k))
    have hG_split : G = (Polynomial.X - Polynomial.C z0) ^ r0 * H := by
      rw [hG_eq_prod, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin N => pts0 k = z0)]
      congr 1
      · have hconst : ∏ k ∈ Finset.univ.filter (fun k : Fin N => pts0 k = z0),
            (Polynomial.X - Polynomial.C (pts0 k)) =
            ∏ _k ∈ Finset.univ.filter (fun k : Fin N => pts0 k = z0), (Polynomial.X - Polynomial.C z0) :=
          Finset.prod_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
        rw [hconst, Finset.prod_const, hr0_eq]
    -- Compute (hasseDeriv r0 D).eval z0 = W0.det * H.eval z0
    have hW'_val : W'.det = W0.det * H.eval z0 := by
      rw [hW'_det_eq, hD_factor, hG_split, ← Polynomial.smul_eq_C_mul, LinearMap.map_smul,
        Polynomial.eval_smul, smul_eq_mul]
      congr 1
      rw [Polynomial.hasseDeriv_mul]
      change (Polynomial.evalRingHom z0) _ = H.eval z0
      rw [map_sum]
      simp only [Polynomial.coe_evalRingHom]
      have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal r0,
          (Polynomial.hasseDeriv x.1 ((Polynomial.X - Polynomial.C z0) ^ r0) *
            Polynomial.hasseDeriv x.2 H).eval z0 =
          if x = (r0, 0) then H.eval z0 else 0 := by
        intro x hx
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [Polynomial.eval_mul]
        split_ifs with h1
        · subst h1
          rw [hasseDeriv_X_sub_C_pow_eval_self, one_mul, Polynomial.hasseDeriv_zero]
          rfl
        · rcases x with ⟨a, b⟩
          have ha_lt : a < r0 := by
            by_contra hge
            have ha_eq : a = r0 := by omega
            have hb_eq : b = 0 := by omega
            exact h1 (Prod.ext ha_eq hb_eq)
          rw [hasseDeriv_X_sub_C_pow_eval_zero z0 r0 a ha_lt, zero_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      have hmem : (r0, 0) ∈ Finset.HasAntidiagonal.antidiagonal r0 := by rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
      simp [hmem]
    -- Compute ‖H.eval z0‖ = ∏_{k : Fin N, pts0 k ≠ z0} ‖z0 - pts0 k‖ and finish via IH!
    have hH_norm : ‖H.eval z0‖ =
        ∏ k ∈ Finset.univ.filter (fun k : Fin N => pts0 k ≠ z0), ‖z0 - pts0 k‖ := by
      simp only [H, Polynomial.eval_prod, norm_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
    have hih : ‖W0.det‖ ^ 2 =
        ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => pts0 i ≠ pts0 j), ‖pts0 i - pts0 j‖ :=
      ih pts0 ord0 hinj0 hdown0
    rw [hW'_val, norm_mul, mul_pow, hih, hH_norm]
    -- Split RHS over Fin (N + 1) into castSucc and last N
    symm
    rw [Fin.prod_univ_castSucc]
    have hlast_row : (∏ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => pts' (Fin.last N) ≠ pts' j),
        ‖pts' (Fin.last N) - pts' j‖) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin N => pts0 k ≠ z0), ‖z0 - pts0 k‖ := by
      refine Finset.prod_bij (fun j hj => ⟨j.1, ?_⟩) ?_ ?_ ?_ ?_
      · have hne := (Finset.mem_filter.mp hj).2
        have hj_ne : j ≠ Fin.last N := fun h => hne (by rw [h])
        have := j.2
        have : j.1 ≠ N := fun h => hj_ne (Fin.ext h)
        omega
      · intro j hj
        have hne := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, pts0, z0]
        intro heq
        exact hne heq.symm
      · intro j₁ _ j₂ _ heq
        exact Fin.ext (congrArg (fun x : Fin N => x.1) heq)
      · intro k hk
        have hne := (Finset.mem_filter.mp hk).2
        refine ⟨k.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
        exact fun heq => hne heq.symm
      · intro j _
        rfl
    have hprev_rows : (∏ i : Fin N,
        ∏ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => pts' i.castSucc ≠ pts' j),
          ‖pts' i.castSucc - pts' j‖) =
        (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => pts0 i ≠ pts0 j), ‖pts0 i - pts0 j‖) *
        (∏ k ∈ Finset.univ.filter (fun k : Fin N => pts0 k ≠ z0), ‖z0 - pts0 k‖) := by
      have hsplit_i : ∀ i : Fin N,
          (∏ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => pts' i.castSucc ≠ pts' j),
            ‖pts' i.castSucc - pts' j‖) =
          (∏ j ∈ Finset.univ.filter (fun j : Fin N => pts0 i ≠ pts0 j), ‖pts0 i - pts0 j‖) *
          (if pts0 i ≠ z0 then ‖z0 - pts0 i‖ else 1) := by
        intro i
        have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => pts' i.castSucc ≠ pts' j),
            ‖pts' i.castSucc - pts' j‖) =
            ∏ j : Fin (N + 1), if pts' i.castSucc ≠ pts' j then ‖pts' i.castSucc - pts' j‖ else 1 := by
          rw [Finset.prod_filter]
        rw [h1, Fin.prod_univ_castSucc, ← Finset.prod_filter]
        congr 1
        by_cases hne : pts0 i ≠ z0
        · simp [hne, pts0, z0, norm_sub_rev]
        · simp [hne, pts0, z0]
      simp_rw [hsplit_i, Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.prod_filter]
    rw [hprev_rows, hlast_row]
    ring

end LehmerDobrowolski

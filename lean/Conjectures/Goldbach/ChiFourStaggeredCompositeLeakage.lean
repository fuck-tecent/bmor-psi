import Conjectures.Goldbach.RoughFifthSemiprimeFirstBand201

/- Adaptation of RoughSemiprimeNextSixBands (xutianyi23-bot), itself based on
   RoughFourthBand204 by yangtakeshi and RoughThirdBand203 by stardustlc666
   (Apache-2.0). Here the factorization is forced by the staggered mod-four
   cutoffs, and the reciprocal mass is bounded uniformly in the width 1/k.
   Source of the fixed-factor sieve argument:
   https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/081638175f5a4f10f7ed83ee470589d2979a46b6/lean/Conjectures/Goldbach/RoughFourthBand204.lean -/

open RoughFifthSemi201
namespace ChiFourLeakageEstimate

private lemma split_composite {N m k : ℕ} (hk : 1 ≤ k) (hm : m ≤ N)
    (hc : ¬m.Prime) (hm4 : m % 4 = 3)
    (hs : ∀ q ∈ m.primeFactors, (q % 4 = 3 → N < q ^ (3 : ℕ)) ∧
      (q % 4 = 1 → N ^ (20 * k - 1) < q ^ (30 * k))) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q*r ∧ N < q^3 ∧ N^(20*k-1) < r^(30*k) := by
  let q := m.minFac
  have hm2 : 2 ≤ m := by omega
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqd : q ∣ m := Nat.minFac_dvd _
  obtain ⟨r, he⟩ := hqd
  have hqs := hs q (Nat.mem_primeFactors.mpr ⟨hq, ⟨r,he⟩, by omega⟩)
  have hmod := hm4
  rw [he, Nat.mul_mod] at hmod
  have hq4 : q % 4 = 3 := by
    have hor : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
    rcases hor with h|h|h|h
    · rw [h] at hmod; omega
    · have hsq : q^2 ≤ N := (Nat.minFac_sq_le_self (by omega : 0 < m) hc).trans hm
      have hle : q^(30*k) ≤ N^(20*k-1) := by
        calc
          _ = (q^2)^(15*k) := by rw [← pow_mul, show 2*(15*k) = 30*k by omega]
          _ ≤ N^(15*k) := Nat.pow_le_pow_left hsq _
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
      exact False.elim ((hqs.2 h).not_ge hle)
    · rw [h] at hmod; omega
    · exact h
  have hr4 : r % 4 = 1 := by rw [hq4] at hmod; omega
  have hr1 : r ≠ 1 := by
    intro hr
    rw [hr,mul_one] at he
    exact hc (he.symm ▸ hq : m.Prime)
  have hrd : r ∣ m := ⟨q, by rw [he,mul_comm]⟩
  have hNq := hqs.1 hq4
  have hr : r.Prime := by
    by_contra h
    have hmin : q ≤ r.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hr1).two_le
      ((Nat.minFac_dvd r).trans hrd)
    have hsq : q^2 ≤ r := (Nat.pow_le_pow_left hmin 2).trans
      (Nat.minFac_sq_le_self (by omega) h)
    have hle : q^3 ≤ N := calc
      _ = q*q^2 := by ring
      _ ≤ q*r := Nat.mul_le_mul_left q hsq
      _ = m := he.symm
      _ ≤ N := hm
    exact hNq.not_ge hle
  exact ⟨q,r,hq,hr,he,hNq,(hs r (Nat.mem_primeFactors.mpr ⟨hr,hrd,by omega⟩)).2 hr4⟩

private lemma lower_from_powers {N q m k : ℕ} (hn : 0 < N) (hq : 0 < q) (hk : 0 < k)
    (h : N^m < q^k) : (N : ℝ)^((m:ℝ)/(k:ℝ)) < (q:ℝ) := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hpow : (N:ℝ)^m < (q:ℝ)^k := by exact_mod_cast h
  have hh := Real.rpow_lt_rpow (pow_nonneg hn'.le m) hpow (one_div_pos.mpr hk')
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le, ← Real.rpow_natCast, ← Real.rpow_mul hq'.le] at hh
  simpa only [mul_one_div, div_self hk'.ne', Real.rpow_one] using hh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem bound (hMert : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ∧ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2)) (hSieveInput : (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let Sstar : ℤ → ℝ := fun b => 2 * C₂ * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let rho : ℕ → ℝ := fun e => ∏ p ∈ e.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    ∀ ε : ℝ, 0 < ε → ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      ∀ (e : ℕ) (b : ℤ) (σ : ℤ), 1 ≤ e → b ≠ 0 → Nat.Coprime e (Int.natAbs b) → Even (b * (e:ℤ)) → (σ = 1 ∨ σ = -1) →
        (((Finset.range (Nat.floor X + 1)).filter (fun q => Nat.Prime q ∧ Nat.Prime (Int.toNat (b + σ * (e:ℤ) * (q:ℤ))))).card : ℝ) ≤ (4 + ε) * Sstar b * rho e * X / (Real.log X)^2)) : (by
  classical
  exact
    let series := fun N : ℕ => (2 : ℝ) *
      (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
      (∏ p ∈ ((Finset.Icc 3 N).filter (fun p : ℕ => p.Prime ∧ p ∣ N)),
        ((p : ℝ) - 1) / ((p : ℝ) - 2))
    let S := fun (N k : ℕ) =>
      ((Finset.range N).filter (fun p : ℕ =>
        p.Prime ∧ ¬ (N-p).Prime ∧ N ≤ 3 * p ∧ 3 * p ≤ 2 * N ∧ (N - p) % 4 = 3 ∧
        (∀ q ∈ (N - p).primeFactors,
          (q % 4 = 3 → N < q ^ (3 : ℕ)) ∧
          (q % 4 = 1 → N ^ (20 * k - 1) < q ^ (30 * k))))).card
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 1 ≤ k → ∃ N₀ : ℕ, 4 ≤ N₀ ∧
      ∀ N ≥ N₀, Even N → (S N k : ℝ) ≤ (A / (k : ℝ))*series N*N/(Real.log (N : ℝ))^2) := by
  classical
  dsimp only
  refine ⟨10, by norm_num, ?_⟩
  intro k hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  let u : ℝ := 1 / (k:ℝ)
  have hu : 0 < u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 := div_le_one_of_le₀ hk1 hk0.le
  set C₂ : ℝ := ∏' t : ℕ, if t.Prime ∧ 2 < t then 1 - 1/((t:ℝ)-1)^2 else 1
  have hC₂_nonneg : 0 ≤ C₂ := by
    apply tprod_nonneg
    intro t
    split_ifs with ht
    · have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.2
      have h1 : (1 : ℝ) ≤ ((t : ℝ) - 1) ^ 2 := by nlinarith
      have hdiv : 1 / ((t : ℝ) - 1) ^ 2 ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
      linarith
    · norm_num
  obtain ⟨X0, hSieve⟩ := hSieveInput (1 / 1000 : ℝ) (by norm_num)
  let Nm : ℕ := 4
  set X0' : ℝ := max 1 X0
  set N₀ : ℕ := max Nm (max 4 (max (Nat.ceil (Real.exp (10 ^ 7 * (k:ℝ) : ℝ))) (Nat.ceil ((2 * X0') ^ 3))))
  refine ⟨N₀, le_trans (le_max_left _ _) (le_max_right Nm _), ?_⟩
  intro N hN hNeven
  have hN_ge4 : 4 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN_ge_exp : Real.exp (10 ^ 7 * (k:ℝ) : ℝ) ≤ (N : ℝ) := by
    have h1 : Nat.ceil (Real.exp (10 ^ 7 * (k:ℝ) : ℝ)) ≤ N :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hN_ge_X0 : (2 * X0') ^ 3 ≤ (N : ℝ) := by
    have h1 : Nat.ceil ((2 * X0') ^ 3) ≤ N :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  set L : ℝ := Real.log (N : ℝ)
  have hLk : (10 ^ 7 * (k:ℝ) : ℝ) ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos _) hN_ge_exp
    rwa [Real.log_exp] at h1
  have hL_ge : (10 ^ 7 : ℝ) ≤ L := by linarith
  have huL : (10 ^ 7 : ℝ) ≤ u*L := by
    dsimp [u]
    rw [div_mul_eq_mul_div, le_div_iff₀ hk0]
    linarith
  have hL_pos : 0 < L := by linarith
  have huL' : u*L ≤ L := mul_le_of_le_one_left hL_pos.le hu1
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  set x1 : ℝ := (N : ℝ) ^ (1/3 : ℝ)
  set x2 : ℝ := (N : ℝ) ^ (1/3 + u/30 : ℝ)
  have hx1_pos : 0 < x1 := Real.rpow_pos_of_pos hN_pos _
  have hx2_pos : 0 < x2 := Real.rpow_pos_of_pos hN_pos _
  have hlog_x1 : Real.log x1 = (1/3 : ℝ) * L := by
    dsimp only [x1, L]; rw [Real.log_rpow hN_pos]
  have hlog_x2 : Real.log x2 = (1/3 + u/30 : ℝ) * L := by
    dsimp only [x2, L]; rw [Real.log_rpow hN_pos]
  have hx1_gt15 : (10 : ℝ) ^ (15 : ℕ) < x1 := by
    have hlog10 : Real.log (10 : ℝ) < 3 := by
      have h10 : (10 : ℝ) = 2 * 5 := by norm_num
      have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have h5 : Real.log 5 < 2 := by
        have hlt : (5 : ℝ) < Real.exp 2 := by
          have : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hlt
      rw [h10, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    have hlog_lt : Real.log ((10 : ℝ) ^ (15 : ℕ)) < Real.log x1 := by
      rw [Real.log_pow, hlog_x1]
      norm_num only [Nat.cast_ofNat]
      linarith
    exact (Real.log_lt_log_iff (by positivity) hx1_pos).mp hlog_lt
  have hx1_le_x2 : x1 ≤ x2 := Real.rpow_le_rpow_of_exponent_le hN_gt1.le (by linarith)
  have hx2_lt_N3 : x2 < (N : ℝ) / 3 := by
    have hlog_lt : Real.log x2 < Real.log ((N : ℝ) / 3) := by
      rw [hlog_x2, Real.log_div hN_pos.ne' (by norm_num)]
      have hlog3 : Real.log (3 : ℝ) ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      linarith
    exact (Real.log_lt_log_iff hx2_pos (by positivity)).mp hlog_lt
  set Sbad : Finset ℕ := (Finset.range N).filter (fun p : ℕ =>
        p.Prime ∧ ¬ (N-p).Prime ∧ N ≤ 3 * p ∧ 3 * p ≤ 2 * N ∧ (N - p) % 4 = 3 ∧
        (∀ q ∈ (N - p).primeFactors,
          (q % 4 = 3 → N < q ^ (3 : ℕ)) ∧
          (q % 4 = 1 → N ^ (20 * k - 1) < q ^ (30 * k))))
  set Q : Finset ℕ := (Finset.range (Nat.floor x2 + 1)).filter
    (fun q => q.Prime ∧ x1 < (q : ℝ) ∧ Nat.Coprime q N)
  set inner : ℕ → Finset ℕ := fun q =>
    (Finset.range (Nat.floor ((2 / 3 : ℝ) * (N : ℝ) / (q : ℝ)) + 1)).filter
      (fun r => r.Prime ∧ Nat.Prime (Int.toNat ((N : ℤ) + (-1 : ℤ) * (q : ℤ) * (r : ℤ))))
  have hsub : Sbad ⊆ Q.biUnion (fun q => (inner q).image (fun r => N - q*r)) := by
    intro p hp
    simp only [Sbad, Finset.mem_filter, Finset.mem_range] at hp
    rcases hp with ⟨hpN,hpPrime,hc,hN3p,h3p2N,hm4,hs⟩
    obtain ⟨q,r,hqP,hrP,hNp,hqlow,hrpow⟩ :=
      split_composite hk (Nat.sub_le N p) hc hm4 hs
    have hq_dvd : q ∣ N - p := ⟨r, hNp⟩
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hqP.pos
    have hx1_lt_q : x1 < (q : ℝ) := by
      simpa only [Nat.cast_one, Nat.cast_ofNat] using lower_from_powers (m:=1) (N:=N) (by omega) hqP.pos (by decide : 0 < 3) (by simpa only [pow_one] using hqlow)
    have hq_le_x2 : (q : ℝ) ≤ x2 := by
      have hr_pos : (0 : ℝ) < r := by exact_mod_cast hrP.pos
      have hprod : (q:ℝ)*(r:ℝ) ≤ N := by
        exact_mod_cast (show q*r ≤ N by rw [← hNp]; omega)
      have hlprod := Real.log_le_log (mul_pos hq_pos hr_pos) hprod
      rw [Real.log_mul hq_pos.ne' hr_pos.ne'] at hlprod
      have hmul := mul_le_mul_of_nonneg_left hlprod (by positivity : 0 ≤ 30*(k:ℝ))
      have hrpow' : (N:ℝ)^(20*k-1 : ℕ) < (r:ℝ)^(30*k : ℕ) := by exact_mod_cast hrpow
      have hlr := Real.log_lt_log (by positivity) hrpow'
      rw [Real.log_pow, Real.log_pow, Nat.cast_sub (by omega : 1 ≤ 20*k)] at hlr
      push_cast at hlr
      apply (Real.log_le_log_iff hq_pos hx2_pos).mp
      rw [hlog_x2]
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < 30*k by positivity)
      have hel : 30*(k:ℝ)*((1/3 + u/30)*L) = (10*(k:ℝ)+1)*L := by
        dsimp [u]
        field_simp
        <;> ring
      rw [hel]
      linarith only [hmul,hlr]
    have hq_cop : Nat.Coprime q N := by
      rw [hqP.coprime_iff_not_dvd]
      intro hqN
      have hq_dvd_p : q ∣ p := by
        have hsum : (N-p)+p=N := Nat.sub_add_cancel hpN.le
        exact (Nat.dvd_add_right hq_dvd).mp (by rwa [hsum])
      have hqp : q=p := (Nat.prime_dvd_prime_iff_eq hqP hpPrime).mp hq_dvd_p
      have hq_lt_N3 := hq_le_x2.trans_lt hx2_lt_N3
      have hp_gt : (N : ℝ)/3 ≤ p := by
        have hh : (N : ℝ) ≤ 3*(p : ℝ) := by exact_mod_cast hN3p
        linarith
      rw [hqp] at hq_lt_N3
      linarith
    have hq_mem : q ∈ Q := by
      simp only [Q, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (Nat.le_floor hq_le_x2), hqP, hx1_lt_q, hq_cop⟩
    have hr_mem : r ∈ inner q := by
      simp only [inner, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hrP, ?_⟩
      · apply Nat.lt_succ_of_le
        apply Nat.le_floor
        rw [le_div_iff₀ hq_pos]
        have h1 : (N : ℝ) ≤ 3*(p : ℝ) := by exact_mod_cast hN3p
        have h2 : ((N-p : ℕ) : ℝ) = (N : ℝ)-(p : ℝ) := Nat.cast_sub hpN.le
        have h3 : (q : ℝ)*(r : ℝ) = ((N-p : ℕ) : ℝ) := by exact_mod_cast hNp.symm
        linarith
      · have heq : (N : ℤ)+(-1 : ℤ)*(q : ℤ)*(r : ℤ) = (p : ℤ) := by
          have hc : ((N-p : ℕ) : ℤ) = (q : ℤ)*(r : ℤ) := by exact_mod_cast hNp
          rw [Int.ofNat_sub hpN.le] at hc
          linarith
        rw [heq, Int.toNat_natCast]
        exact hpPrime
    apply Finset.mem_biUnion.mpr
    refine ⟨q, hq_mem, Finset.mem_image.mpr ⟨r, hr_mem, ?_⟩⟩
    rw [← hNp, Nat.sub_sub_self hpN.le]
  have hcard_le : (Sbad.card : ℝ) ≤ ∑ q ∈ Q, ((inner q).card : ℝ) := by
    have hnat : Sbad.card ≤ ∑ q ∈ Q, (inner q).card := by
      calc Sbad.card
          ≤ (Q.biUnion (fun q => (inner q).image (fun r => N-q*r))).card := Finset.card_le_card hsub
        _ ≤ ∑ q ∈ Q, ((inner q).image (fun r => N-q*r)).card := Finset.card_biUnion_le
        _ ≤ ∑ q ∈ Q, (inner q).card := Finset.sum_le_sum fun q _ => Finset.card_image_le
    exact_mod_cast hnat
  set D_N : ℝ := ∏ t ∈ N.primeFactors.filter (fun t => 2 < t), ((t : ℝ)-1)/((t : ℝ)-2)
  have hD_nonneg : 0 ≤ D_N := by
    apply Finset.prod_nonneg
    intro t ht
    have ht3 : (3 : ℝ) ≤ t := by exact_mod_cast (Finset.mem_filter.mp ht).2
    exact div_nonneg (by linarith) (by linarith)
  set H_N : ℝ := 2*C₂*D_N*(N : ℝ)/L^2
  have hH_nonneg : 0 ≤ H_N := by dsimp only [H_N]; positivity
  have hinner_le : ∀ q ∈ Q, ((inner q).card : ℝ) ≤ (10 : ℝ)*H_N*(1/(q : ℝ)) := by
    intro q hq
    simp only [Q, Finset.mem_filter, Finset.mem_range] at hq
    rcases hq with ⟨hq_rng,hqP,hx1_q,hq_cop⟩
    have hq_le_x2 : (q : ℝ) ≤ x2 :=
      le_trans (by exact_mod_cast Nat.lt_succ_iff.mp hq_rng) (Nat.floor_le hx2_pos.le)
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hqP.pos
    set X : ℝ := (2/3 : ℝ)*(N : ℝ)/(q : ℝ)
    have hX_ge_pow : (2/3 : ℝ)*(N : ℝ)^(600/1000 : ℝ) ≤ X := by
      dsimp only [X]
      rw [le_div_iff₀ hq_pos]
      have hm : (N : ℝ)^(600/1000 : ℝ)*(q : ℝ) ≤ N := by
        calc _ ≤ (N : ℝ)^(600/1000 : ℝ)*(N : ℝ)^(400/1000 : ℝ) :=
              mul_le_mul_of_nonneg_left (hq_le_x2.trans
                (Real.rpow_le_rpow_of_exponent_le hN_gt1.le (by linarith))) (by positivity)
          _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
      linarith
    have hX_ge_X0 : X0 ≤ X := by
      have hX0'_pos : 0 < X0' := lt_of_lt_of_le (by norm_num : (0 : ℝ)<1) (le_max_left _ _)
      have hN13 : 2*X0' ≤ (N : ℝ)^((1 : ℝ)/3) := by
        have h1 := Real.rpow_le_rpow (by positivity) hN_ge_X0 (by norm_num : (0 : ℝ) ≤ 1/3)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
        norm_num at h1
        exact h1
      have hp : (N : ℝ)^((1 : ℝ)/3) ≤ (N : ℝ)^(600/1000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN_gt1.le (by norm_num)
      have hh : X0 ≤ X0' := le_max_right _ _
      linarith
    have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hX_ge_pow
    have hlogX_ge : (590/1000 : ℝ)*L ≤ Real.log X := by
      have h1 := Real.log_le_log (by positivity : 0 < (2/3 : ℝ)*(N : ℝ)^(600/1000 : ℝ)) hX_ge_pow
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hN_pos _).ne', Real.log_rpow hN_pos] at h1
      linarith [log_two_thirds_gt_neg_one]
    have hsieve := hSieve X hX_ge_X0 q (N : ℤ) (-1) hqP.pos
      (by exact_mod_cast (show N≠0 by omega))
      (by rw [Int.natAbs_natCast]; exact hq_cop)
      (by rcases hNeven with ⟨k,hk⟩; refine ⟨(k : ℤ)*(q : ℤ), ?_⟩; rw [hk]; push_cast; ring)
      (Or.inr rfl)
    have hq2 : 2 < q := by
      have hh : (2 : ℝ) < q := lt_trans (by linarith [hx1_gt15]) hx1_q
      exact_mod_cast hh
    have hrho : (∏ t ∈ q.primeFactors.filter (fun t => 2 < t), ((t : ℝ)-1)/((t : ℝ)-2)) ≤ (10001/10000 : ℝ) := by
      rw [hqP.primeFactors]
      simp only [Finset.filter_singleton, hq2, ite_true, Finset.prod_singleton]
      rw [div_le_iff₀ (by
        have hh : (2 : ℝ) < (q : ℝ) := by exact_mod_cast hq2
        linarith)]
      linarith [hx1_gt15]
    have hrho_nonneg : 0 ≤ ∏ t ∈ q.primeFactors.filter (fun t => 2 < t), ((t : ℝ)-1)/((t : ℝ)-2) := by
      apply Finset.prod_nonneg
      intro t ht
      have ht3 : (3 : ℝ) ≤ t := by exact_mod_cast (Finset.mem_filter.mp ht).2
      exact div_nonneg (by linarith) (by linarith)
    have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le (by positivity) hlogX_ge
    have hdiv : 1/(Real.log X)^2 ≤ 1/((590/1000 : ℝ)*L)^2 := by
      apply one_div_le_one_div_of_le (by positivity)
      exact sq_le_sq' (by linarith) hlogX_ge
    have hsieve_rw : ((inner q).card : ℝ) ≤ (4+1/1000 : ℝ)*(2*C₂*D_N)*
      (∏ t ∈ q.primeFactors.filter (fun t => 2 < t), ((t : ℝ)-1)/((t : ℝ)-2))*X/(Real.log X)^2 := by
      dsimp only [inner,X,D_N,C₂] at hsieve ⊢
      rw [Int.natAbs_natCast] at hsieve
      exact hsieve
    have hstep : ((inner q).card : ℝ) ≤ (4+1/1000 : ℝ)*(2*C₂*D_N)*(10001/10000 : ℝ)*X/((590/1000 : ℝ)*L)^2 := by
      calc _ ≤ (4+1/1000 : ℝ)*(2*C₂*D_N)*
            (∏ t ∈ q.primeFactors.filter (fun t => 2 < t), ((t : ℝ)-1)/((t : ℝ)-2))*X*(1/(Real.log X)^2) := by
              rw [mul_one_div]; exact hsieve_rw
        _ ≤ (4+1/1000 : ℝ)*(2*C₂*D_N)*(10001/10000 : ℝ)*X*(1/((590/1000 : ℝ)*L)^2) := by
              gcongr
        _ = _ := by ring
    have heq : (4+1/1000 : ℝ)*(2*C₂*D_N)*(10001/10000 : ℝ)*X/((590/1000 : ℝ)*L)^2 =
        ((4+1/1000 : ℝ)*(10001/10000 : ℝ)*(2/3 : ℝ)/(590/1000 : ℝ)^2)*(H_N*(1/(q : ℝ))) := by
      dsimp only [X,H_N]
      field_simp [hq_pos.ne',hL_pos.ne']
    rw [heq] at hstep
    have hc : (4+1/1000 : ℝ)*(10001/10000 : ℝ)*(2/3 : ℝ)/(590/1000 : ℝ)^2 ≤ 10 := by norm_num
    exact hstep.trans (by nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ H_N*(1/(q : ℝ)) by positivity)])
  have hQ_sum : ∑ q ∈ Q, (1 : ℝ)/(q : ℝ) ≤ (u : ℝ) := by
    have hsubQ : Q ⊆ (Finset.range (Nat.floor x2+1)).filter (fun q : ℕ => q.Prime ∧ x1 < (q : ℝ)) := by
      intro q hq
      simp only [Q, Finset.mem_filter, Finset.mem_range] at hq ⊢
      exact ⟨hq.1,hq.2.1,hq.2.2.1⟩
    have h1 : ∑ q ∈ Q, (1 : ℝ)/(q : ℝ) ≤ ∑ q ∈ (Finset.range (Nat.floor x2+1)).filter (fun q : ℕ => q.Prime ∧ x1 < (q : ℝ)), (1 : ℝ)/(q : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubQ (fun _ _ _ => by positivity)
    have h2 := mertens_band hMert x1 x2 hx1_gt15 hx1_le_x2
    have hlog_x2p1 : Real.log (x2+1) ≤ Real.log x2+1 := by
      have hx2_ge1 : (1 : ℝ) ≤ x2 := by linarith [hx1_gt15]
      calc _ ≤ Real.log (2*x2) := Real.log_le_log (by linarith) (by linarith)
        _ = Real.log 2+Real.log x2 := Real.log_mul (by norm_num) hx2_pos.ne'
        _ ≤ _ := by linarith [Real.log_two_lt_d9]
    have hl1 : 0 < Real.log x1 := by rw [hlog_x1]; linarith
    have hl12 : Real.log x1 ≤ Real.log (x2+1) := Real.log_le_log hx1_pos (by linarith)
    have hlog_diff : Real.log (Real.log (x2+1))-Real.log (Real.log x1) ≤ (u/2 : ℝ) := by
      rw [← Real.log_div (lt_of_lt_of_le hl1 hl12).ne' hl1.ne']
      have hratio : Real.log (x2+1)/Real.log x1 ≤ (1+u/2 : ℝ) := by
        rw [div_le_iff₀ hl1]
        rw [hlog_x2] at hlog_x2p1
        rw [hlog_x1]
        linarith
      calc _ ≤ Real.log (x2+1)/Real.log x1-1 :=
            Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hl1 hl12) hl1)
        _ ≤ _ := by linarith
    have he1 : (6836e-9 : ℝ)/Real.log (x2+1) ≤ u/4 := by
      rw [div_le_iff₀ (lt_of_lt_of_le hl1 hl12)]
      have hh := mul_le_mul_of_nonneg_left hl12 hu.le
      rw [hlog_x1] at hh
      linarith only [hh,huL]
    have he2 : (2964e-9 : ℝ)/Real.log x1 ≤ u/4 := by
      rw [div_le_iff₀ hl1,hlog_x1]
      linarith only [huL]
    linarith only [h1,h2,hlog_diff,he1,he2]
  have hupper : (Sbad.card : ℝ) ≤ ((10 : ℝ)*(u : ℝ))*H_N := by
    calc _ ≤ ∑ q ∈ Q, ((inner q).card : ℝ) := hcard_le
      _ ≤ ∑ q ∈ Q, (10 : ℝ)*H_N*(1/(q : ℝ)) := Finset.sum_le_sum hinner_le
      _ = (10 : ℝ)*H_N*(∑ q ∈ Q, (1 : ℝ)/(q : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ (10 : ℝ)*H_N*(u : ℝ) := mul_le_mul_of_nonneg_left hQ_sum (by positivity)
      _ = _ := by ring
  have hfac : ((Finset.Icc 3 N).filter (fun p : ℕ => p.Prime ∧ p ∣ N)) =
      N.primeFactors.filter (fun p => 2 < p) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp,_⟩,hpr,hd⟩
      exact ⟨⟨hpr,hd,by omega⟩,hp⟩
    · rintro ⟨⟨hpr,hd,_⟩,hp⟩
      exact ⟨⟨hp,Nat.le_of_dvd (by omega) hd⟩,hpr,hd⟩
  rw [hfac]
  change (Sbad.card : ℝ) ≤ (10/(k:ℝ))*(2*C₂*D_N)*(N:ℝ)/L^2
  refine hupper.trans (le_of_eq ?_)
  dsimp only [u,H_N]
  ring

end ChiFourLeakageEstimate


theorem Conjectures.Goldbach.ChiFourStaggeredCompositeLeakage : (by
  classical
  exact
    let series := fun N : ℕ => (2 : ℝ) *
      (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
      (∏ p ∈ ((Finset.Icc 3 N).filter (fun p : ℕ => p.Prime ∧ p ∣ N)),
        ((p : ℝ) - 1) / ((p : ℝ) - 2))
    let S := fun (N k : ℕ) =>
      ((Finset.range N).filter (fun p : ℕ =>
        p.Prime ∧ ¬ (N-p).Prime ∧ N ≤ 3 * p ∧ 3 * p ≤ 2 * N ∧ (N - p) % 4 = 3 ∧
        (∀ q ∈ (N - p).primeFactors,
          (q % 4 = 3 → N < q ^ (3 : ℕ)) ∧
          (q % 4 = 1 → N ^ (20 * k - 1) < q ^ (30 * k))))).card
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 1 ≤ k → ∃ N₀ : ℕ, 4 ≤ N₀ ∧
      ∀ N ≥ N₀, Even N → (S N k : ℝ) ≤ (A / (k : ℝ))*series N*N/(Real.log (N : ℝ))^2) := by
  exact ChiFourLeakageEstimate.bound Conjectures.Cuts.Task19b04fac3280ad8fa6b00a0b
    Conjectures.Goldbach.RoughFifthSemiprimeFirstBand201.Dep002

import Conjectures.Goldbach.Merikoski2020NormalizedPrimeGapLimitPoints4tuple.MaynardDiag

open Finset BigOperators

namespace Merikoski4

/-!
Unified high-precision diagonalization of `Q2Gen R W Z q lam` for any set `Z : Finset (Fin K)`
of coordinates pinned to `1` and any coprimality modulus `q ≥ 1`.
Specializes to:
- `Z = {m}, q = 1`: tight lower bound for `S2^(m)` (`Q2_tight_lower`, `S2_lower_bound_gen`)
- `Z = {i, j}, q = 1`: tight upper bound `Q2_pair_cop_upper`
- `Z = {i, j}, q ≥ 1`: uniform perturbation bound `Q2_pair_cop_diff_le`.
-/

private lemma abs_moebius_sqf {n : ℕ} (hsq : Squarefree n) :
    |(ArithmeticFunction.moebius n : ℝ)| = 1 := by
  rcases sq_eq_one_iff.mp (TZPS.moebius_sq_of_squarefree hsq) with h | h <;> simp [h]

lemma totient_div_totient2_le_of_zStar {n zStar : ℕ} (hsq : Squarefree n) (hz : 4 ≤ zStar)
    (hgt : ∀ p ∈ n.primeFactors, zStar < p) :
    (n.totient : ℝ) / (TZPS.totient2 n : ℝ) ≤ Real.exp (4 * Real.log (n : ℝ) / (zStar : ℝ)) := by
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hsq.ne_zero
  have hge3 : ∀ p ∈ n.primeFactors, 3 ≤ p := fun p hp => by have := hgt p hp; omega
  have htot : (n.totient : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    rw [TZPS.totient_eq_prod_primeFactors hsq hsq.ne_zero, Nat.cast_prod]
    exact Finset.prod_congr rfl fun p hp => by
      have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
      rw [Nat.cast_sub hp1, Nat.cast_one]
  have htot2 : (TZPS.totient2 n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 2) := by
    unfold TZPS.totient2; rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun p hp => by
      have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
      rw [Nat.cast_sub hp2, Nat.cast_two]
  rw [htot, htot2, ← Finset.prod_div_distrib]
  have hprod_exp : (∏ p ∈ n.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤
      Real.exp (∑ p ∈ n.primeFactors, (1 : ℝ) / ((p : ℝ) - 2)) := by
    rw [Real.exp_sum]
    refine TZPS.prod_le_prod_nonneg (fun p hp => by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hge3 p hp
      have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      have : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
      positivity) fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hge3 p hp
    have hpos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    have heq : ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) := by field_simp [hpos.ne']; ring
    rw [heq]; linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 2))]
  refine hprod_exp.trans (Real.exp_le_exp.mpr ?_)
  have hz_pos : (0 : ℝ) < (zStar : ℝ) := by exact_mod_cast (show 0 < zStar by omega)
  have hsum_le : (∑ p ∈ n.primeFactors, (1 : ℝ) / ((p : ℝ) - 2)) ≤ (n.primeFactors.card : ℝ) * (2 / (zStar : ℝ)) := by
    calc (∑ p ∈ n.primeFactors, (1 : ℝ) / ((p : ℝ) - 2))
        ≤ ∑ _p ∈ n.primeFactors, (2 / (zStar : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_gt : (zStar : ℝ) < (p : ℝ) := by exact_mod_cast hgt p hp
          have hz4 : (4 : ℝ) ≤ (zStar : ℝ) := by exact_mod_cast hz
          rw [div_le_div_iff₀ (by linarith) hz_pos]; linarith
      _ = (n.primeFactors.card : ℝ) * (2 / (zStar : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : (n.primeFactors.card : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hpow : 2 ^ n.primeFactors.card ≤ n := by
      calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ n.primeFactors, p := Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
        _ = n := Nat.prod_primeFactors_of_squarefree hsq
    have hpowR : ((2 : ℝ) ^ n.primeFactors.card) ≤ (n : ℝ) := by exact_mod_cast hpow
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ n.primeFactors.card) hpowR
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [Nat.cast_nonneg (α := ℝ) n.primeFactors.card]
  exact hsum_le.trans ((mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans_eq (by ring))

/-- Unified marginal sum over coordinates in `Z : Finset (Fin K)`. -/
noncomputable def YGen {K : ℕ} (R W : ℕ) (Z : Finset (Fin K)) (y : (Fin K → ℕ) → ℝ) (a : Fin K → ℕ) : ℝ :=
  ∑ rZ ∈ Fintype.piFinset (fun _ : Z => TZPS.CoordSqf R W),
    y (fun ℓ => if h : ℓ ∈ Z then rZ ⟨ℓ, h⟩ else a ℓ) / (∏ k : Z, ((rZ k).totient : ℝ))

/-- Unified diagonal sum `D2Gen R W Z y`. -/
noncomputable def D2Gen {K : ℕ} (R W : ℕ) (Z : Finset (Fin K)) (y : (Fin K → ℕ) → ℝ) : ℝ :=
  ∑ u ∈ (TZPS.TupleBox K R W).filter (fun u => ∀ k ∈ Z, u k = 1),
    (YGen R W Z y u) ^ 2 / (∏ ℓ : Fin K, ((u ℓ).totient : ℝ))

/-- Unified `z`-transform with coordinates in `Z` pinned to `1` and all coordinates coprime to `q`. -/
noncomputable def zGen {K : ℕ} (R W : ℕ) (Z : Finset (Fin K)) (q : ℕ) (y : (Fin K → ℕ) → ℝ) (a : Fin K → ℕ) : ℝ :=
  (∏ ℓ : Fin K, (ArithmeticFunction.moebius (a ℓ) : ℝ) * (TZPS.totient2 (a ℓ) : ℝ)) *
    ∑ d ∈ (TZPS.TupleBox K R W).filter (fun d => (∀ k ∈ Z, d k = 1) ∧ (∀ ℓ, Nat.Coprime (d ℓ) q) ∧ ∀ ℓ : Fin K, a ℓ ∣ d ℓ),
      TZPS.lambdaOfY K R W y d / (∏ ℓ : Fin K, ((d ℓ).totient : ℝ))

/-- Unified `Q2` quadratic form with coordinates in `Z` pinned to `1` and all coordinates coprime to `q`. -/
noncomputable def Q2Gen {K : ℕ} (R W : ℕ) (Z : Finset (Fin K)) (q : ℕ) (lam : (Fin K → ℕ) → ℝ) : ℝ :=
  ∑ d ∈ (TZPS.TupleBox K R W).filter (fun d => (∀ k ∈ Z, d k = 1) ∧ ∀ ℓ, Nat.Coprime (d ℓ) q),
    ∑ e ∈ (TZPS.TupleBox K R W).filter (fun e => (∀ k ∈ Z, e k = 1) ∧ ∀ ℓ, Nat.Coprime (e ℓ) q),
      if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
        lam d * lam e / (∏ ℓ : Fin K, ((Nat.lcm (d ℓ) (e ℓ)).totient : ℝ))
      else 0

lemma YGen_nonneg {K R W : ℕ} (Z : Finset (Fin K)) (y : (Fin K → ℕ) → ℝ) (hy_nn : ∀ r, 0 ≤ y r) (a : Fin K → ℕ) :
    0 ≤ YGen R W Z y a :=
  Finset.sum_nonneg fun _ _ => div_nonneg (hy_nn _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)

lemma YGen_mul_le {K R W : ℕ} (Z : Finset (Fin K)) (y : (Fin K → ℕ) → ℝ)
    (hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r)
    (a c : Fin K → ℕ) (hc : ∀ i, 1 ≤ c i) (hcZ : ∀ k ∈ Z, c k = 1) :
    YGen R W Z y (fun i => a i * c i) ≤ YGen R W Z y a := by
  unfold YGen
  refine Finset.sum_le_sum fun rZ _ => div_le_div_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  have heq : (fun ℓ => if h : ℓ ∈ Z then rZ ⟨ℓ, h⟩ else a ℓ * c ℓ) =
      fun ℓ => (if h : ℓ ∈ Z then rZ ⟨ℓ, h⟩ else a ℓ) * c ℓ := by
    funext ℓ; split_ifs with h; rw [hcZ ℓ h, mul_one]; rfl
  rw [heq]; exact hy_dec _ c hc

lemma YGen_singleton {K R W : ℕ} (m : Fin K) (y : (Fin K → ℕ) → ℝ) (a : Fin K → ℕ) :
    YGen R W ({m} : Finset (Fin K)) y a = TZPS.Ymarg R W m y a := by
  unfold YGen TZPS.Ymarg
  refine Finset.sum_bij (fun rZ _ => rZ ⟨m, Finset.mem_singleton_self m⟩) ?_ ?_ ?_ ?_
  · intro rZ hrZ; exact Fintype.mem_piFinset.mp hrZ ⟨m, Finset.mem_singleton_self m⟩
  · intro r1 _ r2 _ heq; funext ⟨k, hk⟩
    have hkm : k = m := Finset.mem_singleton.mp hk; subst hkm; exact heq
  · intro rm hrm
    refine ⟨fun _ => rm, Fintype.mem_piFinset.mpr fun _ => hrm, rfl⟩
  · intro rZ _
    congr 1
    · congr 1; funext ℓ; by_cases h : ℓ = m
      · subst h; simp
      · simp [h]
    · have hcard : (Finset.univ : Finset ({m} : Finset (Fin K))) = {⟨m, Finset.mem_singleton_self m⟩} := by
        ext ⟨k, hk⟩; simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        exact Finset.mem_singleton.mp hk
      rw [hcard, Finset.prod_singleton]

lemma D2Gen_singleton {K R W : ℕ} (m : Fin K) (y : (Fin K → ℕ) → ℝ) :
    D2Gen R W ({m} : Finset (Fin K)) y = TZPS.D2_diag R W m y := by
  unfold D2Gen TZPS.D2_diag
  refine Finset.sum_congr (by ext u; simp) fun u _ => by rw [YGen_singleton]

lemma Q2Gen_singleton_one {K R W : ℕ} (m : Fin K) (lam : (Fin K → ℕ) → ℝ) :
    Q2Gen R W ({m} : Finset (Fin K)) 1 lam = TZPS.Q2 R W m lam := by
  unfold Q2Gen TZPS.Q2
  have hfeq : (TZPS.TupleBox K R W).filter (fun d => (∀ k ∈ ({m} : Finset (Fin K)), d k = 1) ∧ ∀ ℓ, Nat.Coprime (d ℓ) 1) =
      (TZPS.TupleBox K R W).filter (fun d => d m = 1) := by ext d; simp
  rw [hfeq]

lemma YGen_pair {K R W : ℕ} {i j : Fin K} (hij : i ≠ j) (y : (Fin K → ℕ) → ℝ) (a : Fin K → ℕ) :
    YGen R W ({i, j} : Finset (Fin K)) y a = TZPS.yRest R W i j y a := by
  unfold YGen TZPS.yRest
  rw [← Finset.sum_product']
  have hi_mem : i ∈ ({i, j} : Finset (Fin K)) := Finset.mem_insert_self i {j}
  have hj_mem : j ∈ ({i, j} : Finset (Fin K)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  refine Finset.sum_bij (fun rZ _ => (rZ ⟨i, hi_mem⟩, rZ ⟨j, hj_mem⟩)) ?_ ?_ ?_ ?_
  · intro rZ hrZ
    exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hrZ ⟨i, hi_mem⟩, Fintype.mem_piFinset.mp hrZ ⟨j, hj_mem⟩⟩
  · intro r1 _ r2 _ heq; funext ⟨k, hk⟩
    rcases Finset.mem_insert.mp hk with rfl | hk2
    · exact congrArg Prod.fst heq
    · have hkj : k = j := Finset.mem_singleton.mp hk2; subst hkj; exact congrArg Prod.snd heq
  · rintro ⟨x, z⟩ hxz
    obtain ⟨hx, hz⟩ := Finset.mem_product.mp hxz
    refine ⟨fun k => if k.1 = i then x else z, Fintype.mem_piFinset.mpr fun k => by split_ifs <;> assumption, ?_⟩
    simp [hij.symm]
  · intro rZ _
    congr 1
    · congr 1; funext ℓ; unfold TZPS.upd2
      by_cases hlj : ℓ = j
      · subst hlj; simp [hj_mem]
      · by_cases hli : ℓ = i
        · subst hli; simp [hi_mem, hlj]
        · have hnot : ℓ ∉ ({i, j} : Finset (Fin K)) := by simp [hli, hlj]
          simp [hnot, hli, hlj]
    · have huniv : (Finset.univ : Finset ({i, j} : Finset (Fin K))) = {⟨i, hi_mem⟩, ⟨j, hj_mem⟩} := by
        ext ⟨k, hk⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        exact Finset.mem_insert.mp hk |>.imp id Finset.mem_singleton.mp
      rw [huniv, Finset.prod_pair (by intro h; exact hij (congrArg Subtype.val h))]

lemma D2Gen_pair {K R W : ℕ} {i j : Fin K} (hij : i ≠ j) (y : (Fin K → ℕ) → ℝ) :
    D2Gen R W ({i, j} : Finset (Fin K)) y = D2_pair R W i j y := by
  unfold D2Gen D2_pair
  refine Finset.sum_congr (by ext u; simp) fun u _ => by rw [YGen_pair hij]

private lemma coprime_div_gcd_of_squarefree {r q : ℕ} (hsq : Squarefree r) :
    Nat.Coprime (r / Nat.gcd r q) q := by
  have hb : Nat.gcd r q ∣ r := Nat.gcd_dvd_left r q
  have hcop_b : Nat.Coprime (Nat.gcd r q) (r / Nat.gcd r q) := TZPS.coprime_div_of_squarefree hsq hb
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have hp := Nat.minFac_prime hne
  have hpg := Nat.minFac_dvd (Nat.gcd (r / Nat.gcd r q) q)
  have hpr' : (Nat.gcd (r / Nat.gcd r q) q).minFac ∣ r / Nat.gcd r q := hpg.trans (Nat.gcd_dvd_left _ _)
  have hpq : (Nat.gcd (r / Nat.gcd r q) q).minFac ∣ q := hpg.trans (Nat.gcd_dvd_right _ _)
  have hpr : (Nat.gcd (r / Nat.gcd r q) q).minFac ∣ r := hpr'.trans ⟨Nat.gcd r q, (Nat.div_mul_cancel hb).symm⟩
  have hpb : (Nat.gcd (r / Nat.gcd r q) q).minFac ∣ Nat.gcd r q := Nat.dvd_gcd hpr hpq
  exact hp.not_dvd_one (hcop_b.gcd_eq_one ▸ Nat.dvd_gcd hpb hpr')

/-- Exact `r`-expansion of `zGen R W Z q y a`. -/
lemma zGen_exact {K R W q : ℕ} (Z : Finset (Fin K))
    (y : (Fin K → ℕ) → ℝ) (hy_supp : ∀ r, r ∉ TZPS.TupleBox K R W → y r = 0)
    {a : Fin K → ℕ} (ha_box : a ∈ TZPS.TupleBox K R W)
    (haZ : ∀ k ∈ Z, a k = 1) (ha_cop : ∀ ℓ : Fin K, Nat.Coprime (a ℓ) q) :
    zGen R W Z q y a =
      (∏ ℓ : Fin K, ((a ℓ : ℝ) * (TZPS.totient2 (a ℓ) : ℝ) / ((a ℓ).totient : ℝ) ^ 2)) *
        ∑ r ∈ (TZPS.TupleBox K R W).filter (fun r => ∀ ℓ : Fin K, ℓ ∉ Z → a ℓ ∣ r ℓ),
          (∏ ℓ ∈ Finset.univ \ Z,
            (ArithmeticFunction.moebius (r ℓ / (a ℓ * Nat.gcd (r ℓ) q)) : ℝ) /
              (((r ℓ / (a ℓ * Nat.gcd (r ℓ) q)).totient : ℝ) ^ 2 * ((Nat.gcd (r ℓ) q).totient : ℝ))) *
            (y r / (∏ k ∈ Z, ((r k).totient : ℝ))) := by
  have ha' := TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp ha_box).1
  unfold zGen
  have hstep1 : (∑ d ∈ (TZPS.TupleBox K R W).filter (fun d => (∀ k ∈ Z, d k = 1) ∧ (∀ ℓ, Nat.Coprime (d ℓ) q) ∧ ∀ ℓ : Fin K, a ℓ ∣ d ℓ),
        TZPS.lambdaOfY K R W y d / (∏ ℓ : Fin K, ((d ℓ).totient : ℝ))) =
      ∑ d ∈ (TZPS.TupleBox K R W).filter (fun d => (∀ k ∈ Z, d k = 1) ∧ (∀ ℓ, Nat.Coprime (d ℓ) q) ∧ ∀ ℓ : Fin K, a ℓ ∣ d ℓ),
        ∑ r ∈ (TZPS.TupleBox K R W).filter (fun r => ∀ ℓ : Fin K, d ℓ ∣ r ℓ),
          (∏ ℓ : Fin K, (ArithmeticFunction.moebius (d ℓ) : ℝ) * (d ℓ : ℝ) / ((d ℓ).totient : ℝ)) *
            (y r / (∏ ℓ : Fin K, ((r ℓ).totient : ℝ))) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_sq := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
    unfold TZPS.lambdaOfY; simp only [hd_sq, ↓reduceIte]
    have hfilt : (∑ r ∈ (TZPS.SqfTupleBox K R W).filter (fun r => ∀ ℓ : Fin K, d ℓ ∣ r ℓ), y r / (∏ ℓ : Fin K, ((r ℓ).totient : ℝ))) =
        ∑ r ∈ (TZPS.TupleBox K R W).filter (fun r => ∀ ℓ : Fin K, d ℓ ∣ r ℓ), y r / (∏ ℓ : Fin K, ((r ℓ).totient : ℝ)) := by
      symm
      refine Finset.sum_subset (fun r hr => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1, (Finset.mem_filter.mp hr).2⟩)
        fun r hr hnr => by rw [hy_supp r (fun ht => hnr (Finset.mem_filter.mpr ⟨ht, (Finset.mem_filter.mp hr).2⟩)), zero_div]
    rw [hfilt, mul_div_right_comm, ← Finset.prod_div_distrib, Finset.mul_sum]
  rw [hstep1]
  have hswap : (∑ d ∈ (TZPS.TupleBox K R W).filter (fun d => (∀ k ∈ Z, d k = 1) ∧ (∀ ℓ, Nat.Coprime (d ℓ) q) ∧ ∀ ℓ : Fin K, a ℓ ∣ d ℓ),
        ∑ r ∈ (TZPS.TupleBox K R W).filter (fun r => ∀ ℓ : Fin K, d ℓ ∣ r ℓ),
          (∏ ℓ : Fin K, (ArithmeticFunction.moebius (d ℓ) : ℝ) * (d ℓ : ℝ) / ((d ℓ).totient : ℝ)) *
            (y r / (∏ ℓ : Fin K, ((r ℓ).totient : ℝ)))) =
      ∑ r ∈ (TZPS.TupleBox K R W).filter (fun r => ∀ ℓ : Fin K, ℓ ∉ Z → a ℓ ∣ r ℓ),
        (y r / (∏ ℓ : Fin K, ((r ℓ).totient : ℝ))) *
          ∑ d ∈ (TZPS.TupleBox K R W).filter (fun d => (∀ k ∈ Z, d k = 1) ∧ (∀ ℓ, Nat.Coprime (d ℓ) q) ∧ ∀ ℓ : Fin K, a ℓ ∣ d ℓ ∧ d ℓ ∣ r ℓ),
            ∏ ℓ : Fin K, (ArithmeticFunction.moebius (d ℓ) : ℝ) * (d ℓ : ℝ) / ((d ℓ).totient : ℝ) := by
    have h1 : ∀ d ∈ (TZPS.TupleBox K R W).filter (fun d => (∀ k ∈ Z, d k = 1) ∧ (∀ ℓ, Nat.Coprime (d ℓ) q) ∧ ∀ ℓ : Fin K, a ℓ ∣ d ℓ),
        (∑ r ∈ (TZPS.TupleBox K R W).filter (fun r => ∀ ℓ : Fin K, d ℓ ∣ r ℓ),
          (∏ ℓ : Fin K, (ArithmeticFunction.moebius (d ℓ) : ℝ) * (d ℓ : ℝ) / ((d ℓ).totient : ℝ)) *
            (y r / (∏ ℓ : Fin K, ((r ℓ).totient : ℝ)))) =
        ∑ r ∈ (TZPS.TupleBox K R W).filter (fun r => ∀ ℓ : Fin K, ℓ ∉ Z → a ℓ ∣ r ℓ),
          if ∀ ℓ : Fin K, d ℓ ∣ r ℓ then
            (∏ ℓ : Fin K, (ArithmeticFunction.moebius (d ℓ) : ℝ) * (d ℓ : ℝ) / ((d ℓ).totient : ℝ)) *
              (y r / (∏ ℓ : Fin K, ((r ℓ).totient : ℝ))) else 0 := fun d hd => by
      have had := (Finset.mem_filter.mp hd).2.2.2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext r; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hr, hdr⟩ => ⟨⟨hr, fun ℓ _ => (had ℓ).trans (hdr ℓ)⟩, hdr⟩, fun ⟨⟨hr, _⟩, hdr⟩ => ⟨hr, hdr⟩⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr ?_ (fun _ _ => mul_comm _ _)
    ext d; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hd, hZ, hcq, h1⟩, h2⟩ => ⟨hd, hZ, hcq, fun ℓ => ⟨h1 ℓ, h2 ℓ⟩⟩,
      fun ⟨hd, hZ, hcq, h12⟩ => ⟨⟨hd, hZ, hcq, fun ℓ => (h12 ℓ).1⟩, fun ℓ => (h12 ℓ).2⟩⟩
  rw [hswap]
  have hinner : ∀ r ∈ (TZPS.TupleBox K R W).filter (fun r => ∀ ℓ : Fin K, ℓ ∉ Z → a ℓ ∣ r ℓ),
      (∑ d ∈ (TZPS.TupleBox K R W).filter (fun d => (∀ k ∈ Z, d k = 1) ∧ (∀ ℓ, Nat.Coprime (d ℓ) q) ∧ ∀ ℓ : Fin K, a ℓ ∣ d ℓ ∧ d ℓ ∣ r ℓ),
        ∏ ℓ : Fin K, (ArithmeticFunction.moebius (d ℓ) : ℝ) * (d ℓ : ℝ) / ((d ℓ).totient : ℝ)) =
      ∏ ℓ : Fin K, if ℓ ∉ Z then
        (ArithmeticFunction.moebius (r ℓ / Nat.gcd (r ℓ) q) : ℝ) * (a ℓ : ℝ) / (((r ℓ / Nat.gcd (r ℓ) q).totient : ℝ)) else 1 := by
    intro r hr
    have hr_tb := (Finset.mem_filter.mp hr).1
    have hr_sq := (Finset.mem_filter.mp hr_tb).1
    have hr' := TZPS.mem_SqfTupleBox_iff.mp hr_sq
    have har : ∀ ℓ : Fin K, a ℓ ∣ r ℓ := fun ℓ => by
      by_cases hZ : ℓ ∈ Z
      · rw [haZ ℓ hZ]; exact one_dvd _
      · exact (Finset.mem_filter.mp hr).2 ℓ hZ
    have har' : ∀ ℓ : Fin K, a ℓ ∣ r ℓ / Nat.gcd (r ℓ) q := fun ℓ => by
      have hmul : r ℓ / Nat.gcd (r ℓ) q * Nat.gcd (r ℓ) q = r ℓ := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      have ha_dvd : a ℓ ∣ r ℓ / Nat.gcd (r ℓ) q * Nat.gcd (r ℓ) q := hmul.symm ▸ har ℓ
      exact ((ha_cop ℓ).coprime_dvd_right (Nat.gcd_dvd_right _ _)).dvd_of_dvd_mul_right ha_dvd
    have hset : (TZPS.TupleBox K R W).filter (fun d => (∀ k ∈ Z, d k = 1) ∧ (∀ ℓ, Nat.Coprime (d ℓ) q) ∧ ∀ ℓ : Fin K, a ℓ ∣ d ℓ ∧ d ℓ ∣ r ℓ) =
        Fintype.piFinset (fun ℓ : Fin K => if ℓ ∉ Z then (r ℓ / Nat.gcd (r ℓ) q).divisors.filter (fun x => a ℓ ∣ x) else {1}) := by
      ext d; simp only [Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨_, hdZ, hdcop, hdiv⟩ ℓ
        by_cases hZ : ℓ ∈ Z
        · simp [hZ, hdZ ℓ hZ]
        · rw [if_pos hZ, Finset.mem_filter, Nat.mem_divisors]
          have hmul : r ℓ / Nat.gcd (r ℓ) q * Nat.gcd (r ℓ) q = r ℓ := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
          have hxdvd : d ℓ ∣ r ℓ / Nat.gcd (r ℓ) q :=
            ((hdcop ℓ).coprime_dvd_right (Nat.gcd_dvd_right _ _)).dvd_of_dvd_mul_right (hmul.symm ▸ (hdiv ℓ).2)
          have hr'_ne : r ℓ / Nat.gcd (r ℓ) q ≠ 0 := by
            intro h0; rw [h0, zero_mul] at hmul; exact (hr' ℓ).2.2.1.ne_zero hmul.symm
          exact ⟨⟨hxdvd, hr'_ne⟩, (hdiv ℓ).1⟩
      · intro h
        have hdZ : ∀ k ∈ Z, d k = 1 := fun k hk => by have h1 := h k; simp [hk] at h1; exact h1
        have hdiv : ∀ ℓ : Fin K, a ℓ ∣ d ℓ ∧ d ℓ ∣ r ℓ := fun ℓ => by
          have h1 := h ℓ
          by_cases hZ : ℓ ∈ Z
          · simp [hZ] at h1; rw [h1, haZ ℓ hZ]; exact ⟨dvd_refl 1, one_dvd _⟩
          · rw [if_pos hZ, Finset.mem_filter, Nat.mem_divisors] at h1
            exact ⟨h1.2, h1.1.1.trans ⟨Nat.gcd (r ℓ) q, (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm⟩⟩
        have hdcop : ∀ ℓ : Fin K, Nat.Coprime (d ℓ) q := fun ℓ => by
          by_cases hZ : ℓ ∈ Z
          · rw [hdZ ℓ hZ]; exact Nat.coprime_one_left _
          · have h1 := h ℓ; rw [if_pos hZ, Finset.mem_filter, Nat.mem_divisors] at h1
            exact (coprime_div_gcd_of_squarefree (hr' ℓ).2.2.1).coprime_dvd_left h1.1.1
        have hd_sq : d ∈ TZPS.SqfTupleBox K R W := TZPS.mem_SqfTupleBox_iff.mpr fun ℓ =>
          ⟨Nat.pos_of_dvd_of_pos (hdiv ℓ).2 (hr' ℓ).1, (Nat.le_of_dvd (hr' ℓ).1 (hdiv ℓ).2).trans (hr' ℓ).2.1,
            TZPS.squarefree_of_dvd (hr' ℓ).2.2.1 (hdiv ℓ).2, (hr' ℓ).2.2.2.coprime_dvd_left (hdiv ℓ).2⟩
        have hprod_dvd : (∏ ℓ : Fin K, d ℓ) ∣ ∏ ℓ : Fin K, r ℓ := Finset.prod_dvd_prod_of_dvd d r fun ℓ _ => (hdiv ℓ).2
        have hr_pos : 0 < ∏ ℓ : Fin K, r ℓ := Finset.prod_pos fun ℓ _ => (hr' ℓ).1
        exact ⟨Finset.mem_filter.mpr ⟨hd_sq, TZPS.squarefree_of_dvd (Finset.mem_filter.mp hr_tb).2.1 hprod_dvd,
          (Nat.le_of_dvd hr_pos hprod_dvd).trans (Finset.mem_filter.mp hr_tb).2.2⟩, hdZ, hdcop, hdiv⟩
    rw [hset, ← Finset.prod_univ_sum
      (t := fun ℓ : Fin K => if ℓ ∉ Z then (r ℓ / Nat.gcd (r ℓ) q).divisors.filter (fun x => a ℓ ∣ x) else {1})
      (f := fun (_ : Fin K) (x : ℕ) => (ArithmeticFunction.moebius x : ℝ) * (x : ℝ) / (x.totient : ℝ))]
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    by_cases hZ : ℓ ∈ Z
    · simp [hZ]
    · rw [if_pos hZ, if_pos hZ]
      have hsq' : Squarefree (r ℓ / Nat.gcd (r ℓ) q) :=
        TZPS.squarefree_of_dvd (hr' ℓ).2.2.1 ⟨Nat.gcd (r ℓ) q, (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm⟩
      exact TZPS.sum_divisors_moebius_mul_div_totient hsq' (har' ℓ)
  rw [Finset.sum_congr rfl fun r hr => by rw [hinner r hr], Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' := TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
  have har : ∀ ℓ : Fin K, a ℓ ∣ r ℓ := fun ℓ => by
    by_cases hZ : ℓ ∈ Z; rw [haZ ℓ hZ]; exact one_dvd _; exact (Finset.mem_filter.mp hr).2 ℓ hZ
  have hfactor : ∀ ℓ : Fin K,
      ((ArithmeticFunction.moebius (a ℓ) : ℝ) * (TZPS.totient2 (a ℓ) : ℝ)) *
        ((if ℓ ∉ Z then (ArithmeticFunction.moebius (r ℓ / Nat.gcd (r ℓ) q) : ℝ) * (a ℓ : ℝ) / ((r ℓ / Nat.gcd (r ℓ) q).totient : ℝ) else 1) /
          (if ℓ ∉ Z then ((r ℓ).totient : ℝ) else 1)) =
      ((a ℓ : ℝ) * (TZPS.totient2 (a ℓ) : ℝ) / ((a ℓ).totient : ℝ) ^ 2) *
        (if ℓ ∉ Z then (ArithmeticFunction.moebius (r ℓ / (a ℓ * Nat.gcd (r ℓ) q)) : ℝ) /
          (((r ℓ / (a ℓ * Nat.gcd (r ℓ) q)).totient : ℝ) ^ 2 * ((Nat.gcd (r ℓ) q).totient : ℝ)) else 1) := fun ℓ => by
    by_cases hZ : ℓ ∈ Z
    · simp [hZ, haZ ℓ hZ, TZPS.totient2_one]
    · rw [if_pos hZ, if_pos hZ, if_pos hZ]
      set b := Nat.gcd (r ℓ) q
      set r' := r ℓ / b
      have hb_dvd : b ∣ r ℓ := Nat.gcd_dvd_left _ _
      have hcop_rb : Nat.Coprime r' b := (TZPS.coprime_div_of_squarefree (hr' ℓ).2.2.1 hb_dvd).symm
      have har' : a ℓ ∣ r' := ((ha_cop ℓ).coprime_dvd_right (Nat.gcd_dvd_right _ _)).dvd_of_dvd_mul_right
        ((Nat.div_mul_cancel hb_dvd).symm ▸ har ℓ)
      have hsq_r' : Squarefree r' := TZPS.squarefree_of_dvd (hr' ℓ).2.2.1 ⟨b, (Nat.div_mul_cancel hb_dvd).symm⟩
      have hcop_ac : Nat.Coprime (a ℓ) (r' / a ℓ) := TZPS.coprime_div_of_squarefree hsq_r' har'
      have hc_eq : r' / a ℓ = r ℓ / (a ℓ * b) := by dsimp only [r']; rw [Nat.div_div_eq_div_mul, mul_comm b (a ℓ)]
      have hmu_r' : (ArithmeticFunction.moebius r' : ℝ) =
          (ArithmeticFunction.moebius (a ℓ) : ℝ) * (ArithmeticFunction.moebius (r ℓ / (a ℓ * b)) : ℝ) := by
        rw [← hc_eq]; conv_lhs => rw [← Nat.mul_div_cancel' har']
        exact_mod_cast TZPS.moebius_mul_coprime hcop_ac
      have htot_r' : (r'.totient : ℝ) = ((a ℓ).totient : ℝ) * ((r ℓ / (a ℓ * b)).totient : ℝ) := by
        rw [← hc_eq]; conv_lhs => rw [← Nat.mul_div_cancel' har']
        exact_mod_cast Nat.totient_mul hcop_ac
      have htot_r : ((r ℓ).totient : ℝ) = (r'.totient : ℝ) * (b.totient : ℝ) := by
        conv_lhs => rw [← Nat.div_mul_cancel hb_dvd]
        exact_mod_cast Nat.totient_mul hcop_rb
      have hmu_sq : (ArithmeticFunction.moebius (a ℓ) : ℝ) ^ 2 = 1 := TZPS.moebius_sq_of_squarefree (ha' ℓ).2.2.1
      rw [htot_r, hmu_r', htot_r']
      have h1 : (ArithmeticFunction.moebius (a ℓ) : ℝ) * (TZPS.totient2 (a ℓ) : ℝ) *
          ((ArithmeticFunction.moebius (a ℓ) : ℝ) * (ArithmeticFunction.moebius (r ℓ / (a ℓ * b)) : ℝ) * (a ℓ : ℝ) /
            (((a ℓ).totient : ℝ) * ((r ℓ / (a ℓ * b)).totient : ℝ)) /
            (((a ℓ).totient : ℝ) * ((r ℓ / (a ℓ * b)).totient : ℝ) * (b.totient : ℝ))) =
          ((ArithmeticFunction.moebius (a ℓ) : ℝ) ^ 2) *
            (((a ℓ : ℝ) * (TZPS.totient2 (a ℓ) : ℝ) / ((a ℓ).totient : ℝ) ^ 2) *
              ((ArithmeticFunction.moebius (r ℓ / (a ℓ * b)) : ℝ) /
                (((r ℓ / (a ℓ * b)).totient : ℝ) ^ 2 * (b.totient : ℝ)))) := by ring
      rw [h1, hmu_sq, one_mul]
  have hphi_split : (∏ ℓ : Fin K, ((r ℓ).totient : ℝ)) =
      (∏ k ∈ Z, ((r k).totient : ℝ)) * ∏ ℓ : Fin K, if ℓ ∉ Z then ((r ℓ).totient : ℝ) else 1 := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ℓ : Fin K => ℓ ∈ Z)]
    congr 1
    · refine Finset.prod_congr (by ext k; simp) fun _ _ => rfl
    · rw [← Finset.prod_filter]
  have hsdiff_eq : (∏ ℓ : Fin K, if ℓ ∉ Z then
        (ArithmeticFunction.moebius (r ℓ / (a ℓ * Nat.gcd (r ℓ) q)) : ℝ) /
          (((r ℓ / (a ℓ * Nat.gcd (r ℓ) q)).totient : ℝ) ^ 2 * ((Nat.gcd (r ℓ) q).totient : ℝ)) else 1) =
      ∏ ℓ ∈ Finset.univ \ Z,
        (ArithmeticFunction.moebius (r ℓ / (a ℓ * Nat.gcd (r ℓ) q)) : ℝ) /
          (((r ℓ / (a ℓ * Nat.gcd (r ℓ) q)).totient : ℝ) ^ 2 * ((Nat.gcd (r ℓ) q).totient : ℝ)) := by
    rw [← Finset.prod_filter]; refine Finset.prod_congr (by ext ℓ; simp) fun _ _ => rfl
  have hre1 : (∏ ℓ : Fin K, (ArithmeticFunction.moebius (a ℓ) : ℝ) * (TZPS.totient2 (a ℓ) : ℝ)) *
        ((y r / (∏ ℓ : Fin K, ((r ℓ).totient : ℝ))) *
          ∏ ℓ : Fin K, if ℓ ∉ Z then (ArithmeticFunction.moebius (r ℓ / Nat.gcd (r ℓ) q) : ℝ) * (a ℓ : ℝ) / ((r ℓ / Nat.gcd (r ℓ) q).totient : ℝ) else 1) =
      (∏ ℓ : Fin K, ((ArithmeticFunction.moebius (a ℓ) : ℝ) * (TZPS.totient2 (a ℓ) : ℝ)) *
        ((if ℓ ∉ Z then (ArithmeticFunction.moebius (r ℓ / Nat.gcd (r ℓ) q) : ℝ) * (a ℓ : ℝ) / ((r ℓ / Nat.gcd (r ℓ) q).totient : ℝ) else 1) /
          (if ℓ ∉ Z then ((r ℓ).totient : ℝ) else 1))) * (y r / (∏ k ∈ Z, ((r k).totient : ℝ))) := by
    conv_rhs => rw [Finset.prod_mul_distrib, Finset.prod_div_distrib]
    rw [hphi_split]; ring
  rw [hre1, Finset.prod_congr rfl fun ℓ _ => hfactor ℓ, Finset.prod_mul_distrib, hsdiff_eq]; ring

private lemma mul_totient2_div_sq_Wz_bounds {zStar Wbad a : ℕ} (hWb : 1 ≤ Wbad) (hz : 4 ≤ zStar)
    (hsq : Squarefree a) (hcop : Nat.Coprime a (Wz zStar Wbad)) :
    1 - 2 / (zStar : ℝ) ≤ (a : ℝ) * (TZPS.totient2 a : ℝ) / ((a.totient : ℝ) ^ 2) ∧
    (a : ℝ) * (TZPS.totient2 a : ℝ) / ((a.totient : ℝ) ^ 2) ≤ 1 := by
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero hsq.ne_zero
  have ha_eq : (a : ℝ) = ∏ p ∈ a.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  have htot : (a.totient : ℝ) = ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) := by
    rw [TZPS.totient_eq_prod_primeFactors hsq hsq.ne_zero, Nat.cast_prod]
    exact Finset.prod_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  have htot2 : (TZPS.totient2 a : ℝ) = ∏ p ∈ a.primeFactors, ((p : ℝ) - 2) := by
    unfold TZPS.totient2; rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).two_le, Nat.cast_two]
  have hprod_eq : (a : ℝ) * (TZPS.totient2 a : ℝ) / ((a.totient : ℝ) ^ 2) =
      ∏ p ∈ a.primeFactors, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
    rw [ha_eq, htot, htot2, ← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    field_simp [hpos.ne']; ring
  rw [hprod_eq]
  have hfac : ∀ p ∈ a.primeFactors, 0 ≤ 1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ∧ 1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 := fun p hp => by
    have hp_gt : zStar < p := prime_gt_zStar_of_coprime_Wz hWb hcop hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have hge1 : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hle1 : (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hge1
    exact ⟨by linarith, by linarith [show (0 : ℝ) ≤ (1 : ℝ) / ((p : ℝ) - 1) ^ 2 by positivity]⟩
  constructor
  · have hweier : ∀ s : Finset ℕ, (∀ p ∈ s, 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ∧ (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1) →
        1 - ∑ p ∈ s, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ ∏ p ∈ s, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert p s hp ih =>
        intro hs
        rw [Finset.sum_insert hp, Finset.prod_insert hp]
        have hp_b := hs p (Finset.mem_insert_self p s)
        have hih := ih fun q hq => hs q (Finset.mem_insert_of_mem hq)
        have hmul := mul_le_mul_of_nonneg_left hih (by linarith : 0 ≤ 1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2)
        have hsum_nn : 0 ≤ ∑ q ∈ s, (1 : ℝ) / ((q : ℝ) - 1) ^ 2 := Finset.sum_nonneg fun q hq => (hs q (Finset.mem_insert_of_mem hq)).1
        nlinarith only [hmul, hp_b.1, hsum_nn]
    have h1 := hweier a.primeFactors fun p hp => ⟨by positivity, by linarith [(hfac p hp).1]⟩
    have hsub : a.primeFactors ⊆ (Finset.Ioc zStar a).filter Nat.Prime := fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨prime_gt_zStar_of_coprime_Wz hWb hcop hp,
        Nat.le_of_dvd ha1 (Nat.dvd_of_mem_primeFactors hp)⟩, Nat.prime_of_mem_primeFactors hp⟩
    have h2 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (TZPS.sum_inv_prime_sub_one_sq_le zStar a hz)
    linarith
  · calc ∏ p ∈ a.primeFactors, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2)
        ≤ ∏ _p ∈ a.primeFactors, (1 : ℝ) := TZPS.prod_le_prod_nonneg (fun p hp => (hfac p hp).1) (fun p hp => (hfac p hp).2)
      _ = 1 := by simp

private lemma one_sub_pow_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - x)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg x)]

/-- Tight bounds on `zGen R (Wz zStar Wbad) Z 1 y a` vs `YGen R (Wz zStar Wbad) Z y a`. -/
lemma zGen_one_bounds {K R zStar Wbad : ℕ}
    (hWb : 1 ≤ Wbad) (hR : 1 ≤ R) (hz : 10 ^ 10 * (K * K + 1) ≤ zStar)
    (Z : Finset (Fin K)) (y : (Fin K → ℕ) → ℝ)
    (hy_supp : ∀ r, r ∉ TZPS.TupleBox K R (Wz zStar Wbad) → y r = 0)
    (hy_nn : ∀ r, 0 ≤ y r)
    (hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r)
    {a : Fin K → ℕ} (ha_box : a ∈ TZPS.TupleBox K R (Wz zStar Wbad))
    (haZ : ∀ k ∈ Z, a k = 1) :
    (1 - 1 / (10 ^ 8 : ℝ)) * YGen R (Wz zStar Wbad) Z y a ≤ zGen R (Wz zStar Wbad) Z 1 y a ∧
    zGen R (Wz zStar Wbad) Z 1 y a ≤ (1 + 1 / (10 ^ 8 : ℝ)) * YGen R (Wz zStar Wbad) Z y a := by
  set W := Wz zStar Wbad
  have hz10 : 10 ≤ zStar := by omega
  have hz4 : 4 ≤ zStar := by omega
  have hz_pos : (0 : ℝ) < (zStar : ℝ) := by exact_mod_cast (show 0 < zStar by omega)
  have ha' := TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp ha_box).1
  rw [zGen_exact Z y hy_supp ha_box haZ (fun _ => Nat.coprime_one_right _)]
  -- Bound prefactor `P ∈ [1 - 2*K/zStar, 1]`
  set P := ∏ ℓ : Fin K, ((a ℓ : ℝ) * (TZPS.totient2 (a ℓ) : ℝ) / ((a ℓ).totient : ℝ) ^ 2)
  have hP_lo : 1 - (K : ℝ) * (2 / (zStar : ℝ)) ≤ P := by
    have h1 : (1 - 2 / (zStar : ℝ)) ^ K ≤ P := by
      rw [← Fintype.card_fin K, ← Finset.card_univ, ← Finset.prod_const]
      refine TZPS.prod_le_prod_nonneg (fun _ _ => by
        have hz4R : (4 : ℝ) ≤ (zStar : ℝ) := by exact_mod_cast hz4
        rw [sub_nonneg, div_le_one hz_pos]; linarith) fun ℓ _ =>
        (mul_totient2_div_sq_Wz_bounds hWb hz4 (ha' ℓ).2.2.1 (ha' ℓ).2.2.2).1
    have h2 : 1 - (K : ℝ) * (2 / (zStar : ℝ)) ≤ (1 - 2 / (zStar : ℝ)) ^ K :=
      one_sub_pow_ge (by positivity) (by rw [div_le_one hz_pos]; exact_mod_cast (show 2 ≤ zStar by omega)) K
    exact h2.trans h1
  have hP_hi : P ≤ 1 := by
    calc P ≤ ∏ _ℓ : Fin K, (1 : ℝ) := TZPS.prod_le_prod_nonneg (fun ℓ _ => by positivity)
          fun ℓ _ => (mul_totient2_div_sq_Wz_bounds hWb hz4 (ha' ℓ).2.2.1 (ha' ℓ).2.2.2).2
      _ = 1 := by simp
  have hP_nn : 0 ≤ P := Finset.prod_nonneg fun _ _ => by positivity
  -- Split inner sum over `r` into `r_eq : ∀ ℓ ∉ Z, r ℓ = a ℓ` (= YGen) and tail (`∃ ℓ ∉ Z, r ℓ ≠ a ℓ`)
  set Rset := (TZPS.TupleBox K R W).filter (fun r => ∀ ℓ : Fin K, ℓ ∉ Z → a ℓ ∣ r ℓ)
  let term : (Fin K → ℕ) → ℝ := fun r =>
    (∏ ℓ ∈ Finset.univ \ Z, (ArithmeticFunction.moebius (r ℓ / a ℓ) : ℝ) / (((r ℓ / a ℓ).totient : ℝ) ^ 2)) *
      (y r / (∏ k ∈ Z, ((r k).totient : ℝ)))
  have hsum_rew : (∑ r ∈ Rset,
        (∏ ℓ ∈ Finset.univ \ Z,
          (ArithmeticFunction.moebius (r ℓ / (a ℓ * Nat.gcd (r ℓ) 1)) : ℝ) /
            (((r ℓ / (a ℓ * Nat.gcd (r ℓ) 1)).totient : ℝ) ^ 2 * ((Nat.gcd (r ℓ) 1).totient : ℝ))) *
          (y r / (∏ k ∈ Z, ((r k).totient : ℝ)))) = ∑ r ∈ Rset, term r :=
    Finset.sum_congr rfl fun r _ => by simp [term]
  rw [hsum_rew]
  have hdiag : (∑ r ∈ Rset.filter (fun r => ∀ ℓ : Fin K, ℓ ∉ Z → r ℓ = a ℓ), term r) = YGen R W Z y a := by
    have hpt : ∀ r ∈ Rset.filter (fun r => ∀ ℓ : Fin K, ℓ ∉ Z → r ℓ = a ℓ),
        term r = y r / (∏ k ∈ Z, ((r k).totient : ℝ)) := fun r hr => by
      have heq := (Finset.mem_filter.mp hr).2
      dsimp only [term]
      have hp1 : (∏ ℓ ∈ Finset.univ \ Z, (ArithmeticFunction.moebius (r ℓ / a ℓ) : ℝ) / (((r ℓ / a ℓ).totient : ℝ) ^ 2)) = 1 :=
        Finset.prod_eq_one fun ℓ hℓ => by
          have hni : ℓ ∉ Z := (Finset.mem_sdiff.mp hℓ).2
          rw [heq ℓ hni, Nat.div_self (ha' ℓ).1]; simp
      rw [hp1, one_mul]
    rw [Finset.sum_congr rfl hpt]
    unfold YGen
    let emb : (Z → ℕ) → (Fin K → ℕ) := fun rZ ℓ => if h : ℓ ∈ Z then rZ ⟨ℓ, h⟩ else a ℓ
    have hbij : Rset.filter (fun r => ∀ ℓ : Fin K, ℓ ∉ Z → r ℓ = a ℓ) =
        ((Fintype.piFinset (fun _ : Z => TZPS.CoordSqf R W)).filter (fun rZ => emb rZ ∈ TZPS.TupleBox K R W)).image emb := by
      ext r; simp only [Finset.mem_filter, Finset.mem_image, Rset]
      constructor
      · rintro ⟨⟨hr_tb, _⟩, heq⟩
        have hr_sq := (Finset.mem_filter.mp hr_tb).1
        refine ⟨fun k => r k.1, ⟨Fintype.mem_piFinset.mpr fun k => Fintype.mem_piFinset.mp hr_sq k.1, ?_⟩, ?_⟩
        · have hre : emb (fun k => r k.1) = r := by
            funext ℓ; dsimp only [emb]; split_ifs with h; rfl; exact (heq ℓ h).symm
          rwa [hre]
        · funext ℓ; dsimp only [emb]; split_ifs with h; rfl; exact (heq ℓ h).symm
      · rintro ⟨rZ, ⟨_, htb⟩, rfl⟩
        refine ⟨⟨htb, fun ℓ hni => by dsimp only [emb]; rw [dif_neg hni]⟩,
          fun ℓ hni => by dsimp only [emb]; rw [dif_neg hni]⟩
    have hinj : Set.InjOn emb ((Fintype.piFinset (fun _ : Z => TZPS.CoordSqf R W)).filter (fun rZ => emb rZ ∈ TZPS.TupleBox K R W) : Set (Z → ℕ)) := by
      intro r1 _ r2 _ heq; funext ⟨k, hk⟩
      have h := congrFun heq k; dsimp only [emb] at h; rwa [dif_pos hk, dif_pos hk] at h
    rw [hbij, Finset.sum_image hinj]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun rZ _ hnr => ?_).trans ?_
    · have hnt : emb rZ ∉ TZPS.TupleBox K R W := fun ht => hnr (Finset.mem_filter.mpr ⟨‹_›, ht⟩)
      rw [hy_supp (emb rZ) hnt, zero_div]
    · refine Finset.sum_congr rfl fun rZ _ => ?_
      congr 1; rw [← Finset.prod_coe_sort Z (fun k => ((emb rZ k).totient : ℝ))]
      exact Finset.prod_congr rfl fun ⟨k, hk⟩ _ => by dsimp only [emb]; rw [dif_pos hk]
  -- Bound tail `r ∈ Rset` with `∃ ℓ ∉ Z, r ℓ ≠ a ℓ` by `(16 K / zStar) * YGen`
  set CBox := Fintype.piFinset (fun ℓ : Fin K => if ℓ ∉ Z then TZPS.CoordSqf R W else {1})
  set oneC : Fin K → ℕ := fun _ => 1
  have honeC : oneC ∈ CBox := by
    rw [Fintype.mem_piFinset]; intro ℓ; dsimp only [oneC]; by_cases hZ : ℓ ∈ Z
    · simp [hZ]
    · simp only [hZ, not_false_eq_true, ↓reduceIte]
      exact TZPS.mem_CoordSqf_iff.mpr ⟨le_rfl, hR, squarefree_one, Nat.coprime_one_left W⟩
  have htail : |∑ r ∈ Rset.filter (fun r => ¬ ∀ ℓ : Fin K, ℓ ∉ Z → r ℓ = a ℓ), term r| ≤
      (16 * (K : ℝ) / (zStar : ℝ)) * YGen R W Z y a := by
    let mapRC : (Fin K → ℕ) → (Z → ℕ) × (Fin K → ℕ) :=
      fun r => (fun k => r k.1, fun ℓ => if ℓ ∉ Z then r ℓ / a ℓ else 1)
    have hsub : (Rset.filter (fun r => ¬ ∀ ℓ : Fin K, ℓ ∉ Z → r ℓ = a ℓ)).image mapRC ⊆
        (Fintype.piFinset (fun _ : Z => TZPS.CoordSqf R W)) ×ˢ (CBox.erase oneC) := by
      intro x hx; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hrR, hneq⟩ := Finset.mem_filter.mp hr
      obtain ⟨hr_tb, har⟩ := Finset.mem_filter.mp hrR
      have hr_sq := (Finset.mem_filter.mp hr_tb).1
      have hr' := TZPS.mem_SqfTupleBox_iff.mp hr_sq
      refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun k => Fintype.mem_piFinset.mp hr_sq k.1,
        Finset.mem_erase.mpr ⟨?_, Fintype.mem_piFinset.mpr fun ℓ => ?_⟩⟩
      · intro heq; apply hneq; intro ℓ hni
        have h1 := congrFun heq ℓ; simp only [mapRC, hni, not_false_eq_true, ↓reduceIte, oneC] at h1
        have h2 := Nat.mul_div_cancel' (har ℓ hni); rw [h1, mul_one] at h2; exact h2.symm
      · dsimp only [mapRC]; by_cases hZ : ℓ ∈ Z
        · simp [hZ]
        · simp only [hZ, not_false_eq_true, ↓reduceIte]
          have hdvd : r ℓ / a ℓ ∣ r ℓ := ⟨a ℓ, by rw [mul_comm, Nat.mul_div_cancel' (har ℓ hZ)]⟩
          exact TZPS.mem_CoordSqf_iff.mpr ⟨Nat.div_pos (Nat.le_of_dvd (hr' ℓ).1 (har ℓ hZ)) (ha' ℓ).1,
            (Nat.div_le_self _ _).trans (hr' ℓ).2.1, TZPS.squarefree_of_dvd (hr' ℓ).2.2.1 hdvd, (hr' ℓ).2.2.2.coprime_dvd_left hdvd⟩
    have hinj : Set.InjOn mapRC (Rset.filter (fun r => ¬ ∀ ℓ : Fin K, ℓ ∉ Z → r ℓ = a ℓ) : Set (Fin K → ℕ)) := by
      intro r1 hr1 r2 hr2 heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr1)).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr2)).1).2
      funext ℓ
      by_cases hZ : ℓ ∈ Z
      · exact congrFun (congrArg Prod.fst heq) ⟨ℓ, hZ⟩
      · have hc := congrFun (congrArg Prod.snd heq) ℓ
        simp only [mapRC, hZ, not_false_eq_true, ↓reduceIte] at hc
        rw [← Nat.mul_div_cancel' (h1 ℓ hZ), ← Nat.mul_div_cancel' (h2 ℓ hZ), hc]
    have hpt_le : ∀ r ∈ Rset.filter (fun r => ¬ ∀ ℓ : Fin K, ℓ ∉ Z → r ℓ = a ℓ),
        |term r| ≤ (y (fun ℓ => if h : ℓ ∈ Z then r ℓ else a ℓ) / (∏ k : Z, ((r k.1).totient : ℝ))) *
          ∏ ℓ : Fin K, (1 : ℝ) / (((mapRC r).2 ℓ).totient : ℝ) ^ 2 := fun r hr => by
      obtain ⟨hrR, _⟩ := Finset.mem_filter.mp hr
      obtain ⟨hr_tb, har⟩ := Finset.mem_filter.mp hrR
      have hr' := TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hr_tb).1
      dsimp only [term]
      rw [abs_mul, Finset.abs_prod, abs_div, abs_of_nonneg (hy_nn r),
          abs_of_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _), mul_comm]
      have hy_le : y r ≤ y (fun ℓ => if h : ℓ ∈ Z then r ℓ else a ℓ) := by
        have hre : r = fun ℓ => (if h : ℓ ∈ Z then r ℓ else a ℓ) * (if ℓ ∉ Z then r ℓ / a ℓ else 1) := by
          funext ℓ; by_cases hZ : ℓ ∈ Z
          · simp [hZ]
          · simp only [hZ, ↓reduceDIte, not_false_eq_true, ↓reduceIte]; exact (Nat.mul_div_cancel' (har ℓ hZ)).symm
        conv_lhs => rw [hre]
        exact hy_dec _ _ fun ℓ => by
          by_cases hZ : ℓ ∈ Z; simp [hZ]; rw [if_pos hZ]; exact Nat.div_pos (Nat.le_of_dvd (hr' ℓ).1 (har ℓ hZ)) (ha' ℓ).1
      have hprod_le : (∏ ℓ ∈ Finset.univ \ Z, |(ArithmeticFunction.moebius (r ℓ / a ℓ) : ℝ) / (((r ℓ / a ℓ).totient : ℝ) ^ 2)|) =
          ∏ ℓ : Fin K, (1 : ℝ) / (((mapRC r).2 ℓ).totient : ℝ) ^ 2 := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ℓ : Fin K => ℓ ∉ Z)]
        have h1 : (∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => ¬ ℓ ∉ Z), (1 : ℝ) / (((mapRC r).2 ℓ).totient : ℝ) ^ 2) = 1 :=
          Finset.prod_eq_one fun ℓ hℓ => by
            have hZ : ℓ ∈ Z := by simpa using (Finset.mem_filter.mp hℓ).2
            simp [mapRC, hZ]
        rw [h1, mul_one]
        refine Finset.prod_congr (by ext ℓ; simp) fun ℓ hℓ => ?_
        have hni : ℓ ∉ Z := (Finset.mem_filter.mp hℓ).2
        have hsq_c : Squarefree (r ℓ / a ℓ) := TZPS.squarefree_of_dvd (hr' ℓ).2.2.1 ⟨a ℓ, by rw [mul_comm, Nat.mul_div_cancel' (har ℓ hni)]⟩
        simp only [mapRC, hni, not_false_eq_true, ↓reduceIte]
        rw [abs_div, abs_moebius_sqf hsq_c, abs_of_nonneg (sq_nonneg _)]
      rw [hprod_le, ← Finset.prod_coe_sort Z (fun k => ((r k).totient : ℝ))]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hy_le (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))
        (Finset.prod_nonneg fun _ _ => by positivity)
    have hsum1 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt_le)
    have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun x : (Z → ℕ) × (Fin K → ℕ) =>
        (y (fun ℓ => if h : ℓ ∈ Z then x.1 ⟨ℓ, h⟩ else a ℓ) / (∏ k : Z, ((x.1 k).totient : ℝ))) *
          ∏ ℓ : Fin K, (1 : ℝ) / ((x.2 ℓ).totient : ℝ) ^ 2)
      fun _ _ _ => mul_nonneg (div_nonneg (hy_nn _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))
        (Finset.prod_nonneg fun _ _ => by positivity)
    rw [Finset.sum_image hinj] at hsum2
    have hsum_eq : (∑ r ∈ Rset.filter (fun r => ¬ ∀ ℓ : Fin K, ℓ ∉ Z → r ℓ = a ℓ),
          (y (fun ℓ => if h : ℓ ∈ Z then r ℓ else a ℓ) / (∏ k : Z, ((r k.1).totient : ℝ))) *
            ∏ ℓ : Fin K, (1 : ℝ) / (((mapRC r).2 ℓ).totient : ℝ) ^ 2) =
        ∑ r ∈ Rset.filter (fun r => ¬ ∀ ℓ : Fin K, ℓ ∉ Z → r ℓ = a ℓ),
          (y (fun ℓ => if h : ℓ ∈ Z then (mapRC r).1 ⟨ℓ, h⟩ else a ℓ) / (∏ k : Z, (((mapRC r).1 k).totient : ℝ))) *
            ∏ ℓ : Fin K, (1 : ℝ) / (((mapRC r).2 ℓ).totient : ℝ) ^ 2 := rfl
    rw [hsum_eq] at hsum1
    rw [Finset.sum_product] at hsum2
    simp_rw [← Finset.mul_sum] at hsum2; rw [← Finset.sum_mul] at hsum2
    change _ ≤ YGen R W Z y a * ∑ c ∈ CBox.erase oneC, ∏ ℓ : Fin K, (1 : ℝ) / ((c ℓ).totient : ℝ) ^ 2 at hsum2
    have hC_tail : (∑ c ∈ CBox.erase oneC, ∏ ℓ : Fin K, (1 : ℝ) / ((c ℓ).totient : ℝ) ^ 2) ≤ 16 * (K : ℝ) / (zStar : ℝ) := by
      have hrew : (∑ c ∈ CBox.erase oneC, ∏ ℓ : Fin K, (1 : ℝ) / ((c ℓ).totient : ℝ) ^ 2) =
          (∏ ℓ : Fin K, ∑ x ∈ (if ℓ ∉ Z then TZPS.CoordSqf R W else {1}), (1 : ℝ) / (x.totient : ℝ) ^ 2) - 1 := by
        have hadd := Finset.add_sum_erase CBox (fun c => ∏ ℓ : Fin K, (1 : ℝ) / ((c ℓ).totient : ℝ) ^ 2) honeC
        have h1 : (∏ ℓ : Fin K, (1 : ℝ) / ((oneC ℓ).totient : ℝ) ^ 2) = 1 := by simp [oneC]
        rw [h1] at hadd
        have hpi : (∑ c ∈ CBox, ∏ ℓ : Fin K, (1 : ℝ) / ((c ℓ).totient : ℝ) ^ 2) =
            ∏ ℓ : Fin K, ∑ x ∈ (if ℓ ∉ Z then TZPS.CoordSqf R W else {1}), (1 : ℝ) / (x.totient : ℝ) ^ 2 :=
          (Finset.prod_univ_sum (t := fun ℓ : Fin K => if ℓ ∉ Z then TZPS.CoordSqf R W else {1})
            (f := fun (_ : Fin K) (x : ℕ) => (1 : ℝ) / (x.totient : ℝ) ^ 2)).symm
        linarith
      rw [hrew]
      have hcoord : (∑ x ∈ TZPS.CoordSqf R W, (1 : ℝ) / (x.totient : ℝ) ^ 2) ≤ Real.exp (8 / (zStar : ℝ)) := by
        have hsplit_c : TZPS.CoordSqf R W = insert 1 ((Finset.Icc 2 R).filter (fun d => Squarefree d ∧ Nat.Coprime d W)) := by
          ext x; simp only [TZPS.mem_CoordSqf_iff, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨h1, h2, hsq, hcop⟩; rcases eq_or_lt_of_le h1 with rfl | hgt
            · left; rfl
            · right; exact ⟨⟨by omega, h2⟩, hsq, hcop⟩
          · rintro (rfl | ⟨⟨h1, h2⟩, hsq, hcop⟩)
            · exact ⟨le_rfl, hR, squarefree_one, Nat.coprime_one_left W⟩
            · exact ⟨by omega, h2, hsq, hcop⟩
        rw [hsplit_c, Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega)]
        simp only [Nat.totient_one, Nat.cast_one, one_pow, div_one]
        linarith [sum_inv_totient_sq_gt1_Wz_le (zStar := zStar) (Wbad := Wbad) (R := R) hz10, Real.add_one_le_exp (8 / (zStar : ℝ))]
      have hprod_le : (∏ ℓ : Fin K, ∑ x ∈ (if ℓ ∉ Z then TZPS.CoordSqf R W else {1}), (1 : ℝ) / (x.totient : ℝ) ^ 2) ≤
          Real.exp ((K : ℝ) * (8 / (zStar : ℝ))) := by
        have h1 : (∏ ℓ : Fin K, ∑ x ∈ (if ℓ ∉ Z then TZPS.CoordSqf R W else {1}), (1 : ℝ) / (x.totient : ℝ) ^ 2) ≤
            ∏ _ℓ : Fin K, Real.exp (8 / (zStar : ℝ)) :=
          TZPS.prod_le_prod_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) fun ℓ _ => by
            by_cases hZ : ℓ ∈ Z
            · simp [hZ]; exact div_nonneg (by norm_num) (Nat.cast_nonneg zStar)
            · simp only [hZ, not_false_eq_true, ↓reduceIte]; exact hcoord
        refine h1.trans_eq ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
      have harg : (K : ℝ) * (8 / (zStar : ℝ)) ≤ 1 / 2 := by
        have hK_le : K ≤ K * K + 1 := by have := Nat.le_mul_self K; omega
        have hzR : (10 ^ 10 : ℝ) * (K : ℝ) ≤ (zStar : ℝ) := by exact_mod_cast (Nat.mul_le_mul_left (10 ^ 10) hK_le).trans hz
        rw [mul_div_assoc', div_le_div_iff₀ hz_pos (by norm_num)]; nlinarith only [hzR, Nat.cast_nonneg (α := ℝ) K]
      have hexp_le : Real.exp ((K : ℝ) * (8 / (zStar : ℝ))) - 1 ≤ 2 * ((K : ℝ) * (8 / (zStar : ℝ))) := by
        set u := (K : ℝ) * (8 / (zStar : ℝ))
        have h1 := Real.add_one_le_exp (-u)
        have hpos : 0 < 1 - u := by linarith
        have heinv : 1 - u ≤ (Real.exp u)⁻¹ := by rw [← Real.exp_neg]; linarith
        have hm := mul_le_mul_of_nonneg_left heinv (Real.exp_pos u).le
        rw [mul_inv_cancel₀ (Real.exp_pos u).ne'] at hm
        have he_ub : Real.exp u ≤ 1 / (1 - u) := (le_div_iff₀ hpos).mpr (by linarith)
        have h2 : 1 / (1 - u) - 1 ≤ 2 * u := by rw [sub_le_iff_le_add, div_le_iff₀ hpos]; nlinarith [show 0 ≤ u by positivity]
        linarith
      exact (sub_le_sub_right hprod_le 1).trans (hexp_le.trans_eq (by ring))
    exact (hsum1.trans hsum2).trans ((mul_le_mul_of_nonneg_left hC_tail (YGen_nonneg Z y hy_nn a)).trans_eq (mul_comm _ _))
  -- Combine prefactor `P` and `YGen + tail`
  have hsplit := Finset.sum_filter_add_sum_filter_not Rset (fun r => ∀ ℓ : Fin K, ℓ ∉ Z → r ℓ = a ℓ) term
  rw [← hsplit, hdiag]
  rw [abs_le] at htail
  have hY_nn : 0 ≤ YGen R W Z y a := YGen_nonneg Z y hy_nn a
  have hK_le : K ≤ K * K + 1 := by have := Nat.le_mul_self K; omega
  have hzR : (10 ^ 10 : ℝ) * (K : ℝ) ≤ (zStar : ℝ) := by exact_mod_cast (Nat.mul_le_mul_left (10 ^ 10) hK_le).trans hz
  have h16K : 16 * (K : ℝ) / (zStar : ℝ) ≤ 1 / (10 ^ 8 : ℝ) := by
    rw [div_le_div_iff₀ hz_pos (by norm_num)]; nlinarith only [hzR, Nat.cast_nonneg (α := ℝ) K]
  have h2K : (K : ℝ) * (2 / (zStar : ℝ)) ≤ 1 / (10 ^ 9 : ℝ) := by
    rw [mul_div_assoc', div_le_div_iff₀ hz_pos (by norm_num)]; nlinarith only [hzR, Nat.cast_nonneg (α := ℝ) K]
  have h16K_small : 16 * (K : ℝ) / (zStar : ℝ) ≤ 8 / (10 ^ 9 : ℝ) := by
    rw [div_le_div_iff₀ hz_pos (by norm_num)]; nlinarith only [hzR, Nat.cast_nonneg (α := ℝ) K]
  constructor
  · have hsum_lo : (1 - 8 / (10 ^ 9 : ℝ)) * YGen R W Z y a ≤
        YGen R W Z y a + ∑ r ∈ Rset.filter (fun r => ¬ ∀ ℓ : Fin K, ℓ ∉ Z → r ℓ = a ℓ), term r := by
      have hm := mul_le_mul_of_nonneg_right h16K_small hY_nn; linarith
    have hP_lo' : (1 - 1 / (10 ^ 9 : ℝ)) ≤ P := by linarith
    have hmul := mul_le_mul hP_lo' hsum_lo (by positivity) hP_nn
    have hc : (1 - 1 / (10 ^ 8 : ℝ)) ≤ (1 - 1 / (10 ^ 9 : ℝ)) * (1 - 8 / (10 ^ 9 : ℝ)) := by norm_num
    nlinarith only [hmul, hc, hY_nn]
  · have hsum_hi : YGen R W Z y a + ∑ r ∈ Rset.filter (fun r => ¬ ∀ ℓ : Fin K, ℓ ∉ Z → r ℓ = a ℓ), term r ≤
        (1 + 1 / (10 ^ 8 : ℝ)) * YGen R W Z y a := by
      have hm := mul_le_mul_of_nonneg_right h16K hY_nn; linarith
    have hmul := mul_le_mul hP_hi hsum_hi (by linarith [mul_le_mul_of_nonneg_right h16K_small hY_nn]) zero_le_one
    linarith

private lemma sum_divisors_inv_totient_prod_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    (∑ b ∈ (∏ p ∈ P, p).divisors, (1 : ℝ) / (b.totient : ℝ)) =
      ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
  have hQ_sqf : Squarefree (∏ p ∈ P, p) := by
    induction P using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
      refine ⟨Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes (hP a (Finset.mem_insert_self a s))
        (hP q (Finset.mem_insert_of_mem hq))).mpr (fun h => ha (h ▸ hq)),
        (hP a (Finset.mem_insert_self a s)).squarefree, ih fun q hq => hP q (Finset.mem_insert_of_mem hq)⟩
  have hQ_pos : 0 < ∏ p ∈ P, p := Finset.prod_pos fun p hp => (hP p hp).pos
  have hbij : (∏ p ∈ P, p).divisors = P.powerset.image (fun s => ∏ p ∈ s, p) := by
    ext b; simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨hbd, _⟩
      refine ⟨b.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree (TZPS.squarefree_of_dvd hQ_sqf hbd)⟩
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      obtain ⟨q, hq, hpq⟩ := (TZPS.prime_dvd_finset_prod_iff hpp P id).mp ((Nat.dvd_of_mem_primeFactors hp).trans hbd)
      exact ((Nat.prime_dvd_prime_iff_eq hpp (hP q hq)).mp hpq) ▸ hq
    · rintro ⟨s, hs, rfl⟩
      exact ⟨Finset.prod_dvd_prod_of_subset s P id hs, hQ_pos.ne'⟩
  have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) (P.powerset : Set (Finset ℕ)) := by
    intro s1 hs1 s2 hs2 heq
    have hpf : ∀ s ⊆ P, (∏ p ∈ s, p).primeFactors = s := fun s hs => by
      have hne0 : (∏ p ∈ s, p) ≠ 0 := (Finset.prod_pos fun p hp => (hP p (hs hp)).pos).ne'
      ext p; rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hpp, hpd, _⟩
        obtain ⟨q, hqs, hqp⟩ := (TZPS.prime_dvd_finset_prod_iff hpp _ _).mp hpd
        exact ((Nat.prime_dvd_prime_iff_eq hpp (hP q (hs hqs))).mp hqp) ▸ hqs
      · intro hp; exact ⟨hP p (hs hp), Finset.dvd_prod_of_mem id hp, hne0⟩
    dsimp only at heq
    rw [← hpf s1 (Finset.mem_powerset.mp (Finset.mem_coe.mp hs1)),
        ← hpf s2 (Finset.mem_powerset.mp (Finset.mem_coe.mp hs2)), heq]
  rw [hbij, Finset.sum_image hinj, TZPS.prod_one_add_eq_sum_powerset]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsP : s ⊆ P := Finset.mem_powerset.mp hs
  have hcop_s : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Nat.Coprime p q := fun p hp q hq hne =>
    (Nat.coprime_primes (hP p (hsP hp)) (hP q (hsP hq))).mpr hne
  rw [finset_totient_prod_of_pairwise_coprime s (fun p => p) hcop_s, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp := hP p (hsP hp)
  rw [Nat.totient_prime hpp, Nat.cast_sub hpp.one_le, Nat.cast_one, one_div]

private lemma exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    Real.exp u - 1 ≤ 2 * u := by
  have h1 := Real.add_one_le_exp (-u)
  have hpos : 0 < 1 - u := by linarith
  have heinv : 1 - u ≤ (Real.exp u)⁻¹ := by rw [← Real.exp_neg]; linarith
  have hm := mul_le_mul_of_nonneg_left heinv (Real.exp_pos u).le
  rw [mul_inv_cancel₀ (Real.exp_pos u).ne'] at hm
  have he_ub : Real.exp u ≤ 1 / (1 - u) := (le_div_iff₀ hpos).mpr (by linarith)
  have h2 : 1 / (1 - u) - 1 ≤ 2 * u := by rw [sub_le_iff_le_add, div_le_iff₀ hpos]; nlinarith
  linarith

/-- Uniform perturbation bound on `|zGen q - zGen 1|` for ANY `q ≥ 1`. -/
lemma zGen_diff_le {K R zStar Wbad q : ℕ}
    (hWb : 1 ≤ Wbad) (hR : 1 ≤ R) (hz : 10 ^ 10 * (K * K + 1) ≤ zStar)
    (hq : 1 ≤ q) (hPq : 100 * (K + 1) * (q.primeFactors.filter (fun p => zStar < p)).card ≤ zStar)
    (Z : Finset (Fin K)) (y : (Fin K → ℕ) → ℝ)
    (hy_supp : ∀ r, r ∉ TZPS.TupleBox K R (Wz zStar Wbad) → y r = 0)
    (hy_nn : ∀ r, 0 ≤ y r)
    (hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r)
    {a : Fin K → ℕ} (ha_box : a ∈ TZPS.TupleBox K R (Wz zStar Wbad))
    (haZ : ∀ k ∈ Z, a k = 1) (ha_cop : ∀ ℓ : Fin K, Nat.Coprime (a ℓ) q) :
    |zGen R (Wz zStar Wbad) Z q y a - zGen R (Wz zStar Wbad) Z 1 y a| ≤
      (32 * ((K + 1 : ℕ) : ℝ) * ((q.primeFactors.filter (fun p => zStar < p)).card : ℝ) / (zStar : ℝ)) *
        YGen R (Wz zStar Wbad) Z y a := by
  set W := Wz zStar Wbad
  set Pq := q.primeFactors.filter (fun p => zStar < p)
  set qBig := ∏ p ∈ Pq, p
  have hz10 : 10 ≤ zStar := by omega
  have hz4 : 4 ≤ zStar := by omega
  have hz_pos : (0 : ℝ) < (zStar : ℝ) := by exact_mod_cast (show 0 < zStar by omega)
  have hPq_pr : ∀ p ∈ Pq, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hqBig_pos : 0 < qBig := Finset.prod_pos fun p hp => (hPq_pr p hp).pos
  have ha' := TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp ha_box).1
  rw [zGen_exact Z y hy_supp ha_box haZ ha_cop, zGen_exact Z y hy_supp ha_box haZ (fun _ => Nat.coprime_one_right _)]
  set P := ∏ ℓ : Fin K, ((a ℓ : ℝ) * (TZPS.totient2 (a ℓ) : ℝ) / ((a ℓ).totient : ℝ) ^ 2)
  have hP_le1 : |P| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]
    calc P ≤ ∏ _ℓ : Fin K, (1 : ℝ) := TZPS.prod_le_prod_nonneg (fun _ _ => by positivity)
          fun ℓ _ => (mul_totient2_div_sq_Wz_bounds hWb hz4 (ha' ℓ).2.2.1 (ha' ℓ).2.2.2).2
      _ = 1 := by simp
  set Rset := (TZPS.TupleBox K R W).filter (fun r => ∀ ℓ : Fin K, ℓ ∉ Z → a ℓ ∣ r ℓ)
  let tq : (Fin K → ℕ) → ℝ := fun r =>
    (∏ ℓ ∈ Finset.univ \ Z,
      (ArithmeticFunction.moebius (r ℓ / (a ℓ * Nat.gcd (r ℓ) q)) : ℝ) /
        (((r ℓ / (a ℓ * Nat.gcd (r ℓ) q)).totient : ℝ) ^ 2 * ((Nat.gcd (r ℓ) q).totient : ℝ))) *
      (y r / (∏ k ∈ Z, ((r k).totient : ℝ)))
  let t1 : (Fin K → ℕ) → ℝ := fun r =>
    (∏ ℓ ∈ Finset.univ \ Z,
      (ArithmeticFunction.moebius (r ℓ / (a ℓ * Nat.gcd (r ℓ) 1)) : ℝ) /
        (((r ℓ / (a ℓ * Nat.gcd (r ℓ) 1)).totient : ℝ) ^ 2 * ((Nat.gcd (r ℓ) 1).totient : ℝ))) *
      (y r / (∏ k ∈ Z, ((r k).totient : ℝ)))
  rw [← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_right hP_le1 (abs_nonneg _)).trans ?_; rw [one_mul]
  -- Drop terms where `∀ ℓ ∉ Z, Nat.gcd (r ℓ) q = 1` (they cancel identically!)
  set Rbad := Rset.filter (fun r => ¬ ∀ ℓ : Fin K, ℓ ∉ Z → Nat.gcd (r ℓ) q = 1)
  have hdrop : (∑ r ∈ Rset, (tq r - t1 r)) = ∑ r ∈ Rbad, (tq r - t1 r) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnr => ?_
    have hall : ∀ ℓ : Fin K, ℓ ∉ Z → Nat.gcd (r ℓ) q = 1 := by
      by_contra hnot; exact hnr (Finset.mem_filter.mpr ⟨hr, hnot⟩)
    have heq : tq r = t1 r := by
      dsimp only [tq, t1]; congr 1
      refine Finset.prod_congr rfl fun ℓ hℓ => ?_
      rw [hall ℓ (Finset.mem_sdiff.mp hℓ).2, Nat.gcd_one_right]
    linarith
  rw [hdrop]
  -- Map `Rbad` injectively into `(Z → CoordSqf) × CBox × (BBox.erase oneB)`
  set CBox := Fintype.piFinset (fun ℓ : Fin K => if ℓ ∉ Z then TZPS.CoordSqf R W else {1})
  set BBox := Fintype.piFinset (fun ℓ : Fin K => if ℓ ∉ Z then qBig.divisors else {1})
  set oneB : Fin K → ℕ := fun _ => 1
  have honeB : oneB ∈ BBox := by
    rw [Fintype.mem_piFinset]; intro ℓ; dsimp only [oneB]; by_cases hZ : ℓ ∈ Z
    · simp [hZ]
    · simp only [hZ, not_false_eq_true, ↓reduceIte]
      exact Nat.one_mem_divisors.mpr hqBig_pos.ne'
  let mapRCB : (Fin K → ℕ) → (Z → ℕ) × (Fin K → ℕ) × (Fin K → ℕ) :=
    fun r => (fun k => r k.1,
      fun ℓ => if ℓ ∉ Z then r ℓ / (a ℓ * Nat.gcd (r ℓ) q) else 1,
      fun ℓ => if ℓ ∉ Z then Nat.gcd (r ℓ) q else 1)
  have hab_dvd : ∀ r ∈ Rset, ∀ ℓ : Fin K, ℓ ∉ Z → a ℓ * Nat.gcd (r ℓ) q ∣ r ℓ := fun r hr ℓ hni => by
    have har := (Finset.mem_filter.mp hr).2 ℓ hni
    exact ((ha_cop ℓ).coprime_dvd_right (Nat.gcd_dvd_right _ _)).mul_dvd_of_dvd_of_dvd har (Nat.gcd_dvd_left _ _)
  have hsub : Rbad.image mapRCB ⊆
      (Fintype.piFinset (fun _ : Z => TZPS.CoordSqf R W)) ×ˢ (CBox ×ˢ (BBox.erase oneB)) := by
    intro x hx; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hrR, hbad⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr_tb, har⟩ := Finset.mem_filter.mp hrR
    have hr_sq := (Finset.mem_filter.mp hr_tb).1
    have hr' := TZPS.mem_SqfTupleBox_iff.mp hr_sq
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun k => Fintype.mem_piFinset.mp hr_sq k.1,
      Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun ℓ => ?_, Finset.mem_erase.mpr ⟨?_, Fintype.mem_piFinset.mpr fun ℓ => ?_⟩⟩⟩
    · dsimp only [mapRCB]; by_cases hZ : ℓ ∈ Z
      · simp [hZ]
      · simp only [hZ, not_false_eq_true, ↓reduceIte]
        have hdvd_ab := hab_dvd r hrR ℓ hZ
        have hdvd_c : r ℓ / (a ℓ * Nat.gcd (r ℓ) q) ∣ r ℓ := ⟨a ℓ * Nat.gcd (r ℓ) q, by rw [mul_comm, Nat.mul_div_cancel' hdvd_ab]⟩
        have hab_pos : 0 < a ℓ * Nat.gcd (r ℓ) q := Nat.mul_pos (ha' ℓ).1 (Nat.gcd_pos_of_pos_left q (hr' ℓ).1)
        exact TZPS.mem_CoordSqf_iff.mpr ⟨Nat.div_pos (Nat.le_of_dvd (hr' ℓ).1 hdvd_ab) hab_pos,
          (Nat.div_le_self _ _).trans (hr' ℓ).2.1, TZPS.squarefree_of_dvd (hr' ℓ).2.2.1 hdvd_c, (hr' ℓ).2.2.2.coprime_dvd_left hdvd_c⟩
    · intro heq; apply hbad; intro ℓ hni
      have h1 := congrFun heq ℓ; simp only [mapRCB, hni, not_false_eq_true, ↓reduceIte, oneB] at h1; exact h1
    · dsimp only [mapRCB]; by_cases hZ : ℓ ∈ Z
      · simp [hZ]
      · simp only [hZ, not_false_eq_true, ↓reduceIte, Nat.mem_divisors]
        refine ⟨?_, hqBig_pos.ne'⟩
        have hb_sqf : Squarefree (Nat.gcd (r ℓ) q) := TZPS.squarefree_of_dvd (hr' ℓ).2.2.1 (Nat.gcd_dvd_left _ _)
        have hpf_sub : (Nat.gcd (r ℓ) q).primeFactors ⊆ Pq := fun p hp => by
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hpd := Nat.dvd_of_mem_primeFactors hp
          exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpd.trans (Nat.gcd_dvd_right _ _), by omega⟩,
            prime_gt_zStar_of_coprime_Wz hWb (hr' ℓ).2.2.2 (Nat.mem_primeFactors.mpr ⟨hpp, hpd.trans (Nat.gcd_dvd_left _ _), (hr' ℓ).2.2.1.ne_zero⟩)⟩
        rw [← Nat.prod_primeFactors_of_squarefree hb_sqf]
        exact Finset.prod_dvd_prod_of_subset _ _ id hpf_sub
  have hinj : Set.InjOn mapRCB (Rbad : Set (Fin K → ℕ)) := by
    intro r1 hr1 r2 hr2 heq
    have h1R := (Finset.mem_filter.mp (Finset.mem_coe.mp hr1)).1
    have h2R := (Finset.mem_filter.mp (Finset.mem_coe.mp hr2)).1
    funext ℓ
    by_cases hZ : ℓ ∈ Z
    · exact congrFun (congrArg Prod.fst heq) ⟨ℓ, hZ⟩
    · have hc := congrFun (congrArg (fun x => x.2.1) heq) ℓ
      have hb := congrFun (congrArg (fun x => x.2.2) heq) ℓ
      simp only [mapRCB, hZ, not_false_eq_true, ↓reduceIte] at hc hb
      rw [← Nat.mul_div_cancel' (hab_dvd r1 h1R ℓ hZ), ← Nat.mul_div_cancel' (hab_dvd r2 h2R ℓ hZ), hc, hb]
  have hpt_le : ∀ r ∈ Rbad, |tq r - t1 r| ≤
      2 * ((y (fun ℓ => if h : ℓ ∈ Z then r ℓ else a ℓ) / (∏ k : Z, ((r k.1).totient : ℝ))) *
        ((∏ ℓ : Fin K, (1 : ℝ) / (((mapRCB r).2.1 ℓ).totient : ℝ) ^ 2) *
          (∏ ℓ : Fin K, (1 : ℝ) / (((mapRCB r).2.2 ℓ).totient : ℝ)))) := fun r hr => by
    have hrR := (Finset.mem_filter.mp hr).1
    have hr' := TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hrR).1).1
    have har := (Finset.mem_filter.mp hrR).2
    have hy_le : y r ≤ y (fun ℓ => if h : ℓ ∈ Z then r ℓ else a ℓ) := by
      have hre : r = fun ℓ => (if h : ℓ ∈ Z then r ℓ else a ℓ) * (if ℓ ∉ Z then r ℓ / a ℓ else 1) := by
        funext ℓ; by_cases hZ : ℓ ∈ Z
        · simp [hZ]
        · simp only [hZ, ↓reduceDIte, not_false_eq_true, ↓reduceIte]; exact (Nat.mul_div_cancel' (har ℓ hZ)).symm
      conv_lhs => rw [hre]
      exact hy_dec _ _ fun ℓ => by
        by_cases hZ : ℓ ∈ Z; simp [hZ]; rw [if_pos hZ]; exact Nat.div_pos (Nat.le_of_dvd (hr' ℓ).1 (har ℓ hZ)) (ha' ℓ).1
    have hcb_eq : ∀ ℓ : Fin K, ℓ ∉ Z →
        (r ℓ / (a ℓ * Nat.gcd (r ℓ) q)).totient * (Nat.gcd (r ℓ) q).totient = (r ℓ / a ℓ).totient := fun ℓ hni => by
      have hmul : (r ℓ / (a ℓ * Nat.gcd (r ℓ) q)) * Nat.gcd (r ℓ) q = r ℓ / a ℓ := by
        have h1 := Nat.mul_div_cancel' (hab_dvd r hrR ℓ hni)
        have h2 := Nat.mul_div_cancel' (har ℓ hni)
        have h3 : a ℓ * ((r ℓ / (a ℓ * Nat.gcd (r ℓ) q)) * Nat.gcd (r ℓ) q) = a ℓ * (r ℓ / a ℓ) := by
          rw [h2]; linarith [h1, show a ℓ * ((r ℓ / (a ℓ * Nat.gcd (r ℓ) q)) * Nat.gcd (r ℓ) q) =
            a ℓ * Nat.gcd (r ℓ) q * (r ℓ / (a ℓ * Nat.gcd (r ℓ) q)) by ring]
        exact Nat.eq_of_mul_eq_mul_left (ha' ℓ).1 h3
      have hsq_ra : Squarefree (r ℓ / a ℓ) := TZPS.squarefree_of_dvd (hr' ℓ).2.2.1 ⟨a ℓ, by rw [mul_comm, Nat.mul_div_cancel' (har ℓ hni)]⟩
      have hcop := (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hsq_ra)).1
      rw [← hmul, Nat.totient_mul hcop]
    have hprod_cb : (∏ ℓ ∈ Finset.univ \ Z, (1 : ℝ) / (((r ℓ / (a ℓ * Nat.gcd (r ℓ) q)).totient : ℝ) ^ 2 * ((Nat.gcd (r ℓ) q).totient : ℝ))) =
        (∏ ℓ : Fin K, (1 : ℝ) / (((mapRCB r).2.1 ℓ).totient : ℝ) ^ 2) *
          (∏ ℓ : Fin K, (1 : ℝ) / (((mapRCB r).2.2 ℓ).totient : ℝ)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ℓ : Fin K => ℓ ∉ Z)]
      have h1 : (∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => ¬ ℓ ∉ Z),
            ((1 : ℝ) / (((mapRCB r).2.1 ℓ).totient : ℝ) ^ 2) * ((1 : ℝ) / (((mapRCB r).2.2 ℓ).totient : ℝ))) = 1 :=
        Finset.prod_eq_one fun ℓ hℓ => by
          have hZ : ℓ ∈ Z := by simpa using (Finset.mem_filter.mp hℓ).2
          simp [mapRCB, hZ]
      rw [h1, mul_one]
      refine Finset.prod_congr (by ext ℓ; simp) fun ℓ hℓ => ?_
      have hni : ℓ ∉ Z := (Finset.mem_filter.mp hℓ).2
      simp only [mapRCB, hni, not_false_eq_true, ↓reduceIte]; ring
    have hbd_q : |tq r| ≤ (y (fun ℓ => if h : ℓ ∈ Z then r ℓ else a ℓ) / (∏ k : Z, ((r k.1).totient : ℝ))) *
        ((∏ ℓ : Fin K, (1 : ℝ) / (((mapRCB r).2.1 ℓ).totient : ℝ) ^ 2) *
          (∏ ℓ : Fin K, (1 : ℝ) / (((mapRCB r).2.2 ℓ).totient : ℝ))) := by
      dsimp only [tq]
      rw [abs_mul, Finset.abs_prod, abs_div, abs_of_nonneg (hy_nn r),
          abs_of_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _), mul_comm,
          ← hprod_cb, ← Finset.prod_coe_sort Z (fun k => ((r k).totient : ℝ))]
      refine mul_le_mul (div_le_div_of_nonneg_right hy_le (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)) ?_
        (Finset.prod_nonneg fun _ _ => abs_nonneg _) (div_nonneg (hy_nn _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))
      refine TZPS.prod_le_prod_nonneg (fun _ _ => abs_nonneg _) fun ℓ hℓ => ?_
      have hni : ℓ ∉ Z := (Finset.mem_sdiff.mp hℓ).2
      have hsq_c : Squarefree (r ℓ / (a ℓ * Nat.gcd (r ℓ) q)) :=
        TZPS.squarefree_of_dvd (hr' ℓ).2.2.1 ⟨a ℓ * Nat.gcd (r ℓ) q, by rw [mul_comm, Nat.mul_div_cancel' (hab_dvd r hrR ℓ hni)]⟩
      rw [abs_div, abs_moebius_sqf hsq_c, abs_of_nonneg (by positivity)]
    have hbd_1 : |t1 r| ≤ (y (fun ℓ => if h : ℓ ∈ Z then r ℓ else a ℓ) / (∏ k : Z, ((r k.1).totient : ℝ))) *
        ((∏ ℓ : Fin K, (1 : ℝ) / (((mapRCB r).2.1 ℓ).totient : ℝ) ^ 2) *
          (∏ ℓ : Fin K, (1 : ℝ) / (((mapRCB r).2.2 ℓ).totient : ℝ))) := by
      dsimp only [t1]
      rw [abs_mul, Finset.abs_prod, abs_div, abs_of_nonneg (hy_nn r),
          abs_of_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _), mul_comm,
          ← hprod_cb, ← Finset.prod_coe_sort Z (fun k => ((r k).totient : ℝ))]
      refine mul_le_mul (div_le_div_of_nonneg_right hy_le (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)) ?_
        (Finset.prod_nonneg fun _ _ => abs_nonneg _) (div_nonneg (hy_nn _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))
      refine TZPS.prod_le_prod_nonneg (fun _ _ => abs_nonneg _) fun ℓ hℓ => ?_
      have hni : ℓ ∉ Z := (Finset.mem_sdiff.mp hℓ).2
      have hsq_ra : Squarefree (r ℓ / a ℓ) := TZPS.squarefree_of_dvd (hr' ℓ).2.2.1 ⟨a ℓ, by rw [mul_comm, Nat.mul_div_cancel' (har ℓ hni)]⟩
      simp only [Nat.gcd_one_right, mul_one, Nat.totient_one, Nat.cast_one]
      rw [abs_div, abs_moebius_sqf hsq_ra, abs_of_nonneg (by positivity)]
      have ht_eq : ((r ℓ / a ℓ).totient : ℝ) = ((r ℓ / (a ℓ * Nat.gcd (r ℓ) q)).totient : ℝ) * ((Nat.gcd (r ℓ) q).totient : ℝ) := by
        exact_mod_cast (hcb_eq ℓ hni).symm
      have hb_phi1 : (1 : ℝ) ≤ ((Nat.gcd (r ℓ) q).totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left q (hr' ℓ).1)
      have hc_phi_pos : (0 : ℝ) < ((r ℓ / (a ℓ * Nat.gcd (r ℓ) q)).totient : ℝ) := by
        have hpos : 0 < r ℓ / (a ℓ * Nat.gcd (r ℓ) q) :=
          Nat.div_pos (Nat.le_of_dvd (hr' ℓ).1 (hab_dvd r hrR ℓ hni)) (Nat.mul_pos (ha' ℓ).1 (Nat.gcd_pos_of_pos_left q (hr' ℓ).1))
        exact_mod_cast Nat.totient_pos.mpr hpos
      rw [ht_eq, mul_pow]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (by nlinarith : ((Nat.gcd (r ℓ) q).totient : ℝ) ≤ ((Nat.gcd (r ℓ) q).totient : ℝ) ^ 2) (sq_nonneg _))
    linarith [abs_sub (tq r) (t1 r)]
  have hsum1 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt_le)
  rw [← Finset.mul_sum] at hsum1
  have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun x : (Z → ℕ) × (Fin K → ℕ) × (Fin K → ℕ) =>
      (y (fun ℓ => if h : ℓ ∈ Z then x.1 ⟨ℓ, h⟩ else a ℓ) / (∏ k : Z, ((x.1 k).totient : ℝ))) *
        ((∏ ℓ : Fin K, (1 : ℝ) / ((x.2.1 ℓ).totient : ℝ) ^ 2) *
          (∏ ℓ : Fin K, (1 : ℝ) / ((x.2.2 ℓ).totient : ℝ))))
    fun _ _ _ => mul_nonneg (div_nonneg (hy_nn _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))
      (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => by positivity))
  rw [Finset.sum_image hinj] at hsum2
  simp_rw [Finset.sum_product] at hsum2
  simp_rw [← Finset.mul_sum] at hsum2
  simp_rw [← Finset.sum_mul] at hsum2
  change _ ≤ YGen R W Z y a * ((∑ c ∈ CBox, ∏ ℓ : Fin K, (1 : ℝ) / ((c ℓ).totient : ℝ) ^ 2) *
      (∑ b ∈ BBox.erase oneB, ∏ ℓ : Fin K, (1 : ℝ) / ((b ℓ).totient : ℝ))) at hsum2
  -- Bound `CBox` sum ≤ 2 and `BBox.erase oneB` sum ≤ 8 * K * Pq.card / zStar
  have hC_le : (∑ c ∈ CBox, ∏ ℓ : Fin K, (1 : ℝ) / ((c ℓ).totient : ℝ) ^ 2) ≤ 2 := by
    rw [(Finset.prod_univ_sum (t := fun ℓ : Fin K => if ℓ ∉ Z then TZPS.CoordSqf R W else {1})
      (f := fun (_ : Fin K) (x : ℕ) => (1 : ℝ) / (x.totient : ℝ) ^ 2)).symm]
    have hcoord : (∑ x ∈ TZPS.CoordSqf R W, (1 : ℝ) / (x.totient : ℝ) ^ 2) ≤ Real.exp (8 / (zStar : ℝ)) := by
      have hsplit_c : TZPS.CoordSqf R W = insert 1 ((Finset.Icc 2 R).filter (fun d => Squarefree d ∧ Nat.Coprime d W)) := by
        ext x; simp only [TZPS.mem_CoordSqf_iff, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨h1, h2, hsq, hcop⟩; rcases eq_or_lt_of_le h1 with rfl | hgt
          · left; rfl
          · right; exact ⟨⟨by omega, h2⟩, hsq, hcop⟩
        · rintro (rfl | ⟨⟨h1, h2⟩, hsq, hcop⟩)
          · exact ⟨le_rfl, hR, squarefree_one, Nat.coprime_one_left W⟩
          · exact ⟨by omega, h2, hsq, hcop⟩
      rw [hsplit_c, Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega)]
      simp only [Nat.totient_one, Nat.cast_one, one_pow, div_one]
      linarith [sum_inv_totient_sq_gt1_Wz_le (zStar := zStar) (Wbad := Wbad) (R := R) hz10, Real.add_one_le_exp (8 / (zStar : ℝ))]
    have hprod_le : (∏ ℓ : Fin K, ∑ x ∈ (if ℓ ∉ Z then TZPS.CoordSqf R W else {1}), (1 : ℝ) / (x.totient : ℝ) ^ 2) ≤
        Real.exp ((K : ℝ) * (8 / (zStar : ℝ))) := by
      have h1 : (∏ ℓ : Fin K, ∑ x ∈ (if ℓ ∉ Z then TZPS.CoordSqf R W else {1}), (1 : ℝ) / (x.totient : ℝ) ^ 2) ≤
          ∏ _ℓ : Fin K, Real.exp (8 / (zStar : ℝ)) :=
        TZPS.prod_le_prod_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) fun ℓ _ => by
          by_cases hZ : ℓ ∈ Z
          · simp [hZ]; exact div_nonneg (by norm_num) (Nat.cast_nonneg zStar)
          · simp only [hZ, not_false_eq_true, ↓reduceIte]; exact hcoord
      refine h1.trans_eq ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    have hK_le : K ≤ K * K + 1 := by have := Nat.le_mul_self K; omega
    have hzR : (10 ^ 10 : ℝ) * (K : ℝ) ≤ (zStar : ℝ) := by exact_mod_cast (Nat.mul_le_mul_left (10 ^ 10) hK_le).trans hz
    have harg : (K : ℝ) * (8 / (zStar : ℝ)) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ hz_pos (by norm_num)]; nlinarith only [hzR, Nat.cast_nonneg (α := ℝ) K]
    have hexp2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by linarith [exp_sub_one_le_two_mul (u := 1 / 2) (by norm_num) le_rfl]
    exact hprod_le.trans ((Real.exp_le_exp.mpr harg).trans hexp2)
  have hB_le : (∑ b ∈ BBox.erase oneB, ∏ ℓ : Fin K, (1 : ℝ) / ((b ℓ).totient : ℝ)) ≤
      4 * (K : ℝ) * (Pq.card : ℝ) / (zStar : ℝ) := by
    have hrew : (∑ b ∈ BBox.erase oneB, ∏ ℓ : Fin K, (1 : ℝ) / ((b ℓ).totient : ℝ)) =
        (∏ ℓ : Fin K, ∑ x ∈ (if ℓ ∉ Z then qBig.divisors else {1}), (1 : ℝ) / (x.totient : ℝ)) - 1 := by
      have hadd := Finset.add_sum_erase BBox (fun b => ∏ ℓ : Fin K, (1 : ℝ) / ((b ℓ).totient : ℝ)) honeB
      have h1 : (∏ ℓ : Fin K, (1 : ℝ) / ((oneB ℓ).totient : ℝ)) = 1 := by simp [oneB]
      rw [h1] at hadd
      have hpi : (∑ b ∈ BBox, ∏ ℓ : Fin K, (1 : ℝ) / ((b ℓ).totient : ℝ)) =
          ∏ ℓ : Fin K, ∑ x ∈ (if ℓ ∉ Z then qBig.divisors else {1}), (1 : ℝ) / (x.totient : ℝ) :=
        (Finset.prod_univ_sum (t := fun ℓ : Fin K => if ℓ ∉ Z then qBig.divisors else {1})
          (f := fun (_ : Fin K) (x : ℕ) => (1 : ℝ) / (x.totient : ℝ))).symm
      linarith
    rw [hrew]
    have hq_div : (∑ x ∈ qBig.divisors, (1 : ℝ) / (x.totient : ℝ)) ≤ Real.exp (2 * (Pq.card : ℝ) / (zStar : ℝ)) := by
      rw [sum_divisors_inv_totient_prod_primes hPq_pr]
      calc (∏ p ∈ Pq, (1 + (1 : ℝ) / ((p : ℝ) - 1)))
          ≤ ∏ p ∈ Pq, Real.exp (2 / (zStar : ℝ)) := by
            refine TZPS.prod_le_prod_nonneg (fun p hp => by
              have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPq_pr p hp).two_le
              have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
              positivity) fun p hp => ?_
            have hp_gt : (zStar : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
            have hz4R : (4 : ℝ) ≤ (zStar : ℝ) := by exact_mod_cast hz4
            have hle : (1 : ℝ) / ((p : ℝ) - 1) ≤ 2 / (zStar : ℝ) := by
              rw [div_le_div_iff₀ (by linarith) hz_pos]; linarith
            exact (by linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 1))] : 1 + 1 / ((p : ℝ) - 1) ≤ Real.exp (1 / ((p : ℝ) - 1))).trans
              (Real.exp_le_exp.mpr hle)
        _ = Real.exp (2 * (Pq.card : ℝ) / (zStar : ℝ)) := by
            rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
    have hprod_le : (∏ ℓ : Fin K, ∑ x ∈ (if ℓ ∉ Z then qBig.divisors else {1}), (1 : ℝ) / (x.totient : ℝ)) ≤
        Real.exp ((K : ℝ) * (2 * (Pq.card : ℝ) / (zStar : ℝ))) := by
      have h1 : (∏ ℓ : Fin K, ∑ x ∈ (if ℓ ∉ Z then qBig.divisors else {1}), (1 : ℝ) / (x.totient : ℝ)) ≤
          ∏ _ℓ : Fin K, Real.exp (2 * (Pq.card : ℝ) / (zStar : ℝ)) :=
        TZPS.prod_le_prod_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) fun ℓ _ => by
          by_cases hZ : ℓ ∈ Z
          · simp [hZ]; exact div_nonneg (by positivity) (Nat.cast_nonneg zStar)
          · simp only [hZ, not_false_eq_true, ↓reduceIte]; exact hq_div
      refine h1.trans_eq ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    have harg : (K : ℝ) * (2 * (Pq.card : ℝ) / (zStar : ℝ)) ≤ 1 / 2 := by
      have hPqR : (100 : ℝ) * (((K : ℝ) + 1) * (Pq.card : ℝ)) ≤ (zStar : ℝ) := by
        have : 100 * ((K + 1) * Pq.card) ≤ zStar := by linarith [hPq, show 100 * (K + 1) * Pq.card = 100 * ((K + 1) * Pq.card) by ring]
        exact_mod_cast this
      rw [mul_div_assoc', div_le_div_iff₀ hz_pos (by norm_num)]
      nlinarith only [hPqR, Nat.cast_nonneg (α := ℝ) K, Nat.cast_nonneg (α := ℝ) Pq.card]
    exact (sub_le_sub_right hprod_le 1).trans ((exp_sub_one_le_two_mul (by positivity) harg).trans_eq (by ring))
  have hY_nn : 0 ≤ YGen R W Z y a := YGen_nonneg Z y hy_nn a
  have hfinal := hsum1.trans (mul_le_mul_of_nonneg_left hsum2 (by norm_num : (0 : ℝ) ≤ 2))
  have hprod_bd : (∑ c ∈ CBox, ∏ ℓ : Fin K, (1 : ℝ) / ((c ℓ).totient : ℝ) ^ 2) *
      (∑ b ∈ BBox.erase oneB, ∏ ℓ : Fin K, (1 : ℝ) / ((b ℓ).totient : ℝ)) ≤
      2 * (4 * (K : ℝ) * (Pq.card : ℝ) / (zStar : ℝ)) :=
    mul_le_mul hC_le hB_le (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) (by norm_num)
  have hstep3 := hfinal.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_bd hY_nn) (by norm_num : (0 : ℝ) ≤ 2))
  have hK_le : 2 * (2 * (4 * (K : ℝ) * (Pq.card : ℝ) / (zStar : ℝ))) ≤
      32 * ((K + 1 : ℕ) : ℝ) * (Pq.card : ℝ) / (zStar : ℝ) := by
    push_cast
    have hnn : 0 ≤ (Pq.card : ℝ) / (zStar : ℝ) := by positivity
    have h1 : 16 * (K : ℝ) * ((Pq.card : ℝ) / (zStar : ℝ)) ≤ 32 * ((K : ℝ) + 1) * ((Pq.card : ℝ) / (zStar : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) K]) hnn
    linarith only [h1,
      show 2 * (2 * (4 * (K : ℝ) * (Pq.card : ℝ) / (zStar : ℝ))) = 16 * (K : ℝ) * ((Pq.card : ℝ) / (zStar : ℝ)) by ring,
      show 32 * ((K : ℝ) + 1) * (Pq.card : ℝ) / (zStar : ℝ) = 32 * ((K : ℝ) + 1) * ((Pq.card : ℝ) / (zStar : ℝ)) by ring]
  exact hstep3.trans ((mul_le_mul_of_nonneg_right hK_le hY_nn).trans_eq' (by ring))

end Merikoski4

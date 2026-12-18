import Conjectures.Erdos.P389.Part001


                 
section
open Nat Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sieve_real_factorization {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
  exact_mod_cast Nat.prod_primeFactors_pow_factorization hn

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sieve_log_factorial (n : ℕ) :
    (∑ p ∈ (n !).primeFactors, ((n !).factorization p : ℝ) * Real.log p) =
      Real.log (n !) := by
  have he := congrArg Real.log (sieve_real_factorization (Nat.factorial_ne_zero n))
  rw [Real.log_prod] at he
  · simpa only [Real.log_pow] using he.symm
  · intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).pos
    positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sieve_count_factorial {n p : ℕ} (hp : p.Prime) (hle : p ≤ n) :
    (n : ℝ) / p ≤ 2 * ((n !).factorization p : ℝ) := by
  have hdiv : n / p ≤ (n !).factorization p := by
    rw [Nat.factorization_factorial hp (b := Nat.log p n + 2) (by omega)]
    have hi : 1 ∈ Ico 1 (Nat.log p n + 2) := mem_Ico.mpr ⟨le_rfl, by omega⟩
    simpa using Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) hi
  have hone : 1 ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa using hle)
  have hmul := Nat.mul_le_mul_right p (show n / p + 1 ≤ 2 * (n !).factorization p by omega)
  rw [add_mul, one_mul] at hmul
  have hz : (0 : ℝ) < p := by exact_mod_cast hp.pos
  exact (div_le_iff₀ hz).mpr (by exact_mod_cast (Nat.lt_div_mul_add hp.pos).le.trans hmul)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sieve_log_sum_bound (r : ℕ) : ∃ K : ℕ, 0 < K ∧ ∀ y : ℕ, 2 ≤ y →
    (∑ p ∈ (Ioc (2*r) y).filter Nat.Prime, Real.log p / p) ≤ K * Real.log y := by
  refine ⟨2, by decide, ?_⟩
  intro y hy
  have hy0 : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  have hsub : (Ioc (2*r) y).filter Nat.Prime ⊆ (y !).primeFactors := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hp, hp.dvd_factorial.mpr (mem_Ioc.mp hi).2,
      Nat.factorial_ne_zero _⟩
  apply (mul_le_mul_iff_right₀ hy0).mp
  calc
    _ ≤ 2 * (∑ p ∈ (y !).primeFactors, ((y !).factorization p : ℝ) * Real.log p) := by
      rw [mul_sum, mul_sum]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub ?_)
      · refine sum_le_sum ?_
        intro p hp
        obtain ⟨hi,hp⟩ := mem_filter.mp hp
        have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
        calc
          _ = (y : ℝ) / p * Real.log p := by ring
          _ ≤ 2 * ((y !).factorization p : ℝ) * Real.log p :=
            mul_le_mul_of_nonneg_right (sieve_count_factorial hp (mem_Ioc.mp hi).2) hlog
          _ = _ := by ring
      · intro p hp _
        have hlog : 0 ≤ Real.log p :=
          Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
        positivity
    _ ≤ 2 * Real.log ((y : ℝ)^y) := by
      rw [sieve_log_factorial]
      have hfac : (0 : ℝ) < y ! := by exact_mod_cast Nat.factorial_pos y
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hfac (by exact_mod_cast Nat.factorial_le_pow y))
        (by norm_num)
    _ = _ := by rw [Real.log_pow]; push_cast; ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sieve_sigma_euler {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, (d : ℝ)⁻¹) ≤ ∏ p ∈ n.primeFactors, ((p : ℝ) / (p - 1 : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsig : (∑ d ∈ n.divisors, (d : ℝ)⁻¹) = (ArithmeticFunction.sigma 1 n : ℝ) / n := by
    rw [ArithmeticFunction.sigma_eq_sum_div, Nat.cast_sum, Finset.sum_div]
    refine sum_congr rfl ?_
    intro d hd
    rw [pow_one, Nat.cast_div_charZero (Nat.mem_divisors.mp hd).1]
    have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    field_simp
  rw [hsig, ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn,
    Nat.cast_prod, sieve_real_factorization hn, ← prod_div_distrib]
  refine Finset.prod_le_prod₀ (fun p _ => by positivity) ?_
  intro p hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  simp only [Nat.cast_sum, Nat.cast_pow, mul_one]
  rw [div_le_div_iff₀ (by positivity) (by linarith), geom_sum_mul, pow_add, pow_one]
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sieve_log_euler (y : ℕ) :
    Real.log y ≤ ∏ p ∈ (y !).primeFactors, ((p : ℝ) / (p - 1 : ℝ)) := by
  have hsub : Icc 1 y ⊆ (y !).divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial (mem_Icc.mp hd).1 (mem_Icc.mp hd).2,
      Nat.factorial_ne_zero y⟩
  have h := log_le_harmonic_floor y (by positivity)
  rw [Nat.floor_natCast, harmonic_eq_sum_Icc] at h
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  exact h.trans ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    (sieve_sigma_euler (Nat.factorial_ne_zero y)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sieve_prime_log_pos {p : ℕ} (hp : p.Prime) :
    0 < (p : ℝ) / (p - 1 : ℝ) ∧ 0 ≤ Real.log ((p : ℝ) / (p - 1 : ℝ)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h : 1 ≤ (p : ℝ) / (p - 1 : ℝ) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  exact ⟨by linarith, Real.log_nonneg h⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sieve_prime_log_bound {p r g : ℝ} (hp : 2 ≤ p) (hr : 0 ≤ r)
    (hlo : r / p - r * (r - 1) / (2 * p^2) ≤ g) (hhi : g < 1) :
    r * Real.log (p / (p - 1)) ≤
      Real.log (1 + g / (1 - g)) + (2*r + r^2) * (1 / p^2) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hg1 : 0 < 1 - g := by linarith
  have hu : Real.log (p / (p - 1)) ≤ 1 / p + 2 / p^2 := by
    refine (Real.log_le_sub_one_of_pos (div_pos hp0 hp1)).trans ?_
    field_simp
    linarith
  have hv : g ≤ Real.log (1 + g / (1 - g)) := by
    rw [show 1 + g / (1 - g) = (1 - g)⁻¹ by field_simp; ring, Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos hg1]
  have hw : r * (r - 1) / (2 * p^2) ≤ r^2 / p^2 := by
    field_simp
    nlinarith
  have hw' : r / p - r^2 / p^2 ≤ g := by linarith
  calc
    _ ≤ r * (1 / p + 2 / p^2) := mul_le_mul_of_nonneg_left hu hr
    _ = r / p - r^2 / p^2 + (2*r + r^2) * (1 / p^2) := by ring
    _ ≤ _ := add_le_add (hw'.trans hv) le_rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sieve_prime_sum_lower (r y : ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ (Ioc (2*r) y).filter Nat.Prime,
      (r : ℝ) / p - (r : ℝ) * (r - 1 : ℝ) / (2 * (p : ℝ)^2) ≤ g p ∧ g p ≤ (r : ℝ) / p) :
    (r : ℝ) * ∑ p ∈ (y !).primeFactors, Real.log ((p : ℝ) / (p - 1 : ℝ)) ≤
      (r : ℝ) * (∑ p ∈ (Icc 1 (2*r)).filter Nat.Prime, Real.log ((p : ℝ) / (p - 1 : ℝ))) +
      (2*(r : ℝ) + (r : ℝ)^2) * (∑' n : ℕ, 1 / (n : ℝ)^2) +
      (∑ p ∈ (Ioc (2*r) y).filter Nat.Prime, Real.log (1 + g p / (1 - g p))) := by
  let S := (Ioc (2*r) y).filter Nat.Prime
  let f := fun p : ℕ => Real.log ((p : ℝ) / (p - 1 : ℝ))
  have hs : S ⊆ (y !).primeFactors := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hp, hp.dvd_factorial.mpr (mem_Ioc.mp hi).2,
      Nat.factorial_ne_zero _⟩
  have hsmall : (y !).primeFactors \ S ⊆ (Icc 1 (2*r)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hi,hnot⟩ := mem_sdiff.mp hp
    obtain ⟨hpp,hdiv,_⟩ := Nat.mem_primeFactors.mp hi
    have hpy := hpp.dvd_factorial.mp hdiv
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.pos, ?_⟩, hpp⟩
    exact le_of_not_gt fun h => hnot (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,hpy⟩,hpp⟩)
  have he1 : (∑ p ∈ (y !).primeFactors \ S, f p) ≤
      ∑ p ∈ (Icc 1 (2*r)).filter Nat.Prime, f p :=
    sum_le_sum_of_subset_of_nonneg hsmall fun _ h _ =>
      (sieve_prime_log_pos (mem_filter.mp h).2).2
  have he2 : (∑ p ∈ S, (r : ℝ) * f p) ≤
      ∑ p ∈ S, (Real.log (1 + g p / (1 - g p)) + (2*(r : ℝ) + (r : ℝ)^2) *
        (1 / (p : ℝ)^2)) := by
    refine sum_le_sum ?_
    intro p hp
    obtain ⟨hi,hpp⟩ := mem_filter.mp hp
    have hpos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hrp : r < p := by have := (mem_Ioc.mp hi).1; omega
    exact sieve_prime_log_bound (by exact_mod_cast hpp.two_le) (by positivity)
      (hg p hp).1 ((hg p hp).2.trans_lt ((div_lt_one hpos).mpr (by exact_mod_cast hrp)))
  have he3 : (∑ p ∈ S, 1 / (p : ℝ)^2) ≤ ∑' n : ℕ, 1 / (n : ℝ)^2 :=
    Summable.sum_le_tsum S (fun _ _ => by positivity) (Real.summable_one_div_nat_pow.mpr (by decide))
  rw [← sum_sdiff hs, mul_add]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at he2
  have ha := mul_le_mul_of_nonneg_left he1 (Nat.cast_nonneg (α := ℝ) r)
  have hb := mul_le_mul_of_nonneg_left he3 (by positivity : 0 ≤ 2*(r : ℝ) + (r : ℝ)^2)
  dsimp only [S,f] at *
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sieve_euler_bound (r : ℕ) (hr : 1 ≤ r) : ∃ C : ℝ, 0 < C ∧ ∀ (y : ℕ),
    2 ≤ y → ∀ g : ℕ → ℝ, (∀ p ∈ (Ioc (2*r) y).filter Nat.Prime,
      (r : ℝ) / p - (r : ℝ) * (r - 1 : ℝ) / (2 * (p : ℝ)^2) ≤ g p ∧ g p ≤ (r : ℝ) / p) →
    (Real.log y)^r ≤ C * ∏ p ∈ (Ioc (2*r) y).filter Nat.Prime, (1 + g p / (1 - g p)) := by
  let C₀ := (r : ℝ) * (∑ p ∈ (Icc 1 (2*r)).filter Nat.Prime,
        Real.log ((p : ℝ) / (p - 1 : ℝ))) +
      (2*(r : ℝ) + (r : ℝ)^2) * (∑' n : ℕ, 1 / (n : ℝ)^2)
  refine ⟨Real.exp C₀, Real.exp_pos _, ?_⟩
  intro y hy g hg
  have hpos : ∀ p ∈ (Ioc (2*r) y).filter Nat.Prime, 0 < 1 + g p / (1 - g p) := by
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hrp : r < p := by have := (mem_Ioc.mp (mem_filter.mp hp).1).1; omega
    have hlt : g p < 1 := (hg p hp).2.trans_lt ((div_lt_one hp0).mpr (by exact_mod_cast hrp))
    have hh : 0 < 1 - g p := by linarith
    rw [show 1 + g p / (1 - g p) = (1 - g p)⁻¹ by field_simp; ring]
    positivity
  have hlog : 0 ≤ Real.log y := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ y))
  refine (pow_le_pow_left₀ hlog (sieve_log_euler y) r).trans ?_
  have hprod : 0 < ∏ p ∈ (y !).primeFactors, ((p : ℝ) / (p - 1 : ℝ)) :=
    prod_pos fun _ h => (sieve_prime_log_pos (Nat.prime_of_mem_primeFactors h)).1
  apply (Real.log_le_log_iff (pow_pos hprod r) (mul_pos (Real.exp_pos _) (prod_pos hpos))).mp
  rw [Real.log_pow, Real.log_prod (fun p h => (sieve_prime_log_pos
      (Nat.prime_of_mem_primeFactors h)).1.ne'), Real.log_mul (Real.exp_pos _).ne'
        (prod_pos hpos).ne', Real.log_exp, Real.log_prod (fun p h => (hpos p h).ne')]
  exact sieve_prime_sum_lower r y g hg
end

                
section
open Filter

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sieve_scale (r K : ℕ) (hr : 1 ≤ r) (hK : 1 ≤ K) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ N : ℕ in atTop, ∃ y : ℕ, 2 ≤ y ∧ y ≤ Nat.sqrt N ∧
      (Real.log N)^r ≤ L * (Real.log y)^r ∧
      (Real.log N)^r * ((y ^ (2*r*K) : ℕ) : ℝ)^6 ≤ L * N := by
  let M := r + (2*r*K)*6 + 2
  have hM : 2 ≤ M := by unfold M; omega
  have hM0 : 0 < M := by omega
  refine ⟨((2*M : ℕ) : ℝ)^r, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2^M : ℕ), eventually_ge_atTop (2 : ℕ)]
    with N hN hN2
  let y := Nat.findGreatest (fun x => x ^ M ≤ N) N
  have hy : 2 ≤ y := Nat.le_findGreatest (P := fun x => x ^ M ≤ N) hN2 hN
  have hyM : y ^ M ≤ N := Nat.findGreatest_spec (P := fun x => x ^ M ≤ N) hN2 hN
  have hy2 : y ^ 2 ≤ N := (Nat.pow_le_pow_right (by omega) hM).trans hyM
  have hNle : N ≤ y ^ (2*M) := by
    have hs : y + 1 ≤ N := (show y + 1 ≤ y^2 by nlinarith).trans hy2
    have hgt : N < (y + 1) ^ M := Nat.lt_of_not_ge <|
      Nat.findGreatest_is_greatest (P := fun x => x ^ M ≤ N) (Nat.lt_succ_self y) hs
    rw [pow_mul]
    exact hgt.le.trans (Nat.pow_le_pow_left (by nlinarith) _)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlogy : 0 ≤ Real.log y := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ y))
  have hlog : (Real.log N)^r ≤ ((2*M : ℕ) : ℝ)^r * (Real.log y)^r := by
    rw [← mul_pow, ← Real.log_pow]
    exact pow_le_pow_left₀ hlogN (Real.log_le_log (by positivity) (by exact_mod_cast hNle)) r
  refine ⟨y, hy, Nat.le_sqrt'.mpr hy2, hlog, ?_⟩
  have hlogyle : Real.log y ≤ y := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  calc
    _ ≤ (((2*M : ℕ) : ℝ)^r * (y : ℝ)^r) * ((y ^ (2*r*K) : ℕ) : ℝ)^6 :=
      mul_le_mul_of_nonneg_right (hlog.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogy hlogyle r) (by positivity))) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, Nat.cast_pow, ← pow_mul, ← pow_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast (Nat.pow_le_pow_right (by omega : 0 < y)
        (show r + 2*r*K*6 ≤ M by unfold M; omega)).trans hyM
end

            
section
open Nat Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sieve_g_bounds (r y : ℕ) (g : ℕ → ℝ) (hr : 1 ≤ r)
    (hg : ∀ p ∈ (Ioc (2*r) y).filter Nat.Prime,
      (r : ℝ) / p - (r : ℝ) * (r - 1 : ℝ) / (2 * (p : ℝ)^2) ≤ g p ∧ g p ≤ (r : ℝ) / p) :
    ∀ p ∈ (Ioc (2*r) y).filter Nat.Prime,
      2 ≤ (p:ℝ) ∧ 0 < g p ∧ g p < 1 ∧ 1 ≤ (p:ℝ) * g p := by
  intro p hp
  obtain ⟨hl,hu⟩ := hg p hp
  obtain ⟨hi,hp⟩ := mem_filter.mp hp
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hrp : (r : ℝ) < p := by exact_mod_cast (show r < p by have := (mem_Ioc.mp hi).1; omega)
  have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have h1 : 1 / (p : ℝ) ≤ g p := by
    refine le_trans ?_ hl
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ (r : ℝ) - 1 by linarith)
      (show 0 ≤ 2*(p : ℝ) - r by linarith)]
  exact ⟨by exact_mod_cast hp.two_le, lt_of_lt_of_le (by positivity) h1,
    hu.trans_lt ((div_lt_one hp0).mpr hrp), (div_le_iff₀' hp0).mp h1⟩
end

                
section
open scoped BigOperators
open Nat Finset Filter
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sieve_log_mass (r y K : ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ (Ioc (2*r) y).filter Nat.Prime, g p ≤ (r:ℝ) / p)
    (hK : (∑ p ∈ (Ioc (2*r) y).filter Nat.Prime, Real.log p / p) ≤ K * Real.log y) :
    2 * (∑ p ∈ (Ioc (2*r) y).filter Nat.Prime, g p * Real.log p) ≤
      Real.log ((y ^ (2*r*K) : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Real.log_pow]
  calc
    _ ≤ 2 * ((r:ℝ) * ∑ p ∈ (Ioc (2*r) y).filter Nat.Prime, Real.log p / p) := by
      rw [mul_sum (a := (r:ℝ))]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro p hp
      have hh := (mem_filter.mp hp).2.one_lt
      have ht := Real.log_nonneg (by exact_mod_cast hh.le : 1 ≤ (p:ℝ))
      exact (mul_le_mul_of_nonneg_right (hg p hp) ht).trans_eq (by ring)
    _ ≤ 2 * ((r:ℝ) * (K * Real.log y)) := by gcongr
    _ = _ := by push_cast; ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sieve_upper_restricted (d : ℕ) (hd : 1 ≤ d) (r : ℕ) (hr : 1 ≤ r) (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ {Ω : Type*} [Fintype Ω] [Nonempty Ω]
      (f : Ω → ℝ) (bad : ℕ → Ω → ℝ) (g : ℕ → ℝ),
      (∀ p ∈ (Ioc (2*r) (Nat.sqrt N)).filter Nat.Prime,
        (r:ℝ) / p - (r:ℝ) * (r - 1 : ℝ) / (2 * (p:ℝ)^2) ≤ g p ∧ g p ≤ (r:ℝ) / p) →
      (∀ p ∈ (Ioc (2*r) (Nat.sqrt N)).filter Nat.Prime, ∀ x, bad p x = 0 ∨ bad p x = 1) →
      (∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → (∏ p ∈ S,p)^d ≤ N →
        |(𝔼 x, ∏ p ∈ S, bad p x) - ∏ p ∈ S, g p| ≤ C * (↑(∏ p ∈ S, p) : ℝ) / N) →
      (∀ x, f x ≤ (Real.log N)^r) →
      (∀ p ∈ (Ioc (2*r) (Nat.sqrt N)).filter Nat.Prime, ∀ x, bad p x = 1 → f x ≤ 0) →
      (𝔼 x, f x) ≤ K := by
  obtain ⟨K,hK,hsum⟩ := sieve_log_sum_bound r
  obtain ⟨A,hA,hprod⟩ := sieve_euler_bound r hr
  obtain ⟨L,hL,hscale⟩ := sieve_scale r (K*d) hr (Nat.mul_pos hK hd)
  refine ⟨L*A*2 + C*L, by positivity, ?_⟩
  have hlarge : ∀ᶠ n : ℕ in atTop, max 1 L ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (max 1 L))
  filter_upwards [hscale, eventually_ge_atTop (2:ℕ), hlarge] with N hN hN2 hlong
  obtain ⟨y,hy,hyN,hlog,herr⟩ := hN
  intro Ω _ _ f bad g hg hbad hcrt hf hoff
  let S := (Ioc (2*r) y).filter Nat.Prime
  let z := y^(2*r*K)
  let M := (Real.log N)^r
  let E := C * (z:ℝ)^2 / N
  have hM : 0 ≤ M := pow_nonneg (Real.log_nonneg (by exact_mod_cast
    (by omega : 1 ≤ N))) _
  have hs : S ⊆ (Ioc (2*r) (Nat.sqrt N)).filter Nat.Prime := by
    apply filter_subset_filter
    exact Finset.Ioc_subset_Ioc le_rfl hyN
  have hgs := sieve_g_bounds r y g hr (fun p hp => hg p (hs hp))
  have hz : 1 < z := one_lt_pow₀ (by omega : 1 < y) (by positivity)
  have hlM : L ≤ M := ((le_max_right _ _).trans hlong).trans
    (le_self_pow₀ ((le_max_left _ _).trans hlong) (by omega : r ≠ 0))
  rw [← Nat.mul_assoc (2*r) K d, pow_mul] at herr
  have hsize : (z^2)^d ≤ N := by
    have hh : (z^d)^6 ≤ N := by
      have hh' : (((z^d:ℕ):ℝ)^6) ≤ (N:ℝ) :=
        le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hlM
          (by positivity : 0 ≤ (((z^d:ℕ):ℝ)^6))).trans herr) hL
      exact_mod_cast hh'
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact (Nat.pow_le_pow_right (by positivity : 0 < z^d) (by decide : 2 ≤ 6)).trans hh
  have herr' : M * (z:ℝ)^6 ≤ L * N :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ (z:ℝ))
      (show (z:ℝ) ≤ ((z^d:ℕ):ℝ) by exact_mod_cast le_self_pow hz.le (by omega : d ≠ 0)) 6)
      hM).trans herr
  have he : ∀ T ⊆ S, (∏ p ∈ T, p) ≤ z^2 →
      |(𝔼 x, ∏ p ∈ T, bad p x) - ∏ p ∈ T, g p| ≤ E := by
    intro T ht hq
    refine (hcrt T (fun p hp => (mem_filter.mp (ht hp)).2)
      ((Nat.pow_le_pow_left hq d).trans hsize)).trans ?_
    unfold E
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hC
    exact_mod_cast hq
  have hfin := e396_sieve_finite S z hz.le g bad f M E hM (by unfold E; positivity) hgs
    (fun p hp => hbad p (hs hp)) he hf (fun p hp => hoff p (hs hp))
  apply hfin.trans
  rw [mul_add]
  apply Erdos389Aux.rootAddLeAdd
  · have hb := e396_sieve_tot_pos S z g hz.le
      (fun p hp => ⟨(hgs p hp).2.1,(hgs p hp).2.2.1⟩)
    have hmean := e396_sieve_log_mass r y K g (fun p hp => (hg p (hs hp)).2) (hsum y hy)
    have htr := e396_sieve_truncate S z g hz (fun p hp =>
      ⟨(mem_filter.mp hp).2.one_lt.le,(hgs p hp).2.1,(hgs p hp).2.2.1⟩) hmean
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ hb).mpr
    apply hlog.trans
    have hu := hprod y hy g (fun p hp => hg p (hs hp))
    refine (mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left htr hA.le)) hL.le).trans ?_
    exact le_of_eq (by ring)
  · have hpos : (0:ℝ) < N := by positivity
    calc
      _ = C * (M * (z:ℝ)^6) / N := by unfold E; ring
      _ ≤ C*L := (div_le_iff₀ hpos).mpr (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left herr' hC)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sieve_upper (r : ℕ) (hr : 1 ≤ r) (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ {Ω : Type*} [Fintype Ω] [Nonempty Ω]
      (f : Ω → ℝ) (bad : ℕ → Ω → ℝ) (g : ℕ → ℝ),
      (∀ p ∈ (Ioc (2*r) (Nat.sqrt N)).filter Nat.Prime,
        (r:ℝ) / p - (r:ℝ) * (r - 1 : ℝ) / (2 * (p:ℝ)^2) ≤ g p ∧ g p ≤ (r:ℝ) / p) →
      (∀ p ∈ (Ioc (2*r) (Nat.sqrt N)).filter Nat.Prime, ∀ x, bad p x = 0 ∨ bad p x = 1) →
      (∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
        |(𝔼 x, ∏ p ∈ S, bad p x) - ∏ p ∈ S, g p| ≤ C * (↑(∏ p ∈ S, p) : ℝ) / N) →
      (∀ x, f x ≤ (Real.log N)^r) →
      (∀ p ∈ (Ioc (2*r) (Nat.sqrt N)).filter Nat.Prime, ∀ x, bad p x = 1 → f x ≤ 0) →
      (𝔼 x, f x) ≤ K := by
  obtain ⟨K,hK,h⟩ := e396_sieve_upper_restricted 1 le_rfl r hr C hC
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with N hN
  intro Ω _ _ f bad g hg hbad hcrt hf hoff
  exact hN f bad g hg hbad (fun S hp _ => hcrt S hp) hf hoff
end
end

                 
section
open scoped BigOperators
open Finset Filter
noncomputable section

                                                                          
                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_prime_weight_cube (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (w : ZMod N → ℝ),
      (∀ x, 0 ≤ w x) → (∀ x, w x ≤ Real.log N) →
      (∀ x, w x ≠ 0 → Nat.Prime x.val ∧ Nat.sqrt N < x.val) →
        e396_full_cube ι w ≤ K := by
  let r := 2 ^ Fintype.card ι
  let D := Finset ι → Fin (Fintype.card ι + 1)
  have hr : 1 ≤ r := by unfold r; exact Nat.one_le_two_pow
  let C := (Fintype.card (Option ι):ℝ)
  obtain ⟨K, hK, hs⟩ := e396_sieve_upper r hr C (by unfold C; positivity)
  have hd : 0 < Fintype.card D := Fintype.card_pos
  refine ⟨(Fintype.card D:ℝ) * K, by positivity, ?_⟩
  filter_upwards [hs] with N hN
  intro _ w hw₀ hw hwP
  rw [e396_wrap_sum]
  calc
    _ ≤ ∑ _ : D, K := by
      apply sum_le_sum
      intro d _
      let b := e396_intercept N d
      apply hN (e396_wrap_part w d) (e396_bad b) (e396_density b)
      · intro p hp
        have : Fact (Nat.Prime p) := ⟨(mem_filter.mp hp).2⟩
        simpa [r] using e396_density_bounds b p
      · intro p hp x
        have : NeZero p := ⟨(mem_filter.mp hp).2.ne_zero⟩
        rw [e396_bad_eq]
        unfold e396_hit
        split <;> simp
      · exact e396_crt_expansion b
      · exact e396_wrap_le w hw₀ hw d
      · intro p hp
        obtain ⟨hpt, hprime⟩ := mem_filter.mp hp
        exact e396_wrap_off w hwP d p hprime (mem_Ioc.mp hpt).2
    _ = _ := by simp
end
end

              
section
open scoped BigOperators
open Finset Filter
noncomputable section

                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_APwin (u : ℤ) (B D : ℕ) : Finset ℤ :=
  Ico (u - 2*B*D) (u - 2*B*D + ↑((4*B+1)*D))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_APwin_mem (u : ℤ) (B D p : ℕ) (hp : p < 2*D)
    (a n : ℤ) (ha : |a| ≤ B) (hn : n ∈ Ico u (u+D)) :
    n + a*p ∈ e396_APwin u B D := by
  have ha₁ := mul_le_mul_of_nonneg_right (abs_le.mp ha).1 (Int.natCast_nonneg p)
  have ha₂ := mul_le_mul_of_nonneg_right (abs_le.mp ha).2 (Int.natCast_nonneg p)
  have hp₁ : (B:ℤ)*p ≤ B*(2*(D:ℤ)) := by gcongr; exact_mod_cast hp.le
  rw [mem_Ico] at hn
  rw [e396_APwin, mem_Ico]
  push_cast
  constructor <;> linarith

variable {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_APsum (P : Finset ℕ) (D : ℕ) (u a : ℤ) (b : ι → ℤ)
    (f : ℤ → ℝ) (g : ι → ℤ → ℝ) : ℝ :=
  ∑ p ∈ P, (1 / (p : ℝ)) * 𝔼 n ∈ Ico u (u+D),
      f (n+a*p) * ∏ i, g i (n+b i*p)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_APweight (P : Finset ℕ) (D : ℕ) (z : ZMod N) : ℝ :=
  if z.val ∈ P then (D:ℝ) * Real.log D / z.val else 0

omit [NeZero N] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_APweight_properties (P : Finset ℕ) (D : ℕ)
    (hD : 0 < D) (hm : D ≤ N) (hm' : N < D^2)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ D ≤ p ∧ p < 2*D) :
    (∀ z : ZMod N, 0 ≤ e396_APweight P D z) ∧
    (∀ z : ZMod N, e396_APweight P D z ≤ Real.log N) ∧
    (∀ z : ZMod N, e396_APweight P D z ≠ 0 → Nat.Prime z.val ∧ Nat.sqrt N < z.val) := by
  have hl := Real.log_nonneg (by exact_mod_cast hD : 1 ≤ (D:ℝ))
  have hL := Real.log_le_log (by positivity : 0 < (D:ℝ)) (by exact_mod_cast hm : (D:ℝ) ≤ N)
  refine ⟨?_,?_,?_⟩
  · intro z
    unfold e396_APweight
    split <;> positivity
  · intro z
    unfold e396_APweight
    split
    · next hz =>
      have hzD : (D:ℝ) ≤ z.val := by exact_mod_cast (hP z.val hz).2.1
      refine le_trans ?_ hL
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity : 0 < (D:ℝ)) hzD), mul_comm]
      exact mul_le_mul_of_nonneg_left hzD hl
    · exact hl.trans hL
  · intro z hz
    have hmz : z.val ∈ P := by
      by_contra hn
      simp [e396_APweight, hn] at hz
    exact ⟨(hP _ hmz).1, (Nat.sqrt_lt.mpr (by simpa only [sq] using hm')).trans_le (hP _ hmz).2.1⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_APweight_expect (P : Finset ℕ) (D : ℕ)
    (hm : 2*D ≤ N) (hP : ∀ p ∈ P, Nat.Prime p ∧ D ≤ p ∧ p < 2*D)
    (H : ZMod N → ℝ) :
    (𝔼 z, e396_APweight P D z * H z) =
      ((D:ℝ) / N * Real.log D) * ∑ p ∈ P, (1 / (p:ℝ)) * H p := by
  have hv (p : ℕ) (hp : p ∈ P) : (p : ZMod N).val = p :=
    (ZMod.val_natCast N p).trans (Nat.mod_eq_of_lt ((hP _ hp).2.2.trans_le hm))
  rw [expect_eq_sum_div_card, card_univ, ZMod.card]
  simp only [e396_APweight, ite_mul, zero_mul, ← sum_filter]
  rw [sum_div, mul_sum]
  apply sum_bij (fun z _ => z.val)
  · intro z hz
    exact (mem_filter.mp hz).2
  · intro z _ z' _ hz
    simpa using congrArg (fun t : ℕ => (t:ZMod N)) hz
  · intro p hp
    exact ⟨p, mem_filter.mpr ⟨mem_univ _, (hv p hp).symm ▸ hp⟩, hv p hp⟩
  · intro z _
    rw [ZMod.natCast_zmod_val]
    ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_APshape (u : ℤ) (B D : ℕ) (a : ℤ) (b : ι → ℤ)
    (f : ℤ → ℝ) (g : ι → ℤ → ℝ) (z d : ZMod N) : ℝ :=
  e396_cyclic_ext N (Ico u (u+D)) (fun _ => 1) z *
    (e396_cyclic_ext N (e396_APwin u B D) f (z + a*d) *
      ∏ i, e396_cyclic_ext N (e396_APwin u B D) (g i) (z + b i*d))

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_APshape_expect (u : ℤ) (B D : ℕ)
    (hD : 0 < D) (hN : 2*((4*B+1)*D) ≤ N)
    (a : ℤ) (b : ι → ℤ) (ha : |a| ≤ B) (hb : ∀ i, |b i| ≤ B)
    (f : ℤ → ℝ) (g : ι → ℤ → ℝ) (p : ℕ) (hp : p < 2*D) :
    (𝔼 z : ZMod N, e396_APshape u B D a b f g z p) =
      (D:ℝ) / N * 𝔼 n ∈ Ico u (u+D), f (n+a*p) * ∏ i, g i (n+b i*p) := by
  let I := Ico u (u+D)
  have hc : I.card = D := by simp [I, Int.card_Ico]
  let H (z : ZMod N) := e396_cyclic_ext N (e396_APwin u B D) f (z + a*p) *
      ∏ i, e396_cyclic_ext N (e396_APwin u B D) (g i) (z + b i*p)
  have ht := e396_cyclic_test N I ⟨u, by simp [I, hD]⟩ (fun _ => 1) H
  rw [hc] at ht
  refine ht.trans ?_
  congr 1
  apply expect_congr rfl
  intro n hn
  have he (c : ℤ) (h : |c| ≤ B) (F : ℤ → ℝ) :
      e396_cyclic_ext N (e396_APwin u B D) F (n + c*(p:ZMod N)) = F (n+c*p) := by
    simpa only [e396_APwin, Int.cast_add, Int.cast_mul, Int.cast_natCast] using
      e396_cyclic_ext_apply N _ (u-2*B*D) hN F _ (e396_APwin_mem u B D p hp c n h hn)
  simp only [one_mul, H, he a ha f, fun i => he (b i) (hb i) (g i)]

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_APshape_pair (P : Finset ℕ) (u : ℤ) (B D : ℕ)
    (hD : 0 < D) (hN : 2*((4*B+1)*D) ≤ N)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ D ≤ p ∧ p < 2*D)
    (a : ℤ) (b : ι → ℤ) (ha : |a| ≤ B) (hb : ∀ i, |b i| ≤ B)
    (f : ℤ → ℝ) (g : ι → ℤ → ℝ) :
    (𝔼 z : ZMod N, 𝔼 d, e396_APweight P D d * e396_APshape u B D a b f g z d) =
      ((D:ℝ) / N)^2 * (Real.log D * e396_APsum P D u a b f g) := by
  have hm : 2*D ≤ N := by rw [Nat.add_mul, one_mul] at hN; omega
  rw [expect_comm]
  simp only [← mul_expect]
  rw [e396_APweight_expect P D hm hP]
  have he : (∑ p ∈ P, (1 / (p:ℝ)) * 𝔼 z : ZMod N, e396_APshape u B D a b f g z p) =
      (D:ℝ) / N * e396_APsum P D u a b f g := by
    rw [e396_APsum, mul_sum]
    apply sum_congr rfl
    intro p hp
    rw [e396_APshape_expect u B D hD hN a b ha hb f g p (hP p hp).2.2]
    ring
  rw [he]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_APcyclic [Fact (Nat.Prime N)] (P : Finset ℕ) (u : ℤ) (B D : ℕ)
    (hD : 0 < D) (hN : 2*((4*B+1)*D) ≤ N)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ D ≤ p ∧ p < 2*D)
    (a : ℤ) (b : ι → ℤ) (ha : |a| ≤ B) (hb : ∀ i, |b i| ≤ B)
    (ha₀ : a ≠ 0) (hab : ∀ i, a ≠ b i)
    (f : ℤ → ℝ) (g : ι → ℤ → ℝ) (hg : ∀ i x, |g i x| ≤ 1) :
    |((D:ℝ) / N)^2 * (Real.log D * e396_APsum P D u a b f g)| ^ (2 ^ (Fintype.card ι + 2)) ≤
      e396_full_cube (Option (Option ι)) (e396_cyclic_ext N (e396_APwin u B D) f) *
      e396_full_cube (Option (Option ι)) (e396_APweight (N:=N) P D) := by
  let I := Ico u (u+D)
  let J := e396_APwin u B D
  let F := e396_cyclic_ext N J f
  let W := e396_APweight (N:=N) P D
  let G (i : Option ι) := Option.elim i (e396_cyclic_ext N I (fun _ => 1))
    (fun j => e396_cyclic_ext N J (g j))
  let C (i : Option ι) := Option.elim i (0:ZMod N) (fun j => (b j : ZMod N))
  have hm : 2*D ≤ N := by rw [Nat.add_mul, one_mul] at hN; omega
  have hB : 2*B < N := by
    have hh := Nat.mul_le_mul_left (4*B+1) hD
    rw [Nat.mul_one] at hh
    omega
  have hG : ∀ i z, |G i z| ≤ 1 := by
    rintro (_|i) z
    · exact e396_cyclic_ext_bound N D u hm (fun _ => 1) (by simp) z
    · exact e396_cyclic_ext_bound N _ (u-2*B*D) hN (g i) (hg i) z
  have hC : ∀ i, (a : ZMod N) ≠ C i := by
    have hj (c : ℤ) (h : |c| ≤ B) (hac : a ≠ c) : (a : ZMod N) ≠ (c : ZMod N) := by
      intro he
      have e : ((a + B : ℤ) : ZMod N) = ((c + B : ℤ) : ZMod N) := by rw [Int.cast_add, he, Int.cast_add]
      rw [abs_le] at ha h
      rw [ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt (by omega) (by omega),
        Int.emod_eq_of_lt (by omega) (by omega)] at e
      exact hac (by omega)
    rintro (_|i)
    · simpa only [C, Option.elim_none, Int.cast_zero] using hj 0 (by simp) ha₀
    exact hj (b i) (hb i) (hab i)
  have he (z d : ZMod N) :
      W d * (F (z + a*d) * ∏ i, G i (z + C i*d)) =
      e396_APweight P D d * e396_APshape u B D a b f g z d := by
    simp only [Fintype.prod_option, G, C, Option.elim_none, Option.elim_some,
      zero_mul, add_zero, W, F, J, I, e396_APshape]
    ring
  have hc := e396_prime_cs (a:ZMod N) C hC F W G hG
  simp only [he, Fintype.card_option] at hc
  rw [e396_APshape_pair P u B D hD hN hP a b ha hb f g] at hc
  exact hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_AProot_le (u : ℤ) (B D : ℕ) (hD : 0 < D) (hN : 2*((4*B+1)*D) ≤ N) (f : ℤ → ℝ) :
    e396_full_cube (Option ι) (e396_cyclic_ext N (e396_APwin u B D) f) ≤
      e396_interval_cube (Option ι) (e396_APwin u B D) (fun _ => f) := by
  let L := (4*B+1)*D
  have hL : 0 < L := by unfold L; positivity
  have h' := e396_cube_cyclic_interval (ι := Option ι) N L (u-2*B*D) hL hN (fun _ => f)
  rw [powerset_univ] at h'
  rw [e396_full_cube_eval]
  refine h'.trans_le ?_
  have hN' : L ≤ N := by unfold L; omega
  have hr : (L:ℝ) / N ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN') (by positivity)
  exact mul_le_of_le_one_left (e396_interval_cube_nonneg (Option ι) L (u-2*B*D) hL f)
    (pow_le_one₀ (by positivity) hr)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_APnormalization {D : ℕ} {x y C K : ℝ} (k : ℕ) (hD : 0 < D)
    (hN : (N:ℝ) ≤ C*D) (hy : |((D:ℝ) / N)^2 * x|^k ≤ y * K) :
    |x|^k ≤ (C^2)^k * K * y := by
  have hN' : (0:ℝ) < N := by exact_mod_cast (NeZero.pos _)
  have hc : (N:ℝ) / D ≤ C := (div_le_iff₀ (by positivity : 0 < (D:ℝ))).mpr hN
  have hi : |x| ≤ C^2 * |((D:ℝ) / N)^2 * x| := calc
    _ = ((N:ℝ) / D)^2 * |((D:ℝ) / N)^2 * x| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ((D:ℝ) / N))]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc _) (abs_nonneg _)
  refine (pow_le_pow_left₀ (abs_nonneg _) hi k).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ (C^2)^k)).trans_eq (by ring)

                                                                             
                                                                              
                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_prime_dyadic (ι : Type*) [Fintype ι] [DecidableEq ι] (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℕ in atTop,
      ∀ (P : Finset ℕ) (u a : ℤ) (b : ι → ℤ) (f : ℤ → ℝ) (g : ι → ℤ → ℝ),
      (∀ p ∈ P, Nat.Prime p ∧ D ≤ p ∧ p < 2*D) →
      |a| ≤ B → (∀ i, |b i| ≤ B) → a ≠ 0 → (∀ i, a ≠ b i) →
      (∀ i x, |g i x| ≤ 1) →
      |Real.log D * e396_APsum P D u a b f g| ^ (2 ^ (Fintype.card ι + 2)) ≤
        C * e396_interval_cube (Option (Option ι)) (e396_APwin u B D) (fun _ => f) := by
  obtain ⟨K,hK,hs⟩ := e396_prime_weight_cube (Option (Option ι))
  obtain ⟨M,hM⟩ := eventually_atTop.1 hs
  let L := 4 * (4*B + 1)
  have hl : 0 < L := by unfold L; positivity
  let k := 2 ^ (Fintype.card ι + 2)
  refine ⟨((L:ℝ)^2)^k * K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop M, eventually_gt_atTop L] with D hDM hDL
  have hD : 0 < D := hl.trans hDL
  obtain ⟨N, hp, hn, hu⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2*((4*B+1)*D)) (by positivity)
  have : Fact (Nat.Prime N) := ⟨hp⟩
  have hm : D ≤ N := by rw [Nat.add_mul, one_mul] at hn; omega
  have hm₁ : N ≤ L*D := hu.trans_eq (by unfold L; ring)
  have hm₂ : N < D^2 := by rw [sq]; exact hm₁.trans_lt (Nat.mul_lt_mul_of_pos_right hDL hD)
  intro P u a b f g hP ha hb ha₀ hab hg
  obtain ⟨hw₀,hw,hwP⟩ := e396_APweight_properties P D hD hm hm₂ hP
  have hwK := hM N (hDM.trans hm) (e396_APweight P D) hw₀ hw hwP
  have hcyc := e396_APcyclic P u B D hD hn.le hP a b ha hb ha₀ hab f g hg
  have hroot := e396_AProot_le (ι:= Option ι) u B D hD hn.le f
  apply e396_APnormalization (N:=N) k hD (by exact_mod_cast hm₁ : (N:ℝ) ≤ L*(D:ℝ))
  exact hcyc.trans (mul_le_mul hroot hwK (e396_full_cube_nonneg _)
      ((e396_full_cube_nonneg _).trans hroot))
end
end

             
section
open scoped BigOperators
open Finset Filter
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_jensen_real {X : Type*} (S : Finset X) (v : X → ℝ)
    (hv : ∀ x ∈ S, 0 ≤ v x) (h1 : ∑ x ∈ S, v x = 1) (k : ℕ) (f : X → ℝ) :
    |∑ x ∈ S, v x * f x| ^ k ≤ ∑ x ∈ S, v x * |f x| ^ k := by
  have ha : |∑ x ∈ S, v x * f x| ≤ ∑ x ∈ S, v x * |f x| := by
    refine (abs_sum_le_sum_abs _ _).trans_eq ?_
    apply sum_congr rfl
    intro x hx
    rw [abs_mul, abs_of_nonneg (hv x hx)]
  refine (pow_le_pow_left₀ (abs_nonneg _) ha _).trans ?_
  have h : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => x ^ k) := convexOn_pow k
  simpa only [smul_eq_mul] using h.map_sum_le hv h1
    (p := fun x => |f x|) (fun x _ => Set.mem_Ici.mpr (abs_nonneg _))

                                                                             
                                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_prime_sliding (ι : Type*) [Fintype ι] [DecidableEq ι] (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℕ in atTop,
      ∀ (P : Finset ℕ) (a : ℤ) (b : ι → ℤ) (f : ℤ → ℝ) (g : ι → ℤ → ℝ),
      (∀ p ∈ P, Nat.Prime p ∧ D ≤ p ∧ p < 2*D) →
      |a| ≤ B → (∀ i, |b i| ≤ B) → a ≠ 0 → (∀ i, a ≠ b i) →
      (∀ i x, |g i x| ≤ 1) →
      ∀ (S : Finset ℤ) (v : ℤ → ℝ), (∀ x ∈ S, 0 ≤ v x) → (∑ x ∈ S, v x = 1) →
      |Real.log D * ∑ u ∈ S, v u * e396_APsum P D u a b f g| ^ (2 ^ (Fintype.card ι + 2)) ≤
        C * ∑ u ∈ S, v u * e396_interval_cube (Option (Option ι)) (e396_APwin u B D) (fun _ => f) := by
  obtain ⟨C,hC,h⟩ := e396_prime_dyadic ι B
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with D hD
  intro P a b f g hP ha hb ha₀ hab hg S v hv h1
  let k := 2 ^ (Fintype.card ι + 2)
  have he := e396_jensen_real S v hv h1 k (fun u => Real.log D * e396_APsum P D u a b f g)
  simp_rw [← mul_assoc, mul_comm (v _) (Real.log D), mul_assoc, ← mul_sum] at he
  refine he.trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro u hu
  exact (mul_le_mul_of_nonneg_left (hD P u a b f g hP ha hb ha₀ hab hg) (hv _ hu)).trans_eq (by ring)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_slide_translate (D : ℕ) (hD : 0 < D) (S : Finset ℤ) (v F : ℤ → ℝ)
    (ε : ℝ) (he : ∀ t ∈ Ico (0:ℤ) D, |∑ n ∈ S, v n * (F n - F (n+t))| ≤ ε) :
    |(∑ n ∈ S, v n * F n) - ∑ n ∈ S, v n * 𝔼 m ∈ Ico n (n+D), F m| ≤ ε := by
  let U := Ico (0:ℤ) D
  have hu : U.Nonempty := ⟨0, by simp [U,hD]⟩
  have hh (n : ℤ) : (𝔼 m ∈ Ico n (n+D), F m) = 𝔼 t ∈ U, F (n+t) := by
    simp only [U, expect_eq_sum_div_card, Int.card_Ico, add_sub_cancel_left, sub_zero]
    simp_rw [add_comm n _]
    rw [sum_Ico_add', zero_add]
  have hi : (∑ n ∈ S, v n * F n) - ∑ n ∈ S, v n * 𝔼 m ∈ Ico n (n+D), F m =
      𝔼 t ∈ U, ∑ n ∈ S, v n * (F n - F (n+t)) := by
    simp only [hh, expect_sum_comm, ← mul_expect, expect_sub_distrib, expect_const hu,
      mul_sub, sum_sub_distrib]
  rw [hi]
  exact (Finset.abs_expect_le _ _).trans (expect_le hu he)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_dyadic_mass (P : Finset ℕ) (D : ℕ) (hD : 0 < D)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ D ≤ p ∧ p < 2*D) :
    (∑ p ∈ P, 1 / (p:ℝ)) ≤ 1 := by
  have hsub : P ⊆ Ico D (2*D) := fun p hp => mem_Ico.mpr (hP _ hp).2
  have hcard : P.card ≤ D := by
    have hh := card_le_card hsub
    rw [Nat.card_Ico] at hh
    omega
  calc
    _ ≤ ∑ _p ∈ P, 1 / (D:ℝ) := sum_le_sum (fun p hp =>
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (hP _ hp).2.1))
    _ = (P.card : ℝ) / D := by simp [div_eq_mul_inv]
    _ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hcard) (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_translate_dyadic (P : Finset ℕ) (D : ℕ) (hD : 0 < D)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ D ≤ p ∧ p < 2*D)
    (S : Finset ℤ) (v : ℤ → ℝ) (F : ℕ → ℤ → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (he : ∀ p ∈ P, ∀ t ∈ Ico (0:ℤ) D, |∑ n ∈ S, v n * (F p n - F p (n+t))| ≤ ε) :
    |(∑ p ∈ P, (1/(p:ℝ)) * ∑ n ∈ S, v n * F p n) -
      ∑ n ∈ S, v n * ∑ p ∈ P, (1/(p:ℝ)) * 𝔼 m ∈ Ico n (n+D), F p m| ≤ ε := by
  let G (p : ℕ) (n : ℤ) := 𝔼 m ∈ Ico n (n+D), F p m
  have hh : (∑ n ∈ S, v n * ∑ p ∈ P, (1/(p:ℝ)) * G p n) =
      ∑ p ∈ P, (1/(p:ℝ)) * ∑ n ∈ S, v n * G p n := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro n _
    ring
  change |(∑ p ∈ P, (1/(p:ℝ)) * ∑ n ∈ S, v n * F p n) -
      ∑ n ∈ S, v n * ∑ p ∈ P, (1/(p:ℝ)) * G p n| ≤ ε
  rw [hh, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ P, (1/(p:ℝ)) * ε := by
      apply sum_le_sum
      intro p hp
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1/(p:ℝ))]
      exact mul_le_mul_of_nonneg_left (e396_slide_translate D hD S v (F p) ε (he p hp))
        (by positivity)
    _ ≤ ε := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left hε (e396_dyadic_mass P D hD hP)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_AProw {ι : Type*} [Fintype ι] (a : ℤ) (b : ι → ℤ)
    (f : ℤ → ℝ) (g : ι → ℤ → ℝ) (p : ℕ) (n : ℤ) : ℝ :=
  f (n+a*p) * ∏ i, g i (n+b i*p)

                                                                          
                                                                         
                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_prime_correlation (ι : Type*) [Fintype ι] [DecidableEq ι] (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℕ in atTop,
      ∀ (P : Finset ℕ) (a : ℤ) (b : ι → ℤ) (f : ℤ → ℝ) (g : ι → ℤ → ℝ),
      (∀ p ∈ P, Nat.Prime p ∧ D ≤ p ∧ p < 2*D) →
      |a| ≤ B → (∀ i, |b i| ≤ B) → a ≠ 0 → (∀ i, a ≠ b i) →
      (∀ i x, |g i x| ≤ 1) →
      ∀ (S : Finset ℤ) (v : ℤ → ℝ), (∀ x ∈ S, 0 ≤ v x) → (∑ x ∈ S, v x = 1) →
      ∀ ε : ℝ, 0 ≤ ε →
      (∀ p ∈ P, ∀ t ∈ Ico (0:ℤ) D, |∑ n ∈ S,
         v n * (e396_AProw a b f g p n - e396_AProw a b f g p (n+t))| ≤ ε) →
      (max (|Real.log D * ∑ p ∈ P, (1/(p:ℝ)) * ∑ n ∈ S, v n * e396_AProw a b f g p n|
              - Real.log D * ε) 0) ^ (2 ^ (Fintype.card ι + 2)) ≤
        C * ∑ u ∈ S, v u * e396_interval_cube (Option (Option ι)) (e396_APwin u B D) (fun _ => f) := by
  obtain ⟨C,hC,h⟩ := e396_prime_sliding ι B
  refine ⟨C,hC,?_⟩
  filter_upwards [h, eventually_gt_atTop (0:ℕ)] with D hD hpos
  intro P a b f g hP ha hb ha₀ hab hg S v hv h1 ε hε he
  let x := ∑ p ∈ P, (1/(p:ℝ)) * ∑ n ∈ S, v n * e396_AProw a b f g p n
  let y := ∑ n ∈ S, v n * e396_APsum P D n a b f g
  have hh : |x - y| ≤ ε :=
    e396_translate_dyadic P D hpos hP S v (e396_AProw a b f g) ε hε he
  have hl := Real.log_nonneg (by exact_mod_cast hpos : 1 ≤ (D:ℝ))
  have hi : max (|Real.log D * x| - Real.log D * ε) 0 ≤ |Real.log D * y| := by
    apply max_le _ (abs_nonneg _)
    rw [abs_mul, abs_mul, abs_of_nonneg hl, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith [abs_sub_abs_le_abs_sub x y]) hl
  exact (pow_le_pow_left₀ (le_max_right _ _) hi _).trans (hD P a b f g hP ha hb ha₀ hab hg S v hv h1)
end
end

           
section
open scoped BigOperators
open Finset Filter Topology
noncomputable section

                                                                      
                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_avg_jensen (A : (ℤ → ℝ) →ₗ[ℝ] ℝ) (hA : Monotone A) (h1 : A 1 = 1)
    (k : ℕ) (f : ℤ → ℝ) :
    |A f| ^ (2^k) ≤ A (fun x => |f x| ^ (2^k)) := by
  have hc (z : ℝ) : A (fun _ => z) = z := by
    rw [show (fun _ : ℤ => z) = z • (1:ℤ → ℝ) by ext; simp, map_smul, h1, smul_eq_mul, mul_one]
  induction k generalizing f with
  | zero =>
    simp only [pow_zero, pow_one]
    rw [abs_le]
    constructor
    · rw [neg_le, ← map_neg]
      exact hA (fun x => neg_le_abs _)
    · exact hA (fun x => le_abs_self _)
  | succ k ih =>
    let g (x : ℤ) := (f x)^2
    have hh : A ((2 * A f) • f - (fun _ => (A f)^2)) ≤ A g := by
      apply hA
      intro x
      simp only [g, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [sq_nonneg (f x - A f)]
    rw [map_sub, map_smul, smul_eq_mul, hc] at hh
    have hv : |A f|^2 ≤ |A g| := by
      rw [sq_abs]
      linarith [le_abs_self (A g)]
    simp only [pow_succ' (2:ℕ) k, pow_mul, sq_abs]
    have h := (pow_le_pow_left₀ (sq_nonneg _) (by rwa [sq_abs] at hv : (A f)^2 ≤ |A g|) (2^k)).trans (ih g)
    simpa only [g, abs_pow, sq_abs] using h

                                                                      
                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_prime_dyadic_avg (ι : Type*) [Fintype ι] [DecidableEq ι] (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℕ in atTop,
      ∀ (P : Finset ℕ) (a : ℤ) (b : ι → ℤ) (f : ℤ → ℝ) (g : ι → ℤ → ℝ),
      (∀ p ∈ P, Nat.Prime p ∧ D ≤ p ∧ p < 2*D) →
      |a| ≤ B → (∀ i, |b i| ≤ B) → a ≠ 0 → (∀ i, a ≠ b i) →
      (∀ i x, |g i x| ≤ 1) →
      ∀ A : (ℤ → ℝ) →ₗ[ℝ] ℝ, Monotone A → A 1 = 1 →
      |Real.log D * A (fun u => e396_APsum P D u a b f g)| ^ (2 ^ (Fintype.card ι + 2)) ≤
        C * A (fun u => e396_interval_cube (Option (Option ι)) (e396_APwin u B D) (fun _ => f)) := by
  obtain ⟨C,hC,h⟩ := e396_prime_dyadic ι B
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with D hD
  intro P a b f g hP ha hb ha₀ hab hg A hA h1
  let R (u : ℤ) := e396_APsum P D u a b f g
  let U (u : ℤ) := e396_interval_cube (Option (Option ι)) (e396_APwin u B D) (fun _ => f)
  let k := Fintype.card ι + 2
  have hi := e396_avg_jensen A hA h1 k (Real.log D • R)
  rw [map_smul, smul_eq_mul] at hi
  refine hi.trans ?_
  rw [← smul_eq_mul, ← map_smul]
  exact hA (fun u => hD P u a b f g hP ha hb ha₀ hab hg)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_avg_finsum {X : Type*} (A : (ℤ → ℝ) →ₗ[ℝ] ℝ)
    (S : Finset X) (v : X → ℝ) (F : ℤ → X → ℝ) :
    A (fun n => ∑ x ∈ S, v x * F n x) = ∑ x ∈ S, v x * A (fun n => F n x) := by
  let G (x : X) := v x • (fun n => F n x)
  have he : (fun n => ∑ x ∈ S, v x * F n x) = ∑ x ∈ S, G x := by
    ext n
    simp [G, Finset.sum_apply]
  simp only [he, map_sum, G, map_smul, smul_eq_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_avg_translate (A : (ℤ → ℝ) →ₗ[ℝ] ℝ) (D : ℕ) (hD : 0 < D)
    (F : ℤ → ℝ) (ε : ℝ)
    (he : ∀ t ∈ Ico (0:ℤ) D, |A F - A (fun n => F (n+t))| ≤ ε) :
    |A F - A (fun n => 𝔼 m ∈ Ico n (n+D), F m)| ≤ ε := by
  let T := Ico (0:ℤ) D
  have ht : T.Nonempty := ⟨0, by simp [T,hD]⟩
  have hh (n : ℤ) : (𝔼 m ∈ Ico n (n+D), F m) = ∑ t ∈ T, (D:ℝ)⁻¹ * F (n+t) := by
    rw [expect_eq_sum_div_card, ← mul_sum, mul_comm, ← div_eq_mul_inv]
    simp only [T, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]
    simp_rw [add_comm n _]
    rw [sum_Ico_add', zero_add]
  simp only [hh, e396_avg_finsum]
  have hi : A F - ∑ t ∈ T, (D:ℝ)⁻¹ * A (fun n => F (n+t)) =
      𝔼 t ∈ T, (A F - A (fun n => F (n+t))) := by
    rw [expect_sub_distrib, expect_const ht, expect_eq_sum_div_card, ← mul_sum, mul_comm, ← div_eq_mul_inv]
    simp [T, Int.card_Ico]
  rw [hi]
  exact (Finset.abs_expect_le _ _).trans (expect_le ht he)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_avg_translate_dyadic (P : Finset ℕ) (D : ℕ) (hD : 0 < D)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ D ≤ p ∧ p < 2*D)
    (A : (ℤ → ℝ) →ₗ[ℝ] ℝ) (F : ℕ → ℤ → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (he : ∀ p ∈ P, ∀ t ∈ Ico (0:ℤ) D, |A (F p) - A (fun n => F p (n+t))| ≤ ε) :
    |(∑ p ∈ P, (1/(p:ℝ)) * A (F p)) -
      A (fun n => ∑ p ∈ P, (1/(p:ℝ)) * 𝔼 m ∈ Ico n (n+D), F p m)| ≤ ε := by
  rw [e396_avg_finsum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ P, (1/(p:ℝ)) * ε := by
      apply sum_le_sum
      intro p hp
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1/(p:ℝ))]
      exact mul_le_mul_of_nonneg_left (e396_avg_translate A D hD (F p) ε (he p hp))
        (by positivity)
    _ ≤ ε := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left hε (e396_dyadic_mass P D hD hP)

                                                                           
                                                                        
                                                                         
                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_prime_avg_tendsto
    {ι J : Type*} [Fintype ι] [DecidableEq ι] {l : Filter J}
    (A : J → (ℤ → ℝ) →ₗ[ℝ] ℝ) (hA : ∀ j, Monotone (A j)) (h1 : ∀ j, A j 1 = 1)
    (B : ℕ) (D : J → ℕ) (P : J → Finset ℕ) (hD : Tendsto D l atTop)
    (hP : ∀ᶠ j in l, ∀ p ∈ P j, Nat.Prime p ∧ D j ≤ p ∧ p < 2 * D j)
    (a : ℤ) (b : ι → ℤ) (ha : |a| ≤ B) (hb : ∀ i, |b i| ≤ B)
    (ha₀ : a ≠ 0) (hab : ∀ i, a ≠ b i)
    (f : J → ℤ → ℝ) (g : J → ι → ℤ → ℝ) (hg : ∀ j i x, |g j i x| ≤ 1)
    (ε : J → ℝ) (hε : ∀ j, 0 ≤ ε j)
    (hE : Tendsto (fun j => Real.log (D j) * ε j) l (𝓝 0))
    (he : ∀ᶠ j in l, ∀ p ∈ P j, ∀ t ∈ Ico (0:ℤ) (D j),
      |A j (e396_AProw a b (f j) (g j) p) -
        A j (fun n => e396_AProw a b (f j) (g j) p (n+t))| ≤ ε j)
    (hU : Tendsto (fun j => A j (fun u =>
      e396_interval_cube (Option (Option ι)) (e396_APwin u B (D j)) (fun _ => f j))) l (𝓝 0)) :
    Tendsto (fun j => Real.log (D j) *
      ∑ p ∈ P j, (1/(p:ℝ)) * A j (e396_AProw a b (f j) (g j) p)) l (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := e396_prime_dyadic_avg ι B
  have hc := hU.const_mul C
  rw [mul_zero] at hc
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let k := 2 ^ (Fintype.card ι + 2)
  have ht := hc.eventually (gt_mem_nhds (by positivity : 0 < (δ/2)^k))
  have hs := hE.eventually (gt_mem_nhds (by positivity : 0 < δ/2))
  filter_upwards [hD.eventually h, hP, ht, hs, he,
    hD.eventually (eventually_gt_atTop (0:ℕ))] with j hj hp hu hεj he' hd
  let x := ∑ p ∈ P j, (1/(p:ℝ)) * A j (e396_AProw a b (f j) (g j) p)
  let y := A j (fun u => e396_APsum (P j) (D j) u a b (f j) (g j))
  have hy : |Real.log (D j) * y|^k < (δ/2)^k :=
    (hj _ a b (f j) (g j) hp ha hb ha₀ hab (hg j) (A j) (hA j) (h1 j)).trans_lt hu
  have hy' : |Real.log (D j) * y| < δ/2 := by
    by_contra! hne
    exact (not_lt_of_ge (pow_le_pow_left₀ (by positivity) hne k)) hy
  have he'' : |x - y| ≤ ε j :=
    e396_avg_translate_dyadic _ _ hd hp (A j) (e396_AProw a b (f j) (g j)) _ (hε j) he'
  have hl := Real.log_nonneg (by exact_mod_cast hd : 1 ≤ (D j:ℝ))
  have hx : |Real.log (D j) * x| - |Real.log (D j) * y| < δ/2 := by
    apply lt_of_le_of_lt (abs_sub_abs_le_abs_sub _ _)
    rw [← mul_sub, abs_mul, abs_of_nonneg hl]
    exact (mul_le_mul_of_nonneg_left he'' hl).trans_lt hεj
  change dist (Real.log (D j) * x) 0 < δ
  rw [Real.dist_eq, sub_zero]
  linarith
end
end

               
section
open scoped BigOperators
open Finset Function

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_box_shift_scaled (T h : ℕ) (hT : 0 < T)
    (F : (ι → ℤ) → ℝ) (M : ℝ) (hM : 0 < M) (hF : ∀ y, |F y| ≤ M)
    (r : ι → Ico (0 : ℤ) h) :
    |(𝔼 y : ι → Ico (0 : ℤ) T, F (fun i => (y i).val)) -
      (𝔼 y : ι → Ico (0 : ℤ) T, F (fun i => (y i).val + (r i).val))| ≤
      M * ((Fintype.card ι : ℝ) * (2 * h / T)) := by
  have hb : ∀ y, |F y / M| ≤ 1 := by
    intro y
    rw [abs_div, abs_of_pos hM]
    exact (div_le_one hM).mpr (hF y)
  have he := e396_box_shift T h hT (fun y => F y / M) hb r
  rw [← Finset.expect_div, ← Finset.expect_div, ← sub_div, abs_div, abs_of_pos hM,
    div_le_iff₀ hM, mul_comm _ M] at he
  exact he

                                                                               
                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mask_step (P Q R S : Prop) [Decidable P] [Decidable Q] [Decidable R] [Decidable S]
    (hp : P → R) (hq : S → Q) (M a : ℝ) (ha : |a| ≤ M) :
    (if R ∧ S then a else 0) ≤ (if P ∧ Q then a else 0) + M *
      (((if R then (1 : ℝ) else 0) - (if S then 1 else 0)) -
       ((if P then (1 : ℝ) else 0) - (if Q then 1 else 0))) := by
  have hab := abs_le.mp ha
  have hM := (abs_nonneg a).trans ha
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> by_cases hS : S <;>
    simp_all only [ite_eq_left, ite_eq_right, and_self, and_false,
      and_true, not_false_eq_true, implies_true] <;> linarith

                                                                              
                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mask_upper (T h : ℕ) (hT : 0 < T) (hh : 0 < h)
    (A B : (ι → ℤ) → Prop) [DecidablePred A] [DecidablePred B]
    (hA : Monotone A) (hB : Antitone B)
    (F : (ι → ℤ) → ℝ) (M η : ℝ) (hM : 0 < M) (hη : 0 ≤ η)
    (hF : ∀ y, |F y| ≤ M)
    (hshort : ∀ y : ι → ℤ,
      (𝔼 r : ι → Ico (0 : ℤ) h, F (fun i => y i + (r i).val)) ≤ η) :
    (𝔼 y : ι → Ico (0 : ℤ) T, if A (fun i => (y i).val) ∧ B (fun i => (y i).val)
      then F (fun i => (y i).val) else 0) ≤
      η + 2 * M * ((Fintype.card ι : ℝ) * (2 * h / T)) := by
  let I := Ico (0 : ℤ) T
  let J := Ico (0 : ℤ) h
  have : Nonempty I := ⟨⟨0, by simp [I, hT]⟩⟩
  have : Nonempty J := ⟨⟨0, by simp [J, hh]⟩⟩
  let δ := (Fintype.card ι : ℝ) * (2 * h / T)
  let v (y : ι → I) : ι → ℤ := fun i => (y i).val
  let u (y : ι → I) (r : ι → J) : ι → ℤ := fun i => (y i).val + (r i).val
  let Q (z : ι → ℤ) := if A z ∧ B z then F z else 0
  let W (z : ι → ℤ) := (if A z then (1 : ℝ) else 0) - (if B z then 1 else 0)
  let R (y : ι → I) (r : ι → J) := if A (v y) ∧ B (v y) then F (u y r) else 0
  have hQ : ∀ z, |Q z| ≤ M := by
    intro z
    unfold Q
    split
    · exact hF _
    · rw [abs_zero]; exact hM.le
  have hW : ∀ z, |W z| ≤ 1 := by
    intro z
    unfold W
    split_ifs <;> norm_num
  have hstep : ∀ r : ι → J, (𝔼 y, Q (v y)) ≤ (𝔼 y, R y r) + 2 * M * δ := by
    intro r
    have hu : ∀ y, v y ≤ u y r :=
      fun y i => le_add_of_nonneg_right (mem_Ico.mp (r i).property).1
    have he : (𝔼 y, Q (u y r)) ≤ 𝔼 y, (R y r + M * (W (u y r) - W (v y))) := by
      exact Finset.expect_le_expect fun y _ => e396_mask_step _ _ _ _ (hA (hu y)) (hB (hu y))
        M _ (hF (u y r))
    rw [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_sub_distrib] at he
    have hp : (𝔼 y, Q (v y)) - (𝔼 y, Q (u y r)) ≤ M * δ :=
      (abs_le.mp (e396_box_shift_scaled T h hT Q M hM hQ r)).2
    have hw : -δ ≤ (𝔼 y, W (v y)) - (𝔼 y, W (u y r)) :=
      (abs_le.mp (e396_box_shift T h hT W hW r)).1
    linarith only [he, hp, mul_le_mul_of_nonneg_left hw hM.le]
  have hbox : (𝔼 r, 𝔼 y, R y r) ≤ η := by
    rw [Finset.expect_comm]
    apply Finset.expect_le univ_nonempty
    intro y _
    by_cases hgood : A (v y) ∧ B (v y)
    · simp only [R, ite_eq_left hgood]
      exact hshort (v y)
    · simp only [R, ite_eq_right hgood, Finset.expect_const_zero]
      exact hη
  have hm := Finset.expect_le_expect (s := univ) (fun r _ => hstep r)
  rw [Finset.expect_add_distrib, Fintype.expect_const, Fintype.expect_const] at hm
  exact hm.trans (add_le_add hbox le_rfl)

end
end

                 
section
open scoped BigOperators
open Finset Function

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_vertex_mono (b : ℤ) (U : Finset ι) :
    Monotone (fun y : ι → ℤ => e396_vertex b y U) := by
  intro y z hyz
  exact add_le_add le_rfl (Finset.sum_le_sum (fun i _ => sub_le_sub (hyz i) le_rfl))

omit [Fintype ι] [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_vertex_shift (b : ℤ) (y t : ι → ℤ) (U : Finset ι) :
    e396_vertex b (fun i => y i + t i) U =
      (b + ∑ i ∈ U, t i) + ∑ i ∈ U, (y i - b) := by
  have he : ∀ i, y i + t i - b = t i + (y i - b) := by intro i; ring
  simp only [e396_vertex, he, sum_add_distrib, add_assoc]

                                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mixed_product (T : ℕ) (n b : ℤ) (y : ι → ℤ) (f g : ℤ → ℝ) :
    (∏ U ∈ (univ : Finset ι).powerset, if e396_vertex b y U ∈ Ico (0 : ℤ) T then
      (if U = ∅ then f (n + e396_vertex b y U) else g (n + e396_vertex b y U)) else 0) =
      if (∀ U, 0 ≤ e396_vertex b y U) ∧ (∀ U, e396_vertex b y U < T) then
        f (n+b) * ∏ U ∈ (univ : Finset ι).powerset.erase ∅, g (n + e396_vertex b y U)
      else 0 := by
  by_cases h : (∀ U, 0 ≤ e396_vertex b y U) ∧ (∀ U, e396_vertex b y U < T)
  · have hU : ∀ U, e396_vertex b y U ∈ Ico (0 : ℤ) T :=
      fun U => mem_Ico.mpr ⟨h.1 U, h.2 U⟩
    simp only [ite_eq_left h, ite_eq_left (hU _)]
    rw [← Finset.mul_prod_erase _ _ (show (∅ : Finset ι) ∈ (univ : Finset ι).powerset by simp)]
    have he : e396_vertex b y ∅ = b := by simp [e396_vertex]
    rw [ite_eq_left rfl, he]
    congr 1
    apply Finset.prod_congr rfl
    intro U hU'
    exact ite_eq_right (mem_erase.mp hU').1
  · have hn : ∃ U, e396_vertex b y U ∉ Ico (0 : ℤ) T := by
      by_contra! hU
      exact h ⟨fun U => (mem_Ico.mp (hU U)).1, fun U => (mem_Ico.mp (hU U)).2⟩
    obtain ⟨U, hU⟩ := hn
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (show U ∈ (univ : Finset ι).powerset by simp) (ite_eq_right hU)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_mixed_cube (ι : Type*) [Fintype ι] [DecidableEq ι]
    (T : ℕ) (f g : ℤ → ℝ) (n : ℤ) : ℝ :=
  e396_interval_cube ι (Ico (0 : ℤ) T)
    (fun U z => if U = ∅ then f (n+z) else g (n+z))

                                                                             
                                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mixed_cube_upper (ι : Type*) [Fintype ι] [DecidableEq ι]
    (E : (ℤ → ℝ) →ₗ[ℝ] ℝ) (hmono : Monotone E)
    (T h : ℕ) (hT : 0 < T) (hh : 0 < h) (f g : ℤ → ℝ)
    (M η : ℝ) (hM : 0 < M) (hη : 0 ≤ η) (hg : ∀ z, |g z| ≤ 1)
    (hroot : ∀ b ∈ Ico (0 : ℤ) T, E (fun n => |f (n+b)|) ≤ M)
    (hdual : ∀ b ∈ Ico (0 : ℤ) T, ∀ G : Finset ι → ℤ → ℝ, (∀ U z, |G U z| ≤ 1) →
      E (fun n => f (n+b) * e396_interval_dual univ h G (n+b)) ≤ η) :
    E (e396_mixed_cube ι T f g) ≤
      η + 2 * M * ((Fintype.card ι : ℝ) * (2 * h / T)) := by
  have : Nonempty (Ico (0 : ℤ) T) := ⟨⟨0, by simp [hT]⟩⟩
  let D := (univ : Finset ι).powerset.erase ∅
  unfold e396_mixed_cube e396_interval_cube
  rw [e396_map_expect]
  apply Finset.expect_le univ_nonempty
  intro x _
  rw [e396_map_expect]
  let b := x.val
  let A (y : ι → ℤ) := ∀ U, 0 ≤ e396_vertex b y U
  let B (y : ι → ℤ) := ∀ U, e396_vertex b y U < T
  have hA : Monotone A := fun _ _ h ha U => (ha U).trans (e396_vertex_mono _ U h)
  have hB : Antitone B := fun _ _ h hb U => (e396_vertex_mono _ U h).trans_lt (hb U)
  let F (y : ι → ℤ) := E (fun n => f (n+b) * ∏ U ∈ D, g (n + e396_vertex b y U))
  have hF : ∀ y, |F y| ≤ M := by
    intro y
    refine (e396_linear_abs E hmono _).trans (le_trans ?_ (hroot b x.property))
    apply hmono
    intro n
    dsimp only
    rw [abs_mul, Finset.abs_prod]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hg _))
  have hshort : ∀ y : ι → ℤ,
      (𝔼 r : ι → Ico (0 : ℤ) h, F (fun i => y i + (r i).val)) ≤ η := by
    intro y
    let G (U : Finset ι) (z : ℤ) := g (z + ∑ i ∈ U, (y i - b))
    refine le_trans (le_of_eq ?_) (hdual b x.property G (fun _ _ => hg _))
    unfold e396_interval_dual
    simp only [Finset.mul_expect]
    rw [e396_map_expect]
    apply Finset.expect_congr rfl
    intro r _
    unfold F
    congr 1
    funext n
    congr 1
    apply Finset.prod_congr rfl
    intro U _
    rw [e396_vertex_shift]
    simp only [G, add_assoc]
  refine le_trans (le_of_eq ?_) (e396_mask_upper T h hT hh A B hA hB F M η hM hη hF hshort)
  apply Finset.expect_congr rfl
  intro y _
  let Y : ι → ℤ := fun i => (y i).val
  simp only [e396_mixed_product]
  change E (fun n => if A Y ∧ B Y then
    f (n+b) * ∏ U ∈ D, g (n + e396_vertex b Y U) else 0) =
    if A Y ∧ B Y then F Y else 0
  by_cases hy : A Y ∧ B Y
  · simp only [ite_eq_left hy, F]
  · simp only [ite_eq_right hy]
    exact map_zero E

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_cut01 (C a : ℝ) : ℝ := if |a| ≤ C then a / C else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cut01_bound {C : ℝ} (hC : 0 < C) (a : ℝ) : |e396_cut01 C a| ≤ 1 := by
  unfold e396_cut01
  split
  · rw [abs_div, abs_of_pos hC]
    exact (div_le_one hC).mpr ‹_›
  · simp

                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cut_product {δ : Type*} [DecidableEq δ] (S : Finset δ) (i : δ)
    (hi : i ∈ S) (f : δ → ℝ) (C : ℝ) (hC : 0 < C) :
    (∏ j ∈ S, f j) ≤ C ^ (S.erase i).card *
      (∏ j ∈ S, if j = i then f j else e396_cut01 C (f j)) +
      (∑ j ∈ S, |f j| ^ (S.card + 1)) / C := by
  by_cases h : ∀ j ∈ S.erase i, |f j| ≤ C
  · refine le_add_of_le_of_nonneg (le_of_eq ?_) (by positivity)
    rw [← Finset.mul_prod_erase _ f hi,
      ← Finset.mul_prod_erase _ (fun j => if j = i then f j else e396_cut01 C (f j)) hi,
      ite_eq_left rfl]
    have he : (∏ j ∈ S.erase i, if j = i then f j else e396_cut01 C (f j)) =
        (∏ j ∈ S.erase i, f j) / C ^ (S.erase i).card := by
      rw [← Finset.prod_const, ← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro j hj
      rw [ite_eq_right (mem_erase.mp hj).1, e396_cut01, ite_eq_left (h j hj)]
    rw [he]
    field_simp
  · push Not at h
    obtain ⟨j, hj, hj'⟩ := h
    have hzero : (∏ k ∈ S, if k = i then f k else e396_cut01 C (f k)) = 0 := by
      apply Finset.prod_eq_zero (mem_erase.mp hj).2
      rw [ite_eq_right (mem_erase.mp hj).1, e396_cut01, ite_eq_right (not_le.mpr hj')]
    rw [hzero, mul_zero, zero_add]
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image S (fun k => |f k|) ⟨i, hi⟩
    refine (le_abs_self _).trans ?_
    rw [Finset.abs_prod, le_div_iff₀ hC]
    calc
      _ ≤ (∏ _ ∈ S, |f m|) * |f m| := by
        exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hmax)
          (hj'.le.trans (hmax _ (mem_erase.mp hj).2)) hC.le (by positivity)
      _ = |f m| ^ (S.card + 1) := by rw [prod_const, pow_succ]
      _ ≤ _ := Finset.single_le_sum (f := fun k => |f k| ^ (S.card + 1))
        (fun _ _ => by positivity) hm

                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_linear_cut_product {δ Ω : Type*} [DecidableEq δ]
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (hmono : Monotone E) (S : Finset δ) (i : δ)
    (hi : i ∈ S) (f : δ → Ω → ℝ) (C M : ℝ) (hC : 0 < C)
    (hb : ∀ j ∈ S, E (fun ω => |f j ω| ^ (S.card + 1)) ≤ M) :
    E (fun ω => ∏ j ∈ S, f j ω) ≤ C ^ (S.erase i).card *
      E (fun ω => ∏ j ∈ S, if j = i then f j ω else e396_cut01 C (f j ω)) +
      S.card * M / C := by
  let g (ω : Ω) := ∏ j ∈ S, if j = i then f j ω else e396_cut01 C (f j ω)
  let q (j : δ) (ω : Ω) := |f j ω| ^ (S.card + 1)
  have hp : (fun ω => ∏ j ∈ S, f j ω) ≤
      C ^ (S.erase i).card • g + C⁻¹ • (∑ j ∈ S, q j) := by
    intro ω
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← div_eq_inv_mul]
    exact e396_cut_product S i hi (fun j => f j ω) C hC
  refine (hmono hp).trans ?_
  rw [map_add, map_smul, map_smul, map_sum, smul_eq_mul, smul_eq_mul, ← div_eq_inv_mul]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hC.le)
  simpa only [sum_const, nsmul_eq_mul] using Finset.sum_le_sum hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cube_truncate (ι : Type*) [Fintype ι] [DecidableEq ι]
    (E : (ℤ → ℝ) →ₗ[ℝ] ℝ) (hmono : Monotone E)
    (T : ℕ) (hT : 0 < T) (f : ℤ → ℝ) (C M : ℝ) (hC : 0 < C) (hM : 0 ≤ M)
    (hbound : ∀ b ∈ Ico (0 : ℤ) T, E (fun n => |f (n+b)| ^ (2 ^ Fintype.card ι + 1)) ≤ M) :
    E (fun n => e396_interval_cube ι (Ico (0 : ℤ) T) (fun _ z => f (n+z))) ≤
      C ^ (2 ^ Fintype.card ι - 1) * E (e396_mixed_cube ι T f (fun z => e396_cut01 C (f z))) +
      (2 : ℝ) ^ Fintype.card ι * M / C := by
  have : Nonempty (Ico (0 : ℤ) T) := ⟨⟨0, by simp [hT]⟩⟩
  let I := Ico (0 : ℤ) T
  let D := (univ : Finset ι).powerset
  have hD : D.card = 2 ^ Fintype.card ι := by unfold D; rw [card_powerset, card_univ]
  have hd : (∅ : Finset ι) ∈ D := by simp [D]
  have hv : ∀ v : Finset ι → ℤ,
      E (fun n => ∏ U ∈ D, if v U ∈ I then f (n+v U) else 0) ≤
        C ^ (2 ^ Fintype.card ι - 1) *
          E (fun n => ∏ U ∈ D, if v U ∈ I then
            (if U = ∅ then f (n+v U) else e396_cut01 C (f (n+v U))) else 0) +
        (2 : ℝ) ^ Fintype.card ι * M / C := by
    intro v
    let g (U : Finset ι) (n : ℤ) := if v U ∈ I then f (n+v U) else 0
    have hg : ∀ U ∈ D, E (fun n => |g U n| ^ (D.card+1)) ≤ M := by
      intro U _
      by_cases h : v U ∈ I
      · simp only [g, ite_eq_left h, hD]
        exact hbound _ h
      · simp only [g, ite_eq_right h, abs_zero, zero_pow (Nat.succ_ne_zero _)]
        exact (map_zero E).le.trans hM
    have he := e396_linear_cut_product E hmono D ∅ hd g C M hC hg
    rw [card_erase_of_mem hd, hD, Nat.cast_pow, Nat.cast_ofNat] at he
    refine he.trans_eq ?_
    congr 3
    funext n
    apply Finset.prod_congr rfl
    intro U _
    by_cases h : v U ∈ I
    · simp only [g, ite_eq_left h]
    · simp only [g, ite_eq_right h, e396_cut01, zero_div, ite_self]
  unfold e396_mixed_cube e396_interval_cube
  rw [e396_map_expect, e396_map_expect E]
  have he := Finset.expect_le_expect (s := univ) (fun (x : I) _ =>
    Finset.expect_le_expect (s := univ) (fun (y : ι → I) _ =>
      hv (e396_vertex x.val (fun i => (y i).val))))
  simp only [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect] at he
  simp only [e396_map_expect]
  exact he

                                                                              
                                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_reverse_cube (ι : Type*) [Fintype ι] [DecidableEq ι]
    (E : (ℤ → ℝ) →ₗ[ℝ] ℝ) (hmono : Monotone E)
    (T h : ℕ) (hT : 0 < T) (hh : 0 < h) (f : ℤ → ℝ)
    (M C η : ℝ) (hM : 0 < M) (hC : 0 < C) (hη : 0 ≤ η)
    (hroot : ∀ b ∈ Ico (0 : ℤ) T, E (fun n => |f (n+b)|) ≤ M)
    (hbound : ∀ b ∈ Ico (0 : ℤ) T, E (fun n => |f (n+b)| ^ (2 ^ Fintype.card ι + 1)) ≤ M)
    (hdual : ∀ b ∈ Ico (0 : ℤ) T, ∀ G : Finset ι → ℤ → ℝ, (∀ U z, |G U z| ≤ 1) →
      E (fun n => f (n+b) * e396_interval_dual univ h G (n+b)) ≤ η) :
    E (fun n => e396_interval_cube ι (Ico (0 : ℤ) T) (fun _ z => f (n+z))) ≤
      C ^ (2 ^ Fintype.card ι - 1) *
        (η + 2 * M * ((Fintype.card ι : ℝ) * (2 * h / T))) +
      (2 : ℝ) ^ Fintype.card ι * M / C := by
  have he := e396_mixed_cube_upper ι E hmono T h hT hh f (fun z => e396_cut01 C (f z))
    M η hM hη (fun z => e396_cut01_bound hC _) hroot hdual
  exact (e396_cube_truncate ι E hmono T hT f C M hC hM.le hbound).trans
    (add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) le_rfl)

end
end

                
section
open Filter Topology

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.diagonal (w : E396Window) (R : ℕ → ℕ → Prop)
    (hR : ∀ n : ℕ, ∀ᶠ i in w.base, R n i) :
    ∃ k : ℕ → ℕ, Tendsto k w.base atTop ∧ ∀ᶠ i in w.base, R (k i) i := by
  classical
  refine ⟨fun i => Nat.findGreatest (fun n => R n i) i, tendsto_atTop.2 ?_, ?_⟩
  · intro j
    filter_upwards [w.cofinal (eventually_ge_atTop j), hR j] with i hi hi'
    exact Nat.le_findGreatest (P := fun n => R n i) hi hi'
  · filter_upwards [hR 0] with i hi
    exact Nat.findGreatest_spec (P := fun n => R n i) (Nat.zero_le i) hi

                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.apMin (w : E396Window) {Z : Subalgebra ℝ w.A} (hZ : w.apClosed Z)
    (V : w.A) (m : ℝ) (B : ℕ → w.A) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (hbZ : ∀ k, B k ∈ Z) (hb : ∀ k, 0 ≤ B k ∧ B k ≤ 1)
    (herr : ∀ k, w.E ((V - B k)^2) < m + e k)
    (hpair : ∀ k j, w.E ((B k - B j)^2) < 3*(e k + e j)) :
    ∃ x ∈ Z, 0 ≤ x ∧ x ≤ 1 ∧ w.E ((V-x)^2) ≤ m := by
  let R (k i : ℕ) := w.avg i (((V-B k)^2 : w.A).val i) < m + e k ∧
    ∀ j ∈ Finset.range (k+1), w.avg i (((B k - B j)^2 : w.A).val i) < 3*(e k + e j)


  have hr (k : ℕ) : ∀ᶠ i in w.base, R k i := by
    refine ((w.limit _).eventually (gt_mem_nhds (herr k))).and ?_
    apply (eventually_all_finset _).mpr
    intro j _
    exact (w.limit _).eventually (gt_mem_nhds (hpair k j))
  obtain ⟨k,hk,hkR⟩ := w.diagonal R hr
  let f : ℕ → ℤ → ℝ := fun i => (B (k i)).val i
  have hf0 : 0 ≤ f := fun i => (show (0 : ℕ → ℤ → ℝ) ≤ (B (k i)).val from (hb (k i)).1) i
  have hf1 : f ≤ 1 := fun i => (show (B (k i)).val ≤ (1 : ℕ → ℤ → ℝ) from (hb (k i)).2) i
  let x : w.A := ⟨f, w.bdd (f := f) 1 (fun i n =>
    (abs_of_nonneg (show 0 ≤ f i n from hf0 i n)).le.trans (hf1 i n))⟩
  have hx : 0 ≤ x ∧ x ≤ 1 := ⟨hf0,hf1⟩
  have ht := he.comp hk
  refine ⟨x,hZ x (w.unit_bdd x hx) ?_,hx.1,hx.2,?_⟩
  · intro ε hε
    obtain ⟨j,hj⟩ := (he.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by positivity))).exists
    refine ⟨B j,hbZ j, lt_of_le_of_lt ?_ (show 3*(0+e j) < ε by linarith)⟩
    refine le_of_tendsto_of_tendsto (w.limit _) ((ht.add_const (e j)).const_mul 3) ?_
    filter_upwards [hkR, hk.eventually (eventually_ge_atTop j)] with i hi hi'
    exact (hi.2 j (Finset.mem_range.mpr (Nat.lt_succ_of_le hi'))).le
  · have hh := ht.const_add m
    rw [add_zero] at hh
    refine le_of_tendsto_of_tendsto (w.limit _) hh ?_
    filter_upwards [hkR] with i hi
    exact hi.1.le


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.isEstimator (w : E396Window) (Z : Subalgebra ℝ w.A) (x : w.A) :=
  x ∈ Z ∧ 0 ≤ x ∧ x ≤ 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.smul_mono (w : E396Window) : PosSMulMono ℝ w.A := by
  constructor
  intro a ha b c hbc
  change a • b.val ≤ a • c.val
  exact smul_le_smul_of_nonneg_left (show b.val ≤ c.val from hbc) ha

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.convex {w : E396Window} {Z : Subalgebra ℝ w.A} {x y : w.A}
    (hx : w.isEstimator Z x) (hy : w.isEstimator Z y) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    w.isEstimator Z (t • x + (1-t) • y) := by
  let _ := w.smul_mono
  refine ⟨Z.add_mem (Z.smul_mem hx.1 t) (Z.smul_mem hy.1 _),?_,?_⟩
  · exact add_nonneg (smul_nonneg ht hx.2.1) (smul_nonneg (sub_nonneg.mpr ht') hy.2.1)
  · calc
      _ ≤ t • (1 : w.A) + (1-t) • (1 : w.A) :=
        (add_le_add) (smul_le_smul_of_nonneg_left hx.2.2 ht)
          (smul_le_smul_of_nonneg_left hy.2.2 (sub_nonneg.mpr ht'))
      _ = 1 := by rw [← add_smul,add_sub_cancel,one_smul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.projection_min (w : E396Window) {Z : Subalgebra ℝ w.A} (hZ : w.apClosed Z)
    (V : w.A) : ∃ B, w.isEstimator Z B ∧ ∀ z, w.isEstimator Z z →
      w.E ((V-B)^2) ≤ w.E ((V-z)^2) := by
  let S := (fun z => w.E ((V-z)^2)) '' {z | w.isEstimator Z z}
  have hb : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨z,_,rfl⟩
    exact w.E_sq _
  have hn : S.Nonempty := ⟨_,0,⟨Z.zero_mem, le_rfl, zero_le_one⟩,rfl⟩
  let m := sInf S
  let e : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have he (n : ℕ) : 0 < e n := by unfold e; positivity

  have hc : ∀ n : ℕ, ∃ z, w.isEstimator Z z ∧ w.E ((V-z)^2) < m + e n := by
    intro n
    obtain ⟨t,⟨z,hz,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right m (he n))
    exact ⟨z,hz,hlt⟩
  choose B hB hE using hc
  have hlo (z : w.A) (hz : w.isEstimator Z z) : m ≤ w.E ((V-z)^2) :=
    csInf_le hb ⟨z,hz,rfl⟩
  have hpair (i j : ℕ) : w.E ((B i - B j)^2) < 3*(e i+e j) := by
    have hc' := E396Window.convex (hB i) (hB j) (t := 1/2) (by norm_num) (by norm_num)
    have h := hlo _ hc'
    rw [show (V - ((1/2:ℝ) • B i + (1-1/2:ℝ) • B j))^2 =
        (1/2 : ℝ) • ((V-B i)^2) + (1/2:ℝ) • ((V-B j)^2) - (1/4:ℝ) • ((B i-B j)^2) by
        apply Subtype.ext
        ext t u
        simp only [Subalgebra.coe_add,Subalgebra.coe_sub,Subalgebra.coe_pow,Subalgebra.coe_smul,
          Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.pow_apply,smul_eq_mul]
        ring] at h
    simp only [map_sub,map_add,map_smul,smul_eq_mul] at h
    linarith [hE i,hE j,he i,he j]
  have het : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨x,hx,hx0,hx1,hmin⟩ := w.apMin hZ V m B e het (fun i => (hB i).1)
    (fun i => (hB i).2) hE hpair
  exact ⟨x,⟨hx,hx0,hx1⟩,fun z hz => hmin.trans (hlo z hz)⟩


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.variational (w : E396Window) {Z : Subalgebra ℝ w.A} {V B : w.A}
    (hb : w.isEstimator Z B)
    (hmin : ∀ z, w.isEstimator Z z → w.E ((V-B)^2) ≤ w.E ((V-z)^2))
    {z : w.A} (hz : w.isEstimator Z z) : w.E ((V-B)*(z-B)) ≤ 0 := by
  let e : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := he.mul_const (w.E ((z-B)^2))
  rw [zero_mul] at ht
  suffices 2 * w.E ((V-B)*(z-B)) ≤ 0 by linarith
  apply ge_of_tendsto ht
  filter_upwards with n
  let t := e n
  have hp : 0 < t := by unfold t e; positivity
  have hu : t ≤ 1 := by unfold t e; exact div_le_one_of_le₀ (by simp) (by positivity)
  have h := hmin _ (E396Window.convex hz hb hp.le hu)
  rw [show (V - (t • z + (1-t) • B))^2 = (V-B)^2 -
        (2*t) • ((V-B)*(z-B)) + (t^2) • ((z-B)^2) by
        simp only [Algebra.smul_def,map_sub,map_one,map_mul,map_ofNat,map_pow]
        ring] at h
  simp only [map_add,map_sub,map_smul,smul_eq_mul] at h
  change _ ≤ t * _
  apply le_of_mul_le_mul_left _ hp
  linarith



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.polarity (w : E396Window) {Z : Subalgebra ℝ w.A} {D B : w.A}
    (hb : w.isEstimator Z B)
    (h1 : ∀ z, w.isEstimator Z z → w.E (D*z) ≤ w.E ((1-B)*z))
    (h2 : ∀ z, w.isEstimator Z z → w.E (D*((1-B)*z)) ≤ 0)
    (z : w.A) (hz : w.isEstimator Z z) : w.E (D*z) ≤ 0 := by
  have hh (n : ℕ) (u : w.A) (hu : w.isEstimator Z u) :
      (n:ℝ) * w.E (D*u) ≤ w.E u := by
    induction n generalizing u with
    | zero =>
      rw [Nat.cast_zero,zero_mul]
      simpa using w.E_mono hu.2.1
    | succ n ih =>
      have hub : w.isEstimator Z (B*u) := ⟨Z.mul_mem hb.1 hu.1,
        mul_nonneg hb.2.1 hu.2.1, (mul_le_of_le_one_left hu.2.1 hb.2.2).trans hu.2.2⟩
      have ha := h1 _ hu
      have hc := h2 _ hu
      rw [sub_mul,one_mul,map_sub] at ha
      rw [sub_mul,one_mul,mul_sub,map_sub] at hc
      have h := (mul_le_mul_of_nonneg_left (sub_nonpos.mp hc) (Nat.cast_nonneg (α := ℝ) n)).trans
        (ih _ hub)
      rw [Nat.cast_succ]
      linarith
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt (w.E z / w.E (D*z))
  exact (not_lt.mpr (hh n _ hz)) ((div_lt_iff₀ h).mp hn)



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.normalize_test (w : E396Window) {Z : Subalgebra ℝ w.A} (D : w.A)
    (h : ∀ z, w.isEstimator Z z → w.E (D*z) = 0)
    (z : w.A) (hz : z ∈ Z) (hb : w.bounded z) : w.E (D*z) = 0 := by
  obtain ⟨C,hC⟩ := hb
  have hc : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  have he : w.E D = 0 := by
    simpa using h 1 ⟨Z.one_mem,zero_le_one,le_rfl⟩
  let c := (2*C+1)⁻¹
  have hcp : 0 < c := by unfold c; positivity
  let y := c • (z + C • (1 : w.A))
  have hy : w.isEstimator Z y := by
    refine ⟨Z.smul_mem (Z.add_mem hz (Z.smul_mem Z.one_mem C)) c,?_,?_⟩
    · change (0 : ℕ → ℤ → ℝ) ≤ y.val
      intro i n
      change 0 ≤ c * (z.val i n + C*1)
      rw [mul_one]
      exact mul_nonneg hcp.le (neg_le_iff_add_nonneg.mp (abs_le.mp (hC i n)).1)
    · change y.val ≤ (1 : ℕ → ℤ → ℝ)
      intro i n
      change (2*C+1)⁻¹ * (z.val i n + C*1) ≤ 1
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith [(abs_le.mp (hC i n)).2]
  have hv := h _ hy
  unfold y at hv
  rw [mul_smul_comm,mul_add,mul_smul_comm,mul_one,map_smul,map_add,map_smul,he,smul_zero,
    (add_zero),smul_eq_mul] at hv
  exact (mul_eq_zero.mp hv).resolve_left hcp.ne'


                                                                       
                                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.project (w : E396Window) {Z : Subalgebra ℝ w.A}
    (hZ : w.apClosed Z) (hbZ : ∀ z ∈ Z, w.bounded z)
    (V W : w.A) (hv : 0 ≤ V) (hu : V ≤ W)
    (hw : ∀ z ∈ Z, w.E ((W-1)*z) = 0) :
    ∃ B, w.isEstimator Z B ∧ ∀ z ∈ Z, w.E ((V-B)*z) = 0 := by
  obtain ⟨B,hb,hm⟩ := w.projection_min hZ V
  have hc : w.isEstimator Z (1-B) :=
    ⟨Z.sub_mem Z.one_mem hb.1, sub_nonneg.mpr hb.2.2, sub_le_self _ hb.2.1⟩
  have hvary := @E396Window.variational w Z V B hb hm
  refine ⟨B,hb,fun z hz => w.normalize_test (V-B) ?_ z hz (hbZ z hz)⟩
  intro u hu'
  apply le_antisymm
  · apply w.polarity hb _ _ _ hu'
    · intro a ha
      have hd := hw a ha.1
      have h' := w.E_mono (mul_le_mul_of_nonneg_right hu ha.2.1)
      simp only [sub_mul, map_sub] at hd h' ⊢
      linarith
    · intro a ha
      have hq : w.isEstimator Z (B+(1-B)*a) := by
        refine ⟨Z.add_mem hb.1 (Z.mul_mem hc.1 ha.1),add_nonneg hb.2.1
          (mul_nonneg hc.2.1 ha.2.1), ?_⟩
        exact (add_le_add_right (mul_le_of_le_one_right hc.2.1 ha.2.2) B).trans
          (by rw [add_sub_cancel])
      have h := hvary hq
      rwa [add_sub_cancel_left] at h

  · suffices w.E ((-(V-B))*u) ≤ 0 by rwa [show -(V-B)*u = -((V-B)*u) by ring,map_neg,neg_nonpos] at this
    apply w.polarity hc _ _ _ hu'
    · intro a ha
      rw [sub_sub_cancel,neg_sub,sub_mul,map_sub]
      have h := w.E_mono (mul_nonneg hv ha.2.1)
      rw [map_zero] at h
      linarith
    · intro a ha
      rw [sub_sub_cancel,show -(V-B)*(B*a) = -((V-B)*(B*a)) by ring,map_neg]
      have hq : w.isEstimator Z (B-B*a) := by
        refine ⟨Z.sub_mem hb.1 (Z.mul_mem hb.1 ha.1), ?_,?_⟩
        · exact sub_nonneg.mpr (mul_le_of_le_one_right hb.2.1 ha.2.2)
        · exact (sub_le_self _ (mul_nonneg hb.2.1 ha.2.1)).trans hb.2.2
      have h := hvary hq
      rwa [show (V-B)*(B-B*a-B) = -((V-B)*(B*a)) by ring,map_neg] at h
end

                 
section
open Filter Topology

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.bdd_zero (w : E396Window) : w.bounded 0 := ⟨0,fun _ _ => by simp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.bdd_one (w : E396Window) : w.bounded 1 := ⟨1,fun _ _ => by simp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.bounded.add {w : E396Window} {x y : w.A}
    (hx : w.bounded x) (hy : w.bounded y) : w.bounded (x+y) := by
  obtain ⟨C,hC⟩ := hx
  obtain ⟨D,hD⟩ := hy
  exact ⟨C+D,fun i n => (abs_add_le _ _).trans (add_le_add (hC i n) (hD i n))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.bounded.mul {w : E396Window} {x y : w.A}
    (hx : w.bounded x) (hy : w.bounded y) : w.bounded (x*y) := by
  obtain ⟨C,hC⟩ := hx
  obtain ⟨D,hD⟩ := hy
  refine ⟨C*D,fun i n => ?_⟩
  change |x.val i n * y.val i n| ≤ C * D
  rw [abs_mul]
  exact mul_le_mul (hC i n) (hD i n) (abs_nonneg _) ((abs_nonneg _).trans (hC i n))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.E_triangle (w : E396Window) (a b c : w.A) :
    w.E ((a-c)^2) ≤ 2 * (w.E ((a-b)^2) + w.E ((b-c)^2)) := by
  have h := w.E_sq ((a-b)-(b-c))
  rw [show ((a-b)-(b-c))^2 = (2:ℝ) • ((a-b)^2+(b-c)^2) - (a-c)^2 by
    simp only [Algebra.smul_def,map_ofNat]; ring,map_sub,map_smul,map_add,smul_eq_mul] at h
  linarith


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.E_mul_bound (w : E396Window) {x : w.A} (C : ℝ)
    (hC : ∀ i n, |x.val i n| ≤ C) (y : w.A) :
    w.E ((x*y)^2) ≤ C^2 * w.E (y^2) := by
  rw [← smul_eq_mul (C^2) (w.E (y^2)),← map_smul]
  apply w.E_mono
  change ((x*y)^2).val ≤ (C^2 • (y^2)).val
  intro i n
  simp only [Subalgebra.coe_pow,Subalgebra.coe_mul,Subalgebra.coe_smul,
    Pi.smul_apply,Pi.pow_apply,Pi.mul_apply,smul_eq_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right ((sq_abs _).ge.trans
    (pow_le_pow_left₀ (abs_nonneg _) (hC i n) 2)) (Erdos389Aux.rootSqNonnegative _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.approx (w : E396Window) (Z : Subalgebra ℝ w.A) (x : w.A) :=
  ∀ ε : ℝ, 0 < ε → ∃ z ∈ Z, w.E ((x-z)^2) < ε

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.approx.mem {w : E396Window} {Z : Subalgebra ℝ w.A} {x : w.A}
    (hx : x ∈ Z) : w.approx Z x := by
  intro ε hε
  refine ⟨x,hx,?_⟩
  simpa using hε

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.approx.join {w : E396Window} {Z : Subalgebra ℝ w.A} {x : w.A}
    (h : ∀ ε : ℝ, 0 < ε → ∃ z, w.approx Z z ∧ w.E ((x-z)^2) < ε) : w.approx Z x := by
  intro ε hε
  have hp : 0 < ε/4 := by positivity
  obtain ⟨b,hb,hb'⟩ := h _ hp
  obtain ⟨c,hc,hc'⟩ := hb _ hp
  exact ⟨c,hc,(w.E_triangle x b c).trans_lt (by linarith)⟩


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.approx.add {w : E396Window} {Z : Subalgebra ℝ w.A} {x y : w.A}
    (hx : w.approx Z x) (hy : w.approx Z y) : w.approx Z (x+y) := by
  intro ε hε
  have hp : 0 < ε/4 := by positivity
  obtain ⟨a,ha,ha'⟩ := hx _ hp
  obtain ⟨b,hb,hb'⟩ := hy _ hp
  refine ⟨a+b,Z.add_mem ha hb,(w.E_triangle _ (a+y) _).trans_lt ?_⟩
  rw [add_sub_add_right_eq_sub,add_sub_add_left_eq_sub]
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.approx.var_mul {w : E396Window} {Z : Subalgebra ℝ w.A} {x y : w.A}
    (hx : w.approx Z x) (hy : w.bounded y) (ε : ℝ) (hp : 0 < ε) :
    ∃ a ∈ Z, w.E ((y*x-y*a)^2) < ε := by
  obtain ⟨C,hC⟩ := hy
  obtain ⟨a,ha,ha'⟩ := hx (ε/(C^2+1)) (by positivity)
  refine ⟨a,ha,?_⟩
  rw [← mul_sub]
  apply (w.E_mul_bound C hC _).trans_lt
  nlinarith only [(lt_div_iff₀ (by positivity : 0 < C^2+1)).mp ha', w.E_sq (x-a)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.approx.mul {w : E396Window} {Z : Subalgebra ℝ w.A} {x y : w.A}
    (hx : w.approx Z x) (hy : w.approx Z y)
    (hz : ∀ a ∈ Z, w.bounded a) (hbx : w.bounded x) : w.approx Z (x*y) := by
  intro ε hε
  have hp : 0 < ε/4 := by positivity
  obtain ⟨b,hb,hb'⟩ := hy.var_mul hbx _ hp
  obtain ⟨a,ha,ha'⟩ := hx.var_mul (hz b hb) _ hp
  rw [mul_comm b x] at ha'
  exact ⟨b*a,Z.mul_mem hb ha,(w.E_triangle _ (x*b) _).trans_lt (by linarith)⟩


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.test (w : E396Window) (Z : Subalgebra ℝ w.A)
    (hz : ∀ a ∈ Z, w.bounded a) : Subalgebra ℝ w.A := {
  carrier := {x | w.bounded x ∧ w.approx Z x}
  zero_mem' := ⟨w.bdd_zero,E396Window.approx.mem Z.zero_mem⟩
  one_mem' := ⟨w.bdd_one,E396Window.approx.mem Z.one_mem⟩
  , add_mem' := fun hx hy => ⟨hx.1.add hy.1,hx.2.add hy.2⟩
  mul_mem' := fun hx hy => ⟨hx.1.mul hy.1,hx.2.mul hy.2 hz hx.1⟩
  algebraMap_mem' := fun b => ⟨hz _ (Z.algebraMap_mem b),E396Window.approx.mem (Z.algebraMap_mem b)⟩
}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.test_closed (w : E396Window) (Z : Subalgebra ℝ w.A)
    (hz : ∀ a ∈ Z, w.bounded a) : w.apClosed (w.test Z hz) := by
  intro x hb hx
  refine ⟨hb,E396Window.approx.join ?_⟩
  intro ε hp
  obtain ⟨z,hz',hz''⟩ := hx ε hp
  exact ⟨z,hz'.2,hz''⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.test_project (w : E396Window) (Z : Subalgebra ℝ w.A)
    (hz : ∀ a ∈ Z, w.bounded a)
    (V W : w.A) (hv : 0 ≤ V) (hu : V ≤ W)
    (hw : ∀ z ∈ w.test Z hz, w.E ((W-1)*z) = 0) :
    ∃ B, w.isEstimator (w.test Z hz) B ∧ ∀ z ∈ w.test Z hz, w.E ((V-B)*z) = 0 :=
  w.project (w.test_closed Z hz) (fun _ hx => hx.1) V W hv hu hw
end

               
section
open Filter Topology Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.Dual (w : E396Window) (d : ℕ) (R : (ℕ → ℕ) → Prop) (x : w.A) : Prop :=
  ∃ (s : Finset (Fin d)) (L : ℕ → ℕ) (g : ℕ → Finset (Fin d) → ℤ → ℝ),
    R L ∧ (∀ X T z, |g X T z| ≤ 1) ∧ ∀ X n, x.val X n = e396_interval_dual s (L X) (g X) n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_dual_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) (h : ℕ)
    (g : Finset ι → ℤ → ℝ) (hg : ∀ T z, |g T z| ≤ 1) (x : ℤ) :
    |e396_interval_dual s h g x| ≤ 1 := by
  unfold e396_interval_dual
  by_cases hn : (univ : Finset (ι → Ico (0 : ℤ) h)).Nonempty
  · refine (Finset.abs_expect_le _ _).trans (Finset.expect_le hn ?_)
    intro y _
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun T _ => hg T _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.duals (w : E396Window) (d : ℕ) (R : (ℕ → ℕ) → Prop) : Subalgebra ℝ w.A :=
  Algebra.adjoin ℝ {x | w.Dual d R x}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.duals_bdd (w : E396Window) (d : ℕ) (R : (ℕ → ℕ) → Prop) :
    ∀ x ∈ w.duals d R, w.bounded x := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨s,L,g,_,hg,he⟩ := hx
    refine ⟨1,fun i n => ?_⟩
    rw [he]
    exact e396_dual_le_one _ _ _ (hg i) n
  | algebraMap r => exact ⟨|r|,fun _ _ => le_rfl⟩
  | add _ _ _ _ ha hb => exact ha.add hb
  | mul _ _ _ _ ha hb => exact ha.mul hb


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.tests (w : E396Window) (d : ℕ) (R : (ℕ → ℕ) → Prop) : Subalgebra ℝ w.A :=
  w.test (w.duals d R) (w.duals_bdd d R)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.Dual.test {w : E396Window} {d : ℕ} {R : (ℕ → ℕ) → Prop} {x : w.A}
    (hx : w.Dual d R x) : x ∈ w.tests d R := by
  have h : x ∈ w.duals d R := Algebra.subset_adjoin hx
  exact ⟨w.duals_bdd _ _ x h, E396Window.approx.mem h⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.tests_T (w : E396Window) (hs : w.stationary) (d : ℕ) (R : (ℕ → ℕ) → Prop)
    (j : ℤ) (x : w.A) (hx : x ∈ w.tests d R) : w.T j x ∈ w.tests d R := by
  have ht (z : w.A) (hz : z ∈ w.duals d R) : w.T j z ∈ w.duals d R := by
    induction hz using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨s,L,g,hL,hg,he⟩ := ha
      apply Algebra.subset_adjoin
      refine ⟨s,L,fun i T n => g i T (n+j),hL,fun i T n => hg i T (n+j),?_⟩
      intro i n
      simp only [w.T_apply,he,e396_interval_dual,add_right_comm n j]
    | algebraMap r => rw [AlgHom.commutes]; exact (w.duals d R).algebraMap_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact (w.duals d R).add_mem ha hb
    | mul _ _ _ _ ha hb => rw [map_mul]; exact (w.duals d R).mul_mem ha hb
  obtain ⟨C,hC⟩ := (show w.bounded x from hx.1)
  refine ⟨⟨C,fun i n => hC i (n+j)⟩, ?_⟩
  intro ε hp
  obtain ⟨a,ha,ha'⟩ := hx.2 ε hp
  refine ⟨w.T j a,ht _ ha,?_⟩
  rwa [← map_sub,← map_pow,w.T_invariant hs]
end

                    
section
open Finset Filter Topology

                                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.shortStable (w : E396Window) (T : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in w.base, ∀ b ∈ Ico (0 : ℤ) (T i),
    ∀ F : ℤ → ℝ, (∀ n, |F n| ≤ 1) →
      |w.avg i (fun n => F (n+b)) - w.avg i F| ≤ ε

                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.shortMoments (w : E396Window) (T : ℕ → ℕ) (x : w.A) : Prop :=
  ∀ k : ℕ, ∃ M : ℝ, ∀ᶠ i in w.base, ∀ b ∈ Ico (0 : ℤ) (T i),
    w.avg i (fun n => |x.val i (n+b)| ^ k) ≤ M

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.shortMoments_bdd (w : E396Window) (T : ℕ → ℕ) (x : w.A)
    (hx : w.bounded x) : w.shortMoments T x := by
  obtain ⟨C, hC⟩ := hx
  intro k
  refine ⟨C ^ k, Eventually.of_forall fun i b _ => ?_⟩
  refine le_trans ?_ (w.const_avg i (C ^ k)).le
  exact w.mono i (fun n => pow_le_pow_left₀ (abs_nonneg _) (hC i (n+b)) _)

                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cut_test_error (E : (ℤ → ℝ) →ₗ[ℝ] ℝ) (hmono : Monotone E)
    (f g : ℤ → ℝ) (M C : ℝ) (hC : 0 < C) (hg : ∀ n, |g n| ≤ 1)
    (hf : E (fun n => |f n| ^ 2) ≤ M) :
    |E (fun n => f n * g n) - C * E (fun n => e396_cut01 C (f n) * g n)| ≤ M / C := by
  let z := (fun n => f n * g n) - C • (fun n => e396_cut01 C (f n) * g n)
  have he : |E z| ≤ M / C := by
    refine (e396_linear_abs E hmono z).trans ?_
    have hpt : (fun n => |z n|) ≤ C⁻¹ • (fun n => |f n| ^ 2) := by
      intro n
      simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
      unfold e396_cut01
      split
      · rw [← mul_assoc, mul_div_cancel₀ _ hC.ne', sub_self, abs_zero]
        positivity
      · rename_i h
        rw [zero_mul, mul_zero, sub_zero, abs_mul, le_div_iff₀ hC, sq]
        exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (hg n)) (le_of_not_ge h)
          hC.le (abs_nonneg _)
    have h := hmono hpt
    rw [map_smul, smul_eq_mul, ← div_eq_inv_mul] at h
    exact h.trans (div_le_div_of_nonneg_right hf hC.le)
  unfold z at he
  rw [map_sub, map_smul, smul_eq_mul] at he
  exact he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.shortStable.test {w : E396Window} {T : ℕ → ℕ} (hs : w.shortStable T)
    (x : w.A) (hx : w.shortMoments T x) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in w.base, ∀ b ∈ Ico (0 : ℤ) (T i), ∀ g : ℤ → ℝ, (∀ n, |g n| ≤ 1) →
      |w.avg i (fun n => x.val i (n+b) * g (n+b)) -
        w.avg i (fun n => x.val i n * g n)| ≤ ε := by
  obtain ⟨M, hM⟩ := hx 2
  let C := (4 * (|M| + 1)) / ε
  have hC : 0 < C := by unfold C; positivity
  have hsmall : M / C ≤ ε / 4 := by
    rw [div_le_iff₀ hC]
    have he : ε / 4 * C = |M| + 1 := by unfold C; field_simp
    rw [he]
    exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  filter_upwards [hM, hs (ε/2/C) (by positivity)] with i hi hshift
  intro b hb g hg
  have h₀ : (0 : ℤ) ∈ Ico (0 : ℤ) (T i) := by
    rw [mem_Ico] at hb ⊢
    omega
  let F (z : ℤ) := e396_cut01 C (x.val i z) * g z
  have hF : ∀ z, |F z| ≤ 1 := by
    intro z
    unfold F
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg z)).trans (e396_cut01_bound hC _)
  have h₁ := e396_cut_test_error (w.avg i) (w.mono i) (fun n => x.val i (n+b))
    (fun n => g (n+b)) M C hC (fun n => hg _) (hi b hb)
  have h₂ := e396_cut_test_error (w.avg i) (w.mono i) (x.val i) g M C hC hg
    (by simpa only [add_zero] using hi 0 h₀)
  have h₃ : |C * w.avg i (fun n => F (n+b)) - C * w.avg i F| ≤ ε / 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos hC, mul_comm]
    exact (le_div_iff₀ hC).mp (hshift b hb F hF)
  unfold F at h₃
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

                                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.uniform_dual (w : E396Window) (d : ℕ) (R : (ℕ → ℕ) → Prop)
    (L : ℕ → ℕ) (hL : R L) (x : w.A)
    (horth : ∀ z ∈ w.tests d R, w.E (x*z) = 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in w.base, ∀ G : Finset (Fin d) → ℤ → ℝ, (∀ U z, |G U z| ≤ 1) →
      |w.avg i (fun n => x.val i n * e396_interval_dual univ (L i) G n)| ≤ ε := by
  classical
  let A (i : ℕ) (G : Finset (Fin d) → ℤ → ℝ) :=
    |w.avg i (fun n => x.val i n * e396_interval_dual univ (L i) G n)|
  have hchoice : ∀ i, ∃ G : Finset (Fin d) → ℤ → ℝ, (∀ U z, |G U z| ≤ 1) ∧
      (A i G ≤ ε → ∀ G', (∀ U z, |G' U z| ≤ 1) → A i G' ≤ ε) := by
    intro i
    by_cases h : ∀ G', (∀ U z, |G' U z| ≤ 1) → A i G' ≤ ε
    · exact ⟨fun _ _ => 0, by simp, fun _ => h⟩
    · push Not at h
      obtain ⟨G, hG, hbad⟩ := h
      exact ⟨G, hG, fun he => (not_le_of_gt hbad he).elim⟩
  choose G hG hgood using hchoice
  let F (i : ℕ) (n : ℤ) := e396_interval_dual univ (L i) (G i) n
  let D : w.A := ⟨F, w.bdd (f := F) 1 (fun i n => e396_dual_le_one _ _ _ (hG i) n)⟩
  have hD : w.Dual d R D := ⟨univ, L, G, hL, hG, fun _ _ => rfl⟩
  have ht := w.limit (x*D)
  rw [horth D hD.test] at ht
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with i hi
  rw [Real.dist_eq, sub_zero] at hi
  exact hgood i hi.le


                                                                            
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.cube_of_orth (w : E396Window) (d : ℕ) [NeZero d]
    (R : (ℕ → ℕ) → Prop) (L T : ℕ → ℕ)
    (hL : R L) (hp : ∀ᶠ i in w.base, 0 < L i ∧ 0 < T i)
    (hratio : Tendsto (fun i => (L i : ℝ) / T i) w.base (𝓝 0))
    (hs : w.shortStable T) (x : w.A) (hx : w.shortMoments T x)
    (horth : ∀ z ∈ w.tests d R, w.E (x*z) = 0) :
    Tendsto (fun i => w.avg i (fun n =>
      e396_interval_cube (Fin d) (Ico (0 : ℤ) (T i)) (fun _ z => x.val i (n+z))))
      w.base (𝓝 0) := by
  obtain ⟨M₁, h₁⟩ := hx 1
  obtain ⟨M₂, h₂⟩ := hx (2^d+1)
  simp only [pow_one] at h₁
  let M := |M₁| + |M₂| + 1
  have hM : 0 < M := by unfold M; positivity
  have hM₁ : M₁ ≤ M := by unfold M; linarith [le_abs_self M₁, abs_nonneg M₂]
  have hM₂ : M₂ ≤ M := by unfold M; linarith [le_abs_self M₂, abs_nonneg M₁]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := (4 * 2^d * M) / ε
  have hC : 0 < C := by unfold C; positivity
  let η := ε / 4 / C ^ (2^d - 1)
  have hη : 0 < η := by unfold η; positivity
  have htail : (2 : ℝ)^d * M / C = ε / 4 := by
    unfold C
    field_simp
  have hsmall : C ^ (2^d - 1) * (η + η) = ε / 2 := by
    unfold η
    field_simp
    ring
  have herr : Tendsto (fun i => 2 * M * ((d : ℝ) * (2 * L i / T i))) w.base (𝓝 0) := by
    simpa only [mul_zero, ← mul_div_assoc] using
      (((hratio.const_mul 2).const_mul (d : ℝ)).const_mul (2 * M))
  filter_upwards [hp, h₁, h₂, hs.test x hx (η/2) (by positivity),
    w.uniform_dual d R L hL x horth (η/2) (by positivity),
    herr.eventually (gt_mem_nhds hη)] with i hi hi₁ hi₂ hshift hunif ht
  have hdual : ∀ b ∈ Ico (0 : ℤ) (T i), ∀ G : Finset (Fin d) → ℤ → ℝ,
      (∀ U z, |G U z| ≤ 1) → w.avg i (fun n =>
        x.val i (n+b) * e396_interval_dual univ (L i) G (n+b)) ≤ η := by
    intro b hb G hG
    have hu := (abs_le.mp (hunif G hG)).2
    have hv := (abs_le.mp (hshift b hb (e396_interval_dual univ (L i) G)
      (e396_dual_le_one _ _ _ hG))).2
    linarith
  have hu := e396_reverse_cube (Fin d) (w.avg i) (w.mono i) (T i) (L i) hi.2 hi.1
    (x.val i) M C η hM hC hη.le (fun b hb => (hi₁ b hb).trans hM₁)
    (by rw [Fintype.card_fin]; exact fun b hb => (hi₂ b hb).trans hM₂) hdual
  rw [Fintype.card_fin, htail] at hu
  have hn : 0 ≤ w.avg i (fun n =>
      e396_interval_cube (Fin d) (Ico (0 : ℤ) (T i)) (fun _ z => x.val i (n+z))) := by
    rw [← map_zero (w.avg i)]
    apply w.mono
    intro n
    simpa only [zero_add, Pi.zero_apply] using e396_interval_cube_nonneg (Fin d) (T i) 0 hi.2
      (fun z => x.val i (n+z))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  refine hu.trans_lt ?_
  have hcost := mul_le_mul_of_nonneg_left (add_le_add (le_refl η) ht.le)
    (pow_nonneg hC.le (2^d-1))
  linarith
end

import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.TypeIExtendedAssembly

open scoped BigOperators

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

/-!
# Selberg Upper Bound on the Strip `[X^(1/2 - delta), sqrt X]`

This module proves `strip_upper_bound`: using Selberg's `Lambda^2` upper-bound sieve
with level `D_s = floor(X^(1/1000))` combined with `boxPrimeCount_typeI_extended`
(level `X^(56/100)`), Chebyshev's prime counting bound on `[X^(1/2 - delta), sqrt X]`,
and an elementary lattice-sum lower bound `selbergSumG D >= (1/104) * log D`.
-/

section SelbergQuadraticForm

/-- Odd squarefree moduli `d <= D` with `rho d > 0` (all prime factors `= 1 mod 4`). -/
noncomputable def selbergSupport (D : ℕ) : Finset ℕ :=
  (oddSqfModuli D).filter (fun d => 0 < rho d)

/-- Multiplicative density `h(d) = rho(d) / d`. -/
noncomputable def selbergH (d : ℕ) : ℝ :=
  (rho d : ℝ) / (d : ℝ)

/-- Selberg weight function `g(d) = prod_{q | d} 2 / (q - 2)`. -/
noncomputable def selbergG (d : ℕ) : ℝ :=
  ∏ q ∈ d.primeFactors, (2 : ℝ) / ((q : ℝ) - 2)

/-- Reciprocal weight `f(d) = prod_{q | d} (q - 2) / 2`. -/
noncomputable def selbergF (d : ℕ) : ℝ :=
  ∏ q ∈ d.primeFactors, ((q : ℝ) - 2) / 2

/-- Normalization sum `G(D) = sum_{e in selbergSupport D} g(e)`. -/
noncomputable def selbergSumG (D : ℕ) : ℝ :=
  ∑ e ∈ selbergSupport D, selbergG e

/-- Optimal Selberg sieve weights `lambda_d`. -/
noncomputable def selbergLam (D d : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (selbergH d * selbergSumG D) *
    ∑ e ∈ (selbergSupport D).filter (fun e => d ∣ e), selbergG e

lemma mem_selbergSupport_iff {D d : ℕ} :
    d ∈ selbergSupport D ↔
      1 ≤ d ∧ d ≤ D ∧ Odd d ∧ Squarefree d ∧ ∀ q ∈ d.primeFactors, q % 4 = 1 := by
  simp only [selbergSupport, oddSqfModuli, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hd1, hdD⟩, hodd, hsqf⟩, hrho⟩
    refine ⟨hd1, hdD, hodd, hsqf, fun q hq => ?_⟩
    have hq_pr : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ d := Nat.dvd_of_mem_primeFactors hq
    have hq_odd : q ≠ 2 := by
      intro h2; subst h2
      rcases hodd with ⟨m, hm⟩
      rcases hq_dvd with ⟨k, hk⟩
      omega
    have hq_mod : q % 4 = 1 ∨ q % 4 = 3 := by
      have h2 := hq_pr.eq_two_or_odd
      rcases h2 with rfl | hmod2
      · exact absurd rfl hq_odd
      · omega
    rcases hq_mod with h1 | h3
    · exact h1
    · exfalso
      rw [rho_squarefree_eq_prod hsqf] at hrho
      have h0 : ∏ p ∈ d.primeFactors, rho p = 0 :=
        Finset.prod_eq_zero hq (rho_prime_eq_zero hq_pr h3)
      omega
  · rintro ⟨hd1, hdD, hodd, hsqf, hall⟩
    refine ⟨⟨⟨hd1, hdD⟩, hodd, hsqf⟩, ?_⟩
    rw [rho_squarefree_eq_prod hsqf]
    apply Finset.prod_pos
    intro q hq
    have hq_pr : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    rw [rho_prime_eq_two hq_pr (hall q hq)]
    norm_num

lemma one_mem_selbergSupport {D : ℕ} (hD : 1 ≤ D) : 1 ∈ selbergSupport D := by
  rw [mem_selbergSupport_iff]
  exact ⟨le_rfl, hD, ⟨0, by ring⟩, squarefree_one, by simp⟩

lemma dvd_mem_selbergSupport {D d e : ℕ} (he : e ∈ selbergSupport D) (hde : d ∣ e) :
    d ∈ selbergSupport D := by
  rw [mem_selbergSupport_iff] at he ⊢
  rcases he with ⟨he1, heD, he_odd, he_sqf, he_mod⟩
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hde (by omega)
  have hd_le : d ≤ e := Nat.le_of_dvd (by omega) hde
  refine ⟨hd_pos, le_trans hd_le heD, ?_, he_sqf.squarefree_of_dvd hde, fun q hq => ?_⟩
  · rcases hde with ⟨m, rfl⟩; exact (Nat.odd_mul.mp he_odd).1
  · exact he_mod q (Nat.primeFactors_mono hde (by omega) hq)

lemma prime_ge_five_of_mem_selbergSupport {D d q : ℕ} (hd : d ∈ selbergSupport D)
    (hq : q ∈ d.primeFactors) : 5 ≤ q := by
  have hpr : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hmod : q % 4 = 1 := (mem_selbergSupport_iff.mp hd).2.2.2.2 q hq
  have h2 := hpr.two_le
  omega

lemma selbergG_pos {D d : ℕ} (hd : d ∈ selbergSupport D) : 0 < selbergG d := by
  unfold selbergG
  apply Finset.prod_pos
  intro q hq
  have h5 := prime_ge_five_of_mem_selbergSupport hd hq
  have hq_r : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h5
  have hsub : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  positivity

lemma selbergF_pos {D d : ℕ} (hd : d ∈ selbergSupport D) : 0 < selbergF d := by
  unfold selbergF
  apply Finset.prod_pos
  intro q hq
  have h5 := prime_ge_five_of_mem_selbergSupport hd hq
  have hq_r : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h5
  have hsub : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  positivity

lemma selbergH_pos {D d : ℕ} (hd : d ∈ selbergSupport D) : 0 < selbergH d := by
  unfold selbergH
  have h1 := mem_selbergSupport_iff.mp hd
  have hrho : 0 < rho d := (Finset.mem_filter.mp hd).2
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast h1.1
  have hr_pos : (0 : ℝ) < (rho d : ℝ) := by exact_mod_cast hrho
  positivity

lemma selbergSumG_pos {D : ℕ} (hD : 1 ≤ D) : 0 < selbergSumG D := by
  unfold selbergSumG
  have h1 := one_mem_selbergSupport hD
  have hpos := selbergG_pos h1
  have hle : selbergG 1 ≤ ∑ e ∈ selbergSupport D, selbergG e :=
    Finset.single_le_sum (fun e he => (selbergG_pos he).le) h1
  linarith

lemma selbergG_one : selbergG 1 = 1 := by
  unfold selbergG; simp

lemma selbergF_one : selbergF 1 = 1 := by
  unfold selbergF; simp

lemma selbergH_one : selbergH 1 = 1 := by
  unfold selbergH; rw [rho_one]; simp

lemma selbergF_mul_selbergG {D d : ℕ} (hd : d ∈ selbergSupport D) :
    selbergF d * selbergG d = 1 := by
  unfold selbergF selbergG
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro q hq
  have h5 := prime_ge_five_of_mem_selbergSupport hd hq
  have hq_ne : (q : ℝ) - 2 ≠ 0 := by
    have : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h5
    linarith
  field_simp

lemma selbergG_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    selbergG (a * b) = selbergG a * selbergG b := by
  unfold selbergG
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]

lemma selbergH_eq_prod {D d : ℕ} (hd : d ∈ selbergSupport D) :
    selbergH d = ∏ q ∈ d.primeFactors, (2 : ℝ) / (q : ℝ) := by
  rcases mem_selbergSupport_iff.mp hd with ⟨hd1, _, _, hsqf, hall⟩
  unfold selbergH
  have hrho : (rho d : ℝ) = ∏ q ∈ d.primeFactors, (2 : ℝ) := by
    rw [rho_squarefree_eq_prod hsqf, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro q hq
    rw [rho_prime_eq_two (Nat.prime_of_mem_primeFactors hq) (hall q hq)]
    norm_num
  have hd_prod : (d : ℝ) = ∏ q ∈ d.primeFactors, (q : ℝ) := by
    have hnat : ∏ q ∈ d.primeFactors, q = d := Nat.prod_primeFactors_of_squarefree hsqf
    rw [← Nat.cast_prod, hnat]
  rw [hrho, hd_prod, Finset.prod_div_distrib]

lemma selbergH_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    selbergH (a * b) = selbergH a * selbergH b := by
  unfold selbergH
  rw [rho_mul_of_coprime hcop, Nat.cast_mul, Nat.cast_mul]
  ring

private lemma coprime_of_mul_squarefree {a b : ℕ} (h : Squarefree (a * b)) : Nat.Coprime a b :=
  (Nat.squarefree_mul_iff.mp h).1

private lemma primeFactors_prod_of_primes {T : Finset ℕ} (hT : ∀ q ∈ T, Nat.Prime q) :
    (∏ q ∈ T, q).primeFactors = T := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_pr : Nat.Prime a := hT a (Finset.mem_insert_self a s)
    have hs_pr : ∀ q ∈ s, Nat.Prime q := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hs_ne : ∏ q ∈ s, q ≠ 0 := (Finset.prod_pos (fun q hq => (hs_pr q hq).pos)).ne'
    rw [Nat.primeFactors_mul ha_pr.ne_zero hs_ne, ha_pr.primeFactors, ih hs_pr]
    ext x; simp

lemma selbergH_lcm_eq {D d₁ d₂ : ℕ} (h1 : d₁ ∈ selbergSupport D) (h2 : d₂ ∈ selbergSupport D) :
    selbergH (Nat.lcm d₁ d₂) = selbergH d₁ * selbergH d₂ / selbergH (Nat.gcd d₁ d₂) := by
  have hg : Nat.gcd d₁ d₂ ∈ selbergSupport D := dvd_mem_selbergSupport h1 (Nat.gcd_dvd_left d₁ d₂)
  have hg_pos : (0 : ℝ) < selbergH (Nat.gcd d₁ d₂) := selbergH_pos hg
  rw [eq_div_iff hg_pos.ne']
  have h1_s := mem_selbergSupport_iff.mp h1
  have h2_s := mem_selbergSupport_iff.mp h2
  set g := Nat.gcd d₁ d₂
  have hg_dvd1 : g ∣ d₁ := Nat.gcd_dvd_left d₁ d₂
  have hg_dvd2 : g ∣ d₂ := Nat.gcd_dvd_right d₁ d₂
  have hg_pos_n : 0 < g := Nat.gcd_pos_of_pos_left d₂ (by omega)
  have hcop_g_d1g : Nat.Coprime g (d₁ / g) := by
    have hmul : g * (d₁ / g) = d₁ := Nat.mul_div_cancel' hg_dvd1
    have hsqf1 : Squarefree (g * (d₁ / g)) := hmul.symm ▸ h1_s.2.2.2.1
    exact coprime_of_mul_squarefree hsqf1
  have hcop_g_d2g : Nat.Coprime g (d₂ / g) := by
    have hmul : g * (d₂ / g) = d₂ := Nat.mul_div_cancel' hg_dvd2
    have hsqf2 : Squarefree (g * (d₂ / g)) := hmul.symm ▸ h2_s.2.2.2.1
    exact coprime_of_mul_squarefree hsqf2
  have hcop_quot : Nat.Coprime (d₁ / g) (d₂ / g) := Nat.coprime_div_gcd_div_gcd hg_pos_n
  have hlcm_eq : Nat.lcm d₁ d₂ = g * ((d₁ / g) * (d₂ / g)) := by
    have hgl : g * Nat.lcm d₁ d₂ = d₁ * d₂ := Nat.gcd_mul_lcm d₁ d₂
    have h1eq : d₁ = g * (d₁ / g) := (Nat.mul_div_cancel' hg_dvd1).symm
    have h2eq : d₂ = g * (d₂ / g) := (Nat.mul_div_cancel' hg_dvd2).symm
    have hprod : g * Nat.lcm d₁ d₂ = g * (g * ((d₁ / g) * (d₂ / g))) := by
      calc g * Nat.lcm d₁ d₂ = d₁ * d₂ := hgl
        _ = (g * (d₁ / g)) * (g * (d₂ / g)) := by rw [← h1eq, ← h2eq]
        _ = g * (g * ((d₁ / g) * (d₂ / g))) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos_n hprod
  have hcop_g_prod : Nat.Coprime g ((d₁ / g) * (d₂ / g)) := hcop_g_d1g.mul_right hcop_g_d2g
  rw [hlcm_eq, selbergH_mul_of_coprime hcop_g_prod, selbergH_mul_of_coprime hcop_quot]
  have hd1_eq : selbergH d₁ = selbergH g * selbergH (d₁ / g) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hg_dvd1]
    exact selbergH_mul_of_coprime hcop_g_d1g
  have hd2_eq : selbergH d₂ = selbergH g * selbergH (d₂ / g) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hg_dvd2]
    exact selbergH_mul_of_coprime hcop_g_d2g
  rw [hd1_eq, hd2_eq]; ring

/-- Product-to-divisors identity for squarefree `d`:
    `prod_{q in d.primeFactors} (1 + w q) = sum_{e in d.divisors} prod_{q in e.primeFactors} w q`. -/
lemma prod_one_add_eq_sum_divisors_of_squarefree {d : ℕ} (hd : Squarefree d) (w : ℕ → ℝ) :
    (∏ q ∈ d.primeFactors, (1 + w q)) = ∑ e ∈ d.divisors, ∏ q ∈ e.primeFactors, w q := by
  rw [Finset.prod_one_add]
  refine Finset.sum_bij (fun (T : Finset ℕ) _ => ∏ q ∈ T, q) ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_powerset] at hT
    rw [Nat.mem_divisors]
    refine ⟨?_, hd.ne_zero⟩
    have hprod_d : ∏ q ∈ d.primeFactors, q = d := Nat.prod_primeFactors_of_squarefree hd
    rw [← hprod_d]
    exact Finset.prod_dvd_prod_of_subset T d.primeFactors id hT
  · intro T₁ hT₁ T₂ hT₂ heq
    rw [Finset.mem_powerset] at hT₁ hT₂
    have h1 : (∏ q ∈ T₁, q).primeFactors = T₁ :=
      primeFactors_prod_of_primes (fun q hq => Nat.prime_of_mem_primeFactors (hT₁ hq))
    have h2 : (∏ q ∈ T₂, q).primeFactors = T₂ :=
      primeFactors_prod_of_primes (fun q hq => Nat.prime_of_mem_primeFactors (hT₂ hq))
    rw [← h1, ← h2, heq]
  · intro e he
    rw [Nat.mem_divisors] at he
    have he_sqf : Squarefree e := hd.squarefree_of_dvd he.1
    refine ⟨e.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono he.1 he.2),
      Nat.prod_primeFactors_of_squarefree he_sqf⟩
  · intro T hT
    rw [Finset.mem_powerset] at hT
    have h1 : (∏ q ∈ T, q).primeFactors = T :=
      primeFactors_prod_of_primes (fun q hq => Nat.prime_of_mem_primeFactors (hT hq))
    rw [h1]

lemma inv_selbergH_eq_sum_selbergF {D d : ℕ} (hd : d ∈ selbergSupport D) :
    1 / selbergH d = ∑ e ∈ d.divisors, selbergF e := by
  have hsqf : Squarefree d := (mem_selbergSupport_iff.mp hd).2.2.2.1
  rw [selbergH_eq_prod hd, one_div, ← Finset.prod_inv_distrib]
  have hpt : ∀ q ∈ d.primeFactors, ((2 : ℝ) / (q : ℝ))⁻¹ = 1 + ((q : ℝ) - 2) / 2 := by
    intro q _
    rw [inv_div]; ring
  rw [Finset.prod_congr rfl hpt]
  exact prod_one_add_eq_sum_divisors_of_squarefree hsqf (fun q => ((q : ℝ) - 2) / 2)

lemma selbergG_div_selbergH_eq_sum_selbergG {D d : ℕ} (hd : d ∈ selbergSupport D) :
    selbergG d / selbergH d = ∑ t ∈ d.divisors, selbergG t := by
  have hsqf : Squarefree d := (mem_selbergSupport_iff.mp hd).2.2.2.1
  rw [selbergG, selbergH_eq_prod hd, ← Finset.prod_div_distrib]
  have hpt : ∀ q ∈ d.primeFactors,
      ((2 : ℝ) / ((q : ℝ) - 2)) / ((2 : ℝ) / (q : ℝ)) = 1 + (2 : ℝ) / ((q : ℝ) - 2) := by
    intro q hq
    have h5 : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast prime_ge_five_of_mem_selbergSupport hd hq
    have hne1 : (q : ℝ) - 2 ≠ 0 := by linarith
    have hne2 : (q : ℝ) ≠ 0 := by linarith
    field_simp; ring
  rw [Finset.prod_congr rfl hpt]
  exact prod_one_add_eq_sum_divisors_of_squarefree hsqf (fun q => (2 : ℝ) / ((q : ℝ) - 2))

lemma selbergLam_one {D : ℕ} (hD : 1 ≤ D) : selbergLam D 1 = 1 := by
  unfold selbergLam
  rw [ArithmeticFunction.moebius_apply_one, selbergH_one]
  have hfilt : (selbergSupport D).filter (fun e => 1 ∣ e) = selbergSupport D := by
    ext e; simp
  rw [hfilt]
  have hG_ne : selbergSumG D ≠ 0 := (selbergSumG_pos hD).ne'
  unfold selbergSumG at hG_ne ⊢
  push_cast
  field_simp

lemma abs_selbergLam_le_one {D d : ℕ} (hD : 1 ≤ D) (hd : d ∈ selbergSupport D) :
    |selbergLam D d| ≤ 1 := by
  have hG_pos : 0 < selbergSumG D := selbergSumG_pos hD
  have hH_pos : 0 < selbergH d := selbergH_pos hd
  have hsqf : Squarefree d := (mem_selbergSupport_iff.mp hd).2.2.2.1
  have hd_ne : d ≠ 0 := hsqf.ne_zero
  have hmu_abs : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| = 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsqf]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  have hsum_nn : 0 ≤ ∑ e ∈ (selbergSupport D).filter (fun e => d ∣ e), selbergG e :=
    Finset.sum_nonneg (fun e he => (selbergG_pos (Finset.mem_filter.mp he).1).le)
  have habs_eq : |selbergLam D d| =
      (1 / (selbergH d * selbergSumG D)) *
        ∑ e ∈ (selbergSupport D).filter (fun e => d ∣ e), selbergG e := by
    unfold selbergLam
    rw [abs_mul, abs_div, hmu_abs, abs_of_pos (mul_pos hH_pos hG_pos), abs_of_nonneg hsum_nn]
  rw [habs_eq]
  -- Rewrite sum over `e` divisible by `d` as `selbergG d * sum over r = e / d`
  set Rset := (selbergSupport (D / d)).filter (fun r => Nat.Coprime r d)
  have hsum_e : (∑ e ∈ (selbergSupport D).filter (fun e => d ∣ e), selbergG e) =
      selbergG d * ∑ r ∈ Rset, selbergG r := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun e _ => e / d) ?_ ?_ ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heS, hde⟩
      have he_m := mem_selbergSupport_iff.mp heS
      have hr_dvd : e / d ∣ e := Nat.div_dvd_of_dvd hde
      have hrS : e / d ∈ selbergSupport (D / d) := by
        have h1 := mem_selbergSupport_iff.mp (dvd_mem_selbergSupport heS hr_dvd)
        rw [mem_selbergSupport_iff]
        exact ⟨h1.1, Nat.div_le_div_right he_m.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
      have hcop : Nat.Coprime (e / d) d := by
        have hmul : (e / d) * d = e := Nat.div_mul_cancel hde
        exact coprime_of_mul_squarefree (hmul.symm ▸ he_m.2.2.2.1)
      exact Finset.mem_filter.mpr ⟨hrS, hcop⟩
    · intro e₁ he₁ e₂ he₂ heq
      have h1 := (Finset.mem_filter.mp he₁).2
      have h2 := (Finset.mem_filter.mp he₂).2
      rw [← Nat.div_mul_cancel h1, ← Nat.div_mul_cancel h2, heq]
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrS, hcop⟩
      have hr_m := mem_selbergSupport_iff.mp hrS
      have hd_m := mem_selbergSupport_iff.mp hd
      refine ⟨d * r, ?_, Nat.mul_div_cancel_left r (by omega)⟩
      refine Finset.mem_filter.mpr ⟨?_, dvd_mul_right d r⟩
      rw [mem_selbergSupport_iff]
      refine ⟨by nlinarith [hd_m.1, hr_m.1], ?_, hd_m.2.2.1.mul hr_m.2.2.1,
        (Nat.squarefree_mul hcop.symm).mpr ⟨hd_m.2.2.2.1, hr_m.2.2.2.1⟩, ?_⟩
      · calc d * r ≤ d * (D / d) := Nat.mul_le_mul_left d hr_m.2.1
          _ ≤ D := Nat.mul_div_le D d
      · intro q hq
        rw [Nat.primeFactors_mul hd_ne (by omega)] at hq
        rcases Finset.mem_union.mp hq with hqd | hqr
        · exact hd_m.2.2.2.2 q hqd
        · exact hr_m.2.2.2.2 q hqr
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heS, hde⟩
      have he_m := mem_selbergSupport_iff.mp heS
      have hcop : Nat.Coprime d (e / d) := by
        have hmul : d * (e / d) = e := Nat.mul_div_cancel' hde
        exact coprime_of_mul_squarefree (hmul.symm ▸ he_m.2.2.2.1)
      have hr_ne : e / d ≠ 0 := by
        have := Nat.div_pos (Nat.le_of_dvd (by omega) hde) (by omega); omega
      conv_lhs => rw [← Nat.mul_div_cancel' hde]
      exact selbergG_mul_of_coprime hd_ne hr_ne hcop
  -- Product `(sum_{t | d} g t) * (sum_{r in Rset} g r) <= selbergSumG D` via injective `(t, r) |-> t * r`
  have hprod_le : (∑ t ∈ d.divisors, selbergG t) * (∑ r ∈ Rset, selbergG r) ≤ selbergSumG D := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hmap : (∑ x ∈ d.divisors ×ˢ Rset, selbergG x.1 * selbergG x.2) =
        ∑ x ∈ d.divisors ×ˢ Rset, selbergG (x.1 * x.2) := by
      apply Finset.sum_congr rfl
      intro x hx
      rcases Finset.mem_product.mp hx with ⟨ht, hr⟩
      have ht_dvd : x.1 ∣ d := (Nat.mem_divisors.mp ht).1
      have ht_ne : x.1 ≠ 0 := (Nat.pos_of_dvd_of_pos ht_dvd (by omega)).ne'
      rcases Finset.mem_filter.mp hr with ⟨hrS, hcop⟩
      have hr_ne : x.2 ≠ 0 := by have := (mem_selbergSupport_iff.mp hrS).1; omega
      exact (selbergG_mul_of_coprime ht_ne hr_ne (hcop.coprime_dvd_right ht_dvd).symm).symm
    rw [hmap]
    set img := (d.divisors ×ˢ Rset).image (fun x => x.1 * x.2)
    have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) (↑(d.divisors ×ˢ Rset) : Set (ℕ × ℕ)) := by
      intro x₁ hx₁ x₂ hx₂ heq
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hx₁) with ⟨ht₁, hr₁⟩
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hx₂) with ⟨ht₂, hr₂⟩
      have hd₁ : x₁.1 ∣ d := (Nat.mem_divisors.mp ht₁).1
      have hd₂ : x₂.1 ∣ d := (Nat.mem_divisors.mp ht₂).1
      have hc₁ : Nat.Coprime x₁.2 d := (Finset.mem_filter.mp hr₁).2
      have hc₂ : Nat.Coprime x₂.2 d := (Finset.mem_filter.mp hr₂).2
      dsimp only at heq
      have hgcd1 : Nat.gcd (x₁.1 * x₁.2) d = x₁.1 := by
        rw [hc₁.gcd_mul_right_cancel x₁.1, Nat.gcd_eq_left hd₁]
      have hgcd2 : Nat.gcd (x₂.1 * x₂.2) d = x₂.1 := by
        rw [hc₂.gcd_mul_right_cancel x₂.1, Nat.gcd_eq_left hd₂]
      have hx1_eq : x₁.1 = x₂.1 := by rw [← hgcd1, ← hgcd2, heq]
      have hx1_pos : 0 < x₁.1 := Nat.pos_of_dvd_of_pos hd₁ (by omega)
      have hx2_eq : x₁.2 = x₂.2 := Nat.eq_of_mul_eq_mul_left hx1_pos (hx1_eq ▸ heq)
      exact Prod.ext hx1_eq hx2_eq
    have hsub : img ⊆ selbergSupport D := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨⟨t, r⟩, htr, rfl⟩
      rcases Finset.mem_product.mp htr with ⟨ht, hr⟩
      have ht_dvd : t ∣ d := (Nat.mem_divisors.mp ht).1
      have htS := mem_selbergSupport_iff.mp (dvd_mem_selbergSupport hd ht_dvd)
      rcases Finset.mem_filter.mp hr with ⟨hrS, hcop_rd⟩
      have hr_m := mem_selbergSupport_iff.mp hrS
      have hcop_tr : Nat.Coprime t r := (hcop_rd.coprime_dvd_right ht_dvd).symm
      rw [mem_selbergSupport_iff]
      refine ⟨by nlinarith [htS.1, hr_m.1], ?_, htS.2.2.1.mul hr_m.2.2.1,
        (Nat.squarefree_mul hcop_tr).mpr ⟨htS.2.2.2.1, hr_m.2.2.2.1⟩, ?_⟩
      · have ht_le_d : t ≤ d := Nat.le_of_dvd (by omega) ht_dvd
        calc t * r ≤ d * (D / d) := Nat.mul_le_mul ht_le_d hr_m.2.1
          _ ≤ D := Nat.mul_div_le D d
      · intro q hq
        rw [Nat.primeFactors_mul (by omega) (by omega)] at hq
        rcases Finset.mem_union.mp hq with hqt | hqr
        · exact htS.2.2.2.2 q hqt
        · exact hr_m.2.2.2.2 q hqr
    calc (∑ x ∈ d.divisors ×ˢ Rset, selbergG (x.1 * x.2))
        = ∑ m ∈ img, selbergG m := (Finset.sum_image (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ ∑ m ∈ selbergSupport D, selbergG m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => (selbergG_pos hm).le)
  calc (1 / (selbergH d * selbergSumG D)) *
        ∑ e ∈ (selbergSupport D).filter (fun e => d ∣ e), selbergG e
      = (selbergG d / selbergH d) * (∑ r ∈ Rset, selbergG r) / selbergSumG D := by
        rw [hsum_e]; ring
    _ = ((∑ t ∈ d.divisors, selbergG t) * (∑ r ∈ Rset, selbergG r)) / selbergSumG D := by
        rw [selbergG_div_selbergH_eq_sum_selbergG hd]
    _ ≤ selbergSumG D / selbergSumG D := div_le_div_of_nonneg_right hprod_le hG_pos.le
    _ = 1 := div_self hG_pos.ne'

/-- Exact diagonalization of Selberg's quadratic form:
    `sum_{d1, d2 in selbergSupport D} lambda_{d1} lambda_{d2} h(lcm(d1, d2)) = 1 / selbergSumG D`. -/
theorem selberg_quadratic_form_eq_inv {D : ℕ} (hD : 1 ≤ D) :
    (∑ d₁ ∈ selbergSupport D, ∑ d₂ ∈ selbergSupport D,
      selbergLam D d₁ * selbergLam D d₂ * selbergH (Nat.lcm d₁ d₂)) =
    1 / selbergSumG D := by
  have hG_pos : 0 < selbergSumG D := selbergSumG_pos hD
  -- Step 1: Expand `1 / h(gcd(d1, d2)) = sum_{e | gcd(d1, d2)} f(e)` and swap sums
  have hdiag : (∑ d₁ ∈ selbergSupport D, ∑ d₂ ∈ selbergSupport D,
        selbergLam D d₁ * selbergLam D d₂ * selbergH (Nat.lcm d₁ d₂)) =
      ∑ e ∈ selbergSupport D, selbergF e *
        (∑ d ∈ (selbergSupport D).filter (fun d => e ∣ d), selbergLam D d * selbergH d) ^ 2 := by
    have hpt : ∀ d₁ ∈ selbergSupport D, ∀ d₂ ∈ selbergSupport D,
        selbergLam D d₁ * selbergLam D d₂ * selbergH (Nat.lcm d₁ d₂) =
        ∑ e ∈ selbergSupport D,
          if e ∣ d₁ ∧ e ∣ d₂ then
            selbergF e * ((selbergLam D d₁ * selbergH d₁) * (selbergLam D d₂ * selbergH d₂))
          else 0 := by
      intro d₁ h1 d₂ h2
      rw [selbergH_lcm_eq h1 h2]
      have hg : Nat.gcd d₁ d₂ ∈ selbergSupport D := dvd_mem_selbergSupport h1 (Nat.gcd_dvd_left d₁ d₂)
      have hg_pos_n : 0 < Nat.gcd d₁ d₂ := (mem_selbergSupport_iff.mp hg).1
      have hinv := inv_selbergH_eq_sum_selbergF hg
      have heq : selbergLam D d₁ * selbergLam D d₂ * (selbergH d₁ * selbergH d₂ / selbergH (Nat.gcd d₁ d₂)) =
          (1 / selbergH (Nat.gcd d₁ d₂)) * ((selbergLam D d₁ * selbergH d₁) * (selbergLam D d₂ * selbergH d₂)) := by
        ring
      rw [heq, hinv, Finset.sum_mul]
      have hfilt_eq : (selbergSupport D).filter (fun e => e ∣ d₁ ∧ e ∣ d₂) = (Nat.gcd d₁ d₂).divisors := by
        ext e
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨_, h⟩; exact ⟨h, hg_pos_n.ne'⟩
        · rintro ⟨h, _⟩; exact ⟨dvd_mem_selbergSupport hg (Nat.dvd_gcd_iff.mpr h), h⟩
      rw [← Finset.sum_filter, hfilt_eq]
    calc (∑ d₁ ∈ selbergSupport D, ∑ d₂ ∈ selbergSupport D,
            selbergLam D d₁ * selbergLam D d₂ * selbergH (Nat.lcm d₁ d₂))
        = ∑ d₁ ∈ selbergSupport D, ∑ d₂ ∈ selbergSupport D, ∑ e ∈ selbergSupport D,
            if e ∣ d₁ ∧ e ∣ d₂ then
              selbergF e * ((selbergLam D d₁ * selbergH d₁) * (selbergLam D d₂ * selbergH d₂))
            else 0 :=
          Finset.sum_congr rfl (fun d₁ h1 => Finset.sum_congr rfl (fun d₂ h2 => hpt d₁ h1 d₂ h2))
      _ = ∑ e ∈ selbergSupport D, ∑ d₁ ∈ selbergSupport D, ∑ d₂ ∈ selbergSupport D,
            if e ∣ d₁ ∧ e ∣ d₂ then
              selbergF e * ((selbergLam D d₁ * selbergH d₁) * (selbergLam D d₂ * selbergH d₂))
            else 0 := by
          trans (∑ d₁ ∈ selbergSupport D, ∑ e ∈ selbergSupport D, ∑ d₂ ∈ selbergSupport D,
            if e ∣ d₁ ∧ e ∣ d₂ then
              selbergF e * ((selbergLam D d₁ * selbergH d₁) * (selbergLam D d₂ * selbergH d₂))
            else 0)
          · exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          · exact Finset.sum_comm
      _ = ∑ e ∈ selbergSupport D, selbergF e *
            (∑ d ∈ (selbergSupport D).filter (fun d => e ∣ d), selbergLam D d * selbergH d) ^ 2 := by
          apply Finset.sum_congr rfl; intro e _
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          simp_rw [Finset.mul_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro d₁ _
          by_cases h1 : e ∣ d₁
          · simp only [h1, true_and, ↓reduceIte]
          · simp [h1]
  -- Step 2: Evaluate the inner Möbius sum for each `e ∈ selbergSupport D`
  have hinner : ∀ e ∈ selbergSupport D,
      (∑ d ∈ (selbergSupport D).filter (fun d => e ∣ d), selbergLam D d * selbergH d) =
      ((ArithmeticFunction.moebius e : ℤ) : ℝ) * selbergG e / selbergSumG D := by
    intro e he
    have hstep1 : (∑ d ∈ (selbergSupport D).filter (fun d => e ∣ d), selbergLam D d * selbergH d) =
        (1 / selbergSumG D) * ∑ d ∈ (selbergSupport D).filter (fun d => e ∣ d),
          ∑ m ∈ (selbergSupport D).filter (fun m => d ∣ m),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * selbergG m := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d hd
      have hdS : d ∈ selbergSupport D := (Finset.mem_filter.mp hd).1
      have hH_ne : selbergH d ≠ 0 := (selbergH_pos hdS).ne'
      unfold selbergLam
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m _
      field_simp [hH_ne, hG_pos.ne']
    rw [hstep1]
    have hswap : (∑ d ∈ (selbergSupport D).filter (fun d => e ∣ d),
          ∑ m ∈ (selbergSupport D).filter (fun m => d ∣ m),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * selbergG m) =
        ∑ m ∈ (selbergSupport D).filter (fun m => e ∣ m),
          selbergG m * ∑ d ∈ (selbergSupport D).filter (fun d => e ∣ d ∧ d ∣ m),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) := by
      trans (∑ d ∈ selbergSupport D, ∑ m ∈ selbergSupport D,
        if e ∣ d ∧ d ∣ m then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * selbergG m else 0)
      · rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro d _
        by_cases hed : e ∣ d
        · simp [hed, Finset.sum_filter]
        · simp [hed]
      · rw [Finset.sum_comm]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro m _
        by_cases hem : e ∣ m
        · simp only [hem, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro d _
          by_cases hdm : e ∣ d ∧ d ∣ m
          · simp [hdm, mul_comm]
          · simp [hdm]
        · simp only [hem, ↓reduceIte]
          apply Finset.sum_eq_zero; intro d _
          simp only [ite_eq_right_iff]
          rintro ⟨h1, h2⟩; exact absurd (dvd_trans h1 h2) hem
    rw [hswap]
    have hmob : ∀ m ∈ (selbergSupport D).filter (fun m => e ∣ m),
        (∑ d ∈ (selbergSupport D).filter (fun d => e ∣ d ∧ d ∣ m),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
        if m = e then ((ArithmeticFunction.moebius e : ℤ) : ℝ) else 0 := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmS, hem⟩
      have hm_m := mem_selbergSupport_iff.mp hmS
      have he_m := mem_selbergSupport_iff.mp he
      have hq_pos : 0 < m / e := Nat.div_pos (Nat.le_of_dvd (by omega) hem) (by omega)
      have hcop_eq : Nat.Coprime e (m / e) := by
        have hmul : e * (m / e) = m := Nat.mul_div_cancel' hem
        exact coprime_of_mul_squarefree (hmul.symm ▸ hm_m.2.2.2.1)
      have hbij : (∑ d ∈ (selbergSupport D).filter (fun d => e ∣ d ∧ d ∣ m),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
          ∑ t ∈ (m / e).divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ) *
            ((ArithmeticFunction.moebius t : ℤ) : ℝ) := by
        refine Finset.sum_bij (fun d _ => d / e) ?_ ?_ ?_ ?_
        · intro d hd
          rcases Finset.mem_filter.mp hd with ⟨_, hed, hdm⟩
          rw [Nat.mem_divisors]
          refine ⟨?_, hq_pos.ne'⟩
          rcases hdm with ⟨k, rfl⟩
          exact ⟨k, (Nat.div_mul_right_comm hed k).symm⟩
        · intro d₁ hd₁ d₂ hd₂ heq
          have h1 := (Finset.mem_filter.mp hd₁).2.1
          have h2 := (Finset.mem_filter.mp hd₂).2.1
          rw [← Nat.div_mul_cancel h1, ← Nat.div_mul_cancel h2, heq]
        · intro t ht
          rw [Nat.mem_divisors] at ht
          refine ⟨e * t, ?_, Nat.mul_div_cancel_left t (by omega)⟩
          have hmul_dvd : e * t ∣ m := by
            rcases ht.1 with ⟨k, hk⟩
            refine ⟨k, ?_⟩
            calc m = e * (m / e) := (Nat.mul_div_cancel' hem).symm
              _ = e * (t * k) := by rw [hk]
              _ = e * t * k := by ring
          exact Finset.mem_filter.mpr ⟨dvd_mem_selbergSupport hmS hmul_dvd, dvd_mul_right e t, hmul_dvd⟩
        · intro d hd
          rcases Finset.mem_filter.mp hd with ⟨_, hed, hdm⟩
          have htdvd : d / e ∣ m / e := by
            rcases hdm with ⟨k, rfl⟩
            exact ⟨k, (Nat.div_mul_right_comm hed k).symm⟩
          have hcop_et : Nat.Coprime e (d / e) := hcop_eq.coprime_dvd_right htdvd
          have hmul_d : e * (d / e) = d := Nat.mul_div_cancel' hed
          conv_lhs => rw [← hmul_d]
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_et]
          push_cast; rfl
      rw [hbij, ← Finset.mul_sum]
      have hsum_int : (∑ t ∈ (m / e).divisors, (ArithmeticFunction.moebius t : ℤ)) =
          if m / e = 1 then 1 else 0 := by
        have h := ArithmeticFunction.moebius_mul_coe_zeta
        have hval := ArithmeticFunction.ext_iff.mp h (m / e)
        simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
          ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply, Nat.cast_ite,
          Nat.cast_one, Nat.cast_zero] at hval
        have hdiv : (∑ x ∈ Nat.divisorsAntidiagonal (m / e),
            ArithmeticFunction.moebius x.1 * if x.2 = 0 then (0 : ℤ) else 1) =
            ∑ t ∈ (m / e).divisors, ArithmeticFunction.moebius t := by
          rw [Nat.sum_divisorsAntidiagonal (f := fun a b => ArithmeticFunction.moebius a * if b = 0 then (0 : ℤ) else 1)]
          apply Finset.sum_congr rfl; intro t ht
          have hne : m / e / t ≠ 0 := by
            have hd := (Nat.mem_divisors.mp ht).1
            have := Nat.div_pos (Nat.le_of_dvd hq_pos hd) (Nat.pos_of_dvd_of_pos hd hq_pos); omega
          simp [hne]
        rw [← hdiv, hval]
      have hsum_r : (∑ t ∈ (m / e).divisors, ((ArithmeticFunction.moebius t : ℤ) : ℝ)) =
          if m / e = 1 then 1 else 0 := by
        rw [← Int.cast_sum, hsum_int]
        split_ifs <;> simp
      rw [hsum_r]
      have hiff : m / e = 1 ↔ m = e := by
        constructor
        · intro h1; rw [← Nat.mul_div_cancel' hem, h1, mul_one]
        · rintro rfl; exact Nat.div_self (by omega)
      by_cases hme : m = e
      · subst hme; simp [Nat.div_self (by omega : 0 < m)]
      · have hne : m / e ≠ 1 := mt hiff.mp hme
        simp [hme, hne]
    have hsum_eval : (∑ m ∈ (selbergSupport D).filter (fun m => e ∣ m),
          selbergG m * ∑ d ∈ (selbergSupport D).filter (fun d => e ∣ d ∧ d ∣ m),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
        selbergG e * ((ArithmeticFunction.moebius e : ℤ) : ℝ) := by
      have h1 : ∀ m ∈ (selbergSupport D).filter (fun m => e ∣ m),
          selbergG m * ∑ d ∈ (selbergSupport D).filter (fun d => e ∣ d ∧ d ∣ m),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
          if m = e then selbergG e * ((ArithmeticFunction.moebius e : ℤ) : ℝ) else 0 := by
        intro m hm
        rw [hmob m hm]
        split_ifs with hme
        · subst hme; rfl
        · ring
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
      simp [he]
    rw [hsum_eval]; ring
  -- Step 3: Substitute `hinner` into `hdiag` and simplify
  rw [hdiag]
  have hterm : ∀ e ∈ selbergSupport D,
      selbergF e * (∑ d ∈ (selbergSupport D).filter (fun d => e ∣ d), selbergLam D d * selbergH d) ^ 2 =
      selbergG e / (selbergSumG D) ^ 2 := by
    intro e he
    rw [hinner e he]
    have hsqf : Squarefree e := (mem_selbergSupport_iff.mp he).2.2.2.1
    have hmu_sq : (((ArithmeticFunction.moebius e : ℤ) : ℝ)) ^ 2 = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsqf]
      push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hfg := selbergF_mul_selbergG he
    calc selbergF e * (((ArithmeticFunction.moebius e : ℤ) : ℝ) * selbergG e / selbergSumG D) ^ 2
        = (selbergF e * selbergG e) * (((ArithmeticFunction.moebius e : ℤ) : ℝ) ^ 2) *
            (selbergG e / (selbergSumG D) ^ 2) := by ring
      _ = 1 * 1 * (selbergG e / (selbergSumG D) ^ 2) := by rw [hfg, hmu_sq]
      _ = selbergG e / (selbergSumG D) ^ 2 := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  change selbergSumG D / (selbergSumG D) ^ 2 = 1 / selbergSumG D
  field_simp [hG_pos.ne']

end SelbergQuadraticForm

section SelbergGLowerBound

/-- For any odd prime `q` and `k >= 1`, `x^2 + 1 = 0 mod q^k` has at most 2 solutions. -/
lemma rho_prime_pow_le_two {q k : ℕ} (hq : Nat.Prime q) (hq_odd : q ≠ 2) (hk : 1 ≤ k) :
    rho (q ^ k) ≤ 2 := by
  have hqk_pos : 0 < q ^ k := pow_pos hq.pos k
  have : NeZero (q ^ k) := ⟨hqk_pos.ne'⟩
  rw [rho_eq_card]
  set S : Finset (ZMod (q ^ k)) := Finset.univ.filter (fun u : ZMod (q ^ k) => u ^ 2 + 1 = 0)
  by_cases hS : S.Nonempty
  · rcases hS with ⟨u₀, hu₀⟩
    have hu₀_eq : u₀ ^ 2 + 1 = 0 := (Finset.mem_filter.mp hu₀).2
    have hsub : S ⊆ ({u₀, -u₀} : Finset (ZMod (q ^ k))) := by
      intro u hu
      have hu_eq : u ^ 2 + 1 = 0 := (Finset.mem_filter.mp hu).2
      have hdiff_zero : (u - u₀) * (u + u₀) = 0 := by
        calc (u - u₀) * (u + u₀) = (u ^ 2 + 1) - (u₀ ^ 2 + 1) := by ring
          _ = 0 - 0 := by rw [hu_eq, hu₀_eq]
          _ = 0 := sub_self 0
      -- Lift to Z: q^k divides (u.val - u0.val) * (u.val + u0.val)
      have hz_dvd : ((q ^ k : ℕ) : ℤ) ∣ ((u.val : ℤ) - (u₀.val : ℤ)) * ((u.val : ℤ) + (u₀.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simp only [ZMod.natCast_zmod_val]
        exact hdiff_zero
      -- q cannot divide both u.val - u0.val and u.val + u0.val
      have hnot_both : ¬ ((q : ℤ) ∣ (u.val : ℤ) - (u₀.val : ℤ) ∧ (q : ℤ) ∣ (u.val : ℤ) + (u₀.val : ℤ)) := by
        rintro ⟨h1, h2⟩
        have h2u0 : (q : ℤ) ∣ 2 * (u₀.val : ℤ) := by
          have : 2 * (u₀.val : ℤ) = ((u.val : ℤ) + (u₀.val : ℤ)) - ((u.val : ℤ) - (u₀.val : ℤ)) := by ring
          rw [this]; exact dvd_sub h2 h1
        have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
        have hq_not_2 : ¬ ((q : ℤ) ∣ (2 : ℤ)) := by
          intro h2d
          have h2n : q ∣ 2 := Int.ofNat_dvd.mp h2d
          have := Nat.le_of_dvd (by norm_num) h2n
          have := hq.two_le
          omega
        have hq_u0 : (q : ℤ) ∣ (u₀.val : ℤ) :=
          (hqp.dvd_or_dvd h2u0).resolve_left hq_not_2
        have hq_u0_nat : q ∣ u₀.val := Int.ofNat_dvd.mp hq_u0
        have hqk_u0sq : q ^ k ∣ u₀.val ^ 2 + 1 := by
          rw [← ZMod.natCast_eq_zero_iff]
          push_cast; simp only [ZMod.natCast_zmod_val]; exact hu₀_eq
        have hq_dvd_qk : q ∣ q ^ k := dvd_pow_self q (by omega)
        have hq_sq1 : q ∣ u₀.val ^ 2 + 1 := dvd_trans hq_dvd_qk hqk_u0sq
        have hq_sq : q ∣ u₀.val ^ 2 := dvd_pow hq_u0_nat (by norm_num)
        have hq_1 : q ∣ 1 := (Nat.dvd_add_right hq_sq).mp hq_sq1
        exact hq.not_dvd_one hq_1
      have hpow_cop : ∀ (m : ℕ) (a b : ℤ), ¬ ((q : ℤ) ∣ a) → ((q : ℤ) ^ m ∣ a * b) → (q : ℤ) ^ m ∣ b := by
        intro m
        induction m with
        | zero => intro _ _ _ _; simp
        | succ m ih =>
          intro a b hna hdvd
          have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
          have hq_ab : (q : ℤ) ∣ a * b := dvd_trans ⟨(q : ℤ) ^ m, by ring⟩ hdvd
          have hq_b : (q : ℤ) ∣ b := (hqp.dvd_or_dvd hq_ab).resolve_left hna
          rcases hq_b with ⟨b', rfl⟩
          have hq_ne : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
          have hdvd' : (q : ℤ) ^ m ∣ a * b' := by
            rcases hdvd with ⟨c, hc⟩
            refine ⟨c, ?_⟩
            have hmul : (q : ℤ) * (a * b') = (q : ℤ) * ((q : ℤ) ^ m * c) := by
              calc (q : ℤ) * (a * b') = a * ((q : ℤ) * b') := by ring
                _ = (q : ℤ) ^ (m + 1) * c := hc
                _ = (q : ℤ) * ((q : ℤ) ^ m * c) := by ring
            exact mul_left_cancel₀ hq_ne hmul
          rcases ih a b' hna hdvd' with ⟨c, hc⟩
          exact ⟨c, by rw [hc]; ring⟩
      have hz_dvd' : (q : ℤ) ^ k ∣ ((u.val : ℤ) - (u₀.val : ℤ)) * ((u.val : ℤ) + (u₀.val : ℤ)) := by
        simpa [Nat.cast_pow] using hz_dvd
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : (q : ℤ) ∣ (u.val : ℤ) - (u₀.val : ℤ)
      · have hnot2 : ¬ ((q : ℤ) ∣ (u.val : ℤ) + (u₀.val : ℤ)) := fun h2 => hnot_both ⟨h1, h2⟩
        have hdvd1 : (q : ℤ) ^ k ∣ (u.val : ℤ) - (u₀.val : ℤ) :=
          hpow_cop k ((u.val : ℤ) + (u₀.val : ℤ)) ((u.val : ℤ) - (u₀.val : ℤ)) hnot2
            (by rw [mul_comm]; exact hz_dvd')
        left
        have hz0 : (((u.val : ℤ) - (u₀.val : ℤ) : ℤ) : ZMod (q ^ k)) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa [Nat.cast_pow] using hdvd1
        push_cast at hz0
        simp only [ZMod.natCast_zmod_val] at hz0
        exact sub_eq_zero.mp hz0
      · have hdvd2 : (q : ℤ) ^ k ∣ (u.val : ℤ) + (u₀.val : ℤ) :=
          hpow_cop k ((u.val : ℤ) - (u₀.val : ℤ)) ((u.val : ℤ) + (u₀.val : ℤ)) h1 hz_dvd'
        right
        have hz0 : (((u.val : ℤ) + (u₀.val : ℤ) : ℤ) : ZMod (q ^ k)) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa [Nat.cast_pow] using hdvd2
        push_cast at hz0
        simp only [ZMod.natCast_zmod_val] at hz0
        exact eq_neg_of_add_eq_zero_left hz0
    calc S.card ≤ ({u₀, -u₀} : Finset (ZMod (q ^ k))).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    omega

/-- For any odd `n >= 1`, `rho n <= 2 ^ n.primeFactors.card`. -/
lemma rho_odd_le_two_pow : ∀ n : ℕ, 1 ≤ n → Odd n → rho n ≤ 2 ^ n.primeFactors.card := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hodd
    by_cases hn1 : n = 1
    · subst hn1; simp [rho_one]
    · have hgt1 : 1 < n := by omega
      set q := n.minFac
      have hq : Nat.Prime q := Nat.minFac_prime (by omega)
      have hq_dvd : q ∣ n := Nat.minFac_dvd n
      have hq_odd : q ≠ 2 := by
        intro h2
        rw [h2] at hq_dvd
        rcases hodd with ⟨m, hm⟩
        rcases hq_dvd with ⟨c, hc⟩
        omega
      set k := n.factorization q
      have hk : 1 ≤ k := by
        have hpos : 0 < k := Nat.Prime.factorization_pos_of_dvd hq (by omega) hq_dvd
        omega
      set m := n / q ^ k
      have hqk_dvd : q ^ k ∣ n := Nat.ordProj_dvd n q
      have hmul : q ^ k * m = n := Nat.mul_div_cancel' hqk_dvd
      have hcop : Nat.Coprime (q ^ k) m := (Nat.coprime_ordCompl hq (by omega)).pow_left k
      have hm_pos : 1 ≤ m :=
        Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul; omega)
      have hm_odd : Odd m := by
        rcases Nat.even_or_odd m with ⟨r, hr⟩ | hm_o
        · exfalso
          have h2m : 2 ∣ m := ⟨r, by omega⟩
          have h2n : 2 ∣ n := dvd_trans h2m ⟨q ^ k, by rw [mul_comm]; exact hmul.symm⟩
          rcases hodd with ⟨t, ht⟩
          rcases h2n with ⟨c, hc⟩
          omega
        · exact hm_o
      have hqk_gt1 : 1 < q ^ k := one_lt_pow₀ hq.one_lt (by omega)
      have hm_lt : m < n := by
        calc m = 1 * m := (one_mul m).symm
          _ < q ^ k * m := Nat.mul_lt_mul_of_pos_right hqk_gt1 (by omega)
          _ = n := hmul
      have hrho_mul : rho n = rho (q ^ k) * rho m := by
        rw [← hmul]; exact rho_mul_of_coprime hcop
      have hpf : n.primeFactors = insert q m.primeFactors := by
        rw [← hmul, Nat.primeFactors_mul (pow_pos hq.pos k).ne' (by omega),
          Nat.primeFactors_pow q (by omega), hq.primeFactors, Finset.singleton_union]
      have hq_notin : q ∉ m.primeFactors := by
        intro hqm
        have hq_m : q ∣ m := Nat.dvd_of_mem_primeFactors hqm
        have hq_qk : q ∣ q ^ k := dvd_pow_self q (by omega)
        have hq_1 : q ∣ Nat.gcd (q ^ k) m := Nat.dvd_gcd hq_qk hq_m
        rw [hcop.gcd_eq_one] at hq_1
        exact hq.not_dvd_one hq_1
      rw [hrho_mul, hpf, Finset.card_insert_of_notMem hq_notin, pow_succ']
      exact Nat.mul_le_mul (rho_prime_pow_le_two hq hq_odd hk) (ih m hm_lt hm_pos hm_odd)

/-- If `n` is odd and `rho n > 0`, every prime factor of `n` is `= 1 mod 4`. -/
lemma rho_odd_pos_imp_mod4 {n : ℕ} (hodd : Odd n) (hrho : 0 < rho n) :
    ∀ q ∈ n.primeFactors, q % 4 = 1 := by
  have hn_ne : n ≠ 0 := by intro h; subst h; simp [rho_zero] at hrho
  have : NeZero n := ⟨hn_ne⟩
  rw [rho_eq_card] at hrho
  rcases Finset.card_pos.mp hrho with ⟨u, hu⟩
  have hu_eq : u ^ 2 + 1 = 0 := (Finset.mem_filter.mp hu).2
  have hn_dvd : n ∣ u.val ^ 2 + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast; simp only [ZMod.natCast_zmod_val]; exact hu_eq
  intro q hq
  have hq_pr : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  have hq_odd : q ≠ 2 := by
    intro h2; subst h2
    rcases hodd with ⟨m, hm⟩
    rcases hq_dvd with ⟨c, hc⟩
    omega
  have hq_mod : q % 4 = 1 ∨ q % 4 = 3 := by
    rcases hq_pr.eq_two_or_odd with rfl | h2
    · exact absurd rfl hq_odd
    · omega
  rcases hq_mod with h1 | h3
  · exact h1
  · exfalso
    have hq_sq1 : q ∣ u.val ^ 2 + 1 := dvd_trans hq_dvd hn_dvd
    have : NeZero q := ⟨hq_pr.ne_zero⟩
    have hq_zero : ((u.val : ZMod q) ^ 2 + 1) = 0 := by
      have := (ZMod.natCast_eq_zero_iff (u.val ^ 2 + 1) q).mpr hq_sq1
      push_cast at this; exact this
    have hrho_q_pos : 0 < rho q := by
      rw [rho_eq_card]
      exact Finset.card_pos.mpr ⟨(u.val : ZMod q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_zero⟩⟩
    rw [rho_prime_eq_zero hq_pr h3] at hrho_q_pos
    omega

/-- Number of coprime positive pairs `(a, b)` with `a^2 + b^2 = n` is at most `rho n`. -/
lemma card_coprime_sum_sq_le_rho {n : ℕ} (hn : 1 ≤ n) :
    (((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
      (fun ab => ab.1 ^ 2 + ab.2 ^ 2 = n ∧ Nat.Coprime ab.1 ab.2)).card) ≤ rho n := by
  have : NeZero n := ⟨by omega⟩
  rw [rho_eq_card]
  set P := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun ab => ab.1 ^ 2 + ab.2 ^ 2 = n ∧ Nat.Coprime ab.1 ab.2)
  set R := (Finset.univ : Finset (ZMod n)).filter (fun u : ZMod n => u ^ 2 + 1 = 0)
  have hcop_bn : ∀ ab ∈ P, Nat.Coprime ab.2 n := by
    intro ab hab
    rcases (Finset.mem_filter.mp hab).2 with ⟨hsum, hcop⟩
    rw [← hsum]
    have h1 : Nat.Coprime ab.2 (ab.1 ^ 2) := (hcop.symm).pow_right 2
    have h2 : Nat.gcd ab.2 (ab.1 ^ 2 + ab.2 ^ 2) = Nat.gcd ab.2 (ab.1 ^ 2) := by
      rw [sq ab.2, Nat.gcd_add_mul_right_right ab.2 (ab.1 ^ 2) ab.2]
    change Nat.gcd ab.2 (ab.1 ^ 2 + ab.2 ^ 2) = 1
    rw [h2]; exact h1.gcd_eq_one
  refine Finset.card_le_card_of_injOn
    (fun ab : ℕ × ℕ => (ab.1 : ZMod n) * ((ab.2 : ZMod n)⁻¹)) ?_ ?_
  · intro ab hab
    have habP : ab ∈ P := Finset.mem_coe.mp hab
    have hsum : ab.1 ^ 2 + ab.2 ^ 2 = n := (Finset.mem_filter.mp habP).2.1
    have hunit : IsUnit (ab.2 : ZMod n) := (ZMod.isUnit_iff_coprime ab.2 n).mpr (hcop_bn ab habP)
    have hinv : (ab.2 : ZMod n) * (ab.2 : ZMod n)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hunit
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hsq_sum : (ab.1 : ZMod n) ^ 2 + (ab.2 : ZMod n) ^ 2 = 0 := by
      have : ((ab.1 ^ 2 + ab.2 ^ 2 : ℕ) : ZMod n) = (n : ZMod n) := congrArg Nat.cast hsum
      push_cast at this
      simpa [ZMod.natCast_self] using this
    calc ((ab.1 : ZMod n) * (ab.2 : ZMod n)⁻¹) ^ 2 + 1
        = ((ab.1 : ZMod n) ^ 2 + (ab.2 : ZMod n) ^ 2) * ((ab.2 : ZMod n)⁻¹) ^ 2 := by
          have : ((ab.2 : ZMod n) * (ab.2 : ZMod n)⁻¹) ^ 2 = 1 := by rw [hinv]; ring
          linear_combination -this
      _ = 0 * ((ab.2 : ZMod n)⁻¹) ^ 2 := by rw [hsq_sum]
      _ = 0 := zero_mul _
  · intro ab₁ hab₁ ab₂ hab₂ heq
    have h1P : ab₁ ∈ P := Finset.mem_coe.mp hab₁
    have h2P : ab₂ ∈ P := Finset.mem_coe.mp hab₂
    rcases Finset.mem_filter.mp h1P with ⟨h1I, hsum1, _⟩
    rcases Finset.mem_filter.mp h2P with ⟨h2I, hsum2, _⟩
    rcases Finset.mem_product.mp h1I with ⟨ha1, hb1⟩
    rcases Finset.mem_product.mp h2I with ⟨ha2, hb2⟩
    have ha1_1 : 1 ≤ ab₁.1 := (Finset.mem_Icc.mp ha1).1
    have hb1_1 : 1 ≤ ab₁.2 := (Finset.mem_Icc.mp hb1).1
    have ha2_1 : 1 ≤ ab₂.1 := (Finset.mem_Icc.mp ha2).1
    have hb2_1 : 1 ≤ ab₂.2 := (Finset.mem_Icc.mp hb2).1
    have hu1 : (ab₁.2 : ZMod n) * (ab₁.2 : ZMod n)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime ab₁.2 n).mpr (hcop_bn ab₁ h1P))
    have hu2 : (ab₂.2 : ZMod n) * (ab₂.2 : ZMod n)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime ab₂.2 n).mpr (hcop_bn ab₂ h2P))
    have hcross_zmod : (ab₁.1 : ZMod n) * (ab₂.2 : ZMod n) = (ab₂.1 : ZMod n) * (ab₁.2 : ZMod n) := by
      have hmul := congrArg (fun z : ZMod n => z * (ab₁.2 : ZMod n) * (ab₂.2 : ZMod n)) heq
      dsimp only at hmul
      linear_combination hmul - (ab₁.1 : ZMod n) * (ab₂.2 : ZMod n) * hu1 +
        (ab₂.1 : ZMod n) * (ab₁.2 : ZMod n) * hu2
    have hcross_dvd : (n : ℤ) ∣ (ab₁.1 : ℤ) * (ab₂.2 : ℤ) - (ab₂.1 : ℤ) * (ab₁.2 : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; exact sub_eq_zero.mpr hcross_zmod
    have hsum1z : (ab₁.1 : ℤ) ^ 2 + (ab₁.2 : ℤ) ^ 2 = (n : ℤ) := by exact_mod_cast hsum1
    have hsum2z : (ab₂.1 : ℤ) ^ 2 + (ab₂.2 : ℤ) ^ 2 = (n : ℤ) := by exact_mod_cast hsum2
    have hbrah : ((ab₁.1 : ℤ) * ab₂.1 + (ab₁.2 : ℤ) * ab₂.2) ^ 2 +
        ((ab₁.1 : ℤ) * ab₂.2 - (ab₂.1 : ℤ) * ab₁.2) ^ 2 = (n : ℤ) ^ 2 := by
      nlinarith
    have hpos_term : (0 : ℤ) < (ab₁.1 : ℤ) * ab₂.1 + (ab₁.2 : ℤ) * ab₂.2 := by positivity
    rcases hcross_dvd with ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra hne
      have hk1 : (1 : ℤ) ≤ k ^ 2 := by rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      have hsq : (n : ℤ) ^ 2 ≤ ((ab₁.1 : ℤ) * ab₂.2 - (ab₂.1 : ℤ) * ab₁.2) ^ 2 := by
        rw [hk]; nlinarith
      nlinarith
    have hcross_eq : (ab₁.1 : ℤ) * ab₂.2 = (ab₂.1 : ℤ) * ab₁.2 := by
      rw [hk0, mul_zero] at hk; linarith
    have ha_sq : (ab₁.1 : ℤ) ^ 2 = (ab₂.1 : ℤ) ^ 2 := by
      have hmul : (ab₁.1 : ℤ) ^ 2 * (n : ℤ) = (ab₂.1 : ℤ) ^ 2 * (n : ℤ) := by
        calc (ab₁.1 : ℤ) ^ 2 * (n : ℤ)
            = (ab₁.1 : ℤ) ^ 2 * ((ab₂.1 : ℤ) ^ 2 + (ab₂.2 : ℤ) ^ 2) := by rw [hsum2z]
          _ = (ab₁.1 : ℤ) ^ 2 * (ab₂.1 : ℤ) ^ 2 + ((ab₁.1 : ℤ) * ab₂.2) ^ 2 := by ring
          _ = (ab₁.1 : ℤ) ^ 2 * (ab₂.1 : ℤ) ^ 2 + ((ab₂.1 : ℤ) * ab₁.2) ^ 2 := by rw [hcross_eq]
          _ = (ab₂.1 : ℤ) ^ 2 * ((ab₁.1 : ℤ) ^ 2 + (ab₁.2 : ℤ) ^ 2) := by ring
          _ = (ab₂.1 : ℤ) ^ 2 * (n : ℤ) := by rw [hsum1z]
      exact mul_right_cancel₀ (by exact_mod_cast (by omega : n ≠ 0)) hmul
    have ha_eq : ab₁.1 = ab₂.1 :=
      Nat.pow_left_injective (by norm_num : 2 ≠ 0) (by exact_mod_cast ha_sq)
    have hb_sq : ab₁.2 ^ 2 = ab₂.2 ^ 2 := by rw [← ha_eq] at hsum2; omega
    have hb_eq : ab₁.2 = ab₂.2 :=
      Nat.pow_left_injective (by norm_num : 2 ≠ 0) hb_sq
    exact Prod.ext ha_eq hb_eq

/-- Smooth reciprocal sum bound: `sum_{1 <= m <= D, primeFactors(m) subset S} 1/m <= prod_{q in S} q/(q-1)`. -/
lemma sum_smooth_inv_le_prod (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q) (D : ℕ) :
    (∑ m ∈ (Finset.Icc 1 D).filter (fun m => m.primeFactors ⊆ S), (1 : ℝ) / (m : ℝ)) ≤
    ∏ q ∈ S, ((q : ℝ) / ((q : ℝ) - 1)) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 D).filter (fun m => m.primeFactors ⊆ ∅) ⊆ {1} := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hpf⟩
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
      rw [Finset.mem_singleton]
      by_contra hne
      have hgt1 : 1 < m := by omega
      have hmin : m.minFac ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m, by omega⟩
      exact Finset.notMem_empty _ (hpf hmin)
    calc (∑ m ∈ (Finset.Icc 1 D).filter (fun m => m.primeFactors ⊆ ∅), (1 : ℝ) / (m : ℝ))
        ≤ ∑ m ∈ ({1} : Finset ℕ), (1 : ℝ) / (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | insert q S hq_notin ih =>
    have hq_pr : Nat.Prime q := hS q (Finset.mem_insert_self q S)
    have hS' : ∀ p ∈ S, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hq_notin]
    set A := (Finset.Icc 1 D).filter (fun m => m.primeFactors ⊆ insert q S)
    set B := (Finset.Icc 1 D).filter (fun m => m.primeFactors ⊆ S)
    -- Every m in A factors as q^k * m' with k in range (D + 1) and m' in B
    have hsub_img : A ⊆ ((Finset.range (D + 1)) ×ˢ B).image (fun km => q ^ km.1 * km.2) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hpf⟩
      rcases Finset.mem_Icc.mp hmI with ⟨hm1, hmD⟩
      set k := m.factorization q
      set m' := m / q ^ k
      have hqk_dvd : q ^ k ∣ m := Nat.ordProj_dvd m q
      have hmul : q ^ k * m' = m := Nat.mul_div_cancel' hqk_dvd
      have hm'_pos : 1 ≤ m' :=
        Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul; omega)
      have hm'_le : m' ≤ D := by
        have : m' ≤ q ^ k * m' := Nat.le_mul_of_pos_left m' (pow_pos hq_pr.pos k)
        omega
      have hk_le : k ≤ D := by
        have h2k : k < 2 ^ k := Nat.lt_two_pow_self
        have hqk_ge : 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left hq_pr.two_le k
        have hqk_le : q ^ k ≤ m := Nat.le_of_dvd (by omega) hqk_dvd
        omega
      have hm'_pf : m'.primeFactors ⊆ S := by
        intro p hp
        have hp_m : p ∈ m.primeFactors := by
          rw [← hmul, Nat.primeFactors_mul (pow_pos hq_pr.pos k).ne' (by omega)]
          exact Finset.mem_union_right _ hp
        rcases Finset.mem_insert.mp (hpf hp_m) with rfl | hpS
        · exfalso
          have hcop : Nat.Coprime (p ^ k) m' := (Nat.coprime_ordCompl hq_pr (by omega)).pow_left k
          have hp_dvd_m' : p ∣ m' := Nat.dvd_of_mem_primeFactors hp
          by_cases hk0 : k = 0
          · have hpf_pos : 0 < m.factorization p :=
              Nat.Prime.factorization_pos_of_dvd hq_pr (by omega) (Nat.dvd_of_mem_primeFactors hp_m)
            omega
          · have hq_dvd_qk : p ∣ p ^ k := dvd_pow_self p hk0
            have h1 := Nat.dvd_gcd hq_dvd_qk hp_dvd_m'
            rw [hcop.gcd_eq_one] at h1
            exact hq_pr.not_dvd_one h1
        · exact hpS
      rw [Finset.mem_image]
      refine ⟨(k, m'), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm'_pos, hm'_le⟩, hm'_pf⟩⟩, hmul⟩
    have hsum_le : (∑ m ∈ A, (1 : ℝ) / (m : ℝ)) ≤
        (∑ k ∈ Finset.range (D + 1), (1 / (q : ℝ)) ^ k) * (∑ m' ∈ B, (1 : ℝ) / (m' : ℝ)) := by
      set img : Finset ℕ := ((Finset.range (D + 1)) ×ˢ B).image (fun km : ℕ × ℕ => q ^ km.1 * km.2)
      have h1 : (∑ m ∈ A, (1 : ℝ) / (m : ℝ)) ≤ ∑ m ∈ img, (1 : ℝ) / (m : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => by positivity)
      have h2 : (∑ m ∈ img, (1 : ℝ) / (m : ℝ)) ≤
          ∑ km ∈ (Finset.range (D + 1)) ×ˢ B, (1 : ℝ) / ((q ^ km.1 * km.2 : ℕ) : ℝ) :=
        Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
      have h3 : (∑ km ∈ (Finset.range (D + 1)) ×ˢ B, (1 : ℝ) / ((q ^ km.1 * km.2 : ℕ) : ℝ)) =
          (∑ k ∈ Finset.range (D + 1), (1 / (q : ℝ)) ^ k) * (∑ m' ∈ B, (1 : ℝ) / (m' : ℝ)) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro m' _
        simp only [Nat.cast_mul, Nat.cast_pow, one_div_pow]; ring
      exact h1.trans (h2.trans h3.le)
    have hgeom : (∑ k ∈ Finset.range (D + 1), (1 / (q : ℝ)) ^ k) ≤ (q : ℝ) / ((q : ℝ) - 1) := by
      have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pr.one_lt
      have hr_lt1 : 1 / (q : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact hq_gt1
      have hr_ne1 : 1 / (q : ℝ) ≠ 1 := ne_of_lt hr_lt1
      rw [geom_sum_eq hr_ne1]
      have hrewrite : ((1 / (q : ℝ)) ^ (D + 1) - 1) / (1 / (q : ℝ) - 1) =
          (1 - (1 / (q : ℝ)) ^ (D + 1)) / (1 - 1 / (q : ℝ)) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [hrewrite]
      have hden_pos : 0 < 1 - 1 / (q : ℝ) := by linarith
      have hnum_le : 1 - (1 / (q : ℝ)) ^ (D + 1) ≤ 1 := by
        have : (0 : ℝ) ≤ (1 / (q : ℝ)) ^ (D + 1) := by positivity
        linarith
      have hle : (1 - (1 / (q : ℝ)) ^ (D + 1)) / (1 - 1 / (q : ℝ)) ≤ 1 / (1 - 1 / (q : ℝ)) :=
        div_le_div_of_nonneg_right hnum_le hden_pos.le
      have heq : 1 / (1 - 1 / (q : ℝ)) = (q : ℝ) / ((q : ℝ) - 1) := by
        have hq0 : (q : ℝ) ≠ 0 := by linarith
        have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hq0, hq1]
      linarith
    have hB_nn : 0 ≤ ∑ m' ∈ B, (1 : ℝ) / (m' : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
    have hq_nn : 0 ≤ (q : ℝ) / ((q : ℝ) - 1) := by
      have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pr.one_lt
      positivity
    calc (∑ m ∈ A, (1 : ℝ) / (m : ℝ))
        ≤ (∑ k ∈ Finset.range (D + 1), (1 / (q : ℝ)) ^ k) * (∑ m' ∈ B, (1 : ℝ) / (m' : ℝ)) := hsum_le
      _ ≤ ((q : ℝ) / ((q : ℝ) - 1)) * (∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))) :=
          mul_le_mul hgeom (ih hS') hB_nn hq_nn

/-- Grouping odd `n <= D` by radical `e in selbergSupport D` bounds the sum by `selbergG e`. -/
lemma sum_rad_eq_le_selbergG {D e : ℕ} (he : e ∈ selbergSupport D) :
    (∑ n ∈ (Finset.Icc 1 D).filter (fun n => n.primeFactors = e.primeFactors),
      (2 : ℝ) ^ e.primeFactors.card / (n : ℝ)) ≤ selbergG e := by
  have he_m := mem_selbergSupport_iff.mp he
  have he_prod : ∏ q ∈ e.primeFactors, q = e :=
    Nat.prod_primeFactors_of_squarefree he_m.2.2.2.1
  have he_dvd : ∀ n ∈ (Finset.Icc 1 D).filter (fun n => n.primeFactors = e.primeFactors), e ∣ n := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hpf⟩
    have hn_ne : n ≠ 0 := by have := (Finset.mem_Icc.mp hnI).1; omega
    rw [← he_prod]
    exact Nat.prod_primeFactors_dvd n |> fun h => by rwa [hpf] at h
  have hsum_eq : (∑ n ∈ (Finset.Icc 1 D).filter (fun n => n.primeFactors = e.primeFactors),
        (2 : ℝ) ^ e.primeFactors.card / (n : ℝ)) ≤
      ((2 : ℝ) ^ e.primeFactors.card / (e : ℝ)) *
        (∑ m ∈ (Finset.Icc 1 D).filter (fun m => m.primeFactors ⊆ e.primeFactors),
          (1 : ℝ) / (m : ℝ)) := by
    rw [Finset.mul_sum]
    have hmap : ∀ n ∈ (Finset.Icc 1 D).filter (fun n => n.primeFactors = e.primeFactors),
        (2 : ℝ) ^ e.primeFactors.card / (n : ℝ) =
        ((2 : ℝ) ^ e.primeFactors.card / (e : ℝ)) * ((1 : ℝ) / ((n / e : ℕ) : ℝ)) := by
      intro n hn
      have hd := he_dvd n hn
      have hnat : n = e * (n / e) := (Nat.mul_div_cancel' hd).symm
      have hmul : (n : ℝ) = (e : ℝ) * ((n / e : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [hmul]; ring
    rw [Finset.sum_congr rfl hmap]
    -- Direct injective image into smooth numbers `m = n / e`
    set T := (Finset.Icc 1 D).filter (fun n => n.primeFactors = e.primeFactors)
    set U := (Finset.Icc 1 D).filter (fun m => m.primeFactors ⊆ e.primeFactors)
    have hinj : Set.InjOn (fun n => n / e) (↑T : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ hq
      have d1 := he_dvd n₁ (Finset.mem_coe.mp hn₁)
      have d2 := he_dvd n₂ (Finset.mem_coe.mp hn₂)
      dsimp only at hq
      rw [← Nat.mul_div_cancel' d1, ← Nat.mul_div_cancel' d2, hq]
    have hsub : T.image (fun n => n / e) ⊆ U := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      rcases Finset.mem_filter.mp hn with ⟨hnI, hpf⟩
      rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnD⟩
      have hd := he_dvd n hn
      have hq_pos : 1 ≤ n / e := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)
      have hq_le : n / e ≤ D := (Nat.div_le_self n e).trans hnD
      have hq_pf : (n / e).primeFactors ⊆ e.primeFactors := by
        intro q hq
        rw [← hpf]
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
          dvd_trans (Nat.dvd_of_mem_primeFactors hq) (Nat.div_dvd_of_dvd hd), by omega⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩, hq_pf⟩
    calc (∑ n ∈ T, ((2 : ℝ) ^ e.primeFactors.card / (e : ℝ)) * ((1 : ℝ) / ((n / e : ℕ) : ℝ)))
        = ∑ m ∈ T.image (fun n => n / e),
            ((2 : ℝ) ^ e.primeFactors.card / (e : ℝ)) * ((1 : ℝ) / (m : ℝ)) :=
          (Finset.sum_image
            (f := fun m : ℕ => ((2 : ℝ) ^ e.primeFactors.card / (e : ℝ)) * ((1 : ℝ) / (m : ℝ)))
            (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ ∑ m ∈ U, ((2 : ℝ) ^ e.primeFactors.card / (e : ℝ)) * ((1 : ℝ) / (m : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hsmooth := sum_smooth_inv_le_prod e.primeFactors (fun q hq => Nat.prime_of_mem_primeFactors hq) D
  have hpref_nn : 0 ≤ (2 : ℝ) ^ e.primeFactors.card / (e : ℝ) := by positivity
  calc (∑ n ∈ (Finset.Icc 1 D).filter (fun n => n.primeFactors = e.primeFactors),
          (2 : ℝ) ^ e.primeFactors.card / (n : ℝ))
      ≤ ((2 : ℝ) ^ e.primeFactors.card / (e : ℝ)) *
          (∏ q ∈ e.primeFactors, ((q : ℝ) / ((q : ℝ) - 1))) :=
        hsum_eq.trans (mul_le_mul_of_nonneg_left hsmooth hpref_nn)
    _ = ∏ q ∈ e.primeFactors, ((2 : ℝ) / ((q : ℝ) - 1)) := by
        have he_cast : (e : ℝ) = ∏ q ∈ e.primeFactors, (q : ℝ) := by
          conv_lhs => rw [← he_prod]
          push_cast; rfl
        rw [he_cast, ← Finset.prod_const, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro q hq
        have hq_pr : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
        have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pr.ne_zero
        have hq1 : (q : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pr.two_le
          linarith
        field_simp [hq0, hq1]
    _ ≤ ∏ q ∈ e.primeFactors, ((2 : ℝ) / ((q : ℝ) - 2)) := by
        have hprod_le : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
            (∀ q ∈ s, 0 ≤ f q ∧ f q ≤ g q) → ∏ q ∈ s, f q ≤ ∏ q ∈ s, g q := by
          intro s f g
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | insert a s ha ihs =>
            intro hfg
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            have ha0 := hfg a (Finset.mem_insert_self a s)
            have hs0 : ∀ q ∈ s, 0 ≤ f q ∧ f q ≤ g q :=
              fun q hq => hfg q (Finset.mem_insert_of_mem hq)
            exact mul_le_mul ha0.2 (ihs hs0)
              (Finset.prod_nonneg (fun q hq => (hs0 q hq).1)) (ha0.1.trans ha0.2)
        refine hprod_le e.primeFactors _ _ (fun q hq => ?_)
        have hq5 : (5 : ℝ) ≤ (q : ℝ) := by
          have hpr := Nat.prime_of_mem_primeFactors hq
          have hmod := he_m.2.2.2.2 q hq
          have : 5 ≤ q := by have := hpr.two_le; omega
          exact_mod_cast this
        exact ⟨div_nonneg (by norm_num) (by linarith),
          by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith⟩
    _ = selbergG e := rfl

/-- Elementary harmonic lower bound: `log R <= sum_{u=1}^R 1/u` for `R >= 1`. -/
lemma log_le_harmonic_sum {R : ℕ} (hR : 1 ≤ R) :
    Real.log (R : ℝ) ≤ ∑ u ∈ Finset.Icc 1 R, (1 : ℝ) / (u : ℝ) := by
  have hstrong : ∀ N : ℕ, Real.log ((N + 1 : ℕ) : ℝ) ≤ ∑ u ∈ Finset.Icc 1 N, (1 : ℝ) / (u : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) ≤
          1 / ((m + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div (by positivity) hm1_pos.ne']
        have hdiv : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 + 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hm1_pos.ne']; ring
        rw [hdiv]
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / ((m + 1 : ℕ) : ℝ))
        linarith
      linarith
  have hle : Real.log (R : ℝ) ≤ Real.log ((R + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hR) (by exact_mod_cast Nat.le_succ R)
  exact hle.trans (hstrong R)

/-- Elementary `sum_{k=1}^D 1/k^2 <= 2` (local alias). -/
lemma selberg_sum_inv_sq_le_two (D : ℕ) :
    (∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 2 := by
  induction D with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; norm_num
    · have hm1 : 1 ≤ m := by omega
      have hgoal : ∀ N : ℕ, 1 ≤ N →
          (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 2 - 1 / (N : ℝ) := by
        intro N hN
        induction N with
        | zero => omega
        | succ n ihn =>
          by_cases hn0 : n = 0
          · subst hn0; norm_num
          · have hn1 : 1 ≤ n := by omega
            have hsp : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsp, Finset.sum_insert (by simp)]
            have h1 := ihn hn1
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
            have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
              push_cast
              have hdiff : 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
                field_simp [hn_pos.ne', (by linarith : (n : ℝ) + 1 ≠ 0)]; ring
              rw [hdiff]
              exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
            linarith
      have h1 := hgoal (m + 1) (by omega)
      have hpos : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
      linarith

/-- Elementary lattice-sum lower bound: `selbergSumG D >= log D / 130` for `D >= 256`. -/
theorem selbergSumG_lower {D : ℕ} (hD : 256 ≤ D) :
    Real.log (D : ℝ) / 130 ≤ selbergSumG D := by
  set R := Nat.sqrt D / 4
  have hsqrt_ge : 16 ≤ Nat.sqrt D := by
    rw [Nat.le_sqrt]; omega
  have hR_ge : 4 ≤ R := by omega
  -- Lower bound on lattice sum over `1 <= u <= R, 1 <= v <= u`
  set L := ∑ u ∈ Finset.Icc 1 R, ∑ v ∈ Finset.Icc 1 u,
    (1 : ℝ) / (((2 * u) ^ 2 + (2 * v + 1) ^ 2 : ℕ) : ℝ)
  have hL_lower : Real.log (R : ℝ) / 13 ≤ L := by
    have hpt : ∀ u ∈ Finset.Icc 1 R, ∀ v ∈ Finset.Icc 1 u,
        (1 : ℝ) / (13 * (u : ℝ) ^ 2) ≤
        (1 : ℝ) / (((2 * u) ^ 2 + (2 * v + 1) ^ 2 : ℕ) : ℝ) := by
      intro u hu v hv
      have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
      have hv_le : v ≤ u := (Finset.mem_Icc.mp hv).2
      have hle_nat : (2 * u) ^ 2 + (2 * v + 1) ^ 2 ≤ 13 * u ^ 2 := by nlinarith
      have hpos : (0 : ℝ) < (((2 * u) ^ 2 + (2 * v + 1) ^ 2 : ℕ) : ℝ) := by positivity
      exact one_div_le_one_div_of_le hpos (by exact_mod_cast hle_nat)
    have h1 : (∑ u ∈ Finset.Icc 1 R, ∑ v ∈ Finset.Icc 1 u, (1 : ℝ) / (13 * (u : ℝ) ^ 2)) ≤ L :=
      Finset.sum_le_sum (fun u hu => Finset.sum_le_sum (fun v hv => hpt u hu v hv))
    have h2 : (∑ u ∈ Finset.Icc 1 R, ∑ _v ∈ Finset.Icc 1 u, (1 : ℝ) / (13 * (u : ℝ) ^ 2)) =
        (1 / 13 : ℝ) * ∑ u ∈ Finset.Icc 1 R, (1 : ℝ) / (u : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u hu
      have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
      have hu0 : (u : ℝ) ≠ 0 := by exact_mod_cast (by omega : u ≠ 0)
      rw [Finset.sum_const, Nat.card_Icc, show u + 1 - 1 = u by omega, nsmul_eq_mul]
      field_simp [hu0]
    have hlog := log_le_harmonic_sum (by omega : 1 ≤ R)
    linarith
  -- Upper bound on L by factoring out k = gcd(2u, 2v+1)
  have hL_upper : L ≤ 2 * selbergSumG D := by
    set S_uv := (Finset.Icc 1 R).sigma (fun u => Finset.Icc 1 u)
    have hL_eq : L = ∑ x ∈ S_uv, (1 : ℝ) / (((2 * x.1) ^ 2 + (2 * x.2 + 1) ^ 2 : ℕ) : ℝ) := by
      dsimp only [L, S_uv]; rw [Finset.sum_sigma]
    rw [hL_eq]
    set oddGood := (Finset.Icc 1 D).filter (fun n => Odd n ∧ 0 < rho n)
    set T_kn := (Finset.Icc 1 D) ×ˢ oddGood
    -- Map each `(u, v)` to `(k, n)` where `k = gcd(2u, 2v+1)` and `n = (2u/k)^2 + (2v+1)/k ^ 2`
    set f_k : (Σ _ : ℕ, ℕ) → ℕ := fun x => Nat.gcd (2 * x.1) (2 * x.2 + 1)
    set f_n : (Σ _ : ℕ, ℕ) → ℕ := fun x => ((2 * x.1) / f_k x) ^ 2 + ((2 * x.2 + 1) / f_k x) ^ 2
    have hmem_T : ∀ x ∈ S_uv, (f_k x, f_n x) ∈ T_kn := by
      intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hu, hv⟩
      rcases Finset.mem_Icc.mp hu with ⟨hu1, huR⟩
      rcases Finset.mem_Icc.mp hv with ⟨hv1, hvu⟩
      have hk_pos : 1 ≤ f_k x := Nat.gcd_pos_of_pos_left (2 * x.2 + 1) (by omega)
      have hsq_le_D : (2 * x.1) ^ 2 + (2 * x.2 + 1) ^ 2 ≤ D := by
        have h13 : (2 * x.1) ^ 2 + (2 * x.2 + 1) ^ 2 ≤ 13 * R ^ 2 := by nlinarith
        have hR4 : 4 * R ≤ Nat.sqrt D := Nat.mul_div_le (Nat.sqrt D) 4
        have hsq : Nat.sqrt D ^ 2 ≤ D := by rw [sq]; exact Nat.sqrt_le D
        nlinarith
      have hmul_eq : (f_k x) ^ 2 * f_n x = (2 * x.1) ^ 2 + (2 * x.2 + 1) ^ 2 := by
        have hd1 : f_k x ∣ 2 * x.1 := Nat.gcd_dvd_left _ _
        have hd2 : f_k x ∣ 2 * x.2 + 1 := Nat.gcd_dvd_right _ _
        dsimp only [f_n]
        calc (f_k x) ^ 2 * (((2 * x.1) / f_k x) ^ 2 + ((2 * x.2 + 1) / f_k x) ^ 2)
            = (f_k x * ((2 * x.1) / f_k x)) ^ 2 + (f_k x * ((2 * x.2 + 1) / f_k x)) ^ 2 := by ring
          _ = (2 * x.1) ^ 2 + (2 * x.2 + 1) ^ 2 := by
              rw [Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
      have hn_pos : 1 ≤ f_n x :=
        Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul_eq; nlinarith)
      have hn_le_D : f_n x ≤ D := by
        have : f_n x ≤ (f_k x) ^ 2 * f_n x := Nat.le_mul_of_pos_left _ (by positivity)
        omega
      have hk_le_D : f_k x ≤ D := by
        have : f_k x ≤ (f_k x) ^ 2 := Nat.le_self_pow (by norm_num) _
        have : (f_k x) ^ 2 ≤ (f_k x) ^ 2 * f_n x := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hsum_odd : Odd ((2 * x.1) ^ 2 + (2 * x.2 + 1) ^ 2) := by
        refine ⟨2 * x.1 ^ 2 + 2 * x.2 ^ 2 + 2 * x.2, ?_⟩; ring
      have hn_odd : Odd (f_n x) := by
        rcases Nat.even_or_odd (f_n x) with ⟨r, hr⟩ | ho
        · exfalso
          have h2n : 2 ∣ f_n x := ⟨r, by omega⟩
          have h2s : 2 ∣ (2 * x.1) ^ 2 + (2 * x.2 + 1) ^ 2 :=
            dvd_trans h2n ⟨(f_k x) ^ 2, by rw [← hmul_eq, mul_comm]⟩
          rcases hsum_odd with ⟨t, ht⟩
          rcases h2s with ⟨c, hc⟩
          omega
        · exact ho
      have hcop_ab : Nat.Coprime ((2 * x.1) / f_k x) ((2 * x.2 + 1) / f_k x) :=
        Nat.coprime_div_gcd_div_gcd (by omega : 0 < f_k x)
      have ha_pos : 1 ≤ (2 * x.1) / f_k x :=
        Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) (by omega)
      have hb_pos : 1 ≤ (2 * x.2 + 1) / f_k x :=
        Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) (by omega)
      have ha_le : (2 * x.1) / f_k x ≤ f_n x := by
        have : (2 * x.1) / f_k x ≤ ((2 * x.1) / f_k x) ^ 2 := Nat.le_self_pow (by norm_num) _
        dsimp only [f_n]; omega
      have hb_le : (2 * x.2 + 1) / f_k x ≤ f_n x := by
        have : (2 * x.2 + 1) / f_k x ≤ ((2 * x.2 + 1) / f_k x) ^ 2 := Nat.le_self_pow (by norm_num) _
        dsimp only [f_n]; omega
      have hrho_pos : 0 < rho (f_n x) := by
        have hle := card_coprime_sum_sq_le_rho hn_pos
        have hmem_pair : ((2 * x.1) / f_k x, (2 * x.2 + 1) / f_k x) ∈
            (Finset.Icc 1 (f_n x) ×ˢ Finset.Icc 1 (f_n x)).filter
              (fun ab => ab.1 ^ 2 + ab.2 ^ 2 = f_n x ∧ Nat.Coprime ab.1 ab.2) := by
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
          exact ⟨⟨⟨ha_pos, ha_le⟩, ⟨hb_pos, hb_le⟩⟩, rfl, hcop_ab⟩
        have hcp := Finset.card_pos.mpr ⟨_, hmem_pair⟩
        omega
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le_D⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn_pos, hn_le_D⟩, hn_odd, hrho_pos⟩⟩
    -- Group `S_uv` by `(f_k x, f_n x) in T_kn`
    have hgroup : (∑ x ∈ S_uv, (1 : ℝ) / (((2 * x.1) ^ 2 + (2 * x.2 + 1) ^ 2 : ℕ) : ℝ)) =
        ∑ kn ∈ T_kn, ∑ x ∈ S_uv.filter (fun x => (f_k x, f_n x) = kn),
          (1 : ℝ) / (((kn.1 : ℝ) ^ 2) * (kn.2 : ℝ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmem_T]
      apply Finset.sum_congr rfl; intro kn _
      apply Finset.sum_congr rfl; intro x hx
      rcases Finset.mem_filter.mp hx with ⟨_, hfx⟩
      have h1 : f_k x = kn.1 := congrArg Prod.fst hfx
      have h2 : f_n x = kn.2 := congrArg Prod.snd hfx
      have hd1 : f_k x ∣ 2 * x.1 := Nat.gcd_dvd_left _ _
      have hd2 : f_k x ∣ 2 * x.2 + 1 := Nat.gcd_dvd_right _ _
      have hmul_eq : (f_k x) ^ 2 * f_n x = (2 * x.1) ^ 2 + (2 * x.2 + 1) ^ 2 := by
        dsimp only [f_n]
        calc (f_k x) ^ 2 * (((2 * x.1) / f_k x) ^ 2 + ((2 * x.2 + 1) / f_k x) ^ 2)
            = (f_k x * ((2 * x.1) / f_k x)) ^ 2 + (f_k x * ((2 * x.2 + 1) / f_k x)) ^ 2 := by ring
          _ = (2 * x.1) ^ 2 + (2 * x.2 + 1) ^ 2 := by
              rw [Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
      rw [← hmul_eq, h1, h2]; push_cast; rfl
    rw [hgroup]
    -- Each fiber has cardinality `<= rho kn.2`
    have hfiber_card : ∀ kn ∈ T_kn,
        (S_uv.filter (fun x => (f_k x, f_n x) = kn)).card ≤ rho kn.2 := by
      intro kn hkn
      rcases Finset.mem_product.mp hkn with ⟨_, hn_mem⟩
      have hn1 : 1 ≤ kn.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn_mem).1).1
      calc (S_uv.filter (fun x => (f_k x, f_n x) = kn)).card
          ≤ ((Finset.Icc 1 kn.2 ×ˢ Finset.Icc 1 kn.2).filter
              (fun ab => ab.1 ^ 2 + ab.2 ^ 2 = kn.2 ∧ Nat.Coprime ab.1 ab.2)).card := by
            refine Finset.card_le_card_of_injOn
              (fun x => ((2 * x.1) / kn.1, (2 * x.2 + 1) / kn.1)) ?_ ?_
            · intro x hx
              rcases Finset.mem_filter.mp (Finset.mem_coe.mp hx) with ⟨hxS, hfx⟩
              have h1 : f_k x = kn.1 := congrArg Prod.fst hfx
              have h2 : f_n x = kn.2 := congrArg Prod.snd hfx
              rcases Finset.mem_sigma.mp hxS with ⟨hu, hv⟩
              have hu1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hu).1
              have hk_pos : 0 < kn.1 := by rw [← h1]; exact Nat.gcd_pos_of_pos_left _ (by omega)
              have hsum : ((2 * x.1) / kn.1) ^ 2 + ((2 * x.2 + 1) / kn.1) ^ 2 = kn.2 := by
                rw [← h1]; exact h2
              have hcop : Nat.Coprime ((2 * x.1) / kn.1) ((2 * x.2 + 1) / kn.1) := by
                rw [← h1]
                exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (by omega))
              have ha1 : 1 ≤ (2 * x.1) / kn.1 :=
                Nat.div_pos (Nat.le_of_dvd (by omega) (h1 ▸ Nat.gcd_dvd_left _ _)) hk_pos
              have hb1 : 1 ≤ (2 * x.2 + 1) / kn.1 :=
                Nat.div_pos (Nat.le_of_dvd (by omega) (h1 ▸ Nat.gcd_dvd_right _ _)) hk_pos
              have ha2 : (2 * x.1) / kn.1 ≤ kn.2 :=
                (Nat.le_self_pow (by norm_num : 2 ≠ 0) ((2 * x.1) / kn.1)).trans
                  (by rw [← hsum]; exact Nat.le_add_right _ _)
              have hb2 : (2 * x.2 + 1) / kn.1 ≤ kn.2 :=
                (Nat.le_self_pow (by norm_num : 2 ≠ 0) ((2 * x.2 + 1) / kn.1)).trans
                  (by rw [← hsum]; exact Nat.le_add_left _ _)
              rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
              exact ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hsum, hcop⟩
            · intro x₁ hx₁ x₂ hx₂ heq
              have hfx1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)).2
              have hfx2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₂)).2
              have hk1 : f_k x₁ = kn.1 := congrArg Prod.fst hfx1
              have hk2 : f_k x₂ = kn.1 := congrArg Prod.fst hfx2
              have ha_eq : (2 * x₁.1) / kn.1 = (2 * x₂.1) / kn.1 := congrArg Prod.fst heq
              have hb_eq : (2 * x₁.2 + 1) / kn.1 = (2 * x₂.2 + 1) / kn.1 := congrArg Prod.snd heq
              have hd1a : kn.1 ∣ 2 * x₁.1 := by rw [← hk1]; exact Nat.gcd_dvd_left _ _
              have hd2a : kn.1 ∣ 2 * x₂.1 := by rw [← hk2]; exact Nat.gcd_dvd_left _ _
              have hd1b : kn.1 ∣ 2 * x₁.2 + 1 := by rw [← hk1]; exact Nat.gcd_dvd_right _ _
              have hd2b : kn.1 ∣ 2 * x₂.2 + 1 := by rw [← hk2]; exact Nat.gcd_dvd_right _ _
              have h2u : 2 * x₁.1 = 2 * x₂.1 := by
                rw [← Nat.mul_div_cancel' hd1a, ← Nat.mul_div_cancel' hd2a, ha_eq]
              have h2v : 2 * x₁.2 + 1 = 2 * x₂.2 + 1 := by
                rw [← Nat.mul_div_cancel' hd1b, ← Nat.mul_div_cancel' hd2b, hb_eq]
              cases x₁; cases x₂
              dsimp only at h2u h2v
              simp only [Sigma.mk.inj_iff, heq_eq_eq]
              exact ⟨by omega, by omega⟩
        _ ≤ rho kn.2 := card_coprime_sum_sq_le_rho hn1
    have hsum_kn : (∑ kn ∈ T_kn, ∑ _x ∈ S_uv.filter (fun x => (f_k x, f_n x) = kn),
          (1 : ℝ) / (((kn.1 : ℝ) ^ 2) * (kn.2 : ℝ))) ≤
        (∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k : ℝ) ^ 2) *
          (∑ n ∈ oddGood, (rho n : ℝ) / (n : ℝ)) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      apply Finset.sum_le_sum; intro kn hkn
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : ((S_uv.filter (fun x => (f_k x, f_n x) = kn)).card : ℝ) ≤ (rho kn.2 : ℝ) := by
        exact_mod_cast hfiber_card kn hkn
      have hmul_le : ((S_uv.filter (fun x => (f_k x, f_n x) = kn)).card : ℝ) *
          ((1 : ℝ) / ((kn.1 : ℝ) ^ 2 * (kn.2 : ℝ))) ≤
          (rho kn.2 : ℝ) * ((1 : ℝ) / ((kn.1 : ℝ) ^ 2 * (kn.2 : ℝ))) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      calc ((S_uv.filter (fun x => (f_k x, f_n x) = kn)).card : ℝ) *
              ((1 : ℝ) / ((kn.1 : ℝ) ^ 2 * (kn.2 : ℝ)))
          ≤ (rho kn.2 : ℝ) * ((1 : ℝ) / ((kn.1 : ℝ) ^ 2 * (kn.2 : ℝ))) := hmul_le
        _ = (1 : ℝ) / (kn.1 : ℝ) ^ 2 * ((rho kn.2 : ℝ) / (kn.2 : ℝ)) := by ring
    -- Bound `sum_{n in oddGood} rho n / n <= selbergSumG D` by grouping by radical
    have hoddGood_le : (∑ n ∈ oddGood, (rho n : ℝ) / (n : ℝ)) ≤ selbergSumG D := by
      set rad : ℕ → ℕ := fun n => ∏ q ∈ n.primeFactors, q
      have hmaps : ∀ n ∈ oddGood, rad n ∈ selbergSupport D := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnI, hodd, hrho⟩
        rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnD⟩
        have hrad_dvd : rad n ∣ n := Nat.prod_primeFactors_dvd n
        have hrad_pos : 1 ≤ rad n := Nat.pos_of_dvd_of_pos hrad_dvd (by omega)
        have hrad_le : rad n ≤ D := (Nat.le_of_dvd (by omega) hrad_dvd).trans hnD
        have hrad_odd : Odd (rad n) := by
          rcases Nat.even_or_odd (rad n) with ⟨r, hr⟩ | ho
          · exfalso
            have h2r : 2 ∣ rad n := ⟨r, by omega⟩
            have h2n : 2 ∣ n := dvd_trans h2r hrad_dvd
            rcases hodd with ⟨t, ht⟩
            rcases h2n with ⟨c, hc⟩
            omega
          · exact ho
        have hrad_sqf : Squarefree (rad n) := by
          rw [Nat.squarefree_iff_prime_squarefree]
          intro p hp hp2
          have hp_dvd_rad : p ∣ rad n := dvd_trans ⟨p, by ring⟩ hp2
          -- Product of distinct primes is squarefree
          have hsqf_prod : ∀ s : Finset ℕ, (∀ q ∈ s, Nat.Prime q) → Squarefree (∏ q ∈ s, q) := by
            intro s
            induction s using Finset.induction_on with
            | empty => intro _; simp
            | insert q s hq ihs =>
              intro hs
              rw [Finset.prod_insert hq]
              have hq_pr := hs q (Finset.mem_insert_self q s)
              have hs' : ∀ r ∈ s, Nat.Prime r := fun r hr => hs r (Finset.mem_insert_of_mem hr)
              have hcop : Nat.Coprime q (∏ r ∈ s, r) :=
                Nat.Coprime.prod_right (fun r hr =>
                  (hq_pr.coprime_iff_not_dvd).mpr (fun hd =>
                    hq (((Nat.prime_dvd_prime_iff_eq hq_pr (hs' r hr)).mp hd) ▸ hr)))
              exact (Nat.squarefree_mul hcop).mpr ⟨hq_pr.squarefree, ihs hs'⟩
          exact (Nat.squarefree_iff_prime_squarefree.mp
            (hsqf_prod n.primeFactors (fun q hq => Nat.prime_of_mem_primeFactors hq))) p hp hp2
        have hrad_pf : (rad n).primeFactors = n.primeFactors := by
          ext q
          simp only [Nat.mem_primeFactors]
          constructor
          · rintro ⟨hq_pr, hq_dvd, _⟩
            exact ⟨hq_pr, dvd_trans hq_dvd hrad_dvd, by omega⟩
          · rintro ⟨hq_pr, hq_dvd, _⟩
            exact ⟨hq_pr, Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd, by omega⟩),
              by omega⟩
        rw [mem_selbergSupport_iff]
        refine ⟨hrad_pos, hrad_le, hrad_odd, hrad_sqf, ?_⟩
        rw [hrad_pf]
        exact rho_odd_pos_imp_mod4 hodd hrho
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_le_sum; intro e he
      have he_m := mem_selbergSupport_iff.mp he
      have he_prod : ∏ q ∈ e.primeFactors, q = e :=
        Nat.prod_primeFactors_of_squarefree he_m.2.2.2.1
      have hsub : oddGood.filter (fun n => rad n = e) ⊆
          (Finset.Icc 1 D).filter (fun n => n.primeFactors = e.primeFactors) := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnG, hrad_eq⟩
        rcases Finset.mem_filter.mp hnG with ⟨hnI, _, _⟩
        rw [Finset.mem_filter]
        refine ⟨hnI, ?_⟩
        ext q
        simp only [Nat.mem_primeFactors]
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
        constructor
        · rintro ⟨hq_pr, hq_dvd, _⟩
          have hq_rad : q ∣ rad n :=
            Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd, by omega⟩)
          rw [hrad_eq] at hq_rad
          exact ⟨hq_pr, hq_rad, by omega⟩
        · rintro ⟨hq_pr, hq_dvd, _⟩
          rw [← hrad_eq] at hq_dvd
          exact ⟨hq_pr, dvd_trans hq_dvd (Nat.prod_primeFactors_dvd n), by omega⟩
      calc (∑ n ∈ oddGood.filter (fun n => rad n = e), (rho n : ℝ) / (n : ℝ))
          ≤ ∑ n ∈ oddGood.filter (fun n => rad n = e), (2 : ℝ) ^ e.primeFactors.card / (n : ℝ) := by
            apply Finset.sum_le_sum; intro n hn
            have hnG := (Finset.mem_filter.mp hn).1
            have hnI := (Finset.mem_filter.mp hnG).1
            have hodd := (Finset.mem_filter.mp hnG).2.1
            have hpf_eq : n.primeFactors = e.primeFactors := (Finset.mem_filter.mp (hsub hn)).2
            have hrho_le : (rho n : ℝ) ≤ (2 : ℝ) ^ e.primeFactors.card := by
              rw [← hpf_eq]
              exact_mod_cast rho_odd_le_two_pow n (Finset.mem_Icc.mp hnI).1 hodd
            exact div_le_div_of_nonneg_right hrho_le (by positivity)
        _ ≤ ∑ n ∈ (Finset.Icc 1 D).filter (fun n => n.primeFactors = e.primeFactors),
              (2 : ℝ) ^ e.primeFactors.card / (n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ selbergG e := sum_rad_eq_le_selbergG he
    calc (∑ kn ∈ T_kn, ∑ _x ∈ S_uv.filter (fun x => (f_k x, f_n x) = kn),
            (1 : ℝ) / (((kn.1 : ℝ) ^ 2) * (kn.2 : ℝ)))
        ≤ (∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k : ℝ) ^ 2) *
            (∑ n ∈ oddGood, (rho n : ℝ) / (n : ℝ)) := hsum_kn
      _ ≤ 2 * selbergSumG D :=
          mul_le_mul (selberg_sum_inv_sq_le_two D) hoddGood_le
            (Finset.sum_nonneg (fun _ _ => by positivity)) (by norm_num)
  -- Compare log D with 5 * log R: since R >= 4, D <= (sqrt D + 1)^2 <= (5 * R)^2 = 25 * R^2 <= R^5
  have hD_le_R5 : (D : ℝ) ≤ (R : ℝ) ^ 5 := by
    have hs_le : Nat.sqrt D ≤ 4 * R + 3 := by omega
    have hD_lt : D < (Nat.sqrt D + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt D
    have hnat : D ≤ R ^ 5 := by
      have h5R : Nat.sqrt D + 1 ≤ 5 * R := by omega
      have h25 : 25 ≤ R ^ 3 :=
        (by norm_num : 25 ≤ 4 ^ 3).trans (Nat.pow_le_pow_left hR_ge 3)
      calc D ≤ (Nat.sqrt D + 1) ^ 2 := hD_lt.le
        _ ≤ (5 * R) ^ 2 := Nat.pow_le_pow_left h5R 2
        _ = 25 * R ^ 2 := by ring
        _ ≤ R ^ 3 * R ^ 2 := Nat.mul_le_mul_right _ h25
        _ = R ^ 5 := by ring
    exact_mod_cast hnat
  have hlog_D : Real.log (D : ℝ) ≤ 5 * Real.log (R : ℝ) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (D : ℝ)) hD_le_R5
    rw [Real.log_pow] at h1
    push_cast at h1; exact h1
  linarith

end SelbergGLowerBound

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

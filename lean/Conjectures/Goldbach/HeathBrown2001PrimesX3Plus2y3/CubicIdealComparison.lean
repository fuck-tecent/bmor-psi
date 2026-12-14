import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicPrimeSplitting
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.ComparisonMainTerm
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.PrimeIdealCountingCubic

/-!
# Module 9D-1: Ideal-Side Comparison Density, Type I Asymptotic & Prime Count Limit

Establishes the complete ideal-side comparison model `B_{N,Y}` for Heath-Brown (2001):
1. Unconditional Type I ideal count `typeI_ideal_count_B_all` for all nonzero `α` and `X > 0`.
2. Ideal local survival factor `idealLocalSurvival p = (1 - 1/p) * Lchi3InvEulerFactor p 1`,
   ideal Type I density `idealTypeIDensity p = 1 - idealLocalSurvival p`, and quantitative
   proximity `|typeIDensity p - idealTypeIDensity p| <= 6 / p^2` for all primes `p >= 5`.
3. Inclusion-exclusion Type I asymptotic for `siftedFundDomain X Y`:
     |#{z in siftedFundDomain X Y : β | z} - gamma0 * (X / |N(β)|) * prod_{p <= Y} idealLocalSurvival p|
       <= C_Y * (X / |N(β)|)^(2/3)
   for every nonzero `β` with `Coprime |N(β)| (primorial Y)`.
4. Ideal comparison scaling `idealCompScale N Y` and `idealMainTermConst Y`, exact identity
     `idealCompScale N Y * (3 * N^3) = idealMainTermConst Y * N^2`,
   and convergence `idealMainTermConst Y -> sigma0` via `gamma0_eq_Lchi3Real_one`.
5. Prime count asymptotic of `siftedFundDomain (3 * N^3) Y`:
     `idealCompScale N Y * siftedCubicPrimeCount (3 * N^3) Y / (N^2 / (3 * log N)) -> idealMainTermConst Y`.
-/

namespace HeathBrown2001

open Filter Topology
open scoped Classical

/-! ## Section 1: Unconditional Type I Ideal Count -/

/-- Unconditional Type I ideal count in `fundDomainFinset X` for ALL nonzero `α` and `X > 0`:
    removes the `|N(α)| <= X` restriction from `typeI_ideal_count_B` by noting that when
    `X < |N(α)|` the filtered count is 0 and `X / |N(α)| <= (X / |N(α)|)^(2/3)`. -/
theorem typeI_ideal_count_B_all :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : CubicInt) (_ : α ≠ 0) (X : ℝ), 0 < X →
      |(((fundDomainFinset X).filter (fun z => α ∣ z)).card : ℝ) -
        gamma0 * X / (α.norm.natAbs : ℝ)| ≤
        C * (X / (α.norm.natAbs : ℝ)) ^ ((2 : ℝ) / 3) := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := typeI_ideal_count_B
  refine ⟨max C₀ gamma0, lt_of_lt_of_le hC₀pos (le_max_left _ _), ?_⟩
  intro α hα X hX
  by_cases hle : (α.norm.natAbs : ℝ) ≤ X
  · have h := hC₀ α hα X hle
    have hpow_nn : 0 ≤ (X / (α.norm.natAbs : ℝ)) ^ ((2 : ℝ) / 3) :=
      Real.rpow_nonneg (div_nonneg hX.le (Nat.cast_nonneg _)) _
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_nn)
  · push Not at hle
    have hna_pos : (0 : ℝ) < (α.norm.natAbs : ℝ) := lt_trans hX hle
    have hcard0 : ((fundDomainFinset X).filter (fun z => α ∣ z)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z hz hdvd
      have ⟨hdom, hzle⟩ := mem_fundDomainFinset.mp hz
      have hzpos : 0 < z.norm := norm_pos_of_inFundDomain hdom
      have hz_nat : (z.norm.natAbs : ℤ) = z.norm := Int.natAbs_of_nonneg hzpos.le
      rcases hdvd with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := by
        intro hq0
        rw [hq0, mul_zero] at hq
        exact ne_zero_of_inFundDomain hdom hq
      have hq_norm_pos : 0 < q.norm.natAbs :=
        Int.natAbs_pos.mpr (mt (CubicInt.norm_eq_zero_iff q).mp hq_ne)
      have hdiv : α.norm.natAbs ≤ z.norm.natAbs := by
        have hm : z.norm.natAbs = α.norm.natAbs * q.norm.natAbs := by
          rw [hq, CubicInt.norm_mul, Int.natAbs_mul]
        rw [hm]
        exact Nat.le_mul_of_pos_right _ hq_norm_pos
      have hle' : (α.norm.natAbs : ℝ) ≤ X := by
        calc (α.norm.natAbs : ℝ) ≤ (z.norm.natAbs : ℝ) := by exact_mod_cast hdiv
          _ = (z.norm : ℝ) := by rw [← Int.cast_natCast, hz_nat]
          _ ≤ X := hzle
      linarith
    rw [hcard0, Nat.cast_zero, zero_sub, abs_neg]
    set t : ℝ := X / (α.norm.natAbs : ℝ)
    have ht_pos : 0 < t := div_pos hX hna_pos
    have ht_le1 : t ≤ 1 := (div_le_one hna_pos).mpr hle.le
    have ht_rpow : t ≤ t ^ ((2 : ℝ) / 3) := by
      calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
        _ ≤ t ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le1 (by norm_num)
    have hgamma_nn : 0 ≤ gamma0 := gamma0_pos.le
    have hterm_nn : 0 ≤ gamma0 * t := mul_nonneg hgamma_nn ht_pos.le
    rw [mul_div_assoc, abs_of_nonneg hterm_nn]
    calc gamma0 * t ≤ gamma0 * t ^ ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left ht_rpow hgamma_nn
      _ ≤ max C₀ gamma0 * t ^ ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht_pos.le _)

/-! ## Section 2: Ideal Local Survival Factor & Density Proximity -/

/-- Local survival probability of canonical ideals coprime to `p`:
    `prod_{pi in canonPrimesOver p} (1 - 1 / N(pi))`. -/
noncomputable def idealLocalSurvival (p : ℕ) : ℝ :=
  ∏ π ∈ canonPrimesOver p, (1 - 1 / (π.norm.natAbs : ℝ))

/-- Ideal-side Type I density at a rational prime `p`:
    `g_K(p) = 1 - idealLocalSurvival p`. -/
noncomputable def idealTypeIDensity (p : ℕ) : ℝ :=
  1 - idealLocalSurvival p

/-- Exact formula for `idealLocalSurvival p` at every rational prime `p`:
    `idealLocalSurvival p = (1 - 1 / p) * Lchi3InvEulerFactor p 1`. -/
theorem idealLocalSurvival_eq {p : ℕ} (hp : p.Prime) :
    idealLocalSurvival p = (1 - 1 / (p : ℝ)) * Lchi3InvEulerFactor p 1 := by
  have h := prod_canonPrimesOver_euler_eq hp (show (0 : ℝ) < 1 by norm_num)
  have h1 : (p : ℝ) ^ (-(1 : ℝ)) = 1 / (p : ℝ) := by
    rw [Real.rpow_neg_one, one_div]
  rw [h1] at h
  rw [← h]
  unfold idealLocalSurvival
  refine Finset.prod_congr rfl (fun π _ => ?_)
  rw [Real.rpow_neg_one, one_div]

lemma idealLocalSurvival_pos {p : ℕ} (hp : p.Prime) : 0 < idealLocalSurvival p := by
  rw [idealLocalSurvival_eq hp]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have h1 : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  exact mul_pos h1 (Lchi3InvEulerFactor_pos hp le_rfl)

lemma idealLocalSurvival_le_one {p : ℕ} (hp : p.Prime) : idealLocalSurvival p ≤ 1 := by
  unfold idealLocalSurvival
  have hprod : ∀ S : Finset CubicInt,
      (∀ π ∈ S, 0 ≤ 1 - 1 / (π.norm.natAbs : ℝ) ∧ 1 - 1 / (π.norm.natAbs : ℝ) ≤ 1) →
      ∏ π ∈ S, (1 - 1 / (π.norm.natAbs : ℝ)) ≤ 1 := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hS
      rw [Finset.prod_insert ha]
      have ha_bd := hS a (Finset.mem_insert_self a s)
      have hs_le := ih (fun π hπ => hS π (Finset.mem_insert_of_mem hπ))
      have hs_nn : 0 ≤ ∏ π ∈ s, (1 - 1 / (π.norm.natAbs : ℝ)) :=
        Finset.prod_nonneg (fun π hπ => (hS π (Finset.mem_insert_of_mem hπ)).1)
      nlinarith
  refine hprod (canonPrimesOver p) (fun π hπ => ?_)
  have hcp := (mem_canonPrimesOver_iff hp).mp hπ |>.1
  have hgt1 : (1 : ℝ) < (π.norm.natAbs : ℝ) := by
    exact_mod_cast norm_natAbs_gt_one_of_isCanonPrime hcp
  have hinv_le : 1 / (π.norm.natAbs : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hgt1.le
  have hinv_nn : 0 ≤ 1 / (π.norm.natAbs : ℝ) := by positivity
  exact ⟨by linarith, by linarith⟩

/-- Quantitative comparison between the cubic-form Type I density `typeIDensity p` and the
    ideal Type I density `idealTypeIDensity p` for all primes `p >= 5`:
      `|typeIDensity p - idealTypeIDensity p| <= 6 / p^2`. -/
theorem abs_typeIDensity_sub_idealTypeIDensity_le {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    |typeIDensity p - idealTypeIDensity p| ≤ 6 / (p : ℝ) ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp5r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have htd : typeIDensity p = (cubicRootCount p : ℝ) / ((p : ℝ) + 1) := by
    rw [typeIDensity_prime hp, rhoCubic_eq_cubicRootCount]
  have hchi := cubicRootCount_eq_one_add_chi3NormCoeff hp hp5
  have haReal_eq : aReal p = (cubicRootCount p : ℝ) - 1 := by
    have hre := congrArg Complex.re hchi
    simp only [Complex.natCast_re, Complex.add_re, Complex.one_re] at hre
    unfold aReal; linarith
  have hrc_le : (cubicRootCount p : ℝ) ≤ 3 := by
    have := cubicRootCount_le_three hp hp5
    exact_mod_cast this
  have hrc_nn : (0 : ℝ) ≤ (cubicRootCount p : ℝ) := Nat.cast_nonneg _
  have hdiff_eq : typeIDensity p - idealTypeIDensity p =
      idealLocalSurvival p - (1 - typeIDensity p) := by
    unfold idealTypeIDensity; ring
  rw [hdiff_eq, idealLocalSurvival_eq hp, htd]
  unfold Lchi3InvEulerFactor
  have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have h0 : p % 3 ≠ 0 := fun h => by
      have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
      omega
    omega
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := by linarith
  rcases hmod3 with hmod1 | hmod2
  · have hnot2 : p % 3 ≠ 2 := by omega
    simp only [hp, hp5, hnot2, and_self, ↓reduceIte, Real.rpow_one, mul_one]
    have hpow2 : (p : ℝ) ^ (2 : ℝ) = (p : ℝ) ^ 2 := Real.rpow_two (p : ℝ)
    rw [hpow2, haReal_eq]
    have hexact : (1 - 1 / (p : ℝ)) * (1 - ((cubicRootCount p : ℝ) - 1) / (p : ℝ) + 1 / (p : ℝ) ^ 2) -
        (1 - (cubicRootCount p : ℝ) / ((p : ℝ) + 1)) =
        (((cubicRootCount p : ℝ) - 1) * (p : ℝ) - 1) / ((p : ℝ) ^ 3 * ((p : ℝ) + 1)) := by
      field_simp [hp_ne, hp1_ne]
      ring
    rw [hexact, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (p : ℝ) ^ 3 * ((p : ℝ) + 1))]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnum_le : |((cubicRootCount p : ℝ) - 1) * (p : ℝ) - 1| ≤ 3 * (p : ℝ) := by
      rw [abs_le]; constructor <;> nlinarith
    calc |((cubicRootCount p : ℝ) - 1) * (p : ℝ) - 1| * (p : ℝ) ^ 2
        ≤ (3 * (p : ℝ)) * (p : ℝ) ^ 2 := by nlinarith
      _ ≤ 6 * ((p : ℝ) ^ 3 * ((p : ℝ) + 1)) := by nlinarith
  · simp only [hp, hp5, hmod2, and_self, ↓reduceIte, mul_one]
    have hpow2 : (p : ℝ) ^ (2 : ℝ) = (p : ℝ) ^ 2 := Real.rpow_two (p : ℝ)
    rw [hpow2]
    have hrc1 : (cubicRootCount p : ℝ) = 1 := by
      have ha0 : aReal p = 0 := by
        simpa [pow_one] using ((aReal_and_bNat_of_mod_three_eq_two hp hmod2 (by omega) 1).1 rfl).1
      linarith
    rw [hrc1]
    have hexact : (1 - 1 / (p : ℝ)) * (1 - 1 / (p : ℝ) ^ 2) - (1 - 1 / ((p : ℝ) + 1)) =
        (-2 * (p : ℝ) ^ 2 + 1) / ((p : ℝ) ^ 3 * ((p : ℝ) + 1)) := by
      field_simp [hp_ne, hp1_ne]
      ring
    rw [hexact, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (p : ℝ) ^ 3 * ((p : ℝ) + 1))]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnum_le : |-2 * (p : ℝ) ^ 2 + 1| ≤ 2 * (p : ℝ) ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith
    calc |-2 * (p : ℝ) ^ 2 + 1| * (p : ℝ) ^ 2
        ≤ (2 * (p : ℝ) ^ 2) * (p : ℝ) ^ 2 := by nlinarith
      _ ≤ 6 * ((p : ℝ) ^ 3 * ((p : ℝ) + 1)) := by nlinarith

/-! ## Section 3: Inclusion-Exclusion Type I Asymptotic for Sifted Ideals -/

/-- All canonical primes lying over rational primes `p <= Y`. -/
noncomputable def idealSiftedPrimes (Y : ℕ) : Finset CubicInt :=
  (primeSet Y).biUnion canonPrimesOver

/-- Sifted fundamental-domain ideals: canonical `z` with `N(z) <= X` and
    `Coprime |N(z)| (primorial Y)`. -/
noncomputable def siftedFundDomain (X : ℝ) (Y : ℕ) : Finset CubicInt :=
  (fundDomainFinset X).filter (fun z => Nat.Coprime z.norm.natAbs (primorial Y))

lemma mem_idealSiftedPrimes_iff {Y : ℕ} {π : CubicInt} :
    π ∈ idealSiftedPrimes Y ↔ ∃ p ∈ primeSet Y, π ∈ canonPrimesOver p := by
  unfold idealSiftedPrimes
  exact Finset.mem_biUnion

lemma isCanonPrime_of_mem_idealSiftedPrimes {Y : ℕ} {π : CubicInt}
    (hπ : π ∈ idealSiftedPrimes Y) : isCanonPrime π := by
  rcases mem_idealSiftedPrimes_iff.mp hπ with ⟨p, hp, hmem⟩
  exact ((mem_canonPrimesOver_iff (Finset.mem_filter.mp hp).2).mp hmem).1

/-- For any `z` in `fundDomainFinset X`, `Coprime |N(z)| (primorial Y)` holds iff no
    canonical prime `π ∈ idealSiftedPrimes Y` divides `z`. -/
lemma coprime_primorial_iff_forall_not_dvd {z : CubicInt} (hz : z ≠ 0) (Y : ℕ) :
    Nat.Coprime z.norm.natAbs (primorial Y) ↔
      ∀ π ∈ idealSiftedPrimes Y, ¬ (π ∣ z) := by
  constructor
  · intro hcop π hπ hdvd
    rcases mem_idealSiftedPrimes_iff.mp hπ with ⟨p, hp_mem, hπ_over⟩
    have hp := (Finset.mem_filter.mp hp_mem).2
    have hcp := ((mem_canonPrimesOver_iff hp).mp hπ_over).1
    have hp_dvd_npi : p ∣ π.norm.natAbs := by
      rcases norm_natAbs_eq_pow_of_mem_canonPrimesOver hp hπ_over with h1 | h2 | h3
      · rw [h1]
      · rw [h2]; exact dvd_pow_self p (by norm_num)
      · rw [h3]; exact dvd_pow_self p (by norm_num)
    have hnpi_dvd_nz : π.norm.natAbs ∣ z.norm.natAbs := by
      rcases hdvd with ⟨q, hq⟩
      exact ⟨q.norm.natAbs, by rw [hq, CubicInt.norm_mul, Int.natAbs_mul]⟩
    have hp_dvd_nz : p ∣ z.norm.natAbs := dvd_trans hp_dvd_npi hnpi_dvd_nz
    have hp_dvd_prim : p ∣ primorial Y := Finset.dvd_prod_of_mem _ hp_mem
    have hp1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd hp_dvd_nz hp_dvd_prim
    exact hp.not_dvd_one hp1
  · intro hndvd
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨p, hp, hp_dvd_gcd⟩ := Nat.exists_prime_and_dvd hne1
    have hp_dvd_nz : p ∣ z.norm.natAbs := dvd_trans hp_dvd_gcd (Nat.gcd_dvd_left _ _)
    have hp_dvd_prim : p ∣ primorial Y := dvd_trans hp_dvd_gcd (Nat.gcd_dvd_right _ _)
    have hp_mem : p ∈ primeSet Y := by
      obtain ⟨q, hq_mem, hpq⟩ := prime_dvd_finset_prod hp hp_dvd_prim
      have hq := (Finset.mem_filter.mp hq_mem).2
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
      rwa [hpeq]
    -- Since p | N(z) = |N(z)|, some irreducible factor π0 of z has p | N(π0), hence π0 | p.
    have hp_dvd_z_norm : (p : ℤ) ∣ z.norm := Int.natCast_dvd.mpr hp_dvd_nz
    -- Factor z into irreducibles in CubicInt: since p | z.norm, p divides N(q) for some factor q of z.
    have hfac_prod : Associated (UniqueFactorizationMonoid.factors z).prod z :=
      UniqueFactorizationMonoid.factors_prod hz
    have hnorm_fac : (UniqueFactorizationMonoid.factors z).prod.norm.natAbs = z.norm.natAbs := by
      rcases hfac_prod with ⟨u, hu⟩
      conv_rhs => rw [← hu]
      rw [CubicInt.norm_mul, Int.natAbs_mul, (isUnit_iff_norm_natAbs_eq_one _).mp u.isUnit, mul_one]
    have hp_dvd_fprod : p ∣ (UniqueFactorizationMonoid.factors z).prod.norm.natAbs := by
      rwa [hnorm_fac]
    have hex_fac : ∀ M : Multiset CubicInt, p ∣ M.prod.norm.natAbs →
        ∃ q ∈ M, p ∣ q.norm.natAbs := by
      intro M
      induction M using Multiset.induction_on with
      | empty =>
        intro h
        rw [Multiset.prod_zero, CubicInt.norm_one] at h
        exact absurd h hp.not_dvd_one
      | cons a s ih =>
        intro h
        rw [Multiset.prod_cons, CubicInt.norm_mul, Int.natAbs_mul] at h
        rcases hp.dvd_mul.mp h with ha | hs
        · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
        · obtain ⟨q, hq, hqp⟩ := ih hs
          exact ⟨q, Multiset.mem_cons_of_mem hq, hqp⟩
    obtain ⟨q, hq_mem, hp_dvd_nq⟩ := hex_fac _ hp_dvd_fprod
    have hq_irr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_factor q hq_mem
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hq_ne : q ≠ 0 := hq_prime.ne_zero
    have hq_dvd_z : q ∣ z := UniqueFactorizationMonoid.dvd_of_mem_factors hq_mem
    have hcp_q : isCanonPrime (canonRep q) :=
      ⟨canonRep_inFundDomain hq_ne, (canonRep_associated hq_ne).prime_iff.mpr hq_prime⟩
    obtain ⟨r, ⟨hr_prime, hr_mem⟩, _⟩ := mem_canonPrimesOver_unique hcp_q
    have hnq_eq : (canonRep q).norm.natAbs = q.norm.natAbs := canonRep_norm_natAbs q
    have hr_pow : p ∣ r ^ 3 := by
      have hd3 := norm_natAbs_dvd_cube_of_mem_canonPrimesOver hr_prime hr_mem
      rw [hnq_eq] at hd3
      exact dvd_trans hp_dvd_nq hd3
    have hpr : p = r := (Nat.prime_dvd_prime_iff_eq hp hr_prime).mp (hp.dvd_of_dvd_pow hr_pow)
    rw [← hpr] at hr_mem
    have hmem_sift : canonRep q ∈ idealSiftedPrimes Y :=
      mem_idealSiftedPrimes_iff.mpr ⟨p, hp_mem, hr_mem⟩
    have hc_dvd_z : canonRep q ∣ z :=
      (canonRep_associated hq_ne).dvd_iff_dvd_left.mpr hq_dvd_z
    exact hndvd (canonRep q) hmem_sift hc_dvd_z

/-- Product of `N(π)` over a finset `S` equals `N(∏ π ∈ S, π)`. -/
lemma norm_natAbs_finset_prod (S : Finset CubicInt) :
    (∏ π ∈ S, π).norm.natAbs = ∏ π ∈ S, π.norm.natAbs := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [CubicInt.norm_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, CubicInt.norm_mul, Int.natAbs_mul, ih]

/-- For pairwise non-associated primes `S` and any `z`, `(∏ π ∈ S, π) ∣ z ↔ ∀ π ∈ S, π ∣ z`. -/
lemma finset_prod_canonPrimes_dvd_iff {S : Finset CubicInt}
    (hS : ∀ π ∈ S, isCanonPrime π) (z : CubicInt) :
    (∏ π ∈ S, π) ∣ z ↔ ∀ π ∈ S, π ∣ z := by
  classical
  induction S using Finset.induction_on generalizing z with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_cp : isCanonPrime a := hS a (Finset.mem_insert_self a s)
    have hs_cp : ∀ π ∈ s, isCanonPrime π := fun π hπ => hS π (Finset.mem_insert_of_mem hπ)
    constructor
    · intro h π hπ
      rcases Finset.mem_insert.mp hπ with hπa | hπs
      · rw [hπa]; exact dvd_trans (dvd_mul_right a _) h
      · exact ((ih hs_cp z).mp (dvd_trans (dvd_mul_left _ a) h)) π hπs
    · intro hall
      have ha_dvd : a ∣ z := hall a (Finset.mem_insert_self a s)
      have hs_dvd : (∏ π ∈ s, π) ∣ z :=
        (ih hs_cp z).mpr (fun π hπ => hall π (Finset.mem_insert_of_mem hπ))
      rcases ha_dvd with ⟨w, hw⟩
      rw [hw] at hs_dvd
      have hprod_dvd_w : (∏ π ∈ s, π) ∣ w := by
        rw [ih hs_cp w]
        intro π hπ
        have hπ_cp := hs_cp π hπ
        have hπ_dvd_aw : π ∣ a * w := dvd_trans (Finset.dvd_prod_of_mem _ hπ) hs_dvd
        rcases hπ_cp.2.dvd_or_dvd hπ_dvd_aw with hπa | hπw
        · exfalso
          rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mpr ha_cp.2).dvd_iff.mp hπa with hu | hassoc
          · exact hπ_cp.2.not_isUnit hu
          · have heq := canonRep_eq_of_associated hassoc
            rw [canonRep_eq_self_of_inFundDomain hπ_cp.1,
                canonRep_eq_self_of_inFundDomain ha_cp.1] at heq
            exact ha (heq ▸ hπ)
        · exact hπw
      rcases hprod_dvd_w with ⟨u, hu⟩
      exact ⟨u, by rw [hw, hu]; ring⟩

/-- Exact inclusion-exclusion identity for filtering out multiples of a finset `P` of
    canonical primes from any finset `A` of `CubicInt`:
      `#{z ∈ A : ∀ π ∈ P, ¬ (π ∣ z)} = ∑_{S ∈ P.powerset} (-1)^|S| * #{z ∈ A : (∏ π ∈ S, π) ∣ z}`. -/
lemma card_filter_not_dvd_eq_sum_powerset (A P : Finset CubicInt)
    (hP : ∀ π ∈ P, isCanonPrime π) :
    ((A.filter (fun z => ∀ π ∈ P, ¬ (π ∣ z))).card : ℝ) =
      ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * ((A.filter (fun z => (∏ π ∈ S, π) ∣ z)).card : ℝ) := by
  classical
  have hind : ∀ z ∈ A,
      (if ∀ π ∈ P, ¬ (π ∣ z) then (1 : ℝ) else 0) =
        ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * (if (∏ π ∈ S, π) ∣ z then (1 : ℝ) else 0) := by
    intro z _
    let D := P.filter (fun π => π ∣ z)
    have hsum_eq : ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * (if (∏ π ∈ S, π) ∣ z then (1 : ℝ) else 0) =
        ∑ S ∈ D.powerset, (-1 : ℝ) ^ S.card := by
      have hsub : D.powerset ⊆ P.powerset := Finset.powerset_mono.mpr (Finset.filter_subset _ _)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl (fun S hS => ?_)
        have hSD : S ⊆ D := Finset.mem_powerset.mp hS
        have hSP : S ⊆ P := fun π hπ => (Finset.mem_filter.mp (hSD hπ)).1
        have hdvd : (∏ π ∈ S, π) ∣ z :=
          (finset_prod_canonPrimes_dvd_iff (fun π hπ => hP π (hSP hπ)) z).mpr
            (fun π hπ => (Finset.mem_filter.mp (hSD hπ)).2)
        simp [hdvd]
      · intro S hSP hnotD
        have hSsub : S ⊆ P := Finset.mem_powerset.mp hSP
        have hndvd : ¬ ((∏ π ∈ S, π) ∣ z) := by
          intro hdvd
          apply hnotD
          rw [Finset.mem_powerset]
          intro π hπ
          exact Finset.mem_filter.mpr ⟨hSsub hπ,
            (finset_prod_canonPrimes_dvd_iff (fun q hq => hP q (hSsub hq)) z).mp hdvd π hπ⟩
        simp [hndvd]
    rw [hsum_eq]
    have hbinom : ∑ S ∈ D.powerset, (-1 : ℝ) ^ S.card = ((-1 : ℝ) + 1) ^ D.card := by
      have := Finset.prod_add (fun _ : CubicInt => (-1 : ℝ)) (fun _ : CubicInt => (1 : ℝ)) D
      simp only [Finset.prod_const, one_pow, mul_one] at this
      exact this.symm
    rw [hbinom, neg_add_cancel]
    by_cases hD : D = ∅
    · have hall : ∀ π ∈ P, ¬ (π ∣ z) := by
        intro π hπ hdvd
        have : π ∈ D := Finset.mem_filter.mpr ⟨hπ, hdvd⟩
        rw [hD] at this; exact Finset.notMem_empty π this
      rw [hD, Finset.card_empty, pow_zero]
      split_ifs
      rfl
    · have hnot : ¬ (∀ π ∈ P, ¬ (π ∣ z)) := by
        obtain ⟨π, hπ⟩ := Finset.nonempty_iff_ne_empty.mpr hD
        intro hall
        exact hall π (Finset.mem_filter.mp hπ).1 (Finset.mem_filter.mp hπ).2
      have hpos : D.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hD)
      simp only [hnot, ↓reduceIte, zero_pow hpos]
  calc ((A.filter (fun z => ∀ π ∈ P, ¬ (π ∣ z))).card : ℝ)
      = ∑ z ∈ A, (if ∀ π ∈ P, ¬ (π ∣ z) then (1 : ℝ) else 0) := by
          rw [Finset.sum_boole, Finset.filter_congr_decidable]
    _ = ∑ z ∈ A, ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * (if (∏ π ∈ S, π) ∣ z then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl hind
    _ = ∑ S ∈ P.powerset, ∑ z ∈ A, (-1 : ℝ) ^ S.card * (if (∏ π ∈ S, π) ∣ z then (1 : ℝ) else 0) :=
          Finset.sum_comm
    _ = ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * ((A.filter (fun z => (∏ π ∈ S, π) ∣ z)).card : ℝ) := by
          refine Finset.sum_congr rfl (fun S _ => ?_)
          rw [← Finset.mul_sum, Finset.sum_boole, Finset.filter_congr_decidable]

/-- Euler product expansion over `P.powerset`:
    `∑_{S ∈ P.powerset} (-1)^|S| / ∏_{π ∈ S} f π = ∏_{π ∈ P} (1 - 1 / f π)`. -/
lemma sum_powerset_neg_one_pow_div_prod (P : Finset CubicInt) (f : CubicInt → ℝ) :
    ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card / (∏ π ∈ S, f π) =
      ∏ π ∈ P, (1 - 1 / f π) := by
  have h := Finset.prod_add (fun π : CubicInt => -(1 / f π)) (fun _ : CubicInt => (1 : ℝ)) P
  have hlhs : ∏ π ∈ P, (-(1 / f π) + 1) = ∏ π ∈ P, (1 - 1 / f π) :=
    Finset.prod_congr rfl (fun π _ => by ring)
  rw [← hlhs, h]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  simp only [Finset.prod_const_one, mul_one]
  rw [show (∏ π ∈ S, -(1 / f π)) = ∏ π ∈ S, ((-1 : ℝ) * (1 / f π)) from
    Finset.prod_congr rfl (fun π _ => by ring)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_div_distrib, Finset.prod_const_one,
    mul_one_div]

/-- **Type I Asymptotic for Sifted Ideals `siftedFundDomain X Y`**:
    For every `Y`, there exists `C_Y > 0` such that for all `X > 0` and all nonzero `β`
    with `Coprime |N(β)| (primorial Y)`:
      `|#{z ∈ siftedFundDomain X Y : β ∣ z} - gamma0 * (X / |N(β)|) * ∏_{p ≤ Y} idealLocalSurvival p|
        ≤ C_Y * (X / |N(β)|)^(2/3)`. -/
theorem typeI_sifted_ideal_count (Y : ℕ) :
    ∃ C_Y : ℝ, 0 < C_Y ∧ ∀ (β : CubicInt) (_ : β ≠ 0),
      Nat.Coprime β.norm.natAbs (primorial Y) →
      ∀ X : ℝ, 0 < X →
        |(((siftedFundDomain X Y).filter (fun z => β ∣ z)).card : ℝ) -
          gamma0 * (X / (β.norm.natAbs : ℝ)) * (∏ p ∈ primeSet Y, idealLocalSurvival p)| ≤
          C_Y * (X / (β.norm.natAbs : ℝ)) ^ ((2 : ℝ) / 3) := by
  obtain ⟨C, hCpos, hC⟩ := typeI_ideal_count_B_all
  set P := idealSiftedPrimes Y
  have hP_cp : ∀ π ∈ P, isCanonPrime π := fun π hπ => isCanonPrime_of_mem_idealSiftedPrimes hπ
  refine ⟨C * (2 : ℝ) ^ P.card, by positivity, ?_⟩
  intro β hβ hcop X hX
  set A := (fundDomainFinset X).filter (fun z => β ∣ z)
  have hA_eq : (siftedFundDomain X Y).filter (fun z => β ∣ z) =
      A.filter (fun z => ∀ π ∈ P, ¬ (π ∣ z)) := by
    ext z
    simp only [siftedFundDomain, A, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hzfd, hcz⟩, hβz⟩
      have hz_ne := ne_zero_of_inFundDomain (mem_fundDomainFinset.mp hzfd).1
      exact ⟨⟨hzfd, hβz⟩, (coprime_primorial_iff_forall_not_dvd hz_ne Y).mp hcz⟩
    · rintro ⟨⟨hzfd, hβz⟩, hndvd⟩
      have hz_ne := ne_zero_of_inFundDomain (mem_fundDomainFinset.mp hzfd).1
      exact ⟨⟨hzfd, (coprime_primorial_iff_forall_not_dvd hz_ne Y).mpr hndvd⟩, hβz⟩
  rw [hA_eq, card_filter_not_dvd_eq_sum_powerset A P hP_cp]
  -- For each S ∈ P.powerset, `z ∈ A` and `(∏ π ∈ S, π) ∣ z` iff `(β * ∏ π ∈ S, π) ∣ z`.
  have hfilter_eq : ∀ S ∈ P.powerset,
      A.filter (fun z => (∏ π ∈ S, π) ∣ z) =
        (fundDomainFinset X).filter (fun z => (β * ∏ π ∈ S, π) ∣ z) := by
    intro S hS
    have hSP : S ⊆ P := Finset.mem_powerset.mp hS
    ext z
    simp only [A, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hzfd, hβz⟩, hSz⟩
      refine ⟨hzfd, ?_⟩
      rcases hβz with ⟨w, hw⟩
      rw [hw] at hSz
      have hS_dvd_w : (∏ π ∈ S, π) ∣ w := by
        rw [finset_prod_canonPrimes_dvd_iff (fun π hπ => hP_cp π (hSP hπ)) w]
        intro π hπ
        have hπ_cp := hP_cp π (hSP hπ)
        have hπ_dvd_bw : π ∣ β * w := dvd_trans (Finset.dvd_prod_of_mem _ hπ) hSz
        rcases hπ_cp.2.dvd_or_dvd hπ_dvd_bw with hπβ | hπw
        · exact absurd hπβ ((coprime_primorial_iff_forall_not_dvd hβ Y).mp hcop π (hSP hπ))
        · exact hπw
      rcases hS_dvd_w with ⟨u, hu⟩
      exact ⟨u, by rw [hw, hu]; ring⟩
    · rintro ⟨hzfd, hmul⟩
      exact ⟨⟨hzfd, dvd_trans (dvd_mul_right β _) hmul⟩, dvd_trans (dvd_mul_left _ β) hmul⟩
  -- Rewrite the main term using `sum_powerset_neg_one_pow_div_prod` and `Finset.prod_biUnion`.
  have hdisj : (primeSet Y : Set ℕ).PairwiseDisjoint canonPrimesOver := by
    intro p₁ hp₁ p₂ hp₂ hne
    change Disjoint (canonPrimesOver p₁) (canonPrimesOver p₂)
    rw [Finset.disjoint_left]
    intro π h1 h2
    have hprime1 := (Finset.mem_filter.mp hp₁).2
    have hprime2 := (Finset.mem_filter.mp hp₂).2
    have hcp := ((mem_canonPrimesOver_iff hprime1).mp h1).1
    obtain ⟨q, _, huniq⟩ := mem_canonPrimesOver_unique hcp
    exact hne ((huniq p₁ ⟨hprime1, h1⟩).trans (huniq p₂ ⟨hprime2, h2⟩).symm)
  have hprod_surv : ∏ p ∈ primeSet Y, idealLocalSurvival p =
      ∏ π ∈ P, (1 - 1 / (π.norm.natAbs : ℝ)) := by
    unfold idealLocalSurvival P idealSiftedPrimes
    exact (Finset.prod_biUnion hdisj).symm
  rw [hprod_surv, ← sum_powerset_neg_one_pow_div_prod P (fun π => (π.norm.natAbs : ℝ)),
    Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  have htri : |∑ S ∈ P.powerset,
      ((-1 : ℝ) ^ S.card * ((A.filter (fun z => (∏ π ∈ S, π) ∣ z)).card : ℝ) -
        gamma0 * (X / (β.norm.natAbs : ℝ)) * ((-1 : ℝ) ^ S.card / ∏ π ∈ S, (π.norm.natAbs : ℝ)))| ≤
      ∑ S ∈ P.powerset,
        |(-1 : ℝ) ^ S.card * ((A.filter (fun z => (∏ π ∈ S, π) ∣ z)).card : ℝ) -
          gamma0 * (X / (β.norm.natAbs : ℝ)) * ((-1 : ℝ) ^ S.card / ∏ π ∈ S, (π.norm.natAbs : ℝ))| :=
    Finset.abs_sum_le_sum_abs _ _
  refine htri.trans ?_
  have hterm : ∀ S ∈ P.powerset,
      |(-1 : ℝ) ^ S.card * ((A.filter (fun z => (∏ π ∈ S, π) ∣ z)).card : ℝ) -
        gamma0 * (X / (β.norm.natAbs : ℝ)) * ((-1 : ℝ) ^ S.card / ∏ π ∈ S, (π.norm.natAbs : ℝ))| ≤
      C * (X / (β.norm.natAbs : ℝ)) ^ ((2 : ℝ) / 3) := by
    intro S hS
    have hSP : S ⊆ P := Finset.mem_powerset.mp hS
    rw [hfilter_eq S hS]
    set α : CubicInt := β * ∏ π ∈ S, π
    have hS_ne : (∏ π ∈ S, π) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun π hπ => (hP_cp π (hSP hπ)).2.ne_zero)
    have hα_ne : α ≠ 0 := mul_ne_zero hβ hS_ne
    have hα_norm : (α.norm.natAbs : ℝ) = (β.norm.natAbs : ℝ) * ∏ π ∈ S, (π.norm.natAbs : ℝ) := by
      unfold α
      rw [CubicInt.norm_mul, Int.natAbs_mul, norm_natAbs_finset_prod]
      push_cast; rfl
    have hfactor : (-1 : ℝ) ^ S.card * (((fundDomainFinset X).filter (fun z => α ∣ z)).card : ℝ) -
        gamma0 * (X / (β.norm.natAbs : ℝ)) * ((-1 : ℝ) ^ S.card / ∏ π ∈ S, (π.norm.natAbs : ℝ)) =
        (-1 : ℝ) ^ S.card *
          ((((fundDomainFinset X).filter (fun z => α ∣ z)).card : ℝ) -
            gamma0 * X / (α.norm.natAbs : ℝ)) := by
      rw [hα_norm]
      ring
    rw [hfactor, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hbd := hC α hα_ne X hX
    have hprod_ge1 : (1 : ℝ) ≤ ∏ π ∈ S, (π.norm.natAbs : ℝ) := by
      have h1 : ∀ U : Finset CubicInt, (∀ π ∈ U, (1 : ℝ) ≤ (π.norm.natAbs : ℝ)) →
          (1 : ℝ) ≤ ∏ π ∈ U, (π.norm.natAbs : ℝ) := by
        intro U
        classical
        induction U using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hU
          rw [Finset.prod_insert ha]
          have h1 := hU a (Finset.mem_insert_self a s)
          have h2 := ih (fun π hπ => hU π (Finset.mem_insert_of_mem hπ))
          nlinarith
      exact h1 S (fun π hπ => by
        exact_mod_cast (norm_natAbs_gt_one_of_isCanonPrime (hP_cp π (hSP hπ))).le)
    have hβ_pos : (0 : ℝ) < (β.norm.natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.mpr (mt (CubicInt.norm_eq_zero_iff β).mp hβ)
    have hdiv_le : X / (α.norm.natAbs : ℝ) ≤ X / (β.norm.natAbs : ℝ) := by
      rw [hα_norm]
      exact div_le_div_of_nonneg_left hX.le hβ_pos (by nlinarith)
    have hrpow_le : (X / (α.norm.natAbs : ℝ)) ^ ((2 : ℝ) / 3) ≤
        (X / (β.norm.natAbs : ℝ)) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (div_nonneg hX.le (Nat.cast_nonneg _)) hdiv_le (by norm_num)
    exact hbd.trans (mul_le_mul_of_nonneg_left hrpow_le hCpos.le)
  calc ∑ S ∈ P.powerset,
        |(-1 : ℝ) ^ S.card * ((A.filter (fun z => (∏ π ∈ S, π) ∣ z)).card : ℝ) -
          gamma0 * (X / (β.norm.natAbs : ℝ)) * ((-1 : ℝ) ^ S.card / ∏ π ∈ S, (π.norm.natAbs : ℝ))|
      ≤ ∑ _S ∈ P.powerset, C * (X / (β.norm.natAbs : ℝ)) ^ ((2 : ℝ) / 3) :=
        Finset.sum_le_sum hterm
    _ = (P.powerset.card : ℝ) * (C * (X / (β.norm.natAbs : ℝ)) ^ ((2 : ℝ) / 3)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = C * (2 : ℝ) ^ P.card * (X / (β.norm.natAbs : ℝ)) ^ ((2 : ℝ) / 3) := by
        rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]; ring

/-! ## Section 4: Ideal Comparison Scaling & Exact Main Term Convergence to sigma0 -/

/-- The ideal comparison scaling factor matching the Type I density of `A_{N,Y}` to `B_{N,Y}`:
    `idealCompScale N Y = (coprimeLatticeDensity 1 * N^2 * prod_{p <= Y} (1 - g(p))) /
                          (gamma0 * (3 * N^3) * prod_{p <= Y} idealLocalSurvival p)`. -/
noncomputable def idealCompScale (N Y : ℕ) : ℝ :=
  (coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (∏ p ∈ primeSet Y, (1 - typeIDensity p))) /
    (gamma0 * (3 * (N : ℝ) ^ 3) * (∏ p ∈ primeSet Y, idealLocalSurvival p))

/-- The finite-Y ideal main term constant:
    `idealMainTermConst Y = mainTermConst Y / (gamma0 * prod_{p <= Y} Lchi3InvEulerFactor p 1)`. -/
noncomputable def idealMainTermConst (Y : ℕ) : ℝ :=
  mainTermConst Y / (gamma0 * ∏ p ∈ primeSet Y, Lchi3InvEulerFactor p 1)

/-- Exact scaling identity: for every `N >= 1` and `Y`,
    `idealCompScale N Y * (3 * N^3) = idealMainTermConst Y * N^2`. -/
theorem idealCompScale_mul_three_cube {N : ℕ} (hN : 1 ≤ N) (Y : ℕ) :
    idealCompScale N Y * (3 * (N : ℝ) ^ 3) = idealMainTermConst Y * (N : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h3N3_ne : (3 * (N : ℝ) ^ 3) ≠ 0 := by positivity
  have hg_ne : gamma0 ≠ 0 := gamma0_pos.ne'
  have hL_pos : 0 < ∏ p ∈ primeSet Y, Lchi3InvEulerFactor p 1 :=
    Finset.prod_pos (fun p hp => Lchi3InvEulerFactor_pos (Finset.mem_filter.mp hp).2 le_rfl)
  have hL_ne : (∏ p ∈ primeSet Y, Lchi3InvEulerFactor p 1) ≠ 0 := hL_pos.ne'
  have hsurv_eq : ∏ p ∈ primeSet Y, idealLocalSurvival p =
      (∏ p ∈ primeSet Y, (1 - 1 / (p : ℝ))) * (∏ p ∈ primeSet Y, Lchi3InvEulerFactor p 1) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => idealLocalSurvival_eq (Finset.mem_filter.mp hp).2)
  have h1p_pos : 0 < ∏ p ∈ primeSet Y, (1 - 1 / (p : ℝ)) := by
    refine Finset.prod_pos (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have h1p_ne : (∏ p ∈ primeSet Y, (1 - 1 / (p : ℝ))) ≠ 0 := h1p_pos.ne'
  have htd_pos : 0 < ∏ p ∈ primeSet Y, (1 - typeIDensity p) :=
    Finset.prod_pos (fun p hp => one_sub_typeIDensity_pos (Finset.mem_filter.mp hp).2)
  have hcomp_eq : (∏ p ∈ primeSet Y, (1 - typeIDensity p)) / (∏ p ∈ primeSet Y, (1 - 1 / (p : ℝ))) =
      (∏ p ∈ primeSet Y, compEulerFactor p)⁻¹ := by
    rw [← Finset.prod_div_distrib, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpr := (Finset.mem_filter.mp hp).2
    unfold compEulerFactor
    simp only [hpr, ↓reduceIte, inv_div]
  have hmain_eq : mainTermConst Y =
      coprimeLatticeDensity 1 * (∏ p ∈ primeSet Y, compEulerFactor p)⁻¹ := by
    unfold mainTermConst
    have hbridge := prod_localFactor_eq_coprime_mul_inv_compEulerFactor (primeSet Y)
      (fun p hp => (Finset.mem_filter.mp hp).2)
    have hC_ne : (∏ p ∈ primeSet Y, (1 - 1 / (p : ℝ) ^ 2)) ≠ 0 :=
      (prod_one_sub_inv_sq_pos Y).ne'
    rw [← hbridge]
    field_simp [hC_ne]
  unfold idealCompScale idealMainTermConst
  rw [hsurv_eq, hmain_eq, ← hcomp_eq]
  field_simp [h3N3_ne, hg_ne, hL_ne, h1p_ne]

/-- Exact convergence of the ideal main term constant to `sigma0` as `Y -> infinity`,
    using `gamma0 = Lchi3Real 1` (`gamma0_eq_Lchi3Real_one`), `tendsto_mainTermConst_sigma0`,
    and `tendsto_prod_Lchi3InvEulerFactor_one`. -/
theorem tendsto_idealMainTermConst_sigma0 :
    Tendsto idealMainTermConst atTop (nhds sigma0) := by
  have hden : Tendsto (fun Y : ℕ => gamma0 * ∏ p ∈ primeSet Y, Lchi3InvEulerFactor p 1)
      atTop (nhds 1) := by
    have h := tendsto_prod_Lchi3InvEulerFactor_one.const_mul gamma0
    have h1 : gamma0 * (Lchi3Real 1)⁻¹ = 1 := by
      rw [gamma0_eq_Lchi3Real_one, mul_inv_cancel₀ Lchi3Real_one_pos.ne']
    rwa [h1] at h
  have hdiv := tendsto_mainTermConst_sigma0.div hden one_ne_zero
  rw [div_one] at hdiv
  exact hdiv.congr (fun _ => rfl)

/-! ## Section 5: Prime Count Asymptotic of `siftedFundDomain (3 * N^3) Y` -/

/-- Number of canonical primes in `siftedFundDomain X Y`. -/
noncomputable def siftedCubicPrimeCount (X : ℝ) (Y : ℕ) : ℕ :=
  ((siftedFundDomain X Y).filter (fun z => Prime z)).card

/-- The unsifted canonical prime count in `fundDomainFinset X` equals `cubicPi X` for `X >= 0`. -/
lemma card_fundDomainFinset_prime_eq_cubicPi {X : ℝ} (hX : 0 ≤ X) :
    (((fundDomainFinset X).filter (fun z => Prime z)).card : ℝ) = cubicPi X := by
  unfold cubicPi
  have hdisj : (Finset.Icc 1 ⌊X⌋₊ : Set ℕ).PairwiseDisjoint primeIdealNormFinset := by
    intro m _ n _ hne
    change Disjoint (primeIdealNormFinset m) (primeIdealNormFinset n)
    rw [Finset.disjoint_left]
    intro π hm hn
    have h1 := (mem_primeIdealNormFinset_iff.mp hm).2
    have h2 := (mem_primeIdealNormFinset_iff.mp hn).2
    exact hne (h1.symm.trans h2)
  have heq : (fundDomainFinset X).filter (fun z => Prime z) =
      (Finset.Icc 1 ⌊X⌋₊).biUnion primeIdealNormFinset := by
    ext π
    rw [Finset.mem_filter, mem_fundDomainFinset, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨hdom, hle⟩, hpr⟩
      have hcp : isCanonPrime π := ⟨hdom, hpr⟩
      have hpos : 0 < π.norm := norm_pos_of_inFundDomain hdom
      have hnat : (π.norm.natAbs : ℤ) = π.norm := Int.natAbs_of_nonneg hpos.le
      have hnat_r : (π.norm.natAbs : ℝ) = (π.norm : ℝ) := by
        rw [← Int.cast_natCast, hnat]
      have hle_r : (π.norm.natAbs : ℝ) ≤ X := by linarith
      refine ⟨π.norm.natAbs, Finset.mem_Icc.mpr ⟨?_, Nat.le_floor hle_r⟩,
        mem_primeIdealNormFinset_iff.mpr ⟨hcp, rfl⟩⟩
      exact (norm_natAbs_gt_one_of_isCanonPrime hcp).le
    · rintro ⟨n, hn, hmem⟩
      have ⟨hcp, hnorm⟩ := mem_primeIdealNormFinset_iff.mp hmem
      have hpos : 0 < π.norm := norm_pos_of_inFundDomain hcp.1
      have hnat : (π.norm.natAbs : ℤ) = π.norm := Int.natAbs_of_nonneg hpos.le
      have hnat_r : (π.norm : ℝ) = (π.norm.natAbs : ℝ) := by
        rw [← Int.cast_natCast, hnat]
      have hn_le : (n : ℝ) ≤ X := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2) (Nat.floor_le hX)
      refine ⟨⟨hcp.1, ?_⟩, hcp.2⟩
      calc (π.norm : ℝ) = (π.norm.natAbs : ℝ) := hnat_r
        _ = (n : ℝ) := by exact_mod_cast hnorm
        _ ≤ X := hn_le
  rw [heq, Finset.card_biUnion hdisj, Nat.cast_sum]
  rfl

/-- Removing primes dividing `primorial Y` changes the prime count in `fundDomainFinset X`
    by at most `(idealSiftedPrimes Y).card`. -/
lemma abs_siftedCubicPrimeCount_sub_cubicPi_le {X : ℝ} (hX : 0 ≤ X) (Y : ℕ) :
    |(siftedCubicPrimeCount X Y : ℝ) - cubicPi X| ≤ ((idealSiftedPrimes Y).card : ℝ) := by
  rw [← card_fundDomainFinset_prime_eq_cubicPi hX]
  set All := (fundDomainFinset X).filter (fun z => Prime z)
  set Sift := (siftedFundDomain X Y).filter (fun z => Prime z)
  have hsub : Sift ⊆ All := by
    intro z hz
    simp only [Sift, All, siftedFundDomain, Finset.mem_filter] at hz ⊢
    exact ⟨hz.1.1, hz.2⟩
  have hdiff_sub : All \ Sift ⊆ idealSiftedPrimes Y := by
    intro π hπ
    have hmemA := (Finset.mem_sdiff.mp hπ).1
    have hnotS := (Finset.mem_sdiff.mp hπ).2
    have ⟨hzfd, hpr⟩ := Finset.mem_filter.mp hmemA
    have hdom := (mem_fundDomainFinset.mp hzfd).1
    have hne := ne_zero_of_inFundDomain hdom
    have hnotcop : ¬ Nat.Coprime π.norm.natAbs (primorial Y) := by
      intro hcop
      exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hzfd, hcop⟩, hpr⟩)
    have hex : ∃ q ∈ idealSiftedPrimes Y, q ∣ π := by
      by_contra hall
      push Not at hall
      exact hnotcop ((coprime_primorial_iff_forall_not_dvd hne Y).mpr hall)
    obtain ⟨q, hq_mem, hq_dvd⟩ := hex
    have hq_cp := isCanonPrime_of_mem_idealSiftedPrimes hq_mem
    rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mpr hpr).dvd_iff.mp hq_dvd with hu | hassoc
    · exact absurd hu hq_cp.2.not_isUnit
    · have heq := canonRep_eq_of_associated hassoc
      rw [canonRep_eq_self_of_inFundDomain hq_cp.1,
          canonRep_eq_self_of_inFundDomain hdom] at heq
      rwa [heq]
  have hle_card : Sift.card ≤ All.card := Finset.card_le_card hsub
  have hdiff_card : All.card - Sift.card ≤ (idealSiftedPrimes Y).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    have h2 : (All \ Sift).card ≤ (idealSiftedPrimes Y).card := Finset.card_le_card hdiff_sub
    omega
  have heq_sub : (Sift.card : ℝ) - (All.card : ℝ) = -(((All.card - Sift.card : ℕ) : ℝ)) := by
    rw [Nat.cast_sub hle_card]; ring
  change |(Sift.card : ℝ) - (All.card : ℝ)| ≤ ((idealSiftedPrimes Y).card : ℝ)
  rw [heq_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hdiff_card

/-- **Scaled Prime Count Limit of `B_{N,Y}`**:
    For every fixed `Y`,
      `idealCompScale N Y * siftedCubicPrimeCount (3 * N^3) Y / (N^2 / (3 * log N))
        -> idealMainTermConst Y`
    as `N -> infinity`. -/
theorem tendsto_scaled_siftedCubicPrimeCount (Y : ℕ) :
    Tendsto (fun N : ℕ =>
      idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ) /
        ((N : ℝ) ^ 2 / (3 * Real.log (N : ℝ))))
      atTop (nhds (idealMainTermConst Y)) := by
  -- Step 1: cubicPi(3*N^3) / (3*N^3 / log(3*N^3)) -> 1.
  have h3N3_top : Tendsto (fun N : ℕ => 3 * (N : ℝ) ^ 3) atTop atTop := by
    refine tendsto_atTop_atTop.mpr (fun b => ?_)
    obtain ⟨M, hM⟩ := exists_nat_gt b
    refine ⟨max M 1, fun N hN => ?_⟩
    have hNM : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left M 1) hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right M 1) hN
    have hN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hN3 : (N : ℝ) ≤ (N : ℝ) ^ 3 := by nlinarith
    linarith
  have hpi : Tendsto (fun N : ℕ =>
      cubicPi (3 * (N : ℝ) ^ 3) / (3 * (N : ℝ) ^ 3 / Real.log (3 * (N : ℝ) ^ 3)))
      atTop (nhds 1) :=
    tendsto_cubicPi_div_x_div_log.comp h3N3_top
  -- Step 2: (3 * log N) / log(3 * N^3) -> 1.
  have hlog_ratio : Tendsto (fun N : ℕ => (3 * Real.log (N : ℝ)) / Real.log (3 * (N : ℝ) ^ 3))
      atTop (nhds 1) := by
    have hlogN_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hinv_zero : Tendsto (fun N : ℕ => Real.log 3 / (3 * Real.log (N : ℝ))) atTop (nhds 0) := by
      have h3log : Tendsto (fun N : ℕ => 3 * Real.log (N : ℝ)) atTop atTop :=
        hlogN_top.const_mul_atTop (by norm_num)
      exact tendsto_const_nhds.div_atTop h3log
    have hden : Tendsto (fun N : ℕ => 1 + Real.log 3 / (3 * Real.log (N : ℝ))) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv_zero
    have hinv := hden.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hlog3N3 : Real.log (3 * (N : ℝ) ^ 3) = Real.log 3 + 3 * Real.log (N : ℝ) := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero 3 hNpos.ne'), Real.log_pow]
      push_cast; ring
    rw [hlog3N3]
    field_simp [hlogN_pos.ne']
    ring
  -- Step 3: (siftedCubicPrimeCount(3*N^3, Y) - cubicPi(3*N^3)) / (3*N^3 / (3*log N)) -> 0.
  have hdiff_zero : Tendsto (fun N : ℕ =>
      ((siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ) - cubicPi (3 * (N : ℝ) ^ 3)) *
        (3 * Real.log (N : ℝ)) / (3 * (N : ℝ) ^ 3))
      atTop (nhds 0) := by
    have hlog_div : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ) ^ 3) atTop (nhds 0) := by
      have h1 := tendsto_log_div_nat
      have hneg : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0) := tendsto_const_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg h1 ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        exact div_nonneg (Real.log_nonneg hN1) (by positivity)
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
        have hN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        have hN3 : (N : ℝ) ≤ (N : ℝ) ^ 3 := by nlinarith
        exact div_le_div_of_nonneg_left (Real.log_nonneg hN1) hNpos hN3
    have hbd_top : Tendsto (fun N : ℕ => ((idealSiftedPrimes Y).card : ℝ) * (Real.log (N : ℝ) / (N : ℝ) ^ 3))
        atTop (nhds 0) := by
      simpa using hlog_div.const_mul ((idealSiftedPrimes Y).card : ℝ)
    have hbd_neg : Tendsto (fun N : ℕ => -(((idealSiftedPrimes Y).card : ℝ) * (Real.log (N : ℝ) / (N : ℝ) ^ 3)))
        atTop (nhds 0) := by
      simpa using hbd_top.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbd_neg hbd_top ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      have habs := abs_siftedCubicPrimeCount_sub_cubicPi_le (by positivity : (0 : ℝ) ≤ 3 * (N : ℝ) ^ 3) Y
      have hlo := (abs_le.mp habs).1
      have heq : ((siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ) - cubicPi (3 * (N : ℝ) ^ 3)) *
          (3 * Real.log (N : ℝ)) / (3 * (N : ℝ) ^ 3) =
          ((siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ) - cubicPi (3 * (N : ℝ) ^ 3)) *
            (Real.log (N : ℝ) / (N : ℝ) ^ 3) := by
        field_simp [hNpos.ne']
      rw [heq]
      have hratio_nn : 0 ≤ Real.log (N : ℝ) / (N : ℝ) ^ 3 := div_nonneg hlog_nn (by positivity)
      nlinarith
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      have habs := abs_siftedCubicPrimeCount_sub_cubicPi_le (by positivity : (0 : ℝ) ≤ 3 * (N : ℝ) ^ 3) Y
      have hhi := (abs_le.mp habs).2
      have heq : ((siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ) - cubicPi (3 * (N : ℝ) ^ 3)) *
          (3 * Real.log (N : ℝ)) / (3 * (N : ℝ) ^ 3) =
          ((siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ) - cubicPi (3 * (N : ℝ) ^ 3)) *
            (Real.log (N : ℝ) / (N : ℝ) ^ 3) := by
        field_simp [hNpos.ne']
      rw [heq]
      have hratio_nn : 0 ≤ Real.log (N : ℝ) / (N : ℝ) ^ 3 := div_nonneg hlog_nn (by positivity)
      nlinarith
  -- Step 4: Combine Steps 1, 2, 3 and multiply by `idealMainTermConst Y`.
  have hratio : Tendsto (fun N : ℕ =>
      (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ) * (3 * Real.log (N : ℝ)) / (3 * (N : ℝ) ^ 3))
      atTop (nhds 1) := by
    have hmain : Tendsto (fun N : ℕ =>
        cubicPi (3 * (N : ℝ) ^ 3) / (3 * (N : ℝ) ^ 3 / Real.log (3 * (N : ℝ) ^ 3)) *
          ((3 * Real.log (N : ℝ)) / Real.log (3 * (N : ℝ) ^ 3)))
        atTop (nhds 1) := by
      simpa using hpi.mul hlog_ratio
    have hsum := hdiff_zero.add hmain
    simp only [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have hNsq : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hlog3N3_pos : 0 < Real.log (3 * (N : ℝ) ^ 3) :=
      Real.log_pos (by nlinarith)
    field_simp [hNpos.ne', hlog3N3_pos.ne']
    ring
  have hscaled := hratio.const_mul (idealMainTermConst Y)
  rw [mul_one] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hsc := idealCompScale_mul_three_cube hN1 Y
  have hsc_eq : idealCompScale N Y = idealMainTermConst Y * (N : ℝ) ^ 2 / (3 * (N : ℝ) ^ 3) := by
    rw [← hsc]; field_simp [hNpos.ne']
  rw [hsc_eq]
  field_simp [hNpos.ne', hlogN_pos.ne']

end HeathBrown2001

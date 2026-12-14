import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIICauchyDispersionFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.ComparisonSequenceWeighted

/-!
# Exact Gaussian Lifting of `fiCompWeight` and Angular Smooth Comparison (Stack A.4a)

Establishes the exact algebraic and analytic bridge between `fiOddRep`, `fiCompWeight`, and the
angularly-matched local smooth model `fiLocalSmoothInnerSum`:
1. `card_primPrimary_eq_fiModelWeight`: for every odd `n ≥ 1`, the number of primary primitive
   Gaussian integers of norm `n` equals `fiModelWeight n` identically.
2. `card_primFirstQuad_eq_fiModelWeight`: for every odd `n ≥ 2`, the number of first-quadrant
   (`re ≥ 1, im ≥ 1`) primitive Gaussian integers of norm `n` equals `fiModelWeight n` identically.
3. `bilinear_fiCompWeight_eq_gaussian_sum`: exact bijection lifting any decoupled bilinear sum
   `∑_{d ∈ [D₀, D₁]} ∑_{m ∈ [M₀, M₁]} α(d) β(m) fiCompWeight(d * m)` (for `2 ≤ D₀`, `1 ≤ M₀`)
   to `∑_{w ∈ gBoxPrimary M₀ M₁} β(w.norm.toNat) * fiSmoothInnerSum D₀ D₁ α w`.
4. `bilinear_diff_split_angular_and_dispersion`: splits the Type II bilinear difference
   `|∑ α(d) β(m) (fiOddRep(d m) - fiCompWeight(d m))|` cleanly into:
   - the angular Fourier comparison `|∑_w β(|w|²) (fiLocalSmoothInnerSum w - fiSmoothInnerSum w)|`,
   - the Cauchy-Schwarz dispersion `√(9 M₁ ∑_w (fiOddInnerSum w - fiLocalSmoothInnerSum w)²)`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-! ### Section 1: Exact Cardinality of Primary and First-Quadrant Primitive Gaussian Integers -/

/-- Primary primitive Gaussian integers of exact norm `n`. -/
noncomputable def primPrimary (n : ℕ) : Finset GaussianInt := by
  letI := Classical.propDecidable
  exact (gDisk n).filter (fun w => IsPrimary w ∧ IsPrimitive w ∧ w.norm = (n : ℤ))

/-- First-quadrant (`re ≥ 1, im ≥ 1`) primitive odd-norm Gaussian integers of exact norm `n`. -/
noncomputable def primFirstQuad (n : ℕ) : Finset GaussianInt := by
  letI := Classical.propDecidable
  exact (gDisk n).filter (fun u => IsPrimitive u ∧ 1 ≤ u.re ∧ 1 ≤ u.im ∧ Odd u.norm ∧ u.norm = (n : ℤ))

lemma mem_primPrimary_iff {n : ℕ} {w : GaussianInt} :
    w ∈ primPrimary n ↔ IsPrimary w ∧ IsPrimitive w ∧ w.norm = (n : ℤ) := by
  unfold primPrimary
  simp only [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨mem_gDisk_of_norm_le (le_of_eq h.2.2), h⟩

lemma mem_primFirstQuad_iff {n : ℕ} {u : GaussianInt} :
    u ∈ primFirstQuad n ↔ IsPrimitive u ∧ 1 ≤ u.re ∧ 1 ≤ u.im ∧ Odd u.norm ∧ u.norm = (n : ℤ) := by
  unfold primFirstQuad
  simp only [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨mem_gDisk_of_norm_le (le_of_eq h.2.2.2.2), h⟩

lemma isPrimary_pow {w : GaussianInt} (hw : IsPrimary w) (k : ℕ) : IsPrimary (w ^ k) := by
  induction k with
  | zero => simpa using isPrimary_one
  | succ m ih => rw [pow_succ]; exact isPrimary_mul ih hw

private lemma isPrimitive_iff_not_nat_prime_dvd {w : GaussianInt} (hw : w ≠ 0) :
    IsPrimitive w ↔ ∀ p : ℕ, p.Prime → ¬ ((p : GaussianInt) ∣ w) := by
  constructor
  · intro hprim p hp ⟨q, hq⟩
    have hre : (p : ℤ) ∣ w.re := ⟨q.re, by
      have := congrArg Zsqrtd.re hq; rw [gmul_re] at this; change w.re = (p : ℤ) * q.re - 0 * q.im at this; linarith⟩
    have him : (p : ℤ) ∣ w.im := ⟨q.im, by
      have := congrArg Zsqrtd.im hq; rw [gmul_im] at this; change w.im = (p : ℤ) * q.im + 0 * q.re at this; linarith⟩
    have hre' : p ∣ w.re.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hre)
    have him' : p ∣ w.im.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr him)
    have hg : p ∣ Int.gcd w.re w.im := Nat.dvd_gcd hre' him'
    rw [hprim] at hg
    exact hp.not_dvd_one hg
  · intro hndvd
    unfold IsPrimitive
    set g := Int.gcd w.re w.im
    have hg_pos : 1 ≤ g := by
      by_contra h0
      have hg0 : g = 0 := by omega
      have hr0 : w.re = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_left hg0)
      have hi0 : w.im = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_right hg0)
      exact hw (by ext <;> assumption)
    by_contra hne1
    have hp_pr : g.minFac.Prime := Nat.minFac_prime hne1
    have hp_dvd_g : g.minFac ∣ g := Nat.minFac_dvd g
    have hp_re : (g.minFac : ℤ) ∣ w.re :=
      Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (dvd_trans hp_dvd_g (Nat.gcd_dvd_left _ _)))
    have hp_im : (g.minFac : ℤ) ∣ w.im :=
      Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (dvd_trans hp_dvd_g (Nat.gcd_dvd_right _ _)))
    rcases hp_re with ⟨a, ha⟩
    rcases hp_im with ⟨b, hb⟩
    apply hndvd g.minFac hp_pr
    refine ⟨⟨a, b⟩, ?_⟩
    ext
    · rw [gmul_re]; change w.re = (g.minFac : ℤ) * a - 0 * b; linarith
    · rw [gmul_im]; change w.im = (g.minFac : ℤ) * b + 0 * a; linarith

private lemma ne_zero_of_norm_pos {z : GaussianInt} (h : 0 < z.norm) : z ≠ 0 := by
  intro h0; rw [h0] at h; simp [gnorm_eq] at h

private lemma gnorm_pow (z : GaussianInt) (k : ℕ) : (z ^ k).norm = z.norm ^ k := by
  induction k with
  | zero => simp [gnorm_eq]
  | succ m ih => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ih]

private lemma isUnit_gaussian_iff_norm_eq_one {z : GaussianInt} :
    IsUnit z ↔ z.norm = 1 := by
  constructor
  · intro hu
    rcases hu with ⟨u, rfl⟩
    rcases gaussian_unit_cases u with h | h | h | h
    · rw [h, gnorm_eq]; norm_num
    · rw [h, gnorm_eq]; norm_num
    · rw [h, gnorm_eq]; norm_num
    · rw [h, gnorm_eq]; norm_num
  · intro h1
    exact isUnit_iff_dvd_one.mpr ⟨star z, by rw [mul_star_eq_norm, h1]; rfl⟩

private lemma prime_of_norm_prime {π : GaussianInt} {p : ℕ} (hp : p.Prime) (hnorm : π.norm = (p : ℤ)) :
    Prime π := by
  rw [← irreducible_iff_prime]
  refine ⟨?_, fun a b hab => ?_⟩
  · intro hu
    have h1 := isUnit_gaussian_iff_norm_eq_one.mp hu
    have := hp.two_le; omega
  · have hmul : a.norm * b.norm = (p : ℤ) := by
      rw [← Zsqrtd.norm_mul, ← hab, hnorm]
    have ha_nn : 0 ≤ a.norm := gnorm_nonneg a
    have hb_nn : 0 ≤ b.norm := gnorm_nonneg b
    have hnat : a.norm.toNat * b.norm.toNat = p := by
      have hZ : ((a.norm.toNat * b.norm.toNat : ℕ) : ℤ) = (p : ℤ) := by
        push_cast; rw [Int.toNat_of_nonneg ha_nn, Int.toNat_of_nonneg hb_nn]; exact hmul
      exact_mod_cast hZ
    rcases hp.eq_one_or_self_of_dvd a.norm.toNat ⟨b.norm.toNat, hnat.symm⟩ with ha1 | hap
    · left; exact isUnit_gaussian_iff_norm_eq_one.mpr (by omega)
    · right
      have hb1 : b.norm.toNat = 1 := by
        rw [hap] at hnat
        exact Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using hnat)
      exact isUnit_gaussian_iff_norm_eq_one.mpr (by omega)

lemma card_primPrimary_one : (primPrimary 1).card = 1 := by
  have heq : primPrimary 1 = {1} := by
    ext w
    rw [mem_primPrimary_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hw_prim, _, hnorm⟩
      have hu : IsUnit w := isUnit_gaussian_iff_norm_eq_one.mpr (by exact_mod_cast hnorm)
      exact eq_of_associated_primary hw_prim isPrimary_one (associated_one_iff_isUnit.mpr hu)
    · rintro rfl
      refine ⟨isPrimary_one, ?_, by rw [gnorm_eq]; norm_num⟩
      unfold IsPrimitive; norm_num
  rw [heq, Finset.card_singleton]

lemma card_primPrimary_prime_pow {p k : ℕ} (hp : p.Prime) (hodd : Odd p) (hk : 1 ≤ k) :
    (primPrimary (p ^ k)).card = fiModelWeight (p ^ k) := by
  rw [fiModelWeight_prime_pow hp hk]
  by_cases hp4 : p % 4 = 1
  · rw [if_pos hp4]
    -- `p = a^2 + b^2`, obtain primary Gaussian prime `π` of norm `p`
    haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega : p % 4 ≠ 3)
    let u₀ : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
    have hu₀_norm : u₀.norm = (p : ℤ) := by
      rw [gnorm_eq]; dsimp [u₀]; exact_mod_cast hab
    have hu₀_odd : Odd u₀.norm := by rw [hu₀_norm]; exact_mod_cast hodd
    obtain ⟨π, ⟨hπ_assoc, hπ_prim⟩, _⟩ := exists_unique_primary_associate hu₀_odd
    have hπ_norm : π.norm = (p : ℤ) := by
      rcases hπ_assoc with ⟨u, hu⟩
      have h1 : (u : GaussianInt).norm = 1 := isUnit_gaussian_iff_norm_eq_one.mp u.isUnit
      rw [← hu, Zsqrtd.norm_mul, hu₀_norm, h1, mul_one]
    have hπ_prime : Prime π := prime_of_norm_prime hp hπ_norm
    have hsπ_prim : IsPrimary (star π) := isPrimary_star hπ_prim
    have hsπ_norm : (star π).norm = (p : ℤ) := by rw [norm_star_eq, hπ_norm]
    have hsπ_prime : Prime (star π) := prime_of_norm_prime hp hsπ_norm
    have hπ_ne_star : π ≠ star π := by
      intro heq
      have him : π.im = -π.im := congrArg Zsqrtd.im heq
      have him0 : π.im = 0 := by omega
      rw [gnorm_eq, him0] at hπ_norm
      have hsq : π.re.natAbs ^ 2 = p := by
        have hZ : (π.re.natAbs : ℤ) ^ 2 = (p : ℤ) := by
          have : (π.re.natAbs : ℤ) ^ 2 = π.re ^ 2 := Int.natAbs_sq π.re
          linarith
        exact_mod_cast hZ
      have hdvd : π.re.natAbs ∣ p := ⟨π.re.natAbs, by rw [← hsq, sq]⟩
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
      · rw [h1] at hsq; have := hp.two_le; omega
      · rw [hp'] at hsq; have := hp.two_le; nlinarith
    have hnot_assoc : ¬ Associated π (star π) := fun ha =>
      hπ_ne_star (eq_of_associated_primary hπ_prim hsπ_prim ha)
    have hnot_dvd_star : ¬ π ∣ star π := fun hd =>
      hnot_assoc (associated_of_dvd_dvd hd (by
        have h1 : star π ∣ star (star π) := gstar_dvd hd
        rwa [star_star] at h1))
    have hstar_not_dvd : ¬ star π ∣ π := fun hd =>
      hnot_dvd_star (by have h1 := gstar_dvd hd; rwa [star_star] at h1)
    have hpow_not_dvd : ∀ m : ℕ, ¬ star π ∣ π ^ m := by
      intro m hd
      exact hstar_not_dvd (hsπ_prime.dvd_of_dvd_pow hd)
    have hpow_star_not_dvd : ∀ m : ℕ, ¬ π ∣ (star π) ^ m := by
      intro m hd
      exact hnot_dvd_star (hπ_prime.dvd_of_dvd_pow hd)
    have hπk_prim : IsPrimitive (π ^ k) := by
      have hne0 : π ^ k ≠ 0 := pow_ne_zero k hπ_prime.ne_zero
      rw [isPrimitive_iff_not_nat_prime_dvd hne0]
      intro q hq hdvd
      have hqn : ((q ^ 2 : ℕ) : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
        rcases hdvd with ⟨r, hr⟩
        refine ⟨r.norm, ?_⟩
        have h1 : (π ^ k).norm = ((p ^ k : ℕ) : ℤ) := by rw [gnorm_pow, hπ_norm]; push_cast; rfl
        have h2 : ((q : GaussianInt)).norm = ((q ^ 2 : ℕ) : ℤ) := by
          rw [gnorm_eq]; change (q : ℤ) ^ 2 + 0 ^ 2 = _; push_cast; ring
        rw [← h1, hr, Zsqrtd.norm_mul, h2]
      have hqp : q ∣ p := hq.dvd_of_dvd_pow (dvd_trans (dvd_pow_self q (by norm_num : 2 ≠ 0)) (Int.natCast_dvd_natCast.mp hqn))
      have hq_eq : q = p := (hp.eq_one_or_self_of_dvd q hqp).resolve_left hq.ne_one
      rw [hq_eq] at hdvd
      have hp_eq : (p : GaussianInt) = π * star π := by
        rw [mul_star_eq_norm, hπ_norm]; norm_cast
      rw [hp_eq] at hdvd
      exact hpow_not_dvd k (dvd_trans (dvd_mul_left (star π) π) hdvd)
    have hsπk_prim : IsPrimitive ((star π) ^ k) := by
      have hne0 : (star π) ^ k ≠ 0 := pow_ne_zero k hsπ_prime.ne_zero
      rw [isPrimitive_iff_not_nat_prime_dvd hne0]
      intro q hq hdvd
      have hqn : ((q ^ 2 : ℕ) : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
        rcases hdvd with ⟨r, hr⟩
        refine ⟨r.norm, ?_⟩
        have h1 : ((star π) ^ k).norm = ((p ^ k : ℕ) : ℤ) := by rw [gnorm_pow, hsπ_norm]; push_cast; rfl
        have h2 : ((q : GaussianInt)).norm = ((q ^ 2 : ℕ) : ℤ) := by
          rw [gnorm_eq]; change (q : ℤ) ^ 2 + 0 ^ 2 = _; push_cast; ring
        rw [← h1, hr, Zsqrtd.norm_mul, h2]
      have hqp : q ∣ p := hq.dvd_of_dvd_pow (dvd_trans (dvd_pow_self q (by norm_num : 2 ≠ 0)) (Int.natCast_dvd_natCast.mp hqn))
      have hq_eq : q = p := (hp.eq_one_or_self_of_dvd q hqp).resolve_left hq.ne_one
      rw [hq_eq] at hdvd
      have hp_eq : (p : GaussianInt) = π * star π := by
        rw [mul_star_eq_norm, hπ_norm]; norm_cast
      rw [hp_eq] at hdvd
      exact hpow_star_not_dvd k (dvd_trans (dvd_mul_right π (star π)) hdvd)
    have hne_pow : π ^ k ≠ (star π) ^ k := by
      intro heq
      have h1 : star π ∣ (star π) ^ k := dvd_pow_self (star π) (by omega)
      rw [← heq] at h1
      exact hpow_not_dvd k h1
    have hset_eq : primPrimary (p ^ k) = {π ^ k, (star π) ^ k} := by
      ext w
      rw [mem_primPrimary_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hw_prim, hw_primit, hw_norm⟩
        have hw_ne0 : w ≠ 0 := ne_zero_of_norm_pos (by rw [hw_norm]; exact_mod_cast pow_pos hp.pos k)
        -- `w ∣ w * star w = p^k = π^k * (star π)^k`
        have hw_dvd_prod : w ∣ π ^ k * (star π) ^ k := by
          have hp_eq : (p : GaussianInt) = π * star π := by rw [mul_star_eq_norm, hπ_norm]; norm_cast
          have hpk : ((p ^ k : ℕ) : GaussianInt) = π ^ k * (star π) ^ k := by
            push_cast; rw [hp_eq, mul_pow]
          have hws : w * star w = ((p ^ k : ℕ) : GaussianInt) := by
            rw [mul_star_eq_norm w, hw_norm]; norm_cast
          rw [← hpk, ← hws]; exact dvd_mul_right w (star w)
        -- `w` cannot be divisible by both `π` and `star π` (else `(p : GaussianInt) ∣ w`, contradicting `IsPrimitive w`)
        have hnot_both : ¬ (π ∣ w ∧ star π ∣ w) := by
          rintro ⟨h1, h2⟩
          have hrel : IsRelPrime π (star π) :=
            hπ_prime.irreducible.isRelPrime_iff_not_dvd.mpr hnot_dvd_star
          have hmul : π * star π ∣ w := hrel.mul_dvd h1 h2
          have hp_eq : (p : GaussianInt) = π * star π := by rw [mul_star_eq_norm, hπ_norm]; norm_cast
          rw [← hp_eq] at hmul
          exact (isPrimitive_iff_not_nat_prime_dvd hw_ne0).mp hw_primit p hp hmul
        -- Show `IsRelPrime w (star π)` or `IsRelPrime w π`, hence `w ∣ π^k` or `w ∣ (star π)^k`
        by_cases hstar_dvd : star π ∣ w
        · have hπ_ndvd : ¬ π ∣ w := fun h => hnot_both ⟨h, hstar_dvd⟩
          have hrel_π : IsRelPrime π w := hπ_prime.irreducible.isRelPrime_iff_not_dvd.mpr hπ_ndvd
          have hrel_pow : IsRelPrime (π ^ k) w := hrel_π.pow_left
          have hw_dvd_sp : w ∣ (star π) ^ k := hrel_pow.symm.dvd_of_dvd_mul_left hw_dvd_prod
          rcases hw_dvd_sp with ⟨q, hq⟩
          have hqn : q.norm = 1 := by
            have h1 : ((star π) ^ k).norm = ((p ^ k : ℕ) : ℤ) := by rw [gnorm_pow, hsπ_norm]; push_cast; rfl
            rw [hq, Zsqrtd.norm_mul, hw_norm] at h1
            have hp_pos : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
            nlinarith
          have hq_unit : IsUnit q := isUnit_gaussian_iff_norm_eq_one.mpr hqn
          right
          exact eq_of_associated_primary hw_prim (isPrimary_pow hsπ_prim k)
            (associated_of_dvd_dvd ⟨q, hq⟩ (by
              rcases hq_unit with ⟨u, rfl⟩
              exact ⟨(u⁻¹ : GaussianIntˣ), by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩))
        · have hrel_s : IsRelPrime (star π) w := hsπ_prime.irreducible.isRelPrime_iff_not_dvd.mpr hstar_dvd
          have hrel_pow : IsRelPrime ((star π) ^ k) w := hrel_s.pow_left
          have hw_dvd_p : w ∣ π ^ k := hrel_pow.symm.dvd_of_dvd_mul_right hw_dvd_prod
          rcases hw_dvd_p with ⟨q, hq⟩
          have hqn : q.norm = 1 := by
            have h1 : (π ^ k).norm = ((p ^ k : ℕ) : ℤ) := by rw [gnorm_pow, hπ_norm]; push_cast; rfl
            rw [hq, Zsqrtd.norm_mul, hw_norm] at h1
            have hp_pos : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
            nlinarith
          have hq_unit : IsUnit q := isUnit_gaussian_iff_norm_eq_one.mpr hqn
          left
          exact eq_of_associated_primary hw_prim (isPrimary_pow hπ_prim k)
            (associated_of_dvd_dvd ⟨q, hq⟩ (by
              rcases hq_unit with ⟨u, rfl⟩
              exact ⟨(u⁻¹ : GaussianIntˣ), by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩))
      · rintro (rfl | rfl)
        · exact ⟨isPrimary_pow hπ_prim k, hπk_prim, by rw [gnorm_pow, hπ_norm]; push_cast; rfl⟩
        · exact ⟨isPrimary_pow hsπ_prim k, hsπk_prim, by rw [gnorm_pow, hsπ_norm]; push_cast; rfl⟩
    rw [hset_eq, Finset.card_pair hne_pow]
  · rw [if_neg hp4]
    have hp3 : p % 4 = 3 := by rcases hodd with ⟨m, rfl⟩; omega
    haveI : Fact p.Prime := ⟨hp⟩
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rcases mem_primPrimary_iff.mp hw with ⟨_, hw_primit, hw_norm⟩
    have hpdvd_sum : (p : ℤ) ∣ w.re ^ 2 + w.im ^ 2 := by
      rw [← gnorm_eq, hw_norm]
      exact Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega))
    have him_ndvd : ¬ (p : ℤ) ∣ w.im := by
      intro him
      have hre2 : (p : ℤ) ∣ w.re ^ 2 := by
        have h1 : (p : ℤ) ∣ w.im ^ 2 := dvd_pow him (by norm_num)
        exact (dvd_add_left h1).mp hpdvd_sum
      have hre : (p : ℤ) ∣ w.re := Int.Prime.dvd_pow' hp hre2
      have hg : p ∣ Int.gcd w.re w.im :=
        Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hre))
                    (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr him))
      rw [hw_primit] at hg
      exact hp.not_dvd_one hg
    have hz_sum : ((w.re : ZMod p) ^ 2 + (w.im : ZMod p) ^ 2) = 0 := by
      have h1 : ((w.re ^ 2 + w.im ^ 2 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpdvd_sum
      simpa using h1
    have him_ne0 : (w.im : ZMod p) ≠ 0 := fun h0 =>
      him_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd w.im p).mp h0)
    have hsq_neg1 : ∃ x : ZMod p, x ^ 2 = -1 := by
      refine ⟨(w.re : ZMod p) / (w.im : ZMod p), ?_⟩
      rw [div_pow, div_eq_iff (pow_ne_zero 2 him_ne0)]
      linear_combination hz_sum
    have hne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp (by rcases hsq_neg1 with ⟨x, hx⟩; exact ⟨x, by simpa [sq] using hx.symm⟩)
    exact hne3 hp3

/-- Multiplicativity of `(primPrimary n).card` on coprime odd positive integers. -/
lemma card_primPrimary_mul_of_coprime {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hm_odd : Odd m) (hn_odd : Odd n) (hcop : Nat.Coprime m n) :
    (primPrimary (m * n)).card = (primPrimary m).card * (primPrimary n).card := by
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rcases mem_primPrimary_iff.mp h1 with ⟨h1p, h1pr, h1n⟩
    rcases mem_primPrimary_iff.mp h2 with ⟨h2p, h2pr, h2n⟩
    rw [mem_primPrimary_iff]
    have hnorm : (p.1 * p.2).norm = ((m * n : ℕ) : ℤ) := by
      rw [Zsqrtd.norm_mul, h1n, h2n]; push_cast; rfl
    have hne0 : p.1 * p.2 ≠ 0 := ne_zero_of_norm_pos (by rw [hnorm]; exact_mod_cast Nat.mul_pos hm hn)
    refine ⟨isPrimary_mul h1p h2p, ?_, hnorm⟩
    rw [isPrimitive_iff_not_nat_prime_dvd hne0]
    intro q hq hqdvd
    have hq2_dvd : q ^ 2 ∣ m * n := by
      rcases hqdvd with ⟨r, hr⟩
      have h1 : (p.1 * p.2).norm = ((q ^ 2 : ℕ) : ℤ) * r.norm := by
        rw [hr, Zsqrtd.norm_mul, gnorm_eq]
        change ((q : ℤ) ^ 2 + 0 ^ 2) * r.norm = _; push_cast; ring
      rw [hnorm] at h1
      exact Int.natCast_dvd_natCast.mp ⟨r.norm, h1⟩
    have hq_dvd_mn : q ∣ m * n := dvd_trans (dvd_pow_self q (by norm_num : 2 ≠ 0)) hq2_dvd
    rcases hq.dvd_mul.mp hq_dvd_mn with hqm | hqn
    · have hq_ndvd_n : ¬ q ∣ n := fun h => hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqm h)
      have hrel : IsRelPrime (q : GaussianInt) p.2 := by
        intro d hd1 hd2
        have hd_n : d.norm ∣ (q : ℤ) ^ 2 := by
          rcases hd1 with ⟨r, hr⟩
          refine ⟨r.norm, ?_⟩
          have : (q : GaussianInt).norm = (q : ℤ) ^ 2 := by rw [gnorm_eq]; change (q : ℤ) ^ 2 + 0 ^ 2 = _; ring
          rw [← this, hr, Zsqrtd.norm_mul]
        have hd_n2 : d.norm ∣ (n : ℤ) := by
          rcases hd2 with ⟨r, hr⟩
          exact ⟨r.norm, by rw [← h2n, hr, Zsqrtd.norm_mul]⟩
        have hdn1 : d.norm.toNat = 1 := by
          have h1 : d.norm.toNat ∣ q ^ 2 := Int.natCast_dvd_natCast.mp (by rw [Int.toNat_of_nonneg (gnorm_nonneg d)]; exact hd_n)
          have h2 : d.norm.toNat ∣ n := Int.natCast_dvd_natCast.mp (by rw [Int.toNat_of_nonneg (gnorm_nonneg d)]; exact hd_n2)
          have hcopq : Nat.Coprime (q ^ 2) n := (hq.coprime_iff_not_dvd.mpr hq_ndvd_n).pow_left 2
          exact Nat.dvd_one.mp (hcopq.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
        exact isUnit_gaussian_iff_norm_eq_one.mpr (by have := gnorm_nonneg d; omega)
      have hq_dvd1 : (q : GaussianInt) ∣ p.1 := hrel.dvd_of_dvd_mul_right hqdvd
      have hp1_ne0 : p.1 ≠ 0 := ne_zero_of_norm_pos (by rw [h1n]; omega)
      exact (isPrimitive_iff_not_nat_prime_dvd hp1_ne0).mp h1pr q hq hq_dvd1
    · have hq_ndvd_m : ¬ q ∣ m := fun h => hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h hqn)
      have hrel : IsRelPrime (q : GaussianInt) p.1 := by
        intro d hd1 hd2
        have hd_n : d.norm ∣ (q : ℤ) ^ 2 := by
          rcases hd1 with ⟨r, hr⟩
          refine ⟨r.norm, ?_⟩
          have : (q : GaussianInt).norm = (q : ℤ) ^ 2 := by rw [gnorm_eq]; change (q : ℤ) ^ 2 + 0 ^ 2 = _; ring
          rw [← this, hr, Zsqrtd.norm_mul]
        have hd_n1 : d.norm ∣ (m : ℤ) := by
          rcases hd2 with ⟨r, hr⟩
          exact ⟨r.norm, by rw [← h1n, hr, Zsqrtd.norm_mul]⟩
        have hdn1 : d.norm.toNat = 1 := by
          have h1 : d.norm.toNat ∣ q ^ 2 := Int.natCast_dvd_natCast.mp (by rw [Int.toNat_of_nonneg (gnorm_nonneg d)]; exact hd_n)
          have h2 : d.norm.toNat ∣ m := Int.natCast_dvd_natCast.mp (by rw [Int.toNat_of_nonneg (gnorm_nonneg d)]; exact hd_n1)
          have hcopq : Nat.Coprime (q ^ 2) m := (hq.coprime_iff_not_dvd.mpr hq_ndvd_m).pow_left 2
          exact Nat.dvd_one.mp (hcopq.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
        exact isUnit_gaussian_iff_norm_eq_one.mpr (by have := gnorm_nonneg d; omega)
      have hq_dvd2 : (q : GaussianInt) ∣ p.2 := hrel.dvd_of_dvd_mul_left hqdvd
      have hp2_ne0 : p.2 ≠ 0 := ne_zero_of_norm_pos (by rw [h2n]; omega)
      exact (isPrimitive_iff_not_nat_prime_dvd hp2_ne0).mp h2pr q hq hq_dvd2
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.mp hp₁ with ⟨h1a, h1b⟩
    rcases Finset.mem_product.mp hp₂ with ⟨h2a, h2b⟩
    rcases mem_primPrimary_iff.mp h1a with ⟨h1ap, h1apr, h1an⟩
    rcases mem_primPrimary_iff.mp h1b with ⟨h1bp, h1bpr, h1bn⟩
    rcases mem_primPrimary_iff.mp h2a with ⟨h2ap, _, h2an⟩
    rcases mem_primPrimary_iff.mp h2b with ⟨h2bp, _, h2bn⟩
    have hprod_mem : p₁.1 * p₁.2 ∈ primPrimary (m * n) := by
      -- reuse `hmaps` proof via `exists_unique_primary_dvd_of_dvd_norm`
      have hnorm : (p₁.1 * p₁.2).norm = ((m * n : ℕ) : ℤ) := by rw [Zsqrtd.norm_mul, h1an, h1bn]; push_cast; rfl
      have hne0 : p₁.1 * p₁.2 ≠ 0 := ne_zero_of_norm_pos (by rw [hnorm]; exact_mod_cast Nat.mul_pos hm hn)
      rw [mem_primPrimary_iff]
      refine ⟨isPrimary_mul h1ap h1bp, ?_, hnorm⟩
      rw [isPrimitive_iff_not_nat_prime_dvd hne0]
      intro q hq hqdvd
      have hq2_dvd : q ^ 2 ∣ m * n := by
        rcases hqdvd with ⟨r, hr⟩
        have h1 : (p₁.1 * p₁.2).norm = ((q ^ 2 : ℕ) : ℤ) * r.norm := by
          rw [hr, Zsqrtd.norm_mul, gnorm_eq]; change ((q : ℤ) ^ 2 + 0 ^ 2) * r.norm = _; push_cast; ring
        rw [hnorm] at h1; exact Int.natCast_dvd_natCast.mp ⟨r.norm, h1⟩
      rcases hq.dvd_mul.mp (dvd_trans (dvd_pow_self q (by norm_num : 2 ≠ 0)) hq2_dvd) with hqm | hqn
      · have hq_ndvd_n : ¬ q ∣ n := fun h => hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqm h)
        have hrel : IsRelPrime (q : GaussianInt) p₁.2 := by
          intro d hd1 hd2
          have hd_n : d.norm ∣ (q : ℤ) ^ 2 := by
            rcases hd1 with ⟨r, hr⟩; refine ⟨r.norm, ?_⟩
            have : (q : GaussianInt).norm = (q : ℤ) ^ 2 := by rw [gnorm_eq]; change (q : ℤ) ^ 2 + 0 ^ 2 = _; ring
            rw [← this, hr, Zsqrtd.norm_mul]
          have hd_n2 : d.norm ∣ (n : ℤ) := by rcases hd2 with ⟨r, hr⟩; exact ⟨r.norm, by rw [← h1bn, hr, Zsqrtd.norm_mul]⟩
          have hdn1 : d.norm.toNat = 1 := by
            have h1 : d.norm.toNat ∣ q ^ 2 := Int.natCast_dvd_natCast.mp (by rw [Int.toNat_of_nonneg (gnorm_nonneg d)]; exact hd_n)
            have h2 : d.norm.toNat ∣ n := Int.natCast_dvd_natCast.mp (by rw [Int.toNat_of_nonneg (gnorm_nonneg d)]; exact hd_n2)
            exact Nat.dvd_one.mp (((hq.coprime_iff_not_dvd.mpr hq_ndvd_n).pow_left 2).gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
          exact isUnit_gaussian_iff_norm_eq_one.mpr (by have := gnorm_nonneg d; omega)
        have hp1_ne0 : p₁.1 ≠ 0 := ne_zero_of_norm_pos (by rw [h1an]; omega)
        exact (isPrimitive_iff_not_nat_prime_dvd hp1_ne0).mp h1apr q hq (hrel.dvd_of_dvd_mul_right hqdvd)
      · have hq_ndvd_m : ¬ q ∣ m := fun h => hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h hqn)
        have hrel : IsRelPrime (q : GaussianInt) p₁.1 := by
          intro d hd1 hd2
          have hd_n : d.norm ∣ (q : ℤ) ^ 2 := by
            rcases hd1 with ⟨r, hr⟩; refine ⟨r.norm, ?_⟩
            have : (q : GaussianInt).norm = (q : ℤ) ^ 2 := by rw [gnorm_eq]; change (q : ℤ) ^ 2 + 0 ^ 2 = _; ring
            rw [← this, hr, Zsqrtd.norm_mul]
          have hd_n1 : d.norm ∣ (m : ℤ) := by rcases hd2 with ⟨r, hr⟩; exact ⟨r.norm, by rw [← h1an, hr, Zsqrtd.norm_mul]⟩
          have hdn1 : d.norm.toNat = 1 := by
            have h1 : d.norm.toNat ∣ q ^ 2 := Int.natCast_dvd_natCast.mp (by rw [Int.toNat_of_nonneg (gnorm_nonneg d)]; exact hd_n)
            have h2 : d.norm.toNat ∣ m := Int.natCast_dvd_natCast.mp (by rw [Int.toNat_of_nonneg (gnorm_nonneg d)]; exact hd_n1)
            exact Nat.dvd_one.mp (((hq.coprime_iff_not_dvd.mpr hq_ndvd_m).pow_left 2).gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
          exact isUnit_gaussian_iff_norm_eq_one.mpr (by have := gnorm_nonneg d; omega)
        have hp2_ne0 : p₁.2 ≠ 0 := ne_zero_of_norm_pos (by rw [h1bn]; omega)
        exact (isPrimitive_iff_not_nat_prime_dvd hp2_ne0).mp h1bpr q hq (hrel.dvd_of_dvd_mul_left hqdvd)
    have hprod_pr := (mem_primPrimary_iff.mp hprod_mem).2.1
    have hprod_n := (mem_primPrimary_iff.mp hprod_mem).2.2
    have hodd_prod : Odd (p₁.1 * p₁.2).norm := by rw [hprod_n]; exact_mod_cast hm_odd.mul hn_odd
    obtain ⟨w, _, hw_uniq⟩ := exists_unique_primary_dvd_of_dvd_norm hprod_pr hodd_prod hm
      (by rw [hprod_n]; exact Int.natCast_dvd_natCast.mpr (dvd_mul_right m n))
    have hf1 : p₁.1 = w := hw_uniq p₁.1 ⟨h1ap, dvd_mul_right p₁.1 p₁.2, h1an⟩
    have hf2 : p₂.1 = w := hw_uniq p₂.1 ⟨h2ap, heq.symm ▸ dvd_mul_right p₂.1 p₂.2, h2an⟩
    have hfst : p₁.1 = p₂.1 := hf1.trans hf2.symm
    have hp1_ne0 : p₁.1 ≠ 0 := ne_zero_of_norm_pos (by rw [h1an]; omega)
    have hsnd : p₁.2 = p₂.2 := mul_left_cancel₀ hp1_ne0 (by rw [← hfst] at heq; exact heq)
    exact Prod.ext hfst hsnd
  · intro w hw
    rcases mem_primPrimary_iff.mp hw with ⟨hw_prim, hw_primit, hw_norm⟩
    have hodd_w : Odd w.norm := by rw [hw_norm]; exact_mod_cast hm_odd.mul hn_odd
    obtain ⟨w₁, ⟨hw1p, ⟨w₂, hw_eq⟩, hw1n⟩, _⟩ :=
      exists_unique_primary_dvd_of_dvd_norm hw_primit hodd_w hm
        (by rw [hw_norm]; exact Int.natCast_dvd_natCast.mpr (dvd_mul_right m n))
    have hw2n : w₂.norm = (n : ℤ) := by
      have h1 : w₁.norm * w₂.norm = ((m * n : ℕ) : ℤ) := by rw [← Zsqrtd.norm_mul, ← hw_eq, hw_norm]
      rw [hw1n] at h1; push_cast at h1
      exact mul_left_cancel₀ (by exact_mod_cast (by omega : m ≠ 0)) h1
    have hw2_odd : Odd w₂.norm := by rw [hw2n]; exact_mod_cast hn_odd
    obtain ⟨w₂', ⟨⟨u, hu⟩, hw2'p⟩, _⟩ := exists_unique_primary_associate hw2_odd
    have hw2'_eq : w₂ = w₂' := by
      have hprod_p : IsPrimary (w₁ * w₂') := isPrimary_mul hw1p hw2'p
      have hassoc : Associated w (w₁ * w₂') := ⟨u, by rw [hw_eq, mul_assoc, hu]⟩
      have heq : w = w₁ * w₂' := eq_of_associated_primary hw_prim hprod_p hassoc
      have hw1_ne0 : w₁ ≠ 0 := ne_zero_of_norm_pos (by rw [hw1n]; omega)
      exact mul_left_cancel₀ hw1_ne0 (hw_eq.symm.trans heq)
    subst hw2'_eq
    have hw1_pr : IsPrimitive w₁ := by
      have hne0 : w₁ ≠ 0 := ne_zero_of_norm_pos (by rw [hw1n]; omega)
      rw [isPrimitive_iff_not_nat_prime_dvd hne0]
      intro q hq hqd
      have hw_ne0 : w ≠ 0 := ne_zero_of_norm_pos (by rw [hw_norm]; exact_mod_cast Nat.mul_pos hm hn)
      exact (isPrimitive_iff_not_nat_prime_dvd hw_ne0).mp hw_primit q hq (dvd_trans hqd ⟨w₂, hw_eq⟩)
    have hw2_pr : IsPrimitive w₂ := by
      have hne0 : w₂ ≠ 0 := ne_zero_of_norm_pos (by rw [hw2n]; omega)
      rw [isPrimitive_iff_not_nat_prime_dvd hne0]
      intro q hq hqd
      have hw_ne0 : w ≠ 0 := ne_zero_of_norm_pos (by rw [hw_norm]; exact_mod_cast Nat.mul_pos hm hn)
      exact (isPrimitive_iff_not_nat_prime_dvd hw_ne0).mp hw_primit q hq (dvd_trans hqd ⟨w₁, by rw [mul_comm]; exact hw_eq⟩)
    exact ⟨(w₁, w₂), Finset.mem_product.mpr ⟨mem_primPrimary_iff.mpr ⟨hw1p, hw1_pr, hw1n⟩,
      mem_primPrimary_iff.mpr ⟨hw2'p, hw2_pr, hw2n⟩⟩, hw_eq.symm⟩

/-- **Exact Primary Primitive Norm-Count Identity**:
for every odd `n ≥ 1`, `(primPrimary n).card = fiModelWeight n`. -/
theorem card_primPrimary_eq_fiModelWeight : ∀ n : ℕ, 1 ≤ n → Odd n →
    (primPrimary n).card = fiModelWeight n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn1 hodd
    by_cases hn_eq1 : n = 1
    · subst hn_eq1; rw [card_primPrimary_one, fiModelWeight_one]
    have hp_pr : n.minFac.Prime := Nat.minFac_prime hn_eq1
    have hp_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    set p := n.minFac
    set k := n.factorization p
    have hk_pos : 1 ≤ k := (hp_pr.dvd_iff_one_le_factorization (by omega)).mp hp_dvd
    have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
    set r := n / p ^ k
    have hmul : p ^ k * r = n := Nat.mul_div_cancel' hpk_dvd
    have hr1 : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd (by omega) hpk_dvd) (pow_pos hp_pr.pos k)
    have hcop : Nat.Coprime (p ^ k) r := by
      have hp_ndvd_r : ¬ p ∣ r := by
        intro hpr
        have hpk1 : p ^ (k + 1) ∣ n := by
          rcases hpr with ⟨t, ht⟩
          exact ⟨t, by rw [← hmul, ht, pow_succ]; ring⟩
        have hle := (hp_pr.pow_dvd_iff_le_factorization (by omega)).mp hpk1
        omega
      exact (hp_pr.coprime_iff_not_dvd.mpr hp_ndvd_r).pow_left k
    have hp_odd : Odd p := by
      by_contra hev
      have h2p : p = 2 := (hp_pr.eq_two_or_odd).resolve_right (by simpa [Nat.odd_iff] using hev)
      have h2n : 2 ∣ n := h2p ▸ hp_dvd
      rcases hodd with ⟨m, hm⟩; rcases h2n with ⟨t, ht⟩; omega
    have hr_odd : Odd r := (Nat.odd_mul.mp (hmul.symm ▸ hodd)).2
    by_cases hr_eq1 : r = 1
    · have hnpk : n = p ^ k := by rw [← hmul, hr_eq1, mul_one]
      rw [hnpk]; exact card_primPrimary_prime_pow hp_pr hp_odd hk_pos
    · have hr_lt : r < n := by
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp_pr.one_lt (by omega)
        calc r = 1 * r := (one_mul r).symm
          _ < p ^ k * r := Nat.mul_lt_mul_of_pos_right hpk_gt1 (by omega)
          _ = n := hmul
      rw [← hmul, card_primPrimary_mul_of_coprime (pow_pos hp_pr.pos k) hr1 hp_odd.pow hr_odd hcop,
          fiModelWeight_mul_of_coprime hcop, card_primPrimary_prime_pow hp_pr hp_odd hk_pos,
          ih r hr_lt hr1 hr_odd]

/-- **Exact First-Quadrant Primitive Norm-Count Identity**:
for every odd `n ≥ 2`, `(primFirstQuad n).card = fiModelWeight n`. -/
theorem card_primFirstQuad_eq_fiModelWeight {n : ℕ} (hn2 : 2 ≤ n) (hodd : Odd n) :
    (primFirstQuad n).card = fiModelWeight n := by
  rw [← card_primPrimary_eq_fiModelWeight n (by omega) hodd]
  -- Bijection `primFirstQuad n → primPrimary n`: unique primary associate!
  have hex_prim : ∀ u ∈ primFirstQuad n, ∃ w : GaussianInt, IsPrimary w ∧ Associated w u := by
    intro u hu
    obtain ⟨w, ⟨hassoc, hwp⟩, _⟩ := exists_unique_primary_associate (mem_primFirstQuad_iff.mp hu).2.2.2.1
    exact ⟨w, hwp, hassoc.symm⟩
  classical
  let f : GaussianInt → GaussianInt := fun u =>
    if hu : u ∈ primFirstQuad n then (hex_prim u hu).choose else 0
  refine Finset.card_bij (fun u _ => f u) ?_ ?_ ?_
  · intro u hu
    dsimp only [f]; simp only [hu, ↓reduceDIte]
    have hw := (hex_prim u hu).choose_spec
    set w := (hex_prim u hu).choose
    rcases mem_primFirstQuad_iff.mp hu with ⟨hu_pr, _, _, _, hu_n⟩
    rcases hw.2 with ⟨v, hv⟩
    have hv1 : (v : GaussianInt).norm = 1 := isUnit_gaussian_iff_norm_eq_one.mp v.isUnit
    have hw_n : w.norm = (n : ℤ) := by
      have h1 : w.norm * (v : GaussianInt).norm = u.norm := by rw [← Zsqrtd.norm_mul, hv]
      rw [hv1, mul_one, hu_n] at h1; exact h1
    have hw_ne0 : w ≠ 0 := ne_zero_of_norm_pos (by rw [hw_n]; omega)
    have hu_ne0 : u ≠ 0 := ne_zero_of_norm_pos (by rw [hu_n]; omega)
    have hw_pr : IsPrimitive w := by
      rw [isPrimitive_iff_not_nat_prime_dvd hw_ne0]
      intro q hq hqd
      exact (isPrimitive_iff_not_nat_prime_dvd hu_ne0).mp hu_pr q hq (dvd_trans hqd ⟨v, hv.symm⟩)
    exact mem_primPrimary_iff.mpr ⟨hw.1, hw_pr, hw_n⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    dsimp only [f] at heq; simp only [hu₁, hu₂, ↓reduceDIte] at heq
    have hw1 := (hex_prim u₁ hu₁).choose_spec
    have hw2 := (hex_prim u₂ hu₂).choose_spec
    have hassoc : Associated u₁ u₂ := (hw1.2.symm.trans (heq ▸ hw2.2))
    rcases hassoc with ⟨v, hv⟩
    rcases mem_primFirstQuad_iff.mp hu₁ with ⟨_, h1re, h1im, _, _⟩
    rcases mem_primFirstQuad_iff.mp hu₂ with ⟨_, h2re, h2im, _, _⟩
    rcases gaussian_unit_cases v with h | h | h | h
    · rw [h, mul_one] at hv; exact hv
    · rw [h] at hv
      have : u₂.re = -u₁.re := by rw [← hv, mul_neg_one]; simp
      omega
    · rw [h] at hv
      have : u₂.re = -u₁.im := by rw [← hv, gmul_re]; ring
      omega
    · rw [h] at hv
      have : u₂.im = -u₁.re := by rw [← hv, gmul_im]; ring
      omega
  · intro w hw
    rcases mem_primPrimary_iff.mp hw with ⟨hw_prim, hw_primit, hw_norm⟩
    have hre_ne0 : w.re ≠ 0 := by
      intro h0
      have him1 : w.im.natAbs = 1 := by
        have h1 : Int.gcd 0 w.im = 1 := h0 ▸ hw_primit
        simpa using h1
      rw [gnorm_eq, h0] at hw_norm
      have hsq : w.im ^ 2 = 1 := by
        have : w.im ^ 2 = (w.im.natAbs : ℤ) ^ 2 := by exact_mod_cast (Int.natAbs_sq w.im).symm
        rw [this, him1]; norm_num
      omega
    have him_ne0 : w.im ≠ 0 := by
      intro h0
      have hre1 : w.re.natAbs = 1 := by
        have h1 : Int.gcd w.re 0 = 1 := h0 ▸ hw_primit
        simpa using h1
      rw [gnorm_eq, h0] at hw_norm
      have hsq : w.re ^ 2 = 1 := by
        have : w.re ^ 2 = (w.re.natAbs : ℤ) ^ 2 := by exact_mod_cast (Int.natAbs_sq w.re).symm
        rw [this, hre1]; norm_num
      omega
    -- Rotate `w` by the unique unit into the first quadrant (`re ≥ 1, im ≥ 1`)
    have hex_rot : ∃ u : GaussianInt, Associated w u ∧ 1 ≤ u.re ∧ 1 ≤ u.im := by
      by_cases hr : 0 < w.re
      · by_cases hi : 0 < w.im
        · exact ⟨w, Associated.refl w, by omega, by omega⟩
        · refine ⟨w * ⟨0, 1⟩, ⟨⟨⟨0, 1⟩, ⟨0, -1⟩, by ext <;> simp, by ext <;> simp⟩, rfl⟩, ?_, ?_⟩
          · rw [gmul_re]; simp only [mul_zero, mul_one, zero_sub]; omega
          · rw [gmul_im]; simp only [mul_zero, mul_one, add_zero]; omega
      · by_cases hi : 0 < w.im
        · refine ⟨w * ⟨0, -1⟩, ⟨⟨⟨0, -1⟩, ⟨0, 1⟩, by ext <;> simp, by ext <;> simp⟩, rfl⟩, ?_, ?_⟩
          · rw [gmul_re]; simp only [mul_zero, mul_neg, mul_one, zero_sub, neg_neg]; omega
          · rw [gmul_im]; simp only [mul_zero, mul_neg, mul_one, add_zero]; omega
        · refine ⟨w * (-1), ⟨-1, rfl⟩, ?_, ?_⟩
          · rw [mul_neg_one]; simp; omega
          · rw [mul_neg_one]; simp; omega
    rcases hex_rot with ⟨u, hassoc, hure, huim⟩
    rcases hassoc with ⟨v, hv⟩
    have hv1 : (v : GaussianInt).norm = 1 := isUnit_gaussian_iff_norm_eq_one.mp v.isUnit
    have hu_norm : u.norm = (n : ℤ) := by rw [← hv, Zsqrtd.norm_mul, hw_norm, hv1, mul_one]
    have hu_ne0 : u ≠ 0 := ne_zero_of_norm_pos (by rw [hu_norm]; omega)
    have hw_ne0 : w ≠ 0 := ne_zero_of_norm_pos (by rw [hw_norm]; omega)
    have hu_pr : IsPrimitive u := by
      rw [isPrimitive_iff_not_nat_prime_dvd hu_ne0]
      intro q hq hqd
      have hqw : (q : GaussianInt) ∣ w := dvd_trans hqd ⟨(v⁻¹ : GaussianIntˣ), by rw [← hv, mul_assoc, Units.mul_inv, mul_one]⟩
      exact (isPrimitive_iff_not_nat_prime_dvd hw_ne0).mp hw_primit q hq hqw
    have hu_odd : Odd u.norm := by rw [hu_norm]; exact_mod_cast hodd
    have hu_mem : u ∈ primFirstQuad n := mem_primFirstQuad_iff.mpr ⟨hu_pr, hure, huim, hu_odd, hu_norm⟩
    refine ⟨u, hu_mem, ?_⟩
    dsimp only [f]; simp only [hu_mem, ↓reduceDIte]
    have hw' := (hex_prim u hu_mem).choose_spec
    exact eq_of_associated_primary hw'.1 hw_prim (hw'.2.trans ⟨v⁻¹, by rw [← hv, mul_assoc, Units.mul_inv, mul_one]⟩)

/-! ### Section 2: Exact Gaussian Lifting of `fiCompWeight` and Angular Split -/

/-- A pair `(w, z)` of Gaussian integers is a comparison pair if `w * z` is primitive,
lies in the first quadrant (`re ≥ 1, im ≥ 1`), and has odd norm. -/
def IsCompPair (w z : GaussianInt) : Prop :=
  IsPrimitive (w * z) ∧ 1 ≤ (w * z).re ∧ 1 ≤ (w * z).im ∧ Odd (w * z).norm

lemma isCompPair_of_isFIPair {w z : GaussianInt} (h : IsFIPair w z) : IsCompPair w z := by
  rcases h with ⟨hre1, ⟨b, hb1, him_eq, hcop⟩, hodd⟩
  refine ⟨?_, hre1, by rw [him_eq]; exact_mod_cast (by nlinarith : 1 ≤ b ^ 2), hodd⟩
  unfold IsPrimitive
  have h1 : (w * z).re.natAbs = (w * z).re.toNat := by omega
  have h2 : (w * z).im.natAbs = b ^ 2 := by rw [him_eq]; exact_mod_cast Int.natAbs_natCast (b ^ 2)
  rw [Int.gcd_def, h1, h2]
  exact hcop.pow_right 2

/-- Radial comparison inner sum matching `fiCompWeight` identically. -/
noncomputable def fiSmoothInnerSum (D₀ D₁ : ℕ) (α : ℕ → ℝ) (w : GaussianInt) : ℝ := by
  letI := Classical.propDecidable
  exact ∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z),
    α z.norm.toNat * (3 * fiIntegral / Real.pi) * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4)

/-- Angularly-matched local smooth inner sum with cutoff `δ_ang > 0`:
has local density `1 / (2 √(Im(w * z)))` matching `IsFIPair w z` pointwise at every angle! -/
noncomputable def fiLocalSmoothInnerSum (δ_ang : ℝ) (D₀ D₁ : ℕ) (α : ℕ → ℝ) (w : GaussianInt) : ℝ := by
  letI := Classical.propDecidable
  exact ∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z),
    if δ_ang * Real.sqrt ((w * z).norm : ℝ) ≤ ((w * z).im : ℝ)
    then α z.norm.toNat / (2 * Real.sqrt ((w * z).im : ℝ))
    else 0

/-- **Exact Gaussian-Factorization Lifting of `fiCompWeight`**:
for all `2 ≤ D₀`, `1 ≤ M₀`, and any `α, β : ℕ → ℝ`,
`∑_{d ∈ [D₀, D₁]} ∑_{m ∈ [M₀, M₁]} α(d) β(m) fiCompWeight(d * m)
  = ∑_{w ∈ gBoxPrimary M₀ M₁} β(w.norm.toNat) * fiSmoothInnerSum D₀ D₁ α w`. -/
theorem bilinear_fiCompWeight_eq_gaussian_sum
    {D₀ D₁ M₀ M₁ : ℕ} (hD₀ : 2 ≤ D₀) (hM₀ : 1 ≤ M₀) (α β : ℕ → ℝ) :
    (∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M₀ M₁,
        α d * β m * fiCompWeight (d * m)) =
      ∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat * fiSmoothInnerSum D₀ D₁ α w := by
  classical
  let LSet := ((Finset.Icc D₀ D₁) ×ˢ (Finset.Icc M₀ M₁)).sigma (fun dm => primFirstQuad (dm.1 * dm.2))
  let RSet := (gBoxPrimary M₀ M₁).sigma (fun w => (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z))
  have hLHS :
      (∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M₀ M₁, α d * β m * fiCompWeight (d * m)) =
      ∑ p ∈ LSet, α p.1.1 * β p.1.2 * (3 * fiIntegral / Real.pi) *
        ((p.1.1 * p.1.2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) := by
    dsimp only [LSet]
    rw [Finset.sum_sigma, Finset.sum_product]
    apply Finset.sum_congr rfl; intro d hd
    apply Finset.sum_congr rfl; intro m hm
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul]
    have hd2 : 2 ≤ d := le_trans hD₀ (Finset.mem_Icc.mp hd).1
    have hm1 : 1 ≤ m := le_trans hM₀ (Finset.mem_Icc.mp hm).1
    have hdm2 : 2 ≤ d * m := by nlinarith
    rw [fiCompWeight_of_pos (by omega)]
    by_cases hodd : Odd (d * m)
    · rw [card_primFirstQuad_eq_fiModelWeight hdm2 hodd]; ring
    · have hev : 2 ∣ d * m := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
      rw [fiModelWeight_eq_zero_of_even hev]
      have hemp : primFirstQuad (d * m) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
        rcases mem_primFirstQuad_iff.mp hu with ⟨_, _, _, hu_odd, hu_n⟩
        rw [hu_n] at hu_odd
        exact hodd (by exact_mod_cast hu_odd)
      rw [hemp, Finset.card_empty]; simp
  have hRHS :
      (∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat * fiSmoothInnerSum D₀ D₁ α w) =
      ∑ q ∈ RSet, α q.2.norm.toNat * β q.1.norm.toNat * (3 * fiIntegral / Real.pi) *
        (((q.2.norm.toNat * q.1.norm.toNat : ℕ) : ℝ)) ^ (-(1 : ℝ) / 4) := by
    dsimp only [RSet]
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl; intro w _
    unfold fiSmoothInnerSum
    rw [Finset.mul_sum]
    have hfilt : (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z) =
        @Finset.filter _ (fun z => IsCompPair w z) (fun z => Classical.propDecidable _) (gBoxAll D₀ D₁) := by
      ext z; simp
    rw [← hfilt]
    apply Finset.sum_congr rfl; intro z _
    have hnorm_eq : (((w * z).norm : ℤ) : ℝ) = ((z.norm.toNat * w.norm.toNat : ℕ) : ℝ) := by
      rw [Zsqrtd.norm_mul, Nat.cast_mul]
      have h1 : (w.norm.toNat : ℤ) = w.norm := Int.toNat_of_nonneg (gnorm_nonneg w)
      have h2 : (z.norm.toNat : ℤ) = z.norm := Int.toNat_of_nonneg (gnorm_nonneg z)
      have hZ : w.norm * z.norm = ((z.norm.toNat * w.norm.toNat : ℕ) : ℤ) := by
        push_cast; rw [h1, h2]; ring
      exact_mod_cast hZ
    rw [hnorm_eq]; ring
  rw [hLHS, hRHS]
  symm
  refine Finset.sum_bij (fun q _ => ⟨(q.2.norm.toNat, q.1.norm.toNat), q.1 * q.2⟩) ?_ ?_ ?_ ?_
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨hw, hz_f⟩
    rcases Finset.mem_filter.mp hz_f with ⟨hz, hpair⟩
    rcases mem_gBoxPrimary_iff.mp hw with ⟨_, _, _, hw_lo, hw_hi⟩
    rcases mem_gBoxAll_iff.mp hz with ⟨_, _, hz_lo, hz_hi⟩
    rcases hpair with ⟨hpr_wz, hre1, him1, hodd_wz⟩
    have hw_nn := gnorm_nonneg q.1
    have hz_nn := gnorm_nonneg q.2
    have hnorm_eq : (q.1 * q.2).norm = ((q.2.norm.toNat * q.1.norm.toNat : ℕ) : ℤ) := by
      rw [Zsqrtd.norm_mul]; push_cast
      rw [Int.toNat_of_nonneg hw_nn, Int.toNat_of_nonneg hz_nn]; ring
    have hq1_eq_Z : (q.1.norm.toNat : ℤ) = q.1.norm := Int.toNat_of_nonneg hw_nn
    have hq2_eq_Z : (q.2.norm.toNat : ℤ) = q.2.norm := Int.toNat_of_nonneg hz_nn
    refine Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ?_,
      mem_primFirstQuad_iff.mpr ⟨hpr_wz, hre1, him1, hodd_wz, hnorm_eq⟩⟩
    dsimp only
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    have hfst_eq : (q₁.2.norm.toNat, q₁.1.norm.toNat) = (q₂.2.norm.toNat, q₂.1.norm.toNat) :=
      congrArg Sigma.fst heq
    have hmul_eq : q₁.1 * q₁.2 = q₂.1 * q₂.2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have hw1_m := (Finset.mem_sigma.mp hq₁).1
    have hw2_m := (Finset.mem_sigma.mp hq₂).1
    have hpair1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq₁).2).2
    rcases mem_gBoxPrimary_iff.mp hw1_m with ⟨hw1p, _, _, hw1_lo, _⟩
    rcases mem_gBoxPrimary_iff.mp hw2_m with ⟨hw2p, _, _, _, _⟩
    have hw1_nn := gnorm_nonneg q₁.1
    have hw2_nn := gnorm_nonneg q₂.1
    have hm_eq : q₁.1.norm = q₂.1.norm := by
      have h1 : q₁.1.norm.toNat = q₂.1.norm.toNat := congrArg Prod.snd hfst_eq
      omega
    have hm1 : 1 ≤ q₁.1.norm.toNat := by omega
    obtain ⟨w, _, hw_uniq⟩ := exists_unique_primary_dvd_of_dvd_norm hpair1.1 hpair1.2.2.2 hm1
      (by rw [Zsqrtd.norm_mul, Int.toNat_of_nonneg hw1_nn]; exact dvd_mul_right _ _)
    have hw1_Z : (q₁.1.norm.toNat : ℤ) = q₁.1.norm := Int.toNat_of_nonneg hw1_nn
    have h1 : q₁.1 = w := hw_uniq q₁.1 ⟨hw1p, dvd_mul_right q₁.1 q₁.2, hw1_Z.symm⟩
    have h2 : q₂.1 = w := hw_uniq q₂.1 ⟨hw2p, hmul_eq ▸ dvd_mul_right q₂.1 q₂.2, by rw [← hm_eq, hw1_Z]⟩
    have hq1_eq : q₁.1 = q₂.1 := h1.trans h2.symm
    have hq1_ne0 : q₁.1 ≠ 0 := ne_zero_of_norm_pos (by omega)
    have hq2_eq : q₁.2 = q₂.2 := mul_left_cancel₀ hq1_ne0 (by rw [← hq1_eq] at hmul_eq; exact hmul_eq)
    cases q₁; cases q₂; simp only at hq1_eq hq2_eq; subst hq1_eq; subst hq2_eq; rfl
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hdm, hu⟩
    rcases Finset.mem_product.mp hdm with ⟨hdI, hmI⟩
    rcases Finset.mem_Icc.mp hdI with ⟨hd_lo, hd_hi⟩
    rcases Finset.mem_Icc.mp hmI with ⟨hm_lo, hm_hi⟩
    rcases mem_primFirstQuad_iff.mp hu with ⟨hu_pr, hure, huim, hu_odd, hu_n⟩
    have hm1 : 1 ≤ p.1.2 := le_trans hM₀ hm_lo
    obtain ⟨w, ⟨hw_prim, ⟨z, huz⟩, hw_n⟩, _⟩ := exists_unique_primary_dvd_of_dvd_norm hu_pr hu_odd hm1
      (by rw [hu_n]; exact Int.natCast_dvd_natCast.mpr (dvd_mul_left p.1.2 p.1.1))
    have hz_n : z.norm = (p.1.1 : ℤ) := by
      have h1 : w.norm * z.norm = ((p.1.1 * p.1.2 : ℕ) : ℤ) := by rw [← Zsqrtd.norm_mul, ← huz, hu_n]
      rw [hw_n] at h1; push_cast at h1
      have hp12_ne0 : (p.1.2 : ℤ) ≠ 0 := by exact_mod_cast (by omega : p.1.2 ≠ 0)
      exact mul_left_cancel₀ hp12_ne0 (by linarith)
    have hodd_prod : Odd w.norm ∧ Odd z.norm := Int.odd_mul.mp (by rw [← Zsqrtd.norm_mul, ← huz]; exact hu_odd)
    have hu_ne0 : p.2 ≠ 0 := ne_zero_of_norm_pos (by rw [hu_n]; exact_mod_cast Nat.mul_pos (by omega : 0 < p.1.1) hm1)
    have hw_ne0 : w ≠ 0 := ne_zero_of_norm_pos (by rw [hw_n]; omega)
    have hz_ne0 : z ≠ 0 := ne_zero_of_norm_pos (by rw [hz_n]; omega)
    have hw_pr : IsPrimitive w := by
      rw [isPrimitive_iff_not_nat_prime_dvd hw_ne0]
      intro q hq hqd; exact (isPrimitive_iff_not_nat_prime_dvd hu_ne0).mp hu_pr q hq (dvd_trans hqd ⟨z, huz⟩)
    have hz_pr : IsPrimitive z := by
      rw [isPrimitive_iff_not_nat_prime_dvd hz_ne0]
      intro q hq hqd; exact (isPrimitive_iff_not_nat_prime_dvd hu_ne0).mp hu_pr q hq (dvd_trans hqd ⟨w, by rw [mul_comm]; exact huz⟩)
    have hw_mem : w ∈ gBoxPrimary M₀ M₁ :=
      mem_gBoxPrimary_iff.mpr ⟨hw_prim, hw_pr, hodd_prod.1, by omega, by omega⟩
    have hz_mem : z ∈ gBoxAll D₀ D₁ :=
      mem_gBoxAll_iff.mpr ⟨hz_pr, hodd_prod.2, by omega, by omega⟩
    have hpair : IsCompPair w z := ⟨huz ▸ hu_pr, huz ▸ hure, huz ▸ huim, huz ▸ hu_odd⟩
    refine ⟨⟨w, z⟩, Finset.mem_sigma.mpr ⟨hw_mem, Finset.mem_filter.mpr ⟨hz_mem, hpair⟩⟩, ?_⟩
    have hd_eq : z.norm.toNat = p.1.1 := by omega
    have hm_eq : w.norm.toNat = p.1.2 := by omega
    cases p with | mk dm u =>
      cases dm with | mk d m =>
        dsimp only at hd_eq hm_eq huz ⊢
        subst hd_eq; subst hm_eq; subst huz; rfl
  · intro _ _; rfl

/-- **Master Bilinear Split into Angular Comparison + Cauchy-Schwarz Dispersion**:
for all `2 ≤ D₀`, `1 ≤ M₀`, `M₀ ≤ M₁`, `|β m| ≤ 1`, and any cutoff `δ_ang : ℝ`,
the bilinear difference `|∑ α(d) β(m) (fiOddRep(d m) - fiCompWeight(d m))|` is bounded by
the sum of the angular Fourier comparison term and the Cauchy-Schwarz dispersion term. -/
theorem bilinear_diff_split_angular_and_dispersion
    {D₀ D₁ M₀ M₁ : ℕ} (hD₀ : 2 ≤ D₀) (hM₀ : 1 ≤ M₀) (hM₀₁ : M₀ ≤ M₁)
    (δ_ang : ℝ) (α β : ℕ → ℝ) (hβ : ∀ m, |β m| ≤ 1) :
    |∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M₀ M₁,
        α d * β m * ((fiOddRep (d * m) : ℝ) - fiCompWeight (d * m))| ≤
      |∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
          (fiLocalSmoothInnerSum δ_ang D₀ D₁ α w - fiSmoothInnerSum D₀ D₁ α w)| +
      Real.sqrt (9 * (M₁ : ℝ) *
        ∑ w ∈ gBoxPrimary M₀ M₁,
          (fiOddInnerSum D₀ D₁ α w - fiLocalSmoothInnerSum δ_ang D₀ D₁ α w) ^ 2) := by
  have hsub :
      (∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M₀ M₁,
          α d * β m * ((fiOddRep (d * m) : ℝ) - fiCompWeight (d * m))) =
      (∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
          (fiOddInnerSum D₀ D₁ α w - fiLocalSmoothInnerSum δ_ang D₀ D₁ α w)) +
      (∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
          (fiLocalSmoothInnerSum δ_ang D₀ D₁ α w - fiSmoothInnerSum D₀ D₁ α w)) := by
    have h1 :
        (∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M₀ M₁,
            α d * β m * ((fiOddRep (d * m) : ℝ) - fiCompWeight (d * m))) =
        (∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M₀ M₁, α d * β m * (fiOddRep (d * m) : ℝ)) -
        (∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M₀ M₁, α d * β m * fiCompWeight (d * m)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [h1, bilinear_fiOddRep_eq_gaussian_sum (by omega) hM₀ α β,
        bilinear_fiCompWeight_eq_gaussian_sum hD₀ hM₀ α β, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro w _; ring
  rw [hsub]
  have htri := abs_add_le
    (∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
        (fiOddInnerSum D₀ D₁ α w - fiLocalSmoothInnerSum δ_ang D₀ D₁ α w))
    (∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
        (fiLocalSmoothInnerSum δ_ang D₀ D₁ α w - fiSmoothInnerSum D₀ D₁ α w))
  have hcs := cauchy_dispersion_le (D₀ := D₀) (D₁ := D₁) (M₀ := M₀) (M₁ := M₁)
    (le_trans hM₀ hM₀₁) α β (fiLocalSmoothInnerSum δ_ang D₀ D₁ α) (fun m _ => hβ m)
  have hcs_sqrt :
      |∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
          (fiOddInnerSum D₀ D₁ α w - fiLocalSmoothInnerSum δ_ang D₀ D₁ α w)| ≤
        Real.sqrt (9 * (M₁ : ℝ) *
          ∑ w ∈ gBoxPrimary M₀ M₁,
            (fiOddInnerSum D₀ D₁ α w - fiLocalSmoothInnerSum δ_ang D₀ D₁ α w) ^ 2) := by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    exact Real.sqrt_le_sqrt hcs
  linarith

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.Basic
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIElementary
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeISmallD

open scoped BigOperators Classical
open Finset Filter Topology GaussianChen ArithmeticFunction

namespace FouvryIwaniec1997

noncomputable section

/-! ### Part 1: Exact Pair-Congruence Bijection and Euler Totient Factorization -/

lemma gmul_re (w z : GaussianInt) : (w * z).re = w.re * z.re - w.im * z.im := by
  change w.re * z.re + (-1) * w.im * z.im = w.re * z.re - w.im * z.im; ring

lemma gmul_im (w z : GaussianInt) : (w * z).im = w.re * z.im + w.im * z.re := by
  rcases w with ⟨a, b⟩; rcases z with ⟨u, v⟩; simp

private lemma pemod_two_zero_iff (a : ℤ) : a % 2 = 0 ↔ (a : ZMod 2) = 0 := by
  rw [← Int.dvd_iff_emod_eq_zero, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma pemod_two_one_iff (a : ℤ) : a % 2 = 1 ↔ (a : ZMod 2) = 1 := by
  have h1 : a % 2 = 1 ↔ ((2 : ℕ) : ℤ) ∣ a - 1 := by rw [Int.dvd_iff_emod_eq_zero]; omega
  rw [h1, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero

/-- Exact rational-singular-series factor `C_pair Δ = ∏_{p ∣ Δ, p odd prime} p / (p - 1)`. -/
def pairSingSeries (Δ : ℕ) : ℝ :=
  ∏ p ∈ Δ.primeFactors.filter (fun p => p % 2 = 1), (p : ℝ) / ((p : ℝ) - 1)

/-- Local density `ω_2(d; Δ) = ∏_{p ∣ d} (if p ∣ Δ then 2/p else 2/(p-1))` for good moduli `d`. -/
def omegaPair (Δ d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, if p ∣ Δ then 2 / (p : ℝ) else 2 / ((p : ℝ) - 1)

/-- Exact identity `(Δ : ℝ) / φ(2 Δ) = pairSingSeries Δ` for every positive even `Δ`. -/
lemma nat_div_totient_two_mul {Δ : ℕ} (hΔ : 1 ≤ Δ) (heven : Δ % 2 = 0) :
    (Δ : ℝ) / ((2 * Δ).totient : ℝ) = pairSingSeries Δ := by
  have h2dvd : 2 ∣ Δ := Nat.dvd_of_mod_eq_zero heven
  have hpf2 : (2 * Δ).primeFactors = Δ.primeFactors := by
    rw [Nat.primeFactors_mul (by norm_num) (by omega)]
    ext p; simp only [Finset.mem_union, Nat.mem_primeFactors]
    constructor
    · rintro (⟨hp, hp2, _⟩ | h)
      · have hp_eq : p = 2 := (Nat.dvd_prime Nat.prime_two).1 hp2 |>.resolve_left hp.ne_one
        subst hp_eq; exact ⟨Nat.prime_two, h2dvd, by omega⟩
      · exact h
    · intro h; right; exact h
  have htotQ : ((2 * Δ).totient : ℚ) = ((2 * Δ : ℕ) : ℚ) * ∏ p ∈ (2 * Δ).primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors (2 * Δ)
  have htotR : ((2 * Δ).totient : ℝ) = 2 * ((Δ : ℝ) * ∏ p ∈ Δ.primeFactors, (1 - (p : ℝ)⁻¹)) := by
    have := congrArg (Rat.cast (K := ℝ)) htotQ
    rw [hpf2] at this
    simpa [Rat.cast_prod, mul_assoc] using this
  have h2mem : 2 ∈ Δ.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two, h2dvd, by omega⟩
  have hprod_split : ∏ p ∈ Δ.primeFactors, (1 - (p : ℝ)⁻¹) =
      (1 / 2 : ℝ) * ∏ p ∈ Δ.primeFactors.filter (fun p => p % 2 = 1), (1 - (p : ℝ)⁻¹) := by
    rw [← Finset.mul_prod_erase _ _ h2mem]
    have h12 : (1 : ℝ) - ((2 : ℕ) : ℝ)⁻¹ = 1 / 2 := by norm_num
    rw [h12]; congr 1
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p; simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp2, hp, hpd, hne⟩
      refine ⟨⟨hp, hpd, hne⟩, ?_⟩
      rcases hp.eq_two_or_odd with rfl | hodd
      · exact absurd rfl hp2
      · exact hodd
    · rintro ⟨⟨hp, hpd, hne⟩, hodd⟩
      exact ⟨by omega, hp, hpd, hne⟩
  rw [htotR, hprod_split]
  have hΔpos : (Δ : ℝ) ≠ 0 := by exact_mod_cast (by omega : Δ ≠ 0)
  have hprod_ne : ∏ p ∈ Δ.primeFactors.filter (fun p => p % 2 = 1), (1 - (p : ℝ)⁻¹) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have hinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hprod_inv : (∏ p ∈ Δ.primeFactors.filter (fun p => p % 2 = 1), (1 - (p : ℝ)⁻¹))⁻¹ = pairSingSeries Δ := by
    unfold pairSingSeries
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith)]
  calc (Δ : ℝ) / (2 * ((Δ : ℝ) * ((1 / 2 : ℝ) * ∏ p ∈ Δ.primeFactors.filter (fun p => p % 2 = 1), (1 - (p : ℝ)⁻¹))))
      = (∏ p ∈ Δ.primeFactors.filter (fun p => p % 2 = 1), (1 - (p : ℝ)⁻¹))⁻¹ := by
        field_simp [hΔpos, hprod_ne]
    _ = pairSingSeries Δ := hprod_inv

/-- Exact totient ratio `(rhoSqNegOne d : ℝ) * φ(2 Δ) / φ(2 Δ d) = omegaPair Δ d` for good `d` and even `Δ ≥ 1`. -/
lemma totient_two_mul_mul_good {Δ d : ℕ} (hΔ : 1 ≤ Δ) (hd : IsGoodModulus d) :
    (rhoSqNegOne d : ℝ) * ((2 * Δ).totient : ℝ) / ((2 * Δ * d).totient : ℝ) = omegaPair Δ d := by
  have hd1 : 1 ≤ d := hd.1
  have hdsf : Squarefree d := hd.2.1
  have hd_odd : d % 2 = 1 := isGoodModulus_odd hd
  have h2Δ_pos : 0 < 2 * Δ := by omega
  -- Induction on squarefree good modulus d: peel off one prime p ∣ d!
  -- Actually direct primeFactors formula for (2*Δ*d).totient / (2*Δ).totient!
  have htot1 : ((2 * Δ).totient : ℝ) = ((2 * Δ : ℕ) : ℝ) * ∏ p ∈ (2 * Δ).primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := congrArg (Rat.cast (K := ℝ)) (Nat.totient_eq_mul_prod_factors (2 * Δ))
    simpa [Rat.cast_prod] using this
  have htot2 : ((2 * Δ * d).totient : ℝ) = ((2 * Δ * d : ℕ) : ℝ) * ∏ p ∈ (2 * Δ * d).primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := congrArg (Rat.cast (K := ℝ)) (Nat.totient_eq_mul_prod_factors (2 * Δ * d))
    simpa [Rat.cast_prod] using this
  have hpf_union : (2 * Δ * d).primeFactors = (2 * Δ).primeFactors ∪ d.primeFactors :=
    Nat.primeFactors_mul (by omega) (by omega)
  have hd_eq_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast (Nat.prod_primeFactors_of_squarefree hdsf).symm
  have hrho_eq : (rhoSqNegOne d : ℝ) = ∏ _p ∈ d.primeFactors, (2 : ℝ) := by
    rw [rhoSqNegOne_eq_two_pow hd, Finset.prod_const]; simp
  have hsdiff : (2 * Δ).primeFactors ∪ d.primeFactors =
      (2 * Δ).primeFactors ∪ (d.primeFactors.filter (fun p => ¬ p ∣ Δ)) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro (h | ⟨hp, hpd, _⟩)
      · left; exact h
      · by_cases hpΔ : p ∣ Δ
        · left; exact ⟨hp, dvd_mul_of_dvd_right hpΔ 2, by omega⟩
        · right; exact ⟨⟨hp, hpd, by omega⟩, hpΔ⟩
    · rintro (h | ⟨h, _⟩)
      · left; exact h
      · right; exact h
  have hdisj : Disjoint (2 * Δ).primeFactors (d.primeFactors.filter (fun p => ¬ p ∣ Δ)) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    rcases Nat.mem_primeFactors.1 hp1 with ⟨hp, hp2Δ, _⟩
    rcases Finset.mem_filter.1 hp2 with ⟨hpd, hndvd⟩
    have hp_ne2 : p ≠ 2 := by
      intro h2; subst h2
      have : 2 ∣ d := Nat.dvd_of_mem_primeFactors hpd; omega
    have : p ∣ Δ := (hp.dvd_mul.1 hp2Δ).resolve_left fun h =>
      hp_ne2 (((Nat.dvd_prime Nat.prime_two).1 h).resolve_left hp.ne_one)
    exact hndvd this
  have hprod_tot : ((2 * Δ * d).totient : ℝ) =
      ((2 * Δ).totient : ℝ) * ∏ p ∈ d.primeFactors, (if p ∣ Δ then (p : ℝ) else (p : ℝ) - 1) := by
    rw [htot2, htot1, hpf_union, hsdiff, Finset.prod_union hdisj, Nat.cast_mul, hd_eq_prod]
    have hsplit_d : ∏ p ∈ d.primeFactors, (if p ∣ Δ then (p : ℝ) else (p : ℝ) - 1) =
        (∏ p ∈ d.primeFactors, (p : ℝ)) * ∏ p ∈ d.primeFactors.filter (fun p => ¬ p ∣ Δ), (1 - (p : ℝ)⁻¹) := by
      have hrew : (∏ p ∈ d.primeFactors.filter (fun p => ¬ p ∣ Δ), (1 - (p : ℝ)⁻¹)) =
          ∏ p ∈ d.primeFactors, (if p ∣ Δ then (1 : ℝ) else 1 - (p : ℝ)⁻¹) := by
        rw [Finset.prod_filter]
        refine Finset.prod_congr rfl fun p _ => by split_ifs <;> rfl
      rw [hrew, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpr.ne_zero
      split_ifs
      · rw [mul_one]
      · field_simp [hp0]
    rw [hsplit_d]; ring
  rw [hprod_tot, hrho_eq]
  have hphi2Δ_ne : ((2 * Δ).totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 h2Δ_pos).ne'
  have hprod_ne : ∏ p ∈ d.primeFactors, (if p ∣ Δ then (p : ℝ) else (p : ℝ) - 1) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    split_ifs <;> linarith
  unfold omegaPair
  rw [mul_comm (∏ _p ∈ d.primeFactors, (2 : ℝ)), mul_div_mul_left _ _ hphi2Δ_ne, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p _ => by split_ifs <;> rfl

/-- **Exact Pair-Congruence Bijection**:
For two odd-even Gaussian primes `z_1, z_2` of prime norms `≥ 5` with `Δ = u_1 v_2 - v_1 u_2 ≠ 0`,
a good modulus `d` coprime to `N(z_1), N(z_2)`, and `t^2 + 1 ≡ 0 (mod d)`,
there exists a unit `c` coprime to `q = 2 * |Δ| * d` such that `w ∈ oddEvenBall M` with `w.im ≡ t w.re (mod d)`
bijects onto `(l_1, l_2) ∈ ℤ × ℤ` satisfying the ellipse inequality, `l_1` odd, and `l_2 ≡ c * l_1 (mod q)`! -/
theorem pair_congruence_bijection (M d t : ℕ) (z1 z2 : GaussianInt)
    (hd : IsGoodModulus d) (ht : t < d) (htsq : (t ^ 2 + 1) % d = 0)
    (hz1_pr : Nat.Prime (gnorm z1)) (hz1_oe : (2 : GaussianInt) ∣ z1 - 1) (hz1_5 : 5 ≤ gnorm z1)
    (hz2_pr : Nat.Prime (gnorm z2)) (hz2_oe : (2 : GaussianInt) ∣ z2 - 1) (hz2_5 : 5 ≤ gnorm z2)
    (hcop1 : Nat.Coprime d (gnorm z1)) (hcop2 : Nat.Coprime d (gnorm z2))
    (hΔ_ne : z1.re * z2.im - z1.im * z2.re ≠ 0) :
    let Δ : ℤ := z1.re * z2.im - z1.im * z2.re
    let q : ℕ := 2 * Δ.natAbs * d
    ∃ c : ℕ, Nat.Coprime c q ∧ ∀ l1 l2 : ℤ,
      (∃ w ∈ (oddEvenBall M).filter (fun w => (w.im - (t : ℤ) * w.re) % (d : ℤ) = 0),
        (w * z1).re = l1 ∧ (w * z2).re = l2) ↔
      ((z2.im * l1 - z1.im * l2) ^ 2 + (z2.re * l1 - z1.re * l2) ^ 2 ≤ (M : ℤ) * Δ ^ 2 ∧
        l1 % 2 = 1 ∧ l2 % (q : ℤ) = ((c : ℤ) * l1) % (q : ℤ)) := by
  dsimp only
  set u1 : ℤ := z1.re; set v1 : ℤ := z1.im
  set u2 : ℤ := z2.re; set v2 : ℤ := z2.im
  set Δ : ℤ := u1 * v2 - v1 * u2
  set q : ℕ := 2 * Δ.natAbs * d
  have hd1 : 1 ≤ d := hd.1
  have hd_odd : d % 2 = 1 := isGoodModulus_odd hd
  have h1par := (two_dvd_sub_one_iff z1).1 hz1_oe
  have h2par := (two_dvd_sub_one_iff z2).1 hz2_oe
  have hΔ_even : Δ % 2 = 0 := by
    rw [pemod_two_zero_iff]; dsimp only [Δ]; push_cast
    rw [(pemod_two_one_iff u1).1 h1par.1, (pemod_two_zero_iff v1).1 h1par.2,
      (pemod_two_one_iff u2).1 h2par.1, (pemod_two_zero_iff v2).1 h2par.2]; decide
  have hΔ_pos : 0 < Δ.natAbs := Int.natAbs_pos.2 hΔ_ne
  have hq_pos : 0 < q := by positivity
  -- Helper: gcd(u_j, v_j) = 1 because u_j^2 + v_j^2 = gnorm z_j is prime!
  have hcop_uv : ∀ z : GaussianInt, Nat.Prime (gnorm z) → Nat.Coprime z.re.natAbs z.im.natAbs := by
    intro z hpr
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd z.re.natAbs z.im.natAbs
    have hg1 : g ∣ z.re.natAbs := Nat.gcd_dvd_left _ _
    have hg2 : g ∣ z.im.natAbs := Nat.gcd_dvd_right _ _
    have hgn : z.re.natAbs ^ 2 + z.im.natAbs ^ 2 = gnorm z := by
      have : (z.re.natAbs : ℤ) ^ 2 + (z.im.natAbs : ℤ) ^ 2 = (gnorm z : ℤ) := by
        rw [Int.natAbs_sq, Int.natAbs_sq, gnorm_eq_int]
      exact_mod_cast this
    have hgsq : g ^ 2 ∣ gnorm z := by
      rw [← hgn]; exact dvd_add (pow_dvd_pow_of_dvd hg1 2) (pow_dvd_pow_of_dvd hg2 2)
    by_contra hne
    have hg_gt1 : 1 < g := by
      have hg0 : g ≠ 0 := fun h => by
        rw [h, zero_pow (by norm_num), zero_dvd_iff] at hgsq
        exact hpr.ne_zero hgsq
      omega
    rcases (Nat.dvd_prime hpr).1 (dvd_trans (dvd_pow_self g (by norm_num)) hgsq) with h1 | h2
    · omega
    · have hle := Nat.le_of_dvd hpr.pos hgsq
      rw [h2] at hle; nlinarith [hpr.two_le]
  have hcop_1 : IsCoprime u1 v1 := Int.isCoprime_iff_gcd_eq_one.2 (hcop_uv z1 hz1_pr)
  have hcop_2 : IsCoprime u2 v2 := Int.isCoprime_iff_gcd_eq_one.2 (hcop_uv z2 hz2_pr)
  -- Bezout: x * u1 - y * v1 = 1!
  obtain ⟨x, y', hxy'⟩ := hcop_1
  set y : ℤ := -y'
  have hxy : x * u1 - y * v1 = 1 := by dsimp only [y]; linarith
  have hx_odd : x % 2 = 1 := by
    rw [pemod_two_one_iff]
    have h := congrArg (Int.cast (R := ZMod 2)) hxy
    push_cast at h
    rw [(pemod_two_one_iff u1).1 h1par.1, (pemod_two_zero_iff v1).1 h1par.2] at h
    simpa using h
  -- Define lam1 := (x * u2 - y * v2) - y * Δ!
  set lam1 : ℤ := (x * u2 - y * v2) - y * Δ
  have hlam1_odd : lam1 % 2 = 1 := by
    rw [pemod_two_one_iff]; dsimp only [lam1]; push_cast
    rw [(pemod_two_one_iff x).1 hx_odd, (pemod_two_one_iff u2).1 h2par.1,
      (pemod_two_zero_iff v2).1 h2par.2, (pemod_two_zero_iff Δ).1 hΔ_even]; ring
  have hu_id : u2 - u1 * lam1 = (y * (u1 + 1)) * Δ := by
    dsimp only [lam1, Δ]; linear_combination -u2 * hxy
  have hv_id : v2 - v1 * lam1 = (x + y * v1) * Δ := by
    dsimp only [lam1, Δ]; linear_combination -v2 * hxy
  haveI : NeZero d := ⟨by omega⟩
  have huv_unit : ∀ z : GaussianInt, Nat.Coprime d (gnorm z) →
      IsUnit ((z.re : ZMod d) - (t : ZMod d) * (z.im : ZMod d)) := by
    intro z hcop
    have hprod : ((z.re : ZMod d) - (t : ZMod d) * (z.im : ZMod d)) *
        ((z.re : ZMod d) + (t : ZMod d) * (z.im : ZMod d)) = (gnorm z : ZMod d) := by
      have ht2 : (t : ZMod d) ^ 2 + 1 = 0 := by
        rw [← Nat.cast_one, ← Nat.cast_pow, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
        exact Nat.dvd_of_mod_eq_zero htsq
      have hNc : (gnorm z : ZMod d) = (z.re : ZMod d) ^ 2 + (z.im : ZMod d) ^ 2 := by
        have := congrArg (Int.cast (R := ZMod d)) (gnorm_eq_int z); simpa using this
      rw [hNc]; linear_combination -(z.im : ZMod d) ^ 2 * ht2
    exact isUnit_of_mul_isUnit_left (hprod.symm ▸ (ZMod.isUnit_iff_coprime (gnorm z) d).2 hcop.symm)
  have hu1_unit : IsUnit ((u1 : ZMod d) - (t : ZMod d) * (v1 : ZMod d)) := huv_unit z1 hcop1
  have hu2_unit : IsUnit ((u2 : ZMod d) - (t : ZMod d) * (v2 : ZMod d)) := huv_unit z2 hcop2
  have h2_unit : IsUnit (2 : ZMod d) := (ZMod.isUnit_iff_coprime 2 d).2
    (Nat.Coprime.symm (Nat.coprime_two_right.2 (Nat.odd_iff.2 hd_odd)))
  set K : ℤ := y * (u1 + 1) - (t : ℤ) * (x + y * v1)
  have hK_id : (u2 - (t : ℤ) * v2) - (u1 - (t : ℤ) * v1) * lam1 = K * Δ := by
    dsimp only [K]; linear_combination hu_id - (t : ℤ) * hv_id
  have h2u1_unit : IsUnit ((2 : ZMod d) * ((u1 : ZMod d) - (t : ZMod d) * (v1 : ZMod d))) :=
    h2_unit.mul hu1_unit
  have h2u1_inv : ((2 : ZMod d) * ((u1 : ZMod d) - (t : ZMod d) * (v1 : ZMod d))) *
      (↑(h2u1_unit.unit⁻¹) : ZMod d) = 1 := by
    have h1 : (h2u1_unit.unit : ZMod d) * (↑(h2u1_unit.unit⁻¹) : ZMod d) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rwa [h2u1_unit.unit_spec] at h1
  let μZ : ZMod d := (K : ZMod d) * (↑(h2u1_unit.unit⁻¹) : ZMod d)
  set μ : ℤ := (μZ.val : ℤ)
  have hμ_mod : (2 : ZMod d) * ((u1 : ZMod d) - (t : ZMod d) * (v1 : ZMod d)) * (μ : ZMod d) = (K : ZMod d) := by
    dsimp only [μ]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]; dsimp only [μZ]
    calc (2 : ZMod d) * ((u1 : ZMod d) - (t : ZMod d) * (v1 : ZMod d)) * ((K : ZMod d) * (↑(h2u1_unit.unit⁻¹) : ZMod d))
        = (K : ZMod d) * (((2 : ZMod d) * ((u1 : ZMod d) - (t : ZMod d) * (v1 : ZMod d))) * (↑(h2u1_unit.unit⁻¹) : ZMod d)) := by ring
      _ = (K : ZMod d) * 1 := by rw [h2u1_inv]
      _ = (K : ZMod d) := mul_one _
  set lamd : ℤ := lam1 + 2 * Δ * μ
  -- Pick natural representative c = (lamd % q).toNat ∈ [0, q)
  set c : ℕ := (lamd % (q : ℤ)).toNat
  have hc_cast : (c : ℤ) = lamd % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg lamd (by omega))
  -- Prove Nat.Coprime c q (coprime to 2, |Δ|, and d)!
  have hcop_c : Nat.Coprime c q := by
    have hcop_lamd : IsCoprime lamd (q : ℤ) := by
      -- Coprime to 2: lamd ≡ lam1 ≡ 1 (mod 2)
      have hc2 : IsCoprime lamd (2 : ℤ) := by
        have hodd : lamd % 2 = 1 := by
          rw [pemod_two_one_iff]; dsimp only [lamd]; push_cast
          rw [(pemod_two_one_iff lam1).1 hlam1_odd, (pemod_two_zero_iff Δ).1 hΔ_even]; ring
        have hodd_nat : lamd.natAbs % 2 = 1 := by
          rcases Int.natAbs_eq lamd with h | h <;> omega
        rw [Int.isCoprime_iff_gcd_eq_one]
        change Nat.gcd lamd.natAbs 2 = 1
        exact Nat.coprime_two_right.2 (Nat.odd_iff.2 hodd_nat)
      -- Coprime to Δ
      have hcΔ : IsCoprime lamd Δ := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        change Nat.gcd lamd.natAbs Δ.natAbs = 1
        by_contra hne
        obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
        have hplamd : (p : ℤ) ∣ lamd := Int.natCast_dvd.2 (hpg.trans (Nat.gcd_dvd_left _ _))
        have hpΔ : (p : ℤ) ∣ Δ := Int.natCast_dvd.2 (hpg.trans (Nat.gcd_dvd_right _ _))
        have hplam1 : (p : ℤ) ∣ lam1 := by
          have : lam1 = lamd - 2 * Δ * μ := by dsimp only [lamd]; ring
          rw [this]; exact dvd_sub hplamd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpΔ 2) μ)
        have hpu2 : (p : ℤ) ∣ u2 := by
          have : u2 = u1 * lam1 + (y * (u1 + 1)) * Δ := by linarith [hu_id]
          rw [this]; exact dvd_add (dvd_mul_of_dvd_right hplam1 u1) (dvd_mul_of_dvd_right hpΔ _)
        have hpv2 : (p : ℤ) ∣ v2 := by
          have : v2 = v1 * lam1 + (x + y * v1) * Δ := by linarith [hv_id]
          rw [this]; exact dvd_add (dvd_mul_of_dvd_right hplam1 v1) (dvd_mul_of_dvd_right hpΔ _)
        have h1 : p ∣ u2.natAbs := Int.natCast_dvd.1 hpu2
        have h2 : p ∣ v2.natAbs := Int.natCast_dvd.1 hpv2
        exact hp.not_dvd_one ((hcop_uv z2 hz2_pr) ▸ Nat.dvd_gcd h1 h2)
      -- Coprime to d: (u1 - t*v1) * lamd ≡ u2 - t*v2 (mod d), which is a unit mod d!
      have hcd : IsCoprime lamd (d : ℤ) := by
        have hmulZ : ((u1 : ZMod d) - (t : ZMod d) * (v1 : ZMod d)) * (lamd : ZMod d) =
            (u2 : ZMod d) - (t : ZMod d) * (v2 : ZMod d) := by
          have hKZ : ((u2 : ZMod d) - (t : ZMod d) * (v2 : ZMod d)) -
              ((u1 : ZMod d) - (t : ZMod d) * (v1 : ZMod d)) * (lam1 : ZMod d) = (K : ZMod d) * (Δ : ZMod d) := by
            have := congrArg (Int.cast (R := ZMod d)) hK_id; simpa using this
          dsimp only [lamd]; push_cast
          linear_combination -hKZ + (Δ : ZMod d) * hμ_mod
        have hlamd_unit : IsUnit (lamd : ZMod d) := isUnit_of_mul_isUnit_right (hmulZ.symm ▸ hu2_unit)
        have hnat_u : IsUnit ((lamd % (d : ℤ)).toNat : ZMod d) := by
          have heq : (((lamd % (d : ℤ)).toNat : ℕ) : ZMod d) = (lamd : ZMod d) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg lamd (by omega))]
            exact ZMod.intCast_mod lamd d
          rwa [heq]
        have hcop_mod : Nat.Coprime (lamd % (d : ℤ)).toNat d := (ZMod.isUnit_iff_coprime _ d).1 hnat_u
        have hcop_Z : IsCoprime (lamd % (d : ℤ)) (d : ℤ) := by
          rw [Int.isCoprime_iff_gcd_eq_one]
          have hnat : (lamd % (d : ℤ)).natAbs = (lamd % (d : ℤ)).toNat := by
            have := Int.emod_nonneg lamd (by omega : (d : ℤ) ≠ 0); omega
          change Nat.gcd (lamd % (d : ℤ)).natAbs (d : ℤ).natAbs = 1
          rw [hnat, Int.natAbs_natCast]; exact hcop_mod
        have hdiv : lamd = lamd % (d : ℤ) + (lamd / (d : ℤ)) * (d : ℤ) := by
          linarith [Int.emod_add_mul_ediv lamd d]
        rw [hdiv]; exact hcop_Z.add_mul_right_left _
      have hcΔ_nat : IsCoprime lamd (Δ.natAbs : ℤ) := by
        rcases Int.natAbs_eq Δ with h | h
        · exact h ▸ hcΔ
        · have : (Δ.natAbs : ℤ) = -Δ := by omega
          rw [this]; exact hcΔ.neg_right
      have hq_cast : (q : ℤ) = 2 * (Δ.natAbs : ℤ) * (d : ℤ) := by dsimp only [q]; push_cast; ring
      rw [hq_cast]
      exact (hc2.mul_right hcΔ_nat).mul_right hcd
    have hcop_mod : IsCoprime (c : ℤ) (q : ℤ) := by
      rw [hc_cast]
      have hdiv : lamd % (q : ℤ) = lamd + (-(lamd / (q : ℤ))) * (q : ℤ) := by
        linarith [Int.emod_add_mul_ediv lamd q]
      rw [hdiv]; exact hcop_lamd.add_mul_right_left _
    simpa using Int.isCoprime_iff_gcd_eq_one.1 hcop_mod
  refine ⟨c, hcop_c, fun l1 l2 => ?_⟩
  have hmod_c : ((c : ℤ) * l1) % (q : ℤ) = (lamd * l1) % (q : ℤ) := by
    rw [hc_cast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  rw [hmod_c]
  constructor
  · rintro ⟨w, hw, hl1, hl2⟩
    rcases Finset.mem_filter.1 hw with ⟨hwB, hwt⟩
    rcases Finset.mem_filter.1 hwB with ⟨hwBall, hwoe⟩
    have hwn : gnorm w ≤ M := mem_gBall.1 hwBall
    have hwpar := (two_dvd_sub_one_iff w).1 hwoe
    set a : ℤ := w.re; set b : ℤ := w.im
    have heq1 : a * u1 - b * v1 = l1 := by rw [← hl1, gmul_re]
    have heq2 : a * u2 - b * v2 = l2 := by rw [← hl2, gmul_re]
    have hΔa : v2 * l1 - v1 * l2 = Δ * a := by rw [← heq1, ← heq2]; dsimp only [Δ]; ring
    have hΔb : u2 * l1 - u1 * l2 = Δ * b := by rw [← heq1, ← heq2]; dsimp only [Δ]; ring
    have hell : (v2 * l1 - v1 * l2) ^ 2 + (u2 * l1 - u1 * l2) ^ 2 ≤ (M : ℤ) * Δ ^ 2 := by
      rw [hΔa, hΔb]
      have h1 : (Δ * a) ^ 2 + (Δ * b) ^ 2 = (gnorm w : ℤ) * Δ ^ 2 := by
        rw [gnorm_eq_int w]; dsimp only [a, b]; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hwn) (sq_nonneg Δ)
    have hl1_odd : l1 % 2 = 1 := by
      rw [← heq1, pemod_two_one_iff]; push_cast
      rw [(pemod_two_one_iff a).1 hwpar.1, (pemod_two_zero_iff b).1 hwpar.2,
        (pemod_two_one_iff u1).1 h1par.1, (pemod_two_zero_iff v1).1 h1par.2]; decide
    set r : ℤ := x * (y * (u1 + 1) * l1 - b) - y * ((x + y * v1) * l1 - a)
    have hdiff1 : l2 - lam1 * l1 = Δ * r := by
      have hU : u1 * (l2 - lam1 * l1) = Δ * (y * (u1 + 1) * l1 - b) := by
        linear_combination -hΔb + l1 * hu_id
      have hV : v1 * (l2 - lam1 * l1) = Δ * ((x + y * v1) * l1 - a) := by
        linear_combination -hΔa + l1 * hv_id
      dsimp only [r]
      linear_combination x * hU - y * hV - (l2 - lam1 * l1) * hxy
    have hr_even : r % 2 = 0 := by
      rw [pemod_two_zero_iff]; dsimp only [r]; push_cast
      rw [(pemod_two_one_iff a).1 hwpar.1, (pemod_two_zero_iff b).1 hwpar.2,
        (pemod_two_one_iff u1).1 h1par.1, (pemod_two_zero_iff v1).1 h1par.2,
        (pemod_two_one_iff x).1 hx_odd, (pemod_two_one_iff l1).1 hl1_odd]
      have h20 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h20]; ring
    set m : ℤ := r / 2
    have hm_eq : r = 2 * m := by omega
    have hdiff2 : l2 - lam1 * l1 = 2 * Δ * m := by rw [hdiff1, hm_eq]; ring
    have hm_mod : (d : ℤ) ∣ m - μ * l1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      have hbd_eq : b - (t : ℤ) * a = K * l1 - 2 * (u1 - (t : ℤ) * v1) * m := by
        have h1 : Δ * (b - (t : ℤ) * a) = Δ * (K * l1 - 2 * (u1 - (t : ℤ) * v1) * m) := by
          calc Δ * (b - (t : ℤ) * a) = (u2 * l1 - u1 * l2) - (t : ℤ) * (v2 * l1 - v1 * l2) := by
                rw [hΔa, hΔb]; ring
            _ = ((u2 - (t : ℤ) * v2) - (u1 - (t : ℤ) * v1) * lam1) * l1 -
                (u1 - (t : ℤ) * v1) * (l2 - lam1 * l1) := by ring
            _ = (K * Δ) * l1 - (u1 - (t : ℤ) * v1) * (2 * Δ * m) := by rw [hK_id, hdiff2]
            _ = Δ * (K * l1 - 2 * (u1 - (t : ℤ) * v1) * m) := by ring
        exact Int.eq_of_mul_eq_mul_left hΔ_ne h1
      have hba0 : ((b - (t : ℤ) * a : ℤ) : ZMod d) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.dvd_of_emod_eq_zero hwt)
      have hbdZ : (0 : ZMod d) = (K : ZMod d) * (l1 : ZMod d) -
          (2 : ZMod d) * ((u1 : ZMod d) - (t : ZMod d) * (v1 : ZMod d)) * (m : ZMod d) := by
        have := congrArg (Int.cast (R := ZMod d)) hbd_eq
        rw [hba0] at this; simpa using this
      have hmul0 : ((2 : ZMod d) * ((u1 : ZMod d) - (t : ZMod d) * (v1 : ZMod d))) * ((m : ZMod d) - (μ : ZMod d) * (l1 : ZMod d)) = 0 := by
        linear_combination hbdZ - (l1 : ZMod d) * hμ_mod
      calc (m : ZMod d) - (μ : ZMod d) * (l1 : ZMod d)
          = (↑(h2u1_unit.unit⁻¹) : ZMod d) * (((2 : ZMod d) * ((u1 : ZMod d) - (t : ZMod d) * (v1 : ZMod d))) *
              ((m : ZMod d) - (μ : ZMod d) * (l1 : ZMod d))) := by
            linear_combination -((m : ZMod d) - (μ : ZMod d) * (l1 : ZMod d)) * h2u1_inv
        _ = 0 := by rw [hmul0, mul_zero]
    have hq_dvd : (q : ℤ) ∣ l2 - lamd * l1 := by
      rcases hm_mod with ⟨k, hk⟩
      have h1 : l2 - lamd * l1 = 2 * Δ * (d : ℤ) * k := by
        dsimp only [lamd]
        calc l2 - (lam1 + 2 * Δ * μ) * l1 = (l2 - lam1 * l1) - 2 * Δ * (μ * l1) := by ring
          _ = 2 * Δ * (m - μ * l1) := by rw [hdiff2]; ring
          _ = 2 * Δ * ((d : ℤ) * k) := by rw [hk]
          _ = 2 * Δ * (d : ℤ) * k := by ring
      rw [h1]
      have hqZ : (q : ℤ) = 2 * (Δ.natAbs : ℤ) * (d : ℤ) := by dsimp only [q]; rw [Nat.cast_mul, Nat.cast_mul]; rfl
      rcases Int.natAbs_eq Δ with hΔs | hΔs
      · refine ⟨k, ?_⟩; rw [hqZ, ← hΔs]
      · refine ⟨-k, ?_⟩; rw [hqZ, show (Δ.natAbs : ℤ) = -Δ by omega]; ring
    exact ⟨hell, hl1_odd, Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd hq_dvd)⟩
  · rintro ⟨hell, hl1_odd, hl2_mod⟩
    have hq_dvd : (q : ℤ) ∣ l2 - lamd * l1 :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 hl2_mod)
    rcases hq_dvd with ⟨k', hk'⟩
    obtain ⟨k, hk⟩ : ∃ k : ℤ, l2 - lamd * l1 = 2 * Δ * (d : ℤ) * k := by
      have hqZ : (q : ℤ) = 2 * (Δ.natAbs : ℤ) * (d : ℤ) := by dsimp only [q]; rw [Nat.cast_mul, Nat.cast_mul]; rfl
      rcases Int.natAbs_eq Δ with hΔs | hΔs
      · refine ⟨k', ?_⟩; rw [hk', hqZ, ← hΔs]
      · refine ⟨-k', ?_⟩; rw [hk', hqZ, show (Δ.natAbs : ℤ) = -Δ by omega]; ring
    set m : ℤ := μ * l1 + (d : ℤ) * k
    have hdiff2 : l2 - lam1 * l1 = 2 * Δ * m := by
      dsimp only [m, lamd] at hk ⊢; linarith
    set a : ℤ := (x + y * v1) * l1 - 2 * v1 * m
    set b : ℤ := y * (u1 + 1) * l1 - 2 * u1 * m
    have hΔa : v2 * l1 - v1 * l2 = Δ * a := by
      dsimp only [a]; linear_combination l1 * hv_id - v1 * hdiff2
    have hΔb : u2 * l1 - u1 * l2 = Δ * b := by
      dsimp only [b]; linear_combination l1 * hu_id - u1 * hdiff2
    let w : GaussianInt := ⟨a, b⟩
    have hwl1 : (w * z1).re = l1 := by
      have h1 : Δ * (a * u1 - b * v1) = Δ * l1 := by
        calc Δ * (a * u1 - b * v1) = (Δ * a) * u1 - (Δ * b) * v1 := by ring
          _ = (v2 * l1 - v1 * l2) * u1 - (u2 * l1 - u1 * l2) * v1 := by rw [← hΔa, ← hΔb]
          _ = Δ * l1 := by dsimp only [Δ]; ring
      rw [gmul_re]; exact Int.eq_of_mul_eq_mul_left hΔ_ne h1
    have hwl2 : (w * z2).re = l2 := by
      have h1 : Δ * (a * u2 - b * v2) = Δ * l2 := by
        calc Δ * (a * u2 - b * v2) = (Δ * a) * u2 - (Δ * b) * v2 := by ring
          _ = (v2 * l1 - v1 * l2) * u2 - (u2 * l1 - u1 * l2) * v2 := by rw [← hΔa, ← hΔb]
          _ = Δ * l2 := by dsimp only [Δ]; ring
      rw [gmul_re]; exact Int.eq_of_mul_eq_mul_left hΔ_ne h1
    have hwn : gnorm w ≤ M := by
      have h1 : (gnorm w : ℤ) * Δ ^ 2 ≤ (M : ℤ) * Δ ^ 2 := by
        have hsq : (gnorm w : ℤ) * Δ ^ 2 = (v2 * l1 - v1 * l2) ^ 2 + (u2 * l1 - u1 * l2) ^ 2 := by
          rw [hΔa, hΔb, gnorm_eq_int w]; dsimp only [w]; ring
        rw [hsq]; exact hell
      have hΔ2_pos : (0 : ℤ) < Δ ^ 2 := sq_pos_of_ne_zero hΔ_ne
      have hleZ : (gnorm w : ℤ) ≤ (M : ℤ) := le_of_mul_le_mul_right h1 hΔ2_pos
      exact_mod_cast hleZ
    have hwoe : (2 : GaussianInt) ∣ w - 1 := by
      rw [two_dvd_sub_one_iff]; dsimp only [w, a, b]
      have h20 : (1 : ZMod 2) + 1 = 0 := by decide
      have h2_0 : (2 : ZMod 2) = 0 := by decide
      have hb0 : (y * (u1 + 1) * l1 - 2 * u1 * m) % 2 = 0 := by
        rw [pemod_two_zero_iff]; push_cast; rw [(pemod_two_one_iff u1).1 h1par.1, h20, h2_0]; ring
      have ha1 : ((x + y * v1) * l1 - 2 * v1 * m) % 2 = 1 := by
        rw [pemod_two_one_iff]; push_cast
        rw [(pemod_two_one_iff x).1 hx_odd, (pemod_two_zero_iff v1).1 h1par.2,
          (pemod_two_one_iff l1).1 hl1_odd]; ring
      exact ⟨ha1, hb0⟩
    have hwt : (w.im - (t : ℤ) * w.re) % (d : ℤ) = 0 := by
      rw [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; dsimp only [w, a, b]
      have hbd : b - (t : ℤ) * a = K * l1 - 2 * (u1 - (t : ℤ) * v1) * m := by
        dsimp only [a, b, K]; ring
      rw [hbd]; push_cast; dsimp only [m]; push_cast
      have hd0 : (d : ZMod d) = 0 := ZMod.natCast_self d
      rw [hd0]; linear_combination -(l1 : ZMod d) * hμ_mod
    exact ⟨w, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_gBall.2 hwn, hwoe⟩, hwt⟩, hwl1, hwl2⟩

end

end FouvryIwaniec1997

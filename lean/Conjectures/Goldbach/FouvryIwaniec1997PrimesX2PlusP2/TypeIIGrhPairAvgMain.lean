import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.Basic
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIElementary
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhPairMap
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhPairAvg
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianArithmetic
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianCharacters
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianSiegelWalfisz

open scoped BigOperators Classical
open Finset Filter Topology ArithmeticFunction GaussianChen

namespace FouvryIwaniec1997

noncomputable section

/-- Odd-even Gaussian primes in the dyadic/geometric shell `N0 < gnorm z ≤ N1`:
`Prime z`, `Nat.Prime (gnorm z)`, and `(2 : GaussianInt) ∣ z - 1`. -/
def oddEvenPrimes (N0 N1 : ℕ) : Finset GaussianInt :=
  (gPrimeBall N1).filter (fun z => N0 < gnorm z ∧ Nat.Prime (gnorm z) ∧ (2 : GaussianInt) ∣ z - 1)

lemma mem_oddEvenPrimes {N0 N1 : ℕ} {z : GaussianInt} :
    z ∈ oddEvenPrimes N0 N1 ↔
      Prime z ∧ N0 < gnorm z ∧ gnorm z ≤ N1 ∧ Nat.Prime (gnorm z) ∧ (2 : GaussianInt) ∣ z - 1 := by
  simp only [oddEvenPrimes, Finset.mem_filter, mem_gPrimeBall]
  tauto

lemma oddEvenPrimes_gnorm_ge_five {N0 N1 : ℕ} {z : GaussianInt} (hz : z ∈ oddEvenPrimes N0 N1) :
    5 ≤ gnorm z ∧ gnorm z % 4 = 1 := by
  rcases mem_oddEvenPrimes.1 hz with ⟨_, _, _, hpr, hdvd⟩
  rcases hdvd with ⟨q, hq⟩
  have hre : z.re = 1 + 2 * q.re := by
    have := congrArg Zsqrtd.re hq; simp [gmul_re] at this; omega
  have him : z.im = 2 * q.im := by
    have := congrArg Zsqrtd.im hq; simp [gmul_im] at this; omega
  have hgn : (gnorm z : ℤ) = (1 + 2 * q.re) ^ 2 + (2 * q.im) ^ 2 := by
    rw [gnorm_eq_int, hre, him]
  have hmod4 : gnorm z % 4 = 1 := by
    have : (gnorm z : ℤ) % 4 = 1 := by
      rw [hgn]
      have : (1 + 2 * q.re) ^ 2 + (2 * q.im) ^ 2 = 4 * (q.re ^ 2 + q.re + q.im ^ 2) + 1 := by ring
      rw [this]; omega
    exact_mod_cast this
  have h2 := hpr.two_le
  exact ⟨by omega, hmod4⟩

lemma gPhi_two : gPhi ((2 : ℕ) : GaussianInt) = 2 := by
  have hu : IsUnit (⟨0, -1⟩ : GaussianInt) := isUnit_iff_exists_inv.2 ⟨⟨0, 1⟩, by ext <;> decide⟩
  have h2 : ((2 : ℕ) : GaussianInt) = ⟨0, -1⟩ * gOnePlusI ^ 2 := by
    ext <;> simp [gOnePlusI, sq, gmul_re, gmul_im]
  rw [h2, gPhi_unit_mul hu, gPhi_prime_pow isPrimaryPrime_gOnePlusI.2 (by norm_num : 1 ≤ 2), gnorm_gOnePlusI]
  norm_num

lemma gPhi_natCast_prime (p : ℕ) (hp : Nat.Prime p) (hp_odd : p % 2 = 1) :
    gPhi (p : GaussianInt) = if p % 4 = 1 then (p - 1) ^ 2 else (p - 1) * (p + 1) := by
  have hp2 := hp.two_le
  split_ifs with h1
  · have : Fact p.Prime := ⟨hp⟩
    have hne3 : p % 4 ≠ 3 := by omega
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq hne3
    let z0 : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
    have hz0_gn : gnorm z0 = p := by
      have : (gnorm z0 : ℤ) = (p : ℤ) := by rw [gnorm_eq_int]; simp only [z0]; exact_mod_cast hab
      exact Int.ofNat.inj this
    have hz0_pr : Prime z0 := prime_of_natPrime_gnorm (hz0_gn ▸ hp)
    have hsz0_pr : Prime (star z0) := prime_of_natPrime_gnorm (by rw [gnorm_star, hz0_gn]; exact hp)
    have hp_eq : (p : GaussianInt) = z0 * star z0 := by rw [mul_star_eq_gnorm, hz0_gn]
    have hcop : gCoprime z0 (star z0) := by
      rw [gCoprime_iff_isCoprime hz0_pr.ne_zero hsz0_pr.ne_zero]
      by_contra hnc
      have hdvd : z0 ∣ star z0 := by
        have h1' := hz0_pr.irreducible.coprime_iff_not_dvd.not.1 hnc
        push_neg at h1'; exact h1'
      have hass : Associated z0 (star z0) := by
        obtain ⟨u, hu⟩ := hdvd
        have hgn_u : gnorm u = 1 := by
          have := congrArg gnorm hu
          rw [gnorm_star, gnorm_mul, hz0_gn] at this
          nlinarith [hp.pos]
        rcases (isUnit_iff_gnorm_eq_one u).2 hgn_u with ⟨v, rfl⟩
        exact ⟨v, hu.symm⟩
      rcases hass with ⟨u, hu⟩
      have hu_mem : (u : GaussianInt) ∈ gUnits := (mem_gUnits_iff _).2 u.isUnit
      simp only [gUnits, Finset.mem_insert, Finset.mem_singleton] at hu_mem
      have hab_z : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hab
      rcases hu_mem with h | h | h | h
      · rw [h, mul_one] at hu
        have him : (b : ℤ) = -(b : ℤ) := by simpa [z0] using congrArg Zsqrtd.im hu
        have hb0 : b = 0 := by omega
        rw [hb0, zero_pow (by norm_num), add_zero] at hab
        exact hp.not_isSquare ⟨a, by rw [← hab, sq]⟩
      · rw [h, mul_neg_one] at hu
        have hre : -(a : ℤ) = (a : ℤ) := by simpa [z0] using congrArg Zsqrtd.re hu
        have ha0 : a = 0 := by omega
        rw [ha0, zero_pow (by norm_num), zero_add] at hab
        exact hp.not_isSquare ⟨b, by rw [← hab, sq]⟩
      · rw [h] at hu
        have hre := congrArg Zsqrtd.re hu
        simp [z0, gi] at hre
        have ha0 : a = 0 := hre.2
        rw [ha0, zero_pow (by norm_num), zero_add] at hab
        exact hp.not_isSquare ⟨b, by rw [← hab, sq]⟩
      · rw [h] at hu
        have hre := congrArg Zsqrtd.re hu
        simp [z0, gi] at hre
        have hab_eq : a = b := hre.symm
        rw [hab_eq] at hab
        have h2p : 2 ∣ p := ⟨b ^ 2, by omega⟩
        omega
    rw [hp_eq, gPhi_mul_of_gCoprime hcop, gPhi_prime hz0_pr, gPhi_prime hsz0_pr, gnorm_star, hz0_gn, sq]
  · have h3 : p % 4 = 3 := by omega
    have : Fact p.Prime := ⟨hp⟩
    have hqp : Prime (p : GaussianInt) := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h3
    rw [gPhi_prime hqp, gnorm_natCast]
    have hsq1 : 1 ≤ p ^ 2 := by nlinarith [hp.two_le]
    zify [hsq1, hp.one_lt.le]; ring

lemma gCoprime_natCast_of_coprime {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    gCoprime (a : GaussianInt) (b : GaussianInt) := by
  have ha0 : (a : GaussianInt) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hb0 : (b : GaussianInt) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  rw [gCoprime_iff_isCoprime ha0 hb0]
  obtain ⟨u, v, huv⟩ := hcop.isCoprime
  refine ⟨(u : GaussianInt), (v : GaussianInt), ?_⟩
  have : ((u * (a : ℤ) + v * (b : ℤ) : ℤ) : GaussianInt) = 1 := by rw [huv]; simp
  simpa [Int.cast_add, Int.cast_mul] using this

lemma gPhi_two_mul_natCast_of_odd_squarefree (d : ℕ) (hd : 1 ≤ d) (hsf : Squarefree d) (hd_odd : d % 2 = 1) :
    gPhi ((2 * d : ℕ) : GaussianInt) = 2 * gPhi (d : GaussianInt) ∧
      (d.totient : ℝ) / (gPhi (d : GaussianInt) : ℝ) =
        ∏ p ∈ d.primeFactors, if p % 4 = 1 then 1 / ((p : ℝ) - 1) else 1 / ((p : ℝ) + 1) := by
  have hcop2 : Nat.Coprime 2 d := Nat.coprime_two_left.2 (Nat.odd_iff.2 hd_odd)
  have h1 : gPhi ((2 * d : ℕ) : GaussianInt) = 2 * gPhi (d : GaussianInt) := by
    rw [Nat.cast_mul, gPhi_mul_of_gCoprime (gCoprime_natCast_of_coprime (by omega) hd hcop2), gPhi_two]
  refine ⟨h1, ?_⟩
  suffices hgen : ∀ (s : Finset ℕ), (∀ p ∈ s, Nat.Prime p ∧ p % 2 = 1) →
      let m := ∏ p ∈ s, p
      (m.totient : ℝ) / (gPhi (m : GaussianInt) : ℝ) =
        ∏ p ∈ s, if p % 4 = 1 then 1 / ((p : ℝ) - 1) else 1 / ((p : ℝ) + 1) by
    have hprod := Nat.prod_primeFactors_of_squarefree hsf
    have hres := hgen d.primeFactors fun p hp => by
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      refine ⟨hpr, ?_⟩
      rcases hpr.eq_two_or_odd with rfl | hodd
      · exact absurd (Nat.dvd_iff_mod_eq_zero.1 hpd) (by omega)
      · exact hodd
    dsimp only at hres; rwa [hprod] at hres
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp [gPhi_one]
  | @insert a t ha ih =>
    intro hpr
    have ha_pr := (hpr a (Finset.mem_insert_self a t)).1
    have ha_odd := (hpr a (Finset.mem_insert_self a t)).2
    have ht_pr : ∀ p ∈ t, Nat.Prime p ∧ p % 2 = 1 := fun p hp => hpr p (Finset.mem_insert_of_mem hp)
    have hcop_at : Nat.Coprime a (∏ p ∈ t, p) := Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes ha_pr (ht_pr p hp).1).2 (fun h => ha (h ▸ hp))
    have ht_pos : 1 ≤ ∏ p ∈ t, p := Finset.one_le_prod' fun p hp => (ht_pr p hp).1.one_lt.le
    have hphi_mul : (a * ∏ p ∈ t, p).totient = a.totient * (∏ p ∈ t, p).totient :=
      Nat.totient_mul hcop_at
    have hgphi_mul : gPhi ((a * ∏ p ∈ t, p : ℕ) : GaussianInt) =
        gPhi (a : GaussianInt) * gPhi ((∏ p ∈ t, p : ℕ) : GaussianInt) := by
      rw [Nat.cast_mul, gPhi_mul_of_gCoprime (gCoprime_natCast_of_coprime ha_pr.one_lt.le ht_pos hcop_at)]
    have ha_ratio : (a.totient : ℝ) / (gPhi (a : GaussianInt) : ℝ) =
        if a % 4 = 1 then 1 / ((a : ℝ) - 1) else 1 / ((a : ℝ) + 1) := by
      rw [Nat.totient_prime ha_pr, gPhi_natCast_prime a ha_pr ha_odd]
      have ha3 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by have := ha_pr.two_le; omega : 3 ≤ a)
      split_ifs
      · push_cast [ha_pr.one_lt.le]; field_simp [(show (a : ℝ) - 1 ≠ 0 by linarith)]
      · push_cast [ha_pr.one_lt.le]; field_simp [(show (a : ℝ) - 1 ≠ 0 by linarith), (show (a : ℝ) + 1 ≠ 0 by linarith)]
    dsimp only
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hphi_mul, hgphi_mul,
      Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, ha_ratio, ih ht_pr]

lemma isCoprime_oddEven_natCast {z : GaussianInt} {m : ℕ} (hm : 1 ≤ m) (hcop : Nat.Coprime (gnorm z) m) :
    IsCoprime z (m : GaussianInt) := by
  by_cases hm1 : m = 1
  · subst hm1; simpa using isCoprime_one_right
  have hgn_ne : gnorm z ≠ 0 := fun h0 => by
    rw [h0] at hcop
    have := (Nat.coprime_zero_left m).1 hcop
    omega
  have h1 : gCoprime ((gnorm z : ℕ) : GaussianInt) (m : GaussianInt) :=
    gCoprime_natCast_of_coprime (Nat.pos_of_ne_zero hgn_ne) hm hcop
  have hgn0 : ((gnorm z : ℕ) : GaussianInt) ≠ 0 := by exact_mod_cast hgn_ne
  have hm0 : (m : GaussianInt) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have his := (gCoprime_iff_isCoprime hgn0 hm0).1 h1
  rw [← mul_star_eq_gnorm z] at his
  exact his.of_mul_left_left

lemma oddEvenPrimes_dvd_det_biUnion {N0 N1 d : ℕ} (hd : 1 ≤ d) (hd_odd : d % 2 = 1)
    {z1 : GaussianInt} (hz1 : z1 ∈ oddEvenPrimes N0 N1) (hcop1 : Nat.Coprime d (gnorm z1))
    (hd_lt : d < N0) :
    let U := (Finset.range (2 * d)).filter (fun k => Nat.Coprime k (2 * d))
    ((oddEvenPrimes N0 N1).filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)) ⊆
      U.biUnion (fun k => (gPrimeBall N1 \ gPrimeBall N0).filter
        (fun p => gModMk ((2 * d : ℕ) : GaussianInt) p =
          gModMk ((2 * d : ℕ) : GaussianInt) ((k : GaussianInt) * z1))) ∧
    (∀ k1 ∈ U, ∀ k2 ∈ U, k1 ≠ k2 →
      Disjoint
        ((gPrimeBall N1 \ gPrimeBall N0).filter
          (fun p => gModMk ((2 * d : ℕ) : GaussianInt) p =
            gModMk ((2 * d : ℕ) : GaussianInt) ((k1 : GaussianInt) * z1)))
        ((gPrimeBall N1 \ gPrimeBall N0).filter
          (fun p => gModMk ((2 * d : ℕ) : GaussianInt) p =
            gModMk ((2 * d : ℕ) : GaussianInt) ((k2 : GaussianInt) * z1)))) := by
  intro U
  have hz1_5 := oddEvenPrimes_gnorm_ge_five hz1
  have hz1_m := mem_oddEvenPrimes.1 hz1
  have hz1_par : z1.re % 2 = 1 ∧ z1.im % 2 = 0 := by
    rcases hz1_m.2.2.2.2 with ⟨q, hq⟩
    have hre := congrArg Zsqrtd.re hq; have him := congrArg Zsqrtd.im hq
    simp [gmul_re, gmul_im] at hre him; omega
  have hcop2d_z1 : Nat.Coprime (2 * d) (gnorm z1) :=
    (Nat.coprime_two_left.2 (Nat.odd_iff.2 (by omega))).mul_left hcop1
  constructor
  · intro z2 hz2
    rcases Finset.mem_filter.1 hz2 with ⟨hz2m, hdvd⟩
    have hz2_info := mem_oddEvenPrimes.1 hz2m
    have hz2_par : z2.re % 2 = 1 ∧ z2.im % 2 = 0 := by
      rcases hz2_info.2.2.2.2 with ⟨q, hq⟩
      have hre := congrArg Zsqrtd.re hq; have him := congrArg Zsqrtd.im hq
      simp [gmul_re, gmul_im] at hre him; omega
    have hcop2 : Nat.Coprime d (gnorm z2) := by
      refine ((Nat.Prime.coprime_iff_not_dvd hz2_info.2.2.2.1).2 fun h => ?_).symm
      have hle := Nat.le_of_dvd (by omega) h
      omega
    have : NeZero d := ⟨by omega⟩
    have hu1 : IsUnit ((gnorm z1 : ℕ) : ZMod d) := (ZMod.isUnit_iff_coprime (gnorm z1) d).2 hcop1.symm
    have hu2 : IsUnit ((gnorm z2 : ℕ) : ZMod d) := (ZMod.isUnit_iff_coprime (gnorm z2) d).2 hcop2.symm
    have hu1_inv : (↑(hu1.unit⁻¹) : ZMod d) * ((gnorm z1 : ℕ) : ZMod d) = 1 := by
      have h := congrArg (Units.val (α := ZMod d)) (inv_mul_cancel hu1.unit)
      simp only [Units.val_mul, Units.val_one, hu1.unit_spec] at h; exact h
    set a : ZMod d := ((z1.re * z2.re + z1.im * z2.im : ℤ) : ZMod d) * (↑(hu1.unit⁻¹) : ZMod d)
    have hdet0 : (z1.re : ZMod d) * (z2.im : ZMod d) - (z1.im : ZMod d) * (z2.re : ZMod d) = 0 := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd
      simpa using h
    have hgn1_z : ((gnorm z1 : ℕ) : ZMod d) = (z1.re : ZMod d) ^ 2 + (z1.im : ZMod d) ^ 2 := by
      have : ((gnorm z1 : ℤ) : ZMod d) = ((z1.re ^ 2 + z1.im ^ 2 : ℤ) : ZMod d) := by rw [gnorm_eq_int]
      simpa using this
    have hgn2_z : ((gnorm z2 : ℕ) : ZMod d) = (z2.re : ZMod d) ^ 2 + (z2.im : ZMod d) ^ 2 := by
      have : ((gnorm z2 : ℤ) : ZMod d) = ((z2.re ^ 2 + z2.im ^ 2 : ℤ) : ZMod d) := by rw [gnorm_eq_int]
      simpa using this
    have ha_re : a * (z1.re : ZMod d) = (z2.re : ZMod d) := by
      have hnum : ((z1.re * z2.re + z1.im * z2.im : ℤ) : ZMod d) * (z1.re : ZMod d) =
          ((gnorm z1 : ℕ) : ZMod d) * (z2.re : ZMod d) := by
        rw [hgn1_z]; push_cast
        have : (z1.re : ZMod d) * (z2.im : ZMod d) = (z1.im : ZMod d) * (z2.re : ZMod d) := sub_eq_zero.1 hdet0
        calc ((z1.re : ZMod d) * (z2.re : ZMod d) + (z1.im : ZMod d) * (z2.im : ZMod d)) * (z1.re : ZMod d)
            = (z1.re : ZMod d) ^ 2 * (z2.re : ZMod d) + (z1.im : ZMod d) * ((z1.re : ZMod d) * (z2.im : ZMod d)) := by ring
          _ = (z1.re : ZMod d) ^ 2 * (z2.re : ZMod d) + (z1.im : ZMod d) * ((z1.im : ZMod d) * (z2.re : ZMod d)) := by rw [this]
          _ = _ := by ring
      calc a * (z1.re : ZMod d) = (↑(hu1.unit⁻¹) : ZMod d) * (((z1.re * z2.re + z1.im * z2.im : ℤ) : ZMod d) * (z1.re : ZMod d)) := by
            dsimp only [a]; ring
        _ = (↑(hu1.unit⁻¹) : ZMod d) * (((gnorm z1 : ℕ) : ZMod d) * (z2.re : ZMod d)) := by rw [hnum]
        _ = ((↑(hu1.unit⁻¹) : ZMod d) * ((gnorm z1 : ℕ) : ZMod d)) * (z2.re : ZMod d) := by ring
        _ = (z2.re : ZMod d) := by rw [hu1_inv, one_mul]
    have ha_im : a * (z1.im : ZMod d) = (z2.im : ZMod d) := by
      have hnum : ((z1.re * z2.re + z1.im * z2.im : ℤ) : ZMod d) * (z1.im : ZMod d) =
          ((gnorm z1 : ℕ) : ZMod d) * (z2.im : ZMod d) := by
        rw [hgn1_z]; push_cast
        have : (z1.im : ZMod d) * (z2.re : ZMod d) = (z1.re : ZMod d) * (z2.im : ZMod d) := (sub_eq_zero.1 hdet0).symm
        calc ((z1.re : ZMod d) * (z2.re : ZMod d) + (z1.im : ZMod d) * (z2.im : ZMod d)) * (z1.im : ZMod d)
            = (z1.re : ZMod d) * ((z1.im : ZMod d) * (z2.re : ZMod d)) + (z1.im : ZMod d) ^ 2 * (z2.im : ZMod d) := by ring
          _ = (z1.re : ZMod d) * ((z1.re : ZMod d) * (z2.im : ZMod d)) + (z1.im : ZMod d) ^ 2 * (z2.im : ZMod d) := by rw [this]
          _ = _ := by ring
      calc a * (z1.im : ZMod d) = (↑(hu1.unit⁻¹) : ZMod d) * (((z1.re * z2.re + z1.im * z2.im : ℤ) : ZMod d) * (z1.im : ZMod d)) := by
            dsimp only [a]; ring
        _ = (↑(hu1.unit⁻¹) : ZMod d) * (((gnorm z1 : ℕ) : ZMod d) * (z2.im : ZMod d)) := by rw [hnum]
        _ = ((↑(hu1.unit⁻¹) : ZMod d) * ((gnorm z1 : ℕ) : ZMod d)) * (z2.im : ZMod d) := by ring
        _ = (z2.im : ZMod d) := by rw [hu1_inv, one_mul]
    have ha_unit : IsUnit a := by
      have hsq : a * (a * ((gnorm z1 : ℕ) : ZMod d)) = ((gnorm z2 : ℕ) : ZMod d) := by
        rw [hgn1_z, hgn2_z]
        calc a * (a * ((z1.re : ZMod d) ^ 2 + (z1.im : ZMod d) ^ 2))
            = (a * (z1.re : ZMod d)) ^ 2 + (a * (z1.im : ZMod d)) ^ 2 := by ring
          _ = (z2.re : ZMod d) ^ 2 + (z2.im : ZMod d) ^ 2 := by rw [ha_re, ha_im]
      have hprod_unit : IsUnit (a * (a * ((gnorm z1 : ℕ) : ZMod d))) := hsq ▸ hu2
      exact isUnit_of_mul_isUnit_left hprod_unit
    have ha_cop : Nat.Coprime a.val d := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact ha_unit
    set k : ℕ := if a.val % 2 = 1 then a.val else a.val + d
    have hk_lt : k < 2 * d := by
      have hlt := ZMod.val_lt a; dsimp only [k]; split_ifs <;> omega
    have hk_odd : k % 2 = 1 := by dsimp only [k]; split_ifs <;> omega
    have hk_cop_d : Nat.Coprime k d := by
      dsimp only [k]; split_ifs
      · exact ha_cop
      · rw [Nat.coprime_comm]; exact Nat.coprime_add_self_right.2 ha_cop.symm
    have hk_U : k ∈ U := Finset.mem_filter.2 ⟨Finset.mem_range.2 hk_lt,
      (Nat.coprime_two_right.2 (Nat.odd_iff.2 hk_odd)).mul_right hk_cop_d⟩
    have hk_mod : (k : ZMod d) = a := by
      dsimp only [k]; split_ifs
      · exact ZMod.natCast_zmod_val a
      · push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
    have hd_re : (d : ℤ) ∣ z2.re - (k : ℤ) * z1.re := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hk_mod, ha_re, sub_self]
    have hd_im : (d : ℤ) ∣ z2.im - (k : ℤ) * z1.im := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hk_mod, ha_im, sub_self]
    have h2_re : (2 : ℤ) ∣ z2.re - (k : ℤ) * z1.re := by
      have : (z2.re - (k : ℤ) * z1.re) % 2 = 0 := by
        have h1 : ((z2.re - (k : ℤ) * z1.re : ℤ) : ZMod 2) = 0 := by
          push_cast
          have h20 : (2 : ZMod 2) = 0 := rfl
          have hz2_1 : (z2.re : ZMod 2) = 1 := by
            have := congrArg (Int.cast (R := ZMod 2)) (Int.emod_add_mul_ediv z2.re 2)
            rw [hz2_par.1] at this; push_cast at this; simpa [h20] using this.symm
          have hz1_1 : (z1.re : ZMod 2) = 1 := by
            have := congrArg (Int.cast (R := ZMod 2)) (Int.emod_add_mul_ediv z1.re 2)
            rw [hz1_par.1] at this; push_cast at this; simpa [h20] using this.symm
          have hk_1 : (k : ZMod 2) = 1 := by
            have := congrArg (Nat.cast (R := ZMod 2)) (Nat.div_add_mod k 2)
            rw [hk_odd] at this; push_cast at this; simpa [h20] using this.symm
          rw [hz2_1, hz1_1, hk_1]; decide
        exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1)
      exact Int.dvd_of_emod_eq_zero this
    have h2_im : (2 : ℤ) ∣ z2.im - (k : ℤ) * z1.im := by
      have : (z2.im - (k : ℤ) * z1.im) % 2 = 0 := by
        have h1 : ((z2.im - (k : ℤ) * z1.im : ℤ) : ZMod 2) = 0 := by
          push_cast
          have hz2_0 : (z2.im : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.dvd_of_emod_eq_zero hz2_par.2)
          have hz1_0 : (z1.im : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.dvd_of_emod_eq_zero hz1_par.2)
          rw [hz2_0, hz1_0]; ring
        exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1)
      exact Int.dvd_of_emod_eq_zero this
    have hcop2d : IsCoprime (2 : ℤ) (d : ℤ) := by
      exact_mod_cast (Nat.coprime_two_left.2 (Nat.odd_iff.2 hd_odd)).isCoprime
    have h2d_re : ((2 * d : ℕ) : ℤ) ∣ z2.re - (k : ℤ) * z1.re := by
      push_cast; exact hcop2d.mul_dvd h2_re hd_re
    have h2d_im : ((2 * d : ℕ) : ℤ) ∣ z2.im - (k : ℤ) * z1.im := by
      push_cast; exact hcop2d.mul_dvd h2_im hd_im
    have hg_dvd : ((2 * d : ℕ) : GaussianInt) ∣ z2 - (k : GaussianInt) * z1 := by
      rcases h2d_re with ⟨qr, hqr⟩; rcases h2d_im with ⟨qi, hqi⟩
      push_cast at hqr hqi
      refine ⟨⟨qr, qi⟩, ?_⟩
      ext
      · simp [gmul_re]; linarith
      · simp [gmul_im]; linarith
    have hz2_sdiff : z2 ∈ gPrimeBall N1 \ gPrimeBall N0 := Finset.mem_sdiff.2
      ⟨mem_gPrimeBall.2 ⟨hz2_info.1, hz2_info.2.2.1⟩,
       fun h => by have := (mem_gPrimeBall.1 h).2; omega⟩
    exact Finset.mem_biUnion.2 ⟨k, hk_U, Finset.mem_filter.2 ⟨hz2_sdiff, gModMk_eq_iff.2 hg_dvd⟩⟩
  · intro k1 hk1 k2 hk2 hne
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have hm1 := (Finset.mem_filter.1 hp1).2
    have hm2 := (Finset.mem_filter.1 hp2).2
    have hdvd : ((2 * d : ℕ) : GaussianInt) ∣ ((k1 : GaussianInt) - (k2 : GaussianInt)) * z1 := by
      have h := gModMk_eq_iff.1 (hm1.symm.trans hm2)
      rwa [← sub_mul] at h
    have hdvd_gn : ((2 * d : ℕ) : GaussianInt) ∣ ((k1 : GaussianInt) - (k2 : GaussianInt)) * ((gnorm z1 : ℕ) : GaussianInt) := by
      rw [← mul_star_eq_gnorm z1, ← mul_assoc]
      exact dvd_mul_of_dvd_left hdvd (star z1)
    rcases hdvd_gn with ⟨q, hq⟩
    have hre : ((k1 : ℤ) - (k2 : ℤ)) * (gnorm z1 : ℤ) = ((2 * d : ℕ) : ℤ) * q.re := by
      have := congrArg Zsqrtd.re hq; simp [gmul_re] at this; exact this
    have h2d_dvd_Z : ((2 * d : ℕ) : ℤ) ∣ ((k1 : ℤ) - (k2 : ℤ)) * (gnorm z1 : ℤ) := ⟨q.re, hre⟩
    have hcopZ : IsCoprime ((2 * d : ℕ) : ℤ) (gnorm z1 : ℤ) := by exact_mod_cast hcop2d_z1.isCoprime
    have h2d_diff : ((2 * d : ℕ) : ℤ) ∣ (k1 : ℤ) - (k2 : ℤ) := hcopZ.dvd_of_dvd_mul_right h2d_dvd_Z
    have hk1_lt := Finset.mem_range.1 (Finset.mem_filter.1 hk1).1
    have hk2_lt := Finset.mem_range.1 (Finset.mem_filter.1 hk2).1
    rcases h2d_diff with ⟨m, hm⟩
    have hk1Z : (k1 : ℤ) < ((2 * d : ℕ) : ℤ) := by exact_mod_cast hk1_lt
    have hk2Z : (k2 : ℤ) < ((2 * d : ℕ) : ℤ) := by exact_mod_cast hk2_lt
    have hm0 : m = 0 := by nlinarith
    subst hm0; exact hne (by omega)

/-- Sieve product `V_0(z_sieve)` for `oddEvenBall M` sifted by odd split primes `p < z_sieve`
and odd inert primes `q^2 < z_sieve`. -/
def sieveV0 (z_sieve : ℕ) : ℝ :=
  (∏ p ∈ (Finset.range z_sieve).filter (fun p => Nat.Prime p ∧ p % 4 = 1),
      (1 - (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2))) *
  (∏ q ∈ (Finset.range z_sieve).filter (fun q => Nat.Prime q ∧ q % 4 = 3 ∧ q ^ 2 < z_sieve),
      (1 - 1 / (q : ℝ) ^ 2))

/-- Sieve product `V_1(z_sieve)` for single-prime congruence sum `F_1` sifted by odd split primes
`p < z_sieve` (and inert primes with `ω_1(q) = 0`). -/
def sieveV1 (z_sieve : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range z_sieve).filter (fun p => Nat.Prime p ∧ p % 4 = 1), (1 - 2 / (p : ℝ))

lemma sieveV0_pos (z_sieve : ℕ) : 0 < sieveV0 z_sieve := by
  unfold sieveV0
  refine mul_pos (Finset.prod_pos fun p hp => ?_) (Finset.prod_pos fun q hq => ?_)
  · have hpr := (Finset.mem_filter.1 hp).2.1
    have h1 := (Finset.mem_filter.1 hp).2.2
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := hpr.two_le; omega : 5 ≤ p)
    have h1m : 1 - (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2) = ((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2 := by
      field_simp [(show (p : ℝ) ≠ 0 by linarith)]; ring
    rw [h1m]; exact div_pos (pow_pos (by linarith) 2) (by positivity)
  · have hpr := (Finset.mem_filter.1 hq).2.1
    have h3 := (Finset.mem_filter.1 hq).2.2.1
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by have := hpr.two_le; omega : 3 ≤ q)
    have h1m : 1 - 1 / (q : ℝ) ^ 2 = ((q : ℝ) ^ 2 - 1) / (q : ℝ) ^ 2 := by
      field_simp [(show (q : ℝ) ≠ 0 by linarith)]
    rw [h1m]; exact div_pos (by nlinarith) (by positivity)

lemma sieveV1_pos (z_sieve : ℕ) : 0 < sieveV1 z_sieve := by
  unfold sieveV1
  refine Finset.prod_pos fun p hp => ?_
  have hpr := (Finset.mem_filter.1 hp).2.1
  have h1 := (Finset.mem_filter.1 hp).2.2
  have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := hpr.two_le; omega : 5 ≤ p)
  have : 1 - 2 / (p : ℝ) = ((p : ℝ) - 2) / (p : ℝ) := by field_simp [(show (p : ℝ) ≠ 0 by linarith)]
  rw [this]; exact div_pos (by linarith) (by linarith)

/-- Exact finite Euler product upper bound for ALL `z_sieve ≥ 4` and ALL `D ≥ 1` (no `z_sieve ≤ D` needed!):
`pairV2 z_sieve 1 * ∑_{d ≤ D, odd sf} pairDivG z_sieve d * (φ(d) / gPhi(d))`
`≤ (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * exp(4 / √z_sieve)`. -/
lemma euler_prod_pairDivG_le (z_sieve D0 : ℕ) (hz : 4 ≤ z_sieve) (hD0 : 1 ≤ D0) :
    pairV2 z_sieve 1 *
      ∑ d ∈ (Finset.Icc 1 D0).filter (fun d => Squarefree d ∧ d % 2 = 1),
        pairDivG z_sieve d * ((d.totient : ℝ) / (gPhi (d : GaussianInt) : ℝ)) ≤
      (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * Real.exp (4 / Real.sqrt (z_sieve : ℝ)) := by
  set D : ℕ := max D0 z_sieve
  have hD_ge_D0 : D0 ≤ D := le_max_left D0 z_sieve
  have hD : z_sieve ≤ D := le_max_right D0 z_sieve
  have hmono : ∑ d ∈ (Finset.Icc 1 D0).filter (fun d => Squarefree d ∧ d % 2 = 1),
        pairDivG z_sieve d * ((d.totient : ℝ) / (gPhi (d : GaussianInt) : ℝ)) ≤
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ d % 2 = 1),
        pairDivG z_sieve d * ((d.totient : ℝ) / (gPhi (d : GaussianInt) : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun d hd => by
        rcases Finset.mem_filter.1 hd with ⟨hI, hsf, hodd⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hI).1, (Finset.mem_Icc.1 hI).2.trans hD_ge_D0⟩, hsf, hodd⟩)
      (fun d hd _ => mul_nonneg (pairDivG_nonneg z_sieve d (Finset.mem_filter.1 hd).2.2) (by positivity))
  have hV2_nn0 : 0 ≤ pairV2 z_sieve 1 := by
    unfold pairV2
    refine Finset.prod_nonneg fun p hp => ?_
    have hpr := (Finset.mem_filter.1 hp).2.1
    have h4 := (Finset.mem_filter.1 hp).2.2
    rw [ite_eq_right_iff.2 fun h => absurd h hpr.not_dvd_one]
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := hpr.two_le; omega : 5 ≤ p)
    have : 1 - 2 / ((p : ℝ) - 1) = ((p : ℝ) - 3) / ((p : ℝ) - 1) := by
      field_simp [(show (p : ℝ) - 1 ≠ 0 by linarith)]; ring
    rw [this]; exact div_nonneg (by linarith) (by linarith)
  refine (mul_le_mul_of_nonneg_left hmono hV2_nn0).trans ?_
  clear hmono hD0 hD_ge_D0
  set P_all := (Finset.Icc 1 D).filter (fun p => Nat.Prime p ∧ p % 2 = 1)
  let loc : ℕ → ℝ := fun p => pairLocalG z_sieve p * (if p % 4 = 1 then 1 / ((p : ℝ) - 1) else 1 / ((p : ℝ) + 1))
  have hloc_nn : ∀ p ∈ P_all, 0 ≤ loc p := fun p hp => by
    rcases Finset.mem_filter.1 hp with ⟨_, hpr, hodd⟩
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := hpr.two_le; omega : 3 ≤ p)
    refine mul_nonneg (pairLocalG_nonneg z_sieve p hpr hodd) ?_
    split_ifs <;> exact div_nonneg (by norm_num) (by linarith)
  -- Step 1: Bound divisor sum by ∏_{p ∈ P_all} (1 + loc p)
  have hsum_le_prod : ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ d % 2 = 1),
        pairDivG z_sieve d * ((d.totient : ℝ) / (gPhi (d : GaussianInt) : ℝ)) ≤
      ∏ p ∈ P_all, (1 + loc p) := by
    rw [Finset.prod_one_add]
    have hterm : ∀ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ d % 2 = 1),
        pairDivG z_sieve d * ((d.totient : ℝ) / (gPhi (d : GaussianInt) : ℝ)) = ∏ p ∈ d.primeFactors, loc p := by
      intro d hd
      rcases Finset.mem_filter.1 hd with ⟨hdI, hsf, hodd⟩
      rw [(gPhi_two_mul_natCast_of_odd_squarefree d (Finset.mem_Icc.1 hdI).1 hsf hodd).2,
        pairDivG, ← Finset.prod_mul_distrib]
    rw [Finset.sum_congr rfl hterm]
    have hinj : Set.InjOn (fun d : ℕ => d.primeFactors)
        (((Finset.Icc 1 D).filter (fun d => Squarefree d ∧ d % 2 = 1)) : Set ℕ) := by
      intro d1 hd1 d2 hd2 heq
      have hsf1 := (Finset.mem_filter.1 hd1).2.1
      have hsf2 := (Finset.mem_filter.1 hd2).2.1
      rw [← Nat.prod_primeFactors_of_squarefree hsf1, ← Nat.prod_primeFactors_of_squarefree hsf2]
      exact congrArg (fun s => ∏ p ∈ s, p) heq
    have hsub : ((Finset.Icc 1 D).filter (fun d => Squarefree d ∧ d % 2 = 1)).image (fun d => d.primeFactors) ⊆
        P_all.powerset := by
      intro s hs
      rcases Finset.mem_image.1 hs with ⟨d, hd, rfl⟩
      rcases Finset.mem_filter.1 hd with ⟨hdI, _, hodd⟩
      rw [Finset.mem_powerset]; intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hp_le : p ≤ D := (Nat.le_of_dvd (by have := (Finset.mem_Icc.1 hdI).1; omega) hpd).trans (Finset.mem_Icc.1 hdI).2
      have hp_odd : p % 2 = 1 := by
        rcases hpr.eq_two_or_odd with rfl | h
        · exact absurd (Nat.dvd_iff_mod_eq_zero.1 hpd) (by omega)
        · exact h
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hpr.one_lt.le, hp_le⟩, hpr, hp_odd⟩
    rw [← Finset.sum_image (f := fun s : Finset ℕ => ∏ p ∈ s, loc p) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun s hs _ =>
      Finset.prod_nonneg fun p hp => hloc_nn p (Finset.mem_powerset.1 hs hp)
  -- Step 2: Partition P_all into P1_lo, P3_lo, P1_hi, P3_hi!
  set P1_lo := (Finset.range z_sieve).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  set P3_lo := (Finset.range z_sieve).filter (fun q => Nat.Prime q ∧ q % 4 = 3 ∧ q ^ 2 < z_sieve)
  set P1_hi := P_all.filter (fun p => p % 4 = 1 ∧ z_sieve ≤ p)
  set P3_hi := P_all.filter (fun q => q % 4 = 3 ∧ z_sieve ≤ q ^ 2)
  have hpart : P_all = P1_lo ∪ P3_lo ∪ P1_hi ∪ P3_hi := by
    ext p; simp only [P_all, P1_lo, P3_lo, P1_hi, P3_hi, Finset.mem_union, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, hD'⟩, hpr, hodd⟩
      by_cases h4 : p % 4 = 1
      · by_cases hz' : p < z_sieve
        · left; left; left; exact ⟨hz', hpr, h4⟩
        · left; right; exact ⟨⟨⟨h1, hD'⟩, hpr, hodd⟩, h4, by omega⟩
      · have h3 : p % 4 = 3 := by omega
        by_cases hsq : p ^ 2 < z_sieve
        · left; left; right; exact ⟨by nlinarith [hpr.two_le], hpr, h3, hsq⟩
        · right; exact ⟨⟨⟨h1, hD'⟩, hpr, hodd⟩, h3, by omega⟩
    · rintro (((⟨hz', hpr, h4⟩ | ⟨hz', hpr, h3, _⟩) | ⟨h, _, _⟩) | ⟨h, _, _⟩)
      · exact ⟨⟨hpr.one_lt.le, by omega⟩, hpr, by omega⟩
      · exact ⟨⟨hpr.one_lt.le, by omega⟩, hpr, by omega⟩
      · exact h
      · exact h
  have hd12 : Disjoint P1_lo P3_lo := Finset.disjoint_left.2 fun p h1 h2 => by
    have := (Finset.mem_filter.1 h1).2.2; have := (Finset.mem_filter.1 h2).2.2.1; omega
  have hd123 : Disjoint (P1_lo ∪ P3_lo) P1_hi := Finset.disjoint_left.2 fun p h1 h2 => by
    have h2' := (Finset.mem_filter.1 h2).2
    rcases Finset.mem_union.1 h1 with ha | hb
    · have := Finset.mem_range.1 (Finset.mem_filter.1 ha).1; omega
    · have := (Finset.mem_filter.1 hb).2.2.1; omega
  have hd1234 : Disjoint (P1_lo ∪ P3_lo ∪ P1_hi) P3_hi := Finset.disjoint_left.2 fun p h1 h2 => by
    have h2' := (Finset.mem_filter.1 h2).2
    rcases Finset.mem_union.1 h1 with hab | hc
    · rcases Finset.mem_union.1 hab with ha | hb
      · have := (Finset.mem_filter.1 ha).2.2; omega
      · have := (Finset.mem_filter.1 hb).2.2.2; omega
    · have := (Finset.mem_filter.1 hc).2.1; omega
  have hprod_split : ∏ p ∈ P_all, (1 + loc p) =
      (∏ p ∈ P1_lo, (1 + loc p)) * (∏ q ∈ P3_lo, (1 + loc q)) *
      (∏ p ∈ P1_hi, (1 + loc p)) * (∏ q ∈ P3_hi, (1 + loc q)) := by
    rw [hpart, Finset.prod_union hd1234, Finset.prod_union hd123, Finset.prod_union hd12]
  -- Step 3: Exact match on P1_lo and P3_lo!
  have hP1_lo : pairV2 z_sieve 1 * (∏ p ∈ P1_lo, (1 + loc p)) =
      (sieveV1 z_sieve ^ 2) / (∏ p ∈ P1_lo, (1 - (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2))) := by
    have hV2_1 : pairV2 z_sieve 1 = ∏ p ∈ P1_lo, (1 - 2 / ((p : ℝ) - 1)) := by
      unfold pairV2; refine Finset.prod_congr rfl fun p hp => ?_
      exact ite_eq_right_iff.2 fun h => absurd h (Finset.mem_filter.1 hp).2.1.not_dvd_one
    have hV1_sq : sieveV1 z_sieve ^ 2 = ∏ p ∈ P1_lo, (1 - 2 / (p : ℝ)) ^ 2 := by
      unfold sieveV1; rw [Finset.prod_pow]
    rw [hV2_1, hV1_sq, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rcases Finset.mem_filter.1 hp with ⟨hlt, hpr, h4⟩
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := hpr.two_le; omega : 5 ≤ p)
    have hlt' : p < z_sieve := Finset.mem_range.1 hlt
    have hloc_p : loc p = (1 / ((p : ℝ) - 3)) * (1 / ((p : ℝ) - 1)) := by
      dsimp only [loc, pairLocalG]
      rw [ite_eq_left_iff.2 (fun h => absurd ⟨hlt', h4⟩ h), ite_eq_left_iff.2 (fun h => absurd h4 h)]
    rw [hloc_p]
    have hne0 : (p : ℝ) ≠ 0 := by linarith
    have hne1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hne3 : (p : ℝ) - 3 ≠ 0 := by linarith
    have hden : 1 - (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2) = ((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2 := by
      field_simp [hne0]; ring
    rw [hden]; field_simp [hne0, hne1, hne3]; ring
  have hP3_lo : ∏ q ∈ P3_lo, (1 + loc q) =
      1 / (∏ q ∈ P3_lo, (1 - 1 / (q : ℝ) ^ 2)) := by
    rw [one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    rcases Finset.mem_filter.1 hq with ⟨_, hpr, h3, _⟩
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by have := hpr.two_le; omega : 3 ≤ q)
    have hloc_q : loc q = (1 / ((q : ℝ) - 1)) * (1 / ((q : ℝ) + 1)) := by
      dsimp only [loc, pairLocalG]
      rw [ite_eq_right_iff.2 (fun h => by omega), ite_eq_right_iff.2 (fun h => by omega)]
    rw [hloc_q]
    have hne0 : (q : ℝ) ≠ 0 := by linarith
    have hne1 : (q : ℝ) - 1 ≠ 0 := by linarith
    have hne2 : (q : ℝ) + 1 ≠ 0 := by linarith
    have hden : 1 - 1 / (q : ℝ) ^ 2 = ((q : ℝ) ^ 2 - 1) / (q : ℝ) ^ 2 := by field_simp [hne0]
    rw [hden]; field_simp [hne0, hne1, hne2, (show (q : ℝ) ^ 2 - 1 ≠ 0 by nlinarith)]; ring
  -- Step 4: Bound tail products P1_hi and P3_hi via 1 + x ≤ exp x and telescoping sums!
  have hP1_hi : ∏ p ∈ P1_hi, (1 + loc p) ≤ Real.exp (2 / Real.sqrt (z_sieve : ℝ)) := by
    have h1 : ∏ p ∈ P1_hi, (1 + loc p) ≤ ∏ p ∈ P1_hi, Real.exp (loc p) := by
      have hgen : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ i ∈ s, 0 ≤ f i) →
          ∏ i ∈ s, (1 + f i) ≤ ∏ i ∈ s, Real.exp (f i) := by
        intro s f hf
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (by linarith [Real.add_one_le_exp (f a)])
            (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (Finset.prod_nonneg fun i hi => by linarith [hf i (Finset.mem_insert_of_mem hi)])
            (Real.exp_pos _).le
      exact hgen P1_hi loc fun p hp => hloc_nn p (Finset.mem_filter.1 hp).1
    rw [← Real.exp_sum] at h1
    refine h1.trans (Real.exp_le_exp.2 ?_)
    have hterm_le : ∀ p ∈ P1_hi, loc p ≤ 1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1) := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hpAll, h4, hge⟩
      have hpr := (Finset.mem_filter.1 hpAll).2.1
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := hpr.two_le; omega : 5 ≤ p)
      have hloc_p : loc p = 1 / ((p : ℝ) - 1) ^ 2 := by
        dsimp only [loc, pairLocalG]
        rw [ite_eq_right_iff.2 (fun h => by omega), ite_eq_left_iff.2 (fun h => absurd h4 h)]
        field_simp [(show (p : ℝ) - 1 ≠ 0 by linarith)]
      rw [hloc_p]
      have hdiff : 1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1) = 1 / (((p : ℝ) - 2) * ((p : ℝ) - 1)) := by
        field_simp [(show (p : ℝ) - 2 ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith)]; ring
      rw [hdiff]
      exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
    have hsub : P1_hi ⊆ Finset.Icc z_sieve D := fun p hp =>
      Finset.mem_Icc.2 ⟨(Finset.mem_filter.1 hp).2.2, (Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1).2⟩
    have htel : ∑ n ∈ Finset.Icc z_sieve D, (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) =
        1 / ((z_sieve : ℝ) - 2) - 1 / ((D : ℝ) - 1) := by
      have hid : ∀ k : ℕ, ∑ n ∈ Finset.Icc z_sieve (z_sieve + k), (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) =
          1 / ((z_sieve : ℝ) - 2) - 1 / (((z_sieve + k : ℕ) : ℝ) - 1) := by
        intro k; induction k with
        | zero => simp [Finset.Icc_self]
        | succ m ih =>
          have hI : Finset.Icc z_sieve (z_sieve + (m + 1)) =
              insert (z_sieve + (m + 1)) (Finset.Icc z_sieve (z_sieve + m)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp), ih]; push_cast; ring
      have hD_eq : z_sieve + (D - z_sieve) = D := by omega
      have hres := hid (D - z_sieve); rwa [hD_eq] at hres
    have hz4 : (4 : ℝ) ≤ (z_sieve : ℝ) := by exact_mod_cast hz
    have hD4 : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 4 ≤ D)
    have hsq_le : Real.sqrt (z_sieve : ℝ) ≤ (z_sieve : ℝ) := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    calc ∑ p ∈ P1_hi, loc p
        ≤ ∑ p ∈ P1_hi, (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)) := Finset.sum_le_sum hterm_le
      _ ≤ ∑ n ∈ Finset.Icc z_sieve D, (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => by
            have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.1 hn).1; omega : 4 ≤ n)
            have : 1 / ((n : ℝ) - 1) ≤ 1 / ((n : ℝ) - 2) := one_div_le_one_div_of_le (by linarith) (by linarith)
            linarith
      _ = 1 / ((z_sieve : ℝ) - 2) - 1 / ((D : ℝ) - 1) := htel
      _ ≤ 1 / ((z_sieve : ℝ) - 2) := by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (0 : ℝ) ≤ (D : ℝ) - 1)]
      _ ≤ 2 / (z_sieve : ℝ) := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      _ ≤ 2 / Real.sqrt (z_sieve : ℝ) := div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 (by linarith)) hsq_le
  have hP3_hi : ∏ q ∈ P3_hi, (1 + loc q) ≤ Real.exp (2 / Real.sqrt (z_sieve : ℝ)) := by
    have h1 : ∏ q ∈ P3_hi, (1 + loc q) ≤ ∏ q ∈ P3_hi, Real.exp (loc q) := by
      have hgen : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ i ∈ s, 0 ≤ f i) →
          ∏ i ∈ s, (1 + f i) ≤ ∏ i ∈ s, Real.exp (f i) := by
        intro s f hf
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (by linarith [Real.add_one_le_exp (f a)])
            (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (Finset.prod_nonneg fun i hi => by linarith [hf i (Finset.mem_insert_of_mem hi)])
            (Real.exp_pos _).le
      exact hgen P3_hi loc fun q hq => hloc_nn q (Finset.mem_filter.1 hq).1
    rw [← Real.exp_sum] at h1
    refine h1.trans (Real.exp_le_exp.2 ?_)
    have hterm_le : ∀ q ∈ P3_hi, loc q ≤ 1 / ((q : ℝ) - 1) - 1 / (q : ℝ) := by
      intro q hq
      rcases Finset.mem_filter.1 hq with ⟨hqAll, h3, _⟩
      have hpr := (Finset.mem_filter.1 hqAll).2.1
      have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by have := hpr.two_le; omega : 3 ≤ q)
      have hloc_q : loc q = 1 / ((q : ℝ) ^ 2 - 1) := by
        dsimp only [loc, pairLocalG]
        rw [ite_eq_right_iff.2 (fun h => by omega), ite_eq_right_iff.2 (fun h => by omega)]
        field_simp [(show (q : ℝ) - 1 ≠ 0 by linarith), (show (q : ℝ) + 1 ≠ 0 by linarith),
          (show (q : ℝ) ^ 2 - 1 ≠ 0 by nlinarith)]; ring
      rw [hloc_q]
      have hdiff : 1 / ((q : ℝ) - 1) - 1 / (q : ℝ) = 1 / (((q : ℝ) - 1) * (q : ℝ)) := by
        field_simp [(show (q : ℝ) - 1 ≠ 0 by linarith), (show (q : ℝ) ≠ 0 by linarith)]; ring
      rw [hdiff]
      exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
    set s0 : ℕ := Nat.sqrt z_sieve
    have hs0_ge2 : 2 ≤ s0 := Nat.le_sqrt.2 (by omega)
    have hs0_leD : s0 ≤ D := (Nat.sqrt_le_self z_sieve).trans hD
    have hsub : P3_hi ⊆ Finset.Icc s0 D := fun q hq => by
      rcases Finset.mem_filter.1 hq with ⟨hqAll, _, hsq⟩
      have hq_ge : s0 ≤ q := by
        by_contra hlt; push_neg at hlt
        have : q * q < z_sieve := by
          have := Nat.sqrt_le z_sieve
          have hlt2 : q * q ≤ (s0 - 1) * (s0 - 1) := Nat.mul_le_mul (by omega) (by omega)
          nlinarith [hs0_ge2, this]
        nlinarith [sq q]
      exact Finset.mem_Icc.2 ⟨hq_ge, (Finset.mem_Icc.1 (Finset.mem_filter.1 hqAll).1).2⟩
    have htel : ∑ n ∈ Finset.Icc s0 D, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
        1 / ((s0 : ℝ) - 1) - 1 / (D : ℝ) := by
      have hid : ∀ k : ℕ, ∑ n ∈ Finset.Icc s0 (s0 + k), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
          1 / ((s0 : ℝ) - 1) - 1 / ((s0 + k : ℕ) : ℝ) := by
        intro k; induction k with
        | zero => simp [Finset.Icc_self]
        | succ m ih =>
          have hI : Finset.Icc s0 (s0 + (m + 1)) = insert (s0 + (m + 1)) (Finset.Icc s0 (s0 + m)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp), ih]; push_cast; ring
      have hD_eq : s0 + (D - s0) = D := by omega
      have hres := hid (D - s0); rwa [hD_eq] at hres
    have hs0_ge : Real.sqrt (z_sieve : ℝ) ≤ (s0 : ℝ) + 1 := by
      have hlt : z_sieve < (s0 + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt z_sieve
      have hltR : (z_sieve : ℝ) < ((s0 : ℝ) + 1) ^ 2 := by exact_mod_cast hlt
      exact (Real.sqrt_lt' (by positivity)).2 hltR |>.le
    have hs0_2 : (2 : ℝ) ≤ (s0 : ℝ) := by exact_mod_cast hs0_ge2
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hbd_s0 : 1 / ((s0 : ℝ) - 1) ≤ 3 / Real.sqrt (z_sieve : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < z_sieve)))]; linarith
    -- Wait: with s0 ≥ 2, 1/(s0 - 1) ≤ 2 / √z_sieve ONLY for s0 ≥ 3 (z_sieve ≥ 9), for s0 = 2 (z_sieve ≤ 8): 1/1 = 1 ≤ 2/√4 = 1, √8 < 3 so 2/√8 = 0.707 < 1!
    -- Wait: for z_sieve ∈ [4, 8], s0 = 2, and every q ∈ P3_hi has q ≥ 3 (since q % 4 = 3!), so q ∈ Icc (max 3 s0) D!
    have hsub3 : P3_hi ⊆ Finset.Icc (max 3 s0) D := fun q hq => by
      have hmem := hsub hq
      have hpr := (Finset.mem_filter.1 (Finset.mem_filter.1 hq).1).2.1
      have h3 := (Finset.mem_filter.1 hq).2.1
      exact Finset.mem_Icc.2 ⟨max_le (by have := hpr.two_le; omega) (Finset.mem_Icc.1 hmem).1, (Finset.mem_Icc.1 hmem).2⟩
    set s1 : ℕ := max 3 s0
    have hs1_leD : s1 ≤ D := max_le (by omega) hs0_leD
    have htel1 : ∑ n ∈ Finset.Icc s1 D, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
        1 / ((s1 : ℝ) - 1) - 1 / (D : ℝ) := by
      have hid : ∀ k : ℕ, ∑ n ∈ Finset.Icc s1 (s1 + k), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
          1 / ((s1 : ℝ) - 1) - 1 / ((s1 + k : ℕ) : ℝ) := by
        intro k; induction k with
        | zero => simp [Finset.Icc_self]
        | succ m ih =>
          have hI : Finset.Icc s1 (s1 + (m + 1)) = insert (s1 + (m + 1)) (Finset.Icc s1 (s1 + m)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp), ih]; push_cast; ring
      have hD_eq : s1 + (D - s1) = D := by omega
      have hres := hid (D - s1); rwa [hD_eq] at hres
    have hs1_3 : (3 : ℝ) ≤ (s1 : ℝ) := by exact_mod_cast le_max_left 3 s0
    have hs1_ge_s0 : (s0 : ℝ) ≤ (s1 : ℝ) := by exact_mod_cast le_max_right 3 s0
    have hbd_s1 : 1 / ((s1 : ℝ) - 1) ≤ 2 / Real.sqrt (z_sieve : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < z_sieve)))]
      linarith
    calc ∑ q ∈ P3_hi, loc q
        ≤ ∑ q ∈ P3_hi, (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) := Finset.sum_le_sum hterm_le
      _ ≤ ∑ n ∈ Finset.Icc s1 D, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun n hn _ => by
            have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.1 hn).1; omega : 3 ≤ n)
            have : 1 / (n : ℝ) ≤ 1 / ((n : ℝ) - 1) := one_div_le_one_div_of_le (by linarith) (by linarith)
            linarith
      _ = 1 / ((s1 : ℝ) - 1) - 1 / (D : ℝ) := htel1
      _ ≤ 1 / ((s1 : ℝ) - 1) := by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hD_pos.le]
      _ ≤ 2 / Real.sqrt (z_sieve : ℝ) := hbd_s1
  -- Step 5: Combine everything!
  have hV2_nn : 0 ≤ pairV2 z_sieve 1 := by
    unfold pairV2
    refine Finset.prod_nonneg fun p hp => ?_
    have hpr := (Finset.mem_filter.1 hp).2.1
    have h4 := (Finset.mem_filter.1 hp).2.2
    rw [ite_eq_right_iff.2 fun h => absurd h hpr.not_dvd_one]
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := hpr.two_le; omega : 5 ≤ p)
    have : 1 - 2 / ((p : ℝ) - 1) = ((p : ℝ) - 3) / ((p : ℝ) - 1) := by
      field_simp [(show (p : ℝ) - 1 ≠ 0 by linarith)]; ring
    rw [this]; exact div_nonneg (by linarith) (by linarith)
  have hlo_eq : pairV2 z_sieve 1 * (∏ p ∈ P1_lo, (1 + loc p)) * (∏ q ∈ P3_lo, (1 + loc q)) =
      sieveV1 z_sieve ^ 2 / sieveV0 z_sieve := by
    rw [hP1_lo, hP3_lo]; unfold sieveV0; ring
  have htail_le : (∏ p ∈ P1_hi, (1 + loc p)) * (∏ q ∈ P3_hi, (1 + loc q)) ≤
      Real.exp (4 / Real.sqrt (z_sieve : ℝ)) := by
    calc (∏ p ∈ P1_hi, (1 + loc p)) * (∏ q ∈ P3_hi, (1 + loc q))
        ≤ Real.exp (2 / Real.sqrt (z_sieve : ℝ)) * Real.exp (2 / Real.sqrt (z_sieve : ℝ)) :=
          mul_le_mul hP1_hi hP3_hi (Finset.prod_nonneg fun q hq => by linarith [hloc_nn q (Finset.mem_filter.1 hq).1])
            (Real.exp_pos _).le
      _ = Real.exp (4 / Real.sqrt (z_sieve : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  have hlo_nn : 0 ≤ sieveV1 z_sieve ^ 2 / sieveV0 z_sieve :=
    div_nonneg (sq_nonneg _) (sieveV0_pos z_sieve).le
  calc pairV2 z_sieve 1 * ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ d % 2 = 1),
          pairDivG z_sieve d * ((d.totient : ℝ) / (gPhi (d : GaussianInt) : ℝ))
      ≤ pairV2 z_sieve 1 * ∏ p ∈ P_all, (1 + loc p) := mul_le_mul_of_nonneg_left hsum_le_prod hV2_nn
    _ = (pairV2 z_sieve 1 * (∏ p ∈ P1_lo, (1 + loc p)) * (∏ q ∈ P3_lo, (1 + loc q))) *
        ((∏ p ∈ P1_hi, (1 + loc p)) * (∏ q ∈ P3_hi, (1 + loc q))) := by rw [hprod_split]; ring
    _ = (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) *
        ((∏ p ∈ P1_hi, (1 + loc p)) * (∏ q ∈ P3_hi, (1 + loc q))) := by rw [hlo_eq]
    _ ≤ (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * Real.exp (4 / Real.sqrt (z_sieve : ℝ)) :=
        mul_le_mul_of_nonneg_left htail_le hlo_nn

/-- Range A count bound via Gaussian Siegel–Walfisz (`A = 16, B = 13`):
for `16 ≤ N0 < N1`, odd squarefree `d` with `4 d^2 ≤ (log N0)^{13}` and `d < N0`, and `z1 ∈ oddEvenPrimes N0 N1`. -/
lemma oddEvenPrimes_dvd_det_card_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (N0 N1 d : ℕ) (z1 : GaussianInt),
      16 ≤ N0 → N0 < N1 → 1 ≤ d → Squarefree d → d % 2 = 1 → d < N0 →
      4 * (d : ℝ) ^ 2 ≤ (Real.log (N0 : ℝ)) ^ (13 : ℝ) →
      z1 ∈ oddEvenPrimes N0 N1 →
      (((oddEvenPrimes N0 N1).filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)).card : ℝ) *
          Real.log (N0 : ℝ) ≤
        2 * ((N1 - N0 : ℕ) : ℝ) * ((d.totient : ℝ) / (gPhi (d : GaussianInt) : ℝ)) +
          C * (d.totient : ℝ) * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (16 : ℝ) := by
  obtain ⟨Csw, hCsw, hsw⟩ := gaussian_siegel_walfisz_primeBall (A := 16) (B := 13) (by norm_num) (by norm_num)
  refine ⟨2 * Csw, by positivity, fun N0 N1 d z1 hN0 hN01 hd hsf hd_odd hd_lt hd_log hz1 => ?_⟩
  have hlogN0_pos : 0 < Real.log (N0 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N0))
  have hlog_mono : Real.log (N0 : ℝ) ≤ Real.log (N1 : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < N0)) (by exact_mod_cast hN01.le)
  have hz1_info := mem_oddEvenPrimes.1 hz1
  have hz1_5 := oddEvenPrimes_gnorm_ge_five hz1
  have hcop1 : Nat.Coprime d (gnorm z1) := by
    refine ((Nat.Prime.coprime_iff_not_dvd hz1_info.2.2.2.1).2 fun h => ?_).symm
    have hle := Nat.le_of_dvd (by omega) h; omega
  have hbu := oddEvenPrimes_dvd_det_biUnion hd hd_odd hz1 hcop1 hd_lt
  set U := (Finset.range (2 * d)).filter (fun k => Nat.Coprime k (2 * d))
  set S_filt := (oddEvenPrimes N0 N1).filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)
  have hU_card : U.card = d.totient := by
    have h1 : U.card = (2 * d).totient := by
      rw [Nat.totient_eq_card_coprime]
      refine congrArg Finset.card (Finset.filter_congr fun k _ => Nat.coprime_comm)
    rw [h1, Nat.totient_mul (Nat.coprime_two_left.2 (Nat.odd_iff.2 hd_odd)), Nat.totient_two, one_mul]
  have hstep1 : (S_filt.card : ℝ) * Real.log (N0 : ℝ) ≤
      ∑ k ∈ U, ∑ p ∈ (gPrimeBall N1 \ gPrimeBall N0).filter
        (fun p => gModMk ((2 * d : ℕ) : GaussianInt) p =
          gModMk ((2 * d : ℕ) : GaussianInt) ((k : GaussianInt) * z1)), Real.log (gnorm p : ℝ) := by
    calc (S_filt.card : ℝ) * Real.log (N0 : ℝ)
        = ∑ _z2 ∈ S_filt, Real.log (N0 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ z2 ∈ S_filt, Real.log (gnorm z2 : ℝ) := Finset.sum_le_sum fun z2 hz2 => by
          have hz2m := (mem_oddEvenPrimes.1 (Finset.mem_filter.1 hz2).1)
          exact Real.log_le_log (by exact_mod_cast (by omega : 0 < N0)) (by exact_mod_cast hz2m.2.1.le)
      _ ≤ ∑ p ∈ U.biUnion (fun k => (gPrimeBall N1 \ gPrimeBall N0).filter
            (fun p => gModMk ((2 * d : ℕ) : GaussianInt) p =
              gModMk ((2 * d : ℕ) : GaussianInt) ((k : GaussianInt) * z1))), Real.log (gnorm p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hbu.1 fun p hp _ => by
            rcases Finset.mem_biUnion.1 hp with ⟨_, _, hpF⟩
            have hpr := (mem_gPrimeBall.1 (Finset.mem_sdiff.1 (Finset.mem_filter.1 hpF).1).1).1
            exact Real.log_nonneg (by exact_mod_cast (gnorm_prime_ge_two hpr).trans' (by norm_num : 1 ≤ 2))
      _ = ∑ k ∈ U, ∑ p ∈ (gPrimeBall N1 \ gPrimeBall N0).filter
            (fun p => gModMk ((2 * d : ℕ) : GaussianInt) p =
              gModMk ((2 * d : ℕ) : GaussianInt) ((k : GaussianInt) * z1)), Real.log (gnorm p : ℝ) :=
          Finset.sum_biUnion hbu.2
  have hgphi2d := (gPhi_two_mul_natCast_of_odd_squarefree d hd hsf hd_odd).1
  have hd_gnorm : (gnorm ((2 * d : ℕ) : GaussianInt) : ℝ) = 4 * (d : ℝ) ^ 2 := by
    rw [gnorm_natCast]; push_cast; ring
  have hd_ne0 : ((2 * d : ℕ) : GaussianInt) ≠ 0 := by exact_mod_cast (by omega : 2 * d ≠ 0)
  have hfib : ∀ k ∈ U,
      (∑ p ∈ (gPrimeBall N1 \ gPrimeBall N0).filter
        (fun p => gModMk ((2 * d : ℕ) : GaussianInt) p =
          gModMk ((2 * d : ℕ) : GaussianInt) ((k : GaussianInt) * z1)), Real.log (gnorm p : ℝ)) ≤
      2 * ((N1 - N0 : ℕ) : ℝ) / (gPhi (d : GaussianInt) : ℝ) +
        2 * Csw * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (16 : ℝ) := by
    intro k hk
    have hk_cop : Nat.Coprime k (2 * d) := (Finset.mem_filter.1 hk).2
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => by
      rw [h0] at hk_cop; have := (Nat.coprime_zero_left _).1 hk_cop; omega
    have hcop_k : IsCoprime (k : GaussianInt) ((2 * d : ℕ) : GaussianInt) :=
      (gCoprime_iff_isCoprime (by exact_mod_cast (by omega : k ≠ 0)) hd_ne0).1
        (gCoprime_natCast_of_coprime hk_pos (by omega) hk_cop)
    have hcop_z1 : IsCoprime z1 ((2 * d : ℕ) : GaussianInt) :=
      isCoprime_oddEven_natCast (by omega)
        ((Nat.coprime_two_left.2 (Nat.odd_iff.2 (by omega))).mul_left hcop1).symm
    have hcop_a : IsCoprime ((k : GaussianInt) * z1) ((2 * d : ℕ) : GaussianInt) :=
      hcop_k.mul_left hcop_z1
    have hsw1 := hsw N1 (by omega) ((2 * d : ℕ) : GaussianInt) hd_ne0
      (by rw [hd_gnorm]; exact hd_log.trans (Real.rpow_le_rpow hlogN0_pos.le hlog_mono (by norm_num)))
      ((k : GaussianInt) * z1) hcop_a
    have hsw0 := hsw N0 (by omega) ((2 * d : ℕ) : GaussianInt) hd_ne0
      (by rw [hd_gnorm]; exact hd_log) ((k : GaussianInt) * z1) hcop_a
    have hsdiff_sub : (gPrimeBall N0).filter
          (fun p => gModMk ((2 * d : ℕ) : GaussianInt) p =
            gModMk ((2 * d : ℕ) : GaussianInt) ((k : GaussianInt) * z1)) ⊆
        (gPrimeBall N1).filter
          (fun p => gModMk ((2 * d : ℕ) : GaussianInt) p =
            gModMk ((2 * d : ℕ) : GaussianInt) ((k : GaussianInt) * z1)) := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hp0, hm⟩
      exact Finset.mem_filter.2 ⟨mem_gPrimeBall.2 ⟨(mem_gPrimeBall.1 hp0).1, (mem_gPrimeBall.1 hp0).2.trans hN01.le⟩, hm⟩
    have hsdiff_eq : (gPrimeBall N1 \ gPrimeBall N0).filter
          (fun p => gModMk ((2 * d : ℕ) : GaussianInt) p =
            gModMk ((2 * d : ℕ) : GaussianInt) ((k : GaussianInt) * z1)) =
        (gPrimeBall N1).filter
          (fun p => gModMk ((2 * d : ℕ) : GaussianInt) p =
            gModMk ((2 * d : ℕ) : GaussianInt) ((k : GaussianInt) * z1)) \
        (gPrimeBall N0).filter
          (fun p => gModMk ((2 * d : ℕ) : GaussianInt) p =
            gModMk ((2 * d : ℕ) : GaussianInt) ((k : GaussianInt) * z1)) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
    rw [hsdiff_eq, Finset.sum_sdiff_eq_sub hsdiff_sub]
    have h1 := (abs_le.1 hsw1).2
    have h0 := (abs_le.1 hsw0).1
    have herr1 : Csw * (N1 : ℝ) / (Real.log (N1 : ℝ)) ^ (16 : ℝ) ≤ Csw * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (16 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (Real.rpow_le_rpow hlogN0_pos.le hlog_mono (by norm_num))
    have herr0 : Csw * (N0 : ℝ) / (Real.log (N0 : ℝ)) ^ (16 : ℝ) ≤ Csw * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (16 : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hN01.le) hCsw.le) (by positivity)
    have hmain : 4 * (N1 : ℝ) / (gPhi ((2 * d : ℕ) : GaussianInt) : ℝ) -
        4 * (N0 : ℝ) / (gPhi ((2 * d : ℕ) : GaussianInt) : ℝ) =
        2 * ((N1 - N0 : ℕ) : ℝ) / (gPhi (d : GaussianInt) : ℝ) := by
      rw [hgphi2d, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hN01.le]; ring
    have h2err : 2 * Csw * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (16 : ℝ) =
        Csw * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (16 : ℝ) + Csw * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (16 : ℝ) := by ring
    linarith only [h1, h0, herr1, herr0, hmain, h2err]
  calc (S_filt.card : ℝ) * Real.log (N0 : ℝ)
      ≤ ∑ _k ∈ U, (2 * ((N1 - N0 : ℕ) : ℝ) / (gPhi (d : GaussianInt) : ℝ) +
          2 * Csw * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (16 : ℝ)) := hstep1.trans (Finset.sum_le_sum hfib)
    _ = (d.totient : ℝ) * (2 * ((N1 - N0 : ℕ) : ℝ) / (gPhi (d : GaussianInt) : ℝ) +
          2 * Csw * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (16 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hU_card]
    _ = 2 * ((N1 - N0 : ℕ) : ℝ) * ((d.totient : ℝ) / (gPhi (d : GaussianInt) : ℝ)) +
          2 * Csw * (d.totient : ℝ) * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (16 : ℝ) := by ring

/-- Lower bound on `|oddEvenPrimes N0 N1|` via Gaussian Siegel–Walfisz modulo `2` (`gPhi 2 = 2`),
subtracting the `≤ 4 √N1` inert Gaussian primes. -/
lemma oddEvenPrimes_card_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ (N0 N1 : ℕ), 64 ≤ N0 → N0 < N1 →
      2 * ((N1 - N0 : ℕ) : ℝ) - C * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (16 : ℝ) -
          4 * Real.sqrt (N1 : ℝ) * Real.log (N1 : ℝ) ≤
        ((oddEvenPrimes N0 N1).card : ℝ) * Real.log (N1 : ℝ) := by
  obtain ⟨Csw, hCsw, hsw⟩ := gaussian_siegel_walfisz_primeBall (A := 16) (B := 13) (by norm_num) (by norm_num)
  refine ⟨2 * Csw, by positivity, fun N0 N1 hN0 hN01 => ?_⟩
  have hlogN0_4 : (4 : ℝ) ≤ Real.log (N0 : ℝ) := by
    have h64 : (64 : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hN0
    have hl64 : (4 : ℝ) ≤ Real.log 64 := by
      rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith [Real.log_two_gt_d9]
    exact hl64.trans (Real.log_le_log (by norm_num) h64)
  have hlogN0_pos : 0 < Real.log (N0 : ℝ) := by linarith
  have hlog_mono : Real.log (N0 : ℝ) ≤ Real.log (N1 : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < N0)) (by exact_mod_cast hN01.le)
  have h2_ne0 : ((2 : ℕ) : GaussianInt) ≠ 0 := by exact_mod_cast (by norm_num : 2 ≠ 0)
  have hgn2 : (gnorm ((2 : ℕ) : GaussianInt) : ℝ) ≤ (Real.log (N0 : ℝ)) ^ (13 : ℝ) := by
    have h4eq : (gnorm ((2 : ℕ) : GaussianInt) : ℝ) = 4 := by rw [gnorm_natCast]; norm_num
    rw [h4eq]
    calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 4).symm
      _ ≤ (4 : ℝ) ^ (13 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ (Real.log (N0 : ℝ)) ^ (13 : ℝ) := Real.rpow_le_rpow (by norm_num) hlogN0_4 (by norm_num)
  have hcop12 : IsCoprime (1 : GaussianInt) ((2 : ℕ) : GaussianInt) := isCoprime_one_left
  have hsw1 := hsw N1 (by omega) ((2 : ℕ) : GaussianInt) h2_ne0
    (hgn2.trans (Real.rpow_le_rpow hlogN0_pos.le hlog_mono (by norm_num))) 1 hcop12
  have hsw0 := hsw N0 (by omega) ((2 : ℕ) : GaussianInt) h2_ne0 hgn2 1 hcop12
  set S_all := (gPrimeBall N1 \ gPrimeBall N0).filter
    (fun p => gModMk ((2 : ℕ) : GaussianInt) p = gModMk ((2 : ℕ) : GaussianInt) 1)
  have hsdiff_sub : (gPrimeBall N0).filter
        (fun p => gModMk ((2 : ℕ) : GaussianInt) p = gModMk ((2 : ℕ) : GaussianInt) 1) ⊆
      (gPrimeBall N1).filter
        (fun p => gModMk ((2 : ℕ) : GaussianInt) p = gModMk ((2 : ℕ) : GaussianInt) 1) := by
    intro p hp; rcases Finset.mem_filter.1 hp with ⟨hp0, hm⟩
    exact Finset.mem_filter.2 ⟨mem_gPrimeBall.2 ⟨(mem_gPrimeBall.1 hp0).1, (mem_gPrimeBall.1 hp0).2.trans hN01.le⟩, hm⟩
  have hsdiff_eq : S_all = (gPrimeBall N1).filter
        (fun p => gModMk ((2 : ℕ) : GaussianInt) p = gModMk ((2 : ℕ) : GaussianInt) 1) \
      (gPrimeBall N0).filter
        (fun p => gModMk ((2 : ℕ) : GaussianInt) p = gModMk ((2 : ℕ) : GaussianInt) 1) := by
    ext p; simp only [S_all, Finset.mem_filter, Finset.mem_sdiff]; tauto
  have hS_all_lo : 2 * ((N1 - N0 : ℕ) : ℝ) - 2 * Csw * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (16 : ℝ) ≤
      ∑ p ∈ S_all, Real.log (gnorm p : ℝ) := by
    rw [hsdiff_eq, Finset.sum_sdiff_eq_sub hsdiff_sub]
    have h1 := (abs_le.1 hsw1).1
    have h0 := (abs_le.1 hsw0).2
    have herr1 : Csw * (N1 : ℝ) / (Real.log (N1 : ℝ)) ^ (16 : ℝ) ≤ Csw * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (16 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (Real.rpow_le_rpow hlogN0_pos.le hlog_mono (by norm_num))
    have herr0 : Csw * (N0 : ℝ) / (Real.log (N0 : ℝ)) ^ (16 : ℝ) ≤ Csw * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (16 : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hN01.le) hCsw.le) (by positivity)
    have hmain : 4 * (N1 : ℝ) / (gPhi ((2 : ℕ) : GaussianInt) : ℝ) -
        4 * (N0 : ℝ) / (gPhi ((2 : ℕ) : GaussianInt) : ℝ) = 2 * ((N1 - N0 : ℕ) : ℝ) := by
      rw [gPhi_two, Nat.cast_ofNat, Nat.cast_sub hN01.le]; ring
    have h2err : 2 * Csw * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (16 : ℝ) =
        Csw * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (16 : ℝ) + Csw * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (16 : ℝ) := by ring
    linarith only [h1, h0, herr1, herr0, hmain, h2err]
  -- Partition S_all into oddEvenPrimes N0 N1 and inert primes (subset of gUnits * Icc 1 √N1)
  set S_inert := gUnits.biUnion (fun u => (Finset.Icc 1 (Nat.sqrt N1)).image (fun q : ℕ => u * (q : GaussianInt)))
  have hcov : S_all ⊆ oddEvenPrimes N0 N1 ∪ S_inert := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpS, hmod⟩
    rcases Finset.mem_sdiff.1 hpS with ⟨hp1, hp0⟩
    rcases mem_gPrimeBall.1 hp1 with ⟨hpr, hle1⟩
    have hgt0 : N0 < gnorm p := by
      by_contra hle; push_neg at hle; exact hp0 (mem_gPrimeBall.2 ⟨hpr, hle⟩)
    have hdvd2 : (2 : GaussianInt) ∣ p - 1 := by
      simpa using gModMk_eq_iff.1 hmod
    by_cases hnp : Nat.Prime (gnorm p)
    · exact Finset.mem_union_left _ (mem_oddEvenPrimes.2 ⟨hpr, hgt0, hle1, hnp, hdvd2⟩)
    · refine Finset.mem_union_right _ ?_
      have hpp := isPrimaryPrime_primary hpr
      rcases primaryPrime_dichotomy hpp with h2 | h1 | ⟨q, hq_pr, _, hq_eq⟩
      · have hgn2 : gnorm p = 2 := by rw [← gnorm_primary, h2, gnorm_gOnePlusI]
        omega
      · rw [gnorm_primary] at h1; exact absurd h1.1 hnp
      · rcases primary_associated p with ⟨u, hu⟩
        have hpeq : p = (u : GaussianInt) * (q : GaussianInt) := by
          rw [← hq_eq, mul_comm]; exact hu.symm
        have hq_le : q ≤ Nat.sqrt N1 := by
          have : q * q ≤ N1 := by
            have hgn : gnorm p = q ^ 2 := by rw [← gnorm_primary, hq_eq, gnorm_natCast]
            rw [← sq]; omega
          exact Nat.le_sqrt.2 this
        exact Finset.mem_biUnion.2 ⟨(u : GaussianInt), (mem_gUnits_iff _).2 u.isUnit,
          Finset.mem_image.2 ⟨q, Finset.mem_Icc.2 ⟨hq_pr.one_lt.le, hq_le⟩, hpeq.symm⟩⟩
  have hS_inert_card : (S_inert.card : ℝ) ≤ 4 * Real.sqrt (N1 : ℝ) := by
    have h1 : S_inert.card ≤ ∑ u ∈ gUnits, ((Finset.Icc 1 (Nat.sqrt N1)).image (fun q : ℕ => u * (q : GaussianInt))).card :=
      Finset.card_biUnion_le
    have h2 : S_inert.card ≤ 4 * Nat.sqrt N1 := by
      calc S_inert.card ≤ ∑ _u ∈ gUnits, (Finset.Icc 1 (Nat.sqrt N1)).card :=
            h1.trans (Finset.sum_le_sum fun u _ => Finset.card_image_le)
        _ = gUnits.card * (Finset.Icc 1 (Nat.sqrt N1)).card := by rw [Finset.sum_const, smul_eq_mul]
        _ = 4 * Nat.sqrt N1 := by rw [card_gUnits, Nat.card_Icc]; omega
    have hsq : (Nat.sqrt N1 : ℝ) ≤ Real.sqrt (N1 : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity), sq]; exact_mod_cast Nat.sqrt_le N1
    calc (S_inert.card : ℝ) ≤ 4 * (Nat.sqrt N1 : ℝ) := by exact_mod_cast h2
      _ ≤ 4 * Real.sqrt (N1 : ℝ) := by linarith
  have hlog_bd : ∑ p ∈ S_all, Real.log (gnorm p : ℝ) ≤
      ((oddEvenPrimes N0 N1).card : ℝ) * Real.log (N1 : ℝ) + 4 * Real.sqrt (N1 : ℝ) * Real.log (N1 : ℝ) := by
    have hsub_sum : ∑ p ∈ S_all, Real.log (gnorm p : ℝ) ≤ ∑ _p ∈ S_all, Real.log (N1 : ℝ) :=
      Finset.sum_le_sum fun p hp => by
        have hp1 := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hp).1).1
        have hpr := (mem_gPrimeBall.1 hp1).1
        exact Real.log_le_log (by exact_mod_cast (gnorm_prime_ge_two hpr).trans' (by norm_num : 0 < 2))
          (by exact_mod_cast (mem_gPrimeBall.1 hp1).2)
    have hcard_le : (S_all.card : ℝ) ≤ ((oddEvenPrimes N0 N1).card : ℝ) + 4 * Real.sqrt (N1 : ℝ) := by
      have hc : S_all.card ≤ (oddEvenPrimes N0 N1).card + S_inert.card :=
        (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      have hcR : (S_all.card : ℝ) ≤ ((oddEvenPrimes N0 N1).card : ℝ) + (S_inert.card : ℝ) := by exact_mod_cast hc
      linarith
    calc ∑ p ∈ S_all, Real.log (gnorm p : ℝ)
        ≤ (S_all.card : ℝ) * Real.log (N1 : ℝ) := by simpa [Finset.sum_const, nsmul_eq_mul] using hsub_sum
      _ ≤ (((oddEvenPrimes N0 N1).card : ℝ) + 4 * Real.sqrt (N1 : ℝ)) * Real.log (N1 : ℝ) :=
          mul_le_mul_of_nonneg_right hcard_le (by linarith)
      _ = _ := by ring
  linarith only [hS_all_lo, hlog_bd]

private lemma sum_rpow_neg_three_quarters_le (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
  induction N with
  | zero => simp
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; norm_num
    · have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep : ((m + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) ≤
          4 * (((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) - (m : ℝ) ^ (1 / 4 : ℝ)) := by
        set a : ℝ := ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)
        set b : ℝ := (m : ℝ) ^ (1 / 4 : ℝ)
        have ha_pos : 0 < a := Real.rpow_pos_of_pos (by positivity) _
        have hb_nn : 0 ≤ b := Real.rpow_nonneg (by positivity) _
        have hba : b ≤ a := Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ m) (by norm_num)
        have ha4 : a ^ 4 = ((m + 1 : ℕ) : ℝ) := by
          dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        have hb4 : b ^ 4 = (m : ℝ) := by
          dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        have hdiff : (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) = 1 := by
          have : (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) = a ^ 4 - b ^ 4 := by ring
          rw [this, ha4, hb4]; push_cast; ring
        have hsum_le : a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 ≤ 4 * a ^ 3 := by
          have h1 : b ^ 2 ≤ a ^ 2 := by nlinarith
          have h2 : b ^ 3 ≤ a ^ 3 := by nlinarith
          nlinarith
        have ha3_eq : ((m + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) * a ^ 3 = 1 := by
          dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
          norm_num
        have hprod : 1 ≤ (a - b) * (4 * a ^ 3) := hdiff ▸ mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.2 hba)
        have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)))
        have hrhs : ((m + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) * ((a - b) * (4 * a ^ 3)) = 4 * (a - b) := by
          calc _ = 4 * (a - b) * (((m + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) * a ^ 3) := by ring
            _ = 4 * (a - b) := by rw [ha3_eq, mul_one]
        linarith
      linarith

private lemma sum_rpow_neg_seven_quarters_le (D N : ℕ) (hD : 1 ≤ D) :
    ∑ d ∈ Finset.Ioc D N, (d : ℝ) ^ (-(7 / 4 : ℝ)) ≤ 11 * (D : ℝ) ^ (-(3 / 4 : ℝ)) := by
  by_cases hDN : N ≤ D
  · have hemp : Finset.Ioc D N = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; positivity
  · push_neg at hDN
    have hstep : ∀ d : ℕ, 2 ≤ d →
        (d : ℝ) ^ (-(7 / 4 : ℝ)) ≤ 11 * (((d - 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) - (d : ℝ) ^ (-(3 / 4 : ℝ))) := by
      intro d hd2
      set u : ℝ := ((d - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))
      set v : ℝ := (d : ℝ) ^ (-(1 / 4 : ℝ))
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
      have hv_pos : 0 < v := Real.rpow_pos_of_pos hd_pos _
      have hu_pos : 0 < u := Real.rpow_pos_of_pos hd1_pos _
      have hvu : v ≤ u := by
        dsimp only [u, v]
        rw [Real.rpow_neg hd_pos.le, Real.rpow_neg hd1_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hd1_pos _)
          (Real.rpow_le_rpow hd1_pos.le (by exact_mod_cast (by omega : d - 1 ≤ d)) (by norm_num))
      have hu4 : u ^ 4 = ((d - 1 : ℕ) : ℝ)⁻¹ := by
        dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hd1_pos.le]; norm_num; exact Real.rpow_neg_one _
      have hv4 : v ^ 4 = (d : ℝ)⁻¹ := by
        dsimp only [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num; exact Real.rpow_neg_one _
      have hu3 : u ^ 3 = ((d - 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := by
        dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hd1_pos.le]; norm_num
      have hv3 : v ^ 3 = (d : ℝ) ^ (-(3 / 4 : ℝ)) := by
        dsimp only [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
      have hv7 : v ^ 7 = (d : ℝ) ^ (-(7 / 4 : ℝ)) := by
        dsimp only [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
      have hu_le2v : u ≤ 2 * v := by
        have h4 : u ^ 4 ≤ (2 * v) ^ 4 := by
          rw [hu4, mul_pow, hv4]
          have h2 : (d : ℝ) ≤ 16 * ((d - 1 : ℕ) : ℝ) := by
            have : d ≤ 16 * (d - 1) := by omega
            exact_mod_cast this
          have hinv : ((d - 1 : ℕ) : ℝ)⁻¹ ≤ 16 * (d : ℝ)⁻¹ := by
            rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hd1_pos hd_pos]; linarith
          linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
        by_contra hlt; push_neg at hlt
        have : (2 * v) ^ 4 < u ^ 4 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
        linarith
      have hdiff4 : v ^ 8 ≤ u ^ 4 - v ^ 4 := by
        rw [hu4, hv4, show v ^ 8 = (v ^ 4) ^ 2 by ring, hv4]
        have hsub : ((d - 1 : ℕ) : ℝ)⁻¹ - (d : ℝ)⁻¹ = 1 / (((d - 1 : ℕ) : ℝ) * (d : ℝ)) := by
          have : (d : ℝ) - ((d - 1 : ℕ) : ℝ) = 1 := by
            have : (d - 1 : ℕ) + 1 = d := by omega
            have hR : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast this
            linarith
          field_simp [hd1_pos.ne', hd_pos.ne']; linarith
        rw [hsub, inv_pow, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) (by
          have : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : d - 1 ≤ d)
          nlinarith)
      have hid : (u ^ 3 - v ^ 3) * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3) =
          (u ^ 4 - v ^ 4) * (u ^ 2 + u * v + v ^ 2) := by ring
      have hhi : u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3 ≤ 32 * v ^ 3 := by
        have h1 : u ^ 2 ≤ 4 * v ^ 2 := by nlinarith
        have h2 : u ^ 3 ≤ 8 * v ^ 3 := by nlinarith
        nlinarith
      have hlo : 3 * v ^ 2 ≤ u ^ 2 + u * v + v ^ 2 := by nlinarith
      have hu3v3 : 0 ≤ u ^ 3 - v ^ 3 := sub_nonneg.2 (pow_le_pow_left₀ hv_pos.le hvu 3)
      have h1 : 3 * v ^ 10 ≤ (u ^ 3 - v ^ 3) * (32 * v ^ 3) := by
        calc 3 * v ^ 10 = v ^ 8 * (3 * v ^ 2) := by ring
          _ ≤ (u ^ 4 - v ^ 4) * (u ^ 2 + u * v + v ^ 2) := mul_le_mul hdiff4 hlo (by positivity) (by nlinarith [pow_nonneg hv_pos.le 8])
          _ = (u ^ 3 - v ^ 3) * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3) := hid.symm
          _ ≤ (u ^ 3 - v ^ 3) * (32 * v ^ 3) := mul_le_mul_of_nonneg_left hhi hu3v3
      have h2 : 3 * v ^ 7 ≤ 32 * (u ^ 3 - v ^ 3) := by
        have hv3_pos : 0 < v ^ 3 := pow_pos hv_pos 3
        nlinarith [show 3 * v ^ 10 = (3 * v ^ 7) * v ^ 3 by ring,
                   show (u ^ 3 - v ^ 3) * (32 * v ^ 3) = (32 * (u ^ 3 - v ^ 3)) * v ^ 3 by ring]
      rw [← hv7, ← hu3, ← hv3]; linarith
    have htel : ∀ k : ℕ, ∑ d ∈ Finset.Ioc D (D + k),
        (((d - 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) - (d : ℝ) ^ (-(3 / 4 : ℝ))) =
        (D : ℝ) ^ (-(3 / 4 : ℝ)) - ((D + k : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := by
      intro k; induction k with
      | zero => rw [add_zero, Finset.Ioc_eq_empty (lt_irrefl D)]; simp
      | succ m ih =>
        have hI : Finset.Ioc D (D + (m + 1)) = insert (D + (m + 1)) (Finset.Ioc D (D + m)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), ih]
        have hsub : D + (m + 1) - 1 = D + m := by omega
        rw [hsub]; ring
    calc ∑ d ∈ Finset.Ioc D N, (d : ℝ) ^ (-(7 / 4 : ℝ))
        ≤ ∑ d ∈ Finset.Ioc D N, 11 * (((d - 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) - (d : ℝ) ^ (-(3 / 4 : ℝ))) :=
          Finset.sum_le_sum fun d hd => hstep d (by have := (Finset.mem_Ioc.1 hd).1; omega)
      _ = 11 * ∑ d ∈ Finset.Ioc D N, (((d - 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) - (d : ℝ) ^ (-(3 / 4 : ℝ))) := by
          rw [← Finset.mul_sum]
      _ = 11 * ((D : ℝ) ^ (-(3 / 4 : ℝ)) - (N : ℝ) ^ (-(3 / 4 : ℝ))) := by
          congr 1; have hres := htel (N - D); rwa [show D + (N - D) = N by omega] at hres
      _ ≤ 11 * (D : ℝ) ^ (-(3 / 4 : ℝ)) := by
          have : 0 ≤ (N : ℝ) ^ (-(3 / 4 : ℝ)) := by positivity
          linarith

/-- **Pair-Sum Average Bound (`TypeIIGrhPairAvgMain`)**:
Combines `pairSingSeries_mul_pairV2_eq_sum`, `oddEvenPrimes_dvd_det_card_le` (`d ≤ (log N0)^6`),
`euler_prod_pairDivG_le`, `card_gBall_dvd_det_le` (`d > (log N0)^6`), and `pairDivG_le_two_divisors`. -/
theorem pair_sum_avg_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N_min : ℕ, 1000 ≤ N_min ∧ ∀ (z_sieve N0 N1 : ℕ),
      4 ≤ z_sieve → N_min ≤ N0 → N0 < N1 → N1 ≤ 2 * N0 →
      let Z := oddEvenPrimes N0 N1
      ∑ z1 ∈ Z, ∑ z2 ∈ Z.filter (fun z2 => z1.re * z2.im - z1.im * z2.re ≠ 0),
        pairSingSeries (z1.re * z2.im - z1.im * z2.re).natAbs *
          pairV2 z_sieve (z1.re * z2.im - z1.im * z2.re).natAbs ≤
        (Z.card : ℝ) * (2 * ((N1 - N0 : ℕ) : ℝ) / Real.log (N0 : ℝ)) *
          (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * Real.exp (4 / Real.sqrt (z_sieve : ℝ)) +
        C * (Z.card : ℝ) * ((N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (9 / 2 : ℝ) + (N1 : ℝ) ^ (3 / 4 : ℝ)) := by
  obtain ⟨Csw, hCsw, hcard⟩ := oddEvenPrimes_dvd_det_card_le
  obtain ⟨Cd, hCd, hdiv⟩ := card_divisors_le_rpow (ε := 1 / 4) (by norm_num)
  have hev_strict : ∀ᶠ x : ℝ in atTop, 2 * (Real.log x) ^ (6 : ℕ) < x := by
    have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 6 by norm_num)
    have h2 := h1.bound (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [h2, eventually_ge_atTop (4 : ℝ)] with x hx hx4
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hx_pos : 0 < x := by linarith
    rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (by positivity)] at hx
    have hpow : (Real.log x) ^ (6 : ℕ) ≤ ((1 / 2 : ℝ) * x ^ (1 / 6 : ℝ)) ^ (6 : ℕ) := pow_le_pow_left₀ hlog_pos.le hx 6
    have hxpow : ((1 / 2 : ℝ) * x ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = (1 / 64 : ℝ) * x := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 6 : ℝ)) 6, ← Real.rpow_mul hx_pos.le]; norm_num
    linarith
  rw [Filter.eventually_atTop] at hev_strict
  obtain ⟨X_min, hX_min⟩ := hev_strict
  let N_min : ℕ := max 1000 ⌈X_min⌉₊
  refine ⟨2 * Cd * Csw + 352 * Cd + 1, by positivity, N_min, le_max_left _ _, fun z_sieve N0 N1 hz hN0 hN01 hN1_2 => ?_⟩
  intro Z
  have hN0_1000 : 1000 ≤ N0 := (le_max_left 1000 ⌈X_min⌉₊).trans hN0
  have hlogN0_4 : (4 : ℝ) ≤ Real.log (N0 : ℝ) := by
    have h64 : (64 : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast (by omega : 64 ≤ N0)
    have hl64 : (4 : ℝ) ≤ Real.log 64 := by
      rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith [Real.log_two_gt_d9]
    exact hl64.trans (Real.log_le_log (by norm_num) h64)
  have hlog_pos : 0 < Real.log (N0 : ℝ) := by linarith
  set D : ℕ := ⌊(Real.log (N0 : ℝ)) ^ (6 : ℕ)⌋₊
  have hD_ge1 : 1 ≤ D := Nat.floor_pos.2 (by
    have : (1 : ℝ) ≤ (4 : ℝ) ^ 6 := by norm_num
    exact this.trans (pow_le_pow_left₀ (by norm_num) hlogN0_4 6))
  have hD_le_log : (D : ℝ) ≤ (Real.log (N0 : ℝ)) ^ (6 : ℕ) := Nat.floor_le (by positivity)
  have hD_ge_half : (Real.log (N0 : ℝ)) ^ (6 : ℕ) / 2 ≤ (D : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((Real.log (N0 : ℝ)) ^ (6 : ℕ))
    have h46 : (2 : ℝ) ≤ (Real.log (N0 : ℝ)) ^ (6 : ℕ) := by
      have : (2 : ℝ) ≤ (4 : ℝ) ^ 6 := by norm_num
      exact this.trans (pow_le_pow_left₀ (by norm_num) hlogN0_4 6)
    linarith
  have hD_lt_N0 : D < N0 := by
    have hXle : X_min ≤ (N0 : ℝ) := (Nat.le_ceil X_min).trans (by exact_mod_cast (le_max_right 1000 ⌈X_min⌉₊).trans hN0)
    have hlt := hX_min (N0 : ℝ) hXle
    have : (D : ℝ) < (N0 : ℝ) := by linarith [hD_le_log, pow_nonneg hlog_pos.le 6]
    exact_mod_cast this
  have hV2_le1 : pairV2 z_sieve 1 ≤ 1 := by
    unfold pairV2
    have hgen : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) → ∏ i ∈ s, f i ≤ 1 := by
      intro s f hf; induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha]
        have ha' := hf a (Finset.mem_insert_self a t)
        have htnn : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => (hf i (Finset.mem_insert_of_mem hi)).1
        exact mul_le_one₀ ha'.2 htnn (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine hgen _ _ fun p hp => ?_
    have hpr := (Finset.mem_filter.1 hp).2.1
    have h4 := (Finset.mem_filter.1 hp).2.2
    rw [ite_eq_right_iff.2 fun h => absurd h hpr.not_dvd_one]
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := hpr.two_le; omega : 5 ≤ p)
    have h1 : 1 - 2 / ((p : ℝ) - 1) = ((p : ℝ) - 3) / ((p : ℝ) - 1) := by
      field_simp [(show (p : ℝ) - 1 ≠ 0 by linarith)]; ring
    have h2 : 0 ≤ 2 / ((p : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
    exact ⟨by rw [h1]; exact div_nonneg (by linarith) (by linarith), by linarith⟩
  have hV2_nn : 0 ≤ pairV2 z_sieve 1 := by
    unfold pairV2
    refine Finset.prod_nonneg fun p hp => ?_
    have hpr := (Finset.mem_filter.1 hp).2.1
    have h4 := (Finset.mem_filter.1 hp).2.2
    rw [ite_eq_right_iff.2 fun h => absurd h hpr.not_dvd_one]
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := hpr.two_le; omega : 5 ≤ p)
    have : 1 - 2 / ((p : ℝ) - 1) = ((p : ℝ) - 3) / ((p : ℝ) - 1) := by
      field_simp [(show (p : ℝ) - 1 ≠ 0 by linarith)]; ring
    rw [this]; exact div_nonneg (by linarith) (by linarith)
  -- Pointwise bound for each fixed z1 ∈ Z!
  have hpt : ∀ z1 ∈ Z,
      ∑ z2 ∈ Z.filter (fun z2 => z1.re * z2.im - z1.im * z2.re ≠ 0),
        pairSingSeries (z1.re * z2.im - z1.im * z2.re).natAbs *
          pairV2 z_sieve (z1.re * z2.im - z1.im * z2.re).natAbs ≤
        (2 * ((N1 - N0 : ℕ) : ℝ) / Real.log (N0 : ℝ)) *
          (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * Real.exp (4 / Real.sqrt (z_sieve : ℝ)) +
        (2 * Cd * Csw + 352 * Cd + 1) * ((N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (9 / 2 : ℝ) + (N1 : ℝ) ^ (3 / 4 : ℝ)) := by
    intro z1 hz1
    have hz1_info := mem_oddEvenPrimes.1 hz1
    set S_odd := (Finset.Icc 1 N1).filter (fun d => Squarefree d ∧ d % 2 = 1)
    set S_A := (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ d % 2 = 1)
    set S_B := (Finset.Ioc D N1).filter (fun d => Squarefree d ∧ d % 2 = 1)
    -- Step 1: Expand via pairSingSeries_mul_pairV2_eq_sum and swap ∑_{z2} and ∑_{d}!
    have hexpand : ∑ z2 ∈ Z.filter (fun z2 => z1.re * z2.im - z1.im * z2.re ≠ 0),
          pairSingSeries (z1.re * z2.im - z1.im * z2.re).natAbs *
            pairV2 z_sieve (z1.re * z2.im - z1.im * z2.re).natAbs ≤
        pairV2 z_sieve 1 * ∑ d ∈ S_odd, pairDivG z_sieve d *
          ((Z.filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)).card : ℝ) := by
      have hrew : ∑ z2 ∈ Z.filter (fun z2 => z1.re * z2.im - z1.im * z2.re ≠ 0),
            pairSingSeries (z1.re * z2.im - z1.im * z2.re).natAbs *
              pairV2 z_sieve (z1.re * z2.im - z1.im * z2.re).natAbs =
          pairV2 z_sieve 1 * ∑ z2 ∈ Z.filter (fun z2 => z1.re * z2.im - z1.im * z2.re ≠ 0),
            ∑ d ∈ S_odd.filter (fun d : ℕ => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re), pairDivG z_sieve d := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z2 hz2 => ?_
        have hne : z1.re * z2.im - z1.im * z2.re ≠ 0 := (Finset.mem_filter.1 hz2).2
        have hΔ1 : 1 ≤ (z1.re * z2.im - z1.im * z2.re).natAbs :=
          Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 hne)
        have hΔ_le : (z1.re * z2.im - z1.im * z2.re).natAbs ≤ N1 := by
          have hz2_info := mem_oddEvenPrimes.1 (Finset.mem_filter.1 hz2).1
          have hsq : ((z1.re * z2.im - z1.im * z2.re).natAbs : ℤ) ^ 2 ≤ (N1 : ℤ) ^ 2 := by
            rw [Int.natAbs_sq]
            have hid : (z1.re * z2.im - z1.im * z2.re) ^ 2 + (z1.re * z2.re + z1.im * z2.im) ^ 2 =
                (z1.re ^ 2 + z1.im ^ 2) * (z2.re ^ 2 + z2.im ^ 2) := by ring
            have hgn1 : z1.re ^ 2 + z1.im ^ 2 ≤ (N1 : ℤ) := by rw [← gnorm_eq_int]; exact_mod_cast hz1_info.2.2.1
            have hgn2 : z2.re ^ 2 + z2.im ^ 2 ≤ (N1 : ℤ) := by rw [← gnorm_eq_int]; exact_mod_cast hz2_info.2.2.1
            nlinarith [sq_nonneg (z1.re * z2.re + z1.im * z2.im), sq_nonneg z1.re, sq_nonneg z1.im,
              sq_nonneg z2.re, sq_nonneg z2.im]
          have hsqN : (z1.re * z2.im - z1.im * z2.re).natAbs ^ 2 ≤ N1 ^ 2 := by exact_mod_cast hsq
          nlinarith
        rw [pairSingSeries_mul_pairV2_eq_sum z_sieve _ hΔ1]
        congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext d; simp only [S_odd, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc, Int.natCast_dvd]
        constructor
        · rintro ⟨⟨hdvd, _⟩, hsf, hodd⟩
          have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hdvd; omega
          exact ⟨⟨⟨hd1, (Nat.le_of_dvd (by omega) hdvd).trans hΔ_le⟩, hsf, hodd⟩, hdvd⟩
        · rintro ⟨⟨⟨_, _⟩, hsf, hodd⟩, hdvd⟩
          exact ⟨⟨hdvd, by omega⟩, hsf, hodd⟩
      rw [hrew]
      refine mul_le_mul_of_nonneg_left ?_ hV2_nn
      calc ∑ z2 ∈ Z.filter (fun z2 => z1.re * z2.im - z1.im * z2.re ≠ 0),
              ∑ d ∈ S_odd.filter (fun d : ℕ => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re), pairDivG z_sieve d
          = ∑ d ∈ S_odd, pairDivG z_sieve d *
              (((Z.filter (fun z2 => z1.re * z2.im - z1.im * z2.re ≠ 0)).filter
                (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)).card : ℝ) := by
            conv_lhs => arg 2; ext z2; rw [Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ d ∈ S_odd, pairDivG z_sieve d *
              ((Z.filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)).card : ℝ) :=
            Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
              (by exact_mod_cast Finset.card_le_card (fun z2 hz2 => by
                rcases Finset.mem_filter.1 hz2 with ⟨h1, h2⟩
                exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h1).1, h2⟩))
              (pairDivG_nonneg z_sieve d (Finset.mem_filter.1 hd).2.2)
    -- Step 2: Split S_odd = S_A ∪ S_B!
    have hsplit_S : ∑ d ∈ S_odd, pairDivG z_sieve d *
          ((Z.filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)).card : ℝ) =
        (∑ d ∈ S_A, pairDivG z_sieve d * ((Z.filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)).card : ℝ)) +
        (∑ d ∈ S_B, pairDivG z_sieve d * ((Z.filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)).card : ℝ)) := by
      rw [← Finset.sum_union]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext d; simp only [S_odd, S_A, S_B, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hs⟩
          by_cases h : d ≤ D
          · left; exact ⟨⟨h1, h⟩, hs⟩
          · right; exact ⟨⟨by omega, h2⟩, hs⟩
        · rintro (⟨⟨h1, h2⟩, hs⟩ | ⟨⟨h1, h2⟩, hs⟩) <;> exact ⟨⟨by omega, by omega⟩, hs⟩
      · rw [Finset.disjoint_left]; intro d h1 h2
        simp only [S_A, S_B, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    -- Step 3: Range A bound via oddEvenPrimes_dvd_det_card_le + euler_prod_pairDivG_le!
    have hRangeA : pairV2 z_sieve 1 * ∑ d ∈ S_A, pairDivG z_sieve d *
          ((Z.filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)).card : ℝ) ≤
        (2 * ((N1 - N0 : ℕ) : ℝ) / Real.log (N0 : ℝ)) *
          (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * Real.exp (4 / Real.sqrt (z_sieve : ℝ)) +
        2 * Cd * Csw * ((N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (9 / 2 : ℝ)) := by
      have htermA : ∀ d ∈ S_A, pairDivG z_sieve d *
            ((Z.filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)).card : ℝ) ≤
          (2 * ((N1 - N0 : ℕ) : ℝ) / Real.log (N0 : ℝ)) *
            (pairDivG z_sieve d * ((d.totient : ℝ) / (gPhi (d : GaussianInt) : ℝ))) +
          pairDivG z_sieve d * (d.totient : ℝ) * (Csw * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (17 : ℝ)) := by
        intro d hd
        rcases Finset.mem_filter.1 hd with ⟨hdI, hsf, hodd⟩
        rcases Finset.mem_Icc.1 hdI with ⟨hd1, hdD⟩
        have hd_log : 4 * (d : ℝ) ^ 2 ≤ (Real.log (N0 : ℝ)) ^ (13 : ℝ) := by
          have hdR : (d : ℝ) ≤ (Real.log (N0 : ℝ)) ^ (6 : ℕ) := (by exact_mod_cast hdD : (d : ℝ) ≤ (D : ℝ)).trans hD_le_log
          calc 4 * (d : ℝ) ^ 2 ≤ Real.log (N0 : ℝ) * ((Real.log (N0 : ℝ)) ^ (6 : ℕ)) ^ 2 :=
                mul_le_mul hlogN0_4 (pow_le_pow_left₀ (by positivity) hdR 2) (by positivity) hlog_pos.le
            _ = (Real.log (N0 : ℝ)) ^ (13 : ℕ) := by ring
            _ = (Real.log (N0 : ℝ)) ^ (13 : ℝ) := by
                rw [show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hc := hcard N0 N1 d z1 (by omega) hN01 hd1 hsf hodd (by omega) hd_log hz1
        have hdiv_log : ((Z.filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)).card : ℝ) ≤
            (2 * ((N1 - N0 : ℕ) : ℝ) / Real.log (N0 : ℝ)) * ((d.totient : ℝ) / (gPhi (d : GaussianInt) : ℝ)) +
            (d.totient : ℝ) * (Csw * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (17 : ℝ)) := by
          rw [← le_div_iff₀ hlog_pos] at hc
          have heq : (2 * ((N1 - N0 : ℕ) : ℝ) * ((d.totient : ℝ) / (gPhi (d : GaussianInt) : ℝ)) +
              Csw * (d.totient : ℝ) * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (16 : ℝ)) / Real.log (N0 : ℝ) =
              (2 * ((N1 - N0 : ℕ) : ℝ) / Real.log (N0 : ℝ)) * ((d.totient : ℝ) / (gPhi (d : GaussianInt) : ℝ)) +
              (d.totient : ℝ) * (Csw * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (17 : ℝ)) := by
            have h17 : (Real.log (N0 : ℝ)) ^ (16 : ℝ) * Real.log (N0 : ℝ) = (Real.log (N0 : ℝ)) ^ (17 : ℝ) := by
              conv_lhs => rhs; rw [← Real.rpow_one (Real.log (N0 : ℝ))]
              rw [← Real.rpow_add hlog_pos]; norm_num
            rw [← h17]; field_simp [hlog_pos.ne', (Real.rpow_pos_of_pos hlog_pos 16).ne']
          linarith only [hc, heq]
        have hmul := mul_le_mul_of_nonneg_left hdiv_log (pairDivG_nonneg z_sieve d hodd)
        linarith only [hmul, show pairDivG z_sieve d * ((2 * ((N1 - N0 : ℕ) : ℝ) / Real.log (N0 : ℝ)) *
              ((d.totient : ℝ) / (gPhi (d : GaussianInt) : ℝ)) +
              (d.totient : ℝ) * (Csw * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (17 : ℝ))) =
            (2 * ((N1 - N0 : ℕ) : ℝ) / Real.log (N0 : ℝ)) *
              (pairDivG z_sieve d * ((d.totient : ℝ) / (gPhi (d : GaussianInt) : ℝ))) +
            pairDivG z_sieve d * (d.totient : ℝ) * (Csw * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (17 : ℝ)) by ring]
      have hsum_err : ∑ d ∈ S_A, pairDivG z_sieve d * (d.totient : ℝ) ≤ 2 * Cd * (Real.log (N0 : ℝ)) ^ (15 / 2 : ℝ) := by
        calc ∑ d ∈ S_A, pairDivG z_sieve d * (d.totient : ℝ)
            ≤ ∑ _d ∈ Finset.Icc 1 D, (2 * Cd * (D : ℝ) ^ (1 / 4 : ℝ)) := by
              refine (Finset.sum_le_sum fun d hd => ?_).trans
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
              rcases Finset.mem_filter.1 hd with ⟨hdI, hsf, hodd⟩
              rcases Finset.mem_Icc.1 hdI with ⟨hd1, hdD⟩
              have hg := pairDivG_le_two_divisors z_sieve d hd1 hsf hodd
              have htau := hdiv d hd1
              have hphi : (d.totient : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
              have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
              calc pairDivG z_sieve d * (d.totient : ℝ)
                  ≤ (2 * ((Nat.divisors d).card : ℝ) / (d : ℝ)) * (d : ℝ) :=
                    mul_le_mul hg hphi (by positivity) (by positivity)
                _ = 2 * ((Nat.divisors d).card : ℝ) := div_mul_cancel₀ _ hd_pos.ne'
                _ ≤ 2 * (Cd * (d : ℝ) ^ (1 / 4 : ℝ)) := by linarith
                _ ≤ 2 * Cd * (D : ℝ) ^ (1 / 4 : ℝ) := by
                    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hdD) (by norm_num)) hCd.le) (by norm_num)
          _ = 2 * Cd * (D : ℝ) ^ (5 / 4 : ℝ) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
              have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_ge1
              calc (D : ℝ) * (2 * Cd * (D : ℝ) ^ (1 / 4 : ℝ))
                  = 2 * Cd * ((D : ℝ) ^ (1 : ℝ) * (D : ℝ) ^ (1 / 4 : ℝ)) := by rw [Real.rpow_one]; ring
                _ = 2 * Cd * (D : ℝ) ^ (5 / 4 : ℝ) := by rw [← Real.rpow_add hD_pos]; norm_num
          _ ≤ 2 * Cd * ((Real.log (N0 : ℝ)) ^ (6 : ℕ)) ^ (5 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hD_le_log (by norm_num)) (by positivity)
          _ = 2 * Cd * (Real.log (N0 : ℝ)) ^ (15 / 2 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; norm_num
      have herr_A : pairV2 z_sieve 1 * ((∑ d ∈ S_A, pairDivG z_sieve d * (d.totient : ℝ)) *
            (Csw * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (17 : ℝ))) ≤
          2 * Cd * Csw * ((N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (9 / 2 : ℝ)) := by
        have h1 : (∑ d ∈ S_A, pairDivG z_sieve d * (d.totient : ℝ)) *
            (Csw * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (17 : ℝ)) ≤
            2 * Cd * Csw * ((N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (9 / 2 : ℝ)) := by
          have hpow : (Real.log (N0 : ℝ)) ^ (15 / 2 : ℝ) / (Real.log (N0 : ℝ)) ^ (17 : ℝ) ≤
              1 / (Real.log (N0 : ℝ)) ^ (9 / 2 : ℝ) := by
            rw [← Real.rpow_sub hlog_pos, one_div, ← Real.rpow_neg hlog_pos.le]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          calc _ ≤ (2 * Cd * (Real.log (N0 : ℝ)) ^ (15 / 2 : ℝ)) * (Csw * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (17 : ℝ)) :=
                mul_le_mul_of_nonneg_right hsum_err (by positivity)
            _ = 2 * Cd * Csw * (N1 : ℝ) * ((Real.log (N0 : ℝ)) ^ (15 / 2 : ℝ) / (Real.log (N0 : ℝ)) ^ (17 : ℝ)) := by ring
            _ ≤ 2 * Cd * Csw * (N1 : ℝ) * (1 / (Real.log (N0 : ℝ)) ^ (9 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hpow (by positivity)
            _ = _ := by ring
        calc _ ≤ 1 * ((∑ d ∈ S_A, pairDivG z_sieve d * (d.totient : ℝ)) *
              (Csw * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (17 : ℝ))) :=
              mul_le_mul_of_nonneg_right hV2_le1 (mul_nonneg (Finset.sum_nonneg fun d hd =>
                mul_nonneg (pairDivG_nonneg z_sieve d (Finset.mem_filter.1 hd).2.2) (by positivity)) (by positivity))
          _ = _ := one_mul _
          _ ≤ _ := h1
      have hmain_A := mul_le_mul_of_nonneg_left (euler_prod_pairDivG_le z_sieve D hz hD_ge1)
        (show 0 ≤ 2 * ((N1 - N0 : ℕ) : ℝ) / Real.log (N0 : ℝ) by positivity)
      calc pairV2 z_sieve 1 * ∑ d ∈ S_A, pairDivG z_sieve d *
              ((Z.filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)).card : ℝ)
          ≤ pairV2 z_sieve 1 * ((2 * ((N1 - N0 : ℕ) : ℝ) / Real.log (N0 : ℝ)) *
                (∑ d ∈ S_A, pairDivG z_sieve d * ((d.totient : ℝ) / (gPhi (d : GaussianInt) : ℝ))) +
              (∑ d ∈ S_A, pairDivG z_sieve d * (d.totient : ℝ)) *
                (Csw * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (17 : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ hV2_nn
            calc _ ≤ ∑ d ∈ S_A, ((2 * ((N1 - N0 : ℕ) : ℝ) / Real.log (N0 : ℝ)) *
                    (pairDivG z_sieve d * ((d.totient : ℝ) / (gPhi (d : GaussianInt) : ℝ))) +
                  pairDivG z_sieve d * (d.totient : ℝ) * (Csw * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (17 : ℝ))) :=
                  Finset.sum_le_sum htermA
              _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = (2 * ((N1 - N0 : ℕ) : ℝ) / Real.log (N0 : ℝ)) *
              (pairV2 z_sieve 1 * ∑ d ∈ S_A, pairDivG z_sieve d * ((d.totient : ℝ) / (gPhi (d : GaussianInt) : ℝ))) +
            pairV2 z_sieve 1 * ((∑ d ∈ S_A, pairDivG z_sieve d * (d.totient : ℝ)) *
              (Csw * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (17 : ℝ))) := by ring
        _ ≤ _ := by
            have := add_le_add hmain_A herr_A
            linarith only [this, show (2 * ((N1 - N0 : ℕ) : ℝ) / Real.log (N0 : ℝ)) *
              ((sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * Real.exp (4 / Real.sqrt (z_sieve : ℝ))) =
              (2 * ((N1 - N0 : ℕ) : ℝ) / Real.log (N0 : ℝ)) * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) *
                Real.exp (4 / Real.sqrt (z_sieve : ℝ)) by ring]
    -- Step 4: Range B bound via card_gBall_dvd_det_le + pairDivG_le_two_divisors!
    have hRangeB : pairV2 z_sieve 1 * ∑ d ∈ S_B, pairDivG z_sieve d *
          ((Z.filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)).card : ℝ) ≤
        352 * Cd * ((N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (9 / 2 : ℝ) + (N1 : ℝ) ^ (3 / 4 : ℝ)) := by
      have htermB : ∀ d ∈ S_B, pairDivG z_sieve d *
            ((Z.filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)).card : ℝ) ≤
          8 * Cd * (N1 : ℝ) * (d : ℝ) ^ (-(7 / 4 : ℝ)) +
          42 * Cd * Real.sqrt (N1 : ℝ) * (d : ℝ) ^ (-(3 / 4 : ℝ)) := by
        intro d hd
        rcases Finset.mem_filter.1 hd with ⟨hdI, hsf, hodd⟩
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.1 hdI).1; omega
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        have hsubB : Z.filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re) ⊆
            (gBall N1).filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re) := fun z2 hz2 => by
          rcases Finset.mem_filter.1 hz2 with ⟨hZ, hdv⟩
          exact Finset.mem_filter.2 ⟨mem_gBall.2 (mem_oddEvenPrimes.1 hZ).2.2.1, hdv⟩
        have hcardB : ((Z.filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)).card : ℝ) ≤
            4 * (N1 : ℝ) / (d : ℝ) + 21 * Real.sqrt (N1 : ℝ) := by
          have h1 : ((Z.filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)).card : ℝ) ≤
              (((gBall N1).filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsubB
          have h2 := card_gBall_dvd_det_le z1 hz1_info.2.2.2.1 N1 d hd1
          have hsq1 : (1 : ℝ) ≤ Real.sqrt (N1 : ℝ) := by
            rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast (by omega : 1 ≤ N1)
          linarith only [h1, h2, hsq1]
        have hgB : pairDivG z_sieve d ≤ 2 * Cd * (d : ℝ) ^ (-(3 / 4 : ℝ)) := by
          have hg := pairDivG_le_two_divisors z_sieve d hd1 hsf hodd
          have htau := hdiv d hd1
          calc pairDivG z_sieve d ≤ 2 * (Cd * (d : ℝ) ^ (1 / 4 : ℝ)) / (d : ℝ) :=
                hg.trans (div_le_div_of_nonneg_right (by linarith) hd_pos.le)
            _ = 2 * Cd * ((d : ℝ) ^ (1 / 4 : ℝ) / (d : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
            _ = 2 * Cd * (d : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [← Real.rpow_sub hd_pos]; norm_num
        have hpow_div : (d : ℝ) ^ (-(3 / 4 : ℝ)) / (d : ℝ) = (d : ℝ) ^ (-(7 / 4 : ℝ)) := by
          conv_lhs => rhs; rw [← Real.rpow_one (d : ℝ)]
          rw [← Real.rpow_sub hd_pos]; norm_num
        calc pairDivG z_sieve d * ((Z.filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)).card : ℝ)
            ≤ (2 * Cd * (d : ℝ) ^ (-(3 / 4 : ℝ))) * (4 * (N1 : ℝ) / (d : ℝ) + 21 * Real.sqrt (N1 : ℝ)) :=
              mul_le_mul hgB hcardB (by positivity) (by positivity)
          _ = 8 * Cd * (N1 : ℝ) * ((d : ℝ) ^ (-(3 / 4 : ℝ)) / (d : ℝ)) +
              42 * Cd * Real.sqrt (N1 : ℝ) * (d : ℝ) ^ (-(3 / 4 : ℝ)) := by ring
          _ = _ := by rw [hpow_div]
      have hD_pow : (D : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 2 / (Real.log (N0 : ℝ)) ^ (9 / 2 : ℝ) := by
        have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_ge1
        have h2 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 / 4 : ℝ) ≤ 1)
        rw [Real.rpow_neg hD_pos.le, ← one_div]
        calc 1 / (D : ℝ) ^ (3 / 4 : ℝ)
            ≤ 1 / ((Real.log (N0 : ℝ)) ^ (6 : ℕ) / 2) ^ (3 / 4 : ℝ) :=
              one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow (by positivity) hD_ge_half (by norm_num))
          _ = (2 : ℝ) ^ (3 / 4 : ℝ) / ((Real.log (N0 : ℝ)) ^ (6 : ℕ)) ^ (3 / 4 : ℝ) := by
              rw [Real.div_rpow (by positivity) (by norm_num), one_div_div]
          _ = (2 : ℝ) ^ (3 / 4 : ℝ) / (Real.log (N0 : ℝ)) ^ (9 / 2 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; norm_num
          _ ≤ 2 / (Real.log (N0 : ℝ)) ^ (9 / 2 : ℝ) := div_le_div_of_nonneg_right h2 (by positivity)
      have hsumB : ∑ d ∈ S_B, pairDivG z_sieve d *
            ((Z.filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)).card : ℝ) ≤
          352 * Cd * ((N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (9 / 2 : ℝ) + (N1 : ℝ) ^ (3 / 4 : ℝ)) := by
        have hsub1 : S_B ⊆ Finset.Ioc D N1 := Finset.filter_subset _ _
        have hsub2 : S_B ⊆ Finset.Icc 1 N1 := fun d hd => by
          have := Finset.mem_Ioc.1 (Finset.mem_filter.1 hd).1
          exact Finset.mem_Icc.2 ⟨by omega, this.2⟩
        have hsqN1 : Real.sqrt (N1 : ℝ) * (N1 : ℝ) ^ (1 / 4 : ℝ) = (N1 : ℝ) ^ (3 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by exact_mod_cast (by omega : 0 < N1))]; norm_num
        calc _ ≤ ∑ d ∈ S_B, (8 * Cd * (N1 : ℝ) * (d : ℝ) ^ (-(7 / 4 : ℝ)) +
                  42 * Cd * Real.sqrt (N1 : ℝ) * (d : ℝ) ^ (-(3 / 4 : ℝ))) := Finset.sum_le_sum htermB
          _ = 8 * Cd * (N1 : ℝ) * (∑ d ∈ S_B, (d : ℝ) ^ (-(7 / 4 : ℝ))) +
              42 * Cd * Real.sqrt (N1 : ℝ) * (∑ d ∈ S_B, (d : ℝ) ^ (-(3 / 4 : ℝ))) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ 8 * Cd * (N1 : ℝ) * (∑ d ∈ Finset.Ioc D N1, (d : ℝ) ^ (-(7 / 4 : ℝ))) +
              42 * Cd * Real.sqrt (N1 : ℝ) * (∑ d ∈ Finset.Icc 1 N1, (d : ℝ) ^ (-(3 / 4 : ℝ))) :=
              (add_le_add
                (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => by positivity) (by positivity))
                (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => by positivity) (by positivity)))
          _ ≤ 8 * Cd * (N1 : ℝ) * (11 * (D : ℝ) ^ (-(3 / 4 : ℝ))) +
              42 * Cd * Real.sqrt (N1 : ℝ) * (4 * (N1 : ℝ) ^ (1 / 4 : ℝ)) :=
              (add_le_add
                (mul_le_mul_of_nonneg_left (sum_rpow_neg_seven_quarters_le D N1 hD_ge1) (by positivity))
                (mul_le_mul_of_nonneg_left (sum_rpow_neg_three_quarters_le N1) (by positivity)))
          _ ≤ 8 * Cd * (N1 : ℝ) * (11 * (2 / (Real.log (N0 : ℝ)) ^ (9 / 2 : ℝ))) +
              168 * Cd * (N1 : ℝ) ^ (3 / 4 : ℝ) := by
              refine add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (le_of_eq ?_)
              calc 42 * Cd * Real.sqrt (N1 : ℝ) * (4 * (N1 : ℝ) ^ (1 / 4 : ℝ))
                  = 168 * Cd * (Real.sqrt (N1 : ℝ) * (N1 : ℝ) ^ (1 / 4 : ℝ)) := by ring
                _ = 168 * Cd * (N1 : ℝ) ^ (3 / 4 : ℝ) := by rw [hsqN1]
          _ ≤ 352 * Cd * ((N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (9 / 2 : ℝ) + (N1 : ℝ) ^ (3 / 4 : ℝ)) := by
              have hnn1 : 0 ≤ (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (9 / 2 : ℝ) := by positivity
              have hnn2 : 0 ≤ (N1 : ℝ) ^ (3 / 4 : ℝ) := by positivity
              nlinarith only [hCd, hnn1, hnn2,
                show 8 * Cd * (N1 : ℝ) * (11 * (2 / (Real.log (N0 : ℝ)) ^ (9 / 2 : ℝ))) =
                  176 * Cd * ((N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (9 / 2 : ℝ)) by ring]
      calc pairV2 z_sieve 1 * ∑ d ∈ S_B, pairDivG z_sieve d *
              ((Z.filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)).card : ℝ)
          ≤ 1 * ∑ d ∈ S_B, pairDivG z_sieve d *
              ((Z.filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)).card : ℝ) :=
            mul_le_mul_of_nonneg_right hV2_le1 (Finset.sum_nonneg fun d hd =>
              mul_nonneg (pairDivG_nonneg z_sieve d (Finset.mem_filter.1 hd).2.2) (by positivity))
        _ = _ := one_mul _
        _ ≤ _ := hsumB
    -- Combine Range A and Range B!
    have hnn_err1 : 0 ≤ (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (9 / 2 : ℝ) := by positivity
    have hnn_err2 : 0 ≤ (N1 : ℝ) ^ (3 / 4 : ℝ) := by positivity
    have hcomb : pairV2 z_sieve 1 * ∑ d ∈ S_odd, pairDivG z_sieve d *
          ((Z.filter (fun z2 => (d : ℤ) ∣ z1.re * z2.im - z1.im * z2.re)).card : ℝ) ≤
        (2 * ((N1 - N0 : ℕ) : ℝ) / Real.log (N0 : ℝ)) *
          (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * Real.exp (4 / Real.sqrt (z_sieve : ℝ)) +
        (2 * Cd * Csw + 352 * Cd + 1) * ((N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (9 / 2 : ℝ) + (N1 : ℝ) ^ (3 / 4 : ℝ)) := by
      rw [hsplit_S, mul_add]
      have hCC : 0 ≤ 2 * Cd * Csw := by positivity
      have hC352 : 0 ≤ 352 * Cd := by positivity
      nlinarith only [hRangeA, hRangeB, hCC, hC352, hnn_err1, hnn_err2]
    exact hexpand.trans hcomb
  calc ∑ z1 ∈ Z, ∑ z2 ∈ Z.filter (fun z2 => z1.re * z2.im - z1.im * z2.re ≠ 0),
          pairSingSeries (z1.re * z2.im - z1.im * z2.re).natAbs *
            pairV2 z_sieve (z1.re * z2.im - z1.im * z2.re).natAbs
      ≤ ∑ _z1 ∈ Z, ((2 * ((N1 - N0 : ℕ) : ℝ) / Real.log (N0 : ℝ)) *
            (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * Real.exp (4 / Real.sqrt (z_sieve : ℝ)) +
          (2 * Cd * Csw + 352 * Cd + 1) * ((N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (9 / 2 : ℝ) + (N1 : ℝ) ^ (3 / 4 : ℝ))) :=
        Finset.sum_le_sum hpt
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end

end FouvryIwaniec1997

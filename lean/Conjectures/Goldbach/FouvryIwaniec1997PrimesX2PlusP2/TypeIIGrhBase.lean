import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhDispersion

/-!
# Fouvry–Iwaniec (1997): Pillar 3 — GRH Type II Bilinear Dispersion Theorem

Completes Pillar 3 (`typeII_grh_buchstab_bound`):
1. `ballSifted` / `ballSiftedDiv` and the exact 8-to-1 factorization bijection from
   `∑_{p ∈ P_j} siftedSumDiv X p p` into `∑_{w ∈ W0} ∑_{z ∈ Z} Λ(|(w * z).re|)`.
2. Exact 2-to-1 injection from `W0 \ (W_gap ∪ W_diag p)` into `ballSiftedDiv X' p p`
   with `X' = X + X / 25000`.
3. Cauchy–Schwarz + `dispersion_siftedBall` summed over geometric boxes `N_{j+1} = N_j + max 1 (N_j / 50000)`
   covering `[z0, z1)` (`z0 = ⌊X^{8/100}⌋₊`, `z1 = ⌊X^{496/1000}⌋₊`).
-/

open scoped BigOperators Classical
open Filter Topology ArithmeticFunction GaussianChen

namespace FouvryIwaniec1997

/-! ### Section 1: `ballSifted`, `ballSiftedDiv`, and the Exact 8-to-1 Bijection -/

/-- Elements of `oddEvenBall X` whose norm has no prime divisor `< z`. -/
noncomputable def ballSifted (X z : ℕ) : Finset GaussianInt :=
  (oddEvenBall X).filter (fun w => ∀ q : ℕ, Nat.Prime q → q < z → ¬ q ∣ gnorm w)

/-- Elements of `oddEvenBall X` whose norm is divisible by `p` and has no prime divisor `< z`. -/
noncomputable def ballSiftedDiv (X p z : ℕ) : Finset GaussianInt :=
  (oddEvenBall X).filter (fun w => p ∣ gnorm w ∧ ∀ q : ℕ, Nat.Prime q → q < z → ¬ q ∣ gnorm w)

/-- Explicit conjugation ring automorphism on `ℤ[i]`. -/
def gConjHom : GaussianInt ≃+* GaussianInt where
  toFun z := ⟨z.re, -z.im⟩
  invFun z := ⟨z.re, -z.im⟩
  left_inv z := by cases z; simp
  right_inv z := by cases z; simp
  map_mul' a b := by ext <;> simp <;> ring
  map_add' a b := by ext <;> simp <;> ring

lemma gConjHom_gnorm (z : GaussianInt) : gnorm (gConjHom z) = gnorm z := by
  have h1 : (gnorm (gConjHom z) : ℤ) = (gnorm z : ℤ) := by
    rw [gnorm_eq_int, gnorm_eq_int]; simp [gConjHom]
  exact_mod_cast h1

lemma mul_gConjHom_eq_gnorm (z : GaussianInt) : z * gConjHom z = (gnorm z : GaussianInt) := by
  have hgn : (gnorm z : ℤ) = z.re ^ 2 + z.im ^ 2 := gnorm_eq_int z
  ext
  · simp [gConjHom, gmul_re, hgn]; ring
  · simp [gConjHom, gmul_im]; ring

lemma gConjHom_prime_iff (z : GaussianInt) : Prime (gConjHom z) ↔ Prime z := by
  have hc2 : ∀ x : GaussianInt, gConjHom (gConjHom x) = x := fun x => by cases x; simp [gConjHom]
  have hf : ∀ w : GaussianInt, Prime w → Prime (gConjHom w) := fun w hw => by
    refine ⟨fun h0 => hw.1 (by have := congrArg gConjHom h0; simpa [hc2] using this),
      fun hu => hw.2.1 (by
        rcases hu with ⟨u, hu⟩
        refine isUnit_iff_exists_inv.2 ⟨gConjHom u.inv, ?_⟩
        have h1 : gConjHom w * u.inv = 1 := by rw [← hu]; exact u.mul_inv
        have h2 := congrArg gConjHom h1
        simpa [map_mul, hc2] using h2),
      fun a b hab => ?_⟩
    rcases hab with ⟨c, hc⟩
    have h1 : w ∣ gConjHom a * gConjHom b := ⟨gConjHom c, by
      have := congrArg gConjHom hc; simpa [map_mul, hc2] using this⟩
    rcases hw.2.2 _ _ h1 with ⟨t, ht⟩ | ⟨t, ht⟩
    · left; exact ⟨gConjHom t, by have := congrArg gConjHom ht; simpa [map_mul, hc2] using this⟩
    · right; exact ⟨gConjHom t, by have := congrArg gConjHom ht; simpa [map_mul, hc2] using this⟩
  exact ⟨fun h => by simpa [hc2] using hf _ h, hf z⟩

lemma gConjHom_two_dvd_sub_one {z : GaussianInt} (hz : (2 : GaussianInt) ∣ z - 1) :
    (2 : GaussianInt) ∣ gConjHom z - 1 := by
  rw [two_dvd_sub_one_iff] at hz ⊢
  simp only [gConjHom, RingEquiv.coe_mk, Equiv.coe_fn_mk]
  exact ⟨hz.1, by omega⟩

lemma neg_two_dvd_sub_one {z : GaussianInt} (hz : (2 : GaussianInt) ∣ z - 1) :
    (2 : GaussianInt) ∣ -z - 1 := by
  rw [two_dvd_sub_one_iff] at hz ⊢
  change (-z.re) % 2 = 1 ∧ (-z.im) % 2 = 0
  omega

lemma mul_two_dvd_sub_one {a b : GaussianInt} (ha : (2 : GaussianInt) ∣ a - 1)
    (hb : (2 : GaussianInt) ∣ b - 1) : (2 : GaussianInt) ∣ a * b - 1 := by
  have h : a * b - 1 = (a - 1) * b + (b - 1) := by ring
  rw [h]; exact dvd_add (dvd_mul_of_dvd_left ha b) hb

/-- Every rational prime `p ≡ 1 (4)` has an element `z0 ∈ oddEvenPrimes (p - 1) p` such that
`{z0, -z0, gConjHom z0, -gConjHom z0}` are 4 distinct elements of `oddEvenPrimes (p - 1) p`
and `z0`, `gConjHom z0` are non-associated primes with `z0 * gConjHom z0 = p`. -/
lemma oddEvenPrimes_prime_decomp {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1) :
    ∃ z0 : GaussianInt,
      z0 ∈ oddEvenPrimes (p - 1) p ∧
      gConjHom z0 ∈ oddEvenPrimes (p - 1) p ∧
      -z0 ∈ oddEvenPrimes (p - 1) p ∧
      -gConjHom z0 ∈ oddEvenPrimes (p - 1) p ∧
      z0 ≠ -z0 ∧ z0 ≠ gConjHom z0 ∧ z0 ≠ -gConjHom z0 ∧
      -z0 ≠ gConjHom z0 ∧ -z0 ≠ -gConjHom z0 ∧ gConjHom z0 ≠ -gConjHom z0 ∧
      ¬ Associated z0 (gConjHom z0) ∧
      oddEvenPrimes (p - 1) p = {z0, -z0, gConjHom z0, -gConjHom z0} ∧
      (oddEvenPrimes (p - 1) p).card = 4 := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hrep := repPrime_spec hp hp4
  set π := repPrime p
  -- Exactly one of π or I * π satisfies 2 ∣ z - 1 (since gnorm π = p is odd)
  have hpar_π : (π.re % 2 = 1 ∧ π.im % 2 = 0) ∨ (π.re % 2 = 0 ∧ π.im % 2 = 1) := by
    have hgn : (p : ℤ) = π.re ^ 2 + π.im ^ 2 := by rw [← hrep.2, gnorm_eq_int]
    have hodd : (π.re ^ 2 + π.im ^ 2) % 2 = 1 := by omega
    have hr : π.re % 2 = 0 ∨ π.re % 2 = 1 := by omega
    have hi : π.im % 2 = 0 ∨ π.im % 2 = 1 := by omega
    rcases hr with hr | hr <;> rcases hi with hi | hi
    · have h1 : π.re ^ 2 % 2 = 0 := by rw [sq, Int.mul_emod, hr]; norm_num
      have h2 : π.im ^ 2 % 2 = 0 := by rw [sq, Int.mul_emod, hi]; norm_num
      have : (π.re ^ 2 + π.im ^ 2) % 2 = 0 := by rw [Int.add_emod, h1, h2]; norm_num
      omega
    · exact Or.inr ⟨hr, hi⟩
    · exact Or.inl ⟨hr, hi⟩
    · have h1 : π.re ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hr]; norm_num
      have h2 : π.im ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hi]; norm_num
      have : (π.re ^ 2 + π.im ^ 2) % 2 = 0 := by rw [Int.add_emod, h1, h2]; norm_num
      omega
  let z0 : GaussianInt := if π.re % 2 = 1 then π else ⟨0, 1⟩ * π
  have hz0_ass : Associated z0 π := by
    dsimp only [z0]; split_ifs
    · exact Associated.refl _
    · exact ⟨⟨⟨0, -1⟩, ⟨0, 1⟩, by ext <;> simp [gmul_re, gmul_im], by ext <;> simp [gmul_re, gmul_im]⟩, by
        change (⟨0, 1⟩ : GaussianInt) * π * ⟨0, -1⟩ = π; ext <;> simp [gmul_re, gmul_im]⟩
  have hz0_pr : Prime z0 := hz0_ass.prime_iff.2 hrep.1.2
  have hz0_gn : gnorm z0 = p := by
    rcases hz0_ass with ⟨u, hu⟩
    rw [← hrep.2, ← hu, gnorm_mul, (isUnit_iff_gnorm_eq_one _).1 u.isUnit, mul_one]
  have hz0_2 : (2 : GaussianInt) ∣ z0 - 1 := by
    rw [two_dvd_sub_one_iff]
    dsimp only [z0]; split_ifs with h1
    · rcases hpar_π with h | h
      · exact h
      · omega
    · rcases hpar_π with h | h
      · omega
      · simp [gmul_re, gmul_im]; omega
  have hz0_mem : z0 ∈ oddEvenPrimes (p - 1) p :=
    mem_oddEvenPrimes.2 ⟨hz0_pr, by omega, by omega, by rw [hz0_gn]; exact hp, hz0_2⟩
  have hcz_mem : gConjHom z0 ∈ oddEvenPrimes (p - 1) p :=
    mem_oddEvenPrimes.2 ⟨(gConjHom_prime_iff z0).2 hz0_pr, by rw [gConjHom_gnorm]; omega,
      by rw [gConjHom_gnorm]; omega, by rw [gConjHom_gnorm, hz0_gn]; exact hp, gConjHom_two_dvd_sub_one hz0_2⟩
  have hnz_mem : -z0 ∈ oddEvenPrimes (p - 1) p := by
    have hgn : gnorm (-z0) = p := by rw [gnorm_neg, hz0_gn]
    exact mem_oddEvenPrimes.2 ⟨hz0_pr.neg, by omega, by omega, by rw [hgn]; exact hp, neg_two_dvd_sub_one hz0_2⟩
  have hncz_mem : -gConjHom z0 ∈ oddEvenPrimes (p - 1) p := by
    have hgn : gnorm (-gConjHom z0) = p := by rw [gnorm_neg, gConjHom_gnorm, hz0_gn]
    exact mem_oddEvenPrimes.2 ⟨((gConjHom_prime_iff z0).2 hz0_pr).neg, by omega, by omega,
      by rw [hgn]; exact hp, neg_two_dvd_sub_one (gConjHom_two_dvd_sub_one hz0_2)⟩
  have hz0_par := (two_dvd_sub_one_iff z0).1 hz0_2
  have hz0_re_ne0 : z0.re ≠ 0 := by omega
  have hz0_im_ne0 : z0.im ≠ 0 := by
    intro him0
    have hgn : (p : ℤ) = z0.re ^ 2 := by
      have := gnorm_eq_int z0; rw [hz0_gn, him0] at this; linarith
    have hp_sq : p = z0.re.natAbs ^ 2 := by
      have : (p : ℤ) = (z0.re.natAbs : ℤ) ^ 2 := by rw [Int.natAbs_sq]; exact hgn
      exact_mod_cast this
    rw [hp_sq] at hp
    have hge2 : 2 ≤ z0.re.natAbs := by
      have : z0.re.natAbs ≠ 0 := by intro h0; rw [h0] at hp_sq; omega
      have : z0.re.natAbs ≠ 1 := by intro h1; rw [h1] at hp_sq; omega
      omega
    have hd := hp.eq_one_or_self_of_dvd z0.re.natAbs (dvd_pow_self _ (by norm_num))
    rcases hd with h1 | h2 <;> nlinarith
  have hne1 : z0 ≠ -z0 := fun h => hz0_re_ne0 (by have := congrArg Zsqrtd.re h; simp at this; omega)
  have hne2 : z0 ≠ gConjHom z0 := fun h => hz0_im_ne0 (by have := congrArg Zsqrtd.im h; simp [gConjHom] at this; omega)
  have hne3 : z0 ≠ -gConjHom z0 := fun h => hz0_re_ne0 (by have := congrArg Zsqrtd.re h; simp [gConjHom] at this; omega)
  have hne4 : -z0 ≠ gConjHom z0 := fun h => hz0_re_ne0 (by have := congrArg Zsqrtd.re h; simp [gConjHom] at this; omega)
  have hne5 : -z0 ≠ -gConjHom z0 := fun h => hz0_im_ne0 (by have := congrArg Zsqrtd.im h; simp [gConjHom] at this; omega)
  have hne6 : gConjHom z0 ≠ -gConjHom z0 := fun h => hz0_re_ne0 (by have := congrArg Zsqrtd.re h; simp [gConjHom] at this; omega)
  have hnot_ass : ¬ Associated z0 (gConjHom z0) := by
    rintro ⟨u, hu⟩
    have hu_mem : (u : GaussianInt) ∈ gUnits := (mem_gUnits_iff _).2 u.isUnit
    simp only [gUnits, Finset.mem_insert, Finset.mem_singleton] at hu_mem
    rcases hu_mem with h1 | h2 | h3 | h4
    · rw [h1, mul_one] at hu; exact hne2 hu
    · rw [h2, mul_neg, mul_one] at hu; exact hne4 hu
    · have hre := congrArg Zsqrtd.re hu; rw [h3] at hre; simp [gConjHom, gmul_re, gi] at hre; omega
    · have hre := congrArg Zsqrtd.re hu; have hgi : (-gi).re = 0 ∧ (-gi).im = -1 := ⟨rfl, rfl⟩
      rw [h4, gmul_re, hgi.1, hgi.2] at hre; simp [gConjHom] at hre; omega
  have hset_eq : oddEvenPrimes (p - 1) p = {z0, -z0, gConjHom z0, -gConjHom z0} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hz
      have hzi := mem_oddEvenPrimes.1 hz
      have hgnz : gnorm z = p := by omega
      have hdvd_p : z ∣ (p : GaussianInt) := ⟨gConjHom z, by rw [mul_gConjHom_eq_gnorm, hgnz]⟩
      rw [← hz0_gn, ← mul_gConjHom_eq_gnorm] at hdvd_p
      rcases hzi.1.dvd_or_dvd hdvd_p with hd1 | hd2
      · have hass : Associated z z0 := hzi.1.associated_of_dvd hz0_pr hd1
        rcases hass with ⟨u, hu⟩
        have hu_mem : (u : GaussianInt) ∈ gUnits := (mem_gUnits_iff _).2 u.isUnit
        have hpar_z := (two_dvd_sub_one_iff z).1 hzi.2.2.2.2
        simp only [gUnits, Finset.mem_insert, Finset.mem_singleton] at hu_mem
        rcases hu_mem with h1 | h2 | h3 | h4
        · rw [h1, mul_one] at hu; exact Or.inl hu
        · rw [h2, mul_neg, mul_one] at hu; exact Or.inr (Or.inl (by rw [← hu, neg_neg]))
        · exfalso; have hre := congrArg Zsqrtd.re hu; rw [h3] at hre; simp [gmul_re, gi] at hre; omega
        · exfalso; have hre := congrArg Zsqrtd.re hu; have hgi : (-gi).re = 0 ∧ (-gi).im = -1 := ⟨rfl, rfl⟩
          rw [h4, gmul_re, hgi.1, hgi.2] at hre; omega
      · have hass : Associated z (gConjHom z0) := hzi.1.associated_of_dvd ((gConjHom_prime_iff z0).2 hz0_pr) hd2
        rcases hass with ⟨u, hu⟩
        have hu_mem : (u : GaussianInt) ∈ gUnits := (mem_gUnits_iff _).2 u.isUnit
        have hpar_z := (two_dvd_sub_one_iff z).1 hzi.2.2.2.2
        simp only [gUnits, Finset.mem_insert, Finset.mem_singleton] at hu_mem
        rcases hu_mem with h1 | h2 | h3 | h4
        · rw [h1, mul_one] at hu; exact Or.inr (Or.inr (Or.inl hu))
        · rw [h2, mul_neg, mul_one] at hu; exact Or.inr (Or.inr (Or.inr (by rw [← hu, neg_neg])))
        · exfalso; have hre := congrArg Zsqrtd.re hu; rw [h3] at hre; simp [gConjHom, gmul_re, gi] at hre; omega
        · exfalso; have hre := congrArg Zsqrtd.re hu; have hgi : (-gi).re = 0 ∧ (-gi).im = -1 := ⟨rfl, rfl⟩
          rw [h4, gmul_re, hgi.1, hgi.2] at hre; simp [gConjHom] at hre; omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact hz0_mem
      · exact hnz_mem
      · exact hcz_mem
      · exact hncz_mem
  have hcard : (oddEvenPrimes (p - 1) p).card = 4 := by
    rw [hset_eq]
    rw [Finset.card_insert_of_notMem (by simp [hne1, hne2, hne3]),
        Finset.card_insert_of_notMem (by simp [hne4, hne5]),
        Finset.card_insert_of_notMem (by simp [hne6]), Finset.card_singleton]
  exact ⟨z0, hz0_mem, hcz_mem, hnz_mem, hncz_mem, hne1, hne2, hne3, hne4, hne5, hne6, hnot_ass, hset_eq, hcard⟩

/-- Exact 8-to-1 factorization inequality on any box `(N0, N1]`:
`8 * ∑_{p ∈ (N0, N1], p prime, p ≡ 1 (4)} siftedSumDiv X p p`
`≤ ∑_{w ∈ ballSifted (X / N0) N0} ∑_{z ∈ oddEvenPrimes N0 N1} Λ(|(w * z).re|)`. -/
lemma eight_mul_siftedSumDiv_le (X N0 N1 : ℕ) (hN0 : 5 ≤ N0) (hN01 : N0 < N1) :
    let M := X / N0
    let W0 := ballSifted M N0
    let Z := oddEvenPrimes N0 N1
    let Pj := (Finset.Ioc N0 N1).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
    8 * ∑ p ∈ Pj, siftedSumDiv X p p ≤
      ∑ w ∈ W0, ∑ z ∈ Z, vonMangoldt (w * z).re.natAbs := by
  intro M W0 Z Pj
  -- Partition Z by gnorm z ∈ Pj
  have hmaps_Z : ∀ z ∈ Z, gnorm z ∈ Pj := by
    intro z hz
    have hzi := mem_oddEvenPrimes.1 hz
    have hp4 : gnorm z % 4 = 1 := by
      have hpar := (two_dvd_sub_one_iff z).1 hzi.2.2.2.2
      have hgn : (gnorm z : ℤ) = z.re ^ 2 + z.im ^ 2 := gnorm_eq_int z
      have hr : z.re ^ 2 % 4 = 1 := by
        have h1 : z.re % 4 = 1 ∨ z.re % 4 = 3 := by omega
        rcases h1 with h1 | h1 <;> (rw [sq, Int.mul_emod, h1]; norm_num)
      have hi : z.im ^ 2 % 4 = 0 := by
        have h1 : z.im % 4 = 0 ∨ z.im % 4 = 2 := by omega
        rcases h1 with h1 | h1 <;> (rw [sq, Int.mul_emod, h1]; norm_num)
      omega
    exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hzi.2.1, hzi.2.2.1⟩, hzi.2.2.2.1, hp4⟩
  rw [Finset.sum_comm, ← Finset.sum_fiberwise_of_maps_to hmaps_Z, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rcases Finset.mem_filter.1 hp with ⟨hpIoc, hpr, hp4⟩
  rcases Finset.mem_Ioc.1 hpIoc with ⟨hN0lt, hp_leN1⟩
  have hfib_Z : Z.filter (fun z => gnorm z = p) = oddEvenPrimes (p - 1) p := by
    ext z; simp only [Z, Finset.mem_filter, mem_oddEvenPrimes]
    constructor
    · rintro ⟨⟨hzpr, _, _, hzgnpr, h2z⟩, hgn⟩
      exact ⟨hzpr, by omega, by omega, hzgnpr, h2z⟩
    · rintro ⟨hzpr, h1, h2, hzgnpr, h2z⟩
      have hgn : gnorm z = p := by omega
      exact ⟨⟨hzpr, by omega, by omega, hzgnpr, h2z⟩, hgn⟩
  rw [hfib_Z]
  obtain ⟨z0, hz0_mem, hcz_mem, hnz_mem, hncz_mem, hne1, hne2, hne3, hne4, hne5, hne6, hnot_ass, hZeq, _⟩ :=
    oddEvenPrimes_prime_decomp hpr hp4
  have hz0_info := mem_oddEvenPrimes.1 hz0_mem
  have hz0_gn : gnorm z0 = p := by omega
  -- Map (w, z) ∈ W0 × oddEvenPrimes (p - 1) p to (|(w * z).re|, |(w * z).im|)
  set S_A := (admissiblePairs X).filter (fun q => p ∣ q.1 ^ 2 + q.2 ^ 2 ∧
    ∀ r : ℕ, Nat.Prime r → r < p → ¬ r ∣ q.1 ^ 2 + q.2 ^ 2)
  let Φ : GaussianInt × GaussianInt → ℕ × ℕ := fun wz => ((wz.1 * wz.2).re.natAbs, (wz.1 * wz.2).im.natAbs)
  set Dom := (W0 ×ˢ oddEvenPrimes (p - 1) p).filter (fun wz => Φ wz ∈ S_A)
  have hsum_le : ∑ wz ∈ Dom, vonMangoldt (wz.1 * wz.2).re.natAbs ≤
      ∑ z ∈ oddEvenPrimes (p - 1) p, ∑ w ∈ W0, vonMangoldt (w * z).re.natAbs := by
    rw [Finset.sum_comm, ← Finset.sum_product']
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  refine le_trans ?_ hsum_le
  unfold siftedSumDiv pairWeight
  rw [Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Φ) (t := S_A) (fun wz hwz => (Finset.mem_filter.1 hwz).2)]
  refine Finset.sum_le_sum fun lm hlm => ?_
  have hconst : ∀ wz ∈ Dom.filter (fun wz => Φ wz = lm),
      vonMangoldt (wz.1 * wz.2).re.natAbs = vonMangoldt lm.1 := fun wz hwz => by
    have := congrArg Prod.fst (Finset.mem_filter.1 hwz).2
    simpa [Φ] using congrArg vonMangoldt this
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ ArithmeticFunction.vonMangoldt_nonneg
  -- Show (Dom.filter (fun wz => Φ wz = lm)).card ≥ 8!
  rcases Finset.mem_filter.1 hlm with ⟨hlmA, hpdvd, hno_small⟩
  rcases mem_admissiblePairs.1 hlmA with ⟨hl1, hm2, hl_odd, hm_even, hcop, hnorm_le⟩
  let α : GaussianInt := ⟨(lm.1 : ℤ), (lm.2 : ℤ)⟩
  have hα_gn : gnorm α = lm.1 ^ 2 + lm.2 ^ 2 := by
    have : (gnorm α : ℤ) = (lm.1 : ℤ) ^ 2 + (lm.2 : ℤ) ^ 2 := by rw [gnorm_eq_int]
    exact_mod_cast this
  have hα_2 : (2 : GaussianInt) ∣ α - 1 := by
    rw [two_dvd_sub_one_iff]; dsimp only [α]; omega
  have hpdvd_α : (p : GaussianInt) ∣ α * gConjHom α := by
    rw [mul_gConjHom_eq_gnorm, hα_gn]
    rcases hpdvd with ⟨k, hk⟩
    exact ⟨(k : GaussianInt), by exact_mod_cast hk⟩
  rw [← hz0_gn, ← mul_gConjHom_eq_gnorm] at hpdvd_α
  have hdvd_one : z0 ∣ α ∨ gConjHom z0 ∣ α := by
    rcases hz0_info.1.dvd_or_dvd (dvd_trans (dvd_mul_right z0 (gConjHom z0)) hpdvd_α) with h1 | h2
    · exact Or.inl h1
    · right
      rcases h2 with ⟨t, ht⟩
      refine ⟨gConjHom t, ?_⟩
      have := congrArg gConjHom ht
      simpa [map_mul, gConjHom] using this
  -- Choose ζ ∈ {z0, gConjHom z0} such that ζ ∣ α; let w1 be the quotient α = w1 * ζ
  have hex_w1 : ∃ ζ : GaussianInt, (ζ = z0 ∨ ζ = gConjHom z0) ∧ ∃ w1 : GaussianInt,
      α = w1 * ζ ∧ w1 ∈ W0 := by
    have hbuild : ∀ ζ : GaussianInt, (ζ = z0 ∨ ζ = gConjHom z0) → ζ ∣ α →
        ∃ w1 : GaussianInt, α = w1 * ζ ∧ w1 ∈ W0 := by
      intro ζ hζ ⟨w1, hw1⟩
      have hζ_mem : ζ ∈ oddEvenPrimes (p - 1) p := hζ.elim (fun h => h ▸ hz0_mem) (fun h => h ▸ hcz_mem)
      have hζ_info := mem_oddEvenPrimes.1 hζ_mem
      have hζ_gn : gnorm ζ = p := by omega
      have hα_eq : α = w1 * ζ := by rw [mul_comm]; exact hw1
      have hw1_gn : gnorm w1 * p = lm.1 ^ 2 + lm.2 ^ 2 := by
        have := congrArg gnorm hα_eq
        rw [hα_gn, gnorm_mul, hζ_gn] at this; exact this.symm
      have hw1_ne0 : w1 ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hα_eq
        have := congrArg Zsqrtd.re hα_eq; simp [α] at this; omega
      have hw1_leM : gnorm w1 ≤ M := by
        dsimp only [M]
        refine Nat.le_div_iff_mul_le (by omega) |>.2 ?_
        have : gnorm w1 * N0 ≤ gnorm w1 * p := Nat.mul_le_mul_left _ (by omega)
        omega
      have hw1_2 : (2 : GaussianInt) ∣ w1 - 1 := by
        have hcop2ζ : IsCoprime (2 : GaussianInt) ζ := by
          have hcop_gn : Nat.Coprime (gnorm ζ) 2 := by rw [hζ_gn]; exact Nat.coprime_two_right.2 (Nat.odd_iff.2 (by omega))
          exact (isCoprime_oddEven_natCast (by norm_num) hcop_gn).symm
        have hdvd_mul : (2 : GaussianInt) ∣ (w1 - 1) * ζ := by
          have : (w1 - 1) * ζ = (α - 1) - (ζ - 1) := by rw [hα_eq]; ring
          rw [this]; exact dvd_sub hα_2 hζ_info.2.2.2.2
        exact hcop2ζ.dvd_of_dvd_mul_right hdvd_mul
      have hw1_sift : ∀ q : ℕ, Nat.Prime q → q < N0 → ¬ q ∣ gnorm w1 := by
        intro q hq hqlt hqdvd
        exact hno_small q hq (by omega) (by rw [← hw1_gn]; exact dvd_mul_of_dvd_left hqdvd p)
      exact ⟨w1, hα_eq, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_gBall.2 hw1_leM, hw1_2⟩, hw1_sift⟩⟩
    rcases hdvd_one with h1 | h2
    · obtain ⟨w1, hw1⟩ := hbuild z0 (Or.inl rfl) h1
      exact ⟨z0, Or.inl rfl, w1, hw1⟩
    · obtain ⟨w1, hw1⟩ := hbuild (gConjHom z0) (Or.inr rfl) h2
      exact ⟨gConjHom z0, Or.inr rfl, w1, hw1⟩
  obtain ⟨ζ, hζ_or, w1, hα_eq, hw1_W0⟩ := hex_w1
  -- Build 8 distinct pairs in Dom.filter (fun wz => Φ wz = lm):
  -- {(w1, ζ), (-w1, -ζ), (-w1, ζ), (w1, -ζ),
  --  (gConjHom w1, gConjHom ζ), (-gConjHom w1, -gConjHom ζ), (-gConjHom w1, gConjHom ζ), (gConjHom w1, -gConjHom ζ)}
  have hW0_neg : ∀ w ∈ W0, -w ∈ W0 := fun w hw => by
    rcases Finset.mem_filter.1 hw with ⟨hwB, hsift⟩
    rcases Finset.mem_filter.1 hwB with ⟨hwg, h2w⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_gBall.2 (by rw [gnorm_neg]; exact mem_gBall.1 hwg),
      neg_two_dvd_sub_one h2w⟩, by simpa [gnorm_neg] using hsift⟩
  have hW0_conj : ∀ w ∈ W0, gConjHom w ∈ W0 := fun w hw => by
    rcases Finset.mem_filter.1 hw with ⟨hwB, hsift⟩
    rcases Finset.mem_filter.1 hwB with ⟨hwg, h2w⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_gBall.2 (by rw [gConjHom_gnorm]; exact mem_gBall.1 hwg),
      gConjHom_two_dvd_sub_one h2w⟩, by simpa [gConjHom_gnorm] using hsift⟩
  have hζ_mem : ζ ∈ oddEvenPrimes (p - 1) p := hζ_or.elim (fun h => h ▸ hz0_mem) (fun h => h ▸ hcz_mem)
  have hζ_nmem : -ζ ∈ oddEvenPrimes (p - 1) p := hζ_or.elim (fun h => h ▸ hnz_mem) (fun h => h ▸ hncz_mem)
  have hcζ_mem : gConjHom ζ ∈ oddEvenPrimes (p - 1) p :=
    hζ_or.elim (fun h => h ▸ hcz_mem) (fun h => by rw [h]; simpa [gConjHom] using hz0_mem)
  have hncζ_mem : -gConjHom ζ ∈ oddEvenPrimes (p - 1) p :=
    hζ_or.elim (fun h => h ▸ hncz_mem) (fun h => by rw [h]; simpa [gConjHom] using hnz_mem)
  have hζ_4ne : ζ ≠ -ζ ∧ ζ ≠ gConjHom ζ ∧ ζ ≠ -gConjHom ζ ∧
      -ζ ≠ gConjHom ζ ∧ -ζ ≠ -gConjHom ζ ∧ gConjHom ζ ≠ -gConjHom ζ := by
    rcases hζ_or with rfl | rfl
    · exact ⟨hne1, hne2, hne3, hne4, hne5, hne6⟩
    · have hc2 : gConjHom (gConjHom z0) = z0 := by cases z0; simp [gConjHom]
      rw [hc2]
      exact ⟨hne6, hne2.symm, hne4.symm, hne3.symm, hne5.symm, hne1⟩
  have hw1_ne_neg : w1 ≠ -w1 := by
    have hpar := (two_dvd_sub_one_iff w1).1 (Finset.mem_filter.1 (Finset.mem_filter.1 hw1_W0).1).2
    intro h; have := congrArg Zsqrtd.re h; simp at this; omega
  have hcw1_ne_neg : gConjHom w1 ≠ -gConjHom w1 := by
    intro h; apply hw1_ne_neg
    have := congrArg gConjHom h
    simpa [gConjHom, map_neg] using this
  -- Inject Fin 8 into Dom.filter (fun wz => Φ wz = lm) via {0,1} × {ζ, -ζ, gConjHom ζ, -gConjHom ζ}!
  let pairs8 : Finset (GaussianInt × GaussianInt) :=
    ({w1, -w1} : Finset GaussianInt) ×ˢ ({ζ, -ζ} : Finset GaussianInt) ∪
    ({gConjHom w1, -gConjHom w1} : Finset GaussianInt) ×ˢ ({gConjHom ζ, -gConjHom ζ} : Finset GaussianInt)
  have hp8_disj : Disjoint (({w1, -w1} : Finset GaussianInt) ×ˢ ({ζ, -ζ} : Finset GaussianInt))
      (({gConjHom w1, -gConjHom w1} : Finset GaussianInt) ×ˢ ({gConjHom ζ, -gConjHom ζ} : Finset GaussianInt)) := by
    rw [Finset.disjoint_left]; intro wz h1 h2
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1.2 with h | h <;> rcases h2.2 with h' | h'
    · exact hζ_4ne.2.1 (h.symm.trans h')
    · exact hζ_4ne.2.2.1 (h.symm.trans h')
    · exact hζ_4ne.2.2.2.1 (h.symm.trans h')
    · exact hζ_4ne.2.2.2.2.1 (h.symm.trans h')
  have hp8_card : pairs8.card = 8 := by
    dsimp only [pairs8]
    rw [Finset.card_union_of_disjoint hp8_disj, Finset.card_product, Finset.card_product,
        Finset.card_pair hw1_ne_neg, Finset.card_pair hζ_4ne.1,
        Finset.card_pair hcw1_ne_neg, Finset.card_pair hζ_4ne.2.2.2.2.2]
  have hp8_sub : pairs8 ⊆ Dom.filter (fun wz => Φ wz = lm) := by
    rintro ⟨w, z⟩ hwz
    have hΦ : Φ (w, z) = lm ∧ w ∈ W0 ∧ z ∈ oddEvenPrimes (p - 1) p := by
      rcases Finset.mem_union.1 hwz with hA | hB
      · rcases Finset.mem_product.1 hA with ⟨hw, hz⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw hz
        have hprod_eq : w * z = α ∨ w * z = -α := by
          rcases hw with rfl | rfl <;> rcases hz with rfl | rfl
          · exact Or.inl hα_eq.symm
          · exact Or.inr (by rw [mul_neg, ← hα_eq])
          · exact Or.inr (by rw [neg_mul, ← hα_eq])
          · exact Or.inl (by rw [neg_mul_neg, ← hα_eq])
        refine ⟨?_, ?_, ?_⟩
        · rcases hprod_eq with h | h <;> (dsimp only [Φ]; rw [h]; exact Prod.ext (by simp [α]) (by simp [α]))
        · rcases hw with rfl | rfl
          · exact hw1_W0
          · exact hW0_neg w1 hw1_W0
        · rcases hz with rfl | rfl
          · exact hζ_mem
          · exact hζ_nmem
      · rcases Finset.mem_product.1 hB with ⟨hw, hz⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw hz
        have hcα : gConjHom w1 * gConjHom ζ = gConjHom α := by rw [← map_mul, ← hα_eq]
        have hprod_eq : w * z = gConjHom α ∨ w * z = -gConjHom α := by
          rcases hw with rfl | rfl <;> rcases hz with rfl | rfl
          · exact Or.inl hcα
          · exact Or.inr (by rw [mul_neg, hcα])
          · exact Or.inr (by rw [neg_mul, hcα])
          · exact Or.inl (by rw [neg_mul_neg, hcα])
        refine ⟨?_, ?_, ?_⟩
        · rcases hprod_eq with h | h <;> (dsimp only [Φ]; rw [h]; exact Prod.ext (by simp [gConjHom, α]) (by simp [gConjHom, α]))
        · rcases hw with rfl | rfl
          · exact hW0_conj w1 hw1_W0
          · exact hW0_neg _ (hW0_conj w1 hw1_W0)
        · rcases hz with rfl | rfl
          · exact hcζ_mem
          · exact hncζ_mem
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hΦ.2.1, hΦ.2.2⟩, hΦ.1 ▸ hlm⟩, hΦ.1⟩
  have hcard_ge8 : 8 ≤ (Dom.filter (fun wz => Φ wz = lm)).card := hp8_card ▸ Finset.card_le_card hp8_sub
  exact_mod_cast hcard_ge8

/-! ### Section 2: 2-to-1 Injection into `ballSiftedDiv` and Single-Box Upper Bound -/

/-- Exact relation `(oddEvenPrimes N0 N1).card = 4 * #{p ∈ (N0, N1] : p prime ∧ p ≡ 1 (4)}`. -/
lemma oddEvenPrimes_card_eq_four_mul (N0 N1 : ℕ) (hN0 : 4 ≤ N0) :
    (oddEvenPrimes N0 N1).card =
      4 * ((Finset.Ioc N0 N1).filter (fun p => Nat.Prime p ∧ p % 4 = 1)).card := by
  set Z := oddEvenPrimes N0 N1
  set Pj := (Finset.Ioc N0 N1).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  have hmaps : ∀ z ∈ Z, gnorm z ∈ Pj := by
    intro z hz
    have hzi := mem_oddEvenPrimes.1 hz
    have hp4 : gnorm z % 4 = 1 := by
      have hpar := (two_dvd_sub_one_iff z).1 hzi.2.2.2.2
      have hgn : (gnorm z : ℤ) = z.re ^ 2 + z.im ^ 2 := gnorm_eq_int z
      have hr : z.re ^ 2 % 4 = 1 := by
        have h1 : z.re % 4 = 1 ∨ z.re % 4 = 3 := by omega
        rcases h1 with h1 | h1 <;> (rw [sq, Int.mul_emod, h1]; norm_num)
      have hi : z.im ^ 2 % 4 = 0 := by
        have h1 : z.im % 4 = 0 ∨ z.im % 4 = 2 := by omega
        rcases h1 with h1 | h1 <;> (rw [sq, Int.mul_emod, h1]; norm_num)
      omega
    exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hzi.2.1, hzi.2.2.1⟩, hzi.2.2.2.1, hp4⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ p ∈ Pj, (Z.filter (fun z => gnorm z = p)).card = 4 := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpIoc, hpr, hp4⟩
    rcases Finset.mem_Ioc.1 hpIoc with ⟨hN0lt, hp_le⟩
    have heq : Z.filter (fun z => gnorm z = p) = oddEvenPrimes (p - 1) p := by
      ext z; simp only [Z, Finset.mem_filter, mem_oddEvenPrimes]
      constructor
      · rintro ⟨⟨hzpr, _, _, hzgnpr, h2z⟩, hgn⟩; exact ⟨hzpr, by omega, by omega, hzgnpr, h2z⟩
      · rintro ⟨hzpr, h1, h2, hzgnpr, h2z⟩; have : gnorm z = p := by omega
        exact ⟨⟨hzpr, by omega, by omega, hzgnpr, h2z⟩, this⟩
    rw [heq]
    exact (oddEvenPrimes_prime_decomp hpr hp4).choose_spec.2.2.2.2.2.2.2.2.2.2.2.2
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- 2-to-1 injection from `W0 \ (W_gap ∪ W_diag p)` into `ballSiftedDiv X' p p` whenever `M * p ≤ X'`. -/
lemma two_mul_ballSifted_le_ballSiftedDiv (M N0 N1 X' p : ℕ)
    (hp : Nat.Prime p) (hp4 : p % 4 = 1) (hN0p : N0 < p) (hpN1 : p ≤ N1) (hMp : M * p ≤ X') :
    let W0 := ballSifted M N0
    let W_gap := W0.filter (fun w => ∃ q : ℕ, Nat.Prime q ∧ N0 ≤ q ∧ q < N1 ∧ q ∣ gnorm w)
    let W_diag := W0.filter (fun w => p ∣ gnorm w)
    2 * W0.card ≤ (ballSiftedDiv X' p p).card + 2 * W_gap.card + 2 * W_diag.card := by
  intro W0 W_gap W_diag
  set Wgood := W0.filter (fun w => ¬ (∃ q : ℕ, Nat.Prime q ∧ N0 ≤ q ∧ q < N1 ∧ q ∣ gnorm w) ∧ ¬ p ∣ gnorm w)
  have hcover : W0.card ≤ Wgood.card + W_gap.card + W_diag.card := by
    have hsub : W0 ⊆ (Wgood ∪ W_gap) ∪ W_diag := by
      intro w hw
      by_cases h1 : ∃ q : ℕ, Nat.Prime q ∧ N0 ≤ q ∧ q < N1 ∧ q ∣ gnorm w
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hw, h1⟩))
      · by_cases h2 : p ∣ gnorm w
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hw, h2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hw, h1, h2⟩))
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le (Wgood ∪ W_gap) W_diag
    have hc3 := Finset.card_union_le Wgood W_gap
    omega
  obtain ⟨z0, hz0_mem, hcz_mem, _, _, _, _, _, _, _, _, hnot_ass, _, _⟩ := oddEvenPrimes_prime_decomp hp hp4
  have hz0_info := mem_oddEvenPrimes.1 hz0_mem
  have hcz_info := mem_oddEvenPrimes.1 hcz_mem
  have hz0_gn : gnorm z0 = p := by omega
  have hcz_gn : gnorm (gConjHom z0) = p := by rw [gConjHom_gnorm, hz0_gn]
  have hmap_good : ∀ ζ : GaussianInt, (ζ = z0 ∨ ζ = gConjHom z0) →
      ∀ w ∈ Wgood, w * ζ ∈ ballSiftedDiv X' p p := by
    intro ζ hζ w hw
    rcases Finset.mem_filter.1 hw with ⟨hw0, hnot_gap, hnot_p⟩
    rcases Finset.mem_filter.1 hw0 with ⟨hwB, hno_ltN0⟩
    rcases Finset.mem_filter.1 hwB with ⟨hwg, h2w⟩
    have hζ_mem : ζ ∈ oddEvenPrimes (p - 1) p := hζ.elim (fun h => h ▸ hz0_mem) (fun h => h ▸ hcz_mem)
    have hζ_info := mem_oddEvenPrimes.1 hζ_mem
    have hζ_gn : gnorm ζ = p := by omega
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_gBall.2 ?_,
      mul_two_dvd_sub_one h2w hζ_info.2.2.2.2⟩, ?_, ?_⟩
    · rw [gnorm_mul, hζ_gn]; exact (Nat.mul_le_mul_right p (mem_gBall.1 hwg)).trans hMp
    · rw [gnorm_mul, hζ_gn]; exact dvd_mul_left p _
    · intro q hq hqlt hqdvd
      rw [gnorm_mul, hζ_gn] at hqdvd
      rcases hq.dvd_mul.1 hqdvd with hqw | hqp
      · by_cases hqN0 : q < N0
        · exact hno_ltN0 q hq hqN0 hqw
        · exact hnot_gap ⟨q, hq, by omega, by omega, hqw⟩
      · have hle := Nat.le_of_dvd hp.pos hqp
        rcases (Nat.dvd_prime hp).1 hqp with h1 | h2
        · exact hq.ne_one h1
        · omega
  set Im1 := Wgood.image (fun w => w * z0)
  set Im2 := Wgood.image (fun w => w * gConjHom z0)
  have hdisj : Disjoint Im1 Im2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.1 hx1 with ⟨w1, hw1, rfl⟩
    rcases Finset.mem_image.1 hx2 with ⟨w2, _, heq⟩
    have hdvd : gConjHom z0 ∣ w1 * z0 := ⟨w2, by rw [← heq, mul_comm]⟩
    rcases hcz_info.1.dvd_or_dvd hdvd with h1 | h2
    · have hpdvd : p ∣ gnorm w1 := by rw [← hcz_gn]; exact gnorm_dvd_of_dvd h1
      exact (Finset.mem_filter.1 hw1).2.2 hpdvd
    · exact hnot_ass (hcz_info.1.associated_of_dvd hz0_info.1 h2).symm
  have hc1 : Im1.card = Wgood.card :=
    Finset.card_image_of_injective _ (fun a b h => mul_right_cancel₀ hz0_info.1.ne_zero h)
  have hc2 : Im2.card = Wgood.card :=
    Finset.card_image_of_injective _ (fun a b h => mul_right_cancel₀ hcz_info.1.ne_zero h)
  have hsub : Im1 ∪ Im2 ⊆ ballSiftedDiv X' p p := Finset.union_subset
    (Finset.image_subset_iff.2 fun w hw => hmap_good z0 (Or.inl rfl) w hw)
    (Finset.image_subset_iff.2 fun w hw => hmap_good (gConjHom z0) (Or.inr rfl) w hw)
  have h2good : 2 * Wgood.card ≤ (ballSiftedDiv X' p p).card := by
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hc1, hc2] at this
    omega
  omega

/-- Pointwise bound on `#{w ∈ oddEvenBall M : p ∣ gnorm w}` for any odd prime `p`. -/
lemma card_oddEvenBall_dvd_prime_le (M p : ℕ) (hp : Nat.Prime p) (hp_odd : p % 2 = 1) :
    (((oddEvenBall M).filter (fun w => p ∣ gnorm w)).card : ℝ) ≤
      if p % 4 = 1 then
        (Real.pi / 2) * (M : ℝ) / (p : ℝ) + 20 * Real.sqrt ((M : ℝ) / (p : ℝ)) + 58
      else
        if p ^ 2 ≤ M then
          (Real.pi / 4) * (M : ℝ) / (p : ℝ) ^ 2 + 10 * Real.sqrt ((M : ℝ) / (p : ℝ) ^ 2) + 29
        else 0 := by
  split_ifs with h1 hsq
  · obtain ⟨z0, hz0_mem, hcz_mem, _, _, _, _, _, _, _, _, _, _, _⟩ := oddEvenPrimes_prime_decomp hp h1
    have hz0_info := mem_oddEvenPrimes.1 hz0_mem
    have hcz_info := mem_oddEvenPrimes.1 hcz_mem
    have hz0_gn : gnorm z0 = p := by omega
    have hcz_gn : gnorm (gConjHom z0) = p := by rw [gConjHom_gnorm, hz0_gn]
    have hsub : (oddEvenBall M).filter (fun w => p ∣ gnorm w) ⊆
        (oddEvenBall M).filter (fun w => z0 ∣ w) ∪ (oddEvenBall M).filter (fun w => gConjHom z0 ∣ w) := by
      intro w hw
      rcases Finset.mem_filter.1 hw with ⟨hwB, hpdvd⟩
      have hpdvd_w : (p : GaussianInt) ∣ w * gConjHom w := by
        rw [mul_gConjHom_eq_gnorm]
        rcases hpdvd with ⟨k, hk⟩
        exact ⟨(k : GaussianInt), by exact_mod_cast hk⟩
      rw [← hz0_gn, ← mul_gConjHom_eq_gnorm] at hpdvd_w
      rcases hz0_info.1.dvd_or_dvd (dvd_trans (dvd_mul_right z0 (gConjHom z0)) hpdvd_w) with ha | hb
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hwB, ha⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hwB, ?_⟩)
        rcases hb with ⟨t, ht⟩
        refine ⟨gConjHom t, ?_⟩
        have := congrArg gConjHom ht; simpa [map_mul, gConjHom] using this
    have hc1 : (((oddEvenBall M).filter (fun w => p ∣ gnorm w)).card : ℝ) ≤
        (((oddEvenBall M).filter (fun w => z0 ∣ w)).card : ℝ) +
        (((oddEvenBall M).filter (fun w => gConjHom z0 ∣ w)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcop1 : IsCoprime (2 : GaussianInt) z0 :=
      (isCoprime_oddEven_natCast (by norm_num) (by rw [hz0_gn]; exact Nat.coprime_two_right.2 (Nat.odd_iff.2 hp_odd))).symm
    have hcop2 : IsCoprime (2 : GaussianInt) (gConjHom z0) :=
      (isCoprime_oddEven_natCast (by norm_num) (by rw [hcz_gn]; exact Nat.coprime_two_right.2 (Nat.odd_iff.2 hp_odd))).symm
    have hb1 := (abs_le.1 (oddEvenBall_congruence_card M hz0_info.1.ne_zero hcop1)).2
    have hb2 := (abs_le.1 (oddEvenBall_congruence_card M hcz_info.1.ne_zero hcop2)).2
    rw [hz0_gn] at hb1; rw [hcz_gn] at hb2
    have heq : (Real.pi * (M : ℝ) / 4) / (p : ℝ) + (Real.pi * (M : ℝ) / 4) / (p : ℝ) =
        (Real.pi / 2) * (M : ℝ) / (p : ℝ) := by ring
    linarith
  · have hp3 : p % 4 = 3 := by omega
    have hsub : (oddEvenBall M).filter (fun w => p ∣ gnorm w) ⊆
        (oddEvenBall M).filter (fun w => (p : GaussianInt) ∣ w) := by
      intro w hw
      rcases Finset.mem_filter.1 hw with ⟨hwB, hpdvd⟩
      have ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := inert_prime_dvd_re_im hp hp3 hpdvd
      refine Finset.mem_filter.2 ⟨hwB, ⟨⟨a, b⟩, ?_⟩⟩
      ext <;> simp [gmul_re, gmul_im, ha, hb]
    have hc : (((oddEvenBall M).filter (fun w => p ∣ gnorm w)).card : ℝ) ≤
        (((oddEvenBall M).filter (fun w => (p : GaussianInt) ∣ w)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hcop : IsCoprime (2 : GaussianInt) (p : GaussianInt) := by
      have hnat : IsCoprime (2 : ℤ) (p : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 (by
        have h2p : Nat.Coprime 2 p := Nat.coprime_two_left.2 (Nat.odd_iff.2 hp_odd)
        change Int.gcd (2 : ℕ) (p : ℕ) = 1
        rw [Int.gcd_natCast_natCast]
        exact h2p.gcd_eq_one)
      rcases hnat with ⟨u, v, huv⟩
      exact ⟨(u : GaussianInt), (v : GaussianInt), by exact_mod_cast huv⟩
    have hb := (abs_le.1 (oddEvenBall_congruence_card M (by exact_mod_cast hp.ne_zero) hcop)).2
    rw [gnorm_natCast, Nat.cast_pow] at hb
    have heq : (Real.pi * (M : ℝ) / 4) / (p : ℝ) ^ 2 = (Real.pi / 4) * (M : ℝ) / (p : ℝ) ^ 2 := by ring
    linarith
  · have hp3 : p % 4 = 3 := by omega
    have hemp : (oddEvenBall M).filter (fun w => p ∣ gnorm w) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
      rcases Finset.mem_filter.1 hw with ⟨hwB, hpdvd⟩
      have ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := inert_prime_dvd_re_im hp hp3 hpdvd
      have hw0 : w ≠ 0 := by
        have hpar := (two_dvd_sub_one_iff w).1 (Finset.mem_filter.1 hwB).2
        intro h0; rw [h0] at hpar; simp at hpar
      have hgn_pos : 0 < gnorm w := (gnorm_pos_iff w).2 hw0
      have hp2dvd : p ^ 2 ∣ gnorm w := by
        have hZ : ((p ^ 2 : ℕ) : ℤ) ∣ (gnorm w : ℤ) := ⟨a ^ 2 + b ^ 2, by rw [gnorm_eq_int, ha, hb]; push_cast; ring⟩
        exact_mod_cast hZ
      have hle : p ^ 2 ≤ gnorm w := Nat.le_of_dvd hgn_pos hp2dvd
      have hwM : gnorm w ≤ M := mem_gBall.1 (Finset.mem_filter.1 hwB).1
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]

/-- Single-box upper bound combining `eight_mul_siftedSumDiv_le`, Cauchy–Schwarz on
`W0 ⊆ siftedBall M z_sieve`, `dispersion_siftedBall`, and `two_mul_ballSifted_le_ballSiftedDiv`. -/
lemma box_siftedSumDiv_upper (X N0 N1 X' z0 z_sieve : ℕ)
    (hN0 : 100 ≤ N0) (hN01 : N0 < N1) (hN1_2 : N1 ≤ 2 * N0)
    (hz : 5 ≤ z_sieve) (hzz0 : z_sieve ≤ z0) (hzN0 : z_sieve ≤ N0)
    (hMN1 : (X / N0) * N1 ≤ X')
    (hdisp : ∑ w ∈ siftedBall (X / N0) z_sieve,
        ((∑ z ∈ oddEvenPrimes N0 N1, vonMangoldt (w * z).re.natAbs) -
          (2 * sieveV1 z_sieve / sieveV0 z_sieve) * ((oddEvenPrimes N0 N1).card : ℝ)) ^ 2 ≤
        (1 / (10 : ℝ) ^ 26) * Real.pi * ((X / N0 : ℕ) : ℝ) * ((oddEvenPrimes N0 N1).card : ℝ) ^ 2 *
          (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve))
    (hB_card : ((siftedBall (X / N0) z_sieve).card : ℝ) ≤
        2 * Real.pi * ((X / N0 : ℕ) : ℝ) * sieveV0 z_sieve) :
    let M := X / N0
    let Pj := (Finset.Ioc N0 N1).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
    let Q1 := (Finset.Ico N0 N1).filter (fun q => Nat.Prime q ∧ q % 4 = 1)
    let Q3 := (Finset.Ico N0 N1).filter (fun q => Nat.Prime q ∧ q % 4 = 3 ∧ q ^ 2 ≤ M)
    ∑ p ∈ Pj, siftedSumDiv X p p ≤
      (1 / 2) * partialBias z0 * (((z_sieve : ℝ) - 1) / ((z_sieve : ℝ) - 2)) *
        (∑ p ∈ Pj, ((ballSiftedDiv X' p p).card : ℝ)) +
      (1 / (10 : ℝ) ^ 12) * ((M : ℝ) * ((oddEvenPrimes N0 N1).card : ℝ) * sieveV1 z_sieve) +
      (3 / 2) * (Pj.card : ℝ) *
        ((Q1.card : ℝ) * ((Real.pi / 2) * (M : ℝ) / (N0 : ℝ) + 20 * Real.sqrt ((M : ℝ) / (N0 : ℝ)) + 58) +
         (Q3.card : ℝ) * ((Real.pi / 4) * (M : ℝ) / (N0 : ℝ) ^ 2 + 10 * Real.sqrt ((M : ℝ) / (N0 : ℝ) ^ 2) + 29)) +
      (3 / 2) * (Pj.card : ℝ) * ((Real.pi / 2) * (M : ℝ) / (N0 : ℝ) + 20 * Real.sqrt ((M : ℝ) / (N0 : ℝ)) + 58) := by
  intro M Pj Q1 Q3
  set W0 := ballSifted M N0
  set B := siftedBall M z_sieve
  set Z := oddEvenPrimes N0 N1
  set μ : ℝ := 2 * sieveV1 z_sieve / sieveV0 z_sieve
  have hV0_pos : 0 < sieveV0 z_sieve := sieveV0_pos z_sieve
  have hV1_pos : 0 < sieveV1 z_sieve := sieveV1_pos z_sieve
  have hW0_sub_B : W0 ⊆ B := by
    intro w hw
    rcases Finset.mem_filter.1 hw with ⟨hwB, hno⟩
    refine Finset.mem_filter.2 ⟨hwB, ?_, ?_⟩
    · intro p hp _ hplt; exact hno p hp (lt_of_lt_of_le hplt hzN0)
    · intro q hq _ hq2; exact hno q hq (lt_of_lt_of_le (by nlinarith [hq.two_le] : q < z_sieve) hzN0)
  -- Step 1: 8 * ∑ siftedSumDiv ≤ ∑_{w ∈ W0} S_Z w ≤ μ |Z| |W0| + √(|B|) √(Disp)
  have h8 := eight_mul_siftedSumDiv_le X N0 N1 (by omega) hN01
  have hCS : ∑ w ∈ W0, ((∑ z ∈ Z, vonMangoldt (w * z).re.natAbs) - μ * (Z.card : ℝ)) ≤
      Real.sqrt (B.card : ℝ) *
        Real.sqrt (∑ w ∈ B, ((∑ z ∈ Z, vonMangoldt (w * z).re.natAbs) - μ * (Z.card : ℝ)) ^ 2) := by
    let f : GaussianInt → ℝ := fun w => (∑ z ∈ Z, vonMangoldt (w * z).re.natAbs) - μ * (Z.card : ℝ)
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq W0 (fun _ => (1 : ℝ)) f
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hsq
    have hsub_sq : ∑ w ∈ W0, f w ^ 2 ≤ ∑ w ∈ B, f w ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hW0_sub_B (fun _ _ _ => sq_nonneg _)
    have hc_le : (W0.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_le_card hW0_sub_B
    have hsq2 : (∑ w ∈ W0, f w) ^ 2 ≤ (B.card : ℝ) * ∑ w ∈ B, f w ^ 2 :=
      hsq.trans (mul_le_mul hc_le hsub_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    have hrt := Real.sqrt_le_sqrt hsq2
    rw [Real.sqrt_mul (by positivity)] at hrt
    exact (le_abs_self _).trans (by rwa [← Real.sqrt_sq_eq_abs])
  have hCS_num : Real.sqrt (B.card : ℝ) *
        Real.sqrt (∑ w ∈ B, ((∑ z ∈ Z, vonMangoldt (w * z).re.natAbs) - μ * (Z.card : ℝ)) ^ 2) ≤
      (8 / (10 : ℝ) ^ 12) * ((M : ℝ) * (Z.card : ℝ) * sieveV1 z_sieve) := by
    have h1 : Real.sqrt (B.card : ℝ) ≤ Real.sqrt (2 * Real.pi * (M : ℝ) * sieveV0 z_sieve) :=
      Real.sqrt_le_sqrt hB_card
    have h2 : Real.sqrt (∑ w ∈ B, ((∑ z ∈ Z, vonMangoldt (w * z).re.natAbs) - μ * (Z.card : ℝ)) ^ 2) ≤
        Real.sqrt ((1 / (10 : ℝ) ^ 26) * Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 *
          (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve)) := Real.sqrt_le_sqrt hdisp
    have hprod_le := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hprod_eq : Real.sqrt (2 * Real.pi * (M : ℝ) * sieveV0 z_sieve) *
        Real.sqrt ((1 / (10 : ℝ) ^ 26) * Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 *
          (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve)) =
        Real.sqrt 2 * Real.pi / (10 : ℝ) ^ 13 * ((M : ℝ) * (Z.card : ℝ) * sieveV1 z_sieve) := by
      rw [← Real.sqrt_mul (by positivity)]
      have harg : 2 * Real.pi * (M : ℝ) * sieveV0 z_sieve *
          ((1 / (10 : ℝ) ^ 26) * Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 *
            (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve)) =
          2 * (Real.pi / (10 : ℝ) ^ 13 * ((M : ℝ) * (Z.card : ℝ) * sieveV1 z_sieve)) ^ 2 := by
        field_simp [hV0_pos.ne']
      rw [harg, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]; ring
    have hcoef : Real.sqrt 2 * Real.pi / (10 : ℝ) ^ 13 ≤ 8 / (10 : ℝ) ^ 12 := by
      have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      have hpi : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
      have : Real.sqrt 2 * Real.pi ≤ 8 := by nlinarith [Real.pi_pos, Real.sqrt_nonneg 2]
      linarith
    calc _ ≤ Real.sqrt 2 * Real.pi / (10 : ℝ) ^ 13 * ((M : ℝ) * (Z.card : ℝ) * sieveV1 z_sieve) := by
            linarith [hprod_le, hprod_eq]
      _ ≤ (8 / (10 : ℝ) ^ 12) * ((M : ℝ) * (Z.card : ℝ) * sieveV1 z_sieve) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
  have hsum_W0 : ∑ w ∈ W0, ∑ z ∈ Z, vonMangoldt (w * z).re.natAbs ≤
      μ * (Z.card : ℝ) * (W0.card : ℝ) +
        (8 / (10 : ℝ) ^ 12) * ((M : ℝ) * (Z.card : ℝ) * sieveV1 z_sieve) := by
    have hsub : ∑ w ∈ W0, ((∑ z ∈ Z, vonMangoldt (w * z).re.natAbs) - μ * (Z.card : ℝ)) =
        (∑ w ∈ W0, ∑ z ∈ Z, vonMangoldt (w * z).re.natAbs) - μ * (Z.card : ℝ) * (W0.card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    linarith [hCS, hCS_num]
  -- Step 2: Bound μ * |Z| * |W0| / 8 = (V1 / V0) * |Pj| * |W0| via 2-to-1 injection!
  have hZ4 : (Z.card : ℝ) = 4 * (Pj.card : ℝ) := by exact_mod_cast oddEvenPrimes_card_eq_four_mul N0 N1 (by omega)
  have hmain_rew : μ * (Z.card : ℝ) * (W0.card : ℝ) / 8 =
      (sieveV1 z_sieve / sieveV0 z_sieve) * ((Pj.card : ℝ) * (W0.card : ℝ)) := by
    dsimp only [μ]; rw [hZ4]; ring
  set W_gap := W0.filter (fun w => ∃ q : ℕ, Nat.Prime q ∧ N0 ≤ q ∧ q < N1 ∧ q ∣ gnorm w)
  have hPjW0 : 2 * ((Pj.card : ℝ) * (W0.card : ℝ)) ≤
      (∑ p ∈ Pj, ((ballSiftedDiv X' p p).card : ℝ)) +
      2 * (Pj.card : ℝ) * (W_gap.card : ℝ) +
      2 * (∑ p ∈ Pj, ((W0.filter (fun w => p ∣ gnorm w)).card : ℝ)) := by
    have hpt : ∀ p ∈ Pj, (2 : ℝ) * (W0.card : ℝ) ≤
        ((ballSiftedDiv X' p p).card : ℝ) + 2 * (W_gap.card : ℝ) +
        2 * ((W0.filter (fun w => p ∣ gnorm w)).card : ℝ) := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hpIoc, hpr, hp4⟩
      rcases Finset.mem_Ioc.1 hpIoc with ⟨hN0p, hpN1⟩
      have hMp : M * p ≤ X' := (Nat.mul_le_mul_left M hpN1).trans hMN1
      exact_mod_cast two_mul_ballSifted_le_ballSiftedDiv M N0 N1 X' p hpr hp4 hN0p hpN1 hMp
    have hsum := Finset.sum_le_sum hpt
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    linarith
  -- Step 3: Bound W_gap.card and ∑_{p ∈ Pj} |W_diag(p)| using card_oddEvenBall_dvd_prime_le!
  have hN0_pos : (0 : ℝ) < (N0 : ℝ) := by exact_mod_cast (by omega : 0 < N0)
  have hW_gap_bd : (W_gap.card : ℝ) ≤
      (Q1.card : ℝ) * ((Real.pi / 2) * (M : ℝ) / (N0 : ℝ) + 20 * Real.sqrt ((M : ℝ) / (N0 : ℝ)) + 58) +
      (Q3.card : ℝ) * ((Real.pi / 4) * (M : ℝ) / (N0 : ℝ) ^ 2 + 10 * Real.sqrt ((M : ℝ) / (N0 : ℝ) ^ 2) + 29) := by
    have hsub : W_gap ⊆ (Q1.biUnion (fun q => (oddEvenBall M).filter (fun w => q ∣ gnorm w))) ∪
        (Q3.biUnion (fun q => (oddEvenBall M).filter (fun w => q ∣ gnorm w))) := by
      intro w hw
      rcases Finset.mem_filter.1 hw with ⟨hw0, ⟨q, hq, hN0q, hqN1, hqdvd⟩⟩
      have hwB : w ∈ oddEvenBall M := (Finset.mem_filter.1 hw0).1
      have hq_odd : q % 2 = 1 := by
        rcases hq.eq_two_or_odd with rfl | ho
        · omega
        · exact ho
      by_cases hq4 : q % 4 = 1
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨q, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hN0q, hqN1⟩, hq, hq4⟩,
          Finset.mem_filter.2 ⟨hwB, hqdvd⟩⟩)
      · have hq3 : q % 4 = 3 := by omega
        have ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := inert_prime_dvd_re_im hq hq3 hqdvd
        have hw0_ne : w ≠ 0 := by
          have hpar := (two_dvd_sub_one_iff w).1 (Finset.mem_filter.1 hwB).2
          intro h0; rw [h0] at hpar; simp at hpar
        have hq2_le : q ^ 2 ≤ M := by
          have hZ : ((q ^ 2 : ℕ) : ℤ) ∣ (gnorm w : ℤ) := ⟨a ^ 2 + b ^ 2, by rw [gnorm_eq_int, ha, hb]; push_cast; ring⟩
          have hN : q ^ 2 ∣ gnorm w := by exact_mod_cast hZ
          exact (Nat.le_of_dvd ((gnorm_pos_iff w).2 hw0_ne) hN).trans (mem_gBall.1 (Finset.mem_filter.1 hwB).1)
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨q, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hN0q, hqN1⟩, hq, hq3, hq2_le⟩,
          Finset.mem_filter.2 ⟨hwB, hqdvd⟩⟩)
    have hc_u : (W_gap.card : ℝ) ≤
        (∑ q ∈ Q1, (((oddEvenBall M).filter (fun w => q ∣ gnorm w)).card : ℝ)) +
        (∑ q ∈ Q3, (((oddEvenBall M).filter (fun w => q ∣ gnorm w)).card : ℝ)) := by
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_biUnion_le (s := Q1) (t := fun q => (oddEvenBall M).filter (fun w => q ∣ gnorm w))
      have h3 := Finset.card_biUnion_le (s := Q3) (t := fun q => (oddEvenBall M).filter (fun w => q ∣ gnorm w))
      exact_mod_cast (h1.trans (Nat.add_le_add h2 h3))
    have hQ1_sum : ∑ q ∈ Q1, (((oddEvenBall M).filter (fun w => q ∣ gnorm w)).card : ℝ) ≤
        (Q1.card : ℝ) * ((Real.pi / 2) * (M : ℝ) / (N0 : ℝ) + 20 * Real.sqrt ((M : ℝ) / (N0 : ℝ)) + 58) := by
      refine (Finset.sum_le_sum fun q hq => ?_).trans (by rw [Finset.sum_const, nsmul_eq_mul])
      rcases Finset.mem_filter.1 hq with ⟨hqI, hqpr, hq4⟩
      have hN0q : (N0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Ico.1 hqI).1
      have hb := card_oddEvenBall_dvd_prime_le M q hqpr (by omega)
      rw [if_pos hq4] at hb
      have hdiv1 : (Real.pi / 2) * (M : ℝ) / (q : ℝ) ≤ (Real.pi / 2) * (M : ℝ) / (N0 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hN0_pos hN0q
      have hsq1 : Real.sqrt ((M : ℝ) / (q : ℝ)) ≤ Real.sqrt ((M : ℝ) / (N0 : ℝ)) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hN0_pos hN0q)
      linarith
    have hQ3_sum : ∑ q ∈ Q3, (((oddEvenBall M).filter (fun w => q ∣ gnorm w)).card : ℝ) ≤
        (Q3.card : ℝ) * ((Real.pi / 4) * (M : ℝ) / (N0 : ℝ) ^ 2 + 10 * Real.sqrt ((M : ℝ) / (N0 : ℝ) ^ 2) + 29) := by
      refine (Finset.sum_le_sum fun q hq => ?_).trans (by rw [Finset.sum_const, nsmul_eq_mul])
      rcases Finset.mem_filter.1 hq with ⟨hqI, hqpr, hq3, hq2⟩
      have hN0q : (N0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Ico.1 hqI).1
      have hN0q2 : (N0 : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := pow_le_pow_left₀ hN0_pos.le hN0q 2
      have hb := card_oddEvenBall_dvd_prime_le M q hqpr (by omega)
      rw [if_neg (by omega), if_pos hq2] at hb
      have hdiv1 : (Real.pi / 4) * (M : ℝ) / (q : ℝ) ^ 2 ≤ (Real.pi / 4) * (M : ℝ) / (N0 : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hN0q2
      have hsq1 : Real.sqrt ((M : ℝ) / (q : ℝ) ^ 2) ≤ Real.sqrt ((M : ℝ) / (N0 : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (by positivity) hN0q2)
      linarith
    linarith
  have hW_diag_bd : ∑ p ∈ Pj, ((W0.filter (fun w => p ∣ gnorm w)).card : ℝ) ≤
      (Pj.card : ℝ) * ((Real.pi / 2) * (M : ℝ) / (N0 : ℝ) + 20 * Real.sqrt ((M : ℝ) / (N0 : ℝ)) + 58) := by
    refine (Finset.sum_le_sum fun p hp => ?_).trans (by rw [Finset.sum_const, nsmul_eq_mul])
    rcases Finset.mem_filter.1 hp with ⟨hpI, hpr, hp4⟩
    have hN0p : (N0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ioc.1 hpI).1.le
    have hsub : W0.filter (fun w => p ∣ gnorm w) ⊆ (oddEvenBall M).filter (fun w => p ∣ gnorm w) :=
      fun w hw => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).1, (Finset.mem_filter.1 hw).2⟩
    have hc : ((W0.filter (fun w => p ∣ gnorm w)).card : ℝ) ≤ (((oddEvenBall M).filter (fun w => p ∣ gnorm w)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hb := card_oddEvenBall_dvd_prime_le M p hpr (by omega)
    rw [if_pos hp4] at hb
    have hdiv1 : (Real.pi / 2) * (M : ℝ) / (p : ℝ) ≤ (Real.pi / 2) * (M : ℝ) / (N0 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hN0_pos hN0p
    have hsq1 : Real.sqrt ((M : ℝ) / (p : ℝ)) ≤ Real.sqrt ((M : ℝ) / (N0 : ℝ)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hN0_pos hN0p)
    linarith
  -- Step 4: Combine using sieveV1/sieveV0 ≤ partialBias z0 * (z_sieve-1)/(z_sieve-2) and ≤ 3/2!
  have hrat_pb := sieveV1_div_sieveV0_le_partialBias z_sieve z0 hz hzz0
  have hrat_32 : sieveV1 z_sieve / sieveV0 z_sieve ≤ 3 / 2 := by
    have h1 : sieveV1 z_sieve / sieveV0 z_sieve ≤ partialBias z_sieve := by
      rw [sieveV1_eq_sieveProdA, ← partialBias_mul_sieveProdB, div_le_iff₀ hV0_pos]
      exact mul_le_mul_of_nonneg_left (sieveProdB_le_sieveV0 z_sieve) (by linarith [(partialBias_bounds z_sieve).1])
    exact h1.trans (partialBias_bounds z_sieve).2
  have hrat_nn : 0 ≤ sieveV1 z_sieve / sieveV0 z_sieve := by positivity
  have hmain_comb : (sieveV1 z_sieve / sieveV0 z_sieve) * ((Pj.card : ℝ) * (W0.card : ℝ)) ≤
      (1 / 2) * partialBias z0 * (((z_sieve : ℝ) - 1) / ((z_sieve : ℝ) - 2)) *
        (∑ p ∈ Pj, ((ballSiftedDiv X' p p).card : ℝ)) +
      (3 / 2) * (Pj.card : ℝ) *
        ((Q1.card : ℝ) * ((Real.pi / 2) * (M : ℝ) / (N0 : ℝ) + 20 * Real.sqrt ((M : ℝ) / (N0 : ℝ)) + 58) +
         (Q3.card : ℝ) * ((Real.pi / 4) * (M : ℝ) / (N0 : ℝ) ^ 2 + 10 * Real.sqrt ((M : ℝ) / (N0 : ℝ) ^ 2) + 29)) +
      (3 / 2) * (Pj.card : ℝ) * ((Real.pi / 2) * (M : ℝ) / (N0 : ℝ) + 20 * Real.sqrt ((M : ℝ) / (N0 : ℝ)) + 58) := by
    have hhalf : (Pj.card : ℝ) * (W0.card : ℝ) ≤
        (1 / 2) * (∑ p ∈ Pj, ((ballSiftedDiv X' p p).card : ℝ)) +
        (Pj.card : ℝ) * (W_gap.card : ℝ) +
        (∑ p ∈ Pj, ((W0.filter (fun w => p ∣ gnorm w)).card : ℝ)) := by linarith
    have hm1 := mul_le_mul_of_nonneg_left hhalf hrat_nn
    rw [mul_add, mul_add] at hm1
    have ht1 : (sieveV1 z_sieve / sieveV0 z_sieve) * ((1 / 2) * (∑ p ∈ Pj, ((ballSiftedDiv X' p p).card : ℝ))) ≤
        (1 / 2) * partialBias z0 * (((z_sieve : ℝ) - 1) / ((z_sieve : ℝ) - 2)) *
          (∑ p ∈ Pj, ((ballSiftedDiv X' p p).card : ℝ)) := by
      have h1 : (sieveV1 z_sieve / sieveV0 z_sieve) * ((1 / 2) * (∑ p ∈ Pj, ((ballSiftedDiv X' p p).card : ℝ))) =
          (1 / 2) * (sieveV1 z_sieve / sieveV0 z_sieve) * (∑ p ∈ Pj, ((ballSiftedDiv X' p p).card : ℝ)) := by ring
      rw [h1, mul_assoc (1 / 2 : ℝ) (partialBias z0)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat_pb (by norm_num))
        (Finset.sum_nonneg fun _ _ => by positivity)
    have ht2 : (sieveV1 z_sieve / sieveV0 z_sieve) * ((Pj.card : ℝ) * (W_gap.card : ℝ)) ≤
        (3 / 2) * (Pj.card : ℝ) *
          ((Q1.card : ℝ) * ((Real.pi / 2) * (M : ℝ) / (N0 : ℝ) + 20 * Real.sqrt ((M : ℝ) / (N0 : ℝ)) + 58) +
           (Q3.card : ℝ) * ((Real.pi / 4) * (M : ℝ) / (N0 : ℝ) ^ 2 + 10 * Real.sqrt ((M : ℝ) / (N0 : ℝ) ^ 2) + 29)) := by
      calc (sieveV1 z_sieve / sieveV0 z_sieve) * ((Pj.card : ℝ) * (W_gap.card : ℝ))
          ≤ (3 / 2) * ((Pj.card : ℝ) * (W_gap.card : ℝ)) := mul_le_mul_of_nonneg_right hrat_32 (by positivity)
        _ = (3 / 2) * (Pj.card : ℝ) * (W_gap.card : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hW_gap_bd (by positivity)
    have ht3 : (sieveV1 z_sieve / sieveV0 z_sieve) * (∑ p ∈ Pj, ((W0.filter (fun w => p ∣ gnorm w)).card : ℝ)) ≤
        (3 / 2) * (Pj.card : ℝ) * ((Real.pi / 2) * (M : ℝ) / (N0 : ℝ) + 20 * Real.sqrt ((M : ℝ) / (N0 : ℝ)) + 58) := by
      calc (sieveV1 z_sieve / sieveV0 z_sieve) * (∑ p ∈ Pj, ((W0.filter (fun w => p ∣ gnorm w)).card : ℝ))
          ≤ (3 / 2) * (∑ p ∈ Pj, ((W0.filter (fun w => p ∣ gnorm w)).card : ℝ)) :=
              mul_le_mul_of_nonneg_right hrat_32 (Finset.sum_nonneg fun _ _ => by positivity)
        _ ≤ (3 / 2) * ((Pj.card : ℝ) * ((Real.pi / 2) * (M : ℝ) / (N0 : ℝ) + 20 * Real.sqrt ((M : ℝ) / (N0 : ℝ)) + 58)) :=
              mul_le_mul_of_nonneg_left hW_diag_bd (by norm_num)
        _ = _ := by ring
    linarith
  linarith [h8, hsum_W0, hmain_rew, hmain_comb]

/-! ### Section 3: Geometric Box Partition and Pillar 3 Main Theorem -/

/-- Recursive geometric grid starting at `a` with relative step `1 / 50000`. -/
def geomGrid (a : ℕ) : ℕ → ℕ
  | 0 => a
  | k + 1 => geomGrid a k + max 1 (geomGrid a k / 50000)

lemma geomGrid_strictMono (a : ℕ) : StrictMono (geomGrid a) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  dsimp only [geomGrid]
  have : 1 ≤ max 1 (geomGrid a k / 50000) := le_max_left _ _
  omega

lemma geomGrid_ge (a k : ℕ) : a + k ≤ geomGrid a k := by
  induction k with
  | zero => simp [geomGrid]
  | succ m ih =>
    dsimp only [geomGrid]
    have : 1 ≤ max 1 (geomGrid a m / 50000) := le_max_left _ _
    omega

lemma geomGrid_step_bounds (a k : ℕ) (ha : 50000 ≤ a) :
    geomGrid a k < geomGrid a (k + 1) ∧
    geomGrid a k / 50000 ≤ geomGrid a (k + 1) - geomGrid a k ∧
    geomGrid a (k + 1) ≤ geomGrid a k + geomGrid a k / 50000 + 2 ∧
    geomGrid a (k + 1) = geomGrid a k + geomGrid a k / 50000 := by
  have hge : 50000 ≤ geomGrid a k := by have := geomGrid_ge a k; omega
  have hmax : max 1 (geomGrid a k / 50000) = geomGrid a k / 50000 := max_eq_right (by omega)
  dsimp only [geomGrid]
  rw [hmax]
  omega

/-- Disjointness of `ballSiftedDiv X' p p` across distinct primes `p`: `p` is the unique least prime factor of `gnorm w`. -/
lemma ballSiftedDiv_disjoint (X' : ℕ) {p1 p2 : ℕ} (hp1 : Nat.Prime p1) (hp2 : Nat.Prime p2) (hne : p1 ≠ p2) :
    Disjoint (ballSiftedDiv X' p1 p1) (ballSiftedDiv X' p2 p2) := by
  rw [Finset.disjoint_left]; intro w h1 h2
  rcases Finset.mem_filter.1 h1 with ⟨_, hd1, hno1⟩
  rcases Finset.mem_filter.1 h2 with ⟨_, hd2, hno2⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hno2 p1 hp1 hlt hd1
  · exact hno1 p2 hp2 hgt hd2

/-- Sum of `(ballSiftedDiv X' p p).card` over any finset of primes is at most `(oddEvenBall X').card`. -/
lemma sum_ballSiftedDiv_le_card_oddEvenBall (X' : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    ∑ p ∈ P, (ballSiftedDiv X' p p).card ≤ (oddEvenBall X').card := by
  rw [← Finset.card_biUnion (fun p1 hp1 p2 hp2 hne => ballSiftedDiv_disjoint X' (hP p1 hp1) (hP p2 hp2) hne)]
  exact Finset.card_le_card (Finset.biUnion_subset.2 fun p _ => Finset.filter_subset _ _)

/-- Sum of `1 / gnorm z` over `z ∈ oddEvenPrimes a b` is at most `4 * ∑_{π ∈ gPrimeAnnulus a (b + 1)} 1 / gnorm π`. -/
lemma sum_oddEvenPrimes_inv_gnorm_le (a b : ℕ) (ha : 4 ≤ a) (hab : a ≤ b) :
    ∑ z ∈ oddEvenPrimes a b, (1 : ℝ) / (gnorm z : ℝ) ≤
      4 * ∑ π ∈ gPrimeAnnulus a (b + 1), (1 : ℝ) / (gnorm π : ℝ) := by
  have hmaps : ∀ z ∈ oddEvenPrimes a b, primary z ∈ gPrimeAnnulus a (b + 1) := by
    intro z hz
    have hzi := mem_oddEvenPrimes.1 hz
    refine Finset.mem_filter.2 ⟨mem_gPrimaryPrimes.2 ⟨isPrimaryPrime_primary hzi.1, ?_⟩, ?_⟩
    · rw [gnorm_primary]; omega
    · rw [gnorm_primary]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_le_sum fun π hπ => ?_
  have hconst : ∀ z ∈ (oddEvenPrimes a b).filter (fun z => primary z = π),
      (1 : ℝ) / (gnorm z : ℝ) = (1 : ℝ) / (gnorm π : ℝ) := fun z hz => by
    rw [← (Finset.mem_filter.1 hz).2, gnorm_primary]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hsub : (oddEvenPrimes a b).filter (fun z => primary z = π) ⊆ gUnits.image (fun u => u * π) := by
    intro z hz
    have hass : Associated π z := (Finset.mem_filter.1 hz).2 ▸ primary_associated z
    rcases hass with ⟨u, hu⟩
    refine Finset.mem_image.2 ⟨(u : GaussianInt), (mem_gUnits_iff _).2 u.isUnit, ?_⟩
    rw [mul_comm]; exact hu
  have hc : ((oddEvenPrimes a b).filter (fun z => primary z = π)).card ≤ 4 :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by decide : gUnits.card ≤ 4))
  exact_mod_cast hc

/-- Geometric sum bound on `geomGrid`: for `a ≥ 50000`, `∑_{j < J} geomGrid a j ≤ 100000 * geomGrid a J`. -/
lemma sum_geomGrid_le (a J : ℕ) (ha : 50000 ≤ a) :
    ∑ j ∈ Finset.range J, (geomGrid a j : ℝ) ≤ 100000 * (geomGrid a J : ℝ) := by
  have hstep : ∀ j : ℕ, (geomGrid a j : ℝ) ≤ 100000 * ((geomGrid a (j + 1) : ℝ) - (geomGrid a j : ℝ)) := by
    intro j
    have hge : 50000 ≤ geomGrid a j := by have := geomGrid_ge a j; omega
    have hst := (geomGrid_step_bounds a j ha).2.2.2
    have hnat : geomGrid a j ≤ 100000 * (geomGrid a j / 50000) := by omega
    have hdiff : (geomGrid a (j + 1) : ℝ) - (geomGrid a j : ℝ) = ((geomGrid a j / 50000 : ℕ) : ℝ) := by
      rw [hst, Nat.cast_add]; ring
    rw [hdiff]
    exact_mod_cast hnat
  have htele : ∑ j ∈ Finset.range J, ((geomGrid a (j + 1) : ℝ) - (geomGrid a j : ℝ)) =
      (geomGrid a J : ℝ) - (geomGrid a 0 : ℝ) := by
    induction J with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  calc ∑ j ∈ Finset.range J, (geomGrid a j : ℝ)
      ≤ ∑ j ∈ Finset.range J, 100000 * ((geomGrid a (j + 1) : ℝ) - (geomGrid a j : ℝ)) :=
          Finset.sum_le_sum fun j _ => hstep j
    _ = 100000 * ((geomGrid a J : ℝ) - (geomGrid a 0 : ℝ)) := by rw [← Finset.mul_sum, htele]
    _ ≤ 100000 * (geomGrid a J : ℝ) := by linarith [(Nat.cast_nonneg (α := ℝ) (geomGrid a 0))]

/-- Upper bound on the number of geometric steps `J` to reach `z1` from `a ≥ 100000`:
`(1 + 1/100000)^j * a ≤ geomGrid a j`, hence if `geomGrid a (J - 1) < z1`, `(J : ℝ) ≤ 200000 * Real.log (z1 : ℝ) + 2`. -/
lemma geomGrid_exp_lower (a k : ℕ) (ha : 100000 ≤ a) :
    (a : ℝ) * (1 + 1 / (100000 : ℝ)) ^ k ≤ (geomGrid a k : ℝ) := by
  induction k with
  | zero => simp [geomGrid]
  | succ m ih =>
    have hge : 100000 ≤ geomGrid a m := by have := geomGrid_ge a m; omega
    have hst := (geomGrid_step_bounds a m (by omega)).2.2.2
    have hdiv : (geomGrid a m : ℝ) / 100000 ≤ ((geomGrid a m / 50000 : ℕ) : ℝ) := by
      have h1 : (geomGrid a m : ℝ) / 50000 - 1 ≤ ((geomGrid a m / 50000 : ℕ) : ℝ) := by
        have : (geomGrid a m : ℝ) < (((geomGrid a m / 50000) + 1 : ℕ) : ℝ) * 50000 := by
          rw [mul_comm]
          exact_mod_cast Nat.lt_mul_div_succ (geomGrid a m) (by norm_num : 0 < 50000)
        push_cast at this; linarith
      have h2 : (100000 : ℝ) ≤ (geomGrid a m : ℝ) := by exact_mod_cast hge
      linarith
    have hstep : (geomGrid a m : ℝ) * (1 + 1 / (100000 : ℝ)) ≤ (geomGrid a (m + 1) : ℝ) := by
      rw [hst, Nat.cast_add]; linarith
    calc (a : ℝ) * (1 + 1 / (100000 : ℝ)) ^ (m + 1)
        = ((a : ℝ) * (1 + 1 / (100000 : ℝ)) ^ m) * (1 + 1 / (100000 : ℝ)) := by ring
      _ ≤ (geomGrid a m : ℝ) * (1 + 1 / (100000 : ℝ)) :=
            mul_le_mul_of_nonneg_right ih (by norm_num)
      _ ≤ (geomGrid a (m + 1) : ℝ) := hstep


end FouvryIwaniec1997

import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRootCount

/-!
# Cubic Dirichlet Series Coefficients and Convolution Non-Negativity

Builds the arithmetic layer for L(s, chi_3) and zeta_{Q(omega)}^{(6)}(s):
1. Reality of chi3NormCoeff n, defining aReal n : R with (aReal n : C) = chi3NormCoeff n.
2. Odd primary norm count bNat n (vanishing on even n) and parity characterization
   2 | norm z <-> (2 | z.a /\ 2 | z.b).
3. Multiplicativity of primaryNormSet, aReal, and bNat on coprime integers via Bezout
   in the Euclidean domain EisInt.
4. Exact prime-power formulas for aReal (p^k) and bNat (p^k) for all primes p.
5. Non-negativity of the Dirichlet convolution cReal = bNat * aReal * aReal with cReal 1 = 1,
   which directly drives the elementary proof of L(1, chi_3) > 0 in Module 3B.
-/

namespace HeathBrown2001

open Finset

/-- chi3NormCoeff n is fixed by complex conjugation. -/
lemma chi3NormCoeff_conj_self (n : ℕ) :
    starRingEnd ℂ (chi3NormCoeff n) = chi3NormCoeff n := by
  unfold chi3NormCoeff
  rw [map_sum]
  refine Finset.sum_bij (fun z _ => EisInt.conj z) ?_ ?_ ?_ ?_
  · intro z hz
    rw [mem_primaryNormSet_iff] at hz ⊢
    exact ⟨EisInt.isPrimary_conj hz.1, by rw [EisInt.norm_conj, hz.2]⟩
  · intro z1 _ z2 _ h
    have h1 := congrArg EisInt.conj h
    simpa [EisInt.conj_conj] using h1
  · intro z hz
    refine ⟨EisInt.conj z, ?_, EisInt.conj_conj z⟩
    rw [mem_primaryNormSet_iff] at hz ⊢
    exact ⟨EisInt.isPrimary_conj hz.1, by rw [EisInt.norm_conj, hz.2]⟩
  · intro z _
    exact (EisInt.chi3_conj z).symm

/-- chi3NormCoeff n has zero imaginary part. -/
lemma chi3NormCoeff_im_zero (n : ℕ) : (chi3NormCoeff n).im = 0 := by
  have h := congrArg Complex.im (chi3NormCoeff_conj_self n)
  simp only [Complex.conj_im] at h
  linarith

/-- Real-valued Dirichlet coefficient a_n = Re(chi3NormCoeff n). -/
noncomputable def aReal (n : ℕ) : ℝ := (chi3NormCoeff n).re

lemma aReal_cast_eq (n : ℕ) : (aReal n : ℂ) = chi3NormCoeff n := by
  apply Complex.ext
  · simp [aReal]
  · simp [chi3NormCoeff_im_zero]

lemma aReal_zero : aReal 0 = 0 := by
  have h : primaryNormSet 0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro z hz
    have ⟨hp, hn⟩ := mem_primaryNormSet_iff.mp hz
    have hz0 : z = 0 := (EisInt.norm_eq_zero_iff z).mp (by simpa using hn)
    subst hz0
    have : (0 : ℤ) % 3 = 1 := hp.1
    omega
  unfold aReal chi3NormCoeff
  rw [h, Finset.sum_empty]
  simp

lemma aReal_one : aReal 1 = 1 := by
  have h : primaryNormSet 1 = {1} := by
    ext z
    rw [mem_primaryNormSet_iff, mem_singleton]
    constructor
    · rintro ⟨hp, hn⟩
      have hu : IsUnit z := (EisInt.isUnit_iff_norm_eq_one z).mpr (by simpa using hn)
      have h1p : EisInt.IsPrimary (1 : EisInt) := ⟨by decide, by decide⟩
      exact EisInt.eq_of_isPrimary_of_unit_mul hp h1p hu (by ring)
    · rintro rfl
      exact ⟨⟨by decide, by decide⟩, by unfold EisInt.norm; decide⟩
  unfold aReal chi3NormCoeff
  rw [h, Finset.sum_singleton]
  have h1 : EisInt.chi3 1 = 1 := by
    unfold EisInt.chi3
    have h1p : EisInt.IsPrimary (1 : EisInt) := ⟨by decide, by decide⟩
    simp only [h1p, ↓reduceIte, EisInt.chi3Mod2_one]
  rw [h1]
  simp

/-- Parity of Eisenstein norm: 2 | norm z iff 2 | z.a and 2 | z.b. -/
lemma norm_even_iff (z : EisInt) :
    EisInt.norm z % 2 = 0 ↔ z.a % 2 = 0 ∧ z.b % 2 = 0 := by
  unfold EisInt.norm
  have ha : z.a % 2 = 0 ∨ z.a % 2 = 1 := Int.emod_two_eq_zero_or_one z.a
  have hb : z.b % 2 = 0 ∨ z.b % 2 = 1 := Int.emod_two_eq_zero_or_one z.b
  have hmod : (z.a ^ 2 - z.a * z.b + z.b ^ 2) % 2 =
      ((z.a % 2) * (z.a % 2) - (z.a % 2) * (z.b % 2) + (z.b % 2) * (z.b % 2)) % 2 := by
    simp only [sq]
    rw [Int.add_emod, Int.sub_emod, Int.mul_emod z.a z.a, Int.mul_emod z.a z.b,
        Int.mul_emod z.b z.b, ← Int.sub_emod, ← Int.add_emod]
  rw [hmod]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]

lemma aReal_of_even {n : ℕ} (hn : n % 2 = 0) : aReal n = 0 := by
  have h0 : chi3NormCoeff n = 0 := by
    unfold chi3NormCoeff
    refine Finset.sum_eq_zero (fun z hz => ?_)
    have ⟨hp, hnorm⟩ := mem_primaryNormSet_iff.mp hz
    have hev : EisInt.norm z % 2 = 0 := by omega
    have ⟨ha, hb⟩ := (norm_even_iff z).mp hev
    unfold EisInt.chi3 EisInt.chi3Mod2
    simp [hp, ha, hb]
  unfold aReal
  rw [h0]
  simp

/-- Count of primary Eisenstein integers of odd norm n (0 for even n). -/
def bNat (n : ℕ) : ℕ :=
  if n % 2 = 0 then 0 else (primaryNormSet n).card

lemma bNat_zero : bNat 0 = 0 := by unfold bNat; simp

lemma bNat_one : bNat 1 = 1 := by
  unfold bNat
  simp only [Nat.one_mod, one_ne_zero, ↓reduceIte]
  have h : primaryNormSet 1 = {1} := by
    ext z
    rw [mem_primaryNormSet_iff, mem_singleton]
    constructor
    · rintro ⟨hp, hn⟩
      have hu : IsUnit z := (EisInt.isUnit_iff_norm_eq_one z).mpr (by simpa using hn)
      have h1p : EisInt.IsPrimary (1 : EisInt) := ⟨by decide, by decide⟩
      exact EisInt.eq_of_isPrimary_of_unit_mul hp h1p hu (by ring)
    · rintro rfl
      exact ⟨⟨by decide, by decide⟩, by unfold EisInt.norm; decide⟩
  rw [h, card_singleton]

lemma bNat_of_even {n : ℕ} (hn : n % 2 = 0) : bNat n = 0 := by
  unfold bNat; simp [hn]

lemma abs_aReal_le_bNat (n : ℕ) : |aReal n| ≤ (bNat n : ℝ) := by
  by_cases hev : n % 2 = 0
  · rw [aReal_of_even hev, bNat_of_even hev]; simp
  · have hodd : n % 2 ≠ 0 := hev
    have hnorm : |aReal n| = ‖chi3NormCoeff n‖ := by
      rw [← aReal_cast_eq n, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    unfold chi3NormCoeff bNat
    simp only [hodd, ↓reduceIte]
    calc ‖∑ z ∈ primaryNormSet n, EisInt.chi3 z‖
        ≤ ∑ z ∈ primaryNormSet n, ‖EisInt.chi3 z‖ := norm_sum_le _ _
      _ ≤ ∑ _z ∈ primaryNormSet n, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun z _ => ?_)
          unfold EisInt.chi3 EisInt.chi3Mod2
          split_ifs
          · have h1 : ‖EisInt.zeta3‖ = 1 := by
              have hcube : EisInt.zeta3 ^ 3 = 1 := EisInt.zeta3_cube
              have hn3 : ‖EisInt.zeta3‖ ^ 3 = 1 := by
                rw [← norm_pow, hcube, norm_one]
              have hnn : 0 ≤ ‖EisInt.zeta3‖ := norm_nonneg _
              nlinarith [sq_nonneg (‖EisInt.zeta3‖ - 1)]
            have ha := Int.emod_two_eq_zero_or_one z.a
            have hb := Int.emod_two_eq_zero_or_one z.b
            rcases ha with ha | ha <;> rcases hb with hb | hb <;>
              simp [ha, hb, h1]
          · simp
      _ = ((primaryNormSet n).card : ℝ) := by simp

/-! ### Multiplicativity on Coprime Integers via Bezout in EisInt -/

private lemma eisInt_norm_dvd_of_dvd {x y : EisInt} (h : x ∣ y) :
    (EisInt.norm x).toNat ∣ (EisInt.norm y).toNat := by
  rcases h with ⟨k, rfl⟩
  rw [EisInt.norm_mul]
  refine ⟨(EisInt.norm k).toNat, ?_⟩
  have hx := EisInt.norm_nonneg x
  have hk := EisInt.norm_nonneg k
  have hcast : (((EisInt.norm x).toNat * (EisInt.norm k).toNat : ℕ) : ℤ) =
      EisInt.norm x * EisInt.norm k := by
    push_cast
    rw [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hk]
  have hcast2 : (((EisInt.norm x * EisInt.norm k).toNat : ℕ) : ℤ) =
      EisInt.norm x * EisInt.norm k :=
    Int.toNat_of_nonneg (mul_nonneg hx hk)
  exact_mod_cast (hcast2.trans hcast.symm)

private lemma isUnit_gcd_of_coprime_norm {x y : EisInt}
    (hcop : Nat.Coprime (EisInt.norm x).toNat (EisInt.norm y).toNat) :
    IsUnit (EuclideanDomain.gcd x y) := by
  set g := EuclideanDomain.gcd x y
  have hdx : (EisInt.norm g).toNat ∣ (EisInt.norm x).toNat :=
    eisInt_norm_dvd_of_dvd (EuclideanDomain.gcd_dvd_left x y)
  have hdy : (EisInt.norm g).toNat ∣ (EisInt.norm y).toNat :=
    eisInt_norm_dvd_of_dvd (EuclideanDomain.gcd_dvd_right x y)
  have hd1 : (EisInt.norm g).toNat ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hdx hdy
  have h1 : (EisInt.norm g).toNat = 1 := Nat.dvd_one.mp hd1
  have hnn := EisInt.norm_nonneg g
  exact (EisInt.isUnit_iff_norm_eq_one g).mpr (by omega)

private lemma eisInt_dvd_of_dvd_mul_of_coprime_norm {x y z : EisInt}
    (hdvd : x ∣ y * z)
    (hcop : Nat.Coprime (EisInt.norm x).toNat (EisInt.norm z).toNat) :
    x ∣ y := by
  set g := EuclideanDomain.gcd x z
  have hgu : IsUnit g := isUnit_gcd_of_coprime_norm hcop
  rcases hgu with ⟨u, hu⟩
  have hbez : g = x * EuclideanDomain.gcdA x z + z * EuclideanDomain.gcdB x z :=
    EuclideanDomain.gcd_eq_gcd_ab x z
  rcases hdvd with ⟨k, hk⟩
  refine ⟨y * EuclideanDomain.gcdA x z * (↑u⁻¹ : EisInt) +
      k * EuclideanDomain.gcdB x z * (↑u⁻¹ : EisInt), ?_⟩
  have h1 : (↑u : EisInt) * (↑u⁻¹ : EisInt) = 1 := by
    exact_mod_cast u.mul_inv
  calc y = y * ((↑u : EisInt) * (↑u⁻¹ : EisInt)) := by rw [h1, mul_one]
    _ = y * (g * (↑u⁻¹ : EisInt)) := by rw [hu]
    _ = y * ((x * EuclideanDomain.gcdA x z + z * EuclideanDomain.gcdB x z) * (↑u⁻¹ : EisInt)) := by
        rw [hbez]
    _ = x * (y * EuclideanDomain.gcdA x z * (↑u⁻¹ : EisInt)) +
        (y * z) * (EuclideanDomain.gcdB x z * (↑u⁻¹ : EisInt)) := by ring
    _ = x * (y * EuclideanDomain.gcdA x z * (↑u⁻¹ : EisInt)) +
        (x * k) * (EuclideanDomain.gcdB x z * (↑u⁻¹ : EisInt)) := by rw [hk]
    _ = x * (y * EuclideanDomain.gcdA x z * (↑u⁻¹ : EisInt) +
        k * EuclideanDomain.gcdB x z * (↑u⁻¹ : EisInt)) := by ring

private lemma eisInt_mul_dvd_of_coprime_norm {x y z : EisInt}
    (hxz : x ∣ z) (hyz : y ∣ z)
    (hcop : Nat.Coprime (EisInt.norm x).toNat (EisInt.norm y).toNat) :
    x * y ∣ z := by
  rcases hxz with ⟨k, rfl⟩
  have hyk : y ∣ k := by
    have : y ∣ k * x := by rw [mul_comm]; exact hyz
    exact eisInt_dvd_of_dvd_mul_of_coprime_norm this hcop.symm
  rcases hyk with ⟨m, rfl⟩
  exact ⟨m, by ring⟩

private lemma eisInt_norm_pow (z : EisInt) (n : ℕ) :
    EisInt.norm (z ^ n) = EisInt.norm z ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; unfold EisInt.norm; decide
  | succ n ih => rw [pow_succ, pow_succ, EisInt.norm_mul, ih]

private lemma exists_unit_mul_isPrimary {z : EisInt} (h3 : EisInt.norm z % 3 ≠ 0) :
    ∃ e : EisInt, IsUnit e ∧ EisInt.IsPrimary (e * z) := by
  have ha : z.a % 3 = 0 ∨ z.a % 3 = 1 ∨ z.a % 3 = 2 := by omega
  have hb : z.b % 3 = 0 ∨ z.b % 3 = 1 ∨ z.b % 3 = 2 := by omega
  have hn_mod : EisInt.norm z % 3 =
      ((z.a % 3) * (z.a % 3) - (z.a % 3) * (z.b % 3) + (z.b % 3) * (z.b % 3)) % 3 := by
    unfold EisInt.norm; simp only [sq]
    rw [Int.add_emod, Int.sub_emod, Int.mul_emod z.a z.a, Int.mul_emod z.a z.b,
        Int.mul_emod z.b z.b, ← Int.sub_emod, ← Int.add_emod]
  have hcheck : ∀ (e : EisInt) (ra rb : ℤ), z.a % 3 = ra → z.b % 3 = rb →
      EisInt.norm e = 1 →
      ((e.a % 3 * ra % 3 - e.b % 3 * rb % 3) % 3 = 1 ∧
       ((e.a % 3 * rb % 3 + e.b % 3 * ra % 3) % 3 - e.b % 3 * rb % 3) % 3 = 0) →
      ∃ e' : EisInt, IsUnit e' ∧ EisInt.IsPrimary (e' * z) := by
    intro e ra rb ha' hb' he ⟨h1, h2⟩
    refine ⟨e, (EisInt.isUnit_iff_norm_eq_one e).mpr he, ?_, ?_⟩
    · rw [EisInt.mul_a, Int.sub_emod, Int.mul_emod e.a z.a, Int.mul_emod e.b z.b, ha', hb']
      exact h1
    · rw [EisInt.mul_b, Int.sub_emod, Int.add_emod, Int.mul_emod e.a z.b, Int.mul_emod e.b z.a,
          Int.mul_emod e.b z.b, ha', hb']
      exact h2
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
  · exfalso; rw [hn_mod, ha, hb] at h3; exact h3 (by decide)
  · exact hcheck ⟨-1, -1⟩ 0 1 ha hb (by unfold EisInt.norm; decide) (by decide)
  · exact hcheck ⟨1, 1⟩ 0 2 ha hb (by unfold EisInt.norm; decide) (by decide)
  · exact hcheck ⟨1, 0⟩ 1 0 ha hb (by unfold EisInt.norm; decide) (by decide)
  · exact hcheck ⟨0, -1⟩ 1 1 ha hb (by unfold EisInt.norm; decide) (by decide)
  · exfalso; rw [hn_mod, ha, hb] at h3; exact h3 (by decide)
  · exact hcheck ⟨-1, 0⟩ 2 0 ha hb (by unfold EisInt.norm; decide) (by decide)
  · exfalso; rw [hn_mod, ha, hb] at h3; exact h3 (by decide)
  · exact hcheck ⟨0, 1⟩ 2 2 ha hb (by unfold EisInt.norm; decide) (by decide)

private lemma primaryNormSet_mul_bij {m n : ℕ} (hcop : Nat.Coprime m n) :
    primaryNormSet (m * n) =
      (primaryNormSet m ×ˢ primaryNormSet n).image (fun p : EisInt × EisInt => p.1 * p.2) ∧
    Set.InjOn (fun p : EisInt × EisInt => p.1 * p.2)
      ((primaryNormSet m ×ˢ primaryNormSet n : Finset (EisInt × EisInt)) : Set (EisInt × EisInt)) := by
  constructor
  · ext z
    rw [mem_primaryNormSet_iff, mem_image]
    constructor
    · rintro ⟨hz_prim, hz_norm⟩
      have hmn_ne : m * n ≠ 0 := by
        intro h0
        rw [h0] at hz_norm
        have hz0 : z = 0 := (EisInt.norm_eq_zero_iff z).mp (by simpa using hz_norm)
        subst hz0
        have : (0 : ℤ) % 3 = 1 := hz_prim.1
        omega
      have hm_ne : m ≠ 0 := left_ne_zero_of_mul hmn_ne
      have hn_ne : n ≠ 0 := right_ne_zero_of_mul hmn_ne
      set u0 : EisInt := EuclideanDomain.gcd z (m : EisInt)
      set u1 : EisInt := EuclideanDomain.gcd z (n : EisInt)
      have hnorm_m : EisInt.norm (m : EisInt) = (m : ℤ) ^ 2 := by
        have hmcast : (m : EisInt) = ((m : ℤ) : EisInt) := by
          norm_cast
        rw [hmcast, EisInt.intCast_eq]
        unfold EisInt.norm
        ring
      have hnorm_n : EisInt.norm (n : EisInt) = (n : ℤ) ^ 2 := by
        have hncast : (n : EisInt) = ((n : ℤ) : EisInt) := by
          norm_cast
        rw [hncast, EisInt.intCast_eq]
        unfold EisInt.norm
        ring
      have hu0_dvd_mn : (EisInt.norm u0).toNat ∣ m * n := by
        have h := eisInt_norm_dvd_of_dvd (EuclideanDomain.gcd_dvd_left z (m : EisInt))
        rwa [hz_norm, Int.toNat_natCast] at h
      have hu0_dvd_m2 : (EisInt.norm u0).toNat ∣ m * m := by
        have h := eisInt_norm_dvd_of_dvd (EuclideanDomain.gcd_dvd_right z (m : EisInt))
        rw [hnorm_m, sq] at h
        have hm2 : ((m : ℤ) * (m : ℤ)).toNat = m * m := by
          exact_mod_cast Int.toNat_natCast (m * m)
        rwa [hm2] at h
      have hu0_dvd_m : (EisInt.norm u0).toNat ∣ m := by
        have hgcd : Nat.gcd (m * n) (m * m) = m := by
          rw [Nat.gcd_mul_left, hcop.symm.gcd_eq_one, mul_one]
        rw [← hgcd]
        exact Nat.dvd_gcd hu0_dvd_mn hu0_dvd_m2
      have hu1_dvd_mn : (EisInt.norm u1).toNat ∣ m * n := by
        have h := eisInt_norm_dvd_of_dvd (EuclideanDomain.gcd_dvd_left z (n : EisInt))
        rwa [hz_norm, Int.toNat_natCast] at h
      have hu1_dvd_n2 : (EisInt.norm u1).toNat ∣ n * n := by
        have h := eisInt_norm_dvd_of_dvd (EuclideanDomain.gcd_dvd_right z (n : EisInt))
        rw [hnorm_n, sq] at h
        have hn2 : ((n : ℤ) * (n : ℤ)).toNat = n * n := by
          exact_mod_cast Int.toNat_natCast (n * n)
        rwa [hn2] at h
      have hu1_dvd_n : (EisInt.norm u1).toNat ∣ n := by
        have hgcd : Nat.gcd (m * n) (n * n) = n := by
          rw [mul_comm m n, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
        rw [← hgcd]
        exact Nat.dvd_gcd hu1_dvd_mn hu1_dvd_n2
      have hcop_u : Nat.Coprime (EisInt.norm u0).toNat (EisInt.norm u1).toNat :=
        hcop.coprime_dvd_left hu0_dvd_m |>.coprime_dvd_right hu1_dvd_n
      have hprod_dvd_z : u0 * u1 ∣ z :=
        eisInt_mul_dvd_of_coprime_norm
          (EuclideanDomain.gcd_dvd_left z (m : EisInt))
          (EuclideanDomain.gcd_dvd_left z (n : EisInt)) hcop_u
      have hz_dvd_prod : z ∣ u0 * u1 := by
        have hbez0 := EuclideanDomain.gcd_eq_gcd_ab z (m : EisInt)
        have hbez1 := EuclideanDomain.gcd_eq_gcd_ab z (n : EisInt)
        have hz_dvd_mn : z ∣ (m : EisInt) * (n : EisInt) := by
          refine ⟨EisInt.conj z, ?_⟩
          rw [EisInt.mul_conj, hz_norm]
          push_cast
          rfl
        rcases hz_dvd_mn with ⟨w, hw⟩
        refine ⟨z * EuclideanDomain.gcdA z (m : EisInt) * EuclideanDomain.gcdA z (n : EisInt) +
          (n : EisInt) * EuclideanDomain.gcdA z (m : EisInt) * EuclideanDomain.gcdB z (n : EisInt) +
          (m : EisInt) * EuclideanDomain.gcdB z (m : EisInt) * EuclideanDomain.gcdA z (n : EisInt) +
          w * EuclideanDomain.gcdB z (m : EisInt) * EuclideanDomain.gcdB z (n : EisInt), ?_⟩
        calc u0 * u1
            = (z * EuclideanDomain.gcdA z (m : EisInt) + (m : EisInt) * EuclideanDomain.gcdB z (m : EisInt)) *
              (z * EuclideanDomain.gcdA z (n : EisInt) + (n : EisInt) * EuclideanDomain.gcdB z (n : EisInt)) := by
                rw [← hbez0, ← hbez1]
          _ = z * (z * EuclideanDomain.gcdA z (m : EisInt) * EuclideanDomain.gcdA z (n : EisInt) +
                (n : EisInt) * EuclideanDomain.gcdA z (m : EisInt) * EuclideanDomain.gcdB z (n : EisInt) +
                (m : EisInt) * EuclideanDomain.gcdB z (m : EisInt) * EuclideanDomain.gcdA z (n : EisInt)) +
              ((m : EisInt) * (n : EisInt)) * (EuclideanDomain.gcdB z (m : EisInt) * EuclideanDomain.gcdB z (n : EisInt)) := by
                ring
          _ = z * (z * EuclideanDomain.gcdA z (m : EisInt) * EuclideanDomain.gcdA z (n : EisInt) +
                (n : EisInt) * EuclideanDomain.gcdA z (m : EisInt) * EuclideanDomain.gcdB z (n : EisInt) +
                (m : EisInt) * EuclideanDomain.gcdB z (m : EisInt) * EuclideanDomain.gcdA z (n : EisInt)) +
              (z * w) * (EuclideanDomain.gcdB z (m : EisInt) * EuclideanDomain.gcdB z (n : EisInt)) := by
                rw [hw]
          _ = _ := by ring
      have hnorm_prod : (EisInt.norm u0).toNat * (EisInt.norm u1).toNat = m * n := by
        have hd1 := eisInt_norm_dvd_of_dvd hprod_dvd_z
        have hd2 := eisInt_norm_dvd_of_dvd hz_dvd_prod
        have heq : (EisInt.norm (u0 * u1)).toNat = (EisInt.norm z).toNat := Nat.dvd_antisymm hd1 hd2
        rw [EisInt.norm_mul, hz_norm, Int.toNat_natCast] at heq
        have h0 := EisInt.norm_nonneg u0
        have h1 := EisInt.norm_nonneg u1
        have hmul_toNat : (EisInt.norm u0 * EisInt.norm u1).toNat =
            (EisInt.norm u0).toNat * (EisInt.norm u1).toNat := by
          have hc1 : (((EisInt.norm u0 * EisInt.norm u1).toNat : ℕ) : ℤ) = EisInt.norm u0 * EisInt.norm u1 :=
            Int.toNat_of_nonneg (mul_nonneg h0 h1)
          have hc2 : (((EisInt.norm u0).toNat * (EisInt.norm u1).toNat : ℕ) : ℤ) = EisInt.norm u0 * EisInt.norm u1 := by
            push_cast; rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1]
          exact_mod_cast hc1.trans hc2.symm
        rw [← hmul_toNat, heq]
      have hu0_eq_m : (EisInt.norm u0).toNat = m := by
        have hle0 : (EisInt.norm u0).toNat ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm_ne) hu0_dvd_m
        have hle1 : (EisInt.norm u1).toNat ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn_ne) hu1_dvd_n
        have hpos1 : 0 < (EisInt.norm u1).toNat := by
          by_contra h0
          push Not at h0
          have : (EisInt.norm u1).toNat = 0 := by omega
          rw [this, mul_zero] at hnorm_prod
          exact hmn_ne hnorm_prod.symm
        nlinarith
      have hu1_eq_n : (EisInt.norm u1).toNat = n := by
        rw [hu0_eq_m] at hnorm_prod
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm_ne) hnorm_prod
      have hu0_norm : EisInt.norm u0 = (m : ℤ) := by
        have hnn := EisInt.norm_nonneg u0; omega
      have hu1_norm : EisInt.norm u1 = (n : ℤ) := by
        have hnn := EisInt.norm_nonneg u1; omega
      have hz_mod3 : EisInt.norm z % 3 = 1 := by
        unfold EisInt.norm
        have ha : z.a % 3 = 1 := hz_prim.1
        have hb : z.b % 3 = 0 := hz_prim.2
        have hmod : (z.a ^ 2 - z.a * z.b + z.b ^ 2) % 3 =
            ((z.a % 3) * (z.a % 3) - (z.a % 3) * (z.b % 3) + (z.b % 3) * (z.b % 3)) % 3 := by
          simp only [sq]
          rw [Int.add_emod, Int.sub_emod, Int.mul_emod z.a z.a, Int.mul_emod z.a z.b,
              Int.mul_emod z.b z.b, ← Int.sub_emod, ← Int.add_emod]
        rw [hmod, ha, hb]; decide
      have hmn_n3 : ((m : ℤ) * (n : ℤ)) % 3 ≠ 0 := by
        have hcast : ((m * n : ℕ) : ℤ) = (m : ℤ) * (n : ℤ) := by push_cast; rfl
        rw [← hcast, ← hz_norm]; omega
      have hu0_n3 : EisInt.norm u0 % 3 ≠ 0 := by
        intro h0
        have : (m : ℤ) % 3 = 0 := by rwa [hu0_norm] at h0
        have : ((m : ℤ) * (n : ℤ)) % 3 = 0 := by rw [Int.mul_emod, this]; simp
        exact hmn_n3 this
      have hu1_n3 : EisInt.norm u1 % 3 ≠ 0 := by
        intro h0
        have : (n : ℤ) % 3 = 0 := by rwa [hu1_norm] at h0
        have : ((m : ℤ) * (n : ℤ)) % 3 = 0 := by rw [Int.mul_emod, this]; simp
        exact hmn_n3 this
      obtain ⟨e0, he0_u, he0_p⟩ := exists_unit_mul_isPrimary hu0_n3
      obtain ⟨e1, he1_u, he1_p⟩ := exists_unit_mul_isPrimary hu1_n3
      set u := e0 * u0
      set v := e1 * u1
      have hu_norm : EisInt.norm u = (m : ℤ) := by
        rw [EisInt.norm_mul, (EisInt.isUnit_iff_norm_eq_one e0).mp he0_u, one_mul, hu0_norm]
      have hv_norm : EisInt.norm v = (n : ℤ) := by
        rw [EisInt.norm_mul, (EisInt.isUnit_iff_norm_eq_one e1).mp he1_u, one_mul, hu1_norm]
      have huv_eq : u * v = z := by
        rcases hprod_dvd_z with ⟨w, hw⟩
        have hwn : EisInt.norm w = 1 := by
          have h1 : EisInt.norm z = EisInt.norm u0 * EisInt.norm u1 * EisInt.norm w := by
            rw [hw, EisInt.norm_mul, EisInt.norm_mul]
          rw [hz_norm, hu0_norm, hu1_norm] at h1
          push_cast at h1
          have hpos : (0 : ℤ) < (m : ℤ) * (n : ℤ) := by
            have := Nat.pos_of_ne_zero hmn_ne; exact_mod_cast this
          nlinarith
        have hwu : IsUnit w := (EisInt.isUnit_iff_norm_eq_one w).mpr hwn
        rcases he0_u with ⟨eu0, heu0⟩
        rcases he1_u with ⟨eu1, heu1⟩
        have hunit_rel : IsUnit ((↑eu0⁻¹ : EisInt) * (↑eu1⁻¹ : EisInt) * w) :=
          ((Units.isUnit eu0⁻¹).mul (Units.isUnit eu1⁻¹)).mul hwu
        have hmul_eq : z = ((↑eu0⁻¹ : EisInt) * (↑eu1⁻¹ : EisInt) * w) * (u * v) := by
          have h0 : (↑eu0⁻¹ : EisInt) * e0 = 1 := by rw [← heu0]; exact_mod_cast eu0.inv_mul
          have h1 : (↑eu1⁻¹ : EisInt) * e1 = 1 := by rw [← heu1]; exact_mod_cast eu1.inv_mul
          calc z = u0 * u1 * w := hw
            _ = ((↑eu0⁻¹ : EisInt) * e0) * u0 * (((↑eu1⁻¹ : EisInt) * e1) * u1) * w := by
                rw [h0, h1, one_mul, one_mul]
            _ = ((↑eu0⁻¹ : EisInt) * (↑eu1⁻¹ : EisInt) * w) * (u * v) := by dsimp [u, v]; ring
        exact (EisInt.eq_of_isPrimary_of_unit_mul hz_prim (EisInt.isPrimary_mul he0_p he1_p) hunit_rel hmul_eq).symm
      refine ⟨(u, v), mem_product.mpr ⟨mem_primaryNormSet_iff.mpr ⟨he0_p, hu_norm⟩,
        mem_primaryNormSet_iff.mpr ⟨he1_p, hv_norm⟩⟩, huv_eq⟩
    · rintro ⟨⟨u, v⟩, huv, rfl⟩
      rcases mem_product.mp huv with ⟨hu, hv⟩
      rcases mem_primaryNormSet_iff.mp hu with ⟨hu_p, hu_n⟩
      rcases mem_primaryNormSet_iff.mp hv with ⟨hv_p, hv_n⟩
      refine ⟨EisInt.isPrimary_mul hu_p hv_p, ?_⟩
      rw [EisInt.norm_mul, hu_n, hv_n]; push_cast; rfl
  · rintro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 heq
    dsimp only at heq
    rcases mem_product.mp (Finset.mem_coe.mp h1) with ⟨hu1, hv1⟩
    rcases mem_product.mp (Finset.mem_coe.mp h2) with ⟨hu2, hv2⟩
    rcases mem_primaryNormSet_iff.mp hu1 with ⟨hu1_p, hu1_n⟩
    rcases mem_primaryNormSet_iff.mp hv1 with ⟨hv1_p, hv1_n⟩
    rcases mem_primaryNormSet_iff.mp hu2 with ⟨hu2_p, hu2_n⟩
    rcases mem_primaryNormSet_iff.mp hv2 with ⟨hv2_p, hv2_n⟩
    have hcop_uv : Nat.Coprime (EisInt.norm u1).toNat (EisInt.norm v2).toNat := by
      rw [hu1_n, hv2_n, Int.toNat_natCast, Int.toNat_natCast]; exact hcop
    have hdvd : u1 ∣ u2 :=
      eisInt_dvd_of_dvd_mul_of_coprime_norm ⟨v1, heq.symm⟩ hcop_uv
    rcases hdvd with ⟨w, hw⟩
    have hm_ne : m ≠ 0 := by
      intro h0
      rw [h0] at hu1_n
      have : u1 = 0 := (EisInt.norm_eq_zero_iff u1).mp (by simpa using hu1_n)
      subst this
      have : (0 : ℤ) % 3 = 1 := hu1_p.1
      omega
    have hwn : EisInt.norm w = 1 := by
      have h1' : EisInt.norm u2 = EisInt.norm u1 * EisInt.norm w := by rw [hw, EisInt.norm_mul]
      rw [hu1_n, hu2_n] at h1'
      have hpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hm_ne
      nlinarith
    have hu_eq : u1 = u2 :=
      (EisInt.eq_of_isPrimary_of_unit_mul hu2_p hu1_p ((EisInt.isUnit_iff_norm_eq_one w).mpr hwn)
        (by rw [hw, mul_comm])).symm
    subst hu_eq
    have hu1_ne : u1 ≠ 0 := by
      intro h0; rw [h0, EisInt.norm_zero] at hu1_n; exact hm_ne (by omega)
    have hv_eq : v1 = v2 := mul_left_cancel₀ hu1_ne heq
    exact Prod.ext rfl hv_eq

lemma chi3NormCoeff_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    chi3NormCoeff (m * n) = chi3NormCoeff m * chi3NormCoeff n := by
  obtain ⟨hset, hinj⟩ := primaryNormSet_mul_bij hcop
  unfold chi3NormCoeff
  rw [hset, Finset.sum_image (fun x hx y hy h => hinj hx hy h), Finset.sum_product,
      Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun v hv => ?_))
  exact EisInt.chi3_mul_of_isPrimary
    (mem_primaryNormSet_iff.mp hu).1 (mem_primaryNormSet_iff.mp hv).1

lemma aReal_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    aReal (m * n) = aReal m * aReal n := by
  have h := chi3NormCoeff_mul_of_coprime hcop
  rw [← aReal_cast_eq, ← aReal_cast_eq, ← aReal_cast_eq, ← Complex.ofReal_mul] at h
  exact_mod_cast h

lemma bNat_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    bNat (m * n) = bNat m * bNat n := by
  by_cases hm : m % 2 = 0
  · have hmn : (m * n) % 2 = 0 := by rw [Nat.mul_mod, hm]; simp
    rw [bNat_of_even hmn, bNat_of_even hm, zero_mul]
  · by_cases hn : n % 2 = 0
    · have hmn : (m * n) % 2 = 0 := by rw [Nat.mul_mod, hn]; simp
      rw [bNat_of_even hmn, bNat_of_even hn, mul_zero]
    · have hmn : (m * n) % 2 ≠ 0 := by
        have hm1 : m % 2 = 1 := by omega
        have hn1 : n % 2 = 1 := by omega
        rw [Nat.mul_mod, hm1, hn1]; decide
      unfold bNat
      simp only [hm, hn, hmn, ↓reduceIte]
      obtain ⟨hset, hinj⟩ := primaryNormSet_mul_bij hcop
      rw [hset, Finset.card_image_of_injOn hinj, Finset.card_product]

/-! ### Exact Prime-Power Formulas for aReal and bNat -/

lemma aReal_three_pow {k : ℕ} (hk : 1 ≤ k) : aReal (3 ^ k) = 0 := by
  have h : primaryNormSet (3 ^ k) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro z hz
    have ⟨hp, hn⟩ := mem_primaryNormSet_iff.mp hz
    have h1 : EisInt.norm z % 3 = 1 := by
      unfold EisInt.norm
      have ha := hp.1; have hb := hp.2
      have hmod : (z.a ^ 2 - z.a * z.b + z.b ^ 2) % 3 =
          ((z.a % 3) * (z.a % 3) - (z.a % 3) * (z.b % 3) + (z.b % 3) * (z.b % 3)) % 3 := by
        simp only [sq]
        rw [Int.add_emod, Int.sub_emod, Int.mul_emod z.a z.a, Int.mul_emod z.a z.b,
            Int.mul_emod z.b z.b, ← Int.sub_emod, ← Int.add_emod]
      rw [hmod, ha, hb]; decide
    have h3 : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
    rcases h3 with ⟨q, hq⟩
    rw [hq] at hn
    omega
  unfold aReal chi3NormCoeff
  rw [h, Finset.sum_empty]; simp

lemma bNat_three_pow {k : ℕ} (hk : 1 ≤ k) : bNat (3 ^ k) = 0 := by
  have h : primaryNormSet (3 ^ k) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro z hz
    have ⟨hp, hn⟩ := mem_primaryNormSet_iff.mp hz
    have h1 : EisInt.norm z % 3 = 1 := by
      unfold EisInt.norm
      have ha := hp.1; have hb := hp.2
      have hmod : (z.a ^ 2 - z.a * z.b + z.b ^ 2) % 3 =
          ((z.a % 3) * (z.a % 3) - (z.a % 3) * (z.b % 3) + (z.b % 3) * (z.b % 3)) % 3 := by
        simp only [sq]
        rw [Int.add_emod, Int.sub_emod, Int.mul_emod z.a z.a, Int.mul_emod z.a z.b,
            Int.mul_emod z.b z.b, ← Int.sub_emod, ← Int.add_emod]
      rw [hmod, ha, hb]; decide
    have h3 : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
    rcases h3 with ⟨q, hq⟩
    rw [hq] at hn
    omega
  unfold bNat
  rw [h, card_empty]
  split_ifs <;> rfl

/-- For prime p = 2 mod 3, (-p : EisInt) is prime in EisInt. -/
private lemma prime_neg_of_mod_three_eq_two {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 2) :
    Prime (-(p : EisInt)) := by
  have hirr : Irreducible (-(p : EisInt)) := by
    have hnorm : EisInt.norm (-(p : EisInt)) = (p : ℤ) ^ 2 := by
      rw [EisInt.norm_neg]
      have hcast : (p : EisInt) = ((p : ℤ) : EisInt) := by norm_cast
      rw [hcast, EisInt.intCast_eq]; unfold EisInt.norm; ring
    refine ⟨?_, ?_⟩
    · intro hu
      have h1 := (EisInt.isUnit_iff_norm_eq_one _).mp hu
      rw [hnorm] at h1
      have hp2 := hp.two_le
      nlinarith
    · intro a b hab
      have hnm : EisInt.norm a * EisInt.norm b = (p : ℤ) ^ 2 := by
        rw [← EisInt.norm_mul, ← hab, hnorm]
      have ha_nn := EisInt.norm_nonneg a
      have hb_nn := EisInt.norm_nonneg b
      have hnat : (EisInt.norm a).toNat * (EisInt.norm b).toNat = p ^ 2 := by
        have hc : (((EisInt.norm a).toNat * (EisInt.norm b).toNat : ℕ) : ℤ) = (p : ℤ) ^ 2 := by
          push_cast; rw [Int.toNat_of_nonneg ha_nn, Int.toNat_of_nonneg hb_nn]; exact hnm
        exact_mod_cast hc
      have hdvd : (EisInt.norm a).toNat ∣ p ^ 2 := ⟨(EisInt.norm b).toNat, hnat.symm⟩
      rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨i, hi, heq⟩
      have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi_cases with rfl | rfl | rfl
      · left; simp only [pow_zero] at heq; exact (EisInt.isUnit_iff_norm_eq_one a).mpr (by omega)
      · exfalso
        have : EisInt.norm a = (p : ℤ) := by simp at heq; omega
        have hne := norm_mod_three_ne_two a
        omega
      · right
        have hb1 : (EisInt.norm b).toNat = 1 := by
          have : p ^ 2 * (EisInt.norm b).toNat = p ^ 2 * 1 := by
            calc p ^ 2 * (EisInt.norm b).toNat = (EisInt.norm a).toNat * (EisInt.norm b).toNat := by rw [heq]
              _ = p ^ 2 := hnat
              _ = p ^ 2 * 1 := (mul_one _).symm
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) this
        exact (EisInt.isUnit_iff_norm_eq_one b).mpr (by omega)
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr

/-- For odd prime p = 2 mod 3, primaryNormSet (p^k) is empty for odd k and {(-p)^(k/2)} for even k. -/
lemma aReal_and_bNat_of_mod_three_eq_two {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 2) (hp2 : p ≠ 2) :
    ∀ k : ℕ,
      (k % 2 = 1 → aReal (p ^ k) = 0 ∧ bNat (p ^ k) = 0) ∧
      (k % 2 = 0 → aReal (p ^ k) = 1 ∧ bNat (p ^ k) = 1) := by
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hpk_odd : ∀ k : ℕ, (p ^ k) % 2 ≠ 0 := by
    intro k
    have : (p ^ k) % 2 = 1 := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hp_odd]
    omega
  have hnp_prim : EisInt.IsPrimary (-(p : EisInt)) := by
    have hcast : (p : EisInt) = ((p : ℤ) : EisInt) := by norm_cast
    rw [hcast, EisInt.intCast_eq]
    constructor <;> simp only [EisInt.neg_a, EisInt.neg_b] <;> omega
  have hnp_norm : EisInt.norm (-(p : EisInt)) = (p : ℤ) ^ 2 := by
    rw [EisInt.norm_neg]
    have hcast : (p : EisInt) = ((p : ℤ) : EisInt) := by norm_cast
    rw [hcast, EisInt.intCast_eq]; unfold EisInt.norm; ring
  have hnp_chi : EisInt.chi3 (-(p : EisInt)) = 1 := by
    unfold EisInt.chi3 EisInt.chi3Mod2
    have hcast : (p : EisInt) = ((p : ℤ) : EisInt) := by norm_cast
    have hp_odd_z : (p : ℤ) % 2 = 1 := by exact_mod_cast hp_odd
    have ha : (-(p : EisInt)).a % 2 = 1 := by
      rw [hcast, EisInt.intCast_eq, EisInt.neg_a]
      change (-(p : ℤ)) % 2 = 1
      rw [Int.neg_emod_two]
      exact hp_odd_z
    have hb : (-(p : EisInt)).b % 2 = 0 := by
      rw [hcast, EisInt.intCast_eq, EisInt.neg_b]; simp
    simp only [hnp_prim, ↓reduceIte, ha, hb]
  have hnp_prime : Prime (-(p : EisInt)) := prime_neg_of_mod_three_eq_two hp hmod
  have hset_even : ∀ j : ℕ, primaryNormSet (p ^ (2 * j)) = {(-(p : EisInt)) ^ j} := by
    intro j
    induction j with
    | zero =>
      simp only [mul_zero, pow_zero]
      ext z
      rw [mem_primaryNormSet_iff, mem_singleton]
      constructor
      · rintro ⟨hzp, hzn⟩
        have hu : IsUnit z := (EisInt.isUnit_iff_norm_eq_one z).mpr (by simpa using hzn)
        exact EisInt.eq_of_isPrimary_of_unit_mul hzp ⟨by decide, by decide⟩ hu (by ring)
      · rintro rfl; exact ⟨⟨by decide, by decide⟩, by unfold EisInt.norm; decide⟩
    | succ j ih =>
      ext z
      rw [mem_primaryNormSet_iff, mem_singleton]
      constructor
      · rintro ⟨hzp, hzn⟩
        have hdvd_zz : -(p : EisInt) ∣ z * EisInt.conj z := by
          rw [EisInt.mul_conj, hzn]
          refine ⟨-((p : EisInt) ^ (2 * j + 1)), ?_⟩
          have hpow : (p ^ (2 * (j + 1)) : ℕ) = p * p ^ (2 * j + 1) := by
            rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, pow_succ, mul_comm]
          rw [hpow]; push_cast; ring
        have hdvd_z : -(p : EisInt) ∣ z := by
          rcases hnp_prime.dvd_or_dvd hdvd_zz with h | ⟨w, hw⟩
          · exact h
          · refine ⟨EisInt.conj w, ?_⟩
            have hconj_np : EisInt.conj (-(p : EisInt)) = -(p : EisInt) := by
              have hcast : (p : EisInt) = ((p : ℤ) : EisInt) := by norm_cast
              rw [hcast, EisInt.intCast_eq]; apply EisInt.ext <;> simp [EisInt.conj]
            have h1 := congrArg EisInt.conj hw
            rw [EisInt.conj_conj, EisInt.conj_mul, hconj_np] at h1
            exact h1
        rcases hdvd_z with ⟨w, rfl⟩
        have hw_norm : EisInt.norm w = ((p ^ (2 * j) : ℕ) : ℤ) := by
          rw [EisInt.norm_mul, hnp_norm] at hzn
          have hpos_p : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
          have hpos : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
          have hpow : ((p ^ (2 * (j + 1)) : ℕ) : ℤ) = (p : ℤ) ^ 2 * ((p ^ (2 * j) : ℕ) : ℤ) := by
            push_cast; rw [show 2 * (j + 1) = 2 + 2 * j by omega, pow_add]
          rw [hpow] at hzn
          nlinarith
        have hw_prim : EisInt.IsPrimary w := by
          have hcast : (p : EisInt) = ((p : ℤ) : EisInt) := by norm_cast
          have hmul_a : (-(p : EisInt) * w).a = -(p : ℤ) * w.a := by
            rw [hcast, EisInt.intCast_eq, EisInt.mul_a]; simp
          have hmul_b : (-(p : EisInt) * w).b = -(p : ℤ) * w.b := by
            rw [hcast, EisInt.intCast_eq, EisInt.mul_b]; simp
          have ha1 := hzp.1; have hb1 := hzp.2
          rw [hmul_a] at ha1; rw [hmul_b] at hb1
          have hpm : (-(p : ℤ)) % 3 = 1 := by omega
          constructor
          · rw [Int.mul_emod, hpm] at ha1; omega
          · rw [Int.mul_emod, hpm] at hb1; omega
        have hw_mem : w ∈ primaryNormSet (p ^ (2 * j)) :=
          mem_primaryNormSet_iff.mpr ⟨hw_prim, hw_norm⟩
        rw [ih, mem_singleton] at hw_mem
        rw [hw_mem, pow_succ, mul_comm]
      · rintro rfl
        have hprim_pow : ∀ r : ℕ, EisInt.IsPrimary ((-(p : EisInt)) ^ r) := by
          intro r
          induction r with
          | zero => rw [pow_zero]; exact EisInt.isPrimary_one
          | succ r ihr => rw [pow_succ]; exact EisInt.isPrimary_mul ihr hnp_prim
        refine ⟨hprim_pow (j + 1), ?_⟩
        rw [eisInt_norm_pow, hnp_norm]
        push_cast; rw [← pow_mul]
  intro k
  constructor
  · intro hk_odd
    have hpk_mod3 : (p ^ k) % 3 = 2 := by
      have h1 : ∀ r : ℕ, (p ^ (2 * r)) % 3 = 1 := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          have hp2m : (p ^ 2) % 3 = 1 := by rw [sq, Nat.mul_mod, hmod]
          rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add, Nat.mul_mod, ih, hp2m]
      rw [show k = 2 * (k / 2) + 1 by omega, pow_add, pow_one, Nat.mul_mod, h1 (k / 2), hmod]
    have hempty := primaryNormSet_eq_empty_of_mod_three_eq_two hpk_mod3
    constructor
    · unfold aReal chi3NormCoeff; rw [hempty, Finset.sum_empty]; simp
    · unfold bNat; rw [hempty, card_empty]; split_ifs <;> rfl
  · intro hk_even
    have hk_eq : k = 2 * (k / 2) := by omega
    rw [hk_eq]
    have hset := hset_even (k / 2)
    have hchi_pow : ∀ r : ℕ, EisInt.chi3 ((-(p : EisInt)) ^ r) = 1 := by
      have hprim_pow : ∀ r : ℕ, EisInt.IsPrimary ((-(p : EisInt)) ^ r) := by
        intro r
        induction r with
        | zero => rw [pow_zero]; exact EisInt.isPrimary_one
        | succ r ihr => rw [pow_succ]; exact EisInt.isPrimary_mul ihr hnp_prim
      intro r
      induction r with
      | zero =>
        rw [pow_zero]; unfold EisInt.chi3
        have h1p : EisInt.IsPrimary (1 : EisInt) := ⟨by decide, by decide⟩
        simp only [h1p, ↓reduceIte, EisInt.chi3Mod2_one]
      | succ r ihr =>
        rw [pow_succ, EisInt.chi3_mul_of_isPrimary (hprim_pow r) hnp_prim, ihr, hnp_chi, one_mul]
    constructor
    · unfold aReal chi3NormCoeff
      rw [hset, Finset.sum_singleton, hchi_pow]; simp
    · unfold bNat
      simp only [hpk_odd (2 * (k / 2)), ↓reduceIte, hset, card_singleton]

/-- For prime p = 1 mod 3, there exists a primary Eisenstein prime pi of norm p. -/
private lemma exists_primary_prime_of_mod_three_eq_one {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) :
    ∃ π : EisInt, EisInt.IsPrimary π ∧ EisInt.norm π = (p : ℤ) := by
  have hp5 : 5 ≤ p := by
    have hp2 := hp.two_le
    have hne4 : p ≠ 4 := fun h => by subst h; norm_num at hp
    omega
  have hmain := cubicRootCount_eq_one_add_chi3NormCoeff hp hp5
  have hne1 : cubicRootCount p ≠ 1 := by
    have : Fact p.Prime := ⟨hp⟩
    rw [cubicRootCount_eq_card]
    intro hcard
    obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp hcard
    have hx0_mem : x0 ∈ Finset.univ.filter (fun x : ZMod p => x ^ 3 = 2) := by rw [hx0]; simp
    have hx0_eq : x0 ^ 3 = 2 := (mem_filter.mp hx0_mem).2
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have hx0_ne : x0 ≠ 0 := fun h => by rw [h, zero_pow (by norm_num : 3 ≠ 0)] at hx0_eq; exact h2ne hx0_eq.symm
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    let ζu : (ZMod p)ˣ := g ^ ((p - 1) / 3)
    let ζ : ZMod p := (ζu : ZMod p)
    have hζ3 : ζ ^ 3 = 1 := by
      change ((ζu ^ 3 : (ZMod p)ˣ) : ZMod p) = 1
      have h1 : ζu ^ 3 = 1 := by
        dsimp [ζu]; rw [← pow_mul, mul_comm, show 3 * ((p - 1) / 3) = p - 1 by omega, ← hord, pow_orderOf_eq_one]
      simp [h1]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      have hu1 : ζu = 1 := Units.ext h1
      have hdvd : orderOf g ∣ (p - 1) / 3 := orderOf_dvd_of_pow_eq_one hu1
      rw [hord] at hdvd
      have hle : p - 1 ≤ (p - 1) / 3 := Nat.le_of_dvd (by omega) hdvd
      omega
    have hmem2 : x0 * ζ ∈ Finset.univ.filter (fun x : ZMod p => x ^ 3 = 2) := by
      simp only [mem_filter, mem_univ, true_and]
      rw [mul_pow, hx0_eq, hζ3, mul_one]
    rw [hx0, mem_singleton] at hmem2
    exact hζ_ne (mul_left_cancel₀ hx0_ne (by simpa using hmem2))
  have hchi_ne : chi3NormCoeff p ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hmain
    exact hne1 (by exact_mod_cast hmain)
  have hne_empty : (primaryNormSet p).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    unfold chi3NormCoeff at hchi_ne
    rw [h, Finset.sum_empty] at hchi_ne
    exact hchi_ne rfl
  obtain ⟨π, hπ⟩ := hne_empty
  exact ⟨π, mem_primaryNormSet_iff.mp hπ⟩

/-- Prime-power formulas for p = 1 mod 3:
    bNat (p^k) = k + 1, and aReal (p^k) is either k + 1 (if chi3(pi) = 1) or
    (if k % 3 = 0 then 1 else if k % 3 = 1 then -1 else 0). -/
lemma aReal_and_bNat_of_mod_three_eq_one {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) :
    (∀ k : ℕ, bNat (p ^ k) = k + 1) ∧
    ((∀ k : ℕ, aReal (p ^ k) = (k + 1 : ℝ)) ∨
     (∀ k : ℕ, aReal (p ^ k) = if k % 3 = 0 then 1 else if k % 3 = 1 then -1 else 0)) := by
  have hp2 := hp.two_le
  have hp_ne2 : p ≠ 2 := by omega
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_ne2
  have hpk_odd : ∀ k : ℕ, (p ^ k) % 2 ≠ 0 := by
    intro k
    have : (p ^ k) % 2 = 1 := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hp_odd]
    omega
  obtain ⟨π, hπ_prim, hπ_norm⟩ := exists_primary_prime_of_mod_three_eq_one hp hmod
  have hπ_prime : Prime π := by
    refine UniqueFactorizationMonoid.irreducible_iff_prime.mp ⟨?_, ?_⟩
    · intro hu
      have h1 := (EisInt.isUnit_iff_norm_eq_one π).mp hu
      have : p = 1 := by omega
      exact hp.ne_one this
    · intro a b hab
      have hnm : EisInt.norm a * EisInt.norm b = (p : ℤ) := by
        rw [← EisInt.norm_mul, ← hab, hπ_norm]
      have ha_nn := EisInt.norm_nonneg a
      have hb_nn := EisInt.norm_nonneg b
      have hnat : (EisInt.norm a).toNat * (EisInt.norm b).toNat = p := by
        have hc : (((EisInt.norm a).toNat * (EisInt.norm b).toNat : ℕ) : ℤ) = (p : ℤ) := by
          push_cast; rw [Int.toNat_of_nonneg ha_nn, Int.toNat_of_nonneg hb_nn]; exact hnm
        exact_mod_cast hc
      rcases (Nat.dvd_prime hp).mp ⟨(EisInt.norm b).toNat, hnat.symm⟩ with h1 | hp'
      · left; exact (EisInt.isUnit_iff_norm_eq_one a).mpr (by omega)
      · right
        have hb1 : (EisInt.norm b).toNat = 1 := by
          have : p * (EisInt.norm b).toNat = p * 1 := by
            calc p * (EisInt.norm b).toNat = (EisInt.norm a).toNat * (EisInt.norm b).toNat := by rw [hp']
              _ = p := hnat
              _ = p * 1 := (mul_one p).symm
          exact Nat.eq_of_mul_eq_mul_left hp.pos this
        exact (EisInt.isUnit_iff_norm_eq_one b).mpr (by omega)
  have hπ_ne_conj : π ≠ EisInt.conj π := by
    intro h
    have hb := congrArg EisInt.b h
    simp only [EisInt.conj_b] at hb
    have hb0 : π.b = 0 := by omega
    unfold EisInt.norm at hπ_norm
    rw [hb0] at hπ_norm
    have hsq : π.a.natAbs * π.a.natAbs = p := by
      have : (π.a.natAbs : ℤ) ^ 2 = (p : ℤ) := by rw [Int.natAbs_sq]; linarith
      have : π.a.natAbs ^ 2 = p := by exact_mod_cast this
      simpa [sq] using this
    rcases (Nat.dvd_prime hp).mp ⟨π.a.natAbs, hsq.symm⟩ with h1 | hp'
    · rw [h1] at hsq; norm_num at hsq; exact hp.ne_one hsq.symm
    · rw [hp'] at hsq
      have : p * p = p * 1 := by simpa using hsq
      exact hp.ne_one (Nat.eq_of_mul_eq_mul_left hp.pos this)
  have hπ_ndvd_conj : ¬ (π ∣ EisInt.conj π) := by
    rintro ⟨u, hu⟩
    have hun : EisInt.norm u = 1 := by
      have h1 : EisInt.norm (EisInt.conj π) = EisInt.norm π * EisInt.norm u := by rw [hu, EisInt.norm_mul]
      rw [EisInt.norm_conj, hπ_norm] at h1
      have hpos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      nlinarith
    have heq := EisInt.eq_of_isPrimary_of_unit_mul (EisInt.isPrimary_conj hπ_prim) hπ_prim
      ((EisInt.isUnit_iff_norm_eq_one u).mpr hun) (by rw [hu, mul_comm])
    exact hπ_ne_conj heq.symm
  have hprim_pow : ∀ (e1 e2 : ℕ), EisInt.IsPrimary (π ^ e1 * (EisInt.conj π) ^ e2) := by
    have hpow : ∀ (z : EisInt) (hz : EisInt.IsPrimary z) (r : ℕ), EisInt.IsPrimary (z ^ r) := by
      intro z hz r
      induction r with
      | zero => rw [pow_zero]; exact EisInt.isPrimary_one
      | succ r ih => rw [pow_succ]; exact EisInt.isPrimary_mul ih hz
    intro e1 e2
    exact EisInt.isPrimary_mul (hpow π hπ_prim e1) (hpow (EisInt.conj π) (EisInt.isPrimary_conj hπ_prim) e2)
  have hprimary_of_mul : ∀ (q w : EisInt), EisInt.IsPrimary q → EisInt.IsPrimary (q * w) → EisInt.IsPrimary w := by
    intro q w hq hqw
    have ha := hqw.1; have hb := hqw.2
    rw [EisInt.mul_a] at ha; rw [EisInt.mul_b] at hb
    have hqa := hq.1; have hqb := hq.2
    have ha' : (q.a * w.a - q.b * w.b) % 3 = ((q.a % 3) * (w.a % 3) - (q.b % 3) * (w.b % 3)) % 3 := by
      rw [Int.sub_emod, Int.mul_emod q.a w.a, Int.mul_emod q.b w.b, ← Int.sub_emod]
    have hb' : (q.a * w.b + q.b * w.a - q.b * w.b) % 3 =
        ((q.a % 3) * (w.b % 3) + (q.b % 3) * (w.a % 3) - (q.b % 3) * (w.b % 3)) % 3 := by
      rw [Int.sub_emod, Int.add_emod, Int.mul_emod q.a w.b, Int.mul_emod q.b w.a,
          Int.mul_emod q.b w.b, ← Int.add_emod, ← Int.sub_emod]
    rw [ha', hqa, hqb] at ha
    rw [hb', hqa, hqb] at hb
    constructor <;> omega
  have hset : ∀ k : ℕ, primaryNormSet (p ^ k) =
      (Finset.range (k + 1)).image (fun j => π ^ j * (EisInt.conj π) ^ (k - j)) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Nat.zero_add, Finset.range_one, Finset.image_singleton, Nat.sub_zero, mul_one]
      ext z
      rw [mem_primaryNormSet_iff, mem_singleton]
      constructor
      · rintro ⟨hzp, hzn⟩
        exact EisInt.eq_of_isPrimary_of_unit_mul hzp ⟨by decide, by decide⟩
          ((EisInt.isUnit_iff_norm_eq_one z).mpr (by simpa using hzn)) (by ring)
      · rintro rfl; exact ⟨⟨by decide, by decide⟩, by unfold EisInt.norm; decide⟩
    | succ k ih =>
      ext z
      rw [mem_primaryNormSet_iff, mem_image]
      constructor
      · rintro ⟨hzp, hzn⟩
        have hdvd_zz : π ∣ z * EisInt.conj z := by
          rw [EisInt.mul_conj, hzn]
          have hpow : ((p ^ (k + 1) : ℕ) : EisInt) = (p : EisInt) * ((p ^ k : ℕ) : EisInt) := by
            push_cast; rw [pow_succ, mul_comm]
          have hp_eq : (p : EisInt) = π * EisInt.conj π := by
            rw [EisInt.mul_conj, hπ_norm]; norm_cast
          refine ⟨EisInt.conj π * ((p ^ k : ℕ) : EisInt), ?_⟩
          have h1 : ((p ^ (k + 1) : ℕ) : ℤ) = ((p ^ (k + 1) : ℕ) : ℤ) := rfl
          have hcast : (((p ^ (k + 1) : ℕ) : ℤ) : EisInt) = ((p ^ (k + 1) : ℕ) : EisInt) := by norm_cast
          rw [hcast, hpow, hp_eq]; ring
        rcases hπ_prime.dvd_or_dvd hdvd_zz with ⟨w, rfl⟩ | ⟨w, hw⟩
        · have hw_norm : EisInt.norm w = ((p ^ k : ℕ) : ℤ) := by
            rw [EisInt.norm_mul, hπ_norm] at hzn
            have hpow : ((p ^ (k + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ k : ℕ) : ℤ) := by
              push_cast; rw [pow_succ, mul_comm]
            rw [hpow] at hzn
            have hpos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
            nlinarith
          have hw_prim := hprimary_of_mul π w hπ_prim hzp
          have hw_mem : w ∈ primaryNormSet (p ^ k) := mem_primaryNormSet_iff.mpr ⟨hw_prim, hw_norm⟩
          rw [ih, mem_image] at hw_mem
          rcases hw_mem with ⟨j, hj, rfl⟩
          have hjle : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
          refine ⟨j + 1, mem_range.mpr (by omega), ?_⟩
          rw [show k + 1 - (j + 1) = k - j by omega, pow_succ]; ring
        · have hz_eq : z = EisInt.conj π * EisInt.conj w := by
            have h1 := congrArg EisInt.conj hw
            rw [EisInt.conj_conj, EisInt.conj_mul] at h1
            exact h1
          set w' := EisInt.conj w
          rw [hz_eq] at hzp hzn ⊢
          have hw_norm : EisInt.norm w' = ((p ^ k : ℕ) : ℤ) := by
            rw [EisInt.norm_mul, EisInt.norm_conj, hπ_norm] at hzn
            have hpow : ((p ^ (k + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ k : ℕ) : ℤ) := by
              push_cast; rw [pow_succ, mul_comm]
            rw [hpow] at hzn
            have hpos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
            nlinarith
          have hw_prim := hprimary_of_mul (EisInt.conj π) w' (EisInt.isPrimary_conj hπ_prim) hzp
          have hw_mem : w' ∈ primaryNormSet (p ^ k) := mem_primaryNormSet_iff.mpr ⟨hw_prim, hw_norm⟩
          rw [ih, mem_image] at hw_mem
          rcases hw_mem with ⟨j, hj, hj_eq⟩
          have hjle : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
          refine ⟨j, mem_range.mpr (by omega), ?_⟩
          rw [← hj_eq, show k + 1 - j = (k - j) + 1 by omega, pow_succ]; ring
      · rintro ⟨j, hj, rfl⟩
        have hjle : j ≤ k + 1 := Nat.lt_succ_iff.mp (mem_range.mp hj)
        refine ⟨hprim_pow j (k + 1 - j), ?_⟩
        rw [EisInt.norm_mul, eisInt_norm_pow, eisInt_norm_pow, EisInt.norm_conj, hπ_norm,
            ← pow_add, show j + (k + 1 - j) = k + 1 by omega]
        push_cast; rfl
  have hinj : ∀ k : ℕ, Set.InjOn (fun j => π ^ j * (EisInt.conj π) ^ (k - j))
      (Finset.range (k + 1) : Set ℕ) := by
    intro k j1 hj1 j2 hj2 heq
    dsimp only at heq
    have h1le : j1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_coe.mp hj1 |> mem_range.mp)
    have h2le : j2 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_coe.mp hj2 |> mem_range.mp)
    by_contra hne
    have hlt_or : j1 < j2 ∨ j2 < j1 := lt_or_gt_of_ne hne
    have hstep : ∀ a b : ℕ, a < b → b ≤ k →
        π ^ a * (EisInt.conj π) ^ (k - a) = π ^ b * (EisInt.conj π) ^ (k - b) → False := by
      intro a b hab hbk h
      have hπ0 : π ≠ 0 := hπ_prime.ne_zero
      have hc0 : EisInt.conj π ≠ 0 := fun hc => hπ0 (by rw [← EisInt.conj_conj π, hc]; apply EisInt.ext <;> decide)
      have hcancel : (EisInt.conj π) ^ (b - a) = π ^ (b - a) := by
        have h1 : π ^ a * (EisInt.conj π) ^ (k - b) * (EisInt.conj π) ^ (b - a) =
            π ^ a * (EisInt.conj π) ^ (k - b) * π ^ (b - a) := by
          calc π ^ a * (EisInt.conj π) ^ (k - b) * (EisInt.conj π) ^ (b - a)
              = π ^ a * (EisInt.conj π) ^ (k - a) := by
                rw [mul_assoc, ← pow_add, show k - b + (b - a) = k - a by omega]
            _ = π ^ b * (EisInt.conj π) ^ (k - b) := h
            _ = π ^ a * (EisInt.conj π) ^ (k - b) * π ^ (b - a) := by
                rw [show π ^ a * (EisInt.conj π) ^ (k - b) * π ^ (b - a) =
                    (π ^ a * π ^ (b - a)) * (EisInt.conj π) ^ (k - b) by ring,
                    ← pow_add, show a + (b - a) = b by omega]
        exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero a hπ0) (pow_ne_zero (k - b) hc0)) h1
      have hdvd : π ∣ (EisInt.conj π) ^ (b - a) := by
        rw [hcancel]; exact dvd_pow_self π (by omega)
      exact hπ_ndvd_conj (hπ_prime.dvd_of_dvd_pow hdvd)
    rcases hlt_or with h | h
    · exact hstep j1 j2 h h2le heq
    · exact hstep j2 j1 h h1le heq.symm
  constructor
  · intro k
    unfold bNat
    simp only [hpk_odd k, ↓reduceIte, hset k, Finset.card_image_of_injOn (hinj k), Finset.card_range]
  · -- Compute chi3(pi) in {1, zeta3, zeta3^2}
    have hπ_odd : ¬ (π.a % 2 = 0 ∧ π.b % 2 = 0) := by
      intro ⟨ha, hb⟩
      have hev : EisInt.norm π % 2 = 0 := (norm_even_iff π).mpr ⟨ha, hb⟩
      rw [hπ_norm] at hev; omega
    have hchi_cases : EisInt.chi3 π = 1 ∨ EisInt.chi3 π = EisInt.zeta3 ∨ EisInt.chi3 π = EisInt.zeta3 ^ 2 := by
      unfold EisInt.chi3 EisInt.chi3Mod2
      simp only [hπ_prim, ↓reduceIte]
      have ha := Int.emod_two_eq_zero_or_one π.a
      have hb := Int.emod_two_eq_zero_or_one π.b
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact absurd ⟨ha, hb⟩ hπ_odd
      · right; left; simp [ha, hb]
      · left; simp [ha, hb]
      · right; right; simp [ha, hb]
    have hchi_sum : ∀ k : ℕ, chi3NormCoeff (p ^ k) =
        ∑ j ∈ Finset.range (k + 1), (EisInt.chi3 π) ^ j * (starRingEnd ℂ (EisInt.chi3 π)) ^ (k - j) := by
      intro k
      unfold chi3NormCoeff
      rw [hset k, Finset.sum_image (fun x hx y hy h => hinj k hx hy h)]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hpow_chi : ∀ (z : EisInt) (hz : EisInt.IsPrimary z) (r : ℕ),
          EisInt.chi3 (z ^ r) = (EisInt.chi3 z) ^ r := by
        have hpow_p : ∀ (z : EisInt) (hz : EisInt.IsPrimary z) (r : ℕ), EisInt.IsPrimary (z ^ r) := by
          intro z hz r
          induction r with
          | zero => rw [pow_zero]; exact EisInt.isPrimary_one
          | succ r ihr => rw [pow_succ]; exact EisInt.isPrimary_mul ihr hz
        intro z hz r
        induction r with
        | zero =>
          rw [pow_zero, pow_zero]; unfold EisInt.chi3
          have h1p : EisInt.IsPrimary (1 : EisInt) := ⟨by decide, by decide⟩
          simp only [h1p, ↓reduceIte, EisInt.chi3Mod2_one]
        | succ r ihr =>
          rw [pow_succ, pow_succ, EisInt.chi3_mul_of_isPrimary (hpow_p z hz r) hz, ihr]
      have hp1 : EisInt.IsPrimary (π ^ j) := by simpa using hprim_pow j 0
      have hp2 : EisInt.IsPrimary ((EisInt.conj π) ^ (k - j)) := by simpa using hprim_pow 0 (k - j)
      rw [EisInt.chi3_mul_of_isPrimary hp1 hp2, hpow_chi π hπ_prim j,
          hpow_chi (EisInt.conj π) (EisInt.isPrimary_conj hπ_prim) (k - j), EisInt.chi3_conj]
    rcases hchi_cases with h1 | h2 | h3
    · left
      intro k
      have hc : chi3NormCoeff (p ^ k) = ((k + 1 : ℕ) : ℂ) := by
        rw [hchi_sum k, h1, map_one]
        simp
      unfold aReal; rw [hc]; norm_cast
    · right
      intro k
      have hc : chi3NormCoeff (p ^ k) =
          if k % 3 = 0 then (1 : ℂ) else if k % 3 = 1 then (-1 : ℂ) else (0 : ℂ) := by
        rw [hchi_sum k, h2, EisInt.conj_zeta3]
        have hstep : ∀ m : ℕ,
            (∑ j ∈ Finset.range (m + 1), EisInt.zeta3 ^ j * (EisInt.zeta3 ^ 2) ^ (m - j)) =
            if m % 3 = 0 then (1 : ℂ) else if m % 3 = 1 then (-1 : ℂ) else (0 : ℂ) := by
          intro m
          induction m using Nat.strong_induction_on with
          | ind m ih =>
            by_cases hm3 : m < 3
            · interval_cases m
              · simp
              · rw [Finset.sum_range_succ, Finset.sum_range_one]
                simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_one, one_mul,
                    show (1 : ℕ) % 3 = 1 by decide, show ¬ (1 : ℕ) % 3 = 0 by decide, ↓reduceIte]
                linear_combination EisInt.zeta3_sq_add_zeta3_add_one
              · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
                simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_one, one_mul,
                    show (2 : ℕ) - 1 = 1 by decide,
                    show ¬ (2 : ℕ) % 3 = 0 by decide, show ¬ (2 : ℕ) % 3 = 1 by decide, ↓reduceIte]
                have h4 : (EisInt.zeta3 ^ 2) ^ 2 = EisInt.zeta3 := by
                  linear_combination EisInt.zeta3 * EisInt.zeta3_cube
                rw [h4]
                linear_combination EisInt.zeta3_sq_add_zeta3_add_one + EisInt.zeta3_cube
            · push Not at hm3
              have hsplit : (∑ j ∈ Finset.range (m + 1), EisInt.zeta3 ^ j * (EisInt.zeta3 ^ 2) ^ (m - j)) =
                  (∑ j ∈ Finset.range (m - 3 + 1), EisInt.zeta3 ^ j * (EisInt.zeta3 ^ 2) ^ (m - 3 - j)) +
                  (EisInt.zeta3 ^ (m - 2) * (EisInt.zeta3 ^ 2) ^ 2 +
                   EisInt.zeta3 ^ (m - 1) * (EisInt.zeta3 ^ 2) ^ 1 +
                   EisInt.zeta3 ^ m * (EisInt.zeta3 ^ 2) ^ 0) := by
                set r := m - 3
                have hm_eq : m = r + 3 := by omega
                rw [hm_eq, show r + 3 + 1 = (r + 1) + 3 by omega, Finset.sum_range_succ,
                    Finset.sum_range_succ, Finset.sum_range_succ]
                simp only [show r + 3 - 2 = r + 1 by omega,
                    show r + 3 - 1 = r + 2 by omega,
                    show r + 3 - (r + 1) = 2 by omega,
                    show r + 3 - (r + 2) = 1 by omega,
                    Nat.sub_self]
                have hcongr : ∀ j ∈ Finset.range (r + 1),
                    EisInt.zeta3 ^ j * (EisInt.zeta3 ^ 2) ^ (r + 3 - j) =
                    EisInt.zeta3 ^ j * (EisInt.zeta3 ^ 2) ^ (r + 3 - 3 - j) := by
                  intro j hj
                  have hjle : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
                  rw [show r + 3 - 3 - j = r - j by omega,
                      show r + 3 - j = (r - j) + 3 by omega, pow_add]
                  have hc6 : (EisInt.zeta3 ^ 2) ^ 3 = 1 := by
                    rw [← pow_mul, mul_comm 2 3, pow_mul, EisInt.zeta3_cube, one_pow]
                  rw [hc6, mul_one]
                rw [Finset.sum_congr rfl hcongr]
                have hrm : r + 3 - 3 = r := by omega
                simp only [hrm]
                ring
              have htail : EisInt.zeta3 ^ (m - 2) * (EisInt.zeta3 ^ 2) ^ 2 +
                  EisInt.zeta3 ^ (m - 1) * (EisInt.zeta3 ^ 2) ^ 1 +
                  EisInt.zeta3 ^ m * (EisInt.zeta3 ^ 2) ^ 0 = 0 := by
                set r := m - 2
                have hm1 : m - 1 = r + 1 := by omega
                have hm2 : m = r + 2 := by omega
                rw [hm1, hm2, pow_add, pow_add, pow_one, pow_zero, mul_one]
                have h4 : (EisInt.zeta3 ^ 2) ^ 2 = EisInt.zeta3 := by
                  linear_combination EisInt.zeta3 * EisInt.zeta3_cube
                rw [h4]
                linear_combination EisInt.zeta3 ^ r *
                  (EisInt.zeta3_sq_add_zeta3_add_one + EisInt.zeta3_cube)
              rw [hsplit, htail, add_zero, ih (m - 3) (by omega)]
              simp only [show (m - 3) % 3 = m % 3 by omega]
        exact hstep k
      unfold aReal; rw [hc]
      split_ifs <;> simp
    · right
      intro k
      have hc : chi3NormCoeff (p ^ k) =
          if k % 3 = 0 then (1 : ℂ) else if k % 3 = 1 then (-1 : ℂ) else (0 : ℂ) := by
        rw [hchi_sum k, h3, map_pow, EisInt.conj_zeta3]
        have h4 : (EisInt.zeta3 ^ 2) ^ 2 = EisInt.zeta3 := by
          linear_combination EisInt.zeta3 * EisInt.zeta3_cube
        rw [h4]
        -- Reindex j -> k - j to swap zeta3 and zeta3^2
        have hswap : (∑ j ∈ Finset.range (k + 1), (EisInt.zeta3 ^ 2) ^ j * EisInt.zeta3 ^ (k - j)) =
            ∑ j ∈ Finset.range (k + 1), EisInt.zeta3 ^ j * (EisInt.zeta3 ^ 2) ^ (k - j) := by
          refine Finset.sum_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
          · intro j hj; exact mem_range.mpr (by have := mem_range.mp hj; omega)
          · intro j1 hj1 j2 hj2 h; have := mem_range.mp hj1; have := mem_range.mp hj2; omega
          · intro j hj
            have hjle : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
            exact ⟨k - j, mem_range.mpr (by omega), by omega⟩
          · intro j hj
            have hjle : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
            rw [show k - (k - j) = j by omega, mul_comm]
        rw [hswap]
        -- Reuse the exact same periodic-3 calculation
        have hstep : ∀ m : ℕ,
            (∑ j ∈ Finset.range (m + 1), EisInt.zeta3 ^ j * (EisInt.zeta3 ^ 2) ^ (m - j)) =
            if m % 3 = 0 then (1 : ℂ) else if m % 3 = 1 then (-1 : ℂ) else (0 : ℂ) := by
          intro m
          induction m using Nat.strong_induction_on with
          | ind m ih =>
            by_cases hm3 : m < 3
            · interval_cases m
              · simp
              · rw [Finset.sum_range_succ, Finset.sum_range_one]
                simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_one, one_mul,
                    show (1 : ℕ) % 3 = 1 by decide, show ¬ (1 : ℕ) % 3 = 0 by decide, ↓reduceIte]
                linear_combination EisInt.zeta3_sq_add_zeta3_add_one
              · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
                simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_one, one_mul,
                    show (2 : ℕ) - 1 = 1 by decide,
                    show ¬ (2 : ℕ) % 3 = 0 by decide, show ¬ (2 : ℕ) % 3 = 1 by decide, ↓reduceIte]
                rw [h4]
                linear_combination EisInt.zeta3_sq_add_zeta3_add_one + EisInt.zeta3_cube
            · push Not at hm3
              have hsplit : (∑ j ∈ Finset.range (m + 1), EisInt.zeta3 ^ j * (EisInt.zeta3 ^ 2) ^ (m - j)) =
                  (∑ j ∈ Finset.range (m - 3 + 1), EisInt.zeta3 ^ j * (EisInt.zeta3 ^ 2) ^ (m - 3 - j)) +
                  (EisInt.zeta3 ^ (m - 2) * (EisInt.zeta3 ^ 2) ^ 2 +
                   EisInt.zeta3 ^ (m - 1) * (EisInt.zeta3 ^ 2) ^ 1 +
                   EisInt.zeta3 ^ m * (EisInt.zeta3 ^ 2) ^ 0) := by
                set r := m - 3
                have hm_eq : m = r + 3 := by omega
                rw [hm_eq, show r + 3 + 1 = (r + 1) + 3 by omega, Finset.sum_range_succ,
                    Finset.sum_range_succ, Finset.sum_range_succ]
                simp only [show r + 3 - 2 = r + 1 by omega,
                    show r + 3 - 1 = r + 2 by omega,
                    show r + 3 - (r + 1) = 2 by omega,
                    show r + 3 - (r + 2) = 1 by omega,
                    Nat.sub_self]
                have hcongr : ∀ j ∈ Finset.range (r + 1),
                    EisInt.zeta3 ^ j * (EisInt.zeta3 ^ 2) ^ (r + 3 - j) =
                    EisInt.zeta3 ^ j * (EisInt.zeta3 ^ 2) ^ (r + 3 - 3 - j) := by
                  intro j hj
                  have hjle : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
                  rw [show r + 3 - 3 - j = r - j by omega,
                      show r + 3 - j = (r - j) + 3 by omega, pow_add]
                  have hc6 : (EisInt.zeta3 ^ 2) ^ 3 = 1 := by
                    rw [← pow_mul, mul_comm 2 3, pow_mul, EisInt.zeta3_cube, one_pow]
                  rw [hc6, mul_one]
                rw [Finset.sum_congr rfl hcongr]
                have hrm : r + 3 - 3 = r := by omega
                simp only [hrm]
                ring
              have htail : EisInt.zeta3 ^ (m - 2) * (EisInt.zeta3 ^ 2) ^ 2 +
                  EisInt.zeta3 ^ (m - 1) * (EisInt.zeta3 ^ 2) ^ 1 +
                  EisInt.zeta3 ^ m * (EisInt.zeta3 ^ 2) ^ 0 = 0 := by
                set r := m - 2
                have hm1 : m - 1 = r + 1 := by omega
                have hm2 : m = r + 2 := by omega
                rw [hm1, hm2, pow_add, pow_add, pow_one, pow_zero, mul_one, h4]
                linear_combination EisInt.zeta3 ^ r *
                  (EisInt.zeta3_sq_add_zeta3_add_one + EisInt.zeta3_cube)
              rw [hsplit, htail, add_zero, ih (m - 3) (by omega)]
              simp only [show (m - 3) % 3 = m % 3 by omega]
        exact hstep k
      unfold aReal; rw [hc]
      split_ifs <;> simp

/-! ### Dirichlet Convolution cReal = bNat * aReal * aReal and Non-Negativity -/

/-- Dirichlet convolution of real arithmetic functions. -/
def dirConv (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, f d * g (n / d)

lemma dirConv_one (f g : ℕ → ℝ) : dirConv f g 1 = f 1 * g 1 := by
  unfold dirConv; simp

lemma dirConv_mul_of_coprime {f g : ℕ → ℝ}
    (hf : ∀ m n, Nat.Coprime m n → f (m * n) = f m * f n)
    (hg : ∀ m n, Nat.Coprime m n → g (m * n) = g m * g n)
    {m n : ℕ} (hcop : Nat.Coprime m n) :
    dirConv f g (m * n) = dirConv f g m * dirConv f g n := by
  by_cases hm0 : m = 0
  · subst hm0; unfold dirConv; simp
  by_cases hn0 : n = 0
  · subst hn0; unfold dirConv; simp
  unfold dirConv
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_ |>.symm
  · rintro ⟨d1, d2⟩ hp
    rcases mem_product.mp hp with ⟨h1, h2⟩
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors h1) (Nat.dvd_of_mem_divisors h2),
      mul_ne_zero hm0 hn0⟩
  · rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    dsimp only at heq
    rcases mem_product.mp h1 with ⟨ha1, hb1⟩
    rcases mem_product.mp h2 with ⟨ha2, hb2⟩
    have hcop1 : Nat.Coprime a1 b2 :=
      hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors ha1) |>.coprime_dvd_right (Nat.dvd_of_mem_divisors hb2)
    have hcop2 : Nat.Coprime a2 b1 :=
      hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors ha2) |>.coprime_dvd_right (Nat.dvd_of_mem_divisors hb1)
    have hd1 : a1 ∣ a2 := hcop1.dvd_of_dvd_mul_right ⟨b1, heq.symm⟩
    have hd2 : a2 ∣ a1 := hcop2.dvd_of_dvd_mul_right ⟨b2, heq⟩
    have ha_eq : a1 = a2 := Nat.dvd_antisymm hd1 hd2
    subst ha_eq
    have ha_pos : 0 < a1 := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors ha1) (Nat.pos_of_ne_zero hm0)
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha_pos heq)
  · intro d hd
    have hddvd := Nat.dvd_of_mem_divisors hd
    set d1 := Nat.gcd d m
    set d2 := Nat.gcd d n
    have hd1_m : d1 ∣ m := Nat.gcd_dvd_right d m
    have hd2_n : d2 ∣ n := Nat.gcd_dvd_right d n
    have hcop_d : Nat.Coprime d1 d2 := hcop.coprime_dvd_left hd1_m |>.coprime_dvd_right hd2_n
    have hd12 : d1 * d2 = d := by
      have h1 : d1 * d2 ∣ d := hcop_d.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d m) (Nat.gcd_dvd_left d n)
      have h2 : d ∣ d1 * d2 := by
        have hdm : d / d1 ∣ n := by
          have : d / d1 ∣ (m / d1) * n := by
            have hmul : d1 * (d / d1) ∣ d1 * ((m / d1) * n) := by
              rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d m), ← mul_assoc,
                  Nat.mul_div_cancel' hd1_m]
              exact hddvd
            exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_dvd_of_pos hd1_m (Nat.pos_of_ne_zero hm0))).mp hmul
          have hcop' : Nat.Coprime (d / d1) (m / d1) :=
            Nat.coprime_div_gcd_div_gcd (Nat.pos_of_dvd_of_pos hd1_m (Nat.pos_of_ne_zero hm0))
          exact hcop'.dvd_of_dvd_mul_left this
        have hdd2 : d / d1 ∣ d2 := Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d m)) hdm
        calc d = d1 * (d / d1) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d m)).symm
          _ ∣ d1 * d2 := mul_dvd_mul_left d1 hdd2
      exact Nat.dvd_antisymm h1 h2
    exact ⟨(d1, d2), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd1_m, hm0⟩, Nat.mem_divisors.mpr ⟨hd2_n, hn0⟩⟩, hd12⟩
  · rintro ⟨d1, d2⟩ hp
    rcases mem_product.mp hp with ⟨h1, h2⟩
    have hd1 := Nat.dvd_of_mem_divisors h1
    have hd2 := Nat.dvd_of_mem_divisors h2
    have hcop_d : Nat.Coprime d1 d2 := hcop.coprime_dvd_left hd1 |>.coprime_dvd_right hd2
    have hcop_q : Nat.Coprime (m / d1) (n / d2) :=
      hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd1) |>.coprime_dvd_right (Nat.div_dvd_of_dvd hd2)
    have hdiv_eq : (m * n) / (d1 * d2) = (m / d1) * (n / d2) := by
      have hd1_pos : 0 < d1 := Nat.pos_of_dvd_of_pos hd1 (Nat.pos_of_ne_zero hm0)
      have hd2_pos : 0 < d2 := Nat.pos_of_dvd_of_pos hd2 (Nat.pos_of_ne_zero hn0)
      exact Nat.div_eq_of_eq_mul_left (mul_pos hd1_pos hd2_pos) (by
        calc m * n = (m / d1 * d1) * (n / d2 * d2) := by
              rw [Nat.div_mul_cancel hd1, Nat.div_mul_cancel hd2]
          _ = (m / d1) * (n / d2) * (d1 * d2) := by ring)
    rw [hdiv_eq, hf d1 d2 hcop_d, hg (m / d1) (n / d2) hcop_q]
    ring

lemma dirConv_prime_pow (f g : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    dirConv f g (p ^ k) = ∑ r ∈ Finset.range (k + 1), f (p ^ r) * g (p ^ (k - r)) := by
  unfold dirConv
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have hrle : r ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hr)
  simp only [Function.Embedding.coeFn_mk, Nat.pow_div hrle hp.pos]

/-- The triple Dirichlet convolution cReal = bNat * aReal * aReal,
    whose Dirichlet series is zeta_{Q(omega)}^{(6)}(s) * L(s, chi_3)^2. -/
noncomputable def cReal (n : ℕ) : ℝ :=
  dirConv (fun k => (bNat k : ℝ)) (dirConv aReal aReal) n

lemma cReal_one : cReal 1 = 1 := by
  unfold cReal
  rw [dirConv_one, dirConv_one, bNat_one, aReal_one]
  norm_num

lemma cReal_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    cReal (m * n) = cReal m * cReal n := by
  unfold cReal
  refine dirConv_mul_of_coprime ?_ ?_ hcop
  · intro x y hc; exact_mod_cast bNat_mul_of_coprime hc
  · intro x y hc; exact dirConv_mul_of_coprime (fun _ _ h => aReal_mul_of_coprime h)
      (fun _ _ h => aReal_mul_of_coprime h) hc

/-- Key algebraic identity on prime powers:
    sum_{r=0}^k (r + 1) * (sum_{i=0}^{k-r} u(i) u(k-r-i)) = sum_{m=0}^k S(m) * S(k-m)
    where S(m) = sum_{i=0}^m u(i). -/
private lemma cauchy_conv_linear_eq_sq_prefix (u : ℕ → ℝ) (k : ℕ) :
    (∑ r ∈ Finset.range (k + 1), ((r + 1 : ℕ) : ℝ) *
        (∑ i ∈ Finset.range (k - r + 1), u i * u (k - r - i))) =
    ∑ m ∈ Finset.range (k + 1),
      (∑ i ∈ Finset.range (m + 1), u i) * (∑ j ∈ Finset.range (k - m + 1), u j) := by
  -- Both sides equal sum over (i, j) with i + j <= k of (k - i - j + 1) * u(i) * u(j).
  have hL : (∑ r ∈ Finset.range (k + 1), ((r + 1 : ℕ) : ℝ) *
        (∑ i ∈ Finset.range (k - r + 1), u i * u (k - r - i))) =
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
        (((k - i - j + 1 : ℕ) : ℝ) * (u i * u j)) := by
    have h1 : ∀ r ∈ Finset.range (k + 1),
        ((r + 1 : ℕ) : ℝ) * (∑ i ∈ Finset.range (k - r + 1), u i * u (k - r - i)) =
        ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
          if i + j = k - r then ((r + 1 : ℕ) : ℝ) * (u i * u j) else 0 := by
      intro r hr
      have hrle : r ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hr)
      rw [Finset.mul_sum]
      trans (∑ i ∈ Finset.range (k + 1),
          if i ≤ k - r then ((r + 1 : ℕ) : ℝ) * (u i * u (k - r - i)) else 0)
      · rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext i; simp only [mem_filter, mem_range]; omega
      · refine Finset.sum_congr rfl (fun i hi => ?_)
        have hile : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
        by_cases hir : i ≤ k - r
        · simp only [hir, ↓reduceIte]
          rw [Finset.sum_eq_single (k - r - i)]
          · simp [show i + (k - r - i) = k - r by omega]
          · intro j _ hj; simp [show i + j ≠ k - r by omega]
          · intro hmem; exfalso; exact hmem (mem_range.mpr (by omega))
        · simp only [hir, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero (fun j _ => ?_)
          simp [show i + j ≠ k - r by omega]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hile : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hjle : j ≤ k - i := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [Finset.sum_eq_single (k - i - j)]
    · simp [show k - (k - i - j) = i + j by omega]
    · intro r hr hne
      have hrle : r ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hr)
      simp [show i + j ≠ k - r by omega]
    · intro hmem; exfalso; exact hmem (mem_range.mpr (by omega))
  have hR : (∑ m ∈ Finset.range (k + 1),
        (∑ i ∈ Finset.range (m + 1), u i) * (∑ j ∈ Finset.range (k - m + 1), u j)) =
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
        (((k - i - j + 1 : ℕ) : ℝ) * (u i * u j)) := by
    have h1 : ∀ m ∈ Finset.range (k + 1),
        (∑ i ∈ Finset.range (m + 1), u i) * (∑ j ∈ Finset.range (k - m + 1), u j) =
        ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
          if i ≤ m ∧ j ≤ k - m then u i * u j else 0 := by
      intro m hm
      have hmle : m ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hm)
      rw [Finset.sum_mul_sum]
      trans (∑ i ∈ Finset.range (k + 1),
          if i ≤ m then ∑ j ∈ Finset.range (k - m + 1), u i * u j else 0)
      · rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext i; simp only [mem_filter, mem_range]; omega
      · refine Finset.sum_congr rfl (fun i hi => ?_)
        by_cases him : i ≤ m
        · simp only [him, true_and, ↓reduceIte]
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext j; simp only [mem_filter, mem_range]; omega
        · simp only [him, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hile : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hjle : j ≤ k - i := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.range (k + 1)).filter (fun m => i ≤ m ∧ j ≤ k - m)).card =
        k - i - j + 1 := by
      have hset : (Finset.range (k + 1)).filter (fun m => i ≤ m ∧ j ≤ k - m) =
          Finset.Icc i (k - j) := by
        ext m; simp only [mem_filter, mem_range, mem_Icc]; omega
      rw [hset, Nat.card_Icc]; omega
    rw [hcard]
  rw [hL, hR]

/-- cReal n >= 0 for EVERY natural number n. -/
theorem cReal_nonneg (n : ℕ) : 0 ≤ cReal n := by
  have hpp : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, 0 ≤ cReal (p ^ k) := by
    intro p hp k
    by_cases hp2 : p = 2
    · subst hp2
      unfold cReal
      rw [dirConv_prime_pow _ _ hp k]
      refine Finset.sum_nonneg (fun r _ => mul_nonneg (Nat.cast_nonneg _) ?_)
      rw [dirConv_prime_pow _ _ hp (k - r)]
      refine Finset.sum_nonneg (fun i _ => ?_)
      have ha_nn : ∀ t : ℕ, 0 ≤ aReal (2 ^ t) := by
        intro t
        cases t with
        | zero => rw [pow_zero, aReal_one]; norm_num
        | succ t =>
          rw [aReal_of_even (by rw [pow_succ, Nat.mul_mod]; simp)]
      exact mul_nonneg (ha_nn i) (ha_nn (k - r - i))
    by_cases hp3 : p = 3
    · subst hp3
      unfold cReal
      rw [dirConv_prime_pow _ _ hp k]
      refine Finset.sum_nonneg (fun r _ => mul_nonneg (Nat.cast_nonneg _) ?_)
      rw [dirConv_prime_pow _ _ hp (k - r)]
      refine Finset.sum_nonneg (fun i _ => ?_)
      have ha_nn : ∀ t : ℕ, 0 ≤ aReal (3 ^ t) := by
        intro t
        cases t with
        | zero => rw [pow_zero, aReal_one]; norm_num
        | succ t => rw [aReal_three_pow (Nat.succ_pos t)]
      exact mul_nonneg (ha_nn i) (ha_nn (k - r - i))
    have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by
      have hndvd : ¬ (3 ∣ p) := by
        intro hd
        rcases (Nat.dvd_prime hp).mp hd with h1 | h3
        · exact absurd h1 (by decide)
        · exact hp3 h3.symm
      omega
    rcases hmod3 with h1 | h2
    · obtain ⟨hb, ha_cases⟩ := aReal_and_bNat_of_mod_three_eq_one hp h1
      unfold cReal
      rw [dirConv_prime_pow _ _ hp k]
      rcases ha_cases with ha_pos | ha_per
      · refine Finset.sum_nonneg (fun r _ => mul_nonneg (Nat.cast_nonneg _) ?_)
        rw [dirConv_prime_pow _ _ hp (k - r)]
        refine Finset.sum_nonneg (fun i _ => ?_)
        rw [ha_pos, ha_pos]; positivity
      · have heq : (∑ r ∈ Finset.range (k + 1), (bNat (p ^ r) : ℝ) * dirConv aReal aReal (p ^ (k - r))) =
            ∑ r ∈ Finset.range (k + 1), ((r + 1 : ℕ) : ℝ) *
              (∑ i ∈ Finset.range (k - r + 1), aReal (p ^ i) * aReal (p ^ (k - r - i))) := by
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [hb r, dirConv_prime_pow _ _ hp (k - r)]
        rw [heq, cauchy_conv_linear_eq_sq_prefix (fun i => aReal (p ^ i)) k]
        have hpref_nn : ∀ m : ℕ, 0 ≤ ∑ i ∈ Finset.range (m + 1), aReal (p ^ i) := by
          intro m
          have hval : (∑ i ∈ Finset.range (m + 1), aReal (p ^ i)) =
              if m % 3 = 0 then 1 else 0 := by
            induction m with
            | zero => rw [Finset.sum_range_one, pow_zero, aReal_one]; simp
            | succ m ih =>
              rw [Finset.sum_range_succ, ih, ha_per (m + 1)]
              have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
              rcases hm with hm | hm | hm <;>
                simp [hm, show (m + 1) % 3 = (m % 3 + 1) % 3 by omega]
          rw [hval]; split_ifs <;> norm_num
        exact Finset.sum_nonneg (fun m _ => mul_nonneg (hpref_nn m) (hpref_nn (k - m)))
    · have hab := aReal_and_bNat_of_mod_three_eq_two hp h2 hp2
      unfold cReal
      rw [dirConv_prime_pow _ _ hp k]
      refine Finset.sum_nonneg (fun r _ => mul_nonneg (Nat.cast_nonneg _) ?_)
      rw [dirConv_prime_pow _ _ hp (k - r)]
      refine Finset.sum_nonneg (fun i _ => ?_)
      have ha_nn : ∀ t : ℕ, 0 ≤ aReal (p ^ t) := by
        intro t
        by_cases ht : t % 2 = 0
        · rw [(hab t).2 ht |>.1]; norm_num
        · rw [(hab t).1 (by omega) |>.1]
      exact mul_nonneg (ha_nn i) (ha_nn (k - r - i))
  -- Induction on n by factoring out minFac^padicValNat
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; unfold cReal dirConv; simp
    by_cases hn1 : n = 1
    · subst hn1; rw [cReal_one]; norm_num
    set p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn1
    set k := n.factorization p
    have hk_pos : 0 < k := Nat.Prime.factorization_pos_of_dvd hp hn0 (Nat.minFac_dvd n)
    have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
    set m := n / p ^ k
    have hm_eq : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
    have hcop : Nat.Coprime (p ^ k) m := by
      refine Nat.Coprime.pow_left k ?_
      rw [hp.coprime_iff_not_dvd]
      intro hd
      have hd1 : p ^ (k + 1) ∣ n := by
        rcases hd with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        rw [← hm_eq, hq, pow_succ]; ring
      have hle : k + 1 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn0).mp hd1
      omega
    have hm_lt : m < n := by
      have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
      have hm_pos : 0 < m := by
        by_contra h0; push Not at h0
        have : m = 0 := Nat.eq_zero_of_le_zero h0
        rw [this, mul_zero] at hm_eq; exact hn0 hm_eq.symm
      nlinarith
    rw [← hm_eq, cReal_mul_of_coprime hcop]
    exact mul_nonneg (hpp hp k) (ih m hm_lt)

end HeathBrown2001

import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicEuclideanDomain
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.PrimeIdealCountingCubic
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.EulerProductAtOne

/-!
# Module 9D-0: Prime Splitting in Z[cbrt 2] and Class Number Formula gamma0 = L(1, chi_3)

Proves the complete prime splitting classification of rational primes p in CubicInt = Z[cbrt 2]
and deduces the Class Number Formula gamma0 = Lchi3Real 1:

1. Elementary squarefreeness of (p : CubicInt) for every prime p >= 5 (no ramification).
2. Bijection between degree-1 canonical primes dividing p and roots of r^3 + 2 = 0 in ZMod p,
   using CubicEuclideanDomain.dvd_iff_and_norm_eq_of_dvd_ofInt_and_theta_sub.
3. Exact local Euler factor identity for canonPrimesOver p for every prime p (including p = 2, 3):
     prod_{pi in canonPrimesOver p} (1 - N(pi)^(-sigma)) =
       (1 - p^(-sigma)) * Lchi3InvEulerFactor p sigma.
4. Dedekind zeta factorization dedekindZetaCubic sigma = riemannZeta sigma * Lchi3Real sigma
   for all real sigma > 1, yielding gamma0 = Lchi3Real 1.
-/

namespace HeathBrown2001

open Finset Filter Topology
open scoped Classical

noncomputable section

/-! ## Section 1: Basic Properties of canonPrimesOver p -/

/-- The finite set of canonical primes pi in Z[cbrt 2] dividing the rational prime p. -/
def canonPrimesOver (p : ℕ) : Finset CubicInt :=
  (canonPrimesLe (p ^ 3)).filter (fun π => π ∣ (p : CubicInt))

lemma natCast_eq_ofInt (n : ℕ) : (n : CubicInt) = CubicInt.ofInt (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    push_cast
    rw [ih]
    exact CubicInt.ext (by simp [CubicInt.ofInt]) (by simp [CubicInt.ofInt]) (by simp [CubicInt.ofInt])

lemma mem_canonPrimesOver_iff {p : ℕ} (hp : p.Prime) {π : CubicInt} :
    π ∈ canonPrimesOver p ↔ isCanonPrime π ∧ π ∣ (p : CubicInt) := by
  unfold canonPrimesOver
  rw [Finset.mem_filter, mem_canonPrimesLe]
  constructor
  · rintro ⟨⟨hπ, _⟩, hdvd⟩
    exact ⟨hπ, hdvd⟩
  · rintro ⟨hπ, hdvd⟩
    refine ⟨⟨hπ, ?_⟩, hdvd⟩
    have hndvd : π.norm.natAbs ∣ ((p : CubicInt).norm.natAbs) := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q.norm.natAbs, ?_⟩
      rw [hq, CubicInt.norm_mul, Int.natAbs_mul]
    rw [norm_natCast_cubicInt] at hndvd
    exact Nat.le_of_dvd (pow_pos hp.pos 3) hndvd

lemma norm_natAbs_dvd_cube_of_mem_canonPrimesOver {p : ℕ} (hp : p.Prime) {π : CubicInt}
    (hπ : π ∈ canonPrimesOver p) : π.norm.natAbs ∣ p ^ 3 := by
  have hdvd := (mem_canonPrimesOver_iff hp).mp hπ |>.2
  rcases hdvd with ⟨q, hq⟩
  have h1 : π.norm.natAbs * q.norm.natAbs = p ^ 3 := by
    rw [← Int.natAbs_mul, ← CubicInt.norm_mul, ← hq, norm_natCast_cubicInt]
  exact ⟨q.norm.natAbs, h1.symm⟩

lemma norm_natAbs_eq_pow_of_mem_canonPrimesOver {p : ℕ} (hp : p.Prime) {π : CubicInt}
    (hπ : π ∈ canonPrimesOver p) :
    π.norm.natAbs = p ∨ π.norm.natAbs = p ^ 2 ∨ π.norm.natAbs = p ^ 3 := by
  have hcp := (mem_canonPrimesOver_iff hp).mp hπ |>.1
  have hgt1 : 1 < π.norm.natAbs := norm_natAbs_gt_one_of_isCanonPrime hcp
  have hdvd := norm_natAbs_dvd_cube_of_mem_canonPrimesOver hp hπ
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this; simp at hk_eq; omega
  have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl
  · left; simpa using hk_eq
  · right; left; exact hk_eq
  · right; right; exact hk_eq

/-- Every canonical prime lies in canonPrimesOver p for a unique rational prime p. -/
lemma mem_canonPrimesOver_unique {π : CubicInt} (hπ : isCanonPrime π) :
    ∃! p : ℕ, p.Prime ∧ π ∈ canonPrimesOver p := by
  obtain ⟨p, hp, _, hdvd⟩ := exists_natPrime_dvd_of_isCanonPrime hπ
  refine ⟨p, ⟨hp, (mem_canonPrimesOver_iff hp).mpr ⟨hπ, hdvd⟩⟩, ?_⟩
  rintro q ⟨hq, hmem⟩
  have hndvd_p := norm_natAbs_dvd_cube_of_mem_canonPrimesOver hp ((mem_canonPrimesOver_iff hp).mpr ⟨hπ, hdvd⟩)
  have hndvd_q := norm_natAbs_dvd_cube_of_mem_canonPrimesOver hq hmem
  have hgt1 : 1 < π.norm.natAbs := norm_natAbs_gt_one_of_isCanonPrime hπ
  obtain ⟨kp, _, hkp⟩ := (Nat.dvd_prime_pow hp).mp hndvd_p
  obtain ⟨kq, _, hkq⟩ := (Nat.dvd_prime_pow hq).mp hndvd_q
  have hkp_pos : 1 ≤ kp := by
    by_contra h0
    have h0' : kp = 0 := by omega
    rw [h0', pow_zero] at hkp; omega
  have hq_dvd_pk : q ∣ p ^ kp := by
    rw [← hkp, hkq]
    exact dvd_pow_self q (by by_contra h0; simp [h0] at hkq; omega)
  exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq_dvd_pk)

/-- Prime multiplicity sum identity: sum_{pi in canonPrimesOver p} v_pi(p) * f_pi = 3,
    stated directly via norms: prod_{pi in canonPrimesOver p} N(pi)^(v_pi(p)) = p^3. -/
lemma prod_pow_canonMultiplicity_norm_eq_cube {p : ℕ} (hp : p.Prime) :
    ∏ π ∈ canonPrimesOver p, π.norm.natAbs ^ canonMultiplicity π (p : CubicInt) = p ^ 3 := by
  have hp_ne : (p : CubicInt) ≠ 0 := by
    intro h
    have hn := congrArg (fun z : CubicInt => z.norm.natAbs) h
    rw [norm_natCast_cubicInt, CubicInt.norm_zero, Int.natAbs_zero] at hn
    exact (pow_pos hp.pos 3).ne' hn
  have hmem_fd : canonRep (p : CubicInt) ∈ fundDomainFinset ((p ^ 3 : ℕ) : ℝ) := by
    rw [mem_fundDomainFinset]
    refine ⟨canonRep_inFundDomain hp_ne, ?_⟩
    have hnorm_pos : 0 < (canonRep (p : CubicInt)).norm :=
      norm_pos_of_inFundDomain (canonRep_inFundDomain hp_ne)
    have hnat : ((canonRep (p : CubicInt)).norm.natAbs : ℤ) = (canonRep (p : CubicInt)).norm :=
      Int.natAbs_of_nonneg hnorm_pos.le
    rw [← hnat, canonRep_norm_natAbs, norm_natCast_cubicInt]
    exact_mod_cast le_rfl
  have hfac := eq_canonRep_prod_canonPrimesLe hmem_fd
  have hnorm_eq : (canonRep (p : CubicInt)).norm.natAbs =
      (∏ π ∈ canonPrimesLe (p ^ 3), π ^ canonMultiplicity π (canonRep (p : CubicInt))).norm.natAbs := by
    conv_lhs => rw [hfac]
    exact canonRep_norm_natAbs _
  rw [canonRep_norm_natAbs, norm_natCast_cubicInt] at hnorm_eq
  have hprod_norm : ∀ S : Finset CubicInt, ∀ f : CubicInt → ℕ,
      (∏ π ∈ S, π ^ f π).norm.natAbs = ∏ π ∈ S, π.norm.natAbs ^ f π := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty => simp [CubicInt.norm_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, CubicInt.norm_mul, Int.natAbs_mul, ih]
      congr 1
      clear ih ha s
      induction f a with
      | zero => simp [CubicInt.norm_one]
      | succ k ihk => rw [pow_succ, pow_succ, CubicInt.norm_mul, Int.natAbs_mul, ihk]
  rw [hprod_norm] at hnorm_eq
  have hmult_eq : ∀ π : CubicInt,
      canonMultiplicity π (canonRep (p : CubicInt)) = canonMultiplicity π (p : CubicInt) :=
    fun π => canonMultiplicity_eq_of_associated (canonRep_ne_zero hp_ne) hp_ne (canonRep_associated hp_ne)
  simp_rw [hmult_eq] at hnorm_eq
  rw [hnorm_eq]
  refine Finset.prod_subset (Finset.filter_subset _ _) ?_
  intro π hπ_le hπ_not
  have hndvd : ¬ π ∣ (p : CubicInt) := fun hd =>
    hπ_not (Finset.mem_filter.mpr ⟨hπ_le, hd⟩)
  have hmult0 : canonMultiplicity π (p : CubicInt) = 0 := by
    classical
    unfold canonMultiplicity
    rw [Multiset.countP_eq_zero]
    intro q hq hassoc
    exact hndvd (hassoc.dvd_iff_dvd_left.mp (UniqueFactorizationMonoid.dvd_of_mem_factors hq))
  rw [hmult0, pow_zero]

lemma canonMultiplicity_pos_of_mem_canonPrimesOver {p : ℕ} (hp : p.Prime) {π : CubicInt}
    (hπ : π ∈ canonPrimesOver p) : 1 ≤ canonMultiplicity π (p : CubicInt) := by
  classical
  have ⟨hcp, hdvd⟩ := (mem_canonPrimesOver_iff hp).mp hπ
  have hp_ne : (p : CubicInt) ≠ 0 := by
    intro h; have hn := congrArg (fun z : CubicInt => z.norm.natAbs) h
    rw [norm_natCast_cubicInt, CubicInt.norm_zero, Int.natAbs_zero] at hn
    exact (pow_pos hp.pos 3).ne' hn
  unfold canonMultiplicity
  obtain ⟨q, hq_mem, hq_assoc⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hp_ne
    (UniqueFactorizationMonoid.irreducible_iff_prime.mpr hcp.2) hdvd
  exact Nat.one_le_iff_ne_zero.mpr (fun h0 => (Multiset.countP_eq_zero.mp h0) q hq_mem hq_assoc.symm)

/-! ## Section 2: Prime Splitting for p = 2, p = 3, and Squarefreeness for p >= 5 -/

lemma isPrime_of_norm_natAbs_prime {z : CubicInt} (hz : z.norm.natAbs.Prime) : Prime z := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · intro hu
    have h1 := (isUnit_iff_norm_natAbs_eq_one z).mp hu
    exact hz.ne_one h1
  · intro a b hab
    have hmul : z.norm.natAbs = a.norm.natAbs * b.norm.natAbs := by
      rw [hab, CubicInt.norm_mul, Int.natAbs_mul]
    rcases hz.eq_one_or_self_of_dvd a.norm.natAbs ⟨b.norm.natAbs, hmul⟩ with ha1 | hap
    · exact Or.inl ((isUnit_iff_norm_natAbs_eq_one a).mpr ha1)
    · rw [hap] at hmul
      have hb1 : b.norm.natAbs = 1 :=
        mul_left_cancel₀ hz.ne_zero (by rw [mul_one]; exact hmul.symm)
      exact Or.inr ((isUnit_iff_norm_natAbs_eq_one b).mpr hb1)

lemma canonPrimesOver_two :
    canonPrimesOver 2 = {canonRep CubicInt.theta} ∧
      (canonRep CubicInt.theta).norm.natAbs = 2 := by
  have hnorm_th : CubicInt.theta.norm.natAbs = 2 := by
    unfold CubicInt.theta CubicInt.norm; decide
  have hth_ne : CubicInt.theta ≠ 0 := by
    intro h; rw [h, CubicInt.norm_zero, Int.natAbs_zero] at hnorm_th; omega
  have hth_prime : Prime CubicInt.theta := isPrime_of_norm_natAbs_prime (by rw [hnorm_th]; decide)
  have hcp : isCanonPrime (canonRep CubicInt.theta) :=
    ⟨canonRep_inFundDomain hth_ne, (canonRep_associated hth_ne).prime_iff.mpr hth_prime⟩
  have hth3 : CubicInt.theta ^ 3 = (2 : CubicInt) := by
    exact CubicInt.ext (by decide) (by decide) (by decide)
  have hdvd2 : canonRep CubicInt.theta ∣ (2 : CubicInt) := by
    have h1 : CubicInt.theta ∣ (2 : CubicInt) := ⟨CubicInt.theta ^ 2, by rw [← hth3]; ring⟩
    exact (canonRep_associated hth_ne).dvd_iff_dvd_left.mpr h1
  have hnorm_c : (canonRep CubicInt.theta).norm.natAbs = 2 := by
    rw [canonRep_norm_natAbs, hnorm_th]
  refine ⟨?_, hnorm_c⟩
  ext π
  rw [mem_canonPrimesOver_iff Nat.prime_two, Finset.mem_singleton]
  constructor
  · rintro ⟨hπ, hπ2⟩
    change π ∣ (2 : CubicInt) at hπ2
    rw [← hth3] at hπ2
    have hπth : π ∣ CubicInt.theta := hπ.2.dvd_of_dvd_pow hπ2
    rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mpr hth_prime).dvd_iff.mp hπth with hu | hassoc
    · exact absurd hu hπ.2.not_isUnit
    · have h1 := canonRep_eq_of_associated hassoc.symm
      rw [canonRep_eq_self_of_inFundDomain hπ.1] at h1
      exact h1
  · rintro rfl
    exact ⟨hcp, hdvd2⟩

lemma canonPrimesOver_three :
    canonPrimesOver 3 = {canonRep (1 + CubicInt.theta)} ∧
      (canonRep (1 + CubicInt.theta)).norm.natAbs = 3 := by
  set α : CubicInt := 1 + CubicInt.theta
  have hnorm_a : α.norm.natAbs = 3 := by
    unfold α CubicInt.theta CubicInt.norm; decide
  have ha_ne : α ≠ 0 := by
    intro h; rw [h, CubicInt.norm_zero, Int.natAbs_zero] at hnorm_a; omega
  have ha_prime : Prime α := isPrime_of_norm_natAbs_prime (by rw [hnorm_a]; decide)
  have hcp : isCanonPrime (canonRep α) :=
    ⟨canonRep_inFundDomain ha_ne, (canonRep_associated ha_ne).prime_iff.mpr ha_prime⟩
  set u : CubicInt := ⟨1, 1, 1⟩
  have hu_unit : IsUnit u := (isUnit_iff_norm_natAbs_eq_one u).mpr (by unfold u CubicInt.norm; decide)
  have ha3 : α ^ 3 = (3 : CubicInt) * u := by
    exact CubicInt.ext (by decide) (by decide) (by decide)
  have h3_dvd : (3 : CubicInt) ∣ α ^ 3 := ⟨u, ha3⟩
  have ha3_assoc : Associated (α ^ 3) (3 : CubicInt) :=
    ⟨hu_unit.unit⁻¹, by
      have hmul : (α ^ 3) * (↑(hu_unit.unit⁻¹) : CubicInt) =
          ((3 : CubicInt) * u) * (↑(hu_unit.unit⁻¹) : CubicInt) :=
        congrArg (fun x => x * (↑(hu_unit.unit⁻¹) : CubicInt)) ha3
      rw [mul_assoc,
        show u * (↑(hu_unit.unit⁻¹) : CubicInt) =
          (hu_unit.unit : CubicInt) * (↑(hu_unit.unit⁻¹) : CubicInt) by rfl,
        Units.mul_inv, mul_one] at hmul
      exact hmul⟩
  have hdvd3 : canonRep α ∣ (3 : CubicInt) := by
    have h1 : α ∣ (3 : CubicInt) :=
      ha3_assoc.dvd_iff_dvd_right.mp ⟨α ^ 2, by ring⟩
    exact (canonRep_associated ha_ne).dvd_iff_dvd_left.mpr h1
  have hnorm_c : (canonRep α).norm.natAbs = 3 := by
    rw [canonRep_norm_natAbs, hnorm_a]
  refine ⟨?_, hnorm_c⟩
  ext π
  rw [mem_canonPrimesOver_iff Nat.prime_three, Finset.mem_singleton]
  constructor
  · rintro ⟨hπ, hπ3⟩
    have hπa3 : π ∣ α ^ 3 := dvd_trans hπ3 h3_dvd
    have hπa : π ∣ α := hπ.2.dvd_of_dvd_pow hπa3
    rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mpr ha_prime).dvd_iff.mp hπa with hu | hassoc
    · exact absurd hu hπ.2.not_isUnit
    · have h1 := canonRep_eq_of_associated hassoc.symm
      rw [canonRep_eq_self_of_inFundDomain hπ.1] at h1
      exact h1
  · rintro rfl
    exact ⟨hcp, hdvd3⟩

/-- Elementary unramifiedness: for any prime p >= 5, if p | w^2 in CubicInt then p | w. -/
lemma natCast_dvd_of_dvd_sq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {w : CubicInt}
    (h : (p : CubicInt) ∣ w ^ 2) : (p : CubicInt) ∣ w := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [natCast_eq_ofInt] at h ⊢
  rcases h with ⟨q, hq⟩
  have ha : (p : ℤ) ∣ w.a ^ 2 + 4 * w.b * w.c := by
    have h1 := congrArg CubicInt.a hq
    simp only [sq, CubicInt.mul_a, CubicInt.ofInt] at h1
    exact ⟨q.a, by linarith⟩
  have hb : (p : ℤ) ∣ 2 * w.a * w.b + 2 * w.c ^ 2 := by
    have h1 := congrArg CubicInt.b hq
    simp only [sq, CubicInt.mul_b, CubicInt.ofInt] at h1
    exact ⟨q.b, by linarith⟩
  have hc : (p : ℤ) ∣ w.b ^ 2 + 2 * w.a * w.c := by
    have h1 := congrArg CubicInt.c hq
    simp only [sq, CubicInt.mul_c, CubicInt.ofInt] at h1
    exact ⟨q.c, by linarith⟩
  have hp2 : ¬ (p : ℤ) ∣ 2 := by
    intro h2
    have hle := Int.le_of_dvd (by norm_num) h2
    omega
  have hp9 : ¬ (p : ℤ) ∣ 9 := by
    intro h9
    have h3 : (p : ℤ) ∣ 3 * 3 := by simpa using h9
    rcases hp_int.dvd_or_dvd h3 with h3' | h3' <;>
    · have hle := Int.le_of_dvd (by norm_num) h3'; omega
  have hb' : (p : ℤ) ∣ w.a * w.b + w.c ^ 2 := by
    have h2 : (p : ℤ) ∣ 2 * (w.a * w.b + w.c ^ 2) := by
      convert hb using 1; ring
    exact (hp_int.dvd_or_dvd h2).resolve_left hp2
  -- Eliminate a^2 and b^2 to get p | 9 * b * c^2.
  have h9bc2 : (p : ℤ) ∣ 9 * w.b * w.c ^ 2 := by
    have hid : 9 * w.b * w.c ^ 2 =
        2 * w.c * (w.a ^ 2 + 4 * w.b * w.c) +
        w.b * (w.a * w.b + w.c ^ 2) -
        w.a * (w.b ^ 2 + 2 * w.a * w.c) := by ring
    rw [hid]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb' _))
      (dvd_mul_of_dvd_right hc _)
  have hbc : (p : ℤ) ∣ w.b ∨ (p : ℤ) ∣ w.c := by
    have h1 : (p : ℤ) ∣ w.b * w.c ^ 2 := by
      have h9' : (p : ℤ) ∣ 9 * (w.b * w.c ^ 2) := by convert h9bc2 using 1; ring
      exact (hp_int.dvd_or_dvd h9').resolve_left hp9
    rcases hp_int.dvd_or_dvd h1 with hwb | hwc2
    · exact Or.inl hwb
    · exact Or.inr (hp_int.dvd_of_dvd_pow hwc2)
  have hall : (p : ℤ) ∣ w.a ∧ (p : ℤ) ∣ w.b ∧ (p : ℤ) ∣ w.c := by
    rcases hbc with hwb | hwc
    · have hwc2 : (p : ℤ) ∣ w.c ^ 2 := by
        have h1 : w.c ^ 2 = (w.a * w.b + w.c ^ 2) - w.a * w.b := by ring
        rw [h1]; exact dvd_sub hb' (dvd_mul_of_dvd_right hwb _)
      have hwc : (p : ℤ) ∣ w.c := hp_int.dvd_of_dvd_pow hwc2
      have hwa2 : (p : ℤ) ∣ w.a ^ 2 := by
        have h1 : w.a ^ 2 = (w.a ^ 2 + 4 * w.b * w.c) - 4 * w.b * w.c := by ring
        rw [h1]; exact dvd_sub ha (dvd_mul_of_dvd_right hwc _)
      exact ⟨hp_int.dvd_of_dvd_pow hwa2, hwb, hwc⟩
    · have hwa2 : (p : ℤ) ∣ w.a ^ 2 := by
        have h1 : w.a ^ 2 = (w.a ^ 2 + 4 * w.b * w.c) - 4 * w.b * w.c := by ring
        rw [h1]; exact dvd_sub ha (dvd_mul_of_dvd_right hwc _)
      have hwb2 : (p : ℤ) ∣ w.b ^ 2 := by
        have h1 : w.b ^ 2 = (w.b ^ 2 + 2 * w.a * w.c) - 2 * w.a * w.c := by ring
        rw [h1]; exact dvd_sub hc (dvd_mul_of_dvd_right hwc _)
      exact ⟨hp_int.dvd_of_dvd_pow hwa2, hp_int.dvd_of_dvd_pow hwb2, hwc⟩
  rcases hall with ⟨⟨ka, hka⟩, ⟨kb, hkb⟩, ⟨kc, hkc⟩⟩
  refine ⟨⟨ka, kb, kc⟩, CubicInt.ext ?_ ?_ ?_⟩
  · simp [CubicInt.ofInt, CubicInt.mul_a, hka]
  · simp [CubicInt.ofInt, CubicInt.mul_b, hkb]
  · simp [CubicInt.ofInt, CubicInt.mul_c, hkc]

/-- For every prime p >= 5 and every pi in canonPrimesOver p, canonMultiplicity pi p = 1. -/
lemma canonMultiplicity_eq_one_of_prime_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {π : CubicInt} (hπ : π ∈ canonPrimesOver p) :
    canonMultiplicity π (p : CubicInt) = 1 := by
  have hge1 := canonMultiplicity_pos_of_mem_canonPrimesOver hp hπ
  have ⟨hcp, hdvd⟩ := (mem_canonPrimesOver_iff hp).mp hπ
  have hnot2 : ¬ π ^ 2 ∣ (p : CubicInt) := by
    intro ⟨q, hq⟩
    have hw : (p : CubicInt) ∣ (π * q) ^ 2 := by
      refine ⟨q, ?_⟩
      calc (π * q) ^ 2 = π ^ 2 * q * q := by ring
        _ = (p : CubicInt) * q := by rw [← hq]
    have hdvd_w : (p : CubicInt) ∣ π * q := natCast_dvd_of_dvd_sq hp hp5 hw
    rcases hdvd_w with ⟨r, hr⟩
    have hpi_ne : π ≠ 0 := hcp.2.ne_zero
    have hq_ne : q ≠ 0 := by
      intro hq0; rw [hq0, mul_zero] at hq
      have hn := congrArg (fun z : CubicInt => z.norm.natAbs) hq
      rw [norm_natCast_cubicInt, CubicInt.norm_zero, Int.natAbs_zero] at hn
      exact (pow_pos hp.pos 3).ne' hn
    have h1 : π * q = π * (π * q * r) := by
      calc π * q = (p : CubicInt) * r := hr
        _ = π ^ 2 * q * r := by rw [hq]
        _ = π * (π * q * r) := by ring
    have h2 : q = π * q * r := mul_left_cancel₀ hpi_ne h1
    have h3 : q * 1 = q * (π * r) := by rw [mul_one]; calc q = π * q * r := h2
      _ = q * (π * r) := by ring
    have h4 : (1 : CubicInt) = π * r := mul_left_cancel₀ hq_ne h3
    exact hcp.2.not_isUnit (isUnit_of_dvd_one ⟨r, h4⟩)
  by_contra hne
  have hge2 : 2 ≤ canonMultiplicity π (p : CubicInt) := by omega
  have hp_ne : (p : CubicInt) ≠ 0 := by
    intro h; have hn := congrArg (fun z : CubicInt => z.norm.natAbs) h
    rw [norm_natCast_cubicInt, CubicInt.norm_zero, Int.natAbs_zero] at hn
    exact (pow_pos hp.pos 3).ne' hn
  have hpow_dvd : π ^ 2 ∣ (p : CubicInt) := by
    classical
    unfold canonMultiplicity at hge2
    set S := (UniqueFactorizationMonoid.factors (p : CubicInt)).filter (fun q => Associated q π)
    have hcard : 2 ≤ S.card := by rwa [Multiset.countP_eq_card_filter] at hge2
    have hS_le : S ≤ UniqueFactorizationMonoid.factors (p : CubicInt) := Multiset.filter_le _ _
    have hprod_dvd : S.prod ∣ (p : CubicInt) :=
      dvd_trans (Multiset.prod_dvd_prod_of_le hS_le)
        (UniqueFactorizationMonoid.factors_prod hp_ne).dvd
    have hassoc_all : ∀ M : Multiset CubicInt, (∀ q ∈ M, Associated q π) → Associated M.prod (π ^ M.card) := by
      intro M
      induction M using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hmem
        rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
        exact (hmem a (Multiset.mem_cons_self a s)).mul_mul
          (ih (fun q hq => hmem q (Multiset.mem_cons_of_mem hq)))
    have hassoc_prod : Associated S.prod (π ^ S.card) :=
      hassoc_all S (fun q hq => (Multiset.mem_filter.mp hq).2)
    exact dvd_trans (pow_dvd_pow π hcard) (hassoc_prod.dvd_iff_dvd_left.mp hprod_dvd)
  exact hnot2 hpow_dvd

lemma prod_norm_canonPrimesOver_eq_cube {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∏ π ∈ canonPrimesOver p, π.norm.natAbs = p ^ 3 := by
  have h := prod_pow_canonMultiplicity_norm_eq_cube hp
  rw [← h]
  refine Finset.prod_congr rfl (fun π hπ => ?_)
  rw [canonMultiplicity_eq_one_of_prime_ge_five hp hp5 hπ, pow_one]

/-! ## Section 3: Bijection Between Degree-1 Primes Over p and Roots of r^3 + 2 = 0 (mod p) -/

/-- Degree-1 canonical primes dividing p. -/
def deg1PrimesOver (p : ℕ) : Finset CubicInt :=
  (canonPrimesOver p).filter (fun π => π.norm.natAbs = p)

/-- For every root r of r^3 + 2 = 0 in ZMod p, there exists a unique canonical prime pi | p
    with pi | theta - ofInt (-r.val), and it has norm p. -/
lemma exists_deg1Prime_of_root {p : ℕ} (hp : p.Prime) (r : ZMod p) (hr : r ^ 3 + 2 = 0) :
    ∃ π ∈ deg1PrimesOver p, π ∣ CubicInt.theta + CubicInt.ofInt (r.val : ℤ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  set t : ℤ := -(r.val : ℤ)
  set z : CubicInt := CubicInt.theta - CubicInt.ofInt t
  have hz_eq : z = CubicInt.theta + CubicInt.ofInt (r.val : ℤ) := by
    unfold z t
    exact CubicInt.ext (by simp [CubicInt.ofInt, CubicInt.theta])
      (by simp [CubicInt.ofInt, CubicInt.theta]) (by simp [CubicInt.ofInt, CubicInt.theta])
  -- Take g = gcd(ofInt p, z) in the Euclidean domain CubicInt.
  set g : CubicInt := EuclideanDomain.gcd (CubicInt.ofInt (p : ℤ)) z
  have hgp : g ∣ CubicInt.ofInt (p : ℤ) := EuclideanDomain.gcd_dvd_left _ _
  have hgz : g ∣ z := EuclideanDomain.gcd_dvd_right _ _
  have hg_not_unit : ¬ IsUnit g := by
    intro hu
    have hbez := EuclideanDomain.gcd_eq_gcd_ab (CubicInt.ofInt (p : ℤ)) z
    let ev : CubicInt → ZMod p := fun x =>
      ((x.a + x.b * t + x.c * t ^ 2 : ℤ) : ZMod p)
    have ht3 : (t : ZMod p) ^ 3 = 2 := by
      have hr' : (r.val : ZMod p) ^ 3 + 2 = 0 := by simpa [ZMod.natCast_zmod_val] using hr
      have ht_cast : (t : ZMod p) = -((r.val : ZMod p)) := by unfold t; push_cast; rfl
      rw [ht_cast]
      linear_combination -hr'
    have hev_add : ∀ x y : CubicInt, ev (x + y) = ev x + ev y := by
      intro x y; dsimp only [ev]
      change (((x.a + y.a) + (x.b + y.b) * t + (x.c + y.c) * t ^ 2 : ℤ) : ZMod p) = _
      push_cast; ring
    have hev_mul : ∀ x y : CubicInt, ev (x * y) = ev x * ev y := by
      intro x y
      dsimp only [ev]
      simp only [CubicInt.mul_a, CubicInt.mul_b, CubicInt.mul_c]
      push_cast
      have ht4 : (t : ZMod p) ^ 4 = 2 * (t : ZMod p) := by
        calc (t : ZMod p) ^ 4 = (t : ZMod p) ^ 3 * (t : ZMod p) := by ring
          _ = 2 * (t : ZMod p) := by rw [ht3]
      linear_combination
        (x.b * y.c + x.c * y.b : ZMod p) * (-ht3) + (x.c * y.c : ZMod p) * (-ht4)
    have hev_p : ev (CubicInt.ofInt (p : ℤ)) = 0 := by
      dsimp only [ev, CubicInt.ofInt]; simp
    have hev_z : ev z = 0 := by
      dsimp only [ev, z]
      change (((0 - t) + (1 - 0) * t + (0 - 0) * t ^ 2 : ℤ) : ZMod p) = 0
      push_cast; ring
    have hev_g : ev g = 0 := by
      change ev (EuclideanDomain.gcd (CubicInt.ofInt (p : ℤ)) z) = 0
      rw [hbez, hev_add, hev_mul, hev_mul, hev_p, hev_z, zero_mul, zero_mul, add_zero]
    obtain ⟨u_g, hu_eq⟩ := hu
    have hggi : g * (↑(u_g⁻¹) : CubicInt) = 1 := by rw [← hu_eq]; exact Units.mul_inv u_g
    have hev1 : ev (1 : CubicInt) = 1 := by
      dsimp only [ev]
      change (((1 : ℤ) + 0 * t + 0 * t ^ 2 : ℤ) : ZMod p) = 1
      simp
    have h01 : (0 : ZMod p) = 1 := by
      calc (0 : ZMod p) = ev g * ev (↑(u_g⁻¹) : CubicInt) := by rw [hev_g, zero_mul]
        _ = ev (g * (↑(u_g⁻¹) : CubicInt)) := (hev_mul g (↑(u_g⁻¹) : CubicInt)).symm
        _ = ev 1 := by rw [hggi]
        _ = 1 := hev1
    exact zero_ne_one h01
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [hg0] at hgp
    have hp0 : CubicInt.ofInt (p : ℤ) = 0 := zero_dvd_iff.mp hgp
    have : (p : ℤ) = 0 := congrArg CubicInt.a hp0
    exact hp.ne_zero (by omega)
  obtain ⟨π₀, hπ₀_irr, hπ₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hg_not_unit hg_ne
  set π := canonRep π₀
  have hπ₀_ne : π₀ ≠ 0 := hπ₀_irr.ne_zero
  have hπ_irr : Irreducible π := (canonRep_associated hπ₀_ne).irreducible_iff.mpr hπ₀_irr
  have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
  have hπ_p : π ∣ CubicInt.ofInt (p : ℤ) :=
    dvd_trans ((canonRep_associated hπ₀_ne).dvd_iff_dvd_left.mpr hπ₀_dvd) hgp
  have hπ_z : π ∣ z :=
    dvd_trans ((canonRep_associated hπ₀_ne).dvd_iff_dvd_left.mpr hπ₀_dvd) hgz
  have hchar := dvd_iff_and_norm_eq_of_dvd_ofInt_and_theta_sub hp hπ_irr hπ_p hπ_z
  refine ⟨π, Finset.mem_filter.mpr ⟨(mem_canonPrimesOver_iff hp).mpr
    ⟨⟨canonRep_inFundDomain hπ₀_ne, hπ_prime⟩, by rwa [natCast_eq_ofInt]⟩, hchar.2⟩, ?_⟩
  rwa [← hz_eq]

/-- Conversely, every degree-1 canonical prime pi dividing p divides theta + r for a unique root r
    of r^3 + 2 = 0 in ZMod p. -/
lemma exists_unique_root_of_deg1Prime {p : ℕ} (hp : p.Prime) {π : CubicInt}
    (hπ : π ∈ deg1PrimesOver p) :
    ∃! r : ZMod p, r ^ 3 + 2 = 0 ∧ π ∣ CubicInt.theta + CubicInt.ofInt (r.val : ℤ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hmem := Finset.mem_filter.mp hπ
  have ⟨hcp, hπp⟩ := (mem_canonPrimesOver_iff hp).mp hmem.1
  have hnorm : π.norm.natAbs = p := hmem.2
  have hπ_irr : Irreducible π := UniqueFactorizationMonoid.irreducible_iff_prime.mpr hcp.2
  -- Show there exists k in [0, p-1] such that pi | theta + k.
  -- Consider the p + 1 elements 0, 1, ..., p of Z[cbrt 2] modulo pi? Even simpler:
  -- N(theta + k) = k^3 + 2. No, we want pi | theta + k directly!
  -- By Pigeonhole on the p + 1 elements {theta + 0, ..., theta + p}? Wait: we can use
  -- Euclidean division? No, quotient by (pi) has size N(pi) = p!
  -- Even simpler: look at the p elements {0, 1, ..., p-1} mod pi:
  -- None of their differences (1 <= i - j < p) is divisible by pi (since if pi | m with 1 <= m < p,
  -- then gcd(m, p) = 1 implies pi | 1!).
  -- And what about theta? Look at the 3x3 matrix mulMat π (det = +-p):
  -- For any z, pi | z iff exists w, mulMat π * w = z.
  -- Even simpler: in EuclideanDomain, π | p means p = π * q with N(q) = p^2.
  -- Consider all r in {0, ..., p-1}: N(theta + r) = r^3 + 2.
  -- Wait: if pi does NOT divide theta + r for any r in {0, ..., p-1}, we get a contradiction
  -- from the fact that for each j in {0, ..., p-1}, the map (a, b, c) -> ...
  -- Actually, direct linear algebra on π!
  -- Write π = a + b*theta + c*theta^2. Since N(π) = +-p, the adjugate cofactor of π is:
  --   π* = (a^2 - 2bc) + (2c^2 - ab)*theta + (b^2 - ac)*theta^2
  -- satisfying π * π* = N(π) = +-p!
  set πstar : CubicInt :=
    ⟨π.a ^ 2 - 2 * π.b * π.c, 2 * π.c ^ 2 - π.a * π.b, π.b ^ 2 - π.a * π.c⟩
  have hprod_star : π * πstar = CubicInt.ofInt π.norm := by
    exact CubicInt.ext
      (by simp [πstar, CubicInt.mul_a, CubicInt.ofInt, CubicInt.norm]; ring)
      (by simp [πstar, CubicInt.mul_b, CubicInt.ofInt]; ring)
      (by simp [πstar, CubicInt.mul_c, CubicInt.ofInt]; ring)
  -- Check that πstar is not divisible by p (otherwise p^2 | N(π* ) = N(π)^2 = p^2... wait:
  -- if p | πstar then π * (πstar / p) = +-1, so π is a unit, contradiction!).
  have hstar_not_p : ¬ ((p : ℤ) ∣ πstar.a ∧ (p : ℤ) ∣ πstar.b ∧ (p : ℤ) ∣ πstar.c) := by
    rintro ⟨⟨ka, hka⟩, ⟨kb, hkb⟩, ⟨kc, hkc⟩⟩
    have hps : πstar = CubicInt.ofInt (p : ℤ) * ⟨ka, kb, kc⟩ :=
      CubicInt.ext (by simp [CubicInt.ofInt, CubicInt.mul_a, hka])
        (by simp [CubicInt.ofInt, CubicInt.mul_b, hkb])
        (by simp [CubicInt.ofInt, CubicInt.mul_c, hkc])
    have h1 : CubicInt.ofInt (p : ℤ) * (π * ⟨ka, kb, kc⟩) = CubicInt.ofInt π.norm := by
      rw [← hprod_star, hps]; ring
    have habs : π.norm = (p : ℤ) ∨ π.norm = -(p : ℤ) := by
      have := Int.natAbs_eq π.norm; omega
    have hunit : IsUnit π := by
      rcases habs with hpos | hneg
      · rw [hpos] at h1
        have hp_ne : CubicInt.ofInt (p : ℤ) ≠ 0 := by
          intro h; have := congrArg CubicInt.a h; simp [CubicInt.ofInt] at this; exact hp.ne_zero this
        have h2 : π * ⟨ka, kb, kc⟩ = 1 := mul_left_cancel₀ hp_ne (by simpa using h1)
        exact isUnit_of_dvd_one ⟨⟨ka, kb, kc⟩, h2.symm⟩
      · rw [hneg] at h1
        have hp_ne : CubicInt.ofInt (p : ℤ) ≠ 0 := by
          intro h; have := congrArg CubicInt.a h; simp [CubicInt.ofInt] at this; exact hp.ne_zero this
        have h1' : CubicInt.ofInt (p : ℤ) * (π * (-⟨ka, kb, kc⟩)) = CubicInt.ofInt (p : ℤ) * 1 := by
          have : CubicInt.ofInt (-(p : ℤ)) = -(CubicInt.ofInt (p : ℤ)) :=
            CubicInt.ext (by simp [CubicInt.ofInt]) (by simp [CubicInt.ofInt]) (by simp [CubicInt.ofInt])
          rw [this] at h1
          linear_combination -h1
        have h2 : π * (-⟨ka, kb, kc⟩) = 1 := mul_left_cancel₀ hp_ne h1'
        exact isUnit_of_dvd_one ⟨-⟨ka, kb, kc⟩, h2.symm⟩
    exact hcp.2.not_isUnit hunit
  -- For any z, π | z iff p | (z * πstar) in CubicInt (i.e. p divides all 3 coordinates of z * πstar)!
  have hdvd_iff_star : ∀ z : CubicInt, π ∣ z ↔
      (p : ℤ) ∣ (z * πstar).a ∧ (p : ℤ) ∣ (z * πstar).b ∧ (p : ℤ) ∣ (z * πstar).c := by
    intro z
    have habs : π.norm = (p : ℤ) ∨ π.norm = -(p : ℤ) := by
      have := Int.natAbs_eq π.norm; omega
    constructor
    · rintro ⟨w, rfl⟩
      have h1 : π * w * πstar = CubicInt.ofInt π.norm * w := by
        calc π * w * πstar = (π * πstar) * w := by ring
          _ = CubicInt.ofInt π.norm * w := by rw [hprod_star]
      rw [h1]
      rcases habs with hpos | hneg
      · rw [hpos]
        exact ⟨⟨w.a, by simp [CubicInt.ofInt, CubicInt.mul_a]⟩,
               ⟨w.b, by simp [CubicInt.ofInt, CubicInt.mul_b]⟩,
               ⟨w.c, by simp [CubicInt.ofInt, CubicInt.mul_c]⟩⟩
      · rw [hneg]
        exact ⟨⟨-w.a, by simp [CubicInt.ofInt, CubicInt.mul_a]⟩,
               ⟨-w.b, by simp [CubicInt.ofInt, CubicInt.mul_b]⟩,
               ⟨-w.c, by simp [CubicInt.ofInt, CubicInt.mul_c]⟩⟩
    · rintro ⟨⟨wa, hwa⟩, ⟨wb, hwb⟩, ⟨wc, hwc⟩⟩
      set w : CubicInt := ⟨wa, wb, wc⟩
      have h1 : z * πstar = CubicInt.ofInt (p : ℤ) * w :=
        CubicInt.ext (by simp [CubicInt.ofInt, CubicInt.mul_a, w, hwa])
          (by simp [CubicInt.ofInt, CubicInt.mul_b, w, hwb])
          (by simp [CubicInt.ofInt, CubicInt.mul_c, w, hwc])
      have hstar_ne : πstar ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hprod_star
        have hpn0 : π.norm = 0 := (congrArg CubicInt.a hprod_star).symm
        rw [hpn0, Int.natAbs_zero] at hnorm
        exact hp.ne_zero hnorm.symm
      rcases habs with hpos | hneg
      · have h2 : z * πstar = (π * w) * πstar := by
          calc z * πstar = CubicInt.ofInt π.norm * w := by rw [hpos]; exact h1
            _ = (π * πstar) * w := by rw [hprod_star]
            _ = (π * w) * πstar := by ring
        exact ⟨w, mul_right_cancel₀ hstar_ne h2⟩
      · have h2 : z * πstar = (π * (-w)) * πstar := by
          have : CubicInt.ofInt (p : ℤ) * w = CubicInt.ofInt π.norm * (-w) := by
            rw [hneg]
            exact CubicInt.ext (by simp [CubicInt.ofInt, CubicInt.mul_a])
              (by simp [CubicInt.ofInt, CubicInt.mul_b]) (by simp [CubicInt.ofInt, CubicInt.mul_c])
          calc z * πstar = CubicInt.ofInt π.norm * (-w) := h1.trans this
            _ = (π * πstar) * (-w) := by rw [hprod_star]
            _ = (π * (-w)) * πstar := by ring
        exact ⟨-w, mul_right_cancel₀ hstar_ne h2⟩
  -- Since (πstar.a, πstar.b, πstar.c) != (0, 0, 0) mod p, pick t in ZMod p from the ratio!
  -- Wait: π * πstar = +-p implies in ZMod p, (π * πstar) = 0, and what about (theta + r) * πstar?
  -- (theta + r) * πstar = (2*πstar.c + r*πstar.a) + (πstar.a + r*πstar.b)*theta + (πstar.b + r*πstar.c)*theta^2!
  -- Notice that πstar * πstar? Even better: in ZMod p, πstar is an eigenvector of multiplication by theta!
  -- Wait: let's check! Since π | p and N(π) = p, the rank of mulMat(πstar) mod p is 1!
  -- Specifically, πstar.a * πstar.c - πstar.b^2 ≡ 0 (mod p)?
  -- Let's check: πstar.b^2 - πstar.a * πstar.c = (2c^2 - ab)^2 - (a^2 - 2bc)(b^2 - ac)
  --   = 4c^4 - 4abc^2 + a^2 b^2 - a^2 b^2 + a^3 c + 2b^3 c - 2abc^2
  --   = c * (a^3 + 2b^3 + 4c^3 - 6abc) = c * N(π) ≡ 0 (mod p)!!
  -- AND πstar.a^2 - 2*πstar.b*πstar.c = a * N(π) ≡ 0 (mod p)!!
  -- AND 2*πstar.c^2 - πstar.a*πstar.b = b * N(π) ≡ 0 (mod p)!!
  have : Fact p.Prime := ⟨hp⟩
  set A : ZMod p := (πstar.a : ZMod p)
  set B : ZMod p := (πstar.b : ZMod p)
  set C : ZMod p := (πstar.c : ZMod p)
  have hN0 : (π.norm : ZMod p) = 0 := by
    have hdvd : (p : ℤ) ∣ π.norm := Int.natCast_dvd.mpr (by rw [hnorm])
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  have hrel1 : A ^ 2 - 2 * B * C = 0 := by
    have hid : πstar.a ^ 2 - 2 * πstar.b * πstar.c = π.a * π.norm := by
      unfold πstar CubicInt.norm; ring
    have h1 := congrArg (fun x : ℤ => (x : ZMod p)) hid
    push_cast at h1; rw [hN0, mul_zero] at h1; exact h1
  have hrel2 : 2 * C ^ 2 - A * B = 0 := by
    have hid : 2 * πstar.c ^ 2 - πstar.a * πstar.b = π.b * π.norm := by
      unfold πstar CubicInt.norm; ring
    have h1 := congrArg (fun x : ℤ => (x : ZMod p)) hid
    push_cast at h1; rw [hN0, mul_zero] at h1; exact h1
  have hrel3 : B ^ 2 - A * C = 0 := by
    have hid : πstar.b ^ 2 - πstar.a * πstar.c = π.c * π.norm := by
      unfold πstar CubicInt.norm; ring
    have h1 := congrArg (fun x : ℤ => (x : ZMod p)) hid
    push_cast at h1; rw [hN0, mul_zero] at h1; exact h1
  have hABC_ne : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hstar_not_p
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hall.1,
           (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hall.2.1,
           (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hall.2.2⟩
  -- Pick r such that (2C + rA, A + rB, B + rC) = (0, 0, 0) in ZMod p!
  have hex_r : ∃ r : ZMod p, 2 * C + r * A = 0 ∧ A + r * B = 0 ∧ B + r * C = 0 := by
    by_cases hC : C ≠ 0
    · refine ⟨-B * C⁻¹, ?_, ?_, ?_⟩
      · have h1 : (2 * C + -B * C⁻¹ * A) * C = 2 * C ^ 2 - A * B := by
          field_simp [hC]; ring
        rw [hrel2] at h1
        exact (mul_eq_zero.mp h1).resolve_right hC
      · have h1 : (A + -B * C⁻¹ * B) * C = -(B ^ 2 - A * C) := by
          field_simp [hC]; ring
        rw [hrel3, neg_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_right hC
      · field_simp [hC]; ring
    · push Not at hC
      rw [hC, mul_zero, sub_zero] at hrel1 hrel3
      have hA : A = 0 := sq_eq_zero_iff.mp hrel1
      have hB : B = 0 := sq_eq_zero_iff.mp hrel3
      rcases hABC_ne with h1 | h2 | h3
      · exact absurd hA h1
      · exact absurd hB h2
      · exact absurd hC h3
  obtain ⟨r, hr1, hr2, hr3⟩ := hex_r
  have hpi_dvd_r : π ∣ CubicInt.theta + CubicInt.ofInt (r.val : ℤ) := by
    rw [hdvd_iff_star]
    have hm : (CubicInt.theta + CubicInt.ofInt (r.val : ℤ)) * πstar =
        ⟨2 * πstar.c + (r.val : ℤ) * πstar.a,
         πstar.a + (r.val : ℤ) * πstar.b,
         πstar.b + (r.val : ℤ) * πstar.c⟩ := by
      exact CubicInt.ext
        (by simp [CubicInt.theta, CubicInt.ofInt, CubicInt.mul_a]; ring)
        (by simp [CubicInt.theta, CubicInt.ofInt, CubicInt.mul_b]; ring)
        (by simp [CubicInt.theta, CubicInt.ofInt, CubicInt.mul_c]; ring)
    rw [hm]
    refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_,
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_,
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_⟩
    · push_cast; simpa [ZMod.natCast_zmod_val] using hr1
    · push_cast; simpa [ZMod.natCast_zmod_val] using hr2
    · push_cast; simpa [ZMod.natCast_zmod_val] using hr3
  have hr_root : r ^ 3 + 2 = 0 := by
    have hndvd : π.norm.natAbs ∣ (CubicInt.theta + CubicInt.ofInt (r.val : ℤ)).norm.natAbs := by
      rcases hpi_dvd_r with ⟨q, hq⟩
      exact ⟨q.norm.natAbs, by rw [hq, CubicInt.norm_mul, Int.natAbs_mul]⟩
    rw [hnorm] at hndvd
    have hzn : (CubicInt.theta + CubicInt.ofInt (r.val : ℤ)).norm = (r.val : ℤ) ^ 3 + 2 := by
      change (0 + (r.val : ℤ)) ^ 3 + 2 * (1 + 0) ^ 3 + 4 * (0 + 0) ^ 3 -
          6 * (0 + (r.val : ℤ)) * (1 + 0) * (0 + 0) = (r.val : ℤ) ^ 3 + 2
      ring
    have hdvd_z : (p : ℤ) ∣ (r.val : ℤ) ^ 3 + 2 := by
      rw [← hzn]
      have h1 : ((p : ℕ) : ℤ) ∣ (((CubicInt.theta + CubicInt.ofInt (r.val : ℤ)).norm.natAbs : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr hndvd
      exact h1.trans (Int.natAbs_dvd.mpr dvd_rfl)
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_z
    push_cast at h0
    simpa [ZMod.natCast_zmod_val] using h0
  refine ⟨r, ⟨hr_root, hpi_dvd_r⟩, ?_⟩
  rintro r' ⟨_, hpi_r'⟩
  have hsub : π ∣ CubicInt.ofInt ((r.val : ℤ) - (r'.val : ℤ)) := by
    have heq : CubicInt.ofInt ((r.val : ℤ) - (r'.val : ℤ)) =
        (CubicInt.theta + CubicInt.ofInt (r.val : ℤ)) -
        (CubicInt.theta + CubicInt.ofInt (r'.val : ℤ)) :=
      CubicInt.ext (by simp [CubicInt.theta, CubicInt.ofInt])
        (by simp [CubicInt.theta, CubicInt.ofInt]) (by simp [CubicInt.theta, CubicInt.ofInt])
    rw [heq]; exact dvd_sub hpi_dvd_r hpi_r'
  have hchar := dvd_iff_and_norm_eq_of_dvd_ofInt_and_theta_sub hp hπ_irr
    (by rwa [← natCast_eq_ofInt]) (by
      have heq : CubicInt.theta - CubicInt.ofInt (-(r.val : ℤ)) =
          CubicInt.theta + CubicInt.ofInt (r.val : ℤ) :=
        CubicInt.ext (by simp [CubicInt.theta, CubicInt.ofInt])
          (by simp [CubicInt.theta, CubicInt.ofInt]) (by simp [CubicInt.theta, CubicInt.ofInt])
      rwa [heq])
  have hp_dvd_diff : (p : ℤ) ∣ ((r.val : ℤ) - (r'.val : ℤ)) := by
    have h1 := (hchar.1 (CubicInt.ofInt ((r.val : ℤ) - (r'.val : ℤ)))).mp hsub
    simpa [CubicInt.ofInt] using h1
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd_diff
  push_cast at h0
  simp only [ZMod.natCast_zmod_val] at h0
  exact (sub_eq_zero.mp h0).symm

/-- Exact count of degree-1 canonical primes dividing p equals cubicRootCount p. -/
theorem card_deg1PrimesOver_eq_cubicRootCount {p : ℕ} (hp : p.Prime) :
    (deg1PrimesOver p).card = cubicRootCount p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [cubicRootCount_eq_card]
  let roots : Finset (ZMod p) := Finset.univ.filter (fun r : ZMod p => r ^ 3 + 2 = 0)
  have hcard_roots : roots.card = (Finset.univ.filter (fun x : ZMod p => x ^ 3 = 2)).card := by
    refine Finset.card_bij (fun r _ => -r) ?_ ?_ ?_
    · intro r hr
      have hr0 : r ^ 3 + 2 = 0 := (Finset.mem_filter.mp hr).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      linear_combination -hr0
    · intro r₁ _ r₂ _ h
      exact neg_injective h
    · intro x hx
      have hx2 : x ^ 3 = 2 := (Finset.mem_filter.mp hx).2
      refine ⟨-x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, neg_neg x⟩
      linear_combination -hx2
  rw [← hcard_roots]
  refine Finset.card_bij (fun π hπ => (exists_unique_root_of_deg1Prime hp hπ).choose) ?_ ?_ ?_
  · intro π hπ
    have hspec := (exists_unique_root_of_deg1Prime hp hπ).choose_spec.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.1⟩
  · intro π₁ hπ₁ π₂ hπ₂ heq
    set r := (exists_unique_root_of_deg1Prime hp hπ₁).choose
    have h1 := (exists_unique_root_of_deg1Prime hp hπ₁).choose_spec.1.2
    have h2 : π₂ ∣ CubicInt.theta + CubicInt.ofInt (r.val : ℤ) := by
      rw [heq]; exact (exists_unique_root_of_deg1Prime hp hπ₂).choose_spec.1.2
    have hmem1 := (mem_canonPrimesOver_iff hp).mp (Finset.mem_filter.mp hπ₁).1
    have hmem2 := (mem_canonPrimesOver_iff hp).mp (Finset.mem_filter.mp hπ₂).1
    have hteq : CubicInt.theta - CubicInt.ofInt (-(r.val : ℤ)) =
        CubicInt.theta + CubicInt.ofInt (r.val : ℤ) :=
      CubicInt.ext (by simp [CubicInt.theta, CubicInt.ofInt])
        (by simp [CubicInt.theta, CubicInt.ofInt]) (by simp [CubicInt.theta, CubicInt.ofInt])
    have hchar1 := dvd_iff_and_norm_eq_of_dvd_ofInt_and_theta_sub hp
      (UniqueFactorizationMonoid.irreducible_iff_prime.mpr hmem1.1.2)
      (natCast_eq_ofInt p ▸ hmem1.2) (hteq.symm ▸ h1)
    have hchar2 := dvd_iff_and_norm_eq_of_dvd_ofInt_and_theta_sub hp
      (UniqueFactorizationMonoid.irreducible_iff_prime.mpr hmem2.1.2)
      (natCast_eq_ofInt p ▸ hmem2.2) (hteq.symm ▸ h2)
    have hd12 : π₁ ∣ π₂ := (hchar1.1 π₂).mpr ((hchar2.1 π₂).mp dvd_rfl)
    have hd21 : π₂ ∣ π₁ := (hchar2.1 π₁).mpr ((hchar1.1 π₁).mp dvd_rfl)
    have hassoc : Associated π₁ π₂ := associated_of_dvd_dvd hd12 hd21
    have hc := canonRep_eq_of_associated hassoc
    rwa [canonRep_eq_self_of_inFundDomain hmem1.1.1,
         canonRep_eq_self_of_inFundDomain hmem2.1.1] at hc
  · intro r hr
    have hr0 : r ^ 3 + 2 = 0 := (Finset.mem_filter.mp hr).2
    obtain ⟨π, hπ, hdvd⟩ := exists_deg1Prime_of_root hp r hr0
    refine ⟨π, hπ, ?_⟩
    exact ((exists_unique_root_of_deg1Prime hp hπ).choose_spec.2 r ⟨hr0, hdvd⟩).symm

/-! ## Section 4: Exact Local Euler Factor Identity for Every Prime p -/

/-- Exact local Euler factor identity at every rational prime p and every sigma > 0:
      prod_{pi in canonPrimesOver p} (1 - N(pi)^(-sigma)) =
        (1 - p^(-sigma)) * Lchi3InvEulerFactor p sigma. -/
theorem prod_canonPrimesOver_euler_eq {p : ℕ} (hp : p.Prime) {σ : ℝ} (_hσ : 0 < σ) :
    ∏ π ∈ canonPrimesOver p, (1 - (π.norm.natAbs : ℝ) ^ (-σ)) =
      (1 - (p : ℝ) ^ (-σ)) * Lchi3InvEulerFactor p σ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpow2 : ((p ^ 2 : ℕ) : ℝ) ^ (-σ) = ((p : ℝ) ^ (-σ)) ^ 2 := by
    push_cast; rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_natCast ((p : ℝ) ^ (-σ)) 2, ← Real.rpow_mul hp_pos.le]; congr 1; ring
  have hpow3 : ((p ^ 3 : ℕ) : ℝ) ^ (-σ) = ((p : ℝ) ^ (-σ)) ^ 3 := by
    push_cast; rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_natCast ((p : ℝ) ^ (-σ)) 3, ← Real.rpow_mul hp_pos.le]; congr 1; ring
  by_cases hp2 : p = 2
  · subst hp2
    rw [canonPrimesOver_two.1, Finset.prod_singleton, canonPrimesOver_two.2]
    unfold Lchi3InvEulerFactor
    have hnot5 : ¬ (5 ≤ 2) := by omega
    simp [hnot5]
  · by_cases hp3 : p = 3
    · subst hp3
      rw [canonPrimesOver_three.1, Finset.prod_singleton, canonPrimesOver_three.2]
      unfold Lchi3InvEulerFactor
      have hnot5 : ¬ (5 ≤ 3) := by omega
      simp [hnot5]
    · have hp5 : 5 ≤ p := by
        have := hp.two_le; have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
        omega
      have hprod_n := prod_norm_canonPrimesOver_eq_cube hp hp5
      have hdeg1 := card_deg1PrimesOver_eq_cubicRootCount hp
      -- Partition canonPrimesOver p into deg1PrimesOver p and the rest (norm p^2 or p^3).
      set S1 := deg1PrimesOver p
      set S2 := (canonPrimesOver p).filter (fun π => π.norm.natAbs = p ^ 2)
      set S3 := (canonPrimesOver p).filter (fun π => π.norm.natAbs = p ^ 3)
      have hdisj12 : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro π h1 h2
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        have : p < p ^ 2 := by nlinarith [hp.two_le]
        omega
      have hdisj13 : Disjoint S1 S3 := by
        rw [Finset.disjoint_left]; intro π h1 h3
        have e1 := (Finset.mem_filter.mp h1).2
        have e3 := (Finset.mem_filter.mp h3).2
        have hp3_lt : p < p ^ 3 := by
          calc p = p * 1 := (mul_one p).symm
            _ < p * p ^ 2 := Nat.mul_lt_mul_of_pos_left (by nlinarith [hp.two_le]) hp.pos
            _ = p ^ 3 := by ring
        omega
      have hdisj23 : Disjoint S2 S3 := by
        rw [Finset.disjoint_left]; intro π h2 h3
        have e2 := (Finset.mem_filter.mp h2).2
        have e3 := (Finset.mem_filter.mp h3).2
        have hp2_lt : p ^ 2 < p ^ 3 := by
          calc p ^ 2 = p ^ 2 * 1 := (mul_one _).symm
            _ < p ^ 2 * p := Nat.mul_lt_mul_of_pos_left hp.one_lt (pow_pos hp.pos 2)
            _ = p ^ 3 := by ring
        omega
      have hunion : canonPrimesOver p = S1 ∪ S2 ∪ S3 := by
        ext π; simp only [S1, S2, S3, deg1PrimesOver, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro h
          rcases norm_natAbs_eq_pow_of_mem_canonPrimesOver hp h with h1 | h2 | h3
          · exact Or.inl (Or.inl ⟨h, h1⟩)
          · exact Or.inl (Or.inr ⟨h, h2⟩)
          · exact Or.inr ⟨h, h3⟩
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      have hdeg_sum : S1.card + 2 * S2.card + 3 * S3.card = 3 := by
        have hp_pow : p ^ (S1.card + 2 * S2.card + 3 * S3.card) = p ^ 3 := by
          rw [← hprod_n, hunion, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
            Finset.prod_union hdisj12]
          have h1 : ∏ π ∈ S1, π.norm.natAbs = p ^ S1.card := by
            have hf : ∀ π ∈ S1, π.norm.natAbs = p := fun π h => (Finset.mem_filter.mp h).2
            rw [Finset.prod_congr rfl hf, Finset.prod_const]
          have h2 : ∏ π ∈ S2, π.norm.natAbs = p ^ (2 * S2.card) := by
            have hf : ∀ π ∈ S2, π.norm.natAbs = p ^ 2 := fun π h => (Finset.mem_filter.mp h).2
            rw [Finset.prod_congr rfl hf, Finset.prod_const, ← pow_mul]
          have h3 : ∏ π ∈ S3, π.norm.natAbs = p ^ (3 * S3.card) := by
            have hf : ∀ π ∈ S3, π.norm.natAbs = p ^ 3 := fun π h => (Finset.mem_filter.mp h).2
            rw [Finset.prod_congr rfl hf, Finset.prod_const, ← pow_mul]
          rw [h1, h2, h3, ← pow_add, ← pow_add]
        exact Nat.pow_right_injective hp.two_le hp_pow
      have hprod_split :
          ∏ π ∈ canonPrimesOver p, (1 - (π.norm.natAbs : ℝ) ^ (-σ)) =
            (1 - (p : ℝ) ^ (-σ)) ^ S1.card *
            (1 - ((p : ℝ) ^ (-σ)) ^ 2) ^ S2.card *
            (1 - ((p : ℝ) ^ (-σ)) ^ 3) ^ S3.card := by
        rw [hunion, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
          Finset.prod_union hdisj12]
        have h1 : ∏ π ∈ S1, (1 - (π.norm.natAbs : ℝ) ^ (-σ)) = (1 - (p : ℝ) ^ (-σ)) ^ S1.card := by
          rw [Finset.prod_congr rfl (fun π h => by rw [(Finset.mem_filter.mp h).2]), Finset.prod_const]
        have h2 : ∏ π ∈ S2, (1 - (π.norm.natAbs : ℝ) ^ (-σ)) = (1 - ((p : ℝ) ^ (-σ)) ^ 2) ^ S2.card := by
          rw [Finset.prod_congr rfl (fun π h => by rw [(Finset.mem_filter.mp h).2, hpow2]), Finset.prod_const]
        have h3 : ∏ π ∈ S3, (1 - (π.norm.natAbs : ℝ) ^ (-σ)) = (1 - ((p : ℝ) ^ (-σ)) ^ 3) ^ S3.card := by
          rw [Finset.prod_congr rfl (fun π h => by rw [(Finset.mem_filter.mp h).2, hpow3]), Finset.prod_const]
        rw [h1, h2, h3]
      rw [hprod_split]
      -- Now match with Lchi3InvEulerFactor p σ using aReal p = cubicRootCount p - 1!
      have hchi := cubicRootCount_eq_one_add_chi3NormCoeff hp hp5
      have haReal_eq : aReal p = (cubicRootCount p : ℝ) - 1 := by
        have hre := congrArg Complex.re hchi
        simp only [Complex.natCast_re, Complex.add_re, Complex.one_re] at hre
        unfold aReal; linarith
      unfold Lchi3InvEulerFactor
      have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by
        have h0 : p % 3 ≠ 0 := fun h => by
          have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
          exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
        omega
      have hp_inv : (p : ℝ) ^ (-σ) = 1 / (p : ℝ) ^ σ := by
        rw [Real.rpow_neg hp_pos.le, one_div]
      have hp_inv2 : ((p : ℝ) ^ (-σ)) ^ 2 = 1 / (p : ℝ) ^ (2 * σ) := by
        rw [hp_inv, one_div_pow, ← Real.rpow_natCast ((p : ℝ) ^ σ) 2,
          ← Real.rpow_mul hp_pos.le]
        congr 2; push_cast; ring
      rcases hmod3 with hmod1 | hmod2
      · have hnot2 : p % 3 ≠ 2 := by omega
        simp only [hp, hp5, hnot2, and_self, ↓reduceIte]
        have hc3_or_0 : cubicRootCount p = 3 ∨ cubicRootCount p = 0 := by
          rcases (aReal_and_bNat_of_mod_three_eq_one hp hmod1).2 with hlin | hper
          · have ha2 : aReal p = 2 := by
              have h1 := hlin 1; simp only [pow_one] at h1; norm_num at h1; exact h1
            left; have : (cubicRootCount p : ℝ) = 3 := by linarith
            exact_mod_cast this
          · have ham1 : aReal p = -1 := by simpa [pow_one] using hper 1
            right; have : (cubicRootCount p : ℝ) = 0 := by linarith
            exact_mod_cast this
        rcases hc3_or_0 with hc3 | hc0
        · have hs1 : S1.card = 3 := by rw [hdeg1, hc3]
          have hs2 : S2.card = 0 := by omega
          have hs3 : S3.card = 0 := by omega
          have ha2 : aReal p = 2 := by rw [haReal_eq, hc3]; norm_num
          rw [hs1, hs2, hs3, ha2, ← hp_inv2, hp_inv]
          ring
        · have hs1 : S1.card = 0 := by rw [hdeg1, hc0]
          have hs2 : S2.card = 0 := by omega
          have hs3 : S3.card = 1 := by omega
          have ham1 : aReal p = -1 := by rw [haReal_eq, hc0]; norm_num
          rw [hs1, hs2, hs3, ham1, ← hp_inv2, hp_inv]
          ring
      · simp only [hp, hp5, hmod2, and_self, ↓reduceIte]
        have hc1 : cubicRootCount p = 1 := cubicRootCount_eq_one_of_mod_three_eq_two hp hmod2
        have hs1 : S1.card = 1 := by rw [hdeg1, hc1]
        have hs2 : S2.card = 1 := by omega
        have hs3 : S3.card = 0 := by omega
        rw [hs1, hs2, hs3, ← hp_inv2]
        ring

/-! ## Section 5: Dedekind Zeta Factorization and Class Number Formula gamma0 = L(1, chi_3) -/

/-- For every real sigma > 1, dedekindZetaCubic sigma = riemannZeta sigma * Lchi3Real sigma. -/
theorem dedekindZetaCubic_eq_riemannZeta_mul_Lchi3Real {σ : ℝ} (hσ : 1 < σ) :
    dedekindZetaCubic (σ : ℂ) = riemannZeta (σ : ℂ) * (Lchi3Real σ : ℂ) := by
  have hσ_pos : 0 < σ := by linarith
  have hσ_re : 1 < (σ : ℂ).re := by simpa using hσ
  -- Step 1: Finite Euler product over S(Y) = biUnion_{p in primeSet Y} canonPrimesOver p.
  let SY : ℕ → Finset CubicInt := fun Y => (primeSet Y).biUnion canonPrimesOver
  have hdisj : ∀ Y : ℕ, Set.PairwiseDisjoint (primeSet Y : Set ℕ) canonPrimesOver := by
    intro Y p₁ hp₁ p₂ hp₂ hne
    change Disjoint (canonPrimesOver p₁) (canonPrimesOver p₂)
    rw [Finset.disjoint_left]
    intro π h1 h2
    have hprime1 := (Finset.mem_filter.mp hp₁).2
    have hprime2 := (Finset.mem_filter.mp hp₂).2
    have hcp := (mem_canonPrimesOver_iff hprime1).mp h1 |>.1
    obtain ⟨q, _, huniq⟩ := mem_canonPrimesOver_unique hcp
    exact hne ((huniq p₁ ⟨hprime1, h1⟩).trans (huniq p₂ ⟨hprime2, h2⟩).symm)
  -- Express heckeFiniteEulerProd 0 0 σ (SY Y) as product over p in primeSet Y.
  have hprod_SY : ∀ Y : ℕ,
      heckeFiniteEulerProd 0 0 (σ : ℂ) (SY Y) =
        ((∏ p ∈ primeSet Y, (1 - (p : ℝ) ^ (-σ))⁻¹ : ℝ) : ℂ) *
        ((∏ p ∈ primeSet Y, Lchi3InvEulerFactor p σ : ℝ) : ℂ)⁻¹ := by
    intro Y
    unfold heckeFiniteEulerProd heckeEulerFactor
    rw [Finset.prod_biUnion (hdisj Y)]
    have hinv_prod : ∀ p ∈ primeSet Y,
        ∏ π ∈ canonPrimesOver p, (1 - grossenchar 0 0 π * (π.norm.natAbs : ℂ) ^ (-(σ : ℂ)))⁻¹ =
        (((1 - (p : ℝ) ^ (-σ))⁻¹ * (Lchi3InvEulerFactor p σ)⁻¹ : ℝ) : ℂ) := by
      intro p hp_mem
      have hp := (Finset.mem_filter.mp hp_mem).2
      have hreal : ∀ π ∈ canonPrimesOver p,
          (1 - grossenchar 0 0 π * (π.norm.natAbs : ℂ) ^ (-(σ : ℂ)))⁻¹ =
          (((1 - (π.norm.natAbs : ℝ) ^ (-σ))⁻¹ : ℝ) : ℂ) := by
        intro π hπ
        have hcp := (mem_canonPrimesOver_iff hp).mp hπ |>.1
        have hne : π ≠ 0 := hcp.2.ne_zero
        have hnpos : (0 : ℝ) < (π.norm.natAbs : ℝ) := by
          exact_mod_cast (lt_trans zero_lt_one (norm_natAbs_gt_one_of_isCanonPrime hcp))
        rw [grossenchar_trivial π, ite_eq_right hne, one_mul,
          ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
          ← Complex.ofReal_cpow hnpos.le]
        simp only [Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one]
      rw [Finset.prod_congr rfl hreal, ← Complex.ofReal_prod, Finset.prod_inv_distrib,
        prod_canonPrimesOver_euler_eq hp hσ_pos, mul_inv]
    rw [Finset.prod_congr rfl hinv_prod, ← Complex.ofReal_prod, Finset.prod_mul_distrib,
      Complex.ofReal_mul]
    congr 1
    rw [Finset.prod_inv_distrib, Complex.ofReal_inv]
  -- Step 2: Squeeze heckeFiniteEulerProd 0 0 σ (SY Y) between canonPrimesLe Y and canonPrimesLe (Y^3).
  have hsub1 : ∀ Y : ℕ, canonPrimesLe Y ⊆ SY Y := by
    intro Y π hπ
    have ⟨hcp, hle⟩ := mem_canonPrimesLe.mp hπ
    obtain ⟨p, ⟨hp, hmem⟩, _⟩ := mem_canonPrimesOver_unique hcp
    refine Finset.mem_biUnion.mpr ⟨p, ?_, hmem⟩
    have hple : p ≤ Y := by
      rcases norm_natAbs_eq_pow_of_mem_canonPrimesOver hp hmem with h1 | h2 | h3
      · omega
      · have : p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p; omega
      · have : p ≤ p ^ 3 := Nat.le_self_pow (by norm_num) p; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hple⟩, hp⟩
  have hsub2 : ∀ Y : ℕ, SY Y ⊆ canonPrimesLe (Y ^ 3) := by
    intro Y π hπ
    rcases Finset.mem_biUnion.mp hπ with ⟨p, hp_mem, hmem⟩
    have hp := (Finset.mem_filter.mp hp_mem).2
    have hple : p ≤ Y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).2
    have hcp := (mem_canonPrimesOver_iff hp).mp hmem |>.1
    rw [mem_canonPrimesLe]
    refine ⟨hcp, ?_⟩
    have hle3 : π.norm.natAbs ≤ p ^ 3 :=
      Nat.le_of_dvd (pow_pos hp.pos 3) (norm_natAbs_dvd_cube_of_mem_canonPrimesOver hp hmem)
    exact le_trans hle3 (Nat.pow_le_pow_left hple 3)
  -- Real version of heckeFiniteEulerProd for monotonicity.
  let realProd : Finset CubicInt → ℝ := fun S =>
    ∏ π ∈ S, (1 - (π.norm.natAbs : ℝ) ^ (-σ))⁻¹
  have hreal_eq : ∀ S : Finset CubicInt, (∀ π ∈ S, isCanonPrime π) →
      heckeFiniteEulerProd 0 0 (σ : ℂ) S = (realProd S : ℂ) := by
    intro S hS
    unfold heckeFiniteEulerProd heckeEulerFactor realProd
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl (fun π hπ => ?_)
    have hcp := hS π hπ
    have hnpos : (0 : ℝ) < (π.norm.natAbs : ℝ) := by
      exact_mod_cast (lt_trans zero_lt_one (norm_natAbs_gt_one_of_isCanonPrime hcp))
    rw [grossenchar_trivial π, ite_eq_right hcp.2.ne_zero, one_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hnpos.le]
    simp only [Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one]
  have hmono : ∀ {S T : Finset CubicInt}, S ⊆ T → (∀ π ∈ T, isCanonPrime π) →
      realProd S ≤ realProd T := by
    intro S T hST hT
    have hunion : T = S ∪ (T \ S) := (Finset.union_sdiff_of_subset hST).symm
    rw [hunion]
    unfold realProd
    rw [Finset.prod_union Finset.disjoint_sdiff]
    have hge1 : ∀ π ∈ T, 1 ≤ (1 - (π.norm.natAbs : ℝ) ^ (-σ))⁻¹ := by
      intro π hπ
      have hgt1 : (1 : ℝ) < (π.norm.natAbs : ℝ) := by
        exact_mod_cast norm_natAbs_gt_one_of_isCanonPrime (hT π hπ)
      have hlt1 : (π.norm.natAbs : ℝ) ^ (-σ) < 1 := by
        rw [Real.rpow_neg (by linarith)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hgt1 hσ_pos)
      have hpos : 0 < 1 - (π.norm.natAbs : ℝ) ^ (-σ) := by linarith
      exact (one_le_inv₀ hpos).mpr (by linarith [Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < (π.norm.natAbs : ℝ)) (-σ)])
    have hS_nn : 0 ≤ ∏ π ∈ S, (1 - (π.norm.natAbs : ℝ) ^ (-σ))⁻¹ :=
      Finset.prod_nonneg (fun π hπ => le_trans zero_le_one (hge1 π (hST hπ)))
    have hdiff_ge1 : 1 ≤ ∏ π ∈ T \ S, (1 - (π.norm.natAbs : ℝ) ^ (-σ))⁻¹ := by
      have hprod1 : ∀ U : Finset CubicInt, (∀ π ∈ U, 1 ≤ (1 - (π.norm.natAbs : ℝ) ^ (-σ))⁻¹) →
          1 ≤ ∏ π ∈ U, (1 - (π.norm.natAbs : ℝ) ^ (-σ))⁻¹ := by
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
      exact hprod1 (T \ S) (fun π hπ => hge1 π (Finset.mem_sdiff.mp hπ).1)
    nlinarith
  have hlim_lo : Tendsto (fun Y : ℕ => realProd (canonPrimesLe Y)) atTop
      (nhds (dedekindZetaCubic (σ : ℂ)).re) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_heckeFiniteEulerProd 0 0 hσ_re)
    refine h.congr (fun Y => ?_)
    dsimp [Function.comp]
    rw [hreal_eq _ (fun π hπ => (mem_canonPrimesLe.mp hπ).1), Complex.ofReal_re]
  have hlim_hi : Tendsto (fun Y : ℕ => realProd (canonPrimesLe (Y ^ 3))) atTop
      (nhds (dedekindZetaCubic (σ : ℂ)).re) := by
    have hcube : Tendsto (fun Y : ℕ => Y ^ 3) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun Y hY => le_trans hY (Nat.le_self_pow (by norm_num) Y)⟩
    exact hlim_lo.comp hcube
  have hlim_SY_re : Tendsto (fun Y : ℕ => realProd (SY Y)) atTop
      (nhds (dedekindZetaCubic (σ : ℂ)).re) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_lo hlim_hi
      (fun Y => hmono (hsub1 Y) (fun π hπ => (mem_canonPrimesLe.mp (hsub2 Y hπ)).1))
      (fun Y => hmono (hsub2 Y) (fun π hπ => (mem_canonPrimesLe.mp hπ).1))
  have hzeta_im : (dedekindZetaCubic (σ : ℂ)).im = 0 := by
    have h := Complex.continuous_im.continuousAt.tendsto.comp
      (tendsto_heckeFiniteEulerProd 0 0 hσ_re)
    have h0 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds (dedekindZetaCubic (σ : ℂ)).im) := by
      refine h.congr (fun Y => ?_)
      dsimp [Function.comp]
      rw [hreal_eq _ (fun π hπ => (mem_canonPrimesLe.mp hπ).1), Complex.ofReal_im]
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  have hlim_LHS : Tendsto (fun Y : ℕ => heckeFiniteEulerProd 0 0 (σ : ℂ) (SY Y)) atTop
      (nhds (dedekindZetaCubic (σ : ℂ))) := by
    have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_SY_re
    have hzeta_eq : ((dedekindZetaCubic (σ : ℂ)).re : ℂ) = dedekindZetaCubic (σ : ℂ) := by
      apply Complex.ext <;> simp [hzeta_im]
    rw [hzeta_eq] at h1
    refine h1.congr (fun Y => ?_)
    dsimp [Function.comp]
    exact (hreal_eq _ (fun π hπ => (mem_canonPrimesLe.mp (hsub2 Y hπ)).1)).symm
  -- Step 3: Limit of the RHS as Y -> infinity.
  have hlim_Lchi : Tendsto (fun Y : ℕ => ((∏ p ∈ primeSet Y, Lchi3InvEulerFactor p σ : ℝ) : ℂ)⁻¹)
      atTop (nhds (Lchi3Real σ : ℂ)) := by
    have h1 := (tendsto_prod_Lchi3InvEulerFactor hσ).inv₀ (inv_ne_zero (Lchi3Real_ne_zero_of_gt_one hσ))
    rw [inv_inv] at h1
    have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp h1
    refine h2.congr (fun Y => ?_)
    dsimp [Function.comp]; push_cast; rfl
  have hlim_zeta : Tendsto (fun Y : ℕ => ((∏ p ∈ primeSet Y, (1 - (p : ℝ) ^ (-σ))⁻¹ : ℝ) : ℂ))
      atTop (nhds (riemannZeta (σ : ℂ))) := by
    have hfin := (riemannZeta_eulerProduct hσ_re).comp (tendsto_add_atTop_nat 1)
    refine hfin.congr (fun Y => ?_)
    dsimp [Function.comp]
    have hset : (Y + 1).primesBelow = primeSet Y := by
      ext p
      simp only [Nat.mem_primesBelow, primeSet, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.one_le, by omega⟩, hp⟩
      · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨by omega, hp⟩
    rw [hset, Complex.ofReal_prod]
    refine Finset.prod_congr rfl (fun p hp_mem => ?_)
    have hp := (Finset.mem_filter.mp hp_mem).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    rw [Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_cpow hp_pos.le, Complex.ofReal_natCast, Complex.ofReal_neg]
  -- Combine limits.
  have hlim_RHS := hlim_zeta.mul hlim_Lchi
  have hlim_LHS' : Tendsto (fun Y : ℕ =>
      ((∏ p ∈ primeSet Y, (1 - (p : ℝ) ^ (-σ))⁻¹ : ℝ) : ℂ) *
      ((∏ p ∈ primeSet Y, Lchi3InvEulerFactor p σ : ℝ) : ℂ)⁻¹)
      atTop (nhds (dedekindZetaCubic (σ : ℂ))) := by
    refine hlim_LHS.congr (fun Y => hprod_SY Y)
  exact tendsto_nhds_unique hlim_LHS' hlim_RHS

/-- **Class Number Formula for Q(cbrt 2)**: `gamma0 = Lchi3Real 1`. -/
theorem gamma0_eq_Lchi3Real_one : gamma0 = Lchi3Real 1 := by
  have hlim_L : Tendsto (fun σ : ℝ => (Lchi3Real σ : ℂ)) (nhdsWithin 1 (Set.Ioi 1))
      (nhds (Lchi3Real 1 : ℂ)) := by
    obtain ⟨M, hM_pos, hLip⟩ := Lchi3Real_lipschitz_on_Icc
    have hreal : Tendsto Lchi3Real (nhdsWithin 1 (Set.Ioi 1)) (nhds (Lchi3Real 1)) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨min (ε / M) 1, lt_min (div_pos hε hM_pos) zero_lt_one, fun σ hσ hdist => ?_⟩
      have hgt1 : 1 < σ := hσ
      have hmem1 : (1 : ℝ) ∈ Set.Icc (1 : ℝ) 10 := ⟨le_rfl, by norm_num⟩
      have hmemσ : σ ∈ Set.Icc (1 : ℝ) 10 := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt1)] at hdist
        exact ⟨hgt1.le, by linarith [min_le_right (ε / M) 1]⟩
      rw [Real.dist_eq] at hdist ⊢
      calc |Lchi3Real σ - Lchi3Real 1| ≤ M * |σ - 1| := hLip σ hmemσ 1 hmem1
        _ < M * (ε / M) := mul_lt_mul_of_pos_left (lt_of_lt_of_le hdist (min_le_left _ _)) hM_pos
        _ = ε := mul_div_cancel₀ ε hM_pos.ne'
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hmap : Tendsto (fun σ : ℝ => (σ : ℂ)) (nhdsWithin 1 (Set.Ioi 1)) (nhdsWithin 1 {1}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h; have := congrArg Complex.re h; simp at this; linarith
  have hlim_zeta : Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) * riemannZeta (σ : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
    riemannZeta_residue_one.comp hmap
  have hlim_dedekind : Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) * dedekindZetaCubicExt (σ : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (gamma0 : ℂ)) :=
    tendsto_sub_one_mul_dedekindZetaCubicExt.comp hmap
  have hlim_prod : Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) * dedekindZetaCubicExt (σ : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (Lchi3Real 1 : ℂ)) := by
    have hmul := hlim_zeta.mul hlim_L
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    rw [dedekindZetaCubicExt_eq_of_re_gt_one (by simpa using hσ),
      dedekindZetaCubic_eq_riemannZeta_mul_Lchi3Real hσ]
    ring
  have heq : (gamma0 : ℂ) = (Lchi3Real 1 : ℂ) :=
    tendsto_nhds_unique hlim_dedekind hlim_prod
  exact Complex.ofReal_injective heq

end

end HeathBrown2001

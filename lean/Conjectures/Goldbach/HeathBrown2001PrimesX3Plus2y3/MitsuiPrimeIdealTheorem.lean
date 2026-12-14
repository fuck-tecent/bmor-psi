import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.HeckeLFunctionCubic
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.NewmanTauberian

/-!
# Module 8I: Euler Product, Nonvanishing on Re(s) = 1, and Prime Ideal Theorem for Q(2^(1/3))

This module builds on `HeckeLFunctionCubic` (Module 8H), `CubicEuclideanDomain` (Module 8A),
and `NewmanTauberian` (Module 7K) to establish:
1. Canonical fundamental-domain representatives `canonRep` and unique factorization of ideals
   into canonical prime ideals `isCanonPrime`.
2. The Euler product and exponential logarithm representation `heckeL j k s = exp (heckeLogL j k s)`
   for all Hecke L-functions on `{Re(s) > 1}`.
3. The 3-4-1 inequality `1 ≤ ‖ζ_K(σ)‖^3 * ‖L(σ + it, ν_{j,k})‖^4 * ‖L(σ + 2it, ν_{2j,2k})‖`
   and nonvanishing of the meromorphic continuation `dedekindZetaCubicExt (1 + it) ≠ 0` for `t ≠ 0`.
-/

namespace HeathBrown2001

open Filter Topology Complex

noncomputable section

/-! ### 1. Canonical Representatives and Ideal Prime Factorization -/

/-- Canonical representative of a `CubicInt` element in the fundamental domain
    (sending `0` to `0`, and every nonzero element to its unique associate in `inFundDomain`). -/
def canonRep (z : CubicInt) : CubicInt :=
  if h : z = 0 then 0
  else (existsUnique_associated_inFundDomain z h).exists.choose

/-- Predicate for a canonical prime ideal generator in `Z[2^(1/3)]`. -/
def isCanonPrime (π : CubicInt) : Prop :=
  inFundDomain π ∧ Prime π

lemma canonRep_zero : canonRep 0 = 0 := by
  unfold canonRep; simp

lemma canonRep_spec {z : CubicInt} (hz : z ≠ 0) :
    Associated (canonRep z) z ∧ inFundDomain (canonRep z) := by
  unfold canonRep
  simp only [hz, ↓reduceDIte]
  exact (existsUnique_associated_inFundDomain z hz).exists.choose_spec

lemma canonRep_associated {z : CubicInt} (hz : z ≠ 0) : Associated (canonRep z) z :=
  (canonRep_spec hz).1

lemma canonRep_inFundDomain {z : CubicInt} (hz : z ≠ 0) : inFundDomain (canonRep z) :=
  (canonRep_spec hz).2

lemma canonRep_ne_zero {z : CubicInt} (hz : z ≠ 0) : canonRep z ≠ 0 :=
  ne_zero_of_inFundDomain (canonRep_inFundDomain hz)

lemma canonRep_eq_self_of_inFundDomain {z : CubicInt} (hz : inFundDomain z) :
    canonRep z = z := by
  have hne : z ≠ 0 := ne_zero_of_inFundDomain hz
  exact (existsUnique_associated_inFundDomain z hne).unique (canonRep_spec hne)
    ⟨Associated.refl z, hz⟩

lemma canonRep_eq_of_associated {z w : CubicInt} (h : Associated z w) :
    canonRep z = canonRep w := by
  by_cases hz : z = 0
  · subst hz
    have hw : w = 0 := by
      rcases h with ⟨u, hu⟩
      simp at hu
      exact hu.symm
    subst hw; rfl
  · have hw : w ≠ 0 := by
      intro hw0; subst hw0
      rcases h with ⟨u, hu⟩
      have := mul_eq_zero.mp hu
      rcases this with h1 | h2
      · exact hz h1
      · exact u.ne_zero h2
    exact (existsUnique_associated_inFundDomain w hw).unique
      ⟨(canonRep_associated hz).trans h, canonRep_inFundDomain hz⟩
      (canonRep_spec hw)

lemma canonRep_one : canonRep 1 = 1 := by
  apply canonRep_eq_self_of_inFundDomain
  have hs1 : sigmaReal 1 = 1 := map_one sigmaReal
  have hs1sq : sigma1NormSq 1 = 1 := by
    unfold sigma1NormSq; rw [map_one, Complex.normSq_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hs1]; norm_num
  · rw [hs1, hs1sq]; norm_num
  · rw [hs1, hs1sq]
    have h1 : 1 < eps0 := (Real.log_pos_iff eps0_pos.le).mp log_eps0_pos
    have h3 : 1 < eps0 ^ (3 : ℕ) := one_lt_pow₀ h1 (by norm_num)
    simpa using h3

lemma norm_natAbs_eq_of_associated {z w : CubicInt} (h : Associated z w) :
    z.norm.natAbs = w.norm.natAbs := by
  rcases h with ⟨u, rfl⟩
  rw [CubicInt.norm_mul, Int.natAbs_mul]
  have hu : (u : CubicInt).norm.natAbs = 1 := by
    have hunit : IsUnit (u : CubicInt) := u.isUnit
    rcases (isUnit_iff_eq_pm_fundUnitZPow (u : CubicInt)).mp hunit with ⟨n, hn | hn⟩
    · rw [hn, norm_fundUnitZPow]; simp
    · rw [hn, CubicInt.norm_neg, norm_fundUnitZPow]; simp
  rw [hu, mul_one]

lemma canonRep_norm_natAbs (z : CubicInt) : (canonRep z).norm.natAbs = z.norm.natAbs := by
  by_cases hz : z = 0
  · subst hz; simp [canonRep_zero]
  · exact norm_natAbs_eq_of_associated (canonRep_associated hz)

lemma grossenchar_canonRep (j k : ℤ) (z : CubicInt) :
    grossenchar j k (canonRep z) = grossenchar j k z := by
  by_cases hz : z = 0
  · subst hz; simp [canonRep_zero]
  · exact grossenchar_of_associated j k (canonRep_associated hz)

lemma canonRep_mul (z w : CubicInt) :
    canonRep (z * w) = canonRep (canonRep z * canonRep w) := by
  by_cases hz : z = 0
  · subst hz; simp [canonRep_zero]
  · by_cases hw : w = 0
    · subst hw; simp [canonRep_zero]
    · apply canonRep_eq_of_associated
      exact (canonRep_associated hz).symm.mul_mul (canonRep_associated hw).symm

lemma isUnit_of_norm_eq_one {z : CubicInt} (hz : z.norm = 1) : IsUnit z := by
  let w : CubicInt := ⟨z.a ^ 2 - 2 * z.b * z.c, 2 * z.c ^ 2 - z.a * z.b, z.b ^ 2 - z.a * z.c⟩
  have hmul : z * w = 1 := by
    cases z with
    | mk a b c =>
      have hnorm : a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c = 1 := hz
      apply CubicInt.ext
      · change a * (a ^ 2 - 2 * b * c) + 2 * (b * (b ^ 2 - a * c) + c * (2 * c ^ 2 - a * b)) = 1
        linear_combination hnorm
      · change a * (2 * c ^ 2 - a * b) + b * (a ^ 2 - 2 * b * c) + 2 * (c * (b ^ 2 - a * c)) = 0
        ring
      · change a * (b ^ 2 - a * c) + b * (2 * c ^ 2 - a * b) + c * (a ^ 2 - 2 * b * c) = 0
        ring
  exact ⟨⟨z, w, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩

lemma norm_natAbs_gt_one_of_isCanonPrime {π : CubicInt} (hπ : isCanonPrime π) :
    1 < π.norm.natAbs := by
  have hpos : 0 < π.norm := norm_pos_of_inFundDomain hπ.1
  have hne1 : π.norm.natAbs ≠ 1 := by
    intro h1
    have hnorm1 : π.norm = 1 := by omega
    exact hπ.2.not_isUnit (isUnit_of_norm_eq_one hnorm1)
  omega

/-- Finite set of all canonical prime ideals of norm at most `P`. -/
def canonPrimesLe (P : ℕ) : Finset CubicInt :=
  by classical exact (fundDomainFinset (P : ℝ)).filter Prime

lemma mem_canonPrimesLe {P : ℕ} {π : CubicInt} :
    π ∈ canonPrimesLe P ↔ isCanonPrime π ∧ π.norm.natAbs ≤ P := by
  classical
  unfold canonPrimesLe isCanonPrime
  rw [Finset.mem_filter, mem_fundDomainFinset]
  constructor
  · rintro ⟨⟨hdom, hle⟩, hp⟩
    have hpos : 0 < π.norm := norm_pos_of_inFundDomain hdom
    have hleZ : π.norm ≤ (P : ℤ) := by exact_mod_cast hle
    exact ⟨⟨hdom, hp⟩, by omega⟩
  · rintro ⟨⟨hdom, hp⟩, hle⟩
    have hpos : 0 < π.norm := norm_pos_of_inFundDomain hdom
    have hleZ : π.norm ≤ (P : ℤ) := by omega
    exact ⟨⟨hdom, by exact_mod_cast hleZ⟩, hp⟩

/-- Helper: `Multiset.Rel Associated` preserves `countP (Associated · π)`. -/
private lemma countP_associated_eq_of_rel (π : CubicInt) [DecidablePred (fun q => Associated q π)]
    {s t : Multiset CubicInt} (hst : Multiset.Rel Associated s t) :
    s.countP (fun q => Associated q π) = t.countP (fun q => Associated q π) := by
  induction hst with
  | zero => rfl
  | @cons a b s' t' hab _ ih =>
    simp only [Multiset.countP_cons]
    have hiff : Associated a π ↔ Associated b π :=
      ⟨fun h' => hab.symm.trans h', fun h' => hab.trans h'⟩
    by_cases h1 : Associated a π
    · simp [h1, hiff.mp h1, ih]
    · simp [h1, mt hiff.mpr h1, ih]

/-- The canonical prime multiplicity of `π` in `z ≠ 0` (number of associates of `π` in
    `UniqueFactorizationMonoid.factors z`). -/
def canonMultiplicity (π z : CubicInt) : ℕ :=
  by classical exact (UniqueFactorizationMonoid.factors z).countP (fun q => Associated q π)

lemma canonMultiplicity_eq_of_associated {π z w : CubicInt} (hz : z ≠ 0) (hw : w ≠ 0)
    (h : Associated z w) : canonMultiplicity π z = canonMultiplicity π w := by
  classical
  unfold canonMultiplicity
  have hrel := UniqueFactorizationMonoid.factors_unique
    (fun q hq => UniqueFactorizationMonoid.irreducible_of_factor q hq)
    (fun q hq => UniqueFactorizationMonoid.irreducible_of_factor q hq)
    ((UniqueFactorizationMonoid.factors_prod hz).trans
      (h.trans (UniqueFactorizationMonoid.factors_prod hw).symm))
  exact countP_associated_eq_of_rel π hrel

lemma canonMultiplicity_mul {π z w : CubicInt} (hz : z ≠ 0) (hw : w ≠ 0) :
    canonMultiplicity π (z * w) = canonMultiplicity π z + canonMultiplicity π w := by
  classical
  unfold canonMultiplicity
  rw [countP_associated_eq_of_rel π (UniqueFactorizationMonoid.factors_mul hz hw),
      Multiset.countP_add]

lemma canonMultiplicity_one (π : CubicInt) : canonMultiplicity π 1 = 0 := by
  classical
  unfold canonMultiplicity
  have hrel : Multiset.Rel Associated (UniqueFactorizationMonoid.factors (1 : CubicInt)) 0 :=
    UniqueFactorizationMonoid.factors_unique
      (fun q hq => UniqueFactorizationMonoid.irreducible_of_factor q hq)
      (fun q hq => nomatch hq)
      (by simp)
  rw [countP_associated_eq_of_rel π hrel, Multiset.countP_zero]

lemma canonMultiplicity_prime_self {π : CubicInt} (hπ : Prime π) :
    canonMultiplicity π π = 1 := by
  classical
  unfold canonMultiplicity
  have hrel : Multiset.Rel Associated (UniqueFactorizationMonoid.factors π) {π} :=
    UniqueFactorizationMonoid.factors_unique
      (fun q hq => UniqueFactorizationMonoid.irreducible_of_factor q hq)
      (fun q hq => by rw [Multiset.mem_singleton.mp hq]; exact hπ.irreducible)
      (by simpa using UniqueFactorizationMonoid.factors_prod hπ.ne_zero)
  rw [countP_associated_eq_of_rel π hrel]
  change Multiset.countP (fun q => Associated q π) (π ::ₘ 0) = 1
  rw [Multiset.countP_cons, Multiset.countP_zero]
  simp

lemma canonMultiplicity_prime_ne {π q : CubicInt} (hπ : isCanonPrime π) (hq : isCanonPrime q)
    (hne : π ≠ q) : canonMultiplicity π q = 0 := by
  classical
  unfold canonMultiplicity
  have hrel : Multiset.Rel Associated (UniqueFactorizationMonoid.factors q) {q} :=
    UniqueFactorizationMonoid.factors_unique
      (fun r hr => UniqueFactorizationMonoid.irreducible_of_factor r hr)
      (fun r hr => by rw [Multiset.mem_singleton.mp hr]; exact hq.2.irreducible)
      (by simpa using UniqueFactorizationMonoid.factors_prod hq.2.ne_zero)
  rw [countP_associated_eq_of_rel π hrel]
  have hnot : ¬ Associated q π := by
    intro hassoc
    have heq : canonRep q = canonRep π := canonRep_eq_of_associated hassoc
    rw [canonRep_eq_self_of_inFundDomain hq.1, canonRep_eq_self_of_inFundDomain hπ.1] at heq
    exact hne heq.symm
  change Multiset.countP (fun r => Associated r π) (q ::ₘ 0) = 0
  rw [Multiset.countP_cons, Multiset.countP_zero]
  simp [hnot]

lemma canonMultiplicity_pow {π z : CubicInt} (hz : z ≠ 0) (k : ℕ) :
    canonMultiplicity π (z ^ k) = k * canonMultiplicity π z := by
  induction k with
  | zero => simp [canonMultiplicity_one]
  | succ m ih =>
    rw [pow_succ, canonMultiplicity_mul (pow_ne_zero m hz) hz, ih]
    ring

lemma canonMultiplicity_prod {S : Finset CubicInt} (hS : ∀ q ∈ S, isCanonPrime q)
    (e : CubicInt → ℕ) {π : CubicInt} (hπ : isCanonPrime π) :
    canonMultiplicity π (∏ q ∈ S, q ^ (e q)) = if π ∈ S then e π else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [canonMultiplicity_one]
  | insert a s ha ih =>
    have ha_p : isCanonPrime a := hS a (Finset.mem_insert_self a s)
    have hs_p : ∀ q ∈ s, isCanonPrime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hprod_ne : ∏ q ∈ s, q ^ (e q) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro q hq
      exact pow_ne_zero _ (hs_p q hq).2.ne_zero
    rw [Finset.prod_insert ha,
        canonMultiplicity_mul (pow_ne_zero _ ha_p.2.ne_zero) hprod_ne,
        canonMultiplicity_pow ha_p.2.ne_zero, ih hs_p]
    by_cases hπa : π = a
    · subst hπa
      simp [canonMultiplicity_prime_self hπ.2, ha]
    · rw [canonMultiplicity_prime_ne hπ ha_p hπa, mul_zero, zero_add]
      by_cases hπs : π ∈ s
      · simp [hπs]
      · simp [hπa, hπs]

/-- Injectivity of the prime-power map `e ↦ canonRep (∏ π ∈ S, π ^ (e π))` on `S → ℕ`. -/
lemma canonRep_prod_pow_injective {S : Finset CubicInt} (hS : ∀ π ∈ S, isCanonPrime π)
    {e₁ e₂ : CubicInt → ℕ}
    (heq : canonRep (∏ π ∈ S, π ^ (e₁ π)) = canonRep (∏ π ∈ S, π ^ (e₂ π))) :
    ∀ π ∈ S, e₁ π = e₂ π := by
  intro π hπ
  have hne1 : ∏ q ∈ S, q ^ (e₁ q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hS q hq).2.ne_zero
  have hne2 : ∏ q ∈ S, q ^ (e₂ q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hS q hq).2.ne_zero
  have hassoc : Associated (∏ q ∈ S, q ^ (e₁ q)) (∏ q ∈ S, q ^ (e₂ q)) := by
    have h1 := (canonRep_associated hne1).symm
    have h2 := canonRep_associated hne2
    rw [heq] at h1
    exact h1.trans h2
  have hm := canonMultiplicity_eq_of_associated (π := π) hne1 hne2 hassoc
  simp only [canonMultiplicity_prod hS e₁ (hS π hπ), canonMultiplicity_prod hS e₂ (hS π hπ),
      hπ, ↓reduceIte] at hm
  exact hm

/-- Surjectivity: every `z ∈ fundDomainFinset P` is `canonRep (∏ π ∈ canonPrimesLe P, π ^ (e π))`
    for `e π = canonMultiplicity π z`. -/
lemma eq_canonRep_prod_canonPrimesLe {P : ℕ} {z : CubicInt} (hz : z ∈ fundDomainFinset (P : ℝ)) :
    z = canonRep (∏ π ∈ canonPrimesLe P, π ^ (canonMultiplicity π z)) := by
  classical
  have hdom : inFundDomain z := (mem_fundDomainFinset.mp hz).1
  have hle : (z.norm : ℝ) ≤ (P : ℝ) := (mem_fundDomainFinset.mp hz).2
  have hne : z ≠ 0 := ne_zero_of_inFundDomain hdom
  have hpos : 0 < z.norm := norm_pos_of_inFundDomain hdom
  have hleZ : z.norm ≤ (P : ℤ) := by exact_mod_cast hle
  have hzP : z.norm.natAbs ≤ P := by omega
  -- Show `z` is associated to `∏ π ∈ canonPrimesLe P, π ^ (canonMultiplicity π z)`.
  have hS : ∀ π ∈ canonPrimesLe P, isCanonPrime π := fun π hπ => (mem_canonPrimesLe.mp hπ).1
  -- Every factor `q ∈ factors z` has `canonRep q ∈ canonPrimesLe P`.
  have hfac_mem : ∀ q ∈ UniqueFactorizationMonoid.factors z,
      canonRep q ∈ canonPrimesLe P := by
    intro q hq
    have hq_irr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_factor q hq
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hq_ne : q ≠ 0 := hq_prime.ne_zero
    have hq_dvd : q ∣ z := (Multiset.dvd_prod hq).trans (UniqueFactorizationMonoid.factors_prod hne).dvd
    have hcr_assoc : Associated (canonRep q) q := canonRep_associated hq_ne
    have hcr_prime : Prime (canonRep q) := hcr_assoc.symm.prime hq_prime
    have hcr_dom : inFundDomain (canonRep q) := canonRep_inFundDomain hq_ne
    have hcr_dvd : canonRep q ∣ z := hcr_assoc.dvd.trans hq_dvd
    rcases hcr_dvd with ⟨w, hw⟩
    have hw_ne : w ≠ 0 := by intro hw0; rw [hw0, mul_zero] at hw; exact hne hw
    have hw_norm_pos : 0 < w.norm.natAbs := by
      have : w.norm ≠ 0 := mt (CubicInt.norm_eq_zero_iff w).mp hw_ne
      omega
    have hnorm_eq : z.norm.natAbs = (canonRep q).norm.natAbs * w.norm.natAbs := by
      rw [hw, CubicInt.norm_mul, Int.natAbs_mul]
    have hcr_le : (canonRep q).norm.natAbs ≤ P := by
      calc (canonRep q).norm.natAbs
          ≤ (canonRep q).norm.natAbs * w.norm.natAbs := Nat.le_mul_of_pos_right _ hw_norm_pos
        _ = z.norm.natAbs := hnorm_eq.symm
        _ ≤ P := hzP
    exact mem_canonPrimesLe.mpr ⟨⟨hcr_dom, hcr_prime⟩, hcr_le⟩
  -- Prove by induction on `s = factors z` that `s.prod` is associated to
  -- `∏ π ∈ canonPrimesLe P, π ^ (s.countP (Associated · π))`.
  have hmult_assoc : ∀ s : Multiset CubicInt,
      (∀ q ∈ s, Irreducible q ∧ canonRep q ∈ canonPrimesLe P) →
      Associated s.prod (∏ π ∈ canonPrimesLe P, π ^ (s.countP (fun q => Associated q π))) := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty =>
      simp only [Multiset.prod_zero, Multiset.countP_zero, pow_zero, Finset.prod_const_one]
      exact Associated.refl 1
    | cons a t ih =>
      have ha : Irreducible a ∧ canonRep a ∈ canonPrimesLe P := hs a (Multiset.mem_cons_self a t)
      have ht : ∀ q ∈ t, Irreducible q ∧ canonRep q ∈ canonPrimesLe P :=
        fun q hq => hs q (Multiset.mem_cons_of_mem hq)
      have ha_ne : a ≠ 0 := ha.1.ne_zero
      have hcr_mem : canonRep a ∈ canonPrimesLe P := ha.2
      have hcr_assoc : Associated a (canonRep a) := (canonRep_associated ha_ne).symm
      rw [Multiset.prod_cons]
      have hprod_split :
          ∏ π ∈ canonPrimesLe P, π ^ ((a ::ₘ t).countP (fun q => Associated q π)) =
          canonRep a * ∏ π ∈ canonPrimesLe P, π ^ (t.countP (fun q => Associated q π)) := by
        rw [← Finset.mul_prod_erase (canonPrimesLe P) _ hcr_mem,
            ← Finset.mul_prod_erase (canonPrimesLe P) _ hcr_mem]
        have hself : (a ::ₘ t).countP (fun q => Associated q (canonRep a)) =
            t.countP (fun q => Associated q (canonRep a)) + 1 := by
          simp [hcr_assoc]
        rw [hself, pow_succ', mul_assoc]
        congr 1; congr 1
        apply Finset.prod_congr rfl
        intro π hπ
        have hπne : π ≠ canonRep a := (Finset.mem_erase.mp hπ).1
        have hπdom : inFundDomain π := (hS π (Finset.mem_erase.mp hπ).2).1
        have hnot : ¬ Associated a π := by
          intro h
          have heq := canonRep_eq_of_associated h
          rw [canonRep_eq_self_of_inFundDomain hπdom] at heq
          exact hπne heq.symm
        simp [hnot]
      rw [hprod_split]
      exact hcr_assoc.mul_mul (ih ht)
  have h1 := hmult_assoc (UniqueFactorizationMonoid.factors z) (fun q hq =>
    ⟨UniqueFactorizationMonoid.irreducible_of_factor q hq, hfac_mem q hq⟩)
  have h2 : Associated z (∏ π ∈ canonPrimesLe P, π ^ (canonMultiplicity π z)) :=
    (UniqueFactorizationMonoid.factors_prod hne).symm.trans h1
  have h3 := canonRep_eq_of_associated h2
  rwa [canonRep_eq_self_of_inFundDomain hdom] at h3

/-! ### 2. Euler Product and Exponential Logarithm for Hecke L-Functions -/

/-- Local Euler factor `(1 - ν_{(j,k)}(π) * N(π)^(-s))⁻¹` at a canonical prime `π`. -/
def heckeEulerFactor (j k : ℤ) (s : ℂ) (π : CubicInt) : ℂ :=
  (1 - grossenchar j k π * (π.norm.natAbs : ℂ) ^ (-s))⁻¹

/-- Finite Euler product over a finite set `S` of canonical primes. -/
def heckeFiniteEulerProd (j k : ℤ) (s : ℂ) (S : Finset CubicInt) : ℂ :=
  ∏ π ∈ S, heckeEulerFactor j k s π

lemma norm_eulerTerm_lt_one (j k : ℤ) {s : ℂ} (hs : 1 < s.re)
    {π : CubicInt} (hπ : isCanonPrime π) :
    ‖grossenchar j k π * (π.norm.natAbs : ℂ) ^ (-s)‖ < 1 := by
  have hgt1 : 1 < π.norm.natAbs := norm_natAbs_gt_one_of_isCanonPrime hπ
  have hpos : (0 : ℝ) < (π.norm.natAbs : ℝ) := by positivity
  have hgt1R : (1 : ℝ) < (π.norm.natAbs : ℝ) := by exact_mod_cast hgt1
  rw [norm_mul, norm_grossenchar j k hπ.2.ne_zero, one_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg hgt1R (by linarith)

/-- Multiplicativity of the `z`-term `ν(z) * N(z)^(-s)` on `∏ π ∈ S, π ^ (e π)`. -/
lemma term_canonRep_prod_pow (j k : ℤ) (s : ℂ) {S : Finset CubicInt}
    (hS : ∀ π ∈ S, isCanonPrime π) (e : CubicInt → ℕ) :
    grossenchar j k (canonRep (∏ π ∈ S, π ^ (e π))) *
      ((canonRep (∏ π ∈ S, π ^ (e π))).norm.natAbs : ℂ) ^ (-s) =
    ∏ π ∈ S, (grossenchar j k π * (π.norm.natAbs : ℂ) ^ (-s)) ^ (e π) := by
  rw [grossenchar_canonRep, canonRep_norm_natAbs]
  induction S using Finset.induction_on with
  | empty =>
    simp [grossenchar_one]
  | insert a t ha ih =>
    have ha_p : isCanonPrime a := hS a (Finset.mem_insert_self a t)
    have ht_p : ∀ q ∈ t, isCanonPrime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hprod_ne : ∏ q ∈ t, q ^ (e q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (ht_p q hq).2.ne_zero
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
        grossenchar_mul j k,
        CubicInt.norm_mul, Int.natAbs_mul, Nat.cast_mul,
        ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        Complex.ofReal_natCast, Complex.ofReal_natCast]
    have hpow : grossenchar j k (a ^ (e a)) * ((a ^ (e a)).norm.natAbs : ℂ) ^ (-s) =
        (grossenchar j k a * (a.norm.natAbs : ℂ) ^ (-s)) ^ (e a) := by
      induction (e a) with
      | zero => simp [grossenchar_one]
      | succ m ihm =>
        rw [pow_succ, pow_succ, grossenchar_mul j k,
            CubicInt.norm_mul, Int.natAbs_mul, Nat.cast_mul,
            ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
            Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
            Complex.ofReal_natCast, Complex.ofReal_natCast]
        calc grossenchar j k (a ^ m) * grossenchar j k a *
              (((a ^ m).norm.natAbs : ℂ) ^ (-s) * (a.norm.natAbs : ℂ) ^ (-s))
            = (grossenchar j k (a ^ m) * ((a ^ m).norm.natAbs : ℂ) ^ (-s)) *
                (grossenchar j k a * (a.norm.natAbs : ℂ) ^ (-s)) := by ring
          _ = (grossenchar j k a * (a.norm.natAbs : ℂ) ^ (-s)) ^ m *
                (grossenchar j k a * (a.norm.natAbs : ℂ) ^ (-s)) := by rw [ihm]
    calc grossenchar j k (a ^ (e a)) * grossenchar j k (∏ x ∈ t, x ^ (e x)) *
          (((a ^ (e a)).norm.natAbs : ℂ) ^ (-s) * ((∏ x ∈ t, x ^ (e x)).norm.natAbs : ℂ) ^ (-s))
        = (grossenchar j k (a ^ (e a)) * ((a ^ (e a)).norm.natAbs : ℂ) ^ (-s)) *
          (grossenchar j k (∏ x ∈ t, x ^ (e x)) * ((∏ x ∈ t, x ^ (e x)).norm.natAbs : ℂ) ^ (-s)) := by ring
      _ = (grossenchar j k a * (a.norm.natAbs : ℂ) ^ (-s)) ^ (e a) *
          ∏ π ∈ t, (grossenchar j k π * (π.norm.natAbs : ℂ) ^ (-s)) ^ (e π) := by
          rw [hpow, ih ht_p]

/-- Finite product of absolutely convergent geometric series over a `Finset` (with norm summability). -/
private lemma hasSum_finset_prod_geometric_aux {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {α : Type*} [DecidableEq α] (S : Finset α) (u : α → 𝕜) (hu : ∀ a ∈ S, ‖u a‖ < 1) :
    HasSum (fun e : S → ℕ => ∏ a : S, (u a.1) ^ (e a)) (∏ a ∈ S, (1 - u a)⁻¹) ∧
    Summable (fun e : S → ℕ => ‖∏ a : S, (u a.1) ^ (e a)‖) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have huniq : Unique ((∅ : Finset α) → ℕ) :=
      { default := fun x => nomatch x.2
        uniq := fun f => funext fun x => nomatch x.2 }
    have := huniq
    constructor
    · simp [hasSum_fintype]
    · exact (hasSum_fintype (fun e : (∅ : Finset α) → ℕ => ‖∏ a : (∅ : Finset α), (u a.1) ^ (e a)‖)).summable
  | insert a s ha ih =>
    have hua : ‖u a‖ < 1 := hu a (Finset.mem_insert_self a s)
    have hus : ∀ b ∈ s, ‖u b‖ < 1 := fun b hb => hu b (Finset.mem_insert_of_mem hb)
    obtain ⟨hs_sum, hs_abs⟩ := ih hus
    have ha_sum : HasSum (fun m : ℕ => (u a) ^ m) (1 - u a)⁻¹ :=
      hasSum_geometric_of_norm_lt_one hua
    have ha_abs : Summable (fun m : ℕ => ‖(u a) ^ m‖) := by
      simp_rw [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) hua
    -- Equivalence `ℕ × (s → ℕ) ≃ (insert a s → ℕ)`
    let eqv : ℕ × (s → ℕ) ≃ (↑(insert a s) → ℕ) :=
      { toFun := fun p ⟨x, hx⟩ =>
          if h : x = a then p.1 else p.2 ⟨x, (Finset.mem_insert.mp hx).resolve_left h⟩
        invFun := fun g =>
          (g ⟨a, Finset.mem_insert_self a s⟩, fun ⟨x, hx⟩ => g ⟨x, Finset.mem_insert_of_mem hx⟩)
        left_inv := fun ⟨m, f⟩ => by
          ext1
          · simp
          · funext ⟨x, hx⟩
            have hne : x ≠ a := fun h => ha (h ▸ hx)
            simp [hne]
        right_inv := fun g => by
          funext ⟨x, hx⟩
          by_cases h : x = a
          · subst h; simp
          · simp [h] }
    have hprod_eqv : ∀ p : ℕ × (s → ℕ),
        (∏ b : ↑(insert a s), (u b.1) ^ (eqv p b)) = (u a) ^ p.1 * ∏ b : s, (u b.1) ^ (p.2 b) := by
      intro ⟨m, f⟩
      have hL : (∏ b : ↑(insert a s), (u b.1) ^ (eqv (m, f) b)) =
          ∏ x ∈ insert a s, (u x) ^ (if h : x ∈ insert a s then eqv (m, f) ⟨x, h⟩ else 0) := by
        rw [← Finset.prod_coe_sort (insert a s)]
        apply Finset.prod_congr rfl; intro ⟨x, hx⟩ _; simp [hx]
      rw [hL, Finset.prod_insert ha]
      have h1 : (if h : a ∈ insert a s then eqv (m, f) ⟨a, h⟩ else 0) = m := by
        simp [eqv]
      rw [h1]
      congr 1
      rw [← Finset.prod_coe_sort s]
      apply Finset.prod_congr rfl
      intro ⟨x, hx⟩ _
      have hne : x ≠ a := fun h => ha (h ▸ hx)
      simp [eqv, hne, Finset.mem_insert_of_mem hx]
    have hnorm_prod_summable : Summable (fun p : ℕ × (s → ℕ) => ‖(u a) ^ p.1 * ∏ b : s, (u b.1) ^ (p.2 b)‖) := by
      have h1 := Summable.mul_of_nonneg ha_abs hs_abs (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      convert h1 using 1
      ext p; rw [norm_mul]
    have hprod_summable : Summable (fun p : ℕ × (s → ℕ) => (u a) ^ p.1 * ∏ b : s, (u b.1) ^ (p.2 b)) :=
      hnorm_prod_summable.of_norm
    have hmul_sum : HasSum (fun p : ℕ × (↑s → ℕ) => (u a) ^ p.1 * ∏ b : ↑s, (u b.1) ^ (p.2 b))
        ((1 - u a)⁻¹ * ∏ b ∈ s, (1 - u b)⁻¹) :=
      HasSum.mul (f := fun m : ℕ => (u a) ^ m)
        (g := fun e : ↑s → ℕ => ∏ b : ↑s, (u b.1) ^ (e b)) ha_sum hs_sum hprod_summable
    have hfun : (fun e : ↑(insert a s) → ℕ => ∏ b : ↑(insert a s), (u b.1) ^ (e b)) ∘ eqv =
        (fun p : ℕ × (↑s → ℕ) => (u a) ^ p.1 * ∏ b : ↑s, (u b.1) ^ (p.2 b)) :=
      funext hprod_eqv
    have hfun_norm : (fun e : ↑(insert a s) → ℕ => ‖∏ b : ↑(insert a s), (u b.1) ^ (e b)‖) ∘ eqv =
        (fun p : ℕ × (↑s → ℕ) => ‖(u a) ^ p.1 * ∏ b : ↑s, (u b.1) ^ (p.2 b)‖) :=
      funext fun p => congrArg norm (hprod_eqv p)
    rw [Finset.prod_insert ha]
    constructor
    · exact (eqv.hasSum_iff (f := fun e : ↑(insert a s) → ℕ => ∏ b : ↑(insert a s), (u b.1) ^ (e b))).mp
        (hfun ▸ hmul_sum)
    · exact (eqv.summable_iff (f := fun e : ↑(insert a s) → ℕ => ‖∏ b : ↑(insert a s), (u b.1) ^ (e b)‖)).mp
        (hfun_norm ▸ hnorm_prod_summable)

private lemma hasSum_finset_prod_geometric {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {α : Type*} [DecidableEq α] (S : Finset α) (u : α → 𝕜) (hu : ∀ a ∈ S, ‖u a‖ < 1) :
    HasSum (fun e : S → ℕ => ∏ a : S, (u a.1) ^ (e a)) (∏ a ∈ S, (1 - u a)⁻¹) :=
  (hasSum_finset_prod_geometric_aux S u hu).1

/-- Geometric-series expansion of `heckeFiniteEulerProd`: for any finite set `S` of canonical
    primes and `1 < s.re`, the finite Euler product equals the `tsum` over `S`-smooth ideals
    (indexed by `e : S → ℕ`). -/
theorem heckeFiniteEulerProd_eq_tsum (j k : ℤ) {s : ℂ} (hs : 1 < s.re)
    (S : Finset CubicInt) (hS : ∀ π ∈ S, isCanonPrime π) :
    HasSum (fun e : S → ℕ => ∏ π : S, (grossenchar j k π.1 * (π.1.norm.natAbs : ℂ) ^ (-s)) ^ (e π))
      (heckeFiniteEulerProd j k s S) := by
  classical
  exact hasSum_finset_prod_geometric S
    (fun π => grossenchar j k π * (π.norm.natAbs : ℂ) ^ (-s))
    (fun π hπ => norm_eulerTerm_lt_one j k hs (hS π hπ))

/-- Convergence of the finite Euler product over `canonPrimesLe P` to `heckeL j k s` as `P → ∞`. -/
theorem tendsto_heckeFiniteEulerProd (j k : ℤ) {s : ℂ} (hs : 1 < s.re) :
    Filter.Tendsto (fun P : ℕ => heckeFiniteEulerProd j k s (canonPrimesLe P))
      Filter.atTop (nhds (heckeL j k s)) := by
  classical
  -- Step 1: Rewrite `heckeL j k s` as `∑' z : {z // inFundDomain z}, ν(z) * N(z)^(-s)`.
  have hsum_n := summable_heckeL j k hs
  have hsum_abs := summable_idealNormCount_rpow hs
  -- Show `‖heckeFiniteEulerProd j k s (canonPrimesLe P) - heckeL j k s‖ ≤ 2 * ∑_{n > P} a_K(n) n^(-σ)`.
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Since `∑' n, idealNormCount n * n^(-s.re)` converges, its tail `∑_{n > P}` is `< ε / 2` for large `P`.
  have htail_tend : Filter.Tendsto (fun P : ℕ =>
      (∑' n : ℕ, (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re)) -
      ∑ n ∈ Finset.range (P + 1), (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re))
      Filter.atTop (nhds 0) := by
    have h1 := (hsum_abs.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun _ : ℕ => ∑' n : ℕ, (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re))
        Filter.atTop (nhds (∑' n : ℕ, (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re))) :=
      tendsto_const_nhds
    simpa [sub_self] using h2.sub h1
  rw [Metric.tendsto_atTop] at htail_tend
  obtain ⟨P0, hP0⟩ := htail_tend (ε / 2) (by linarith)
  refine ⟨P0, fun P hP => ?_⟩
  rw [dist_eq_norm]
  -- Compare both `heckeFiniteEulerProd` and `heckeL` with the common finite sum `S_P = ∑_{n ≤ P} idealCoeff j k n * n^(-s)`.
  set SP : ℂ := ∑ n ∈ Finset.range (P + 1), idealCoeff j k n * (n : ℂ) ^ (-s)
  have hdiff_L : ‖heckeL j k s - SP‖ ≤
      (∑' n : ℕ, (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re)) -
      ∑ n ∈ Finset.range (P + 1), (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re) := by
    have htail_eq : heckeL j k s - SP =
        ∑' n : ℕ, if n ∈ Finset.range (P + 1) then (0 : ℂ) else idealCoeff j k n * (n : ℂ) ^ (-s) := by
      unfold heckeL
      have hsum_fin : Summable (fun n : ℕ => if n ∈ Finset.range (P + 1) then idealCoeff j k n * (n : ℂ) ^ (-s) else 0) :=
        summable_of_ne_finset_zero (s := Finset.range (P + 1)) (fun n hn => by simp [hn])
      have htsum_fin : (∑' n : ℕ, if n ∈ Finset.range (P + 1) then idealCoeff j k n * (n : ℂ) ^ (-s) else 0) = SP := by
        rw [tsum_eq_sum (s := Finset.range (P + 1)) (fun n hn => by simp [hn])]
        exact Finset.sum_congr rfl fun n hn => by simp [hn]
      rw [← htsum_fin, ← hsum_n.tsum_sub hsum_fin]
      congr 1; ext n; by_cases hn : n ∈ Finset.range (P + 1) <;> simp [hn]
    rw [htail_eq]
    have hsum_tail_abs : Summable (fun n : ℕ =>
        if n ∈ Finset.range (P + 1) then (0 : ℝ) else (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re)) := by
      refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) ?_ hsum_abs
      intro n; split_ifs <;> [positivity; exact le_rfl]
    have hnorm_le : ‖∑' n : ℕ, if n ∈ Finset.range (P + 1) then (0 : ℂ) else idealCoeff j k n * (n : ℂ) ^ (-s)‖ ≤
        ∑' n : ℕ, if n ∈ Finset.range (P + 1) then (0 : ℝ) else (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re) := by
      refine (norm_tsum_le_tsum_norm ?_).trans (Summable.tsum_le_tsum ?_ ?_ hsum_tail_abs)
      · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hsum_tail_abs
        intro n
        by_cases hn : n ∈ Finset.range (P + 1)
        · simp [hn]
        · simp only [hn, ↓reduceIte]
          cases n with
          | zero => simp
          | succ m =>
            rw [norm_mul, ← Complex.ofReal_natCast,
                Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)),
                Complex.neg_re]
            exact mul_le_mul_of_nonneg_right (norm_idealCoeff_le j k (m + 1)) (by positivity)
      · intro n
        by_cases hn : n ∈ Finset.range (P + 1)
        · simp [hn]
        · simp only [hn, ↓reduceIte]
          cases n with
          | zero => simp
          | succ m =>
            rw [norm_mul, ← Complex.ofReal_natCast,
                Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)),
                Complex.neg_re]
            exact mul_le_mul_of_nonneg_right (norm_idealCoeff_le j k (m + 1)) (by positivity)
      · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hsum_tail_abs
        intro n
        by_cases hn : n ∈ Finset.range (P + 1)
        · simp [hn]
        · simp only [hn, ↓reduceIte]
          cases n with
          | zero => simp
          | succ m =>
            rw [norm_mul, ← Complex.ofReal_natCast,
                Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)),
                Complex.neg_re]
            exact mul_le_mul_of_nonneg_right (norm_idealCoeff_le j k (m + 1)) (by positivity)
    have htsum_eq : (∑' n : ℕ, if n ∈ Finset.range (P + 1) then (0 : ℝ) else (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re)) =
        (∑' n : ℕ, (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re)) -
        ∑ n ∈ Finset.range (P + 1), (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re) := by
      have hsum_finR : Summable (fun n : ℕ => if n ∈ Finset.range (P + 1) then (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re) else 0) :=
        summable_of_ne_finset_zero (s := Finset.range (P + 1)) (fun n hn => ite_eq_right hn)
      have htsum_finR : (∑' n : ℕ, if n ∈ Finset.range (P + 1) then (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re) else 0) =
          ∑ n ∈ Finset.range (P + 1), (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re) := by
        rw [tsum_eq_sum (s := Finset.range (P + 1)) (fun n hn => ite_eq_right hn)]
        exact Finset.sum_congr rfl fun n hn => ite_eq_left hn
      rw [← htsum_finR, ← hsum_abs.tsum_sub hsum_finR]
      congr 1; ext n; by_cases hn : n ∈ Finset.range (P + 1) <;> simp [hn]
    linarith
  -- Step 2: Bound `‖heckeFiniteEulerProd j k s (canonPrimesLe P) - SP‖` by the exact same tail!
  have hSP_eq : SP = ∑ z ∈ fundDomainFinset (P : ℝ),
      grossenchar j k z * (z.norm.natAbs : ℂ) ^ (-s) := by
    have hbi : (Finset.Icc 1 P).biUnion idealNormFinset = fundDomainFinset (P : ℝ) := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_Icc, idealNormFinset, Finset.mem_filter,
        mem_fundDomainFinset]
      constructor
      · rintro ⟨n, ⟨_, hnP⟩, ⟨hdom, _⟩, hnorm⟩
        refine ⟨hdom, ?_⟩
        have hpos : 0 < z.norm := norm_pos_of_inFundDomain hdom
        have heq : (z.norm : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : z.norm = (n : ℤ))
        rw [heq]; exact_mod_cast hnP
      · rintro ⟨hdom, hle⟩
        have hpos : 0 < z.norm := norm_pos_of_inFundDomain hdom
        have hleZ : z.norm ≤ (P : ℤ) := by exact_mod_cast hle
        have hna_pos : 1 ≤ z.norm.natAbs := by omega
        have hna_le : z.norm.natAbs ≤ P := by omega
        have hna_eq : (z.norm.natAbs : ℤ) = z.norm := Int.natAbs_of_nonneg hpos.le
        have hle_na : (z.norm : ℝ) ≤ (z.norm.natAbs : ℝ) := by rw [← Int.cast_natCast, hna_eq]
        exact ⟨z.norm.natAbs, ⟨hna_pos, hna_le⟩, ⟨hdom, hle_na⟩, rfl⟩
    rw [← hbi, Finset.sum_biUnion]
    · dsimp only [SP]
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos P), idealCoeff_zero, zero_mul, zero_add]
      have hIco : Finset.Ico 1 (P + 1) = Finset.Icc 1 P := rfl
      rw [hIco]
      apply Finset.sum_congr rfl
      intro n _
      unfold idealCoeff
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro z hz
      have hnorm : z.norm.natAbs = n := (Finset.mem_filter.mp hz).2
      rw [hnorm]
    · intro m _ n _ hmn
      simp only [Function.onFun, Finset.disjoint_left, idealNormFinset, Finset.mem_filter]
      intro z hz1 hz2
      exact hmn (hz1.2.symm.trans hz2.2)
  have hS_canon : ∀ π ∈ canonPrimesLe P, isCanonPrime π := fun π hπ => (mem_canonPrimesLe.mp hπ).1
  have hE_hasSum := heckeFiniteEulerProd_eq_tsum j k hs (canonPrimesLe P) hS_canon
  -- Map each `e : canonPrimesLe P → ℕ` to `φ e := canonRep (∏ π : canonPrimesLe P, π.1 ^ (e π))`.
  let φ : (canonPrimesLe P → ℕ) → CubicInt := fun e =>
    canonRep (∏ π ∈ canonPrimesLe P, π ^ (if h : π ∈ canonPrimesLe P then e ⟨π, h⟩ else 0))
  have hφ_inj : Function.Injective φ := by
    intro e₁ e₂ heq
    have h := canonRep_prod_pow_injective hS_canon heq
    funext ⟨π, hπ⟩
    simpa [hπ] using h π hπ
  have hφ_term : ∀ e : canonPrimesLe P → ℕ,
      (∏ π : canonPrimesLe P, (grossenchar j k π.1 * (π.1.norm.natAbs : ℂ) ^ (-s)) ^ (e π)) =
      grossenchar j k (φ e) * ((φ e).norm.natAbs : ℂ) ^ (-s) := by
    intro e
    have h := term_canonRep_prod_pow j k s hS_canon (fun π => if h : π ∈ canonPrimesLe P then e ⟨π, h⟩ else 0)
    dsimp only [φ]
    rw [h, ← Finset.prod_coe_sort (canonPrimesLe P)]
    apply Finset.prod_congr rfl
    intro ⟨π, hπ⟩ _
    simp [hπ]
  -- Define the finite subset `E_le` of exponents whose image lands in `fundDomainFinset P`.
  let ψ : CubicInt → (canonPrimesLe P → ℕ) := fun z ⟨π, _⟩ => canonMultiplicity π z
  let E_le : Finset (canonPrimesLe P → ℕ) := (fundDomainFinset (P : ℝ)).image ψ
  have hφ_ψ : ∀ z ∈ fundDomainFinset (P : ℝ), φ (ψ z) = z := by
    intro z hz
    dsimp only [φ, ψ]
    have h := eq_canonRep_prod_canonPrimesLe hz
    conv_rhs => rw [h]
    congr 1
    apply Finset.prod_congr rfl
    intro π hπ
    simp [hπ]
  have hE_le_sum : ∑ e ∈ E_le, (∏ π : canonPrimesLe P,
      (grossenchar j k π.1 * (π.1.norm.natAbs : ℂ) ^ (-s)) ^ (e π)) = SP := by
    rw [hSP_eq]
    dsimp only [E_le]
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro z hz
      rw [hφ_term (ψ z), hφ_ψ z hz]
    · intro z₁ hz₁ z₂ hz₂ heq
      have := congrArg φ heq
      rwa [hφ_ψ z₁ hz₁, hφ_ψ z₂ hz₂] at this
  have hdiff_E : ‖heckeFiniteEulerProd j k s (canonPrimesLe P) - SP‖ ≤
      (∑' n : ℕ, (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re)) -
      ∑ n ∈ Finset.range (P + 1), (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re) := by
    -- By `hE_hasSum`, the difference is the `tsum` over `e ∉ E_le`, whose norms are bounded by
    -- `∑' e ∉ E_le, ((φ e).norm.natAbs : ℝ) ^ (-s.re)`.
    have hE_summable : Summable (fun e : canonPrimesLe P → ℕ =>
        ∏ π : canonPrimesLe P, (grossenchar j k π.1 * (π.1.norm.natAbs : ℂ) ^ (-s)) ^ (e π)) :=
      hE_hasSum.summable
    have hE_norm_summable : Summable (fun e : canonPrimesLe P → ℕ =>
        ‖∏ π : canonPrimesLe P, (grossenchar j k π.1 * (π.1.norm.natAbs : ℂ) ^ (-s)) ^ (e π)‖) :=
      (hasSum_finset_prod_geometric_aux (canonPrimesLe P)
        (fun π => grossenchar j k π * (π.norm.natAbs : ℂ) ^ (-s))
        (fun π hπ => norm_eulerTerm_lt_one j k hs (hS_canon π hπ))).2
    have hdiff_eq : heckeFiniteEulerProd j k s (canonPrimesLe P) - SP =
        ∑' e : canonPrimesLe P → ℕ, if e ∈ E_le then (0 : ℂ) else
          ∏ π : canonPrimesLe P, (grossenchar j k π.1 * (π.1.norm.natAbs : ℂ) ^ (-s)) ^ (e π) := by
      rw [← hE_hasSum.tsum_eq, ← hE_le_sum]
      have hfin : Summable (fun e : canonPrimesLe P → ℕ => if e ∈ E_le then
          ∏ π : canonPrimesLe P, (grossenchar j k π.1 * (π.1.norm.natAbs : ℂ) ^ (-s)) ^ (e π) else 0) :=
        summable_of_ne_finset_zero (s := E_le) (fun e he => ite_eq_right he)
      have htsum_fin : (∑' e : canonPrimesLe P → ℕ, if e ∈ E_le then
          ∏ π : canonPrimesLe P, (grossenchar j k π.1 * (π.1.norm.natAbs : ℂ) ^ (-s)) ^ (e π) else 0) =
          ∑ e ∈ E_le, ∏ π : canonPrimesLe P, (grossenchar j k π.1 * (π.1.norm.natAbs : ℂ) ^ (-s)) ^ (e π) := by
        rw [tsum_eq_sum (s := E_le) (fun e he => ite_eq_right he)]
        exact Finset.sum_congr rfl fun e he => ite_eq_left he
      rw [← htsum_fin, ← hE_summable.tsum_sub hfin]
      congr 1; ext e; by_cases he : e ∈ E_le <;> simp [he]
    rw [hdiff_eq]
    have htail_e_summable : Summable (fun e : canonPrimesLe P → ℕ =>
        if e ∈ E_le then (0 : ℝ) else
          ‖∏ π : canonPrimesLe P, (grossenchar j k π.1 * (π.1.norm.natAbs : ℂ) ^ (-s)) ^ (e π)‖) := by
      refine Summable.of_nonneg_of_le (fun e => by split_ifs <;> positivity) ?_ hE_norm_summable
      intro e; split_ifs <;> [exact norm_nonneg _; exact le_rfl]
    have hstep1 : ‖∑' e : canonPrimesLe P → ℕ, if e ∈ E_le then (0 : ℂ) else
          ∏ π : canonPrimesLe P, (grossenchar j k π.1 * (π.1.norm.natAbs : ℂ) ^ (-s)) ^ (e π)‖ ≤
        ∑' e : canonPrimesLe P → ℕ, if e ∈ E_le then (0 : ℝ) else
          ‖∏ π : canonPrimesLe P, (grossenchar j k π.1 * (π.1.norm.natAbs : ℂ) ^ (-s)) ^ (e π)‖ := by
      refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
      · convert htail_e_summable using 1
        ext e; split_ifs <;> simp
      · congr 1; ext e; split_ifs <;> simp
    -- Bound the `tsum` over `e ∉ E_le` by `∑_{n > P} idealNormCount n * n^(-s.re)` via finite sums.
    have hstep2 : (∑' e : canonPrimesLe P → ℕ, if e ∈ E_le then (0 : ℝ) else
          ‖∏ π : canonPrimesLe P, (grossenchar j k π.1 * (π.1.norm.natAbs : ℂ) ^ (-s)) ^ (e π)‖) ≤
        (∑' n : ℕ, (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re)) -
        ∑ n ∈ Finset.range (P + 1), (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re) := by
      -- For every finite set `F` of exponents, the finite sum over `F` is `≤` the tail of `idealNormCount`.
      have htsum_tailR : (∑' n : ℕ, if n ∈ Finset.range (P + 1) then (0 : ℝ) else
            (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re)) =
          (∑' n : ℕ, (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re)) -
          ∑ n ∈ Finset.range (P + 1), (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re) := by
        have hsum_finR : Summable (fun n : ℕ => if n ∈ Finset.range (P + 1) then
            (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re) else 0) :=
          summable_of_ne_finset_zero (s := Finset.range (P + 1)) (fun n hn => ite_eq_right hn)
        have htsum_finR : (∑' n : ℕ, if n ∈ Finset.range (P + 1) then
            (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re) else 0) =
            ∑ n ∈ Finset.range (P + 1), (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re) := by
          rw [tsum_eq_sum (s := Finset.range (P + 1)) (fun n hn => ite_eq_right hn)]
          exact Finset.sum_congr rfl fun n hn => ite_eq_left hn
        rw [← htsum_finR, ← hsum_abs.tsum_sub hsum_finR]
        congr 1; ext n; by_cases hn : n ∈ Finset.range (P + 1) <;> simp [hn]
      rw [← htsum_tailR]
      have hsum_tail_abs : Summable (fun n : ℕ =>
          if n ∈ Finset.range (P + 1) then (0 : ℝ) else (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re)) := by
        refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) ?_ hsum_abs
        intro n; split_ifs <;> [positivity; exact le_rfl]
      refine htail_e_summable.tsum_le_of_sum_le fun F => ?_
      -- Every `e ∈ F \ E_le` maps injectively to `φ e` with `inFundDomain (φ e)` and `(φ e).norm.natAbs > P`.
      set F' := F.filter (fun e => e ∉ E_le)
      have hsum_F : ∑ e ∈ F, (if e ∈ E_le then (0 : ℝ) else
            ‖∏ π : canonPrimesLe P, (grossenchar j k π.1 * (π.1.norm.natAbs : ℂ) ^ (-s)) ^ (e π)‖) =
          ∑ e ∈ F', ((φ e).norm.natAbs : ℝ) ^ (-s.re) := by
        rw [← Finset.sum_filter_add_sum_filter_not F (fun e => e ∈ E_le)]
        have h0 : ∑ e ∈ F.filter (fun e => e ∈ E_le), (if e ∈ E_le then (0 : ℝ) else
            ‖∏ π : canonPrimesLe P, (grossenchar j k π.1 * (π.1.norm.natAbs : ℂ) ^ (-s)) ^ (e π)‖) = 0 := by
          apply Finset.sum_eq_zero; intro e he; rw [ite_eq_left (Finset.mem_filter.mp he).2]
        rw [h0, zero_add]
        apply Finset.sum_congr rfl
        intro e he
        have he_not : e ∉ E_le := (Finset.mem_filter.mp he).2
        rw [ite_eq_right he_not, hφ_term e]
        have hφ_ne : φ e ≠ 0 := by
          dsimp only [φ]
          refine canonRep_ne_zero (Finset.prod_ne_zero_iff.mpr fun π hπ => ?_)
          exact pow_ne_zero _ (hS_canon π hπ).2.ne_zero
        have hφ_pos : (0 : ℝ) < ((φ e).norm.natAbs : ℝ) := by
          have : (φ e).norm ≠ 0 := mt (CubicInt.norm_eq_zero_iff _).mp hφ_ne
          positivity
        rw [norm_mul, norm_grossenchar j k hφ_ne, one_mul, ← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos hφ_pos, Complex.neg_re]
      rw [hsum_F]
      -- Group `F'` by `n = (φ e).norm.natAbs` inside `Nset = F'.image (fun e => (φ e).norm.natAbs)`.
      set Nset := F'.image (fun e => (φ e).norm.natAbs)
      have hgroup : ∑ e ∈ F', ((φ e).norm.natAbs : ℝ) ^ (-s.re) ≤
          ∑ n ∈ Nset, if n ∈ Finset.range (P + 1) then (0 : ℝ) else
            (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun e => (φ e).norm.natAbs)
            (fun e he => Finset.mem_image_of_mem (fun e => (φ e).norm.natAbs) he)]
        apply Finset.sum_le_sum
        intro n hn
        have hgtP : n ∉ Finset.range (P + 1) := by
          rcases Finset.mem_image.mp hn with ⟨e, heF', rfl⟩
          have he_not : e ∉ E_le := (Finset.mem_filter.mp heF').2
          intro hmem
          have hleP : (φ e).norm.natAbs ≤ P := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
          have hφ_dom : inFundDomain (φ e) := by
            dsimp only [φ]
            refine canonRep_inFundDomain (Finset.prod_ne_zero_iff.mpr fun π hπ => ?_)
            exact pow_ne_zero _ (hS_canon π hπ).2.ne_zero
          have hpos : 0 < (φ e).norm := norm_pos_of_inFundDomain hφ_dom
          have hleZ : (φ e).norm ≤ (P : ℤ) := by omega
          have hφ_mem : φ e ∈ fundDomainFinset (P : ℝ) :=
            mem_fundDomainFinset.mpr ⟨hφ_dom, by exact_mod_cast hleZ⟩
          have he_eq : e = ψ (φ e) := hφ_inj (hφ_ψ (φ e) hφ_mem).symm
          exact he_not (he_eq ▸ Finset.mem_image_of_mem ψ hφ_mem)
        rw [ite_eq_right hgtP]
        have hconst : ∑ e ∈ F'.filter (fun e => (φ e).norm.natAbs = n), ((φ e).norm.natAbs : ℝ) ^ (-s.re) =
            ((F'.filter (fun e => (φ e).norm.natAbs = n)).card : ℝ) * (n : ℝ) ^ (-s.re) := by
          rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.mp he).2]),
              Finset.sum_const, nsmul_eq_mul]
        rw [hconst]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hcard : (F'.filter (fun e => (φ e).norm.natAbs = n)).card ≤ idealNormCount n := by
          unfold idealNormCount
          have hsub : (F'.filter (fun e => (φ e).norm.natAbs = n)).image φ ⊆ idealNormFinset n := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨e, he, rfl⟩
            have hnorm_n : (φ e).norm.natAbs = n := (Finset.mem_filter.mp he).2
            have hφ_dom : inFundDomain (φ e) := by
              dsimp only [φ]
              refine canonRep_inFundDomain (Finset.prod_ne_zero_iff.mpr fun π hπ => ?_)
              exact pow_ne_zero _ (hS_canon π hπ).2.ne_zero
            have hpos : 0 < (φ e).norm := norm_pos_of_inFundDomain hφ_dom
            have hleZ : (φ e).norm ≤ (n : ℤ) := by omega
            exact Finset.mem_filter.mpr ⟨mem_fundDomainFinset.mpr ⟨hφ_dom, by exact_mod_cast hleZ⟩, hnorm_n⟩
          calc (F'.filter (fun e => (φ e).norm.natAbs = n)).card
              = ((F'.filter (fun e => (φ e).norm.natAbs = n)).image φ).card :=
                (Finset.card_image_of_injective _ hφ_inj).symm
            _ ≤ (idealNormFinset n).card := Finset.card_le_card hsub
        exact_mod_cast hcard
      exact hgroup.trans (hsum_tail_abs.sum_le_tsum Nset (fun _ _ => by split_ifs <;> positivity))
    exact hstep1.trans hstep2
  -- Combine `hdiff_E` and `hdiff_L` via triangle inequality!
  have htri : ‖heckeFiniteEulerProd j k s (canonPrimesLe P) - heckeL j k s‖ ≤
      ‖heckeFiniteEulerProd j k s (canonPrimesLe P) - SP‖ + ‖heckeL j k s - SP‖ := by
    calc ‖heckeFiniteEulerProd j k s (canonPrimesLe P) - heckeL j k s‖
        = ‖(heckeFiniteEulerProd j k s (canonPrimesLe P) - SP) - (heckeL j k s - SP)‖ := by ring_nf
      _ ≤ ‖heckeFiniteEulerProd j k s (canonPrimesLe P) - SP‖ + ‖heckeL j k s - SP‖ := norm_sub_le _ _
  have htail_lt := hP0 P hP
  rw [Real.dist_eq, sub_zero] at htail_lt
  have htail_nn : 0 ≤ (∑' n : ℕ, (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re)) -
      ∑ n ∈ Finset.range (P + 1), (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re) := by
    have := hsum_abs.sum_le_tsum (Finset.range (P + 1)) (fun _ _ => by positivity)
    linarith
  rw [abs_of_nonneg htail_nn] at htail_lt
  linarith

/-! ### 3. Exponential Logarithm, 3-4-1 Inequality, and Nonvanishing on `{Re(s) = 1}` -/

/-- Local logarithmic series `-log(1 - ν_{(j,k)}(π) * N(π)^(-s))` at a canonical prime `π`. -/
def heckeLogTerm (j k : ℤ) (s : ℂ) (π : CubicInt) : ℂ :=
  ∑' m : ℕ, (grossenchar j k π * (π.norm.natAbs : ℂ) ^ (-s)) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)

/-- For any `w : ℂ` with `‖w‖ < 1`, `exp (∑' m, w^(m+1) / (m+1)) = (1 - w)⁻¹`. -/
private lemma exp_tsum_pow_div_eq_inv_one_sub {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.exp (∑' m : ℕ, w ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) = (1 - w)⁻¹ := by
  have hlog : HasSum (fun m : ℕ => w ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) (-Complex.log (1 - w)) := by
    simpa [Nat.cast_add, Nat.cast_one] using Complex.hasSum_taylorSeries_neg_log' hw
  rw [hlog.tsum_eq, Complex.exp_neg]
  have hne : (1 : ℂ) - w ≠ 0 := by
    intro h
    have hw1 : w = 1 := by linear_combination -h
    rw [hw1, norm_one] at hw
    linarith
  rw [Complex.exp_log hne]

lemma exp_heckeLogTerm (j k : ℤ) {s : ℂ} (hs : 1 < s.re)
    {π : CubicInt} (hπ : isCanonPrime π) :
    Complex.exp (heckeLogTerm j k s π) = heckeEulerFactor j k s π :=
  exp_tsum_pow_div_eq_inv_one_sub (norm_eulerTerm_lt_one j k hs hπ)

lemma heckeFiniteEulerProd_eq_exp_sum (j k : ℤ) {s : ℂ} (hs : 1 < s.re)
    (S : Finset CubicInt) (hS : ∀ π ∈ S, isCanonPrime π) :
    heckeFiniteEulerProd j k s S = Complex.exp (∑ π ∈ S, heckeLogTerm j k s π) := by
  unfold heckeFiniteEulerProd
  rw [Complex.exp_sum]
  exact Finset.prod_congr rfl fun π hπ => (exp_heckeLogTerm j k hs (hS π hπ)).symm

/-- Nonvanishing of `heckeL j k s` on the entire half-plane `{Re(s) > 1}`. -/
theorem heckeL_ne_zero_of_re_gt_one (j k : ℤ) {s : ℂ} (hs : 1 < s.re) :
    heckeL j k s ≠ 0 := by
  classical
  -- Bound `‖heckeLogTerm j k s π‖ ≤ 2 * N(π)^(-s.re)` for all canonical primes `π`.
  have hterm_le : ∀ π : CubicInt, isCanonPrime π →
      ‖heckeLogTerm j k s π‖ ≤ 2 * (π.norm.natAbs : ℝ) ^ (-s.re) := by
    intro π hπ
    set w : ℂ := grossenchar j k π * (π.norm.natAbs : ℂ) ^ (-s)
    have hgt1 : 1 < π.norm.natAbs := norm_natAbs_gt_one_of_isCanonPrime hπ
    have hpos : (0 : ℝ) < (π.norm.natAbs : ℝ) := by positivity
    have hnorm_w : ‖w‖ = (π.norm.natAbs : ℝ) ^ (-s.re) := by
      dsimp only [w]
      rw [norm_mul, norm_grossenchar j k hπ.2.ne_zero, one_mul, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
    have hw_le_half : ‖w‖ ≤ 1 / 2 := by
      rw [hnorm_w]
      have hge2 : (2 : ℝ) ≤ (π.norm.natAbs : ℝ) := by exact_mod_cast hgt1
      calc (π.norm.natAbs : ℝ) ^ (-s.re)
          ≤ (2 : ℝ) ^ (-s.re) := Real.rpow_le_rpow_of_nonpos (by norm_num) hge2 (by linarith)
        _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 2 := by norm_num
    have hw_lt1 : ‖w‖ < 1 := by linarith
    have hgeom : Summable (fun m : ℕ => ‖w‖ * ‖w‖ ^ m) :=
      (summable_geometric_of_lt_one (norm_nonneg w) hw_lt1).mul_left ‖w‖
    have hsum_norm : Summable (fun m : ℕ => ‖w ^ (m + 1) / ((m + 1 : ℕ) : ℂ)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hgeom
      intro m
      rw [norm_div, norm_pow, pow_succ', Complex.norm_natCast]
      have hge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      exact div_le_self (by positivity) hge1
    have htsum_le : ‖heckeLogTerm j k s π‖ ≤ ∑' m : ℕ, ‖w‖ * ‖w‖ ^ m := by
      unfold heckeLogTerm
      refine (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum ?_ hgeom)
      intro m
      rw [norm_div, norm_pow, pow_succ', Complex.norm_natCast]
      have hge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      exact div_le_self (by positivity) hge1
    rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg w) hw_lt1] at htsum_le
    have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    calc ‖heckeLogTerm j k s π‖
        ≤ ‖w‖ * (1 - ‖w‖)⁻¹ := htsum_le
      _ ≤ ‖w‖ * 2 := mul_le_mul_of_nonneg_left hinv (norm_nonneg w)
      _ = 2 * (π.norm.natAbs : ℝ) ^ (-s.re) := by rw [hnorm_w]; ring
  -- Uniform lower bound `‖heckeFiniteEulerProd j k s (canonPrimesLe P)‖ ≥ exp(-B)`.
  set B : ℝ := 2 * ∑' n : ℕ, (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re)
  have hlow : ∀ P : ℕ, Real.exp (-B) ≤ ‖heckeFiniteEulerProd j k s (canonPrimesLe P)‖ := by
    intro P
    have hS : ∀ π ∈ canonPrimesLe P, isCanonPrime π := fun π hπ => (mem_canonPrimesLe.mp hπ).1
    rw [heckeFiniteEulerProd_eq_exp_sum j k hs (canonPrimesLe P) hS, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre_ge : -‖∑ π ∈ canonPrimesLe P, heckeLogTerm j k s π‖ ≤
        (∑ π ∈ canonPrimesLe P, heckeLogTerm j k s π).re := by
      have := Complex.abs_re_le_norm (∑ π ∈ canonPrimesLe P, heckeLogTerm j k s π)
      linarith [(abs_le.mp this).1]
    have hsum_le_B : ‖∑ π ∈ canonPrimesLe P, heckeLogTerm j k s π‖ ≤ B := by
      calc ‖∑ π ∈ canonPrimesLe P, heckeLogTerm j k s π‖
          ≤ ∑ π ∈ canonPrimesLe P, ‖heckeLogTerm j k s π‖ := norm_sum_le _ _
        _ ≤ ∑ π ∈ canonPrimesLe P, 2 * (π.norm.natAbs : ℝ) ^ (-s.re) :=
            Finset.sum_le_sum fun π hπ => hterm_le π (hS π hπ)
        _ = 2 * ∑ π ∈ canonPrimesLe P, (π.norm.natAbs : ℝ) ^ (-s.re) := by rw [← Finset.mul_sum]
        _ ≤ 2 * ∑ z ∈ fundDomainFinset (P : ℝ), (z.norm.natAbs : ℝ) ^ (-s.re) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) (by norm_num)
            intro π hπ
            exact (Finset.mem_filter.mp hπ).1
        _ = 2 * ∑ n ∈ Finset.Icc 1 P, (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re) := by
            congr 1
            have hbi : (Finset.Icc 1 P).biUnion idealNormFinset = fundDomainFinset (P : ℝ) := by
              ext z
              simp only [Finset.mem_biUnion, Finset.mem_Icc, idealNormFinset, Finset.mem_filter,
                mem_fundDomainFinset]
              constructor
              · rintro ⟨n, ⟨_, hnP⟩, ⟨hdom, _⟩, hnorm⟩
                refine ⟨hdom, ?_⟩
                have hpos : 0 < z.norm := norm_pos_of_inFundDomain hdom
                have heq : (z.norm : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : z.norm = (n : ℤ))
                rw [heq]; exact_mod_cast hnP
              · rintro ⟨hdom, hle⟩
                have hpos : 0 < z.norm := norm_pos_of_inFundDomain hdom
                have hleZ : z.norm ≤ (P : ℤ) := by exact_mod_cast hle
                have hna_pos : 1 ≤ z.norm.natAbs := by omega
                have hna_le : z.norm.natAbs ≤ P := by omega
                have hna_eq : (z.norm.natAbs : ℤ) = z.norm := Int.natAbs_of_nonneg hpos.le
                have hle_na : (z.norm : ℝ) ≤ (z.norm.natAbs : ℝ) := by rw [← Int.cast_natCast, hna_eq]
                exact ⟨z.norm.natAbs, ⟨hna_pos, hna_le⟩, ⟨hdom, hle_na⟩, rfl⟩
            rw [← hbi, Finset.sum_biUnion]
            · apply Finset.sum_congr rfl
              intro n _
              unfold idealNormCount
              rw [Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2]),
                  Finset.sum_const, nsmul_eq_mul]
            · intro m _ n _ hmn
              simp only [Function.onFun, Finset.disjoint_left, idealNormFinset, Finset.mem_filter]
              intro z hz1 hz2
              exact hmn (hz1.2.symm.trans hz2.2)
        _ ≤ B := by
            dsimp only [B]
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact (summable_idealNormCount_rpow hs).sum_le_tsum (Finset.Icc 1 P) (fun _ _ => by positivity)
    linarith
  have htend_norm := (tendsto_heckeFiniteEulerProd j k hs).norm
  have hge : Real.exp (-B) ≤ ‖heckeL j k s‖ :=
    ge_of_tendsto htend_norm (Filter.Eventually.of_forall hlow)
  have hpos : 0 < ‖heckeL j k s‖ := lt_of_lt_of_le (Real.exp_pos (-B)) hge
  exact norm_pos_iff.mp hpos

/-- Helper: real part of the `m`-th term of `heckeLogTerm` when `grossenchar j k π = exp (θ0 * I)`. -/
private lemma re_heckeLogTerm_term {j k : ℤ} {σ t θ0 : ℝ} {π : CubicInt}
    (hNpos : (0 : ℝ) < (π.norm.natAbs : ℝ))
    (hchi : grossenchar j k π = Complex.exp ((θ0 : ℂ) * I)) (m : ℕ) :
    ((grossenchar j k π * (π.norm.natAbs : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))) ^ (m + 1) /
      ((m + 1 : ℕ) : ℂ)).re =
    (π.norm.natAbs : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * σ) / ((m + 1 : ℕ) : ℝ) *
      Real.cos (((m + 1 : ℕ) : ℝ) * (θ0 - t * Real.log (π.norm.natAbs : ℝ))) := by
  set θ : ℝ := θ0 - t * Real.log (π.norm.natAbs : ℝ)
  have hcpow : (π.norm.natAbs : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) =
      (((π.norm.natAbs : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (((-t * Real.log (π.norm.natAbs : ℝ) : ℝ) : ℂ) * I) := by
    rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hNpos.ne')]
    rw [← Complex.ofReal_log hNpos.le, Real.rpow_def_of_pos hNpos, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hchi, hcpow]
  have hmul_exp : Complex.exp ((θ0 : ℂ) * I) *
      Complex.exp (((-t * Real.log (π.norm.natAbs : ℝ) : ℝ) : ℂ) * I) =
      Complex.exp ((θ : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; dsimp only [θ]; push_cast; ring
  have hbase : Complex.exp ((θ0 : ℂ) * I) *
      ((((π.norm.natAbs : ℝ) ^ (-σ) : ℝ) : ℂ) *
        Complex.exp (((-t * Real.log (π.norm.natAbs : ℝ) : ℝ) : ℂ) * I)) =
      ((((π.norm.natAbs : ℝ) ^ (-σ) : ℝ) : ℂ)) * Complex.exp ((θ : ℂ) * I) := by
    calc Complex.exp ((θ0 : ℂ) * I) *
          ((((π.norm.natAbs : ℝ) ^ (-σ) : ℝ) : ℂ) *
            Complex.exp (((-t * Real.log (π.norm.natAbs : ℝ) : ℝ) : ℂ) * I))
        = ((((π.norm.natAbs : ℝ) ^ (-σ) : ℝ) : ℂ)) *
            (Complex.exp ((θ0 : ℂ) * I) *
              Complex.exp (((-t * Real.log (π.norm.natAbs : ℝ) : ℝ) : ℂ) * I)) := by ring
      _ = ((((π.norm.natAbs : ℝ) ^ (-σ) : ℝ) : ℂ)) * Complex.exp ((θ : ℂ) * I) := by rw [hmul_exp]
  rw [hbase, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul, mul_div_right_comm,
      ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.re_ofReal_mul]
  have hexp_re : (Complex.exp ((((m + 1 : ℕ) : ℝ) : ℂ) * ((θ : ℂ) * I))).re =
      Real.cos (((m + 1 : ℕ) : ℝ) * θ) := by
    have hrew : ((((m + 1 : ℕ) : ℝ) : ℂ)) * ((θ : ℂ) * I) =
        ((((m + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [hrew, Complex.exp_ofReal_mul_I_re]
  rw [hexp_re, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  congr 2; congr 1; ring

/-- Helper: termwise 3-4-1 nonnegativity of `heckeLogTerm`. -/
private lemma three_four_one_heckeLogTerm (j k : ℤ) {σ : ℝ} (hσ : 1 < σ) (t : ℝ)
    {π : CubicInt} (hπ : isCanonPrime π) :
    0 ≤ 3 * (heckeLogTerm 0 0 (σ : ℂ) π).re +
        4 * (heckeLogTerm j k ((σ : ℂ) + (t : ℂ) * I) π).re +
        (heckeLogTerm (2 * j) (2 * k) ((σ : ℂ) + (2 * t : ℂ) * I) π).re := by
  have hπ_ne : π ≠ 0 := hπ.2.ne_zero
  have hgt1 : 1 < π.norm.natAbs := norm_natAbs_gt_one_of_isCanonPrime hπ
  have hNpos : (0 : ℝ) < (π.norm.natAbs : ℝ) := by positivity
  have hnorm_chi : ‖grossenchar j k π‖ = 1 := norm_grossenchar j k hπ_ne
  set θ0 : ℝ := Complex.arg (grossenchar j k π)
  have hchi_exp : grossenchar j k π = Complex.exp ((θ0 : ℂ) * I) := by
    have h := Complex.norm_mul_exp_arg_mul_I (grossenchar j k π)
    rw [hnorm_chi, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hchi2_exp : grossenchar (2 * j) (2 * k) π = Complex.exp (((2 * θ0 : ℝ) : ℂ) * I) := by
    have hadd : grossenchar (j + j) (k + k) π = grossenchar j k π * grossenchar j k π :=
      grossenchar_add_freq j k j k hπ_ne
    have h2j : (2 * j : ℤ) = j + j := by ring
    have h2k : (2 * k : ℤ) = k + k := by ring
    rw [h2j, h2k, hadd, hchi_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hchi0_exp : grossenchar 0 0 π = Complex.exp (((0 : ℝ) : ℂ) * I) := by
    rw [grossenchar_trivial]; simp [hπ_ne]
  have hsum_log : ∀ (j' k' : ℤ) (s' : ℂ), 1 < s'.re →
      Summable (fun m : ℕ => (grossenchar j' k' π * (π.norm.natAbs : ℂ) ^ (-s')) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) := by
    intro j' k' s' hs'
    have hlt := norm_eulerTerm_lt_one j' k' hs' hπ
    have hgeom := (summable_geometric_of_lt_one (norm_nonneg _) hlt).mul_left
      ‖grossenchar j' k' π * (π.norm.natAbs : ℂ) ^ (-s')‖
    rw [← summable_norm_iff]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hgeom
    intro m
    rw [norm_div, norm_pow, pow_succ', Complex.norm_natCast]
    exact div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos m)
  set f0 : ℕ → ℂ := fun m => (grossenchar 0 0 π * (π.norm.natAbs : ℂ) ^ (-(σ : ℂ))) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)
  set f1 : ℕ → ℂ := fun m => (grossenchar j k π * (π.norm.natAbs : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)
  set f2 : ℕ → ℂ := fun m => (grossenchar (2 * j) (2 * k) π * (π.norm.natAbs : ℂ) ^ (-((σ : ℂ) + (2 * t : ℂ) * I))) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)
  have hs0 : HasSum f0 (heckeLogTerm 0 0 (σ : ℂ) π) := (hsum_log 0 0 (σ : ℂ) (by simpa using hσ)).hasSum
  have hs1 : HasSum f1 (heckeLogTerm j k ((σ : ℂ) + (t : ℂ) * I) π) := (hsum_log j k ((σ : ℂ) + (t : ℂ) * I) (by simp [hσ])).hasSum
  have hs2 : HasSum f2 (heckeLogTerm (2 * j) (2 * k) ((σ : ℂ) + (2 * t : ℂ) * I) π) := (hsum_log (2 * j) (2 * k) ((σ : ℂ) + (2 * t : ℂ) * I) (by simp [hσ])).hasSum
  have hr0 : HasSum (fun m => 3 * (f0 m).re) (3 * (heckeLogTerm 0 0 (σ : ℂ) π).re) :=
    (Complex.hasSum_re hs0).mul_left 3
  have hr1 : HasSum (fun m => 4 * (f1 m).re) (4 * (heckeLogTerm j k ((σ : ℂ) + (t : ℂ) * I) π).re) :=
    (Complex.hasSum_re hs1).mul_left 4
  have hr2 : HasSum (fun m => (f2 m).re) (heckeLogTerm (2 * j) (2 * k) ((σ : ℂ) + (2 * t : ℂ) * I) π).re :=
    Complex.hasSum_re hs2
  have hr : HasSum (fun m => 3 * (f0 m).re + 4 * (f1 m).re + (f2 m).re)
      (3 * (heckeLogTerm 0 0 (σ : ℂ) π).re +
       4 * (heckeLogTerm j k ((σ : ℂ) + (t : ℂ) * I) π).re +
       (heckeLogTerm (2 * j) (2 * k) ((σ : ℂ) + (2 * t : ℂ) * I) π).re) :=
    (hr0.add hr1).add hr2
  refine hr.nonneg fun m => ?_
  set a : ℝ := (π.norm.natAbs : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * σ) / ((m + 1 : ℕ) : ℝ)
  set φ : ℝ := ((m + 1 : ℕ) : ℝ) * (θ0 - t * Real.log (π.norm.natAbs : ℝ))
  have h0 : (f0 m).re = a := by
    have := re_heckeLogTerm_term (j := 0) (k := 0) (σ := σ) (t := 0) (θ0 := 0) hNpos hchi0_exp m
    simpa [f0, a] using this
  have h1 : (f1 m).re = a * Real.cos φ :=
    re_heckeLogTerm_term (j := j) (k := k) (σ := σ) (t := t) (θ0 := θ0) hNpos hchi_exp m
  have h2 : (f2 m).re = a * Real.cos (2 * φ) := by
    have h2' := re_heckeLogTerm_term (j := 2 * j) (k := 2 * k) (σ := σ) (t := 2 * t) (θ0 := 2 * θ0) hNpos hchi2_exp m
    have h2eq : ((m + 1 : ℕ) : ℝ) * (2 * θ0 - 2 * t * Real.log (π.norm.natAbs : ℝ)) = 2 * φ := by
      dsimp only [φ]; ring
    rw [h2eq] at h2'
    have h2cast : ((σ : ℂ) + (2 * t : ℂ) * I) = ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) := by push_cast; rfl
    dsimp only [f2]; rw [h2cast]; exact h2'
  rw [h0, h1, h2]
  have hfact : 3 * a + 4 * (a * Real.cos φ) + a * Real.cos (2 * φ) =
      a * (3 + 4 * Real.cos φ + Real.cos (2 * φ)) := by ring
  rw [hfact]
  exact mul_nonneg (by dsimp only [a]; positivity) (three_four_one_trig φ)

/-- **3-4-1 Inequality for Hecke L-Functions of `Q(2^(1/3))`**:
    For all `σ > 1`, `t : ℝ`, and `j k : ℤ`,
    `1 ≤ ‖ζ_K(σ)‖^3 * ‖L(σ + it, ν_{j,k})‖^4 * ‖L(σ + 2it, ν_{2j,2k})‖`. -/
theorem heckeL_three_four_one (j k : ℤ) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖dedekindZetaCubic (σ : ℂ)‖ ^ 3 *
        ‖heckeL j k ((σ : ℂ) + (t : ℂ) * I)‖ ^ 4 *
        ‖heckeL (2 * j) (2 * k) ((σ : ℂ) + (2 * t : ℂ) * I)‖ := by
  have hP_ge : ∀ P : ℕ,
      1 ≤ ‖heckeFiniteEulerProd 0 0 (σ : ℂ) (canonPrimesLe P)‖ ^ 3 *
          ‖heckeFiniteEulerProd j k ((σ : ℂ) + (t : ℂ) * I) (canonPrimesLe P)‖ ^ 4 *
          ‖heckeFiniteEulerProd (2 * j) (2 * k) ((σ : ℂ) + (2 * t : ℂ) * I) (canonPrimesLe P)‖ := by
    intro P
    have hS : ∀ π ∈ canonPrimesLe P, isCanonPrime π := fun π hπ => (mem_canonPrimesLe.mp hπ).1
    rw [heckeFiniteEulerProd_eq_exp_sum 0 0 (by simpa using hσ) (canonPrimesLe P) hS,
        heckeFiniteEulerProd_eq_exp_sum j k (by simp [hσ]) (canonPrimesLe P) hS,
        heckeFiniteEulerProd_eq_exp_sum (2 * j) (2 * k) (by simp [hσ]) (canonPrimesLe P) hS,
        Complex.norm_exp, Complex.norm_exp, Complex.norm_exp,
        ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    apply Real.one_le_exp
    simp only [Complex.re_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro π hπ
    have h341 := three_four_one_heckeLogTerm j k hσ t (hS π hπ)
    push_cast; linarith
  have ht0 := ((tendsto_heckeFiniteEulerProd 0 0 (s := (σ : ℂ)) (by simpa using hσ)).norm).pow 3
  have ht1 := ((tendsto_heckeFiniteEulerProd j k (s := (σ : ℂ) + (t : ℂ) * I) (by simp [hσ])).norm).pow 4
  have ht2 := (tendsto_heckeFiniteEulerProd (2 * j) (2 * k) (s := (σ : ℂ) + (2 * t : ℂ) * I) (by simp [hσ])).norm
  have hprod := (ht0.mul ht1).mul ht2
  exact ge_of_tendsto hprod (Filter.Eventually.of_forall hP_ge)

/-- Meromorphic continuation of `ζ_K(s)` to `{Re(s) > 2/3}` with a simple pole at `s = 1`. -/
def dedekindZetaCubicExt (s : ℂ) : ℂ :=
  (gamma0 : ℂ) * riemannZeta s + dedekindZetaSubZeta s

lemma dedekindZetaCubicExt_eq_of_re_gt_one {s : ℂ} (hs : 1 < s.re) :
    dedekindZetaCubicExt s = dedekindZetaCubic s :=
  (dedekindZetaCubic_eq_gamma0_riemannZeta_add hs).symm

/-- Holomorphicity of `dedekindZetaCubicExt` at every `s` with `2/3 < s.re` and `s ≠ 1`. -/
theorem differentiableAt_dedekindZetaCubicExt {s : ℂ} (hs : (2 : ℝ) / 3 < s.re) (hne : s ≠ 1) :
    DifferentiableAt ℂ dedekindZetaCubicExt s := by
  unfold dedekindZetaCubicExt
  have h1 : DifferentiableAt ℂ (fun w => (gamma0 : ℂ) * riemannZeta w) s :=
    (differentiableAt_const _).mul (differentiableAt_riemannZeta hne)
  have hU_open : IsOpen {w : ℂ | (2 : ℝ) / 3 < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h2 : DifferentiableAt ℂ dedekindZetaSubZeta s :=
    differentiableOn_dedekindZetaSubZeta.differentiableAt (hU_open.mem_nhds hs)
  exact h1.add h2

/-- **Nonvanishing of `ζ_K(1 + it)` on the 1-line (`t ≠ 0`)**. -/
theorem dedekindZetaCubicExt_ne_zero_on_one_line {t : ℝ} (ht : t ≠ 0) :
    dedekindZetaCubicExt (1 + (t : ℂ) * I) ≠ 0 := by
  intro hzero
  have h1t_ne1 : (1 : ℂ) + (t : ℂ) * I ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    exact ht him
  have h2t_ne1 : (1 : ℂ) + (2 * t : ℂ) * I ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    exact ht him
  have hdiff1 : DifferentiableAt ℂ dedekindZetaCubicExt (1 + (t : ℂ) * I) :=
    differentiableAt_dedekindZetaCubicExt (by simp; norm_num) h1t_ne1
  have hcont2 : ContinuousAt dedekindZetaCubicExt (1 + (2 * t : ℂ) * I) :=
    (differentiableAt_dedekindZetaCubicExt (by simp; norm_num) h2t_ne1).continuousAt
  -- Take sequence `σ_n = 1 + 1 / (n + 1)` tending to `1⁺`.
  let σseq : ℕ → ℝ := fun n => 1 + 1 / ((n + 1 : ℕ) : ℝ)
  have hσ_gt1 : ∀ n : ℕ, 1 < σseq n := by
    intro n; dsimp only [σseq]; linarith [show (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) by positivity]
  have hσ_tend : Filter.Tendsto σseq Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [σseq] using tendsto_const_nhds.add hinv
  have hδ_tend : Filter.Tendsto (fun n : ℕ => σseq n - 1) Filter.atTop (nhds 0) := by
    simpa [sub_self] using hσ_tend.sub (tendsto_const_nhds (x := (1 : ℝ)))
  -- Limit 1: `(σ_n - 1) * ζ_K(σ_n) → gamma0`.
  have hlim_pole : Filter.Tendsto (fun n : ℕ => ((σseq n - 1 : ℝ) : ℂ) * dedekindZetaCubicExt (σseq n : ℂ))
      Filter.atTop (nhds (gamma0 : ℂ)) := by
    have hσC_tend : Filter.Tendsto (fun n : ℕ => (σseq n : ℂ)) Filter.atTop (nhdsWithin 1 {1}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(Complex.continuous_ofReal.tendsto 1).comp hσ_tend, Filter.Eventually.of_forall fun n => ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith [hσ_gt1 n]
    have hzeta_res : Filter.Tendsto (fun n : ℕ => ((σseq n : ℂ) - 1) * riemannZeta (σseq n : ℂ))
        Filter.atTop (nhds 1) :=
      riemannZeta_residue_one.comp hσC_tend
    have hsub_cont : ContinuousAt dedekindZetaSubZeta 1 := by
      have hU_open : IsOpen {w : ℂ | (2 : ℝ) / 3 < w.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      exact (differentiableOn_dedekindZetaSubZeta.differentiableAt
        (hU_open.mem_nhds (by simp; norm_num))).continuousAt
    have hsub_tend : Filter.Tendsto (fun n : ℕ => ((σseq n - 1 : ℝ) : ℂ) * dedekindZetaSubZeta (σseq n : ℂ))
        Filter.atTop (nhds 0) := by
      have h1 := ((Complex.continuous_ofReal.tendsto 0).comp hδ_tend).mul
        (hsub_cont.tendsto.comp ((Complex.continuous_ofReal.tendsto 1).comp hσ_tend))
      simpa using h1
    have hmain := (hzeta_res.const_mul (gamma0 : ℂ)).add hsub_tend
    simp only [mul_one, add_zero] at hmain
    convert hmain using 1
    ext n; unfold dedekindZetaCubicExt; push_cast; ring
  -- Limit 2: `ζ_K(σ_n + it) / (σ_n - 1) → deriv dedekindZetaCubicExt (1 + it)`.
  have hlim_zero : Filter.Tendsto (fun n : ℕ =>
      dedekindZetaCubicExt ((σseq n : ℂ) + (t : ℂ) * I) / ((σseq n - 1 : ℝ) : ℂ))
      Filter.atTop (nhds (deriv dedekindZetaCubicExt (1 + (t : ℂ) * I))) := by
    have hδ_pos : ∀ n : ℕ, 0 < σseq n - 1 := fun n => by linarith [hσ_gt1 n]
    have hδC_tend : Filter.Tendsto (fun n : ℕ => ((σseq n - 1 : ℝ) : ℂ)) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(Complex.continuous_ofReal.tendsto 0).comp hδ_tend, Filter.Eventually.of_forall fun n => ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
      exact (hδ_pos n).ne'
    have hcomp := (hdiff1.hasDerivAt.tendsto_slope_zero).comp hδC_tend
    convert hcomp using 1
    ext n
    simp only [Function.comp_apply, smul_eq_mul, hzero, sub_zero, div_eq_inv_mul]
    congr 2; push_cast; ring
  -- Limit 3: `ζ_K(σ_n + 2it) → ζ_K(1 + 2it)`.
  have hlim_2t : Filter.Tendsto (fun n : ℕ => dedekindZetaCubicExt ((σseq n : ℂ) + (2 * t : ℂ) * I))
      Filter.atTop (nhds (dedekindZetaCubicExt (1 + (2 * t : ℂ) * I))) := by
    have harg : Filter.Tendsto (fun n : ℕ => (σseq n : ℂ) + (2 * t : ℂ) * I)
        Filter.atTop (nhds (1 + (2 * t : ℂ) * I)) := by
      simpa using ((Complex.continuous_ofReal.tendsto 1).comp hσ_tend).add tendsto_const_nhds
    exact hcont2.tendsto.comp harg
  -- Multiply all 4 norms: `((σ_n - 1)*‖ζ_K(σ_n)‖)^3 * (‖ζ_K(σ_n+it)‖/(σ_n-1))^4 * ‖ζ_K(σ_n+2it)‖ * (σ_n - 1) → 0`.
  have hprod_tend : Filter.Tendsto (fun n : ℕ =>
      ‖((σseq n - 1 : ℝ) : ℂ) * dedekindZetaCubicExt (σseq n : ℂ)‖ ^ 3 *
      ‖dedekindZetaCubicExt ((σseq n : ℂ) + (t : ℂ) * I) / ((σseq n - 1 : ℝ) : ℂ)‖ ^ 4 *
      ‖dedekindZetaCubicExt ((σseq n : ℂ) + (2 * t : ℂ) * I)‖ *
      (σseq n - 1)) Filter.atTop (nhds 0) := by
    have h := (((hlim_pole.norm.pow 3).mul (hlim_zero.norm.pow 4)).mul hlim_2t.norm).mul hδ_tend
    simpa using h
  -- Yet every term is `≥ 1` by `heckeL_three_four_one`!
  have hprod_ge1 : ∀ n : ℕ, 1 ≤
      ‖((σseq n - 1 : ℝ) : ℂ) * dedekindZetaCubicExt (σseq n : ℂ)‖ ^ 3 *
      ‖dedekindZetaCubicExt ((σseq n : ℂ) + (t : ℂ) * I) / ((σseq n - 1 : ℝ) : ℂ)‖ ^ 4 *
      ‖dedekindZetaCubicExt ((σseq n : ℂ) + (2 * t : ℂ) * I)‖ *
      (σseq n - 1) := by
    intro n
    have hδ_pos : 0 < σseq n - 1 := by linarith [hσ_gt1 n]
    have h341 := heckeL_three_four_one 0 0 (hσ_gt1 n) t
    have h0 : dedekindZetaCubicExt (σseq n : ℂ) = dedekindZetaCubic (σseq n : ℂ) :=
      dedekindZetaCubicExt_eq_of_re_gt_one (by simpa using hσ_gt1 n)
    have h1 : dedekindZetaCubicExt ((σseq n : ℂ) + (t : ℂ) * I) =
        heckeL 0 0 ((σseq n : ℂ) + (t : ℂ) * I) :=
      dedekindZetaCubicExt_eq_of_re_gt_one (by simp [hσ_gt1 n])
    have h2 : dedekindZetaCubicExt ((σseq n : ℂ) + (2 * t : ℂ) * I) =
        heckeL (2 * 0) (2 * 0) ((σseq n : ℂ) + (2 * t : ℂ) * I) := by
      rw [mul_zero]
      exact dedekindZetaCubicExt_eq_of_re_gt_one (by simp [hσ_gt1 n])
    rw [h0, h1, h2, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hδ_pos]
    have hcancel : ((σseq n - 1) * ‖dedekindZetaCubic (σseq n : ℂ)‖) ^ 3 *
        (‖heckeL 0 0 ((σseq n : ℂ) + (t : ℂ) * I)‖ / (σseq n - 1)) ^ 4 *
        ‖heckeL (2 * 0) (2 * 0) ((σseq n : ℂ) + (2 * t : ℂ) * I)‖ * (σseq n - 1) =
        ‖dedekindZetaCubic (σseq n : ℂ)‖ ^ 3 *
        ‖heckeL 0 0 ((σseq n : ℂ) + (t : ℂ) * I)‖ ^ 4 *
        ‖heckeL (2 * 0) (2 * 0) ((σseq n : ℂ) + (2 * t : ℂ) * I)‖ := by
      field_simp [hδ_pos.ne']
    rw [hcancel]
    exact h341
  have h1le0 : (1 : ℝ) ≤ 0 := ge_of_tendsto hprod_tend (Filter.Eventually.of_forall hprod_ge1)
  linarith

end

end HeathBrown2001

import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Arithmetic
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Torus
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Shared

/-!
# Vaughan Identity and Arithmetic Bounds in `Cyc5`

Proves:
* Möbius and von Mangoldt divisor-sum identities over primary divisors `cDivisors x`
* Linear counting, harmonic sum, and divisor mean-square bounds on `cPrimaryBall X`
* Pointwise and exponential-sum Vaughan decomposition of `primeExpSum z t0 t1 t2 t3`
  into Type Ia, Type Ib, and Type II sums with cutoff `U = V = ⌊N^(1/3)⌋₊`.
-/

namespace Cyc5Mitsui

open Complex Real Finset

/-! ### Section 1: Primary Unit Properties and Exact Quotients -/

lemma vaughan_isPrimary_one : IsPrimary (1 : Cyc5) := by
  refine ⟨one_ne_zero, ?_, ?_, ?_⟩
  · simp
  · simp only [map_one, norm_one, mul_one]
    nlinarith [phi_gt_one]
  · simp only [map_one, arg2Pi, Complex.arg_one, le_refl, ↓reduceIte]
    positivity

lemma vaughan_toPrimary_one : toPrimary (1 : Cyc5) = 1 :=
  toPrimary_eq_self vaughan_isPrimary_one

lemma vaughan_toPrimary_eq_one_iff {x : Cyc5} (hx : x ≠ 0) :
    toPrimary x = 1 ↔ IsUnit x := by
  constructor
  · intro h
    have hass := toPrimary_associated hx
    rw [h] at hass
    exact hass.isUnit_iff.mpr isUnit_one
  · intro hu
    have hass : Associated x 1 := associated_one_iff_isUnit.mpr hu
    rw [toPrimary_eq_of_associated hass, vaughan_toPrimary_one]

lemma vaughan_cDivisors_one : cDivisors (1 : Cyc5) = {1} := by
  ext d
  simp only [mem_cDivisors one_ne_zero, Finset.mem_singleton]
  constructor
  · rintro ⟨hd_prim, hd1⟩
    have hu : IsUnit d := isUnit_of_dvd_one hd1
    rw [← toPrimary_eq_self hd_prim, (vaughan_toPrimary_eq_one_iff hd_prim.1).mpr hu]
  · rintro rfl
    exact ⟨vaughan_isPrimary_one, dvd_refl 1⟩

lemma vaughan_cDivisors_of_isUnit {u : Cyc5} (hu : IsUnit u) :
    cDivisors u = {1} := by
  rw [cDivisors_of_associated (associated_one_iff_isUnit.mpr hu), vaughan_cDivisors_one]

lemma vaughan_one_mem_cDivisors {x : Cyc5} (hx : x ≠ 0) : (1 : Cyc5) ∈ cDivisors x :=
  (mem_cDivisors hx).mpr ⟨vaughan_isPrimary_one, one_dvd x⟩

lemma vaughan_toPrimary_mem_cDivisors {x : Cyc5} (hx : x ≠ 0) : toPrimary x ∈ cDivisors x :=
  (mem_cDivisors hx).mpr ⟨isPrimary_toPrimary hx, (toPrimary_associated hx).symm.dvd⟩

/-- Exact quotient `x / d` when `d ∣ x`, or `0` otherwise. -/
noncomputable def vaughan_cQuot (x d : Cyc5) : Cyc5 := by
  classical
  exact if h : d ∣ x then Classical.choose h else 0

lemma vaughan_mul_cQuot {x d : Cyc5} (hd : d ∣ x) :
    d * vaughan_cQuot x d = x := by
  classical
  simp only [vaughan_cQuot, dif_pos hd]
  exact (Classical.choose_spec hd).symm

lemma vaughan_cQuot_eq {x d q : Cyc5} (hd : d ≠ 0) (hq : d * q = x) :
    vaughan_cQuot x d = q := by
  have hdvd : d ∣ x := ⟨q, hq.symm⟩
  exact mul_left_cancel₀ hd ((vaughan_mul_cQuot hdvd).trans hq.symm)

lemma vaughan_cQuot_ne_zero {x d : Cyc5} (hx : x ≠ 0) (hd : d ∣ x) :
    vaughan_cQuot x d ≠ 0 := by
  intro h0
  have h := vaughan_mul_cQuot hd
  rw [h0, mul_zero] at h
  exact hx h.symm

lemma vaughan_cyc5Norm_mul_cQuot {x d : Cyc5} (hd : d ∣ x) :
    cyc5Norm d * cyc5Norm (vaughan_cQuot x d) = cyc5Norm x := by
  rw [← cyc5Norm_mul, vaughan_mul_cQuot hd]

lemma vaughan_cyc5Norm_cQuot {x d : Cyc5} (hd0 : d ≠ 0) (hd : d ∣ x) :
    cyc5Norm (vaughan_cQuot x d) = cyc5Norm x / cyc5Norm d := by
  have hpos := cyc5Norm_pos hd0
  rw [← vaughan_cyc5Norm_mul_cQuot hd, Nat.mul_div_right _ hpos]

lemma vaughan_cQuot_associated {x d1 d2 : Cyc5} (hx : x ≠ 0) (h1 : d1 ∣ x)
    (hass : Associated d1 d2) : Associated (vaughan_cQuot x d1) (vaughan_cQuot x d2) := by
  have h2 : d2 ∣ x := hass.dvd_iff_dvd_left.mp h1
  rcases hass with ⟨u, rfl⟩
  have hmul : d1 * vaughan_cQuot x d1 = d1 * ((u : Cyc5) * vaughan_cQuot x (d1 * u)) := by
    rw [vaughan_mul_cQuot h1, ← mul_assoc, vaughan_mul_cQuot h2]
  have hd1 : d1 ≠ 0 := fun h0 => hx (by rw [← vaughan_mul_cQuot h1, h0, zero_mul])
  have heq := mul_left_cancel₀ hd1 hmul
  exact ⟨u⁻¹, by rw [heq, mul_comm (u : Cyc5), mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]⟩

/-! ### Section 2: Möbius and von Mangoldt Divisor-Sum Identities -/

lemma vaughan_exists_prime_dvd {x : Cyc5} (hx0 : x ≠ 0) (hnu : ¬ IsUnit x) :
    ∃ p : Cyc5, IsPrimary p ∧ Prime p ∧ p ∣ x := by
  obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hx0
  have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  refine ⟨toPrimary p, isPrimary_toPrimary hp.ne_zero,
    (toPrimary_associated hp.ne_zero).prime hp,
    (toPrimary_associated hp.ne_zero).dvd_iff_dvd_left.mp hp_dvd⟩

lemma vaughan_cPrimeDivisors_empty_iff {x : Cyc5} (hx : x ≠ 0) :
    cPrimeDivisors x = ∅ ↔ IsUnit x := by
  constructor
  · intro hemp
    by_contra hnu
    obtain ⟨p, hp_prim, hp, hp_dvd⟩ := vaughan_exists_prime_dvd hx hnu
    have hmem : p ∈ cPrimeDivisors x := (mem_cPrimeDivisors hx).mpr ⟨hp_prim, hp, hp_dvd⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty p hmem
  · intro hu
    ext p
    simp only [mem_cPrimeDivisors hx, Finset.notMem_empty, iff_false]
    rintro ⟨_, hp, hp_dvd⟩
    exact hp.not_unit (isUnit_of_dvd_unit hp_dvd hu)

lemma vaughan_prod_primes_ne_zero {S : Finset Cyc5} (hS : ∀ p ∈ S, Prime p) :
    ∏ p ∈ S, p ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_ne_zero (hS a (Finset.mem_insert_self a s)).ne_zero
      (ih fun p hp => hS p (Finset.mem_insert_of_mem hp))

lemma vaughan_prod_primes_dvd {S : Finset Cyc5} {x : Cyc5}
    (hS : ∀ p ∈ S, IsPrimary p ∧ Prime p ∧ p ∣ x) : (∏ p ∈ S, p) ∣ x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha' := hS a (Finset.mem_insert_self a s)
    have hs_dvd : (∏ p ∈ s, p) ∣ x := ih fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : IsCoprime a (∏ p ∈ s, p) := by
      refine IsCoprime.prod_right fun p hp => ?_
      have hp' := hS p (Finset.mem_insert_of_mem hp)
      have hne : a ≠ p := fun heq => ha (heq ▸ hp)
      have hndvd : ¬ a ∣ p := by
        intro hd
        obtain ⟨c, hc⟩ := hd
        rcases hp'.2.1.irreducible.isUnit_or_isUnit hc with hu | hu
        · exact ha'.2.1.not_unit hu
        · have hass : Associated a p := ⟨hu.unit, by rw [hu.unit_spec]; exact hc.symm⟩
          have heq : a = p := by
            rw [← toPrimary_eq_self ha'.1, ← toPrimary_eq_self hp'.1]
            exact toPrimary_eq_of_associated hass
          exact hne heq
      exact ha'.2.1.irreducible.coprime_iff_not_dvd.mpr hndvd
    exact hcop.mul_dvd ha'.2.2 hs_dvd

lemma vaughan_prime_dvd_prod_iff {S : Finset Cyc5} {q : Cyc5}
    (hS : ∀ p ∈ S, IsPrimary p ∧ Prime p) (hq_prim : IsPrimary q) (hq : Prime q) :
    q ∣ ∏ p ∈ S, p ↔ q ∈ S := by
  classical
  constructor
  · intro hd
    have hex : ∃ p ∈ S, q ∣ p := by
      clear hS hq_prim
      induction S using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty] at hd
        exact absurd (isUnit_of_dvd_one hd) hq.not_isUnit
      | insert a s ha ih =>
        rw [Finset.prod_insert ha] at hd
        rcases hq.dvd_or_dvd hd with hqa | hqs
        · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
        · obtain ⟨p, hps, hqp⟩ := ih hqs
          exact ⟨p, Finset.mem_insert_of_mem hps, hqp⟩
    obtain ⟨p, hpS, hqp⟩ := hex
    have hp := hS p hpS
    obtain ⟨c, hc⟩ := hqp
    rcases hp.2.irreducible.isUnit_or_isUnit hc with hu | hu
    · exact absurd hu hq.not_unit
    · have hass : Associated q p := ⟨hu.unit, by rw [hu.unit_spec]; exact hc.symm⟩
      have heq : q = p := by
        rw [← toPrimary_eq_self hq_prim, ← toPrimary_eq_self hp.1]
        exact toPrimary_eq_of_associated hass
      exact heq ▸ hpS
  · intro hqS
    exact Finset.dvd_prod_of_mem _ hqS

lemma vaughan_squarefree_prod_primes {S : Finset Cyc5}
    (hS : ∀ p ∈ S, IsPrimary p ∧ Prime p) : Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha' := hS a (Finset.mem_insert_self a s)
    have hs' : ∀ p ∈ s, IsPrimary p ∧ Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hsq_s : Squarefree (∏ p ∈ s, p) := ih hs'
    have hndvd : ¬ a ∣ ∏ p ∈ s, p := by
      rw [vaughan_prime_dvd_prod_iff hs' ha'.1 ha'.2]; exact ha
    have hcop : IsCoprime a (∏ p ∈ s, p) :=
      ha'.2.irreducible.coprime_iff_not_dvd.mpr hndvd
    intro r hr
    by_contra hnu
    have hr0 : r ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hr
      exact mul_ne_zero ha'.2.ne_zero (vaughan_prod_primes_ne_zero fun p hp => (hs' p hp).2) (zero_dvd_iff.mp hr)
    obtain ⟨q, _, hq, hqr⟩ := vaughan_exists_prime_dvd hr0 hnu
    have hq2 : q * q ∣ a * ∏ p ∈ s, p := (mul_dvd_mul hqr hqr).trans hr
    have hq_ab : q ∣ a * ∏ p ∈ s, p := (dvd_mul_right q q).trans hq2
    rcases hq.dvd_or_dvd hq_ab with hqa | hqs
    · obtain ⟨c, hc⟩ := hqa
      rcases ha'.2.irreducible.isUnit_or_isUnit hc with hu | hu
      · exact hq.not_unit hu
      · have hass : Associated q a := ⟨hu.unit, by rw [hu.unit_spec]; exact hc.symm⟩
        have ha2 : a * a ∣ a * ∏ p ∈ s, p := (mul_dvd_mul hass.symm.dvd hass.symm.dvd).trans hq2
        have ha_dvd : a ∣ ∏ p ∈ s, p := (mul_dvd_mul_iff_left ha'.2.ne_zero).mp ha2
        exact hndvd ha_dvd
    · have hnd_a : ¬ q ∣ a := by
        intro hqa
        obtain ⟨c, hc⟩ := hqa
        rcases ha'.2.irreducible.isUnit_or_isUnit hc with hu | hu
        · exact hq.not_unit hu
        · have hass : Associated q a := ⟨hu.unit, by rw [hu.unit_spec]; exact hc.symm⟩
          exact hndvd (hass.symm.dvd.trans hqs)
      have hcop_qa : IsCoprime (q * q) a :=
        (hq.irreducible.coprime_iff_not_dvd.mpr hnd_a).mul_left
          (hq.irreducible.coprime_iff_not_dvd.mpr hnd_a)
      have hq2_s : q * q ∣ ∏ p ∈ s, p := hcop_qa.dvd_of_dvd_mul_left hq2
      exact hq.not_unit (hsq_s q hq2_s)

lemma vaughan_cPrimeDivisors_prod_primes {S : Finset Cyc5}
    (hS : ∀ p ∈ S, IsPrimary p ∧ Prime p) :
    cPrimeDivisors (∏ p ∈ S, p) = S := by
  have hne := vaughan_prod_primes_ne_zero fun p hp => (hS p hp).2
  ext q
  rw [mem_cPrimeDivisors hne]
  constructor
  · rintro ⟨hq_prim, hq, hqdvd⟩
    exact (vaughan_prime_dvd_prod_iff hS hq_prim hq).mp hqdvd
  · intro hqS
    exact ⟨(hS q hqS).1, (hS q hqS).2, Finset.dvd_prod_of_mem _ hqS⟩

lemma vaughan_associated_prod_cPrimeDivisors {d : Cyc5} (hd0 : d ≠ 0) (hsq : Squarefree d) :
    Associated d (∏ p ∈ cPrimeDivisors d, p) := by
  have hS : ∀ p ∈ cPrimeDivisors d, IsPrimary p ∧ Prime p ∧ p ∣ d := fun p hp =>
    (mem_cPrimeDivisors hd0).mp hp
  have hdvd : (∏ p ∈ cPrimeDivisors d, p) ∣ d := vaughan_prod_primes_dvd hS
  obtain ⟨c, hc⟩ := hdvd
  have hc_unit : IsUnit c := by
    by_contra hnu
    have hc0 : c ≠ 0 := by intro h0; rw [h0, mul_zero] at hc; exact hd0 hc
    obtain ⟨q, hq_prim, hq, hqc⟩ := vaughan_exists_prime_dvd hc0 hnu
    have hqd : q ∣ d := by rw [hc]; exact dvd_mul_of_dvd_right hqc _
    have hqS : q ∈ cPrimeDivisors d := (mem_cPrimeDivisors hd0).mpr ⟨hq_prim, hq, hqd⟩
    have hq_prod : q ∣ ∏ p ∈ cPrimeDivisors d, p := Finset.dvd_prod_of_mem _ hqS
    have hq2 : q * q ∣ d := by rw [hc]; exact mul_dvd_mul hq_prod hqc
    exact hq.not_unit (hsq q hq2)
  rcases hc_unit with ⟨u, rfl⟩
  refine ⟨u⁻¹, ?_⟩
  conv_lhs => rw [hc]
  rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

open scoped Classical in
/-- Fundamental Möbius divisor-sum identity over primary divisors `cDivisors x`. -/
theorem vaughan_sum_cMu_cDivisors {x : Cyc5} (hx : x ≠ 0) :
    ∑ d ∈ cDivisors x, cMu d = if IsUnit x then 1 else 0 := by
  classical
  have hfilter : ∑ d ∈ cDivisors x, cMu d =
      ∑ d ∈ (cDivisors x).filter Squarefree, cMu d := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := ((mem_cDivisors hx).mp hd).1.1
    by_cases hsq : Squarefree d
    · simp [hsq]
    · simp [cMu, hd0, hsq]
  rw [hfilter]
  let P := cPrimeDivisors x
  have hP : ∀ p ∈ P, IsPrimary p ∧ Prime p ∧ p ∣ x := fun p hp =>
    (mem_cPrimeDivisors hx).mp hp
  have hbij : ∑ d ∈ (cDivisors x).filter Squarefree, cMu d =
      ∑ S ∈ P.powerset, (-1 : ℤ) ^ S.card := by
    refine Finset.sum_bij'
      (fun d _ => cPrimeDivisors d)
      (fun S _ => toPrimary (∏ p ∈ S, p))
      ?_ ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter, mem_cDivisors hx] at hd
      rw [Finset.mem_powerset]
      intro p hp
      rw [mem_cPrimeDivisors hd.1.1.1] at hp
      exact (mem_cPrimeDivisors hx).mpr ⟨hp.1, hp.2.1, hp.2.2.trans hd.1.2⟩
    · intro S hS
      rw [Finset.mem_powerset] at hS
      have hS' : ∀ p ∈ S, IsPrimary p ∧ Prime p ∧ p ∣ x := fun p hp => hP p (hS hp)
      have hne := vaughan_prod_primes_ne_zero fun p hp => (hS' p hp).2.1
      have hass := toPrimary_associated hne
      rw [Finset.mem_filter, mem_cDivisors hx]
      refine ⟨⟨isPrimary_toPrimary hne, hass.symm.dvd.trans (vaughan_prod_primes_dvd hS')⟩,
        hass.squarefree_iff.mp (vaughan_squarefree_prod_primes fun p hp => ⟨(hS' p hp).1, (hS' p hp).2.1⟩)⟩
    · intro d hd
      rw [Finset.mem_filter, mem_cDivisors hx] at hd
      have hass := vaughan_associated_prod_cPrimeDivisors hd.1.1.1 hd.2
      rw [← toPrimary_eq_of_associated hass, toPrimary_eq_self hd.1.1]
    · intro S hS
      rw [Finset.mem_powerset] at hS
      have hS' : ∀ p ∈ S, IsPrimary p ∧ Prime p := fun p hp => ⟨(hP p (hS hp)).1, (hP p (hS hp)).2.1⟩
      have hne := vaughan_prod_primes_ne_zero fun p hp => (hS' p hp).2
      rw [← cPrimeDivisors_of_associated (toPrimary_associated hne),
        vaughan_cPrimeDivisors_prod_primes hS']
    · intro d hd
      rw [Finset.mem_filter, mem_cDivisors hx] at hd
      simp [cMu, hd.1.1.1, hd.2]
  rw [hbij]
  have hpow : ∑ S ∈ P.powerset, (-1 : ℤ) ^ S.card = (1 + (-1 : ℤ)) ^ P.card := by
    clear hbij hP hfilter
    induction P using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image (by
          intro x hx y hy hxy
          have hnx : a ∉ x := fun h => ha (Finset.mem_powerset.mp (Finset.mem_coe.mp hx) h)
          have hny : a ∉ y := fun h => ha (Finset.mem_powerset.mp (Finset.mem_coe.mp hy) h)
          rw [← Finset.erase_insert hnx, hxy, Finset.erase_insert hny])]
        have hcard : ∀ t ∈ s.powerset, (insert a t).card = t.card + 1 := by
          intro t ht
          have hna : a ∉ t := fun hat => ha (Finset.mem_powerset.mp ht hat)
          exact Finset.card_insert_of_notMem hna
        calc ∑ x ∈ s.powerset, (-1 : ℤ) ^ x.card + ∑ x ∈ s.powerset, (-1 : ℤ) ^ (insert a x).card
            = ∑ x ∈ s.powerset, (-1 : ℤ) ^ x.card + ∑ x ∈ s.powerset, (-1 : ℤ) * (-1 : ℤ) ^ x.card := by
                congr 1
                refine Finset.sum_congr rfl fun t ht => ?_
                rw [hcard t ht, pow_succ']
          _ = ∑ x ∈ s.powerset, (-1 : ℤ) ^ x.card + (-1 : ℤ) * ∑ x ∈ s.powerset, (-1 : ℤ) ^ x.card := by
                rw [Finset.mul_sum]
          _ = (1 + (-1 : ℤ)) * ∑ x ∈ s.powerset, (-1 : ℤ) ^ x.card := by ring
          _ = (1 + (-1 : ℤ)) * (1 + (-1 : ℤ)) ^ s.card := by rw [ih]
          _ = (1 + (-1 : ℤ)) ^ (insert a s).card := by rw [Finset.card_insert_of_notMem ha, pow_succ']
      · rw [Finset.disjoint_left]
        intro t ht1 ht2
        rw [Finset.mem_image] at ht2
        rcases ht2 with ⟨u, _, rfl⟩
        exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))
  rw [hpow]
  by_cases hu : IsUnit x
  · have hemp : P = ∅ := (vaughan_cPrimeDivisors_empty_iff hx).mpr hu
    simp [hu, hemp]
  · have hne : P ≠ ∅ := mt (vaughan_cPrimeDivisors_empty_iff hx).mp hu
    have hpos : 0 < P.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    simp [hu, zero_pow (Nat.ne_of_gt hpos)]

lemma vaughan_cLambda_of_isUnit {u : Cyc5} (hu : IsUnit u) : cLambda u = 0 := by
  classical
  unfold cLambda
  rw [dite_eq_right_iff]
  rintro ⟨p, k, hp, hk, hass⟩
  have hu' : IsUnit (p ^ k) := hass.isUnit_iff.mp hu
  exfalso
  exact hp.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self p (by omega)) hu')

lemma vaughan_cLambda_prime_pow {p : Cyc5} {k : ℕ} (hp : Prime p) (hk : 1 ≤ k) :
    cLambda (p ^ k) = Real.log (cyc5Norm p : ℝ) := by
  classical
  have hex : ∃ q : Cyc5, ∃ m : ℕ, Prime q ∧ 1 ≤ m ∧ Associated (p ^ k) (q ^ m) :=
    ⟨p, k, hp, hk, Associated.refl _⟩
  have hdef : cLambda (p ^ k) = Real.log (cyc5Norm (Classical.choose hex) : ℝ) := by
    unfold cLambda; simp only [hex, ↓reduceDIte]
  rw [hdef]
  obtain ⟨m, hq, hm, hass⟩ := Classical.choose_spec hex
  have hdvd : Classical.choose hex ∣ p :=
    hq.dvd_of_dvd_pow ((dvd_pow_self _ (by omega : m ≠ 0)).trans hass.symm.dvd)
  obtain ⟨c, hc⟩ := hdvd
  rcases hp.irreducible.isUnit_or_isUnit hc with hu | hu
  · exact absurd hu hq.not_unit
  · have hqp : Associated (Classical.choose hex) p := ⟨hu.unit, by rw [hu.unit_spec]; exact hc.symm⟩
    rw [cyc5Norm_of_associated hqp]

/-- Fundamental von Mangoldt divisor-sum identity `∑_{d ∣ x, primary} Λ(d) = log N(x)`. -/
theorem vaughan_sum_cLambda_cDivisors {x : Cyc5} (hx : x ≠ 0) :
    ∑ d ∈ cDivisors x, cLambda d = Real.log (cyc5Norm x : ℝ) := by
  classical
  -- Strong induction on cyc5Norm x
  suffices h : ∀ n : ℕ, ∀ x : Cyc5, x ≠ 0 → cyc5Norm x = n →
      ∑ d ∈ cDivisors x, cLambda d = Real.log (cyc5Norm x : ℝ) from h (cyc5Norm x) x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx hnx
    by_cases hu : IsUnit x
    · rw [vaughan_cDivisors_of_isUnit hu, Finset.sum_singleton,
        vaughan_cLambda_of_isUnit isUnit_one, (isUnit_iff_cyc5Norm_eq_one x).mp hu]
      simp
    · obtain ⟨p, hp_prim, hp, hp_dvd⟩ := vaughan_exists_prime_dvd hx hu
      have hp5 := five_le_cyc5Norm_of_prime hp
      -- Maximum multiplicity k ≥ 1 of p dividing x
      have hbd : ∀ m : ℕ, p ^ m ∣ x → m ≤ cyc5Norm x := by
        intro m hm
        obtain ⟨c, hc⟩ := hm
        have hc0 : c ≠ 0 := by intro h0; rw [h0, mul_zero] at hc; exact hx hc
        have hle : cyc5Norm p ^ m ≤ cyc5Norm x := by
          rw [hc, cyc5Norm_mul, cyc5Norm_pow]
          exact Nat.le_mul_of_pos_right _ (cyc5Norm_pos hc0)
        exact le_of_lt (calc m < 2 ^ m := Nat.lt_two_pow_self
          _ ≤ 5 ^ m := Nat.pow_le_pow_left (by decide) m
          _ ≤ cyc5Norm p ^ m := Nat.pow_le_pow_left hp5 m
          _ ≤ cyc5Norm x := hle)
      let S := (Finset.range (cyc5Norm x + 1)).filter (fun m => p ^ m ∣ x)
      have hS_ne : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (by have := hbd 1 (by simpa using hp_dvd); omega), by simpa using hp_dvd⟩⟩
      let k := S.max' hS_ne
      have hk_mem : k ∈ S := Finset.max'_mem S hS_ne
      have hk_dvd : p ^ k ∣ x := (Finset.mem_filter.mp hk_mem).2
      have hk1 : 1 ≤ k := Finset.le_max' S 1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (by have := hbd 1 (by simpa using hp_dvd); omega), by simpa using hp_dvd⟩)
      have hk_max : ¬ p ^ (k + 1) ∣ x := by
        intro h
        have hle := hbd (k + 1) h
        have hmem : k + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩
        have := Finset.le_max' S (k + 1) hmem
        omega
      let y := vaughan_cQuot x (p ^ k)
      have hxy : p ^ k * y = x := vaughan_mul_cQuot hk_dvd
      have hy0 : y ≠ 0 := vaughan_cQuot_ne_zero hx hk_dvd
      have hpy : ¬ p ∣ y := by
        intro hd
        obtain ⟨c, hc⟩ := hd
        apply hk_max
        refine ⟨c, ?_⟩
        rw [← hxy, hc, pow_succ, mul_assoc]
      have hny_lt : cyc5Norm y < n := by
        rw [← hnx, ← hxy, cyc5Norm_mul, cyc5Norm_pow]
        have hpk : 1 < cyc5Norm p ^ k := by
          calc 1 < 5 := by decide
            _ = 5 ^ 1 := by ring
            _ ≤ 5 ^ k := Nat.pow_le_pow_right (by decide) hk1
            _ ≤ cyc5Norm p ^ k := Nat.pow_le_pow_left hp5 k
        have hypos := cyc5Norm_pos hy0
        nlinarith
      -- Partition cDivisors x into {d : ¬ p ∣ d} and {d : p ∣ d}
      rw [← Finset.sum_filter_add_sum_filter_not (cDivisors x) (fun d => p ∣ d)]
      -- Part 1: {d ∈ cDivisors x | ¬ p ∣ d} = cDivisors y
      have hpart1 : (cDivisors x).filter (fun d => ¬ p ∣ d) = cDivisors y := by
        ext d
        simp only [Finset.mem_filter, mem_cDivisors hx, mem_cDivisors hy0]
        constructor
        · rintro ⟨⟨hd_prim, hdx⟩, hnd⟩
          refine ⟨hd_prim, ?_⟩
          have hcop : IsCoprime d (p ^ k) :=
            (hp.irreducible.coprime_iff_not_dvd.mpr hnd).symm.pow_right
          rw [← hxy] at hdx
          exact hcop.dvd_of_dvd_mul_left hdx
        · rintro ⟨hd_prim, hdy⟩
          refine ⟨⟨hd_prim, hdy.trans ⟨p ^ k, by rw [← hxy, mul_comm]⟩⟩, fun hpd => hpy (hpd.trans hdy)⟩
      -- Part 2: among d ∈ cDivisors x with p ∣ d, only toPrimary (p^j) for 1 ≤ j ≤ k have cLambda d ≠ 0
      let Ppow : Finset Cyc5 := (Finset.Icc 1 k).image (fun j => toPrimary (p ^ j))
      have hPpow_sub : Ppow ⊆ (cDivisors x).filter (fun d => p ∣ d) := by
        intro d hd
        rw [Finset.mem_image] at hd
        rcases hd with ⟨j, hj, rfl⟩
        rw [Finset.mem_Icc] at hj
        rw [Finset.mem_filter, mem_cDivisors hx]
        have hpj0 : p ^ j ≠ 0 := pow_ne_zero j hp.ne_zero
        have hass := toPrimary_associated hpj0
        refine ⟨⟨isPrimary_toPrimary hpj0,
          hass.symm.dvd.trans ((pow_dvd_pow p hj.2).trans hk_dvd)⟩,
          (dvd_pow_self p (by omega : j ≠ 0)).trans hass.dvd⟩
      have hzero_outside : ∀ d ∈ (cDivisors x).filter (fun d => p ∣ d), d ∉ Ppow → cLambda d = 0 := by
        intro d hd hd_not
        rw [Finset.mem_filter, mem_cDivisors hx] at hd
        by_contra hne
        have hpos : 0 < cLambda d := lt_of_le_of_ne (cLambda_nonneg d) (Ne.symm hne)
        obtain ⟨q, j, hq, hj1, hass⟩ := (cLambda_pos_iff d).mp hpos
        have hpq : p ∣ q := hp.dvd_of_dvd_pow (hd.2.trans hass.dvd)
        obtain ⟨c, hc⟩ := hpq
        rcases hq.irreducible.isUnit_or_isUnit hc with hu' | hu'
        · exact hp.not_unit hu'
        · have hasso_pq : Associated p q := ⟨hu'.unit, by rw [hu'.unit_spec]; exact hc.symm⟩
          have hass_pow : Associated d (p ^ j) := by
            rcases hasso_pq.symm with ⟨u, hu''⟩
            exact hass.trans ⟨u ^ j, by rw [Units.val_pow_eq_pow_val, ← mul_pow, hu'']⟩
          have hjk : j ≤ k := by
            by_contra hgt
            have hk1_le : k + 1 ≤ j := by omega
            exact hk_max ((pow_dvd_pow p hk1_le).trans (hass_pow.symm.dvd.trans hd.1.2))
          have hdeq : d = toPrimary (p ^ j) := by
            rw [← toPrimary_eq_self hd.1.1]
            exact toPrimary_eq_of_associated hass_pow
          exact hd_not (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjk⟩, hdeq.symm⟩)
      have hsum2 : ∑ d ∈ (cDivisors x).filter (fun d => p ∣ d), cLambda d =
          ∑ d ∈ Ppow, cLambda d := by
        symm
        exact Finset.sum_subset hPpow_sub hzero_outside
      have hinj : Set.InjOn (fun j : ℕ => toPrimary (p ^ j)) (Finset.Icc 1 k) := by
        intro j1 _ j2 _ heq
        have hn1 := congrArg cyc5Norm heq
        rw [cyc5Norm_toPrimary, cyc5Norm_toPrimary, cyc5Norm_pow, cyc5Norm_pow] at hn1
        exact Nat.pow_right_injective (by omega : 2 ≤ cyc5Norm p) hn1
      have hPpow_sum : ∑ d ∈ Ppow, cLambda d = (k : ℝ) * Real.log (cyc5Norm p : ℝ) := by
        rw [Finset.sum_image hinj]
        have hterm : ∀ j ∈ Finset.Icc 1 k, cLambda (toPrimary (p ^ j)) = Real.log (cyc5Norm p : ℝ) := by
          intro j hj
          rw [Finset.mem_Icc] at hj
          rw [← cLambda_of_associated (toPrimary_associated (pow_ne_zero j hp.ne_zero)),
            vaughan_cLambda_prime_pow hp hj.1]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have : k + 1 - 1 = k := by omega
        rw [this]
      rw [hpart1, hsum2, hPpow_sum, ih (cyc5Norm y) hny_lt y hy0 rfl]
      have hnorm_x : (cyc5Norm x : ℝ) = (cyc5Norm p : ℝ) ^ k * (cyc5Norm y : ℝ) := by
        rw [← hxy, cyc5Norm_mul, cyc5Norm_pow]; push_cast; rfl
      rw [hnorm_x, Real.log_mul (by positivity) (by exact_mod_cast (cyc5Norm_pos hy0).ne'),
        Real.log_pow]

/-! ### Section 3: Primary-Ball Counting, Harmonic Sum, and Divisor Mean-Square -/

lemma vaughan_card_cPrimaryBall_le (X : ℕ) :
    ((cPrimaryBall X).card : ℝ) ≤ 10000 * (X : ℝ) := by
  classical
  by_cases hX0 : X = 0
  · subst hX0
    have hemp : cPrimaryBall 0 = ∅ := by
      ext z; simp only [mem_cPrimaryBall, Finset.notMem_empty, iff_false]
      rintro ⟨hz, hle⟩
      have := cyc5Norm_pos hz.1; omega
    simp [hemp]
  · have hX1 : 1 ≤ X := Nat.pos_of_ne_zero hX0
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
    have hsubB : cPrimaryBall X ⊆ cPrimaryBox X := Finset.filter_subset _ _
    have hc1 : (cPrimaryBall X).card ≤ (cPrimaryBox X).card := Finset.card_le_card hsubB
    have hc2 : (cPrimaryBox X).card ≤ (2 * Nat.ceil (3 * (X : ℝ) ^ (1 / 4 : ℝ)) + 1) ^ 4 := by
      unfold cPrimaryBox
      refine Finset.card_image_le.trans ?_
      simp only [Finset.card_product, Int.card_Icc]
      have h : ∀ n : ℕ, ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := fun n => by omega
      simp only [h]
      exact le_of_eq (by ring)
    have h1le : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hX1) (by norm_num)
    have hceil : (Nat.ceil (3 * (X : ℝ) ^ (1 / 4 : ℝ)) : ℝ) ≤ 3 * (X : ℝ) ^ (1 / 4 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hside : (2 * (Nat.ceil (3 * (X : ℝ) ^ (1 / 4 : ℝ)) : ℝ) + 1) ≤
        9 * (X : ℝ) ^ (1 / 4 : ℝ) := by linarith
    have hpow4 : ((X : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (X : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
    calc ((cPrimaryBall X).card : ℝ)
        ≤ ((2 * Nat.ceil (3 * (X : ℝ) ^ (1 / 4 : ℝ)) + 1) ^ 4 : ℕ) := by exact_mod_cast hc1.trans hc2
      _ = (2 * (Nat.ceil (3 * (X : ℝ) ^ (1 / 4 : ℝ)) : ℝ) + 1) ^ 4 := by push_cast; rfl
      _ ≤ (9 * (X : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hside 4
      _ = 6561 * ((X : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by ring
      _ = 6561 * (X : ℝ) := by rw [hpow4]
      _ ≤ 10000 * (X : ℝ) := by linarith

lemma vaughan_sum_inv_norm_cPrimaryBall {X : ℕ} (hX : 1 ≤ X) :
    ∑ d ∈ cPrimaryBall X, (1 : ℝ) / (cyc5Norm d : ℝ) ≤
      40000 * (Real.log (X : ℝ) + 1) := by
  classical
  let K := Nat.log 2 X
  let shell : ℕ → Finset Cyc5 := fun k =>
    (cPrimaryBall X).filter (fun d => 2 ^ k ≤ cyc5Norm d ∧ cyc5Norm d < 2 ^ (k + 1))
  have hcover : cPrimaryBall X ⊆ (Finset.range (K + 1)).biUnion shell := by
    intro d hd
    rw [mem_cPrimaryBall] at hd
    have hdpos : 1 ≤ cyc5Norm d := cyc5Norm_pos hd.1.1
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 (cyc5Norm d), ?_, ?_⟩
    · rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.log_mono_right hd.2)
    · rw [Finset.mem_filter, mem_cPrimaryBall]
      exact ⟨hd, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) _⟩
  have hle_sum : ∑ d ∈ cPrimaryBall X, (1 : ℝ) / (cyc5Norm d : ℝ) ≤
      ∑ k ∈ Finset.range (K + 1), ∑ d ∈ shell k, (1 : ℝ) / (cyc5Norm d : ℝ) := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (K + 1)) : Set ℕ) shell := by
      intro k1 _ k2 _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro d hd1 hd2
      rw [Finset.mem_filter] at hd1 hd2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpow : 2 ^ (k1 + 1) ≤ 2 ^ k2 := Nat.pow_le_pow_right (by decide) hlt
        omega
      · have hpow : 2 ^ (k2 + 1) ≤ 2 ^ k1 := Nat.pow_le_pow_right (by decide) hgt
        omega
    calc ∑ d ∈ cPrimaryBall X, (1 : ℝ) / (cyc5Norm d : ℝ)
        ≤ ∑ d ∈ (Finset.range (K + 1)).biUnion shell, (1 : ℝ) / (cyc5Norm d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun d _ _ =>
            div_nonneg zero_le_one (Nat.cast_nonneg _)
      _ = ∑ k ∈ Finset.range (K + 1), ∑ d ∈ shell k, (1 : ℝ) / (cyc5Norm d : ℝ) :=
          Finset.sum_biUnion hdisj
  have hshell_le : ∀ k : ℕ, ∑ d ∈ shell k, (1 : ℝ) / (cyc5Norm d : ℝ) ≤ 20000 := by
    intro k
    have hsub : shell k ⊆ cPrimaryBall (2 ^ (k + 1)) := by
      intro d hd
      rw [Finset.mem_filter, mem_cPrimaryBall] at hd
      exact mem_cPrimaryBall.mpr ⟨hd.1.1, hd.2.2.le⟩
    have hcard : ((shell k).card : ℝ) ≤ 10000 * ((2 ^ (k + 1) : ℕ) : ℝ) :=
      (by exact_mod_cast Finset.card_le_card hsub : ((shell k).card : ℝ) ≤ _).trans
        (vaughan_card_cPrimaryBall_le (2 ^ (k + 1)))
    have hterm : ∀ d ∈ shell k, (1 : ℝ) / (cyc5Norm d : ℝ) ≤ 1 / ((2 ^ k : ℕ) : ℝ) := by
      intro d hd
      rw [Finset.mem_filter] at hd
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hd.2.1)
    calc ∑ d ∈ shell k, (1 : ℝ) / (cyc5Norm d : ℝ)
        ≤ ∑ _d ∈ shell k, (1 : ℝ) / ((2 ^ k : ℕ) : ℝ) := Finset.sum_le_sum hterm
      _ = ((shell k).card : ℝ) * (1 / ((2 ^ k : ℕ) : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (10000 * ((2 ^ (k + 1) : ℕ) : ℝ)) * (1 / ((2 ^ k : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 20000 := by
          have h2 : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by push_cast [pow_succ]; ring
          have hpos : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
          rw [h2]; field_simp; norm_num
  have hK_le : (K : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    have hpow : (2 : ℝ) ^ K ≤ (X : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog_le : (K : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
        have hsq : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
        have hpos : 0 ≤ Real.exp (1 / 2 : ℝ) := (Real.exp_pos _).le
        have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; norm_num
        nlinarith
      rw [← Real.log_exp (1 / 2 : ℝ)]
      exact Real.log_lt_log (Real.exp_pos _) h1
    nlinarith [Nat.cast_nonneg (α := ℝ) K]
  calc ∑ d ∈ cPrimaryBall X, (1 : ℝ) / (cyc5Norm d : ℝ)
      ≤ ∑ k ∈ Finset.range (K + 1), ∑ d ∈ shell k, (1 : ℝ) / (cyc5Norm d : ℝ) := hle_sum
    _ ≤ ∑ _k ∈ Finset.range (K + 1), (20000 : ℝ) := Finset.sum_le_sum fun k _ => hshell_le k
    _ = ((K + 1 : ℕ) : ℝ) * 20000 := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Real.log (X : ℝ) + 1) * 20000 := by push_cast; linarith
    _ ≤ 40000 * (Real.log (X : ℝ) + 1) := by linarith [Real.log_nonneg (by exact_mod_cast hX : (1 : ℝ) ≤ X)]

open scoped Classical in
lemma vaughan_card_cPrimaryBall_dvd_le (X : ℕ) {m : Cyc5} (hm : m ≠ 0) :
    (((cPrimaryBall X).filter (fun x => m ∣ x)).card : ℝ) ≤
      10000 * (X : ℝ) / (cyc5Norm m : ℝ) := by
  classical
  have hsub : (cPrimaryBall X).filter (fun x => m ∣ x) ⊆
      (cPrimaryBall (X / cyc5Norm m)).image (fun q => toPrimary (m * q)) := by
    intro x hx
    rw [Finset.mem_filter, mem_cPrimaryBall] at hx
    let q := toPrimary (vaughan_cQuot x m)
    have hq0 : vaughan_cQuot x m ≠ 0 := vaughan_cQuot_ne_zero hx.1.1.1 hx.2
    have hq_prim : IsPrimary q := isPrimary_toPrimary hq0
    have hq_norm : cyc5Norm q ≤ X / cyc5Norm m := by
      rw [cyc5Norm_toPrimary, vaughan_cyc5Norm_cQuot hm hx.2]
      exact Nat.div_le_div_right hx.1.2
    refine Finset.mem_image.mpr ⟨q, mem_cPrimaryBall.mpr ⟨hq_prim, hq_norm⟩, ?_⟩
    have hass : Associated (m * q) x := by
      have h1 := (toPrimary_associated hq0).symm
      rcases h1 with ⟨u, hu⟩
      exact ⟨u, by rw [mul_assoc, hu, vaughan_mul_cQuot hx.2]⟩
    rw [toPrimary_eq_of_associated hass, toPrimary_eq_self hx.1.1]
  have hcard : ((cPrimaryBall X).filter (fun x => m ∣ x)).card ≤ (cPrimaryBall (X / cyc5Norm m)).card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hdiv : ((X / cyc5Norm m : ℕ) : ℝ) ≤ (X : ℝ) / (cyc5Norm m : ℝ) :=
    Nat.cast_div_le
  calc (((cPrimaryBall X).filter (fun x => m ∣ x)).card : ℝ)
      ≤ ((cPrimaryBall (X / cyc5Norm m)).card : ℝ) := by exact_mod_cast hcard
    _ ≤ 10000 * ((X / cyc5Norm m : ℕ) : ℝ) := vaughan_card_cPrimaryBall_le _
    _ ≤ 10000 * ((X : ℝ) / (cyc5Norm m : ℝ)) := by gcongr
    _ = 10000 * (X : ℝ) / (cyc5Norm m : ℝ) := by ring

/-- PID coprime factoring of any two non-zero elements `d1, d2 : Cyc5`. -/
lemma vaughan_pid_gcd_decomp {d1 d2 : Cyc5} (h1 : IsPrimary d1) (h2 : IsPrimary d2) :
    ∃ g a b : Cyc5, IsPrimary g ∧ IsPrimary a ∧ IsPrimary b ∧
      d1 = toPrimary (g * a) ∧ d2 = toPrimary (g * b) ∧
      IsCoprime a b ∧
      cyc5Norm g ≤ cyc5Norm d1 ∧ cyc5Norm a ≤ cyc5Norm d1 ∧ cyc5Norm b ≤ cyc5Norm d2 := by
  classical
  let I : Ideal Cyc5 := Ideal.span ({d1, d2} : Set Cyc5)
  let g0 : Cyc5 := Submodule.IsPrincipal.generator I
  have hI_eq : I = Ideal.span {g0} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  have hd1_mem : d1 ∈ Ideal.span {g0} := by
    rw [← hI_eq]; exact Ideal.subset_span (by simp)
  have hd2_mem : d2 ∈ Ideal.span {g0} := by
    rw [← hI_eq]; exact Ideal.subset_span (by simp)
  have hg0_d1 : g0 ∣ d1 := Ideal.mem_span_singleton.mp hd1_mem
  have hg0_d2 : g0 ∣ d2 := Ideal.mem_span_singleton.mp hd2_mem
  have hg0_ne : g0 ≠ 0 := fun h0 => h1.1 (by rw [h0] at hg0_d1; exact zero_dvd_iff.mp hg0_d1)
  have hg0_mem : g0 ∈ Ideal.span ({d1, d2} : Set Cyc5) := by
    change g0 ∈ I
    rw [hI_eq]; exact Ideal.subset_span (Set.mem_singleton g0)
  rw [Ideal.mem_span_pair] at hg0_mem
  rcases hg0_mem with ⟨u, v, huv⟩
  let g := toPrimary g0
  have hg_prim : IsPrimary g := isPrimary_toPrimary hg0_ne
  have hg_ass : Associated g0 g := toPrimary_associated hg0_ne
  have hg_d1 : g ∣ d1 := hg_ass.dvd_iff_dvd_left.mp hg0_d1
  have hg_d2 : g ∣ d2 := hg_ass.dvd_iff_dvd_left.mp hg0_d2
  let a0 := vaughan_cQuot d1 g
  let b0 := vaughan_cQuot d2 g
  have ha0_ne : a0 ≠ 0 := vaughan_cQuot_ne_zero h1.1 hg_d1
  have hb0_ne : b0 ≠ 0 := vaughan_cQuot_ne_zero h2.1 hg_d2
  let a := toPrimary a0
  let b := toPrimary b0
  have ha_prim : IsPrimary a := isPrimary_toPrimary ha0_ne
  have hb_prim : IsPrimary b := isPrimary_toPrimary hb0_ne
  have hcop0 : IsCoprime a0 b0 := by
    rcases hg_ass.symm with ⟨w, hw⟩
    have hmul : g * (u * a0 + v * b0) = g * (w : Cyc5) := by
      calc g * (u * a0 + v * b0) = u * (g * a0) + v * (g * b0) := by ring
        _ = u * d1 + v * d2 := by rw [vaughan_mul_cQuot hg_d1, vaughan_mul_cQuot hg_d2]
        _ = g0 := huv
        _ = g * (w : Cyc5) := hw.symm
    have hlin : u * a0 + v * b0 = (w : Cyc5) := mul_left_cancel₀ hg_prim.1 hmul
    refine ⟨u * (w⁻¹ : Cyc5ˣ), v * (w⁻¹ : Cyc5ˣ), ?_⟩
    calc u * (w⁻¹ : Cyc5ˣ) * a0 + v * (w⁻¹ : Cyc5ˣ) * b0
        = (u * a0 + v * b0) * (w⁻¹ : Cyc5ˣ) := by ring
      _ = (w : Cyc5) * (w⁻¹ : Cyc5ˣ) := by rw [hlin]
      _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hcop : IsCoprime a b := by
    rcases toPrimary_associated ha0_ne with ⟨ua, hua⟩
    rcases toPrimary_associated hb0_ne with ⟨ub, hub⟩
    rcases hcop0 with ⟨r, s, hrs⟩
    refine ⟨r * (ua⁻¹ : Cyc5ˣ), s * (ub⁻¹ : Cyc5ˣ), ?_⟩
    simp only [a, b]
    rw [← hua, ← hub]
    calc r * (ua⁻¹ : Cyc5ˣ) * (a0 * ua) + s * (ub⁻¹ : Cyc5ˣ) * (b0 * ub)
        = r * a0 * ((ua : Cyc5) * (ua⁻¹ : Cyc5ˣ)) + s * b0 * ((ub : Cyc5) * (ub⁻¹ : Cyc5ˣ)) := by ring
      _ = r * a0 * 1 + s * b0 * 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      _ = 1 := by simpa using hrs
  have hd1_eq : d1 = toPrimary (g * a) := by
    rcases toPrimary_associated ha0_ne with ⟨ua, hua⟩
    have hass : Associated d1 (g * a) := ⟨ua, by
      simp only [a]; rw [← hua, ← mul_assoc, vaughan_mul_cQuot hg_d1]⟩
    rw [← toPrimary_eq_self h1, toPrimary_eq_of_associated hass]
  have hd2_eq : d2 = toPrimary (g * b) := by
    rcases toPrimary_associated hb0_ne with ⟨ub, hub⟩
    have hass : Associated d2 (g * b) := ⟨ub, by
      simp only [b]; rw [← hub, ← mul_assoc, vaughan_mul_cQuot hg_d2]⟩
    rw [← toPrimary_eq_self h2, toPrimary_eq_of_associated hass]
  have hng : cyc5Norm g ≤ cyc5Norm d1 := by
    rw [← vaughan_cyc5Norm_mul_cQuot hg_d1]
    exact Nat.le_mul_of_pos_right _ (cyc5Norm_pos ha0_ne)
  have hna : cyc5Norm a ≤ cyc5Norm d1 := by
    rw [cyc5Norm_toPrimary, ← vaughan_cyc5Norm_mul_cQuot hg_d1]
    exact Nat.le_mul_of_pos_left _ (cyc5Norm_pos hg_prim.1)
  have hnb : cyc5Norm b ≤ cyc5Norm d2 := by
    rw [cyc5Norm_toPrimary, ← vaughan_cyc5Norm_mul_cQuot hg_d2]
    exact Nat.le_mul_of_pos_left _ (cyc5Norm_pos hg_prim.1)
  exact ⟨g, a, b, hg_prim, ha_prim, hb_prim, hd1_eq, hd2_eq, hcop, hng, hna, hnb⟩

/-- Divisor mean-square bound `∑_{N(x) ≤ X} d(x)^2 ≪ X (log X + 1)^3`. -/
theorem vaughan_sum_sq_card_cDivisors_le {X : ℕ} (hX : 1 ≤ X) :
    ∑ x ∈ cPrimaryBall X, ((cDivisors x).card : ℝ) ^ 2 ≤
      (10000 : ℝ) * (40000 : ℝ) ^ 3 * (X : ℝ) * (Real.log (X : ℝ) + 1) ^ 3 := by
  classical
  -- Step 1: expand d(x)^2 = ∑_{d1, d2 ∈ cDivisors x} 1 and swap sums
  have hswap : ∑ x ∈ cPrimaryBall X, ((cDivisors x).card : ℝ) ^ 2 =
      ∑ p ∈ cPrimaryBall X ×ˢ cPrimaryBall X,
        (((cPrimaryBall X).filter (fun x => p.1 ∣ x ∧ p.2 ∣ x)).card : ℝ) := by
    have h1 : ∀ x ∈ cPrimaryBall X, ((cDivisors x).card : ℝ) ^ 2 =
        ∑ p ∈ cPrimaryBall X ×ˢ cPrimaryBall X, if p.1 ∣ x ∧ p.2 ∣ x then (1 : ℝ) else 0 := by
      intro x hx
      have hx0 := (mem_cPrimaryBall.mp hx).1.1
      have hxN := (mem_cPrimaryBall.mp hx).2
      have hsub : cDivisors x ⊆ cPrimaryBall X := by
        intro d hd
        rw [mem_cDivisors hx0] at hd
        have hdN : cyc5Norm d ≤ X := by
          obtain ⟨c, hc⟩ := hd.2
          have hc0 : c ≠ 0 := fun h0 => hx0 (by rw [hc, h0, mul_zero])
          exact (by rw [hc, cyc5Norm_mul]; exact Nat.le_mul_of_pos_right _ (cyc5Norm_pos hc0) :
            cyc5Norm d ≤ cyc5Norm x).trans hxN
        exact mem_cPrimaryBall.mpr ⟨hd.1, hdN⟩
      rw [← Finset.sum_filter]
      have hfilt : (cPrimaryBall X ×ˢ cPrimaryBall X).filter (fun p => p.1 ∣ x ∧ p.2 ∣ x) =
          cDivisors x ×ˢ cDivisors x := by
        ext ⟨d1, d2⟩
        simp only [Finset.mem_filter, Finset.mem_product, mem_cPrimaryBall, mem_cDivisors hx0]
        constructor
        · rintro ⟨⟨⟨h1p, _⟩, ⟨h2p, _⟩⟩, h1d, h2d⟩; exact ⟨⟨h1p, h1d⟩, ⟨h2p, h2d⟩⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨mem_cPrimaryBall.mp (hsub ((mem_cDivisors hx0).mpr h1)),
                  mem_cPrimaryBall.mp (hsub ((mem_cDivisors hx0).mpr h2))⟩, h1.2, h2.2⟩
      rw [hfilt, Finset.sum_const, Finset.card_product, nsmul_eq_mul, mul_one]
      push_cast; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hswap]
  -- Step 2: map each pair (d1, d2) injectively to (g, a, b) ∈ B × B × B
  let B := cPrimaryBall X
  let tripleOf : Cyc5 × Cyc5 → (Cyc5 × Cyc5) × Cyc5 := fun p =>
    if h : IsPrimary p.1 ∧ IsPrimary p.2 then
      let hdec := vaughan_pid_gcd_decomp h.1 h.2
      ((Classical.choose hdec, Classical.choose (Classical.choose_spec hdec)),
       Classical.choose (Classical.choose_spec (Classical.choose_spec hdec)))
    else ((1, 1), 1)
  have htriple_spec : ∀ p ∈ B ×ˢ B,
      let t := tripleOf p
      IsPrimary t.1.1 ∧ IsPrimary t.1.2 ∧ IsPrimary t.2 ∧
      p.1 = toPrimary (t.1.1 * t.1.2) ∧ p.2 = toPrimary (t.1.1 * t.2) ∧
      IsCoprime t.1.2 t.2 ∧ t ∈ (B ×ˢ B) ×ˢ B := by
    intro p hp
    rw [Finset.mem_product, mem_cPrimaryBall, mem_cPrimaryBall] at hp
    have hpr : IsPrimary p.1 ∧ IsPrimary p.2 := ⟨hp.1.1, hp.2.1⟩
    simp only [tripleOf, dif_pos hpr]
    set hdec := vaughan_pid_gcd_decomp hpr.1 hpr.2
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hdec))
    rcases hspec with ⟨hg, ha, hb, hd1, hd2, hcop, hng, hna, hnb⟩
    refine ⟨hg, ha, hb, hd1, hd2, hcop, ?_⟩
    simp only [Finset.mem_product, B, mem_cPrimaryBall]
    exact ⟨⟨⟨hg, hng.trans hp.1.2⟩, ⟨ha, hna.trans hp.1.2⟩⟩, ⟨hb, hnb.trans hp.2.2⟩⟩
  have hterm_le : ∀ p ∈ B ×ˢ B,
      (((cPrimaryBall X).filter (fun x => p.1 ∣ x ∧ p.2 ∣ x)).card : ℝ) ≤
      10000 * (X : ℝ) * ((1 : ℝ) / (cyc5Norm (tripleOf p).1.1 : ℝ) *
        ((1 : ℝ) / (cyc5Norm (tripleOf p).1.2 : ℝ)) *
        ((1 : ℝ) / (cyc5Norm (tripleOf p).2 : ℝ))) := by
    intro p hp
    obtain ⟨hg, ha, hb, hd1, hd2, hcop, _⟩ := htriple_spec p hp
    set g := (tripleOf p).1.1
    set a := (tripleOf p).1.2
    set b := (tripleOf p).2
    have hne : g * a * b ≠ 0 := mul_ne_zero (mul_ne_zero hg.1 ha.1) hb.1
    have hsub : (cPrimaryBall X).filter (fun x => p.1 ∣ x ∧ p.2 ∣ x) ⊆
        (cPrimaryBall X).filter (fun x => g * a * b ∣ x) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨hx.1, ?_⟩
      have hga_dvd : g * a ∣ x := by
        have hass := toPrimary_associated (mul_ne_zero hg.1 ha.1)
        rw [← hd1] at hass
        exact hass.dvd.trans hx.2.1
      have hgb_dvd : g * b ∣ x := by
        have hass := toPrimary_associated (mul_ne_zero hg.1 hb.1)
        rw [← hd2] at hass
        exact hass.dvd.trans hx.2.2
      obtain ⟨k, hk⟩ := hga_dvd
      have hb_ak : b ∣ a * k := by
        rw [hk, mul_assoc] at hgb_dvd
        exact (mul_dvd_mul_iff_left hg.1).mp hgb_dvd
      have hb_k : b ∣ k := hcop.symm.dvd_of_dvd_mul_left hb_ak
      obtain ⟨r, hr⟩ := hb_k
      exact ⟨r, by rw [hk, hr]; ring⟩
    have hcard := (by exact_mod_cast Finset.card_le_card hsub :
        (((cPrimaryBall X).filter (fun x => p.1 ∣ x ∧ p.2 ∣ x)).card : ℝ) ≤ _).trans
      (vaughan_card_cPrimaryBall_dvd_le X hne)
    calc (((cPrimaryBall X).filter (fun x => p.1 ∣ x ∧ p.2 ∣ x)).card : ℝ)
        ≤ 10000 * (X : ℝ) / (cyc5Norm (g * a * b) : ℝ) := hcard
      _ = 10000 * (X : ℝ) * ((1 : ℝ) / (cyc5Norm g : ℝ) *
          ((1 : ℝ) / (cyc5Norm a : ℝ)) * ((1 : ℝ) / (cyc5Norm b : ℝ))) := by
          rw [cyc5Norm_mul, cyc5Norm_mul]; push_cast; ring
  have hinj : Set.InjOn tripleOf (B ×ˢ B : Finset (Cyc5 × Cyc5)) := by
    intro p1 hp1 p2 hp2 heq
    obtain ⟨_, _, _, h11, h12, _, _⟩ := htriple_spec p1 (Finset.mem_coe.mp hp1)
    obtain ⟨_, _, _, h21, h22, _, _⟩ := htriple_spec p2 (Finset.mem_coe.mp hp2)
    rw [heq] at h11 h12
    exact Prod.ext (h11.trans h21.symm) (h12.trans h22.symm)
  have hmaps : Set.MapsTo tripleOf (B ×ˢ B : Finset (Cyc5 × Cyc5)) ((B ×ˢ B) ×ˢ B : Finset ((Cyc5 × Cyc5) × Cyc5)) :=
    fun p hp => Finset.mem_coe.mpr (htriple_spec p (Finset.mem_coe.mp hp)).2.2.2.2.2.2
  have hsum_img : ∑ p ∈ B ×ˢ B,
      ((1 : ℝ) / (cyc5Norm (tripleOf p).1.1 : ℝ) *
       ((1 : ℝ) / (cyc5Norm (tripleOf p).1.2 : ℝ)) *
       ((1 : ℝ) / (cyc5Norm (tripleOf p).2 : ℝ))) ≤
      (∑ d ∈ B, (1 : ℝ) / (cyc5Norm d : ℝ)) ^ 3 := by
    have h1 : ∑ p ∈ B ×ˢ B,
        ((1 : ℝ) / (cyc5Norm (tripleOf p).1.1 : ℝ) *
         ((1 : ℝ) / (cyc5Norm (tripleOf p).1.2 : ℝ)) *
         ((1 : ℝ) / (cyc5Norm (tripleOf p).2 : ℝ))) =
        ∑ t ∈ (B ×ˢ B).image tripleOf,
          ((1 : ℝ) / (cyc5Norm t.1.1 : ℝ) *
           ((1 : ℝ) / (cyc5Norm t.1.2 : ℝ)) *
           ((1 : ℝ) / (cyc5Norm t.2 : ℝ))) :=
      (Finset.sum_image (f := fun t : (Cyc5 × Cyc5) × Cyc5 =>
        (1 : ℝ) / (cyc5Norm t.1.1 : ℝ) *
        ((1 : ℝ) / (cyc5Norm t.1.2 : ℝ)) *
        ((1 : ℝ) / (cyc5Norm t.2 : ℝ))) (fun p1 hp1 p2 hp2 heq => hinj hp1 hp2 heq)).symm
    rw [h1]
    have hsub : (B ×ˢ B).image tripleOf ⊆ (B ×ˢ B) ×ˢ B := by
      intro t ht
      rw [Finset.mem_image] at ht
      rcases ht with ⟨p, hp, rfl⟩
      exact hmaps hp
    calc ∑ t ∈ (B ×ˢ B).image tripleOf,
          ((1 : ℝ) / (cyc5Norm t.1.1 : ℝ) *
           ((1 : ℝ) / (cyc5Norm t.1.2 : ℝ)) *
           ((1 : ℝ) / (cyc5Norm t.2 : ℝ)))
        ≤ ∑ t ∈ (B ×ˢ B) ×ˢ B,
          ((1 : ℝ) / (cyc5Norm t.1.1 : ℝ) *
           ((1 : ℝ) / (cyc5Norm t.1.2 : ℝ)) *
           ((1 : ℝ) / (cyc5Norm t.2 : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (∑ d ∈ B, (1 : ℝ) / (cyc5Norm d : ℝ)) ^ 3 := by
          rw [Finset.sum_product, Finset.sum_product]
          have hinner : ∀ x ∈ B, ∑ y ∈ B, ∑ z ∈ B,
              (1 : ℝ) / (cyc5Norm x : ℝ) * ((1 : ℝ) / (cyc5Norm y : ℝ)) * ((1 : ℝ) / (cyc5Norm z : ℝ)) =
              ((1 : ℝ) / (cyc5Norm x : ℝ)) * (∑ y ∈ B, (1 : ℝ) / (cyc5Norm y : ℝ)) *
                (∑ z ∈ B, (1 : ℝ) / (cyc5Norm z : ℝ)) := by
            intro x _
            have h1 : ∀ y ∈ B, ∑ z ∈ B,
                (1 : ℝ) / (cyc5Norm x : ℝ) * ((1 : ℝ) / (cyc5Norm y : ℝ)) * ((1 : ℝ) / (cyc5Norm z : ℝ)) =
                ((1 : ℝ) / (cyc5Norm x : ℝ) * ((1 : ℝ) / (cyc5Norm y : ℝ))) *
                  (∑ z ∈ B, (1 : ℝ) / (cyc5Norm z : ℝ)) := fun y _ => (Finset.mul_sum _ _ _).symm
            rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.mul_sum]
          rw [Finset.sum_congr rfl hinner]
          simp_rw [← Finset.sum_mul]
          ring
  have hharm := vaughan_sum_inv_norm_cPrimaryBall hX
  have hharm_nonneg : 0 ≤ ∑ d ∈ B, (1 : ℝ) / (cyc5Norm d : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc ∑ p ∈ B ×ˢ B, (((cPrimaryBall X).filter (fun x => p.1 ∣ x ∧ p.2 ∣ x)).card : ℝ)
      ≤ ∑ p ∈ B ×ˢ B, 10000 * (X : ℝ) * ((1 : ℝ) / (cyc5Norm (tripleOf p).1.1 : ℝ) *
          ((1 : ℝ) / (cyc5Norm (tripleOf p).1.2 : ℝ)) *
          ((1 : ℝ) / (cyc5Norm (tripleOf p).2 : ℝ))) := Finset.sum_le_sum hterm_le
    _ = 10000 * (X : ℝ) * ∑ p ∈ B ×ˢ B, ((1 : ℝ) / (cyc5Norm (tripleOf p).1.1 : ℝ) *
          ((1 : ℝ) / (cyc5Norm (tripleOf p).1.2 : ℝ)) *
          ((1 : ℝ) / (cyc5Norm (tripleOf p).2 : ℝ))) := by rw [← Finset.mul_sum]
    _ ≤ 10000 * (X : ℝ) * (∑ d ∈ B, (1 : ℝ) / (cyc5Norm d : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_left hsum_img (by positivity)
    _ ≤ 10000 * (X : ℝ) * (40000 * (Real.log (X : ℝ) + 1)) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hharm_nonneg hharm 3) (by positivity)
    _ = 10000 * 40000 ^ 3 * (X : ℝ) * (Real.log (X : ℝ) + 1) ^ 3 := by ring

/-! ### Section 4: Vaughan Identity (Pointwise and Exponential Sum) -/

/-- Type Ib coefficient `a_d = ∑_{a ∣ d, N(a) ≤ U, N(d/a) ≤ V} μ(a) Λ(d/a)`. -/
noncomputable def vaughan_a (U V : ℕ) (d : Cyc5) : ℝ :=
  ∑ a ∈ (cDivisors d).filter (fun a => cyc5Norm a ≤ U ∧ cyc5Norm (vaughan_cQuot d a) ≤ V),
    (cMu a : ℝ) * cLambda (vaughan_cQuot d a)

/-- Type II coefficient `β_k = ∑_{a ∣ k, N(a) ≤ U} μ(a)`. -/
noncomputable def vaughan_beta (U : ℕ) (k : Cyc5) : ℤ :=
  ∑ a ∈ (cDivisors k).filter (fun a => cyc5Norm a ≤ U), cMu a

lemma vaughan_abs_cMu_le_one (x : Cyc5) : |(cMu x : ℝ)| ≤ 1 := by
  classical
  unfold cMu
  split_ifs <;> simp

lemma vaughan_abs_a_le {U V : ℕ} {d : Cyc5} (hd : d ≠ 0) :
    |vaughan_a U V d| ≤ Real.log (cyc5Norm d : ℝ) := by
  classical
  calc |vaughan_a U V d|
      ≤ ∑ a ∈ (cDivisors d).filter (fun a => cyc5Norm a ≤ U ∧ cyc5Norm (vaughan_cQuot d a) ≤ V),
          |(cMu a : ℝ) * cLambda (vaughan_cQuot d a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ (cDivisors d).filter (fun a => cyc5Norm a ≤ U ∧ cyc5Norm (vaughan_cQuot d a) ≤ V),
          cLambda (vaughan_cQuot d a) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul, abs_of_nonneg (cLambda_nonneg _)]
        calc |(cMu a : ℝ)| * cLambda (vaughan_cQuot d a)
            ≤ 1 * cLambda (vaughan_cQuot d a) :=
              mul_le_mul_of_nonneg_right (vaughan_abs_cMu_le_one a) (cLambda_nonneg _)
          _ = cLambda (vaughan_cQuot d a) := one_mul _
    _ ≤ ∑ a ∈ cDivisors d, cLambda (vaughan_cQuot d a) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => cLambda_nonneg _
    _ = ∑ b ∈ cDivisors d, cLambda b := by
        refine Finset.sum_bij'
          (fun a _ => toPrimary (vaughan_cQuot d a))
          (fun b _ => toPrimary (vaughan_cQuot d b))
          ?_ ?_ ?_ ?_ ?_
        · intro a ha
          rw [mem_cDivisors hd] at ha ⊢
          have hq0 := vaughan_cQuot_ne_zero hd ha.2
          exact ⟨isPrimary_toPrimary hq0,
            (toPrimary_associated hq0).symm.dvd.trans ⟨a, by rw [mul_comm, vaughan_mul_cQuot ha.2]⟩⟩
        · intro b hb
          rw [mem_cDivisors hd] at hb ⊢
          have hq0 := vaughan_cQuot_ne_zero hd hb.2
          exact ⟨isPrimary_toPrimary hq0,
            (toPrimary_associated hq0).symm.dvd.trans ⟨b, by rw [mul_comm, vaughan_mul_cQuot hb.2]⟩⟩
        · intro a ha
          rw [mem_cDivisors hd] at ha
          have hq0 := vaughan_cQuot_ne_zero hd ha.2
          have hq_dvd : vaughan_cQuot d a ∣ d := ⟨a, by rw [mul_comm, vaughan_mul_cQuot ha.2]⟩
          have hq_eq : vaughan_cQuot d (vaughan_cQuot d a) = a :=
            vaughan_cQuot_eq hq0 (by rw [mul_comm, vaughan_mul_cQuot ha.2])
          have hass := vaughan_cQuot_associated hd hq_dvd (toPrimary_associated hq0)
          rw [hq_eq] at hass
          rw [← toPrimary_eq_of_associated hass, toPrimary_eq_self ha.1]
        · intro b hb
          rw [mem_cDivisors hd] at hb
          have hq0 := vaughan_cQuot_ne_zero hd hb.2
          have hq_dvd : vaughan_cQuot d b ∣ d := ⟨b, by rw [mul_comm, vaughan_mul_cQuot hb.2]⟩
          have hq_eq : vaughan_cQuot d (vaughan_cQuot d b) = b :=
            vaughan_cQuot_eq hq0 (by rw [mul_comm, vaughan_mul_cQuot hb.2])
          have hass := vaughan_cQuot_associated hd hq_dvd (toPrimary_associated hq0)
          rw [hq_eq] at hass
          rw [← toPrimary_eq_of_associated hass, toPrimary_eq_self hb.1]
        · intro a ha
          rw [mem_cDivisors hd] at ha
          exact cLambda_of_associated (toPrimary_associated (vaughan_cQuot_ne_zero hd ha.2))
    _ = Real.log (cyc5Norm d : ℝ) := vaughan_sum_cLambda_cDivisors hd

lemma vaughan_abs_beta_le (U : ℕ) (k : Cyc5) :
    |(vaughan_beta U k : ℝ)| ≤ ((cDivisors k).card : ℝ) := by
  classical
  unfold vaughan_beta
  push_cast
  calc |∑ a ∈ (cDivisors k).filter (fun a => cyc5Norm a ≤ U), (cMu a : ℝ)|
      ≤ ∑ a ∈ (cDivisors k).filter (fun a => cyc5Norm a ≤ U), |(cMu a : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ (cDivisors k).filter (fun a => cyc5Norm a ≤ U), (1 : ℝ) :=
        Finset.sum_le_sum fun a _ => vaughan_abs_cMu_le_one a
    _ = (((cDivisors k).filter (fun a => cyc5Norm a ≤ U)).card : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((cDivisors k).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _

/-- Pointwise Vaughan identity in `Cyc5` for every `x ≠ 0` with `V < cyc5Norm x` and `1 ≤ U`. -/
theorem vaughan_pointwise_identity {U V : ℕ} (hU : 1 ≤ U) {x : Cyc5} (hx : x ≠ 0)
    (hxV : V < cyc5Norm x) :
    cLambda x =
      (∑ d ∈ (cDivisors x).filter (fun d => cyc5Norm d ≤ U),
        (cMu d : ℝ) * Real.log (cyc5Norm (vaughan_cQuot x d) : ℝ)) -
      (∑ d ∈ (cDivisors x).filter (fun d => cyc5Norm d ≤ U * V),
        vaughan_a U V d) -
      (∑ k ∈ (cDivisors x).filter (fun k => U < cyc5Norm k ∧ V < cyc5Norm (vaughan_cQuot x k)),
        (vaughan_beta U k : ℝ) * cLambda (vaughan_cQuot x k)) := by
  classical
  -- Step 1: Expand Type Ia using ∑_{b ∣ (x/a)} Λ(b) = log N(x/a)
  have hIa : ∑ a ∈ (cDivisors x).filter (fun a => cyc5Norm a ≤ U),
        (cMu a : ℝ) * Real.log (cyc5Norm (vaughan_cQuot x a) : ℝ) =
      ∑ b ∈ cDivisors x, cLambda b *
        ∑ a ∈ (cDivisors (vaughan_cQuot x b)).filter (fun a => cyc5Norm a ≤ U), (cMu a : ℝ) := by
    have h1 : ∀ a ∈ (cDivisors x).filter (fun a => cyc5Norm a ≤ U),
        (cMu a : ℝ) * Real.log (cyc5Norm (vaughan_cQuot x a) : ℝ) =
        ∑ b ∈ cDivisors (vaughan_cQuot x a), (cMu a : ℝ) * cLambda b := by
      intro a ha
      rw [Finset.mem_filter, mem_cDivisors hx] at ha
      rw [← Finset.mul_sum, vaughan_sum_cLambda_cDivisors (vaughan_cQuot_ne_zero hx ha.1.2)]
    rw [Finset.sum_congr rfl h1]
    -- Rewrite both sides as sums over pairs (a, b) ∈ (cDivisors x × cDivisors x) with a * b ∣ x ∧ N(a) ≤ U
    have hLHS : ∑ a ∈ (cDivisors x).filter (fun a => cyc5Norm a ≤ U),
          ∑ b ∈ cDivisors (vaughan_cQuot x a), (cMu a : ℝ) * cLambda b =
        ∑ p ∈ (cDivisors x ×ˢ cDivisors x).filter (fun p => p.1 * p.2 ∣ x ∧ cyc5Norm p.1 ≤ U),
          (cMu p.1 : ℝ) * cLambda p.2 := by
      conv_lhs => rw [Finset.sum_filter]
      conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [mem_cDivisors hx] at ha
      by_cases haU : cyc5Norm a ≤ U
      · simp only [haU, ↓reduceIte, and_true]
        rw [← Finset.sum_filter]
        congr 1
        ext b
        simp only [mem_cDivisors (vaughan_cQuot_ne_zero hx ha.2), Finset.mem_filter, mem_cDivisors hx]
        constructor
        · rintro ⟨hb_prim, hbq⟩
          exact ⟨⟨hb_prim, hbq.trans ⟨a, by rw [mul_comm, vaughan_mul_cQuot ha.2]⟩⟩,
            by rw [← vaughan_mul_cQuot ha.2]; exact mul_dvd_mul_left a hbq⟩
        · rintro ⟨⟨hb_prim, _⟩, hab⟩
          rw [← vaughan_mul_cQuot ha.2] at hab
          exact ⟨hb_prim, (mul_dvd_mul_iff_left ha.1.1).mp hab⟩
      · simp [haU]
    have hRHS : ∑ b ∈ cDivisors x, cLambda b *
          ∑ a ∈ (cDivisors (vaughan_cQuot x b)).filter (fun a => cyc5Norm a ≤ U), (cMu a : ℝ) =
        ∑ p ∈ (cDivisors x ×ˢ cDivisors x).filter (fun p => p.1 * p.2 ∣ x ∧ cyc5Norm p.1 ≤ U),
          (cMu p.1 : ℝ) * cLambda p.2 := by
      conv_rhs => rw [Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [mem_cDivisors hx] at hb
      rw [Finset.mul_sum, Finset.sum_filter]
      have hsub : ∀ a ∈ cDivisors (vaughan_cQuot x b), a ∈ cDivisors x := fun a ha => by
        rw [mem_cDivisors (vaughan_cQuot_ne_zero hx hb.2)] at ha
        exact (mem_cDivisors hx).mpr ⟨ha.1, ha.2.trans ⟨b, by rw [mul_comm, vaughan_mul_cQuot hb.2]⟩⟩
      rw [← Finset.sum_subset hsub (by
        intro a ha ha_not
        rw [mem_cDivisors hx] at ha
        have hnot : ¬ (a * b ∣ x) := by
          intro hab
          rw [← vaughan_mul_cQuot hb.2, mul_comm a b] at hab
          exact ha_not ((mem_cDivisors (vaughan_cQuot_ne_zero hx hb.2)).mpr
            ⟨ha.1, (mul_dvd_mul_iff_left hb.1.1).mp hab⟩)
        simp [hnot])]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [mem_cDivisors (vaughan_cQuot_ne_zero hx hb.2)] at ha
      have hab : a * b ∣ x := by
        rw [← vaughan_mul_cQuot hb.2, mul_comm a b]
        exact mul_dvd_mul_left b ha.2
      by_cases haU : cyc5Norm a ≤ U
      · simp only [haU, hab, and_self, ↓reduceIte]; ring
      · simp [haU]
    rw [hLHS, hRHS]
  -- Step 2: Split the b-sum into N(b) ≤ V and N(b) > V
  rw [← Finset.sum_filter_add_sum_filter_not (cDivisors x) (fun b => cyc5Norm b ≤ V)] at hIa
  -- Part A: N(b) ≤ V equals Type Ib
  have hPartA : ∑ b ∈ (cDivisors x).filter (fun b => cyc5Norm b ≤ V), cLambda b *
        ∑ a ∈ (cDivisors (vaughan_cQuot x b)).filter (fun a => cyc5Norm a ≤ U), (cMu a : ℝ) =
      ∑ d ∈ (cDivisors x).filter (fun d => cyc5Norm d ≤ U * V), vaughan_a U V d := by
    let S1 := (cDivisors x ×ˢ cDivisors x).filter
      (fun p => p.1 * p.2 ∣ x ∧ cyc5Norm p.1 ≤ U ∧ cyc5Norm p.2 ≤ V)
    let S2 := ((cDivisors x).filter (fun d => cyc5Norm d ≤ U * V)).sigma
      (fun d => (cDivisors d).filter (fun a => cyc5Norm a ≤ U ∧ cyc5Norm (vaughan_cQuot d a) ≤ V))
    have hL : ∑ b ∈ (cDivisors x).filter (fun b => cyc5Norm b ≤ V), cLambda b *
          ∑ a ∈ (cDivisors (vaughan_cQuot x b)).filter (fun a => cyc5Norm a ≤ U), (cMu a : ℝ) =
        ∑ p ∈ S1, (cMu p.1 : ℝ) * cLambda p.2 := by
      conv_lhs => rw [Finset.sum_filter]
      conv_rhs => simp only [S1]; rw [Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [mem_cDivisors hx] at hb
      by_cases hbV : cyc5Norm b ≤ V
      · simp only [hbV, ↓reduceIte, and_true]
        rw [Finset.sum_filter, Finset.mul_sum]
        have hsub : ∀ a ∈ cDivisors (vaughan_cQuot x b), a ∈ cDivisors x := fun a ha => by
          rw [mem_cDivisors (vaughan_cQuot_ne_zero hx hb.2)] at ha
          exact (mem_cDivisors hx).mpr ⟨ha.1, ha.2.trans ⟨b, by rw [mul_comm, vaughan_mul_cQuot hb.2]⟩⟩
        rw [← Finset.sum_subset hsub (by
          intro a ha ha_not
          rw [mem_cDivisors hx] at ha
          have hnot : ¬ (a * b ∣ x) := by
            intro hab
            rw [← vaughan_mul_cQuot hb.2, mul_comm a b] at hab
            exact ha_not ((mem_cDivisors (vaughan_cQuot_ne_zero hx hb.2)).mpr
              ⟨ha.1, (mul_dvd_mul_iff_left hb.1.1).mp hab⟩)
          simp [hnot])]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [mem_cDivisors (vaughan_cQuot_ne_zero hx hb.2)] at ha
        have hab : a * b ∣ x := by
          rw [← vaughan_mul_cQuot hb.2, mul_comm a b]
          exact mul_dvd_mul_left b ha.2
        by_cases haU : cyc5Norm a ≤ U
        · simp only [haU, hab, and_self, ↓reduceIte]; ring
        · simp [haU]
      · simp [hbV]
    have hR : ∑ d ∈ (cDivisors x).filter (fun d => cyc5Norm d ≤ U * V), vaughan_a U V d =
        ∑ s ∈ S2, (cMu s.2 : ℝ) * cLambda (vaughan_cQuot s.1 s.2) := by
      simp only [S2, vaughan_a, Finset.sum_sigma]
    rw [hL, hR]
    refine Finset.sum_bij'
      (fun p _ => ⟨toPrimary (p.1 * p.2), p.1⟩)
      (fun s _ => (s.2, toPrimary (vaughan_cQuot s.1 s.2)))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma,
        mem_cDivisors hx] at hp ⊢
      rcases hp with ⟨⟨⟨ha_prim, _⟩, ⟨hb_prim, _⟩⟩, hab_dvd, haU, hbV⟩
      have hab0 : p.1 * p.2 ≠ 0 := mul_ne_zero ha_prim.1 hb_prim.1
      have hass := toPrimary_associated hab0
      have hd_prim : IsPrimary (toPrimary (p.1 * p.2)) := isPrimary_toPrimary hab0
      have hd_dvd : toPrimary (p.1 * p.2) ∣ x := hass.symm.dvd.trans hab_dvd
      have hd_norm : cyc5Norm (toPrimary (p.1 * p.2)) ≤ U * V := by
        rw [cyc5Norm_toPrimary, cyc5Norm_mul]; exact Nat.mul_le_mul haU hbV
      have ha_d : p.1 ∣ toPrimary (p.1 * p.2) := (dvd_mul_right p.1 p.2).trans hass.dvd
      have hq_norm : cyc5Norm (vaughan_cQuot (toPrimary (p.1 * p.2)) p.1) ≤ V := by
        rw [vaughan_cyc5Norm_cQuot ha_prim.1 ha_d, cyc5Norm_toPrimary, cyc5Norm_mul,
          Nat.mul_div_right _ (cyc5Norm_pos ha_prim.1)]
        exact hbV
      exact ⟨⟨⟨hd_prim, hd_dvd⟩, hd_norm⟩,
        ⟨(mem_cDivisors hd_prim.1).mpr ⟨ha_prim, ha_d⟩, haU, hq_norm⟩⟩
    · intro s hs
      simp only [S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma,
        mem_cDivisors hx] at hs ⊢
      rcases hs with ⟨⟨⟨hd_prim, hd_dvd⟩, _⟩, ⟨ha_d, haU, hqV⟩⟩
      rw [mem_cDivisors hd_prim.1] at ha_d
      have hq0 := vaughan_cQuot_ne_zero hd_prim.1 ha_d.2
      have hb_prim := isPrimary_toPrimary hq0
      have hass := toPrimary_associated hq0
      have hab_ass : Associated (s.2 * toPrimary (vaughan_cQuot s.1 s.2)) s.1 := by
        rcases hass.symm with ⟨u, hu⟩
        exact ⟨u, by rw [mul_assoc, hu, vaughan_mul_cQuot ha_d.2]⟩
      have hq_dvd_s1 : vaughan_cQuot s.1 s.2 ∣ s.1 := ⟨s.2, by rw [mul_comm, vaughan_mul_cQuot ha_d.2]⟩
      refine ⟨⟨⟨ha_d.1, ha_d.2.trans hd_dvd⟩,
        ⟨hb_prim, hass.symm.dvd.trans (hq_dvd_s1.trans hd_dvd)⟩⟩,
        hab_ass.dvd.trans hd_dvd, haU, ?_⟩
      rw [cyc5Norm_toPrimary]; exact hqV
    · intro p hp
      simp only [S1, Finset.mem_filter, Finset.mem_product, mem_cDivisors hx] at hp
      rcases hp with ⟨⟨⟨ha_prim, _⟩, ⟨hb_prim, _⟩⟩, _, _, _⟩
      have hab0 : p.1 * p.2 ≠ 0 := mul_ne_zero ha_prim.1 hb_prim.1
      have hass := toPrimary_associated hab0
      rcases hass with ⟨u, hu⟩
      have hq_eq : vaughan_cQuot (toPrimary (p.1 * p.2)) p.1 = p.2 * (u : Cyc5) :=
        vaughan_cQuot_eq ha_prim.1 (by rw [← mul_assoc, hu])
      have htp : toPrimary (vaughan_cQuot (toPrimary (p.1 * p.2)) p.1) = p.2 := by
        rw [hq_eq, ← toPrimary_eq_of_associated (associated_mul_unit_right p.2 (u : Cyc5) u.isUnit),
          toPrimary_eq_self hb_prim]
      exact Prod.ext rfl htp
    · intro s hs
      simp only [S2, Finset.mem_sigma, Finset.mem_filter, mem_cDivisors hx] at hs
      rcases hs with ⟨⟨⟨hd_prim, _⟩, _⟩, ⟨ha_d, _, _⟩⟩
      rw [mem_cDivisors hd_prim.1] at ha_d
      have hq0 := vaughan_cQuot_ne_zero hd_prim.1 ha_d.2
      rcases (toPrimary_associated hq0).symm with ⟨u, hu⟩
      have hass : Associated (s.2 * toPrimary (vaughan_cQuot s.1 s.2)) s.1 :=
        ⟨u, by rw [mul_assoc, hu, vaughan_mul_cQuot ha_d.2]⟩
      ext
      · rw [toPrimary_eq_of_associated hass, toPrimary_eq_self hd_prim]
      · rfl
    · intro p hp
      simp only [S1, Finset.mem_filter, Finset.mem_product, mem_cDivisors hx] at hp
      rcases hp with ⟨⟨⟨ha_prim, _⟩, ⟨hb_prim, _⟩⟩, _, _, _⟩
      have hab0 : p.1 * p.2 ≠ 0 := mul_ne_zero ha_prim.1 hb_prim.1
      rcases toPrimary_associated hab0 with ⟨u, hu⟩
      have hq_eq : vaughan_cQuot (toPrimary (p.1 * p.2)) p.1 = p.2 * (u : Cyc5) :=
        vaughan_cQuot_eq ha_prim.1 (by rw [← mul_assoc, hu])
      rw [hq_eq, cLambda_of_associated (associated_mul_unit_right p.2 (u : Cyc5) u.isUnit)]
  -- Part B: N(b) > V splits into b = toPrimary x (giving cLambda x) and b ≠ toPrimary x (giving Type II)
  have htp_mem : toPrimary x ∈ (cDivisors x).filter (fun b => ¬ cyc5Norm b ≤ V) := by
    rw [Finset.mem_filter]
    exact ⟨vaughan_toPrimary_mem_cDivisors hx, by rw [cyc5Norm_toPrimary]; omega⟩
  have hPartB : ∑ b ∈ (cDivisors x).filter (fun b => ¬ cyc5Norm b ≤ V), cLambda b *
        ∑ a ∈ (cDivisors (vaughan_cQuot x b)).filter (fun a => cyc5Norm a ≤ U), (cMu a : ℝ) =
      cLambda x +
      ∑ k ∈ (cDivisors x).filter (fun k => U < cyc5Norm k ∧ V < cyc5Norm (vaughan_cQuot x k)),
        (vaughan_beta U k : ℝ) * cLambda (vaughan_cQuot x k) := by
    rw [← Finset.add_sum_erase _ _ htp_mem]
    -- Term b = toPrimary x gives cLambda x
    have hterm_tp : cLambda (toPrimary x) *
        ∑ a ∈ (cDivisors (vaughan_cQuot x (toPrimary x))).filter (fun a => cyc5Norm a ≤ U),
          (cMu a : ℝ) = cLambda x := by
      have hq_unit : IsUnit (vaughan_cQuot x (toPrimary x)) := by
        rcases (toPrimary_associated hx).symm with ⟨u, hu⟩
        have hq_eq : vaughan_cQuot x (toPrimary x) = (u : Cyc5) :=
          vaughan_cQuot_eq (isPrimary_toPrimary hx).1 hu
        rw [hq_eq]; exact u.isUnit
      rw [vaughan_cDivisors_of_isUnit hq_unit]
      have hfilt : ({1} : Finset Cyc5).filter (fun a => cyc5Norm a ≤ U) = {1} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl; rw [cyc5Norm_one]; exact hU
      rw [hfilt, Finset.sum_singleton, cMu_one, Int.cast_one, mul_one,
        ← cLambda_of_associated (toPrimary_associated hx)]
    rw [hterm_tp]
    congr 1
    -- Remaining terms: those with N(x/b) ≤ U vanish by Möbius inversion; those with N(x/b) > U biject to k
    have hzero : ∀ b ∈ ((cDivisors x).filter (fun b => ¬ cyc5Norm b ≤ V)).erase (toPrimary x),
        cyc5Norm (vaughan_cQuot x b) ≤ U →
        cLambda b * ∑ a ∈ (cDivisors (vaughan_cQuot x b)).filter (fun a => cyc5Norm a ≤ U), (cMu a : ℝ) = 0 := by
      intro b hb hqU
      rw [Finset.mem_erase, Finset.mem_filter, mem_cDivisors hx] at hb
      have hq0 := vaughan_cQuot_ne_zero hx hb.2.1.2
      have hq_nu : ¬ IsUnit (vaughan_cQuot x b) := by
        intro hu
        have hass : Associated b x := ⟨hu.unit, by rw [hu.unit_spec, vaughan_mul_cQuot hb.2.1.2]⟩
        exact hb.1 (by rw [← toPrimary_eq_self hb.2.1.1, toPrimary_eq_of_associated hass])
      have hfilt : (cDivisors (vaughan_cQuot x b)).filter (fun a => cyc5Norm a ≤ U) =
          cDivisors (vaughan_cQuot x b) := by
        ext a
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro ha
        rw [mem_cDivisors hq0] at ha
        obtain ⟨c, hc⟩ := ha.2
        have hc0 : c ≠ 0 := fun h0 => hq0 (by rw [hc, h0, mul_zero])
        exact (by rw [hc, cyc5Norm_mul]; exact Nat.le_mul_of_pos_right _ (cyc5Norm_pos hc0) :
          cyc5Norm a ≤ cyc5Norm (vaughan_cQuot x b)).trans hqU
      rw [hfilt]
      have hsum0 : (∑ a ∈ cDivisors (vaughan_cQuot x b), (cMu a : ℝ)) = 0 := by
        have hz := vaughan_sum_cMu_cDivisors hq0
        rw [if_neg hq_nu] at hz
        exact_mod_cast hz
      rw [hsum0, mul_zero]
    let Srem := (((cDivisors x).filter (fun b => ¬ cyc5Norm b ≤ V)).erase (toPrimary x)).filter
      (fun b => U < cyc5Norm (vaughan_cQuot x b))
    have hred : ∑ b ∈ ((cDivisors x).filter (fun b => ¬ cyc5Norm b ≤ V)).erase (toPrimary x),
          cLambda b * ∑ a ∈ (cDivisors (vaughan_cQuot x b)).filter (fun a => cyc5Norm a ≤ U), (cMu a : ℝ) =
        ∑ b ∈ Srem,
          cLambda b * ∑ a ∈ (cDivisors (vaughan_cQuot x b)).filter (fun a => cyc5Norm a ≤ U), (cMu a : ℝ) := by
      symm
      exact Finset.sum_subset (Finset.filter_subset _ _) fun b hb hnot => by
        rw [Finset.mem_filter] at hnot
        have hle : cyc5Norm (vaughan_cQuot x b) ≤ U := by
          by_contra hgt; exact hnot ⟨hb, by omega⟩
        exact hzero b hb hle
    rw [hred]
    refine Finset.sum_bij'
      (fun b _ => toPrimary (vaughan_cQuot x b))
      (fun k _ => toPrimary (vaughan_cQuot x k))
      ?_ ?_ ?_ ?_ ?_
    · intro b hb
      simp only [Srem, Finset.mem_filter, Finset.mem_erase, mem_cDivisors hx] at hb ⊢
      have hq0 := vaughan_cQuot_ne_zero hx hb.1.2.1.2
      have hk_prim := isPrimary_toPrimary hq0
      have hass := toPrimary_associated hq0
      have hk_dvd : toPrimary (vaughan_cQuot x b) ∣ x :=
        hass.symm.dvd.trans ⟨b, by rw [mul_comm, vaughan_mul_cQuot hb.1.2.1.2]⟩
      have hqb_ass := vaughan_cQuot_associated hx
        (⟨b, by rw [mul_comm, vaughan_mul_cQuot hb.1.2.1.2]⟩ : vaughan_cQuot x b ∣ x) hass
      have hqb_eq : vaughan_cQuot x (vaughan_cQuot x b) = b :=
        vaughan_cQuot_eq hq0 (by rw [mul_comm, vaughan_mul_cQuot hb.1.2.1.2])
      rw [hqb_eq] at hqb_ass
      refine ⟨⟨hk_prim, hk_dvd⟩, ?_, ?_⟩
      · rw [cyc5Norm_toPrimary]; exact hb.2
      · rw [← cyc5Norm_of_associated hqb_ass]; omega
    · intro k hk
      simp only [Srem, Finset.mem_filter, Finset.mem_erase, mem_cDivisors hx] at hk ⊢
      have hq0 := vaughan_cQuot_ne_zero hx hk.1.2
      have hb_prim := isPrimary_toPrimary hq0
      have hass := toPrimary_associated hq0
      have hb_dvd : toPrimary (vaughan_cQuot x k) ∣ x :=
        hass.symm.dvd.trans ⟨k, by rw [mul_comm, vaughan_mul_cQuot hk.1.2]⟩
      have hqk_ass := vaughan_cQuot_associated hx
        (⟨k, by rw [mul_comm, vaughan_mul_cQuot hk.1.2]⟩ : vaughan_cQuot x k ∣ x) hass
      have hqk_eq : vaughan_cQuot x (vaughan_cQuot x k) = k :=
        vaughan_cQuot_eq hq0 (by rw [mul_comm, vaughan_mul_cQuot hk.1.2])
      rw [hqk_eq] at hqk_ass
      refine ⟨⟨?_, ⟨hb_prim, hb_dvd⟩, ?_⟩, ?_⟩
      · intro heq
        have hnorm := congrArg cyc5Norm heq
        rw [cyc5Norm_toPrimary, cyc5Norm_toPrimary, vaughan_cyc5Norm_cQuot hk.1.1.1 hk.1.2] at hnorm
        have hmul := vaughan_cyc5Norm_mul_cQuot hk.1.2
        have hqpos := cyc5Norm_pos hq0
        have hkpos := cyc5Norm_pos hk.1.1.1
        have hk1 : cyc5Norm k = 1 := by
          have : cyc5Norm (vaughan_cQuot x k) = cyc5Norm x := by
            rw [← vaughan_cyc5Norm_cQuot hk.1.1.1 hk.1.2] at hnorm; exact hnorm
          rw [this] at hmul
          nlinarith
        omega
      · rw [cyc5Norm_toPrimary]; omega
      · rw [← cyc5Norm_of_associated hqk_ass]; exact hk.2.1
    · intro b hb
      simp only [Srem, Finset.mem_filter, Finset.mem_erase, mem_cDivisors hx] at hb
      have hq0 := vaughan_cQuot_ne_zero hx hb.1.2.1.2
      have hq_dvd : vaughan_cQuot x b ∣ x := ⟨b, by rw [mul_comm, vaughan_mul_cQuot hb.1.2.1.2]⟩
      have hq_eq : vaughan_cQuot x (vaughan_cQuot x b) = b :=
        vaughan_cQuot_eq hq0 (by rw [mul_comm, vaughan_mul_cQuot hb.1.2.1.2])
      have hass := vaughan_cQuot_associated hx hq_dvd (toPrimary_associated hq0)
      rw [hq_eq] at hass
      rw [← toPrimary_eq_of_associated hass, toPrimary_eq_self hb.1.2.1.1]
    · intro k hk
      simp only [Finset.mem_filter, mem_cDivisors hx] at hk
      have hq0 := vaughan_cQuot_ne_zero hx hk.1.2
      have hq_dvd : vaughan_cQuot x k ∣ x := ⟨k, by rw [mul_comm, vaughan_mul_cQuot hk.1.2]⟩
      have hq_eq : vaughan_cQuot x (vaughan_cQuot x k) = k :=
        vaughan_cQuot_eq hq0 (by rw [mul_comm, vaughan_mul_cQuot hk.1.2])
      have hass := vaughan_cQuot_associated hx hq_dvd (toPrimary_associated hq0)
      rw [hq_eq] at hass
      rw [← toPrimary_eq_of_associated hass, toPrimary_eq_self hk.1.1]
    · intro b hb
      simp only [Srem, Finset.mem_filter, Finset.mem_erase, mem_cDivisors hx] at hb
      have hq0 := vaughan_cQuot_ne_zero hx hb.1.2.1.2
      have hass := toPrimary_associated hq0
      have hqb_ass := vaughan_cQuot_associated hx
        (⟨b, by rw [mul_comm, vaughan_mul_cQuot hb.1.2.1.2]⟩ : vaughan_cQuot x b ∣ x) hass
      have hqb_eq : vaughan_cQuot x (vaughan_cQuot x b) = b :=
        vaughan_cQuot_eq hq0 (by rw [mul_comm, vaughan_mul_cQuot hb.1.2.1.2])
      rw [hqb_eq] at hqb_ass
      rw [cLambda_of_associated hqb_ass, vaughan_beta, cDivisors_of_associated hass]
      push_cast; ring
  rw [hPartA, hPartB] at hIa
  linarith

/-- Vaughan cutoff parameter `U = V = ⌊N^(1/3)⌋₊`. -/
noncomputable def vaughan_param (z : Cyc5) : ℕ :=
  ⌊(cyc5Norm z : ℝ) ^ (1 / 3 : ℝ)⌋₊

lemma vaughan_param_ge_one {z : Cyc5} (hN : 10 ^ 8 ≤ cyc5Norm z) :
    1 ≤ vaughan_param z := by
  unfold vaughan_param
  refine Nat.le_floor ?_
  have h1 : (1 : ℝ) ≤ (cyc5Norm z : ℝ) := by exact_mod_cast (by omega : 1 ≤ cyc5Norm z)
  exact Real.one_le_rpow h1 (by norm_num)

lemma vaughan_param_lt_norm_of_mem_primeBox {z x : Cyc5} (hz : IsPrimary z)
    (hN : 10 ^ 8 ≤ cyc5Norm z) (hx : x ∈ primeBox z) :
    vaughan_param z < cyc5Norm x := by
  have hNx := (cyc5Norm_bounds_of_mem_primeBox hz hN hx).1
  have hNpos : (0 : ℝ) < (cyc5Norm z : ℝ) := by exact_mod_cast (by omega : 0 < cyc5Norm z)
  have hU : (vaughan_param z : ℝ) ≤ (cyc5Norm z : ℝ) ^ (1 / 3 : ℝ) :=
    Nat.floor_le (by positivity)
  have hlt : (cyc5Norm z : ℝ) ^ (1 / 3 : ℝ) < (cyc5Norm z : ℝ) / 14400 := by
    have hpow3 : ((cyc5Norm z : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (cyc5Norm z : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    have hge : (400 : ℝ) ≤ (cyc5Norm z : ℝ) ^ (1 / 3 : ℝ) := by
      have h1 : (400 : ℝ) ^ 3 ≤ ((cyc5Norm z : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
        rw [hpow3]; norm_num; exact_mod_cast (by omega : 64000000 ≤ cyc5Norm z)
      exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) h1
    have hge2 : (400 : ℝ) ^ 2 ≤ ((cyc5Norm z : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by nlinarith
    nlinarith [hpow3, hge, hge2]
  exact_mod_cast (hU.trans_lt (hlt.trans_le hNx))

/-- Exact set of multipliers `m : Cyc5` such that `d * m ∈ primeBox z`. -/
noncomputable def vaughan_multSet (z d : Cyc5) : Finset Cyc5 := by
  classical
  exact ((primeBox z).filter (fun x => d ∣ x)).image (fun x => vaughan_cQuot x d)

lemma vaughan_mem_multSet {z d m : Cyc5} (hd : d ≠ 0) :
    m ∈ vaughan_multSet z d ↔ d * m ∈ primeBox z := by
  classical
  simp only [vaughan_multSet, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, hdx⟩, rfl⟩
    rw [vaughan_mul_cQuot hdx]; exact hx
  · intro hdm
    exact ⟨d * m, ⟨hdm, dvd_mul_right d m⟩, vaughan_cQuot_eq hd rfl⟩

/-- Type Ia exponential sum in Vaughan's decomposition. -/
noncomputable def vaughan_TypeIa (z : Cyc5) (t0 t1 t2 t3 : ℝ) : ℂ :=
  ∑ d ∈ cPrimaryBall (vaughan_param z), (cMu d : ℂ) *
    ∑ m ∈ vaughan_multSet z d, ((Real.log (cyc5Norm m : ℝ) : ℝ) : ℂ) * e4 t0 t1 t2 t3 (d * m)

/-- Type Ib exponential sum in Vaughan's decomposition. -/
noncomputable def vaughan_TypeIb (z : Cyc5) (t0 t1 t2 t3 : ℝ) : ℂ :=
  ∑ d ∈ cPrimaryBall (vaughan_param z * vaughan_param z),
    ((vaughan_a (vaughan_param z) (vaughan_param z) d : ℝ) : ℂ) *
      ∑ m ∈ vaughan_multSet z d, e4 t0 t1 t2 t3 (d * m)

/-- Type II exponential sum in Vaughan's decomposition. -/
noncomputable def vaughan_TypeII (z : Cyc5) (t0 t1 t2 t3 : ℝ) : ℂ :=
  ∑ k ∈ (cPrimaryBall (cyc5Norm z / vaughan_param z)).filter (fun k => vaughan_param z < cyc5Norm k),
    ((vaughan_beta (vaughan_param z) k : ℤ) : ℂ) *
      ∑ y ∈ (vaughan_multSet z k).filter (fun y => vaughan_param z < cyc5Norm y),
        ((cLambda y : ℝ) : ℂ) * e4 t0 t1 t2 t3 (k * y)

/-- Complete Vaughan decomposition of `primeExpSum z t0 t1 t2 t3`. -/
theorem vaughan_primeExpSum_decomp {z : Cyc5} (hz : IsPrimary z) (hN : 10 ^ 8 ≤ cyc5Norm z)
    (t0 t1 t2 t3 : ℝ) :
    primeExpSum z t0 t1 t2 t3 =
      vaughan_TypeIa z t0 t1 t2 t3 - vaughan_TypeIb z t0 t1 t2 t3 - vaughan_TypeII z t0 t1 t2 t3 := by
  classical
  let U := vaughan_param z
  have hU1 : 1 ≤ U := vaughan_param_ge_one hN
  unfold primeExpSum
  have hpt : ∀ x ∈ primeBox z,
      ((cLambda x : ℝ) : ℂ) * e4 t0 t1 t2 t3 x =
      (∑ d ∈ (cDivisors x).filter (fun d => cyc5Norm d ≤ U),
        (cMu d : ℂ) * ((Real.log (cyc5Norm (vaughan_cQuot x d) : ℝ) : ℝ) : ℂ) * e4 t0 t1 t2 t3 x) -
      (∑ d ∈ (cDivisors x).filter (fun d => cyc5Norm d ≤ U * U),
        ((vaughan_a U U d : ℝ) : ℂ) * e4 t0 t1 t2 t3 x) -
      (∑ k ∈ (cDivisors x).filter (fun k => U < cyc5Norm k ∧ U < cyc5Norm (vaughan_cQuot x k)),
        ((vaughan_beta U k : ℤ) : ℂ) * ((cLambda (vaughan_cQuot x k) : ℝ) : ℂ) * e4 t0 t1 t2 t3 x) := by
    intro x hx
    have hx0 := ne_zero_of_mem_primeBox hz hN hx
    have hxU := vaughan_param_lt_norm_of_mem_primeBox hz hN hx
    have hid := vaughan_pointwise_identity (U := U) (V := U) hU1 hx0 hxU
    rw [hid]
    simp only [Complex.ofReal_sub, sub_mul, Complex.ofReal_sum, Finset.sum_mul,
      Complex.ofReal_mul, Complex.ofReal_intCast]
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  -- Helper for swapping ∑_{x ∈ primeBox z} ∑_{d ∈ cDivisors x, P d} f d (x/d)
  have hIa_eq : ∑ x ∈ primeBox z, ∑ d ∈ (cDivisors x).filter (fun d => cyc5Norm d ≤ U),
        (cMu d : ℂ) * ((Real.log (cyc5Norm (vaughan_cQuot x d) : ℝ) : ℝ) : ℂ) * e4 t0 t1 t2 t3 x =
      vaughan_TypeIa z t0 t1 t2 t3 := by
    unfold vaughan_TypeIa
    have h1 : ∀ d ∈ cPrimaryBall U,
        (cMu d : ℂ) * ∑ m ∈ vaughan_multSet z d, ((Real.log (cyc5Norm m : ℝ) : ℝ) : ℂ) * e4 t0 t1 t2 t3 (d * m) =
        ∑ x ∈ (primeBox z).filter (fun x => d ∣ x),
          (cMu d : ℂ) * ((Real.log (cyc5Norm (vaughan_cQuot x d) : ℝ) : ℝ) : ℂ) * e4 t0 t1 t2 t3 x := by
      intro d hd
      have hd0 := (mem_cPrimaryBall.mp hd).1.1
      rw [Finset.mul_sum]
      refine Finset.sum_bij'
        (fun m _ => d * m)
        (fun x _ => vaughan_cQuot x d)
        ?_ ?_ ?_ ?_ ?_
      · intro m hm
        rw [vaughan_mem_multSet hd0] at hm
        exact Finset.mem_filter.mpr ⟨hm, dvd_mul_right d m⟩
      · intro x hx
        rw [Finset.mem_filter] at hx
        rw [vaughan_mem_multSet hd0, vaughan_mul_cQuot hx.2]; exact hx.1
      · intro m _; exact vaughan_cQuot_eq hd0 rfl
      · intro x hx; rw [Finset.mem_filter] at hx; exact vaughan_mul_cQuot hx.2
      · intro m _; rw [vaughan_cQuot_eq hd0 rfl, mul_assoc]
    rw [Finset.sum_congr rfl h1]
    have hcomm : ∑ d ∈ cPrimaryBall U, ∑ x ∈ (primeBox z).filter (fun x => d ∣ x),
          (cMu d : ℂ) * ((Real.log (cyc5Norm (vaughan_cQuot x d) : ℝ) : ℝ) : ℂ) * e4 t0 t1 t2 t3 x =
        ∑ x ∈ primeBox z, ∑ d ∈ (cPrimaryBall U).filter (fun d => d ∣ x),
          (cMu d : ℂ) * ((Real.log (cyc5Norm (vaughan_cQuot x d) : ℝ) : ℝ) : ℂ) * e4 t0 t1 t2 t3 x := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx0 := ne_zero_of_mem_primeBox hz hN hx
    congr 1
    ext d
    simp only [Finset.mem_filter, mem_cDivisors hx0, mem_cPrimaryBall]
    tauto
  have hIb_eq : ∑ x ∈ primeBox z, ∑ d ∈ (cDivisors x).filter (fun d => cyc5Norm d ≤ U * U),
        ((vaughan_a U U d : ℝ) : ℂ) * e4 t0 t1 t2 t3 x =
      vaughan_TypeIb z t0 t1 t2 t3 := by
    unfold vaughan_TypeIb
    have h1 : ∀ d ∈ cPrimaryBall (U * U),
        ((vaughan_a U U d : ℝ) : ℂ) * ∑ m ∈ vaughan_multSet z d, e4 t0 t1 t2 t3 (d * m) =
        ∑ x ∈ (primeBox z).filter (fun x => d ∣ x), ((vaughan_a U U d : ℝ) : ℂ) * e4 t0 t1 t2 t3 x := by
      intro d hd
      have hd0 := (mem_cPrimaryBall.mp hd).1.1
      rw [Finset.mul_sum]
      refine Finset.sum_bij'
        (fun m _ => d * m)
        (fun x _ => vaughan_cQuot x d)
        ?_ ?_ ?_ ?_ ?_
      · intro m hm
        rw [vaughan_mem_multSet hd0] at hm
        exact Finset.mem_filter.mpr ⟨hm, dvd_mul_right d m⟩
      · intro x hx
        rw [Finset.mem_filter] at hx
        rw [vaughan_mem_multSet hd0, vaughan_mul_cQuot hx.2]; exact hx.1
      · intro m _; exact vaughan_cQuot_eq hd0 rfl
      · intro x hx; rw [Finset.mem_filter] at hx; exact vaughan_mul_cQuot hx.2
      · intro _ _; rfl
    rw [Finset.sum_congr rfl h1]
    have hcomm : ∑ d ∈ cPrimaryBall (U * U), ∑ x ∈ (primeBox z).filter (fun x => d ∣ x),
          ((vaughan_a U U d : ℝ) : ℂ) * e4 t0 t1 t2 t3 x =
        ∑ x ∈ primeBox z, ∑ d ∈ (cPrimaryBall (U * U)).filter (fun d => d ∣ x),
          ((vaughan_a U U d : ℝ) : ℂ) * e4 t0 t1 t2 t3 x := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx0 := ne_zero_of_mem_primeBox hz hN hx
    congr 1
    ext d
    simp only [Finset.mem_filter, mem_cDivisors hx0, mem_cPrimaryBall]
    tauto
  have hII_eq : ∑ x ∈ primeBox z,
        ∑ k ∈ (cDivisors x).filter (fun k => U < cyc5Norm k ∧ U < cyc5Norm (vaughan_cQuot x k)),
          ((vaughan_beta U k : ℤ) : ℂ) * ((cLambda (vaughan_cQuot x k) : ℝ) : ℂ) * e4 t0 t1 t2 t3 x =
      vaughan_TypeII z t0 t1 t2 t3 := by
    unfold vaughan_TypeII
    have h1 : ∀ k ∈ (cPrimaryBall (cyc5Norm z / U)).filter (fun k => U < cyc5Norm k),
        ((vaughan_beta U k : ℤ) : ℂ) *
          ∑ y ∈ (vaughan_multSet z k).filter (fun y => U < cyc5Norm y),
            ((cLambda y : ℝ) : ℂ) * e4 t0 t1 t2 t3 (k * y) =
        ∑ x ∈ (primeBox z).filter (fun x => k ∣ x ∧ U < cyc5Norm (vaughan_cQuot x k)),
          ((vaughan_beta U k : ℤ) : ℂ) * ((cLambda (vaughan_cQuot x k) : ℝ) : ℂ) * e4 t0 t1 t2 t3 x := by
      intro k hk
      rw [Finset.mem_filter, mem_cPrimaryBall] at hk
      have hk0 := hk.1.1.1
      rw [Finset.mul_sum]
      refine Finset.sum_bij'
        (fun y _ => k * y)
        (fun x _ => vaughan_cQuot x k)
        ?_ ?_ ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_filter, vaughan_mem_multSet hk0] at hy
        rw [Finset.mem_filter, vaughan_cQuot_eq hk0 rfl]
        exact ⟨hy.1, dvd_mul_right k y, hy.2⟩
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        rw [vaughan_mem_multSet hk0, vaughan_mul_cQuot hx.2.1]
        exact ⟨hx.1, hx.2.2⟩
      · intro y _; exact vaughan_cQuot_eq hk0 rfl
      · intro x hx; rw [Finset.mem_filter] at hx; exact vaughan_mul_cQuot hx.2.1
      · intro y _; rw [vaughan_cQuot_eq hk0 rfl, mul_assoc]
    rw [Finset.sum_congr rfl h1]
    have hcomm : ∑ k ∈ (cPrimaryBall (cyc5Norm z / U)).filter (fun k => U < cyc5Norm k),
          ∑ x ∈ (primeBox z).filter (fun x => k ∣ x ∧ U < cyc5Norm (vaughan_cQuot x k)),
            ((vaughan_beta U k : ℤ) : ℂ) * ((cLambda (vaughan_cQuot x k) : ℝ) : ℂ) * e4 t0 t1 t2 t3 x =
        ∑ x ∈ primeBox z,
          ∑ k ∈ ((cPrimaryBall (cyc5Norm z / U)).filter (fun k => U < cyc5Norm k)).filter
            (fun k => k ∣ x ∧ U < cyc5Norm (vaughan_cQuot x k)),
            ((vaughan_beta U k : ℤ) : ℂ) * ((cLambda (vaughan_cQuot x k) : ℝ) : ℂ) * e4 t0 t1 t2 t3 x := by
      let Kset := (cPrimaryBall (cyc5Norm z / U)).filter (fun k => U < cyc5Norm k)
      change ∑ k ∈ Kset, ∑ x ∈ (primeBox z).filter (fun x => k ∣ x ∧ U < cyc5Norm (vaughan_cQuot x k)), _ =
        ∑ x ∈ primeBox z, ∑ k ∈ Kset.filter (fun k => k ∣ x ∧ U < cyc5Norm (vaughan_cQuot x k)), _
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx0 := ne_zero_of_mem_primeBox hz hN hx
    have hxN := (cyc5Norm_bounds_of_mem_primeBox hz hN hx).2
    congr 1
    ext k
    simp only [Finset.mem_filter, mem_cDivisors hx0, mem_cPrimaryBall]
    constructor
    · rintro ⟨⟨hk_prim, hkx⟩, hkU, hqU⟩
      have hkle : cyc5Norm k ≤ cyc5Norm z / U := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < U)]
        have hmul := vaughan_cyc5Norm_mul_cQuot hkx
        calc cyc5Norm k * U ≤ cyc5Norm k * cyc5Norm (vaughan_cQuot x k) :=
              Nat.mul_le_mul_left _ (by omega)
          _ = cyc5Norm x := hmul
          _ ≤ cyc5Norm z := hxN
      exact ⟨⟨⟨hk_prim, hkle⟩, hkU⟩, hkx, hqU⟩
    · rintro ⟨⟨⟨hk_prim, _⟩, hkU⟩, hkx, hqU⟩
      exact ⟨⟨hk_prim, hkx⟩, hkU, hqU⟩
  rw [hIa_eq, hIb_eq, hII_eq]

end Cyc5Mitsui

import Mathlib
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Arithmetic
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Torus
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Shared

/-!
# ZS3Vaughan: Vaughan's identity in Z[sqrt 3] (port of QGold5Vaughan)

Namespace `ZS3Mitsui`. No template module is used. Divisors, the Type I / Type II outer variables
and all divisor counts range over `IsRep` representatives (both norm signs), so that the Moebius
and von Mangoldt convolution identities hold for every nonzero element. `IsPrimary` (total
positivity) is only used for the target `z` of the final decomposition.

## INTERFACE DIFFERENCES FROM THE TEMPLATE (QGold5Vaughan) -- read before porting

Renamed AND restated with `IsRep` in place of `IsPrimary` (the main versions):
* `isPrimary_eq_of_associated` -> `isRep_eq_of_associated (ha : IsRep a) (hb : IsRep b)`.
* `isCoprime_of_distinct_primary_primes` -> `isCoprime_of_distinct_rep_primes` (`IsRep p`,
  `IsRep q`).
* `exists_primary_prime_dvd` -> `exists_rep_prime_dvd : ∃ p, IsRep p ∧ Prime p ∧ p ∣ z`
  (the template name is NOT provided: a primary prime divisor need not exist).
* `prod_primary_primes_ne_zero`, `prod_primary_primes_dvd`, `prod_primary_primes_squarefree`,
  `qPrimeDivisors_prod_primary_primes` -> `prod_rep_primes_ne_zero`, `prod_rep_primes_dvd`,
  `prod_rep_primes_squarefree`, `qPrimeDivisors_prod_rep_primes` (hypotheses `IsRep p ∧ ...`).
* `squarefree_primary_eq_toPrimary_prod` -> `squarefree_rep_eq_toRep_prod (hd : IsRep d)`
  with `toRep` on the right (template name NOT provided).
* `vaughan_card_qPrimaryBall_le_linear`, `card_qPrimaryBall_le_linear_all`,
  `sum_inv_qnorm_qPrimaryBall` -> `vaughan_card_qRepBall_le_linear`,
  `card_qRepBall_le_linear_all`, `sum_inv_qnorm_qRepBall` (over `qRepBall X`; constants 289,
  289, 2000 unchanged).

Same name, statement changed:
* `sum_qDivisors_card_sq_le X`: the sum is over `u ∈ qRepBall X` (template: `qPrimaryBall X`);
  constant `3 * 10 ^ 12` unchanged. The `qPrimaryBall` form is `sum_qDivisors_card_sq_le_primary`.
* `vaughanTypeIa`, `vaughanTypeIb`, `vaughanTypeII`: the outer variable ranges over
  `qRepBall (vaughanCutoff z)`, `qRepBall (vaughanCutoff z * vaughanCutoff z)`,
  `(qRepBall (qnorm z / vaughanCutoff z)).filter (fun m => vaughanCutoff z < qnorm m)`
  (template: `qPrimaryBall`). Summands verbatim.
* `vaughanCutoff_bounds`: `1 ≤ vaughanCutoff z ∧ vaughanCutoff z < qnorm z / 160`
  (template: `/ 100`).
* `vaughan_sum_qDivisors_qMu`, `vaughan_sum_qDivisors_qLambda`, `abs_vaughanCoeffB_le`,
  `abs_vaughanCoeffA_le`, `vaughanCoeffA_of_associated`, `pointwise_vaughan_identity`,
  `qPrimeDivisors_eq_empty_iff`: text verbatim, but `qDivisors` / `qPrimeDivisors` (ZS3Arithmetic)
  consist of `IsRep` elements; `vaughanCoeffA`, `vaughanCoeffB` are sums over such divisors.

Unchanged (name and statement, type `ZS3`): `qDiv`, `mul_qDiv`, `qDiv_mul_right`, `qDiv_ne_zero`,
`qnorm_qDiv`, `isPrimary_ne_of_not_associated`, `isCoprime_of_prime_not_dvd`,
`sum_powerset_neg_one_pow`, `vaughanCutoff`, `divBox`, `mem_divBox (hd : d ≠ 0)`,
`vaughan_decomposition_primeExpSum {z} (hz : IsPrimary z) (hN : 1000000 ≤ qnorm z) (t1 t2)`.

Template names kept as corollaries with the template statements (`IsPrimary` / `qPrimaryBall`),
all weaker than the versions above: `isPrimary_eq_of_associated`,
`isCoprime_of_distinct_primary_primes`, `prod_primary_primes_ne_zero`,
`prod_primary_primes_dvd`, `prod_primary_primes_squarefree`,
`qPrimeDivisors_prod_primary_primes`, `vaughan_card_qPrimaryBall_le_linear`,
`card_qPrimaryBall_le_linear_all`, `sum_inv_qnorm_qPrimaryBall`.

New: `sum_qDivisors_card_sq_le_primary`, `vaughanCutoff_ge_hundred :
1000000 ≤ qnorm z → 100 ≤ vaughanCutoff z`.

Internal changes: `two_le_qnorm_of_prime` replaces the false bound 4 on prime norms; the box
lower bound is `qnorm z / 160 ≤ qnorm x` (ZS3Torus).
-/

namespace ZS3Mitsui

open scoped BigOperators Classical
open Complex Real

/-! ### Section 1: Exact division, coprimality, and unique factorization helpers in `ZS3` -/

noncomputable def qDiv (x d : ZS3) : ZS3 :=
  if h : d ∣ x then Classical.choose h else 0

lemma mul_qDiv {d x : ZS3} (h : d ∣ x) : d * qDiv x d = x := by
  simp only [qDiv, dif_pos h]
  exact (Classical.choose_spec h).symm

lemma qDiv_mul_right {d y : ZS3} (hd : d ≠ 0) : qDiv (d * y) d = y := by
  have h : d ∣ d * y := dvd_mul_right d y
  exact mul_left_cancel₀ hd (mul_qDiv h)

lemma qDiv_ne_zero {d x : ZS3} (hx : x ≠ 0) (hd : d ∣ x) : qDiv x d ≠ 0 := by
  intro h0
  have := mul_qDiv hd
  rw [h0, mul_zero] at this
  exact hx this.symm

lemma qnorm_qDiv {d x : ZS3} (hd : d ∣ x) : qnorm d * qnorm (qDiv x d) = qnorm x := by
  rw [← qnorm_mul, mul_qDiv hd]

lemma isRep_eq_of_associated {a b : ZS3} (ha : IsRep a) (hb : IsRep b)
    (h : Associated a b) : a = b := by
  rw [← toRep_eq_of_isRep ha, ← toRep_eq_of_isRep hb]
  exact toRep_eq_iff_associated.mpr h

lemma isPrimary_ne_of_not_associated {a b : ZS3} (h : ¬ Associated a b) : a ≠ b := by
  intro heq; subst heq; exact h (Associated.refl a)

lemma isCoprime_of_prime_not_dvd {p x : ZS3} (hp : Prime p) (hnd : ¬ p ∣ x) :
    IsCoprime p x := by
  set g := EuclideanDomain.gcd p x
  have hgp : g ∣ p := EuclideanDomain.gcd_dvd_left p x
  have hgx : g ∣ x := EuclideanDomain.gcd_dvd_right p x
  have hgu : IsUnit g := by
    rcases hgp with ⟨c, hc⟩
    rcases hp.irreducible.isUnit_or_isUnit hc with hu | hcu
    · exact hu
    · exfalso
      rcases hcu with ⟨u, hu⟩
      have hpg : p ∣ g := by
        refine ⟨(u⁻¹ : ZS3ˣ), ?_⟩
        calc g = g * ((u : ZS3) * (u⁻¹ : ZS3ˣ)) := by
              rw [show ((u : ZS3) * (u⁻¹ : ZS3ˣ)) = 1 from by exact_mod_cast u.mul_inv,
                mul_one]
          _ = (g * c) * (u⁻¹ : ZS3ˣ) := by rw [← hu]; ring
          _ = p * (u⁻¹ : ZS3ˣ) := by rw [← hc]
      exact hnd (hpg.trans hgx)
  rcases hgu with ⟨u, hu⟩
  refine ⟨EuclideanDomain.gcdA p x * (u⁻¹ : ZS3ˣ), EuclideanDomain.gcdB p x * (u⁻¹ : ZS3ˣ), ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab p x
  calc EuclideanDomain.gcdA p x * (u⁻¹ : ZS3ˣ) * p +
        EuclideanDomain.gcdB p x * (u⁻¹ : ZS3ˣ) * x
      = (p * EuclideanDomain.gcdA p x + x * EuclideanDomain.gcdB p x) * (u⁻¹ : ZS3ˣ) := by ring
    _ = g * (u⁻¹ : ZS3ˣ) := by rw [← hbez]
    _ = (u : ZS3) * (u⁻¹ : ZS3ˣ) := by rw [← hu]
    _ = 1 := by exact_mod_cast u.mul_inv

lemma isCoprime_of_distinct_rep_primes {p q : ZS3} (hp1 : IsRep p) (hp2 : Prime p)
    (hq1 : IsRep q) (hq2 : Prime q) (hne : p ≠ q) : IsCoprime p q := by
  apply isCoprime_of_prime_not_dvd hp2
  intro hdvd
  exact hne (isRep_eq_of_associated hp1 hq1 (associated_of_prime_dvd_prime hp2 hq2 hdvd))

lemma exists_rep_prime_dvd {z : ZS3} (hz : z ≠ 0) (hnu : ¬ IsUnit z) :
    ∃ p : ZS3, IsRep p ∧ Prime p ∧ p ∣ z := by
  suffices ∀ n : ℕ, ∀ w : ZS3, qnorm w = n → w ≠ 0 → ¬ IsUnit w →
      ∃ p : ZS3, IsRep p ∧ Prime p ∧ p ∣ w from this (qnorm z) z rfl hz hnu
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w hn hw hwnu
    by_cases hirr : Irreducible w
    · have hp : Prime w := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
      refine ⟨toRep w, toRep_isRep hw, (toRep_associated w).prime_iff.mpr hp,
        (toRep_associated w).dvd⟩
    · rw [irreducible_iff] at hirr
      push Not at hirr
      rcases hirr hwnu with ⟨a, b, hab, hanu, hbnu⟩
      have ha0 : a ≠ 0 := by intro h; subst h; simp at hab; exact hw hab
      have hb0 : b ≠ 0 := by intro h; subst h; simp at hab; exact hw hab
      have ha_lt : qnorm a < n := by
        rw [← hn, hab, qnorm_mul]
        have ha_pos : 0 < qnorm a := (qnorm_pos_iff a).mpr ha0
        have hb_gt1 : 1 < qnorm b := by
          have hb_pos : 0 < qnorm b := (qnorm_pos_iff b).mpr hb0
          have hb_ne1 : qnorm b ≠ 1 := (qnorm_eq_one_iff b).not.mpr hbnu
          omega
        nlinarith
      rcases ih (qnorm a) ha_lt a rfl ha0 hanu with ⟨p, hp1, hp2, hpa⟩
      exact ⟨p, hp1, hp2, hpa.trans ⟨b, hab⟩⟩

lemma qPrimeDivisors_eq_empty_iff {z : ZS3} (hz : z ≠ 0) :
    qPrimeDivisors z = ∅ ↔ IsUnit z := by
  constructor
  · intro hemp
    by_contra hnu
    rcases exists_rep_prime_dvd hz hnu with ⟨p, hp1, hp2, hpd⟩
    have hmem : p ∈ qPrimeDivisors z := (mem_qPrimeDivisors hz).mpr ⟨hp1, hp2, hpd⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty p hmem
  · intro hu
    ext p
    simp only [mem_qPrimeDivisors hz, Finset.notMem_empty, iff_false]
    rintro ⟨_, hp, hpd⟩
    exact hp.not_isUnit (isUnit_of_dvd_unit hpd hu)

/-! ### Section 2: Möbius inversion identity `sum_qDivisors_qMu` -/

lemma prod_rep_primes_ne_zero (S : Finset ZS3)
    (hS : ∀ p ∈ S, IsRep p ∧ Prime p) : (∏ p ∈ S, p) ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_ne_zero (hS a (Finset.mem_insert_self a s)).2.ne_zero
      (ih fun p hp => hS p (Finset.mem_insert_of_mem hp))

lemma prod_rep_primes_dvd {S : Finset ZS3} {z : ZS3}
    (hS : ∀ p ∈ S, IsRep p ∧ Prime p ∧ p ∣ z) : (∏ p ∈ S, p) ∣ z := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha' := hS a (Finset.mem_insert_self a s)
    have hs_dvd : (∏ p ∈ s, p) ∣ z := ih fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : IsCoprime a (∏ p ∈ s, p) := by
      apply IsCoprime.prod_right
      intro p hp
      have hp' := hS p (Finset.mem_insert_of_mem hp)
      exact isCoprime_of_distinct_rep_primes ha'.1 ha'.2.1 hp'.1 hp'.2.1
        (fun heq => ha (heq ▸ hp))
    exact hcop.mul_dvd ha'.2.2 hs_dvd

lemma prod_rep_primes_squarefree (S : Finset ZS3)
    (hS : ∀ p ∈ S, IsRep p ∧ Prime p) : Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha' := hS a (Finset.mem_insert_self a s)
    have hcop : IsCoprime a (∏ p ∈ s, p) := by
      apply IsCoprime.prod_right
      intro p hp
      have hp' := hS p (Finset.mem_insert_of_mem hp)
      exact isCoprime_of_distinct_rep_primes ha'.1 ha'.2 hp'.1 hp'.2
        (fun heq => ha (heq ▸ hp))
    have hsf_s : Squarefree (∏ p ∈ s, p) := ih fun p hp => hS p (Finset.mem_insert_of_mem hp)
    intro x hxx
    by_cases hax : a ∣ x
    · exfalso
      rcases hax with ⟨c, rfl⟩
      have haa : a * a ∣ a * (∏ p ∈ s, p) := (mul_dvd_mul (dvd_mul_right a c) (dvd_mul_right a c)).trans hxx
      have hab : a ∣ ∏ p ∈ s, p := (mul_dvd_mul_iff_left ha'.2.ne_zero).mp haa
      exact ha'.2.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl hab)
    · have hcop_xa : IsCoprime (x * x) a := (isCoprime_of_prime_not_dvd ha'.2 hax).symm.mul_left
        (isCoprime_of_prime_not_dvd ha'.2 hax).symm
      have hxx_s : x * x ∣ ∏ p ∈ s, p := hcop_xa.dvd_of_dvd_mul_left hxx
      exact hsf_s x hxx_s

lemma qPrimeDivisors_prod_rep_primes (S : Finset ZS3)
    (hS : ∀ p ∈ S, IsRep p ∧ Prime p) :
    qPrimeDivisors (∏ p ∈ S, p) = S := by
  have hne : (∏ p ∈ S, p) ≠ 0 := prod_rep_primes_ne_zero S hS
  ext q
  rw [mem_qPrimeDivisors hne]
  constructor
  · rintro ⟨hq1, hq2, hqd⟩
    have hex : ∃ p ∈ S, q ∣ p := by
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty] at hqd
        exact (hq2.not_isUnit (isUnit_of_dvd_one hqd)).elim
      | insert a s ha ih =>
        rw [Finset.prod_insert ha] at hqd
        rcases hq2.dvd_or_dvd hqd with hqa | hqs
        · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
        · rcases ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
            (prod_rep_primes_ne_zero s fun p hp => hS p (Finset.mem_insert_of_mem hp)) hqs with
            ⟨p, hps, hqp⟩
          exact ⟨p, Finset.mem_insert_of_mem hps, hqp⟩
    rcases hex with ⟨p, hpS, hqp⟩
    have hp := hS p hpS
    have heq : q = p := isRep_eq_of_associated hq1 hp.1
      (associated_of_prime_dvd_prime hq2 hp.2 hqp)
    rwa [heq]
  · intro hqS
    have hq := hS q hqS
    exact ⟨hq.1, hq.2, Finset.dvd_prod_of_mem _ hqS⟩

lemma squarefree_rep_eq_toRep_prod {d : ZS3} (hd : IsRep d) (hsf : Squarefree d) :
    d = toRep (∏ p ∈ qPrimeDivisors d, p) := by
  have hne : d ≠ 0 := hd.ne_zero
  set P := ∏ p ∈ qPrimeDivisors d, p
  have hS : ∀ p ∈ qPrimeDivisors d, IsRep p ∧ Prime p ∧ p ∣ d :=
    fun p hp => (mem_qPrimeDivisors hne).mp hp
  have hPd : P ∣ d := prod_rep_primes_dvd hS
  rcases hPd with ⟨c, hc⟩
  have hc_unit : IsUnit c := by
    by_contra hnu
    have hc0 : c ≠ 0 := by intro h0; subst h0; simp at hc; exact hne hc
    rcases exists_rep_prime_dvd hc0 hnu with ⟨q, hq1, hq2, hqc⟩
    have hqd : q ∣ d := hqc.trans ⟨P, by rw [hc, mul_comm]⟩
    have hqmem : q ∈ qPrimeDivisors d := (mem_qPrimeDivisors hne).mpr ⟨hq1, hq2, hqd⟩
    have hqP : q ∣ P := Finset.dvd_prod_of_mem _ hqmem
    have hq2d : q * q ∣ d := by
      rw [hc]
      exact mul_dvd_mul hqP hqc
    exact hq2.not_isUnit (hsf q hq2d)
  have hass : Associated d P := ⟨hc_unit.unit⁻¹, by
    calc d * (hc_unit.unit⁻¹ : ZS3ˣ)
        = (P * (hc_unit.unit : ZS3)) * (hc_unit.unit⁻¹ : ZS3ˣ) := by rw [hc]; rfl
      _ = P * ((hc_unit.unit : ZS3) * (hc_unit.unit⁻¹ : ZS3ˣ)) := by ring
      _ = P := by
        rw [show ((hc_unit.unit : ZS3) * (hc_unit.unit⁻¹ : ZS3ˣ)) = 1 from
          by exact_mod_cast hc_unit.unit.mul_inv, mul_one]⟩
  rw [← toRep_eq_of_isRep hd, toRep_eq_iff_associated]
  exact hass

lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (T : Finset α) :
    ∑ S ∈ T.powerset, (-1 : ℤ) ^ S.card = if T = ∅ then 1 else 0 := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [if_neg (Finset.insert_ne_empty a s)]
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have h1 : ∀ S ∈ s.powerset, (-1 : ℤ) ^ (insert a S).card = -((-1 : ℤ) ^ S.card) := by
          intro S hS
          have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
          rw [Finset.card_insert_of_notMem haS, pow_succ]
          ring
        rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib, add_neg_cancel]
      · intro S1 hS1 S2 hS2 heq
        have ha1 : a ∉ S1 := fun h => ha (Finset.mem_powerset.mp hS1 h)
        have ha2 : a ∉ S2 := fun h => ha (Finset.mem_powerset.mp hS2 h)
        have := congrArg (fun t => t.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨S', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a S'))

lemma vaughan_sum_qDivisors_qMu {z : ZS3} (hz : z ≠ 0) :
    ∑ d ∈ qDivisors z, qMu d = if IsUnit z then 1 else 0 := by
  set T := qPrimeDivisors z
  have hT : ∀ p ∈ T, IsRep p ∧ Prime p ∧ p ∣ z :=
    fun p hp => (mem_qPrimeDivisors hz).mp hp
  have hsplit : ∑ d ∈ qDivisors z, qMu d =
      ∑ d ∈ (qDivisors z).filter (fun d => Squarefree d), qMu d := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdne : d ≠ 0 := ((mem_qDivisors hz).mp hd).1.ne_zero
    by_cases hsf : Squarefree d
    · simp [hsf]
    · simp [qMu, hdne, hsf]
  rw [hsplit]
  have hbij : ∑ d ∈ (qDivisors z).filter (fun d => Squarefree d), qMu d =
      ∑ S ∈ T.powerset, (-1 : ℤ) ^ S.card := by
    symm
    refine Finset.sum_bij (fun S _ => toRep (∏ p ∈ S, p)) ?_ ?_ ?_ ?_
    · intro S hS
      have hS' : ∀ p ∈ S, IsRep p ∧ Prime p ∧ p ∣ z :=
        fun p hp => hT p (Finset.mem_powerset.mp hS hp)
      have hne : (∏ p ∈ S, p) ≠ 0 := prod_rep_primes_ne_zero S fun p hp => ⟨(hS' p hp).1, (hS' p hp).2.1⟩
      rw [Finset.mem_filter, mem_qDivisors hz]
      refine ⟨⟨toRep_isRep hne, (toRep_associated _).dvd.trans (prod_rep_primes_dvd hS')⟩, ?_⟩
      exact (toRep_associated _).squarefree_iff.mpr
        (prod_rep_primes_squarefree S fun p hp => ⟨(hS' p hp).1, (hS' p hp).2.1⟩)
    · intro S1 hS1 S2 hS2 heq
      have h1 : ∀ p ∈ S1, IsRep p ∧ Prime p :=
        fun p hp => ⟨(hT p (Finset.mem_powerset.mp hS1 hp)).1, (hT p (Finset.mem_powerset.mp hS1 hp)).2.1⟩
      have h2 : ∀ p ∈ S2, IsRep p ∧ Prime p :=
        fun p hp => ⟨(hT p (Finset.mem_powerset.mp hS2 hp)).1, (hT p (Finset.mem_powerset.mp hS2 hp)).2.1⟩
      have hass : Associated (∏ p ∈ S1, p) (∏ p ∈ S2, p) := toRep_eq_iff_associated.mp heq
      have hpd := qPrimeDivisors_of_associated hass
      rwa [qPrimeDivisors_prod_rep_primes S1 h1, qPrimeDivisors_prod_rep_primes S2 h2] at hpd
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdd, hsf⟩
      rcases (mem_qDivisors hz).mp hdd with ⟨hdprim, hdz⟩
      refine ⟨qPrimeDivisors d, ?_, (squarefree_rep_eq_toRep_prod hdprim hsf).symm⟩
      rw [Finset.mem_powerset]
      intro p hp
      rcases (mem_qPrimeDivisors hdprim.ne_zero).mp hp with ⟨hp1, hp2, hpd⟩
      exact (mem_qPrimeDivisors hz).mpr ⟨hp1, hp2, hpd.trans hdz⟩
    · intro S hS
      have h1 : ∀ p ∈ S, IsRep p ∧ Prime p :=
        fun p hp => ⟨(hT p (Finset.mem_powerset.mp hS hp)).1, (hT p (Finset.mem_powerset.mp hS hp)).2.1⟩
      have hne : (∏ p ∈ S, p) ≠ 0 := prod_rep_primes_ne_zero S h1
      rw [qMu_of_associated (toRep_associated _)]
      simp only [qMu, if_neg hne, if_pos (prod_rep_primes_squarefree S h1),
        qPrimeDivisors_prod_rep_primes S h1]
  rw [hbij, sum_powerset_neg_one_pow]
  by_cases hu : IsUnit z
  · have hT0 : T = ∅ := (qPrimeDivisors_eq_empty_iff hz).mpr hu
    simp [hu, hT0]
  · have hT0 : T ≠ ∅ := mt (qPrimeDivisors_eq_empty_iff hz).mp hu
    simp [hu, hT0]

/-! ### Section 3: von Mangoldt identity `sum_qDivisors_qLambda` -/

lemma vaughan_sum_qDivisors_qLambda {z : ZS3} (hz : z ≠ 0) :
    ∑ d ∈ qDivisors z, qLambda d = Real.log (qnorm z : ℝ) := by
  suffices ∀ n : ℕ, ∀ w : ZS3, qnorm w = n → w ≠ 0 →
      ∑ d ∈ qDivisors w, qLambda d = Real.log (qnorm w : ℝ) from this (qnorm z) z rfl hz
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w hn hw
    by_cases hwu : IsUnit w
    · have h1 : qnorm w = 1 := (qnorm_eq_one_iff w).mpr hwu
      have hdiv : qDivisors w = {1} := by
        ext d
        simp only [mem_qDivisors hw, Finset.mem_singleton]
        constructor
        · rintro ⟨hdprim, hdw⟩
          exact isRep_eq_of_associated hdprim isRep_one
            (associated_one_iff_isUnit.mpr (isUnit_of_dvd_unit hdw hwu))
        · rintro rfl
          exact ⟨isRep_one, one_dvd w⟩
      rw [hdiv, Finset.sum_singleton, h1, Nat.cast_one, Real.log_one]
      unfold qLambda
      have hno : ¬ ∃ (p : ZS3) (k : ℕ), IsRep p ∧ Prime p ∧ 1 ≤ k ∧ Associated (p ^ k) 1 := by
        rintro ⟨p, k, _, hp, hk, ha⟩
        have hp1 : IsUnit (p ^ k) := associated_one_iff_isUnit.mp ha
        exact hp.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self p (by omega)) hp1)
      rw [dite_cond_eq_false (eq_false hno)]
    · rcases exists_rep_prime_dvd hw hwu with ⟨p, hp1, hp2, hpw⟩
      -- Extract the maximal power of p dividing w
      have hex_max : ∃ k : ℕ, 1 ≤ k ∧ p ^ k ∣ w ∧ ¬ p ^ (k + 1) ∣ w := by
        have hbd : ∀ j : ℕ, p ^ j ∣ w → j ≤ qnorm w := by
          intro j hjd
          have hnj : qnorm p ^ j ≤ qnorm w := by
            rw [← qnorm_pow]
            exact Nat.le_of_dvd ((qnorm_pos_iff w).mpr hw) (qnorm_dvd_of_dvd hjd)
          have hp4 : 2 ≤ qnorm p := two_le_qnorm_of_prime hp2
          have h2j : j ≤ 2 ^ j := Nat.le_of_lt Nat.lt_two_pow_self
          have hpow : 2 ^ j ≤ qnorm p ^ j := Nat.pow_le_pow_left (by omega) j
          omega
        set S := (Finset.Icc 1 (qnorm w)).filter (fun j => p ^ j ∣ w)
        have hS1 : 1 ∈ S := by
          rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨le_rfl, ?_⟩, by simpa using hpw⟩
          have hp4 := two_le_qnorm_of_prime hp2
          have := Nat.le_of_dvd ((qnorm_pos_iff w).mpr hw) (qnorm_dvd_of_dvd hpw)
          omega
        set k := S.max' ⟨1, hS1⟩
        have hkS : k ∈ S := Finset.max'_mem S ⟨1, hS1⟩
        rcases Finset.mem_filter.mp hkS with ⟨hkIcc, hkd⟩
        refine ⟨k, (Finset.mem_Icc.mp hkIcc).1, hkd, ?_⟩
        intro hk1
        have hle : k + 1 ≤ qnorm w := hbd (k + 1) hk1
        have hmem1 : k + 1 ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, hk1⟩
        have := Finset.le_max' S (k + 1) hmem1
        omega
      rcases hex_max with ⟨k, hk1, hpk_dvd, hpk1_ndvd⟩
      set u := qDiv w (p ^ k)
      have hu_eq : p ^ k * u = w := mul_qDiv hpk_dvd
      have hu0 : u ≠ 0 := qDiv_ne_zero hw hpk_dvd
      have hpu_ndvd : ¬ p ∣ u := by
        intro hpu
        rcases hpu with ⟨r, hr⟩
        apply hpk1_ndvd
        refine ⟨r, ?_⟩
        rw [← hu_eq, hr, pow_succ]; ring
      have hnorm_lt : qnorm u < n := by
        rw [← hn, ← hu_eq, qnorm_mul, qnorm_pow]
        have hu_pos : 0 < qnorm u := (qnorm_pos_iff u).mpr hu0
        have hp4 := two_le_qnorm_of_prime hp2
        have hpk_gt1 : 1 < qnorm p ^ k := by
          calc 1 < 2 := by omega
            _ ≤ qnorm p := hp4
            _ ≤ qnorm p ^ k := Nat.le_self_pow (by omega) _
        nlinarith
      -- Partition qDivisors w into divisors of u and multiples of p
      set D_u := qDivisors u
      set D_p := (Finset.Icc 1 k).image (fun j => toRep (p ^ j))
      have hdisj : Disjoint D_u D_p := by
        rw [Finset.disjoint_left]
        intro d hdu hdp
        rcases Finset.mem_image.mp hdp with ⟨j, hj, rfl⟩
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hp_dvd_d : p ∣ toRep (p ^ j) :=
          (dvd_pow_self p (by omega)).trans (toRep_associated _).symm.dvd
        exact hpu_ndvd (hp_dvd_d.trans ((mem_qDivisors hu0).mp hdu).2)
      have hsub : D_u ∪ D_p ⊆ qDivisors w := by
        intro d hd
        rw [mem_qDivisors hw]
        rcases Finset.mem_union.mp hd with hdu | hdp
        · rcases (mem_qDivisors hu0).mp hdu with ⟨hd1, hdu2⟩
          exact ⟨hd1, hdu2.trans ⟨p ^ k, by rw [← hu_eq, mul_comm]⟩⟩
        · rcases Finset.mem_image.mp hdp with ⟨j, hj, rfl⟩
          have hne_pj : p ^ j ≠ 0 := pow_ne_zero j hp2.ne_zero
          have hjle : j ≤ k := (Finset.mem_Icc.mp hj).2
          have hdvd_pk : p ^ j ∣ p ^ k := pow_dvd_pow p hjle
          exact ⟨toRep_isRep hne_pj,
            (toRep_associated _).dvd.trans (hdvd_pk.trans hpk_dvd)⟩
      have hzero_out : ∀ d ∈ qDivisors w, d ∉ D_u ∪ D_p → qLambda d = 0 := by
        intro d hdw hdnot
        unfold qLambda
        by_cases hex : ∃ (q : ZS3) (j : ℕ), IsRep q ∧ Prime q ∧ 1 ≤ j ∧ Associated (q ^ j) d
        · exfalso
          rcases hex with ⟨q, j, hq1, hq2, hj1, ha⟩
          rcases (mem_qDivisors hw).mp hdw with ⟨hd1, hdw2⟩
          have hqj_w : q ^ j ∣ w := ha.dvd.trans hdw2
          by_cases hqp : q = p
          · subst hqp
            have hjle : j ≤ k := by
              by_contra hgt
              have hk1le : k + 1 ≤ j := by omega
              exact hpk1_ndvd ((pow_dvd_pow q hk1le).trans hqj_w)
            have hdeq : d = toRep (q ^ j) := by
              rw [← toRep_eq_of_isRep hd1, toRep_eq_iff_associated]
              exact ha.symm
            apply hdnot
            rw [Finset.mem_union]; right
            rw [Finset.mem_image]
            exact ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjle⟩, hdeq.symm⟩
          · have hcop : IsCoprime (q ^ j) (p ^ k) :=
              (isCoprime_of_distinct_rep_primes hq1 hq2 hp1 hp2 hqp).pow
            have hqju : q ^ j ∣ u := hcop.dvd_of_dvd_mul_left (hu_eq.symm ▸ hqj_w)
            have hdu : d ∣ u := ha.symm.dvd.trans hqju
            apply hdnot
            rw [Finset.mem_union]; left
            exact (mem_qDivisors hu0).mpr ⟨hd1, hdu⟩
        · rw [dite_cond_eq_false (eq_false hex)]
      have hsum_eq : ∑ d ∈ qDivisors w, qLambda d =
          (∑ d ∈ D_u, qLambda d) + (∑ d ∈ D_p, qLambda d) := by
        rw [← Finset.sum_union hdisj]
        exact (Finset.sum_subset hsub hzero_out).symm
      rw [hsum_eq, ih (qnorm u) hnorm_lt u rfl hu0]
      have hDp_sum : ∑ d ∈ D_p, qLambda d = (k : ℝ) * Real.log (qnorm p : ℝ) := by
        rw [Finset.sum_image]
        · have hterm : ∀ j ∈ Finset.Icc 1 k, qLambda (toRep (p ^ j)) = Real.log (qnorm p : ℝ) := by
            intro j hj
            rw [qLambda_of_associated (toRep_associated _),
              qLambda_prime_pow hp2 (Finset.mem_Icc.mp hj).1]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]
          have hcard : k + 1 - 1 = k := by omega
          rw [hcard, nsmul_eq_mul]
        · intro j1 _ j2 _ heq
          have hnq : qnorm p ^ j1 = qnorm p ^ j2 := by
            have := congrArg qnorm heq
            simpa [qnorm_toRep, qnorm_pow] using this
          have hp4 := two_le_qnorm_of_prime hp2
          exact Nat.pow_right_injective (by omega : 1 < qnorm p) hnq
      rw [hDp_sum]
      have hnorm_w : (qnorm w : ℝ) = (qnorm p : ℝ) ^ k * (qnorm u : ℝ) := by
        rw [← hu_eq, qnorm_mul, qnorm_pow]; push_cast; ring
      have hp_pos : (0 : ℝ) < (qnorm p : ℝ) := by
        exact_mod_cast (qnorm_pos_iff p).mpr hp2.ne_zero
      have hu_pos : (0 : ℝ) < (qnorm u : ℝ) := by
        exact_mod_cast (qnorm_pos_iff u).mpr hu0
      rw [hnorm_w, Real.log_mul (pow_pos hp_pos k).ne' hu_pos.ne', Real.log_pow]
      ring

/-! ### Section 4: Linear ball count, harmonic sum, and divisor `L^2` bound -/

lemma vaughan_card_qRepBall_le_linear {X : ℕ} (hX : 1 ≤ X) :
    ((qRepBall X).card : ℝ) ≤ 289 * (X : ℝ) := by
  have h1 : ((qRepBall X).card : ℝ) ≤ (8 * ((Nat.sqrt X : ℝ) + 1) + 1) ^ 2 := by
    exact_mod_cast card_qRepBall_le X
  have hsq : (Nat.sqrt X : ℝ) ^ 2 ≤ (X : ℝ) := by
    rw [sq]; exact_mod_cast Nat.sqrt_le X
  have hsr : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at this
  have h1le : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have := Real.sqrt_le_sqrt this
    rwa [Real.sqrt_one] at this
  have hlin : 8 * ((Nat.sqrt X : ℝ) + 1) + 1 ≤ 17 * Real.sqrt (X : ℝ) := by linarith
  have hsq2 : (8 * ((Nat.sqrt X : ℝ) + 1) + 1) ^ 2 ≤ (17 * Real.sqrt (X : ℝ)) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt X), Real.sqrt_nonneg (X : ℝ)]
  have h17 : (17 * Real.sqrt (X : ℝ)) ^ 2 = 289 * (X : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  linarith

lemma card_qRepBall_le_linear_all (X : ℕ) :
    ((qRepBall X).card : ℝ) ≤ 289 * (X : ℝ) := by
  by_cases hX : X = 0
  · subst hX
    have hemp : qRepBall 0 = ∅ := by
      ext z
      simp only [mem_qRepBall, Finset.notMem_empty, iff_false]
      rintro ⟨hz, h0⟩
      have := (qnorm_pos_iff z).mpr hz.ne_zero
      omega
    simp [hemp]
  · exact vaughan_card_qRepBall_le_linear (Nat.one_le_iff_ne_zero.mpr hX)

lemma sum_inv_qnorm_qRepBall (X : ℕ) :
    ∑ x ∈ qRepBall X, (1 : ℝ) / (qnorm x : ℝ) ≤ 2000 * (Real.log (max (X : ℝ) 1) + 1) := by
  by_cases hX : X = 0
  · subst hX
    have hemp : qRepBall 0 = ∅ := by
      ext z
      simp only [mem_qRepBall, Finset.notMem_empty, iff_false]
      rintro ⟨hz, h0⟩
      have := (qnorm_pos_iff z).mpr hz.ne_zero
      omega
    simp [hemp]
  · have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr hX
    set K := Nat.log 2 X
    have hcover : qRepBall X ⊆
        (Finset.range (K + 1)).biUnion (fun j =>
          (qRepBall (2 ^ (j + 1))).filter (fun x => 2 ^ j ≤ qnorm x)) := by
      intro x hx
      rcases mem_qRepBall.mp hx with ⟨hxp, hxn⟩
      have hxpos : 0 < qnorm x := (qnorm_pos_iff x).mpr hxp.ne_zero
      set j := Nat.log 2 (qnorm x)
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_range.mpr ?_, ?_⟩
      · have hjle : j ≤ K := Nat.log_mono_right hxn
        omega
      · rw [Finset.mem_filter, mem_qRepBall]
        exact ⟨⟨hxp, (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (qnorm x)).le⟩,
          Nat.pow_log_le_self 2 (by omega)⟩
    have hnonneg : ∀ x : ZS3, (0 : ℝ) ≤ (1 : ℝ) / (qnorm x : ℝ) := fun x => by positivity
    calc ∑ x ∈ qRepBall X, (1 : ℝ) / (qnorm x : ℝ)
        ≤ ∑ x ∈ (Finset.range (K + 1)).biUnion (fun j =>
            (qRepBall (2 ^ (j + 1))).filter (fun x => 2 ^ j ≤ qnorm x)),
            (1 : ℝ) / (qnorm x : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun x _ _ => hnonneg x)
      _ ≤ ∑ j ∈ Finset.range (K + 1),
            ∑ x ∈ (qRepBall (2 ^ (j + 1))).filter (fun x => 2 ^ j ≤ qnorm x),
              (1 : ℝ) / (qnorm x : ℝ) := by
          have hbi : ∀ (I : Finset ℕ) (g : ℕ → Finset ZS3),
              ∑ x ∈ I.biUnion g, (1 : ℝ) / (qnorm x : ℝ) ≤
              ∑ j ∈ I, ∑ x ∈ g j, (1 : ℝ) / (qnorm x : ℝ) := by
            intro I g
            induction I using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.biUnion_insert, Finset.sum_insert ha]
              have hu : ∑ x ∈ g a ∪ s.biUnion g, (1 : ℝ) / (qnorm x : ℝ) =
                  (∑ x ∈ g a, (1 : ℝ) / (qnorm x : ℝ)) +
                  (∑ x ∈ (s.biUnion g) \ g a, (1 : ℝ) / (qnorm x : ℝ)) := by
                rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
              rw [hu]
              have hsdiff : ∑ x ∈ (s.biUnion g) \ g a, (1 : ℝ) / (qnorm x : ℝ) ≤
                  ∑ x ∈ s.biUnion g, (1 : ℝ) / (qnorm x : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x _ _ => hnonneg x)
              linarith
          exact hbi _ _
      _ ≤ ∑ j ∈ Finset.range (K + 1), (578 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hterm : ∀ x ∈ (qRepBall (2 ^ (j + 1))).filter (fun x => 2 ^ j ≤ qnorm x),
              (1 : ℝ) / (qnorm x : ℝ) ≤ (1 : ℝ) / ((2 : ℝ) ^ j) := by
            intro x hx
            have hge : (2 : ℝ) ^ j ≤ (qnorm x : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp hx).2
            exact one_div_le_one_div_of_le (pow_pos (by norm_num) j) hge
          calc ∑ x ∈ (qRepBall (2 ^ (j + 1))).filter (fun x => 2 ^ j ≤ qnorm x),
                  (1 : ℝ) / (qnorm x : ℝ)
              ≤ ∑ _x ∈ (qRepBall (2 ^ (j + 1))).filter (fun x => 2 ^ j ≤ qnorm x),
                  (1 : ℝ) / ((2 : ℝ) ^ j) := Finset.sum_le_sum hterm
            _ = (((qRepBall (2 ^ (j + 1))).filter (fun x => 2 ^ j ≤ qnorm x)).card : ℝ) *
                  ((1 : ℝ) / ((2 : ℝ) ^ j)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((qRepBall (2 ^ (j + 1))).card : ℝ) * ((1 : ℝ) / ((2 : ℝ) ^ j)) := by
                have hle : (((qRepBall (2 ^ (j + 1))).filter (fun x => 2 ^ j ≤ qnorm x)).card : ℝ) ≤
                    ((qRepBall (2 ^ (j + 1))).card : ℝ) := by
                  exact_mod_cast Finset.card_filter_le _ _
                exact mul_le_mul_of_nonneg_right hle (by positivity)
            _ ≤ (289 * ((2 ^ (j + 1) : ℕ) : ℝ)) * ((1 : ℝ) / ((2 : ℝ) ^ j)) := by
                exact mul_le_mul_of_nonneg_right (card_qRepBall_le_linear_all _) (by positivity)
            _ = 578 := by
                have hp : (2 : ℝ) ^ j ≠ 0 := (pow_pos (by norm_num) j).ne'
                push_cast
                rw [pow_succ]
                field_simp [hp]
                ring
      _ = ((K + 1 : ℕ) : ℝ) * 578 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 2000 * (Real.log (max (X : ℝ) 1) + 1) := by
          have hmax : max (X : ℝ) 1 = (X : ℝ) := max_eq_left (by exact_mod_cast hX1)
          rw [hmax]
          have h2K : (2 : ℝ) ^ K ≤ (X : ℝ) := by
            exact_mod_cast Nat.pow_log_le_self 2 (by omega)
          have hlogK := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) K) h2K
          rw [Real.log_pow] at hlogK
          have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
            have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
              have hb := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 4) (by norm_num) (by norm_num)
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
              have hup := (abs_le.mp hb).2
              norm_num at hup; linarith
            have := Real.log_lt_log (Real.exp_pos _) h1
            rwa [Real.log_exp] at this
          have hK_le : (K : ℝ) ≤ 2 * Real.log (X : ℝ) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) K]
          have hLnn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX1)
          push_cast
          linarith

lemma sum_qDivisors_card_sq_le (X : ℕ) :
    ∑ u ∈ qRepBall X, ((qDivisors u).card : ℝ) ^ 2 ≤
      3 * 10 ^ 12 * (X : ℝ) * (Real.log (max (X : ℝ) 1) + 1) ^ 3 := by
  -- Inject triples (u, d1, d2) with d1, d2 ∈ qDivisors u into 4-tuples (g, a, b, m)
  -- with g, a, b, m ∈ qRepBall X and qnorm g * qnorm a * qnorm b * qnorm m ≤ X.
  set T : Finset (ZS3 × ZS3 × ZS3) :=
    (qRepBall X).biUnion (fun u =>
      ((qDivisors u) ×ˢ (qDivisors u)).image (fun p => (u, p.1, p.2)))
  have hT_card : (T.card : ℝ) = ∑ u ∈ qRepBall X, ((qDivisors u).card : ℝ) ^ 2 := by
    have hdisj : (qRepBall X : Set ZS3).PairwiseDisjoint
        (fun u => ((qDivisors u) ×ˢ (qDivisors u)).image (fun p => (u, p.1, p.2))) := by
      intro u1 _ u2 _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rcases Finset.mem_image.mp ht1 with ⟨p1, _, rfl⟩
      rcases Finset.mem_image.mp ht2 with ⟨p2, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
    have hnat : T.card = ∑ u ∈ qRepBall X, (qDivisors u).card ^ 2 := by
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_product, sq]
      · intro p1 p2 heq
        exact Prod.ext (congrArg (fun t => t.2.1) heq) (congrArg (fun t => t.2.2) heq)
    rw [hnat]; push_cast; rfl
  set B := qRepBall X
  set Quad : Finset (ZS3 × ZS3 × ZS3 × ZS3) :=
    (B ×ˢ B ×ˢ B).biUnion (fun t =>
      (qRepBall (X / (qnorm t.1 * qnorm t.2.1 * qnorm t.2.2))).image
        (fun m => (t.1, t.2.1, t.2.2, m)))
  let f : ZS3 × ZS3 × ZS3 × ZS3 → ZS3 × ZS3 × ZS3 :=
    fun q => (toRep (q.1 * q.2.1 * q.2.2.1 * q.2.2.2),
              toRep (q.1 * q.2.1),
              toRep (q.1 * q.2.2.1))
  have hsub : T ⊆ Quad.image f := by
    intro t ht
    rcases Finset.mem_biUnion.mp ht with ⟨u, huB, htu⟩
    rcases Finset.mem_image.mp htu with ⟨⟨d1, d2⟩, hd12, rfl⟩
    rcases Finset.mem_product.mp hd12 with ⟨hd1, hd2⟩
    rcases mem_qRepBall.mp huB with ⟨hu_prim, hu_le⟩
    rcases (mem_qDivisors hu_prim.ne_zero).mp hd1 with ⟨hd1_prim, hd1_u⟩
    rcases (mem_qDivisors hu_prim.ne_zero).mp hd2 with ⟨hd2_prim, hd2_u⟩
    set g0 := EuclideanDomain.gcd d1 d2
    have hg0_d1 : g0 ∣ d1 := EuclideanDomain.gcd_dvd_left d1 d2
    have hg0_d2 : g0 ∣ d2 := EuclideanDomain.gcd_dvd_right d1 d2
    have hg0_ne : g0 ≠ 0 := fun h0 => hd1_prim.ne_zero (by rcases hg0_d1 with ⟨c, hc⟩; simpa [h0] using hc)
    set g := toRep g0
    have hg_prim : IsRep g := toRep_isRep hg0_ne
    have hg_d1 : g ∣ d1 := (toRep_associated g0).dvd.trans hg0_d1
    have hg_d2 : g ∣ d2 := (toRep_associated g0).dvd.trans hg0_d2
    set a0 := qDiv d1 g
    set b0 := qDiv d2 g
    have ha0_eq : g * a0 = d1 := mul_qDiv hg_d1
    have hb0_eq : g * b0 = d2 := mul_qDiv hg_d2
    have ha0_ne : a0 ≠ 0 := qDiv_ne_zero hd1_prim.ne_zero hg_d1
    have hb0_ne : b0 ≠ 0 := qDiv_ne_zero hd2_prim.ne_zero hg_d2
    set a := toRep a0
    set b := toRep b0
    have ha_prim : IsRep a := toRep_isRep ha0_ne
    have hb_prim : IsRep b := toRep_isRep hb0_ne
    have hcop_ab0 : IsCoprime a0 b0 := by
      have hbez := EuclideanDomain.gcd_eq_gcd_ab d1 d2
      rcases (toRep_associated g0) with ⟨ug, hug⟩
      -- g * ug = g0 = d1 * gcdA + d2 * gcdB = g * (a0 * gcdA + b0 * gcdB)
      have hmul : g * (ug : ZS3) = g * (a0 * EuclideanDomain.gcdA d1 d2 + b0 * EuclideanDomain.gcdB d1 d2) := by
        calc g * (ug : ZS3) = g0 := hug
          _ = d1 * EuclideanDomain.gcdA d1 d2 + d2 * EuclideanDomain.gcdB d1 d2 := hbez
          _ = g * a0 * EuclideanDomain.gcdA d1 d2 + g * b0 * EuclideanDomain.gcdB d1 d2 := by
              rw [ha0_eq, hb0_eq]
          _ = g * (a0 * EuclideanDomain.gcdA d1 d2 + b0 * EuclideanDomain.gcdB d1 d2) := by ring
      have hcancel := mul_left_cancel₀ hg_prim.ne_zero hmul
      refine ⟨EuclideanDomain.gcdA d1 d2 * (ug⁻¹ : ZS3ˣ),
              EuclideanDomain.gcdB d1 d2 * (ug⁻¹ : ZS3ˣ), ?_⟩
      calc EuclideanDomain.gcdA d1 d2 * (ug⁻¹ : ZS3ˣ) * a0 +
            EuclideanDomain.gcdB d1 d2 * (ug⁻¹ : ZS3ˣ) * b0
          = (a0 * EuclideanDomain.gcdA d1 d2 + b0 * EuclideanDomain.gcdB d1 d2) * (ug⁻¹ : ZS3ˣ) := by ring
        _ = (ug : ZS3) * (ug⁻¹ : ZS3ˣ) := by rw [← hcancel]
        _ = 1 := by exact_mod_cast ug.mul_inv
    have hg_u : g ∣ u := hg_d1.trans hd1_u
    set u0 := qDiv u g
    have hu0_eq : g * u0 = u := mul_qDiv hg_u
    have ha0_u0 : a0 ∣ u0 := by
      rcases hd1_u with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      apply mul_left_cancel₀ hg_prim.ne_zero
      calc g * u0 = u := hu0_eq
        _ = d1 * c := hc
        _ = g * a0 * c := by rw [ha0_eq]
        _ = g * (a0 * c) := by ring
    have hb0_u0 : b0 ∣ u0 := by
      rcases hd2_u with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      apply mul_left_cancel₀ hg_prim.ne_zero
      calc g * u0 = u := hu0_eq
        _ = d2 * c := hc
        _ = g * b0 * c := by rw [hb0_eq]
        _ = g * (b0 * c) := by ring
    have hab0_u0 : a0 * b0 ∣ u0 := hcop_ab0.mul_dvd ha0_u0 hb0_u0
    have hgab0_u : g * a0 * b0 ∣ u := by
      rcases hab0_u0 with ⟨c, hc⟩
      exact ⟨c, by rw [← hu0_eq, hc]; ring⟩
    have hgab_assoc : Associated (g * a * b) (g * a0 * b0) := by
      have h1 := (Associated.refl g).mul_mul (toRep_associated a0)
      exact h1.mul_mul (toRep_associated b0)
    have hgab_u : g * a * b ∣ u := hgab_assoc.dvd.trans hgab0_u
    set m0 := qDiv u (g * a * b)
    have hm0_eq : g * a * b * m0 = u := mul_qDiv hgab_u
    have hm0_ne : m0 ≠ 0 := qDiv_ne_zero hu_prim.ne_zero hgab_u
    set m := toRep m0
    have hm_prim : IsRep m := toRep_isRep hm0_ne
    have hnorm_prod : qnorm g * qnorm a * qnorm b * qnorm m = qnorm u := by
      have hm_eq : qnorm m = qnorm m0 := qnorm_toRep m0
      rw [hm_eq, ← qnorm_mul, ← qnorm_mul, ← qnorm_mul, hm0_eq]
    have hgab_pos : 0 < qnorm g * qnorm a * qnorm b := by
      have h1 := (qnorm_pos_iff g).mpr hg_prim.ne_zero
      have h2 := (qnorm_pos_iff a).mpr ha_prim.ne_zero
      have h3 := (qnorm_pos_iff b).mpr hb_prim.ne_zero
      positivity
    have hm_le : qnorm m ≤ X / (qnorm g * qnorm a * qnorm b) := by
      rw [Nat.le_div_iff_mul_le hgab_pos, mul_comm]
      omega
    have hg_le : qnorm g ≤ X :=
      (Nat.le_of_dvd ((qnorm_pos_iff u).mpr hu_prim.ne_zero) (qnorm_dvd_of_dvd hg_u)).trans hu_le
    have ha_le : qnorm a ≤ X :=
      (Nat.le_of_dvd ((qnorm_pos_iff u).mpr hu_prim.ne_zero)
        (qnorm_dvd_of_dvd ((dvd_mul_left a g).trans ((dvd_mul_right (g * a) b).trans hgab_u)))).trans hu_le
    have hb_le : qnorm b ≤ X :=
      (Nat.le_of_dvd ((qnorm_pos_iff u).mpr hu_prim.ne_zero)
        (qnorm_dvd_of_dvd ((dvd_mul_left b (g * a)).trans hgab_u))).trans hu_le
    rw [Finset.mem_image]
    refine ⟨(g, a, b, m), ?_, ?_⟩
    · rw [Finset.mem_biUnion]
      refine ⟨(g, a, b), ?_, ?_⟩
      · simp only [B, Finset.mem_product, mem_qRepBall]
        exact ⟨⟨hg_prim, hg_le⟩, ⟨ha_prim, ha_le⟩, ⟨hb_prim, hb_le⟩⟩
      · rw [Finset.mem_image]
        exact ⟨m, mem_qRepBall.mpr ⟨hm_prim, hm_le⟩, rfl⟩
    · dsimp [f]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [← toRep_eq_of_isRep hu_prim, toRep_eq_iff_associated]
        have h1 : Associated (g * a * b * m) (g * a * b * m0) :=
          (Associated.refl (g * a * b)).mul_mul (toRep_associated m0)
        rwa [hm0_eq] at h1
      · rw [← toRep_eq_of_isRep hd1_prim, toRep_eq_iff_associated]
        have h1 : Associated (g * a) (g * a0) :=
          (Associated.refl g).mul_mul (toRep_associated a0)
        rwa [ha0_eq] at h1
      · rw [← toRep_eq_of_isRep hd2_prim, toRep_eq_iff_associated]
        have h1 : Associated (g * b) (g * b0) :=
          (Associated.refl g).mul_mul (toRep_associated b0)
        rwa [hb0_eq] at h1
  have hcard_le : (T.card : ℝ) ≤ (Quad.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  have hQuad_card : (Quad.card : ℝ) ≤
      ∑ g ∈ B, ∑ a ∈ B, ∑ b ∈ B,
        ((qRepBall (X / (qnorm g * qnorm a * qnorm b))).card : ℝ) := by
    have h1 : Quad.card ≤ ∑ t ∈ B ×ˢ B ×ˢ B,
        ((qRepBall (X / (qnorm t.1 * qnorm t.2.1 * qnorm t.2.2))).image
          (fun m => (t.1, t.2.1, t.2.2, m))).card := Finset.card_biUnion_le
    have h2 : ∑ t ∈ B ×ˢ B ×ˢ B,
        ((qRepBall (X / (qnorm t.1 * qnorm t.2.1 * qnorm t.2.2))).image
          (fun m => (t.1, t.2.1, t.2.2, m))).card ≤
        ∑ t ∈ B ×ˢ B ×ˢ B, (qRepBall (X / (qnorm t.1 * qnorm t.2.1 * qnorm t.2.2))).card :=
      Finset.sum_le_sum fun _ _ => Finset.card_image_le
    have h3 : (∑ t ∈ B ×ˢ B ×ˢ B, (qRepBall (X / (qnorm t.1 * qnorm t.2.1 * qnorm t.2.2))).card : ℕ) =
        ∑ g ∈ B, ∑ a ∈ B, ∑ b ∈ B,
          (qRepBall (X / (qnorm g * qnorm a * qnorm b))).card := by
      rw [Finset.sum_product]
      exact Finset.sum_congr rfl fun g _ => Finset.sum_product ..
    have hle := (h1.trans h2).trans h3.le
    exact_mod_cast hle
  have hS := sum_inv_qnorm_qRepBall X
  have hSnn : 0 ≤ ∑ x ∈ B, (1 : ℝ) / (qnorm x : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have hbound : ∑ g ∈ B, ∑ a ∈ B, ∑ b ∈ B,
      ((qRepBall (X / (qnorm g * qnorm a * qnorm b))).card : ℝ) ≤
      289 * (X : ℝ) * (∑ x ∈ B, (1 : ℝ) / (qnorm x : ℝ)) ^ 3 := by
    have hstep : ∀ g ∈ B, ∀ a ∈ B, ∀ b ∈ B,
        ((qRepBall (X / (qnorm g * qnorm a * qnorm b))).card : ℝ) ≤
        289 * (X : ℝ) * ((1 : ℝ) / (qnorm g : ℝ)) * ((1 : ℝ) / (qnorm a : ℝ)) *
          ((1 : ℝ) / (qnorm b : ℝ)) := by
      intro g hg a ha b hb
      have hg0 : (0 : ℝ) < (qnorm g : ℝ) := by
        exact_mod_cast (qnorm_pos_iff g).mpr (mem_qRepBall.mp hg).1.ne_zero
      have ha0 : (0 : ℝ) < (qnorm a : ℝ) := by
        exact_mod_cast (qnorm_pos_iff a).mpr (mem_qRepBall.mp ha).1.ne_zero
      have hb0 : (0 : ℝ) < (qnorm b : ℝ) := by
        exact_mod_cast (qnorm_pos_iff b).mpr (mem_qRepBall.mp hb).1.ne_zero
      have hdiv : ((X / (qnorm g * qnorm a * qnorm b) : ℕ) : ℝ) ≤
          (X : ℝ) / ((qnorm g : ℝ) * (qnorm a : ℝ) * (qnorm b : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hnat : X / (qnorm g * qnorm a * qnorm b) * (qnorm g * qnorm a * qnorm b) ≤ X :=
          Nat.div_mul_le_self X _
        exact_mod_cast hnat
      calc ((qRepBall (X / (qnorm g * qnorm a * qnorm b))).card : ℝ)
          ≤ 289 * ((X / (qnorm g * qnorm a * qnorm b) : ℕ) : ℝ) := card_qRepBall_le_linear_all _
        _ ≤ 289 * ((X : ℝ) / ((qnorm g : ℝ) * (qnorm a : ℝ) * (qnorm b : ℝ))) := by linarith
        _ = 289 * (X : ℝ) * ((1 : ℝ) / (qnorm g : ℝ)) * ((1 : ℝ) / (qnorm a : ℝ)) *
            ((1 : ℝ) / (qnorm b : ℝ)) := by field_simp [hg0.ne', ha0.ne', hb0.ne']
    calc ∑ g ∈ B, ∑ a ∈ B, ∑ b ∈ B,
            ((qRepBall (X / (qnorm g * qnorm a * qnorm b))).card : ℝ)
        ≤ ∑ g ∈ B, ∑ a ∈ B, ∑ b ∈ B,
            289 * (X : ℝ) * ((1 : ℝ) / (qnorm g : ℝ)) * ((1 : ℝ) / (qnorm a : ℝ)) *
              ((1 : ℝ) / (qnorm b : ℝ)) :=
          Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun a ha =>
            Finset.sum_le_sum fun b hb => hstep g hg a ha b hb
      _ = 289 * (X : ℝ) * (∑ x ∈ B, (1 : ℝ) / (qnorm x : ℝ)) ^ 3 := by
          set S := ∑ x ∈ B, (1 : ℝ) / (qnorm x : ℝ)
          have h1 : ∀ g ∈ B, ∀ a ∈ B,
              (∑ b ∈ B, 289 * (X : ℝ) * ((1 : ℝ) / (qnorm g : ℝ)) * ((1 : ℝ) / (qnorm a : ℝ)) *
                ((1 : ℝ) / (qnorm b : ℝ))) =
              289 * (X : ℝ) * ((1 : ℝ) / (qnorm g : ℝ)) * ((1 : ℝ) / (qnorm a : ℝ)) * S := by
            intro g _ a _
            rw [← Finset.mul_sum]
          have h2 : ∀ g ∈ B,
              (∑ a ∈ B, 289 * (X : ℝ) * ((1 : ℝ) / (qnorm g : ℝ)) * ((1 : ℝ) / (qnorm a : ℝ)) * S) =
              289 * (X : ℝ) * ((1 : ℝ) / (qnorm g : ℝ)) * S * S := by
            intro g _
            rw [← Finset.sum_mul, ← Finset.mul_sum]
          calc ∑ g ∈ B, ∑ a ∈ B, ∑ b ∈ B,
                  289 * (X : ℝ) * ((1 : ℝ) / (qnorm g : ℝ)) * ((1 : ℝ) / (qnorm a : ℝ)) *
                    ((1 : ℝ) / (qnorm b : ℝ))
              = ∑ g ∈ B, ∑ a ∈ B, 289 * (X : ℝ) * ((1 : ℝ) / (qnorm g : ℝ)) *
                  ((1 : ℝ) / (qnorm a : ℝ)) * S :=
                Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun a ha => h1 g hg a ha
            _ = ∑ g ∈ B, 289 * (X : ℝ) * ((1 : ℝ) / (qnorm g : ℝ)) * S * S :=
                Finset.sum_congr rfl fun g hg => h2 g hg
            _ = 289 * (X : ℝ) * S * S * S := by rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
            _ = 289 * (X : ℝ) * S ^ 3 := by ring
  have hlog_nn : 0 ≤ Real.log (max (X : ℝ) 1) + 1 := by
    have : 0 ≤ Real.log (max (X : ℝ) 1) := Real.log_nonneg (le_max_right _ _)
    linarith
  have hpow3 : (∑ x ∈ B, (1 : ℝ) / (qnorm x : ℝ)) ^ 3 ≤
      (2000 * (Real.log (max (X : ℝ) 1) + 1)) ^ 3 :=
    pow_le_pow_left₀ hSnn hS 3
  rw [← hT_card]
  calc (T.card : ℝ) ≤ (Quad.card : ℝ) := hcard_le
    _ ≤ 289 * (X : ℝ) * (∑ x ∈ B, (1 : ℝ) / (qnorm x : ℝ)) ^ 3 := hQuad_card.trans hbound
    _ ≤ 289 * (X : ℝ) * (2000 * (Real.log (max (X : ℝ) 1) + 1)) ^ 3 := by
        exact mul_le_mul_of_nonneg_left hpow3 (by positivity)
    _ ≤ 3 * 10 ^ 12 * (X : ℝ) * (Real.log (max (X : ℝ) 1) + 1) ^ 3 := by
        have : (289 : ℝ) * 2000 ^ 3 ≤ 3 * 10 ^ 12 := by norm_num
        have hnn : 0 ≤ (X : ℝ) * (Real.log (max (X : ℝ) 1) + 1) ^ 3 := by positivity
        nlinarith

/-! ### Template-named corollaries for primary (totally positive) representatives -/

lemma isPrimary_eq_of_associated {a b : ZS3} (ha : IsPrimary a) (hb : IsPrimary b)
    (h : Associated a b) : a = b := isRep_eq_of_associated ha.isRep hb.isRep h

lemma isCoprime_of_distinct_primary_primes {p q : ZS3} (hp1 : IsPrimary p) (hp2 : Prime p)
    (hq1 : IsPrimary q) (hq2 : Prime q) (hne : p ≠ q) : IsCoprime p q :=
  isCoprime_of_distinct_rep_primes hp1.isRep hp2 hq1.isRep hq2 hne

lemma prod_primary_primes_ne_zero (S : Finset ZS3)
    (hS : ∀ p ∈ S, IsPrimary p ∧ Prime p) : (∏ p ∈ S, p) ≠ 0 :=
  prod_rep_primes_ne_zero S fun p hp => ⟨(hS p hp).1.isRep, (hS p hp).2⟩

lemma prod_primary_primes_dvd {S : Finset ZS3} {z : ZS3}
    (hS : ∀ p ∈ S, IsPrimary p ∧ Prime p ∧ p ∣ z) : (∏ p ∈ S, p) ∣ z :=
  prod_rep_primes_dvd fun p hp => ⟨(hS p hp).1.isRep, (hS p hp).2⟩

lemma prod_primary_primes_squarefree (S : Finset ZS3)
    (hS : ∀ p ∈ S, IsPrimary p ∧ Prime p) : Squarefree (∏ p ∈ S, p) :=
  prod_rep_primes_squarefree S fun p hp => ⟨(hS p hp).1.isRep, (hS p hp).2⟩

lemma qPrimeDivisors_prod_primary_primes (S : Finset ZS3)
    (hS : ∀ p ∈ S, IsPrimary p ∧ Prime p) :
    qPrimeDivisors (∏ p ∈ S, p) = S :=
  qPrimeDivisors_prod_rep_primes S fun p hp => ⟨(hS p hp).1.isRep, (hS p hp).2⟩

lemma card_qPrimaryBall_le_linear_all (X : ℕ) :
    ((qPrimaryBall X).card : ℝ) ≤ 289 * (X : ℝ) := by
  have h : ((qPrimaryBall X).card : ℝ) ≤ ((qRepBall X).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (qPrimaryBall_subset_qRepBall X)
  exact h.trans (card_qRepBall_le_linear_all X)

lemma vaughan_card_qPrimaryBall_le_linear {X : ℕ} (_hX : 1 ≤ X) :
    ((qPrimaryBall X).card : ℝ) ≤ 289 * (X : ℝ) := card_qPrimaryBall_le_linear_all X

lemma sum_inv_qnorm_qPrimaryBall (X : ℕ) :
    ∑ x ∈ qPrimaryBall X, (1 : ℝ) / (qnorm x : ℝ) ≤ 2000 * (Real.log (max (X : ℝ) 1) + 1) :=
  (Finset.sum_le_sum_of_subset_of_nonneg (qPrimaryBall_subset_qRepBall X)
    (fun x _ _ => by positivity)).trans (sum_inv_qnorm_qRepBall X)

lemma sum_qDivisors_card_sq_le_primary (X : ℕ) :
    ∑ u ∈ qPrimaryBall X, ((qDivisors u).card : ℝ) ^ 2 ≤
      3 * 10 ^ 12 * (X : ℝ) * (Real.log (max (X : ℝ) 1) + 1) ^ 3 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (qPrimaryBall_subset_qRepBall X)
    (fun u _ _ => by positivity)).trans (sum_qDivisors_card_sq_le X)

/-! ### Section 5: Vaughan's identity in `ZS3` -/

noncomputable def vaughanCutoff (z : ZS3) : ℕ :=
  ⌊(qnorm z : ℝ) ^ (1 / 3 : ℝ)⌋₊

noncomputable def divBox (z d : ZS3) : Finset ZS3 :=
  ((primeBox z).filter (fun x => d ∣ x)).image (fun x => qDiv x d)

lemma mem_divBox {z d y : ZS3} (hd : d ≠ 0) :
    y ∈ divBox z d ↔ d * y ∈ primeBox z := by
  simp only [divBox, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hxB, hdx⟩, rfl⟩
    rwa [mul_qDiv hdx]
  · intro hdy
    exact ⟨d * y, ⟨hdy, dvd_mul_right d y⟩, qDiv_mul_right hd⟩

noncomputable def vaughanCoeffB (U V : ℕ) (k : ZS3) : ℝ :=
  ∑ d ∈ (qDivisors k).filter (fun d => qnorm d ≤ U ∧ qnorm (qDiv k d) ≤ V),
    (qMu d : ℝ) * qLambda (qDiv k d)

lemma abs_vaughanCoeffB_le {U V : ℕ} {k : ZS3} (hk : k ≠ 0) :
    |vaughanCoeffB U V k| ≤ Real.log (qnorm k : ℝ) := by
  unfold vaughanCoeffB
  calc |∑ d ∈ (qDivisors k).filter (fun d => qnorm d ≤ U ∧ qnorm (qDiv k d) ≤ V),
          (qMu d : ℝ) * qLambda (qDiv k d)|
      ≤ ∑ d ∈ (qDivisors k).filter (fun d => qnorm d ≤ U ∧ qnorm (qDiv k d) ≤ V),
          |(qMu d : ℝ) * qLambda (qDiv k d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ (qDivisors k).filter (fun d => qnorm d ≤ U ∧ qnorm (qDiv k d) ≤ V),
          qLambda (qDiv k d) := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [abs_mul, abs_of_nonneg (qLambda_nonneg _)]
        have hmu : |(qMu d : ℝ)| ≤ 1 := by exact_mod_cast qMu_abs_le_one d
        nlinarith [qLambda_nonneg (qDiv k d)]
    _ ≤ ∑ d ∈ qDivisors k, qLambda (qDiv k d) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun d _ _ => qLambda_nonneg _)
    _ = ∑ m ∈ qDivisors k, qLambda m := by
        refine Finset.sum_bij (fun d _ => toRep (qDiv k d)) ?_ ?_ ?_ ?_
        · intro d hd
          rcases (mem_qDivisors hk).mp hd with ⟨_, hdk⟩
          have hne : qDiv k d ≠ 0 := qDiv_ne_zero hk hdk
          rw [mem_qDivisors hk]
          exact ⟨toRep_isRep hne, (toRep_associated _).dvd.trans ⟨d, by rw [mul_comm, mul_qDiv hdk]⟩⟩
        · intro d1 hd1 d2 hd2 heq
          rcases (mem_qDivisors hk).mp hd1 with ⟨h1p, h1k⟩
          rcases (mem_qDivisors hk).mp hd2 with ⟨h2p, h2k⟩
          have hass : Associated (qDiv k d1) (qDiv k d2) := toRep_eq_iff_associated.mp heq
          rcases hass with ⟨u, hu⟩
          have hd_eq : d1 * (u⁻¹ : ZS3ˣ) = d2 := by
            have h1 := mul_qDiv h1k
            have h2 := mul_qDiv h2k
            apply mul_right_cancel₀ (qDiv_ne_zero hk h2k)
            calc d1 * (u⁻¹ : ZS3ˣ) * qDiv k d2
                = d1 * (u⁻¹ : ZS3ˣ) * (qDiv k d1 * (u : ZS3)) := by rw [hu]
              _ = d1 * qDiv k d1 * ((u⁻¹ : ZS3ˣ) * (u : ZS3)) := by ring
              _ = k * 1 := by
                  rw [h1, show ((u⁻¹ : ZS3ˣ) * (u : ZS3) : ZS3) = 1 from by exact_mod_cast u.inv_mul]
              _ = k := mul_one k
              _ = d2 * qDiv k d2 := h2.symm
          exact isRep_eq_of_associated h1p h2p ⟨u⁻¹, hd_eq⟩
        · intro m hm
          rcases (mem_qDivisors hk).mp hm with ⟨hmp, hmk⟩
          have hne : qDiv k m ≠ 0 := qDiv_ne_zero hk hmk
          set d := toRep (qDiv k m)
          have hdk : d ∣ k := (toRep_associated _).dvd.trans ⟨m, by rw [mul_comm, mul_qDiv hmk]⟩
          refine ⟨d, (mem_qDivisors hk).mpr ⟨toRep_isRep hne, hdk⟩, ?_⟩
          rw [← toRep_eq_of_isRep hmp, toRep_eq_iff_associated]
          rcases (toRep_associated (qDiv k m)) with ⟨u, hu⟩
          refine ⟨u⁻¹, ?_⟩
          apply mul_left_cancel₀ (toRep_isRep hne).ne_zero
          calc d * (qDiv k d * (u⁻¹ : ZS3ˣ)) = (d * qDiv k d) * (u⁻¹ : ZS3ˣ) := by ring
            _ = k * (u⁻¹ : ZS3ˣ) := by rw [mul_qDiv hdk]
            _ = (m * qDiv k m) * (u⁻¹ : ZS3ˣ) := by rw [mul_qDiv hmk]
            _ = m * (d * (u : ZS3)) * (u⁻¹ : ZS3ˣ) := by rw [hu]
            _ = d * m * ((u : ZS3) * (u⁻¹ : ZS3ˣ)) := by ring
            _ = d * m := by
                rw [show ((u : ZS3) * (u⁻¹ : ZS3ˣ)) = 1 from by exact_mod_cast u.mul_inv, mul_one]
        · intro d _
          exact (qLambda_of_associated (toRep_associated _)).symm
    _ = Real.log (qnorm k : ℝ) := vaughan_sum_qDivisors_qLambda hk

noncomputable def vaughanCoeffA (U : ℕ) (y : ZS3) : ℤ :=
  ∑ d ∈ (qDivisors y).filter (fun d => qnorm d ≤ U), qMu d

lemma abs_vaughanCoeffA_le (U : ℕ) (y : ZS3) :
    |(vaughanCoeffA U y : ℝ)| ≤ ((qDivisors y).card : ℝ) := by
  unfold vaughanCoeffA
  push_cast
  calc |∑ d ∈ (qDivisors y).filter (fun d => qnorm d ≤ U), (qMu d : ℝ)|
      ≤ ∑ d ∈ (qDivisors y).filter (fun d => qnorm d ≤ U), |(qMu d : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ (qDivisors y).filter (fun d => qnorm d ≤ U), (1 : ℝ) :=
        Finset.sum_le_sum fun d _ => by exact_mod_cast qMu_abs_le_one d
    _ ≤ ∑ _d ∈ qDivisors y, (1 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by norm_num)
    _ = ((qDivisors y).card : ℝ) := by simp

lemma vaughanCoeffA_of_associated (U : ℕ) {x y : ZS3} (h : Associated x y) :
    vaughanCoeffA U x = vaughanCoeffA U y := by
  by_cases hx : x = 0
  · subst hx
    have hy : y = 0 := by rcases h with ⟨u, hu⟩; simpa using hu.symm
    subst hy; rfl
  · have hy : y ≠ 0 := fun h0 => hx (by rcases h.symm with ⟨u, hu⟩; rw [h0, zero_mul] at hu; exact hu.symm)
    have hdiv : qDivisors x = qDivisors y := by
      ext d; simp only [mem_qDivisors hx, mem_qDivisors hy, h.dvd_iff_dvd_right]
    simp only [vaughanCoeffA, hdiv]

/-- Pointwise Vaughan identity for any nonzero `x : ZS3` with `1 ≤ U` and `V < qnorm x`. -/
lemma pointwise_vaughan_identity {U V : ℕ} (hU : 1 ≤ U) {x : ZS3} (hx : x ≠ 0)
    (hxV : V < qnorm x) :
    qLambda x =
      (∑ d ∈ (qDivisors x).filter (fun d => qnorm d ≤ U),
        (qMu d : ℝ) * Real.log (qnorm (qDiv x d) : ℝ)) -
      (∑ k ∈ (qDivisors x).filter (fun k => qnorm k ≤ U * V), vaughanCoeffB U V k) -
      (∑ m ∈ (qDivisors x).filter (fun m => V < qnorm m ∧ U < qnorm (qDiv x m)),
        (vaughanCoeffA U (qDiv x m) : ℝ) * qLambda m) := by
  -- Step 1: Double sum S_all = ∑_{m ∈ qDivisors x} ∑_{d ∈ qDivisors (x / m)} qMu d * qLambda m = qLambda x
  have hS_all : ∑ m ∈ qDivisors x, ∑ d ∈ qDivisors (qDiv x m), (qMu d : ℝ) * qLambda m =
      qLambda x := by
    have hinner : ∀ m ∈ qDivisors x,
        (∑ d ∈ qDivisors (qDiv x m), (qMu d : ℝ) * qLambda m) =
        if m = toRep x then qLambda x else 0 := by
      intro m hm
      rcases (mem_qDivisors hx).mp hm with ⟨hm_prim, hmx⟩
      have hxm_ne : qDiv x m ≠ 0 := qDiv_ne_zero hx hmx
      rw [← Finset.sum_mul]
      have hmu : (∑ d ∈ qDivisors (qDiv x m), (qMu d : ℝ)) =
          if IsUnit (qDiv x m) then 1 else 0 := by
        have := vaughan_sum_qDivisors_qMu hxm_ne
        have hcast : (∑ d ∈ qDivisors (qDiv x m), (qMu d : ℝ)) =
            ((∑ d ∈ qDivisors (qDiv x m), qMu d : ℤ) : ℝ) := by push_cast; rfl
        rw [hcast, this]
        split_ifs <;> simp
      rw [hmu]
      have hiff : IsUnit (qDiv x m) ↔ m = toRep x := by
        constructor
        · intro hu
          have hass : Associated m x := ⟨hu.unit, mul_qDiv hmx⟩
          rw [← toRep_eq_of_isRep hm_prim, toRep_eq_iff_associated]
          exact hass
        · intro heq
          subst heq
          rcases (toRep_associated x) with ⟨u, hu⟩
          have hq : qDiv x (toRep x) = (u : ZS3) := by
            apply mul_left_cancel₀ (toRep_isRep hx).ne_zero
            rw [mul_qDiv hmx, hu]
          rw [hq]; exact u.isUnit
      by_cases hmeq : m = toRep x
      · rw [if_pos (hiff.mpr hmeq), if_pos hmeq, one_mul, hmeq]
        exact qLambda_of_associated (toRep_associated x)
      · rw [if_neg (mt hiff.mp hmeq), if_neg hmeq, zero_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    have hmem : toRep x ∈ qDivisors x :=
      (mem_qDivisors hx).mpr ⟨toRep_isRep hx, (toRep_associated x).dvd⟩
    rw [if_pos hmem]
  -- Step 2: S(all, m ≤ V) = 0 because V < qnorm x
  have hS_leV : ∑ m ∈ (qDivisors x).filter (fun m => qnorm m ≤ V),
      ∑ d ∈ qDivisors (qDiv x m), (qMu d : ℝ) * qLambda m = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmx_mem, hmV⟩
    rcases (mem_qDivisors hx).mp hmx_mem with ⟨hm_prim, hmx⟩
    have hxm_ne : qDiv x m ≠ 0 := qDiv_ne_zero hx hmx
    rw [← Finset.sum_mul]
    have hnu : ¬ IsUnit (qDiv x m) := by
      intro hu
      have h1 : qnorm (qDiv x m) = 1 := (qnorm_eq_one_iff _).mpr hu
      have h2 := qnorm_qDiv hmx
      rw [h1, mul_one] at h2
      omega
    have hmu : (∑ d ∈ qDivisors (qDiv x m), (qMu d : ℝ)) = 0 := by
      have := vaughan_sum_qDivisors_qMu hxm_ne
      rw [if_neg hnu] at this
      have hcast : (∑ d ∈ qDivisors (qDiv x m), (qMu d : ℝ)) =
          ((∑ d ∈ qDivisors (qDiv x m), qMu d : ℤ) : ℝ) := by push_cast; rfl
      rw [hcast, this]; simp
    rw [hmu, zero_mul]
  -- Step 3: Split S_all into m ≤ V and m > V, then split inner d into d ≤ U and d > U
  have hsplit_m : ∑ m ∈ qDivisors x, ∑ d ∈ qDivisors (qDiv x m), (qMu d : ℝ) * qLambda m =
      (∑ m ∈ (qDivisors x).filter (fun m => qnorm m ≤ V),
        ∑ d ∈ qDivisors (qDiv x m), (qMu d : ℝ) * qLambda m) +
      (∑ m ∈ (qDivisors x).filter (fun m => V < qnorm m),
        ∑ d ∈ qDivisors (qDiv x m), (qMu d : ℝ) * qLambda m) := by
    have h := Finset.sum_filter_add_sum_filter_not (qDivisors x) (fun m => qnorm m ≤ V)
      (fun m => ∑ d ∈ qDivisors (qDiv x m), (qMu d : ℝ) * qLambda m)
    rw [← h]
    congr 2
    ext m; simp [not_le]
  have hS_gtV : ∑ m ∈ (qDivisors x).filter (fun m => V < qnorm m),
      ∑ d ∈ qDivisors (qDiv x m), (qMu d : ℝ) * qLambda m = qLambda x := by
    linarith
  -- Split inner sum for m > V into d ≤ U and d > U
  have hS_gtV_split :
      (∑ m ∈ (qDivisors x).filter (fun m => V < qnorm m),
        ∑ d ∈ qDivisors (qDiv x m), (qMu d : ℝ) * qLambda m) =
      (∑ m ∈ (qDivisors x).filter (fun m => V < qnorm m),
        ∑ d ∈ (qDivisors (qDiv x m)).filter (fun d => qnorm d ≤ U), (qMu d : ℝ) * qLambda m) +
      (∑ m ∈ (qDivisors x).filter (fun m => V < qnorm m),
        ∑ d ∈ (qDivisors (qDiv x m)).filter (fun d => U < qnorm d), (qMu d : ℝ) * qLambda m) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h := Finset.sum_filter_add_sum_filter_not (qDivisors (qDiv x m)) (fun d => qnorm d ≤ U)
      (fun d => (qMu d : ℝ) * qLambda m)
    rw [← h]
    congr 2
    ext d; simp [not_le]
  -- Step 4: Identify the Type II sum (d > U, m > V)
  have hTypeII :
      (∑ m ∈ (qDivisors x).filter (fun m => V < qnorm m),
        ∑ d ∈ (qDivisors (qDiv x m)).filter (fun d => U < qnorm d), (qMu d : ℝ) * qLambda m) =
      -(∑ m ∈ (qDivisors x).filter (fun m => V < qnorm m ∧ U < qnorm (qDiv x m)),
        (vaughanCoeffA U (qDiv x m) : ℝ) * qLambda m) := by
    have hrhs_eq :
        -(∑ m ∈ (qDivisors x).filter (fun m => V < qnorm m ∧ U < qnorm (qDiv x m)),
          (vaughanCoeffA U (qDiv x m) : ℝ) * qLambda m) =
        ∑ m ∈ (qDivisors x).filter (fun m => V < qnorm m),
          if U < qnorm (qDiv x m) then -((vaughanCoeffA U (qDiv x m) : ℝ) * qLambda m) else 0 := by
      have hfilter : (qDivisors x).filter (fun m => V < qnorm m ∧ U < qnorm (qDiv x m)) =
          ((qDivisors x).filter (fun m => V < qnorm m)).filter (fun m => U < qnorm (qDiv x m)) := by
        ext m; simp [and_assoc]
      rw [← Finset.sum_neg_distrib, hfilter, Finset.sum_filter]
    rw [hrhs_eq]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmx := ((mem_qDivisors hx).mp (Finset.mem_filter.mp hm).1).2
    have hxm_ne : qDiv x m ≠ 0 := qDiv_ne_zero hx hmx
    by_cases hyU : U < qnorm (qDiv x m)
    · rw [if_pos hyU, ← Finset.sum_mul]
      have hnu : ¬ IsUnit (qDiv x m) := by
        intro hu
        have := (qnorm_eq_one_iff _).mpr hu
        omega
      have hsum0 : ∑ d ∈ qDivisors (qDiv x m), (qMu d : ℝ) = 0 := by
        have := vaughan_sum_qDivisors_qMu hxm_ne
        rw [if_neg hnu] at this
        have hcast : (∑ d ∈ qDivisors (qDiv x m), (qMu d : ℝ)) =
            ((∑ d ∈ qDivisors (qDiv x m), qMu d : ℤ) : ℝ) := by push_cast; rfl
        rw [hcast, this]; simp
      have hsp := Finset.sum_filter_add_sum_filter_not (qDivisors (qDiv x m))
        (fun d => qnorm d ≤ U) (fun d => (qMu d : ℝ))
      have hgt : ∑ d ∈ (qDivisors (qDiv x m)).filter (fun d => U < qnorm d), (qMu d : ℝ) =
          -(vaughanCoeffA U (qDiv x m) : ℝ) := by
        have hnot : (qDivisors (qDiv x m)).filter (fun d => ¬ qnorm d ≤ U) =
            (qDivisors (qDiv x m)).filter (fun d => U < qnorm d) := by
          ext d; simp [not_le]
        rw [hnot] at hsp
        have hA : (vaughanCoeffA U (qDiv x m) : ℝ) =
            ∑ d ∈ (qDivisors (qDiv x m)).filter (fun d => qnorm d ≤ U), (qMu d : ℝ) := by
          unfold vaughanCoeffA; push_cast; rfl
        linarith
      rw [hgt]; ring
    · rw [if_neg hyU]
      apply Finset.sum_eq_zero
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hddiv, hdU⟩
      have hdle : qnorm d ≤ qnorm (qDiv x m) :=
        Nat.le_of_dvd ((qnorm_pos_iff _).mpr hxm_ne) (qnorm_dvd_of_dvd ((mem_qDivisors hxm_ne).mp hddiv).2)
      omega
  -- Step 5: Write S(d ≤ U, m > V) = S(d ≤ U, all m) - S(d ≤ U, m ≤ V)
  have hS_leU_split :
      (∑ m ∈ qDivisors x,
        ∑ d ∈ (qDivisors (qDiv x m)).filter (fun d => qnorm d ≤ U), (qMu d : ℝ) * qLambda m) =
      (∑ m ∈ (qDivisors x).filter (fun m => qnorm m ≤ V),
        ∑ d ∈ (qDivisors (qDiv x m)).filter (fun d => qnorm d ≤ U), (qMu d : ℝ) * qLambda m) +
      (∑ m ∈ (qDivisors x).filter (fun m => V < qnorm m),
        ∑ d ∈ (qDivisors (qDiv x m)).filter (fun d => qnorm d ≤ U), (qMu d : ℝ) * qLambda m) := by
    have h := Finset.sum_filter_add_sum_filter_not (qDivisors x) (fun m => qnorm m ≤ V)
      (fun m => ∑ d ∈ (qDivisors (qDiv x m)).filter (fun d => qnorm d ≤ U), (qMu d : ℝ) * qLambda m)
    rw [← h]
    congr 2
    ext m; simp [not_le]
  -- Step 6: Swap sum in S(d ≤ U, all m) to get Type I_a
  have hTypeIa :
      (∑ m ∈ qDivisors x,
        ∑ d ∈ (qDivisors (qDiv x m)).filter (fun d => qnorm d ≤ U), (qMu d : ℝ) * qLambda m) =
      ∑ d ∈ (qDivisors x).filter (fun d => qnorm d ≤ U),
        (qMu d : ℝ) * Real.log (qnorm (qDiv x d) : ℝ) := by
    have hswap :
        (∑ m ∈ qDivisors x,
          ∑ d ∈ (qDivisors (qDiv x m)).filter (fun d => qnorm d ≤ U), (qMu d : ℝ) * qLambda m) =
        ∑ d ∈ (qDivisors x).filter (fun d => qnorm d ≤ U),
          ∑ m ∈ qDivisors (qDiv x d), (qMu d : ℝ) * qLambda m := by
      -- Both sides equal sum over pairs (d, m) in (qDivisors x).filter (≤ U) × qDivisors x with d * m ∣ x
      have h1 : ∀ m ∈ qDivisors x,
          (∑ d ∈ (qDivisors (qDiv x m)).filter (fun d => qnorm d ≤ U), (qMu d : ℝ) * qLambda m) =
          ∑ d ∈ (qDivisors x).filter (fun d => qnorm d ≤ U),
            if d * m ∣ x then (qMu d : ℝ) * qLambda m else 0 := by
        intro m hm
        rcases (mem_qDivisors hx).mp hm with ⟨hm_prim, hmx⟩
        have hxm_ne : qDiv x m ≠ 0 := qDiv_ne_zero hx hmx
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext d
        simp only [Finset.mem_filter, mem_qDivisors hxm_ne, mem_qDivisors hx]
        constructor
        · rintro ⟨⟨hd1, hd_xm⟩, hdU⟩
          have hdmx : d * m ∣ x := by
            rcases hd_xm with ⟨c, hc⟩
            refine ⟨c, ?_⟩
            calc x = m * qDiv x m := (mul_qDiv hmx).symm
              _ = m * (d * c) := by rw [hc]
              _ = d * m * c := by ring
          exact ⟨⟨⟨hd1, (dvd_mul_right d m).trans hdmx⟩, hdU⟩, hdmx⟩
        · rintro ⟨⟨⟨hd1, _⟩, hdU⟩, hdmx⟩
          refine ⟨⟨hd1, ?_⟩, hdU⟩
          rcases hdmx with ⟨c, hc⟩
          refine ⟨c, ?_⟩
          apply mul_left_cancel₀ hm_prim.ne_zero
          calc m * qDiv x m = x := mul_qDiv hmx
            _ = d * m * c := hc
            _ = m * (d * c) := by ring
      have h2 : ∀ d ∈ (qDivisors x).filter (fun d => qnorm d ≤ U),
          (∑ m ∈ qDivisors (qDiv x d), (qMu d : ℝ) * qLambda m) =
          ∑ m ∈ qDivisors x, if d * m ∣ x then (qMu d : ℝ) * qLambda m else 0 := by
        intro d hd
        rcases (mem_qDivisors hx).mp (Finset.mem_filter.mp hd).1 with ⟨hd_prim, hdx⟩
        have hxd_ne : qDiv x d ≠ 0 := qDiv_ne_zero hx hdx
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext m
        simp only [Finset.mem_filter, mem_qDivisors hxd_ne, mem_qDivisors hx]
        constructor
        · rintro ⟨hm1, hm_xd⟩
          have hdmx : d * m ∣ x := by
            rcases hm_xd with ⟨c, hc⟩
            exact ⟨c, by rw [← mul_qDiv hdx, hc]; ring⟩
          exact ⟨⟨hm1, (dvd_mul_left m d).trans hdmx⟩, hdmx⟩
        · rintro ⟨⟨hm1, _⟩, hdmx⟩
          refine ⟨hm1, ?_⟩
          rcases hdmx with ⟨c, hc⟩
          refine ⟨c, ?_⟩
          apply mul_left_cancel₀ hd_prim.ne_zero
          calc d * qDiv x d = x := mul_qDiv hdx
            _ = d * m * c := hc
            _ = d * (m * c) := by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun d hd => (h2 d hd).symm
    rw [hswap]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdx := ((mem_qDivisors hx).mp (Finset.mem_filter.mp hd).1).2
    rw [← Finset.mul_sum, vaughan_sum_qDivisors_qLambda (qDiv_ne_zero hx hdx)]
  -- Step 7: Group S(d ≤ U, m ≤ V) by k = toRep (d * m) to get Type I_b
  have hTypeIb :
      (∑ m ∈ (qDivisors x).filter (fun m => qnorm m ≤ V),
        ∑ d ∈ (qDivisors (qDiv x m)).filter (fun d => qnorm d ≤ U), (qMu d : ℝ) * qLambda m) =
      ∑ k ∈ (qDivisors x).filter (fun k => qnorm k ≤ U * V), vaughanCoeffB U V k := by
    -- Express both sides as sums over Finset of pairs
    set P1 := ((qDivisors x).filter (fun m => qnorm m ≤ V)).sigma
      (fun m => (qDivisors (qDiv x m)).filter (fun d => qnorm d ≤ U))
    set P2 := ((qDivisors x).filter (fun k => qnorm k ≤ U * V)).sigma
      (fun k => (qDivisors k).filter (fun d => qnorm d ≤ U ∧ qnorm (qDiv k d) ≤ V))
    have hlhs : (∑ m ∈ (qDivisors x).filter (fun m => qnorm m ≤ V),
        ∑ d ∈ (qDivisors (qDiv x m)).filter (fun d => qnorm d ≤ U), (qMu d : ℝ) * qLambda m) =
        ∑ p ∈ P1, (qMu p.2 : ℝ) * qLambda p.1 := by
      dsimp [P1]
      exact Finset.sum_sigma' _ _ (fun m d => (qMu d : ℝ) * qLambda m)
    have hrhs : ∑ k ∈ (qDivisors x).filter (fun k => qnorm k ≤ U * V), vaughanCoeffB U V k =
        ∑ p ∈ P2, (qMu p.2 : ℝ) * qLambda (qDiv p.1 p.2) := by
      unfold vaughanCoeffB
      dsimp [P2]
      exact Finset.sum_sigma' _ _ (fun k d => (qMu d : ℝ) * qLambda (qDiv k d))
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun p _ => ⟨toRep (p.2 * p.1), p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hm, hd⟩
      rcases Finset.mem_filter.mp hm with ⟨hmdiv, hmV⟩
      rcases (mem_qDivisors hx).mp hmdiv with ⟨hm_prim, hmx⟩
      have hxm_ne : qDiv x p.1 ≠ 0 := qDiv_ne_zero hx hmx
      rcases Finset.mem_filter.mp hd with ⟨hddiv, hdU⟩
      rcases (mem_qDivisors hxm_ne).mp hddiv with ⟨hd_prim, hd_xm⟩
      have hdm_ne : p.2 * p.1 ≠ 0 := mul_ne_zero hd_prim.ne_zero hm_prim.ne_zero
      have hdm_x : p.2 * p.1 ∣ x := by
        rcases hd_xm with ⟨c, hc⟩
        exact ⟨c, by rw [← mul_qDiv hmx, hc]; ring⟩
      set k := toRep (p.2 * p.1)
      have hk_prim : IsRep k := toRep_isRep hdm_ne
      have hk_x : k ∣ x := (toRep_associated _).dvd.trans hdm_x
      have hk_norm : qnorm k = qnorm p.2 * qnorm p.1 := by
        rw [qnorm_toRep, qnorm_mul]
      have hk_UV : qnorm k ≤ U * V := by
        rw [hk_norm]; exact Nat.mul_le_mul hdU hmV
      have hd_k : p.2 ∣ k := (dvd_mul_right p.2 p.1).trans (toRep_associated _).symm.dvd
      have hkd_norm : qnorm (qDiv k p.2) = qnorm p.1 := by
        have h1 := qnorm_qDiv hd_k
        rw [hk_norm] at h1
        exact Nat.eq_of_mul_eq_mul_left ((qnorm_pos_iff p.2).mpr hd_prim.ne_zero) h1
      rw [Finset.mem_sigma]
      refine ⟨Finset.mem_filter.mpr ⟨(mem_qDivisors hx).mpr ⟨hk_prim, hk_x⟩, hk_UV⟩,
        Finset.mem_filter.mpr ⟨(mem_qDivisors hk_prim.ne_zero).mpr ⟨hd_prim, hd_k⟩, hdU, hkd_norm ▸ hmV⟩⟩
    · intro p1 hp1 p2 hp2 heq
      have h2eq : p1.2 = p2.2 := congrArg Sigma.snd heq
      have h1eq : toRep (p1.2 * p1.1) = toRep (p2.2 * p2.1) := congrArg Sigma.fst heq
      rcases Finset.mem_sigma.mp hp1 with ⟨hm1, hd1⟩
      rcases Finset.mem_sigma.mp hp2 with ⟨hm2, _⟩
      have hm1p := ((mem_qDivisors hx).mp (Finset.mem_filter.mp hm1).1).1
      have hm2p := ((mem_qDivisors hx).mp (Finset.mem_filter.mp hm2).1).1
      have hd1p := ((mem_qDivisors (qDiv_ne_zero hx ((mem_qDivisors hx).mp (Finset.mem_filter.mp hm1).1).2)).mp
        (Finset.mem_filter.mp hd1).1).1
      have hass : Associated (p1.2 * p1.1) (p1.2 * p2.1) :=
        toRep_eq_iff_associated.mp (by rwa [h2eq] at h1eq ⊢)
      rcases hass with ⟨u, hu⟩
      have hm_assoc : Associated p1.1 p2.1 := ⟨u, mul_left_cancel₀ hd1p.ne_zero (by rw [← mul_assoc, hu])⟩
      have hm_eq : p1.1 = p2.1 := isRep_eq_of_associated hm1p hm2p hm_assoc
      exact Sigma.ext hm_eq (heq_of_eq h2eq)
    · intro q hq
      rcases Finset.mem_sigma.mp hq with ⟨hk, hd⟩
      rcases Finset.mem_filter.mp hk with ⟨hkdiv, _⟩
      rcases (mem_qDivisors hx).mp hkdiv with ⟨hk_prim, hkx⟩
      rcases Finset.mem_filter.mp hd with ⟨hddiv, hdU, hkdV⟩
      rcases (mem_qDivisors hk_prim.ne_zero).mp hddiv with ⟨hd_prim, hdk⟩
      have hkd_ne : qDiv q.1 q.2 ≠ 0 := qDiv_ne_zero hk_prim.ne_zero hdk
      set m := toRep (qDiv q.1 q.2)
      have hm_prim : IsRep m := toRep_isRep hkd_ne
      have hm_norm : qnorm m = qnorm (qDiv q.1 q.2) := qnorm_toRep _
      have hdm_assoc : Associated (q.2 * m) q.1 := by
        have := (Associated.refl q.2).mul_mul (toRep_associated (qDiv q.1 q.2))
        rwa [mul_qDiv hdk] at this
      have hmx : m ∣ x := (dvd_mul_left m q.2).trans (hdm_assoc.dvd.trans hkx)
      have hd_xm : q.2 ∣ qDiv x m := by
        rcases hdm_assoc.dvd.trans hkx with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        apply mul_left_cancel₀ hm_prim.ne_zero
        calc m * qDiv x m = x := mul_qDiv hmx
          _ = q.2 * m * c := hc
          _ = m * (q.2 * c) := by ring
      refine ⟨⟨m, q.2⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma]
        exact ⟨Finset.mem_filter.mpr ⟨(mem_qDivisors hx).mpr ⟨hm_prim, hmx⟩, hm_norm ▸ hkdV⟩,
          Finset.mem_filter.mpr ⟨(mem_qDivisors (qDiv_ne_zero hx hmx)).mpr ⟨hd_prim, hd_xm⟩, hdU⟩⟩
      · refine Sigma.ext ?_ HEq.rfl
        dsimp
        rw [← toRep_eq_of_isRep hk_prim, toRep_eq_iff_associated]
        exact hdm_assoc
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hm, hd⟩
      rcases (mem_qDivisors hx).mp (Finset.mem_filter.mp hm).1 with ⟨hm_prim, hmx⟩
      have hd_prim := ((mem_qDivisors (qDiv_ne_zero hx hmx)).mp (Finset.mem_filter.mp hd).1).1
      set k := toRep (p.2 * p.1)
      have hdk : p.2 ∣ k := (dvd_mul_right p.2 p.1).trans (toRep_associated _).symm.dvd
      have hass : Associated p.1 (qDiv k p.2) := by
        rcases (toRep_associated (p.2 * p.1)).symm with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        apply mul_left_cancel₀ hd_prim.ne_zero
        calc p.2 * (p.1 * (u : ZS3)) = (p.2 * p.1) * (u : ZS3) := by ring
          _ = k := hu
          _ = p.2 * qDiv k p.2 := (mul_qDiv hdk).symm
      rw [qLambda_of_associated hass]
  linarith

/-! ### Section 6: Vaughan decomposition of `primeExpSum z t1 t2` -/

noncomputable def vaughanTypeIa (z : ZS3) (t1 t2 : ℝ) : ℂ :=
  ∑ d ∈ qRepBall (vaughanCutoff z), (qMu d : ℂ) *
    ∑ y ∈ divBox z d, (Real.log (qnorm y : ℝ) : ℂ) * e2 t1 t2 (d * y)

noncomputable def vaughanTypeIb (z : ZS3) (t1 t2 : ℝ) : ℂ :=
  ∑ k ∈ qRepBall (vaughanCutoff z * vaughanCutoff z),
    (vaughanCoeffB (vaughanCutoff z) (vaughanCutoff z) k : ℂ) *
      ∑ y ∈ divBox z k, e2 t1 t2 (k * y)

noncomputable def vaughanTypeII (z : ZS3) (t1 t2 : ℝ) : ℂ :=
  ∑ m ∈ (qRepBall (qnorm z / vaughanCutoff z)).filter (fun m => vaughanCutoff z < qnorm m),
    (qLambda m : ℂ) *
      ∑ y ∈ (divBox z m).filter (fun y => vaughanCutoff z < qnorm y),
        (vaughanCoeffA (vaughanCutoff z) y : ℂ) * e2 t1 t2 (m * y)

lemma vaughanCutoff_bounds {z : ZS3} (hN : 1000000 ≤ qnorm z) :
    1 ≤ vaughanCutoff z ∧ vaughanCutoff z < qnorm z / 160 := by
  set N : ℝ := (qnorm z : ℝ)
  have hN1 : (1000000 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hN
  have hNpos : 0 < N := by linarith
  have hU_ge : (100 : ℝ) ≤ N ^ (1 / 3 : ℝ) := by
    have h1 : (100 : ℝ) ^ (3 : ℝ) ≤ N := by norm_num; linarith
    have h2 : ((100 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) ≤ N ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    rw [← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2
    exact h2
  have hU_lt : N ^ (1 / 3 : ℝ) < N / 200 := by
    have h1 : (200 : ℝ) ^ (3 : ℝ) * N < N ^ (3 : ℝ) := by
      have h3 : N ^ (3 : ℝ) = N * N * N := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [h3]
      have h200 : (200 : ℝ) ^ (3 : ℝ) = 8000000 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      rw [h200]
      nlinarith
    have h2 : (200 * N ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = (200 : ℝ) ^ (3 : ℝ) * N := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hNpos.le]
      norm_num
    have h3 : (200 * N ^ (1 / 3 : ℝ)) ^ (3 : ℝ) < N ^ (3 : ℝ) := by linarith
    have h4 : 200 * N ^ (1 / 3 : ℝ) < N := by
      by_contra hge
      push Not at hge
      have := Real.rpow_le_rpow hNpos.le hge (by norm_num : (0 : ℝ) ≤ 3)
      linarith
    linarith
  have h100 : 100 ≤ vaughanCutoff z := Nat.le_floor hU_ge
  constructor
  · omega
  · have hfl : (vaughanCutoff z : ℝ) ≤ N ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    have hlt_r : (vaughanCutoff z : ℝ) < N / 200 := lt_of_le_of_lt hfl hU_lt
    have hlt_n : 200 * vaughanCutoff z < qnorm z := by
      have : ((200 * vaughanCutoff z : ℕ) : ℝ) < (qnorm z : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega

/-- Exact Vaughan decomposition of `primeExpSum z t1 t2` for primary (totally positive) `z` with `qnorm z ≥ 1000000`. -/
theorem vaughan_decomposition_primeExpSum {z : ZS3} (hz : IsPrimary z)
    (hN : 1000000 ≤ qnorm z) (t1 t2 : ℝ) :
    primeExpSum z t1 t2 =
      vaughanTypeIa z t1 t2 - vaughanTypeIb z t1 t2 - vaughanTypeII z t1 t2 := by
  set U := vaughanCutoff z
  obtain ⟨hU1, hU_lt⟩ := vaughanCutoff_bounds hN
  have hN10k : 10000 ≤ qnorm z := by omega
  have hx_vaughan : ∀ x ∈ primeBox z,
      (qLambda x : ℂ) * e2 t1 t2 x =
      (∑ d ∈ (qDivisors x).filter (fun d => qnorm d ≤ U),
        (qMu d : ℂ) * (Real.log (qnorm (qDiv x d) : ℝ) : ℂ) * e2 t1 t2 x) -
      (∑ k ∈ (qDivisors x).filter (fun k => qnorm k ≤ U * U),
        (vaughanCoeffB U U k : ℂ) * e2 t1 t2 x) -
      (∑ m ∈ (qDivisors x).filter (fun m => U < qnorm m ∧ U < qnorm (qDiv x m)),
        (qLambda m : ℂ) * (vaughanCoeffA U (qDiv x m) : ℂ) * e2 t1 t2 x) := by
    intro x hx
    have htp := isTP_of_mem_primeBox hz hN10k hx
    have hnb := (qnorm_bounds_of_mem_primeBox hz hN10k hx).1
    have hxU : U < qnorm x := by
      have h1 : (qnorm z / 160 : ℕ) ≤ qnorm x := by
        have hdiv : ((qnorm z / 160 : ℕ) : ℝ) ≤ (qnorm z : ℝ) / 160 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 160)]
          exact_mod_cast Nat.div_mul_le_self (qnorm z) 160
        have : ((qnorm z / 160 : ℕ) : ℝ) ≤ (qnorm x : ℝ) := hdiv.trans hnb
        exact_mod_cast this
      omega
    have hpv := pointwise_vaughan_identity hU1 htp.ne_zero hxU
    have hpvC := congrArg (fun r : ℝ => (r : ℂ) * e2 t1 t2 x) hpv
    simp only [Complex.ofReal_sub, sub_mul, Complex.ofReal_sum, Finset.sum_mul,
      Complex.ofReal_mul, Complex.ofReal_intCast] at hpvC
    have hcomm :
        (∑ m ∈ (qDivisors x).filter (fun m => U < qnorm m ∧ U < qnorm (qDiv x m)),
          (vaughanCoeffA U (qDiv x m) : ℂ) * (qLambda m : ℂ) * e2 t1 t2 x) =
        ∑ m ∈ (qDivisors x).filter (fun m => U < qnorm m ∧ U < qnorm (qDiv x m)),
          (qLambda m : ℂ) * (vaughanCoeffA U (qDiv x m) : ℂ) * e2 t1 t2 x :=
      Finset.sum_congr rfl fun m _ => by ring
    rw [hpvC, hcomm]
  unfold primeExpSum
  rw [Finset.sum_congr rfl hx_vaughan, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  -- Match each of the three sums by swapping summation order
  have hIa :
      (∑ x ∈ primeBox z, ∑ d ∈ (qDivisors x).filter (fun d => qnorm d ≤ U),
        (qMu d : ℂ) * (Real.log (qnorm (qDiv x d) : ℝ) : ℂ) * e2 t1 t2 x) =
      vaughanTypeIa z t1 t2 := by
    have h1 : ∀ x ∈ primeBox z,
        (∑ d ∈ (qDivisors x).filter (fun d => qnorm d ≤ U),
          (qMu d : ℂ) * (Real.log (qnorm (qDiv x d) : ℝ) : ℂ) * e2 t1 t2 x) =
        ∑ d ∈ qRepBall U,
          if d ∣ x then (qMu d : ℂ) * (Real.log (qnorm (qDiv x d) : ℝ) : ℂ) * e2 t1 t2 x else 0 := by
      intro x hx
      have hx0 := (isTP_of_mem_primeBox hz hN10k hx).ne_zero
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d
      simp only [Finset.mem_filter, mem_qDivisors hx0, mem_qRepBall]
      tauto
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    unfold vaughanTypeIa
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 := (mem_qRepBall.mp hd).1.ne_zero
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun x _ => qDiv x d) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxB, hdx⟩
      rw [mem_divBox hd0, mul_qDiv hdx]; exact hxB
    · intro x1 hx1 x2 hx2 heq
      have h1d := (Finset.mem_filter.mp hx1).2
      have h2d := (Finset.mem_filter.mp hx2).2
      rw [← mul_qDiv h1d, ← mul_qDiv h2d, heq]
    · intro y hy
      have hdy := (mem_divBox hd0).mp hy
      exact ⟨d * y, Finset.mem_filter.mpr ⟨hdy, dvd_mul_right d y⟩, qDiv_mul_right hd0⟩
    · intro x hx
      have hdx := (Finset.mem_filter.mp hx).2
      rw [mul_qDiv hdx]; ring
  have hIb :
      (∑ x ∈ primeBox z, ∑ k ∈ (qDivisors x).filter (fun k => qnorm k ≤ U * U),
        (vaughanCoeffB U U k : ℂ) * e2 t1 t2 x) =
      vaughanTypeIb z t1 t2 := by
    have h1 : ∀ x ∈ primeBox z,
        (∑ k ∈ (qDivisors x).filter (fun k => qnorm k ≤ U * U),
          (vaughanCoeffB U U k : ℂ) * e2 t1 t2 x) =
        ∑ k ∈ qRepBall (U * U),
          if k ∣ x then (vaughanCoeffB U U k : ℂ) * e2 t1 t2 x else 0 := by
      intro x hx
      have hx0 := (isTP_of_mem_primeBox hz hN10k hx).ne_zero
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k
      simp only [Finset.mem_filter, mem_qDivisors hx0, mem_qRepBall]
      tauto
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    unfold vaughanTypeIb
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 := (mem_qRepBall.mp hk).1.ne_zero
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun x _ => qDiv x k) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxB, hkx⟩
      rw [mem_divBox hk0, mul_qDiv hkx]; exact hxB
    · intro x1 hx1 x2 hx2 heq
      rw [← mul_qDiv (Finset.mem_filter.mp hx1).2, ← mul_qDiv (Finset.mem_filter.mp hx2).2, heq]
    · intro y hy
      exact ⟨k * y, Finset.mem_filter.mpr ⟨(mem_divBox hk0).mp hy, dvd_mul_right k y⟩,
        qDiv_mul_right hk0⟩
    · intro x hx
      rw [mul_qDiv (Finset.mem_filter.mp hx).2]
  have hII :
      (∑ x ∈ primeBox z,
        ∑ m ∈ (qDivisors x).filter (fun m => U < qnorm m ∧ U < qnorm (qDiv x m)),
          (qLambda m : ℂ) * (vaughanCoeffA U (qDiv x m) : ℂ) * e2 t1 t2 x) =
      vaughanTypeII z t1 t2 := by
    have h1 : ∀ x ∈ primeBox z,
        (∑ m ∈ (qDivisors x).filter (fun m => U < qnorm m ∧ U < qnorm (qDiv x m)),
          (qLambda m : ℂ) * (vaughanCoeffA U (qDiv x m) : ℂ) * e2 t1 t2 x) =
        ∑ m ∈ (qRepBall (qnorm z / U)).filter (fun m => U < qnorm m),
          if m ∣ x ∧ U < qnorm (qDiv x m) then
            (qLambda m : ℂ) * (vaughanCoeffA U (qDiv x m) : ℂ) * e2 t1 t2 x
          else 0 := by
      intro x hx
      have hx0 := (isTP_of_mem_primeBox hz hN10k hx).ne_zero
      have hxle := qnorm_le_of_mem_primeBox hz hN10k hx
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m
      simp only [Finset.mem_filter, mem_qDivisors hx0, mem_qRepBall]
      constructor
      · rintro ⟨⟨hm1, hmx⟩, hmU, hxmU⟩
        refine ⟨⟨⟨hm1, ?_⟩, hmU⟩, hmx, hxmU⟩
        rw [Nat.le_div_iff_mul_le (by omega : 0 < U)]
        have hprod := qnorm_qDiv hmx
        have h1 : qnorm m * U ≤ qnorm m * qnorm (qDiv x m) := Nat.mul_le_mul_left _ (by omega)
        omega
      · rintro ⟨⟨⟨hm1, _⟩, hmU⟩, hmx, hxmU⟩
        exact ⟨⟨hm1, hmx⟩, hmU, hxmU⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    unfold vaughanTypeII
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 := (mem_qRepBall.mp (Finset.mem_filter.mp hm).1).1.ne_zero
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun x _ => qDiv x m) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxB, hmx, hxmU⟩
      rw [Finset.mem_filter, mem_divBox hm0, mul_qDiv hmx]
      exact ⟨hxB, hxmU⟩
    · intro x1 hx1 x2 hx2 heq
      rw [← mul_qDiv (Finset.mem_filter.mp hx1).2.1, ← mul_qDiv (Finset.mem_filter.mp hx2).2.1, heq]
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyB, hyU⟩
      refine ⟨m * y, Finset.mem_filter.mpr ⟨(mem_divBox hm0).mp hyB, dvd_mul_right m y, ?_⟩,
        qDiv_mul_right hm0⟩
      rwa [qDiv_mul_right hm0]
    · intro x hx
      rw [mul_qDiv (Finset.mem_filter.mp hx).2.1]; ring
  rw [hIa, hIb, hII]

end ZS3Mitsui

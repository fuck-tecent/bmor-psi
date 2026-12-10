import Mathlib
import Conjectures.Goldbach.ChowlaRelativeMomentContraction
import Conjectures.Goldbach.KcTargetThm12Existence.V26MinorContrP1

-- From Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Contr.P2.
section

/-! Block B-Min-A, part 2: forked from ChowlaRelativeMomentContraction. -/

namespace KcThm26.CM

noncomputable section

open ChowlaRUON ChowlaRMC Classical

theorem mwt_eq_primeMass (lam : ℕ → ℝ) (H : ℕ) (Jp : Finset ℕ) (a : ℕ) :
    mwt lam H Jp a = primeMass a / VV lam H Jp := by
  simp only [mwt, primeMass, div_eq_mul_inv, one_mul, Finset.prod_inv_distrib, mul_inv_rev]

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def coherent (u : Vertex) (z : P.Memory) : Prop := ∀ q : P.primes, q.val ∣ u.2 → z q = none

def memoryMass (z : P.Memory) := ∏ q : P.primes, if z q = none then (1 : ℝ) else atom (Option (ZMod q.val))

theorem coherent_weight (u : P.states) (z : P.Memory) (h : P.coherent u.val z) :
    P.weight (u, z) = P.κ * P.memoryMass z * primeMass u.val.2 := by
  rw [← show P.initialWeight u.val = primeMass u.val.2 from P.initialWeight_eq u, mul_assoc]
  apply congrArg (P.κ * ·)
  unfold memoryMass initialWeight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  by_cases hu : q.val ∣ u.val.2
  · simp [flag, primeFlags, hu, h q hu, lineMass, activeWeight]
  · cases hq : z q <;> simp [flag, primeFlags, hu, hq, lineMass, activeWeight]

theorem diagonal_incoherent {u v : Vertex} {z : P.Memory}
    (h : ¬P.coherent u z ∨ ¬P.coherent v z) : P.lineTransition u z v z = 0 := by
  have he : ∃ q : P.primes, (q.val ∣ u.2 ∨ q.val ∣ v.2) ∧ z q ≠ none := by
    rcases h with h | h <;> unfold coherent at h <;> push Not at h
    · obtain ⟨q, h₁, h₂⟩ := h
      exact ⟨q, Or.inl h₁, h₂⟩
    · obtain ⟨q, h₁, h₂⟩ := h
      exact ⟨q, Or.inr h₁, h₂⟩
  obtain ⟨q, hd, hz⟩ := he
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hz
  apply Finset.prod_eq_zero (i := q) (Finset.mem_univ _)
  by_cases hu : q.val ∣ u.2 <;> by_cases hv : q.val ∣ v.2 <;>
    simp_all [flag, primeFlags, lineStep]

theorem diagonal_transition {u v : Vertex} {z : P.Memory} (hH : 4 ≤ P.H)
    (hu : u ∈ P.states) (hv : v ∈ P.states) (ha : P.allowed u v)
    (hz : P.coherent u z) (ht : P.coherent v z) :
    P.lineTransition u z v z = primeMass (incoming u v) := by
  have har := P.allowed_arithmetic hH hu hv ha
  let d := divisor u v
  let a := incoming u v
  have hm : v.2 = a * d := har.2.2.2.1
  have had := har.2.2.1
  have han : a ≠ 0 := fun h => (P.state_props hv).2.1 (by simpa [h] using hm)
  have eq_local (q : P.primes) :
      lineStep (P.flag u q) (z q) (P.flag v q) (z q) = if q.val ∣ a then atom (Option (ZMod q.val)) else 1 := by
    have hp := (P.primeFact q).out
    by_cases haq : q.val ∣ a
    · have hvq : q.val ∣ v.2 := hm ▸ haq.trans (dvd_mul_right _ _)
      have huq : ¬q.val ∣ u.2 := fun hh => hp.not_dvd_one (had ▸ Nat.dvd_gcd haq hh)
      simp [flag, primeFlags, huq, hvq, ht q hvq, lineStep, haq]
    · by_cases huq : q.val ∣ u.2 <;> by_cases hvq : q.val ∣ v.2
      · have hdq : q.val ∣ d := Nat.dvd_gcd huq hvq
        have hdet : (q.val : ℤ) ∣ det u.1 v.1 := (show (q.val : ℤ) ∣ (d : ℤ) by exact_mod_cast hdq).trans ha.2.2.2.2
        have hline := (line_eq_iff (P.state_props hu).1 (P.state_props hv).1).mpr hdet
        simp [flag, primeFlags, huq, hvq, hz q huq, lineStep, hline, hit, haq]
      · simp [flag, primeFlags, huq, hvq, hz q huq, lineStep, haq]
      · rw [hm] at hvq
        exact False.elim (huq (((hp.dvd_mul.mp hvq).resolve_left haq).trans (Nat.gcd_dvd_left _ _)))
      · simp [flag, primeFlags, huq, hvq, lineStep, haq]
  let Q := Finset.univ.filter (fun q : P.primes => q.val ∣ a)
  have himg : Q.image Subtype.val = a.primeFactors := by
    ext p
    constructor
    · intro h
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
      exact Nat.mem_primeFactors.mpr ⟨Fact.out, (Finset.mem_filter.mp hq).2, han⟩
    · intro hp
      have hdv : p ∣ v.2 := hm ▸ (Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_right _ _)
      have hq : p ∈ P.primes := Finset.mem_biUnion.mpr ⟨v, hv, Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp, hdv, (P.state_props hv).2.1⟩⟩
      exact Finset.mem_image.mpr ⟨⟨p, hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.dvd_of_mem_primeFactors hp⟩, rfl⟩
  change _ = primeMass a
  rw [lineTransition, primeMass, ← himg, Finset.prod_image Subtype.val_injective.injOn, Finset.prod_filter]
  exact Finset.prod_congr rfl (fun q _ => (eq_local q).trans (by rw [prime_line_mass]))

def residueClass (d : ℕ) (u : Point) := P.wbox.filter (fun v => (d : ℤ) ∣ det v u)

theorem residueClass_eq {u v : Point} (hu : u ∈ P.wbox) (hv : v ∈ P.wbox) {d : ℕ} :
    P.residueClass d u = P.residueClass d v ↔ (d : ℤ) ∣ det u v := by
  have hu' := (Finset.mem_filter.mp hu).2.1
  have hv' := (Finset.mem_filter.mp hv).2.1
  constructor
  · intro h
    have hs : u ∈ P.residueClass d u := Finset.mem_filter.mpr ⟨hu, by simp [det, mul_comm]⟩
    rw [h] at hs
    exact (Finset.mem_filter.mp hs).2
  · intro h
    ext x
    simp only [residueClass, Finset.mem_filter]
    exact and_congr_right (fun _ => ⟨fun hx => dvd_det_of_primitive hu' hx (det_dvd_symm h),
      fun hx => dvd_det_of_primitive hv' hx h⟩)

end MomentParams

end

end KcThm26.CM

namespace KcThm26.CM

noncomputable section

open ChowlaRUON ChowlaRMC Classical

namespace MomentParams

variable (P : MomentParams)

def stored (z : P.Memory) := (P.support z).image Subtype.val

theorem stored_card (z : P.Memory) : (P.stored z).card = (P.support z).card :=
  Finset.card_image_of_injOn Subtype.val_injective.injOn

theorem stored_iff (z : P.Memory) (p : ℕ) : p ∈ P.stored z ↔ P.atPrime z p ≠ none := by
  by_cases h : p ∈ P.primes
  · simp only [atPrime, dite_eq_left h, stored, Finset.mem_image]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact (Finset.mem_filter.mp hq).2
    · intro hh
      exact ⟨⟨p, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩, rfl⟩
  · simp only [atPrime, dite_eq_right h, ne_self_iff_false, iff_false, stored, Finset.mem_image]
    rintro ⟨q, _, rfl⟩
    exact h q.property

theorem cofactors_card {u : Vertex} (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k)
    (hu : u ∈ P.states) : (P.cofactors u.2).card ≤ (P.Jn + 1) ^ P.k := by
  have h₁ : P.divisors u.2 ⊆ P.active.filter (fun b => b ∣ u.2) := by
    intro b hb
    have h := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨h.2.1, (Nat.mem_divisors.mp h.1).1⟩
  exact Finset.card_image_le.trans ((Finset.card_le_card h₁).trans
    (active_divisor_count hH hJ (Finset.mem_filter.mp (P.state_props hu).2.2.2.1).2))

def candidateProducts (u : Vertex) (z : P.Memory) (I : Finset ℕ) (T : ℕ) :=
  ((P.cofactors u.2) ×ˢ I.pi (fun _ => P.stored z)).image
    (fun dg => dg.1 * T * ∏ i : I, dg.2 i.val i.property)

theorem candidateProducts_card (u : Vertex) (z : P.Memory) (I : Finset ℕ) (T : ℕ) :
    (P.candidateProducts u z I T).card ≤ (P.cofactors u.2).card * (P.support z).card ^ I.card := by
  refine Finset.card_image_le.trans_eq ?_
  rw [Finset.card_product, Finset.card_pi, Finset.prod_const, P.stored_card]

theorem candidate_mem {u v : Vertex} (hu : u ∈ P.states) (z : P.Memory)
    (ha : P.allowed u v) :
    let I := P.returnIndices u z v
    let T := P.partProd u v (P.Jp \ I)
    v.2 ∈ P.candidateProducts u z I T := by
  intro I T
  let f := P.incomingFactor u v
  let g (j : ℕ) (_ : j ∈ I) := f j
  have hI : I ⊆ P.Jp := Finset.filter_subset _ _
  have hm : g ∈ I.pi (fun _ => P.stored z) := Finset.mem_pi.mpr
    (fun j hj => (P.stored_iff z _).mpr (Finset.mem_filter.mp hj).2)
  refine Finset.mem_image.mpr ⟨(divisor u v, g), Finset.mem_product.mpr
    ⟨(P.admissible_divisor hu ha).2, hm⟩, ?_⟩
  have he : incoming u v = ∏ i ∈ P.Jp, f i := (factors_spec (Finset.mem_filter.mp ha.2.1).2).2
  have hd : incoming u v * divisor u v = v.2 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  rw [← hd, he, ← Finset.prod_sdiff hI]
  change divisor u v * T * (∏ i : I, f i.val) = _
  rw [Finset.prod_coe_sort I f]
  change divisor u v * (∏ i ∈ P.Jp \ I, f i) * _ = _
  ring

theorem raw_fixed_product {u : Vertex} {c : ℕ} (hu : u ∈ P.states) (hs : 0 < P.s)
    (S : Finset Vertex) (hS : ∀ v ∈ S, v ∈ P.states ∧ v.2 = c ∧ rawDet u v) :
    S.card ≤ 33 := by
  have hbox {v : Vertex} (hv : v ∈ P.states) : P.s * tau P.r v.1 ∈ Set.Icc (1 : ℝ) 16 :=
    ⟨(Finset.mem_filter.mp (P.state_props hv).2.2.1).2.2.1,
      (Finset.mem_filter.mp (P.state_props hv).2.2.1).2.2.2.1⟩
  have hi : Set.InjOn Prod.fst (S : Set Vertex) := fun v hv w hw h =>
    Prod.ext h ((hS v hv).2.1.trans (hS w hw).2.1.symm)
  rw [← Finset.card_image_of_injOn hi]
  apply det_fiber_card (j := (c : ℤ) - u.2) hs (P.state_props hu).1 (hbox hu)
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨hvs, hc, hr⟩ := hS v hv
  exact ⟨hbox hvs, hc ▸ hr⟩

theorem fixed_product_in_block {u : Vertex} {c : ℕ} (_hu : u ∈ P.states)
    (S : Finset Vertex) (hS : ∀ v ∈ S, v ∈ P.states ∧ v.2 = c ∧ P.allowed u v) :
    S.image Prod.fst ⊆ Wgood P.H P.M P.N₀ P.Y P.D (u.2.gcd c) P.s P.t P.r u.1 := by
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨hvs, hc, ha⟩ := hS v hv
  have hh := (P.admissible_divisor hvs (P.allowed_symm ha)).1
  have hd := Nat.gcd_dvd_left v.2 u.2
  have he := Nat.div_div_self hd (P.state_props hvs).2.1
  have hdet := (P.allowed_symm ha).2.2.2.2
  have h := P.state_good_block hvs hh (v := u.1) (by rw [he]; exact hdet)
  change v.1 ∈ Wgood P.H P.M P.N₀ P.Y P.D (v.2 / (v.2 / v.2.gcd u.2)) P.s P.t P.r u.1 at h
  rw [he, hc, Nat.gcd_comm c u.2] at h
  exact h

end MomentParams

end

end KcThm26.CM

namespace KcThm26.CM

noncomputable section

open ChowlaRUON ChowlaRMC Classical

namespace MomentParams

variable (P : MomentParams)

def cohort (u : Vertex) (z : P.Memory) (I : Finset ℕ) (T : ℕ) :=
  P.states.filter (fun v => P.allowed u v ∧ P.returnIndices u z v = I ∧
    P.partProd u v (P.Jp \ I) = T)

def matchesLine (u : Vertex) (z : P.Memory) (v : Vertex) (i : ℕ) : Prop :=
  let p := P.incomingFactor u v i
  P.atPrime z p = some (line p v.1)

theorem cohort_maps {u : Vertex} (hu : u ∈ P.states) (z : P.Memory) (I : Finset ℕ) (T : ℕ)
    {v : Vertex} (hv : v ∈ P.cohort u z I T) : v.2 ∈ P.candidateProducts u z I T := by
  obtain ⟨_, ha, hi, ht⟩ := Finset.mem_filter.mp hv
  have h := P.candidate_mem hu z ha
  simpa only [hi, ht] using h

theorem raw_cohort_card {u : Vertex} (hu : u ∈ P.states) (z : P.Memory) (I : Finset ℕ) (T : ℕ)
    (hs : 0 < P.s) (S : Finset Vertex) (hS : S ⊆ P.cohort u z I T) (hraw : ∀ v ∈ S, rawDet u v) :
    S.card ≤ 33 * (P.cofactors u.2).card * (P.support z).card ^ I.card := by
  let C := P.candidateProducts u z I T
  have hm (v : Vertex) (hv : v ∈ S) : v.2 ∈ C := P.cohort_maps hu z I T (hS hv)
  have he := Finset.sum_fiberwise_of_maps_to hm (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at he
  calc S.card = ∑ c ∈ C, (S.filter (fun v => v.2 = c)).card := he.symm
    _ ≤ ∑ _c ∈ C, 33 := by
         refine Finset.sum_le_sum fun c _ => P.raw_fixed_product (c := c) hu hs _ (fun v hv => ?_)
         obtain ⟨hvs, hvc⟩ := Finset.mem_filter.mp hv
         exact ⟨(Finset.mem_filter.mp (hS hvs)).1, hvc, hraw v hvs⟩
    _ ≤ _ := by
         simp only [Finset.sum_const, smul_eq_mul]
         have hh := P.candidateProducts_card u z I T
         dsimp only [C]
         exact (Nat.mul_le_mul_right 33 hh).trans_eq (by ring)

theorem raw_good_cohort_card {u : Vertex} (hH : 4 ≤ P.H) (hYH : 4 * P.Y ≤ P.H)
    (hu : u ∈ P.states) (z : P.Memory) {I : Finset ℕ} {i : ℕ} (hi : i ∈ I)
    (hI : I ⊆ P.Jp) (T : ℕ) (hs : 0 < P.s) (hp : 16 ≤ Real.exp (P.logScale i))
    (hg : ¬P.exceptional u.2 (rrel P.r u.1) I i T)
    (S : Finset Vertex) (hS : S ⊆ P.cohort u z I T)
    (hraw : ∀ v ∈ S, rawDet u v) (hmatch : ∀ v ∈ S, P.matchesLine u z v i) :
    S.card ≤ (P.support z).card := by
  let f := fun v => P.incomingFactor u v i
  have hm (v : Vertex) (hv : v ∈ S) : f v ∈ P.stored z := by
    apply (P.stored_iff z _).mpr
    rw [show P.atPrime z (f v) = some (line (f v) v.1) from hmatch v hv]
    exact Option.some_ne_none _
  have he := Finset.sum_fiberwise_of_maps_to hm (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at he
  rw [← P.stored_card, ← he, Finset.card_eq_sum_ones (P.stored z)]
  refine Finset.sum_le_sum fun p hp' => ?_
  by_cases hf : (S.filter (fun v => f v = p)).Nonempty
  · obtain ⟨v₀, hv₀⟩ := hf
    obtain ⟨hs₀, hp₀⟩ := Finset.mem_filter.mp hv₀
    have ha := (Finset.mem_filter.mp (hS hs₀)).2.1
    have hmem := (factors_spec (Finset.mem_filter.mp ha.2.1).2).1 i (hI hi)
    change inIntP P.lam P.H i (f v₀) at hmem
    rw [hp₀] at hmem
    let : Fact p.Prime := ⟨hmem.1⟩
    have hp16 : 16 ≤ p := by exact_mod_cast hp.trans hmem.2.2.1.le
    apply P.good_return_fiber hH hYH hu hs hi hI hp16 hg
    intro v hv
    obtain ⟨hvs, heq⟩ := Finset.mem_filter.mp hv
    obtain ⟨hs', ha', _, ht⟩ := Finset.mem_filter.mp (hS hvs)
    have hh := hmatch v hvs
    change P.atPrime z (f v) = some (line (f v) v.1) at hh
    rw [heq] at hh
    exact ⟨hs', ha', hraw v hvs, heq, ht, hh⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp hf]

theorem major_fixed_count {u : Vertex} (hu : u ∈ P.states) (sc : ScaleConditions P.lam P.H P.k P.Jp
    P.M P.N₀ P.Y P.D P.s P.t P.r) (c : ℕ) (S : Finset Vertex)
    (hS : ∀ v ∈ S, v ∈ P.states ∧ v.2 = c ∧ P.allowed u v) :
    (S.card : ℝ) ≤ 10 ^ 13 * (P.Y : ℝ) := by
  obtain he | ⟨v, hv⟩ := S.eq_empty_or_nonempty
  · simp [he]
  have hi : Set.InjOn Prod.fst (S : Set Vertex) := fun v hv w hw h =>
    Prod.ext h ((hS v hv).2.1.trans (hS w hw).2.1.symm)
  have hd := (hS v hv).2.2.2.2.1
  rw [(hS v hv).2.1] at hd
  rw [← Finset.card_image_of_injOn hi]
  exact wgood_full_card sc.yOne sc.dOne hd sc.sRange sc.rRange (P.state_props hu).1 _
    (P.fixed_product_in_block hu S hS)

theorem major_fixed_return_count {u : Vertex} (hu : u ∈ P.states) (sc : ScaleConditions P.lam P.H P.k P.Jp
    P.M P.N₀ P.Y P.D P.s P.t P.r) (z : P.Memory) (i : ℕ) (hi : i ∈ P.Jp) (c : ℕ)
    (S : Finset Vertex) (hS : ∀ v ∈ S, v ∈ P.states ∧ v.2 = c ∧ P.allowed u v ∧ P.matchesLine u z v i)
    (hH : 4 ≤ P.H) :
    (S.card : ℝ) ≤ 10 ^ 13 * ((P.Y : ℝ) * Real.exp (-(P.logScale i)) + (P.Y : ℝ) ^ ((4 : ℝ) / 5)) := by
  obtain he | ⟨v₀, hv₀⟩ := S.eq_empty_or_nonempty
  · subst S
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨hvs, hc, ha, hline⟩ := hS v₀ hv₀
  let p := P.incomingFactor u v₀ i
  have hh := P.allowed_arithmetic hH hu hvs ha
  have hp := (factors_spec hh.1).1 i hi
  let : Fact p.Prime := ⟨hp.1⟩
  have hpc : ¬p ∣ u.2 := fun h => hp.1.not_dvd_one (hh.2.2.1 ▸ Nat.dvd_gcd (factor_dvd hh.1 hi) h)
  have hpd : ¬p ∣ u.2.gcd c := fun h => hpc (h.trans (Nat.gcd_dvd_left _ _))
  have hi' : Set.InjOn Prod.fst (S : Set Vertex) := fun v hv w hw h =>
    Prod.ext h ((hS v hv).2.1.trans (hS w hw).2.1.symm)
  have hdd : P.D ≤ u.2.gcd c := hc ▸ ha.2.2.1
  have hmatch (v : Vertex) (hv : v ∈ S) : P.atPrime z p = some (line p v.1) := by
    have he : P.incomingFactor u v i = p := by
      have h := (hS v hv).2.1.trans hc.symm
      simp only [incomingFactor, incoming, divisor, h, p]
    have hl := (hS v hv).2.2.2
    unfold matchesLine at hl
    rw [he] at hl
    exact hl
  have hpair : ∀ w ∈ S.image Prod.fst, ∀ w' ∈ S.image Prod.fst, (p : ℤ) ∣ det w w' := by
    intro w hw w' hw'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hw'
    apply (line_eq_iff (P.state_props (hS v hv).1).1 (P.state_props (hS v' hv').1).1).mp
    exact Option.some.inj ((hmatch v hv).symm.trans (hmatch v' hv'))
  rw [← Finset.card_image_of_injOn hi']
  refine (wgood_line_card sc.yOne sc.dOne hdd sc.sRange sc.rRange (P.state_props hu).1 hpd _
    (P.fixed_product_in_block hu S (fun v hv => ⟨(hS v hv).1, (hS v hv).2.1, (hS v hv).2.2.1⟩)) hpair).trans ?_
  have hn : (p : ℝ)⁻¹ ≤ Real.exp (-P.logScale i) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hp.2.2.1.le
  rw [div_eq_mul_inv]
  gcongr

end MomentParams

end

end KcThm26.CM

namespace KcThm26.CM

noncomputable section

open ChowlaRUON ChowlaRMC Classical

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

theorem incoming_prime {u v : Vertex} (hH : 4 ≤ P.H) (hu : u ∈ P.states)
    (hv : v ∈ P.states) (ha : P.allowed u v) {p : ℕ} (hp : p.Prime)
    (hpu : ¬p ∣ u.2) (hpv : p ∣ v.2) : ∃ i ∈ P.Jp, P.incomingFactor u v i = p := by
  have hh := P.allowed_arithmetic hH hu hv ha
  have hn : incoming u v ≠ 0 := fun h => (P.state_props hv).2.1 (by simpa [h] using hh.2.2.2.1)
  have hd : ¬p ∣ divisor u v := fun h => hpu (h.trans (Nat.gcd_dvd_left _ _))
  rw [hh.2.2.2.1] at hpv
  have hm := Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_mul.mp hpv).resolve_right hd, hn⟩
  rw [factors_image hH hh.1] at hm
  exact Finset.mem_image.mp hm

theorem return_index_exists {u v : Vertex} (hH : 4 ≤ P.H) (hu : u ∈ P.states)
    (hv : v ∈ P.states) (ha : P.allowed u v) (z : P.Memory) (h : (P.returns u z v).Nonempty) :
    (P.returnIndices u z v).Nonempty := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨hpu, hpv, hm⟩ := (Finset.mem_filter.mp hq).2
  obtain ⟨i, hi, he⟩ := P.incoming_prime hH hu hv ha (P.primeFact q).out hpu hpv
  refine ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩⟩
  rw [he, atPrime, dite_eq_left q.property]
  exact hm

theorem lineRow_offline {u v : Vertex} {z : P.Memory} {q : P.primes}
    (hpu : ¬q.val ∣ u.2) (hpv : q.val ∣ v.2) {l : Option (ZMod q.val)}
    (hz : z q = some l) (hline : l ≠ line q.val v.1) :
    ∑ t, |P.lineTransition u z v t| ≤ (3 : ℝ) ^ (P.exits u v).card *
      (∏ p ∈ P.births u z v, (1 : ℝ) / ((p.val : ℝ) + 1)) * atom (Option (ZMod q.val)) := by
  let C (p : P.primes) : ℝ := (if p.val ∣ u.2 ∧ ¬p.val ∣ v.2 then 3 else 1) *
    (if ¬p.val ∣ u.2 ∧ p.val ∣ v.2 ∧ z p = none then atom (Option (ZMod p.val)) else 1)
  let E (p : P.primes) : ℝ := if p = q then atom (Option (ZMod q.val)) else 1
  have hl (p : P.primes) : lineRow (P.flag u p) (z p) (P.flag v p) ≤ C p * E p := by
    by_cases he : p = q
    · subst p
      simp [C, E, flag, primeFlags, hpu, hpv, hz, lineRow_return, hit, hline,
        abs_of_nonneg (atom_nonneg (α := Option (ZMod q.val)))]
    · have hh := lineRow_bounded (P.flag u p) (z p) (P.flag v p)
      by_cases hu : p.val ∣ u.2 <;> by_cases hv : p.val ∣ v.2 <;>
        simpa [C, E, he, flag, primeFlags, hu, hv] using hh
  have he : ∏ p, E p = atom (Option (ZMod q.val)) := by simp [E]
  have hc : ∏ p, C p = (3 : ℝ) ^ (P.exits u v).card *
      ∏ p ∈ P.births u z v, (1 : ℝ) / ((p.val : ℝ) + 1) := by
    unfold C
    rw [Finset.prod_mul_distrib]
    apply congrArg₂ (· * ·)
    · rw [← Finset.prod_const, exits, Finset.prod_filter]
    · simp only [births, Finset.prod_filter, prime_line_mass]
  rw [P.sum_lineTransition, ← hc, ← he, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => lineRow_nonneg _ _ _) (fun p _ => hl p)

theorem basic_row_weight {u v : Vertex} (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (hu : u ∈ P.states)
    (hv : v ∈ P.states) (ha : P.allowed u v) (z : P.Memory) :
    ∑ t, |P.lineTransition u z v t| ≤
      (3 : ℝ) ^ P.k / (P.partProd u v (P.Jp \ P.returnIndices u z v) : ℝ) := by
  have hn : 0 ≤ ∏ q ∈ P.births u z v, (1 : ℝ) / ((q.val : ℝ) + 1) := Finset.prod_nonneg (fun _ _ => by positivity)
  refine (P.lineRow_bound u z v).trans ?_
  rw [div_eq_mul_one_div]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (P.exits_card_le hu ha hH hJ))
    (P.births_mass_le z hH hu hv ha) hn (by positivity)

theorem offline_row_weight {u v : Vertex} (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (hu : u ∈ P.states)
    (hv : v ∈ P.states) (ha : P.allowed u v) (z : P.Memory) {i : ℕ}
    (hi : i ∈ P.returnIndices u z v) (hoff : ¬P.matchesLine u z v i) :
    ∑ t, |P.lineTransition u z v t| ≤
      (3 : ℝ) ^ P.k / (P.partProd u v (P.Jp \ P.returnIndices u z v) : ℝ) *
        Real.exp (-P.logScale i) := by
  let p := P.incomingFactor u v i
  obtain ⟨hj, hn⟩ := Finset.mem_filter.mp hi
  have har := P.allowed_arithmetic hH hu hv ha
  have hmem := (factors_spec har.1).1 i hj
  have hdiv : p ∣ incoming u v := factor_dvd har.1 hj
  have hpc : ¬p ∣ u.2 := fun h => hmem.1.not_dvd_one (har.2.2.1 ▸ Nat.dvd_gcd hdiv h)
  have hpv : p ∣ v.2 := har.2.2.2.1 ▸ hdiv.trans (dvd_mul_right _ _)
  have hq : p ∈ P.primes := Finset.mem_biUnion.mpr ⟨v, hv, Nat.mem_primeFactors.mpr
    ⟨hmem.1, hpv, (P.state_props hv).2.1⟩⟩
  let q : P.primes := ⟨p, hq⟩
  have hval : P.atPrime z p = z q := dite_eq_left hq
  change P.atPrime z p ≠ none at hn
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hn
  have hzl : z q = some l := hval.symm.trans hl
  have hne : l ≠ line q.val v.1 := fun he => hoff (hl.trans (congrArg some he))
  have hpnum : (1 : ℝ) / (p + 1) ≤ Real.exp (-P.logScale i) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) (hmem.2.2.1.le.trans (by simp [p, incomingFactor]))
  refine (P.lineRow_offline hpc hpv hzl hne).trans ?_
  rw [@prime_line_mass q.val (P.primeFact q)]
  apply mul_le_mul _ hpnum (by positivity)
    (by positivity)
  rw [div_eq_mul_one_div]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (P.exits_card_le hu ha hH hJ))
    (P.births_mass_le z hH hu hv ha) (Finset.prod_nonneg (fun _ _ => by positivity)) (by positivity)

end MomentParams

end

end KcThm26.CM

namespace KcThm26.CM

noncomputable section

open ChowlaRUON ChowlaRMC Classical

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def rowMass (u : Vertex) (z : P.Memory) (v : Vertex) := ∑ t, |P.lineTransition u z v t|

def rawTargets (u : Vertex) (z : P.Memory) (I : Finset ℕ) (T : ℕ) :=
  (P.cohort u z I T).filter (rawDet u)

def candidateBound (u : Vertex) (z : P.Memory) (I : Finset ℕ) : ℝ :=
  (P.cofactors u.2).card * ((P.support z).card : ℝ) ^ I.card

theorem cohort_weight {u : Vertex} (z : P.Memory) (I : Finset ℕ) (T : ℕ) {v : Vertex}
    (hv : v ∈ P.cohort u z I T) (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (hu : u ∈ P.states) :
    P.rowMass u z v ≤ 3 ^ P.k / (T : ℝ) := by
  obtain ⟨hvs, ha, hi, ht⟩ := Finset.mem_filter.mp hv
  simpa only [rowMass, hi, ht] using P.basic_row_weight hH hJ hu hvs ha z

theorem cohort_off_weight {u : Vertex} (z : P.Memory) {I : Finset ℕ} (T : ℕ) {v : Vertex}
    (hv : v ∈ P.cohort u z I T) (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (hu : u ∈ P.states)
    {i : ℕ} (hi : i ∈ I) (hoff : ¬P.matchesLine u z v i) :
    P.rowMass u z v ≤ 3 ^ P.k / (T : ℝ) * Real.exp (-P.logScale i) := by
  obtain ⟨hvs, ha, hI, ht⟩ := Finset.mem_filter.mp hv
  simpa only [rowMass, hI, ht] using P.offline_row_weight hH hJ hu hvs ha z (hI ▸ hi) hoff

theorem raw_cohort_crude {u : Vertex} (z : P.Memory) (I : Finset ℕ) (T : ℕ)
    (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (hu : u ∈ P.states) (hs : 0 < P.s) :
    ∑ v ∈ P.rawTargets u z I T, P.rowMass u z v ≤
      33 * P.candidateBound u z I * (3 ^ P.k / (T : ℝ)) := by
  have hcard := P.raw_cohort_card hu z I T hs (P.rawTargets u z I T) (Finset.filter_subset _ _)
    (fun _ hv => (Finset.mem_filter.mp hv).2)
  apply sum_const_card_bound _ _ (by positivity) _
    (fun v hv => P.cohort_weight z I T (Finset.mem_filter.mp hv).1 hH hJ hu)
  unfold candidateBound
  exact_mod_cast (show (P.rawTargets u z I T).card ≤ 33 * ((P.cofactors u.2).card * (P.support z).card ^ I.card) by simpa only [Nat.mul_assoc] using hcard)

theorem raw_cohort_good {u : Vertex} (z : P.Memory) {I : Finset ℕ} {i : ℕ} (hi : i ∈ I)
    (hI : I ⊆ P.Jp) (T : ℕ) (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (hYH : 4 * P.Y ≤ P.H)
    (hu : u ∈ P.states) (hs : 0 < P.s) (hp : 16 ≤ Real.exp (P.logScale i))
    (hg : ¬P.exceptional u.2 (rrel P.r u.1) I i T) :
    ∑ v ∈ P.rawTargets u z I T, P.rowMass u z v ≤
      ((P.support z).card + 33 * P.candidateBound u z I * Real.exp (-P.logScale i)) *
        (3 ^ P.k / (T : ℝ)) := by
  let S := P.rawTargets u z I T
  let A := S.filter (fun v => P.matchesLine u z v i)
  let B := S.filter (fun v => ¬P.matchesLine u z v i)
  have hsub : S ⊆ P.cohort u z I T := Finset.filter_subset _ _
  have hr (v) (hv : v ∈ S) := (Finset.mem_filter.mp hv).2
  have ha := P.raw_good_cohort_card hH hYH hu z hi hI T hs hp hg A
    ((Finset.filter_subset _ _).trans hsub) (fun v hv => hr v (Finset.mem_filter.mp hv).1)
    (fun _ hv => (Finset.mem_filter.mp hv).2)
  have hb := P.raw_cohort_card hu z I T hs B ((Finset.filter_subset _ _).trans hsub)
    (fun v hv => hr v (Finset.mem_filter.mp hv).1)
  have hb' : (B.card : ℝ) ≤ 33 * P.candidateBound u z I := by
    unfold candidateBound
    exact_mod_cast (by simpa only [Nat.mul_assoc] using hb)
  have h₁ := sum_const_card_bound A (P.rowMass u z) (by positivity : 0 ≤ 3 ^ P.k / (T : ℝ))
    (show (A.card : ℝ) ≤ (P.support z).card by exact_mod_cast ha)
    (fun _ hv => P.cohort_weight z I T (hsub (Finset.mem_filter.mp hv).1) hH hJ hu)
  have h₂ := sum_const_card_bound B (P.rowMass u z)
    (by positivity : 0 ≤ 3 ^ P.k / (T : ℝ) * Real.exp (-P.logScale i)) hb'
    (fun _ hv => P.cohort_off_weight z T (hsub (Finset.mem_filter.mp hv).1) hH hJ hu hi (Finset.mem_filter.mp hv).2)
  have hsum : (∑ v ∈ A, P.rowMass u z v) + (∑ v ∈ B, P.rowMass u z v) =
      ∑ v ∈ S, P.rowMass u z v := Finset.sum_filter_add_sum_filter_not _ _ _
  rw [← hsum]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem major_cohort_crude {u : Vertex} (z : P.Memory) (I : Finset ℕ) (T : ℕ) (hH : 4 ≤ P.H)
    (hu : u ∈ P.states) (sc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r) :
    ∑ v ∈ P.cohort u z I T, P.rowMass u z v ≤
      P.candidateBound u z I * (10 ^ 13 * (P.Y : ℝ) * (3 ^ P.k / (T : ℝ))) := by
  let S := P.cohort u z I T
  let C := P.candidateProducts u z I T
  let U := 10 ^ 13 * (P.Y : ℝ) * (3 ^ P.k / (T : ℝ))
  have hcard : (C.card : ℝ) ≤ P.candidateBound u z I := by
    dsimp only [C, candidateBound]
    exact_mod_cast P.candidateProducts_card u z I T
  refine (sum_by_fibers S C Prod.snd (P.rowMass u z) (fun _ => U) (fun _ hv => P.cohort_maps hu z I T hv) ?_).trans ?_
  · intro c _
    let F := S.filter (fun v => v.2 = c)
    have hf (v) (hv : v ∈ F) : v ∈ P.states ∧ v.2 = c ∧ P.allowed u v := by
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hv
      exact ⟨(Finset.mem_filter.mp h₁).1, h₂, (Finset.mem_filter.mp h₁).2.1⟩
    exact sum_const_card_bound F _ (by positivity) (P.major_fixed_count hu sc c F hf)
      (fun _ hv => P.cohort_weight z I T (Finset.mem_filter.mp hv).1 hH sc.card hu)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by unfold U; positivity)

theorem major_cohort_return {u : Vertex} (z : P.Memory) {I : Finset ℕ} {i : ℕ}
    (hi : i ∈ I) (hI : I ⊆ P.Jp) (T : ℕ) (hH : 4 ≤ P.H) (hu : u ∈ P.states)
    (sc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r) :
    ∑ v ∈ P.cohort u z I T, P.rowMass u z v ≤ P.candidateBound u z I *
      (10 ^ 13 * (2 * (P.Y : ℝ) * Real.exp (-P.logScale i) + (P.Y : ℝ) ^ ((4 : ℝ) / 5)) *
        (3 ^ P.k / (T : ℝ))) := by
  let S := P.cohort u z I T
  let C := P.candidateProducts u z I T
  let W := 3 ^ P.k / (T : ℝ)
  let e := Real.exp (-P.logScale i)
  let U := 10 ^ 13 * (2 * (P.Y : ℝ) * e + (P.Y : ℝ) ^ ((4 : ℝ) / 5)) * W
  have hcard : (C.card : ℝ) ≤ P.candidateBound u z I := by
    dsimp only [C, candidateBound]
    exact_mod_cast P.candidateProducts_card u z I T
  have hJ := sc.card
  refine (sum_by_fibers S C Prod.snd (P.rowMass u z) (fun _ => U) (fun _ hv => P.cohort_maps hu z I T hv) ?_).trans ?_
  · intro c _
    let F := S.filter (fun v => v.2 = c)
    let A := F.filter (fun v => P.matchesLine u z v i)
    let B := F.filter (fun v => ¬P.matchesLine u z v i)
    have hf (v) (hv : v ∈ F) : v ∈ P.states ∧ v.2 = c ∧ P.allowed u v := by
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hv
      exact ⟨(Finset.mem_filter.mp h₁).1, h₂, (Finset.mem_filter.mp h₁).2.1⟩
    have ha := P.major_fixed_return_count hu sc z i (hI hi) c A (fun v hv => by
      obtain ⟨hm, he⟩ := Finset.mem_filter.mp hv
      exact ⟨(hf v hm).1, (hf v hm).2.1, (hf v hm).2.2, he⟩) hH
    have hb := P.major_fixed_count hu sc c B (fun v hv => hf v (Finset.mem_filter.mp hv).1)
    have h₁ := sum_const_card_bound A _ (by unfold W; positivity : 0 ≤ W) ha
      (fun v hv => P.cohort_weight z I T (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1 hH hJ hu)
    have h₂ := sum_const_card_bound B _ (by unfold W e; positivity : 0 ≤ W * e) hb
      (fun v hv => P.cohort_off_weight z T (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1 hH hJ hu hi (Finset.mem_filter.mp hv).2)
    have hsum : (∑ v ∈ A, P.rowMass u z v) + (∑ v ∈ B, P.rowMass u z v) =
        ∑ v ∈ F, P.rowMass u z v := Finset.sum_filter_add_sum_filter_not _ _ _
    change (∑ v ∈ F, P.rowMass u z v) ≤ U
    rw [← hsum]
    exact (add_le_add h₁ h₂).trans_eq (by unfold U e; ring)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by unfold U W e; positivity)

end MomentParams

end

end KcThm26.CM

namespace KcThm26.CM

noncomputable section


end

end KcThm26.CM

namespace KcThm26.CM

noncomputable section

open ChowlaRUON ChowlaRMC Classical


end

end KcThm26.CM


namespace KcThm26.CM

noncomputable section

open ChowlaRUON ChowlaRMC Classical

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def prefactor (u v : Vertex) : ℝ :=
  let d := u.2.gcd v.2
  1 / (((P.Jn + 1 : ℝ) ^ P.k) * VV P.lam P.H P.Jp) * ((P.D : ℝ) / d) *
    P.η ((v.2 / d : ℕ) / (P.Y : ℝ)) * P.η ((u.2 / d : ℕ) / (P.Y : ℝ))

def frequency (u v : Vertex) : ℤ := -det u.1 v.1 / ((u.2.gcd v.2 : ℕ) : ℤ)

def kernelMatrix (K : ℤ → ℕ → ℕ → ℂ) (m : ℕ) (x y : P.Space) : ℂ :=
  let u := x.1.val
  let v := y.1.val
  let d := u.2.gcd v.2
  if (P.support x.2).card ≤ m ∧ (P.support y.2).card ≤ m ∧ P.allowed u v then
    (P.prefactor u v : ℂ) * K (frequency u v) (v.2 / d) (u.2 / d) *
      (P.lineTransition u x.2 v y.2 : ℂ)
  else 0

theorem matrix_as_kernel (m : ℕ) (x y : P.Space) :
    P.matrix m x y = P.kernelMatrix (Hrel P.ψ P.level P.Y) m x y := by
  by_cases h : (P.support x.2).card ≤ m <;> by_cases h' : (P.support y.2).card ≤ m <;>
    by_cases ha : P.allowed x.1.val y.1.val <;>
    simp [matrix, restricted, transfer, projectedEdge, kernelMatrix, edge, prefactor, frequency, h, h', ha]

theorem matrix_as_split (m : ℕ) (x y : P.Space) :
    P.matrix m x y = P.kernelMatrix (rawKernel P.ψ P.Y) m x y -
      P.kernelMatrix (majorKernel P.ψ P.level P.Y) m x y := by
  rw [P.matrix_as_kernel]
  by_cases h : (P.support x.2).card ≤ m ∧ (P.support y.2).card ≤ m ∧ P.allowed x.1.val y.1.val <;>
    simp [kernelMatrix, h, kernel_split, mul_sub, sub_mul]

theorem weight_transition (x y : P.Space) :
    P.weight x * P.lineTransition x.1.val x.2 y.1.val y.2 =
      P.weight y * P.lineTransition y.1.val y.2 x.1.val x.2 := by
  unfold weight lineTransition
  simp only [mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg (P.κ * ·) (Finset.prod_congr rfl fun q _ => line_balance _ _ _ _)

theorem kernel_balance {K : ℤ → ℕ → ℕ → ℂ} (hK : ∀ u a b, K (-u) b a = star (K u a b))
    (m : ℕ) (x y : P.Space) :
    P.weight x * ‖P.kernelMatrix K m x y‖ = P.weight y * ‖P.kernelMatrix K m y x‖ := by
  have hs : P.allowed y.1.val x.1.val ↔ P.allowed x.1.val y.1.val := ⟨P.allowed_symm, P.allowed_symm⟩
  by_cases ha : P.allowed x.1.val y.1.val
  · have ht : frequency y.1.val x.1.val = -frequency x.1.val y.1.val := by
      unfold frequency
      rw [Nat.gcd_comm y.1.val.2 x.1.val.2, show det y.1.val.1 x.1.val.1 = -det x.1.val.1 y.1.val.1 by unfold det; ring,
        neg_neg, change_sign_div ha.2.2.2.2, neg_neg]
    have he : P.prefactor y.1.val x.1.val = P.prefactor x.1.val y.1.val := by
      unfold prefactor
      rw [Nat.gcd_comm y.1.val.2 x.1.val.2]
      ring
    have hflow := congrArg abs (P.weight_transition x y)
    rw [abs_mul, abs_mul, abs_of_nonneg (P.weight_nonneg x), abs_of_nonneg (P.weight_nonneg y)] at hflow
    by_cases hx : (P.support x.2).card ≤ m <;> by_cases hy : (P.support y.2).card ≤ m
    all_goals simp [kernelMatrix, hs.mpr ha, ha, hx, hy, he, ht, Nat.gcd_comm y.1.val.2 x.1.val.2, hK]
    linear_combination |P.prefactor x.1.val y.1.val| *
      ‖K (frequency x.1.val y.1.val) (y.1.val.2 / x.1.val.2.gcd y.1.val.2) (x.1.val.2 / x.1.val.2.gcd y.1.val.2)‖ * hflow
  · simp [kernelMatrix, ha, hs.not.mpr ha]

theorem raw_hit_iff {u v : Vertex} (ha : P.allowed u v) (hD : 1 ≤ P.D) :
    frequency u v = ((u.2 / u.2.gcd v.2 : ℕ) : ℤ) - (v.2 / u.2.gcd v.2 : ℕ) ↔
      det u.1 v.1 = (v.2 : ℤ) - u.2 := by
  let d := u.2.gcd v.2
  have hd : 0 < d := lt_of_lt_of_le hD ha.2.2.1
  have hz : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdiv : frequency u v * (d : ℤ) = -det u.1 v.1 := Int.ediv_mul_cancel (dvd_neg.mpr ha.2.2.2.2)
  have h₁ : ((u.2 / d : ℕ) : ℤ) * (d : ℤ) = u.2 := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left u.2 v.2)
  have h₂ : ((v.2 / d : ℕ) : ℤ) * (d : ℤ) = v.2 := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right u.2 v.2)
  change frequency u v = ((u.2 / d : ℕ) : ℤ) - (v.2 / d : ℕ) ↔ _
  rw [← mul_left_inj' hz, sub_mul, hdiv, h₁, h₂]
  omega

end MomentParams

end

end KcThm26.CM

namespace KcThm26.CM

noncomputable section

open Classical

end

end KcThm26.CM

namespace KcThm26.CM

noncomputable section

open ChowlaRUON ChowlaRMC Classical

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

abbrev Block := ℕ × Finset Point × P.Memory

def blockIndex (d : ℕ) (x : P.Space) : P.Block := (d, P.residueClass d x.1.val.1, x.2)

def slots (m : ℕ) (x : P.Space) : Finset P.Block :=
  if (P.support x.2).card ≤ m ∧ P.coherent x.1.val x.2 then
    (P.cofactors x.1.val.2).image (fun d => P.blockIndex d x)
  else ∅

theorem mem_slot {m : ℕ} {x : P.Space} {j : P.Block} :
    j ∈ P.slots m x ↔ (P.support x.2).card ≤ m ∧ P.coherent x.1.val x.2 ∧
      j.1 ∈ P.cofactors x.1.val.2 ∧ P.residueClass j.1 x.1.val.1 = j.2.1 ∧ x.2 = j.2.2 := by
  obtain ⟨d, G, z⟩ := j
  by_cases h : (P.support x.2).card ≤ m ∧ P.coherent x.1.val x.2
  · rw [slots, ite_eq_left h, Finset.mem_image]
    constructor
    · rintro ⟨d', hd, he⟩
      obtain ⟨rfl, h'⟩ := Prod.mk.inj he
      exact ⟨h.1, h.2, hd, (Prod.mk.inj h').1, (Prod.mk.inj h').2⟩
    · rintro ⟨_, _, hd, he, hz⟩
      exact ⟨d, hd, Prod.ext rfl (Prod.ext he hz)⟩
  · simp [slots, h]
    tauto

theorem block_degree (m : ℕ) (x : P.Space) (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) :
    (P.slots m x).card ≤ (P.Jn + 1) ^ P.k := by
  unfold slots
  split
  · exact Finset.card_image_le.trans (P.cofactors_card hH hJ x.1.property)
  · simp

def blockCoords (d : ℕ) (x : P.Space) : Point × ℕ := (x.1.val.1, x.1.val.2 / d)

def blockKernel (j : P.Block) (x y : P.Space) : ℂ :=
  (((P.D : ℝ) / j.1 : ℝ) : ℂ) *
    unlinkKernel P.lam P.A P.H P.Jp P.Y j.1 P.η P.ψ (P.blockCoords j.1 x) (P.blockCoords j.1 y)

theorem in_block_facts {m : ℕ} {x : P.Space} {j : P.Block} (h : j ∈ P.slots m x)
    (hH : 4 ≤ P.H) :
    let d := j.1
    let c := x.1.val.2
    let b := c / d
    d ∣ c ∧ b ∈ P.divisors c ∧ b ∈ Ad P.lam P.H P.Jp P.Y d ∧ IsProdCard P.lam P.H P.Jp (P.Jn) d ∧
      P.D ≤ d ∧ d < 2 * P.D ∧ P.residueClass d x.1.val.1 = j.2.1 ∧ x.2 = j.2.2 := by
  let d := j.1
  let c := x.1.val.2
  have hj := (P.mem_slot (m := m) (x := x) (j := j)).mp h
  obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hj.2.2.1
  have h₁ := Finset.mem_filter.mp hb
  have hdiv : b ∣ c := (Nat.mem_divisors.mp h₁.1).1
  have hn := (P.state_props x.1.property).2.1
  change c / b = d at he
  have hh : c / d = b := by rw [← he]; exact Nat.div_div_self hdiv hn
  have hp := prodcard_quotient hH (Finset.mem_filter.mp (P.state_props x.1.property).2.2.2.1).2
    (Finset.mem_filter.mp h₁.2.1).2 hdiv
  change IsProdCard P.lam P.H P.Jp (P.Jn) (c / b) ∧ Nat.Coprime b (c / b) at hp
  rw [he] at hp
  change d ∣ c ∧ c / d ∈ P.divisors c ∧ c / d ∈ Ad P.lam P.H P.Jp P.Y d ∧ _
  rw [hh]
  exact ⟨by rw [← he]; exact Nat.div_dvd_of_dvd hdiv, hb, Finset.mem_filter.mpr ⟨h₁.2.1, hp.2⟩, hp.1,
    h₁.2.2.1.trans_eq he, he.symm.trans_lt h₁.2.2.2, hj.2.2.2⟩

theorem norm_real_factor {ι : Type*} (S : Finset ι) {K : ι → ι → ℂ} {B c : ℝ}
    (h : OpBound S K B) (hc : |c| ≤ 1) :
    OpBound S (fun u v => (c : ℂ) * K u v) B := by
  intro x y
  have he : ∑ u ∈ S, ∑ v ∈ S, star (x u) * y v * ((c : ℂ) * K u v) =
      (c : ℂ) * ∑ u ∈ S, ∑ v ∈ S, star (x u) * y v * K u v := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans ((one_mul _).le.trans (h x y))

set_option maxHeartbeats 1800000 in
theorem assembled_block_bound (m : ℕ) (hH : 4 ≤ P.H) (hD : 1 ≤ P.D) {B : ℝ} (_hB : 0 ≤ B)
    (h : ∀ d, IsProdCard P.lam P.H P.Jp (P.Jn) d → P.D ≤ d → d < 2 * P.D →
      ∀ v : Point, Int.gcd v.1 v.2 = 1 →
        OpBound (Wgood P.H P.M P.N₀ P.Y P.D d P.s P.t P.r v ×ˢ Ad P.lam P.H P.Jp P.Y d)
          (unlinkKernel P.lam P.A P.H P.Jp P.Y d P.η P.ψ) B) (j : P.Block) :
    OpBound (blockSet (P.slots m) j) (P.blockKernel j) B := by
  let S := blockSet (P.slots m) j
  obtain he | ⟨x₀, hx₀⟩ := S.eq_empty_or_nonempty
  · exact OpBound.of_empty he _ B
  let : Nonempty P.Space := ⟨x₀⟩
  let d := j.1
  let v := x₀.1.val.1
  have h₀ := P.in_block_facts (m := m) (x := x₀) (j := j) ((mem_blockSet (P.slots m) j x₀).mp hx₀) hH
  have hpos : 0 < (d : ℝ) := by exact_mod_cast (hD.trans h₀.2.2.2.2.1 : 1 ≤ d)
  have hD' : (P.D : ℝ) ≤ d := by exact_mod_cast h₀.2.2.2.2.1
  have hdsize : |(P.D : ℝ) / d| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one hpos]
    exact hD'
  apply norm_real_factor S _ hdsize
  let K := unlinkKernel P.lam P.A P.H P.Jp P.Y d P.η P.ψ
  have hi : Set.InjOn (P.blockCoords d) (S : Set P.Space) := by
    intro x hx y hy he
    have hx' := P.in_block_facts (m := m) (x := x) (j := j) ((mem_blockSet (P.slots m) j x).mp hx) hH
    have hy' := P.in_block_facts (m := m) (x := y) (j := j) ((mem_blockSet (P.slots m) j y).mp hy) hH
    have ht : x.1.val.2 = y.1.val.2 := by
      calc x.1.val.2 = x.1.val.2 / d * d := (Nat.div_mul_cancel hx'.1).symm
        _ = y.1.val.2 / d * d := congrArg (· * d) (congrArg Prod.snd he)
        _ = y.1.val.2 := Nat.div_mul_cancel hy'.1
    have hw : x.1.val.1 = y.1.val.1 := congrArg (a₁ := P.blockCoords d x) (a₂ := P.blockCoords d y) Prod.fst he
    exact Prod.ext (Subtype.ext (Prod.ext hw ht))
      (hx'.2.2.2.2.2.2.2.trans hy'.2.2.2.2.2.2.2.symm)
  apply LATOP_opBound_of_injOn S (P.blockCoords d) hi _ K (fun _ _ _ _ => rfl) B
  apply op_subset (h d h₀.2.2.2.1 h₀.2.2.2.2.1 h₀.2.2.2.2.2.1 v (P.state_props x₀.1.property).1)
  intro w hw
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
  have hh := P.in_block_facts (m := m) (x := x) (j := j) ((mem_blockSet (P.slots m) j x).mp hx) hH
  have hclasses := hh.2.2.2.2.2.2.1.trans h₀.2.2.2.2.2.2.1.symm
  have hdet := (P.residueClass_eq (P.state_props x.1.property).2.2.1
    (P.state_props x₀.1.property).2.2.1).mp hclasses
  have he : x.1.val.2 / (x.1.val.2 / d) = d := Nat.div_div_self hh.1 (P.state_props x.1.property).2.1
  exact Finset.mem_product.mpr ⟨by
    have hw := P.state_good_block x.1.property hh.2.1 (v := v) (by rw [he]; exact hdet)
    rwa [he] at hw, hh.2.2.1⟩

end MomentParams

end

end KcThm26.CM

end

-- From Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Contr.P3.
section

/-! Block B-Min-A, part 3: forked from ChowlaRelativeMomentContraction. -/

namespace KcThm26.CM

noncomputable section

open ChowlaRUON ChowlaRMC Classical

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

set_option maxHeartbeats 1800000 in
theorem block_edge {m : ℕ} {x y : P.Space} {j : P.Block} (hH : 4 ≤ P.H)
    (hx : j ∈ P.slots m x) (hy : j ∈ P.slots m y)
    (hcop : Nat.Coprime (x.1.val.2 / j.1) (y.1.val.2 / j.1)) :
    P.allowed x.1.val y.1.val ∧ j = P.blockIndex (divisor x.1.val y.1.val) x := by
  have hx' := P.in_block_facts (m := m) (x := x) (j := j) hx hH
  have hy' := P.in_block_facts (m := m) (x := y) (j := j) hy hH
  have hd : divisor x.1.val y.1.val = j.1 := by
    unfold divisor
    calc x.1.val.2.gcd y.1.val.2 =
            (x.1.val.2 / j.1 * j.1).gcd (y.1.val.2 / j.1 * j.1) := by
              rw [Nat.div_mul_cancel hx'.1, Nat.div_mul_cancel hy'.1]
      _ = j.1 := by rw [Nat.gcd_mul_right, hcop.gcd_eq_one]; simp
  have hf := (P.mem_slot (m := m) (x := x) (j := j)).mp hx
  have hg := (P.mem_slot (m := m) (x := y) (j := j)).mp hy
  have hdet := (P.residueClass_eq (P.state_props x.1.property).2.2.1 (P.state_props y.1.property).2.2.1).mp
    (hf.2.2.2.1.trans hg.2.2.2.1.symm)
  refine ⟨?_, ?_⟩
  · change x.1.val.2 / divisor x.1.val y.1.val ∈ P.active ∧ _ / divisor x.1.val y.1.val ∈ P.active ∧ _
    have he := hd
    change x.1.val.2.gcd y.1.val.2 = j.1 at he
    simp only [hd, he]
    exact ⟨(Finset.mem_filter.mp hx'.2.2.1).1, (Finset.mem_filter.mp hy'.2.2.1).1,
      hx'.2.2.2.2.1, hx'.2.2.2.2.2.1, hdet⟩
  · rw [hd]
    exact Prod.ext rfl (Prod.ext hf.2.2.2.1.symm hf.2.2.2.2.symm)

set_option maxHeartbeats 1800000 in
theorem common_slot {m : ℕ} {x y : P.Space} (hxy : x.2 = y.2) (hx : (P.support x.2).card ≤ m)
    (hx' : P.coherent x.1.val x.2) (hy' : P.coherent y.1.val y.2) (ha : P.allowed x.1.val y.1.val) :
    let j := P.blockIndex (divisor x.1.val y.1.val) x
    j ∈ P.slots m x ∧ j ∈ P.slots m y := by
  let d := divisor x.1.val y.1.val
  have hc := P.admissible_divisor x.1.property ha
  have hc' := P.admissible_divisor y.1.property (P.allowed_symm ha)
  have hh := (P.residueClass_eq (P.state_props x.1.property).2.2.1
    (P.state_props y.1.property).2.2.1).mpr ha.2.2.2.2
  exact ⟨(P.mem_slot (m := m) (x := x) (j := P.blockIndex d x)).mpr ⟨hx, hx', hc.2, rfl, rfl⟩,
    (P.mem_slot (m := m) (x := y) (j := P.blockIndex d x)).mpr ⟨hxy ▸ hx, hy', by change d ∈ P.cofactors y.1.val.2; simpa [d, divisor, Nat.gcd_comm] using hc'.2, hh.symm, hxy.symm⟩⟩

set_option maxHeartbeats 1800000 in
theorem slot_entry {m : ℕ} {x y : P.Space} (hH : 4 ≤ P.H) (hV : 0 < VV P.lam P.H P.Jp)
    (ha : P.allowed x.1.val y.1.val) (hxy : x.2 = y.2) (hx : (P.support x.2).card ≤ m)
    (hx' : P.coherent x.1.val x.2) (hy' : P.coherent y.1.val y.2) :
    let d := divisor x.1.val y.1.val
    let j := P.blockIndex d x
    (((P.Jn + 1) ^ P.k : ℕ) : ℂ) * (P.weight x : ℂ) * P.matrix m x y =
      (Real.sqrt (P.weight x) : ℂ) * (Real.sqrt (P.weight y) : ℂ) * P.blockKernel j x y := by
  let d := divisor x.1.val y.1.val
  dsimp only
  let a := incoming x.1.val y.1.val
  let b := departing x.1.val y.1.val
  let V := VV P.lam P.H P.Jp
  let S := P.κ * P.memoryMass x.2 * primeMass d
  have hm (z : P.Memory) : 0 ≤ P.memoryMass z := by
    exact Finset.prod_nonneg (fun q _ => by split <;> first | exact zero_le_one | exact atom_nonneg)
  have hS : 0 ≤ S := by
    unfold S
    apply mul_nonneg _ (primeMass_pos _).le
    exact mul_nonneg (by unfold κ; positivity) (hm _)
  have hcommon := P.common_slot hxy hx hx' hy' ha
  have hinx := P.in_block_facts (m := m) (x := x) (j := P.blockIndex d x) hcommon.1 hH
  have hiny := P.in_block_facts (m := m) (x := y) (j := P.blockIndex d x) hcommon.2 hH
  have hab := P.allowed_arithmetic hH x.1.property y.1.property ha
  have hbd : Nat.Coprime b d := (Finset.mem_filter.mp hinx.2.2.1).2
  have had : Nat.Coprime a d := (Finset.mem_filter.mp hiny.2.2.1).2
  have hba : Nat.Coprime b a := Nat.coprime_div_gcd_div_gcd
    (Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (P.state_props x.1.property).2.1))
  have hwx : P.weight x = S * primeMass b := by
    rw [show P.weight x = P.κ * P.memoryMass x.2 * primeMass x.1.val.2 from P.coherent_weight _ _ hx',
      hab.2.2.2.2, primeMass_mul hbd]
    unfold S
    ring
  have hwy : P.weight y = S * primeMass a := by
    rw [show P.weight y = P.κ * P.memoryMass y.2 * primeMass y.1.val.2 from P.coherent_weight _ _ hy',
      ← hxy, hab.2.2.2.1, primeMass_mul had]
    unfold S
    ring
  have hh := symmetrize_mass hS (primeMass_pos a).le (primeMass_pos b).le hV.le
  rw [← hwx, ← hwy, ← mwt_eq_primeMass, ← mwt_eq_primeMass] at hh
  have hl : P.lineTransition x.1.val x.2 y.1.val y.2 = primeMass a := by
    rw [← hxy]
    exact P.diagonal_transition hH x.1.property y.1.property ha hx' (hxy ▸ hy')
  let N : ℝ := ((P.Jn : ℝ) + 1) ^ P.k
  have hN : N ≠ 0 := by unfold N; positivity
  have hN' : (((P.Jn + 1) ^ P.k : ℕ) : ℂ) = (N : ℂ) := by unfold N; push_cast; rfl
  have he : P.matrix m x y = P.edge x.1.val y.1.val * (primeMass a : ℂ) := by
    simp only [matrix, restricted, hx, hxy ▸ hx, and_self, ite_true, transfer, projectedEdge, ha, hl]
  have hc : Real.sqrt (P.weight x) * Real.sqrt (P.weight y) *
      Real.sqrt (mwt P.lam P.H P.Jp a * mwt P.lam P.H P.Jp b) = P.weight x * primeMass a / V := by
    simpa only [← hwx] using hh
  let G : ℂ := (((P.D : ℝ) / d : ℝ) : ℂ) * (P.η (a / (P.Y : ℝ)) : ℂ) * (P.η (b / (P.Y : ℝ)) : ℂ) *
    Hrel P.ψ P.level P.Y ((-det x.1.val.1 y.1.val.1) / (d : ℤ)) a b
  have hNc : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN
  have hs := congrArg (fun t : ℝ => (t : ℂ)) hc
  simp only [Complex.ofReal_mul, Complex.ofReal_div] at hs
  have hedge : P.edge x.1.val y.1.val = 1 / ((N : ℂ) * (V : ℂ)) * G := by
    dsimp only [edge, G, N, V, d, a, b, divisor, incoming, departing]
    push_cast
    ring
  have hblock : P.blockKernel (P.blockIndex d x) x y =
      (Real.sqrt (mwt P.lam P.H P.Jp a * mwt P.lam P.H P.Jp b) : ℂ) * G := by
    dsimp only [blockKernel, unlinkKernel, blockIndex, blockCoords]
    have hba' : Nat.Coprime (x.1.val.2 / d) (y.1.val.2 / d) := hba
    rw [ite_eq_left hba']
    dsimp only [G, a, b, d, divisor, incoming, departing, level]
    push_cast
    ring
  rw [he, hN', hedge]
  change _ = _ * P.blockKernel (P.blockIndex d x) x y
  rw [hblock]
  calc _ = ((P.weight x : ℂ) * (primeMass a : ℂ) / (V : ℂ)) * G := by
         simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
         linear_combination (P.weight x : ℂ) * (primeMass a : ℂ) * (V : ℂ)⁻¹ * G * mul_inv_cancel₀ hNc
    _ = _ := by rw [← hs]; ring

end MomentParams

end

end KcThm26.CM

namespace KcThm26.CM

noncomputable section

open ChowlaRUON ChowlaRMC Classical


namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def diagMatrix (m : ℕ) (x y : P.Space) := if x.2 = y.2 then P.matrix m x y else 0

set_option maxHeartbeats 1800000 in
theorem cover_entry (m : ℕ) (x y : P.Space) (hH : 4 ≤ P.H) (hV : 0 < VV P.lam P.H P.Jp) :
    (((P.Jn + 1) ^ P.k : ℕ) : ℂ) * (P.weight x : ℂ) * P.diagMatrix m x y =
      ∑ j ∈ allBlocks (P.slots m), coveredValue P.weight (P.slots m) P.blockKernel j x y := by
  unfold coveredValue
  let d := divisor x.1.val y.1.val
  let j₀ := P.blockIndex d x
  have hh : Nat.Coprime (x.1.val.2 / d) (y.1.val.2 / d) := Nat.coprime_div_gcd_div_gcd
    (Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (P.state_props x.1.property).2.1))
  rw [Finset.sum_eq_single j₀]
  · by_cases hboth : j₀ ∈ P.slots m x ∧ j₀ ∈ P.slots m y
    · obtain ⟨hx, hy⟩ := hboth
      have hx' := (P.mem_slot (m := m) (x := x) (j := j₀)).mp hx
      have hy' := (P.mem_slot (m := m) (x := y) (j := j₀)).mp hy
      have hxy : x.2 = y.2 := hx'.2.2.2.2.trans hy'.2.2.2.2.symm
      have hA := (P.block_edge (m := m) (x := x) (y := y) (j := j₀) hH hx hy hh).1
      rw [ite_eq_left (And.intro hx hy), diagMatrix, ite_eq_left hxy]
      exact P.slot_entry hH hV hA hxy hx'.1 hx'.2.1 hy'.2.1
    · rw [ite_eq_right hboth]
      suffices P.diagMatrix m x y = 0 by rw [this, mul_zero]
      by_cases hxy : x.2 = y.2
      · rw [diagMatrix, ite_eq_left hxy]
        by_cases ha : P.allowed x.1.val y.1.val
        · by_cases hx : (P.support x.2).card ≤ m
          · have hinc : ¬P.coherent x.1.val x.2 ∨ ¬P.coherent y.1.val x.2 := by
              by_contra! hg
              exact hboth (P.common_slot hxy hx hg.1 (hxy ▸ hg.2) ha)
            have hz := P.diagonal_incoherent hinc
            have ht : P.lineTransition x.1.val x.2 y.1.val y.2 = 0 := by rwa [← hxy]
            simp [matrix, restricted, transfer, ht]
          · simp [matrix, restricted, hx]
        · simp [matrix, restricted, transfer, projectedEdge, ha]
      · simp [diagMatrix, hxy]
  · intro j _ hne
    by_cases hboth : j ∈ P.slots m x ∧ j ∈ P.slots m y
    · rw [ite_eq_left hboth]
      have hc : ¬Nat.Coprime (x.1.val.2 / j.1) (y.1.val.2 / j.1) :=
        fun h => hne (P.block_edge (m := m) (x := x) (y := y) (j := j) hH hboth.1 hboth.2 h).2
      simp [blockKernel, blockCoords, unlinkKernel, hc]
    · exact ite_eq_right hboth
  · intro hmiss
    exact ite_eq_right (fun h => hmiss (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, h.1⟩))

set_option maxHeartbeats 1800000 in
theorem global_unlinked_bound (m : ℕ) (hH : 4 ≤ P.H) (hD : 1 ≤ P.D) (hJ : P.Jp.card = P.k)
    (hV : 0 < VV P.lam P.H P.Jp) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ d, IsProdCard P.lam P.H P.Jp (P.Jn) d → P.D ≤ d → d < 2 * P.D →
      ∀ v : Point, Int.gcd v.1 v.2 = 1 →
        OpBound (Wgood P.H P.M P.N₀ P.Y P.D d P.s P.t P.r v ×ˢ Ad P.lam P.H P.Jp P.Y d)
          (unlinkKernel P.lam P.A P.H P.Jp P.Y d P.η P.ψ) B) :
    weightedBound P.weight (P.diagMatrix m) B := by
  exact cover_by_values (ι := P.Space) (β := P.Block) (N := (P.Jn + 1) ^ P.k)
    P.weight P.weight_nonneg (P.slots m) (P.diagMatrix m) P.blockKernel
    (pow_pos (Nat.succ_pos _) _) hB (fun x => P.block_degree m x hH hJ)
    (P.assembled_block_bound m hH hD hB h) (fun x y => P.cover_entry m x y hH hV)

end MomentParams

end

end KcThm26.CM

namespace KcThm26.CM

noncomputable section

open ChowlaRUON ChowlaRMC Classical

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def slotNumber := (P.Jn + 1) ^ P.k

def scalarFactor := 1 / ((P.slotNumber : ℝ) * VV P.lam P.H P.Jp)

def physicalRow (K : ℤ → ℕ → ℕ → ℂ) (u : Vertex) (z : P.Memory) (v : Vertex) : ℝ :=
  ‖K (frequency u v) (incoming u v) (departing u v)‖ * P.rowMass u z v

theorem factor_nonneg (hV : 0 < VV P.lam P.H P.Jp) : 0 ≤ P.scalarFactor := by unfold scalarFactor; positivity

theorem prefactor_norm {u v : Vertex} (ha : P.allowed u v) (hD : 1 ≤ P.D)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hV : 0 < VV P.lam P.H P.Jp) :
    ‖(P.prefactor u v : ℂ)‖ ≤ P.scalarFactor := by
  let d := u.2.gcd v.2
  have hn : 0 < (d : ℝ) := by exact_mod_cast hD.trans ha.2.2.1
  have hratio : (P.D : ℝ) / d ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast ha.2.2.1)
  have he : P.prefactor u v = P.scalarFactor * (P.D / (d : ℝ)) *
      P.η (incoming u v / (P.Y : ℝ)) * P.η (departing u v / (P.Y : ℝ)) := by
    simp only [prefactor, scalarFactor, slotNumber, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
    rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (P.factor_nonneg hV) (by positivity)) (hη _).1) (hη _).1)]
  calc _ ≤ P.scalarFactor * 1 * 1 * 1 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hratio (P.factor_nonneg hV)) (hη _).2
            (hη _).1 (by simpa using P.factor_nonneg hV)) (hη _).2 (hη _).1 (by simpa using P.factor_nonneg hV)
    _ = _ := by ring

set_option maxHeartbeats 1800000 in
theorem row_compression (K : ℤ → ℕ → ℕ → ℂ) (m : ℕ) (x : P.Space) (Q : Vertex → Prop)
    (hD : 1 ≤ P.D) (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hV : 0 < VV P.lam P.H P.Jp) :
    (∑ y, if Q y.1.val then ‖P.kernelMatrix K m x y‖ else 0) ≤
      P.scalarFactor * ∑ v ∈ P.states.filter (fun v => P.allowed x.1.val v ∧ Q v),
        P.physicalRow K x.1.val x.2 v := by
  rw [Fintype.sum_prod_type, Finset.sum_filter]
  rw [← Finset.sum_coe_sort P.states (fun v => if P.allowed x.1.val v ∧ Q v then P.physicalRow K x.1.val x.2 v else 0), Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases ha : P.allowed x.1.val v.val <;> by_cases hq : Q v.val
  · rw [ite_eq_left ⟨ha, hq⟩, physicalRow, rowMass, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [ite_eq_left hq]
    by_cases hm : (P.support x.2).card ≤ m ∧ (P.support t).card ≤ m
    · have hp := P.prefactor_norm ha hD hη hV
      rw [Complex.norm_real, Real.norm_eq_abs] at hp
      simp only [kernelMatrix, hm.1, hm.2, ha, and_self, ite_true, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp
        (norm_nonneg (K (frequency x.1.val v.val) (incoming x.1.val v.val) (departing x.1.val v.val))))
        (abs_nonneg (P.lineTransition x.1.val x.2 v.val t))
    · have hn : ¬((P.support x.2).card ≤ m ∧ (P.support t).card ≤ m ∧ P.allowed x.1.val v.val) :=
        fun h => hm ⟨h.1, h.2.1⟩
      rw [kernelMatrix, ite_eq_right hn, norm_zero]
      exact mul_nonneg (mul_nonneg (P.factor_nonneg hV) (norm_nonneg _)) (abs_nonneg _)
  · simp [hq]
  · simp [kernelMatrix, ha]
  · simp [hq]

theorem physical_partition (u : Vertex) (z : P.Memory) (q : Finset ℕ → Prop) (f : Vertex → ℝ)
    (hYH : 4 * P.Y ≤ P.H) :
    ∑ v ∈ P.states.filter (fun v => P.allowed u v ∧ q (P.returnIndices u z v)), f v =
      ∑ I ∈ P.Jp.powerset.filter q, ∑ T ∈ P.productsOn (P.Jp \ I),
        ∑ v ∈ P.cohort u z I T, f v := by
  let S := P.states.filter (fun v => P.allowed u v ∧ q (P.returnIndices u z v))
  have hm (v) (hv : v ∈ S) : P.returnIndices u z v ∈ P.Jp.powerset.filter q :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), (Finset.mem_filter.mp hv).2.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm f]
  refine Finset.sum_congr rfl fun I hI => ?_
  let S' := S.filter (fun v => P.returnIndices u z v = I)
  have hm' (v) (hv : v ∈ S') : P.partProd u v (P.Jp \ I) ∈ P.productsOn (P.Jp \ I) :=
    P.part_mem (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.1 hYH Finset.sdiff_subset
  rw [← Finset.sum_fiberwise_of_maps_to hm' f]
  refine Finset.sum_congr rfl fun T _ => ?_
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext v
  simp only [S', S, cohort, Finset.mem_filter]
  constructor
  · rintro ⟨⟨⟨hv, ha, _⟩, hi⟩, ht⟩
    exact ⟨hv, ha, hi, ht⟩
  · rintro ⟨hv, ha, hi, ht⟩
    exact ⟨⟨⟨hv, ha, hi ▸ (Finset.mem_filter.mp hI).2⟩, hi⟩, ht⟩

theorem physical_raw_le {u : Vertex} (z : P.Memory) (I : Finset ℕ) (T : ℕ)
    (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1) (hD : 1 ≤ P.D) :
    ∑ v ∈ P.cohort u z I T, P.physicalRow (rawKernel P.ψ P.Y) u z v ≤
      ∑ v ∈ P.rawTargets u z I T, P.rowMass u z v := by
  rw [rawTargets, Finset.sum_filter]
  refine Finset.sum_le_sum fun v hv => ?_
  have ha := (Finset.mem_filter.mp hv).2.1
  have he : frequency u v = (departing u v : ℤ) - incoming u v ↔ rawDet u v := P.raw_hit_iff ha hD
  have hmass : 0 ≤ P.rowMass u z v := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  change ‖rawKernel P.ψ P.Y _ _ _‖ * _ ≤ _
  by_cases h : rawDet u v
  · rw [ite_eq_left h, rawKernel, ite_eq_left (he.mpr h), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hψ _).1]
    exact (mul_le_mul_of_nonneg_right (hψ _).2 hmass).trans_eq (one_mul _)
  · rw [ite_eq_right h, rawKernel, ite_eq_right (he.not.mpr h), norm_zero, zero_mul]

theorem physical_major_le {u : Vertex} (z : P.Memory) (I : Finset ℕ) (T : ℕ)
    (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1) (hY : 1 ≤ P.Y) (hP : 1 ≤ P.level) :
    ∑ v ∈ P.cohort u z I T, P.physicalRow (majorKernel P.ψ P.level P.Y) u z v ≤
      (16 * P.level ^ 3 / P.Y) * ∑ v ∈ P.cohort u z I T, P.rowMass u z v := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (major_kernel_bound hψ hP hY _ _ _)
    (Finset.sum_nonneg (fun _ _ => abs_nonneg _))

end MomentParams

end

end KcThm26.CM

namespace KcThm26.CM

noncomputable section

open ChowlaRUON ChowlaRMC Classical

namespace MomentParams

variable (P : MomentParams)

def firstScale : ℝ := if h : P.Jp.Nonempty then P.Jp.inf' h P.logScale else 0

theorem firstScale_le {i : ℕ} (hi : i ∈ P.Jp) : P.firstScale ≤ P.logScale i := by
  have h : P.Jp.Nonempty := ⟨i, hi⟩
  rw [firstScale, dif_pos h]
  exact Finset.inf'_le _ hi

theorem subinterval_mass (I : Finset ℕ) (hI : I ⊆ P.Jp) (hJ : P.Jp.card = P.k)
    (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j) :
    0 < VV P.lam P.H (P.Jp \ I) ∧ VV P.lam P.H (P.Jp \ I) ≤ 30 ^ P.k * VV P.lam P.H P.Jp := by
  have hp (j) (hj : j ∈ P.Jp) : 0 < Vj P.lam P.H j := lt_of_lt_of_le (by norm_num) (hv j hj)
  have ho : 0 < VV P.lam P.H (P.Jp \ I) := Finset.prod_pos (fun j hj => hp j (Finset.mem_sdiff.mp hj).1)
  have hb : (1 : ℝ) ≤ 30 ^ P.k * VV P.lam P.H I := by
    have hcard := (Finset.card_le_card hI).trans_eq hJ
    calc (1 : ℝ) = ∏ _j ∈ I, (1 : ℝ) := by simp
      _ ≤ ∏ j ∈ I, (30 * Vj P.lam P.H j) := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
            (fun j hj => by linarith [hv j (hI hj)])
      _ = 30 ^ I.card * VV P.lam P.H I := by rw [Finset.prod_mul_distrib, Finset.prod_const]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hcard)
            (Finset.prod_nonneg (fun j hj => (hp j (hI hj)).le))
  have he : VV P.lam P.H (P.Jp \ I) * VV P.lam P.H I = VV P.lam P.H P.Jp := Finset.prod_sdiff hI
  refine ⟨ho, ?_⟩
  calc VV P.lam P.H (P.Jp \ I) = VV P.lam P.H (P.Jp \ I) * 1 := (mul_one _).symm
    _ ≤ VV P.lam P.H (P.Jp \ I) * (30 ^ P.k * VV P.lam P.H I) := mul_le_mul_of_nonneg_left hb ho.le
    _ = _ := by rw [← he]; ring

theorem bad_reciprocal {u : Vertex} (hu : u ∈ P.states) {I : Finset ℕ} (hI : I ⊆ P.Jp)
    (hI' : I.Nonempty) (ho : 0 < VV P.lam P.H (P.Jp \ I)) :
    ∑ T ∈ (P.productsOn (P.Jp \ I)).filter (P.exceptional u.2 (rrel P.r u.1) I (I.max' hI')),
      (1 : ℝ) / T ≤ VV P.lam P.H (P.Jp \ I) * Real.exp (-(P.logScale (I.max' hI')) / 4) := by
  have h := (P.state_props hu).2.2.2.2.2 I (Finset.mem_powerset.mpr hI) hI'
  simp only [div_mul_eq_div_div, ← Finset.sum_div] at h
  exact ((div_le_iff₀ ho).mp h).trans_eq (mul_comm _ _)

theorem max_support_factor (u : Vertex) (z : P.Memory) (I : Finset ℕ) (m : ℕ)
    (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (hu : u ∈ P.states) (hI : I ⊆ P.Jp)
    (hm : (P.support z).card ≤ m) :
    P.candidateBound u z I ≤ (P.slotNumber : ℝ) * ((m : ℝ) + 1) ^ P.k := by
  have hc : ((P.cofactors u.2).card : ℝ) ≤ P.slotNumber := by exact_mod_cast P.cofactors_card hH hJ hu
  have hx : ((P.support z).card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hm.trans (Nat.le_succ _)
  exact mul_le_mul hc ((pow_le_pow_left₀ (Nat.cast_nonneg _) hx _).trans
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m] : 1 ≤ (m : ℝ) + 1) ((Finset.card_le_card hI).trans_eq hJ)))
    (by positivity) (Nat.cast_nonneg _)

theorem sum_scaled_le (T : Finset ℕ) (f : ℕ → ℝ) (W C : ℝ) (hC : 0 ≤ C)
    (hw : ∑ t ∈ T, (1 : ℝ) / t ≤ W) (h : ∀ t ∈ T, f t ≤ C * (1 / (t : ℝ))) :
    ∑ t ∈ T, f t ≤ C * W := by
  exact (Finset.sum_le_sum h).trans ((Finset.mul_sum T _ C).symm.le.trans (mul_le_mul_of_nonneg_left hw hC))

theorem sum_with_exception (T : Finset ℕ) (bad : ℕ → Prop) (f : ℕ → ℝ) {W e G B : ℝ}
    (hG : 0 ≤ G) (hB : 0 ≤ B)
    (hw : ∑ t ∈ T, (1 : ℝ) / t ≤ W) (he : ∑ t ∈ T.filter bad, (1 : ℝ) / t ≤ W * e)
    (hg : ∀ t ∈ T, ¬bad t → f t ≤ G * (1 / (t : ℝ))) (hb : ∀ t ∈ T, bad t → f t ≤ B * (1 / (t : ℝ))) :
    ∑ t ∈ T, f t ≤ (G + B * e) * W := by
  have hsplit := Finset.sum_filter_add_sum_filter_not T bad f
  rw [← hsplit]
  have hnog := sum_scaled_le (T.filter (fun t => ¬bad t)) f W G hG
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans hw)
    (fun t ht => hg t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2)
  have hbad := sum_scaled_le (T.filter bad) f (W * e) B hB he
    (fun t ht => hb t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2)
  exact (add_le_add hbad hnog).trans_eq (by ring)

end MomentParams

end

end KcThm26.CM

namespace KcThm26.CM

noncomputable section

open ChowlaRUON ChowlaRMC Classical

namespace MomentParams

variable (P : MomentParams)

def rawSaving (m : ℕ) : ℝ := (m : ℝ) / P.slotNumber + 100 * ((m : ℝ) + 1) ^ P.k * Real.exp (-P.firstScale / 4)

def majorSaving : ℝ := 2 * Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5)

theorem active_sum_raw {u : Vertex} (hu : u ∈ P.states) (z : P.Memory) {I : Finset ℕ}
    (hI : I ⊆ P.Jp) (hi : I.Nonempty) (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k)
    (hYH : 4 * P.Y ≤ P.H) (hs : 0 < P.s) (m : ℕ) (hm : (P.support z).card ≤ m)
    (h40 : 40 ≤ P.firstScale) (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j) :
    ∑ T ∈ P.productsOn (P.Jp \ I), ∑ v ∈ P.rawTargets u z I T, P.rowMass u z v ≤
      (3 : ℝ) ^ P.k * (P.slotNumber : ℝ) * P.rawSaving m * VV P.lam P.H (P.Jp \ I) := by
  let i := I.max' hi
  let S := P.productsOn (P.Jp \ I)
  let W := VV P.lam P.H (P.Jp \ I)
  let e := Real.exp (-P.logScale i / 4)
  let e' := Real.exp (-P.logScale i)
  let K := (3 : ℝ) ^ P.k
  let B := P.candidateBound u z I
  let bad := P.exceptional u.2 (rrel P.r u.1) I i
  let f := fun T => ∑ v ∈ P.rawTargets u z I T, P.rowMass u z v
  have ho := (P.subinterval_mass I hI hJ hv).1
  have he := P.bad_reciprocal hu hI hi ho
  have hl := P.firstScale_le (hI (I.max'_mem hi))
  have hp : 16 ≤ Real.exp (P.logScale i) := by linarith [Real.add_one_le_exp (P.logScale i)]
  have hBn : 0 ≤ B := by unfold B candidateBound; positivity
  have hgood (T : ℕ) (_ : T ∈ S) (h : ¬bad T) :
      f T ≤ (((P.support z).card : ℝ) + 33 * B * e') * K * (1 / T) := by
    exact (P.raw_cohort_good z (I.max'_mem hi) hI T hH hJ hYH hu hs hp h).trans_eq (by unfold B e' K; ring)
  have hbad (T : ℕ) (_ : T ∈ S) (_ : bad T) : f T ≤ 33 * B * K * (1 / T) := by
    exact (P.raw_cohort_crude z I T hH hJ hu hs).trans_eq (by unfold B K; ring)
  have h := sum_with_exception S bad f (by positivity) (by positivity) (P.product_mass _) he hgood hbad
  have he' : e' ≤ Real.exp (-P.firstScale / 4) := Real.exp_le_exp.mpr (by linarith)
  have hei : e ≤ Real.exp (-P.firstScale / 4) := Real.exp_le_exp.mpr (by linarith)
  let N : ℝ := P.slotNumber
  let U := ((m : ℝ) + 1) ^ P.k
  have hN : 0 < N := by unfold N slotNumber; positivity
  have hB : B ≤ N * U := P.max_support_factor u z I m hH hJ hu hI hm
  have hm' : ((P.support z).card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  refine h.trans (mul_le_mul_of_nonneg_right ?_ ho.le)
  have h₁ := mul_le_mul hB he' (Real.exp_pos _).le (by unfold U; positivity)
  have h₂ := mul_le_mul hB hei (Real.exp_pos _).le (by unfold U; positivity)
  have hn := mul_nonneg (show 0 ≤ N * U by unfold U; positivity) (Real.exp_pos (-P.firstScale / 4)).le
  have hinner : (P.support z).card + 33 * B * e' + 33 * B * e ≤
      (m : ℝ) + 100 * (N * U * Real.exp (-P.firstScale / 4)) := by linarith only [h₁, h₂, hm', hn]
  have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ K)
  change _ ≤ K * N * _
  rw [rawSaving]
  change _ ≤ K * N * ((m : ℝ) / N + 100 * U * Real.exp (-P.firstScale / 4))
  have ht : N * ((m : ℝ) / N) = m := by field_simp
  change ((P.support z).card + 33 * B * e') * K + 33 * B * K * e ≤ _
  linear_combination hmul - K * ht

theorem empty_sum_raw {u : Vertex} (hu : u ∈ P.states) (z : P.Memory) (hH : 4 ≤ P.H)
    (hJ : P.Jp.card = P.k) (hs : 0 < P.s) :
    ∑ T ∈ P.productsOn (P.Jp \ ∅), ∑ v ∈ P.rawTargets u z ∅ T, P.rowMass u z v ≤
      33 * (P.slotNumber : ℝ) * 3 ^ P.k * VV P.lam P.H (P.Jp \ ∅) := by
  apply sum_scaled_le _ _ _ _ (by positivity) (P.product_mass _)
  intro T _
  have h := P.raw_cohort_crude z ∅ T hH hJ hu hs
  simp only [candidateBound, Finset.card_empty, pow_zero, mul_one] at h
  have hc : ((P.cofactors u.2).card : ℝ) ≤ P.slotNumber := by exact_mod_cast P.cofactors_card hH hJ hu
  calc _ ≤ 33 * ((P.cofactors u.2).card : ℝ) * (3 ^ P.k / (T : ℝ)) := h
    _ ≤ 33 * P.slotNumber * (3 ^ P.k / (T : ℝ)) := by gcongr
    _ = _ := by ring

end MomentParams

end

end KcThm26.CM

namespace KcThm26.CM

noncomputable section

open ChowlaRUON ChowlaRMC Classical

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def rowFlag (q : Finset ℕ → Prop) (x y : P.Space) := q (P.returnIndices x.1.val x.2 y.1.val)

theorem row_from_intervals (K : ℤ → ℕ → ℕ → ℂ) (m : ℕ) (x : P.Space) (q : Finset ℕ → Prop)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hD : 1 ≤ P.D) (hYH : 4 * P.Y ≤ P.H)
    (hJ : P.Jp.card = P.k) (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j) (G : ℝ) (hG : 0 ≤ G)
    (h : (P.support x.2).card ≤ m → ∀ I ⊆ P.Jp, q I →
      ∑ T ∈ P.productsOn (P.Jp \ I), ∑ v ∈ P.cohort x.1.val x.2 I T, P.physicalRow K x.1.val x.2 v ≤
        (P.slotNumber : ℝ) * G * VV P.lam P.H (P.Jp \ I)) :
    ∑ y, (if P.rowFlag q x y then ‖P.kernelMatrix K m x y‖ else 0) ≤ (60 : ℝ) ^ P.k * G := by
  have hV : 0 < VV P.lam P.H P.Jp := Finset.prod_pos (fun j hj => lt_of_lt_of_le (by norm_num) (hv j hj))
  by_cases hm : (P.support x.2).card ≤ m
  · have hr := P.row_compression K m x (fun v => q (P.returnIndices x.1.val x.2 v)) hD hη hV
    rw [P.physical_partition x.1.val x.2 q _ hYH] at hr
    refine hr.trans ?_
    let Z := P.Jp.powerset.filter q
    let N : ℝ := P.slotNumber
    let V := VV P.lam P.H P.Jp
    have hN : 0 < N := by unfold N slotNumber; positivity
    have hsum : (∑ I ∈ Z, ∑ T ∈ P.productsOn (P.Jp \ I), ∑ v ∈ P.cohort x.1.val x.2 I T,
          P.physicalRow K x.1.val x.2 v) ≤ (2 : ℝ) ^ P.k * (N * G * (30 ^ P.k * V)) := by
      apply sum_const_card_bound Z _ (by positivity)
      · have hc := (Finset.card_le_card (Finset.filter_subset q P.Jp.powerset)).trans_eq
          (Finset.card_powerset P.Jp)
        rw [hJ] at hc
        exact_mod_cast hc
      · intro I hI
        have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
        exact (h hm I hsub (Finset.mem_filter.mp hI).2).trans
          (mul_le_mul_of_nonneg_left (P.subinterval_mass I hsub hJ hv).2 (mul_nonneg hN.le hG))
    calc _ ≤ P.scalarFactor * (2 ^ P.k * (N * G * (30 ^ P.k * V))) :=
             mul_le_mul_of_nonneg_left hsum (P.factor_nonneg hV)
      _ = _ := by
        change 1 / (N * V) * _ = _
        rw [show (60 : ℝ) = 2 * 30 by norm_num, mul_pow]
        field_simp [hN.ne', hV.ne', show V ≠ 0 from hV.ne']
  · have hz (y : P.Space) : P.kernelMatrix K m x y = 0 := by simp [kernelMatrix, hm]
    simp only [hz, norm_zero, ite_self, Finset.sum_const_zero]
    positivity

theorem raw_rows (m : ℕ) (x : P.Space) (hH : 4 ≤ P.H)
    (sc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1)
    (hYH : 4 * P.Y ≤ P.H) (h40 : 40 ≤ P.firstScale)
    (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j) (q : Finset ℕ → Prop) (B : ℝ) (hB : 0 ≤ B)
    (he : q ∅ → 33 ≤ B) (hn : P.rawSaving m ≤ B) :
    ∑ y, (if P.rowFlag q x y then ‖P.kernelMatrix (rawKernel P.ψ P.Y) m x y‖ else 0) ≤
      180 ^ P.k * B := by
  have hJ := sc.card
  have hS := P.row_from_intervals (rawKernel P.ψ P.Y) m x q hη sc.dOne hYH hJ hv (3 ^ P.k * B) (by positivity)
  rw [show (180 : ℝ) = 60 * 3 by norm_num, mul_pow, mul_assoc]
  apply hS
  intro hm I hI hq
  let W := VV P.lam P.H (P.Jp \ I)
  have ho := (P.subinterval_mass I hI hJ hv).1
  refine (Finset.sum_le_sum (fun T _ => P.physical_raw_le x.2 I T hψ sc.dOne)).trans ?_
  obtain rfl | hI' := I.eq_empty_or_nonempty
  · refine (P.empty_sum_raw x.1.property x.2 hH hJ (by linarith [sc.sRange.1])).trans ?_
    have hh := mul_le_mul_of_nonneg_right (he hq) (by positivity : 0 ≤ (P.slotNumber : ℝ) * 3 ^ P.k * W)
    linarith only [hh, show 33 * (P.slotNumber : ℝ) * 3 ^ P.k * W = 33 * (P.slotNumber * 3 ^ P.k * W) by ring,
      show (P.slotNumber : ℝ) * (3 ^ P.k * B) * W = B * (P.slotNumber * 3 ^ P.k * W) by ring]
  · refine (P.active_sum_raw x.1.property x.2 hI hI' hH hJ hYH (by linarith [sc.sRange.1]) m hm h40 hv).trans ?_
    calc _ ≤ 3 ^ P.k * (P.slotNumber : ℝ) * B * W := by gcongr
      _ = _ := by ring

theorem major_scale_identity (hY : 1 ≤ P.Y) (i : ℕ) (_hH : 4 ≤ P.H) (hi : i ∈ P.Jp) :
    (2 * (P.Y : ℝ) * Real.exp (-P.logScale i) + (P.Y : ℝ) ^ ((4 : ℝ) / 5)) ≤ (P.Y : ℝ) * P.majorSaving := by
  have hpos : 0 < (P.Y : ℝ) := by exact_mod_cast hY
  have h₁ : Real.exp (-P.logScale i) ≤ Real.exp (-P.firstScale) := Real.exp_le_exp.mpr (neg_le_neg (P.firstScale_le hi))
  have h₂ : (P.Y : ℝ) ^ ((4 : ℝ) / 5) = P.Y * (P.Y : ℝ) ^ (-(1 : ℝ) / 5) := by
    have h := Real.rpow_add hpos 1 (-(1 : ℝ) / 5)
    norm_num at h
    simpa only [neg_div] using h
  rw [h₂, majorSaving, mul_add]
  have hh := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hpos.le)
  linarith only [hh, show (P.Y : ℝ) * (2 * Real.exp (-P.firstScale)) = (2 * P.Y) * Real.exp (-P.firstScale) by ring]

theorem major_rows (m : ℕ) (x : P.Space) (hH : 4 ≤ P.H)
    (sc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1)
    (hYH : 4 * P.Y ≤ P.H) (hP : 1 ≤ P.level)
    (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j)
    (q : Finset ℕ → Prop) (B : ℝ) (hB : 0 ≤ B)
    (hchoice : 1 ≤ B ∨ ((∀ I, q I → I.Nonempty) ∧ P.majorSaving ≤ B)) :
    ∑ y, (if P.rowFlag q x y then ‖P.kernelMatrix (majorKernel P.ψ P.level P.Y) m x y‖ else 0) ≤
      16 * 10 ^ 13 * 180 ^ P.k * P.level ^ 3 * ((m : ℝ) + 1) ^ P.k * B := by
  let U := ((m : ℝ) + 1) ^ P.k
  let Q := 16 * 10 ^ 13 * 3 ^ P.k * P.level ^ 3 * U * B
  have hJ := sc.card
  have hl : 0 ≤ P.level := zero_le_one.trans hP
  have hY : 0 < (P.Y : ℝ) := by exact_mod_cast sc.yOne
  have hQ : 0 ≤ Q := by unfold Q U; positivity
  refine (P.row_from_intervals _ m x q hη sc.dOne hYH hJ hv Q hQ ?_).trans_eq ?_
  · intro hm I hI hq
    have hc := P.max_support_factor x.1.val x.2 I m hH hJ x.1.property hI hm
    have ho := (P.subinterval_mass I hI hJ hv).1
    apply sum_scaled_le _ _ _ _ (mul_nonneg (Nat.cast_nonneg _) hQ) (P.product_mass _)
    intro T _
    have hgeom : ∑ v ∈ P.cohort x.1.val x.2 I T, P.rowMass x.1.val x.2 v ≤
        (P.slotNumber : ℝ) * U * (10 ^ 13 * (P.Y : ℝ) * B * (3 ^ P.k / T)) := by
      obtain hb | ⟨hn, hb⟩ := hchoice
      · refine (P.major_cohort_crude x.2 I T hH x.1.property sc).trans ?_
        apply mul_le_mul hc _ (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left hb (by positivity))
      · let i := I.max' (hn I hq)
        refine (P.major_cohort_return x.2 (I.max'_mem (hn I hq)) hI T hH x.1.property sc).trans ?_
        apply mul_le_mul hc _ (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc 10 ^ 13 * _ ≤ 10 ^ 13 * ((P.Y : ℝ) * P.majorSaving) :=
               mul_le_mul_of_nonneg_left (P.major_scale_identity sc.yOne i hH (hI (I.max'_mem (hn I hq)))) (by norm_num)
          _ ≤ _ := by rw [← mul_assoc]; gcongr
    refine (P.physical_major_le x.2 I T hψ sc.yOne hP).trans
      ((mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq ?_)
    unfold Q
    field_simp [hY.ne']
  · unfold Q U
    rw [show (180 : ℝ) = 60 * 3 by norm_num, mul_pow]
    ring

end MomentParams

end

end KcThm26.CM

namespace KcThm26.CM

noncomputable section

open ChowlaRUON ChowlaRMC Classical

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def offMatrix (K : ℤ → ℕ → ℕ → ℂ) (m : ℕ) (x y : P.Space) :=
  if x.2 = y.2 then 0 else P.kernelMatrix K m x y

theorem offdiag_coverage {K : ℤ → ℕ → ℕ → ℂ} (m : ℕ) (x y : P.Space) (hH : 4 ≤ P.H)
    (hz : x.2 ≠ y.2) (hk : P.kernelMatrix K m x y ≠ 0) :
    P.rowFlag Finset.Nonempty x y ∨ P.rowFlag Finset.Nonempty y x := by
  have ha : P.allowed x.1.val y.1.val := by
    by_contra h
    exact hk (by simp [kernelMatrix, h])
  have he : P.lineTransition x.1.val x.2 y.1.val y.2 ≠ 0 := by
    intro h
    exact hk (by simp [kernelMatrix, h])
  obtain h | h := P.positive_return_of_change hz he
  · exact Or.inl (P.return_index_exists hH x.1.property y.1.property ha x.2 h)
  · exact Or.inr (P.return_index_exists hH y.1.property x.1.property (P.allowed_symm ha) y.2 h)

set_option maxHeartbeats 1800000 in
theorem off_schur {K : ℤ → ℕ → ℕ → ℂ} (hK : ∀ u a b, K (-u) b a = star (K u a b))
    (m : ℕ) (hH : 4 ≤ P.H) {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hr : ∀ x, ∑ y, (if P.rowFlag Finset.Nonempty x y then ‖P.kernelMatrix K m x y‖ else 0) ≤ R)
    (hc : ∀ x, ∑ y, ‖P.kernelMatrix K m x y‖ ≤ C) :
    weightedBound P.weight (P.offMatrix K m) (2 * (Real.sqrt R * Real.sqrt C)) := by
  refine offdiag_from_rows (ι := P.Space) (β := P.Memory) P.weight P.weight_nonneg
    (P.kernelMatrix K m) (P.offMatrix K m) Prod.snd (P.rowFlag Finset.Nonempty) hR hC
    (P.kernel_balance hK m) (fun x y => P.offdiag_coverage m x y hH) ?_ hc ?_ ?_
  · intro x
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun y _ => ?_))) (hr x)
    by_cases hh : P.rowFlag Finset.Nonempty x y <;> simp only [hh, ite_true, ite_false]
  · intro x y hh
    simp only [offMatrix, ite_eq_left hh]
  · intro x y hh
    simp only [offMatrix, ite_eq_right hh]

theorem full_from_three (m : ℕ) {B B' B'' : ℝ}
    (hd : weightedBound P.weight (P.diagMatrix m) B)
    (hr : weightedBound P.weight (P.offMatrix (rawKernel P.ψ P.Y) m) B')
    (hm : weightedBound P.weight (P.offMatrix (majorKernel P.ψ P.level P.Y) m) B'') :
    weightedBound P.weight (P.matrix m) (B + B' + B'') := by
  have he (x y : P.Space) : P.matrix m x y = P.diagMatrix m x y +
      P.offMatrix (rawKernel P.ψ P.Y) m x y + -(P.offMatrix (majorKernel P.ψ P.level P.Y) m x y) := by
    by_cases h : x.2 = y.2
    · simp [diagMatrix, offMatrix, h]
    · simpa only [diagMatrix, offMatrix, ite_eq_right h, zero_add, sub_eq_add_neg] using P.matrix_as_split m x y
  have hmat : P.matrix m = fun x y => P.diagMatrix m x y + P.offMatrix (rawKernel P.ψ P.Y) m x y +
    -P.offMatrix (majorKernel P.ψ P.level P.Y) m x y := funext (fun x => funext (he x))
  rw [hmat]
  exact bound_sum (bound_sum hd hr) (bound_neg hm)

theorem weighted_bound_mono (m : P.Space → P.Space → ℂ) {B B' : ℝ}
    (h : weightedBound P.weight m B) (he : B ≤ B') : weightedBound P.weight m B' :=
  fun x y => (h x y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _))

end MomentParams

end

end KcThm26.CM


namespace KcThm26.CM

noncomputable section

open ChowlaRUON ChowlaRMC Classical

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

theorem numeric_raw (E : ℝ) (hE : 0 < E) (hH : 4 ≤ P.H) (hL : 34 ≤ LL P.H)
    (hC : (180 : ℝ) ^ P.k ≤ LL P.H) (m : ℕ) (hm : (m : ℝ) ≤ LL P.H)
    (hslot : (m : ℝ) / (((P.Jn : ℝ) + 1) ^ P.k) ≤ LL P.H ^ (-2 * E - 9))
    (he : 100 * LL P.H ^ (2 * (P.k : ℝ)) * Real.exp (-P.firstScale / 4) ≤ LL P.H ^ (-(2 * E + 9))) :
    P.rawSaving m ≤ 1 ∧
    180 ^ P.k * P.rawSaving m ≤ LL P.H ^ (-2 * E - 2 - 4) ∧
    180 ^ P.k * (33 + P.rawSaving m) ≤ LL P.H ^ (2 : ℝ) := by
  let L := LL P.H
  have hl : 34 ≤ L := hL
  have h₁ : 1 ≤ L := by linarith
  have h₂ : 2 ≤ L := by linarith
  have hpos : 0 < L := by linarith
  have hx : P.rawSaving m ≤ L ^ (-2 * E - 8) := by
    apply rpow_single_sum h₂
    · simp only [slotNumber, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      exact hslot.trans_eq (congrArg (fun t : ℝ => L ^ t) (by ring))
    · calc 100 * ((m : ℝ) + 1) ^ P.k * Real.exp (-P.firstScale / 4) ≤
             100 * L ^ (2 * (P.k : ℝ)) * Real.exp (-P.firstScale / 4) := by
                 exact mul_le_mul_of_nonneg_right
                   (mul_le_mul_of_nonneg_left (natural_power_bound h₂ hm) (by norm_num)) (Real.exp_pos _).le
        _ ≤ _ := by dsimp only [L]; convert he using 2; ring
  have hs : P.rawSaving m ≤ 1 := hx.trans (Real.rpow_le_one_of_one_le_of_nonpos h₁ (by linarith))
  refine ⟨hs, ?_, ?_⟩
  · calc 180 ^ P.k * P.rawSaving m ≤ L * L ^ (-2 * E - 8) :=
          mul_le_mul hC hx (by unfold rawSaving; positivity) hpos.le
      _ = L ^ (1 + (-2 * E - 8)) := by rw [Real.rpow_add hpos, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)
  · rw [Real.rpow_two]
    exact (mul_le_mul hC (by linarith : 33 + P.rawSaving m ≤ L)
      (by unfold rawSaving; positivity) hpos.le).trans_eq (sq _).symm

theorem numeric_major (E c : ℝ) (hH : 4 ≤ P.H) (hL : 2 ≤ LL P.H)
    (hc : c = 1 + 3 * P.A + 2 * P.k) (hC : 16 * 10 ^ 13 * (180 : ℝ) ^ P.k ≤ LL P.H)
    (m : ℕ) (hm : (m : ℝ) ≤ LL P.H)
    (he : 2 * Real.exp (-P.firstScale) ≤ LL P.H ^ (-2 * E - 2 * c - 5))
    (hy : LL P.H ^ (5 * (2 * E + 2 * c + 5)) ≤ (P.Y : ℝ)) :
    let Q := 16 * 10 ^ 13 * (180 : ℝ) ^ P.k * P.level ^ 3 * ((m : ℝ) + 1) ^ P.k
    Q * P.majorSaving ≤ LL P.H ^ (-2 * E - c - 4) ∧ Q ≤ LL P.H ^ c := by
  let L := LL P.H
  have hp : 0 < L := zero_lt_one.trans (VJ_one_lt_log_of_four_le hH)
  have ha : P.level ^ 3 = L ^ (3 * P.A) := by
    change (L ^ P.A) ^ 3 = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    push_cast
    rw [mul_comm]
  let Q := 16 * 10 ^ 13 * (180 : ℝ) ^ P.k * P.level ^ 3 * ((m : ℝ) + 1) ^ P.k
  have hq : Q ≤ L ^ c := by
    change _ * P.level ^ 3 * ((m : ℝ) + 1) ^ P.k ≤ _
    rw [ha]
    calc _ ≤ L * L ^ (3 * P.A) * L ^ (2 * (P.k : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hC (Real.rpow_pos_of_pos hp _).le)
              (natural_power_bound hL hm) (by positivity) (mul_nonneg hp.le (Real.rpow_pos_of_pos hp _).le)
      _ = _ := by
        rw [hc, Real.rpow_add hp, Real.rpow_add hp, Real.rpow_one]
  have hs : P.majorSaving ≤ L ^ (-2 * E - 2 * c - 4) := by
    apply rpow_single_sum hL
    · exact he.trans_eq (congrArg (fun t : ℝ => L ^ t) (by ring))
    · convert small_y_power hp hy using 2; ring
  refine ⟨?_, hq⟩
  calc Q * P.majorSaving ≤ L ^ c * L ^ (-2 * E - 2 * c - 4) :=
         mul_le_mul hq hs (by unfold majorSaving; positivity) (Real.rpow_pos_of_pos hp _).le
    _ = _ := by rw [← Real.rpow_add hp]; congr 1; ring

end MomentParams

end

end KcThm26.CM

end

import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Wide.P1
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.P2
namespace KcThm26.CM.K95W

noncomputable section

open ChowlaRUON ChowlaRMC Classical
open KcThm26.CM.KSC

lemma MomentParams.wprim (P : MomentParams) (w : Point) (hw : w ∈ P.wbox) : Int.gcd w.1 w.2 = 1 :=
  (Finset.mem_filter.mp hw).2.1
lemma MomentParams.wtau (P : MomentParams) (w : Point) (hw : w ∈ P.wbox) :
    1 ≤ P.s*tau P.r w ∧ P.s*tau P.r w ≤ 16 :=
  ⟨(Finset.mem_filter.mp hw).2.2.1,(Finset.mem_filter.mp hw).2.2.2.1⟩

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

end KcThm26.CM.K95W

namespace KcThm26.CM.K95W

noncomputable section

open ChowlaRUON ChowlaRMC Classical
open KcThm26.CM.KSC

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
    S.image Prod.fst ⊆ KSC.wgS P.wbox P.Y (u.2.gcd c) P.r u.1 := by
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨hvs, hc, ha⟩ := hS v hv
  have hh := (P.admissible_divisor hvs (P.allowed_symm ha)).1
  have hd := Nat.gcd_dvd_left v.2 u.2
  have he := Nat.div_div_self hd (P.state_props hvs).2.1
  have hdet := (P.allowed_symm ha).2.2.2.2
  have h := P.state_good_block hvs hh (v := u.1) (by rw [he]; exact hdet)
  change v.1 ∈ KSC.wgS P.wbox P.Y (v.2 / (v.2 / v.2.gcd u.2)) P.r u.1 at h
  rw [he, hc, Nat.gcd_comm c u.2] at h
  exact h

end MomentParams

end

end KcThm26.CM.K95W

namespace KcThm26.CM.K95W

noncomputable section

open ChowlaRUON ChowlaRMC Classical
open KcThm26.CM.KSC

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

def near (u v : Vertex) : Prop := |det u.1 v.1| ≤ 10 * (P.D : ℤ) * (P.Y : ℤ)

theorem near_band {u : Vertex} (hu : u ∈ P.states) (hs : P.s ∈ Set.Icc (1 : ℝ) 16)
    (S : Finset Vertex) (hS : ∀ v ∈ S, v ∈ P.states ∧ P.near u v) :
    ∀ w ∈ S.image Prod.fst, ∀ z ∈ S.image Prod.fst,
      |slope P.r w - slope P.r z| ≤ 8192 * (P.D : ℝ) * (P.Y : ℝ) := by
  have hW : PosOK P.wbox P.s P.r := fun w hw => ⟨P.wprim w hw, P.wtau w hw⟩
  have key : ∀ v ∈ S, |slope P.r v.1 - slope P.r u.1| ≤ 2560 * (P.D : ℝ) * (P.Y : ℝ) := by
    intro v hv
    obtain ⟨hvs, hn⟩ := hS v hv
    have h1 := slope_close hW hs (P.state_props hvs).2.2.1 (P.state_props hu).2.2.1
    have hn' : |((det u.1 v.1 : ℤ) : ℝ)| ≤ 10 * (P.D : ℝ) * (P.Y : ℝ) := by
      have : ((|det u.1 v.1| : ℤ) : ℝ) ≤ ((10 * (P.D : ℤ) * (P.Y : ℤ) : ℤ) : ℝ) := by exact_mod_cast hn
      push_cast at this
      exact this
    have he : ((det v.1 u.1 : ℤ) : ℝ) = -((det u.1 v.1 : ℤ) : ℝ) := by
      unfold det; push_cast; ring
    rw [he, abs_neg] at h1
    linarith
  intro w hw z hz
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hz
  have h1 := key v hv
  have h2 := key v' hv'
  have hD0 : (0 : ℝ) ≤ (P.D : ℝ) * (P.Y : ℝ) := by positivity
  calc |slope P.r v.1 - slope P.r v'.1|
      ≤ |slope P.r v.1 - slope P.r u.1| + |slope P.r v'.1 - slope P.r u.1| := by
        rw [show slope P.r v.1 - slope P.r v'.1 =
          (slope P.r v.1 - slope P.r u.1) - (slope P.r v'.1 - slope P.r u.1) by ring]
        exact abs_sub _ _
    _ ≤ 8192 * (P.D : ℝ) * (P.Y : ℝ) := by nlinarith

theorem major_fixed_count {u : Vertex} (hu : u ∈ P.states) (sc : ScaleConditions P.lam P.H P.k P.Jp
    P.M P.N₀ P.Y P.D P.s P.t P.r) (c : ℕ) (S : Finset Vertex)
    (hS : ∀ v ∈ S, v ∈ P.states ∧ v.2 = c ∧ P.allowed u v) (hn : ∀ v ∈ S, P.near u v) :
    (S.card : ℝ) ≤ 10 ^ 14 * (P.Y : ℝ) := by
  obtain he | ⟨v, hv⟩ := S.eq_empty_or_nonempty
  · simp [he]
  have hi : Set.InjOn Prod.fst (S : Set Vertex) := fun v hv w hw h =>
    Prod.ext h ((hS v hv).2.1.trans (hS w hw).2.1.symm)
  have hd := (hS v hv).2.2.2.2.1
  rw [(hS v hv).2.1] at hd
  rw [← Finset.card_image_of_injOn hi]
  exact wg_band_card (fun w hw => ⟨P.wprim w hw, P.wtau w hw⟩) sc.yOne sc.dOne hd sc.sRange
    (P.state_props hu).1 _ (P.fixed_product_in_block hu S hS)
    (P.near_band hu sc.sRange S (fun v hv => ⟨(hS v hv).1, hn v hv⟩))

theorem major_fixed_return_count {u : Vertex} (hu : u ∈ P.states) (sc : ScaleConditions P.lam P.H P.k P.Jp
    P.M P.N₀ P.Y P.D P.s P.t P.r) (z : P.Memory) (i : ℕ) (hi : i ∈ P.Jp) (c : ℕ)
    (S : Finset Vertex) (hS : ∀ v ∈ S, v ∈ P.states ∧ v.2 = c ∧ P.allowed u v ∧ P.matchesLine u z v i)
    (hH : 4 ≤ P.H) (hn : ∀ v ∈ S, P.near u v) :
    (S.card : ℝ) ≤ 10 ^ 14 * ((P.Y : ℝ) * Real.exp (-(P.logScale i)) + (P.Y : ℝ) ^ ((4 : ℝ) / 5)) := by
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
  refine (wg_line_card (fun w hw => ⟨P.wprim w hw, P.wtau w hw⟩) sc.yOne sc.dOne hdd sc.sRange
    (P.state_props hu).1 hpd _
    (P.fixed_product_in_block hu S (fun v hv => ⟨(hS v hv).1, (hS v hv).2.1, (hS v hv).2.2.1⟩))
    (P.near_band hu sc.sRange S (fun v hv => ⟨(hS v hv).1, hn v hv⟩)) hpair).trans ?_
  have hn : (p : ℝ)⁻¹ ≤ Real.exp (-P.logScale i) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hp.2.2.1.le
  rw [div_eq_mul_inv]
  gcongr

end MomentParams

end

end KcThm26.CM.K95W

namespace KcThm26.CM.K95W

noncomputable section

open ChowlaRUON ChowlaRMC KcThm26.CM Classical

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

end KcThm26.CM.K95W

namespace KcThm26.CM.K95W

noncomputable section

open ChowlaRUON ChowlaRMC Classical
open KcThm26.CM.KSC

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
    ∑ v ∈ (P.cohort u z I T).filter (P.near u), P.rowMass u z v ≤
      P.candidateBound u z I * (10 ^ 14 * (P.Y : ℝ) * (3 ^ P.k / (T : ℝ))) := by
  let S := (P.cohort u z I T).filter (P.near u)
  let C := P.candidateProducts u z I T
  let U := 10 ^ 14 * (P.Y : ℝ) * (3 ^ P.k / (T : ℝ))
  have hcard : (C.card : ℝ) ≤ P.candidateBound u z I := by
    dsimp only [C, candidateBound]
    exact_mod_cast P.candidateProducts_card u z I T
  refine (sum_by_fibers S C Prod.snd (P.rowMass u z) (fun _ => U) (fun _ hv => P.cohort_maps hu z I T (Finset.mem_filter.mp hv).1) ?_).trans ?_
  · intro c _
    let F := S.filter (fun v => v.2 = c)
    have hf (v) (hv : v ∈ F) : v ∈ P.states ∧ v.2 = c ∧ P.allowed u v := by
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hv
      have h₁' := (Finset.mem_filter.mp h₁).1
      exact ⟨(Finset.mem_filter.mp h₁').1, h₂, (Finset.mem_filter.mp h₁').2.1⟩
    have hnr (v) (hv : v ∈ F) : P.near u v :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
    exact sum_const_card_bound F _ (by positivity) (P.major_fixed_count hu sc c F hf hnr)
      (fun _ hv => P.cohort_weight z I T
        (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1 hH sc.card hu)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by unfold U; positivity)

theorem major_cohort_return {u : Vertex} (z : P.Memory) {I : Finset ℕ} {i : ℕ}
    (hi : i ∈ I) (hI : I ⊆ P.Jp) (T : ℕ) (hH : 4 ≤ P.H) (hu : u ∈ P.states)
    (sc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r) :
    ∑ v ∈ (P.cohort u z I T).filter (P.near u), P.rowMass u z v ≤ P.candidateBound u z I *
      (10 ^ 14 * (2 * (P.Y : ℝ) * Real.exp (-P.logScale i) + (P.Y : ℝ) ^ ((4 : ℝ) / 5)) *
        (3 ^ P.k / (T : ℝ))) := by
  let S := (P.cohort u z I T).filter (P.near u)
  let C := P.candidateProducts u z I T
  let W := 3 ^ P.k / (T : ℝ)
  let e := Real.exp (-P.logScale i)
  let U := 10 ^ 14 * (2 * (P.Y : ℝ) * e + (P.Y : ℝ) ^ ((4 : ℝ) / 5)) * W
  have hcard : (C.card : ℝ) ≤ P.candidateBound u z I := by
    dsimp only [C, candidateBound]
    exact_mod_cast P.candidateProducts_card u z I T
  have hJ := sc.card
  refine (sum_by_fibers S C Prod.snd (P.rowMass u z) (fun _ => U) (fun _ hv => P.cohort_maps hu z I T (Finset.mem_filter.mp hv).1) ?_).trans ?_
  · intro c _
    let F := S.filter (fun v => v.2 = c)
    let A := F.filter (fun v => P.matchesLine u z v i)
    let B := F.filter (fun v => ¬P.matchesLine u z v i)
    have hf (v) (hv : v ∈ F) : v ∈ P.states ∧ v.2 = c ∧ P.allowed u v := by
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hv
      have h₁' := (Finset.mem_filter.mp h₁).1
      exact ⟨(Finset.mem_filter.mp h₁').1, h₂, (Finset.mem_filter.mp h₁').2.1⟩
    have hnr (v) (hv : v ∈ F) : P.near u v :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
    have ha := P.major_fixed_return_count hu sc z i (hI hi) c A (fun v hv => by
      obtain ⟨hm, he⟩ := Finset.mem_filter.mp hv
      exact ⟨(hf v hm).1, (hf v hm).2.1, (hf v hm).2.2, he⟩) hH
      (fun v hv => hnr v (Finset.mem_filter.mp hv).1)
    have hb := P.major_fixed_count hu sc c B (fun v hv => hf v (Finset.mem_filter.mp hv).1)
      (fun v hv => hnr v (Finset.mem_filter.mp hv).1)
    have h₁ := sum_const_card_bound A _ (by unfold W; positivity : 0 ≤ W) ha
      (fun v hv => P.cohort_weight z I T
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).1 hH hJ hu)
    have h₂ := sum_const_card_bound B _ (by unfold W e; positivity : 0 ≤ W * e) hb
      (fun v hv => P.cohort_off_weight z T
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).1 hH hJ hu hi
        (Finset.mem_filter.mp hv).2)
    have hsum : (∑ v ∈ A, P.rowMass u z v) + (∑ v ∈ B, P.rowMass u z v) =
        ∑ v ∈ F, P.rowMass u z v := Finset.sum_filter_add_sum_filter_not _ _ _
    change (∑ v ∈ F, P.rowMass u z v) ≤ U
    rw [← hsum]
    exact (add_le_add h₁ h₂).trans_eq (by unfold U e; ring)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by unfold U W e; positivity)

end MomentParams

end

end KcThm26.CM.K95W

namespace KcThm26.CM.K95W

noncomputable section


end

end KcThm26.CM.K95W

namespace KcThm26.CM.K95W

noncomputable section

open ChowlaRUON ChowlaRMC Classical
open KcThm26.CM.KSC


end

end KcThm26.CM.K95W


namespace KcThm26.CM.K95W

noncomputable section

open ChowlaRUON ChowlaRMC Classical
open KcThm26.CM.KSC

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def prefactor (u v : Vertex) : ℝ :=
  let d := u.2.gcd v.2
  1 / (((P.Jn + 1 : ℝ) ^ P.k) * VV P.lam P.H P.Jp) * ((P.D : ℝ) / d) *
    P.η ((v.2 / d : ℕ) / (P.Y : ℝ)) * P.η ((u.2 / d : ℕ) / (P.Y : ℝ)) * P.ew.w u v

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
      rw [Nat.gcd_comm y.1.val.2 x.1.val.2, P.ew.symm y.1.val x.1.val]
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

end KcThm26.CM.K95W

namespace KcThm26.CM.K95W

noncomputable section

open Classical

end

end KcThm26.CM.K95W

namespace KcThm26.CM.K95W

noncomputable section

open ChowlaRUON ChowlaRMC Classical
open KcThm26.CM.KSC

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

/-- The unlinked kernel of the block with cofactor `d`, with the edge weight. -/
def wUnlinkKernel (d : ℕ) (p q : Point × ℕ) : ℂ :=
  ((P.ew.w (p.1, p.2 * d) (q.1, q.2 * d) : ℝ) : ℂ) *
    unlinkKernel P.lam P.A P.H P.Jp P.Y d P.η P.ψ p q

def blockKernel (j : P.Block) (x y : P.Space) : ℂ :=
  (((P.D : ℝ) / j.1 : ℝ) : ℂ) * P.wUnlinkKernel j.1 (P.blockCoords j.1 x) (P.blockCoords j.1 y)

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
        OpBound (KSC.wgS P.wbox P.Y d P.r v ×ˢ Ad P.lam P.H P.Jp P.Y d)
          (P.wUnlinkKernel d) B) (j : P.Block) :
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
  let K := P.wUnlinkKernel d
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

end KcThm26.CM.K95W

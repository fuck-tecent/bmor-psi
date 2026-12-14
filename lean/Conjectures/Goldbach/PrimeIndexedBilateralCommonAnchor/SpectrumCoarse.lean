import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumTail
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumLocal
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumJoint

open MeasureTheory Finset
namespace BilateralAnchor

variable {a b : specForbidden} {ρ : Measure specResidueGroup} {ν : Measure specPair}

theorem specProfile.average [IsFiniteMeasure ρ] (h : specProfile a ρ)
    (q : ℕ) [NeZero q] (f : ZMod q → ℝ) :
    (∫ x, f (specMod q x) ∂ρ) = specSingleAvg a q f := by
  have he := spec_marginal_average ρ q (fun x => (f x:ℂ))
  simp only [integral_complex_ofReal,h q,← Complex.ofReal_mul,← Complex.ofReal_sum,
    ← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.ofReal_inj] at he
  exact he

theorem specJointLaw.average (h : specJointLaw a b (fun _ => true) ν)
    (ha : a 2 = b 2) (q : ℕ) [NeZero q] (f : ZMod q → ZMod q → ℝ) :
    (∫ p, f (specMod q p.1) (specMod q p.2) ∂ν) =
      ν.real Set.univ * specDoubleAvg a b q f := by
  have hm := (inv_pos.mpr specCeil_pos).trans_le
    (specFactorMass_bounds ha (fun _ => true) q).1
  rw [specDoubleAvg, ← mul_div_assoc,eq_div_iff hm.ne',mul_comm (ν.real _)]
  exact h.test q f

theorem specMark_real {X : Type} [MeasurableSpace X] (μ : Measure X)
    (A : Set X) (hA : MeasurableSet A) :
    (∫ x, specMark A x ∂μ) = μ.real A := integral_indicator_one hA

theorem specMark_preimage {X Y : Type} (f : X → Y) (S : Set Y) (x : X) :
    specMark (f ⁻¹' S) x = specMark S (f x) := by
  classical
  simp only [specMark,Set.indicator_apply,Set.mem_preimage]

theorem specMark_inter {X : Type} (S T : Set X) (x : X) :
    specMark (S ∩ T) x = specMark S x * specMark T x := by
  classical
  by_cases h : x ∈ S <;> simp [specMark,Set.indicator_apply,h]

theorem specConditional_mark {X : Type} [MeasurableSpace X] {Y : Type} (μ : Measure X)
    (u : X → Y) (v : Y) (A : Set X) (hA : MeasurableSet A)
    (hv : MeasurableSet (u ⁻¹' {v})) :
    (layerCond μ u v).real A =
      (∫ x, specMark A x * specMark {v} (u x) ∂μ) / μ.real (u ⁻¹' {v}) := by
  rw [layerCond_real μ u v A hA,← specMark_real μ _ (hA.inter hv)]
  simp_rw [specMark_inter, specMark_preimage]

end BilateralAnchor

open Finset

namespace BilateralAnchor

theorem specLocalSteps_nonempty {p : ℕ} [Fact p.Prime] (a b x : ZMod p) (i : Fin 3)
    (hx : x ≠ (if i = 2 then b else a)) (hsmall : p ≤ 3 → x ≠ a ∧ x ≠ b) :
    (specLocalSteps a b i x true).Nonempty := by
  rcases lt_or_ge 3 p with hp | hp
  · exact card_pos.mp ((Nat.sub_pos_of_lt hp).trans_le (specLocalSteps_lower hp a b i x hx))
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h6 : (6 : ZMod p) = 0 := by
    rw [← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff]
    interval_cases p <;> decide
  have hs : (specSlope i : ZMod p) = 0 := by
    fin_cases i
    · exact neg_eq_zero.mpr h6
    · exact h6
    · rfl
  obtain ⟨ha, hb⟩ := hsmall hp
  exact ⟨1, by simp [specLocalSteps, specAllows, hs, h6, ha, hb]⟩

/-- Lift a choice at each prime to an arbitrary, possibly non-squarefree,
modulus by taking a representative modulo its squarefree kernel. -/
theorem spec_lift_crt {q : ℕ} [NeZero q] (s : ∀ p : q.primeFactors, ZMod p.val) :
    ∃ z : ZMod q, ∀ p : q.primeFactors,
      ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property) (ZMod p.val) z = s p := by
  let R := ∏ p : q.primeFactors, p.val
  have hd : R ∣ q := by
    have he : R = ∏ p ∈ q.primeFactors, p := prod_attach q.primeFactors id
    rw [he]
    exact Nat.prod_primeFactors_dvd q
  let : NeZero R := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos q)).ne'⟩
  let e : ZMod R ≃+* (∀ p : q.primeFactors, ZMod p.val) :=
    ZMod.prodEquivPi (fun p : q.primeFactors => p.val) (by
      intro p t hpt
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.property)
        (Nat.prime_of_mem_primeFactors t.property)).mpr (fun h => hpt (Subtype.ext h)))
  refine ⟨((e.symm s).val : ZMod q), fun p => ?_⟩
  have he (n : ℕ) : e (n : ZMod R) p = (n : ZMod p.val) := by
    rw [map_natCast]
    rfl
  rw [map_natCast, ← he, ZMod.natCast_zmod_val, e.apply_symm_apply]

theorem spec_lift_select {q : ℕ} [NeZero q] (a b x : ZMod q) (i : Fin 3)
    (hx : ∀ (p : ℕ) [Fact p.Prime] (h : p ∣ q),
      let π := ZMod.castHom h (ZMod p)
      π x ≠ (if i = 2 then π b else π a) ∧ (p ≤ 3 → π x ≠ π a ∧ π x ≠ π b)) :
    ∃ s : ZMod q, ∀ (p : ℕ) [Fact p.Prime] (h : p ∣ q),
      let π := ZMod.castHom h (ZMod p)
      π s ∈ specLocalSteps (π a) (π b) i (π x) true := by
  let : ∀ p : q.primeFactors, Fact p.val.Prime :=
    fun p => ⟨Nat.prime_of_mem_primeFactors p.property⟩
  let π (p : q.primeFactors) :=
    ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property) (ZMod p.val)
  have hn (p : q.primeFactors) :
      ∃ s : ZMod p.val, s ∈ specLocalSteps (π p a) (π p b) i (π p x) true := by
    have h := hx p.val (Nat.dvd_of_mem_primeFactors p.property)
    exact specLocalSteps_nonempty _ _ _ _ h.1 h.2
  choose s hs using hn
  obtain ⟨z, hz⟩ := spec_lift_crt s
  refine ⟨z, ?_⟩
  intro p hp h
  let t : q.primeFactors := ⟨p, hp.out.mem_primeFactors' h⟩
  change π t z ∈ specLocalSteps (π t a) (π t b) i (π t x) true
  have ht : π t z = s t := hz t
  rw [ht]
  exact hs t

end BilateralAnchor

open Finset
open scoped Classical

namespace BilateralAnchor

variable {q : ℕ} [NeZero q]

/-- Recording the quotient removed by modular reduction recovers the original argument. -/
theorem spec_affine_ncard (k : ℤ) (hk : k ≠ 0) (b : ZMod q) (A : Set (ZMod q)) :
    Set.ncard {s : ZMod q | b + k*s ∈ A} ≤ k.natAbs * A.ncard := by
  have hp : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  have hc : (((range k.natAbs : Finset ℕ) : Set ℕ) ×ˢ A).ncard = k.natAbs * A.ncard := by
    rw [Set.ncard_prod, Set.ncard_coe_finset, card_range]
  rw [← hc]
  refine Set.ncard_le_ncard_of_injOn (fun s : ZMod q =>
    (k.natAbs * s.val / q, b + k*s)) ?_ ?_
  · intro s hs
    refine ⟨mem_range.mpr ?_, hs⟩
    rw [Nat.div_lt_iff_lt_mul (NeZero.pos q)]
    exact Nat.mul_lt_mul_of_pos_left s.val_lt hp
  · intro x _ y _ he
    obtain ⟨hd, ha⟩ := Prod.mk.inj he
    have h : (k : ZMod q) * x = (k : ZMod q) * y := add_left_cancel ha
    have hm : (k.natAbs : ZMod q) * x = (k.natAbs : ZMod q) * y := by
      rcases Int.natAbs_eq k with hk' | hk'
      · rwa [hk', Int.cast_natCast] at h
      · rwa [hk', Int.cast_neg, Int.cast_natCast, neg_mul, neg_mul, neg_inj] at h
    have hr : k.natAbs * x.val % q = k.natAbs * y.val % q := by
      rw [← ZMod.val_natCast, ← ZMod.val_natCast]
      simp only [Nat.cast_mul, ZMod.natCast_zmod_val, hm]
    apply ZMod.val_injective q
    apply Nat.eq_of_mul_eq_mul_left hp
    calc
      _ = k.natAbs * x.val % q + q * (k.natAbs * x.val / q) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [hr, hd, Nat.mod_add_div]

theorem spec_affine_bound (k : ℤ) (hk : k ≠ 0) (b : ZMod q) (A : Set (ZMod q)) :
    (Set.ncard {s : ZMod q | b + k*s ∈ A} : ℝ) ≤ (k.natAbs : ℝ) * (A.ncard : ℝ) := by
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr (spec_affine_ncard k hk b A)

theorem spec_affine_average (k : ℤ) (hk : k ≠ 0) (b : ZMod q) (A : Set (ZMod q)) :
    (∑ s : ZMod q, if b + k*s ∈ A then (1:ℝ) else 0) / q ≤
      (k.natAbs : ℝ) * (A.ncard / (q:ℝ)) := by
  have he : ((univ.filter fun s : ZMod q => b + k*s ∈ A) : Set (ZMod q)) =
      {s : ZMod q | b + k*s ∈ A} := by ext; simp
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← mul_div_assoc,
    ← Set.ncard_coe_finset, he]
  exact div_le_div_of_nonneg_right (spec_affine_bound k hk b A) (Nat.cast_nonneg _)

end BilateralAnchor

open Finset
open scoped Classical

namespace BilateralAnchor

noncomputable def specBad (a : specResidueGroup) : specForbidden := fun p =>
  if hp : 0 < p then
    letI : NeZero p := ⟨hp.ne'⟩
    specMod p a
  else 0

theorem specBad_eq (a : specResidueGroup) (p : ℕ) [NeZero p] :
    specBad a p = specMod p a := by
  rw [specBad, dite_eq_left (NeZero.pos p)]

def specValid (a : specResidueGroup) {q : ℕ} [NeZero q] (x : ZMod q) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (h : p ∣ q), ZMod.castHom h (ZMod p) x ≠ specMod p a

noncomputable def specUnitNorm (q : ℕ) : ℝ :=
  ∏ p ∈ q.primeFactors, (p : ℝ) / (p - 1 : ℝ)

theorem specNorm_one (q : ℕ) : 1 ≤ specUnitNorm q := by
  refine one_le_prod₀ fun p hp => ?_
  have ht : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  exact (one_le_div (sub_pos.mpr ht)).mpr (sub_le_self _ zero_le_one)

theorem specUnitNorm_one (q : ℕ) : 1 ≤ specUnitNorm q := specNorm_one q

theorem specLow_primes (k l : ℕ) : (specLow k).primeFactors = (specLow l).primeFactors := by
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero (NeZero.ne _), Nat.mem_primeFactors_of_ne_zero (NeZero.ne _)]
  exact and_congr_right fun hp => (specLow_prime hp k).trans (specLow_prime hp l).symm

theorem specValid_cast_iff (a : specResidueGroup) {q Q : ℕ} [NeZero q] [NeZero Q]
    (h : q ∣ Q) (he : q.primeFactors = Q.primeFactors) (x : ZMod Q) :
    specValid a (ZMod.castHom h (ZMod q) x) ↔ specValid a x := by
  have hc (p : ℕ) (hp : p ∣ q) :
      ZMod.castHom hp (ZMod p) (ZMod.castHom h (ZMod q) x) =
        ZMod.castHom (hp.trans h) (ZMod p) x := by
    rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast, map_natCast]
  constructor
  · intro hx p hp hd
    have hpq : p ∣ q := Nat.dvd_of_mem_primeFactors (he.symm ▸ hp.out.mem_primeFactors' hd)
    have hv := hx p hpq
    rw [hc] at hv
    exact hv
  · intro hx p hp hd
    rw [hc]
    exact hx p (hd.trans h)

theorem specValid_low (a : specResidueGroup) {k l : ℕ} (h : k ≤ l) (x : ZMod (specLow l)) :
    specValid a (ZMod.castHom (specLow_dvd h) (ZMod (specLow k)) x) ↔ specValid a x :=
  specValid_cast_iff a (specLow_dvd h) (specLow_primes k l) x

theorem specSingle_value (a : specResidueGroup) (q : ℕ) [NeZero q] (x : ZMod q) :
    specLocalProd (specSingle (specBad a)) q x = if specValid a x then specUnitNorm q else 0 := by
  unfold specLocalProd
  split
  · rename_i hv
    rw [specUnitNorm, ← prod_attach q.primeFactors (fun p => (p : ℝ) / (p - 1 : ℝ))]
    refine prod_congr rfl fun p _ => ?_
    let : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    rw [specSingle, specBad_eq, specUnit,
      ite_eq_right (hv p.val (Nat.dvd_of_mem_primeFactors p.property))]
  · rename_i hv
    unfold specValid at hv
    push Not at hv
    obtain ⟨p, hp, hd, he⟩ := hv
    let t : q.primeFactors := ⟨p, hp.out.mem_primeFactors' hd⟩
    refine prod_eq_zero (mem_attach q.primeFactors t) ?_
    change specSingle (specBad a) p (ZMod.castHom hd (ZMod p) x) = 0
    rw [specSingle, specBad_eq, specUnit, ite_eq_left he]

theorem specPair_value (a b : specResidueGroup) (q : ℕ) [NeZero q] (r s : ZMod q) :
    specLocalPair (specJointWeight (specBad a) (specBad b) (fun _ => true)) q r s =
      if specValid a (r - 6*s) ∧ specValid a (r + 6*s) ∧ specValid b r ∧ specValid 0 s
      then specUnitNorm q ^ 4 else 0 := by
  have h0 (p : ℕ) : specBad 0 p = 0 := by
    unfold specBad
    split
    · exact map_zero _
    · rfl
  have ht : specLocalPair (specJointWeight (specBad a) (specBad b) (fun _ => true)) q r s =
      specLocalProd (specSingle (specBad a)) q (r - 6*s) *
      specLocalProd (specSingle (specBad a)) q (r + 6*s) *
      specLocalProd (specSingle (specBad b)) q r *
      specLocalProd (specSingle (specBad 0)) q s := by
    unfold specLocalPair specLocalProd
    rw [← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    simp only [specSingle, h0, map_sub, map_add, map_mul, map_ofNat]
    rfl
  simp only [ht, specSingle_value]
  by_cases h₁ : specValid a (r - 6*s) <;> by_cases h₂ : specValid a (r + 6*s) <;>
    by_cases h₃ : specValid b r <;> by_cases h₄ : specValid 0 s <;>
    simp [h₁, h₂, h₃, h₄, pow_succ]

end BilateralAnchor

namespace BilateralAnchor

def specAllowed (a b : specResidueGroup) (k : ℕ) (x : ZMod (specLow k)) : Prop :=
  specValid a x ∧ ∀ (p : ℕ) [Fact p.Prime] (h : p ∣ specLow k),
    p ≤ 3 → ZMod.castHom h (ZMod p) x ≠ specMod p b

def specLowEdge (a b : specResidueGroup) (k : ℕ) (r s : ZMod (specLow k)) : Prop :=
  specValid a (r - 6*s) ∧ specValid a (r + 6*s) ∧ specValid b r ∧ specValid 0 s

end BilateralAnchor

open Finset

namespace BilateralAnchor

private theorem spec_avoid_two (a b : specResidueGroup) (h₂ : specMod 2 a = specMod 2 b)
    (p : ℕ) [hp : Fact p.Prime] :
    ∃ x : ZMod p, x ≠ specMod p a ∧ x ≠ specMod p b := by
  have hc : ({specMod p a, specMod p b} : Finset (ZMod p)).card <
      (univ : Finset (ZMod p)).card := by
    rw [card_univ, ZMod.card]
    by_cases h : p = 2
    · subst p
      simp [h₂]
    · exact card_le_two.trans_lt (lt_of_le_of_ne hp.out.two_le (Ne.symm h))
  obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card hc
  exact ⟨x, by simpa using hx⟩

theorem spec_allowed_exists (a b : specResidueGroup) (h₂ : specMod 2 a = specMod 2 b)
    (k : ℕ) : ∃ x : ZMod (specLow k), specAllowed a b k x := by
  let : ∀ p : (specLow k).primeFactors, Fact p.val.Prime :=
    fun p => ⟨Nat.prime_of_mem_primeFactors p.property⟩
  choose s hs using fun p : (specLow k).primeFactors => spec_avoid_two a b h₂ p.val
  obtain ⟨x, hx⟩ := spec_lift_crt s
  have havoid (p : ℕ) [hp : Fact p.Prime] (h : p ∣ specLow k) :
      ZMod.castHom h (ZMod p) x ≠ specMod p a ∧
      ZMod.castHom h (ZMod p) x ≠ specMod p b := by
    let t : (specLow k).primeFactors := ⟨p, hp.out.mem_primeFactors' h⟩
    have ht : ZMod.castHom h (ZMod p) x = s t := hx t
    rw [ht]
    exact hs t
  exact ⟨x, (fun p _ h => (havoid p h).1), fun p _ h _ => (havoid p h).2⟩

theorem spec_allowed_projection (a b : specResidueGroup) (k : ℕ) (x : specResidueGroup) :
    specAllowed a b k (specMod (specLow k) x) ↔
      specValid a (specMod (specLow k) x) ∧ specValid b (specMod 6 x) := by
  unfold specAllowed
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h p hp h6
    have h3 : p ≤ 3 := by
      rcases hp.out.dvd_mul.mp (show p ∣ 2 * 3 from h6) with h2 | h3
      · exact (Nat.le_of_dvd (by decide : 0 < 2) h2).trans (by decide)
      · exact Nat.le_of_dvd (by decide) h3
    have hd := (specLow_prime hp.out k).mpr (h3.trans (by decide))
    simpa only [specMod_cast] using h p hd h3
  · intro h p hp hd h3
    have h2 := hp.out.two_le
    have h6 : p ∣ 6 := by interval_cases p <;> decide
    simpa only [specMod_cast] using h p h6

end BilateralAnchor

open Finset

namespace BilateralAnchor

private theorem spec_six_zero {p : ℕ} [Fact p.Prime] (hp : p ≤ 3) :
    (6 : ZMod p) = 0 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff]
  interval_cases p <;> decide

theorem specLowEdge.nodes {a b : specResidueGroup} {k : ℕ} {r s : ZMod (specLow k)}
    (h : specLowEdge a b k r s) :
    specAllowed a b k (r - 6*s) ∧ specAllowed b a k r ∧ specAllowed a b k (r + 6*s) := by
  refine ⟨⟨h.1, ?_⟩, ⟨h.2.2.1, ?_⟩, ⟨h.2.1, ?_⟩⟩
  · intro p _ hd hp
    rw [map_sub, map_mul, map_ofNat, spec_six_zero hp, zero_mul, sub_zero]
    exact h.2.2.1 p hd
  · intro p _ hd hp
    have he := h.1 p hd
    rwa [map_sub, map_mul, map_ofNat, spec_six_zero hp, zero_mul, sub_zero] at he
  · intro p _ hd hp
    rw [map_add, map_mul, map_ofNat, spec_six_zero hp, zero_mul, add_zero]
    exact h.2.2.1 p hd

private theorem specAllowed.reflect {a b : specResidueGroup} {k : ℕ} {x : ZMod (specLow k)}
    (h : specAllowed a b k x) : specAllowed b a k (specMod (specLow k) (a+b) - x) := by
  constructor
  · intro p _ hd he
    rw [map_sub, specMod_cast, map_add] at he
    exact h.1 p hd (by linear_combination -he)
  · intro p _ hd hp he
    rw [map_sub, specMod_cast, map_add] at he
    exact h.2 p hd hp (by linear_combination -he)

theorem specAllowed_flip (a b : specResidueGroup) (k : ℕ) (x : ZMod (specLow k)) :
    specAllowed b a k (specMod (specLow k) (a+b) - x) ↔ specAllowed a b k x := by
  refine ⟨fun h => ?_, fun h => h.reflect⟩
  simpa only [add_comm b a, sub_sub_cancel] using h.reflect

/-- Every allowed node extends to an entire progression of admissible steps.
Only the residues at the primes of the base modulus affect admissibility. -/
theorem spec_low_extend (a b : specResidueGroup) (k : ℕ) (i : Fin 3) (x : ZMod (specLow k))
    (hx : if i = 2 then specAllowed b a k x else specAllowed a b k x) :
    ∃ s : ZMod (specLow k), ∀ z : ZMod (specLow k),
      let t := s + (specLow 0 : ZMod (specLow k)) * z
      specLowEdge a b k (x - specSlope i*t) t := by
  have hsel : ∀ (p : ℕ) [Fact p.Prime] (h : p ∣ specLow k),
      let π := ZMod.castHom h (ZMod p)
      π x ≠ (if i = 2 then π (specMod (specLow k) b) else π (specMod (specLow k) a)) ∧
        (p ≤ 3 → π x ≠ π (specMod (specLow k) a) ∧ π x ≠ π (specMod (specLow k) b)) := by
    intro p _ h
    dsimp only
    rw [specMod_cast, specMod_cast]
    by_cases hi : i = 2
    · rw [ite_eq_left hi] at hx ⊢
      exact ⟨hx.1 p h, fun hp => ⟨hx.2 p h hp, hx.1 p h⟩⟩
    · rw [ite_eq_right hi] at hx ⊢
      exact ⟨hx.1 p h, fun hp => ⟨hx.1 p h, hx.2 p h hp⟩⟩
  obtain ⟨s, hs⟩ := spec_lift_select (specMod (specLow k) a) (specMod (specLow k) b) x i hsel
  refine ⟨s, ?_⟩
  intro z
  let t := s + (specLow 0 : ZMod (specLow k)) * z
  let r := x - specSlope i * t
  have hl (p : ℕ) [hpr : Fact p.Prime] (h : p ∣ specLow k) :
      let π := ZMod.castHom h (ZMod p)
      specAllows (specMod p a) (specMod p b) (π r) (π t) ∧ π t ≠ 0 := by
    have ht : ZMod.castHom h (ZMod p) t = ZMod.castHom h (ZMod p) s := by
      have h0 : (specLow 0 : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff ..).mpr
          ((specLow_prime hpr.out 0).mpr ((specLow_prime hpr.out k).mp h))
      rw [show t = s + (specLow 0 : ZMod (specLow k))*z from rfl, map_add,
        map_mul, map_natCast, h0, zero_mul, add_zero]
    have he := hs p h
    dsimp only at he ⊢
    rw [specMod_cast, specMod_cast] at he
    unfold r
    rw [map_sub, map_mul, specSlope_cast, ht]
    exact ⟨(mem_filter.mp he).2.1, (mem_filter.mp he).2.2 rfl⟩
  change specLowEdge a b k r t
  refine ⟨?_, ?_, fun p _ h => (hl p h).1.2.2, ?_⟩
  · intro p _ h
    rw [map_sub, map_mul, map_ofNat]
    exact (hl p h).1.1
  · intro p _ h
    rw [map_add, map_mul, map_ofNat]
    exact (hl p h).1.2.1
  · intro p _ h
    rw [map_zero]
    exact (hl p h).2

end BilateralAnchor

open Finset MeasureTheory
open scoped Classical

namespace BilateralAnchor

variable {a b : specResidueGroup} {ρ : Measure specResidueGroup} {ν : Measure specPair}

theorem specProfile.cell_value (h : specProfile (specBad a) ρ)
    (q : ℕ) [NeZero q] (x : ZMod q) :
    ρ.real {r | specMod q r = x} = (if specValid a x then specUnitNorm q else 0) / (q : ℝ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne q)), mul_comm, ← specSingle_value]
  exact h q x

theorem specProfile.mass_one (h : specProfile (specBad a) ρ) : IsProbabilityMeasure ρ := by
  have hv : specValid a (0 : ZMod 1) := by
    intro p hp hd
    exact (hp.out.not_dvd_one hd).elim
  have ht : {r | specMod 1 r = 0} = Set.univ :=
    Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
  apply isProbabilityMeasure_iff_real.mpr
  rw [← ht, h.cell_value, ite_eq_left hv, specUnitNorm, Nat.primeFactors_one, prod_empty,
    Nat.cast_one, div_one]

theorem specProfile.cell_pos (h : specProfile (specBad a) ρ)
    (q : ℕ) [NeZero q] (x : ZMod q) (hx : specValid a x) :
    1 / (q : ℝ) ≤ ρ.real {r | specMod q r = x} := by
  rw [h.cell_value, ite_eq_left hx]
  exact div_le_div_of_nonneg_right (specNorm_one q) (Nat.cast_nonneg _)

theorem specProfile.valid_ae [IsFiniteMeasure ρ] (h : specProfile (specBad a) ρ)
    (q : ℕ) [NeZero q] : ∀ᵐ r ∂ρ, specValid a (specMod q r) := by
  have hv : ∀ᵐ r ∂ρ, ∀ x : ZMod q, specMod q r = x → specValid a x := by
    rw [ae_all_iff]
    intro x
    by_cases hx : specValid a x
    · exact Filter.Eventually.of_forall fun _ _ => hx
    have hm : ρ {r | specMod q r = x} = 0 := by
      rw [← measureReal_eq_zero_iff, h.cell_value, ite_eq_right hx, zero_div]
    rw [ae_iff]
    simpa [hx] using hm
  exact hv.mono fun _ hr => hr _ rfl

theorem specJointLaw.edge_pos (h : specJointLaw (specBad a) (specBad b) (fun _ => true) ν)
    (ha : specMod 2 a = specMod 2 b) (q : ℕ) [NeZero q] (r s : ZMod q)
    (he : specValid a (r - 6*s) ∧ specValid a (r + 6*s) ∧ specValid b r ∧ specValid 0 s) :
    0 < ν.real {p | specMod q p.1 = r ∧ specMod q p.2 = s} := by
  let f (x y : ZMod q) : ℝ := if x = r ∧ y = s then 1 else 0
  have htest : specFactorTest (specBad a) (specBad b) (fun _ => true) q f =
      specUnitNorm q ^ 4 / (q : ℝ)^2 := by
    unfold specFactorTest
    rw [sum_eq_single_of_mem r (mem_univ _)]
    · rw [sum_eq_single_of_mem s (mem_univ _)]
      · rw [specPair_value, ite_eq_left he]
        simp [f]
      · exact fun y _ hy => by simp [f, hy]
    · exact fun x _ hx => sum_eq_zero fun y _ => by simp [f, hx]
  have hm : MeasurableSet {p : specPair | specMod q p.1 = r ∧ specMod q p.2 = s} :=
    (isClosed_eq ((specMod_continuous q).comp continuous_fst) continuous_const).measurableSet.inter
      (isClosed_eq ((specMod_continuous q).comp continuous_snd) continuous_const).measurableSet
  have hab : specBad a 2 = specBad b 2 := by rw [specBad_eq, specBad_eq, ha]
  have hsum : ν.real {p | specMod q p.1 = r ∧ specMod q p.2 = s} =
      ∫ p, f (specMod q p.1) (specMod q p.2) ∂ν := by
    rw [← integral_indicator_one hm]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, f]
  rw [hsum, h.average hab, specDoubleAvg, htest]
  have hlo := inv_pos.mpr specCeil_pos
  have hu : 0 < specUnitNorm q := zero_lt_one.trans_le (specNorm_one q)
  exact mul_pos (hlo.trans_le h.lower) (div_pos
    (div_pos (pow_pos hu _) (pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) _))
    (hlo.trans_le (specFactorMass_bounds hab _ _).1))

end BilateralAnchor

open MeasureTheory
namespace BilateralAnchor

def specSame (k : ℕ) (x y : specResidueGroup) : Prop := specMod (specFine k) x = specMod (specFine k) y

noncomputable def specScale : ℝ := 12 * (specLow 0 : ℝ)

structure specCoarse (a : Bool → specResidueGroup) (ρ : Bool → Measure specResidueGroup)
    (D : ResidueData specResidueGroup) where
  same : D.same = specSame
  scale : D.K = specScale
  ac : ∀ j, D.law j ≪ ρ j
  point : ∀ k, Bool → D.V k → ZMod (specLow k)
  inj : ∀ k j, Function.Injective (point k j)
  valid : ∀ k j v, specAllowed (a j) (a (!j)) k (point k j v)
  onto : ∀ k j x, specAllowed (a j) (a (!j)) k x → ∃ v, point k j v = x
  lower : ∀ k j v, 1/(specLow k : ℝ) ≤ (D.law j).real (D.coarse k j ⁻¹' {v})
  law : ∀ k j v, layerCond (D.law j) (D.coarse k j) v =
    layerCond (ρ j) (specMod (specLow k)) (point k j v)

end BilateralAnchor

open Filter
namespace BilateralAnchor

theorem specSame_equiv (k : ℕ) : Equivalence (specSame k) :=
  ⟨fun _ => rfl,fun h => Eq.symm h,fun h g => Eq.trans h g⟩

theorem specSame_refine (i j : ℕ) (h : i ≤ j) (x y : specResidueGroup) :
    specSame j x y → specSame i x y := specMod_compatible (specFine_dvd h)

theorem specSame_closed (k : ℕ) : IsClosed {p : specResidueGroup × specResidueGroup |
    specSame k p.1 p.2} :=
  isClosed_eq ((specMod_continuous _).comp continuous_fst)
    ((specMod_continuous _).comp continuous_snd)

theorem specSame_separate (x y : specResidueGroup) (h : ∀ k, specSame k x y) : x = y := by
  apply specMod_ext
  intro q _
  obtain ⟨k,hk⟩ := (specFine_eventually q).exists
  exact specMod_compatible hk (h k)

end BilateralAnchor

open MeasureTheory
open scoped Classical

namespace BilateralAnchor

private theorem spec_cond_nested {X U V W : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (u : X → U) (i : U)
    (v : X → V) (j : V) (w : X → W) (k : W)
    (hu : 0 < μ.real (u ⁻¹' {i})) (hv : MeasurableSet (v ⁻¹' {j}))
    (hw : 0 < μ.real (w ⁻¹' {k})) (he : (v ⁻¹' {j}) ∩ (u ⁻¹' {i}) =ᵐ[μ] w ⁻¹' {k}) :
    μ.real (w ⁻¹' {k}) ≤ (layerCond μ u i).real (v ⁻¹' {j}) ∧
      layerCond (layerCond μ u i) v j = layerCond μ w k := by
  have hden := layerCond_real μ u i (v ⁻¹' {j}) hv
  rw [measureReal_congr he] at hden
  have hle : μ.real (w ⁻¹' {k}) ≤ (layerCond μ u i).real (v ⁻¹' {j}) := by
    rw [hden]
    exact le_div_self hw.le hu ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  refine ⟨hle, ?_⟩
  let : IsProbabilityMeasure (layerCond (layerCond μ u i) v j) :=
    layerCond_probability _ _ _ (hw.trans_le hle)
  let : IsProbabilityMeasure (layerCond μ w k) := layerCond_probability _ _ _ hw
  apply Measure.ext
  intro A hA
  rw [← measureReal_eq_measureReal_iff, layerCond_real _ _ _ _ hA, layerCond_real _ _ _ _ hA,
    layerCond_real _ _ _ _ (hA.inter hv), hden, Set.inter_assoc]
  have hA' : A ∩ ((v ⁻¹' {j}) ∩ (u ⁻¹' {i})) =ᵐ[μ] A ∩ (w ⁻¹' {k}) := by
    filter_upwards [he] with x hx
    exact and_congr_right fun _ => hx
  rw [measureReal_congr hA', div_div_div_cancel_right₀ hu.ne']

noncomputable def specCoarseGate (b : specResidueGroup) (x : specResidueGroup) : Bool :=
  decide (specValid b (specMod 6 x))

theorem specCoarseGate_iff (b x : specResidueGroup) :
    specCoarseGate b x = true ↔ specValid b (specMod 6 x) := decide_eq_true_iff

variable {a b : specResidueGroup} {ρ : Measure specResidueGroup} [IsFiniteMeasure ρ]

theorem specCoarseGate_pos (h : specProfile (specBad a) ρ) (ha : specMod 2 a = specMod 2 b) :
    0 < ρ.real (specCoarseGate b ⁻¹' {true}) := by
  obtain ⟨x,hx⟩ := spec_allowed_exists a b ha 0
  have ht : {r | specMod (specLow 0) r = x} ⊆ specCoarseGate b ⁻¹' {true} := by
    intro r hr
    change specMod (specLow 0) r = x at hr
    change specCoarseGate b r = true
    rw [specCoarseGate_iff]
    exact ((spec_allowed_projection a b 0 r).mp (hr.symm ▸ hx)).2
  have hn : 0 < (specLow 0 : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  exact (one_div_pos.mpr hn).trans_le ((h.cell_pos _ x hx.1).trans (measureReal_mono ht))

theorem specCoarseGate_cell (h : specProfile (specBad a) ρ) (ha : specMod 2 a = specMod 2 b)
    (k : ℕ) {V : Type} (v : specResidueGroup → V) (j : V) (x : ZMod (specLow k))
    (hv : MeasurableSet (v ⁻¹' {j})) (hx : specAllowed a b k x)
    (hf : ∀ z, specAllowed a b k (specMod (specLow k) z) →
      (v z = j ↔ specMod (specLow k) z = x)) :
    1 / (specLow k : ℝ) ≤ (layerCond ρ (specCoarseGate b) true).real (v ⁻¹' {j}) ∧
      layerCond (layerCond ρ (specCoarseGate b) true) v j =
        layerCond ρ (specMod (specLow k)) x := by
  let : IsProbabilityMeasure ρ := h.mass_one
  have he : (v ⁻¹' {j}) ∩ (specCoarseGate b ⁻¹' {true}) =ᵐ[ρ] (specMod (specLow k)) ⁻¹' {x} := by
    filter_upwards [h.valid_ae (specLow k)] with z hz
    change (v z = j ∧ specCoarseGate b z = true) ↔ specMod (specLow k) z = x
    rw [specCoarseGate_iff]
    constructor
    · exact fun hh => (hf z ((spec_allowed_projection a b k z).mpr ⟨hz, hh.2⟩)).mp hh.1
    · intro heq
      have hv' : specAllowed a b k (specMod (specLow k) z) := heq.symm ▸ hx
      exact ⟨(hf z hv').mpr heq, ((spec_allowed_projection a b k z).mp hv').2⟩
  have hn : 0 < (specLow k : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hcell := h.cell_pos _ x hx.1
  have hh := spec_cond_nested ρ (specCoarseGate b) true v j (specMod (specLow k)) x
    (specCoarseGate_pos h ha) hv ((one_div_pos.mpr hn).trans_le hcell) he
  exact ⟨hcell.trans hh.1, hh.2⟩

end BilateralAnchor

open MeasureTheory

namespace BilateralAnchor

private abbrev specCoarseLabel (a : Bool → specResidueGroup) (k : ℕ) :=
  {x : ZMod (specLow k) // specAllowed (a false) (a true) k x}

/-- The two orientations use the same labels, related by reflection. -/
private noncomputable def specCoarsePoint (a : Bool → specResidueGroup) (k : ℕ)
    (j : Bool) (v : specCoarseLabel a k) : ZMod (specLow k) :=
  if j then specMod (specLow k) (a false + a true) - v.val else v.val

private theorem specCoarsePoint_inj (a : Bool → specResidueGroup) (k : ℕ) (j : Bool) :
    Function.Injective (specCoarsePoint a k j) := by
  intro x y h
  apply Subtype.ext
  cases j
  · exact h
  · exact sub_right_injective h

private theorem specCoarsePoint_valid (a : Bool → specResidueGroup) (k : ℕ)
    (j : Bool) (v : specCoarseLabel a k) :
    specAllowed (a j) (a (!j)) k (specCoarsePoint a k j v) := by
  cases j
  · exact v.property
  · exact (specAllowed_flip (a false) (a true) k v.val).mpr v.property

private theorem specCoarsePoint_onto (a : Bool → specResidueGroup) (k : ℕ)
    (j : Bool) (x : ZMod (specLow k)) (hx : specAllowed (a j) (a (!j)) k x) :
    ∃ v, specCoarsePoint a k j v = x := by
  cases j
  · exact ⟨⟨x,hx⟩,rfl⟩
  · refine ⟨⟨_, (specAllowed_flip (a true) (a false) k x).mpr hx⟩, ?_⟩
    change specMod (specLow k) (a false + a true) -
      (specMod (specLow k) (a true + a false) - x) = x
    rw [add_comm (a true), sub_sub_cancel]

theorem specCoarse.exists_of (a : Bool → specResidueGroup)
    (ρ : Bool → Measure specResidueGroup) [∀ j, IsFiniteMeasure (ρ j)]
    (ha : specMod 2 (a false) = specMod 2 (a true))
    (hρ : ∀ j, specProfile (specBad (a j)) (ρ j)) :
    ∃ D, Nonempty (specCoarse a ρ D) := by
  have h₂ (j : Bool) : specMod 2 (a j) = specMod 2 (a (!j)) := by
    cases j
    · exact ha
    · exact ha.symm
  let : ∀ k, Nonempty (specCoarseLabel a k) := fun k =>
    ⟨⟨_, (spec_allowed_exists (a false) (a true) ha k).choose_spec⟩⟩
  let v (k : ℕ) (j : Bool) (z : specResidueGroup) :=
    Function.invFun (specCoarsePoint a k j) (specMod (specLow k) z)
  let law (j : Bool) := layerCond (ρ j) (specCoarseGate (a (!j))) true
  have hm (k : ℕ) (j : Bool) (u : specCoarseLabel a k) : MeasurableSet (v k j ⁻¹' {u}) := by
    exact ((isClosed_discrete (Function.invFun (specCoarsePoint a k j) ⁻¹' {u})).preimage
      (specMod_continuous (specLow k))).measurableSet
  have hc (k : ℕ) (j : Bool) (u : specCoarseLabel a k) :
      1 / (specLow k : ℝ) ≤ (law j).real (v k j ⁻¹' {u}) ∧
        layerCond (law j) (v k j) u =
          layerCond (ρ j) (specMod (specLow k)) (specCoarsePoint a k j u) := by
    refine specCoarseGate_cell (hρ j) (h₂ j) k (v k j) u _ (hm k j u)
      (specCoarsePoint_valid a k j u) ?_
    intro z hz
    have he : specCoarsePoint a k j (v k j z) = specMod (specLow k) z :=
      Function.invFun_eq (specCoarsePoint_onto a k j _ hz)
    rw [← he]
    exact (specCoarsePoint_inj a k j).eq_iff.symm
  have hk : 1 ≤ specScale := by
    have hh : 1 ≤ (specLow 0 : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (specLow 0))
    unfold specScale
    linarith
  let D : ResidueData specResidueGroup := {
    law := law
    prob := fun j => layerCond_probability _ _ _ (specCoarseGate_pos (hρ j) (h₂ j))
    K := specScale
    hk := hk
    same := specSame
    equiv := specSame_equiv
    refine := specSame_refine
    closed := specSame_closed
    separate := specSame_separate
    V := specCoarseLabel a
    finite := fun _ => inferInstance
    coarse := v
    meas := hm
    pos := fun k j u => (one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos (specLow k)))).trans_le
      (hc k j u).1 }
  refine ⟨D, ⟨⟨rfl, rfl, ?_, specCoarsePoint a, specCoarsePoint_inj a, specCoarsePoint_valid a,
    specCoarsePoint_onto a, fun k j u => (hc k j u).1, fun k j u => (hc k j u).2⟩⟩⟩
  intro j
  exact Measure.absolutelyContinuous_restrict.smul_left _

end BilateralAnchor

open Finset MeasureTheory
open scoped Classical

namespace BilateralAnchor

variable {a : Bool → specResidueGroup} {ρ : Bool → Measure specResidueGroup}
    {D : ResidueData specResidueGroup}

/-- Control single label fibres by the size of the affine kernel, then sum
the singletons to dominate every label event. -/
private theorem specCoarse.affine_bound (h : specCoarse a ρ D) (k : ℕ) (i : Bool)
    [MeasurableSpace (ZMod (specLow k))] [MeasurableSingletonClass (ZMod (specLow k))]
    (p : ZMod (specLow k) → D.V k)
    (hp : ∃ (x : ZMod (specLow k)) (m : ℤ), m ≠ 0 ∧ m.natAbs ≤ 12 * specLow 0 ∧
      ∀ z, h.point k i (p z) = x + m*z) :
    ∀ S, (blockProb (ZMod (specLow k))).real (p ⁻¹' S) ≤
      D.K * (D.law i).real (D.coarse k i ⁻¹' S) := by
  let : Finite (D.V k) := D.finite k
  let : IsProbabilityMeasure (D.law i) := D.prob i
  obtain ⟨x, m, hm, hm', he⟩ := hp
  refine layer_domination _ _ _ _ (D.meas k i) (fun _ => (Set.toFinite _).measurableSet) ?_
  intro v
  have hs : p ⁻¹' {v} ⊆ {z : ZMod (specLow k) | x + m*z ∈ ({h.point k i v} : Set _)} := by
    intro z hz
    change p z = v at hz
    change x + m*z = h.point k i v
    rw [← he, hz]
  have hcard : (p ⁻¹' {v}).ncard ≤ m.natAbs := by
    have hc := spec_affine_ncard m hm x {h.point k i v}
    rw [Set.ncard_singleton, mul_one] at hc
    exact (Set.ncard_le_ncard hs).trans hc
  have hc : ((p ⁻¹' {v}).ncard : ℝ) ≤ D.K := by
    rw [h.scale, specScale]
    exact_mod_cast hcard.trans hm'
  have hset : ((univ.filter fun z => z ∈ p ⁻¹' {v}) : Set (ZMod (specLow k))) =
      p ⁻¹' {v} := by ext; simp
  rw [blockProb_real, ZMod.card, ← Set.ncard_coe_finset, hset]
  calc
    _ ≤ D.K / specLow k := div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)
    _ = D.K * (1 / (specLow k : ℝ)) := by rw [← mul_div_assoc, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.lower k i v) (zero_le_one.trans D.hk)

/-- A uniform parameter gives the required coupling when both label points
are affine with bounded nonzero integer slopes. -/
theorem specCoarse.affine_reach (h : specCoarse a ρ D) (k : ℕ) (i j : Bool)
    (P : D.V k → D.V k → Prop) (p q : ZMod (specLow k) → D.V k)
    (hP : ∀ z, P (p z) (q z))
    (hp : ∃ (x : ZMod (specLow k)) (m : ℤ), m ≠ 0 ∧ m.natAbs ≤ 12 * specLow 0 ∧
      ∀ z, h.point k i (p z) = x + m*z)
    (hq : ∃ (y : ZMod (specLow k)) (n : ℤ), n ≠ 0 ∧ n.natAbs ≤ 12 * specLow 0 ∧
      ∀ z, h.point k j (q z) = y + n*z) :
    layerReach D.K (D.law i) (D.law j) (D.coarse k i) (D.coarse k j) P := by
  let : MeasurableSpace (ZMod (specLow k)) := ⊤
  let : MeasurableSingletonClass (ZMod (specLow k)) := ⟨fun _ => trivial⟩
  exact ⟨ZMod (specLow k), inferInstance, blockProb _, inferInstance, p, q,
    h.affine_bound k i p hp, h.affine_bound k j q hq, Filter.Eventually.of_forall hP⟩

end BilateralAnchor

open MeasureTheory

namespace BilateralAnchor.specCoarse

variable {a : Bool → specResidueGroup} {ρ : Bool → Measure specResidueGroup}
    {D : ResidueData specResidueGroup} (h : specCoarse a ρ D)

private theorem point_affine {k : ℕ} (f : ZMod (specLow k) → ZMod (specLow k))
    (x s : ZMod (specLow k)) (m : ℤ) (hm : m ≠ 0) (hm' : m.natAbs ≤ 12)
    (hf : ∀ z, f z = x + m * (s + (specLow 0 : ZMod (specLow k)) * z)) :
    ∃ (y : ZMod (specLow k)) (n : ℤ), n ≠ 0 ∧ n.natAbs ≤ 12 * specLow 0 ∧
      ∀ z, f z = y + n*z := by
  refine ⟨x + m*s, m*(specLow 0 : ℤ), mul_ne_zero hm
    (Int.natCast_ne_zero.mpr (NeZero.ne _)), ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_right _ hm'
  · intro z
    rw [hf, Int.cast_mul, Int.cast_natCast]
    ring

private theorem progressions (k : ℕ) (b c : Bool) (P : D.V k → D.V k → Prop)
    (x s : ZMod (specLow k)) (m n : ℤ) (hm : m ≠ 0) (hm' : m.natAbs ≤ 12)
    (hn : n ≠ 0) (hn' : n.natAbs ≤ 12)
    (hp : ∀ z : ZMod (specLow k), let t := s + (specLow 0 : ZMod (specLow k))*z
      ∃ i j, P i j ∧ h.point k b i = x + m*t ∧ h.point k c j = x + n*t) :
    layerReach D.K (D.law b) (D.law c) (D.coarse k b) (D.coarse k c) P := by
  dsimp only at hp
  choose u v hu using hp
  exact h.affine_reach k b c P u v (fun z => (hu z).1)
    (point_affine _ x s m hm hm' (fun z => (hu z).2.1))
    (point_affine _ x s n hn hn' (fun z => (hu z).2.2))

/-- Fix each of the three labels in turn. The two remaining residues run
through progressions with slopes of absolute value six or twelve, in
units of the base modulus. -/
theorem reach (k : ℕ) (b : Bool) (P : D.V k → D.V k → D.V k → Prop)
    (hp : ∀ (r s : ZMod (specLow k)), specLowEdge (a b) (a (!b)) k r s →
      ∀ i j l, h.point k b i = r - 6*s → h.point k (!b) j = r →
        h.point k b l = r + 6*s → P i j l) :
    let u := D.coarse k b
    let v := D.coarse k (!b)
    let ν := D.law b
    let ξ := D.law (!b)
    (∀ i, layerReach D.K ξ ν v u (P i)) ∧
      (∀ j, layerReach D.K ν ν u u (fun i l => P i j l)) ∧
      (∀ l, layerReach D.K ν ξ u v (fun i j => P i j l)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    let x := h.point k b i
    obtain ⟨s, hs⟩ := spec_low_extend (a b) (a (!b)) k 0 x (by simpa using h.valid k b i)
    refine h.progressions k (!b) b (P i) x s 6 12
      (by decide) (by decide) (by decide) (by decide) ?_
    intro z
    let t := s + (specLow 0 : ZMod (specLow k))*z
    let r := x - (-6)*t
    have he : specLowEdge (a b) (a (!b)) k r t := hs z
    obtain ⟨j, hj⟩ := h.onto k (!b) r (by simpa only [Bool.not_not] using he.nodes.2.1)
    obtain ⟨l, hl⟩ := h.onto k b (r + 6*t) he.nodes.2.2
    refine ⟨j,l,hp r t he i j l ?_ hj hl, ?_, ?_⟩
    · change x = x - (-6)*t - 6*t
      ring
    · rw [hj, Int.cast_ofNat]
      change x - (-6)*t = x + 6*t
      ring
    · rw [hl, Int.cast_ofNat]
      change x - (-6)*t + 6*t = x + 12*t
      ring
  · intro j
    let x := h.point k (!b) j
    obtain ⟨s, hs⟩ := spec_low_extend (a b) (a (!b)) k 2 x (by simpa using h.valid k (!b) j)
    refine h.progressions k b b (fun i l => P i j l) x s (-6) 6
      (by decide) (by decide) (by decide) (by decide) ?_
    intro z
    let t := s + (specLow 0 : ZMod (specLow k))*z
    have he : specLowEdge (a b) (a (!b)) k x t := by
      have ht : specLowEdge (a b) (a (!b)) k (x - 0*t) t := hs z
      rwa [zero_mul, sub_zero] at ht
    obtain ⟨i, hi⟩ := h.onto k b (x - 6*t) he.nodes.1
    obtain ⟨l, hl⟩ := h.onto k b (x + 6*t) he.nodes.2.2
    refine ⟨i,l,hp x t he i j l hi rfl hl, ?_, ?_⟩
    · rw [hi, Int.cast_neg, Int.cast_ofNat]
      change x - 6*t = x + (-6)*t
      ring
    · rw [hl, Int.cast_ofNat]
  · intro l
    let x := h.point k b l
    obtain ⟨s, hs⟩ := spec_low_extend (a b) (a (!b)) k 1 x (by simpa using h.valid k b l)
    refine h.progressions k b (!b) (fun i j => P i j l) x s (-12) (-6)
      (by decide) (by decide) (by decide) (by decide) ?_
    intro z
    let t := s + (specLow 0 : ZMod (specLow k))*z
    let r := x - 6*t
    have he : specLowEdge (a b) (a (!b)) k r t := hs z
    obtain ⟨i, hi⟩ := h.onto k b (r - 6*t) he.nodes.1
    obtain ⟨j, hj⟩ := h.onto k (!b) r (by simpa only [Bool.not_not] using he.nodes.2.1)
    refine ⟨i,j,hp r t he i j l hi hj ?_, ?_, ?_⟩
    · exact (sub_add_cancel x (6*t)).symm
    · rw [hi, Int.cast_neg, Int.cast_ofNat]
      change x - 6*t - 6*t = x + (-12)*t
      ring
    · rw [hj, Int.cast_neg, Int.cast_ofNat]
      change x - 6*t = x + (-6)*t
      ring

end BilateralAnchor.specCoarse

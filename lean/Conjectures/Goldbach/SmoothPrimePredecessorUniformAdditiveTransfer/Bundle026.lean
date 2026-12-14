import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section
namespace SmoothPred.M6Elimination

variable {R : Type*} [CommRing R]

private theorem scaled_inverse_pair (x y : Rˣ) :
    ((↑x⁻¹ : R) + (↑y⁻¹ : R)) * ((x : R) * (y : R)) = (x : R) + (y : R) := by
  calc
    _ = ((↑x⁻¹ : R) * (x : R)) * (y : R) +
        ((↑y⁻¹ : R) * (y : R)) * (x : R) := by ring
    _ = _ := by rw [x.inv_mul, y.inv_mul, one_mul, one_mul, add_comm]



theorem unit_add_inv_add_elimination (x y z w : Rˣ)
    (hs : (x : R) + (y : R) = (z : R) + (w : R))
    (hi : (↑x⁻¹ : R) + (↑y⁻¹ : R) = (↑z⁻¹ : R) + (↑w⁻¹ : R)) :
    ((x : R) + (y : R)) * ((x : R) - (z : R)) * ((y : R) - (z : R)) = 0 := by
  have hprod : ((x : R) + (y : R)) * ((z : R) * (w : R)) =
      ((z : R) + (w : R)) * ((x : R) * (y : R)) := by
    calc
      _ = (((↑x⁻¹ : R) + (↑y⁻¹ : R)) * ((x : R) * (y : R))) *
          ((z : R) * (w : R)) := by rw [scaled_inverse_pair]
      _ = (((↑z⁻¹ : R) + (↑w⁻¹ : R)) * ((x : R) * (y : R))) *
          ((z : R) * (w : R)) := by rw [hi]
      _ = (((↑z⁻¹ : R) + (↑w⁻¹ : R)) * ((z : R) * (w : R))) *
          ((x : R) * (y : R)) := by ring
      _ = _ := by rw [scaled_inverse_pair]
  have hw : (w : R) = (x : R) + (y : R) - (z : R) := by
    rw [hs]
    ring
  rw [← hs] at hprod
  calc
    _ = ((x : R) + (y : R)) * ((x : R) * (y : R)) -
        ((x : R) + (y : R)) * ((z : R) * ((x : R) + (y : R) - (z : R))) := by ring
    _ = ((x : R) + (y : R)) * ((x : R) * (y : R)) -
        ((x : R) + (y : R)) * ((z : R) * (w : R)) := by rw [← hw]
    _ = 0 := sub_eq_zero.mpr hprod.symm





theorem split_modular_product (n a b c : ℕ)
    (h : (a : ZMod n) * (b : ZMod n) * (c : ZMod n) = 0) :
    ∃ n₁ n₂ n₃ : ℕ, n = n₁ * n₂ * n₃ ∧ n₁ ∣ a ∧ n₂ ∣ b ∧ n₃ ∣ c := by
  have hd : n ∣ a*b*c := (ZMod.natCast_eq_zero_iff (a*b*c) n).mp
    (by simpa only [Nat.cast_mul] using h)
  obtain ⟨m, n₃, hm, h₃, heq⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨n₁, n₂, h₁, h₂, hm'⟩ := exists_dvd_and_dvd_of_dvd_mul hm
  exact ⟨n₁, n₂, n₃, by rw [heq, hm'], h₁, h₂, h₃⟩

private theorem double_eq_two_choices {n : ℕ} [NeZero n] {z z₀ : ZMod n}
    (h : (2 : ZMod n) * z = 2 * z₀) :
    z = z₀ ∨ z = z₀ + ((n/2 : ℕ) : ZMod n) := by
  let t := z-z₀
  have ht : (2 : ZMod n)*t = 0 := by dsimp [t]; rw [mul_sub, h, sub_self]
  have hcast : ((2*t.val : ℕ) : ZMod n) = 0 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] using ht
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff (2*t.val) n).mp hcast
  have hv := ZMod.val_lt t
  have hklt : k < 2 := by
    by_contra! hh
    have hle := Nat.mul_le_mul_left n hh
    omega
  have hv' : t.val = 0 ∨ t.val = n/2 := by
    have hk01 : k=0 ∨ k=1 := by omega
    rcases hk01 with rfl | rfl
    · left
      rw [Nat.mul_zero] at hk
      omega
    · right
      rw [Nat.mul_one] at hk
      omega
  rcases hv' with h₀ | h₁
  · left
    have ht₀ : t = 0 := by
      simpa only [h₀, Nat.cast_zero] using (ZMod.natCast_zmod_val t).symm
    exact sub_eq_zero.mp ht₀
  · right
    have ht₁ : t = ((n/2 : ℕ) : ZMod n) := by
      simpa only [h₁] using (ZMod.natCast_zmod_val t).symm
    calc
      z = t+z₀ := (sub_add_cancel z z₀).symm
      _ = _ := by rw [ht₁, add_comm]

def forms (p : R × R × R) : R × R × R :=
  (p.1+p.2.1, p.1-p.2.2, p.2.1-p.2.2)

private theorem same_forms_two_choices {n : ℕ} [NeZero n]
    {p q : ZMod n × ZMod n × ZMod n} (h : forms p = forms q) :
    p = q ∨ p = (q.1 + ((n/2 : ℕ) : ZMod n),
      q.2.1 + ((n/2 : ℕ) : ZMod n), q.2.2 + ((n/2 : ℕ) : ZMod n)) := by
  have ha : p.1+p.2.1 = q.1+q.2.1 := congrArg Prod.fst h
  have hb : p.1-p.2.2 = q.1-q.2.2 := congrArg (fun xyz => xyz.2.1) h
  have hc : p.2.1-p.2.2 = q.2.1-q.2.2 := congrArg (fun xyz => xyz.2.2) h
  have hd : (2 : ZMod n)*p.2.2 = 2*q.2.2 := by
    calc
      _ = (p.1+p.2.1)-(p.1-p.2.2)-(p.2.1-p.2.2) := by ring
      _ = (q.1+q.2.1)-(q.1-q.2.2)-(q.2.1-q.2.2) := by rw [ha, hb, hc]
      _ = _ := by ring
  have h₁ : p.1 = q.1+(p.2.2-q.2.2) := by
    calc
      _ = p.1-p.2.2+p.2.2 := by ring
      _ = _ := by rw [hb]; ring
  have h₂ : p.2.1 = q.2.1+(p.2.2-q.2.2) := by
    calc
      _ = p.2.1-p.2.2+p.2.2 := by ring
      _ = _ := by rw [hc]; ring
  rcases double_eq_two_choices hd with hz | hz
  · exact Or.inl (Prod.ext (by simpa [hz] using h₁) (Prod.ext (by simpa [hz] using h₂) hz))
  · refine Or.inr (Prod.ext (h₁.trans ?_) (Prod.ext (h₂.trans ?_) hz))
    · rw [hz]; ring
    · rw [hz]; ring



theorem forms_fiber_card_le_two {n : ℕ} [NeZero n] (r : ZMod n × ZMod n × ZMod n) :
    ((Finset.univ : Finset (ZMod n × ZMod n × ZMod n)).filter (fun p => forms p = r)).card ≤ 2 := by
  let S := (Finset.univ : Finset (ZMod n × ZMod n × ZMod n)).filter (fun p => forms p = r)
  change S.card ≤ 2
  by_cases hS : S.Nonempty
  · obtain ⟨q,hq⟩ := hS
    have hqr : forms q = r := (Finset.mem_filter.mp hq).2
    let q' := (q.1 + ((n/2 : ℕ) : ZMod n),
      q.2.1 + ((n/2 : ℕ) : ZMod n), q.2.2 + ((n/2 : ℕ) : ZMod n))
    have hsub : S ⊆ {q,q'} := by
      intro p hp
      have hpr : forms p = r := (Finset.mem_filter.mp hp).2
      rcases same_forms_two_choices (hpr.trans hqr.symm) with h | h
      · rw [h]
        exact Finset.mem_insert_self _ _
      · rw [show p = q' from h]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    decide



end SmoothPred.M6Elimination

namespace SmoothPred.M6Elimination

open scoped BigOperators

def residueMultiples (n d : ℕ) [NeZero n] : Finset (ZMod n) :=
  Finset.univ.filter (fun z => d ∣ z.val)

theorem card_residueMultiples_le {n d k : ℕ} [NeZero n] (hn : n = d*k) :
    (residueMultiples n d).card ≤ k := by
  have hnpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hdpos : 0 < d := Nat.pos_of_mul_pos_right (hn ▸ hnpos)
  rw [← Finset.card_range k]
  apply Finset.card_le_card_of_injOn (fun (z : ZMod n) => z.val/d)
  · intro z _
    change z.val / d ∈ Finset.range k
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hdpos).mpr
    simpa only [← hn, Nat.mul_comm k d] using ZMod.val_lt z
  · intro x hx y hy hxy
    change x.val/d = y.val/d at hxy
    change x ∈ residueMultiples n d at hx
    change y ∈ residueMultiples n d at hy
    have hd₁ : d ∣ x.val := (Finset.mem_filter.mp hx).2
    have hd₂ : d ∣ y.val := (Finset.mem_filter.mp hy).2
    apply ZMod.val_injective n
    calc
      x.val = (x.val/d)*d := (Nat.div_mul_cancel hd₁).symm
      _ = (y.val/d)*d := by rw [hxy]
      _ = y.val := Nat.div_mul_cancel hd₂

def factorTargets (n d₁ d₂ d₃ : ℕ) [NeZero n] : Finset (ZMod n × ZMod n × ZMod n) :=
  residueMultiples n d₁ ×ˢ (residueMultiples n d₂ ×ˢ residueMultiples n d₃)



theorem fixed_factor_triple_count {n d₁ d₂ d₃ : ℕ} [NeZero n]
    (hn : n = d₁*d₂*d₃) :
    ((Finset.univ : Finset (ZMod n × ZMod n × ZMod n)).filter
      (fun p => forms p ∈ factorTargets n d₁ d₂ d₃)).card ≤ 2*n^2 := by
  let T := factorTargets n d₁ d₂ d₃
  let S := (Finset.univ : Finset (ZMod n × ZMod n × ZMod n)).filter
    (fun p => forms p ∈ T)
  have hST : (S : Set (ZMod n × ZMod n × ZMod n)).MapsTo forms T := by
    intro p hp
    change p ∈ S at hp
    exact (Finset.mem_filter.mp hp).2
  have hcount : S.card ≤ 2*T.card := by
    calc
      S.card = ∑ r ∈ T, (S.filter (fun p => forms p = r)).card :=
        Finset.card_eq_sum_card_fiberwise hST
      _ ≤ ∑ _r ∈ T, 2 := by
        apply Finset.sum_le_sum
        intro r _
        refine le_trans (Finset.card_le_card ?_) (forms_fiber_card_le_two r)
        intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      _ = _ := by simp [Nat.mul_comm]
  have h₁ : (residueMultiples n d₁).card ≤ d₂*d₃ := card_residueMultiples_le (by
    simpa only [Nat.mul_assoc] using hn)
  have h₂ : (residueMultiples n d₂).card ≤ d₁*d₃ := card_residueMultiples_le (by
    simpa only [Nat.mul_assoc, mul_left_comm] using hn)
  have h₃ : (residueMultiples n d₃).card ≤ d₁*d₂ := card_residueMultiples_le (by
    simpa only [mul_comm d₃ (d₁*d₂)] using hn)
  calc
    _ = S.card := rfl
    _ ≤ 2*T.card := hcount
    _ ≤ 2*((d₂*d₃)*((d₁*d₃)*(d₁*d₂))) := by
      apply Nat.mul_le_mul_left
      simp only [T, factorTargets, Finset.card_product]
      exact Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ h₃)
    _ = 2*n^2 := by rw [hn]; ring



def divisorTriples (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (n+1) ×ˢ (Finset.range (n+1) ×ˢ Finset.range (n+1))).filter
    (fun d => n = d.1*d.2.1*d.2.2)



theorem product_zero_forms_count (n : ℕ) [NeZero n] :
    ((Finset.univ : Finset (ZMod n × ZMod n × ZMod n)).filter
      (fun p => (forms p).1 * (forms p).2.1 * (forms p).2.2 = 0)).card ≤
      (divisorTriples n).card * (2*n^2) := by
  let S := (Finset.univ : Finset (ZMod n × ZMod n × ZMod n)).filter
    (fun p => (forms p).1 * (forms p).2.1 * (forms p).2.2 = 0)
  let C (d : ℕ × ℕ × ℕ) := (Finset.univ : Finset (ZMod n × ZMod n × ZMod n)).filter
    (fun p => forms p ∈ factorTargets n d.1 d.2.1 d.2.2)
  have hnpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hsub : S ⊆ (divisorTriples n).biUnion C := by
    intro p hp
    have hz := (Finset.mem_filter.mp hp).2
    have hc : ((forms p).1.val : ZMod n) * ((forms p).2.1.val : ZMod n) *
        ((forms p).2.2.val : ZMod n) = 0 := by
      simp only [ZMod.natCast_zmod_val]
      exact hz
    obtain ⟨d₁,d₂,d₃,heq,h₁,h₂,h₃⟩ := split_modular_product _ _ _ _ hc
    have hd₁ : d₁ ∣ n := by
      rw [heq]
      exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right d₁ d₂) d₃
    have hd₂ : d₂ ∣ n := by
      rw [heq]
      exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left d₂ d₁) d₃
    have hd₃ : d₃ ∣ n := by
      rw [heq]
      exact Nat.dvd_mul_left d₃ (d₁*d₂)
    have hr {d : ℕ} (hd : d ∣ n) : d ∈ Finset.range (n+1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hnpos hd))
    have hD : (d₁,d₂,d₃) ∈ divisorTriples n := by
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hr hd₁, Finset.mem_product.mpr ⟨hr hd₂, hr hd₃⟩⟩, heq⟩
    refine Finset.mem_biUnion.mpr ⟨(d₁,d₂,d₃),hD,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁⟩,?_⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₂⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₃⟩⟩
  calc
    _ = S.card := rfl
    _ ≤ ((divisorTriples n).biUnion C).card := Finset.card_le_card hsub
    _ ≤ ∑ d ∈ divisorTriples n, (C d).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ divisorTriples n, 2*n^2 := by
      exact Finset.sum_le_sum (fun d hd => fixed_factor_triple_count (Finset.mem_filter.mp hd).2)
    _ = _ := by simp


end SmoothPred.M6Elimination

end


section
namespace SmoothPred.M6Elimination

abbrev UnitQuad (n : ℕ) :=
  (ZMod n)ˣ × (ZMod n)ˣ × (ZMod n)ˣ × (ZMod n)ˣ

def unitMomentLocus (n : ℕ) [NeZero n] : Finset (UnitQuad n) :=
  Finset.univ.filter fun p =>
    ((p.1 : ZMod n)+(p.2.1 : ZMod n) = (p.2.2.1 : ZMod n)+(p.2.2.2 : ZMod n)) ∧
    (((↑(p.1⁻¹) : ZMod n)+(↑(p.2.1⁻¹) : ZMod n)) =
      (↑(p.2.2.1⁻¹) : ZMod n)+(↑(p.2.2.2⁻¹) : ZMod n))



theorem unit_moment_locus_count (n : ℕ) [NeZero n] :
    (unitMomentLocus n).card ≤ (divisorTriples n).card * (2*n^2) := by
  let F (p : UnitQuad n) : ZMod n × ZMod n × ZMod n :=
    (p.1, p.2.1, p.2.2.1)
  let T := (Finset.univ : Finset (ZMod n × ZMod n × ZMod n)).filter
    (fun p => (forms p).1 * (forms p).2.1 * (forms p).2.2 = 0)
  have hc : (unitMomentLocus n).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn F
    · intro p hp
      change p ∈ unitMomentLocus n at hp
      obtain ⟨hs,hi⟩ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        unit_add_inv_add_elimination p.1 p.2.1 p.2.2.1 p.2.2.2 hs hi⟩
    · intro p hp q hq h
      change p ∈ unitMomentLocus n at hp
      change q ∈ unitMomentLocus n at hq
      have e₁ : (p.1 : ZMod n) = (q.1 : ZMod n) := congrArg Prod.fst h
      have e₂ : (p.2.1 : ZMod n) = (q.2.1 : ZMod n) := congrArg (fun x => x.2.1) h
      have e₃ : (p.2.2.1 : ZMod n) = (q.2.2.1 : ZMod n) := congrArg (fun x => x.2.2) h
      have hp' := (Finset.mem_filter.mp hp).2.1
      have hq' := (Finset.mem_filter.mp hq).2.1
      rw [e₁,e₂,e₃,hq'] at hp'
      have e₄ : (p.2.2.2 : ZMod n) = (q.2.2.2 : ZMod n) :=
        (add_left_cancel hp').symm
      exact Prod.ext (Units.ext e₁)
        (Prod.ext (Units.ext e₂) (Prod.ext (Units.ext e₃) (Units.ext e₄)))
  exact hc.trans (product_zero_forms_count n)


end SmoothPred.M6Elimination

end


section
namespace SmoothPred.M6Elimination

open scoped BigOperators
open Finset

noncomputable section

variable {n : ℕ} [NeZero n]

def wave (a : ZMod n) : ℂ := ZMod.stdAddChar a

theorem star_wave (a : ZMod n) : star (wave a) = wave (-a) := by
  have hn : 0 < ringChar (ZMod n) := by
    rw [ZMod.ringChar_zmod_n]
    exact Nat.pos_of_ne_zero (NeZero.ne n)
  change (starRingEnd ℂ) (ZMod.stdAddChar a) = ZMod.stdAddChar (-a)
  rw [AddChar.starComp_apply hn, AddChar.inv_apply]

theorem wave_add (a b : ZMod n) : wave (a+b) = wave a * wave b :=
  AddChar.map_add_eq_mul _ _ _

theorem wave_sum_mul (t : ZMod n) :
    (∑ a : ZMod n, wave (a*t)) = if t = 0 then (n : ℂ) else 0 := by
  simpa only [wave, ZMod.card, Nat.cast_ite, Nat.cast_zero] using
    AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar n)

theorem wave_orthogonality_two (s t : ZMod n) :
    (∑ a : ZMod n, ∑ b : ZMod n, wave (a*s+b*t)) =
      if s = 0 ∧ t = 0 then (n : ℂ)^2 else 0 := by
  simp only [wave_add, ← Finset.mul_sum, ← Finset.sum_mul, wave_sum_mul]
  by_cases hs : s = 0 <;> by_cases ht : t = 0 <;> simp [hs,ht,pow_two]

def sumDiff (p : UnitQuad n) : ZMod n :=
  (p.1 : ZMod n)+(p.2.1 : ZMod n)-((p.2.2.1 : ZMod n)+(p.2.2.2 : ZMod n))

def invDiff (p : UnitQuad n) : ZMod n :=
  (↑(p.1⁻¹) : ZMod n)+(↑(p.2.1⁻¹) : ZMod n)-
    ((↑(p.2.2.1⁻¹) : ZMod n)+(↑(p.2.2.2⁻¹) : ZMod n))

theorem mem_unitMomentLocus_iff (p : UnitQuad n) :
    p ∈ unitMomentLocus n ↔ sumDiff p = 0 ∧ invDiff p = 0 := by
  simp only [unitMomentLocus, Finset.mem_filter, Finset.mem_univ, true_and,
    sumDiff, invDiff, sub_eq_zero]

def twistTerm (χ : (ZMod n)ˣ → ℂ) (A B : ZMod n) (u : (ZMod n)ˣ) : ℂ :=
  χ u * wave (A*(u : ZMod n)+B*(↑u⁻¹ : ZMod n))

def twistSum (χ : (ZMod n)ˣ → ℂ) (A B : ZMod n) : ℂ := ∑ u, twistTerm χ A B u

def momentWeight (χ : (ZMod n)ˣ → ℂ) (p : UnitQuad n) : ℂ :=
  χ p.1 * χ p.2.1 * (star (χ p.2.2.1) * star (χ p.2.2.2))

private theorem four_term (χ : (ZMod n)ˣ → ℂ) (A B : ZMod n) (p : UnitQuad n) :
    twistTerm χ A B p.1 * twistTerm χ A B p.2.1 *
      (star (twistTerm χ A B p.2.2.1) * star (twistTerm χ A B p.2.2.2)) =
    momentWeight χ p * wave (A*sumDiff p+B*invDiff p) := by
  unfold twistTerm momentWeight
  simp only [star_mul, star_wave]
  have hphase : A*sumDiff p+B*invDiff p =
      ((A*(p.1 : ZMod n)+B*(↑(p.1⁻¹) : ZMod n))+
       (A*(p.2.1 : ZMod n)+B*(↑(p.2.1⁻¹) : ZMod n)))+
      ((-(A*(p.2.2.1 : ZMod n)+B*(↑(p.2.2.1⁻¹) : ZMod n)))+
       (-(A*(p.2.2.2 : ZMod n)+B*(↑(p.2.2.2⁻¹) : ZMod n)))) := by
    unfold sumDiff invDiff
    ring
  rw [hphase]
  simp only [wave_add]
  ring

private theorem cast_norm_four (z : ℂ) :
    ((‖z‖^4 : ℝ) : ℂ) = z*z*(star z*star z) := by
  calc
    _ = (((‖z‖^2 : ℝ) : ℂ))^2 := by push_cast; ring
    _ = (star z*z)^2 := by rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
    _ = _ := by ring

private def reverseQuad (α : Type*) :
    (α × α × α × α) ≃ (α × α × α × α) where
  toFun p := (p.2.2.2,p.2.2.1,p.2.1,p.1)
  invFun p := (p.2.2.2,p.2.2.1,p.2.1,p.1)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem fourth_frequency_expansion (χ : (ZMod n)ˣ → ℂ) (A B : ZMod n) :
    ((‖twistSum χ A B‖^4 : ℝ) : ℂ) =
      ∑ p : UnitQuad n, momentWeight χ p * wave (A*sumDiff p+B*invDiff p) := by
  let F (p : UnitQuad n) := momentWeight χ p * wave (A*sumDiff p+B*invDiff p)
  calc
    _ = ∑ p : UnitQuad n, F (reverseQuad _ p) := by
      rw [cast_norm_four, twistSum]
      simp only [star_sum, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      exact Fintype.sum_congr _ _ (fun x => Fintype.sum_congr _ _
        (fun y => Fintype.sum_congr _ _ (fun z => Fintype.sum_congr _ _
          (fun w => four_term χ A B (w,z,y,x)))))
    _ = ∑ p, F p := Fintype.sum_equiv (reverseQuad _) _ _ (fun _ => rfl)



theorem exact_fourth_moment (χ : (ZMod n)ˣ → ℂ) :
    (∑ A : ZMod n, ∑ B : ZMod n, ((‖twistSum χ A B‖^4 : ℝ) : ℂ)) =
      (n : ℂ)^2 * ∑ p ∈ unitMomentLocus n, momentWeight χ p := by
  simp_rw [fourth_frequency_expansion]
  have hswap (A : ZMod n) :
      (∑ B : ZMod n, ∑ p : UnitQuad n,
        momentWeight χ p * wave (A*sumDiff p+B*invDiff p)) =
      ∑ p : UnitQuad n, ∑ B : ZMod n,
        momentWeight χ p * wave (A*sumDiff p+B*invDiff p) := Finset.sum_comm

  simp_rw [hswap]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, wave_orthogonality_two]
  simp only [mul_ite, mul_zero, ← Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr
  · ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_unitMomentLocus_iff]
  · intro p _
    exact mul_comm _ _

private theorem norm_momentWeight_le (χ : (ZMod n)ˣ → ℂ)
    (hχ : ∀ u, ‖χ u‖ ≤ 1) (p : UnitQuad n) : ‖momentWeight χ p‖ ≤ 1 := by
  simp only [momentWeight, norm_mul, norm_star]
  have h₁ : ‖χ p.1‖ * ‖χ p.2.1‖ ≤ 1 := by
    simpa only [one_mul] using mul_le_mul (hχ p.1) (hχ p.2.1) (norm_nonneg _) zero_le_one
  have h₂ : ‖χ p.2.2.1‖ * ‖χ p.2.2.2‖ ≤ 1 := by
    simpa only [one_mul] using mul_le_mul (hχ p.2.2.1) (hχ p.2.2.2) (norm_nonneg _) zero_le_one
  simpa only [one_mul] using mul_le_mul h₁ h₂ (by positivity) zero_le_one



theorem fourth_moment_count_bound (χ : (ZMod n)ˣ → ℂ) (hχ : ∀ u, ‖χ u‖ ≤ 1) :
    (∑ A : ZMod n, ∑ B : ZMod n, ‖twistSum χ A B‖^4) ≤
      2*(divisorTriples n).card*(n : ℝ)^4 := by
  let L : ℝ := ∑ A : ZMod n, ∑ B : ZMod n, ‖twistSum χ A B‖^4
  have hL : 0 ≤ L := by unfold L; positivity
  have hc : (L : ℂ) = (n : ℂ)^2 * ∑ p ∈ unitMomentLocus n, momentWeight χ p := by
    simpa only [L, Complex.ofReal_sum] using exact_fourth_moment χ
  have hW : ‖∑ p ∈ unitMomentLocus n, momentWeight χ p‖ ≤
      ((unitMomentLocus n).card : ℝ) := by
    calc
      _ ≤ ∑ p ∈ unitMomentLocus n, ‖momentWeight χ p‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ unitMomentLocus n, 1 :=
        Finset.sum_le_sum (fun p _ => norm_momentWeight_le χ hχ p)
      _ = _ := by simp
  calc
    _ = L := rfl
    _ = ‖(L : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL]
    _ = (n : ℝ)^2 * ‖∑ p ∈ unitMomentLocus n, momentWeight χ p‖ := by
      rw [hc, norm_mul, norm_pow, Complex.norm_natCast]
    _ ≤ (n : ℝ)^2 * ((unitMomentLocus n).card : ℝ) := by gcongr
    _ ≤ (n : ℝ)^2 * (((divisorTriples n).card * (2*n^2) : ℕ) : ℝ) := by
      gcongr
      exact_mod_cast unit_moment_locus_count n
    _ = _ := by push_cast; ring




end
end SmoothPred.M6Elimination

end


section
namespace SmoothPred.M6Elimination

open scoped BigOperators
open Finset

noncomputable section

variable {n : ℕ} [NeZero n]

private theorem twist_term_shift (χ : (ZMod n)ˣ →* ℂ) (A B : ZMod n)
    (γ u : (ZMod n)ˣ) :
    twistTerm χ (A*(γ : ZMod n)) (B*(↑γ⁻¹ : ZMod n)) (γ⁻¹*u) =
      χ γ⁻¹ * twistTerm χ A B u := by
  unfold twistTerm
  rw [map_mul]
  have hp : (A*(γ : ZMod n)) * (↑(γ⁻¹*u) : ZMod n) +
      (B*(↑γ⁻¹ : ZMod n)) * (↑((γ⁻¹*u)⁻¹) : ZMod n) =
      A*(u : ZMod n)+B*(↑u⁻¹ : ZMod n) := by
    simp only [mul_inv_rev, inv_inv, Units.val_mul]
    calc
      _ = A*((γ : ZMod n)*(↑γ⁻¹ : ZMod n))*(u : ZMod n) +
          B*((↑γ⁻¹ : ZMod n)*(γ : ZMod n))*(↑u⁻¹ : ZMod n) := by ring
      _ = _ := by rw [γ.mul_inv, γ.inv_mul, mul_one, mul_one]
  rw [hp, mul_assoc]

theorem twist_sum_shift (χ : (ZMod n)ˣ →* ℂ) (A B : ZMod n)
    (γ : (ZMod n)ˣ) :
    twistSum χ (A*(γ : ZMod n)) (B*(↑γ⁻¹ : ZMod n)) =
      χ γ⁻¹ * twistSum χ A B := by
  unfold twistSum
  have hshift :
      (∑ u : (ZMod n)ˣ, twistTerm χ (A*(γ : ZMod n)) (B*(↑γ⁻¹ : ZMod n)) (γ⁻¹*u)) =
      ∑ u : (ZMod n)ˣ, twistTerm χ (A*(γ : ZMod n)) (B*(↑γ⁻¹ : ZMod n)) u :=
    Fintype.sum_equiv (Equiv.mulLeft γ⁻¹) _ _ (fun _ => rfl)
  rw [← hshift]
  simp only [twist_term_shift, Finset.mul_sum]

omit [NeZero n] in
theorem norm_unit_character (χ : (ZMod n)ˣ →* ℂ) (u : (ZMod n)ˣ) :
    ‖χ u‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.card_pos (α := (ZMod n)ˣ)).ne').mp ?_
  rw [← norm_pow, ← map_pow, pow_card_eq_one', map_one, norm_one]

def reducingModulus (B : ZMod n) : ℕ := n / n.gcd B.val

theorem reducingModulus_pos (B : ZMod n) : 0 < reducingModulus B :=
  Nat.div_gcd_pos_of_pos_left B.val (NeZero.pos n)

omit [NeZero n] in
theorem reducingModulus_dvd (B : ZMod n) : reducingModulus B ∣ n :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n B.val)

private theorem cast_eq_of_mul_eq (B x y : ZMod n) (h : B*x = B*y) :
    (ZMod.cast x : ZMod (reducingModulus B)) = ZMod.cast y := by
  have hm : B.val*x.val ≡ B.val*y.val [MOD n] :=
    (ZMod.natCast_eq_natCast_iff _ _ n).mp
      (by simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using h)
  simpa only [ZMod.natCast_val] using
    (ZMod.natCast_eq_natCast_iff _ _ (reducingModulus B)).mpr
      (hm.cancel_left_div_gcd (NeZero.pos n))

def frequencyShift (A B : ZMod n) (γ : (ZMod n)ˣ) : ZMod n × ZMod n :=
  (A*(γ : ZMod n), B*(↑γ⁻¹ : ZMod n))

def frequencyOrbit (A B : ZMod n) : Finset (ZMod n × ZMod n) :=
  Finset.univ.image (frequencyShift A B)



theorem totient_le_card_orbit (A B : ZMod n) :
    (reducingModulus B).totient ≤ (frequencyOrbit A B).card := by
  let m := reducingModulus B
  let _ : NeZero m := ⟨(reducingModulus_pos B).ne'⟩
  let f : (ZMod n)ˣ → (ZMod m)ˣ := ZMod.unitsMap (reducingModulus_dvd B)
  have hf : Function.Surjective f := ZMod.unitsMap_surjective _
  let lift := Function.surjInv hf
  have hlift (v : (ZMod m)ˣ) : f (lift v) = v := Function.surjInv_eq hf v
  let g (v : (ZMod m)ˣ) := frequencyShift A B (lift v)⁻¹
  have hg : Function.Injective g := by
    intro x y hxy
    have hxy' : B*(lift x : ZMod n) = B*(lift y : ZMod n) := by
      simpa only [g, frequencyShift, inv_inv] using congrArg Prod.snd hxy
    have hfx : f (lift x) = f (lift y) := Units.ext (cast_eq_of_mul_eq B _ _ hxy')
    simpa only [hlift] using hfx
  change m.totient ≤ _
  rw [← ZMod.card_units_eq_totient m, ← Finset.card_univ]
  apply Finset.card_le_card_of_injOn g
  · intro v _
    exact Finset.mem_image.mpr ⟨(lift v)⁻¹,Finset.mem_univ _,rfl⟩
  · exact hg.injOn



theorem orbit_fourth_bound (χ : (ZMod n)ˣ →* ℂ) (A B : ZMod n) :
    ((reducingModulus B).totient : ℝ) * ‖twistSum χ A B‖^4 ≤
      2*(divisorTriples n).card*(n : ℝ)^4 := by
  let O := frequencyOrbit A B
  have heq (p : ZMod n × ZMod n) (hp : p ∈ O) :
      ‖twistSum χ p.1 p.2‖ = ‖twistSum χ A B‖ := by
    obtain ⟨γ,_,rfl⟩ := Finset.mem_image.mp hp
    change ‖twistSum χ (A*(γ : ZMod n)) (B*(↑γ⁻¹ : ZMod n))‖ = _
    rw [twist_sum_shift, norm_mul, norm_unit_character, one_mul]
  calc
    _ ≤ (O.card : ℝ) * ‖twistSum χ A B‖^4 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast totient_le_card_orbit A B) (by positivity)
    _ = ∑ _p ∈ O, ‖twistSum χ A B‖^4 := by simp
    _ = ∑ p ∈ O, ‖twistSum χ p.1 p.2‖^4 :=
      Finset.sum_congr rfl (fun p hp => by rw [heq p hp])
    _ ≤ ∑ p : ZMod n × ZMod n, ‖twistSum χ p.1 p.2‖^4 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
    _ = ∑ A' : ZMod n, ∑ B' : ZMod n, ‖twistSum χ A' B'‖^4 :=
      Fintype.sum_prod_type (fun p => ‖twistSum χ p.1 p.2‖^4)
    _ ≤ _ := fourth_moment_count_bound χ (fun u => (norm_unit_character χ u).le)

def normalizedTwist (χ : (ZMod n)ˣ →* ℂ) (A B : ZMod n) : ℂ :=
  twistSum χ A B / (n.totient : ℂ)



theorem normalized_orbit_fourth_bound (χ : (ZMod n)ˣ →* ℂ) (A B : ZMod n) :
    ‖normalizedTwist χ A B‖^4 ≤
      (2*(divisorTriples n).card*(n : ℝ)^4) /
        ((n.totient : ℝ)^4 * ((reducingModulus B).totient : ℝ)) := by
  have hphi : 0 < ((reducingModulus B).totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (reducingModulus_pos B))
  have hu : ‖twistSum χ A B‖^4 ≤
      (2*(divisorTriples n).card*(n : ℝ)^4) / ((reducingModulus B).totient : ℝ) :=
    (le_div_iff₀ hphi).mpr (by simpa only [mul_comm] using orbit_fourth_bound χ A B)
  unfold normalizedTwist
  rw [norm_div, Complex.norm_natCast, div_pow]
  exact (div_le_div_of_nonneg_right hu (by positivity)).trans_eq
    (by simp only [div_eq_mul_inv, mul_inv_rev]; ring)




end
end SmoothPred.M6Elimination

end


section
namespace SmoothPred.M6Elimination

open scoped BigOperators
open Finset

noncomputable section

variable {n m d : ℕ} [NeZero n] [NeZero m]

private theorem wave_natCast (q : ℕ) [NeZero q] (j : ℕ) :
    wave (j : ZMod q) = Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (q : ℂ)) := by
  simpa only [wave, Int.cast_natCast] using (ZMod.stdAddChar_coe (N := q) (j : ℤ))

theorem wave_scaled_natCast (h : n = m*d) (j : ℕ) :
    wave ((d*j : ℕ) : ZMod n) = wave (j : ZMod m) := by
  have hdpos : 0 < d := Nat.pos_of_mul_pos_left (h ▸ NeZero.pos n)
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  rw [wave_natCast, wave_natCast]
  congr 1
  rw [h, Nat.cast_mul, Nat.cast_mul]
  field_simp

theorem wave_cast_product (h : n = m*d) (k : ZMod m) (x : ZMod n) :
    wave (k*(ZMod.cast x : ZMod m)) = wave (((d*k.val : ℕ) : ZMod n)*x) := by
  calc
    _ = wave ((k.val*x.val : ℕ) : ZMod m) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val k, ZMod.natCast_val]
    _ = wave ((d*(k.val*x.val) : ℕ) : ZMod n) := (wave_scaled_natCast h _).symm
    _ = _ := by simp only [Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc]

private theorem complex_indicator (x c : ZMod m) :
    (if x = c then (1 : ℂ) else 0) =
      (∑ k : ZMod m, wave (k*(x-c))) / (m : ℂ) := by
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  rw [wave_sum_mul]
  by_cases hx : x = c
  · simp [hx,hm]
  · rw [ite_eq_right hx, ite_eq_right (sub_ne_zero.mpr hx), zero_div]

def restrictedNormalizedTwist (χ : (ZMod n)ˣ →* ℂ) (A B : ZMod n) (c : ZMod m) : ℂ :=
  (∑ γ : (ZMod n)ˣ, twistTerm χ A B γ *
    (if (ZMod.cast (γ : ZMod n) : ZMod m) = c then (1 : ℂ) else 0)) / (n.totient : ℂ)

private theorem one_fourier_cell (h : n = m*d) (χ : (ZMod n)ˣ →* ℂ)
    (A B : ZMod n) (c k : ZMod m) (γ : (ZMod n)ˣ) :
    twistTerm χ A B γ * wave (k*((ZMod.cast (γ : ZMod n) : ZMod m)-c)) =
      wave (-k*c) * twistTerm χ (A + ((d*k.val : ℕ) : ZMod n)) B γ := by
  rw [mul_sub, sub_eq_add_neg, wave_add, wave_cast_product h, neg_mul]
  unfold twistTerm
  let S : ZMod n := ((d*k.val : ℕ) : ZMod n)
  have ha : (A+S)*(γ : ZMod n)+B*(↑γ⁻¹ : ZMod n) =
       (A*(γ : ZMod n)+B*(↑γ⁻¹ : ZMod n))+S*(γ : ZMod n) := by ring
  rw [show A + ((d*k.val : ℕ) : ZMod n) = A+S from rfl, ha]
  simp only [wave_add,S]
  ring



theorem restricted_fourier (h : n = m*d) (χ : (ZMod n)ˣ →* ℂ)
    (A B : ZMod n) (c : ZMod m) :
    restrictedNormalizedTwist χ A B c =
      (∑ k : ZMod m, wave (-k*c) *
        normalizedTwist χ (A+((d*k.val : ℕ) : ZMod n)) B) / (m : ℂ) := by
  unfold restrictedNormalizedTwist
  simp_rw [complex_indicator, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [one_fourier_cell h, ← Finset.mul_sum]
  simp only [normalizedTwist, twistSum]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  simp only [div_eq_mul_inv]
  ring

omit [NeZero n] in
theorem norm_wave (a : ZMod m) : ‖wave a‖ = 1 := by
  rw [wave, ZMod.stdAddChar_apply, Circle.norm_coe]



theorem restricted_norm_le_of_uniform (h : n = m*d) (χ : (ZMod n)ˣ →* ℂ)
    (A B : ZMod n) (c : ZMod m) {M : ℝ} (hM : ∀ a, ‖normalizedTwist χ a B‖ ≤ M) :
    ‖restrictedNormalizedTwist χ A B c‖ ≤ M := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  rw [restricted_fourier h, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hm).mpr
  calc
    _ ≤ ∑ k : ZMod m, ‖wave (-k*c) * normalizedTwist χ (A+((d*k.val : ℕ) : ZMod n)) B‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _k : ZMod m, M := by
      refine Finset.sum_le_sum (fun k _ => ?_)
      rw [norm_mul, norm_wave, one_mul]
      apply hM
    _ = _ := by simp [ZMod.card, nsmul_eq_mul, mul_comm]

def m6Budget (B : ZMod n) : ℝ :=
  (2*(divisorTriples n).card*(n : ℝ)^4) /
    ((n.totient : ℝ)^4 * ((reducingModulus B).totient : ℝ))

theorem normalized_twist_norm_le (χ : (ZMod n)ˣ →* ℂ) (A B : ZMod n) :
    ‖normalizedTwist χ A B‖ ≤ (m6Budget B)^((4 : ℝ)⁻¹) := by
  have hp : 0 ≤ m6Budget B := by unfold m6Budget; positivity
  apply (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) hp (by norm_num : (0 : ℝ)<4)).mpr
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact normalized_orbit_fourth_bound χ A B



theorem restricted_m6_bound (h : n = m*d) (χ : (ZMod n)ˣ →* ℂ)
    (A B : ZMod n) (c : ZMod m) :
    ‖restrictedNormalizedTwist χ A B c‖ ≤ (m6Budget B)^((4 : ℝ)⁻¹) :=
  restricted_norm_le_of_uniform h χ A B c (fun a => normalized_twist_norm_le χ a B)




end
end SmoothPred.M6Elimination

end


section
namespace SmoothPred.M2FiniteLift

open scoped BigOperators
open Finset SmoothPred.M6Elimination

noncomputable section

variable {G H : Type*} [Group G] [Group H]

private def kernelLiftEquiv (f : G →* H) (hf : Function.Surjective f) :
    (H × f.ker) ≃ G where
  toFun p := Function.surjInv hf p.1 * (p.2 : G)
  invFun g := (f g, ⟨(Function.surjInv hf (f g))⁻¹*g, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, (Function.surjInv_eq hf _), inv_mul_cancel]⟩)
  left_inv p := by
    have hp : f (Function.surjInv hf p.1 * (p.2 : G)) = p.1 := by
      rw [map_mul, (Function.surjInv_eq hf _), (MonoidHom.mem_ker.mp p.2.property), mul_one]
    apply Prod.ext hp
    apply Subtype.ext
    change (Function.surjInv hf (f (Function.surjInv hf p.1 * (p.2 : G))))⁻¹ *
      (Function.surjInv hf p.1 * (p.2 : G)) = (p.2 : G)
    rw [hp, ← mul_assoc, inv_mul_cancel, one_mul]
  right_inv g := by simp



theorem finite_group_average_lift [Fintype G] [Fintype H]
    (f : G →* H) (hf : Function.Surjective f) (F : H → ℂ) :
    (∑ g : G, F (f g)) / (Fintype.card G : ℂ) =
      (∑ h : H, F h) / (Fintype.card H : ℂ) := by
  classical
  let _ : Fintype f.ker := Fintype.ofFinite _
  let e := kernelLiftEquiv f hf
  have he (p : H×f.ker) : f (e p) = p.1 := by
    change f (Function.surjInv hf p.1 * (p.2 : G)) = p.1
    rw [map_mul, (Function.surjInv_eq hf _), MonoidHom.mem_ker.mp p.2.property, mul_one]
  have hc : Fintype.card G = Fintype.card H*Fintype.card f.ker := by
    rw [← Fintype.card_prod, Fintype.card_congr e]
  have hs : (∑ p : H×f.ker, F p.1) = ∑ g : G, F (f g) :=
    Fintype.sum_equiv e _ _ (fun p => congrArg F (he p).symm)
  have hker : (Fintype.card f.ker : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty f.ker)).ne'
  have hH : (Fintype.card H : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty H)).ne'
  rw [← hs, Fintype.sum_prod_type, hc]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_mul]
  field_simp


theorem zmod_unit_average_lift {q n : ℕ} [NeZero q] [NeZero n]
    (hd : q ∣ n) (F : (ZMod q)ˣ → ℂ) :
    (∑ g : (ZMod n)ˣ, F (ZMod.unitsMap hd g)) / (n.totient : ℂ) =
      (∑ h : (ZMod q)ˣ, F h) / (q.totient : ℂ) := by
  simpa only [ZMod.card_units_eq_totient] using
    finite_group_average_lift (ZMod.unitsMap hd) (ZMod.unitsMap_surjective hd) F

variable {n m q : ℕ} [NeZero n] [NeZero m]

def liftedDet (q : ℕ) (u v s t : ZMod n) (i j : ZMod m) : ZMod n :=
  u*(t+((q*j.val : ℕ) : ZMod n))-v*(s+((q*i.val : ℕ) : ZMod n))



theorem lifted_det_fibre_fourier (h : n = m*q) (r u v s t : ZMod n) :
    (∑ i : ZMod m, ∑ j : ZMod m, wave (r*liftedDet q u v s t i j)) =
      wave (r*(u*t-v*s)) *
        (if (ZMod.cast (-(r*v)) : ZMod m) = 0 ∧
            (ZMod.cast (r*u) : ZMod m) = 0 then (m : ℂ)^2 else 0) := by
  have he (i j : ZMod m) :
      wave (r*liftedDet q u v s t i j) = wave (r*(u*t-v*s)) *
        wave (i*(ZMod.cast (-(r*v)) : ZMod m)+j*(ZMod.cast (r*u) : ZMod m)) := by
    have hp : r*liftedDet q u v s t i j = r*(u*t-v*s) +
        (((q*i.val : ℕ) : ZMod n)*(-(r*v))+((q*j.val : ℕ) : ZMod n)*(r*u)) := by
      unfold liftedDet
      ring
    rw [hp]
    simp only [wave_add, ← wave_cast_product h]
  simp_rw [he, ← Finset.mul_sum]
  rw [wave_orthogonality_two]

theorem lifted_det_vanish_of_ne (h : n = m*q) (r u v s t : ZMod n)
    (hr : IsUnit (ZMod.cast r : ZMod m))
    (hne : (ZMod.cast u : ZMod m) ≠ 0 ∨ (ZMod.cast v : ZMod m) ≠ 0) :
    (∑ i : ZMod m, ∑ j : ZMod m, wave (r*liftedDet q u v s t i j)) = 0 := by
  have hd : m ∣ n := ⟨q,h⟩
  rw [lifted_det_fibre_fourier h]
  have hg : ¬((ZMod.cast (-(r*v)) : ZMod m) = 0 ∧
      (ZMod.cast (r*u) : ZMod m) = 0) := by
    rintro ⟨hv,hu⟩
    rw [ZMod.cast_neg hd, ZMod.cast_mul hd, neg_eq_zero] at hv
    rw [ZMod.cast_mul hd] at hu
    have hu' : (ZMod.cast u : ZMod m) = 0 :=
      hr.mul_left_cancel (hu.trans (mul_zero _).symm)
    have hv' : (ZMod.cast v : ZMod m) = 0 :=
      hr.mul_left_cancel (hv.trans (mul_zero _).symm)
    exact hne.elim (fun hu => hu hu') (fun hv => hv hv')
  rw [ite_eq_right hg,mul_zero]




end
end SmoothPred.M2FiniteLift

end


section
namespace SmoothPred.M2GramSupport

open scoped BigOperators
open Finset SmoothPred.M6Elimination SmoothPred.M2FiniteLift

noncomputable section

variable {n m q : ℕ} [NeZero n] [NeZero m] [NeZero q]

def radix (a : ZMod q) (i : ZMod m) : ZMod n :=
  ((a.val+q*i.val : ℕ) : ZMod n)

omit [NeZero n] in
theorem radix_val (h : n = m*q) (a : ZMod q) (i : ZMod m) :
    (radix (n := n) a i).val = a.val+q*i.val := by
  apply ZMod.val_natCast_of_lt
  have hq := ZMod.val_lt a
  have hm := Nat.mul_le_mul_left q (Nat.succ_le_of_lt (ZMod.val_lt i))
  rw [Nat.mul_succ] at hm
  rw [h, Nat.mul_comm m q]
  omega

def radixEquiv (h : n = m*q) : (ZMod q × ZMod m) ≃ ZMod n where
  toFun p := radix p.1 p.2
  invFun z := ((z.val : ZMod q), ((z.val/q : ℕ) : ZMod m))
  left_inv p := by
    change (((radix (n:=n) p.1 p.2).val : ZMod q),
      (((radix (n:=n) p.1 p.2).val/q : ℕ) : ZMod m)) = p
    rw [show (radix (n := n) p.1 p.2).val = p.1.val+q*p.2.val from radix_val h _ _]
    apply Prod.ext
    · simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
        (add_zero), ZMod.natCast_zmod_val]
    · rw [Nat.add_mul_div_left _ _ (NeZero.pos q), Nat.div_eq_of_lt (ZMod.val_lt p.1),
        zero_add, ZMod.natCast_zmod_val]
  right_inv z := by
    have hz : z.val/q < m := (Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr (h ▸ ZMod.val_lt z)
    change (((z.val : ZMod q).val + q*((z.val/q : ℕ) : ZMod m).val : ℕ) : ZMod n) = z
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hz, Nat.mod_add_div, ZMod.natCast_zmod_val]

omit [NeZero n] [NeZero m] in
theorem cast_radix (h : n = m*q) (a : ZMod q) (i : ZMod m) :
    (ZMod.cast (radix (n := n) a i) : ZMod q) = a := by
  have hd : q ∣ n := ⟨m, h.trans (Nat.mul_comm _ _)⟩
  rw [radix, ZMod.cast_natCast hd]
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
    (add_zero), ZMod.natCast_zmod_val]

def gramVector (F : ZMod q × ZMod q → ℂ) (r u v : ZMod n) : ℂ :=
  ∑ s : ZMod n, ∑ t : ZMod n, F (ZMod.cast s,ZMod.cast t) * wave (r*(u*t-v*s))



theorem gram_vector_radix (h : n = m*q) (F : ZMod q × ZMod q → ℂ) (r u v : ZMod n) :
    gramVector F r u v = ∑ s : ZMod q, ∑ t : ZMod q,
      F (s,t) * ∑ i : ZMod m, ∑ j : ZMod m,
        wave (r*liftedDet q u v (s.val : ZMod n) (t.val : ZMod n) i j) := by
  let E := radixEquiv h
  let W (s t : ZMod n) := F (ZMod.cast s,ZMod.cast t)*wave (r*(u*t-v*s))
  calc
    _ = ∑ a : ZMod q × ZMod m, ∑ b : ZMod q × ZMod m, W (E a) (E b) := by
      have he (s : ZMod n) : (∑ t : ZMod n, W s t) = ∑ b : ZMod q × ZMod m, W s (E b) :=
        (Fintype.sum_equiv E _ _ (fun _ => rfl)).symm
      unfold gramVector
      change (∑ s : ZMod n, ∑ t : ZMod n, W s t) = _
      simp_rw [he]
      exact (Fintype.sum_equiv E _ _ (fun _ => rfl)).symm
    _ = ∑ s : ZMod q, ∑ i : ZMod m, ∑ t : ZMod q, ∑ j : ZMod m,
      F (s,t) * wave (r*liftedDet q u v (s.val : ZMod n) (t.val : ZMod n) i j) := by
      simp only [Fintype.sum_prod_type, W]
      refine Fintype.sum_congr _ _ fun s => Fintype.sum_congr _ _ fun i =>
        Fintype.sum_congr _ _ fun t => Fintype.sum_congr _ _ fun j => ?_
      change F (ZMod.cast (radix (n:=n) s i),ZMod.cast (radix (n:=n) t j)) *
        wave (r*(u*radix t j-v*radix s i)) = _
      rw [cast_radix h,cast_radix h]
      unfold radix liftedDet
      rw [Nat.cast_add,Nat.cast_add]
    _ = _ := by
      simp_rw [← Finset.mul_sum]
      apply Fintype.sum_congr
      intro s
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]

theorem gram_vector_vanish (h : n = m*q) (F : ZMod q × ZMod q → ℂ) (r u v : ZMod n)
    (hr : IsUnit (ZMod.cast r : ZMod m))
    (hne : (ZMod.cast u : ZMod m) ≠ 0 ∨ (ZMod.cast v : ZMod m) ≠ 0) :
    gramVector F r u v = 0 := by
  rw [gram_vector_radix h]
  simp_rw [lifted_det_vanish_of_ne h r u v _ _ hr hne, mul_zero, Finset.sum_const_zero]

abbrev Row (n : ℕ) := (ZMod n × ZMod n) × ZMod n

def reduceRow (q : ℕ) (x : Row n) : Row q :=
  ((ZMod.cast x.1.1,ZMod.cast x.1.2),ZMod.cast x.2)

def detWave (r : ZMod n) (x y : Row n) : ℂ :=
  wave (r*(x.1.1*y.1.2-x.1.2*y.1.1))

def m2Kernel (P : Row q → Row q → ℂ) (r : ZMod n) (x y : Row n) : ℂ :=
  (q : ℂ) * P (reduceRow q x) (reduceRow q y) * detWave r x y

def m2Gram (P : Row q → Row q → ℂ) (r : ZMod n) (x y : Row n) : ℂ :=
  (∑ a : ZMod n, ∑ s : ZMod n, ∑ t : ZMod n,
    m2Kernel P r x ((s,t),a) * star (m2Kernel P r y ((s,t),a))) / (n : ℂ)^3

def periodicGramFactor (P : Row q → Row q → ℂ) (x y : Row n)
    (a : ZMod n) (l : ZMod q × ZMod q) : ℂ :=
  P (reduceRow q x) (l,ZMod.cast a) * star (P (reduceRow q y) (l,ZMod.cast a))

omit [NeZero q] in
theorem m2_gram_vector_identity (P : Row q → Row q → ℂ) (r : ZMod n) (x y : Row n) :
    m2Gram P r x y = (q : ℂ)^2 *
      (∑ a : ZMod n,
        gramVector (periodicGramFactor P x y a) r (x.1.1-y.1.1) (x.1.2-y.1.2)) / (n : ℂ)^3 := by
  unfold m2Gram gramVector
  congr 1
  simp_rw [Finset.mul_sum]
  apply Fintype.sum_congr
  intro a
  apply Fintype.sum_congr
  intro s
  apply Fintype.sum_congr
  intro t
  simp only [m2Kernel,detWave,periodicGramFactor,reduceRow,star_mul,star_wave,star_natCast]
  rw [show r*((x.1.1-y.1.1)*t-(x.1.2-y.1.2)*s) =
      r*(x.1.1*t-x.1.2*s)+ -(r*(y.1.1*t-y.1.2*s)) by ring, wave_add]
  ring



theorem m2_gram_off_congruence_zero (h : n = m*q) (P : Row q → Row q → ℂ)
    (r : ZMod n) (x y : Row n) (hr : IsUnit (ZMod.cast r : ZMod m))
    (hne : (ZMod.cast (x.1.1-y.1.1) : ZMod m) ≠ 0 ∨
      (ZMod.cast (x.1.2-y.1.2) : ZMod m) ≠ 0) :
    m2Gram P r x y = 0 := by
  rw [m2_gram_vector_identity]
  simp_rw [gram_vector_vanish h _ _ _ _ hr hne, Finset.sum_const_zero, mul_zero, zero_div]




end
end SmoothPred.M2GramSupport

end


section
namespace SmoothPred.M2ScalarFibre

open scoped BigOperators
open Finset SmoothPred.M2GramSupport

noncomputable section

variable {n q g : ℕ} [NeZero n] [NeZero q] [NeZero g]

def residueFibreEquiv (h : n = g*q) (c : ZMod q) :
    ZMod g ≃ {j : ZMod n // (ZMod.cast j : ZMod q) = c} where
  toFun k := ⟨radix c k, cast_radix h c k⟩
  invFun j := ((radixEquiv h).symm j.val).2
  left_inv k := by
    change ((radixEquiv h).symm (radixEquiv h (c,k))).2 = k
    rw [Equiv.symm_apply_apply]
  right_inv j := by
    let E := radixEquiv h
    let p := E.symm j.val
    have he : radix (n:=n) p.1 p.2 = j.val := E.apply_symm_apply _
    have hc : p.1 = c := by rw [← cast_radix h p.1 p.2, he, j.property]
    apply Subtype.ext
    change radix c p.2 = j.val
    exact (congrArg (fun a => radix a p.2) hc.symm).trans he

omit [NeZero n] [NeZero q] [NeZero g] in
def translateFibre (h : n = g*q) (b : ZMod n) :
    {j : ZMod n // (ZMod.cast j : ZMod q) = 0} ≃
      {j : ZMod n // (ZMod.cast j : ZMod q) = ZMod.cast b} where
  toFun j := ⟨b+j.val, by
    have hd : q ∣ n := ⟨g,h.trans (Nat.mul_comm _ _)⟩
    rw [ZMod.cast_add hd,j.property,add_zero]⟩
  invFun j := ⟨j.val-b, by
    have hd : q ∣ n := ⟨g,h.trans (Nat.mul_comm _ _)⟩
    rw [ZMod.cast_sub hd,j.property,sub_self]⟩
  left_inv j := Subtype.ext (add_sub_cancel_left b j.val)
  right_inv j := Subtype.ext (by
    change b + (j.val-b) = j.val
    rw [add_comm,sub_add_cancel])



def translatedFibreEquiv (h : n = g*q) (b : ZMod n) :
    ZMod g ≃ {j : ZMod n // (ZMod.cast j : ZMod q) = ZMod.cast b} :=
  (residueFibreEquiv h (0 : ZMod q)).trans (translateFibre h b)

theorem translatedFibreEquiv_val (h : n = g*q) (b : ZMod n) (k : ZMod g) :
    ((translatedFibreEquiv h b k).val : ZMod n) = b+((q*k.val : ℕ) : ZMod n) := by
  change b+radix (0 : ZMod q) k = _
  simp only [radix,ZMod.val_zero,zero_add]

omit [NeZero n] [NeZero q] [NeZero g] in
theorem scaled_int_cast_eq (h : n = g*q) (hg : g ≠ 0) (x y : ℤ) :
    ((((g : ℤ)*x : ℤ) : ZMod n) = (((g : ℤ)*y : ℤ) : ZMod n)) ↔
      (x : ZMod q) = (y : ZMod q) := by
  rw [ZMod.intCast_eq_intCast_iff,ZMod.intCast_eq_intCast_iff,h,Nat.cast_mul]
  exact Int.ModEq.mul_left_cancel_iff' (Int.ofNat_ne_zero.mpr hg)

omit [NeZero q] [NeZero g] in
theorem scalar_common_factor_iff (h : n = g*q) (hg : g ≠ 0) (a b : ℤ) (j : ZMod n) :
    ((g : ZMod n)*(a : ZMod n)*j = (g : ZMod n)*(b : ZMod n)) ↔
      (a : ZMod q)*(ZMod.cast j : ZMod q) = (b : ZMod q) := by
  have hd : q ∣ n := ⟨g,h.trans (Nat.mul_comm _ _)⟩
  obtain ⟨k,rfl⟩ := ZMod.natCast_zmod_surjective j
  rw [ZMod.cast_natCast hd]
  have he₁ : (g : ZMod n)*(a : ZMod n)*(k : ZMod n) =
      (((g : ℤ)*(a*(k : ℤ)) : ℤ) : ZMod n) := by push_cast; ring
  have he₂ : (g : ZMod n)*(b : ZMod n) = (((g : ℤ)*b : ℤ) : ZMod n) := by push_cast; ring
  have he₃ : (a : ZMod q)*(k : ZMod q) = ((a*(k : ℤ) : ℤ) : ZMod q) := by push_cast; ring
  rw [he₁,he₂,he₃]
  exact scaled_int_cast_eq h hg _ _

omit [NeZero n] [NeZero q] [NeZero g] in
theorem scalar_rhs_divisible (h : n = g*q) (a b : ℤ) (j : ZMod n)
    (hj : (g : ZMod n)*(a : ZMod n)*j = (b : ZMod n)) : (g : ℤ) ∣ b := by
  have hd : g ∣ n := ⟨q,h⟩
  have hc := congrArg (ZMod.castHom hd (ZMod g)) hj
  simp only [map_mul,map_natCast,map_intCast,ZMod.natCast_self,zero_mul] at hc
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd b g).mp hc.symm

omit [NeZero q] [NeZero g] in
theorem linear_scalar_iff (h : n = g*q) (hg : g ≠ 0) (a b : ℤ)
    (u : (ZMod q)ˣ) (hu : (a : ZMod q) = u) (j : ZMod n) :
    ((g : ZMod n)*(a : ZMod n)*j = (g : ZMod n)*(b : ZMod n)) ↔
      (ZMod.cast j : ZMod q) = (↑u⁻¹ : ZMod q)*(b : ZMod q) := by
  rw [scalar_common_factor_iff h hg,hu]
  constructor
  · intro hj
    have he := congrArg (fun x : ZMod q => (↑u⁻¹ : ZMod q)*x) hj
    simpa only [← mul_assoc,u.inv_mul,one_mul] using he
  · intro hj
    rw [hj,←mul_assoc,u.mul_inv,one_mul]



theorem scalar_solution_sum (h : n = g*q) (a b j₀ : ℤ)
    (u : (ZMod q)ˣ) (hu : (a : ZMod q) = u)
    (hj₀ : (j₀ : ZMod q) = (↑u⁻¹ : ZMod q)*(b : ZMod q)) (F : ZMod n → ℂ) :
    (∑ j : {j : ZMod n // (g : ZMod n)*(a : ZMod n)*j = (g : ZMod n)*(b : ZMod n)}, F j.val) =
      ∑ k : ZMod g, F ((j₀ : ZMod n)+((q*k.val : ℕ) : ZMod n)) := by
  let b₀ := (j₀ : ZMod n)
  have hd : q ∣ n := ⟨g,h.trans (Nat.mul_comm _ _)⟩
  have he (j : ZMod n) :
      ((ZMod.cast j : ZMod q) = ZMod.cast b₀) ↔
      ((g : ZMod n)*(a : ZMod n)*j = (g : ZMod n)*(b : ZMod n)) := by
    unfold b₀
    rw [ZMod.cast_intCast hd,hj₀,linear_scalar_iff h (NeZero.ne g) a b u hu]
  let E := (translatedFibreEquiv h b₀).trans (Equiv.subtypeEquivRight he)
  refine (Fintype.sum_equiv E _ _ (fun k => ?_)).symm
  exact congrArg F (translatedFibreEquiv_val h b₀ k).symm




end
end SmoothPred.M2ScalarFibre

end


section
namespace SmoothPred.M2DetBridge

variable {R : Type*} [CommRing R]

def det (x y : R × R) : R := x.1*y.2-x.2*y.1

def scale (c : R) (x : R × R) : R × R := (c*x.1,c*x.2)

def lin (x y : R × R) (a b : R) : R × R :=
  (a*x.1+b*y.1,a*x.2+b*y.2)

theorem det_scale_left (c : R) (x y : R × R) :
    det (scale c x) y = c * det x y := by unfold det scale; ring

theorem det_lin_pair (x y : R × R) (a b c d : R) :
    det (lin x y a b) (lin x y c d) = (a*d-b*c)*det x y := by
  unfold det lin
  ring

theorem det_right_lin (x y : R × R) (a b : R) :
    det x (lin x y a b) = b*det x y := by unfold det lin; ring

theorem reconstruct (x y l : R × R) (h : det x y = 1) :
    lin x y (det l y) (det x l) = l := by
  apply Prod.ext
  · calc
      _ = det x y * l.1 := by unfold det lin; ring
      _ = _ := by rw [h,one_mul]
  · calc
      _ = det x y * l.2 := by unfold det lin; ring
      _ = _ := by rw [h,one_mul]



theorem simultaneous_det_iff (h w h₀ l : R × R) (A Δ d : R) (γ : Rˣ)
    (hb : det h w = 1) (hh : h₀ = lin h w A Δ) :
    (det h l = d ∧ det (scale (γ : R) h₀) l = d) ↔
      ∃ j, l = lin h w j d ∧ Δ*j = d*(A-(↑γ⁻¹ : R)) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    let j := det l w
    have hl : l = lin h w j d := by
      rw [← h₁]
      exact (reconstruct h w l hb).symm
    have he : (γ : R)*(A*d-Δ*j) = d := by
      calc
        _ = det (scale (γ : R) h₀) l := by
          rw [det_scale_left,hh,hl,det_lin_pair,hb,mul_one]
        _ = _ := h₂
    have he' : A*d-Δ*j = (↑γ⁻¹ : R)*d := by
      calc
        _ = (↑γ⁻¹ : R)*((γ : R)*(A*d-Δ*j)) := by rw [←mul_assoc,γ.inv_mul,one_mul]
        _ = _ := by rw [he]
    refine ⟨j,hl,?_⟩
    linear_combination -he'
  · rintro ⟨j,hl,hj⟩
    constructor
    · rw [hl,det_right_lin,hb,mul_one]
    · rw [det_scale_left,hh,hl,det_lin_pair,hb,mul_one]
      linear_combination -(γ : R)*hj + d*γ.mul_inv

def gramPhase (r b : R) (h h₀ l : R × R) (γ : Rˣ) : R :=
  r * det (h.1-(γ : R)*h₀.1,h.2-(γ : R)*h₀.2) l +
    b*(h.2-(γ : R)*h₀.2)*l.1

def phaseA (r b c₀ : R) (h h₀ L : R × R) : R :=
  -r*det h₀ L-r*c₀*det h₀ h-b*h₀.2*(c₀*h.1+L.1)

def phaseB (b c₁ : R) (h : R × R) : R := -b*h.1*h.2*c₁

def phaseC (r b c₀ c₁ : R) (h h₀ L : R × R) : R :=
  r*det h L+r*c₁*det h₀ h+b*h.2*(c₀*h.1+L.1)+b*h₀.2*h.1*c₁




theorem gram_phase_expansion (r b c₀ c₁ : R) (h h₀ L : R × R) (γ : Rˣ) :
    gramPhase r b h h₀ (lin h L (c₀-c₁*(↑γ⁻¹ : R)) 1) γ =
      phaseA r b c₀ h h₀ L*(γ : R) + phaseB b c₁ h*(↑γ⁻¹ : R) +
        phaseC r b c₀ c₁ h h₀ L := by
  unfold gramPhase phaseA phaseB phaseC det lin
  linear_combination (r*c₁*(h₀.1*h.2-h₀.2*h.1)+b*h₀.2*h.1*c₁)*γ.mul_inv

theorem gram_phase_scale (r b g : R) (h h₀ l : R × R) (γ : Rˣ) :
    g * gramPhase r b h h₀ l γ = gramPhase r b h h₀ (scale g l) γ := by
  unfold gramPhase det scale
  ring



theorem gram_phase_lifted (r b c₀ c₁ g j : R) (h h₀ L : R × R) (γ : Rˣ)
    (hj : g*j = c₀-c₁*(↑γ⁻¹ : R)) :
    g * gramPhase r b h h₀ (lin h L j 1) γ =
      phaseA r b c₀ h h₀ (scale g L)*(γ : R) + phaseB b c₁ h*(↑γ⁻¹ : R) +
        phaseC r b c₀ c₁ h h₀ (scale g L) := by
  rw [gram_phase_scale]
  have hL : scale g (lin h L j 1) = lin h (scale g L) (g*j) 1 := by
    apply Prod.ext <;> unfold scale lin <;> ring
  rw [hL, hj, gram_phase_expansion]

private theorem gcd_prod_left_le (a b n : ℕ) (hn : 0<n) :
    (a*b).gcd n ≤ a.gcd n * b.gcd n := by
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right a hn) (Nat.gcd_pos_of_pos_right b hn))
  rw [Nat.gcd_comm (a*b) n, Nat.gcd_comm a n, Nat.gcd_comm b n]
  exact Nat.gcd_mul_right_dvd_mul_gcd n a b

private theorem gcd_prod_right_le (a b n : ℕ) (ha : 0<a) (hb : 0<b) :
    n.gcd (a*b) ≤ n.gcd a * n.gcd b :=
  Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right n ha) (Nat.gcd_pos_of_pos_right n hb))
    (Nat.gcd_mul_right_dvd_mul_gcd n a b)

private theorem gcd_le_of_divisor (a n q : ℕ) (h : q ∣ n) (hn : 0<n) :
    a.gcd q ≤ a.gcd n :=
  Nat.le_of_dvd (Nat.gcd_pos_of_pos_right a hn) (Nat.gcd_dvd_gcd_of_dvd_right a h)



theorem inverse_coefficient_gcd_bound (m g Q lam u v i d G : ℕ)
    (hq : 0 < g*Q) (hi : i.Coprime Q)
    (hl : lam.gcd (g*Q) ≤ G) (huv : (u*v).gcd (g*Q) ≤ G) (hd : d.gcd (g*Q) ≤ G) :
    (m*lam*u*v*i*d).gcd (m*(g*Q)*g) ≤ m*g^2*G^3 := by
  have hQ : 0<Q := Nat.pos_of_mul_pos_left hq
  have hg : 0<g := Nat.pos_of_mul_pos_right hq
  have hdiv : Q ∣ g*Q := Nat.dvd_mul_left Q g
  have hl' : lam.gcd Q ≤ G := (gcd_le_of_divisor _ _ _ hdiv hq).trans hl
  have huv' : (u*v).gcd Q ≤ G := (gcd_le_of_divisor _ _ _ hdiv hq).trans huv
  have hd' : d.gcd Q ≤ G := (gcd_le_of_divisor _ _ _ hdiv hq).trans hd
  let t := lam*(u*v)*d
  have ht : (t*i).gcd Q ≤ G^3 := by
    calc
      _ = t.gcd Q := hi.gcd_mul_right_cancel t
      _ ≤ (lam*(u*v)).gcd Q * d.gcd Q := gcd_prod_left_le _ _ _ hQ
      _ ≤ (lam.gcd Q * (u*v).gcd Q) * d.gcd Q :=
        Nat.mul_le_mul_right _ (gcd_prod_left_le _ _ _ hQ)
      _ ≤ (G*G)*G := Nat.mul_le_mul (Nat.mul_le_mul hl' huv') hd'
      _ = _ := by ring
  calc
    _ = m * (t*i).gcd (Q*g^2) := by
      rw [show m*lam*u*v*i*d = m*(t*i) by unfold t; ring,
        show m*(g*Q)*g = m*(Q*g^2) by ring, Nat.gcd_mul_left]
    _ ≤ m*((t*i).gcd Q * (t*i).gcd (g^2)) :=
      Nat.mul_le_mul_left _ (gcd_prod_right_le _ _ _ hQ (Nat.pow_pos hg))
    _ ≤ m*(G^3*g^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ht (Nat.gcd_le_right _ (Nat.pow_pos hg)))
    _ = _ := by ring




end SmoothPred.M2DetBridge

end


section
namespace SmoothPred.M2GateFibre

open scoped BigOperators
open Finset SmoothPred.M2DetBridge SmoothPred.M2ScalarFibre SmoothPred.M6Elimination

noncomputable section

abbrev Vec (n : ℕ) := ZMod n × ZMod n

def red {R q : ℕ} (x : Vec R) : Vec q := (ZMod.cast x.1, ZMod.cast x.2)

theorem red_det {R q : ℕ} (hq : q ∣ R) (x y : Vec R) :
    det (red (q:=q) x) (red (q:=q) y) = ZMod.cast (det x y) := by
  simp only [det, red, ZMod.cast_mul hq, ZMod.cast_sub hq]

theorem red_lin {R q : ℕ} (hq : q ∣ R) (h w : Vec R) (j d : ZMod R) :
    red (q:=q) (lin h w j d) = lin (red h) (red w) (ZMod.cast j) (ZMod.cast d) := by
  simp only [lin, red, ZMod.cast_mul hq, ZMod.cast_add hq]

theorem red_scale {R q : ℕ} (hq : q ∣ R) (γ : ZMod R) (h : Vec R) :
    red (q:=q) (scale γ h) = scale (ZMod.cast γ) (red h) := by
  simp only [scale, red, ZMod.cast_mul hq]

theorem det_right_lin_coord {R : Type*} [CommRing R] (h w : R × R) (j d : R)
    (hb : det h w = 1) : det (lin h w j d) w = j := by
  calc
    _ = j*det h w := by unfold det lin; ring
    _ = _ := by rw [hb,mul_one]

variable {R q m : ℕ} [NeZero R] [NeZero q] [NeZero m]




def gateEquiv (h w h₀ : Vec q) (A Δ d : ZMod q) (γ : (ZMod q)ˣ)
    (hb : det h w = 1) (hh : h₀ = lin h w A Δ) :
    {l : Vec R // det h (red l) = d ∧ det (scale (γ : ZMod q) h₀) (red l) = d} ≃
      Σ j : {j : ZMod q // Δ*j = d*(A-(↑γ⁻¹ : ZMod q))},
        {l : Vec R // red l = lin h w j.val d} where
  toFun l :=
    let j := det (red l.val) w
    have hj : red l.val = lin h w j d := by
      exact (reconstruct h w (red l.val) hb).symm.trans
        (congrArg (lin h w j) l.property.1)
    have hs : Δ*j = d*(A-(↑γ⁻¹ : ZMod q)) := by
      obtain ⟨k,hk,hs⟩ := (simultaneous_det_iff h w h₀ (red l.val) A Δ d γ hb hh).mp l.property
      have hkj : k = j := by
        unfold j
        rw [hk, det_right_lin_coord h w k d hb]
      rwa [← hkj]
    ⟨⟨j,hs⟩,⟨l.val,hj⟩⟩
  invFun p := ⟨p.2.val, (simultaneous_det_iff h w h₀ (red p.2.val) A Δ d γ hb hh).mpr
    ⟨p.1.val,p.2.property,p.1.property⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv p := by
    have he : det (red p.2.val) w = p.1.val := by
      rw [p.2.property,det_right_lin_coord h w p.1.val d hb]
    refine Sigma.ext (Subtype.ext he) ?_
    exact (Subtype.heq_iff_coe_eq (fun l => by simp only [he])).mpr rfl



def vecFibreEquiv (hR : R = m*q) (z : Vec R) :
    Vec m ≃ {l : Vec R // red (q:=q) l = red z} :=
  ((translatedFibreEquiv hR z.1).prodCongr
    (translatedFibreEquiv hR z.2)).trans
      ((Equiv.subtypeProdEquivProd).symm.trans (Equiv.subtypeEquivRight
        (fun _ => ⟨fun h => Prod.ext h.1 h.2,
          fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩)))

def vecFibrePoint (q : ℕ) (z : Vec R) (v : Vec m) : Vec R :=
  (z.1+((q*v.1.val : ℕ) : ZMod R), z.2+((q*v.2.val : ℕ) : ZMod R))

theorem vecFibreEquiv_val (hR : R = m*q) (z : Vec R) (v : Vec m) :
    (vecFibreEquiv hR z v).val = vecFibrePoint q z v := by
  apply Prod.ext
  · exact translatedFibreEquiv_val hR z.1 v.1
  · exact translatedFibreEquiv_val hR z.2 v.2




theorem double_gate_sum (hR : R = m*q) (h w h₀ : Vec q) (A Δ d : ZMod q)
    (γ : (ZMod q)ˣ) (hb : det h w = 1) (hh : h₀ = lin h w A Δ)
    (z : {j : ZMod q // Δ*j = d*(A-(↑γ⁻¹ : ZMod q))} → Vec R)
    (hz : ∀ j, red (z j) = lin h w j.val d) (F : Vec R → ℂ) :
    (∑ l : {l : Vec R // det h (red l) = d ∧ det (scale (γ : ZMod q) h₀) (red l) = d},
      F l.val) =
    ∑ j : {j : ZMod q // Δ*j = d*(A-(↑γ⁻¹ : ZMod q))}, ∑ v : Vec m,
      F (vecFibrePoint q (z j) v) := by
  classical
  let J := {j : ZMod q // Δ*j = d*(A-(↑γ⁻¹ : ZMod q))}
  let C (j : J) := {l : Vec R // red l = lin h w j.val d}
  calc
    _ = ∑ p : Sigma C, F p.2.val :=
      Fintype.sum_equiv (gateEquiv h w h₀ A Δ d γ hb hh) _ _ (fun _ => rfl)
    _ = ∑ j : J, ∑ l : C j, F l.val :=
      Fintype.sum_sigma (fun p : Sigma C => F p.2.val)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      let E := (vecFibreEquiv hR (z j)).trans
        (Equiv.subtypeEquivRight (fun l => by rw [hz j]))
      exact (Fintype.sum_equiv E _ _ (fun v => by
        change F (vecFibrePoint q (z j) v) = F ((vecFibreEquiv hR (z j) v).val)
        rw [vecFibreEquiv_val])).symm

variable {g Q : ℕ} [NeZero g] [NeZero Q]



theorem double_gate_scalar_sum (hR : R = m*q) (hq : q = g*Q)
    (h w h₀ : Vec R) (A d : ZMod R) (a b j₀ : ℤ)
    (u : (ZMod Q)ˣ) (hu : (a : ZMod Q) = u)
    (γ : (ZMod q)ˣ) (hb : det (red h) (red w) = (1 : ZMod q))
    (hh : red h₀ = lin (red h) (red w) (ZMod.cast A) ((g : ZMod q)*(a : ZMod q)))
    (hc : (g : ZMod q)*(b : ZMod q) = (ZMod.cast d : ZMod q) *
      ((ZMod.cast A : ZMod q)-(↑γ⁻¹ : ZMod q)))
    (hj₀ : (j₀ : ZMod Q) = (↑u⁻¹ : ZMod Q)*(b : ZMod Q)) (F : Vec R → ℂ) :
    (∑ l : {l : Vec R // det (red h) (red l) = (ZMod.cast d : ZMod q) ∧
      det (scale (γ : ZMod q) (red h₀)) (red l) = (ZMod.cast d : ZMod q)}, F l.val) =
    ∑ k : ZMod g, ∑ v : Vec m,
      F (vecFibrePoint q (lin h w ((j₀ : ZMod R)+((Q*k.val : ℕ) : ZMod R)) d) v) := by
  classical
  let jR (k : ZMod g) := ((j₀ : ZMod R)+((Q*k.val : ℕ) : ZMod R))
  let J := {j : ZMod q // (g : ZMod q)*(a : ZMod q)*j =
    (ZMod.cast d : ZMod q)*((ZMod.cast A : ZMod q)-(↑γ⁻¹ : ZMod q))}
  have hd : Q ∣ q := ⟨g,hq.trans (Nat.mul_comm _ _)⟩
  have hRq : q ∣ R := ⟨m,hR.trans (Nat.mul_comm _ _)⟩
  have he (j : ZMod q) :
      ((ZMod.cast j : ZMod Q) = ZMod.cast (j₀ : ZMod q)) ↔
      (g : ZMod q)*(a : ZMod q)*j =
        (ZMod.cast d : ZMod q)*((ZMod.cast A : ZMod q)-(↑γ⁻¹ : ZMod q)) := by
    rw [← hc, ZMod.cast_intCast hd, hj₀, linear_scalar_iff hq (NeZero.ne g) a b u hu]
  let E : ZMod g ≃ J := (translatedFibreEquiv hq (j₀ : ZMod q)).trans
    (Equiv.subtypeEquivRight he)
  have hE (k : ZMod g) : (E k).val = ZMod.cast (jR k) := by
    change (translatedFibreEquiv hq (j₀ : ZMod q) k).val = _
    rw [translatedFibreEquiv_val]
    unfold jR
    rw [ZMod.cast_add hRq, ZMod.cast_intCast hRq, ZMod.cast_natCast hRq]
  let z (j : J) := lin h w (jR (E.symm j)) d
  have hz (j : J) : red (q:=q) (z j) =
      lin (red h) (red w) j.val (ZMod.cast d) := by
    unfold z
    rw [red_lin hRq, ← hE, Equiv.apply_symm_apply]
  calc
    _ = ∑ j : J, ∑ v : Vec m, F (vecFibrePoint q (z j) v) :=
      double_gate_sum hR (red h) (red w) (red h₀) (ZMod.cast A)
        ((g : ZMod q)*(a : ZMod q)) (ZMod.cast d) γ hb hh z hz F
    _ = _ := by
      refine (Fintype.sum_equiv E _ _ (fun k => ?_)).symm
      simp only [z, Equiv.symm_apply_apply, jR]

def m5Weight (r b d : ZMod R) (h l : Vec R) : ℂ :=
  if det (red (q:=q) h) (red l) = ZMod.cast d then
    (q : ℂ) * wave (r*det h l + b*h.2*l.1) else 0

def m5Gram (r b d : ZMod R) (h h' : Vec R) : ℂ :=
  (∑ l : Vec R, m5Weight (q:=q) r b d h l * star (m5Weight (q:=q) r b d h' l)) /
    (R : ℂ)^2

omit [NeZero m] [NeZero q] in
theorem m5_product (r b d : ZMod R) (h h₀ l : Vec R) (γ : (ZMod R)ˣ)
    (hq : q ∣ R) :
    m5Weight (q:=q) r b d h l * star (m5Weight (q:=q) r b d (scale (γ : ZMod R) h₀) l) =
    (q : ℂ)^2 * (if det (red h) (red l) = (ZMod.cast d : ZMod q) ∧
      det (scale ((ZMod.unitsMap hq γ : (ZMod q)ˣ) : ZMod q) (red h₀)) (red l) =
        (ZMod.cast d : ZMod q)
      then wave (gramPhase r b h h₀ l γ) else 0) := by
  classical
  unfold m5Weight
  rw [red_scale hq, ZMod.unitsMap_val hq]
  by_cases hL : det (red h) (red l) = (ZMod.cast d : ZMod q)
  · by_cases hR : det (scale (ZMod.cast (γ : ZMod R) : ZMod q) (red h₀))
        (red l) = (ZMod.cast d : ZMod q)
    · simp only [hL, hR, true_and, ite_true, star_mul, star_natCast, star_wave]
      have hp :
          (r * det h l + b * h.2 * l.1) +
            -(r * det (scale (γ : ZMod R) h₀) l + b * (scale (γ : ZMod R) h₀).2 * l.1) =
              gramPhase r b h h₀ l γ := by unfold gramPhase det scale; ring
      conv_rhs => rw [← hp, wave_add]
      ring
    · simp only [hL,hR,true_and,ite_true,ite_false,star_zero,mul_zero]
  · simp only [hL,false_and,ite_false,zero_mul,mul_zero]




theorem m5_gram_gate_sum (hR : R = m*q) (r b d : ZMod R) (h h₀ : Vec R)
    (γ : (ZMod R)ˣ) :
    m5Gram (q:=q) r b d h (scale (γ : ZMod R) h₀) =
    (∑ l : {l : Vec R // det (red h) (red l) = (ZMod.cast d : ZMod q) ∧
       det (scale ((ZMod.unitsMap (show q ∣ R from ⟨m,hR.trans (Nat.mul_comm _ _)⟩) γ : (ZMod q)ˣ)
            : ZMod q) (red h₀)) (red l) = (ZMod.cast d : ZMod q)},
       wave (gramPhase r b h h₀ l.val γ))/(m : ℂ)^2 := by
  classical
  let hq : q ∣ R := ⟨m,hR.trans (Nat.mul_comm _ _)⟩
  let P (l : Vec R) := det (red h) (red l) = (ZMod.cast d : ZMod q) ∧
    det (scale ((ZMod.unitsMap hq γ : (ZMod q)ˣ) : ZMod q) (red h₀)) (red l) = (ZMod.cast d : ZMod q)
  have he :
      (∑ l : Vec R, if P l then wave (gramPhase r b h h₀ l γ) else 0) =
      ∑ l : {l : Vec R // P l}, wave (gramPhase r b h h₀ l.val γ) := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  unfold m5Gram
  simp_rw [m5_product r b d h h₀ _ γ hq]
  rw [← Finset.mul_sum]
  change (q : ℂ)^2 * (∑ l : Vec R, if P l then wave (gramPhase r b h h₀ l γ) else 0) /
    (R : ℂ)^2 = (∑ l : {l : Vec R // P l}, wave (gramPhase r b h h₀ l.val γ))/(m : ℂ)^2
  rw [he]
  have hc : (R : ℂ)^2 = (m : ℂ)^2*(q : ℂ)^2 := by
    rw [hR,Nat.cast_mul,mul_pow]
  rw [hc]
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp

theorem m5_gram_scalar_compatible (hR : R = m*q) (hq : q = g*Q)
    (h w h₀ : Vec R) (A d r B : ZMod R) (a b j₀ : ℤ)
    (u : (ZMod Q)ˣ) (hu : (a : ZMod Q) = u)
    (γ : (ZMod R)ˣ)
    (γq : (ZMod q)ˣ) (hγ : γq = ZMod.unitsMap (show q ∣ R from
      ⟨m,hR.trans (Nat.mul_comm _ _)⟩) γ)
    (hb : det (red h) (red w) = (1 : ZMod q))
    (hh : red h₀ = lin (red h) (red w) (ZMod.cast A) ((g : ZMod q)*(a : ZMod q)))
    (hc : (g : ZMod q)*(b : ZMod q) = (ZMod.cast d : ZMod q) *
      ((ZMod.cast A : ZMod q)-(↑γq⁻¹ : ZMod q)))
    (hj₀ : (j₀ : ZMod Q) = (↑u⁻¹ : ZMod Q)*(b : ZMod Q)) :
    m5Gram (q:=q) r B d h (scale (γ : ZMod R) h₀) =
    (∑ k : ZMod g, ∑ v : Vec m, wave (gramPhase r B h h₀
      (vecFibrePoint q (lin h w ((j₀ : ZMod R)+((Q*k.val : ℕ) : ZMod R)) d) v) γ))/(m : ℂ)^2 := by
  rw [m5_gram_gate_sum hR, ← hγ]
  exact congrArg (fun z : ℂ => z/(m : ℂ)^2)
    (double_gate_scalar_sum hR hq h w h₀ A d a b j₀ u hu γq hb hh hc hj₀
      (fun l => wave (gramPhase r B h h₀ l γ)))

omit [NeZero Q] [NeZero g] in
theorem m5_gram_scalar_incompatible (hR : R = m*q) (hq : q = g*Q)
    (h w h₀ : Vec R) (A d r B : ZMod R) (a b : ℤ)
    (γ : (ZMod R)ˣ)
    (γq : (ZMod q)ˣ) (hγ : γq = ZMod.unitsMap (show q ∣ R from
      ⟨m,hR.trans (Nat.mul_comm _ _)⟩) γ)
    (hb : det (red h) (red w) = (1 : ZMod q))
    (hh : red h₀ = lin (red h) (red w) (ZMod.cast A) ((g : ZMod q)*(a : ZMod q)))
    (hc : (b : ZMod q) = (ZMod.cast d : ZMod q) *
      ((ZMod.cast A : ZMod q)-(↑γq⁻¹ : ZMod q)))
    (hbad : ¬(g : ℤ) ∣ b) :
    m5Gram (q:=q) r B d h (scale (γ : ZMod R) h₀) = 0 := by
  rw [m5_gram_gate_sum hR, ← hγ]
  let P (l : Vec R) := det (red h) (red l) = (ZMod.cast d : ZMod q) ∧
      det (scale (γq : ZMod q) (red h₀)) (red l) = (ZMod.cast d : ZMod q)
  have : IsEmpty {l : Vec R // P l} := ⟨fun p => by
    obtain ⟨j,_,hj⟩ := (simultaneous_det_iff (red h) (red w) (red h₀) (red p.val)
      (ZMod.cast A) ((g : ZMod q)*(a : ZMod q)) (ZMod.cast d) γq hb hh).mp p.property
    exact hbad (scalar_rhs_divisible hq a b j (hj.trans hc.symm))⟩
  change (∑ l : {l : Vec R // P l}, _) / (m : ℂ)^2 = 0
  simp







end
end SmoothPred.M2GateFibre

end


section
namespace SmoothPred.M2LiftedPhase

open scoped BigOperators
open Finset SmoothPred.M2DetBridge SmoothPred.M2GateFibre SmoothPred.M6Elimination

noncomputable section

variable {N R m g q Q : ℕ} [NeZero N] [NeZero R] [NeZero m] [NeZero g]

omit [NeZero m] [NeZero g] in

theorem wave_red (hN : N = R*g) (x : ZMod N) :
    wave (ZMod.cast x : ZMod R) = wave ((g : ZMod N)*x) := by
  have hd : R ∣ N := ⟨g,hN⟩
  obtain ⟨k,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [ZMod.cast_natCast hd, ← Nat.cast_mul, wave_scaled_natCast hN]

omit [NeZero N] [NeZero R] [NeZero m] [NeZero g] in
theorem gramPhase_red (hNR : R ∣ N) (r B : ZMod N) (h h₀ l : Vec N)
    (γ : (ZMod N)ˣ) :
    gramPhase (ZMod.cast r : ZMod R) (ZMod.cast B) (red h) (red h₀) (red l) (ZMod.unitsMap hNR γ) =
      ZMod.cast (gramPhase r B h h₀ l γ) := by
  simp only [gramPhase, det, red, ZMod.unitsMap_val, ZMod.cast_mul hNR, ZMod.cast_sub hNR, ZMod.cast_add hNR]

def shiftedBase (q : ℕ) (d : ZMod N) (w : Vec N) (v : Vec m) : Vec N :=
  vecFibrePoint q (scale d w) v

def invVal (γ : (ZMod N)ˣ) : ℤ := (((↑γ⁻¹ : ZMod N).val : ℕ) : ℤ)

def rhsNum (A d : ℤ) (γ : (ZMod N)ˣ) : ℤ := d*(A-invVal γ)

def j0Num (g : ℕ) (A d i : ℤ) (γ : (ZMod N)ˣ) : ℤ :=
  i * (rhsNum A d γ / (g : ℤ))

def coef0 (g Q : ℕ) (A d i : ℤ) (k : ZMod g) : ZMod N :=
  (i*d*A + (g : ℤ)*(Q : ℤ)*(k.val : ℤ) : ℤ)

def coef1 (d i : ℤ) : ZMod N := (i*d : ℤ)

private theorem invVal_cast (γ : (ZMod N)ˣ) : (invVal γ : ZMod N) = (↑γ⁻¹ : ZMod N) := by
  simp only [invVal, Int.cast_natCast, ZMod.natCast_zmod_val]

omit [NeZero R] [NeZero m] [NeZero g] in
theorem lifted_scalar_identity (A d i : ℤ) (γ : (ZMod N)ˣ) (k : ZMod g)
    (hc : (g : ℤ) ∣ rhsNum A d γ) :
    (g : ZMod N)*((j0Num g A d i γ : ZMod N)+((Q*k.val : ℕ) : ZMod N)) =
      coef0 g Q A d i k - coef1 d i * (↑γ⁻¹ : ZMod N) := by
  have hd : (g : ℤ)*(rhsNum A d γ / (g : ℤ)) = rhsNum A d γ := Int.mul_ediv_cancel' hc
  have hJ : (g : ℤ)*(j0Num g A d i γ + (Q : ℤ)*(k.val : ℤ)) =
      (i*d*A + (g : ℤ)*(Q : ℤ)*(k.val : ℤ)) - (i*d)*invVal γ := by
    calc
      _ = i*((g : ℤ)*(rhsNum A d γ / (g : ℤ))) + (g : ℤ)*(Q : ℤ)*(k.val : ℤ) := by
        unfold j0Num
        ring
      _ = _ := by rw [hd]; unfold rhsNum; ring
  have he := congrArg (fun x : ℤ => (x : ZMod N)) hJ
  push_cast at he
  rw [invVal_cast] at he
  simpa only [coef0,coef1,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul] using he

omit [NeZero N] [NeZero R] [NeZero m] [NeZero g] in
theorem red_shifted_point (hd : R ∣ N) (q : ℕ) (h w : Vec N)
    (j d : ZMod N) (v : Vec m) :
    red (q:=R) (lin h (shiftedBase q d w v) j 1) =
      vecFibrePoint q (lin (red h) (red w) (ZMod.cast j) (ZMod.cast d)) v := by
  rw [red_lin hd, ZMod.cast_one hd]
  apply Prod.ext <;>
    simp only [red, lin, shiftedBase, scale, vecFibrePoint,
      ZMod.cast_add hd, ZMod.cast_mul hd, ZMod.cast_natCast hd, one_mul, add_assoc]

def liftA (q g Q : ℕ) (A d i : ℤ) (r B : ZMod N)
    (h w h₀ : Vec N) (k : ZMod g) (v : Vec m) : ZMod N :=
  phaseA r B (coef0 g Q A d i k) h h₀ (scale (g : ZMod N) (shiftedBase q (d : ZMod N) w v))

def liftB (d i : ℤ) (B : ZMod N) (h : Vec N) : ZMod N :=
  phaseB B (coef1 d i) h

def liftC (q g Q : ℕ) (A d i : ℤ) (r B : ZMod N)
    (h w h₀ : Vec N) (k : ZMod g) (v : Vec m) : ZMod N :=
  phaseC r B (coef0 g Q A d i k) (coef1 d i) h h₀
    (scale (g : ZMod N) (shiftedBase q (d : ZMod N) w v))

def liftPhase (q g Q : ℕ) (A d i : ℤ) (r B : ZMod N)
    (h w h₀ : Vec N) (k : ZMod g) (v : Vec m) (γ : (ZMod N)ˣ) : ZMod N :=
  liftA q g Q A d i r B h w h₀ k v*(γ : ZMod N) +
    liftB d i B h*(↑γ⁻¹ : ZMod N) + liftC q g Q A d i r B h w h₀ k v

omit [NeZero g] [NeZero m] in


theorem m5_cell_phase (hN : N = R*g) (A d i : ℤ) (r B : ZMod N)
    (h w h₀ : Vec N) (γ : (ZMod N)ˣ) (k : ZMod g) (v : Vec m)
    (hc : (g : ℤ) ∣ rhsNum A d γ) :
    wave (gramPhase (ZMod.cast r : ZMod R) (ZMod.cast B) (red h) (red h₀)
      (vecFibrePoint q
        (lin (red h) (red w) ((j0Num g A d i γ : ZMod R)+((Q*k.val : ℕ) : ZMod R)) (d : ZMod R)) v)
      (ZMod.unitsMap (show R ∣ N from ⟨g,hN⟩) γ)) =
    wave (liftPhase q g Q A d i r B h w h₀ k v γ) := by
  let hNR : R ∣ N := ⟨g,hN⟩
  let j := (j0Num g A d i γ : ZMod N)+((Q*k.val : ℕ) : ZMod N)
  let L := shiftedBase q (d : ZMod N) w v
  have hl := red_shifted_point (R:=R) hNR q h w j (d : ZMod N) v
  unfold j at hl
  rw [ZMod.cast_add hNR, ZMod.cast_intCast hNR, ZMod.cast_natCast hNR, ZMod.cast_intCast hNR] at hl
  rw [← hl, gramPhase_red hNR, wave_red hN]
  exact congrArg wave (gram_phase_lifted r B (coef0 g Q A d i k) (coef1 d i)
    (g : ZMod N) j h h₀ L γ (lifted_scalar_identity A d i γ k hc))

omit [NeZero R] [NeZero m] [NeZero g] in
theorem invVal_cast_down (hd : q ∣ N) (γ : (ZMod N)ˣ) :
    (invVal γ : ZMod q) = (↑(ZMod.unitsMap hd γ)⁻¹ : ZMod q) := by
  rw [← map_inv, ZMod.unitsMap_val, ← invVal_cast, ZMod.cast_intCast hd]

omit [NeZero R] [NeZero m] [NeZero g] in
theorem rhsNum_cast_down (hd : q ∣ N) (A d : ℤ) (γ : (ZMod N)ˣ) :
    (rhsNum A d γ : ZMod q) = (d : ZMod q) * ((A : ZMod q) - ↑(ZMod.unitsMap hd γ)⁻¹) := by
  rw [rhsNum, Int.cast_mul, Int.cast_sub, invVal_cast_down hd]

omit [NeZero R] [NeZero m] [NeZero g] in
theorem rhsNum_compatible (hg : g ∣ N) (A d : ℤ) (γ : (ZMod N)ˣ) :
    (g : ℤ) ∣ rhsNum A d γ ↔
      (d : ZMod g)*((A : ZMod g) - ↑(ZMod.unitsMap hg γ)⁻¹) = 0 := by
  rw [← rhsNum_cast_down hg, ZMod.intCast_zmod_eq_zero_iff_dvd]

variable [NeZero q] [NeZero Q]




theorem m5_lifted_formula (hN : N = R*g) (hR : R = m*q) (hq : q = g*Q)
    (A d a i : ℤ) (r B : ZMod N) (h w h₀ : Vec N) (γ : (ZMod N)ˣ)
    (u : (ZMod Q)ˣ) (hu : (a : ZMod Q) = u) (hi : (i : ZMod Q) = ↑u⁻¹)
    (hb : det (red (red (q:=R) h)) (red (red (q:=R) w)) = (1 : ZMod q))
    (hh : red (red (q:=R) h₀) = lin (red (red (q:=R) h)) (red (red (q:=R) w))
      (ZMod.cast (A : ZMod R)) ((g : ZMod q)*(a : ZMod q))) :
    m5Gram (q:=q) (ZMod.cast r : ZMod R) (ZMod.cast B) (d : ZMod R)
      (red h) (scale (↑(ZMod.unitsMap (show R ∣ N from ⟨g,hN⟩) γ) : ZMod R) (red h₀)) =
      if (g : ℤ) ∣ rhsNum A d γ then
        (∑ k : ZMod g, ∑ v : Vec m, wave (liftPhase q g Q A d i r B h w h₀ k v γ))/(m : ℂ)^2
      else 0 := by
  let hNR : R ∣ N := ⟨g,hN⟩
  let hRq : q ∣ R := ⟨m,hR.trans (Nat.mul_comm _ _)⟩
  let γR := ZMod.unitsMap hNR γ
  let γq := ZMod.unitsMap hRq γR
  have hγq : γq = ZMod.unitsMap (hRq.trans hNR) γ := by
    change ((ZMod.unitsMap hRq).comp (ZMod.unitsMap hNR)) γ = _
    rw [ZMod.unitsMap_comp]
  have hnum : (rhsNum A d γ : ZMod q) = (ZMod.cast (d : ZMod R) : ZMod q) *
        (ZMod.cast (A : ZMod R) - ↑γq⁻¹) := by
    rw [rhsNum_cast_down (hRq.trans hNR), ← hγq,
      ZMod.cast_intCast hRq, ZMod.cast_intCast hRq]
  by_cases hc : (g : ℤ) ∣ rhsNum A d γ
  · rw [ite_eq_left hc]
    let b : ℤ := rhsNum A d γ / (g : ℤ)
    have hdiv : (g : ℤ)*b = rhsNum A d γ := Int.mul_ediv_cancel' hc
    have hnum' : (g : ZMod q)*(b : ZMod q) =
        (ZMod.cast (d : ZMod R) : ZMod q)*(ZMod.cast (A : ZMod R) - ↑γq⁻¹) := by
      have hdivq := congrArg (fun x : ℤ => (x : ZMod q)) hdiv
      push_cast at hdivq
      exact hdivq.trans hnum
    have hj : (j0Num g A d i γ : ZMod Q) = (↑u⁻¹ : ZMod Q)*(b : ZMod Q) := by
      rw [j0Num, Int.cast_mul, hi]
    rw [m5_gram_scalar_compatible hR hq (red h) (red w) (red h₀)
      (A : ZMod R) (d : ZMod R) (ZMod.cast r) (ZMod.cast B) a b (j0Num g A d i γ)
      u hu γR γq rfl hb hh hnum' hj]
    apply congrArg (fun z : ℂ => z / (m : ℂ)^2)
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro v _
    exact m5_cell_phase (q:=q) (Q:=Q) hN A d i r B h w h₀ γ k v hc
  · rw [ite_eq_right hc]
    exact m5_gram_scalar_incompatible hR hq (red h) (red w) (red h₀)
      (A : ZMod R) (d : ZMod R) (ZMod.cast r) (ZMod.cast B) a (rhsNum A d γ)
      γR γq rfl hb hh hnum hc

def sectorCondition (A d : ℤ) (δ : (ZMod g)ˣ) : Prop :=
  (d : ZMod g) * ((A : ZMod g)- (↑δ⁻¹ : ZMod g)) = 0

instance (A d : ℤ) (δ : (ZMod g)ˣ) : Decidable (sectorCondition A d δ) := by
  unfold sectorCondition
  infer_instance

omit [NeZero R] [NeZero m] [NeZero q] [NeZero Q] in
private theorem conditional_twist_sectors (h : N = g*R) (A d : ℤ)
    (χ : (ZMod N)ˣ →* ℂ) (a b : ZMod N) :
    (∑ γ : (ZMod N)ˣ, if (g : ℤ) ∣ rhsNum A d γ then twistTerm χ a b γ else 0) /
        (N.totient : ℂ) =
      ∑ δ : (ZMod g)ˣ, if sectorCondition A d δ then
        restrictedNormalizedTwist χ a b (δ : ZMod g) else 0 := by
  classical
  let hd : g ∣ N := ⟨R,h⟩
  let F (γ : (ZMod N)ˣ) (δ : (ZMod g)ˣ) : ℂ :=
    if sectorCondition A d δ then twistTerm χ a b γ *
      (if (ZMod.cast (γ : ZMod N) : ZMod g) = (δ : ZMod g) then 1 else 0) else 0
  have hF (γ : (ZMod N)ˣ) (δ : (ZMod g)ˣ) :
      F γ δ = if δ = ZMod.unitsMap hd γ then
        (if (g : ℤ) ∣ rhsNum A d γ then twistTerm χ a b γ else 0) else 0 := by
    by_cases hδ : δ = ZMod.unitsMap hd γ
    · subst δ
      have hcompat : (g : ℤ) ∣ rhsNum A d γ ↔ sectorCondition A d (ZMod.unitsMap hd γ) :=
        rhsNum_compatible hd A d γ
      by_cases hyes : (g : ℤ) ∣ rhsNum A d γ
      · simp [F,hyes,hcompat.mp hyes,ZMod.unitsMap_val hd]
      · have hno : ¬sectorCondition A d (ZMod.unitsMap hd γ) := fun h' => hyes (hcompat.mpr h')
        simp [F,hyes,hno]
    · have hn : (ZMod.cast (γ : ZMod N) : ZMod g) ≠ (δ : ZMod g) := by
        intro he
        apply hδ
        apply Units.ext
        rw [ZMod.unitsMap_val hd, ← he]
      simp [F,hδ,hn]
  calc
    _ = (∑ γ : (ZMod N)ˣ, ∑ δ : (ZMod g)ˣ, F γ δ)/(N.totient : ℂ) := by
      congr 1
      exact Finset.sum_congr rfl (fun γ _ => by simp_rw [hF]; simp)
    _ = (∑ δ : (ZMod g)ˣ, ∑ γ : (ZMod N)ˣ, F γ δ)/(N.totient : ℂ) := by
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro δ _
      by_cases hδ : sectorCondition A d δ <;> simp [F,hδ,restrictedNormalizedTwist]

omit [NeZero R] [NeZero m] [NeZero q] [NeZero Q] in


theorem conditional_twist_bound (h : N = g*R) (A d : ℤ)
    (χ : (ZMod N)ˣ →* ℂ) (a b c : ZMod N) :
    ‖(∑ γ : (ZMod N)ˣ, if (g : ℤ) ∣ rhsNum A d γ then
      χ γ * wave (a*(γ : ZMod N)+b*(↑γ⁻¹ : ZMod N)+c) else 0)/(N.totient : ℂ)‖ ≤
      (g : ℝ) * (m6Budget b)^((4 : ℝ)⁻¹) := by
  classical
  let E := (m6Budget b)^((4 : ℝ)⁻¹)
  have hE : 0 ≤ E := by unfold E m6Budget; positivity
  have hf (γ : (ZMod N)ˣ) :
      (if (g : ℤ) ∣ rhsNum A d γ then
        χ γ * wave (a*(γ : ZMod N)+b*(↑γ⁻¹ : ZMod N)+c) else 0) =
      wave c * (if (g : ℤ) ∣ rhsNum A d γ then twistTerm χ a b γ else 0) := by
    by_cases hg : (g : ℤ) ∣ rhsNum A d γ
    · simp only [hg, ite_true, wave_add, twistTerm]
      ring
    · simp [hg]
  simp_rw [hf]
  rw [← Finset.mul_sum, mul_div_assoc, norm_mul, norm_wave, one_mul,
    conditional_twist_sectors h A d χ a b]
  calc
    _ ≤ ∑ δ : (ZMod g)ˣ, ‖if sectorCondition A d δ then
        restrictedNormalizedTwist χ a b (δ : ZMod g) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _δ : (ZMod g)ˣ, E := by
      apply Finset.sum_le_sum
      intro δ _
      by_cases hδ : sectorCondition A d δ
      · simpa only [hδ, ite_true, E] using restricted_m6_bound h χ a b (δ : ZMod g)
      · simpa [hδ,E] using hE
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
      have hg : (g.totient : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.totient_le g
      exact mul_le_mul_of_nonneg_right hg hE

private theorem conditional_cells_swap {G K V : Type*} [Fintype G] [Fintype K] [Fintype V]
    (p : G → Prop) [DecidablePred p] (F : G → K → V → ℂ) (M T : ℂ) :
    (∑ γ : G, (if p γ then ∑ k : K, ∑ v : V, F γ k v else 0)/M)/T =
      (∑ k : K, ∑ v : V, (∑ γ : G, if p γ then F γ k v else 0)/T)/M := by
  have hsplit (γ : G) : (if p γ then ∑ k : K, ∑ v : V, F γ k v else 0) =
      ∑ k : K, ∑ v : V, if p γ then F γ k v else 0 := by
    by_cases h : p γ <;> simp [h]
  simp_rw [hsplit, Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro γ _
  ring

def weightedM5Gram (q : ℕ) (χ : (ZMod R)ˣ →* ℂ) (r B d : ZMod R)
    (h h₀ : Vec R) : ℂ :=
  (∑ γ : (ZMod R)ˣ, χ γ * m5Gram (q:=q) r B d h (scale (γ : ZMod R) h₀)) /
    (R.totient : ℂ)




theorem m5_weighted_gram_bound (hN : N = R*g) (hR : R = m*q) (hq : q = g*Q)
    (A d a i : ℤ) (r B : ZMod N) (h w h₀ : Vec N) (χ : (ZMod R)ˣ →* ℂ)
    (u : (ZMod Q)ˣ) (hu : (a : ZMod Q) = u) (hi : (i : ZMod Q) = ↑u⁻¹)
    (hb : det (red (red (q:=R) h)) (red (red (q:=R) w)) = (1 : ZMod q))
    (hh : red (red (q:=R) h₀) = lin (red (red (q:=R) h)) (red (red (q:=R) w))
      (ZMod.cast (A : ZMod R)) ((g : ZMod q)*(a : ZMod q))) :
    ‖weightedM5Gram q χ (ZMod.cast r : ZMod R) (ZMod.cast B) (d : ZMod R)
      (red h) (red h₀)‖ ≤ (g : ℝ)^2 * (m6Budget (liftB d i B h))^((4 : ℝ)⁻¹) := by
  let hd : R ∣ N := ⟨g,hN⟩
  let χN := χ.comp (ZMod.unitsMap hd)
  let F (γ : (ZMod R)ˣ) := χ γ * m5Gram (q:=q) (ZMod.cast r : ZMod R)
    (ZMod.cast B) (d : ZMod R) (red h) (scale (γ : ZMod R) (red h₀))
  let C (γ : (ZMod N)ˣ) (k : ZMod g) (v : Vec m) :=
    χN γ * wave (liftPhase q g Q A d i r B h w h₀ k v γ)
  let P (γ : (ZMod N)ˣ) := (g : ℤ) ∣ rhsNum A d γ
  have frewrite (γ : (ZMod N)ˣ) :
      F (ZMod.unitsMap hd γ) =
        (if P γ then ∑ k : ZMod g, ∑ v : Vec m, C γ k v else 0)/(m : ℂ)^2 := by
    unfold F
    rw [m5_lifted_formula hN hR hq A d a i r B h w h₀ γ u hu hi hb hh]
    by_cases hc : P γ
    · simp only [P] at hc
      simp only [P,hc,ite_true,C,χN,MonoidHom.comp_apply,← mul_div_assoc,Finset.mul_sum]
    · have hc' : ¬(g : ℤ) ∣ rhsNum A d γ := hc
      simp only [P,hc',ite_false,mul_zero,zero_div]
  change ‖(∑ γ : (ZMod R)ˣ, F γ)/(R.totient : ℂ)‖ ≤ _
  rw [← SmoothPred.M2FiniteLift.zmod_unit_average_lift hd F]
  simp_rw [frewrite]
  rw [conditional_cells_swap, norm_div, norm_pow, Complex.norm_natCast]
  let E := (m6Budget (liftB d i B h))^((4 : ℝ)⁻¹)
  have hε (k : ZMod g) (v : Vec m) :
      ‖(∑ γ : (ZMod N)ˣ, if P γ then C γ k v else 0)/(N.totient : ℂ)‖ ≤ (g : ℝ)*E := by
    exact conditional_twist_bound (hN.trans (Nat.mul_comm _ _)) A d χN
      (liftA q g Q A d i r B h w h₀ k v) (liftB d i B h)
      (liftC q g Q A d i r B h w h₀ k v)
  have hm : (0 : ℝ) < (m : ℝ)^2 := by
    have hm₁ : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
    positivity
  apply (div_le_iff₀ hm).mpr
  change ‖∑ k : ZMod g, ∑ v : Vec m,
      (∑ γ : (ZMod N)ˣ, if P γ then C γ k v else 0)/(N.totient : ℂ)‖ ≤
    (g : ℝ)^2 * E * (m : ℝ)^2
  calc
    _ ≤ ∑ k : ZMod g, ‖∑ v : Vec m,
        (∑ γ : (ZMod N)ˣ, if P γ then C γ k v else 0)/(N.totient : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : ZMod g, ∑ _v : Vec m, (g : ℝ)*E := by
      apply Finset.sum_le_sum
      intro k _
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun v _ => hε k v))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
        Nat.cast_mul]
      ring








end
end SmoothPred.M2LiftedPhase

end


section
namespace SmoothPred.M2GcdTails

open scoped BigOperators
open Finset SmoothPred.M6Elimination

noncomputable section

theorem natAbs_dvd_iff_val_dvd {n d : ℕ} [NeZero n] (hd : d ∣ n) (z : ℤ) :
    d ∣ z.natAbs ↔ d ∣ (z : ZMod n).val := by
  have he : (((z : ZMod n).val : ℕ) : ZMod d) = (z : ZMod d) := by
    rw [ZMod.natCast_val, ZMod.cast_intCast hd]
  calc
    _ ↔ (d : ℤ) ∣ (z.natAbs : ℤ) := Int.natCast_dvd_natCast.symm
    _ ↔ (d : ℤ) ∣ z := Int.dvd_natAbs
    _ ↔ (z : ZMod d) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z d).symm
    _ ↔ _ := by rw [← he, ZMod.natCast_eq_zero_iff]

theorem gcd_val_intCast (n : ℕ) [NeZero n] (z : ℤ) :
    (z : ZMod n).val.gcd n = z.natAbs.gcd n := by
  apply Nat.dvd_antisymm
  · have hd := Nat.gcd_dvd_right (z : ZMod n).val n
    exact Nat.dvd_gcd ((natAbs_dvd_iff_val_dvd hd z).mpr (Nat.gcd_dvd_left _ _)) hd
  · have hd := Nat.gcd_dvd_right z.natAbs n
    exact Nat.dvd_gcd ((natAbs_dvd_iff_val_dvd hd z).mp (Nat.gcd_dvd_left _ _)) hd

private theorem gcd_prod_le (a b n : ℕ) (hn : 0<n) :
    (a*b).gcd n ≤ a.gcd n*b.gcd n := by
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right a hn) (Nat.gcd_pos_of_pos_right b hn))
  rw [Nat.gcd_comm (a*b) n,Nat.gcd_comm a n,Nat.gcd_comm b n]
  exact Nat.gcd_mul_right_dvd_mul_gcd n a b




theorem bad_det_gcd_bound {Q : ℕ} [NeZero Q] (g : ℕ) (hg : 0<g)
    (δ j d₁ : ℤ) (hd : (δ : ZMod Q) = ((j*d₁ : ℤ) : ZMod Q)) :
    δ.natAbs.gcd (g*Q) ≤ (g*d₁.natAbs).gcd (g*Q) * j.natAbs.gcd Q := by
  have hQ := NeZero.pos Q
  have hsmall : δ.natAbs.gcd Q = (j.natAbs*d₁.natAbs).gcd Q := by
    rw [← Int.natAbs_mul, ← gcd_val_intCast Q δ, ← gcd_val_intCast Q (j*d₁), hd]
  calc
    _ ≤ δ.natAbs.gcd g * δ.natAbs.gcd Q :=
      Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ hg) (Nat.gcd_pos_of_pos_right _ hQ))
        (Nat.gcd_mul_right_dvd_mul_gcd _ _ _)
    _ ≤ g * δ.natAbs.gcd Q :=
      Nat.mul_le_mul_right _ (Nat.gcd_le_right _ hg)
    _ = g * (j.natAbs*d₁.natAbs).gcd Q := by rw [hsmall]
    _ ≤ g * (j.natAbs.gcd Q * d₁.natAbs.gcd Q) :=
      Nat.mul_le_mul_left _ (gcd_prod_le _ _ _ hQ)
    _ = _ := by rw [Nat.gcd_mul_left]; ring

def badGcd (n : ℕ) [NeZero n] (T : ℝ) : Finset (ZMod n) := by
  classical
  exact Finset.univ.filter (fun u => T < (u.val.gcd n : ℝ))



theorem bad_gcd_count (n : ℕ) [NeZero n] {T : ℝ} (hT : 0<T) :
    ((badGcd n T).card : ℝ) ≤ (n.divisors.card : ℝ)*((n : ℝ)/T) := by
  classical
  let D := n.divisors.filter (fun (d : ℕ) => T < (d : ℝ))
  have hsub : badGcd n T ⊆ D.biUnion (fun d => residueMultiples n d) := by
    intro u hu
    let d := u.val.gcd n
    have hd : d ∈ D := Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,NeZero.ne n⟩,(Finset.mem_filter.mp hu).2⟩
    exact Finset.mem_biUnion.mpr
      ⟨d,hd,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.gcd_dvd_left _ _⟩⟩
  have hcount : (badGcd n T).card ≤ ∑ d ∈ D, (residueMultiples n d).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    _ ≤ ∑ d ∈ D, ((residueMultiples n d).card : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast hcount
    _ ≤ ∑ _d ∈ D, (n : ℝ)/T := by
      apply Finset.sum_le_sum
      intro d hd
      have hdn : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      have hdc : T < (d : ℝ) := (Finset.mem_filter.mp hd).2
      have hn : n = d*(n/d) := (Nat.mul_div_cancel_left' hdn).symm
      have h0 : ((residueMultiples n d).card : ℝ) ≤ ((n/d : ℕ) : ℝ) := by
        exact_mod_cast card_residueMultiples_le hn
      exact h0.trans (Nat.cast_div_le.trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hT hdc.le))
    _ = (D.card : ℝ)*((n : ℝ)/T) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)



theorem gcd_product_of_primitive (u v q : ℕ) (hp : (u.gcd v).Coprime q) :
    (u*v).gcd q = u.gcd q * v.gcd q := by
  have hp' : (u.gcd q).Coprime (v.gcd q) := by
    rw [Nat.coprime_iff_gcd_eq_one] at hp ⊢
    apply Nat.dvd_one.mp
    rw [← hp]
    have hu := Nat.gcd_dvd_left (u.gcd q) (v.gcd q)
    have hv := Nat.gcd_dvd_right (u.gcd q) (v.gcd q)
    exact Nat.dvd_gcd (Nat.dvd_gcd (hu.trans (Nat.gcd_dvd_left _ _)) (hv.trans (Nat.gcd_dvd_left _ _)))
      (hu.trans (Nat.gcd_dvd_right _ _))
  apply Nat.dvd_antisymm
  · rw [Nat.gcd_comm (u*v) q,Nat.gcd_comm u q,Nat.gcd_comm v q]
    exact Nat.gcd_mul_right_dvd_mul_gcd q u v
  · exact Nat.dvd_gcd (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
      (hp'.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))





def primitiveProductBad (n : ℕ) [NeZero n] (T : ℝ) : Finset (ZMod n × ZMod n) := by
  classical
  exact Finset.univ.filter (fun p =>
    (p.1.val.gcd p.2.val).Coprime n ∧ T < ((p.1.val*p.2.val).gcd n : ℝ))



theorem primitive_product_bad_count (n : ℕ) [NeZero n] {T : ℝ} (hT : 0<T) :
    ((primitiveProductBad n T).card : ℝ) ≤
      ((divisorTriples n).card : ℝ)*((n : ℝ)^2/T) := by
  classical
  let D := (divisorTriples n).filter (fun (d : ℕ × ℕ × ℕ) =>
    T < ((d.1*d.2.1 : ℕ) : ℝ))
  let R (d : ℕ × ℕ × ℕ) := residueMultiples n d.1 ×ˢ residueMultiples n d.2.1
  have hnpos := NeZero.pos n
  have hsub : primitiveProductBad n T ⊆ D.biUnion R := by
    intro p hp
    obtain ⟨hpr,hbig⟩ := (Finset.mem_filter.mp hp).2
    let d₁ := p.1.val.gcd n
    let d₂ := p.2.val.gcd n
    have hprod : d₁*d₂ ∣ n := by
      rw [← gcd_product_of_primitive _ _ _ hpr]
      exact Nat.gcd_dvd_right _ _
    let d₃ := n/(d₁*d₂)
    have he : n = d₁*d₂*d₃ := (Nat.mul_div_cancel_left' hprod).symm
    have hD : (d₁,d₂,d₃) ∈ D := by
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_product.mpr ⟨?_,Finset.mem_product.mpr ⟨?_,?_⟩⟩,he⟩
        · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.gcd_le_right _ hnpos))
        · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.gcd_le_right _ hnpos))
        · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self _ _))
      · change T < ((d₁*d₂ : ℕ) : ℝ)
        rw [← gcd_product_of_primitive _ _ _ hpr]
        exact hbig
    refine Finset.mem_biUnion.mpr ⟨(d₁,d₂,d₃),hD,Finset.mem_product.mpr ⟨?_,?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.gcd_dvd_left _ _⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.gcd_dvd_left _ _⟩
  have hcount : (primitiveProductBad n T).card ≤ ∑ d ∈ D, (R d).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    _ ≤ ∑ d ∈ D, ((R d).card : ℝ) := by rw [← Nat.cast_sum]; exact_mod_cast hcount
    _ ≤ ∑ _d ∈ D, (n : ℝ)^2/T := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hd0,hbig⟩ := Finset.mem_filter.mp hd
      have he : n = d.1*d.2.1*d.2.2 := (Finset.mem_filter.mp hd0).2
      have hd₁ : d.1 ∣ n := ⟨d.2.1*d.2.2,by simpa [mul_assoc] using he⟩
      have hd₂ : d.2.1 ∣ n := ⟨d.1*d.2.2,by simpa [mul_assoc,mul_left_comm] using he⟩
      have h₁ : ((residueMultiples n d.1).card : ℝ) ≤ (n : ℝ)/(d.1 : ℝ) := by
        have h0 : (residueMultiples n d.1).card ≤ n/d.1 :=
          card_residueMultiples_le (Nat.mul_div_cancel_left' hd₁).symm
        exact (Nat.cast_le.mpr h0).trans Nat.cast_div_le
      have h₂ : ((residueMultiples n d.2.1).card : ℝ) ≤ (n : ℝ)/(d.2.1 : ℝ) := by
        have h0 : (residueMultiples n d.2.1).card ≤ n/d.2.1 :=
          card_residueMultiples_le (Nat.mul_div_cancel_left' hd₂).symm
        exact (Nat.cast_le.mpr h0).trans Nat.cast_div_le
      have hbig' : T < (d.1 : ℝ)*(d.2.1 : ℝ) := by exact_mod_cast hbig
      calc
        _ = ((residueMultiples n d.1).card : ℝ)*((residueMultiples n d.2.1).card : ℝ) := by
          simp only [R,Finset.card_product,Nat.cast_mul]
        _ ≤ ((n : ℝ)/(d.1 : ℝ))*((n : ℝ)/(d.2.1 : ℝ)) :=
          mul_le_mul h₁ h₂ (by positivity) (by positivity)
        _ = (n : ℝ)^2/((d.1 : ℝ)*(d.2.1 : ℝ)) := by
          simp only [div_eq_mul_inv,mul_inv_rev]; ring
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hT hbig'.le
    _ = (D.card : ℝ)*((n : ℝ)^2/T) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)


end
end SmoothPred.M2GcdTails

end

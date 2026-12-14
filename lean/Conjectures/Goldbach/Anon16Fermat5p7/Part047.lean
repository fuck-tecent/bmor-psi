import Conjectures.Goldbach.Anon16Fermat5p7.Part023
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.NumberTheory.Padics.PadicVal.Basic

section
noncomputable section

namespace Fermat57.DSeptic.Bad

open NumberField Fermat57.Descent IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField
local instance dprime : Fact (Irreducible (septic (5^9))) := ⟨d7_irred⟩

structure Witness (p : ℕ) where
  prime : Nat.Prime p
  t : 𝓞 D7Field
  norm : (Algebra.norm ℤ t).natAbs = p
  support : ∀ P : Ideal (𝓞 D7Field), P.IsMaximal → (p : 𝓞 D7Field) ∈ P → t ∈ P

def witness {p : ℕ} (hp : p.Prime) (v w : Vec) (hne : v.weight ≠ 0)
    (hw : v.horner w = Vec.z) (hval : w.v0.natAbs = p) (hz : v.seventh.vanish p = true) :
    Witness p where
  prime := hp
  t := v.int
  norm := by rw [v.norm w hne hw, Int.natAbs_neg, hval]
  support := by
    intro P hm hm'
    let _ := Ideal.Quotient.field P
    have hz' : (p : (𝓞 D7Field) ⧸ P) = 0 := by
      simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hm'
    let _ : CharP ((𝓞 D7Field) ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).mpr hz'
    apply hm.isPrime.mem_of_pow_mem 7
    rw [← v.int_seventh]
    exact Ideal.Quotient.eq_zero_iff_mem.mp (Vec.map_vanish (Ideal.Quotient.mk P) v.seventh hz)

def w2 : Witness 2 :=
  witness (by decide) ⟨2,2,-1,-1,1,0,-1⟩ ⟨2,168,-602,2310,-1260,294,-14⟩
    (by decide) (by decide) (by decide) (by decide)

def w5 : Witness 5 :=
  witness (by decide) ⟨-5,1,2,-1,-1,1,0⟩ ⟨5,385,105,3395,315,315,35⟩
    (by decide) (by decide) (by decide) (by decide)

def w7 : Witness 7 :=
  witness (by decide) ⟨3,-3,-1,2,0,-1,1⟩ ⟨-7,203,3087,13545,1365,329,-21⟩
    (by decide) (by decide) (by decide) (by decide)

variable {p : ℕ} (W : Witness p)

theorem Witness.isPrime : Prime W.t := by
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [Ideal.absNorm_span_singleton, W.norm]
  exact (Nat.prime_iff.mp W.prime).irreducible

theorem Witness.unique {P : Ideal (𝓞 D7Field)} (hm : P.IsMaximal) (hp : (p : 𝓞 D7Field) ∈ P) :
    Ideal.span {W.t} = P := by
  have h := (Ideal.span_singleton_prime W.isPrime.ne_zero).mpr W.isPrime
  exact (h.isMaximal (by simpa using W.isPrime.ne_zero)).eq_of_le hm.ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr (W.support _ hm hp))

theorem Witness.norm_detects (x : 𝓞 D7Field) (hn : (p : ℤ) ∣ Algebra.norm ℤ x) :
    W.t ∣ x := by
  have hd : p ∣ Ideal.absNorm (Ideal.span {x}) := by
    rw [Ideal.absNorm_span_singleton]
    exact Int.natCast_dvd.mp hn
  obtain ⟨P, hm, he, hdiv⟩ :=
    Ideal.exists_isMaximal_dvd_of_dvd_absNorm' W.prime _ hd
  have hmem : (p : 𝓞 D7Field) ∈ P := by
    have hi : (p : ℤ) ∈ P.under ℤ := he ▸ Ideal.subset_span (Set.mem_singleton _)
    simpa using (Ideal.mem_under ℤ P).mp hi
  rw [← W.unique hm hmem] at hdiv
  exact Ideal.mem_span_singleton.mp ((Ideal.span_singleton_le_iff_mem _).mp
    (Ideal.dvd_iff_le.mp hdiv))

end Fermat57.DSeptic.Bad
end
end

section
noncomputable section
namespace Fermat57.DSeptic.Bad
open NumberField Fermat57.Descent IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField
local instance dprimeBad : Fact (Irreducible (septic (5^9))) := ⟨d7_irred⟩
variable {p : ℕ} (W : Witness p)

theorem Witness.tnorm :
    padicValRat p (Algebra.norm ℚ (W.t : D7Field)) = 1 := by
  rw [← Algebra.coe_norm_int]
  rcases Int.natAbs_eq_iff.mp W.norm with h|h
  · rw [h, Int.cast_natCast, padicValRat.self W.prime.one_lt]
  · rw [h, Int.cast_neg, Int.cast_natCast, padicValRat.neg, padicValRat.self W.prime.one_lt]

theorem int_ne {a : 𝓞 D7Field} (h : a ≠ 0) : (a : D7Field) ≠ 0 :=
  fun ha => h (Subtype.ext ha)

theorem norm_ne {a : 𝓞 D7Field} (h : a ≠ 0) : Algebra.norm ℚ (a : D7Field) ≠ 0 :=
  mt Algebra.norm_eq_zero_iff.mp (int_ne h)

variable (w : HeightOneSpectrum (𝓞 D7Field))

theorem Witness.int_value (hp : (p : 𝓞 D7Field) ∈ w.asIdeal) (a : 𝓞 D7Field) (ha : a ≠ 0) :
    w.valuation D7Field (a:D7Field) =
    (w.valuation D7Field (W.t:D7Field)) ^ padicValRat p (Algebra.norm ℚ (a:D7Field)) := by
  let _ : Fact p.Prime := ⟨W.prime⟩
  obtain ⟨b,hb,harr⟩ := (FiniteMultiplicity.of_prime_left W.isPrime ha).exists_eq_pow_mul_and_not_dvd
  have hb0 : b ≠ 0 := by rintro rfl; exact harr (dvd_zero _)
  have hv : w.valuation D7Field (b:D7Field) = 1 := by
    apply (w.valuation_eq_one_iff_notMem (K:=D7Field) (r:=b)).mpr
    rw [← W.unique (w.isPrime.isMaximal w.ne_bot) hp, Ideal.mem_span_singleton]
    exact harr
  have hbN : padicValRat p (Algebra.norm ℚ (b:D7Field)) = 0 := by
    rw [← Algebra.coe_norm_int, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd
      (fun h => harr (W.norm_detects b h)), Nat.cast_zero]
  have hfrac : (a:D7Field) = (W.t:D7Field) ^ multiplicity W.t a * (b:D7Field) := by
    simpa using congrArg (algebraMap (𝓞 D7Field) D7Field) hb
  rw [hfrac, Valuation.map_mul, Valuation.map_pow, hv, mul_one, map_mul, map_pow,
    padicValRat.mul (pow_ne_zero _ (norm_ne W.isPrime.ne_zero)) (norm_ne hb0),
    padicValRat.pow, W.tnorm, hbN, mul_one, add_zero, zpow_natCast]

theorem Witness.field_value (hp : (p : 𝓞 D7Field) ∈ w.asIdeal) (x : D7Field) (hx : x ≠ 0) :
    w.valuation D7Field x = (w.valuation D7Field (W.t:D7Field)) ^ padicValRat p (Algebra.norm ℚ x) := by
  let _ : Fact p.Prime := ⟨W.prime⟩
  obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective (𝓞 D7Field) x
  change (a : D7Field) / (b : D7Field) = x at hab
  have hb0 : b ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨b,hb⟩
  have ha0 : a ≠ 0 := by
    intro he
    apply hx
    rw [← hab, he]
    simp
  have hn := (w.valuation D7Field).ne_zero_iff.mpr (int_ne W.isPrime.ne_zero)
  have norm_div : Algebra.norm ℚ ((a:D7Field)/(b:D7Field)) =
      Algebra.norm ℚ (a:D7Field) / Algebra.norm ℚ (b:D7Field) := by
    apply (eq_div_iff (norm_ne hb0)).mpr
    rw [← map_mul, div_mul_cancel₀ _ (int_ne hb0)]
  rw [← hab, Valuation.map_div, W.int_value w hp a ha0, W.int_value w hp b hb0,
    norm_div, padicValRat.div (norm_ne ha0) (norm_ne hb0), zpow_sub₀ hn]

include W in
theorem Witness.parity (hp : (p : 𝓞 D7Field) ∈ w.asIdeal) (x : D7Field)
    (h : IsSquare (Algebra.norm ℚ x)) :
    ∃ z : D7Field, w.valuation D7Field x = w.valuation D7Field z ^ 2 := by
  let _ : Fact p.Prime := ⟨W.prime⟩
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  obtain ⟨y,he⟩ := h
  refine ⟨(W.t : D7Field) ^ padicValRat p y, ?_⟩
  rw [W.field_value w hp x hx, he, ← pow_two, padicValRat.pow, mul_comm,
    zpow_mul, zpow_natCast, map_zpow₀]

theorem d7_bad (h : (70 : 𝓞 D7Field) ∈ w.asIdeal) (x : D7Field)
    (hx : IsSquare (Algebra.norm ℚ x)) :
    ∃ z : D7Field, w.valuation D7Field x = w.valuation D7Field z ^ 2 := by
  rw [show (70 : 𝓞 D7Field) = 2 * (5 * 7) by norm_num] at h
  rcases w.isPrime.mem_or_mem h with h2|h57
  · exact w2.parity w (by simpa using h2) x hx
  rcases w.isPrime.mem_or_mem h57 with h5|h7
  · exact w5.parity w (by simpa using h5) x hx
  · exact w7.parity w (by simpa using h7) x hx

open Polynomial

theorem d7_mumford_bad (h : (70 : 𝓞 D7Field) ∈ w.asIdeal) {A B : ℚ[X]}
    (hA : A.Monic) (hdiv : A ∣ septic (5^9) - B^2) :
    ∃ z : D7Field, w.valuation D7Field
      ((-1 : D7Field)^A.natDegree * AdjoinRoot.mk (septic (5^9)) A) = w.valuation D7Field z ^ 2 := by
  apply d7_bad w h
  have hf : (septic (5^9)).Monic := monic_X_pow_sub_C _ (by decide)
  exact ⟨A.resultant B, (signed_norm_of_mumford hf hA (dvd_sub_comm.mp hdiv)).trans (pow_two _)⟩

end Fermat57.DSeptic.Bad
end
end

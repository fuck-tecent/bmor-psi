import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

noncomputable section
open scoped NumberField BigOperators Classical
namespace OAI.PrimeDegreePackets

def idealsOverPrime (K : Type*) [Field K] [NumberField K] (p : ℕ) : Finset (Ideal (𝓞 K)) :=
  @Multiset.toFinset _ (Classical.decEq _) (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K))))

lemma mem_idealsOverPrime_iff (K : Type*) [Field K] [NumberField K]
    {p : ℕ} (hp : p ≠ 0) (P : Ideal (𝓞 K)) :
    P ∈ idealsOverPrime K p ↔ P.IsPrime ∧ (p : 𝓞 K) ∈ P := by
  have hspan : (Ideal.span {(p : 𝓞 K)}) ≠ ⊥ := by
    simpa only [ne_eq, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero] using hp
  rw [idealsOverPrime, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hspan,
    Ideal.span_singleton_le_iff_mem]

variable (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
variable [Algebra F E]

 

def primeIdealTowerEquiv (p : ℕ) (hp : p ≠ 0) :
    (Σ P : idealsOverPrime F p, Ideal.primesOver P.val (𝓞 E)) ≃ idealsOverPrime E p := by
  let f : (Σ P : idealsOverPrime F p, Ideal.primesOver P.val (𝓞 E)) →
      idealsOverPrime E p := fun IQ => by
    refine ⟨IQ.2.val, (mem_idealsOverPrime_iff E hp _).mpr ⟨IQ.2.property.1, ?_⟩⟩
    have hP := ((mem_idealsOverPrime_iff F hp _).mp IQ.1.property).2
    rw [IQ.2.property.2.over] at hP
    simpa only [Ideal.mem_under, map_natCast] using hP
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨P, Q⟩ ⟨P', Q'⟩ he
    have hQ : Q.val = Q'.val := congrArg Subtype.val he
    have hP : P = P' := Subtype.ext (by
      rw [Q.property.2.over, Q'.property.2.over, hQ])
    cases hP
    exact congrArg (Sigma.mk P) (Subtype.ext hQ)
  · intro Q
    have hQ := (mem_idealsOverPrime_iff E hp _).mp Q.property
    let : Q.val.IsPrime := hQ.1
    have hP : Q.val.under (𝓞 F) ∈ idealsOverPrime F p := by
      apply (mem_idealsOverPrime_iff F hp _).mpr
      refine ⟨inferInstance, ?_⟩
      simpa only [Ideal.mem_under, map_natCast] using hQ.2
    refine ⟨⟨⟨Q.val.under (𝓞 F), hP⟩, ⟨Q.val, hQ.1, inferInstance⟩⟩, ?_⟩
    rfl

lemma primeIdealTowerEquiv_val (p : ℕ) (hp : p ≠ 0)
    (PQ : Σ P : idealsOverPrime F p, Ideal.primesOver P.val (𝓞 E)) :
    (primeIdealTowerEquiv F E p hp PQ).val = PQ.2.val := rfl

 

def primeIdealEulerFactor (K : Type*) [Field K] [NumberField K] (p : ℕ) (s : ℂ) : ℂ :=
  ∏ P : idealsOverPrime K p, (1 - (Ideal.absNorm P.val : ℂ) ^ (-s))⁻¹

lemma primeIdealEulerFactor_eq_pow {p : ℕ} (hp : p ≠ 0) (n : ℕ) (s : ℂ)
    (hc : ∀ P : idealsOverPrime F p, Nat.card (Ideal.primesOver P.val (𝓞 E)) = n)
    (hn : ∀ P : idealsOverPrime F p, ∀ Q : Ideal.primesOver P.val (𝓞 E),
      Ideal.absNorm Q.val = Ideal.absNorm P.val) :
    primeIdealEulerFactor E p s = primeIdealEulerFactor F p s ^ n := by
  let (P : idealsOverPrime F p) : Fintype (Ideal.primesOver P.val (𝓞 E)) :=
    by
      let : P.val.IsPrime := ((mem_idealsOverPrime_iff F hp _).mp P.property).1
      exact (Algebra.QuasiFinite.finite_primesOver P.val).fintype
  unfold primeIdealEulerFactor
  rw [← (primeIdealTowerEquiv F E p hp).prod_comp]
  simp only [primeIdealTowerEquiv_val, Fintype.prod_sigma, hn]
  simp only [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hc]
  exact Finset.prod_pow _ _ _

end OAI.PrimeDegreePackets

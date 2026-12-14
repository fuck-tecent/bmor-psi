import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai33
import Mathlib.Data.ZMod.Basic

/-!
Odd-prime residue scaling bijection R_p |-> 2^s * R_p (mod p) for E = {2}.
Transfers the h = 1, E = {2} model trace moment and prohibited density from
the ported OpenAI Family 007 base (openai/math commit 231fff3d, Apache License 2.0)
uniformly to every shift h = 2^s.
-/

namespace DyadicChowlaOai007
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma dyadicExcluded_dvd (s p : ℕ) (hp : p.Prime) (hd : p ∣ 2 ^ s) :
    p ∈ ({2} : Finset ℕ) := by
  have h2 : p ∣ 2 := hp.dvd_of_dvd_pow hd
  have hpeq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
  simp [hpeq]

lemma dyadicExcluded_one (p : ℕ) (hp : p.Prime) (hd : p ∣ 1) :
    p ∈ ({2} : Finset ℕ) := by
  exact (hp.not_dvd_one hd).elim

lemma odd_prime_ne_two_of_mem_canonical_pool (h : ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ ({2} : Finset ℕ))
    {p : ℕ} (hp : p ∈ (canonicalTraceFamily h ({2} : Finset ℕ) W L eligible hL hW hE).P ∪
      (canonicalTraceFamily h ({2} : Finset ℕ) W L eligible hL hW hE).Q) :
    p ≠ 2 := by
  rcases mem_union.mp hp with hpP | hpQ
  · obtain ⟨j, hj⟩ := mem_primeTuplePool.mp hpP
    have hmem := centeredPrimeSupply_mem hj
    intro h2
    exact hmem.2.2.1 (by simp [h2])
  · have hnot : p ∉ ({2} : Finset ℕ) := (mem_sdiff.mp hpQ).2
    intro h2
    exact hnot (by simp [h2])

lemma odd_prime_coprime_pow_two (s p : ℕ) (hp : p.Prime) (hne : p ≠ 2) :
    Nat.Coprime (2 ^ s) p := by
  apply Nat.Coprime.pow_left s
  exact (Nat.coprime_primes Nat.prime_two hp).mpr hne.symm

lemma odd_prime_isUnit_pow_two (s p : ℕ) (hp : p.Prime) (hne : p ≠ 2) :
    IsUnit (((2 ^ s : ℕ) : ZMod p)) :=
  (ZMod.isUnit_iff_coprime (2 ^ s) p).mpr (odd_prime_coprime_pow_two s p hp hne)

lemma odd_prime_dvd_mul_pow_two (s p : ℕ) (hp : p.Prime) (hne : p ≠ 2) (z : ℤ) :
    (p : ℤ) ∣ ((2 ^ s : ℕ) : ℤ) * z ↔ (p : ℤ) ∣ z := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.cast_mul, Int.cast_natCast]
  have hu : IsUnit (((2 ^ s : ℕ) : ZMod p)) := odd_prime_isUnit_pow_two s p hp hne
  exact hu.mul_right_eq_zero

def stridedPrimeBlockEmbedding {J : ℕ} {P : Fin J → Finset ℕ} (h M : ℕ) :
    (((j : Fin J) → P j) × Fin M) → (((j : Fin J) → P j) × ℤ) :=
  fun x => (x.1, ((h * x.2.val : ℕ) : ℤ))

lemma stridedPrimeBlockEmbedding_injective {J : ℕ} {P : Fin J → Finset ℕ}
    (h M : ℕ) (hh : 0 < h) :
    Function.Injective (stridedPrimeBlockEmbedding (P := P) h M) := by
  intro a b hab
  apply Prod.ext
  · exact congrArg (fun z : ((j : Fin J) → P j) × ℤ => z.1) hab
  · apply Fin.ext
    have he : ((h * a.2.val : ℕ) : ℤ) = ((h * b.2.val : ℕ) : ℤ) := congrArg Prod.snd hab
    have hnat : h * a.2.val = h * b.2.val := by exact_mod_cast he
    exact Nat.eq_of_mul_eq_mul_left hh hnat

/-- Coordinate scaling `k |-> (h * k) mod p` on `Fin B`, leaving padded coordinates `k >= p` fixed. -/
def scaleResidue (h p B : ℕ) (hp : 0 < p) (hpB : p ≤ B) (k : Fin B) : Fin B :=
  if k.val < p then ⟨Nat.mod (h * k.val) p, (Nat.mod_lt _ hp).trans_le hpB⟩ else k

lemma scaleResidue_lt_iff (h p B : ℕ) (hp : 0 < p) (hpB : p ≤ B) (k : Fin B) :
    (scaleResidue h p B hp hpB k).val < p ↔ k.val < p := by
  unfold scaleResidue
  split_ifs with hk
  · exact ⟨fun _ => hk, fun _ => Nat.mod_lt _ hp⟩
  · exact ⟨fun hlt => (hk hlt).elim, fun hlt => (hk hlt).elim⟩

lemma scaleResidue_zmod (h p B : ℕ) (hp : 0 < p) (hpB : p ≤ B) (k : Fin B) (hk : k.val < p) :
    ((scaleResidue h p B hp hpB k).val : ZMod p) = (h : ZMod p) * (k.val : ZMod p) := by
  simp only [scaleResidue, hk, ↓reduceIte]
  rw [show Nat.mod (h * k.val) p = (h * k.val) % p from rfl]
  rw [ZMod.natCast_mod, Nat.cast_mul]

lemma scaleResidue_injective (h p B : ℕ) (hp : 0 < p) (hpB : p ≤ B) (hcop : Nat.Coprime h p) :
    Function.Injective (scaleResidue h p B hp hpB) := by
  intro a b hab
  have hlt : a.val < p ↔ b.val < p := by
    rw [← scaleResidue_lt_iff h p B hp hpB a, hab, scaleResidue_lt_iff h p B hp hpB b]
  by_cases ha : a.val < p
  · have hb : b.val < p := hlt.mp ha
    have hz : ((scaleResidue h p B hp hpB a).val : ZMod p) =
        ((scaleResidue h p B hp hpB b).val : ZMod p) := by rw [hab]
    rw [scaleResidue_zmod h p B hp hpB a ha, scaleResidue_zmod h p B hp hpB b hb] at hz
    have hu : IsUnit (h : ZMod p) := (ZMod.isUnit_iff_coprime h p).mpr hcop
    have hza : (a.val : ZMod p) = (b.val : ZMod p) := hu.mul_left_cancel hz
    have hmod : a.val % p = b.val % p := (ZMod.natCast_eq_natCast_iff' a.val b.val p).mp hza
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
    exact Fin.ext hmod
  · have hb : ¬b.val < p := fun h => ha (hlt.mpr h)
    simpa only [scaleResidue, ha, hb, ↓reduceIte] using hab

lemma scaleResidue_bijective (h p B : ℕ) (hp : 0 < p) (hpB : p ≤ B) (hcop : Nat.Coprime h p) :
    Function.Bijective (scaleResidue h p B hp hpB) :=
  (Finite.injective_iff_bijective).mp (scaleResidue_injective h p B hp hpB hcop)

lemma scaleResidue_weight (h p B : ℕ) (hp : 0 < p) (hpB : p ≤ B) (k : Fin B) :
    (uniformResidueLaw B p hp hpB).weight (scaleResidue h p B hp hpB k) =
      (uniformResidueLaw B p hp hpB).weight k := by
  unfold uniformResidueLaw
  simp only [scaleResidue_lt_iff]

noncomputable def scaleResidueEquiv {ι : Type*} [Fintype ι]
    (h B : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (hcop : ∀ i, Nat.Coprime h (p i)) :
    (ι → Fin B) ≃ (ι → Fin B) :=
  Equiv.piCongrRight fun i =>
    Equiv.ofBijective (scaleResidue h (p i) B (hp i) (hpB i))
      (scaleResidue_bijective h (p i) B (hp i) (hpB i) (hcop i))

lemma scaleResidueEquiv_apply {ι : Type*} [Fintype ι]
    (h B : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (hcop : ∀ i, Nat.Coprime h (p i)) (x : ι → Fin B) (i : ι) :
    scaleResidueEquiv h B p hp hpB hcop x i = scaleResidue h (p i) B (hp i) (hpB i) (x i) := rfl

lemma scaleResidueEquiv_independent_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h B : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (hcop : ∀ i, Nat.Coprime h (p i)) (x : ι → Fin B) :
    (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).weight
        (scaleResidueEquiv h B p hp hpB hcop x) =
      (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).weight x := by
  simp only [FiniteLaw.independent, scaleResidueEquiv_apply, scaleResidue_weight]

lemma scaleResidueEquiv_independent_average {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h B : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (hcop : ∀ i, Nat.Coprime h (p i)) (f : (ι → Fin B) → ℝ) :
    (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average f =
      (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
        (fun x => f (scaleResidueEquiv h B p hp hpB hcop x)) := by
  unfold FiniteLaw.average
  rw [← Equiv.sum_comp (scaleResidueEquiv h B p hp hpB hcop)]
  apply sum_congr rfl
  intro x _
  rw [scaleResidueEquiv_independent_weight]

lemma signedStep_displacement_pow_two (s : ℕ) (a : SignedStep) :
    a.displacement (2 ^ s) = ((2 ^ s : ℕ) : ℤ) * a.displacement 1 := by
  rcases a with ⟨b, d, q⟩
  cases b <;> simp [SignedStep.displacement] <;> ring

lemma wordDisplacement_pow_two (s : ℕ) (w : List SignedStep) :
    wordDisplacement (2 ^ s) w = ((2 ^ s : ℕ) : ℤ) * wordDisplacement 1 w := by
  induction w with
  | nil => simp
  | cons a w ih =>
      simp only [wordDisplacement_cons, signedStep_displacement_pow_two, ih]
      ring

lemma forwardProhibited_pow_two_iff (s sLen : ℕ) (supply : ℕ → ℕ → Prop)
    (hodd : ∀ d q, supply d q → ∀ p, p.Prime → p ∣ d → p ≠ 2) (w : List SignedStep) :
    ForwardProhibited (2 ^ s) sLen supply w ↔ ForwardProhibited 1 sLen supply w := by
  unfold ForwardProhibited
  refine and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun hsup => and_congr_right fun _ => and_congr_right fun _ => ?_
  apply exists_congr
  intro p
  refine and_congr_right fun hp0 => and_congr_right fun _ => ?_
  apply exists_congr
  intro a
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [wordDisplacement_pow_two]
  obtain ⟨hpprime, step0, hget, hpd⟩ := hp0
  have hmem : step0 ∈ w := List.mem_of_getElem? hget
  have hne2 : p ≠ 2 := hodd step0.tuple step0.padding (hsup step0 hmem) p hpprime hpd
  exact odd_prime_dvd_mul_pow_two s p hpprime hne2 _

lemma minimalWord_forwardProhibited_pow_two_iff (s sLen : ℕ) (supply : ℕ → ℕ → Prop)
    (hodd : ∀ d q, supply d q → ∀ p, p.Prime → p ∣ d → p ≠ 2) (w : List SignedStep) :
    MinimalWord (ForwardProhibited (2 ^ s) sLen supply) w ↔
      MinimalWord (ForwardProhibited 1 sLen supply) w := by
  unfold MinimalWord
  rw [forwardProhibited_pow_two_iff s sLen supply hodd]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro u
  apply imp_congr_right
  intro _
  apply imp_congr_right
  intro _
  rw [forwardProhibited_pow_two_iff s sLen supply hodd]

lemma odd_squarefree_dvd_iff {Pset : Finset ℕ} (hprime : ∀ p ∈ Pset, p.Prime)
    (hodd : ∀ p ∈ Pset, p ≠ 2) (s : ℕ) (m : ℕ) (hsq : Squarefree m)
    (hsub : m.primeFactors ⊆ Pset) (x y : ℤ)
    (hxy : ∀ p ∈ Pset, (x : ZMod p) = ((2 ^ s : ℕ) : ZMod p) * (y : ZMod p)) :
    (m : ℤ) ∣ x ↔ (m : ℤ) ∣ y := by
  have hm0 : m ≠ 0 := hsq.ne_zero
  have hmprod : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hsq
  have hcop : Pairwise fun p q : m.primeFactors => Nat.Coprime p.val q.val := by
    intro a b hab
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors a.property)
      (Nat.prime_of_mem_primeFactors b.property)).mpr (fun he => hab (Subtype.ext he))
  have hiff (z : ℤ) : (m : ℤ) ∣ z ↔ ∀ p ∈ m.primeFactors, (p : ℤ) ∣ z := by
    constructor
    · intro hz p hp
      have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
      exact (Int.natCast_dvd_natCast.mpr hpm).trans hz
    · intro hall
      have hdiv : (∏ p ∈ m.primeFactors, (p : ℤ)) ∣ z := by
        have hcopZ : Set.Pairwise (↑m.primeFactors : Set ℕ) fun a b => IsCoprime (a : ℤ) (b : ℤ) := by
          intro a ha b hb hab
          exact Nat.isCoprime_iff_coprime.mpr
            ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
              (Nat.prime_of_mem_primeFactors hb)).mpr hab)
        exact Finset.prod_dvd_of_coprime hcopZ hall
      have hcast : (∏ p ∈ m.primeFactors, (p : ℤ)) = (m : ℤ) := by
        rw [← Nat.cast_prod, hmprod]
      rwa [hcast] at hdiv
  rw [hiff x, hiff y]
  apply forall₂_congr
  intro p hp
  have hpP : p ∈ Pset := hsub hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hxy p hpP]
  exact (odd_prime_isUnit_pow_two s p (hprime p hpP) (hodd p hpP)).mul_right_eq_zero

lemma positiveWord_pow_two_iff {Pset : Finset ℕ} (hprime : ∀ p ∈ Pset, p.Prime)
    (hodd : ∀ p ∈ Pset, p ≠ 2) (s : ℕ) (w : List SignedStep)
    (hwsq : ∀ a ∈ w, Squarefree (a.padding * a.tuple))
    (hwsub : ∀ a ∈ w, (a.padding * a.tuple).primeFactors ⊆ Pset)
    (x y : ℤ)
    (hxy : ∀ p ∈ Pset, (x : ZMod p) = ((2 ^ s : ℕ) : ZMod p) * (y : ZMod p)) :
    PositiveWord (2 ^ s) x w ↔ PositiveWord 1 y w := by
  induction w generalizing x y with
  | nil => simp
  | cons a w ih =>
      simp only [positiveWord_cons]
      have ha_sq : Squarefree (a.padding * a.tuple) := hwsq a (List.mem_cons_self ..)
      have ha_sub : (a.padding * a.tuple).primeFactors ⊆ Pset := hwsub a (List.mem_cons_self ..)
      have hdiv : a.divisor ∣ x ↔ a.divisor ∣ y := by
        have hcast : a.divisor = ((a.padding * a.tuple : ℕ) : ℤ) := by
          simp [SignedStep.divisor, Nat.cast_mul]
        rw [hcast]
        exact odd_squarefree_dvd_iff hprime hodd s (a.padding * a.tuple) ha_sq ha_sub x y hxy
      apply and_congr hdiv
      apply ih (fun b hb => hwsq b (List.mem_cons_of_mem _ hb))
        (fun b hb => hwsub b (List.mem_cons_of_mem _ hb))
      intro p hp
      rw [signedStep_displacement_pow_two, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        Int.cast_add, hxy p hp]
      ring

lemma prohibitedSite_pow_two_iff {h J M : ℕ} (F : ProhibitedPrimeFamily h J M)
    (hodd : ∀ p ∈ F.P ∪ F.Q, p ≠ 2) (s sLen : ℕ) (x y : ℤ)
    (hxy : ∀ p ∈ F.P ∪ F.Q, (x : ZMod p) = ((2 ^ s : ℕ) : ZMod p) * (y : ZMod p)) :
    ProhibitedSite (2 ^ s) sLen (fun d q => (d, q) ∈ F.pairs) x ↔
      ProhibitedSite 1 sLen (fun d q => (d, q) ∈ F.pairs) y := by
  have hoddSupply : ∀ d q, (d, q) ∈ F.pairs → ∀ p, p.Prime → p ∣ d → p ≠ 2 := by
    intro d q hdq p hp hpd
    have hmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, (F.tuple_squarefree _ hdq).ne_zero⟩
    exact hodd p (mem_union_left _ (F.tuple_pool _ hdq hmem))
  have hprimePool : ∀ p ∈ F.P ∪ F.Q, p.Prime := fun p hp => F.prime ⟨p, hp⟩
  unfold ProhibitedSite ProhibitedWitness
  apply exists_congr
  intro w
  rw [minimalWord_forwardProhibited_pow_two_iff s sLen _ hoddSupply w]
  apply and_congr_left
  intro hmin
  have hsup : ∀ a ∈ w, (a.tuple, a.padding) ∈ F.pairs := hmin.1.2.2.1
  apply positiveWord_pow_two_iff hprimePool hodd s w
    (fun a ha => F.whole_squarefree _ (hsup a ha)) _ x y hxy
  intro a ha p hp
  have hdq := hsup a ha
  rw [Nat.primeFactors_mul (F.padding_squarefree _ hdq).ne_zero
    (F.tuple_squarefree _ hdq).ne_zero, mem_union] at hp
  rcases hp with hp | hp
  · exact mem_union_right _ (F.padding_pool _ hdq hp)
  · exact mem_union_left _ (F.tuple_pool _ hdq hp)

lemma prime_dvd_iff_of_zmod_pow_two (s p : ℕ) (hp : p.Prime) (hne : p ≠ 2) (x y : ℤ)
    (hxy : (x : ZMod p) = ((2 ^ s : ℕ) : ZMod p) * (y : ZMod p)) :
    (p : ℤ) ∣ x ↔ (p : ℤ) ∣ y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hxy]
  exact (odd_prime_isUnit_pow_two s p hp hne).mul_right_eq_zero

lemma actualPaddingDegree_pow_two_eq (Qp : Finset ℕ) (hprime : ∀ p ∈ Qp, p.Prime)
    (hodd : ∀ p ∈ Qp, p ≠ 2) (s : ℕ) (x y : ℤ)
    (hxy : ∀ p ∈ Qp, (x : ZMod p) = ((2 ^ s : ℕ) : ZMod p) * (y : ZMod p)) :
    actualPaddingDegree Qp x = actualPaddingDegree Qp y := by
  unfold actualPaddingDegree
  congr 1
  ext p
  simp only [mem_filter]
  apply and_congr_right
  intro hp
  exact prime_dvd_iff_of_zmod_pow_two s p (hprime p hp) (hodd p hp) x y (hxy p hp)

lemma actualPaddingVertex_pow_two_eq (Qp : Finset ℕ) (hprime : ∀ p ∈ Qp, p.Prime)
    (hodd : ∀ p ∈ Qp, p ≠ 2) (s : ℕ) (x y : ℤ)
    (hxy : ∀ p ∈ Qp, (x : ZMod p) = ((2 ^ s : ℕ) : ZMod p) * (y : ZMod p)) :
    actualPaddingVertex Qp x = actualPaddingVertex Qp y := by
  unfold actualPaddingVertex actualPaddingWeight
  rw [actualPaddingDegree_pow_two_eq Qp hprime hodd s x y hxy]

lemma actualPaddingDegreeCut_pow_two_iff (Qp : Finset ℕ) (hprime : ∀ p ∈ Qp, p.Prime)
    (hodd : ∀ p ∈ Qp, p ≠ 2) (L : ℝ) (s : ℕ) (x y : ℤ)
    (hxy : ∀ p ∈ Qp, (x : ZMod p) = ((2 ^ s : ℕ) : ZMod p) * (y : ZMod p)) :
    actualPaddingDegreeCut Qp L x ↔ actualPaddingDegreeCut Qp L y := by
  unfold actualPaddingDegreeCut
  rw [actualPaddingDegree_pow_two_eq Qp hprime hodd s x y hxy]

lemma centeredTuple_pow_two_eq (Pset : Finset ℕ) (hprime : ∀ p ∈ Pset, p.Prime)
    (hodd : ∀ p ∈ Pset, p ≠ 2) (s : ℕ) (x y : ℤ)
    (hxy : ∀ p ∈ Pset, (x : ZMod p) = ((2 ^ s : ℕ) : ZMod p) * (y : ZMod p)) :
    centeredTuple Pset x = centeredTuple Pset y := by
  unfold centeredTuple
  apply prod_congr rfl
  intro p hp
  simp only [prime_dvd_iff_of_zmod_pow_two s p (hprime p hp) (hodd p hp) x y (hxy p hp)]

lemma paddingDensity_pow_two_eq (Qp Q : Finset ℕ) (hprime : ∀ p ∈ Qp, p.Prime)
    (hodd : ∀ p ∈ Qp, p ≠ 2) (hsq : ∀ q ∈ Q, Squarefree q)
    (hsub : ∀ q ∈ Q, q.primeFactors ⊆ Qp)
    (u : ℕ → ℝ) (eligible : ℕ → Prop) (s : ℕ) (x y : ℤ)
    (hxy : ∀ p ∈ Qp, (x : ZMod p) = ((2 ^ s : ℕ) : ZMod p) * (y : ZMod p)) :
    paddingDensity Q u eligible (actualPaddingVertex Qp) x =
      paddingDensity Q u eligible (actualPaddingVertex Qp) y := by
  unfold paddingDensity
  rw [actualPaddingVertex_pow_two_eq Qp hprime hodd s x y hxy]
  congr 1
  apply sum_congr rfl
  intro q hq
  simp only [odd_squarefree_dvd_iff hprime hodd s q (hsq q hq) (hsub q hq) x y hxy]

lemma residueLaw_average_transport {h1 h2 J M B : ℕ}
    (F1 : ProhibitedPrimeFamily h1 J M) (F2 : ProhibitedPrimeFamily h2 J M)
    (hB1 : ∀ p ∈ F1.P ∪ F1.Q, p ≤ B) (hB2 : ∀ p ∈ F2.P ∪ F2.Q, p ≤ B)
    (hPQ : F1.P ∪ F1.Q = F2.P ∪ F2.Q)
    (h : ℕ) (hcop : ∀ p ∈ F1.P ∪ F1.Q, Nat.Coprime h p)
    (f2 : (↥(F2.P ∪ F2.Q) → Fin B) → ℝ) (f1 : (↥(F1.P ∪ F1.Q) → Fin B) → ℝ)
    (hfg : ∀ r : ↥(F1.P ∪ F1.Q) → Fin B,
      (∀ p : ↥(F1.P ∪ F1.Q), (r p).val < p.val) →
      f2 (fun p => scaleResidue h p.val B (F2.prime p).pos (hB2 _ p.property)
        (r ⟨p.val, hPQ.symm ▸ p.property⟩)) = f1 r) :
    (F2.residueLaw B hB2).average f2 = (F1.residueLaw B hB1).average f1 := by
  let eIdx : ↥(F1.P ∪ F1.Q) ≃ ↥(F2.P ∪ F2.Q) :=
    { toFun := fun p => ⟨p.val, hPQ ▸ p.property⟩
      invFun := fun p => ⟨p.val, hPQ.symm ▸ p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eCoord (p : ↥(F2.P ∪ F2.Q)) : Fin B ≃ Fin B :=
    Equiv.ofBijective (scaleResidue h p.val B (F2.prime p).pos (hB2 _ p.property))
      (scaleResidue_bijective h p.val B (F2.prime p).pos (hB2 _ p.property)
        (hcop p.val (hPQ.symm ▸ p.property)))
  let eTot : (↥(F1.P ∪ F1.Q) → Fin B) ≃ (↥(F2.P ∪ F2.Q) → Fin B) :=
    (Equiv.piCongrLeft (fun _ => Fin B) eIdx).trans (Equiv.piCongrRight eCoord)
  have heTot (r : ↥(F1.P ∪ F1.Q) → Fin B) (p : ↥(F2.P ∪ F2.Q)) :
      eTot r p = scaleResidue h p.val B (F2.prime p).pos (hB2 _ p.property)
        (r ⟨p.val, hPQ.symm ▸ p.property⟩) := rfl
  unfold FiniteLaw.average ProhibitedPrimeFamily.residueLaw
  rw [← Equiv.sum_comp eTot]
  apply sum_congr rfl
  intro r _
  have hw_eq :
      (FiniteLaw.independent (fun p : ↥(F2.P ∪ F2.Q) =>
        uniformResidueLaw B p.val (F2.prime p).pos (hB2 _ p.property))).weight (eTot r) =
      (FiniteLaw.independent (fun p : ↥(F1.P ∪ F1.Q) =>
        uniformResidueLaw B p.val (F1.prime p).pos (hB1 _ p.property))).weight r := by
    simp only [FiniteLaw.independent, heTot, scaleResidue_weight]
    rw [← Equiv.prod_comp eIdx]
    apply prod_congr rfl
    intro p _
    unfold uniformResidueLaw
    rfl
  rw [hw_eq]
  by_cases hw : (FiniteLaw.independent (fun p : ↥(F1.P ∪ F1.Q) =>
      uniformResidueLaw B p.val (F1.prime p).pos (hB1 _ p.property))).weight r = 0
  · simp [hw]
  · congr 1
    have hrlt : ∀ p : ↥(F1.P ∪ F1.Q), (r p).val < p.val :=
      (uniformResidueLaw_independent_support B (fun p => p.val)
        (fun p => (F1.prime p).pos) (fun p => hB1 _ p.property) r).mp hw
    exact hfg r hrlt

lemma strided_shiftMatrix_eq_base (s : ℕ) (W L : ℝ) (eligible : ℕ → ℕ → Prop)
    (hL : 1 ≤ L) (hW : 1 ≤ W) (M : ℕ) :
    let E : Finset ℕ := {2}
    let J := primeSupplyCount W L
    let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
    let Qp := paddingPrimeSupply E L
    let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
    let data1 := canonicalTraceFamily 1 E W L eligible hL hW dyadicExcluded_one
    let data2 := canonicalTraceFamily (2 ^ s) E W L eligible hL hW (dyadicExcluded_dvd s)
    let B := ⌊Real.exp L⌋₊
    let hB1 := canonicalTraceFamily_residue_bound 1 E W L eligible hL hW dyadicExcluded_one
    let hB2 := canonicalTraceFamily_residue_bound (2 ^ s) E W L eligible hL hW (dyadicExcluded_dvd s)
    let keep1 := fun n => ¬ProhibitedSite 1 ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data1.pairs) n
    let keep2 := fun n => ¬ProhibitedSite (2 ^ s) ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data2.pairs) n
    let weight1 := maskedSignedIntegerWeight Q actualPaddingCoefficient
      (fun d q => (d, q) ∈ data1.pairs) (actualPaddingVertex Qp)
      (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
      (fun _ => actualPaddingDegreeCut Qp L) 1 keep1
    let weight2 := maskedSignedIntegerWeight Q actualPaddingCoefficient
      (fun d q => (d, q) ∈ data2.pairs) (actualPaddingVertex Qp)
      (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
      (fun _ => actualPaddingDegreeCut Qp L) (2 ^ s) keep2
    (data2.residueLaw B hB2).average (fun r => matrixFrobeniusSq
      (shiftMatrix (stridedPrimeBlockEmbedding (P := P) (2 ^ s) M)
        (integerShiftNext Q (fun d => ∏ j, (d j).val) (2 ^ s))
        (physicalShiftWeight Q (fun d => ∏ j, (d j).val) (2 ^ s) (fun _ _ _ => True)
          (fun t n => weight2 t (n + data2.residueOrigin r))) ^ ⌊L⌋₊)) =
    (data1.residueLaw B hB1).average (fun r => matrixFrobeniusSq
      (shiftMatrix (primeBlockEmbedding (P := P) M)
        (integerShiftNext Q (fun d => ∏ j, (d j).val) 1)
        (physicalShiftWeight Q (fun d => ∏ j, (d j).val) 1 (fun _ _ _ => True)
          (fun t n => weight1 t (n + data1.residueOrigin r))) ^ ⌊L⌋₊)) := by
  dsimp only
  set E : Finset ℕ := {2}
  set J := primeSupplyCount W L
  set P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  set Qp := paddingPrimeSupply E L
  set Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  set data1 := canonicalTraceFamily 1 E W L eligible hL hW dyadicExcluded_one
  set data2 := canonicalTraceFamily (2 ^ s) E W L eligible hL hW (dyadicExcluded_dvd s)
  set B := ⌊Real.exp L⌋₊
  set hB1 := canonicalTraceFamily_residue_bound 1 E W L eligible hL hW dyadicExcluded_one
  set hB2 := canonicalTraceFamily_residue_bound (2 ^ s) E W L eligible hL hW (dyadicExcluded_dvd s)
  have hodd : ∀ p ∈ data1.P ∪ data1.Q, p ≠ 2 := fun p hp =>
    odd_prime_ne_two_of_mem_canonical_pool 1 W L eligible hL hW dyadicExcluded_one hp
  have hcop : ∀ p ∈ data1.P ∪ data1.Q, Nat.Coprime (2 ^ s) p := fun p hp =>
    odd_prime_coprime_pow_two s p (data1.prime ⟨p, hp⟩) (hodd p hp)
  have hPQ : data1.P ∪ data1.Q = data2.P ∪ data2.Q := rfl
  apply residueLaw_average_transport data1 data2 hB1 hB2 hPQ (2 ^ s) hcop
  intro r hrlt
  let r' : ↥(data2.P ∪ data2.Q) → Fin B :=
    fun p => scaleResidue (2 ^ s) p.val B (data2.prime p).pos (hB2 _ p.property)
      (r ⟨p.val, by rw [hPQ]; exact p.property⟩)
  change matrixFrobeniusSq _ = matrixFrobeniusSq _
  congr 1; congr 1
  have hprimeQ : ∀ p ∈ Qp, p.Prime := fun _ hp => paddingPrimeSupply_prime hp
  have hoddQ : ∀ p ∈ Qp, p ≠ 2 := fun p hp => hodd p (mem_union_right _ hp)
  have hsqQ : ∀ q ∈ Q, Squarefree q := fun q hq =>
    retainedPrimeDivisor_squarefree Qp hprimeQ (mem_filter.mp hq).1
  have hsubQ : ∀ q ∈ Q, q.primeFactors ⊆ Qp := fun q hq =>
    retainedPrimeDivisor_factors Qp hprimeQ (mem_filter.mp hq).1
  have hsite_zmod (n : ℤ) (p : ℕ) (hp : p ∈ data1.P ∪ data1.Q) :
      ((((2 ^ s : ℕ) : ℤ) * n + data2.residueOrigin r' : ℤ) : ZMod p) =
        ((2 ^ s : ℕ) : ZMod p) * ((n + data1.residueOrigin r : ℤ) : ZMod p) := by
    let p1 : ↥(data1.P ∪ data1.Q) := ⟨p, hp⟩
    let p2 : ↥(data2.P ∪ data2.Q) := ⟨p, by rw [← hPQ]; exact hp⟩
    have hspec2 : (data2.residueOrigin r' : ZMod p) = ((r' p2).val : ZMod p) :=
      data2.residueOrigin_spec r' p2
    have hspec1 : (data1.residueOrigin r : ZMod p) = ((r p1).val : ZMod p) :=
      data1.residueOrigin_spec r p1
    have hscale : ((r' p2).val : ZMod p) = ((2 ^ s : ℕ) : ZMod p) * ((r p1).val : ZMod p) :=
      scaleResidue_zmod (2 ^ s) p B (data2.prime p2).pos (hB2 p p2.property) (r p1) (hrlt p1)
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_add, hspec2, hscale, ← hspec1]
    ring
  have hkeep (n : ℤ) :
      (¬ProhibitedSite (2 ^ s) ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data2.pairs)
        (((2 ^ s : ℕ) : ℤ) * n + data2.residueOrigin r')) ↔
      (¬ProhibitedSite 1 ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data1.pairs)
        (n + data1.residueOrigin r)) := by
    apply not_congr
    exact prohibitedSite_pow_two_iff data1 hodd s ⌊L ^ (1 / 10 : ℝ)⌋₊
      (((2 ^ s : ℕ) : ℤ) * n + data2.residueOrigin r') (n + data1.residueOrigin r)
      (hsite_zmod n)
  have hmatrix :
        shiftMatrix (stridedPrimeBlockEmbedding (P := P) (2 ^ s) M)
          (integerShiftNext Q (fun d => ∏ j, (d j).val) (2 ^ s))
          (physicalShiftWeight Q (fun d => ∏ j, (d j).val) (2 ^ s) (fun _ _ _ => True)
            (fun t n => maskedSignedIntegerWeight Q actualPaddingCoefficient
              (fun d q => (d, q) ∈ data2.pairs) (actualPaddingVertex Qp)
              (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
              (fun _ => actualPaddingDegreeCut Qp L) (2 ^ s)
              (fun z => ¬ProhibitedSite (2 ^ s) ⌊L ^ (1 / 10 : ℝ)⌋₊
                (fun d q => (d, q) ∈ data2.pairs) z)
              t (n + data2.residueOrigin r'))) =
        shiftMatrix (primeBlockEmbedding (P := P) M)
          (integerShiftNext Q (fun d => ∏ j, (d j).val) 1)
          (physicalShiftWeight Q (fun d => ∏ j, (d j).val) 1 (fun _ _ _ => True)
            (fun t n => maskedSignedIntegerWeight Q actualPaddingCoefficient
              (fun d q => (d, q) ∈ data1.pairs) (actualPaddingVertex Qp)
              (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
              (fun _ => actualPaddingDegreeCut Qp L) 1
              (fun z => ¬ProhibitedSite 1 ⌊L ^ (1 / 10 : ℝ)⌋₊
                (fun d q => (d, q) ∈ data1.pairs) z)
              t (n + data1.residueOrigin r))) := by
      ext i j
      unfold shiftMatrix
      apply sum_congr rfl
      intro e _
      have hnext_iff :
          integerShiftNext Q (fun d => ∏ k, (d k).val) (2 ^ s) e
              (stridedPrimeBlockEmbedding (P := P) (2 ^ s) M i) =
            stridedPrimeBlockEmbedding (P := P) (2 ^ s) M j ↔
          integerShiftNext Q (fun d => ∏ k, (d k).val) 1 e
              (primeBlockEmbedding (P := P) M i) =
            primeBlockEmbedding (P := P) M j := by
        simp only [integerShiftNext, stridedPrimeBlockEmbedding, primeBlockEmbedding, Prod.mk.injEq]
        apply and_congr_right
        intro _
        rw [signedStep_displacement_pow_two]
        have h2pos : (2 : ℤ) ^ s ≠ 0 := by positivity
        push_cast
        constructor
        · intro heq
          apply mul_left_cancel₀ h2pos
          linarith
        · intro heq
          rw [← mul_add, heq]
      by_cases hne : integerShiftNext Q (fun d => ∏ k, (d k).val) 1 e
          (primeBlockEmbedding (P := P) M i) = primeBlockEmbedding (P := P) M j
      · rw [ite_eq_left (hnext_iff.mpr hne), ite_eq_left hne]
        simp only [physicalShiftWeight, stridedPrimeBlockEmbedding, primeBlockEmbedding, and_true]
        by_cases hdiff : i.1 ≠ e.1
        · rw [ite_eq_left hdiff, ite_eq_left hdiff]
          set t : SignedStep := ⟨e.2.2, ∏ k, (e.1 k).val, e.2.1⟩
          set n0 : ℤ := (i.2.val : ℤ)
          set n1 : ℤ := n0 + t.displacement 1
          have hcast0 : ((2 ^ s * i.2.val : ℕ) : ℤ) = ((2 ^ s : ℕ) : ℤ) * n0 := by
            push_cast; rfl
          have hdisp : ((2 ^ s : ℕ) : ℤ) * n0 + data2.residueOrigin r' + t.displacement (2 ^ s) =
              ((2 ^ s : ℕ) : ℤ) * n1 + data2.residueOrigin r' := by
            rw [signedStep_displacement_pow_two]
            dsimp only [n1]; ring
          have hadd1 : n0 + data1.residueOrigin r + t.displacement 1 =
              n1 + data1.residueOrigin r := by
            dsimp only [n1]; ring
          have htp_sub : t.tuple.primeFactors ⊆ data1.P := by
            have hmem : t.tuple ∈ primeTupleDivisors P :=
              mem_image.mpr ⟨e.1, mem_univ _, rfl⟩
            exact (primeTupleDivisors_arithmetic P (centeredPrimeBands_prime E _ W J)
              (centeredPrimeBands_disjoint E _ W J (Real.rpow_nonneg (zero_le_one.trans hL) _)
                (zero_le_one.trans hW)) hmem).2.2
          have htp_prime : ∀ p ∈ t.tuple.primeFactors, p.Prime := fun p hp =>
            Nat.prime_of_mem_primeFactors hp
          have htp_odd : ∀ p ∈ t.tuple.primeFactors, p ≠ 2 := fun p hp =>
            hodd p (mem_union_left _ (htp_sub hp))
          have hdir (a b : ℤ) (hab : b = a + (1 * t.padding * t.tuple : ℕ)) :
              directedIntegerEdge Q actualPaddingCoefficient (fun q => (t.tuple, q) ∈ data2.pairs)
                (actualPaddingVertex Qp) (centeredTuple t.tuple.primeFactors)
                L (Real.exp (4 * J)) (actualPaddingDegreeCut Qp L) (2 ^ s) t.tuple t.padding
                (((2 ^ s : ℕ) : ℤ) * a + data2.residueOrigin r')
                (((2 ^ s : ℕ) : ℤ) * b + data2.residueOrigin r') =
              directedIntegerEdge Q actualPaddingCoefficient (fun q => (t.tuple, q) ∈ data1.pairs)
                (actualPaddingVertex Qp) (centeredTuple t.tuple.primeFactors)
                L (Real.exp (4 * J)) (actualPaddingDegreeCut Qp L) 1 t.tuple t.padding
                (a + data1.residueOrigin r) (b + data1.residueOrigin r) := by
            unfold directedIntegerEdge
            have hstep_eq :
                (((2 ^ s : ℕ) : ℤ) * b + data2.residueOrigin r' =
                  ((2 ^ s : ℕ) : ℤ) * a + data2.residueOrigin r' + (2 ^ s * t.padding * t.tuple : ℕ)) ↔
                (b + data1.residueOrigin r = a + data1.residueOrigin r + (1 * t.padding * t.tuple : ℕ)) := by
              have h1 : b + data1.residueOrigin r = a + data1.residueOrigin r + (1 * t.padding * t.tuple : ℕ) := by
                rw [hab]; ring
              have h2 : ((2 ^ s : ℕ) : ℤ) * b + data2.residueOrigin r' =
                  ((2 ^ s : ℕ) : ℤ) * a + data2.residueOrigin r' + (2 ^ s * t.padding * t.tuple : ℕ) := by
                rw [hab]; push_cast; ring
              exact ⟨fun _ => h1, fun _ => h2⟩
            have hq_dvd :
                (t.padding : ℤ) ∣ ((2 ^ s : ℕ) : ℤ) * a + data2.residueOrigin r' ↔
                (t.padding : ℤ) ∣ a + data1.residueOrigin r :=
              odd_squarefree_dvd_iff hprimeQ hoddQ s t.padding (hsqQ _ e.2.1.property)
                (hsubQ _ e.2.1.property) _ _ (fun p hp => hsite_zmod a p (mem_union_right _ hp))
            have hkeep_a :
                integerEdgeKeep Q actualPaddingCoefficient (fun q => (t.tuple, q) ∈ data2.pairs)
                  (actualPaddingVertex Qp) L (Real.exp (4 * J)) (actualPaddingDegreeCut Qp L)
                  (((2 ^ s : ℕ) : ℤ) * a + data2.residueOrigin r') ↔
                integerEdgeKeep Q actualPaddingCoefficient (fun q => (t.tuple, q) ∈ data1.pairs)
                  (actualPaddingVertex Qp) L (Real.exp (4 * J)) (actualPaddingDegreeCut Qp L)
                  (a + data1.residueOrigin r) := by
              unfold integerEdgeKeep
              rw [paddingDensity_pow_two_eq Qp Q hprimeQ hoddQ hsqQ hsubQ _ _ s _ _
                    (fun p hp => hsite_zmod a p (mem_union_right _ hp)),
                  actualPaddingDegreeCut_pow_two_iff Qp hprimeQ hoddQ L s _ _
                    (fun p hp => hsite_zmod a p (mem_union_right _ hp))]
              rfl
            have hkeep_b :
                integerEdgeKeep Q actualPaddingCoefficient (fun q => (t.tuple, q) ∈ data2.pairs)
                  (actualPaddingVertex Qp) L (Real.exp (4 * J)) (actualPaddingDegreeCut Qp L)
                  (((2 ^ s : ℕ) : ℤ) * b + data2.residueOrigin r') ↔
                integerEdgeKeep Q actualPaddingCoefficient (fun q => (t.tuple, q) ∈ data1.pairs)
                  (actualPaddingVertex Qp) L (Real.exp (4 * J)) (actualPaddingDegreeCut Qp L)
                  (b + data1.residueOrigin r) := by
              unfold integerEdgeKeep
              rw [paddingDensity_pow_two_eq Qp Q hprimeQ hoddQ hsqQ hsubQ _ _ s _ _
                    (fun p hp => hsite_zmod b p (mem_union_right _ hp)),
                  actualPaddingDegreeCut_pow_two_iff Qp hprimeQ hoddQ L s _ _
                    (fun p hp => hsite_zmod b p (mem_union_right _ hp))]
              rfl
            have hcond :
                (t.padding ∈ Q ∧
                  ((2 ^ s : ℕ) : ℤ) * b + data2.residueOrigin r' =
                    ((2 ^ s : ℕ) : ℤ) * a + data2.residueOrigin r' + (2 ^ s * t.padding * t.tuple : ℕ) ∧
                  (t.tuple, t.padding) ∈ data2.pairs ∧
                  (t.padding : ℤ) ∣ ((2 ^ s : ℕ) : ℤ) * a + data2.residueOrigin r' ∧
                  integerEdgeKeep Q actualPaddingCoefficient (fun q => (t.tuple, q) ∈ data2.pairs)
                    (actualPaddingVertex Qp) L (Real.exp (4 * J)) (actualPaddingDegreeCut Qp L)
                    (((2 ^ s : ℕ) : ℤ) * a + data2.residueOrigin r') ∧
                  integerEdgeKeep Q actualPaddingCoefficient (fun q => (t.tuple, q) ∈ data2.pairs)
                    (actualPaddingVertex Qp) L (Real.exp (4 * J)) (actualPaddingDegreeCut Qp L)
                    (((2 ^ s : ℕ) : ℤ) * b + data2.residueOrigin r')) ↔
                (t.padding ∈ Q ∧
                  b + data1.residueOrigin r = a + data1.residueOrigin r + (1 * t.padding * t.tuple : ℕ) ∧
                  (t.tuple, t.padding) ∈ data1.pairs ∧
                  (t.padding : ℤ) ∣ a + data1.residueOrigin r ∧
                  integerEdgeKeep Q actualPaddingCoefficient (fun q => (t.tuple, q) ∈ data1.pairs)
                    (actualPaddingVertex Qp) L (Real.exp (4 * J)) (actualPaddingDegreeCut Qp L)
                    (a + data1.residueOrigin r) ∧
                  integerEdgeKeep Q actualPaddingCoefficient (fun q => (t.tuple, q) ∈ data1.pairs)
                    (actualPaddingVertex Qp) L (Real.exp (4 * J)) (actualPaddingDegreeCut Qp L)
                    (b + data1.residueOrigin r)) := by
              exact and_congr_right fun _ => and_congr hstep_eq
                (and_congr Iff.rfl (and_congr hq_dvd (and_congr hkeep_a hkeep_b)))
            by_cases hc :
                t.padding ∈ Q ∧
                b + data1.residueOrigin r = a + data1.residueOrigin r + (1 * t.padding * t.tuple : ℕ) ∧
                (t.tuple, t.padding) ∈ data1.pairs ∧
                (t.padding : ℤ) ∣ a + data1.residueOrigin r ∧
                integerEdgeKeep Q actualPaddingCoefficient (fun q => (t.tuple, q) ∈ data1.pairs)
                  (actualPaddingVertex Qp) L (Real.exp (4 * J)) (actualPaddingDegreeCut Qp L)
                  (a + data1.residueOrigin r) ∧
                integerEdgeKeep Q actualPaddingCoefficient (fun q => (t.tuple, q) ∈ data1.pairs)
                  (actualPaddingVertex Qp) L (Real.exp (4 * J)) (actualPaddingDegreeCut Qp L)
                  (b + data1.residueOrigin r)
            · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
              rw [centeredTuple_pow_two_eq t.tuple.primeFactors htp_prime htp_odd s _ _
                    (fun p hp => hsite_zmod a p (mem_union_left _ (htp_sub hp))),
                  actualPaddingVertex_pow_two_eq Qp hprimeQ hoddQ s _ _
                    (fun p hp => hsite_zmod a p (mem_union_right _ hp)),
                  actualPaddingVertex_pow_two_eq Qp hprimeQ hoddQ s _ _
                    (fun p hp => hsite_zmod b p (mem_union_right _ hp))]
            · rw [ite_eq_right (fun h => hc (hcond.mp h)), ite_eq_right hc]
          unfold maskedSignedIntegerWeight
          rw [hcast0, hdisp, hadd1]
          have hv0 :
              vertexIndicator (fun z => ¬ProhibitedSite (2 ^ s) ⌊L ^ (1 / 10 : ℝ)⌋₊
                (fun d q => (d, q) ∈ data2.pairs) z)
                (((2 ^ s : ℕ) : ℤ) * n0 + data2.residueOrigin r') =
              vertexIndicator (fun z => ¬ProhibitedSite 1 ⌊L ^ (1 / 10 : ℝ)⌋₊
                (fun d q => (d, q) ∈ data1.pairs) z)
                (n0 + data1.residueOrigin r) := by
            unfold vertexIndicator
            by_cases hk : ¬ProhibitedSite 1 ⌊L ^ (1 / 10 : ℝ)⌋₊
                (fun d q => (d, q) ∈ data1.pairs) (n0 + data1.residueOrigin r)
            · rw [ite_eq_left ((hkeep n0).mpr hk), ite_eq_left hk]
            · rw [ite_eq_right (mt (hkeep n0).mp hk), ite_eq_right hk]
          have hv1 :
              vertexIndicator (fun z => ¬ProhibitedSite (2 ^ s) ⌊L ^ (1 / 10 : ℝ)⌋₊
                (fun d q => (d, q) ∈ data2.pairs) z)
                (((2 ^ s : ℕ) : ℤ) * n1 + data2.residueOrigin r') =
              vertexIndicator (fun z => ¬ProhibitedSite 1 ⌊L ^ (1 / 10 : ℝ)⌋₊
                (fun d q => (d, q) ∈ data1.pairs) z)
                (n1 + data1.residueOrigin r) := by
            unfold vertexIndicator
            by_cases hk : ¬ProhibitedSite 1 ⌊L ^ (1 / 10 : ℝ)⌋₊
                (fun d q => (d, q) ∈ data1.pairs) (n1 + data1.residueOrigin r)
            · rw [ite_eq_left ((hkeep n1).mpr hk), ite_eq_left hk]
            · rw [ite_eq_right (mt (hkeep n1).mp hk), ite_eq_right hk]
          rw [hv0, hv1]
          congr 1; congr 1
          unfold signedIntegerWeight
          rw [hdisp, hadd1]
          cases hb : e.2.2
          · simp only [t, hb, Bool.false_eq_true, ↓reduceIte]
            apply hdir n1 n0
            dsimp only [n1, t, SignedStep.displacement]
            simp only [hb, Bool.false_eq_true, ↓reduceIte]
            push_cast; ring
          · simp only [t, hb, ↓reduceIte]
            apply hdir n0 n1
            dsimp only [n1, t, SignedStep.displacement]
            simp only [hb, ↓reduceIte]
            push_cast; ring
        · rw [ite_eq_right hdiff, ite_eq_right hdiff]
      · rw [ite_eq_right (fun h => hne (hnext_iff.mp h)), ite_eq_right hne]
  exact hmatrix

theorem ModFiveThetaInput.eventually_strided_block_trace_uniform (hprime : ModFiveThetaInput)
    (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      ∀ s : ℕ,
      let E : Finset ℕ := {2}
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Qp := paddingPrimeSupply E L
      let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
      let data := canonicalTraceFamily (2 ^ s) E W L eligible hL hW (dyadicExcluded_dvd s)
      let B := ⌊Real.exp L⌋₊
      let hB := canonicalTraceFamily_residue_bound (2 ^ s) E W L eligible hL hW (dyadicExcluded_dvd s)
      let g := actualPaddingVertex Qp
      let keep := fun n => ¬ProhibitedSite (2 ^ s) ⌊L ^ (1 / 10 : ℝ)⌋₊
        (fun d q => (d, q) ∈ data.pairs) n
      let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) g (fun d => centeredTuple d.primeFactors)
        L (Real.exp (4 * J)) (fun _ => actualPaddingDegreeCut Qp L) (2 ^ s) keep
      let M := ⌈Real.exp (103 * L)⌉₊
      (data.residueLaw B hB).average (fun r => matrixFrobeniusSq
        (shiftMatrix (stridedPrimeBlockEmbedding (P := P) (2 ^ s) M)
          (integerShiftNext Q (fun d => ∏ j, (d j).val) (2 ^ s))
          (physicalShiftWeight Q (fun d => ∏ j, (d j).val) (2 ^ s) (fun _ _ _ => True)
            (fun t n => weight t (n + data.residueOrigin r))) ^ ⌊L⌋₊)) ≤
        (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * ⌊L⌋₊) := by
  filter_upwards [hprime.eventually_actual_block_trace 1 (by norm_num) ({2} : Finset ℕ)
    dyadicExcluded_one W hW] with L htrace
  intro hL η hη hηone eligible he s
  dsimp only
  rw [strided_shiftMatrix_eq_base s W L eligible hL hW ⌈Real.exp (103 * L)⌉₊]
  exact htrace hL η hη hηone eligible he (fun _ _ _ => True)

theorem ModFiveThetaInput.eventually_strided_prohibited_density_uniform (hprime : ModFiveThetaInput)
    (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) (eligible : ℕ → ℕ → Prop) (s : ℕ),
      let E : Finset ℕ := {2}
      let data := canonicalTraceFamily (2 ^ s) E W L eligible hL hW (dyadicExcluded_dvd s)
      let hB := canonicalTraceFamily_residue_bound (2 ^ s) E W L eligible hL hW (dyadicExcluded_dvd s)
      (data.residueLaw ⌊Real.exp L⌋₊ hB).probability
        (data.deletedEvent ⌊L ^ (1 / 10 : ℝ)⌋₊ ⌊Real.exp L⌋₊) ≤
        Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) := by
  filter_upwards [hprime.eventually_actual_prohibited_density 1 ({2} : Finset ℕ)
    dyadicExcluded_one W hW] with L hdens
  intro hL eligible s
  dsimp only
  set E : Finset ℕ := {2}
  set data1 := canonicalTraceFamily 1 E W L eligible hL hW dyadicExcluded_one
  set data2 := canonicalTraceFamily (2 ^ s) E W L eligible hL hW (dyadicExcluded_dvd s)
  set B := ⌊Real.exp L⌋₊
  set hB1 := canonicalTraceFamily_residue_bound 1 E W L eligible hL hW dyadicExcluded_one
  set hB2 := canonicalTraceFamily_residue_bound (2 ^ s) E W L eligible hL hW (dyadicExcluded_dvd s)
  have hodd : ∀ p ∈ data1.P ∪ data1.Q, p ≠ 2 := fun p hp =>
    odd_prime_ne_two_of_mem_canonical_pool 1 W L eligible hL hW dyadicExcluded_one hp
  have hcop : ∀ p ∈ data1.P ∪ data1.Q, Nat.Coprime (2 ^ s) p := fun p hp =>
    odd_prime_coprime_pow_two s p (data1.prime ⟨p, hp⟩) (hodd p hp)
  have hPQ : data1.P ∪ data1.Q = data2.P ∪ data2.Q := rfl
  have hprob_eq :
      (data2.residueLaw B hB2).probability (data2.deletedEvent ⌊L ^ (1 / 10 : ℝ)⌋₊ B) =
      (data1.residueLaw B hB1).probability (data1.deletedEvent ⌊L ^ (1 / 10 : ℝ)⌋₊ B) := by
    unfold FiniteLaw.probability
    apply residueLaw_average_transport data1 data2 hB1 hB2 hPQ (2 ^ s) hcop
    intro r hrlt
    let r' : ↥(data2.P ∪ data2.Q) → Fin B :=
      fun p => scaleResidue (2 ^ s) p.val B (data2.prime p).pos (hB2 _ p.property)
        (r ⟨p.val, by rw [hPQ]; exact p.property⟩)
    have hiff2 : data2.deletedEvent ⌊L ^ (1 / 10 : ℝ)⌋₊ B r' ↔
        ProhibitedSite (2 ^ s) ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data2.pairs)
          (data2.residueOrigin r') :=
      data2.deletedEvent_iff ⌊L ^ (1 / 10 : ℝ)⌋₊ B r' (data2.residueOrigin r')
        (data2.residueOrigin_spec r')
    have hiff1 : data1.deletedEvent ⌊L ^ (1 / 10 : ℝ)⌋₊ B r ↔
        ProhibitedSite 1 ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data1.pairs)
          (data1.residueOrigin r) :=
      data1.deletedEvent_iff ⌊L ^ (1 / 10 : ℝ)⌋₊ B r (data1.residueOrigin r)
        (data1.residueOrigin_spec r)
    have hzmod : ∀ p ∈ data1.P ∪ data1.Q,
        (data2.residueOrigin r' : ZMod p) =
          ((2 ^ s : ℕ) : ZMod p) * (data1.residueOrigin r : ZMod p) := by
      intro p hp
      let p1 : ↥(data1.P ∪ data1.Q) := ⟨p, hp⟩
      let p2 : ↥(data2.P ∪ data2.Q) := ⟨p, by rw [← hPQ]; exact hp⟩
      rw [data2.residueOrigin_spec r' p2, data1.residueOrigin_spec r p1]
      exact scaleResidue_zmod (2 ^ s) p B (data2.prime p2).pos (hB2 p p2.property) (r p1) (hrlt p1)
    have hsite : ProhibitedSite (2 ^ s) ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data2.pairs)
          (data2.residueOrigin r') ↔
        ProhibitedSite 1 ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data1.pairs)
          (data1.residueOrigin r) :=
      prohibitedSite_pow_two_iff data1 hodd s ⌊L ^ (1 / 10 : ℝ)⌋₊
        (data2.residueOrigin r') (data1.residueOrigin r) hzmod
    change (if data2.deletedEvent ⌊L ^ (1 / 10 : ℝ)⌋₊ B r' then (1 : ℝ) else 0) =
      if data1.deletedEvent ⌊L ^ (1 / 10 : ℝ)⌋₊ B r then 1 else 0
    simp only [hiff2, hiff1, hsite]
  rw [hprob_eq]
  exact hdens hL eligible

end TwoPointCorrelations
end DyadicChowlaOai007

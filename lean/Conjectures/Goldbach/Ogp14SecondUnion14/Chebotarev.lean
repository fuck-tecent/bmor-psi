import Conjectures.Goldbach.Ogp14SecondUnion14.Charge

open OAI.NumberTheory.Transcendence Arith Arith.Prime.PIT Finset ArtinTwo FiniteLevel Filter Topology
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

variable {grp : Type} [Group grp] {ell : ℕ} [Fact ell.Prime]

structure ClassTest (predicate : grp → Prop) : Prop where
  conj : ∀ elem conj : grp, predicate (conj * elem * conj⁻¹) ↔ predicate elem
  powers : ∀ (left right : grp) (exp rev : ℕ),
    left = right ^ exp → right = left ^ rev → (predicate left ↔ predicate right)

def obstructed (elem : Aff ell) := elem.val ∈ ArtinTwo.special ell 1

lemma obstructed_iff (elem : Aff ell) :
    obstructed elem ↔ ∃ conj : Aff ell, conj⁻¹ * elem * conj ∈ borel ell := by
  rw [obstructed,in_special]
  constructor
  · rintro ⟨row,mem⟩
    obtain ⟨mat,eq⟩ := realize (mem_filter.mp mem).2.1
    let conj : Aff ell := ⟨mat⁻¹,0⟩
    refine ⟨conj,(borel_mem _).mpr ((shiftTest conj.val elem.val).mpr ?_)⟩
    change (mat⁻¹)⁻¹.val 1 ∈ _
    rwa [inv_inv,eq]
  · rintro ⟨conj,mem⟩
    exact ⟨_,(shiftTest conj.val elem.val).mp ((borel_mem _).mp mem)⟩

lemma obstructed_pow {elem : Aff ell} (bad : obstructed elem) (exp : ℕ) :
    obstructed (elem^exp) := by
  obtain ⟨conj,mem⟩ := (obstructed_iff elem).mp bad
  refine (obstructed_iff _).mpr ⟨conj,?_⟩
  have eq : conj⁻¹ * elem^exp * conj = (conj⁻¹ * elem * conj)^exp := by
    induction exp with
    | zero => simp
    | succ num ih => rw [pow_succ,pow_succ,← ih]; group
  rw [eq]
  exact (borel ell).pow_mem mem exp

lemma obstructed_test : ClassTest (obstructed (ell := ell)) where
  conj elem conj := by
    simp only [obstructed_iff]
    constructor
    · rintro ⟨other,mem⟩
      exact ⟨conj⁻¹ * other, by simpa [mul_assoc] using mem⟩
    · rintro ⟨other,mem⟩
      exact ⟨conj * other, by simpa [mul_assoc] using mem⟩
  powers left right exp rev hl hr := by
    constructor
    · intro bad
      rw [hr]
      exact obstructed_pow bad rev
    · intro bad
      rw [hl]
      exact obstructed_pow bad exp

variable [Fintype grp]

def proportion (test : grp → Prop) : ℝ :=
  ((univ.filter test).card : ℝ) / Fintype.card grp

theorem cyclic_density (quot : GQ →* grp) (sur : Function.Surjective quot)
    (lc : IsLocallyConstant quot) {test : grp → Prop} (stable : ClassTest test)
    (pred : ℕ → Prop) (frobenius : ∀ᶠ prime : Nat.Primes in cofinite,
      pred prime.val ↔ test (quot (Cyclic.F prime))) :
    Tendsto (ratio pred) atTop (𝓝 (proportion test)) := by
  let _ : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have eq : Set.image quot {elem | test (quot elem)} = (↑(univ.filter test) : Set grp) := by
    ext val
    obtain ⟨elem,rfl⟩ := sur val
    simp only [Set.mem_image,Set.mem_ofPred_eq,mem_coe,mem_filter,mem_univ,true_and]
    exact ⟨fun ⟨other,mem,he⟩ => he ▸ mem,fun mem => ⟨elem,mem,rfl⟩⟩
  have result := Cyclic.equidistribution quot sur lc (fun elem => test (quot elem))
    (fun elem conj => by rw [map_mul,map_mul,map_inv]; exact stable.conj _ _)
    (fun left right => stable.powers (quot left) (quot right)) (fun prime => pred prime.val) frobenius
  rw [eq,Set.ncard_coe_finset] at result
  refine result.congr' (Eventually.of_forall fun bound => ?_)
  have den : {prime : Nat.Primes | prime.val ≤ bound}.ncard = (primesTo bound).card := by
    simpa using count_agree (fun _ => True) bound
  rw [count_agree pred,den]
  rfl

lemma obstruction_proportion :
    proportion (obstructed (ell := ell)) * (((ell-1)*ell : ℕ) : ℝ) ≤ 1 := by
  have eq : (univ.filter (obstructed (ell := ell))).card = (ArtinTwo.special ell 1).card := by
    exact card_bij' (fun elem _ => elem.val) (fun val _ => Aff.mk val)
      (fun _ mem => (mem_filter.mp mem).2) (fun _ mem => mem_filter.mpr ⟨mem_univ _,mem⟩)
      (fun _ _ => rfl) (fun _ _ => rfl)
  rw [proportion,eq,← Nat.card_eq_fintype_card,div_mul_eq_mul_div]
  exact div_le_one_of_le₀ (by exact_mod_cast bad_ratio (ell := ell)) (by positivity)

def meetTest (test : grp → Prop) (ell : ℕ) [Fact ell.Prime] (pair : grp × Aff ell) :=
  test pair.1 ∧ obstructed pair.2

omit [Fintype grp] in
lemma meet_stable {test : grp → Prop} (stable : ClassTest test) : ClassTest (meetTest test ell) where
  conj elem conj := and_congr (stable.conj elem.1 conj.1) (obstructed_test.conj elem.2 conj.2)
  powers left right exp rev hl hr := by
    have proj := congrArg (MonoidHom.fst grp (Aff ell)) hl
    have proj' := congrArg (MonoidHom.fst grp (Aff ell)) hr
    have snd := congrArg (MonoidHom.snd grp (Aff ell)) hl
    have snd' := congrArg (MonoidHom.snd grp (Aff ell)) hr
    rw [map_pow] at proj proj' snd snd'
    exact and_congr (stable.powers _ _ exp rev proj proj') (obstructed_test.powers _ _ exp rev snd snd')

omit [Group grp] in
lemma meet_proportion (test : grp → Prop) :
    proportion (meetTest test ell) = proportion test * proportion (obstructed (ell := ell)) := by
  have eq : univ.filter (meetTest test ell) =
      univ.filter test ×ˢ univ.filter (obstructed (ell := ell)) := by
    ext pair
    simp only [meetTest,mem_product,mem_filter,mem_univ,true_and]
  rw [proportion,eq,card_product,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,mul_div_mul_comm]
  rfl

end Conjectures.Goldbach.Ogp14SecondUnion14_aux

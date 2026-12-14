import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.MinorPrimitiveClear
import Conjectures.Goldbach.PolynomialTripleCollisions.RowFields

/- DenseSample -/
section

/-! Sampling from a dense projection, following the method of the
Goldbach-Proofs module PolynomialTripleCollisions.RowFields (Apache-2.0).
We pass to the finite Cartesian power of the projected point sets before
using BLLarge.avoid_countable. Its zero vanishing ideal is already prime. -/

open BLLarge Filter MvPolynomial Finset
namespace MixPow
noncomputable section
open scoped Classical

variable {σ J : Type} {l : Ultrafilter ℕ} {X : ℕ → ℕ}

private theorem dense_pick [Finite J] (hX : Tendsto X (l : Filter ℕ) atTop)
    (T : ℕ → Finset (J → ℚ)) (hT : ideal l T = ⊥)
    (C : IntermediateField ℚ (K l)) [Countable ↥C] :
    ∃ z ∈ points l T, AlgebraicIndependent C z := by
  have hp : (ideal l T).IsPrime := hT.symm ▸ Ideal.isPrime_bot
  let A := {p : MvPolynomial J C // p ≠ 0}
  let f := fun p : A => MvPolynomial.map (algebraMap C (K l)) p.val
  have hn (p : A) : f p ∉ ideal l T := by
    rw [hT, Ideal.mem_bot]
    intro he
    exact p.property (MvPolynomial.map_injective _ (algebraMap C (K l)).injective
      (he.trans (map_zero _).symm))
  obtain ⟨z, hz, hne⟩ := avoid_countable hX hp f hn
  refine ⟨z, hz, algebraicIndependent_iff.mpr fun p he => ?_⟩
  by_contra h
  apply hne ⟨p,h⟩
  change eval z (MvPolynomial.map (algebraMap C (K l)) p) = 0
  rw [eval_map]
  exact he

private def projected (S : ℕ → Finset (σ → ℚ)) (j : J → σ)
    (R : Type) [Fintype R] (n : ℕ) : Finset (J × R → ℚ) :=
  (Fintype.piFinset fun _ : R => S n).image
    (fun w => fun a : J × R => w a.2 (j a.1))

private theorem mem_projected (S : ℕ → Finset (σ → ℚ)) (j : J → σ)
    (R : Type) [Fintype R] (z : J × R → K l) :
    z ∈ points l (projected S j R) ↔
      ∃ w : R → σ → K l, (∀ i, w i ∈ points l S) ∧
        (fun a : J × R => w a.2 (j a.1)) = z := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    have hw (n : ℕ) : ∃ w : R → σ → ℚ, f n ∈ projected S j R n →
        (∀ i, w i ∈ S n) ∧ (fun a : J × R => w a.2 (j a.1)) = f n := by
      by_cases h : f n ∈ projected S j R n
      · obtain ⟨w, hw, he⟩ := mem_image.mp h
        exact ⟨w, fun _ => ⟨Fintype.mem_piFinset.mp hw, he⟩⟩
      · exact ⟨0, fun he => (h he).elim⟩
    choose w hw' using hw
    refine ⟨fun i => point l (fun n => w n i), fun i =>
      ⟨_, hf.mono (fun n hn => (hw' n hn).1 i), rfl⟩, ?_⟩
    funext a
    exact Germ.coe_eq.mpr (hf.mono fun n hn => congrFun (hw' n hn).2 a)
  · rintro ⟨w, hw, rfl⟩
    have h (i : R) : ∃ f, (∀ᶠ n in (l : Filter ℕ), f n ∈ S n) ∧ point l f = w i :=
      hw i
    choose f hf he using h
    refine ⟨fun n a => f a.2 n (j a.1), ?_, ?_⟩
    · filter_upwards [eventually_all.mpr hf] with n hn
      exact mem_image.mpr ⟨fun i => f i n, Fintype.mem_piFinset.mpr hn, rfl⟩
    · exact funext fun a => congrFun (he a.2) (j a.1)

private theorem projected_dense [Finite J] (S : ℕ → Finset (σ → ℚ)) (j : J → σ)
    (h : ∀ P : MvPolynomial J (K l), (∀ z ∈ points l S, eval (z ∘ j) P = 0) → P = 0)
    (R : Type) [Fintype R] : ideal l (projected S j R) = ⊥ := by
  let := Fintype.ofFinite J
  let Z := (fun x : σ → K l => x ∘ j) '' points l S
  have hd : BLBasisPick.Dense Z univ := by
    intro p hp
    apply MvPolynomial.rename_injective Subtype.val Subtype.val_injective
    rw [map_zero]
    apply h
    intro z hz
    rw [eval_rename]
    exact hp (z ∘ j) ⟨z, hz, rfl⟩
  let e : J × R → ↥(univ : Finset J) × R := fun a => (⟨a.1, mem_univ _⟩, a.2)
  have hi : Function.Injective e := by
    intro a b hab
    exact Prod.ext (congrArg (fun c => c.1.val) hab)
      (congrArg (fun c : ↥(univ : Finset J) × R => c.2) hab)
  apply eq_bot_iff.mpr
  intro p hp
  rw [Ideal.mem_bot]
  apply MvPolynomial.rename_injective e hi
  rw [map_zero]
  apply hd.product
  intro w hw
  have hx (i : R) : ∃ y ∈ points l S, y ∘ j = w i := hw i
  choose y hy he using hx
  rw [eval_rename]
  apply mem_vanishingIdeal_iff.mp hp
  refine (mem_projected S j R _).mpr ⟨y, hy, ?_⟩
  exact funext fun a => congrFun (he a.2) a.1

theorem mix_sample [Finite σ] [Finite J] (hX : Tendsto X (l : Filter ℕ) atTop)
    (S : ℕ → Finset (σ → ℚ)) (j : J → σ)
    (h : ∀ P : MvPolynomial J (K l), (∀ z ∈ points l S, eval (z ∘ j) P = 0) → P = 0)
    (C : IntermediateField ℚ (K l)) [Countable ↥C] (R : Type) [Finite R] :
    ∃ x : R → σ → K l, (∀ i, x i ∈ points l S) ∧
      AlgebraicIndependent C (fun a : J × R => x a.2 (j a.1)) := by
  let := Fintype.ofFinite R
  obtain ⟨z, hz, hi⟩ := dense_pick hX _ (projected_dense S j h R) C
  obtain ⟨w, hw, rfl⟩ := (mem_projected S j R z).mp hz
  exact ⟨w, hw, hi⟩

theorem mix_one [Finite σ] [Finite J] (hX : Tendsto X (l : Filter ℕ) atTop)
    (S : ℕ → Finset (σ → ℚ)) (j : J → σ)
    (h : ∀ P : MvPolynomial J (K l), (∀ z ∈ points l S, eval (z ∘ j) P = 0) → P = 0)
    (C : IntermediateField ℚ (K l)) [Countable ↥C] :
    ∃ x ∈ points l S, AlgebraicIndependent C (x ∘ j) := by
  obtain ⟨x,hx,hi⟩ := mix_sample hX S j h C Unit
  exact ⟨x (), hx (), hi.comp (fun t => (t, ())) (fun _ _ e => congrArg Prod.fst e)⟩

end
end MixPow

end

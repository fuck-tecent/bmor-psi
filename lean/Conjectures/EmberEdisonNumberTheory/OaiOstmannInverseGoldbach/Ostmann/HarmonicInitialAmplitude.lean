import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentInvariantCharacter
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RangedComplexityBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteMatchedWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTwoCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.GroupedPhaseFactorization
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteTopSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CellGroupExponentialCost
import Mathlib.Analysis.SpecialFunctions.Exp
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CopiedAmplitudeFubini
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLogBlockMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingGiantSupportedTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGiantLiveSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicInitialStatistic

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialGaussMultipliers.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def primeGaussMultiplier (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (p : ℕ) : ℂ :=
  if hp : p.Prime ∧ χ p ≠ 1 then
    @primitiveGaussPhase p ⟨hp.1.ne_zero⟩ (χ p) else 1

theorem primeGaussMultiplier_norm (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (p : ℕ) :
    ‖primeGaussMultiplier χ p‖ = 1 := by
  unfold primeGaussMultiplier
  split_ifs with hp
  · exact @primitiveGaussPhase_norm p ⟨hp.1.ne_zero⟩ _
      (prime_character_isPrimitive p hp.1 (χ p) hp.2)
  · exact norm_one

theorem primeGaussMultiplier_eq (χ : ∀ p : ℕ, DirichletCharacter ℂ p)
    (p : ℕ) (hp : p.Prime) (hχ : χ p ≠ 1) :
    primeGaussMultiplier χ p = @primitiveGaussPhase p ⟨hp.ne_zero⟩ (χ p) := by
  unfold primeGaussMultiplier
  exact dite_eq_left (show p.Prime ∧ χ p ≠ 1 from ⟨hp, hχ⟩)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialTupleFrequencies.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem intCast_isUnit_iff_natAbs_coprime (p : ℕ) (v : ℤ) :
    IsUnit (v : ZMod p) ↔ p.Coprime v.natAbs := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_nat_coprime,
    Int.natAbs_natCast, Nat.coprime_comm]

theorem mem_tupleFrequencies_iff {I : Type*} [Fintype I] [Nonempty I]
    (p : I → ℕ) (hp : ∀ i, 2 ≤ p i) (N : ℕ) (v : ℤ) :
    v ∈ tupleFrequencies p N ↔ v ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ∧
      ∀ i, (p i).Coprime v.natAbs := by
  simp only [tupleFrequencies, Finset.mem_filter, intCast_isUnit_iff_natAbs_coprime]
  constructor
  · exact fun h => ⟨h.1, h.2.2⟩
  · rintro ⟨hr, hu⟩
    refine ⟨hr, ?_, hu⟩
    intro hz
    obtain ⟨i⟩ := ‹Nonempty I›
    have hi := hu i
    rw [hz, Int.natAbs_zero, Nat.coprime_zero_right] at hi
    have hh := hp i
    omega

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialConstituentPoisson.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical SchwartzMap FourierTransform

noncomputable def scheduleFourierLeaf {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) :
    ScheduleAtomState role → ℤ → ℂ :=
  fun τ v => (if (scheduleAtomTotal role τ : ℝ) / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) *
    normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v ((scheduleAtomTotal role τ : ℝ) / X)

theorem initial_constituent_poisson_sum {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) [Nonempty (Σ i, Fin (size i))]
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (x : (Σ i, Fin (size i)) → P)
    (center : ∀ p : ℕ, ZMod p) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hX : 0 < X)
    (heven : ∀ t : ℝ, 𝓕 ψ (-t) = 𝓕 ψ t) (N : ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (hx : Pairwise (fun i j => (x i : ℕ).Coprime (x j : ℕ)))
    (hrange : ∀ r ∈ ranges 0, r.Holds (fun a => ∏ k, (x ⟨a.val, k⟩ : ℕ)))
    (hwindow : ((∏ i, (x i : ℕ) : ℕ) : ℝ) / X ∈ Set.Icc lo hi) :
    (∑ v ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      fullAtomTransferWeight role childBound pivotBound ranges (scheduleFourierLeaf role ψ X lo hi)
        0 (fun a => ∏ k, (x ⟨a.val, k⟩ : ℕ)) v *
      sampledTuplePhase P hP χ center v x) =
    sampledTupleAmplitude P hP χ center ψ X N x := by
  let M := ∏ i, (x i : ℕ)
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (hP _ (x i).property).ne_zero)
  have hMn : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  change _ = ∑ v ∈ tupleFrequencies (fun i => (x i : ℕ)) N,
    (Real.sqrt (X / M) : ℂ) * 𝓕 ψ ((v : ℝ) * X / M) *
      sampledTuplePhase P hP χ center v x
  simp only [tupleFrequencies, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  rw [fullAtomTransferWeight_initial role size childBound pivotBound ranges
    (scheduleFourierLeaf role ψ X lo hi) (fun i => (x i : ℕ)) v hx hrange]
  have htotal := initial_atom_total role size (fun i => (x i : ℕ))
  have hleaf : scheduleFourierLeaf role ψ X lo hi
      ⟨0, fun a => ∏ k, (x ⟨a.val, k⟩ : ℕ)⟩ v =
      (Real.sqrt (X / M) : ℂ) * 𝓕 ψ ((v : ℝ) * X / M) := by
    unfold scheduleFourierLeaf
    rw [htotal, ite_eq_left hwindow, one_mul]
    exact normalizedFourierProfile_even_original (𝓕 ψ : 𝓢(ℝ, ℂ)) heven X M v hX.ne' hMn
  rw [hleaf]
  simp only [intCast_isUnit_iff_natAbs_coprime]
  by_cases hu : ∀ i, (x i : ℕ).Coprime v.natAbs
  · have hv : v ≠ 0 := by
      intro hz
      obtain ⟨i⟩ := ‹Nonempty (Σ i, Fin (size i))›
      have hh := hu i
      rw [hz, Int.natAbs_zero, Nat.coprime_zero_right] at hh
      exact (hP _ (x i).property).ne_one hh
    exact (congrArg (fun z : ℂ => z * sampledTuplePhase P hP χ center v x)
      (ite_eq_left hu)).trans (ite_eq_left (And.intro hv hu)).symm
  · exact (congrArg (fun z : ℂ => z * sampledTuplePhase P hP χ center v x)
      (ite_eq_right hu)).trans ((zero_mul _).trans
        (ite_eq_right (fun h => hu h.2)).symm)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialGuardedExpectation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical SchwartzMap FourierTransform

theorem initial_guarded_expectation {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) [Nonempty (Σ i, Fin (size i))]
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (hχ : ∀ i p, p ∈ P → χ i p ≠ 1)
    (pivot : ℕ → (Σ i, Fin (size i))) (center : ∀ p : ℕ, ZMod p)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hX : 0 < X)
    (heven : ∀ t : ℝ, 𝓕 ψ (-t) = 𝓕 ψ t) (N : ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (hwindow : ∀ x : (Σ i, Fin (size i)) → P,
      (∏ i, primeSubsetPrior P (Q i) (x i)) ≠ 0 →
      (∀ r ∈ ranges 0, r.Holds (fun a => ∏ k, (x ⟨a.val, k⟩ : ℕ))) →
      ((∏ i, (x i : ℕ) : ℕ) : ℝ) / X ∈ Set.Icc lo hi) :
    constituentPrimeGuardedAmplitude role size (χ) (fun i => primeGaussMultiplier (χ i))
      pivot 0 P hP Q childBound pivotBound ranges (scheduleFourierLeaf role ψ X lo hi)
      (fun v : Finset.Icc (-(N : ℤ)) (N : ℤ) => (v : ℤ)) center =
    ∑ x : (Σ i, Fin (size i)) → P,
      ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
      (if Pairwise (fun i j => (x i : ℕ).Coprime (x j : ℕ)) ∧
          (∀ r ∈ ranges 0, r.Holds (fun a => ∏ k, (x ⟨a.val, k⟩ : ℕ))) then
        sampledTupleAmplitude P hP χ center ψ X N x else 0) := by
  have hk (i) (p : P) : primeGaussMultiplier (χ i) p =
      @primitiveGaussPhase p.val ⟨(hP p p.property).ne_zero⟩ (χ i p) :=
    primeGaussMultiplier_eq (χ i) p (hP p p.property) (hχ i p p.property)
  rw [constituentPrimeGuardedAmplitude_zero role size χ (fun i => primeGaussMultiplier (χ i))
    pivot P hP Q hk childBound pivotBound ranges (scheduleFourierLeaf role ψ X lo hi)
    (fun v : Finset.Icc (-(N : ℤ)) (N : ℤ) => (v : ℤ)) center]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hz : (∏ i, primeSubsetPrior P (Q i) (x i)) = 0
  · simp only [hz, Complex.ofReal_zero, zero_mul]
  apply congrArg (fun z : ℂ => ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) * z)
  by_cases hp : Pairwise (fun i j => (x i : ℕ).Coprime (x j : ℕ))
  · simp only [hp, ite_true, true_and]
    by_cases hr : ∀ r ∈ ranges 0, r.Holds (fun a => ∏ k, (x ⟨a.val, k⟩ : ℕ))
    · rw [ite_eq_left hr]
      have hs := Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) (N : ℤ))
        (fun v : ℤ => fullAtomTransferWeight role childBound pivotBound ranges
          (scheduleFourierLeaf role ψ X lo hi) 0 (fun a => ∏ k, (x ⟨a.val, k⟩ : ℕ)) v *
          sampledTuplePhase P hP χ center v x)
      exact hs.trans (initial_constituent_poisson_sum role size χ P hP x center ψ X lo hi hX heven N
        childBound pivotBound ranges hp hr (hwindow x hz hr))
    · rw [ite_eq_right hr]
      apply Finset.sum_eq_zero
      intro v _
      have hz : fullAtomTransferWeight role childBound pivotBound ranges
          (scheduleFourierLeaf role ψ X lo hi) 0 (fun a => ∏ k, (x ⟨a.val, k⟩ : ℕ)) (v : ℤ) = 0 := by
        by_contra h
        exact hr (fun r hr => fullAtomTransferWeight_top_range role childBound pivotBound ranges
          (scheduleFourierLeaf role ψ X lo hi) 0 _ (v : ℤ) h r hr)
      rw [hz, zero_mul]
  · simp only [hp, ite_false, false_and, mul_zero, Finset.sum_const_zero]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialAmplitudeReindex.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical SchwartzMap FourierTransform

theorem tupleGraphPhase_equiv {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (p : J → ℕ) [∀ j, NeZero (p j)]
    (χ : ∀ j, DirichletCharacter ℂ (p j)) (t : ∀ j, ZMod (p j)) (v : ℤ) :
    tupleGraphPhase (fun i => p (e i)) (fun i => χ (e i)) (fun i => t (e i)) v =
      tupleGraphPhase p χ t v := by
  classical
  rw [tupleGraphPhase_eq_directed, tupleGraphPhase_eq_directed]
  have hg : (fun i j => initialDirectedGraph (e i) (e j)) =
      (initialDirectedGraph : I → I → ℤ) := by
    funext i j
    simp only [initialDirectedGraph, e.injective.eq_iff]
  rw [← hg]
  exact directedPrimePhase_equiv e p χ t
    (fun j => primitiveGaussPhase (χ j) * (χ j)⁻¹ (v : ZMod (p j)))
    initialDirectedGraph v

theorem sampledTuplePhase_equiv {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (χ : J → ∀ p : ℕ, DirichletCharacter ℂ p) (t : ∀ p : ℕ, ZMod p)
    (v : ℤ) (x : J → P) :
    sampledTuplePhase P hP (fun i => χ (e i)) t v (fun i => x (e i)) =
      sampledTuplePhase P hP χ t v x := by
  let : ∀ j, NeZero (x j : ℕ) := fun j => ⟨(hP _ (x j).property).ne_zero⟩
  exact tupleGraphPhase_equiv e (fun j => (x j : ℕ))
    (fun j => χ j (x j)) (fun j => t (x j)) v

theorem tupleFrequencies_equiv {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (p : J → ℕ) (N : ℕ) :
    tupleFrequencies (fun i => p (e i)) N = tupleFrequencies p N := by
  ext v
  simp only [tupleFrequencies, Finset.mem_filter, intCast_isUnit_iff_natAbs_coprime]
  constructor
  · rintro ⟨hv, hn, hu⟩
    exact ⟨hv, hn, fun j => by simpa using hu (e.symm j)⟩
  · rintro ⟨hv, hn, hu⟩
    exact ⟨hv, hn, fun i => hu (e i)⟩

theorem sampledTupleAmplitude_equiv {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (χ : J → ∀ p : ℕ, DirichletCharacter ℂ p) (t : ∀ p : ℕ, ZMod p)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (N : ℕ) (x : J → P) :
    sampledTupleAmplitude P hP (fun i => χ (e i)) t ψ X N (fun i => x (e i)) =
      sampledTupleAmplitude P hP χ t ψ X N x := by
  change (∑ v ∈ tupleFrequencies (fun i => (x (e i) : ℕ)) N,
      (Real.sqrt (X / (∏ i, (x (e i) : ℕ))) : ℂ) *
        𝓕 ψ ((v : ℝ) * X / (∏ i, (x (e i) : ℕ))) *
        sampledTuplePhase P hP (fun i => χ (e i)) t v (fun i => x (e i))) =
    ∑ v ∈ tupleFrequencies (fun j => (x j : ℕ)) N,
      (Real.sqrt (X / (∏ j, (x j : ℕ))) : ℂ) *
        𝓕 ψ ((v : ℝ) * X / (∏ j, (x j : ℕ))) * sampledTuplePhase P hP χ t v x
  rw [tupleFrequencies_equiv e (fun j => (x j : ℕ)) N,
    Equiv.prod_comp e (fun j => (x j : ℕ))]
  apply Finset.sum_congr rfl
  intro v _
  rw [sampledTuplePhase_equiv]

theorem prime_sample_pairwise_iff_injective {I : Type*}
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (x : I → P) :
    Pairwise (fun i j => (x i : ℕ).Coprime (x j : ℕ)) ↔ Function.Injective x := by
  constructor
  · intro h i j he
    by_contra hn
    have hc := h hn
    dsimp only at hc
    rw [he, Nat.coprime_self] at hc
    exact (hP _ (x j).property).ne_one hc
  · intro h i j hn
    apply (hP _ (x i).property).coprime_iff_not_dvd.mpr
    intro hd
    have he : (x i : ℕ) = (x j : ℕ) :=
      ((Nat.dvd_prime (hP _ (x j).property)).mp hd).resolve_left (hP _ (x i).property).ne_one
    exact hn (h (Subtype.ext he))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordGraphAmplitude.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators FourierTransform SchwartzMap Classical

noncomputable def wordGraphAmplitude {B : Type*} {k m : ℕ}
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (μ : Fin k → P → ℝ) (ν : Fin m → P → ℝ)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (t : ∀ p : ℕ, ZMod p)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (N : ℕ) (bin : (Fin k → P) → B) (b : B) : ℂ :=
  ∑ x ∈ (wordCharacterEvent μ ν bin b).filter Function.Injective,
    (productPrior (Fin.append (Fin.append μ ν) (Fin.append μ ν)) x : ℂ) *
      sampledTupleAmplitude P hP (wordCopyCharacter k m χ) t ψ X N x

theorem wordGraphAmplitude_eq {B : Type*} {k m : ℕ}
    [Nonempty (Fin ((k + m) + (k + m)))]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (μ : Fin k → P → ℝ) (ν : Fin m → P → ℝ)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (hχ : ∀ p ∈ P, χ p ≠ 1)
    (t : ∀ p : ℕ, ZMod p) (ψ : 𝓢(ℝ, ℂ)) (X H : ℝ) (hX : 0 < X)
    (N : ℕ) (hsupp : ∀ u : ℝ, H < |u| → 𝓕 ψ u = 0)
    (bin : (Fin k → P) → B) (b : B)
    (hcut : ∀ x ∈ wordCharacterEvent μ ν bin b,
      H * (∏ i, (x i : ℕ)) ≤ N * X) :
    injectiveWordCharacterMean Subtype.val μ ν χ t ψ X bin b / (Real.sqrt X : ℂ) =
      wordGraphAmplitude P hP μ ν χ t ψ X N bin b := by
  unfold injectiveWordCharacterMean wordGraphAmplitude
  rw [Finset.sum_div]
  apply Finset.sum_congr (by ext x; simp only [Finset.mem_filter])
  intro x hx
  rw [mul_div_assoc]
  congr 1
  simpa only [Function.comp_def] using sampledTupleAmplitude_eq P hP (wordCopyCharacter k m χ)
    (fun i p hp => wordCopyCharacter_ne_one χ p (hχ p hp) i) t ψ X H hX N hsupp x
    (Finset.mem_filter.mp hx).2 (hcut x (Finset.mem_filter.mp hx).1)

theorem initial_amplitude_lower (u v η : ℂ) (X S E : ℝ) (hX : 0 < X)
    (hS : S ≤ u.re) (hE : ‖u - v‖ ≤ E) (hη : v / (Real.sqrt X : ℂ) = η) :
    (S - E) / Real.sqrt X ≤ ‖η‖ := by
  have hu : u.re ≤ ‖u - v‖ + ‖v‖ :=
    (Complex.re_le_norm u).trans (by
      simpa only [sub_add_cancel] using norm_add_le (u - v) v)
  have hlow : S - E ≤ ‖v‖ := by linarith
  rw [← hη, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg X)]
  exact div_le_div_of_nonneg_right hlow (Real.sqrt_pos.mpr hX).le

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialWordExpectation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical SchwartzMap FourierTransform

theorem prime_prior_reindex {I : Type*} [Fintype I] {n : ℕ}
    (e : I ≃ Fin n) (P : Finset ℕ) (Q : Fin n → Finset ℕ) (x : I → P) :
    (∏ i, primeSubsetPrior P (Q (e i)) (x i)) =
      productPrior (fun j => primeSubsetPrior P (Q j)) (fun j => x (e.symm j)) := by
  unfold productPrior
  have h := Equiv.prod_comp e.symm (fun i => primeSubsetPrior P (Q (e i)) (x i))
  simpa only [e.apply_symm_apply] using h.symm

theorem prime_product_reindex {I : Type*} [Fintype I] {n : ℕ}
    (e : I ≃ Fin n) (P : Finset ℕ) (x : I → P) :
    (∏ i, (x i : ℕ)) = ∏ j, (x (e.symm j) : ℕ) :=
  (Equiv.prod_comp e.symm (fun i => (x i : ℕ))).symm

theorem mem_wordCharacterEvent {A B : Type*} [Fintype A] {k m : ℕ}
    (μ : Fin k → A → ℝ) (ν : Fin m → A → ℝ) (bin : (Fin k → A) → B) (b : B)
    (x : Fin ((k + m) + (k + m)) → A) :
    x ∈ wordCharacterEvent μ ν bin b ↔
      (bin ((wordCopyEquiv A k m).symm x).1.1 = b ∧
        bin ((wordCopyEquiv A k m).symm x).2.1 = b) ∧
      productPrior (Fin.append (Fin.append μ ν) (Fin.append μ ν)) x ≠ 0 := by
  simp only [wordCharacterEvent, Finset.mem_filter, Finset.mem_univ, true_and]

theorem wordGraphAmplitude_univ {B : Type*} {k m : ℕ}
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (μ : Fin k → P → ℝ) (ν : Fin m → P → ℝ)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (t : ∀ p : ℕ, ZMod p)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (N : ℕ) (bin : (Fin k → P) → B) (b : B) :
    wordGraphAmplitude P hP μ ν χ t ψ X N bin b =
      ∑ x : Fin ((k + m) + (k + m)) → P,
        (productPrior (Fin.append (Fin.append μ ν) (Fin.append μ ν)) x : ℂ) *
          if Function.Injective x ∧
              bin ((wordCopyEquiv P k m).symm x).1.1 = b ∧
              bin ((wordCopyEquiv P k m).symm x).2.1 = b then
            sampledTupleAmplitude P hP (wordCopyCharacter k m χ) t ψ X N x else 0 := by
  unfold wordGraphAmplitude wordCharacterEvent
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hp : productPrior (Fin.append (Fin.append μ ν) (Fin.append μ ν)) x = 0
  · simp only [hp, Complex.ofReal_zero, zero_mul, ite_self]
  · by_cases hi : Function.Injective x <;>
      by_cases hb₁ : bin ((wordCopyEquiv P k m).symm x).1.1 = b <;>
      by_cases hb₂ : bin ((wordCopyEquiv P k m).symm x).2.1 = b <;>
      simp [ne_eq, hp, hi, hb₁, hb₂]

theorem initial_prime_expectation_reindex {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (e : I ≃ Fin n) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (Q : Fin n → Finset ℕ) (χ : Fin n → ∀ p : ℕ, DirichletCharacter ℂ p)
    (t : ∀ p : ℕ, ZMod p) (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (N : ℕ)
    (R : (I → P) → Prop) [DecidablePred R] :
    (∑ x : I → P, ((∏ i, primeSubsetPrior P (Q (e i)) (x i) : ℝ) : ℂ) *
      if Pairwise (fun i j => (x i : ℕ).Coprime (x j : ℕ)) ∧
          R x then
        sampledTupleAmplitude P hP (fun i => χ (e i)) t ψ X N x else 0) =
    ∑ x : Fin n → P, (productPrior (fun j => primeSubsetPrior P (Q j)) x : ℂ) *
      if Function.Injective x ∧ R (fun i => x (e i)) then
        sampledTupleAmplitude P hP χ t ψ X N x else 0 := by
  let f : (Fin n → P) ≃ (I → P) := Equiv.arrowCongr e.symm (Equiv.refl P)
  rw [← f.sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  have hp : (∏ i, primeSubsetPrior P (Q (e i)) (x (e i))) =
      productPrior (fun j => primeSubsetPrior P (Q j)) x :=
    Equiv.prod_comp e (fun j => primeSubsetPrior P (Q j) (x j))
  have hi : Pairwise (fun i j => (x (e i) : ℕ).Coprime (x (e j) : ℕ)) ↔
      Function.Injective x := by
    rw [prime_sample_pairwise_iff_injective P hP]
    exact ⟨fun h i j hij => by
      have hh := h (show x (e (e.symm i)) = x (e (e.symm j)) by simpa using hij)
      simpa using congrArg e hh,
      fun h i j hij => e.injective (h hij)⟩
  change ((∏ i, primeSubsetPrior P (Q (e i)) (x (e i)) : ℝ) : ℂ) *
    (if Pairwise (fun i j => (x (e i) : ℕ).Coprime (x (e j) : ℕ)) ∧
      R (fun i => x (e i)) then
      sampledTupleAmplitude P hP (fun i => χ (e i)) t ψ X N (fun i => x (e i)) else 0) = _
  rw [hp, hi, sampledTupleAmplitude_equiv]
  by_cases h : Function.Injective x ∧ R (fun i => x (e i))
  · simp only [h]
  · simp only [h, ite_false]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RoundedProtectedTarget.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

theorem movingProtectedTarget_rounded_bounds (k : ℕ) (hk : 2 ≤ k)
    (h lo G Y td totalGap : ℝ) (hh : 1 ≤ h)
    (hYlo : 2 * lo + 2 ^ (k + 1) * (12 * h) ≤ Y)
    (hYhi : Y ≤ 2 * lo + 2 ^ (k + 1) * (12 * h) + 1)
    (hGlo : lo - 2 ≤ G) (hGhi : G ≤ lo - 2 + 12 * h)
    (herror : |totalGap - 2 * td| ≤ h) :
    16 * h ≤ movingProtectedTarget k Y G td totalGap ∧
      movingProtectedTarget k Y G td totalGap ≤ 32 * h := by
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have hp4 : (4 : ℝ) ≤ 2 ^ k := by
    have hh := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
    norm_num at hh
    exact hh
  have hph := mul_le_mul_of_nonneg_right hp4 (show 0 ≤ h by linarith)
  obtain ⟨herrlo, herrhi⟩ := abs_le.mp herror
  unfold movingProtectedTarget
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  rw [pow_succ] at hYlo hYhi
  constructor <;> nlinarith only [hYlo, hYhi, hGlo, hGhi, herrlo, herrhi, hph, hh]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialProtectedTarget.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

noncomputable def movingInitialGapTotal (k : ℕ) (Bs BD Bz L : ℝ) : ℝ :=
  spectatorBaseGap Bs ((k : ℝ) ^ 4) (spectatorBulkCount k L) +
    ∑ i : Fin k, spectatorStepGap BD Bz ((k : ℝ) ^ 4)
      ((2 : ℝ) ^ (i : ℕ)) (spectatorBulkCount k L)

theorem movingInitialGapTotal_linear (k : ℕ) (Bs BD Bz L : ℝ) :
    movingInitialGapTotal k Bs BD Bz L =
      (spectatorBaseGap Bs ((k : ℝ) ^ 4) 1 +
        ∑ i : Fin k, spectatorStepGap BD Bz ((k : ℝ) ^ 4) ((2 : ℝ) ^ (i : ℕ)) 1) *
          spectatorBulkCount k L := by
  simp only [movingInitialGapTotal, spectatorBaseGap, spectatorStepGap, mul_one,
    (add_mul), Finset.sum_mul]

theorem initial_log_center_bounds (m : ℕ) (T : ℝ) (c : ℤ)
    (hc : c ∈ Finset.Icc (0 : ℤ) ⌈(m / 2 : ℕ) * Real.exp T⌉₊) :
    0 ≤ (c : ℝ) ∧ (c : ℝ) ≤ (m : ℝ) * Real.exp T + 1 := by
  have hc0 : 0 ≤ (c : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hc).1
  have hcu : (c : ℝ) ≤ (⌈(m / 2 : ℕ) * Real.exp T⌉₊ : ℕ) := by
    exact_mod_cast (Finset.mem_Icc.mp hc).2
  have hn : ((m / 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.div_le_self m 2
  have he := Nat.ceil_lt_add_one (show 0 ≤ ((m / 2 : ℕ) : ℝ) * Real.exp T by positivity)
  exact ⟨hc0, hcu.trans (he.le.trans (by gcongr))⟩

theorem eventual_initial_protected_target (k : ℕ) (hk : 2 ≤ k)
    (Bs BD Bz : ℝ) (hBs : 0 ≤ Bs) (hBD : 0 ≤ BD) (hBz : 0 ≤ Bz) :
    ∀ᶠ L : ℝ in atTop, ∀ cb cd : ℤ,
      cb ∈ Finset.Icc (0 : ℤ)
        ⌈(spectatorBulkCount k L / 2 : ℕ) * Real.exp ((6 / 1000 : ℝ) * L)⌉₊ →
      cd ∈ Finset.Icc (0 : ℤ)
        ⌈(spectatorBulkCount k L / 2 : ℕ) * Real.exp ((6 / 10000 : ℝ) * L)⌉₊ →
      ∀ lo G Y : ℝ,
      2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) ≤ Y →
      Y ≤ 2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) + 1 →
      lo - 2 ≤ G → G ≤ lo - 2 + 12 * Real.exp ((1 / 100 : ℝ) * L) →
      let J := movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L)
      16 * Real.exp ((1 / 100 : ℝ) * L) ≤ J ∧
      J ≤ 32 * Real.exp ((1 / 100 : ℝ) * L) ∧
      0 ≤ 2 * (cb : ℝ) ∧ 2 * (cb : ℝ) ≤ J / 4 := by
  let z : ℝ := (k : ℝ) ^ 4
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz1 : 1 ≤ z := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
  have hlogz : 0 ≤ Real.log z := Real.log_nonneg hz1
  let R := spectatorBaseGap Bs z 1 +
    ∑ i : Fin k, spectatorStepGap BD Bz z ((2 : ℝ) ^ (i : ℕ)) 1
  have hR : 0 ≤ R := by
    dsimp only [R, spectatorBaseGap]
    apply add_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro i _
    have hl : 0 ≤ Real.log ((2 : ℝ) ^ (i : ℕ)) :=
      Real.log_nonneg (one_le_pow₀ (by norm_num))
    dsimp only [spectatorStepGap]
    positivity
  let C := max (R * z) (z + 1)
  have hC : 0 ≤ C := (by linarith only [hz] : 0 ≤ z + 1).trans (le_max_right _ _)
  filter_upwards [eventual_protected_target_error C,
    arithmetic_exponent_absorption (6 / 1000) (1 / 100) 0 (z + 1) 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with L herror hsmall hL
  intro cb cd hcb hcd lo G Y hYlo hYhi hGlo hGhi J
  have hL0 : 0 ≤ L := by linarith only [hL]
  have hm : (spectatorBulkCount k L : ℝ) ≤ z * L := spectatorBulkCount_upper k L hL0
  obtain ⟨hcb0, hcbU⟩ := initial_log_center_bounds _ _ cb hcb
  obtain ⟨hcd0, hcdU⟩ := initial_log_center_bounds _ _ cd hcd
  have he : Real.exp ((6 / 10000 : ℝ) * L) ≤ Real.exp ((1 / 1000 : ℝ) * L) :=
    Real.exp_le_exp.mpr (by linarith only [hL0])
  have hE : 1 ≤ Real.exp ((1 / 1000 : ℝ) * L) := Real.one_le_exp (by positivity)
  have hcd1 : (cd : ℝ) ≤ z * L * Real.exp ((1 / 1000 : ℝ) * L) + 1 := by
    have hh := mul_le_mul hm he (Real.exp_nonneg _) (show 0 ≤ z * L by positivity)
    linarith only [hcdU, hh]
  have hcdC : (cd : ℝ) ≤ C * L * Real.exp ((1 / 1000 : ℝ) * L) := by
    have hc := mul_le_mul_of_nonneg_right (le_max_right (R * z) (z + 1))
      (mul_nonneg hL0 (Real.exp_nonneg ((1 / 1000 : ℝ) * L)))
    have hLE : 1 ≤ L * Real.exp ((1 / 1000 : ℝ) * L) := by nlinarith only [hL, hE]
    dsimp only [C]
    nlinarith only [hcd1, hc, hLE]
  have hgap0 : 0 ≤ movingInitialGapTotal k Bs BD Bz L := by
    rw [movingInitialGapTotal_linear]
    exact mul_nonneg hR (Nat.cast_nonneg _)
  have hgapU : movingInitialGapTotal k Bs BD Bz L ≤ C * L := by
    rw [movingInitialGapTotal_linear]
    have hh := mul_le_mul_of_nonneg_right (le_max_left (R * z) (z + 1)) hL0
    have hh' := mul_le_mul_of_nonneg_left hm hR
    change R * (spectatorBulkCount k L : ℝ) ≤ C * L
    dsimp only [C]
    nlinarith only [hh, hh']
  have herr := herror _ cd hgap0 hgapU hcd0 hcdC
  obtain ⟨hJlo, hJhi⟩ := movingProtectedTarget_rounded_bounds k hk _ lo G Y cd _
    (Real.one_le_exp (by positivity)) hYlo hYhi hGlo hGhi herr
  have hcb1 : (cb : ℝ) ≤ z * L * Real.exp ((6 / 1000 : ℝ) * L) + 1 := by
    have hh := mul_le_mul_of_nonneg_right hm (Real.exp_nonneg ((6 / 1000 : ℝ) * L))
    linarith only [hcbU, hh]
  simp only [pow_one, zero_mul, Real.exp_zero, one_mul] at hsmall
  have hmul : 0 ≤ (z + 1) * L := mul_nonneg (by positivity) hL0
  have hcb2 : (cb : ℝ) ≤ Real.exp ((1 / 100 : ℝ) * L) := by
    have hh : 0 ≤ L * Real.exp ((6 / 1000 : ℝ) * L) := by positivity
    nlinarith only [hcb1, hsmall, hmul, hh]
  exact ⟨hJlo, hJhi, by linarith only [hcb0], by
    dsimp only [J]
    linarith only [hJlo, hcb2, Real.exp_nonneg ((1 / 100 : ℝ) * L)]⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/CommonAnchorCells.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem common_bounded_anchor_cells (E : Finset ℕ) (hE : E.Nonempty) (k B : ℕ)
    (anchor : ℕ → (Fin k × Bool) → ℕ)
    (hbound : ∀ a ∈ E, ∀ j, anchor a j ≤ B) :
    ∃ a₀ ∈ E, ∃ S : Finset ℕ, S ⊆ E ∧ S.Nonempty ∧
      E.card ≤ (B + 1) ^ (2 * k) * S.card ∧ ∀ a ∈ S, anchor a = anchor a₀ := by
  let q : ℕ → (Fin k × Bool) → Fin (B + 1) := fun a j =>
    if ha : a ∈ E then ⟨anchor a j, Nat.lt_succ_of_le (hbound a ha j)⟩ else 0
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ
    (fun v => (E.filter (fun a => q a = v)).card) Finset.univ_nonempty
  let S := E.filter (fun a => q a = v)
  have hSE : S ⊆ E := Finset.filter_subset _ _
  have hcard : E.card ≤ (B + 1) ^ (2 * k) * S.card := by
    calc
      E.card = ∑ v : (Fin k × Bool) → Fin (B + 1), (E.filter (fun a => q a = v)).card := by
        simpa using (Finset.card_eq_sum_card_fiberwise (s := E) (t := Finset.univ)
          (fun a _ => Finset.mem_univ (q a)))
      _ ≤ ∑ _v : (Fin k × Bool) → Fin (B + 1), S.card :=
        Finset.sum_le_sum (fun u hu => hv u hu)
      _ = _ := by simp [Fintype.card_prod, Nat.mul_comm]
  have hS : S.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! hz
    have he : S.card = 0 := Nat.eq_zero_of_le_zero hz
    rw [he, Nat.mul_zero] at hcard
    exact Nat.not_le_of_gt hE.card_pos hcard
  obtain ⟨a₀, ha₀⟩ := hS
  refine ⟨a₀, hSE ha₀, S, hSE, ⟨a₀, ha₀⟩, hcard, ?_⟩
  intro a ha
  have he : q a = q a₀ :=
    (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp ha₀).2.symm
  funext j
  have hj := congrArg Fin.val (congrFun he j)
  simpa only [q, dite_eq_left (hSE ha), dite_eq_left (hSE ha₀)] using hj


theorem anchor_cell_cost (k B : ℕ) (C L z m : ℝ)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hsize : (2 * k : ℕ) ≤ z)
    (hB : (B + 1 : ℕ) ≤ Real.exp (C * L)) (hm : z * L ≤ 2 * m) :
    (((B + 1) ^ (2 * k) : ℕ) : ℝ) ≤ Real.exp (2 * C * m) := by
  rw [Nat.cast_pow]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hB (2 * k)).trans
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_right hsize (mul_nonneg hC hL)
  have hm' := mul_le_mul_of_nonneg_left hm hC
  nlinarith only [hh, hm']

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/DiagonalEndpointCancellation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators

theorem natInterval_card_le_upper (a b : ℕ) (ha : 0 < a) :
    (Finset.Icc a b).card ≤ b := by
  rw [Nat.card_Icc]
  omega

theorem diagonal_endpoint_cancellation {H : Type*} [Fintype H]
    (a b : ℕ) (ha : 0 < a) (lower : H → ℝ) (hlower : ∀ h, 0 < lower h)
    (gap : ℝ) (hgap : Real.exp gap * (b : ℝ) ≤ ∏ h, lower h) :
    ((Finset.Icc a b).card : ℝ) * (∏ h, lower h)⁻¹ ≤ Real.exp (-gap) := by
  have hprod : 0 < ∏ h, lower h := Finset.prod_pos (fun h _ => hlower h)
  have hc : ((Finset.Icc a b).card : ℝ) ≤ b := by exact_mod_cast natInterval_card_le_upper a b ha
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hprod]
  calc
    _ ≤ (b : ℝ) := hc
    _ ≤ (Real.exp gap)⁻¹ * ∏ h, lower h := by
      have hh := mul_le_mul_of_nonneg_left hgap (inv_nonneg.mpr (Real.exp_pos gap).le)
      simpa only [← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero gap), one_mul] using hh

theorem finite_pivot_sum_bound (a b : ℕ) (ha : 0 < a)
    (F : ℕ → ℂ) (A B gap : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (lower : Type*) [Fintype lower] (lo : lower → ℝ) (hlo : ∀ h, 0 < lo h)
    (hgap : Real.exp gap * (b : ℝ) ≤ ∏ h, lo h)
    (hF : ∀ M ∈ Finset.Icc a b, ‖F M‖ ≤ A * (∏ h, lo h)⁻¹ * B) :
    (∑ M ∈ Finset.Icc a b, (F M).re) ≤ Real.exp (-gap) * A * B := by
  calc
    _ ≤ ∑ M ∈ Finset.Icc a b, ‖F M‖ :=
      Finset.sum_le_sum (fun M _ => Complex.re_le_norm (F M))
    _ ≤ ∑ _M ∈ Finset.Icc a b, A * (∏ h, lo h)⁻¹ * B :=
      Finset.sum_le_sum (fun M hM => hF M hM)
    _ = (((Finset.Icc a b).card : ℝ) * (∏ h, lo h)⁻¹) * A * B := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (diagonal_endpoint_cancellation a b ha lo hlo gap hgap) hA) hB

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FiniteMatchedSupportedWindow.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem finite_matched_supported_window_eq {H Y : Type*} [Fintype H] [Fintype Y]
    (P : Finset ℕ) (Q : H ⊕ Y → Finset ℕ) (e : Equiv.Perm H)
    (F : (H ⊕ Y → P) → ℂ)
    (Z : ℝ) (hZ : 0 < Z) (hscale : ∀ x, F x ≠ 0 → Z ≤ ∏ h, (x (.inl h) : ℝ)) :
    (∑ x : H ⊕ Y → P,
      ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
      ((∏ h, primeSubsetPrior P (Q (.inl h)) (x (.inl (e h))) : ℝ) : ℂ) * F x) =
    (((∏ h, (∑ p ∈ Q (.inl h), (p : ℝ)⁻¹)⁻¹) * Z⁻¹ : ℝ) : ℂ) *
      ∑ x : H ⊕ Y → P, ((Z / (∏ h, (x (.inl h) : ℝ)) : ℝ) : ℂ) *
        (if Z ≤ ∏ h, (x (.inl h) : ℝ) then
          ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
          (((∏ h, if (x (.inl h) : ℕ) ∈ Q (.inl (e.symm h)) then (1 : ℝ) else 0) : ℂ) * F x)
        else 0) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hF : F x = 0
  · simp only [hF, mul_zero, ite_self]
  by_cases hx : (∏ i, primeSubsetPrior P (Q i) (x i)) = 0
  · simp only [hx, Complex.ofReal_zero, zero_mul]
    split_ifs <;> simp only [mul_zero]
  · have hs := hscale x hF
    rw [ite_eq_left hs, finite_matched_harmonic_prior P (fun h => Q (.inl h)) e
      (fun h => x (.inl h))]
    have he (C D U : ℝ) : C * D⁻¹ * U = (C * Z⁻¹) * (Z / D) * U := by
      rw [div_eq_mul_inv]
      field_simp
    rw [he]
    push_cast
    simp only [apply_ite, Complex.ofReal_one, Complex.ofReal_zero]
    ring

theorem finite_matched_supported_window_bound {H Y : Type*} [Fintype H] [Fintype Y]
    (P : Finset ℕ) (Q : H ⊕ Y → Finset ℕ) (e : Equiv.Perm H)
    (F : (H ⊕ Y → P) → ℂ)
    (Z : ℝ) (hZ : 0 < Z) (hscale : ∀ x, F x ≠ 0 → Z ≤ ∏ h, (x (.inl h) : ℝ)) (δ : ℝ)
    (hbound : ‖∑ x : H ⊕ Y → P, ((Z / (∏ h, (x (.inl h) : ℝ)) : ℝ) : ℂ) *
        (if Z ≤ ∏ h, (x (.inl h) : ℝ) then
          ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
          (((∏ h, if (x (.inl h) : ℕ) ∈ Q (.inl (e.symm h)) then (1 : ℝ) else 0) : ℂ) * F x)
        else 0)‖ ≤ δ) :
    ‖∑ x : H ⊕ Y → P,
      ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
      ((∏ h, primeSubsetPrior P (Q (.inl h)) (x (.inl (e h))) : ℝ) : ℂ) * F x‖ ≤
        (∏ h, (∑ p ∈ Q (.inl h), (p : ℝ)⁻¹)⁻¹) * Z⁻¹ * δ := by
  rw [finite_matched_supported_window_eq P Q e F Z hZ hscale, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hbound (by positivity)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledHarmonicNormalization.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem scheduled_harmonic_normalization_bound {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (word : Fin m ≃ {i : I // role i = .word})
    (mass : CopyScheduleH role n → ℝ) (L : ℝ) (hL : 0 < L)
    (hmass : ∀ h, 0 < mass h)
    (hbulk : ∀ x, L ≤ mass (scheduledBulkCoordinates role n m word x).val) :
    (∏ h, (mass h)⁻¹) ≤ (L⁻¹) ^ (2 ^ n * m) *
      ∏ h : ScheduledNonbulkH role n, (mass h.val)⁻¹ := by
  rw [← Equiv.prod_comp (scheduledSplitHCoordinates role n m word), Fintype.prod_sum_type]
  change (∏ x : Fin (2 ^ n) × Fin m, (mass (scheduledBulkCoordinates role n m word x).val)⁻¹) *
      (∏ h : ScheduledNonbulkH role n, (mass h.val)⁻¹) ≤ _
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun h _ => (inv_pos.mpr (hmass h.val)).le))
  calc
    _ ≤ ∏ _x : Fin (2 ^ n) × Fin m, L⁻¹ := by
      apply Finset.prod_le_prod₀
      · intro x _; exact (inv_pos.mpr (hmass _)).le
      · intro x _; simpa only [one_div] using one_div_le_one_div_of_le hL (hbulk x)
    _ = _ := by simp

theorem scheduled_bad_matching_harmonic_bound {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (word : Fin m ≃ {i : I // role i = .word}) (hm0 : 0 < m)
    (mass : CopyScheduleH role n → ℝ) (L z C : ℝ) (hL : 0 < L) (hz : 0 < z)
    (hm : (m : ℝ) ≤ z * L) (hmass : ∀ h, 0 < mass h)
    (hbulk : ∀ x, L ≤ mass (scheduledBulkCoordinates role n m word x).val) :
    ((scheduledBadMatchingSet role n m word).card : ℝ) * (∏ h, (mass h)⁻¹) *
      Real.exp (C * (2 ^ n * m : ℕ)) ≤
      (((2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) : ℕ) : ℝ) *
        (Fintype.card (ScheduledNonbulkH role n)).factorial *
        (∏ h : ScheduledNonbulkH role n, (mass h.val)⁻¹) *
        Real.exp ((Real.log z + Real.log (2 ^ n : ℕ) / 4 + C + 1 / 4) * (2 ^ n * m : ℕ)) := by
  let A : ℝ := (((2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) : ℕ) : ℝ)
  let N : ℝ := (Fintype.card (ScheduledNonbulkH role n)).factorial
  let R : ℝ := ∏ h : ScheduledNonbulkH role n, (mass h.val)⁻¹
  have hR : 0 ≤ R := Finset.prod_nonneg (fun h _ => (inv_pos.mpr (hmass h.val)).le)
  have hc := scheduledBadMatchingSet_card_bound role n m word hm0
  have hp := scheduled_harmonic_normalization_bound role n m word mass L hL hmass hbulk
  have hf := factorial_harmonic_entropy (2 ^ n) m L z hL hz hm
  calc
    _ ≤ (A * (m.factorial : ℝ) ^ (2 ^ n) *
        Real.exp ((m : ℝ) * (2 ^ n : ℕ) * (Real.log (2 ^ n : ℕ) + 1) / 4) * N) *
        ((L⁻¹) ^ (2 ^ n * m) * R) * Real.exp (C * (2 ^ n * m : ℕ)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul hc hp (Finset.prod_nonneg (fun h _ => (inv_pos.mpr (hmass h)).le)) (by positivity)
    _ = A * N * R * ((m.factorial : ℝ) ^ (2 ^ n) * (L⁻¹) ^ (2 ^ n * m)) *
        (Real.exp ((m : ℝ) * (2 ^ n : ℕ) * (Real.log (2 ^ n : ℕ) + 1) / 4) *
          Real.exp (C * (2 ^ n * m : ℕ))) := by ring
    _ ≤ A * N * R * Real.exp (Real.log z * (2 ^ n * m : ℕ)) *
        (Real.exp ((m : ℝ) * (2 ^ n : ℕ) * (Real.log (2 ^ n : ℕ) + 1) / 4) *
          Real.exp (C * (2 ^ n * m : ℕ))) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hf (mul_nonneg (by positivity) hR)
    _ = _ := by
      dsimp only [A, N, R]
      simp only [mul_assoc, ← Real.exp_add]
      congr 1
      congr 1
      push_cast
      ring_nf

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SmoothGiantTransfer.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem moving_giant_diagonal_nonneg {Y A : Type*} [Fintype Y] [Fintype A]
    (I : Finset ℕ) (μ : Y → ℝ) (hμ : ∀ y, 0 ≤ μ y) (U : Y → ℕ)
    (w : ℕ → ℝ) (hw : ∀ p ∈ I, 0 ≤ w p)
    (L : Y → A → ℕ) (v : Y → A → ℤ) (c : Y → ℕ → A → ℂ)
    (hpos : ∀ y p, p ∈ I → ∀ a, c y p a ≠ 0 → 0 < L y a) :
    0 ≤ ∑ y, μ y * (U y : ℝ) *
      ∑ p ∈ I, w p * (pivotDiagonal (L y) (v y) (c y p)).re := by
  apply Finset.sum_nonneg
  intro y _
  apply mul_nonneg (mul_nonneg (hμ y) (Nat.cast_nonneg _))
  apply Finset.sum_nonneg
  intro p hp
  exact mul_nonneg (hw p hp)
    (pivotDiagonal_nonneg_of_positive_support (L y) (v y) (c y p) (hpos y p hp))


theorem smoothGiantPrior_transfer {Y A : Type*} [Fintype Y] [Fintype A]
    (P I : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPI : P ⊆ I)
    (hI : ∀ p ∈ I, 0 < p)
    (φ : ℝ → ℝ) (G : ℝ) (hφ : ∀ x, 0 ≤ φ x)
    (hpos : 0 < smoothGiantMass P φ G)
    (μ : Y → ℝ) (hμ : ∀ y, 0 ≤ μ y) (hμmass : ∑ y, μ y = 1)
    (U : Y → ℕ) (hU : ∀ y, 0 < U y)
    (row : ∀ y, (p : P) → Fin ((p : ℕ) * U y) → ℂ)
    (hrow : ∀ y p, (∑ t, ‖row y p t‖ ^ 2) ≤ (p : ℕ) * (U y : ℝ))
    (L : Y → A → ℕ) (v : Y → A → ℤ) (c : Y → ℕ → A → ℂ)
    (hcoprime : ∀ y p, p ∈ I → ∀ a, c y p a ≠ 0 → (L y a).Coprime (p * U y))
    (N H V : ℕ)
    (hv : ∀ y p, p ∈ I → ∀ a, c y p a ≠ 0 → (v y a).natAbs ≤ N)
    (hL : ∀ y p, p ∈ I → ∀ a, c y p a ≠ 0 → L y a ≤ H)
    (hscale : ∀ y, μ y ≠ 0 → ∀ p, p ∈ I → 2 * N * H ≤ V * (p * U y)) :
    Real.exp (-smoothGiantLogNormalizer P φ G) *
      ‖∑ y, (μ y : ℂ) * ∑ p : P, (smoothGiantPrior P φ G p : ℂ) *
        ∑ a, row y p (positiveIntegerPivotKey _
          (Nat.mul_pos (hP p p.property).pos (hU y)) (L y a) (v y a)) * c y p a‖ ^ 2 ≤
      (∑ y, μ y * (U y : ℝ) *
        ∑ p ∈ I, φ (Real.log p - G) * (pivotDiagonal (L y) (v y) (c y p)).re) +
      ‖∑ y, ((μ y * (U y : ℝ) : ℝ) : ℂ) *
        movingGiantOffDiagonal I V (U y) (L y) (v y)
          (fun p => φ (Real.log p - G)) (c y)‖ := by
  have ht := moving_giant_transfer P I hP hPI hI μ hμ hμmass
    (fun p => φ (Real.log p - G)) (fun _ _ => hφ _)
    (Real.exp (smoothGiantLogNormalizer P φ G)) (Real.exp_nonneg _)
    (smoothGiantPrior_mass P φ G hpos) U hU row hrow L v c hcoprime N H V hv hL hscale
  change ‖∑ y, (μ y : ℂ) * ∑ p : P, (smoothGiantPrior P φ G p : ℂ) *
    ∑ a, row y p (positiveIntegerPivotKey _
      (Nat.mul_pos (hP p p.property).pos (hU y)) (L y a) (v y a)) * c y p a‖ ^ 2 ≤ _ at ht
  have hh := mul_le_mul_of_nonneg_left ht
    (Real.exp_nonneg (-smoothGiantLogNormalizer P φ G))
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hh
  exact hh.trans (add_le_add le_rfl (Complex.re_le_norm _))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SmoothGiantSupportedTransfer.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators


theorem smoothGiantPrior_transfer_on_prior {Y A : Type*} [Fintype Y] [Fintype A]
    (P I : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPI : P ⊆ I)
    (hI : ∀ p ∈ I, 0 < p)
    (φ : ℝ → ℝ) (G : ℝ) (hφ : ∀ x, 0 ≤ φ x)
    (hpos : 0 < smoothGiantMass P φ G)
    (μ : Y → ℝ) (hμ : ∀ y, 0 ≤ μ y) (hμmass : ∑ y, μ y = 1)
    (U : Y → ℕ) (hU : ∀ y, 0 < U y)
    (row : ∀ y, (p : P) → Fin ((p : ℕ) * U y) → ℂ)
    (hrow : ∀ y p, (∑ t, ‖row y p t‖ ^ 2) ≤ (p : ℕ) * (U y : ℝ))
    (L : Y → A → ℕ) (v : Y → A → ℤ) (c : Y → ℕ → A → ℂ)
    (hcoprime : ∀ y p, p ∈ I → ∀ a, c y p a ≠ 0 → (L y a).Coprime (p * U y))
    (N H V : ℕ)
    (hv : ∀ y p, p ∈ I → ∀ a, c y p a ≠ 0 → (v y a).natAbs ≤ N)
    (hL : ∀ y, μ y ≠ 0 → ∀ p, p ∈ I → ∀ a, c y p a ≠ 0 → L y a ≤ H)
    (hscale : ∀ y, μ y ≠ 0 → ∀ p, p ∈ I → 2 * N * H ≤ V * (p * U y)) :
    Real.exp (-smoothGiantLogNormalizer P φ G) *
      ‖∑ y, (μ y : ℂ) * ∑ p : P, (smoothGiantPrior P φ G p : ℂ) *
        ∑ a, row y p (positiveIntegerPivotKey _
          (Nat.mul_pos (hP p p.property).pos (hU y)) (L y a) (v y a)) * c y p a‖ ^ 2 ≤
      (∑ y, μ y * (U y : ℝ) *
        ∑ p ∈ I, φ (Real.log p - G) * (pivotDiagonal (L y) (v y) (c y p)).re) +
      ‖∑ y, ((μ y * (U y : ℝ) : ℝ) : ℂ) *
        movingGiantOffDiagonal I V (U y) (L y) (v y)
          (fun p => φ (Real.log p - G)) (c y)‖ := by
  have ht := moving_giant_transfer_on_prior P I hP hPI hI μ hμ hμmass
    (fun p => φ (Real.log p - G)) (fun _ _ => hφ _)
    (Real.exp (smoothGiantLogNormalizer P φ G)) (Real.exp_nonneg _)
    (smoothGiantPrior_mass P φ G hpos) U hU row hrow L v c hcoprime N H V hv hL hscale
  change ‖∑ y, (μ y : ℂ) * ∑ p : P, (smoothGiantPrior P φ G p : ℂ) *
    ∑ a, row y p (positiveIntegerPivotKey _
      (Nat.mul_pos (hP p p.property).pos (hU y)) (L y a) (v y a)) * c y p a‖ ^ 2 ≤ _ at ht
  have hh := mul_le_mul_of_nonneg_left ht
    (Real.exp_nonneg (-smoothGiantLogNormalizer P φ G))
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hh
  exact hh.trans (add_le_add le_rfl (Complex.re_le_norm _))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HarmonicInitialAmplitude.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators FourierTransform SchwartzMap Classical

noncomputable def wordRepeatFactor {k m : ℕ} (P : Finset ℕ)
    (Q : Fin k → Finset ℕ) (R : Fin m → Finset ℕ) (ψ : 𝓢(ℝ, ℂ)) (D : ℝ) : ℝ :=
  ‖𝓕 ψ 0‖ * (∏ i, (∑ p ∈ Fin.append (Fin.append Q R) (Fin.append Q R) i, (p : ℝ)⁻¹)⁻¹) *
    (((k + m) + (k + m) : ℕ) : ℝ) ^ ((k + m) + (k + m)) *
    Real.exp ((∑ p : P, (p : ℝ)⁻¹) - D / 2)

theorem harmonic_initial_amplitude {B : Type*} [Fintype B] [Nonempty B] {k m : ℕ}
    [Nonempty (Fin ((k + m) + (k + m)))]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (Q : Fin k → Finset ℕ) (R : Fin m → Finset ℕ)
    (hQ : ∀ i, Q i ⊆ P) (hR : ∀ i, R i ⊆ P)
    (hQmass : ∀ i, 0 < ∑ p ∈ Q i, (p : ℝ)⁻¹)
    (hRmass : ∀ i, 0 < ∑ p ∈ R i, (p : ℝ)⁻¹)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (hχ : ∀ p ∈ P, χ p ≠ 1)
    (t : ∀ p : ℕ, ZMod p) (E : Finset ℕ) (ψ : 𝓢(ℝ, ℂ))
    (X H U D : ℝ) (hX : 0 < X) (hH : 0 ≤ H) (hU : 0 < U)
    (hψ : ∀ x, 0 ≤ (ψ x).re) (hψreal : ∀ x, (ψ x).im = 0)
    (hsupp : ∀ x : ℝ, H < |x| → 𝓕 ψ x = 0)
    (hsmall : ∀ p ∈ P, H * U < p) (N : ℕ) (hN : H * U ≤ N)
    (bin : (Fin k → P) → B) (c δ γ : ℝ) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (hcE : ∀ a ∈ E, c ≤ (ψ ((a : ℝ) / X)).re)
    (hword : ∀ a ∈ E, ∀ i, δ * (∑ p ∈ Q i, (p : ℝ)⁻¹) ≤
      ∑ p ∈ Q i, (p : ℝ)⁻¹ * (χ p ((a : ZMod p) - t p)).re)
    (hcell : ∀ a ∈ E, ∀ i, γ * (∑ p ∈ R i, (p : ℝ)⁻¹) ≤
      ∑ p ∈ R i, (p : ℝ)⁻¹ * (χ p ((a : ZMod p) - t p)).re)
    (hupper : ∀ b x, x ∈ wordCharacterEvent (fun i => primeSubsetPrior P (Q i))
      (fun j => primeSubsetPrior P (R j)) bin b → (∏ i, (x i : ℝ)) ≤ X * U)
    (hlower : ∀ b x, x ∈ wordCharacterEvent (fun i => primeSubsetPrior P (Q i))
      (fun j => primeSubsetPrior P (R j)) bin b → X * Real.exp D ≤ ∏ i, (x i : ℝ)) :
    ∃ b : B, ((E.card : ℝ) / Fintype.card B *
        (c * (δ ^ k / Fintype.card B) ^ 2 * γ ^ (2 * m))) / Real.sqrt X -
      wordRepeatFactor P Q R ψ D ≤
      ‖wordGraphAmplitude P hP (fun i => primeSubsetPrior P (Q i))
        (fun j => primeSubsetPrior P (R j)) χ t ψ X N bin b‖ := by
  let μ := fun i => primeSubsetPrior P (Q i)
  let ν := fun i => primeSubsetPrior P (R i)
  obtain ⟨b, hb⟩ := harmonic_initial_statistic P Q R hQ hR hQmass hRmass
    (fun a p => χ p ((a : ZMod p) - t p)) (fun a p _ => (χ p).norm_le_one _)
    E ψ X hX bin c δ γ hc hδ hγ hψ hcE
    (by simpa only [Int.cast_natCast] using hword)
    (by simpa only [Int.cast_natCast] using hcell)
  have hstat := word_statistic_eq_character_mean Subtype.val μ ν χ t ψ X hX hψreal bin b
  rw [hstat] at hb
  have herr := word_character_repeat_removal P hP Q R χ hχ t ψ X H U D hX hU hsupp
    hsmall bin b (hupper b) (hlower b)
  have hcut (x : Fin ((k + m) + (k + m)) → P) (hx : x ∈ wordCharacterEvent μ ν bin b) :
      H * (∏ i, (x i : ℕ)) ≤ N * X := by
    calc
      H * (∏ i, (x i : ℕ)) = H * ∏ i, (x i : ℝ) := by simp only [Nat.cast_prod]
      _ ≤ H * (X * U) := mul_le_mul_of_nonneg_left (hupper b x hx) hH
      _ = (H * U) * X := by ring
      _ ≤ N * X := mul_le_mul_of_nonneg_right hN hX.le
  have hη := wordGraphAmplitude_eq P hP μ ν χ hχ t ψ X H hX N hsupp bin b hcut
  have hl := initial_amplitude_lower _ _ _ X _ (Real.sqrt X * wordRepeatFactor P Q R ψ D)
    hX hb herr hη
  refine ⟨b, ?_⟩
  convert hl using 1
  field_simp [(Real.sqrt_pos.mpr hX).ne']

end Ostmann

end OAI

end

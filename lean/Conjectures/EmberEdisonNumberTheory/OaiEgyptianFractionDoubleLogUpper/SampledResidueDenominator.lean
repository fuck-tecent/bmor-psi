import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionDoubleLogUpper.RandomCommonRealization
import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionDoubleLogUpper.ResidueWideDenominator

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.RandomProducts

 

def residueWordEquiv (m : ℕ) : (Fin m → Fin 2) ≃ (Fin m → Bool) :=
  Equiv.arrowCongr (Equiv.refl (Fin m)) finTwoEquiv

 
def residueSamplePairs {m : ℕ} {P : Finset ℕ}
    (f : (Fin m × Bool) → P) : Fin m → Fin 2 → ℕ :=
  fun j e => (f (j, finTwoEquiv e) : ℕ)

@[simp] theorem pairedEntry_residueSamplePairs {m : ℕ} {P : Finset ℕ}
    (f : (Fin m × Bool) → P) (I : Fin m → Fin 2) :
    ResidueConstruction.pairedEntry (residueSamplePairs f) I =
      sampledProduct f (residueWordEquiv m I) := by
  rfl

@[simp] theorem sampledProduct_residueWordEquiv_symm {m : ℕ} {P : Finset ℕ}
    (f : (Fin m × Bool) → P) (I : Fin m → Bool) :
    ResidueConstruction.pairedEntry (residueSamplePairs f)
      ((residueWordEquiv m).symm I) = sampledProduct f I := by
  rw [pairedEntry_residueSamplePairs, Equiv.apply_symm_apply]

 

theorem expect_pairedEntry_eq_sampledProduct {m : ℕ} {P : Finset ℕ}
    (f : (Fin m × Bool) → P) {A : Type*} [AddCommMonoid A] [Module ℚ≥0 A]
    (g : ℕ → A) :
    (𝔼 I : Fin m → Fin 2, g (ResidueConstruction.pairedEntry (residueSamplePairs f) I)) =
      𝔼 I : Fin m → Bool, g (sampledProduct f I) := by
  apply Fintype.expect_equiv (residueWordEquiv m)
  intro I
  rfl

 

theorem card_pairedEntry_eq_sampledProduct {m : ℕ} {P : Finset ℕ}
    (f : (Fin m × Bool) → P) (R : ℕ → Prop) [DecidablePred R] :
    (Finset.univ.filter (fun I : Fin m → Fin 2 =>
      R (ResidueConstruction.pairedEntry (residueSamplePairs f) I))).card =
    (Finset.univ.filter (fun I : Fin m → Bool => R (sampledProduct f I))).card := by
  apply Finset.card_bij (fun I _ => residueWordEquiv m I)
  · intro I hI
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
      pairedEntry_residueSamplePairs] using hI
  · intro I hI J hJ hIJ
    exact (residueWordEquiv m).injective hIJ
  · intro J hJ
    refine ⟨(residueWordEquiv m).symm J, ?_, Equiv.apply_symm_apply _ _⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
      sampledProduct_residueWordEquiv_symm] using hJ

 



private theorem sampledPowerLogLower {S : ℝ} (hS : 0 < S) (n q : ℕ)
    (h : S ^ n ≤ (q : ℝ)) : 0 < q ∧ (n : ℝ) * Real.log S ≤ Real.log (q : ℝ) := by
  have hpow : 0 < S ^ n := pow_pos hS n
  exact ⟨Nat.cast_pos.mp (hpow.trans_le h), by
    rw [← Real.log_pow]
    exact Real.log_le_log hpow h⟩

private theorem sampledPowerLogUpper {S : ℝ} (n q : ℕ) (hq : 0 < q)
    (h : (q : ℝ) ≤ S ^ n) : Real.log (q : ℝ) ≤ (n : ℝ) * Real.log S := by
  rw [← Real.log_pow]
  exact Real.log_le_log (Nat.cast_pos.mpr hq) h

set_option maxRecDepth 2048 in
theorem construct_sampled_residue_denominator {m : ℕ} {P : Finset ℕ}
    (p : Fin m → ℕ) (f : Fin 1000 → ((Fin m × Bool) → P)) {S : ℝ}
    (hS : 1 ≤ S) (hlog : 1 ≤ Real.log S) (hlarge : 100 * Real.log S ≤ S)
    (hmLower : S - Real.log S ≤ (m : ℝ) * Real.log S)
    (hmUpper : (m : ℝ) * Real.log S ≤ S)
    (hp : ∀ j, S ^ 100 ≤ (p j : ℝ) ∧ (p j : ℝ) ≤ S ^ 101)
    (hP : ∀ q ∈ P, S ^ 100 ≤ (q : ℝ) ∧ (q : ℝ) ≤ S ^ 101) :
    ∃ M : ℕ, Real.exp S < (M : ℝ) ∧ (M : ℝ) ≤ Real.exp (204204 * S) ∧
      2 ^ ⌈100000 * Real.log S / Real.log 2⌉₊ ∣ M ∧
      (∀ I : Fin m → Fin 2, ResidueConstruction.subsetEntry p I ∣ M ∧
        1 ≤ ResidueConstruction.subsetEntry p I ∧
        (ResidueConstruction.subsetEntry p I : ℝ) ≤ Real.exp (101 * S)) ∧
      (∀ i (I : Fin m → Bool), sampledProduct (f i) I ∣ M ∧
        1 ≤ sampledProduct (f i) I ∧
        (sampledProduct (f i) I : ℝ) ≤ Real.exp (101 * S)) := by
  have hSpos : 0 < S := by linarith
  have hpLower' := fun j => sampledPowerLogLower hSpos (100 : ℕ) (p j) (hp j).1
  have hpPos : ∀ j, 0 < p j := fun j => (hpLower' j).1
  have hqReal : ∀ i j e, S ^ (100 : ℕ) ≤ (residueSamplePairs (f i) j e : ℝ) ∧
      (residueSamplePairs (f i) j e : ℝ) ≤ S ^ (101 : ℕ) := by
    intro i j e
    exact hP _ (f i (j, finTwoEquiv e)).property
  have hqPos : ∀ i j e, 0 < residueSamplePairs (f i) j e := by
    intro i j e
    exact (sampledPowerLogLower hSpos (100 : ℕ) _ (hqReal i j e).1).1
  have hpLower : ∀ j, 100 * Real.log S ≤ Real.log (p j : ℝ) := fun j => (hpLower' j).2
  have hpUpper : ∀ j, Real.log (p j : ℝ) ≤ 101 * Real.log S := fun j =>
    sampledPowerLogUpper (101 : ℕ) _ (hpPos j) (hp j).2
  have hqUpper : ∀ i j e,
      Real.log (residueSamplePairs (f i) j e : ℝ) ≤ 101 * Real.log S := fun i j e =>
    sampledPowerLogUpper (101 : ℕ) _ (hqPos i j e) (hqReal i j e).2
  obtain ⟨M, hMl, hMu, hb, hfixed, hpaired⟩ :=
    ResidueConstruction.construct_residue_denominator_wide p
      (fun i => residueSamplePairs (f i)) hpPos hqPos hS hlog hlarge hmLower hmUpper
      hpLower hpUpper hqUpper
  refine ⟨M, hMl, hMu, hb, hfixed, ?_⟩
  intro i I
  simpa only [sampledProduct_residueWordEquiv_symm] using
    hpaired i ((residueWordEquiv m).symm I)

 

def residueSubsetProduct {m : ℕ} (p : Fin m → ℕ) (I : Fin m → Bool) : ℕ :=
  ResidueConstruction.subsetEntry p ((residueWordEquiv m).symm I)

 
theorem residueSubsetProduct_eq_prod {m : ℕ} (p : Fin m → ℕ) (I : Fin m → Bool) :
    residueSubsetProduct p I = ∏ j, if I j then p j else 1 := by
  unfold residueSubsetProduct ResidueConstruction.subsetEntry
  apply Finset.prod_congr rfl
  intro j hj
  change p j ^ (finTwoEquiv.symm (I j)).val = _
  cases I j <;> simp [finTwoEquiv]

 
theorem residueSubsetProduct_injective {m : ℕ} (p : Fin m → ℕ)
    (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p) :
    Function.Injective (residueSubsetProduct p) := by
  exact (ResidueConstruction.subsetEntry_injective p hp hinj).comp
    (residueWordEquiv m).symm.injective

 
theorem expect_residueSubsetProduct {m : ℕ} (p : Fin m → ℕ)
    {A : Type*} [AddCommMonoid A] [Module ℚ≥0 A] (g : ℕ → A) :
    (𝔼 I : Fin m → Bool, g (residueSubsetProduct p I)) =
      𝔼 I : Fin m → Fin 2, g (ResidueConstruction.subsetEntry p I) := by
  apply Fintype.expect_equiv (residueWordEquiv m).symm
  intro I
  rfl

 

theorem construct_sampled_residue_denominator_common_index {m : ℕ} {P : Finset ℕ}
    (p : Fin m → ℕ) (f : Fin 1000 → ((Fin m × Bool) → P)) {S : ℝ}
    (hS : 1 ≤ S) (hlog : 1 ≤ Real.log S) (hlarge : 100 * Real.log S ≤ S)
    (hmLower : S - Real.log S ≤ (m : ℝ) * Real.log S)
    (hmUpper : (m : ℝ) * Real.log S ≤ S)
    (hp : ∀ j, S ^ 100 ≤ (p j : ℝ) ∧ (p j : ℝ) ≤ S ^ 101)
    (hP : ∀ q ∈ P, S ^ 100 ≤ (q : ℝ) ∧ (q : ℝ) ≤ S ^ 101) :
    ∃ M : ℕ, Real.exp S < (M : ℝ) ∧ (M : ℝ) ≤ Real.exp (204204 * S) ∧
      2 ^ ⌈100000 * Real.log S / Real.log 2⌉₊ ∣ M ∧
      (∀ I : Fin m → Bool, residueSubsetProduct p I ∣ M ∧
        1 ≤ residueSubsetProduct p I ∧
        (residueSubsetProduct p I : ℝ) ≤ Real.exp (101 * S)) ∧
      (∀ i (I : Fin m → Bool), sampledProduct (f i) I ∣ M ∧
        1 ≤ sampledProduct (f i) I ∧
        (sampledProduct (f i) I : ℝ) ≤ Real.exp (101 * S)) := by
  obtain ⟨M, hMl, hMu, hb, hfixed, hsampled⟩ :=
    construct_sampled_residue_denominator p f hS hlog hlarge hmLower hmUpper hp hP
  exact ⟨M, hMl, hMu, hb, (fun I => hfixed ((residueWordEquiv m).symm I)), hsampled⟩

end Problem337.RandomProducts

end

end OAI

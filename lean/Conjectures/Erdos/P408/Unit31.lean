import Conjectures.Erdos.P408.Unit1
import Conjectures.Erdos.P408.Unit10
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit13
import Conjectures.Erdos.P408.Unit15
import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit17
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit19
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit20
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit22
import Conjectures.Erdos.P408.Unit23
import Conjectures.Erdos.P408.Unit24
import Conjectures.Erdos.P408.Unit25
import Conjectures.Erdos.P408.Unit26
import Conjectures.Erdos.P408.Unit27
import Conjectures.Erdos.P408.Unit28
import Conjectures.Erdos.P408.Unit29
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit30
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Int.Star
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

section
noncomputable section
open scoped BigOperators
open scoped Topology
open Filter
open scoped Classical
namespace Erdos821.P3Core
open Erdos821.Blueprint.Graph
lemma group_target_list_count_le {P: PrimeGroups} {J ell m: ℕ}
    (ν : Pattern P J ell m) (hell : 1 ≤ ell) (g : P.Group) (a : P.Labels (J + ell))
    (n₀ n₁ : ℤ) (ha : P.physical (J + ell) n₀ a) :
    Fintype.card {b : Fin (J + ell) → P.Prime g //
      Function.Injective b ∧ (∀ i, ((b i).val : ℤ) ∣ n₁) ∧
        (∀ i, ν.shared g i → a g i = b i)} ≤
      (P.omegaGroup g n₁ - (J + ell) + (ell + m)) ^ (ell + m) := by
  classical
  let Good : Type := {b : Fin (J + ell) → P.Prime g //
    Function.Injective b ∧ (∀ i, ((b i).val : ℤ) ∣ n₁) ∧
      (∀ i, ν.shared g i → a g i = b i)}
  let freeSlots : Finset (Fin (J + ell)) :=
    Finset.univ.filter (fun i => ¬ ν.shared g i)
  let Free := {i : Fin (J + ell) // i ∈ freeSlots}
  let divisors : Finset ℕ := (P.primes g).filter (fun p => (p : ℤ) ∣ n₁)
  let sharedValues : Finset ℕ :=
    (Finset.univ \ ν.changed g).image fun j => (a g (ν.slot j)).val
  let remaining : Finset ℕ := divisors \ sharedValues
  have hchangedJ : (ν.changed g).card ≤ J := by
    simpa using (Finset.card_le_card (Finset.subset_univ (ν.changed g)))
  have hslot : Function.Injective ν.slot := by
    intro i j hij
    apply Fin.ext
    simpa [Pattern.slot] using congrArg Fin.val hij
  have hsource : Function.Injective (fun j : Fin J => (a g (ν.slot j)).val) := by
    intro i j hij
    apply hslot
    apply (ha g).1
    exact Subtype.ext hij
  have hsharedValuesCard : sharedValues.card = J - (ν.changed g).card := by
    dsimp [sharedValues]
    rw [Finset.card_image_of_injective _ hsource,
      Finset.card_sdiff_of_subset (Finset.subset_univ (ν.changed g))]
    simp
  have hfreeCard : Fintype.card Free ≤ ell + m := by
    have hcard : Fintype.card Free = freeSlots.card := by simp [Free]
    rw [hcard]
    exact nonshared_slot_count_le ν g
  by_cases hGood : Nonempty Good
  · let b₀ : Good := Classical.choice hGood
    have hM : J + ell ≤ P.omegaGroup g n₁ :=
      omegaGroup_ge_of_injective_dividing g n₁ b₀.1 b₀.2.1 b₀.2.2.1
    have hsharedSubset : sharedValues ⊆ divisors := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
      have hshared : ν.shared g (ν.slot j) := ⟨j, rfl, (Finset.mem_sdiff.mp hj).2⟩
      have heq := b₀.2.2.2 (ν.slot j) hshared
      exact Finset.mem_filter.mpr ⟨(a g (ν.slot j)).property,
        by rw [heq]; exact b₀.2.2.1 (ν.slot j)⟩
    have hremainingCard : remaining.card ≤ P.omegaGroup g n₁ - (J + ell) + (ell + m) := by
      have hcard : remaining.card = P.omegaGroup g n₁ - (J - (ν.changed g).card) := by
        dsimp [remaining, divisors]
        rw [Finset.card_sdiff_of_subset hsharedSubset, hsharedValuesCard]
        rfl
      rw [hcard]
      have hchangedm : (ν.changed g).card ≤ m := ν.bound g
      omega
    let targetMap : Good → Free → {p : ℕ // p ∈ remaining} := fun b i =>
      ⟨(b.1 i.1).val, by
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_filter.mpr ⟨(b.1 i.1).property, b.2.2.1 i.1⟩, ?_⟩
        intro hp
        rcases Finset.mem_image.mp hp with ⟨j, hj, hval⟩
        have hshared : ν.shared g (ν.slot j) := ⟨j, rfl, (Finset.mem_sdiff.mp hj).2⟩
        have hmatch := b.2.2.2 (ν.slot j) hshared
        have hEq : b.1 i.1 = b.1 (ν.slot j) := by
          apply Subtype.ext
          calc
            (b.1 i.1).val = (a g (ν.slot j)).val := hval.symm
            _ = (b.1 (ν.slot j)).val := congrArg Subtype.val hmatch
        have hidx : i.1 = ν.slot j := b.2.1 hEq
        exact (Finset.mem_filter.mp i.2).2 (hidx ▸ hshared)⟩
    have htargetMapInj : Function.Injective targetMap := by
      intro b c hbc
      apply Subtype.ext
      funext i
      by_cases hshared : ν.shared g i
      · exact (b.2.2.2 i hshared).symm.trans (c.2.2.2 i hshared)
      · let iFree : Free := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hshared⟩⟩
        have hv := congrArg (fun f : Free → {p : ℕ // p ∈ remaining} => f iFree) hbc
        have hvval : (b.1 i).val = (c.1 i).val := by
          simpa [targetMap] using congrArg (fun q : {p : ℕ // p ∈ remaining} => q.val) hv
        exact Subtype.ext hvval
    have hcards : Fintype.card Good ≤ Fintype.card (Free → {p : ℕ // p ∈ remaining}) :=
      Fintype.card_le_of_injective targetMap htargetMapInj
    have hbound : Fintype.card (Free → {p : ℕ // p ∈ remaining}) ≤
        (P.omegaGroup g n₁ - (J + ell) + (ell + m)) ^ (ell + m) := by
      rw [Fintype.card_fun]
      have hrem : Fintype.card {p : ℕ // p ∈ remaining} = remaining.card := by simp
      rw [hrem]
      have hbase : 0 < P.omegaGroup g n₁ - (J + ell) + (ell + m) := by
        have hEll : 1 ≤ ell + m := by omega
        omega
      calc
        remaining.card ^ Fintype.card Free ≤
            (P.omegaGroup g n₁ - (J + ell) + (ell + m)) ^ Fintype.card Free :=
          Nat.pow_le_pow_left hremainingCard _
        _ ≤ (P.omegaGroup g n₁ - (J + ell) + (ell + m)) ^ (ell + m) :=
          Nat.pow_le_pow_right hbase hfreeCard
    exact hcards.trans hbound
  · have hEmpty : IsEmpty Good := ⟨fun b => hGood ⟨b⟩⟩
    have hcard : Fintype.card Good = 0 := Fintype.card_eq_zero_iff.mpr hEmpty
    rw [hcard]
    exact Nat.zero_le _
lemma target_label_count_le {P: PrimeGroups} {J ell m: ℕ}
    (ν : Pattern P J ell m) (hell : 1 ≤ ell) (a : P.Labels (J + ell))
    (n₀ n₁ : ℤ) (ha : P.physical (J + ell) n₀ a) :
    Fintype.card {b : P.Labels (J + ell) //
      P.physical (J + ell) n₁ b ∧ ν.compatible a b} ≤
      ∏ g : P.Group, (P.omegaGroup g n₁ - (J + ell) + (ell + m)) ^ (ell + m) := by
  classical
  let Good (g : P.Group) := {b : Fin (J + ell) → P.Prime g //
    Function.Injective b ∧ (∀ i, ((b i).val : ℤ) ∣ n₁) ∧
      (∀ i, ν.shared g i → a g i = b i)}
  let AllGood := {b : P.Labels (J + ell) //
    P.physical (J + ell) n₁ b ∧ ν.compatible a b}
  let e : AllGood ≃ (∀ g : P.Group, Good g) := {
    toFun := fun b g => ⟨b.1 g, ⟨(b.2.1 g).1, (b.2.1 g).2, b.2.2 g⟩⟩
    invFun := fun b => ⟨(fun g => (b g).1), by
      constructor
      · intro g
        exact ⟨(b g).2.1, (b g).2.2.1⟩
      · intro g i hi
        exact (b g).2.2.2 i hi⟩
    left_inv := by
      intro b
      apply Subtype.ext
      funext g
      rfl
    right_inv := by
      intro b
      funext g
      apply Subtype.ext
      rfl
  }
  have hcard : Fintype.card AllGood = ∏ g : P.Group, Fintype.card (Good g) := by
    rw [Fintype.card_congr e, Fintype.card_pi]
  calc
    Fintype.card AllGood = ∏ g : P.Group, Fintype.card (Good g) := hcard
    _ ≤ ∏ g : P.Group,
        (P.omegaGroup g n₁ - (J + ell) + (ell + m)) ^ (ell + m) := by
      apply Finset.prod_le_prod
      intro g hg
      exact group_target_list_count_le ν hell g a n₀ n₁ ha
lemma product_target_weight_bound_of_C {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (ν : Pattern P J F.ell m) (n : ℤ) (hV : ∀ g : P.Group, F.vMin ≤ P.V g)
    (C : ℝ)
    (hgroupBound : ∀ (z t : ℕ) (V : ℝ), t ≤ F.ell + m → F.vMin ≤ V →
      V ^ (-(t : ℤ)) * ((z + (F.ell + m) : ℕ) : ℝ) ^ (F.ell + m) *
        F.q ^ ((z : ℝ) / 2) ≤ C) :
    (∏ g : P.Group,
      (P.V g) ^ (-(ν.t g : ℤ)) *
        (((P.omegaGroup g n - (J + F.ell) + (F.ell + m) : ℕ) : ℝ) ^ (F.ell + m)) *
        F.q ^ (((P.omegaGroup g n - (J + F.ell) : ℕ) : ℝ) / 2)) ≤ C ^ P.count := by
  classical
  calc
    (∏ g : P.Group,
        (P.V g) ^ (-(ν.t g : ℤ)) *
          (((P.omegaGroup g n - (J + F.ell) + (F.ell + m) : ℕ) : ℝ) ^ (F.ell + m)) *
          F.q ^ (((P.omegaGroup g n - (J + F.ell) : ℕ) : ℝ) / 2)) ≤
        ∏ _g : P.Group, C := by
      apply Finset.prod_le_prod₀
      · intro g hg
        have hVpos : 0 < P.V g := lt_of_lt_of_le F.vMin_pos (hV g)
        exact mul_nonneg
          (mul_nonneg (zpow_pos hVpos _).le (pow_nonneg (Nat.cast_nonneg _) _))
          (Real.rpow_nonneg F.q_pos.le _)
      intro g hg
      have ht : ν.t g ≤ F.ell + m := by
        dsimp [Pattern.t]
        exact Nat.add_le_add_left (ν.bound g) F.ell
      simpa [Pattern.t] using hgroupBound
        (P.omegaGroup g n - (J + F.ell)) (ν.t g) (P.V g) ht (hV g)
    _ = C ^ P.count := by simp
lemma physical_target_mass_damping_count_le {F: FixedData} {P: PrimeGroups}
    {J m : ℕ} (A : Model F P J m) (ν : Pattern P J F.ell m) (n : ℤ)
    (b : P.Labels (J + F.ell)) (hb : P.physical (J + F.ell) n b)
    (hV : ∀ g : P.Group, F.vMin ≤ P.V g) (C : ℝ)
    (hgroupBound : ∀ (z t : ℕ) (V : ℝ), t ≤ F.ell + m → F.vMin ≤ V →
      V ^ (-(t : ℤ)) * ((z + (F.ell + m) : ℕ) : ℝ) ^ (F.ell + m) *
        F.q ^ ((z : ℝ) / 2) ≤ C) :
    ν.physicalTargetMass * A.damping n *
      (∏ g : P.Group,
        (((P.omegaGroup g n - (J + F.ell) + (F.ell + m) : ℕ) ^ (F.ell + m) : ℕ) : ℝ)) ≤
      C ^ P.count := by
  classical
  calc
    ν.physicalTargetMass * A.damping n *
        (∏ g : P.Group,
          (((P.omegaGroup g n - (J + F.ell) + (F.ell + m) : ℕ) ^ (F.ell + m) : ℕ) : ℝ))
      = ∏ g : P.Group,
          ((P.V g) ^ (-(ν.t g : ℤ)) *
            F.q ^ (((P.omegaGroup g n - (J + F.ell) : ℕ) : ℝ) / 2) *
            ((P.omegaGroup g n - (J + F.ell) + (F.ell + m) : ℕ) : ℝ) ^ (F.ell + m)) := by
          rw [Pattern.physicalTargetMass, damping_eq_group_product_of_physical A n b hb,
            ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro g hg
          simp [Nat.cast_pow, mul_left_comm, mul_comm]
    _ ≤ C ^ P.count := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        product_target_weight_bound_of_C ν n hV C hgroupBound
lemma sum_target_coefficient_norm_le {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (v : Fin A.patternCount) (u : P.Aux J)
    (n₀ n₁ : ℤ) (a : P.Labels (J + F.ell))
    (ha : P.physical (J + F.ell) n₀ a) :
    (∑ b : P.Labels (J + F.ell),
      if P.physical (J + F.ell) n₁ b ∧ (A.pattern v).compatible a b then
        ‖(A.pattern v).coefficient (P.restrictBig a) (P.restrictBig b)
          (fun g => u g.val)‖ else 0) ≤
      sSup (Set.range (fun z : A.BigLabels × A.BigLabels × P.BigAux J =>
          ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖)) * ∏ g : P.Group,
        (P.omegaGroup g n₁ - (J + F.ell) + (F.ell + m)) ^ (F.ell + m) := by
  classical
  let good : P.Labels (J + F.ell) → Prop := fun b =>
    P.physical (J + F.ell) n₁ b ∧ (A.pattern v).compatible a b
  let coeff : P.Labels (J + F.ell) → ℝ := fun b =>
    ‖(A.pattern v).coefficient (P.restrictBig a) (P.restrictBig b) (fun g => u g.val)‖
  let csup : ℝ := sSup (Set.range (fun z : A.BigLabels × A.BigLabels × P.BigAux J =>
    ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖))
  have hsupNonneg : 0 ≤ csup := by
    have hle := coefficient_norm_le_patternSup A v (P.restrictBig a) (P.restrictBig a)
      (fun g => u g.val)
    exact (norm_nonneg _).trans (by simpa [csup] using hle)
  have hsum : (∑ b : P.Labels (J + F.ell), if good b then coeff b else 0) ≤
      ∑ b : P.Labels (J + F.ell), if good b then csup else 0 := by
    apply Finset.sum_le_sum
    intro b hb
    by_cases hgood : good b
    · simp [hgood, coeff]
      exact coefficient_norm_le_patternSup A v (P.restrictBig a) (P.restrictBig b)
        (fun g => u g.val)
    · simp [hgood]
  have hconst : (∑ b : P.Labels (J + F.ell), if good b then csup else 0) =
      csup * Fintype.card {b : P.Labels (J + F.ell) // good b} := by
    rw [← Finset.sum_filter]
    simp [Fintype.card_subtype, mul_comm]
  have hcount := target_label_count_le (A.pattern v) F.ell_pos a n₀ n₁ ha
  calc
    (∑ b : P.Labels (J + F.ell), if good b then coeff b else 0) ≤
        csup * Fintype.card {b : P.Labels (J + F.ell) // good b} := by
          rw [← hconst]
          exact hsum
    _ ≤ csup *
        ∏ g : P.Group, (P.omegaGroup g n₁ - (J + F.ell) + (F.ell + m)) ^ (F.ell + m) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) hsupNonneg
lemma physicalRaw_norm_le_terms {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (x : ℝ) (hP : P.Admissible F x)
    (z z' : A.State) (hz : P.physical (J + F.ell) z.1 z.2) :
    ‖A.physicalRaw true z z'‖ ≤
      ∑ v : Fin A.patternCount, ∑ u : P.Aux J,
        if P.physical (J + F.ell) z'.1 z'.2 ∧
            (A.pattern v).compatible z.2 z'.2 ∧ (A.pattern v).ban z.2 z'.2 u ∧
            z'.1 = z.1 + A.k * ((A.pattern v).D z.2 u : ℤ) then
          ((A.pattern v).auxMass u * (A.pattern v).physicalTargetMass *
            A.damping z.1 * A.damping z'.1) *
            ‖(A.pattern v).coefficient (P.restrictBig z.2) (P.restrictBig z'.2)
              (fun g => u g.val)‖
        else 0 := by
  classical
  by_cases hz' : P.physical (J + F.ell) z'.1 z'.2
  · have hV : ∀ g : P.Group, 0 < P.V g := fun g => V_pos_of_admissible hP g
    rw [Model.physicalRaw, ite_eq_left ⟨hz, hz'⟩]
    calc
      ‖∑ v : Fin A.patternCount, ∑ u : P.Aux J,
          if (A.pattern v).compatible z.2 z'.2 ∧ (A.pattern v).ban z.2 z'.2 u ∧
              z'.1 = z.1 + A.k * ((A.pattern v).D z.2 u : ℤ) then
            ((A.pattern v).auxMass u * (A.pattern v).physicalTargetMass *
              A.damping z.1 * A.damping z'.1 : ℝ) *
              ((‖(A.pattern v).coefficient (P.restrictBig z.2) (P.restrictBig z'.2)
                  (fun g => u g.val) *
                imaginaryPower ((A.pattern v).D z.2 u) A.zeta‖ : ℝ) : ℂ)
          else 0‖ ≤
        ∑ v : Fin A.patternCount, ∑ u : P.Aux J,
          ‖if (A.pattern v).compatible z.2 z'.2 ∧ (A.pattern v).ban z.2 z'.2 u ∧
              z'.1 = z.1 + A.k * ((A.pattern v).D z.2 u : ℤ) then
            ((A.pattern v).auxMass u * (A.pattern v).physicalTargetMass *
              A.damping z.1 * A.damping z'.1 : ℝ) *
              ((‖(A.pattern v).coefficient (P.restrictBig z.2) (P.restrictBig z'.2)
                  (fun g => u g.val) *
                imaginaryPower ((A.pattern v).D z.2 u) A.zeta‖ : ℝ) : ℂ)
          else 0‖ := by
            calc
              _ ≤ ∑ v : Fin A.patternCount, ‖∑ u : P.Aux J,
                  if (A.pattern v).compatible z.2 z'.2 ∧ (A.pattern v).ban z.2 z'.2 u ∧
                      z'.1 = z.1 + A.k * ((A.pattern v).D z.2 u : ℤ) then
                    ((A.pattern v).auxMass u * (A.pattern v).physicalTargetMass *
                      A.damping z.1 * A.damping z'.1 : ℝ) *
                      ((‖(A.pattern v).coefficient (P.restrictBig z.2) (P.restrictBig z'.2)
                          (fun g => u g.val) *
                        imaginaryPower ((A.pattern v).D z.2 u) A.zeta‖ : ℝ) : ℂ)
                  else 0‖ := norm_sum_le _ _
              _ ≤ ∑ v : Fin A.patternCount, ∑ u : P.Aux J,
                  ‖if (A.pattern v).compatible z.2 z'.2 ∧ (A.pattern v).ban z.2 z'.2 u ∧
                      z'.1 = z.1 + A.k * ((A.pattern v).D z.2 u : ℤ) then
                    ((A.pattern v).auxMass u * (A.pattern v).physicalTargetMass *
                      A.damping z.1 * A.damping z'.1 : ℝ) *
                      ((‖(A.pattern v).coefficient (P.restrictBig z.2) (P.restrictBig z'.2)
                          (fun g => u g.val) *
                        imaginaryPower ((A.pattern v).D z.2 u) A.zeta‖ : ℝ) : ℂ)
                  else 0‖ := by
                apply Finset.sum_le_sum
                intro v hv
                exact norm_sum_le _ _
      _ = ∑ v : Fin A.patternCount, ∑ u : P.Aux J,
          if P.physical (J + F.ell) z'.1 z'.2 ∧
              (A.pattern v).compatible z.2 z'.2 ∧ (A.pattern v).ban z.2 z'.2 u ∧
              z'.1 = z.1 + A.k * ((A.pattern v).D z.2 u : ℤ) then
            ((A.pattern v).auxMass u * (A.pattern v).physicalTargetMass *
              A.damping z.1 * A.damping z'.1) *
              ‖(A.pattern v).coefficient (P.restrictBig z.2) (P.restrictBig z'.2)
                (fun g => u g.val)‖
          else 0 := by
        apply Finset.sum_congr rfl
        intro v hv
        apply Finset.sum_congr rfl
        intro u hu
        by_cases hcond : (A.pattern v).compatible z.2 z'.2 ∧
            (A.pattern v).ban z.2 z'.2 u ∧ z'.1 = z.1 +
              A.k * ((A.pattern v).D z.2 u : ℤ)
        · have htargetAtPos : P.physical (J + F.ell)
              (z.1 + A.k * ((A.pattern v).D z.2 u : ℤ)) z'.2 := by
            rw [← hcond.2.2]
            exact hz'
          have hweightAtPos : 0 < (A.pattern v).auxMass u *
              (A.pattern v).physicalTargetMass * A.damping z.1 *
              A.damping (z.1 + A.k * ((A.pattern v).D z.2 u : ℤ)) :=
            mul_pos (mul_pos (mul_pos (auxMass_pos_of_admissible (A.pattern v) u hP)
              (physicalTargetMass_pos_of_admissible (A.pattern v) hV))
              (damping_pos A z.1))
              (damping_pos A (z.1 + A.k * ((A.pattern v).D z.2 u : ℤ)))
          have hnorm :
              ‖((A.pattern v).auxMass u * (A.pattern v).physicalTargetMass *
                  A.damping z.1 * A.damping (z.1 + A.k *
                    ((A.pattern v).D z.2 u : ℤ)) : ℝ) *
                (‖(A.pattern v).coefficient (P.restrictBig z.2) (P.restrictBig z'.2)
                  (fun g => u g.val) * imaginaryPower ((A.pattern v).D z.2 u) A.zeta‖ : ℂ)‖ =
              (A.pattern v).auxMass u * (A.pattern v).physicalTargetMass *
                A.damping z.1 * A.damping (z.1 + A.k *
                  ((A.pattern v).D z.2 u : ℤ)) *
                ‖(A.pattern v).coefficient (P.restrictBig z.2) (P.restrictBig z'.2)
                  (fun g => u g.val)‖ := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos hweightAtPos, abs_of_nonneg (norm_nonneg _)]
            rw [norm_mul, norm_imaginaryPower, mul_one]
          simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            auxMass_pos_of_admissible (A.pattern v) u hP,
            physicalTargetMass_pos_of_admissible (A.pattern v) hV,
            damping_pos A z.1,
            damping_pos A (z.1 + A.k * ((A.pattern v).D z.2 u : ℤ)),
            norm_imaginaryPower, abs_of_nonneg (norm_nonneg _), hcond, htargetAtPos] using hnorm
        · simp [hz', hcond]
  · have hnot : ¬ (P.physical (J + F.ell) z.1 z.2 ∧
        P.physical (J + F.ell) z'.1 z'.2) := fun h => hz' h.2
    rw [Model.physicalRaw, ite_eq_right hnot]
    simp [hz']
lemma raw_transition_target_sum_le {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (x : ℝ) (hP : P.Admissible F x)
    (n : ℤ) (a : P.Labels (J + F.ell)) (ha : P.physical (J + F.ell) n a)
    (v : Fin A.patternCount) (u : P.Aux J) (C : ℝ) (hC : 0 < C)
    (hgroupBound : ∀ (z t : ℕ) (V : ℝ), t ≤ F.ell + m → F.vMin ≤ V →
      V ^ (-(t : ℤ)) * ((z + (F.ell + m) : ℕ) : ℝ) ^ (F.ell + m) *
        F.q ^ ((z : ℝ) / 2) ≤ C) :
    (∑ z' ∈ possiblePhysicalTargets A n,
      if P.physical (J + F.ell) z'.1 z'.2 ∧
          (A.pattern v).compatible a z'.2 ∧ (A.pattern v).ban a z'.2 u ∧
          z'.1 = n + A.k * ((A.pattern v).D a u : ℤ) then
        ((A.pattern v).auxMass u * (A.pattern v).physicalTargetMass *
          A.damping n * A.damping z'.1) *
          ‖(A.pattern v).coefficient (P.restrictBig a) (P.restrictBig z'.2)
            (fun g => u g.val)‖
      else 0) ≤
      (A.pattern v).auxMass u * A.damping n *
        sSup (Set.range (fun z : A.BigLabels × A.BigLabels × P.BigAux J =>
          ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖)) * C ^ P.count := by
  classical
  let ν := A.pattern v
  let n' := n + A.k * (ν.D a u : ℤ)
  let good : P.Labels (J + F.ell) → Prop := fun b =>
    P.physical (J + F.ell) n' b ∧ ν.compatible a b
  let coeff : P.Labels (J + F.ell) → ℝ := fun b =>
    ‖ν.coefficient (P.restrictBig a) (P.restrictBig b) (fun g => u g.val)‖
  let csup : ℝ := sSup (Set.range (fun z : A.BigLabels × A.BigLabels × P.BigAux J =>
    ‖ν.coefficient z.1 z.2.1 z.2.2‖))
  let f : A.State → ℝ := fun z' =>
    if P.physical (J + F.ell) z'.1 z'.2 ∧ ν.compatible a z'.2 ∧
        ν.ban a z'.2 u ∧ z'.1 = n' then
      (ν.auxMass u * ν.physicalTargetMass * A.damping n * A.damping z'.1) *
        ‖ν.coefficient (P.restrictBig a) (P.restrictBig z'.2) (fun g => u g.val)‖
    else 0
  have hlabels : ∀ b : P.Labels (J + F.ell), (n', b) ∈ possiblePhysicalTargets A n := by
    intro b
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_image.mpr
      exact ⟨(v, (a, u)), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_univ _
  have hzero : ∀ z' ∈ possiblePhysicalTargets A n, z'.1 ≠ n' → f z' = 0 := by
    intro z' hz' hpos
    simp [f, hpos]
  have hpositionSum :
      (∑ z' ∈ possiblePhysicalTargets A n, f z') =
        ∑ b : P.Labels (J + F.ell),
          if good b ∧ ν.ban a b u then
            (ν.auxMass u * ν.physicalTargetMass * A.damping n * A.damping n') * coeff b
          else 0 := by
    simpa [f, good, coeff, n', and_assoc] using
      finset_sum_supported_at_position (possiblePhysicalTargets A n) n' f hlabels hzero
  have hweight : 0 < ν.auxMass u * ν.physicalTargetMass * A.damping n * A.damping n' :=
    mul_pos (mul_pos (mul_pos (auxMass_pos_of_admissible ν u hP)
      (physicalTargetMass_pos_of_admissible ν (fun g => V_pos_of_admissible hP g)))
      (damping_pos A n)) (damping_pos A n')
  have hgoodSum : (∑ b : P.Labels (J + F.ell), if good b then coeff b else 0) ≤
      csup *
        ∏ g : P.Group, (P.omegaGroup g n' - (J + F.ell) + (F.ell + m)) ^ (F.ell + m) := by
    simpa [ν] using sum_target_coefficient_norm_le A v u n n' a ha
  have hbanDrop :
      (∑ b : P.Labels (J + F.ell),
        if good b ∧ ν.ban a b u then
          (ν.auxMass u * ν.physicalTargetMass * A.damping n * A.damping n') * coeff b
        else 0) ≤
        (ν.auxMass u * ν.physicalTargetMass * A.damping n * A.damping n') *
          ∑ b : P.Labels (J + F.ell), if good b then coeff b else 0 := by
    calc
      (∑ b : P.Labels (J + F.ell),
        if good b ∧ ν.ban a b u then
          (ν.auxMass u * ν.physicalTargetMass * A.damping n * A.damping n') * coeff b
        else 0) ≤
        ∑ b : P.Labels (J + F.ell),
          if good b then
            (ν.auxMass u * ν.physicalTargetMass * A.damping n * A.damping n') * coeff b
          else 0 := by
          apply Finset.sum_le_sum
          intro b hb
          by_cases hg : good b
          · by_cases hban : ν.ban a b u <;> simp [hg, hban]; positivity
          · simp [hg]
      _ = (ν.auxMass u * ν.physicalTargetMass * A.damping n * A.damping n') *
            ∑ b : P.Labels (J + F.ell), if good b then coeff b else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b hb
          by_cases hg : good b <;> simp [hg]
  have hcoefNonneg : 0 ≤ csup := by
    have hle := coefficient_norm_le_patternSup A v (P.restrictBig a) (P.restrictBig a)
      (fun g => u g.val)
    exact (norm_nonneg _).trans (by simpa [ν, csup] using hle)
  have hgoodSum' : (∑ b : P.Labels (J + F.ell), if good b then coeff b else 0) ≤
      csup * (∏ g : P.Group,
        (((P.omegaGroup g n' - (J + F.ell) + (F.ell + m) : ℕ) ^ (F.ell + m) : ℕ) : ℝ)) := by
    simpa only [Nat.cast_prod, Nat.cast_pow] using hgoodSum
  have hsourceWeightNonneg : 0 ≤ ν.auxMass u * A.damping n :=
    mul_nonneg (auxMass_pos_of_admissible ν u hP).le (damping_pos A n).le
  have htailNonneg : 0 ≤ ν.physicalTargetMass * A.damping n' :=
    mul_nonneg (physicalTargetMass_pos_of_admissible ν
      (fun g => V_pos_of_admissible hP g)).le (damping_pos A n').le
  change (∑ z' ∈ possiblePhysicalTargets A n, f z') ≤
    (ν.auxMass u * A.damping n) * csup * C ^ P.count
  by_cases hGood : Nonempty {b : P.Labels (J + F.ell) // good b}
  · let b₀ : {b : P.Labels (J + F.ell) // good b} := Classical.choice hGood
    have hweightCount := physical_target_mass_damping_count_le A ν n' b₀.1 b₀.2.1
      (V_lower_of_admissible hP) C hgroupBound
    calc
      (∑ z' ∈ possiblePhysicalTargets A n, f z') ≤
          (ν.auxMass u * ν.physicalTargetMass * A.damping n * A.damping n') *
            ∑ b : P.Labels (J + F.ell), if good b then coeff b else 0 := by
        rw [hpositionSum]
        exact hbanDrop
      _ = (ν.auxMass u * A.damping n) *
          (ν.physicalTargetMass * A.damping n' *
            ∑ b : P.Labels (J + F.ell), if good b then coeff b else 0) := by ring
      _ ≤ (ν.auxMass u * A.damping n) *
          (ν.physicalTargetMass * A.damping n' *
            (csup * ∏ g : P.Group,
              (((P.omegaGroup g n' - (J + F.ell) + (F.ell + m) : ℕ) ^ (F.ell + m) : ℕ) : ℝ))) := by
        apply mul_le_mul_of_nonneg_left
        · exact mul_le_mul_of_nonneg_left hgoodSum' htailNonneg
        · exact hsourceWeightNonneg
      _ = (ν.auxMass u * A.damping n) *
          csup * (ν.physicalTargetMass * A.damping n' *
              ∏ g : P.Group,
                (((P.omegaGroup g n' - (J + F.ell) + (F.ell + m) : ℕ) ^ (F.ell + m) : ℕ) : ℝ)) := by ring
      _ ≤ (ν.auxMass u * A.damping n * csup) * C ^ P.count :=
        mul_le_mul_of_nonneg_left hweightCount (mul_nonneg hsourceWeightNonneg hcoefNonneg)
      _ = (ν.auxMass u * A.damping n) *
          csup * C ^ P.count := by ring
  · have hcoeffZero : (∑ b : P.Labels (J + F.ell), if good b then coeff b else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      by_cases hg : good b
      · exact (hGood ⟨b, hg⟩).elim
      · simp [hg]
    have hsumZero : (∑ z' ∈ possiblePhysicalTargets A n, f z') ≤ 0 := by
      calc
        _ = ∑ b : P.Labels (J + F.ell),
            if good b ∧ ν.ban a b u then
              (ν.auxMass u * ν.physicalTargetMass * A.damping n * A.damping n') * coeff b
            else 0 := hpositionSum
        _ ≤ 0 := by simpa [hcoeffZero] using hbanDrop
    have hright : 0 ≤ (ν.auxMass u * A.damping n) *
        csup * C ^ P.count := by
      exact mul_nonneg (mul_nonneg hsourceWeightNonneg hcoefNonneg)
        (pow_nonneg hC.le _)
    exact hsumZero.trans hright
lemma physicalRaw_row_sum_bound {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (x : ℝ) (hP : P.Admissible F x)
    (n : ℤ) (a : P.Labels (J + F.ell))
    (ha : P.physical (J + F.ell) n a) (C : ℝ) (hC : 0 < C)
    (hgroupBound : ∀ (z t : ℕ) (V : ℝ), t ≤ F.ell + m → F.vMin ≤ V →
      V ^ (-(t : ℤ)) * ((z + (F.ell + m) : ℕ) : ℝ) ^ (F.ell + m) *
        F.q ^ ((z : ℝ) / 2) ≤ C) :
    (∑ z' ∈ possiblePhysicalTargets A n, ‖A.physicalRaw true (n, a) z'‖) ≤
      A.patternMass * C ^ P.count := by
  classical
  have hV : ∀ g : P.Group, 0 < P.V g := fun g => V_pos_of_admissible hP g
  have hVne : ∀ g : P.Group, P.V g ≠ 0 := fun g => (hV g).ne'
  have hAux (v : Fin A.patternCount) :
      (∑ u : P.Aux J, (A.pattern v).auxMass u) = 1 := by
    simpa [Pattern.auxMass] using sum_auxiliary_mass_eq_one P J hVne
  let supv : Fin A.patternCount → ℝ := fun v =>
    sSup (Set.range (fun z : A.BigLabels × A.BigLabels × P.BigAux J =>
      ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖))
  have hsourceDamp : A.damping n ≤ 1 := damping_le_one_of_physical A n a ha
  have hsourceDampNonneg : 0 ≤ A.damping n := (damping_pos A n).le
  have hpatternSups : (∑ v : Fin A.patternCount, supv v) = A.patternMass := rfl
  have hpatternNonneg : 0 ≤ A.patternMass := patternMass_nonneg A
  have hCpow : 0 ≤ C ^ P.count := pow_nonneg hC.le _
  have hrawBound :
      (∑ z' ∈ possiblePhysicalTargets A n, ‖A.physicalRaw true (n, a) z'‖) ≤
        ∑ v : Fin A.patternCount, ∑ u : P.Aux J,
          (A.pattern v).auxMass u * A.damping n * supv v * C ^ P.count := by
    calc
      (∑ z' ∈ possiblePhysicalTargets A n, ‖A.physicalRaw true (n, a) z'‖) ≤
          ∑ z' ∈ possiblePhysicalTargets A n, ∑ v : Fin A.patternCount, ∑ u : P.Aux J,
            if P.physical (J + F.ell) z'.1 z'.2 ∧
                (A.pattern v).compatible a z'.2 ∧ (A.pattern v).ban a z'.2 u ∧
                z'.1 = n + A.k * ((A.pattern v).D a u : ℤ) then
              ((A.pattern v).auxMass u * (A.pattern v).physicalTargetMass *
                A.damping n * A.damping z'.1) *
                ‖(A.pattern v).coefficient (P.restrictBig a) (P.restrictBig z'.2)
                  (fun g => u g.val)‖
            else 0 := by
        apply Finset.sum_le_sum
        intro z' hz'
        exact physicalRaw_norm_le_terms A x hP (n, a) z' ha
      _ = ∑ v : Fin A.patternCount, ∑ u : P.Aux J,
          ∑ z' ∈ possiblePhysicalTargets A n,
            if P.physical (J + F.ell) z'.1 z'.2 ∧
                (A.pattern v).compatible a z'.2 ∧ (A.pattern v).ban a z'.2 u ∧
                z'.1 = n + A.k * ((A.pattern v).D a u : ℤ) then
              ((A.pattern v).auxMass u * (A.pattern v).physicalTargetMass *
                A.damping n * A.damping z'.1) *
                ‖(A.pattern v).coefficient (P.restrictBig a) (P.restrictBig z'.2)
                  (fun g => u g.val)‖
            else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v hv
        rw [Finset.sum_comm]
      _ ≤ ∑ v : Fin A.patternCount, ∑ u : P.Aux J,
          (A.pattern v).auxMass u * A.damping n *
            sSup (Set.range (fun z : A.BigLabels × A.BigLabels × P.BigAux J =>
              ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖)) * C ^ P.count := by
        apply Finset.sum_le_sum
        intro v hv
        apply Finset.sum_le_sum
        intro u hu
        simpa [supv] using raw_transition_target_sum_le A x hP n a ha v u C hC hgroupBound
  calc
    (∑ z' ∈ possiblePhysicalTargets A n, ‖A.physicalRaw true (n, a) z'‖) ≤
        ∑ v : Fin A.patternCount, ∑ u : P.Aux J,
          (A.pattern v).auxMass u * A.damping n * supv v * C ^ P.count := hrawBound
    _ = A.damping n * C ^ P.count * A.patternMass := by
      calc
        _ = ∑ v : Fin A.patternCount, (A.damping n * C ^ P.count * supv v) := by
          apply Finset.sum_congr rfl
          intro v hv
          calc
            (∑ u : P.Aux J,
                (A.pattern v).auxMass u * A.damping n * supv v * C ^ P.count) =
                (A.damping n * C ^ P.count * supv v) *
                  ∑ u : P.Aux J, (A.pattern v).auxMass u := by
              calc
                _ = ∑ u : P.Aux J, (A.damping n * C ^ P.count * supv v) *
                    (A.pattern v).auxMass u := by
                  apply Finset.sum_congr rfl
                  intro u hu
                  ring
                _ = _ := by rw [Finset.mul_sum]
            _ = A.damping n * C ^ P.count * supv v := by
              rw [hAux v]
              ring
        _ = A.damping n * C ^ P.count * (∑ v : Fin A.patternCount, supv v) := by
          rw [← Finset.mul_sum]
        _ = A.damping n * C ^ P.count * A.patternMass := by rw [hpatternSups]
    _ ≤ A.patternMass * C ^ P.count := by
      calc
        A.damping n * C ^ P.count * A.patternMass ≤ 1 * C ^ P.count * A.patternMass := by
          gcongr
        _ = A.patternMass * C ^ P.count := by ring
lemma physicalRaw_row_sum_perm_bound {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (x : ℝ) (hP : P.Admissible F x)
    (n : ℤ) (a : P.Labels (J + F.ell)) (ha : P.physical (J + F.ell) n a)
    (π : P.Permutations (J + F.ell)) (τ : P.Permutations (J + F.ell))
    (C : ℝ) (hC : 0 < C)
    (hgroupBound : ∀ (z t : ℕ) (V : ℝ), t ≤ F.ell + m → F.vMin ≤ V →
      V ^ (-(t : ℤ)) * ((z + (F.ell + m) : ℕ) : ℝ) ^ (F.ell + m) *
        F.q ^ ((z : ℝ) / 2) ≤ C) :
    (∑ z' ∈ possiblePhysicalTargets A n,
      ‖A.physicalRaw true (n, P.act π a) (z'.1, P.act τ z'.2)‖) ≤
      A.patternMass * C ^ P.count := by
  rw [sum_possibleTargets_act A n τ (fun z' => ‖A.physicalRaw true (n, P.act π a) z'‖)]
  exact physicalRaw_row_sum_bound A x hP n (P.act π a)
    (physical_act π n a ha) C hC hgroupBound
def swapPatternCoefficient {P: PrimeGroups} {J ell m: ℕ}
    (ν : Pattern P J ell m) : Pattern P J ell m where
  changed := ν.changed
  small := ν.small
  bound := ν.bound
  coefficient := fun a b u => ν.coefficient b a u
  coefficient_aux_ext := by
    intro a b u v huv
    exact ν.coefficient_aux_ext b a u v huv
def reversePhysicalModel {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) : Model F P J m where
  patternCount := A.patternCount
  pattern := fun v => swapPatternCoefficient (A.pattern v)
  k := -A.k
  zeta := A.zeta
lemma pattern_D_eq_of_compatible {P: PrimeGroups} {J ell m: ℕ}
    (ν : Pattern P J ell m) (a b : P.Labels (J + ell)) (u : P.Aux J)
    (hab : ν.compatible a b) : ν.D a u = ν.D b u := by
  classical
  simp only [Pattern.D]
  apply Finset.prod_congr rfl
  intro g hg
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hchanged : i ∈ ν.changed g
  · simp [hchanged]
  · have hshared : ν.shared g (ν.slot i) := ⟨i, rfl, hchanged⟩
    simp [hchanged, hab g (ν.slot i) hshared]
lemma reversePhysicalModel_patternMass {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) : (reversePhysicalModel A).patternMass = A.patternMass := by
  classical
  unfold Model.patternMass reversePhysicalModel
  apply Finset.sum_congr rfl
  intro v hv
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨(z.2.1, z.1, z.2.2), ?_⟩
    rfl
  · rintro ⟨z, rfl⟩
    refine ⟨(z.2.1, z.1, z.2.2), ?_⟩
    rfl
lemma physicalRaw_reverse_eq {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (n n' : ℤ) (a b : A.Labels) :
    A.physicalRaw true (n', b) (n, a) =
      (reversePhysicalModel A).physicalRaw true (n, a) (n', b) := by
  classical
  unfold reversePhysicalModel
  by_cases hsrc : P.physical (J + F.ell) n' b
  · by_cases htgt : P.physical (J + F.ell) n a
    · unfold Model.physicalRaw
      rw [ite_eq_left ⟨hsrc, htgt⟩, ite_eq_left ⟨htgt, hsrc⟩]
      simp only [ite_true]
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro u hu
      let ν := A.pattern v
      let νrev := swapPatternCoefficient ν
      have hcompatible : ν.compatible b a ↔ νrev.compatible a b := by
        constructor
        · intro h g i hi
          exact (h g i hi).symm
        · intro h g i hi
          exact (h g i hi).symm
      have hban : ν.ban b a u ↔ νrev.ban a b u := by
        simp [νrev, swapPatternCoefficient, Pattern.ban, and_comm]
      have hDrev : νrev.D a u = ν.D a u := rfl
      have hpos (hD : ν.D b u = ν.D a u) :
          (n = n' + A.k * (ν.D b u : ℤ)) ↔
            (n' = n + (-A.k) * (νrev.D a u : ℤ)) := by
        rw [hDrev]
        constructor
        · intro h
          rw [← hD]
          nlinarith [h]
        · intro h
          rw [hD]
          nlinarith [h]
      have hcond (hD : ν.D b u = ν.D a u) :
          (ν.compatible b a ∧ ν.ban b a u ∧ n = n' + A.k * (ν.D b u : ℤ)) ↔
            (νrev.compatible a b ∧ νrev.ban a b u ∧
              n' = n + (-A.k) * (νrev.D a u : ℤ)) := by
        constructor
        · rintro ⟨hc, hb, hp⟩
          exact ⟨hcompatible.mp hc, hban.mp hb, (hpos hD).mp hp⟩
        · rintro ⟨hc, hb, hp⟩
          exact ⟨hcompatible.mpr hc, hban.mpr hb, (hpos hD).mpr hp⟩
      by_cases hL : ν.compatible b a ∧ ν.ban b a u ∧
          n = n' + A.k * (ν.D b u : ℤ)
      · have hD := pattern_D_eq_of_compatible ν b a u hL.1
        have hR := (hcond hD).mp hL
        have hterm :
            ((ν.auxMass u * ν.physicalTargetMass * A.damping n' * A.damping n : ℝ) *
              (‖ν.coefficient (P.restrictBig b) (P.restrictBig a) (fun g => u g.val) *
                imaginaryPower (ν.D b u) A.zeta‖ : ℂ)) =
            ((νrev.auxMass u * νrev.physicalTargetMass *
                (reversePhysicalModel A).damping n * (reversePhysicalModel A).damping n' : ℝ) *
              (‖νrev.coefficient (P.restrictBig a) (P.restrictBig b) (fun g => u g.val) *
                imaginaryPower (νrev.D a u) A.zeta‖ : ℂ)) := by
          change
            ((ν.auxMass u * ν.physicalTargetMass * A.damping n' * A.damping n : ℝ) *
              (‖ν.coefficient (P.restrictBig b) (P.restrictBig a) (fun g => u g.val) *
                imaginaryPower (ν.D b u) A.zeta‖ : ℂ)) =
            ((ν.auxMass u * ν.physicalTargetMass * A.damping n * A.damping n' : ℝ) *
              (‖ν.coefficient (P.restrictBig b) (P.restrictBig a) (fun g => u g.val) *
                imaginaryPower (ν.D a u) A.zeta‖ : ℂ))
          rw [hD]
          ring_nf
        rw [ite_eq_left hL, ite_eq_left hR]
        exact hterm
      · have hR : ¬(νrev.compatible a b ∧ νrev.ban a b u ∧
            n' = n + (-A.k) * (νrev.D a u : ℤ)) := by
          intro hr
          have hc : ν.compatible b a := hcompatible.mpr hr.1
          have hD := pattern_D_eq_of_compatible ν b a u hc
          exact hL ((hcond hD).mpr hr)
        rw [ite_eq_right hL, ite_eq_right hR]
    · simp [Model.physicalRaw, htgt]
  · simp [Model.physicalRaw, hsrc]
lemma physicalKernel_reverse_eq {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (n n' : ℤ) (a b : A.Labels) :
    A.physicalKernel true (n', b) (n, a) =
      (reversePhysicalModel A).physicalKernel true (n, a) (n', b) := by
  classical
  unfold Model.physicalKernel
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro π hπ
  apply Finset.sum_congr rfl
  intro τ hτ
  exact physicalRaw_reverse_eq A n n' (P.act π a) (P.act τ b)
lemma physicalKernel_row_bound_of_C {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (x : ℝ) (hP : P.Admissible F x)
    (n : ℤ) (a : P.Labels (J + F.ell)) (ha : P.physical (J + F.ell) n a)
    (C : ℝ) (hC : 0 < C)
    (hgroupBound : ∀ (z t : ℕ) (V : ℝ), t ≤ F.ell + m → F.vMin ≤ V →
      V ^ (-(t : ℤ)) * ((z + (F.ell + m) : ℕ) : ℝ) ^ (F.ell + m) *
        F.q ^ ((z : ℝ) / 2) ≤ C) :
    (∑' z' : A.State, (A.physicalKernel true (n, a) z').re) ≤
      A.patternMass * C ^ P.count := by
  classical
  let Perm := P.Permutations (J + F.ell)
  let Idx := Perm × Perm
  let c : ℂ := ((Fintype.card Perm : ℂ) ^ 2)⁻¹
  let K : Idx → A.State → ℂ := fun q z' =>
    A.physicalRaw true (n, P.act q.1 a) (z'.1, P.act q.2 z'.2)
  have hkEq (z' : A.State) :
      A.physicalKernel true (n, a) z' = c * ∑ q : Idx, K q z' := by
    simp only [Model.physicalKernel]
    dsimp [c, K, Idx, Perm]
    rw [← Fintype.sum_prod_type
      (fun q : P.Permutations (J + F.ell) × P.Permutations (J + F.ell) =>
        A.physicalRaw true (n, P.act q.1 a) (z'.1, P.act q.2 z'.2))]
  have hKzero : ∀ q z', z' ∉ possiblePhysicalTargets A n → K q z' = 0 := by
    intro q z' hz'
    rcases q with ⟨π, τ⟩
    have hpos : z'.1 ∉ possiblePhysicalPositions A n := by
      intro hmem
      exact hz' (Finset.mem_product.mpr ⟨hmem, Finset.mem_univ _⟩)
    have hact : (z'.1, P.act τ z'.2) ∉ possiblePhysicalTargets A n := by
      intro hmem
      exact hpos (Finset.mem_product.mp hmem).1
    exact physicalRaw_zero_outside_targets A n (P.act π a)
      (z'.1, P.act τ z'.2) hact
  have hnormTsum : (∑' z' : A.State, ‖A.physicalKernel true (n, a) z'‖) ≤
      ‖c‖ * ∑ q : Idx, ∑ z' ∈ possiblePhysicalTargets A n, ‖K q z'‖ := by
    calc
      (∑' z' : A.State, ‖A.physicalKernel true (n, a) z'‖) =
          ∑' z' : A.State, ‖c * ∑ q : Idx, K q z'‖ := by
        apply tsum_congr
        intro z'
        rw [hkEq z']
      _ ≤ ‖c‖ * ∑ q : Idx, ∑ z' ∈ possiblePhysicalTargets A n, ‖K q z'‖ :=
        tsum_norm_finite_average (possiblePhysicalTargets A n) c K hKzero
  have hrows : (∑ q : Idx, ∑ z' ∈ possiblePhysicalTargets A n, ‖K q z'‖) ≤
      (Fintype.card Idx : ℝ) * (A.patternMass * C ^ P.count) := by
    calc
      (∑ q : Idx, ∑ z' ∈ possiblePhysicalTargets A n, ‖K q z'‖) ≤
          ∑ _q : Idx, (A.patternMass * C ^ P.count) := by
        apply Finset.sum_le_sum
        intro q hq
        rcases q with ⟨π, τ⟩
        exact physicalRaw_row_sum_perm_bound A x hP n a ha π τ C hC hgroupBound
      _ = (Fintype.card Idx : ℝ) * (A.patternMass * C ^ P.count) := by simp
  have hpermNonempty : Nonempty Perm := ⟨fun _ => Equiv.refl _⟩
  have hpermPos : 0 < (Fintype.card Perm : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr hpermNonempty)
  have hcancel : ‖c‖ * (Fintype.card Idx : ℝ) = 1 := by
    dsimp [c, Idx, Perm]
    rw [norm_inv, norm_pow, Complex.norm_natCast, Fintype.card_prod, Nat.cast_mul]
    field_simp
  have hnormBound : (∑' z' : A.State, ‖A.physicalKernel true (n, a) z'‖) ≤
      A.patternMass * C ^ P.count := by
    calc
      (∑' z' : A.State, ‖A.physicalKernel true (n, a) z'‖) ≤
          ‖c‖ * ∑ q : Idx, ∑ z' ∈ possiblePhysicalTargets A n, ‖K q z'‖ := hnormTsum
      _ ≤ ‖c‖ * ((Fintype.card Idx : ℝ) * (A.patternMass * C ^ P.count)) :=
        mul_le_mul_of_nonneg_left hrows (norm_nonneg _)
      _ = A.patternMass * C ^ P.count := by
        calc
          _ = (‖c‖ * (Fintype.card Idx : ℝ)) * (A.patternMass * C ^ P.count) := by ring
          _ = _ := by rw [hcancel]; ring
  have hsumRe : (∑' z' : A.State, (A.physicalKernel true (n, a) z').re) =
      ∑ z' ∈ possiblePhysicalTargets A n, (A.physicalKernel true (n, a) z').re :=
    tsum_eq_sum (fun z' hz' => by simp [physicalKernel_zero_outside_targets A n a z' hz'])
  have hsumNorm : (∑' z' : A.State, ‖A.physicalKernel true (n, a) z'‖) =
      ∑ z' ∈ possiblePhysicalTargets A n, ‖A.physicalKernel true (n, a) z'‖ :=
    tsum_eq_sum (fun z' hz' => by simp [physicalKernel_zero_outside_targets A n a z' hz'])
  calc
    (∑' z' : A.State, (A.physicalKernel true (n, a) z').re) =
        ∑ z' ∈ possiblePhysicalTargets A n, (A.physicalKernel true (n, a) z').re := hsumRe
    _ ≤ ∑ z' ∈ possiblePhysicalTargets A n, ‖A.physicalKernel true (n, a) z'‖ := by
      apply Finset.sum_le_sum
      intro z' hz'
      exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
    _ = ∑' z' : A.State, ‖A.physicalKernel true (n, a) z'‖ := hsumNorm.symm
    _ ≤ A.patternMass * C ^ P.count := hnormBound
lemma physicalKernel_column_bound_of_C {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (x : ℝ) (hP : P.Admissible F x)
    (n : ℤ) (a : P.Labels (J + F.ell)) (ha : P.physical (J + F.ell) n a)
    (C : ℝ) (hC : 0 < C)
    (hgroupBound : ∀ (z t : ℕ) (V : ℝ), t ≤ F.ell + m → F.vMin ≤ V →
      V ^ (-(t : ℤ)) * ((z + (F.ell + m) : ℕ) : ℝ) ^ (F.ell + m) *
        F.q ^ ((z : ℝ) / 2) ≤ C) :
    (∑' z' : A.State, (A.physicalKernel true z' (n, a)).re) ≤
      A.patternMass * C ^ P.count := by
  calc
    (∑' z' : A.State, (A.physicalKernel true z' (n, a)).re) =
        ∑' z' : A.State,
          ((reversePhysicalModel A).physicalKernel true (n, a) z').re := by
      apply tsum_congr
      intro z'
      rcases z' with ⟨n', b⟩
      exact congrArg Complex.re (physicalKernel_reverse_eq A n n' a b)
    _ ≤ (reversePhysicalModel A).patternMass * C ^ P.count :=
      physicalKernel_row_bound_of_C (reversePhysicalModel A) x hP n a ha C hC hgroupBound
    _ = A.patternMass * C ^ P.count := by rw [reversePhysicalModel_patternMass]
lemma primeGroupCount_le_of_admissible {F: FixedData} {P: PrimeGroups} {x: ℝ}
    (hP : P.Admissible F x) : (P.count : ℝ) ≤ 2 * F.C₀ * T x := by
  classical
  rcases hP with ⟨_, hsmall, _, hbig, _, _⟩
  have hpartition : P.smallGroups.card + P.bigGroups.card = P.count := by
    simpa [PrimeGroups.smallGroups, PrimeGroups.bigGroups] using
      (Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (fun g : P.Group => P.big g = false))
  have hcount : (P.count : ℝ) =
      (P.smallGroups.card : ℝ) + (P.bigGroups.card : ℝ) := by
    exact_mod_cast hpartition.symm
  rw [hcount]
  linarith
lemma constant_group_power_le_log_power {F: FixedData} {P: PrimeGroups} {x: ℝ}
    (hP : P.Admissible F x) (hL : 1 ≤ L x) (C : ℝ) (hC : 0 < C) :
    C ^ P.count ≤ (L x) ^ (2 * F.C₀ * Real.log (max 1 C)) := by
  let Cbar : ℝ := max 1 C
  have hCbarOne : 1 ≤ Cbar := le_max_left _ _
  have hCbarPos : 0 < Cbar := lt_of_lt_of_le zero_lt_one hCbarOne
  have hlogNonneg : 0 ≤ Real.log Cbar := Real.log_nonneg hCbarOne
  have hcount := primeGroupCount_le_of_admissible hP
  have hCpow : C ^ P.count ≤ Cbar ^ P.count :=
    pow_le_pow_left₀ hC.le (le_max_right _ _) _
  have hpowExp : Cbar ^ P.count = Real.exp (Real.log Cbar * (P.count : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hCbarPos]
  have hexpBound : Real.log Cbar * (P.count : ℝ) ≤
      (2 * F.C₀ * Real.log Cbar) * T x := by
    calc
      Real.log Cbar * (P.count : ℝ) ≤
          Real.log Cbar * (2 * F.C₀ * T x) :=
        mul_le_mul_of_nonneg_left hcount hlogNonneg
      _ = (2 * F.C₀ * Real.log Cbar) * T x := by ring
  calc
    C ^ P.count ≤ Cbar ^ P.count := hCpow
    _ = Real.exp (Real.log Cbar * (P.count : ℝ)) := hpowExp
    _ ≤ Real.exp ((2 * F.C₀ * Real.log Cbar) * T x) := Real.exp_le_exp.mpr hexpBound
    _ = (L x) ^ (2 * F.C₀ * Real.log Cbar) := by
      rw [Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hL)]
      congr 1
      simp [T]
      ring
theorem physical_schur_proof (F: FixedData) (m: ℕ) (C₁: ℝ) :
    ∃ Cabs : ℝ, ∀ J : ℕ, ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ (P : PrimeGroups),
      P.Admissible F x → ∀ A : Model F P J m, A.patternMass ≤ (L x) ^ C₁ →
      (∀ z : A.State, ∑' z', (A.physicalKernel true z z').re ≤ (L x) ^ Cabs) ∧
      (∀ z : A.State, ∑' z', (A.physicalKernel true z' z).re ≤ (L x) ^ Cabs) := by
  classical
  obtain ⟨C, hC, hgroupBound⟩ := damped_polynomial_factor_bound F.q F.vMin
    F.q_pos F.q_lt F.vMin_pos (F.ell + m)
  let Cbar : ℝ := max 1 C
  let E : ℝ := 2 * F.C₀ * Real.log Cbar
  let C₁bar : ℝ := max C₁ 0
  let Cabs : ℝ := C₁bar + E + 1
  let x₀ : ℝ := Real.exp (Real.exp 1)
  refine ⟨Cabs, ?_⟩
  intro J
  refine ⟨x₀, ?_⟩
  intro x hx P hP A hmass
  have hlog : Real.exp 1 ≤ L x := by
    dsimp [x₀] at hx
    have hlog' := Real.log_le_log (Real.exp_pos (Real.exp 1)) hx
    simpa [L] using hlog'
  have hL : 1 ≤ L x := by
    have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
    exact h1.trans hlog
  have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one hL
  have hCbar1 : 1 ≤ Cbar := le_max_left _ _
  have hCbarC : C ≤ Cbar := le_max_right _ _
  have hCbarPos : 0 < Cbar := lt_of_lt_of_le zero_lt_one hCbar1
  have hlogCbar : 0 ≤ Real.log Cbar := Real.log_nonneg hCbar1
  have hgroupPow : C ^ P.count ≤ (L x) ^ E := by
    dsimp [Cbar, E]
    exact constant_group_power_le_log_power hP hL C hC
  have hC₁pow : (L x) ^ C₁ ≤ (L x) ^ C₁bar :=
    Real.rpow_le_rpow_of_exponent_le hL (le_max_left C₁ 0)
  have hmassPow : A.patternMass ≤ (L x) ^ C₁bar := hmass.trans hC₁pow
  have hbound : A.patternMass * C ^ P.count ≤ (L x) ^ Cabs := by
    have hmassNonneg : 0 ≤ A.patternMass := patternMass_nonneg A
    have hLpowNonneg (t : ℝ) : 0 ≤ (L x) ^ t := Real.rpow_nonneg hLpos.le t
    have hExp : C₁bar + E ≤ Cabs := by
      dsimp [Cabs]
      linarith
    calc
      A.patternMass * C ^ P.count ≤ (L x) ^ C₁bar * (L x) ^ E :=
        mul_le_mul hmassPow hgroupPow (pow_nonneg hC.le _) (hLpowNonneg C₁bar)
      _ = (L x) ^ (C₁bar + E) := (Real.rpow_add hLpos C₁bar E).symm
      _ ≤ (L x) ^ Cabs := Real.rpow_le_rpow_of_exponent_le hL hExp
  have hrow (z : A.State) :
      ∑' z', (A.physicalKernel true z z').re ≤ (L x) ^ Cabs := by
    by_cases hz : P.physical (J + F.ell) z.1 z.2
    · exact (physicalKernel_row_bound_of_C A x hP z.1 z.2 hz C hC hgroupBound).trans hbound
    · have hnot (π : P.Permutations (J + F.ell)) :
          ¬ P.physical (J + F.ell) z.1 (P.act π z.2) := by
        intro hact
        exact hz ((physical_act_iff π z.1 z.2).mp hact)
      have hzero (z' : A.State) : A.physicalKernel true z z' = 0 := by
        simp [Model.physicalKernel, Model.physicalRaw, hnot]
      simp [hzero]
      exact Real.rpow_nonneg hLpos.le _
  have hcol (z : A.State) :
      ∑' z', (A.physicalKernel true z' z).re ≤ (L x) ^ Cabs := by
    by_cases hz : P.physical (J + F.ell) z.1 z.2
    · exact (physicalKernel_column_bound_of_C A x hP z.1 z.2 hz C hC hgroupBound).trans hbound
    · have hnot (τ : P.Permutations (J + F.ell)) :
          ¬ P.physical (J + F.ell) z.1 (P.act τ z.2) := by
        intro hact
        exact hz ((physical_act_iff τ z.1 z.2).mp hact)
      have hzero (z' : A.State) : A.physicalKernel true z' z = 0 := by
        simp [Model.physicalKernel, Model.physicalRaw, hnot]
      simp [hzero]
      exact Real.rpow_nonneg hLpos.le _
  exact ⟨hrow, hcol⟩
example : Erdos821.Blueprint.Graph.physical_schur_statement :=
  @Erdos821.P3Core.physical_schur_proof
end Erdos821.P3Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Packet
open Erdos821.Blueprint.Graph
def absolutePhysicalRawReal {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (z z' : A.State) : ℝ :=
  if P.physical (J + F.ell) z.1 z.2 ∧ P.physical (J + F.ell) z'.1 z'.2 then
    ∑ v, ∑ u : P.Aux J,
      if (A.pattern v).compatible z.2 z'.2 ∧
          (A.pattern v).ban z.2 z'.2 u ∧
          z'.1 = z.1 + A.k * ((A.pattern v).D z.2 u : ℤ) then
        ((A.pattern v).auxMass u * (A.pattern v).physicalTargetMass *
          A.damping z.1 * A.damping z'.1) *
          ‖(A.pattern v).coefficient (P.restrictBig z.2) (P.restrictBig z'.2)
            (fun g => u g.val) *
            imaginaryPower ((A.pattern v).D z.2 u) A.zeta‖
      else 0
  else 0
lemma physicalRaw_true_eq_ofReal_absolutePhysicalRawReal
    {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (z z' : A.State) :
    A.physicalRaw true z z' = (absolutePhysicalRawReal A z z' : ℂ) := by
  classical
  by_cases hphys : P.physical (J + F.ell) z.1 z.2 ∧
      P.physical (J + F.ell) z'.1 z'.2
  · simp only [absolutePhysicalRawReal, Model.physicalRaw, ite_eq_left hphys, ite_true]
    simp only [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro v hv
    apply Finset.sum_congr rfl
    intro u hu
    by_cases hcond : (A.pattern v).compatible z.2 z'.2 ∧
        (A.pattern v).ban z.2 z'.2 u ∧
        z'.1 = z.1 + A.k * ((A.pattern v).D z.2 u : ℤ)
    · simp [hcond, Complex.ofReal_mul]
    · simp [hcond]
  · simp [absolutePhysicalRawReal, Model.physicalRaw, hphys]
lemma absolutePhysicalRawReal_nonneg
    {F : FixedData} {P : PrimeGroups} {J m : ℕ} {x : ℝ}
    (A : Model F P J m) (z z' : A.State) (hP : P.Admissible F x) :
    0 ≤ absolutePhysicalRawReal A z z' := by
  classical
  unfold absolutePhysicalRawReal
  split_ifs with hphys
  · apply Finset.sum_nonneg
    intro v hv
    apply Finset.sum_nonneg
    intro u hu
    split_ifs with hcond
    · have haux : 0 < (A.pattern v).auxMass u :=
        Erdos821.P3Core.auxMass_pos_of_admissible (A.pattern v) u hP
      have hV : ∀ g : P.Group, 0 < P.V g :=
        fun g => Erdos821.P3Core.V_pos_of_admissible hP g
      have htarget : 0 < (A.pattern v).physicalTargetMass :=
        Erdos821.P3Core.physicalTargetMass_pos_of_admissible (A.pattern v) hV
      have hd₁ : 0 < A.damping z.1 := Erdos821.P3Core.damping_pos A z.1
      have hd₂ : 0 < A.damping z'.1 := Erdos821.P3Core.damping_pos A z'.1
      positivity
    · exact le_of_eq rfl
  · exact le_of_eq rfl
def absolutePhysicalKernelReal {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (z z' : A.State) : ℝ :=
  ((Fintype.card (P.Permutations (J + F.ell)) : ℝ) ^ 2)⁻¹ *
    ∑ π : P.Permutations (J + F.ell), ∑ τ : P.Permutations (J + F.ell),
      absolutePhysicalRawReal A (z.1, P.act π z.2) (z'.1, P.act τ z'.2)
lemma physicalKernel_true_eq_ofReal_absolutePhysicalKernelReal
    {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (z z' : A.State) :
    A.physicalKernel true z z' = (absolutePhysicalKernelReal A z z' : ℂ) := by
  classical
  simp [absolutePhysicalKernelReal, Model.physicalKernel,
    physicalRaw_true_eq_ofReal_absolutePhysicalRawReal,
    Complex.ofReal_sum, Complex.ofReal_mul]
lemma absolutePhysicalKernelReal_nonneg
    {F : FixedData} {P : PrimeGroups} {J m : ℕ} {x : ℝ}
    (A : Model F P J m) (z z' : A.State) (hP : P.Admissible F x) :
    0 ≤ absolutePhysicalKernelReal A z z' := by
  classical
  unfold absolutePhysicalKernelReal
  apply mul_nonneg
  · exact inv_nonneg.mpr (sq_nonneg _)
  · apply Finset.sum_nonneg
    intro π hπ
    apply Finset.sum_nonneg
    intro τ hτ
    exact absolutePhysicalRawReal_nonneg A _ _ hP
lemma physicalKernel_true_norm_eq_re
    {F : FixedData} {P : PrimeGroups} {J m : ℕ} {x : ℝ}
    (A : Model F P J m) (z z' : A.State) (hP : P.Admissible F x) :
    ‖A.physicalKernel true z z'‖ = (A.physicalKernel true z z').re := by
  rw [physicalKernel_true_eq_ofReal_absolutePhysicalKernelReal]
  simp [absolutePhysicalKernelReal_nonneg A z z' hP]
lemma pattern_D_le_sup_pow {P: PrimeGroups} {J ell m: ℕ}
    (ν : Pattern P J ell m) (a : P.Labels (J + ell)) (u : P.Aux J) :
    ν.D a u ≤ P.allPrimes.sup id ^ (J * P.count) := by
  classical
  let S := P.allPrimes.sup id
  have hval (g : P.Group) (i : Fin J) :
      (if i ∈ ν.changed g then (u g i).val else (a g (ν.slot i)).val) ≤ S := by
    split_ifs with hi
    · change (u g i).val ≤ P.allPrimes.sup id
      exact Finset.le_sup (s := P.allPrimes) (f := id) (b := (u g i).val)
        (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, (u g i).property⟩)
    · change (a g (ν.slot i)).val ≤ P.allPrimes.sup id
      exact Finset.le_sup (s := P.allPrimes) (f := id) (b := (a g (ν.slot i)).val)
        (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, (a g (ν.slot i)).property⟩)
  calc
    ν.D a u = ∏ z ∈ (Finset.univ : Finset P.Group).product (Finset.univ : Finset (Fin J)),
        (if z.2 ∈ ν.changed z.1 then (u z.1 z.2).val else (a z.1 (ν.slot z.2)).val) := by
      simpa [Pattern.D] using
        (Finset.prod_product' (Finset.univ : Finset P.Group) (Finset.univ : Finset (Fin J))
          (fun g i => if i ∈ ν.changed g then (u g i).val else (a g (ν.slot i)).val)).symm
    _ ≤ S ^ ((Finset.univ : Finset P.Group).product (Finset.univ : Finset (Fin J))).card :=
      Finset.prod_le_pow_card _ _ S (by
        intro z hz
        exact hval z.1 z.2)
    _ = S ^ (J * P.count) := by simp [S, mul_comm]
lemma possiblePhysicalTargets_subset_neighbors {F: FixedData} {P: PrimeGroups}
    {J m : ℕ} (A : Model F P J m) (n : ℤ) :
    Erdos821.P3Core.possiblePhysicalTargets A n ⊆ A.neighbors n := by
  classical
  intro z hz
  change z ∈ Erdos821.P3Core.possiblePhysicalPositions A n ×ˢ Finset.univ at hz
  rcases Finset.mem_product.mp hz with ⟨hzpos, _⟩
  rcases Finset.mem_image.mp hzpos with ⟨w, hw, htime⟩
  rcases w with ⟨v, a, u⟩
  change n + A.k * ((A.pattern v).D a u : ℤ) = z.1 at htime
  have hD := pattern_D_le_sup_pow (A.pattern v) a u
  have hn : Int.natAbs (A.k * ((A.pattern v).D a u : ℤ)) ≤
      A.k.natAbs * (P.allPrimes.sup id) ^ (J * P.count) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ hD
  have hcast : (Int.natAbs (A.k * ((A.pattern v).D a u : ℤ)) : ℤ) ≤
      (A.stepBound : ℤ) := by
    exact_mod_cast hn
  have habs : |A.k * ((A.pattern v).D a u : ℤ)| ≤ (A.stepBound : ℤ) := by
    simpa only [Int.natCast_natAbs] using hcast
  have hdisp := abs_le.mp habs
  have hmem : n + A.k * ((A.pattern v).D a u : ℤ) ∈
      Finset.Icc (n - A.stepBound) (n + A.stepBound) := by
    simp only [Finset.mem_Icc]
    omega
  have hmem' : z.1 ∈ Finset.Icc (n - A.stepBound) (n + A.stepBound) := by
    simpa [htime] using hmem
  simp [Model.neighbors, hmem']
lemma possiblePhysicalTargets_reverse_subset_neighbors {F: FixedData} {P: PrimeGroups}
    {J m : ℕ} (A : Model F P J m) (n : ℤ) :
    Erdos821.P3Core.possiblePhysicalTargets (Erdos821.P3Core.reversePhysicalModel A) n ⊆
      A.neighbors n := by
  intro z hz
  have hz' := possiblePhysicalTargets_subset_neighbors
    (Erdos821.P3Core.reversePhysicalModel A) n hz
  simpa [Model.neighbors, Model.stepBound, Erdos821.P3Core.reversePhysicalModel] using hz'
lemma physicalKernel_true_row_neighbor_norm_eq_tsum_re
    {F : FixedData} {P : PrimeGroups} {J m : ℕ} {x : ℝ}
    (A : Model F P J m) (z : A.State) (hP : P.Admissible F x) :
    (∑ z' ∈ A.neighbors z.1, ‖A.physicalKernel true z z'‖) =
      ∑' z', (A.physicalKernel true z z').re := by
  classical
  let S := Erdos821.P3Core.possiblePhysicalTargets A z.1
  have hsubset : S ⊆ A.neighbors z.1 := possiblePhysicalTargets_subset_neighbors A z.1
  have hsum : (∑ z' ∈ A.neighbors z.1, ‖A.physicalKernel true z z'‖) =
      ∑ z' ∈ S, ‖A.physicalKernel true z z'‖ := by
    exact (Finset.sum_subset hsubset (by
      intro z' hz' hzS
      simp [Erdos821.P3Core.physicalKernel_zero_outside_targets A z.1 z.2 z' hzS])).symm
  have htsum : (∑' z', (A.physicalKernel true z z').re) =
      ∑ z' ∈ S, (A.physicalKernel true z z').re := by
    apply tsum_eq_sum
    intro z' hz'
    simp [Erdos821.P3Core.physicalKernel_zero_outside_targets A z.1 z.2 z' hz']
  calc
    (∑ z' ∈ A.neighbors z.1, ‖A.physicalKernel true z z'‖) =
        ∑ z' ∈ S, ‖A.physicalKernel true z z'‖ := hsum
    _ = ∑ z' ∈ S, (A.physicalKernel true z z').re := by
      apply Finset.sum_congr rfl
      intro z' hz'
      exact physicalKernel_true_norm_eq_re A z z' hP
    _ = ∑' z', (A.physicalKernel true z z').re := htsum.symm
lemma physicalKernel_true_column_neighbor_norm_eq_tsum_re
    {F : FixedData} {P : PrimeGroups} {J m : ℕ} {x : ℝ}
    (A : Model F P J m) (z : A.State) (hP : P.Admissible F x) :
    (∑ z' ∈ A.neighbors z.1, ‖A.physicalKernel true z' z‖) =
      ∑' z', (A.physicalKernel true z' z).re := by
  classical
  let R := Erdos821.P3Core.reversePhysicalModel A
  let S := Erdos821.P3Core.possiblePhysicalTargets R z.1
  have hsubset : S ⊆ A.neighbors z.1 := by
    exact possiblePhysicalTargets_reverse_subset_neighbors A z.1
  have hzero (z' : A.State) (hz' : z' ∉ S) : A.physicalKernel true z' z = 0 := by
    rw [Erdos821.P3Core.physicalKernel_reverse_eq A z.1 z'.1 z.2 z'.2]
    exact Erdos821.P3Core.physicalKernel_zero_outside_targets R z.1 z.2 z' hz'
  have hsum : (∑ z' ∈ A.neighbors z.1, ‖A.physicalKernel true z' z‖) =
      ∑ z' ∈ S, ‖A.physicalKernel true z' z‖ := by
    exact (Finset.sum_subset hsubset (by
      intro z' hz' hzS
      simp [hzero z' hzS])).symm
  have htsum : (∑' z', (A.physicalKernel true z' z).re) =
      ∑ z' ∈ S, (A.physicalKernel true z' z).re := by
    apply tsum_eq_sum
    intro z' hz'
    simp [hzero z' hz']
  calc
    (∑ z' ∈ A.neighbors z.1, ‖A.physicalKernel true z' z‖) =
        ∑ z' ∈ S, ‖A.physicalKernel true z' z‖ := hsum
    _ = ∑ z' ∈ S, (A.physicalKernel true z' z).re := by
      apply Finset.sum_congr rfl
      intro z' hz'
      exact physicalKernel_true_norm_eq_re A z' z hP
    _ = ∑' z', (A.physicalKernel true z' z).re := htsum.symm
theorem AbsolutePhysicalPacketTask_proof :
    Erdos821.S2Core.AbsolutePhysicalPacketTask := by
  change Erdos821.Blueprint.Graph.AbsolutePhysicalBounds
  intro F m C₁
  obtain ⟨Cabs, hSchur⟩ := Erdos821.P3Core.physical_schur_proof F m C₁
  refine ⟨Cabs, ?_⟩
  intro J
  obtain ⟨x₀, hx₀⟩ := hSchur J
  filter_upwards [Filter.eventually_ge_atTop x₀] with x hge
  intro P A hP hmass
  obtain ⟨hrow, hcol⟩ := hx₀ x hge P hP A hmass
  constructor
  · intro z
    rw [physicalKernel_true_row_neighbor_norm_eq_tsum_re A z hP]
    exact hrow z
  · intro z
    rw [physicalKernel_true_column_neighbor_norm_eq_tsum_re A z hP]
    exact hcol z
example : Erdos821.S2Core.AbsolutePhysicalPacketTask :=
  AbsolutePhysicalPacketTask_proof
end Erdos821.S2Packet
end
end

section
noncomputable section
namespace Erdos821.Blueprint.Graph
theorem memory_parameters_exist_proof: Erdos821.Blueprint.Graph.memory_parameters_exist_statement := by
  intro F
  let a : ℝ := Real.sqrt F.q
  have ha0 : 0 < a := Real.sqrt_pos.mpr F.q_pos
  have ha1 : a < 1 := by
    have h := Real.sqrt_lt_sqrt F.q_pos.le F.q_lt
    simpa only [Real.sqrt_one] using h
  let b : ℝ := (1 + a) / 2
  have hb0 : 0 < b := by dsimp only [b]; linarith
  have hba : a < b := by dsimp only [b]; linarith
  have hb1 : b < 1 := by dsimp only [b]; linarith
  let rho : ℝ := Real.sqrt b
  have hrho0 : 0 < rho := Real.sqrt_pos.mpr hb0
  have hrho1 : rho < 1 := by
    have h := Real.sqrt_lt_sqrt hb0.le hb1
    simpa only [Real.sqrt_one] using h
  have hrhosq : rho ^ (2 : ℕ) = b := Real.sq_sqrt hb0.le
  let delta : ℝ := 1 - a / b
  have hd0 : 0 < delta := sub_pos.mpr ((div_lt_one hb0).mpr hba)
  let M : ℝ := max 1 F.vMax
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 F.vMax)
  let v : ℝ := 2 + 2 * M / (rho * delta)
  have ht0 : 0 < 2 * M / (rho * delta) :=
    div_pos (mul_pos two_pos hM0) (mul_pos hrho0 hd0)
  have hv1 : 1 < v := by dsimp only [v]; linarith
  have hv0 : 0 < v := lt_trans zero_lt_one hv1
  have hcross : delta * (rho * v) = 2 * M + 2 * (rho * delta) := by
    dsimp only [v]
    field_simp [ne_of_gt hrho0, ne_of_gt hd0]; ring
  have hfrac : 2 * M / (rho * v) < delta := by
    apply (div_lt_iff₀ (mul_pos hrho0 hv0)).mpr
    rw [hcross]
    nlinarith [mul_pos hrho0 hd0]
  have hqa : F.q ≤ a := by
    have ha2 : a ^ (2 : ℕ) = F.q := Real.sq_sqrt F.q_pos.le
    have hp := mul_nonneg ha0.le (sub_nonneg.mpr ha1.le)
    nlinarith
  refine ⟨{
    rho := rho
    v := v
    rho_pos := hrho0
    rho_lt := hrho1
    rho_q := by rw [hrhosq]; exact hba
    v_gt := hv1
    damping := ?_
  }⟩
  intro q' hq'
  have hq0 : 0 ≤ q' := by
    rcases hq' with rfl | rfl
    · exact F.q_pos.le
    · exact ha0.le
  have hq'a : q' ≤ a := by
    rcases hq' with rfl | rfl
    · exact hqa
    · exact le_rfl
  have hnum : 2 * M * (1 - q') ≤ 2 * M := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (sub_le_self 1 hq0) (mul_nonneg (by norm_num) hM0.le)
  rw [hrhosq]
  calc
    q' / b + 2 * M * (1 - q') / (rho * v) ≤ a / b + 2 * M / (rho * v) := add_le_add (div_le_div_of_nonneg_right hq'a hb0.le)
        (div_le_div_of_nonneg_right hnum (mul_pos hrho0 hv0).le)
    _ < a / b + delta := by linarith
    _ = 1 := by dsimp only [delta]; ring
example : Erdos821.Blueprint.Graph.memory_parameters_exist_statement := @memory_parameters_exist_proof
end Erdos821.Blueprint.Graph
end
end

section
noncomputable section
open Filter
open Erdos821.Blueprint.Graph hiding absoluteMemoryEdgeKernel absoluteMemoryGhostKernel
  absoluteScaledMemoryGhostKernel deleteMemoryIndices ghostBirthCount ghostChoiceValid
  ghostChoiceWeight ghostReversalFactor memoryEntry memoryGhostKernel residueExpression
  zeroBirthBatch zeroMemoryIndices
namespace Erdos821.S2Ltrans
private theorem rpow_nat_power (x a: ℝ) (hx: 0 ≤ x) (n: ℕ) :
    (x ^ a) ^ n = x ^ (a * (n : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
theorem LocalTransferenceAssemblyTask_proof :
    Erdos821.S2Core.LocalTransferenceAssemblyTask := by
  intro inputs F E hE
  obtain ⟨r⟩ := Erdos821.Blueprint.Graph.memory_parameters_exist_proof F
  have hEplus : 0 < E + 1 := by linarith
  obtain ⟨Eid, hEid, hFull⟩ := inputs.fullMemory F r (E + 1) hEplus
  refine ⟨Eid, hEid, ?_⟩
  intro m C₁
  obtain ⟨J₀, hJ₀⟩ := hFull m C₁
  refine ⟨J₀, ?_⟩
  intro J hJJ C₂ γ hγ
  obtain ⟨xMem, hMem⟩ := hJ₀ J hJJ C₂
  obtain ⟨Cv, hCv, xGhost, hGhost⟩ := inputs.ghostParameters F r
  obtain ⟨Ca, hCa⟩ := inputs.absoluteEdge F r m C₁
  obtain ⟨xEdge, hEdge⟩ := hCa J
  obtain ⟨xNondiv, hNondiv⟩ := inputs.nondiv F C₂
  obtain ⟨xBoundary, hBoundary⟩ := inputs.emptyBoundary F J
  let Cpath : ℝ := Cv + max Ca 0 + 1
  let Acrt : ℝ := 2 * Cpath + E + 4
  have hCpath : 0 ≤ Cpath := by dsimp [Cpath]; positivity
  have hAcrt : 0 < Acrt := by dsimp [Acrt]; linarith
  obtain ⟨xCRT, hCRT⟩ := inputs.crt F J Acrt γ hAcrt hγ
  have hLlarge : ∀ᶠ x : ℝ in atTop, 2 ≤ L x :=
    Real.tendsto_log_atTop.eventually_ge_atTop 2
  obtain ⟨xLog, hLog⟩ := Filter.eventually_atTop.1 hLlarge
  have hAllLarge : ∀ᶠ x : ℝ in atTop,
      xMem ≤ x ∧ xGhost ≤ x ∧ xEdge ≤ x ∧ xNondiv ≤ x ∧ xBoundary ≤ x ∧
        xCRT ≤ x ∧ xLog ≤ x := by
    filter_upwards [eventually_ge_atTop xMem, eventually_ge_atTop xGhost,
      eventually_ge_atTop xEdge, eventually_ge_atTop xNondiv,
      eventually_ge_atTop xBoundary, eventually_ge_atTop xCRT,
      eventually_ge_atTop xLog] with x hMemX hGhostX hEdgeX hNondivX hBoundaryX hCRTX hLogX
    exact ⟨hMemX, hGhostX, hEdgeX, hNondivX, hBoundaryX, hCRTX, hLogX⟩
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 hAllLarge
  refine ⟨x₀, ?_⟩
  intro x hx P hP A hPattern hk hkBound hIdeal X hXlo hXhi
  rcases hx₀ x hx with ⟨hxMem, hxGhost, hxEdge, hxNondiv, hxBoundary, hxCRT, hxLog⟩
  have hL2 : 2 ≤ L x := hLog x hxLog
  have hLpos : 0 < L x := lt_of_lt_of_le (by norm_num) hL2
  have hLone : 1 ≤ L x := by linarith
  let n : ℕ := N x
  have hRpos : 0 < R x := by
    unfold R
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hLpos _)
  have hn : 0 < n := by
    dsimp [n, N]
    omega
  have hnReal : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hMemAt := hMem x hxMem P hP A hPattern hk hkBound hIdeal
  rcases hGhost x hxGhost P hP with ⟨hV, hBaseline, hTilted, hGhostScale⟩
  have hNotDiv : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      ¬ (p.val : ℤ) ∣ A.k :=
    hNondiv x hxNondiv P hP A.k hk hkBound
  have hVne : ∀ g, P.V g ≠ 0 := fun g => (hV g).1.ne'
  have hBaselineNe : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      baselinePrime F n p.val ≠ 0 := fun g p => (hBaseline g p).ne'
  have hBaselineNonneg : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      0 ≤ baselinePrime F n p.val := fun g p => (hBaseline g p).le
  have hIdentity : ∀ theta : ℝ,
      Erdos821.S2Core.residueExpression A n theta =
        (bigBaseline F P n : ℂ) * Erdos821.S2Core.distinctMemoryExpression A n r.rho theta := by
    intro theta
    exact Erdos821.S2Core.memory_identity_of_tasks inputs.structureProofs
      inputs.ghostWeights inputs.markWeights inputs.spanSum inputs.residues A n hn
      hNotDiv hVne hBaselineNe r.rho theta r.rho_pos.ne'
  have hClosed :
      ‖Erdos821.S2Core.closedResidueExpression A n‖ ≤ (L x) ^ (-(E + 1) * (n : ℝ)) :=
    Erdos821.S2Core.closedResidueExpression_norm_le_memory_bound A n r.rho
      ((L x) ^ (-(E + 1) * (n : ℝ))) hIdentity hBaselineNonneg (by simpa [n] using hMemAt)
  obtain ⟨hVbound, hBase, hTiltedBound, hCGscale⟩ :=
    hGhost x hxGhost P hP
  let CG : ℝ := (Real.exp (4 * max 1 F.vMax * r.v / r.rho)) ^ P.bigGroups.card
  let CE : ℝ := (L x) ^ Ca
  have hCGnn : 0 ≤ CG := by dsimp [CG]; positivity
  have hCEnn : 0 ≤ CE := by dsimp [CE]; positivity
  have hCEpos : 0 < CE := by dsimp [CE]; exact Real.rpow_pos_of_pos hLpos _
  have hCGscale : CG ≤ (L x) ^ Cv := by dsimp [CG]; exact hCGscale
  have hCEscale : CE ≤ (L x) ^ max Ca 0 := by
    dsimp [CE]
    exact Real.rpow_le_rpow_of_exponent_le hLone (le_max_left Ca 0)
  have hGRows : ∀ (i : Fin (n + 1)) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => Erdos821.S2Core.absoluteScaledMemoryGhostKernel F J n r.rho 2 i s t *
        P.memoryWeight r.v t) ∧
      (∑' t, Erdos821.S2Core.absoluteScaledMemoryGhostKernel F J n r.rho 2 i s t *
        P.memoryWeight r.v t) ≤ CG * P.memoryWeight r.v s := by
    intro i s
    have hrows := Erdos821.S2Core.GhostRowsTask_proof F P J n r hVbound hBase
      hTiltedBound 2 (Or.inr rfl) i s
    exact ⟨hrows.1, hrows.2.1⟩
  have hEdgeWB : ∀ (i : Fin n), WeightedBounds (P.memoryMass F J n) (P.memoryWeight r.v)
      (fun s t => (Erdos821.S2Core.absoluteMemoryEdgeKernel A n r.rho 0 i .all s t : ℂ)) CE := by
    intro i
    simpa [n, CE] using hEdge x hxEdge P hP A hPattern 0 i
  have hERows : ∀ (i : Fin n) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => Erdos821.S2Core.absoluteMemoryEdgeKernel A n r.rho 0 i .all s t *
        P.memoryWeight r.v t) ∧
      (∑' t, Erdos821.S2Core.absoluteMemoryEdgeKernel A n r.rho 0 i .all s t *
        P.memoryWeight r.v t) ≤ CE * P.memoryWeight r.v s := by
    intro i s
    have hrow := ((hEdgeWB i).1 s)
    simpa only [Erdos821.P3Edge.norm_cast_absolute] using hrow
  have hBoundaryMass : Erdos821.S2Core.initialMemoryBoundaryMass A n ≤ 2 :=
    hBoundary x hxBoundary P hP m A
  have hAbsRoot : Erdos821.S2Core.closedAbsoluteResidueExpression A n ≤
      CG ^ (n + 1) * CE ^ n * Erdos821.S2Core.initialMemoryBoundaryMass A n :=
    inputs.absoluteRoot inputs.structureProofs inputs.ghostWeights inputs.markWeights
      inputs.spanSum inputs.residues F P J m n A hn hNotDiv hVne hBaseline
      r.rho r.v CG CE r.rho_pos.ne' (by linarith [r.v_gt]) hCGnn hCEnn hGRows hERows
  have hMassNonneg : 0 ≤ Erdos821.S2Core.initialMemoryBoundaryMass A n := by
    unfold Erdos821.S2Core.initialMemoryBoundaryMass
    positivity
  have hCaPos : 0 ≤ max Ca 0 := le_max_right _ _
  have hLpow : (2 : ℝ) ≤ (L x) ^ ((n + 1 : ℕ) : ℝ) := by
    have hExp : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
    calc
      2 ≤ L x := hL2
      _ = (L x) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (L x) ^ ((n + 1 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hLone hExp
  have hCostBound : CG ^ (n + 1) * CE ^ n * Erdos821.S2Core.initialMemoryBoundaryMass A n ≤
      (L x) ^ (Cpath * ((n + 1 : ℕ) : ℝ)) := by
    have hCGpow : CG ^ (n + 1) ≤ ((L x) ^ Cv) ^ (n + 1) :=
      pow_le_pow_left₀ hCGnn hCGscale _
    have hCEpow : CE ^ n ≤ ((L x) ^ max Ca 0) ^ n :=
      pow_le_pow_left₀ hCEnn hCEscale _
    have hfac : 0 ≤ ((L x) ^ Cv) ^ (n + 1) * ((L x) ^ max Ca 0) ^ n := by
      positivity
    calc
      _ ≤ ((L x) ^ Cv) ^ (n + 1) * CE ^ n *
          Erdos821.S2Core.initialMemoryBoundaryMass A n := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCGpow (pow_nonneg hCEnn _)) hMassNonneg
      _ ≤ ((L x) ^ Cv) ^ (n + 1) * ((L x) ^ max Ca 0) ^ n *
          Erdos821.S2Core.initialMemoryBoundaryMass A n := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hCEpow (pow_nonneg (Real.rpow_nonneg hLpos.le _) _))
          hMassNonneg
      _ ≤ ((L x) ^ Cv) ^ (n + 1) * ((L x) ^ max Ca 0) ^ n *
          (L x) ^ ((n + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (hBoundaryMass.trans hLpow) hfac
      _ = (L x) ^ (Cv * ((n + 1 : ℕ) : ℝ)) *
          (L x) ^ (max Ca 0 * (n : ℝ)) * (L x) ^ ((n + 1 : ℕ) : ℝ) := by
        rw [rpow_nat_power (L x) Cv hLpos.le (n + 1),
          rpow_nat_power (L x) (max Ca 0) hLpos.le n]
      _ = (L x) ^ (Cv * ((n + 1 : ℕ) : ℝ) + max Ca 0 * (n : ℝ) +
          ((n + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      _ ≤ (L x) ^ (Cpath * ((n + 1 : ℕ) : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le hLone
        have hnle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_succ n
        dsimp [Cpath]
        push_cast
        nlinarith [mul_nonneg hCaPos (Nat.cast_nonneg n)]
  have hAbsBound : Erdos821.S2Core.closedAbsoluteResidueExpression A n ≤
      (L x) ^ (Cpath * ((n + 1 : ℕ) : ℝ)) := hAbsRoot.trans hCostBound
  let epsilon : ℝ := Real.exp (-Acrt * (n : ℝ) * T x)
  have hEpsilonNonneg : 0 ≤ epsilon := by dsimp [epsilon]; positivity
  have hEpsilonEq : epsilon = (L x) ^ (-Acrt * (n : ℝ)) := by
    rw [Real.rpow_def_of_pos hLpos]
    dsimp [epsilon, Acrt, T, L]
    congr 1
    ring
  have hError : epsilon * (L x) ^ (Cpath * ((n + 1 : ℕ) : ℝ)) ≤
      (L x) ^ (-(E + 1) * (n : ℝ)) := by
    calc
      _ = (L x) ^ (-Acrt * (n : ℝ)) *
          (L x) ^ (Cpath * ((n + 1 : ℕ) : ℝ)) := by rw [hEpsilonEq]
      _ = (L x) ^ (-Acrt * (n : ℝ) + Cpath * ((n + 1 : ℕ) : ℝ)) :=
        (Real.rpow_add hLpos _ _).symm
      _ ≤ (L x) ^ (-(E + 1) * (n : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le hLone
        have hnplus : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
          push_cast
          linarith [hnReal]
        calc
          -Acrt * (n : ℝ) + Cpath * ((n + 1 : ℕ) : ℝ)
              ≤ -Acrt * (n : ℝ) + Cpath * (2 * (n : ℝ)) := by
                  have hCterm := mul_le_mul_of_nonneg_left hnplus hCpath
                  linarith
          _ = (-Acrt + 2 * Cpath) * (n : ℝ) := by ring
          _ ≤ -(E + 1) * (n : ℝ) := by
            have hcoef : -Acrt + 2 * Cpath ≤ -(E + 1) := by
              dsimp [Acrt]
              linarith
            exact mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg n)
  have hreplacement : ∀ Q : Erdos821.S2Core.ResiduePath A (2 * R x), Q.Valid →
      |((dyad X).card : ℝ)⁻¹ * ∑ z ∈ dyad X,
          P.pathFactor (2 * R x) (visitQ F.q (2 * R x)) Q.offset Q.active z -
        P.residueExpectation (2 * R x) (visitQ F.q (2 * R x)) Q.offset Q.active| ≤
      epsilon * P.residueExpectation (2 * R x) (visitQ F.q (2 * R x)) Q.offset Q.active := by
    intro Q hQ
    have hActive : ∀ i, Q.active i ⊆ P.allPrimes ∧
        (Q.active i).card ≤ (J + F.ell) * P.count :=
      fun i => ⟨Q.active_subset i, Q.active_card_le i⟩
    exact hCRT x hxCRT P hP Q.offset Q.active hActive X hXlo hXhi
  have hMoment := Erdos821.S2Core.averagedMoment_le_of_bounds inputs.physicalPaths
    A (R x) hRpos X epsilon
    ((L x) ^ (-(E + 1) * (n : ℝ)))
    ((L x) ^ (Cpath * ((n + 1 : ℕ) : ℝ))) hEpsilonNonneg hreplacement
    (by simpa [n, N] using hClosed) (by simpa [n, N] using hAbsBound)
  have hTwoScale : 2 * (L x) ^ (-(E + 1) * (n : ℝ)) ≤
      (L x) ^ (-E * (n : ℝ)) := by
    calc
      2 * (L x) ^ (-(E + 1) * (n : ℝ)) ≤
          (L x) ^ (n : ℝ) * (L x) ^ (-(E + 1) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (by
            have : (2 : ℝ) ≤ (L x) ^ (n : ℝ) := by
              calc
                2 ≤ L x := hL2
                _ = (L x) ^ (1 : ℝ) := (Real.rpow_one _).symm
                _ ≤ (L x) ^ (n : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hLone hnReal
            exact this)
          (Real.rpow_nonneg hLpos.le _)
      _ = (L x) ^ (-(E + 1) * (n : ℝ) + (n : ℝ)) := by
        rw [← Real.rpow_add hLpos]
        congr 1
        ring
      _ = (L x) ^ (-E * (n : ℝ)) := by
        congr 1
        ring
  have hMomentFinal : A.averagedMoment (R x) X ≤ (L x) ^ (-E * (n : ℝ)) := by
    calc
      A.averagedMoment (R x) X ≤ (L x) ^ (-(E + 1) * (n : ℝ)) +
          epsilon * (L x) ^ (Cpath * ((n + 1 : ℕ) : ℝ)) := hMoment
      _ ≤ 2 * (L x) ^ (-(E + 1) * (n : ℝ)) := by
        have := hError
        linarith
      _ ≤ (L x) ^ (-E * (n : ℝ)) := hTwoScale
  have hdec : (52 : ℝ) / 100 = (0.52 : ℝ) := by norm_num
  simpa [Model.averageMoment, Model.averagedMoment, R, N, dyad, hdec,
    div_eq_mul_inv, mul_comm, n] using hMomentFinal
example : Erdos821.S2Core.LocalTransferenceAssemblyTask :=
  LocalTransferenceAssemblyTask_proof
end Erdos821.S2Ltrans
end
end

section
namespace Erdos821.P3Final
open Erdos821.S2Core
open Erdos821.Blueprint.Graph
theorem remaining_of_rare
    (hrare : ∀ (F : FixedData) (r : MemoryParameters F), MemoryRareTask F r) :
    RemainingP3Proofs where
  boundary := Erdos821.S2Empty.EmptyBoundaryMassTask_proof
  rare := hrare
  high := Erdos821.S2Core.HighRankMemoryTask_proof
  fullNorm := Erdos821.S2Full.FullMemoryNormTask_proof
  reconstruction := Erdos821.S2Hist.HistoryReconstructionTask_proof
  residues := Erdos821.S2Resid.residueFactorizationTask_proof
  physicalPaths := Erdos821.S2Core.PhysicalPathExpansionTask_proof
  absoluteRoot := Erdos821.S2Root.AbsoluteClosedRootTask_proof
  crt := @Erdos821.P3Core.uniform_residue_replacement_proof
end Erdos821.P3Final
end

section
namespace Erdos408.OneSided
open Finset
theorem sum_Icc_inv_le (Y: ℕ): ∑ k ∈ Icc 1 Y, (k: ℝ)⁻¹ ≤ 1 + Real.log Y := by
  have h := harmonic_le_one_add_log Y
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  exact h
theorem sum_inv_prod_le (Y: ℕ) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin 3 => Icc 1 Y), ((∏ i, t i : ℕ) : ℝ)⁻¹ ≤
      (1 + Real.log Y) ^ 3 := by
  have h : ∑ t ∈ Fintype.piFinset (fun _ : Fin 3 => Icc 1 Y), ((∏ i, t i : ℕ) : ℝ)⁻¹ =
      (∑ k ∈ Icc 1 Y, (k : ℝ)⁻¹) ^ 3 := by
    rw [← Fin.prod_const, prod_univ_sum]
    simp [Nat.cast_prod, prod_inv_distrib]
  rw [h]
  exact pow_le_pow_left₀ (sum_nonneg fun k _ => by positivity) (sum_Icc_inv_le Y) 3
theorem card_divisors_sq_le (n: ℕ): n.divisors.card ^ 2 ≤ (Nat.finMulAntidiag 4 n).card := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [sq, ← card_product]
  refine card_le_card_of_injOn
    (fun p => ![p.1.gcd p.2, p.1 / p.1.gcd p.2, p.2 / p.1.gcd p.2, n / p.1.lcm p.2]) ?_ ?_
  · rintro ⟨d, e⟩ hp
    simp only [coe_product, Set.mem_prod, mem_coe, Nat.mem_divisors] at hp
    rw [mem_coe, Nat.mem_finMulAntidiag]
    refine ⟨?_, hn.ne'⟩
    set g := d.gcd e with hg_def
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos hp.1.1 hn)
    obtain ⟨a, ha⟩ := Nat.gcd_dvd_left d e
    obtain ⟨b, hb⟩ := Nat.gcd_dvd_right d e
    rw [← hg_def] at ha hb
    have hl : d.lcm e = g * a * b := by
      refine Nat.eq_of_mul_eq_mul_left hg ?_
      rw [hg_def, Nat.gcd_mul_lcm, ← hg_def]
      calc d * e = g * a * (g * b) := by rw [← ha, ← hb]
        _ = g * (g * a * b) := by ring
    have hda : d / g = a := by
      rw [ha]
      exact Nat.mul_div_cancel_left _ hg
    have hdb : e / g = b := by
      rw [hb]
      exact Nat.mul_div_cancel_left _ hg
    simp only [Fin.prod_univ_four, Matrix.cons_val]
    rw [hda, hdb, ← hg_def, ← hl, mul_comm]
    exact Nat.div_mul_cancel (Nat.lcm_dvd hp.1.1 hp.2.1)
  · rintro ⟨d, e⟩ hp ⟨d', e'⟩ hp' h
    simp only [coe_product, Set.mem_prod, mem_coe, Nat.mem_divisors] at hp hp'
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    have h₂ := congrFun h 2
    simp only [Matrix.cons_val] at h₀ h₁ h₂
    have hd : d = d' :=
      calc d = d.gcd e * (d / d.gcd e) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)).symm
        _ = d'.gcd e' * (d' / d'.gcd e') := by rw [h₁, h₀]
        _ = d' := Nat.mul_div_cancel' (Nat.gcd_dvd_left d' e')
    have he : e = e' :=
      calc e = d.gcd e * (e / d.gcd e) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)).symm
        _ = d'.gcd e' * (e' / d'.gcd e') := by rw [h₂, h₀]
        _ = e' := Nat.mul_div_cancel' (Nat.gcd_dvd_right d' e')
    rw [hd, he]
theorem removeNth_mem_of_mem_finMulAntidiag {n Q: ℕ} (hnQ: n ≤ Q) {f: Fin 4 → ℕ}
    (hf : f ∈ Nat.finMulAntidiag 4 n) (i : Fin 4) :
    Fin.removeNth i f ∈ Fintype.piFinset (fun _ : Fin 3 => Icc 1 Q) ∧
      f i * ∏ j, Fin.removeNth i f j = n := by
  rw [Nat.mem_finMulAntidiag] at hf
  have hprod : f i * ∏ j, Fin.removeNth i f j = n := by
    rw [← hf.1, Fin.prod_univ_succAbove _ i]
    rfl
  refine ⟨Fintype.mem_piFinset.2 fun j => ?_, hprod⟩
  have hdvd : f (i.succAbove j) ∣ n := hf.1 ▸ dvd_prod_of_mem f (mem_univ _)
  have hpos := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hf.2)
  rw [mem_Icc, Fin.removeNth_apply]
  exact ⟨hpos, (Nat.le_of_dvd (Nat.pos_of_ne_zero hf.2) hdvd).trans hnQ⟩
theorem injOn_removeNth (n: ℕ) (i: Fin 4) :
    Set.InjOn (Fin.removeNth i) (Nat.finMulAntidiag 4 n : Set (Fin 4 → ℕ)) := by
  intro f hf f' hf' h
  have h₁ := (removeNth_mem_of_mem_finMulAntidiag le_rfl hf i).2
  have h₂ := (removeNth_mem_of_mem_finMulAntidiag le_rfl hf' i).2
  have hn := (Nat.mem_finMulAntidiag.1 hf).2
  rw [h] at h₁
  have hi : f i = f' i := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero fun h0 => hn ?_) (h₁.trans h₂.symm)
    rw [← h₂, h0, mul_zero]
  rw [← Fin.insertNth_self_removeNth i f, ← Fin.insertNth_self_removeNth i f', h, hi]
theorem card_finMulAntidiag_le {n Y: ℕ} (hnY: n ≤ Y) :
    (Nat.finMulAntidiag 4 n).card ≤
      #{t ∈ Fintype.piFinset (fun _ : Fin 3 => Icc 1 Y) | ∏ i, t i ∣ n} := by
  refine card_le_card_of_injOn (Fin.removeNth 3) (fun f hf => ?_) (injOn_removeNth n 3)
  obtain ⟨hmem, hprod⟩ := removeNth_mem_of_mem_finMulAntidiag hnY hf 3
  rw [mem_coe, mem_filter]
  exact ⟨hmem, Dvd.intro_left _ hprod⟩
theorem card_finMulAntidiag_le_four {n Q: ℕ} (hnQ: n ≤ Q) :
    (Nat.finMulAntidiag 4 n).card ≤
      4 * #{t ∈ Fintype.piFinset (fun _ : Fin 3 => Icc 1 Q) |
        ∏ i, t i ∣ n ∧ (∏ i, t i) ^ 4 ≤ Q ^ 3} := by
  have hcover : Nat.finMulAntidiag 4 n ⊆
      univ.biUnion fun i => {f ∈ Nat.finMulAntidiag 4 n | n ≤ f i ^ 4} := by
    intro f hf
    obtain ⟨i, -, hi⟩ := exists_max_image univ f univ_nonempty
    have hle : ∏ j, f j ≤ f i ^ 4 := by
      simpa using prod_le_pow_card univ f (f i) fun j _ => hi j (mem_univ j)
    rw [(Nat.mem_finMulAntidiag.1 hf).1] at hle
    exact mem_biUnion.2 ⟨i, mem_univ i, mem_filter.2 ⟨hf, hle⟩⟩
  refine (card_le_card hcover).trans (card_biUnion_le.trans ?_)
  rw [show 4 * #{t ∈ Fintype.piFinset (fun _ : Fin 3 => Icc 1 Q) |
        ∏ i, t i ∣ n ∧ (∏ i, t i) ^ 4 ≤ Q ^ 3} =
      ∑ _i : Fin 4, #{t ∈ Fintype.piFinset (fun _ : Fin 3 => Icc 1 Q) |
        ∏ i, t i ∣ n ∧ (∏ i, t i) ^ 4 ≤ Q ^ 3} by simp]
  refine sum_le_sum fun i _ => card_le_card_of_injOn (Fin.removeNth i) (fun f hf => ?_)
    ((injOn_removeNth n i).mono (filter_subset _ _))
  rw [mem_coe, mem_filter] at hf
  obtain ⟨hmem, hprod⟩ := removeNth_mem_of_mem_finMulAntidiag hnQ hf.1 i
  have hn := Nat.pos_of_ne_zero (Nat.mem_finMulAntidiag.1 hf.1).2
  rw [mem_coe, mem_filter]
  refine ⟨hmem, Dvd.intro_left _ hprod, ?_⟩
  have h₄ : (∏ j, Fin.removeNth i f j) ^ 4 * n ≤ n ^ 3 * n :=
    calc (∏ j, Fin.removeNth i f j) ^ 4 * n
        ≤ (∏ j, Fin.removeNth i f j) ^ 4 * f i ^ 4 := Nat.mul_le_mul_left _ hf.2
      _ = (f i * ∏ j, Fin.removeNth i f j) ^ 4 := by ring
      _ = n ^ 3 * n := by rw [hprod]; ring
  exact (Nat.le_of_mul_le_mul_right h₄ hn).trans (Nat.pow_le_pow_left hnQ 3)
theorem sum_card_divisors_sq_le (Y: ℕ) :
    ∑ n ∈ Icc 1 Y, ((n.divisors.card : ℕ) : ℝ) ^ 2 ≤ Y * (1 + Real.log Y) ^ 3 := by
  set B := Fintype.piFinset (fun _ : Fin 3 => Icc 1 Y)
  have h₁ : ∑ n ∈ Icc 1 Y, ((n.divisors.card : ℕ) : ℝ) ^ 2 ≤
      ∑ n ∈ Icc 1 Y, (#{t ∈ B | ∏ i, t i ∣ n} : ℝ) := by
    refine sum_le_sum fun n hn => ?_
    exact_mod_cast (card_divisors_sq_le n).trans (card_finMulAntidiag_le (mem_Icc.1 hn).2)
  have h₂ : ∑ n ∈ Icc 1 Y, #{t ∈ B | ∏ i, t i ∣ n} = ∑ t ∈ B, Y / ∏ i, t i := by
    have hIcc : Icc 1 Y = Ioc 0 Y := by
      ext n
      simp only [mem_Icc, mem_Ioc]
      omega
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← card_filter, hIcc, Nat.Ioc_filter_dvd_card_eq_div]
  rw [← Nat.cast_sum, h₂, Nat.cast_sum] at h₁
  refine h₁.trans ?_
  calc ∑ t ∈ B, ((Y / ∏ i, t i : ℕ) : ℝ) ≤ ∑ t ∈ B, Y * ((∏ i, t i : ℕ) : ℝ)⁻¹ :=
        sum_le_sum fun t _ => Nat.cast_div_le.trans_eq (div_eq_mul_inv _ _)
    _ = Y * ∑ t ∈ B, ((∏ i, t i : ℕ) : ℝ)⁻¹ := by rw [mul_sum]
    _ ≤ Y * (1 + Real.log Y) ^ 3 := by gcongr; exact sum_inv_prod_le Y
theorem card_filter_dvd_one_add_mul_le (l Z m: ℕ) (hm: 0 < m) :
    (#{h ∈ Icc 1 Z | m ∣ 1 + l * h} : ℝ) ≤ Z / m + 1 := by
  rcases eq_empty_or_nonempty {h ∈ Icc 1 Z | m ∣ 1 + l * h} with hA | ⟨h₀, hh₀⟩
  · rw [hA, card_empty, Nat.cast_zero]
    positivity
  have hmod : ∀ h ∈ {h ∈ Icc 1 Z | m ∣ 1 + l * h}, h % m = h₀ % m := by
    intro h hh
    have e₁ := (ZMod.natCast_eq_zero_iff _ m).2 (mem_filter.1 hh).2
    have e₂ := (ZMod.natCast_eq_zero_iff _ m).2 (mem_filter.1 hh₀).2
    push_cast at e₁ e₂
    refine (ZMod.natCast_eq_natCast_iff' h h₀ m).1 ?_
    linear_combination (h : ZMod m) * e₂ - (h₀ : ZMod m) * e₁
  have hcard : #{h ∈ Icc 1 Z | m ∣ 1 + l * h} ≤ #(range (Z / m + 1)) := by
    refine card_le_card_of_injOn (· / m) (fun h hh => ?_) (fun h hh h' hh' hhh => ?_)
    · rw [mem_coe, mem_filter, mem_Icc] at hh
      rw [mem_coe, mem_range, Nat.lt_succ_iff]
      exact Nat.div_le_div_right hh.1.2
    · rw [← Nat.div_add_mod h m, ← Nat.div_add_mod h' m, hmod h hh, hmod h' hh']
      simp only at hhh
      rw [hhh]
  rw [card_range] at hcard
  calc (#{h ∈ Icc 1 Z | m ∣ 1 + l * h} : ℝ) ≤ ((Z / m + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ Z / m + 1 := by
      push_cast
      gcongr
      exact Nat.cast_div_le
theorem sum_card_divisors_one_add_mul_sq_le (l Z: ℕ) :
    ∑ h ∈ Icc 1 Z, (((1 + l * h).divisors.card : ℕ) : ℝ) ^ 2 ≤
      4 * (Z + ((1 + l * Z : ℕ) : ℝ) ^ (3 / 4 : ℝ)) *
        (1 + Real.log ((1 + l * Z : ℕ) : ℝ)) ^ 3 := by
  set Q := 1 + l * Z
  set X := (Q : ℝ) ^ (3 / 4 : ℝ)
  set B := Fintype.piFinset (fun _ : Fin 3 => Icc 1 Q)
  set B' := {t ∈ B | (∏ i, t i) ^ 4 ≤ Q ^ 3}
  have h₁ : ∑ h ∈ Icc 1 Z, (((1 + l * h).divisors.card : ℕ) : ℝ) ^ 2 ≤
      4 * ∑ h ∈ Icc 1 Z, (#{t ∈ B' | ∏ i, t i ∣ 1 + l * h} : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun h hh => ?_
    have hQ : 1 + l * h ≤ Q := Nat.add_le_add_left (Nat.mul_le_mul_left _ (mem_Icc.1 hh).2) 1
    have hB : {t ∈ B' | ∏ i, t i ∣ 1 + l * h} =
        {t ∈ B | ∏ i, t i ∣ 1 + l * h ∧ (∏ i, t i) ^ 4 ≤ Q ^ 3} := by
      ext t
      simp only [B', mem_filter]
      tauto
    rw [hB]
    exact_mod_cast (card_divisors_sq_le _).trans (card_finMulAntidiag_le_four hQ)
  have h₂ : ∑ h ∈ Icc 1 Z, #{t ∈ B' | ∏ i, t i ∣ 1 + l * h} =
      ∑ t ∈ B', #{h ∈ Icc 1 Z | ∏ i, t i ∣ 1 + l * h} := by
    simp only [card_filter]
    exact sum_comm
  rw [← Nat.cast_sum, h₂, Nat.cast_sum] at h₁
  refine h₁.trans ?_
  have hB' : ∀ t ∈ B', 1 ≤ ((∏ i, t i : ℕ) : ℝ) ∧ ((∏ i, t i : ℕ) : ℝ) ≤ X := by
    intro t ht
    rw [mem_filter, Fintype.mem_piFinset] at ht
    refine ⟨?_, ?_⟩
    · exact_mod_cast Nat.one_le_iff_ne_zero.2
        (prod_ne_zero_iff.2 fun i _ => (Nat.lt_of_lt_of_le one_pos (mem_Icc.1 (ht.1 i)).1).ne')
    · refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
      rw [← Real.rpow_natCast X, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
      exact_mod_cast ht.2
  calc 4 * ∑ t ∈ B', (#{h ∈ Icc 1 Z | ∏ i, t i ∣ 1 + l * h} : ℝ)
      ≤ 4 * ∑ t ∈ B', (Z + X) * ((∏ i, t i : ℕ) : ℝ)⁻¹ := by
        gcongr with t ht
        obtain ⟨hp, hpX⟩ := hB' t ht
        refine (card_filter_dvd_one_add_mul_le l Z _ (by exact_mod_cast hp)).trans ?_
        rw [add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]
        gcongr
        rwa [one_le_div (by linarith)]
    _ ≤ 4 * ∑ t ∈ B, (Z + X) * ((∏ i, t i : ℕ) : ℝ)⁻¹ := by
        gcongr 4 * ?_
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ => by positivity
    _ ≤ 4 * (Z + X) * (1 + Real.log Q) ^ 3 := by
        rw [← mul_sum, ← mul_assoc]
        gcongr
        exact sum_inv_prod_le Q
theorem natCast_cpow_mul_I {n: ℕ} (hn: n ≠ 0) (t: ℝ) :
    (n : ℂ) ^ ((t : ℂ) * Complex.I) = Complex.exp ((Real.log n : ℂ) * Complex.I * t) := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.2 hn), ← Complex.natCast_log]
  ring_nf
theorem natCast_cpow_mul_I_mul_conj {m n: ℕ} (hm: m ≠ 0) (hn: n ≠ 0) (t: ℝ) :
    (m : ℂ) ^ ((t : ℂ) * Complex.I) * (starRingEnd ℂ) ((n : ℂ) ^ ((t : ℂ) * Complex.I)) =
      Complex.exp (((Real.log m - Real.log n : ℝ) : ℂ) * Complex.I * t) := by
  rw [natCast_cpow_mul_I hm, natCast_cpow_mul_I hn, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring
theorem norm_integral_exp_mul_I_le {θ: ℝ} (hθ: θ ≠ 0) (a b: ℝ) :
    ‖∫ t in a..b, Complex.exp ((θ : ℂ) * Complex.I * t)‖ ≤ 2 / |θ| := by
  have hc : (θ : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hθ) Complex.I_ne_zero
  rw [integral_exp_mul_complex hc, norm_div, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  gcongr
  refine (norm_sub_le _ _).trans_eq ?_
  have h : ∀ x : ℝ, ‖Complex.exp ((θ : ℂ) * Complex.I * x)‖ = 1 := fun x => by
    rw [show (θ : ℂ) * Complex.I * x = ((θ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [h, h]
  norm_num
theorem abs_sub_div_le_abs_log_sub {m n N: ℕ} (hm: 1 ≤ m) (hn: 1 ≤ n) (hmN: m ≤ N)
    (hnN : n ≤ N) : |(m : ℝ) - n| / N ≤ |Real.log m - Real.log n| := by
  wlog h : n ≤ m generalizing m n
  · rw [abs_sub_comm, abs_sub_comm (Real.log m)]
    exact this hn hm hnN hmN (by omega)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnm : (n : ℝ) ≤ m := by exact_mod_cast h
  have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
  have h₁ := Real.one_sub_inv_le_log_of_pos (div_pos hm' hn')
  rw [Real.log_div hm'.ne' hn'.ne', inv_div] at h₁
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [Real.log_le_log hn' hnm])]
  calc ((m : ℝ) - n) / N ≤ (m - n) / m := by gcongr
    _ = 1 - n / m := by field_simp
    _ ≤ _ := h₁
theorem sum_inv_abs_sub_le {m N: ℕ} (hm: m ∈ Icc 1 N) :
    ∑ n ∈ Icc 1 N, |(m : ℝ) - n|⁻¹ ≤ 2 * (1 + Real.log N) := by
  rw [mem_Icc] at hm
  rw [← sum_erase (Icc 1 N) (f := fun n => |(m : ℝ) - n|⁻¹) (a := m) (by simp),
    ← sum_filter_add_sum_filter_not _ (· < m), two_mul]
  gcongr
  · refine (sum_le_sum_of_injOn (fun n => m - n) (fun n hn n' hn' h => ?_) (fun k hk => ?_)
      (fun n hn => ?_) (fun k _ _ => by positivity)).trans (sum_Icc_inv_le N)
    · simp only [mem_coe, mem_filter, mem_erase, mem_Icc] at hn hn' h
      omega
    · simp only [mem_image, mem_filter, mem_erase, mem_Icc] at hk
      obtain ⟨n, hn, rfl⟩ := hk
      rw [mem_Icc]
      omega
    · simp only [mem_filter, mem_erase, mem_Icc] at hn
      rw [Nat.cast_sub hn.2.le, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hn.2.le))]
  · refine (sum_le_sum_of_injOn (fun n => n - m) (fun n hn n' hn' h => ?_) (fun k hk => ?_)
      (fun n hn => ?_) (fun k _ _ => by positivity)).trans (sum_Icc_inv_le N)
    · simp only [mem_coe, mem_filter, mem_erase, mem_Icc] at hn hn' h
      omega
    · simp only [mem_image, mem_filter, mem_erase, mem_Icc] at hk
      obtain ⟨n, hn, rfl⟩ := hk
      rw [mem_Icc]
      omega
    · simp only [mem_filter, mem_erase, mem_Icc, not_lt] at hn
      rw [Nat.cast_sub hn.2, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hn.2))]
theorem integral_norm_dirichlet_sq_le (N: ℕ) (c: ℕ → ℂ) (a b: ℝ) :
    ∫ t in a..b, ‖∑ n ∈ Icc 1 N, c n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 ≤
      (b - a + 8 * N * (1 + Real.log N)) * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 := by
  set J : ℕ → ℕ → ℂ := fun m n =>
    ∫ t in a..b, Complex.exp (((Real.log m - Real.log n : ℝ) : ℂ) * Complex.I * t)
  have hexp : ∫ t in a..b, ‖∑ n ∈ Icc 1 N, c n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 =
      ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, (c m * (starRingEnd ℂ) (c n) * J m n).re := by
    have hpt : ∀ t : ℝ,
        ((‖∑ n ∈ Icc 1 N, c n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
          ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, c m * (starRingEnd ℂ) (c n) *
            Complex.exp (((Real.log m - Real.log n : ℝ) : ℂ) * Complex.I * t) := by
      intro t
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul_sum]
      refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
      rw [map_mul, ← natCast_cpow_mul_I_mul_conj (by grind) (by grind)]
      ring
    have hint : ∀ m n : ℕ, IntervalIntegrable
        (fun t : ℝ => Complex.exp (((Real.log m - Real.log n : ℝ) : ℂ) * Complex.I * t))
        MeasureTheory.volume a b :=
      fun m n => Continuous.intervalIntegrable (by fun_prop) _ _
    rw [← Complex.ofReal_re (∫ t in a..b, _), ← intervalIntegral.integral_ofReal]
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum fun m _ => ?_, Complex.re_sum]
    · refine sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_finsetSum fun n _ => (hint m n).const_mul _, Complex.re_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [intervalIntegral.integral_const_mul]
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hterm : ∀ m ∈ Icc 1 N, ∀ n ∈ Icc 1 N, (c m * (starRingEnd ℂ) (c n) * J m n).re ≤
      (if m = n then (b - a) * ‖c m‖ ^ 2 else 0) +
        N * (‖c m‖ ^ 2 + ‖c n‖ ^ 2) * |(m : ℝ) - n|⁻¹ := by
    intro m hm n hn
    rcases eq_or_ne m n with rfl | hmn
    · simp only [J, sub_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, ite_true, abs_zero, inv_zero, mul_zero, add_zero]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp [mul_comm]
      norm_cast
    rw [mem_Icc] at hm hn
    have hmn' : (m : ℝ) ≠ n := by exact_mod_cast hmn
    have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hd : 0 < |(m : ℝ) - n| / N := div_pos (abs_pos.2 (sub_ne_zero.2 hmn')) hN
    have hlog := abs_sub_div_le_abs_log_sub hm.1 hn.1 hm.2 hn.2
    have hJ : ‖J m n‖ ≤ 2 * N * |(m : ℝ) - n|⁻¹ :=
      calc ‖J m n‖ ≤ 2 / |Real.log m - Real.log n| :=
            norm_integral_exp_mul_I_le (abs_pos.1 (hd.trans_le hlog)) a b
        _ ≤ 2 / (|(m : ℝ) - n| / N) := by gcongr
        _ = 2 * N * |(m : ℝ) - n|⁻¹ := by field_simp
    rw [ite_eq_right hmn, zero_add]
    calc (c m * (starRingEnd ℂ) (c n) * J m n).re ≤ ‖c m * (starRingEnd ℂ) (c n) * J m n‖ :=
          Complex.re_le_norm _
      _ = ‖c m‖ * ‖c n‖ * ‖J m n‖ := by rw [norm_mul, norm_mul, Complex.norm_conj]
      _ ≤ ‖c m‖ * ‖c n‖ * (2 * N * |(m : ℝ) - n|⁻¹) := by gcongr
      _ = N * (2 * ‖c m‖ * ‖c n‖) * |(m : ℝ) - n|⁻¹ := by ring
      _ ≤ N * (‖c m‖ ^ 2 + ‖c n‖ ^ 2) * |(m : ℝ) - n|⁻¹ := by
          gcongr
          exact two_mul_le_add_sq _ _
  have hoff : ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, N * (‖c m‖ ^ 2 + ‖c n‖ ^ 2) * |(m : ℝ) - n|⁻¹ =
      2 * N * ∑ m ∈ Icc 1 N, ‖c m‖ ^ 2 * ∑ n ∈ Icc 1 N, |(m : ℝ) - n|⁻¹ := by
    have hsym : ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, N * ‖c n‖ ^ 2 * |(m : ℝ) - n|⁻¹ =
        ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, N * ‖c m‖ ^ 2 * |(m : ℝ) - n|⁻¹ := by
      rw [sum_comm]
      exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => by rw [abs_sub_comm]
    simp_rw [mul_add, add_mul, sum_add_distrib]
    rw [hsym, ← two_mul, mul_sum, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun n _ => by ring
  have hA : 0 ≤ ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 := sum_nonneg fun n _ => by positivity
  rw [hexp]
  calc ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, (c m * (starRingEnd ℂ) (c n) * J m n).re
      ≤ ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, ((if m = n then (b - a) * ‖c m‖ ^ 2 else 0) +
          N * (‖c m‖ ^ 2 + ‖c n‖ ^ 2) * |(m : ℝ) - n|⁻¹) :=
        sum_le_sum fun m hm => sum_le_sum fun n hn => hterm m hm n hn
    _ = (b - a) * ∑ m ∈ Icc 1 N, ‖c m‖ ^ 2 +
          2 * N * ∑ m ∈ Icc 1 N, ‖c m‖ ^ 2 * ∑ n ∈ Icc 1 N, |(m : ℝ) - n|⁻¹ := by
        rw [← hoff, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun m hm => ?_
        rw [sum_add_distrib, sum_ite_eq, ite_eq_left hm]
    _ ≤ (b - a) * ∑ m ∈ Icc 1 N, ‖c m‖ ^ 2 +
          2 * N * ∑ m ∈ Icc 1 N, ‖c m‖ ^ 2 * (2 * (1 + Real.log N)) := by
        gcongr with m hm
        exact sum_inv_abs_sub_le hm
    _ ≤ (b - a + 8 * N * (1 + Real.log N)) * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 := by
        have h : 0 ≤ N * (1 + Real.log N) * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 := by positivity
        rw [← sum_mul]
        linarith
theorem sq_norm_le_integral {f f' : ℝ → ℂ} (hf: ∀ s, HasDerivAt f (f' s) s)
    (hf' : Continuous f') (t : ℝ) :
    ‖f t‖ ^ 2 ≤ ∫ s in (t - 1 / 2)..(t + 1 / 2), (2 * ‖f s‖ ^ 2 + ‖f' s‖ ^ 2) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun s => (hf s).continuousAt
  have hg : ∀ s, HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * inner ℝ (f s) (f' s)) s :=
    fun s => (hf s).norm_sq
  have hgc : Continuous fun s => 2 * inner ℝ (f s) (f' s) := by fun_prop
  have hhc : Continuous fun s => ‖f s‖ ^ 2 + ‖f' s‖ ^ 2 := by fun_prop
  have hbound : ∀ s, ‖2 * inner ℝ (f s) (f' s)‖ ≤ ‖f s‖ ^ 2 + ‖f' s‖ ^ 2 := by
    intro s
    rw [Real.norm_eq_abs, abs_mul, abs_two]
    calc 2 * |inner ℝ (f s) (f' s)| ≤ 2 * (‖f s‖ * ‖f' s‖) := by
          gcongr
          exact abs_real_inner_le_norm _ _
      _ = 2 * ‖f s‖ * ‖f' s‖ := by ring
      _ ≤ _ := two_mul_le_add_sq _ _
  set K := ∫ s in (t - 1 / 2)..(t + 1 / 2), (‖f s‖ ^ 2 + ‖f' s‖ ^ 2) with hK
  have hpt : ∀ x ∈ Set.Icc (t - 1 / 2) (t + 1 / 2), ‖f t‖ ^ 2 ≤ ‖f x‖ ^ 2 + K := by
    intro x hx
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg s)
      (hgc.intervalIntegrable x t)
    have hsub : Set.uIoc x t ⊆ Set.Ioc (t - 1 / 2) (t + 1 / 2) := by
      rw [Set.uIoc]
      exact Set.Ioc_subset_Ioc (le_min hx.1 (by linarith)) (max_le hx.2 (by linarith))
    have hle : ∫ s in x..t, 2 * inner ℝ (f s) (f' s) ≤ K :=
      calc ∫ s in x..t, 2 * inner ℝ (f s) (f' s)
          ≤ ‖∫ s in x..t, 2 * inner ℝ (f s) (f' s)‖ := Real.le_norm_self _
        _ ≤ ∫ s in Set.uIoc x t, ‖2 * inner ℝ (f s) (f' s)‖ :=
            intervalIntegral.norm_integral_le_integral_norm_uIoc
        _ ≤ ∫ s in Set.uIoc x t, (‖f s‖ ^ 2 + ‖f' s‖ ^ 2) :=
            MeasureTheory.setIntegral_mono hgc.norm.integrableOn_uIoc hhc.integrableOn_uIoc
              hbound
        _ ≤ ∫ s in Set.Ioc (t - 1 / 2) (t + 1 / 2), (‖f s‖ ^ 2 + ‖f' s‖ ^ 2) :=
            MeasureTheory.setIntegral_mono_set hhc.integrableOn_Ioc
              (Filter.Eventually.of_forall fun s => by positivity) hsub.eventuallySubset
        _ = K := (intervalIntegral.integral_of_le (by linarith)).symm
    linarith
  have hint : IntervalIntegrable (fun s => ‖f s‖ ^ 2) MeasureTheory.volume
      (t - 1 / 2) (t + 1 / 2) :=
    (by fun_prop : Continuous fun s => ‖f s‖ ^ 2).intervalIntegrable _ _
  have hlen : t + 1 / 2 - (t - 1 / 2) = 1 := by ring
  calc ‖f t‖ ^ 2 = ∫ _ in (t - 1 / 2)..(t + 1 / 2), ‖f t‖ ^ 2 := by
        rw [intervalIntegral.integral_const, hlen, one_smul]
    _ ≤ ∫ s in (t - 1 / 2)..(t + 1 / 2), (‖f s‖ ^ 2 + K) :=
        intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hint.add intervalIntegrable_const) hpt
    _ = ∫ s in (t - 1 / 2)..(t + 1 / 2), (2 * ‖f s‖ ^ 2 + ‖f' s‖ ^ 2) := by
        rw [intervalIntegral.integral_add hint intervalIntegrable_const,
          intervalIntegral.integral_const, hlen, one_smul, hK,
          ← intervalIntegral.integral_add hint (hhc.intervalIntegrable _ _)]
        congr 1
        ext s
        ring
theorem sum_integral_le_integral {G: ℝ → ℝ} (hG: Continuous G) (hG₀: ∀ s, 0 ≤ G s)
    {a b : ℝ} (hab : a ≤ b) (T : Finset ℝ) (hT : ∀ t ∈ T, a ≤ t ∧ t ≤ b)
    (hsep : ∀ t ∈ T, ∀ s ∈ T, t ≠ s → 1 ≤ |t - s|) :
    ∑ t ∈ T, ∫ s in (t - 1 / 2)..(t + 1 / 2), G s ≤ ∫ s in (a - 1 / 2)..(b + 1 / 2), G s := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  rw [sum_congr rfl fun t _ => intervalIntegral.integral_of_le (by linarith),
    ← MeasureTheory.integral_biUnion_finset T (fun t _ => measurableSet_Ioc) ?_
      fun t _ => hG.integrableOn_Ioc]
  · refine MeasureTheory.setIntegral_mono_set hG.integrableOn_Ioc
      (Filter.Eventually.of_forall hG₀) (LE.le.eventuallySubset ?_)
    exact Set.iUnion₂_subset fun t ht =>
      Set.Ioc_subset_Ioc (by linarith [hT t ht]) (by linarith [hT t ht])
  · intro t ht s hs hts
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rw [Set.mem_Ioc] at hx₁ hx₂
    have h := hsep t ht s hs hts
    rcases abs_cases (t - s) with ⟨h', -⟩ | ⟨h', -⟩ <;> linarith
theorem sum_norm_dirichlet_sq_le (N: ℕ) (c: ℕ → ℂ) {a b: ℝ} (hab: a ≤ b) (T: Finset ℝ)
    (hT : ∀ t ∈ T, a ≤ t ∧ t ≤ b) (hsep : ∀ t ∈ T, ∀ s ∈ T, t ≠ s → 1 ≤ |t - s|) :
    ∑ t ∈ T, ‖∑ n ∈ Icc 1 N, c n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 ≤
      2 * (b - a + 1 + 8 * N * (1 + Real.log N)) * (1 + Real.log N) ^ 2 *
        ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 := by
  set P : ℝ → ℂ := fun t => ∑ n ∈ Icc 1 N, c n * (n : ℂ) ^ ((t : ℂ) * Complex.I)
  set c' : ℕ → ℂ := fun n => c n * ((Real.log n : ℂ) * Complex.I)
  set P' : ℝ → ℂ := fun t => ∑ n ∈ Icc 1 N, c' n * (n : ℂ) ^ ((t : ℂ) * Complex.I)
  have hterm : ∀ n ∈ Icc 1 N, ∀ t : ℝ,
      (n : ℂ) ^ ((t : ℂ) * Complex.I) = Complex.exp ((Real.log n : ℂ) * Complex.I * t) :=
    fun n hn t => natCast_cpow_mul_I (by grind) t
  have hP : ∀ s, HasDerivAt P (P' s) s := by
    intro s
    have h : ∀ n ∈ Icc 1 N, HasDerivAt (fun t : ℝ => c n * (n : ℂ) ^ ((t : ℂ) * Complex.I))
        (c' n * (n : ℂ) ^ ((s : ℂ) * Complex.I)) s := by
      intro n hn
      have h' := (((hasDerivAt_id s).ofReal_comp.const_mul
        ((Real.log n : ℂ) * Complex.I)).cexp).const_mul (c n)
      simp only [id, Complex.ofReal_one, mul_one] at h'
      have e : (fun t : ℝ => c n * (n : ℂ) ^ ((t : ℂ) * Complex.I)) =
          fun t : ℝ => c n * Complex.exp ((Real.log n : ℂ) * Complex.I * t) :=
        funext fun t => by rw [hterm n hn t]
      rw [e, hterm n hn s]
      convert h' using 1
      simp only [c']
      ring
    convert HasDerivAt.sum h using 1
    ext t
    simp [P]
  have hP'c : Continuous P' := by
    refine continuous_finsetSum _ fun n hn => ?_
    simp_rw [hterm n hn]
    fun_prop
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun s => (hP s).continuousAt
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hA : 0 ≤ ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 := sum_nonneg fun n _ => by positivity
  have hL : 0 ≤ b - a + 1 + 8 * N * (1 + Real.log N) := by
    have := sub_nonneg.2 hab
    positivity
  have hA' : ∑ n ∈ Icc 1 N, ‖c' n‖ ^ 2 ≤ Real.log N ^ 2 * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    rw [mem_Icc] at hn
    have h₀ : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have h₁ : Real.log n ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast hn.1) (by exact_mod_cast hn.2)
    simp only [c', norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg h₀, mul_pow]
    rw [mul_comm]
    gcongr
  have hint₁ := integral_norm_dirichlet_sq_le N c (a := a - 1 / 2) (b := b + 1 / 2)
  have hint₂ := integral_norm_dirichlet_sq_le N c' (a := a - 1 / 2) (b := b + 1 / 2)
  calc ∑ t ∈ T, ‖P t‖ ^ 2
      ≤ ∑ t ∈ T, ∫ s in (t - 1 / 2)..(t + 1 / 2), (2 * ‖P s‖ ^ 2 + ‖P' s‖ ^ 2) :=
        sum_le_sum fun t _ => sq_norm_le_integral hP hP'c t
    _ ≤ ∫ s in (a - 1 / 2)..(b + 1 / 2), (2 * ‖P s‖ ^ 2 + ‖P' s‖ ^ 2) :=
        sum_integral_le_integral (by fun_prop) (fun s => by positivity) hab T hT hsep
    _ = 2 * (∫ s in (a - 1 / 2)..(b + 1 / 2), ‖P s‖ ^ 2) +
          ∫ s in (a - 1 / 2)..(b + 1 / 2), ‖P' s‖ ^ 2 := by
        rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun s =>
          2 * ‖P s‖ ^ 2).intervalIntegrable _ _) ((by fun_prop : Continuous fun s =>
          ‖P' s‖ ^ 2).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    _ ≤ 2 * ((b - a + 1 + 8 * N * (1 + Real.log N)) * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2) +
          (b - a + 1 + 8 * N * (1 + Real.log N)) *
            (Real.log N ^ 2 * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2) := by
        have e : b + 1 / 2 - (a - 1 / 2) = b - a + 1 := by ring
        rw [e] at hint₁ hint₂
        exact add_le_add (mul_le_mul_of_nonneg_left hint₁ (by norm_num))
          (hint₂.trans (mul_le_mul_of_nonneg_left hA' hL))
    _ ≤ _ := by
        have h : 0 ≤ (b - a + 1 + 8 * N * (1 + Real.log N)) * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 *
            Real.log N := by positivity
        nlinarith [mul_nonneg hL hA]
end Erdos408.OneSided
end

section
noncomputable section
open scoped BigOperators
open Filter
open scoped Classical
namespace Erdos821.P3Rare
open Erdos821.Blueprint.Graph
open Erdos821.S2Core
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
def fixedContextRowCost (A: Model F P J m) (r: MemoryParameters F) (n: ℕ)
    (theta : ℝ) (i : Fin n) (v : Fin A.patternCount) (u : P.Aux J)
    (s : P.MemoryState (J + F.ell)) (π τ : P.Permutations (J + F.ell))
    (S : Finset (P.MemoryState (J + F.ell))) : ℝ :=
  ∑ tr : Erdos821.S2Core.TransferChoice s, ∑ t ∈ S,
    if Erdos821.S2Core.edgeChoiceValid A .all i s t (π, τ, v, u, tr) then
      ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t (π, τ, v, u, tr)‖ *
        P.memoryWeight r.v t
    else 0
def fixedContextColumnCost (A: Model F P J m) (r: MemoryParameters F)
    (n : ℕ) (theta : ℝ) (i : Fin n) (v : Fin A.patternCount) (u : P.Aux J)
    (t : P.MemoryState (J + F.ell)) (π τ : P.Permutations (J + F.ell))
    (S : Finset (P.MemoryState (J + F.ell))) : ℝ :=
  ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
    ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
      ∑ s ∈ S, Erdos821.P3Edge.colSourceMapSum F r n theta i A t π τ v u B A_retr s
theorem fixedContextRowCost_le (A: Model F P J m) (r: MemoryParameters F)
    (n : ℕ) (theta : ℝ) (i : Fin n) (v : Fin A.patternCount)
    (u : P.Aux J) (s : P.MemoryState (J + F.ell))
    (π τ : P.Permutations (J + F.ell)) (S : Finset (P.MemoryState (J + F.ell)))
    (hVlo : ∀ g : P.Group, F.vMin ≤ P.V g)
    (hVpos : ∀ g : P.Group, 0 < P.V g)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (htiltedSum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val,
      tiltedMu F P n g.val p ≤ 2)
    (Cprom Csmall0 : ℝ)
    (hCprom : ∀ Z' a : ℕ, a ≤ F.ell + m →
      (Z' : ℝ) ^ a * r.rho ^ (Z' - a) ≤ Cprom)
    (hCsmall0 : ∀ Y : ℕ, F.ell ≤ Y →
      (Y : ℝ) ^ F.ell * F.q ^ ((((Y - F.ell : ℕ)) : ℝ) / 2) ≤ Csmall0) :
    fixedContextRowCost A r n theta i v u s π τ S ≤
      Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u * P.memoryWeight r.v s *
        ((Erdos821.P3Edge.bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup *
          (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^
            Fintype.card P.SmallGroup) := by
  classical
  let ss := Erdos821.S2Core.permuteActive π s
  let delta := Erdos821.S2Core.edgeDelta A (A.pattern v) (Erdos821.S2Core.edgeForward i) ss.2.1 u
  let labelCost (tr : Erdos821.S2Core.TransferChoice ss) : ℝ :=
    ∑ b : P.Labels (J + F.ell),
      (∏ g : P.BigGroup,
        if Erdos821.P3Edge.bigGroupValid (A.pattern v) delta g
            (ss.2.1 g.val) (ss.2.2 g) (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val) then
          Erdos821.P3Edge.bigGroupWeight F r n (A.pattern v) delta g
            (ss.2.1 g.val) (ss.2.2 g) (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val)
        else 0) *
      (∏ g : P.SmallGroup,
        if b g.val ∈ Erdos821.P3Edge.smallPrefixFibre J F.ell
            (Erdos821.S2Core.translateSmallResidues delta ss.1 g)
            (fun j => ss.2.1 g.val (Fin.castAdd F.ell j)) then
          Erdos821.P3Edge.smallGroupWeight F J g
            (Erdos821.S2Core.translateSmallResidues delta ss.1 g)
        else 0)
  let labelCostS (tr : Erdos821.S2Core.TransferChoice s) : ℝ :=
    ∑ b : P.Labels (J + F.ell),
      (∏ g : P.BigGroup,
        if Erdos821.P3Edge.bigGroupValid (A.pattern v) delta g
            (ss.2.1 g.val) (s.2.2 g) (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val) then
          Erdos821.P3Edge.bigGroupWeight F r n (A.pattern v) delta g
            (ss.2.1 g.val) (s.2.2 g) (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val)
        else 0) *
      (∏ g : P.SmallGroup,
        if b g.val ∈ Erdos821.P3Edge.smallPrefixFibre J F.ell
            (Erdos821.S2Core.translateSmallResidues delta s.1 g)
            (fun j => ss.2.1 g.val (Fin.castAdd F.ell j)) then
          Erdos821.P3Edge.smallGroupWeight F J g
            (Erdos821.S2Core.translateSmallResidues delta s.1 g)
        else 0)
  let pref : ℝ := Erdos821.P3Edge.patternSup A v *
    (A.pattern v).auxMass u * P.memoryWeight r.v s
  have hTransfer := Erdos821.P3Edge.sum_transfer_labels_le F r n Cprom Csmall0
    hCprom hCsmall0 hVlo htilted htiltedSum (A.pattern v) delta ss
  have hT : (∑ tr : Erdos821.S2Core.TransferChoice ss, labelCost tr) ≤
      (Erdos821.P3Edge.bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup *
        (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^
          Fintype.card P.SmallGroup := by
    simpa [labelCost] using hTransfer
  have hcostEq (tr : Erdos821.S2Core.TransferChoice s) : labelCost tr = labelCostS tr := by
    simp [labelCost, labelCostS, ss, Erdos821.S2Core.permuteActive]
  have hTarget (tr : Erdos821.S2Core.TransferChoice ss) :
      (∑ t ∈ S,
        if Erdos821.S2Core.edgeChoiceValid A .all i s t (π, τ, v, u, tr) then
          ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t (π, τ, v, u, tr)‖ *
            P.memoryWeight r.v t else 0) ≤ pref * labelCost tr := by
    have h := Erdos821.P3Edge.sum_target_for_choice_le r n theta i A s
      (π, τ, v, u, tr) S hVpos htilted
    have hpermA (g : P.BigGroup) :
        (Erdos821.S2Core.permuteActive π s).2.1 g.val = ss.2.1 g.val := rfl
    have hpermMem (g : P.BigGroup) :
        (Erdos821.S2Core.permuteActive π s).2.2 g = ss.2.2 g := rfl
    have hS : (∑ t ∈ S,
        if Erdos821.S2Core.edgeChoiceValid A .all i s t (π, τ, v, u, tr) then
          ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t (π, τ, v, u, tr)‖ *
            P.memoryWeight r.v t else 0) ≤ pref * labelCostS tr := by
      simpa [pref, labelCostS, delta, hpermA, hpermMem] using h
    calc
      _ ≤ pref * labelCostS tr := hS
      _ = pref * labelCost tr := by rw [hcostEq tr]
  have haux : 0 ≤ (A.pattern v).auxMass u := by
    unfold Pattern.auxMass
    apply Finset.prod_nonneg
    intro g hg
    apply Finset.prod_nonneg
    intro j hj
    exact (Erdos821.P3Edge.mu_pos_of_V_pos g (hVpos g) (u g j)).le
  have hpref : 0 ≤ pref := by
    dsimp [pref]
    exact mul_nonneg (mul_nonneg
      (Erdos821.P3Edge.patternSup_nonneg A v) haux)
      (Erdos821.P3Edge.memoryWeight_pos r s).le
  calc
    _ = ∑ tr : Erdos821.S2Core.TransferChoice s, ∑ t ∈ S,
        if Erdos821.S2Core.edgeChoiceValid A .all i s t (π, τ, v, u, tr) then
            ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t (π, τ, v, u, tr)‖ *
            P.memoryWeight r.v t else 0 := rfl
    _ ≤ ∑ tr : Erdos821.S2Core.TransferChoice ss, pref * labelCost tr :=
      Finset.sum_le_sum (fun tr _ => hTarget tr)
    _ = pref * ∑ tr : Erdos821.S2Core.TransferChoice s, labelCost tr :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ pref * ((Erdos821.P3Edge.bigGroupConst F r m Cprom) ^
        Fintype.card P.BigGroup *
        (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^
          Fintype.card P.SmallGroup) := mul_le_mul_of_nonneg_left hT hpref
set_option maxHeartbeats 800000 in
theorem fixedContextColumnCost_le (A: Model F P J m) (r: MemoryParameters F)
    (n : ℕ) (theta : ℝ) (i : Fin n) (v : Fin A.patternCount) (u : P.Aux J)
    (t : P.MemoryState (J + F.ell)) (π τ : P.Permutations (J + F.ell))
    (S : Finset (P.MemoryState (J + F.ell)))
    (hVlo : ∀ g : P.Group, F.vMin ≤ P.V g)
    (hVhi : ∀ g : P.Group, P.V g ≤ F.vMax)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (htiltedSum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val,
      tiltedMu F P n g.val p ≤ 2)
    (Cprom Csmall0 : ℝ)
    (hCprom : ∀ Z' a : ℕ, a ≤ F.ell + m →
      (Z' : ℝ) ^ a * r.rho ^ (Z' - a) ≤ Cprom)
    (hCsmall0 : ∀ Y : ℕ, F.ell ≤ Y →
      (Y : ℝ) ^ F.ell * F.q ^ ((((Y - F.ell : ℕ)) : ℝ) / 2) ≤ Csmall0) :
    fixedContextColumnCost A r n theta i v u t π τ S ≤
      Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u *
        P.memoryMass F J n t * P.memoryWeight r.v t *
        ((Erdos821.P3Edge.colRevConst F m) ^ Fintype.card P.BigGroup *
          (Erdos821.P3Edge.bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup *
          (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^
            Fintype.card P.SmallGroup) := by
  classical
  let MW : ℝ := P.memoryMass F J n t * P.memoryWeight r.v t *
    (Erdos821.P3Edge.colRevConst F m ^ Fintype.card P.BigGroup)
  let smallC : ℝ :=
    (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^ Fintype.card P.SmallGroup
  let bigC : ℝ := (Erdos821.P3Edge.bigGroupConst F r m Cprom) ^
    Fintype.card P.BigGroup
  let pref : ℝ := Erdos821.P3Edge.patternSup A v *
    (A.pattern v).auxMass u * MW
  have hVpos : ∀ g : P.Group, 0 < P.V g := fun g =>
    lt_of_lt_of_le F.vMin_pos (hVlo g)
  have hAux : 0 ≤ (A.pattern v).auxMass u := by
    unfold Pattern.auxMass
    apply Finset.prod_nonneg
    intro g hg
    apply Finset.prod_nonneg
    intro j hj
    exact (Erdos821.P3Edge.mu_pos_of_V_pos g (hVpos g) (u g j)).le
  have hMW : 0 ≤ MW := by
    dsimp [MW]
    exact mul_nonneg
      (mul_nonneg
        (Erdos821.P3Edge.memoryMass_nonneg F J n hVpos htilted t)
        (Erdos821.P3Edge.memoryWeight_pos r t).le)
      (pow_nonneg (Erdos821.P3Edge.colRevConst_pos F m).le _)
  have hPref : 0 ≤ pref := by
    dsimp [pref]
    exact mul_nonneg (mul_nonneg
      (Erdos821.P3Edge.patternSup_nonneg A v) hAux) hMW
  have hLabels := Erdos821.P3Edge.sum_colLabelTerm_le F r n Cprom Csmall0
    hCprom hCsmall0 hVlo htilted htiltedSum (A.pattern v)
    (-Erdos821.S2Core.edgeDelta A (A.pattern v) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive τ t).2.1 u)
    (Erdos821.S2Core.permuteActive τ t)
  have hBA : fixedContextColumnCost A r n theta i v u t π τ S ≤ pref * (bigC * smallC) := by
    unfold fixedContextColumnCost
    calc
      _ ≤ ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
          ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
            (Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u * MW) *
              ∑ a : P.Labels (J + F.ell),
                Erdos821.P3Edge.colLabelTerm F r n (A.pattern v)
                  (-Erdos821.S2Core.edgeDelta A (A.pattern v) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive τ t).2.1 u)
                  (Erdos821.S2Core.permuteActive τ t) A_retr B a := by
            apply Finset.sum_le_sum
            intro B hB
            apply Finset.sum_le_sum
            intro A_retr hA
            have h := Erdos821.P3Edge.sum_source_colSourceMapSum_le F r n theta i A
              hVlo hVhi htilted π τ v u B A_retr t S
            simpa [MW, mul_assoc, mul_left_comm, mul_comm] using h
      _ = pref *
          ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
            ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
              ∑ a : P.Labels (J + F.ell),
                Erdos821.P3Edge.colLabelTerm F r n (A.pattern v)
                  (-Erdos821.S2Core.edgeDelta A (A.pattern v) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive τ t).2.1 u)
                  (Erdos821.S2Core.permuteActive τ t) A_retr B a := by
            change (∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  pref * ∑ a : P.Labels (J + F.ell),
                    Erdos821.P3Edge.colLabelTerm F r n (A.pattern v)
                      (-Erdos821.S2Core.edgeDelta A (A.pattern v) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive τ t).2.1 u)
                      (Erdos821.S2Core.permuteActive τ t) A_retr B a) = _
            calc
              _ = ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                    pref * ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                      ∑ a : P.Labels (J + F.ell),
                        Erdos821.P3Edge.colLabelTerm F r n (A.pattern v)
                          (-Erdos821.S2Core.edgeDelta A (A.pattern v) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive τ t).2.1 u)
                          (Erdos821.S2Core.permuteActive τ t) A_retr B a := by
                      apply Finset.sum_congr rfl
                      intro B hB
                      rw [← Finset.mul_sum]
              _ = pref *
                    ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                      ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                        ∑ a : P.Labels (J + F.ell),
                          Erdos821.P3Edge.colLabelTerm F r n (A.pattern v)
                            (-Erdos821.S2Core.edgeDelta A (A.pattern v) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive τ t).2.1 u)
                            (Erdos821.S2Core.permuteActive τ t) A_retr B a := by
                      rw [← Finset.mul_sum]
              _ = _ := rfl
      _ ≤ pref * (bigC * smallC) := by
          have hLabels' :
              (∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  ∑ a : P.Labels (J + F.ell),
                    Erdos821.P3Edge.colLabelTerm F r n (A.pattern v)
                      (-Erdos821.S2Core.edgeDelta A (A.pattern v) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive τ t).2.1 u)
                      (Erdos821.S2Core.permuteActive τ t) A_retr B a) ≤ bigC * smallC := by
            simpa [bigC, smallC] using hLabels
          exact mul_le_mul_of_nonneg_left hLabels' hPref
  simpa [MW, bigC, smallC, pref, mul_assoc, mul_left_comm, mul_comm] using hBA
theorem primeProduct_factorization_at {α: Type*} [DecidableEq α]
    (p : α → ℕ) (hp : ∀ a, Nat.Prime (p a)) (hinj : Function.Injective p)
    (S : Finset α) (a : α) :
    (S.prod p).factorization (p a) = if a ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod (fun i hi => (hp i).ne_zero)]
  simp_rw [(hp _).factorization]
  simp [Finsupp.single_apply, hinj.eq_iff]
theorem primeProduct_injective {α: Type*} [DecidableEq α]
    (p : α → ℕ) (hp : ∀ a, Nat.Prime (p a)) (hinj : Function.Injective p)
    {S T : Finset α} (h : S.prod p = T.prod p) : S = T := by
  classical
  apply Finset.ext
  intro a
  have h' := congrArg (fun n : ℕ => n.factorization (p a)) h
  rw [primeProduct_factorization_at p hp hinj S a,
      primeProduct_factorization_at p hp hinj T a] at h'
  by_cases hS : a ∈ S <;> by_cases hT : a ∈ T <;> simp_all
abbrev SmallSlot (P: PrimeGroups) (M: ℕ) := Σ _: P.SmallGroup, Fin M
def smallSlotPrime {P: PrimeGroups} {M: ℕ} (a: P.Labels M)
    (z : SmallSlot P M) : ℕ := (a z.1.val z.2).val
theorem smallSlotPrime_injective (P: PrimeGroups) {M: ℕ}
    (y : P.SmallResidues) (a : P.Labels M) (hphys : P.smallPhysical y a) :
    Function.Injective (smallSlotPrime a) := by
  classical
  intro z w h
  rcases z with ⟨g, i⟩
  rcases w with ⟨hgroup, j⟩
  have hval : (a g.val i).val = (a hgroup.val j).val := by
    simpa [smallSlotPrime] using h
  have hgroups : g.val = hgroup.val := by
    by_contra hne
    have hd := Finset.disjoint_left.mp (P.disjoint g.val hgroup.val hne)
    have hmem : (a g.val i).val ∈ P.primes hgroup.val := by
      rw [hval]
      exact (a hgroup.val j).property
    exact hd (a g.val i).property hmem
  have hg : g = hgroup := Subtype.ext hgroups
  subst hgroup
  have hidx : i = j := (hphys g).1 (Subtype.ext hval)
  subst j
  rfl
def omittedSlots {P: PrimeGroups} {M: ℕ}
    (O : P.SmallGroup → Finset (Fin M)) : Finset (SmallSlot P M) :=
  Finset.sigma Finset.univ O
def omittedPrimeProduct {P: PrimeGroups} {M: ℕ} (a: P.Labels M)
    (O : P.SmallGroup → Finset (Fin M)) : ℕ :=
  (omittedSlots O).prod (smallSlotPrime a)
theorem omittedPrimeProduct_injective {P: PrimeGroups} {M: ℕ}
    (y : P.SmallResidues) (a : P.Labels M) (hphys : P.smallPhysical y a)
    {O O' : P.SmallGroup → Finset (Fin M)}
    (hprod : omittedPrimeProduct a O = omittedPrimeProduct a O') : O = O' := by
  classical
  have hslots : omittedSlots O = omittedSlots O' :=
    primeProduct_injective (smallSlotPrime a)
      (fun z => P.prime z.1.val (a z.1.val z.2).val (a z.1.val z.2).property)
      (smallSlotPrime_injective P y a hphys) hprod
  funext g
  apply Finset.ext
  intro i
  have hmem := congrArg (fun S : Finset (SmallSlot P M) => (⟨g, i⟩ : SmallSlot P M) ∈ S) hslots
  simpa [omittedSlots, Finset.mem_sigma] using hmem
abbrev OmissionChoices (P: PrimeGroups) (M ell: ℕ) :=
  ∀ _ : P.SmallGroup, {S : Finset (Fin M) // S.card = ell}
theorem omissionChoices_card (P: PrimeGroups) (M ell: ℕ) :
    Fintype.card (OmissionChoices P M ell) =
      Nat.choose M ell ^ P.smallGroups.card := by
  classical
  have hsmall : Fintype.card P.SmallGroup = P.smallGroups.card := by
    simpa [PrimeGroups.SmallGroup, PrimeGroups.smallGroups] using
      (Fintype.card_subtype (fun g : P.Group => P.big g = false))
  simp [OmissionChoices, Fintype.card_pi, Fintype.card_finset_len, hsmall]
def omissionTail (J ell: ℕ): Finset (Fin (J + ell)) :=
  Finset.univ.image (Fin.natAdd J)
theorem omissionTail_card (J ell: ℕ): (omissionTail J ell).card = ell := by
  classical
  have hinj : Function.Injective (Fin.natAdd J : Fin ell → Fin (J + ell)) := by
    intro i j hij
    apply Fin.ext
    have hval := congrArg Fin.val hij
    simp only [Fin.natAdd] at hval
    omega
  rw [omissionTail, Finset.card_image_of_injective _ hinj]
  simp
def omissionSlotsFromPerm {J ell: ℕ} (π: Equiv.Perm (Fin (J + ell))) :
    Finset (Fin (J + ell)) := (omissionTail J ell).image π
theorem omissionSlotsFromPerm_card {J ell: ℕ}
    (π : Equiv.Perm (Fin (J + ell))) : (omissionSlotsFromPerm π).card = ell := by
  classical
  rw [omissionSlotsFromPerm, Finset.card_image_of_injective _ π.injective,
    omissionTail_card]
noncomputable def permMapFinset {α : Type*} [Fintype α] [DecidableEq α]
    (S T : Finset α) (h : S.card = T.card) : Equiv.Perm α :=
  (S.equivOfCardEq h).extendSubtype
theorem permMapFinset_image {α: Type*} [Fintype α] [DecidableEq α]
    (S T : Finset α) (h : S.card = T.card) : S.image (permMapFinset S T h) = T := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact Equiv.extendSubtype_mem (S.equivOfCardEq h) y hy
  · rw [Finset.card_image_of_injective _ (permMapFinset S T h).injective, h]
abbrev OmissionPermutationFiber {J ell: ℕ} (O: Finset (Fin (J + ell))) :=
  {π : Equiv.Perm (Fin (J + ell)) // omissionSlotsFromPerm π = O}
noncomputable def omissionFiberEquiv {J ell : ℕ}
    (O O' : Finset (Fin (J + ell))) (h : O.card = O'.card) :
    OmissionPermutationFiber O ≃ OmissionPermutationFiber O' := by
  classical
  let σ := permMapFinset O O' h
  have hσ : O.image σ = O' := permMapFinset_image O O' h
  have hσsymm : O'.image σ.symm = O := by
    rw [← hσ, Finset.image_image]
    simp
  refine
    { toFun := fun π => ⟨π.1.trans σ, ?_⟩
      invFun := fun π => ⟨π.1.trans σ.symm, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · change (omissionTail J ell).image (π.1.trans σ) = O'
    have himage :
        (omissionTail J ell).image (π.1.trans σ) =
          ((omissionTail J ell).image π.1).image σ := by
      ext x
      simp
    have hπ : (omissionTail J ell).image π.1 = O := by
      simpa [omissionSlotsFromPerm] using π.2
    rw [himage, hπ, hσ]
  · change (omissionTail J ell).image (π.1.trans σ.symm) = O
    have himage :
        (omissionTail J ell).image (π.1.trans σ.symm) =
          ((omissionTail J ell).image π.1).image σ.symm := by
      ext x
      simp
    have hπ : (omissionTail J ell).image π.1 = O' := by
      simpa [omissionSlotsFromPerm] using π.2
    rw [himage, hπ, hσsymm]
  · intro π
    apply Subtype.ext
    ext x
    simp [Equiv.trans_apply]
  · intro π
    apply Subtype.ext
    ext x
    simp [Equiv.trans_apply]
def omissionOfPerm (P: PrimeGroups) (J ell: ℕ)
    (π : P.Permutations (J + ell)) : OmissionChoices P (J + ell) ell :=
  fun g => ⟨omissionSlotsFromPerm (π g.val), omissionSlotsFromPerm_card (π g.val)⟩
abbrev OmissionAssignmentFiber (P: PrimeGroups) (J ell: ℕ)
    (O : OmissionChoices P (J + ell) ell) :=
  {π : P.Permutations (J + ell) // omissionOfPerm P J ell π = O}
abbrev SmallPermutations (P: PrimeGroups) (M: ℕ) :=
  P.SmallGroup → Equiv.Perm (Fin M)
def omissionOfSmallPerm (P: PrimeGroups) (J ell: ℕ)
    (π : SmallPermutations P (J + ell)) : OmissionChoices P (J + ell) ell :=
  fun g => ⟨omissionSlotsFromPerm (π g), omissionSlotsFromPerm_card (π g)⟩
abbrev OmissionSmallFiber (P: PrimeGroups) (J ell: ℕ)
    (O : OmissionChoices P (J + ell) ell) :=
  {π : SmallPermutations P (J + ell) // omissionOfSmallPerm P J ell π = O}
noncomputable def omissionAlignment (P : PrimeGroups) (J ell : ℕ)
    (O O' : OmissionChoices P (J + ell) ell) : P.Permutations (J + ell) := by
  classical
  exact fun g => if hg : P.big g = false then
    permMapFinset (O ⟨g, hg⟩).val (O' ⟨g, hg⟩).val (by
      rw [(O ⟨g, hg⟩).property, (O' ⟨g, hg⟩).property])
    else Equiv.refl _
theorem omissionAlignment_map (P: PrimeGroups) (J ell: ℕ)
    (O O' : OmissionChoices P (J + ell) ell) (g : P.SmallGroup) :
    (O g).val.image (omissionAlignment P J ell O O' g.val) = (O' g).val := by
  classical
  unfold omissionAlignment
  simp only [dite_eq_left g.property]
  exact permMapFinset_image (O g).val (O' g).val (by
    rw [(O g).property, (O' g).property])
end Erdos821.P3Rare
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.

import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxUpperTail
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxUpperPointwise
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutMass

/- BrickAuxUpperMass -/
section

/-!
Adapted from our WeakChenLi2026S2SieveLower/CutMass.lean.
The divisor-sum transformation is that of PortWangSieveS1BaseCountLowerPremise/SieveLayers,
Goldbach-Proofs 535756d182695a46dcc52db63def774131db933d (Apache-2.0), from
logtrusoul's Dyadic2kLitRiNarrowStripSieve via FouvryIwaniec1983GoldbachUpperBound34over9.
-/

open Finset Dyadic2k.RI
open scoped Classical
open private Wang2.Cut.set_sum from Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutMass
noncomputable section
namespace EXBrick.Cut

theorem ordinary_mass (P : Finset ℕ) (D : ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Odd p) :
    oddTotientMass D (rosserArithmeticWeight P D true) =
      ∑ s ∈ P.powerset, upperRosserSetWeight D s * ∏ p ∈ s, 1 / ((p : ℝ) - 1) := by
  have hpr : ∀ p ∈ P, p.Prime := fun p h => (hP p h).1
  have hf (n : ℕ) (hn : rosserArithmeticWeight P D true n ≠ 0) :=
    rosserArithmeticWeight_support P D true hP hn
  rw [Wang2.Cut.set_sum P D _ hpr (fun n hn => ⟨(hf n hn).1,(hf n hn).2.1,(hf n hn).2.2.1⟩)]
  refine sum_congr rfl fun s hs => ?_
  rw [rosser_prod hpr (mem_powerset.mp hs)]

theorem pruned_mass (allow : Finset ℕ → Prop) (P : Finset ℕ) (D : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Odd p) :
    oddTotientMass D (weight allow P D) =
      ∑ s ∈ P.powerset, setWeight allow D s * ∏ p ∈ s, 1 / ((p : ℝ) - 1) := by
  have hpr : ∀ p ∈ P, p.Prime := fun p h => (hP p h).1
  have hf (n : ℕ) (hn : weight allow P D n ≠ 0) := weight_support allow P D hP hn
  rw [Wang2.Cut.set_sum P D _ hpr (fun n hn => ⟨(hf n hn).1,(hf n hn).2.1,(hf n hn).2.2.1⟩)]
  refine sum_congr rfl fun s hs => ?_
  rw [weight_prod hpr (mem_powerset.mp hs)]

/-- At the first rejected odd initial segment, the upper weight changes sign
and the remaining primes carry the ordinary lower weight. -/
theorem mass_eq (allow : Finset ℕ → Prop) (P : Finset ℕ) (D : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Odd p) :
    oddTotientMass D (weight allow P D) - oddTotientMass D (rosserArithmeticWeight P D true) =
      ∑ F ∈ P.powerset.filter (First allow D), lost P D F := by
  rw [← neg_sub, ordinary_mass P D hP, pruned_mass allow P D hP, ← sum_sub_distrib]
  simp_rw [← sub_mul]
  rw [sum_diff allow P D (fun p hp => (hP p hp).1), ← sum_neg_distrib]
  refine sum_congr rfl fun F hF => ?_
  obtain ⟨hs,hf⟩ := mem_filter.mp hF
  have hpf : ∀ p ∈ F, p.Prime := fun p h => (hP p (mem_powerset.mp hs h)).1
  have hr : ∀ p ∈ remain P F, p.Prime ∧ Odd p := fun p h => hP p (mem_filter.mp h).1
  rw [← sum_neg_distrib, lost, Wang2.Cut.ordinary_mass _ _ hr, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have hsub := mem_powerset.mp ht
  rw [hf.tail_weight hpf hsub, neg_mul, neg_neg, prod_union (remain_disjoint hsub),
    mul_left_comm]

end EXBrick.Cut
end

end

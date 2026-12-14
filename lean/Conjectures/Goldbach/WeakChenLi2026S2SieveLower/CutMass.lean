import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutTail

/-!
The exact density cost of cutting the lower Rosser tree.
The conversion of a divisor sum to a sum over prime subsets follows
PortWangSieveS1BaseCountLowerPremise/SieveLayers.lean, Goldbach-Proofs
535756d182695a46dcc52db63def774131db933d (Apache-2.0), from logtrusoul's
Dyadic2kLitRiNarrowStripSieve via FouvryIwaniec1983GoldbachUpperBound34over9.
-/

open Finset Dyadic2k.RI
open scoped Classical
open private Dyadic2k.RI.sum_divisors_eq_sum_primeFactors_powerset
  from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveLayers
noncomputable section
namespace Wang2.Cut

private theorem cost_eq {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (a : ℝ) :
    a / ((s.prod id).totient : ℝ) = a * ∏ p ∈ s, 1 / ((p : ℝ) - 1) := by
  have hp : 0 < ∏ p ∈ s, p := prod_pos fun p h => (hs p h).pos
  change a / ((∏ p ∈ s, p).totient : ℝ) = _
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.primeFactors_prod hs,
    Nat.div_self hp, one_mul, Nat.cast_prod, prod_div_distrib, prod_const_one]
  have hprod : (∏ p ∈ s, ((p - 1 : ℕ) : ℝ)) = ∏ p ∈ s, ((p : ℝ) - 1) := by
    refine prod_congr rfl fun p h => ?_
    rw [Nat.cast_sub (hs p h).pos, Nat.cast_one]
  rw [hprod, ← mul_div_assoc, mul_one]

private theorem set_sum (P : Finset ℕ) (D : ℕ) (f : ArithmeticFunction ℝ)
    (hP : ∀ p ∈ P, p.Prime)
    (hf : ∀ n, f n ≠ 0 → n ∈ (∏ p ∈ P, p).divisors ∧ Odd n ∧ n < D) :
    oddTotientMass D f =
      ∑ s ∈ P.powerset, f (s.prod id) * ∏ p ∈ s, 1 / ((p : ℝ) - 1) := by
  let W := ∏ p ∈ P, p
  have hpos : 0 < W := prod_pos fun p hp => (hP p hp).pos
  have hpf : W.primeFactors = P := Nat.primeFactors_prod hP
  have hsq : Squarefree W := by
    have h := Nat.squarefree_prod_primeFactors W
    rwa [hpf] at h
  have hd (n : ℕ) (h : f n ≠ 0) : n ∈ W.divisors ∩ oddModuli D := by
    obtain ⟨hW,hn,hl⟩ := hf n h
    have hn1 := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hW) hpos
    exact mem_inter.mpr ⟨hW,mem_filter.mpr ⟨mem_Icc.mpr ⟨hn1,hl.le⟩,hn⟩⟩
  have he (A : Finset ℕ) (ha : W.divisors ∩ oddModuli D ⊆ A) :
      (∑ n ∈ W.divisors ∩ oddModuli D, f n / n.totient) =
        ∑ n ∈ A, f n / n.totient := by
    apply sum_subset ha
    intro n _ hno
    have hz : f n = 0 := by_contra fun h => hno (hd n h)
    rw [hz, zero_div]
  rw [oddTotientMass, ← he _ inter_subset_right, he _ inter_subset_left,
    Dyadic2k.RI.sum_divisors_eq_sum_primeFactors_powerset hsq, hpf]
  refine sum_congr rfl fun s hs => cost_eq (fun p hp => hP p (mem_powerset.mp hs hp)) _

theorem ordinary_mass (P : Finset ℕ) (D : ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Odd p) :
    oddTotientMass D (rosserArithmeticWeight P D false) =
      ∑ s ∈ P.powerset, lowerRosserSetWeight D s * ∏ p ∈ s, 1 / ((p : ℝ) - 1) := by
  have hpr : ∀ p ∈ P, p.Prime := fun p h => (hP p h).1
  have hf (n : ℕ) (hn : rosserArithmeticWeight P D false n ≠ 0) :=
    rosserArithmeticWeight_support P D false hP hn
  rw [set_sum P D _ hpr (fun n hn => ⟨(hf n hn).1,(hf n hn).2.1,(hf n hn).2.2.1⟩)]
  refine sum_congr rfl fun s hs => ?_
  rw [rosser_prod hpr (mem_powerset.mp hs)]

theorem pruned_mass (allow : Finset ℕ → Prop) (P : Finset ℕ) (D : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Odd p) :
    oddTotientMass D (weight allow P D) =
      ∑ s ∈ P.powerset, setWeight allow D s * ∏ p ∈ s, 1 / ((p : ℝ) - 1) := by
  have hpr : ∀ p ∈ P, p.Prime := fun p h => (hP p h).1
  have hf (n : ℕ) (hn : weight allow P D n ≠ 0) := weight_support allow P D hP hn
  rw [set_sum P D _ hpr (fun n hn => ⟨(hf n hn).1,(hf n hn).2.1,(hf n hn).2.2.1⟩)]
  refine sum_congr rfl fun s hs => ?_
  rw [weight_prod hpr (mem_powerset.mp hs)]

/-- Every removed term has one first rejected even initial segment, and the primes
strictly below its last prime support an ordinary lower Rosser weight. -/
theorem mass_eq (allow : Finset ℕ → Prop) (P : Finset ℕ) (D : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Odd p) :
    oddTotientMass D (rosserArithmeticWeight P D false) - oddTotientMass D (weight allow P D) =
      ∑ F ∈ P.powerset.filter (First allow D), lost P D F := by
  rw [ordinary_mass P D hP, pruned_mass allow P D hP, ← sum_sub_distrib]
  simp_rw [← sub_mul]
  rw [sum_diff allow P D (fun p hp => (hP p hp).1)]
  refine sum_congr rfl fun F hF => ?_
  obtain ⟨hs,hf⟩ := mem_filter.mp hF
  have hpf : ∀ p ∈ F, p.Prime := fun p h => (hP p (mem_powerset.mp hs h)).1
  have hr : ∀ p ∈ remain P F, p.Prime ∧ Odd p := fun p h => hP p (mem_filter.mp h).1
  rw [lost, ordinary_mass _ _ hr, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have hsub := mem_powerset.mp ht
  rw [hf.tail_weight hpf hsub, prod_union (remain_disjoint hsub), mul_left_comm]

end Wang2.Cut
end

import Conjectures.Goldbach.Ogp14SecondUnion13.Part5Finish
import Conjectures.Goldbach.Ogp14SecondUnion13.Part5Torsion
import Conjectures.Goldbach.Ogp14SecondUnion13.Part5Overlap

-- Adapted for the second curve from Ogp14FirstUnion13 at 25b08373e.

open Finset Real Filter
open scoped Classical
noncomputable section
namespace SecondUnion
namespace Geometry

-- Part5Finish uses the first two moments of divisors in the class 5 mod 8.
-- Part5Torsion splits at X^(1/4+δ) between progressions and trace counting.
-- Part5Overlap bounds the index of the three common integral combinations.
set_option maxHeartbeats 800000 in
lemma cover (P : Fin 6 → E.Point) (hP : coords P) (T : Finset ℤ) (H : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ p ∈ window H X, exceptional P T X p →
      many X p ∨ torsion X p ∨ overlap P T X p ∨ whole P X p := by
  filter_upwards [compatible P T H,distinct T] with X hc hd
  intro p hp he
  obtain ⟨prime,Q,hQ,hbad⟩ := he
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨V,hV⟩ := basis_reduction P hP p hQ.1
  have eq := hc p hp Q hQ V hV
  by_contra! hn
  obtain ⟨hm,ht,ho,hw⟩ := hn
  have hchart (l : ℕ) (hl : l ∈ large (Pt p) (cutoff X)) : ∃ f : Pt p →+ ZMod l, chart l f :=
    Classical.byContradiction fun hn => ht ⟨prime,hQ.1,l,hl,hn⟩
  have small_loss (l : ℕ) (hl : l ∈ large (Pt p) (cutoff X)) :
      (losses T Q l).card ≤ 5 := by
    have hlp := (Nat.mem_primeFactors.mp (mem_filter.mp hl).1).1
    let : Fact l.Prime := ⟨hlp⟩
    obtain ⟨f,hf⟩ := hchart l hl
    apply five T Q V eq f hf _ (hd l (mem_filter.mp hl).2)
    exact Classical.byContradiction fun hn => hw ⟨l,hlp,(mem_filter.mp hl).2,prime,hQ.1,V,hV,hn⟩
  have van (l : ℕ) (hl : l ∈ large (Pt p) (cutoff X)) :
      vanishes V l (losses T Q l) := by
    let : Fact l.Prime := ⟨(Nat.mem_primeFactors.mp (mem_filter.mp hl).1).1⟩
    obtain ⟨f,hf⟩ := hchart l hl
    refine ⟨f,hf,fun t h => ?_⟩
    have ht := mem_filter.mp h
    rw [← eq t ht.1]
    exact killed f hf _ ht.2
  apply hbad
  refine ⟨le_of_not_gt (fun hn => hm ⟨prime,hQ.1,hn⟩),small_loss,?_⟩
  intro l hl m hml hne
  refine pair _ _ (small_loss l hl) (small_loss m hml) ?_
  by_contra! h
  exact ho ⟨prime,hQ.1,V,hV,l,hl,m,hml,hne,_,filter_subset _ _,_,filter_subset _ _,
    h,van l hl,van m hml⟩

end Geometry

open SecondUnion.Geometry in
theorem geometric_bound (P : Fin 6 → E.Point) (hP : coords P) (hi : Independent P)
    (T : Finset ℤ) (hT : T.card = 13) (H : ℝ) (hH : 0 < H) :
    ∀ᶠ X : ℕ in atTop, mass H X (exceptional P T X) ≤ 0.002 * H + mass H X (whole P X) := by
  filter_upwards [many_bound H hH,torsion_bound H hH,overlap_bound P hP hi T hT H hH,
    cover P hP T H] with X hm ht ho hc
  have bound : mass H X (exceptional P T X) ≤ mass H X (many X) + mass H X (torsion X) +
      mass H X (overlap P T X) + mass H X (whole P X) := by
    simp only [mass,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have := wpos hp
    specialize hc p hp
    split_ifs <;> first | linarith | tauto
  linarith only [hm,ht,ho,bound]

end SecondUnion
end

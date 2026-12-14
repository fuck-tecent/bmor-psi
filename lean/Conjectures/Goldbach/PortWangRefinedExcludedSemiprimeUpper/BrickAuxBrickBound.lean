import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickSieve

/- BrickAuxBrickBound -/
section

/-!
Count candidate points with an upper sieve. The centered kernel identity
adapts the Goldbach-Proofs contributors' price_sum from
PortWangSieveSbbSameBandPairLowerPremise.CountSaving (Apache-2.0).
Moduli sharing factors with the point are charged separately.
-/

open Finset Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Weight assess save)
open scoped Classical
namespace EXBrick.Brick

private lemma odd_price {k L : ℕ} (s : BB.Blocks.Site k L) {w : Weight}
    (hw : Wang2.Pack.Unit L w) :
    BB.Count.Price k w = ∑ d ∈ Icc 1 (2^k), w d / d.totient := by
  refine sum_subset (filter_subset Odd (Icc 1 (2^k : ℕ))) fun d hd hn => ?_
  have he : w d = 0 := by
    by_contra hh
    exact hn (mem_filter.mpr ⟨hd,hw.odd s.even d hh⟩)
  rw [he,zero_div]

private lemma test_bound {k L : ℕ} (s : BB.Blocks.Site k L)
    {w : Weight} {C : ℝ} (hw : Cert k L w C) (m : ℕ)
    (hd : defectSum (2^k) m w ≤ 0.0001 * brPrice L) :
    testSum k L m w ≤ (C+0.0001) * brPrice L +
      ∑ d ∈ Icc 1 (2^k), w d * hbKernel L d m := by
  have h : (∑ d ∈ Icc 1 (2^k), w d *
      (if m.Coprime d then (d.totient : ℝ)⁻¹ else 0)) ≤
      BB.Count.Price k w + defectSum (2^k) m w := by
    rw [odd_price s hw.unit, defectSum, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun d _ => ?_
    by_cases hm : m.Coprime d
    · rw [ite_eq_left hm,ite_eq_right (not_not_intro hm),add_zero,div_eq_mul_inv]
    · rw [ite_eq_right hm, mul_zero, ite_eq_left hm, ← add_div]
      exact div_nonneg (by linarith only [neg_le_abs (w d)]) (Nat.cast_nonneg _)
  simp only [testSum, hbKernel, mul_sub, sum_sub_distrib]
  linarith only [h,hw.price,hd]

theorem candidates_bound {k L r : ℕ} (s : BB.Blocks.Site k L) (b : Brick r)
    {w : Weight} {C : ℝ} (hw : Cert k L w C)
    (hd : ∀ q ∈ b.points L, defectSum (2^k) (val q) w ≤ 0.0001 * brPrice L)
    (a : ℕ) (he : |b.bill (2^k) L w| ≤ save (2^k) a) :
    ((b.candidates L).card:ℝ) ≤ (C+0.0001)*brPrice L*((b.points L).card:ℝ) + save (2^k) a := by
  have hv (q : Fin r → ℕ) (hq : q ∈ b.points L) : val q ≠ L := by
    have hcop : L.Coprime (val q) :=
      Nat.Coprime.prod_right fun i _ => (mem_filter.mp (Fintype.mem_piFinset.mp hq i)).2.2
    intro h
    rw [h,Nat.Coprime,Nat.gcd_self] at hcop
    have := s.big
    omega
  calc
    _ = ∑ _ ∈ b.candidates L, (1:ℝ) := by simp
    _ ≤ ∑ q ∈ b.candidates L, testSum k L (val q) w := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨_,hlt,hp,hb⟩ := mem_filter.mp hq
      exact hw.hit _ hlt hp hb
    _ ≤ ∑ q ∈ b.points L, testSum k L (val q) w :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q hq _ => hw.point _ (hv q hq)
    _ ≤ ∑ q ∈ b.points L, ((C+0.0001) * brPrice L +
        ∑ d ∈ Icc 1 (2^k), w d * hbKernel L d (val q)) :=
      sum_le_sum fun q hq => test_bound s hw _ (hd q hq)
    _ = (C+0.0001)*brPrice L*((b.points L).card:ℝ) + b.bill (2^k) L w := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm ((b.points L).card:ℝ),sum_comm]
      simp only [bill,assess,err,mul_sum]
    _ ≤ _ := add_le_add_right (le_trans (le_abs_self _) he) _

end EXBrick.Brick

end

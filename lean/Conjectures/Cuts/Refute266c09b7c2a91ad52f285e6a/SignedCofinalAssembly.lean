import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ExactMaskSpecialization
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.CofinalRefuteBridge
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.AsymptoticMaskBudget
import Mathlib.Tactic.Linarith

open Filter Finset Set
open scoped Interval
namespace SignedArcs

theorem cofinal_frozen_witness_of_annular
    (J : ℝ) (hJ : 0<J) (k : ℕ)
    (h : ∃ᶠ N : ℕ in atTop, ∃ K : ℝ, ∃ F : Finset ℤ,
      let X := (N:ℝ)
      let Q := ⌊(Real.log X)^1000⌋₊
      Real.exp ((Real.log X)^(1/5:ℝ)/2)≤K ∧
      K≤Real.exp ((Real.log X)^(1/5:ℝ)) ∧
      X/K^(1/10:ℝ)≤(F.card:ℝ) ∧
      ∀ n∈F, 0≤n ∧ Even n.toNat ∧ 9*N≤10*n.toNat ∧ 10*n.toNat≤11*N ∧
        (grownAnnulus (windowLogPrimeSum FrozenPeakWeight.wc X) (smallArc X Q) (grownArc X K) n).re ≤
          -J*X/(Real.log (Real.log X))^k) :
    ∃ᶠ N : ℕ in atTop, ∃ n : ℕ, Even n ∧ 9*N≤10*n ∧ 10*n≤11*N ∧
      (frozenSignedPeak N n).re ≤ -(J/2)*(N:ℝ)/(Real.log (Real.log N))^(k:ℝ) := by
  obtain ⟨A,B,hA,hB,hA',hB'⟩ := frozen_wc_bounds
  have hw : ContDiff ℝ 1 FrozenPeakWeight.wc := FrozenPeakWeight.wc_smooth.of_le (by norm_num)
  have w0 : FrozenPeakWeight.wc 0 = 0 := by
    unfold FrozenPeakWeight.wc
    rw [FrozenPeakWeight.w_zero_of_outside (Or.inl (by norm_num)),Complex.ofReal_zero]
  have w1 : FrozenPeakWeight.wc 1 = 0 := by
    unfold FrozenPeakWeight.wc
    rw [FrozenPeakWeight.w_zero_of_outside (Or.inr (by norm_num)),Complex.ofReal_zero]
  have hb := tendsto_natCast_atTop_atTop.eventually
    (eventual_cofinal_mask_budget A B (J/4) hA hB (by positivity) k)
  apply (h.and_eventually hb).mono
  intro N hh
  obtain ⟨⟨K,F,hL,hU,hCard,hAneg⟩,hb⟩ := hh
  let X := (N:ℝ)
  let Q := ⌊Real.log X ^ (1000:ℕ)⌋₊
  let b := X/K^(1/8:ℝ)
  let Kneg := (J/2)*X/(Real.log (Real.log X))^k
  obtain ⟨hb0,hsep,hbudget,hsmall,htiny⟩ := hb.2 K (F.card:ℝ) hL hU hCard
  have hK : (0:ℝ)<K := (Real.exp_pos _).trans_le hL
  have hneg : ∀ n∈F,
      (grownAnnulus (windowLogPrimeSum FrozenPeakWeight.wc X) (smallArc X Q) (grownArc X K) n).re ≤ -Kneg-2*b := by
    intro n hn
    have hN := (hAneg n hn).2.2.2.2
    apply hN.trans
    change b≤J/4*X/(Real.log (Real.log X))^k at htiny
    calc
      _ = -(J/2*X/(Real.log (Real.log X))^k)-2*(J/4*X/(Real.log (Real.log X))^k) := by
        change -J*X/(Real.log (Real.log X))^k = _
        ring
      _ ≤ _ := by dsimp only [Kneg]; linarith only [htiny]
  obtain ⟨n,hn,hfn⟩ := mask_peak_estimate FrozenPeakWeight.wc Q F hb.1 hK hsep
    hA hB hb0 hw w0 w1 hA' hB' hbudget hsmall hneg
  obtain ⟨hn0,he,hlo,hhi,_⟩ := hAneg n hn
  refine ⟨n.toNat,he,hlo,hhi,?_⟩
  rw [mask_peak_frozen_eq, Int.toNat_of_nonneg hn0, Real.rpow_natCast]
  simpa only [Q,X,Kneg,neg_div,neg_mul] using hfn

end SignedArcs

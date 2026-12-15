import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportBudget

/- MainEstimate -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- The input to the remaining low-frequency problem is independent of
the additive twist in the original correlation and of the Mobius function. -/
def JointData (n d e r u : ℕ) (M L a b h : R3) (S : Finset R3) : Prop :=
  ∃ (I : Finset R3) (J : Finset MonicPair3) (c : R3 → MonicPair3 → ℂ) (A α : ℝ),
    (∀ p ∈ I, Irreducible p ∧ p.natDegree = r ∧ AxisSigns M L p ∧ ¬p ∣ M*L*h) ∧
    (∀ p ∈ I, p.Monic) ∧ I.card ≤ 3^r ∧
    (∀ p ∈ I, ∀ z ∈ J, c p z ≠ 0 → ShortBands n d e r M L p h z) ∧
    BoxControl n r S I M L a b (pairMixture J c) A ∧
    (∑ p ∈ I, ∑ z ∈ J, c p z = 1) ∧
    A*3^r ≤ 3^u ∧ 0 ≤ α ∧ α*3^r ≤ 3^u ∧
    ∀ χ : AddChar (V3 (n-d-e)) ℂ,
      (∃ q : R3, q ≠ 0 ∧ q.natDegree ≤ 6*(r/1000) ∧ ∀ x : V3 (n-d-e),
        (∃ v : R3, v.degree < dualLength r (Window.m n d e r) (r/1000) ∧
          x.val = q*v) → χ x = 1) →
      ‖∑ p ∈ I, ∑ z ∈ J, c p z * dualRemainder p M L a b z χ‖ ≤ α

variable {n d e r k l : ℕ} {S : Finset R3} {M L a b h : R3} {mu : R3 → ℤ} {ψ : R3 → ℂ}

theorem mainEstimate (H : Window n d e r) (hr : 100 ≤ r)
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e)
    (hmu : IsMobius3 mu) (hψ₀ : ψ 0 = 1) (hψ : ∀ u v, ψ (u+v) = ψ u*ψ v)
    (hu : ∀ u, ‖ψ u‖ = 1) (he : M.natDegree = e) (hL : L.natDegree = d)
    (hab : M*b-L*a=h) (hh : IsCoprime (M*L) h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e)
    (hk : 2*n + 2*r ≤ k*(r/2)) (hl : 0 < l) (hn : 2*Window.m n d e r ≤ l*(r/10))
    (hc₁ : k ≤ 3^(n/mainDen k l))
    (hc₂ : shortCostConst k l + k ≤ 3^(n/mainDen k l))
    (hpos : 1 ≤ n/mainDen k l)
    (hd : JointData n d e r (n/mainDen k l) M L a b h S) :
    AxisEstimate (n-d-e) S mu M L a b ψ
      (3*(3:ℝ)^(-((mainDen k l:ℝ)⁻¹ * n))) := by
  let _ := boxFintype (n-d-e)
  obtain ⟨I,J,c,A,α,hi,hmon,hI,hs,wc,hc,hA,hal,hα,hdual⟩ := hd
  obtain ⟨hgain,hrate⟩ := mainGain H hk hl rfl
  have hdiv : 2*n/r ≤ 3^(n/mainDen k l) := by
    have hb : 2*n ≤ k*r :=
      (show 2*n ≤ k*(r/2) by omega).trans (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))
    exact (Nat.div_le_div_right hb).trans ((Nat.mul_div_cancel _ H.pos).le.trans hc₁)
  have heng := axisEnergy H.pos (t := r/1000) (u := n/mainDen k l)
    (by omega) (by omega) hI hdiv wc.nonneg hal hA hα
  have hbudget := shortToEnergy hI hgain wc.nonneg hA hc₂
  have hae := axis_from_bands H hr hS hmu hψ₀ hψ hu he hL hi hab hh hf hk hl hn hmon
    (by omega : 6*(r/1000)+3 ≤ r) hs wc hc hdual heng hbudget
  exact hae.mono (by positivity) (axisRate_real (mainDen_pos k l) n)

end Chowla02

/- Local source credit: Chowla02, Task02Reduction.lean. The proof text is included here. -/

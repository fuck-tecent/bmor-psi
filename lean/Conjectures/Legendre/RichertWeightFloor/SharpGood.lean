import Conjectures.Legendre.RichertWeightFloor.BilinearScales
import Conjectures.Legendre.RichertWeightFloor.SharpTransfer
import Conjectures.Legendre.RichertWeightFloor.Bilinear

section SharpGoodCorePart

open Finset Filter

namespace LegendreFloor
noncomputable section

def SharpGood (τ : ℝ) (J : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ f g : ArithmeticFunction ℝ,
    (∀ m : ℕ, |f m| ≤ (m.divisors.card : ℝ) ^ J) →
    (∀ m : ℕ, |g m| ≤ (m.divisors.card : ℝ) ^ J) →
    (∀ m k : ℕ, f m ≠ 0 → g k ≠ 0 → Bilinear.Good τ (X n) m k) →
      |∑ d ∈ Ioc 0 (edge n), (f*g) d * sharpRem n d| ≤
        (n : ℝ) * X n ^ (-δ)

end
end LegendreFloor

end SharpGoodCorePart

section SharpGoodPart

open Finset Filter IwaniecLaborde

namespace LegendreFloor

theorem sharp_good_of_smooth (τ ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1/1000) (J : ℕ)
    (h : Bilinear.SmoothBound τ ε J) : SharpGood τ J := by
  obtain ⟨δ,hδ,C,hC,X₀,_,hbound⟩ := h
  let σ : ℝ := ε / 2
  have hσ0 : 0 < σ := half_pos hε0
  have hσ : σ < 1/100 := by unfold σ; linarith
  let r : ℕ := ⌈4 / ε⌉₊ + 4
  have hr : 1 ≤ r := by unfold r; omega
  obtain ⟨γ,hγ,hsharp⟩ := sharp_transfer hδ hσ0 hσ hC r hr
  refine ⟨γ,hγ,?_⟩
  filter_upwards [sharp_lengths hσ0 hσ, mass_product J (σ/2) (half_pos hσ0),
    hsharp, X_tendsto.eventually_ge_atTop X₀] with n hl hm hs hn
  intro f g hf hg hgood
  have hs' := hs (edge n) (⇑(f*g)) 1 zero_le_one (hm f g hf hg)
  rw [one_mul] at hs'
  refine hs' ?_
  intro x hxl hxu
  have hx0 : X n / 2 ≤ X n := by linarith [hl.1]
  obtain ⟨hy1, hy2, _⟩ := hl.2.2 x hxl hxu
  rw [show 2 * σ = ε by unfold σ; ring] at hy1
  rw [mul_one]
  exact hbound (X n) x _ (edge n) f g hn (hx0.trans hxl) (hxu.trans hl.2.1)
    (hx0.trans (X_le_edge n)) hl.2.1 hy1 hy2 hf hg hgood

theorem sharp_good (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1/1000) (J : ℕ) :
    SharpGood τ J :=
  sharp_good_of_smooth τ (τ / 200) (by positivity) (by linarith) J
    (Bilinear.smoothBound τ (τ / 200) hτ0 hτ1 (by positivity) (by linarith) J)

end LegendreFloor

end SharpGoodPart

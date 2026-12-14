import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.ShortBoxes
import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.Tiling
open Finset
namespace Estermann
noncomputable section

theorem long_boxes (f : ℕ) (hf : 0 < f) (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ q L H a b : ℕ, 0 < q →
      |boxError q f L H a b| ≤ (1 + ((H-L:ℕ):ℝ)/q)*A*(q:ℝ)^(1/2+δ:ℝ) := by
  obtain ⟨A,hA,hs⟩ := short_boxes f hf δ hδ
  refine ⟨A,hA,?_⟩
  intro q L H a b hq
  by_cases hLH : L ≤ H
  · let F := rowError q f a b
    let V := A*(q:ℝ)^(1/2+δ:ℝ)
    have hV : 0 ≤ V := by dsimp [V]; positivity
    have h := tile_rows F (base:=L) (N:=H-L) hq V 0 hV (by
      intro l d _ _ hd
      simpa only [zero_mul,add_zero,F,V,boxError] using hs q l (l+d) a b hq (by omega))
    rw [show L+(H-L)=H by omega,zero_mul,add_zero] at h
    have hdR : (↑((H-L)/q):ℝ) ≤ ((H-L:ℕ):ℝ)/q := by
      apply (le_div_iff₀ (Nat.cast_pos.mpr hq)).mpr
      exact_mod_cast Nat.div_mul_le_self (H-L) q
    calc
      _ ≤ _ := h
      _ ≤ (1+((H-L:ℕ):ℝ)/q)*V := mul_le_mul_of_nonneg_right (by linarith) hV
      _ = _ := by dsimp [V]; ring
  · have hE : Ioc L H = ∅ := by simp [Finset.Ioc_eq_empty_of_le (by omega : H ≤ L)]
    simp only [boxError,hE,sum_empty,abs_zero]
    positivity

end
end Estermann

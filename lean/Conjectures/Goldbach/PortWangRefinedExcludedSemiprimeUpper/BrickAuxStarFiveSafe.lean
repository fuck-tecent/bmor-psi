import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarFiveCharge
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarFiveRoom
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarFiveCheck

/- BrickAuxStarFiveSafe -/
section

/-! A valid cell bounds the gap at each failed five-factor configuration.
The two early exits describe empty cells under the strict gap condition. -/
namespace EXBrick.Star.Five

theorem valid_sound {lo : ℕ → ℕ} {i j k l m : ℕ} {a b c d t : ℝ}
    (hv : valid lo i j k l m = true)
    (ha : mem lo i a) (hb : mem lo j b) (hc : mem lo k c) (hd : mem lo l d)
    (hf : fail a b c d t) :
    0.5949-a-b-c-d-3*t ≤ ((m % 2048:ℕ):ℝ)/800*t := by
  simp only [valid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
  rcases hv.2 with ((hu | hl) | hok) | hs
  · obtain ⟨_,_,_,_,_,_,hΔ,hgap,_⟩ := hf
    have hu' : (594900 : ℝ) ≤ 113820 + (lo i : ℝ) + lo j + lo k + lo l := by
      exact_mod_cast (show 594900 ≤ 113820 + lo i + lo j + lo k + lo l by
        unfold U at hu
        omega)
    linarith only [hu',ha.1,hb.1,hc.1,hd.1,hΔ,hgap]
  · obtain ⟨_,_,_,_,htd,_,hΔ,hgap,_⟩ := hf
    have hl' : 9 * (lo (l+1) : ℝ) ≤ 2 * ((L lo i j k l : ℝ) + 56910) := by
      exact_mod_cast hl
    have hcase : L lo i j k l = 113820 ∨
        L lo i j k l + lo (i+1) + lo (j+1) + lo (k+1) + lo (l+1) = 594900 := by
      unfold L
      omega
    rcases hcase with h | h
    · rw [h] at hl'
      push_cast at hl'
      linarith only [hl',hd.2,htd,hΔ,hgap]
    · have he : (L lo i j k l : ℝ) + lo (i+1) + lo (j+1) + lo (k+1) + lo (l+1) = 594900 := by
        exact_mod_cast h
      linarith only [hl',he,ha.2,hb.2,hc.2,hd.2,htd,hgap]
  · exact cap_sound hok ha hb hc hd hf
  · by_contra! hgt
    obtain ⟨_,_,_,_,htd,ht,hΔ,_,hbad⟩ := hf
    have bit (n : ℕ) : n % 2 ≤ 1 := by omega
    obtain ⟨hz,hroom⟩ := safe_sound ha hb hc hd htd hgt.le
      (bit _) (bit _) (bit _) (bit _) hs
    exact hbad (room_fits (bit _) (bit _) (bit _) (bit _) hz
      (by linarith only [ht]) hΔ hroom)

end EXBrick.Star.Five

end

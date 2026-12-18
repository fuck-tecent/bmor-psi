import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Reduction
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Mix
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Long

/- 
SPDX-License-Identifier: Apache-2.0
Adapted from gfhdhytghd and contributors, Goldbach-Proofs
PortWangRefinedExcludedSemiprimeUpper/Bilinear.lean at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b.
The factor exponent is 717/1000. The dyadic sides now run from
0.415 through 0.585 to include the enlarged strip.
-/

/- Bilinear -/
section

/-! Either of the two interval sums can supply the middle prime or
Möbius factor. When neither supplies one, both have a long smooth factor. -/
open Filter BB.Blocks
open Wang2.Pack (Weight clean)
open private Wedge717.tame_smooth Wedge717.tame_mang Wedge717.tame_theta from Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Reduction
open Wang2.Pack (save)
namespace Wedge717

theorem theta_of_pieces (J p : ℕ)
    (h : ∀ᶠ k : ℕ in atTop, ∀ L, Site k L → ∀ w, BB.Pack.Ready k L J w →
      ∀ a b c d, Rect (2^k) L a b c d → ∀ F G, Piece (2^k) L F → Piece (2^k) L G →
        |action (2^k) L w (cut a b F * cut c d G)| ≤ save (2^k) (p+8)) :
    ThetaBound J p := by
  filter_upwards [h,reduce J p,reduce J (p+4),
    logs.eventually_ge_atTop 16] with k hb h₁ h₂ hl L site w hw a b c d rect
  refine h₁ L site w hw a b c d rect _ (theta_single hl) fun F hF => ?_
  rw [mul_comm]
  refine h₂ L site w hw c d a b rect.flip _ (piece_single hl hF) fun G hG => ?_
  rw [mul_comm]
  exact hb L site w hw a b c d rect F G hF hG

private lemma priced_or_long {H L p a b c d : ℕ} {w F W : Weight}
    (hl : 16 ≤ Real.log H) (hp : Piece H L F) (hw : Single H c d W)
    (hk : ∀ i : Kind, Price H L p w a b c d (centralLeaf H L i))
    (ht : Price H L p w a b c d (midTheta H L)) :
    (F = w1 H L ∨ F = w2 H L) ∨
      |action H L w (cut a b F * W)| ≤ save H p := by
  have h : 1 ≤ Real.log H := by linarith
  have tμ := Wedge717.tame_smooth L 0 (low H) (basic_tame h .mob)
  have tΛ := Wedge717.tame_smooth L 0 (low H) (Wedge717.tame_mang H)
  have tU : Tame H 1 0 (clean L (basic .plain)) := (basic_tame h .plain).kept _
  rcases hp with rfl | rfl | rfl | rfl | hlong
  · exact .inr (hk .loga _ _ (tμ.increase h (by decide) (by decide)) hw)
  · exact .inr (hk .plain _ _ (tΛ.mul tμ) hw)
  · exact .inr (hk .mob _ _ (tU.mul (Wedge717.tame_smooth L (low H) H (Wedge717.tame_theta H))) hw)
  · exact .inr (ht _ _ (tU.mul (Wedge717.tame_smooth L (high H) H (basic_tame h .mob))) hw)
  · exact .inl hlong

theorem theta_bound (J p : ℕ) : ThetaBound J p := by
  apply theta_of_pieces
  filter_upwards [kind_price J (p+8), prime_price J (p+8), long_price J (p+8),
    logs.eventually_ge_atTop 16] with k hk ht hw hl L s w h a b c d r F G hF hG
  have hlog : 16 ≤ Real.log ((2^k:ℕ):ℝ) := hl
  rcases priced_or_long hlog hF (piece_single hlog hG)
      (hk L s w h a b c d r) (ht L s w h a b c d r) with h1 | h1
  · rcases priced_or_long hlog hG (piece_single hlog hF)
        (hk L s w h c d a b r.flip) (ht L s w h c d a b r.flip) with h2 | h2
    · exact hw L s w h a b c d r F G h1 h2
    · rw [mul_comm]; exact h2
  · exact h1

end Wedge717

end

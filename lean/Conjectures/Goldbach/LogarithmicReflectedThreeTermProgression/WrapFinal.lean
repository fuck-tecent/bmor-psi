import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.WrapShapes
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.ReflectedWindow
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.DecoupleLift

/-! Sum the two reflected estimates over the finitely many short-coordinate choices. -/

namespace ShortAP
open Finset Filter Decouple Directional Wrap

theorem separated_P (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in atTop, ∀ {q a b N₀ : ℕ} [NeZero q] {E : Finset ℕ} {ν : ℤ → ℝ},
       Sample X C q a b N₀ E → 100 * H X ≤ X → Sieve X ν → ∀ z : ZMod q,
       |separated (windows X b E) (wt X ν) (F X) (formsP z)| ≤ ε := by
  let δ := ε / (60 * 4^4)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [lift_P (C+2) hδ] with X h
  intro q a b N₀ _ E ν hs hH hν z
  have p := hs.zoneP hH z
  have m := hs.zoneM hH
  refine (separated_le (layoutP z) (δ := 60 * δ) ?_).trans ?_
  · intro t mask _ hn
    have hA := bounded_shift (layoutP z).smallA t.1
    have hB := bounded_shift (layoutP z).smallB t.2
    have aL := linear_shift linear_pA q t.1
    have bL := linear_shift linear_pB q t.2
    have hp := h hs.prime hs.lower hs.upper (lift_p q t) aL bL hA hB hν
      p.longJ p.longY p.boundsJ p.boundsY p.boundsNY p.cover hs.intE_many hs.intE_abs
    have hm := h hs.prime hs.lower hs.upper (neg_p (lift_p q t)) (linear_neg aL)
      (linear_neg bL) (bounded_neg hA) (bounded_neg hB) hν
      m.longJ m.longY m.boundsJ m.boundsY m.boundsNY m.cover hs.intE_many hs.intE_abs
    exact reflected_window hs hH hν hδ z hA hB hp hm mask hn
  · exact le_of_eq (by unfold δ; ring)

theorem separated_T (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in atTop, ∀ {q a b N₀ : ℕ} [NeZero q] {E : Finset ℕ} {ν : ℤ → ℝ},
       Sample X C q a b N₀ E → 100 * H X ≤ X → Sieve X ν → ∀ z : ZMod q,
       |separated (windows X b E) (wt X ν) (F X) (formsT z)| ≤ ε := by
  let δ := ε / (60 * 4^6)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [lift_T (C+2) hδ] with X h
  intro q a b N₀ _ E ν hs hH hν z
  have p := hs.zoneP hH z
  have m := hs.zoneM hH
  refine (separated_le (layoutT z) (δ := 60 * δ) ?_).trans ?_
  · intro t mask _ hn
    have hA := bounded_shift (layoutT z).smallA t.1
    have hB := bounded_shift (layoutT z).smallB t.2
    have aL := linear_shift linear_tA q t.1
    have bL := linear_shift linear_tB q t.2
    have hp := h hs.prime hs.lower hs.upper (lift_t q t) aL bL hA hB hν
      p.longJ p.longY p.boundsJ p.boundsY p.boundsNY p.cover hs.intE_many hs.intE_abs
    have hm := h hs.prime hs.lower hs.upper (neg_t (lift_t q t)) (linear_neg aL)
      (linear_neg bL) (bounded_neg hA) (bounded_neg hB) hν
      m.longJ m.longY m.boundsJ m.boundsY m.boundsNY m.cover hs.intE_many hs.intE_abs
    exact reflected_window hs hH hν hδ z hA hB hp hm mask hn
  · exact le_of_eq (by unfold δ; ring)

end ShortAP

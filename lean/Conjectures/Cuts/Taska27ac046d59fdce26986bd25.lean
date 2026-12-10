import Mathlib
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.CoreMath2
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Mod04
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Mod0812
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Mod16
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Mod20
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Mod24
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Mod2832
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Mod3640
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Mod4860
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Mod44
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Mod52
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Mod56
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Mod7284
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Mod64
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Mod68
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Mod80
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Mod96
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Mod76
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Mod88
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Mod92
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Mod100
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Mod104

private theorem mul4_cases {q : ℕ} (h3 : 3 ≤ q) (h105 : q ≤ 105) (heven : Even q) (hno : ¬Odd (q / 2)) :
    q = 4 ∨ q = 8 ∨ q = 12 ∨ q = 16 ∨ q = 20 ∨ q = 24 ∨ q = 28 ∨ q = 32 ∨ q = 36 ∨ q = 40 ∨ q = 44 ∨ q = 48 ∨ q = 52 ∨ q = 56 ∨ q = 60 ∨ q = 64 ∨ q = 68 ∨ q = 72 ∨ q = 76 ∨ q = 80 ∨ q = 84 ∨ q = 88 ∨ q = 92 ∨ q = 96 ∨ q = 100 ∨ q = 104 := by
  have h2 : q % 2 = 0 := Nat.even_iff.mp heven
  have h4 : (q / 2) % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one (q / 2) with h | h
    · exact h
    · exact absurd (Nat.odd_iff.mpr h) hno
  omega

theorem Conjectures.Cuts.Taska27ac046d59fdce26986bd25 : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → ¬Odd (x1 / (2 : ℕ)) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → x3 ≤ (10 : ℕ) ^ (11 : ℕ) → |∑ x13 ∈ Finset.range (x3 + (1 : ℕ)) with x13 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x13 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) := by
  intro q a x h3 h105 heven hno ha hc hx10 _hx12 hx11
  have hlog : (0 : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
  rcases mul4_cases h3 h105 heven hno with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (A27AMod04.bound_q4 ha hc hx10 hx11).trans (le_add_of_nonneg_right hlog)
  · exact (A27AMod0812.bound_q8 ha hc hx10 hx11).trans (le_add_of_nonneg_right hlog)
  · exact (A27AMod0812.bound_q12 ha hc hx10 hx11).trans (le_add_of_nonneg_right hlog)
  · exact (A27AMod16.bound_q16 ha hc hx10 hx11).trans (le_add_of_nonneg_right hlog)
  · exact (A27AMod20.bound_q20 ha hc hx10 hx11).trans (le_add_of_nonneg_right hlog)
  · exact (A27AMod24.bound_q24 ha hc hx10 hx11).trans (le_add_of_nonneg_right hlog)
  · exact (A27AMod2832.bound_q28 ha hc hx10 hx11).trans (le_add_of_nonneg_right hlog)
  · exact (A27AMod2832.bound_q32 ha hc hx10 hx11).trans (le_add_of_nonneg_right hlog)
  · exact (A27AMod3640.bound_q36 ha hc hx10 hx11).trans (le_add_of_nonneg_right hlog)
  · exact (A27AMod3640.bound_q40 ha hc hx10 hx11).trans (le_add_of_nonneg_right hlog)
  · exact (A27AMod44.bound_q44 ha hc hx10 hx11).trans (le_add_of_nonneg_right hlog)
  · exact (A27AMod4860.bound_q48 ha hc hx10 hx11).trans (le_add_of_nonneg_right hlog)
  · exact (A27AMod52.bound_q52 ha hc hx10 hx11).trans (le_add_of_nonneg_right hlog)
  · exact (A27AMod56.bound_q56 ha hc hx10 hx11).trans (le_add_of_nonneg_right hlog)
  · exact (A27AMod4860.bound_q60 ha hc hx10 hx11).trans (le_add_of_nonneg_right hlog)
  · exact (A27AMod64.bound_q64 ha hc hx10 hx11).trans (le_add_of_nonneg_right hlog)
  · exact (A27AMod68.bound_q68 ha hc hx10 hx11).trans (le_add_of_nonneg_right hlog)
  · exact (A27AMod7284.bound_q72 ha hc hx10 hx11).trans (le_add_of_nonneg_right hlog)
  · exact (A27AMod76.bound_q76 ha hc hx10 hx11).trans (le_add_of_nonneg_right hlog)
  · exact (A27AMod80.bound_q80 ha hc hx10 hx11).trans (le_add_of_nonneg_right hlog)
  · exact (A27AMod7284.bound_q84 ha hc hx10 hx11).trans (le_add_of_nonneg_right hlog)
  · exact (A27AMod88.bound_q88 ha hc hx10 hx11).trans (le_add_of_nonneg_right hlog)
  · exact (A27AMod92.bound_q92 ha hc hx10 hx11).trans (le_add_of_nonneg_right hlog)
  · exact (A27AMod96.bound_q96 ha hc hx10 hx11).trans (le_add_of_nonneg_right hlog)
  · exact (A27AMod100.bound_q100 ha hc hx10 hx11).trans (le_add_of_nonneg_right hlog)
  · exact (A27AMod104.bound_q104 ha hc hx10 hx11).trans (le_add_of_nonneg_right hlog)

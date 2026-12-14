import Conjectures.LonelyRunner.SparseElevenBinaryGrid.Phase
import Conjectures.LonelyRunner.SparseElevenBinaryGrid.Triple

namespace SGrid

lemma pairReal {h : ℕ} [NeZero h] {a b : ℕ} {c d : ℤ → ℂ} {u v : ℝ}
    (hs : Sep (a:ZMod h) b) (φ ψ : ℚ)
    (hc : ∀ k, c (-k) = star (c k)) (hd : ∀ k, d (-k) = star (d k))
    (cz : c 0 = (u:ℂ)) (dz : d 0 = (v:ℂ)) :
    (∑ l : ZMod h, poly c ((φ:ℝ)+(l.val:ℝ)*a/h) * poly d ((ψ:ℝ)+(l.val:ℝ)*b/h)) =
      u*v*h := by
  have hz : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne h)
  apply (div_eq_iff hz).mp
  have eq := pair_mean hs (twist c φ) (twist d ψ)
  dsimp only at eq
  rw [twist_zero, twist_zero, cz, dz, ← Complex.ofReal_mul] at eq
  apply Eq.trans _ (congrArg Complex.re eq)
  apply meanR_re
  intro l
  rw [Complex.ofReal_mul,twist_series a φ c hc,twist_series b ψ d hd]

lemma tripleReal {h : ℕ} [NeZero h] {a b e : ℕ} {c : ℤ → ℂ}
    (hs : Sep (a:ZMod h) b) (ht : Sep (a:ZMod h) e) (hr : Sep (b:ZMod h) e)
    (φ ψ ω : ℚ) (hc : ∀ k, c (-k) = star (c k))
    (hb : (∑ k ∈ Finset.Icc (-189 : ℤ) 189, ‖c k‖^3) ≤ 31/4000) :
    (∑ l : ZMod h, poly c ((φ:ℝ)+(l.val:ℝ)*a/h) * poly c ((ψ:ℝ)+(l.val:ℝ)*b/h) *
      poly c ((ω:ℝ)+(l.val:ℝ)*e/h)) ≤ 31/4000*h := by
  have hz : 0 < (h : ℝ) := Nat.cast_pos.mpr (NeZero.pos h)
  apply (div_le_iff₀ hz).mp
  have bd (x : ℚ) : (∑ k, ‖twist c x k‖^3) ≤ 31/4000 := by rwa [twist_cube]
  apply Eq.trans_le _ (triple_bound hs ht hr (twist c φ) (twist c ψ) (twist c ω)
    (31/4000) (bd φ) (bd ψ) (bd ω))
  apply meanR_re
  intro l
  rw [Complex.ofReal_mul,Complex.ofReal_mul,twist_series a φ c hc,twist_series b ψ c hc,
    twist_series e ω c hc]

end SGrid

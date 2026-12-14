import Conjectures.Goldbach.Anon13Eventual.ApSchmidt
import Conjectures.Goldbach.Anon13Eventual.ApTail
import Conjectures.Goldbach.Anon13Eventual.ApBase
import Conjectures.Goldbach.Anon13Eventual.ApMatch
import Conjectures.Goldbach.Anon13Eventual.ApAlgebraic
import Conjectures.Goldbach.Anon13Eventual.ApMerge
import Conjectures.Goldbach.Anon13Eventual.ApGood

namespace AP
open Filter Finset

theorem eventual_iff {c v : List ℤ} {u : ℕ → ℤ} {m d r : ℕ}
    {A Z : Fin c.length → ℂ} {ρ : ℝ} {a w : Fin m → ℂ} {b y : Fin d → ℂ}
    (h : Base c v A Z) (hu : Rec c v u) (hb : Block r A Z ρ a w b y) :
    (∀ᶠ n : ℕ in atTop, 0 ≤ u (1 + r + period c.length * n)) ↔ ∀ M, Pass a w M := by
  have eq (n : ℕ) : (ρ : ℂ)^n * powerSum a w n + powerSum b y n =
      (u (1 + r + period c.length * n) : ℂ) := by
    rw [← block_eq hb, base_eq h hu]
  have real (n : ℕ) : ((ρ : ℂ)^n * powerSum a w n + powerSum b y n).im = 0 := by
    rw [eq, Complex.intCast_im]
  have he : (∀ᶠ n : ℕ in atTop, 0 ≤ u (1 + r + period c.length * n)) ↔
      ∀ᶠ n : ℕ in atTop, 0 ≤ ((ρ : ℂ)^n * powerSum a w n + powerSum b y n).re := by
    simp only [eq, Complex.intCast_re]
    apply Filter.eventually_congr
    filter_upwards with n
    norm_cast
  rw [he]
  obtain ⟨hs, hz, haa⟩ := block_alg hb h.1 (roots_alg h.1) (by
    intro n
    rw [eq]
    exact isAlgebraic_intCast _)
  obtain ⟨hr, hd, _, _, hw, hy, _⟩ := hb
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · specialize hd h0
    subst m d
    simp [Pass, powerSum]
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  exact tail_iff hr hm (fun i => (hw i).2.1) (fun i => (hy i).1)
    (schmidt a w hs (fun i => (hw i).1) haa hz (fun i => (hw i).2.1)) real

end AP

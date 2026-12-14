import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomProfileDefs

/-! A finite interval maximum principle. Subtracting a concave quadratic
turns the loss at each midpoint into a strict inequality at a positive maximum. -/

namespace Dwork.Tau.Mean.Geom.Profile

private def cap (A a D L x : ℝ) := A + x*a + 2*D*x*(L-x)

private lemma cap_ge {A a D L x : ℝ} (ha : 0 ≤ a) (hd : 0 < D) (hx : 0 ≤ x)
    (hxl : x ≤ L) : A ≤ cap A a D L x :=
  le_trans (le_add_of_nonneg_right (mul_nonneg hx ha))
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hxl)))

private lemma cap_strict (A a D L x : ℝ) (hd : 0 < D) :
    (cap A a D L (x-1) + cap A a D L (x+1)) / 2 + D < cap A a D L x := by
  unfold cap
  linarith only [hd]

lemma grid_bound (y : ℕ → ℝ) {A a D : ℝ} {L : ℕ} (ha : 0 ≤ a) (hd : 0 < D)
    (hy₀ : y 0 ≤ A) (hyL : y L ≤ A + L*a)
    (hy : ∀ j : ℕ, 0 < j → j < L →
      y j ≤ A ∨ y j ≤ (y (j-1) + y (j+1)) / 2 + D)
    (n : ℕ) (hn : n ≤ L) : y n ≤ A + n*a + 2*D*(L:ℝ)^2 := by
  let f (j : ℕ) := y j - cap A a D L j
  obtain ⟨j, hj, hm⟩ := Finset.exists_max_image (Finset.range (L + 1)) f
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hmax : ∀ k : ℕ, k ≤ L → f k ≤ f j := fun k hk =>
    hm k (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk))
  have hj₀ : f j ≤ 0 := by
    by_cases hz : j = 0
    · subst j
      simpa only [f, cap, Nat.cast_zero, zero_mul, mul_zero, add_zero, sub_nonpos] using hy₀
    by_cases he : j = L
    · subst j
      simpa only [f, cap, sub_self, mul_zero, add_zero, sub_nonpos] using hyL
    have hjp : 0 < j := by omega
    have hjl : j < L := by omega
    rcases hy j hjp hjl with h | h
    · exact sub_nonpos.mpr (h.trans (cap_ge ha hd (by positivity) (by exact_mod_cast hjL)))
    have hp := hmax (j - 1) (by omega)
    have hn' := hmax (j + 1) hjl
    dsimp only [f] at hp hn'
    rw [Nat.cast_sub hjp, Nat.cast_one] at hp
    rw [Nat.cast_add, Nat.cast_one] at hn'
    linarith only [hp, hn', h, cap_strict A a D L j hd]
  have hy' : y n ≤ cap A a D L n := sub_nonpos.mp ((hmax n hn).trans hj₀)
  apply hy'.trans
  unfold cap
  have hl : (n : ℝ) ≤ L := by exact_mod_cast hn
  rw [sq, mul_assoc (2*D)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul hl (sub_le_self _ (by positivity)) (sub_nonneg.mpr hl) (by positivity))
    (by positivity))

end Dwork.Tau.Mean.Geom.Profile

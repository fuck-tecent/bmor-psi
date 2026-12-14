import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutGuard

/-!
A sufficient condition for four-bin packing. A reserve is put in the
two last bins. Subset sums of the other entries cover the admissible
interval for the first bin to within a chosen one-sided error.
-/

noncomputable section
namespace Wang2.Tail.Quad

def Cover (δ : ℝ) (s : Multiset ℝ) : Prop :=
  ∀ A : ℝ, 0 ≤ A → A ≤ s.sum + δ →
    ∃ l a : Multiset ℝ, s = l + a ∧ l.sum ≤ A ∧ A ≤ l.sum + δ

theorem cover_zero (δ : ℝ) : Cover δ 0 := by
  intro A ha hu
  exact ⟨0, 0, by simp, by simpa using ha, hu⟩

theorem cover_cons {δ x : ℝ} {s : Multiset ℝ} (hs : Cover δ s)
    (hx : x ≤ s.sum + δ) : Cover δ (x ::ₘ s) := by
  intro A ha hu
  rw [Multiset.sum_cons] at hu
  by_cases h : A ≤ s.sum + δ
  · obtain ⟨l, a, rfl, hl, hd⟩ := hs A ha h
    exact ⟨l, x ::ₘ a, by rw [Multiset.add_cons], hl, hd⟩
  · obtain ⟨l, a, rfl, hl, hd⟩ := hs (A - x) (by linarith) (by linarith)
    exact ⟨x ::ₘ l, a, by rw [Multiset.cons_add], by rw [Multiset.sum_cons]; linarith,
      by rw [Multiset.sum_cons]; linarith⟩

theorem fits_of_cover (s b c : Multiset ℝ) (A B h K δ : ℝ)
    (cov : Cover δ s) (ha : 0 ≤ A) (hu : A ≤ s.sum + δ)
    (hδ : δ + s.sum + b.sum + c.sum ≤ A + B)
    (hh : h + 2 * (δ + s.sum + b.sum + c.sum - A - B) ≤ b.sum + 2 * c.sum)
    (hk : b.sum + 2 * c.sum ≤ K) :
    Sort.fits (s + b + c) A B h K := by
  obtain ⟨l, a, he, hl, hd⟩ := cov A ha hu
  rw [he, Multiset.sum_add] at hδ hh
  exact ⟨l, a, b, c, by rw [he], hl, by linarith, hk, by linarith⟩

end Wang2.Tail.Quad
end

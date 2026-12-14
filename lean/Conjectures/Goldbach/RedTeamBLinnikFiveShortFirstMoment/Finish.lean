import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.FinishDistinct
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.FinishMoment

/-! Passing from the ordered five-fold count to the five distinct exponents.
The estimate is uniform in the shared exponent of a colliding pair. -/

noncomputable section
open Finset Filter
namespace Five
open GBLin (pw pw_nonneg)

lemma rep_nonneg (m : ℕ) : 0 ≤ rep m :=
  sum_nonneg fun _ _ => mul_nonneg (pw_nonneg _) (pw_nonneg _)

lemma rep_zero : rep 0 = 0 := by simp [rep, pw]

namespace Collision

theorem extract (n l : ℕ) :
    total n l ≤
    120 * (∑ d ∈ ((Icc 1 l).powersetCard 5).image code with d < n, rep (n-d)) +
    10 * (∑ i ∈ Icc 1 l, ∑ a ∈ Icc 1 l, ∑ b ∈ Icc 1 l, ∑ c ∈ Icc 1 l,
      rep (n - (2^i + 2^i + (2^a + 2^b + 2^c)))) := by
  have h : (∑ d ∈ ((Icc 1 l).powersetCard 5).image code with d < n, rep (n-d)) =
      ∑ d ∈ ((Icc 1 l).powersetCard 5).image code, rep (n-d) := by
    refine sum_subset (filter_subset _ _) (fun d hd hn => ?_)
    have hdn : n ≤ d := le_of_not_gt fun h => hn (mem_filter.mpr ⟨hd,h⟩)
    rw [Nat.sub_eq_zero_of_le hdn, rep_zero]
  rw [h]
  exact five _ (fun m => rep (n-m)) fun _ => rep_nonneg _

end Collision

theorem finish (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, Even n →
    c * (n:ℝ) * ((Nat.log 2 n / 20 : ℕ):ℝ)^5 ≤ total n (Nat.log 2 n / 20)) :
    Target := by
  obtain ⟨c,hc,hc'⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 4).and (hc'.and (Collision.loss (show 0 < c/20 by positivity))))
  refine ⟨c/240, by positivity, N, (hN N le_rfl).1, ?_⟩
  intro n hn hev
  let l := Nat.log 2 n / 20
  obtain ⟨_,hm,he⟩ := hN n hn
  change c/240 * (n:ℝ) * (l:ℝ)^5 ≤
    ∑ d ∈ ((Icc 1 l).powersetCard 5).image Collision.code with d < n, rep (n-d)
  have hmain : c * (n:ℝ) * (l:ℝ)^5 ≤ total n l := hm hev
  linarith only [hmain, Collision.extract n l, he hev l rfl]

end Five

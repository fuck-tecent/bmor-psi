import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.PrimeIntegral

open Finset Set Real MeasureTheory
namespace IwaniecShift

/-- A split at k keeps the full integral while charging each endpoint error
at the logarithmic scale of its own subinterval. -/
theorem prime_integral_split : ∃ C : ℝ, 0 < C ∧ ∀ m k n : ℕ, 2 ≤ m → m ≤ k → k ≤ n →
    ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (m:ℝ) n) → MonotoneOn f (Set.Icc (m:ℝ) n) →
    0 ≤ f m →
    (∑ p ∈ Finset.Ioc m n, primeDensity p * f p) ≤
      (∫ t in (m:ℝ)..n, f t/(2*t*Real.log t)) + C/Real.log m*f k + C/Real.log k*f n := by
  obtain ⟨C,hC,hQ⟩ := prime_integral_upper
  refine ⟨C,hC,?_⟩
  intro m k n hm hmk hkn f hc hf h0
  have hmk' : (m:ℝ) ≤ k := by exact_mod_cast hmk
  have hkn' : (k:ℝ) ≤ n := by exact_mod_cast hkn
  have s1 := Set.Icc_subset_Icc (le_refl (m:ℝ)) hkn'
  have s2 := Set.Icc_subset_Icc hmk' (le_refl (n:ℝ))
  have h1 := hQ m k hm hmk f (hc.mono s1) (hf.mono s1) h0
  have h2 := hQ k n (hm.trans hmk) hkn f (hc.mono s2) (hf.mono s2)
    (h0.trans (hf ⟨le_rfl,hmk'.trans hkn'⟩ ⟨hmk',hkn'⟩ hmk'))
  let F (t : ℝ) := f t/(2*t*Real.log t)
  have hcF : ContinuousOn F (Set.Icc (m:ℝ) n) := by
    intro t ht
    have hm1 : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
    have ht1 := hm1.trans_le ht.1
    have ht0 := zero_lt_one.trans ht1
    have hlog := Real.log_pos ht1
    apply (hc t ht).div
    · fun_prop (disch := positivity)
    · positivity
  have hi := intervalIntegral.integral_add_adjacent_intervals
    ((hcF.mono s1).intervalIntegrable_of_Icc (μ:=volume) hmk')
    ((hcF.mono s2).intervalIntegrable_of_Icc (μ:=volume) hkn')
  rw [← Finset.Ioc_union_Ioc_eq_Ioc hmk hkn,Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]
  dsimp only [F] at hi
  linarith only [h1,h2,hi]

end IwaniecShift

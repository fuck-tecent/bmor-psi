import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.MatchDefs
import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.Bruijn
import Conjectures.Goldbach.GranvilleMovingSmoothDensity

/-! A common lower density at the two scales used in the matching. -/

open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Slim

/-- Use the Dickman law at the smaller cutoff X^(θ/2). For X ≤ N²
this also gives a lower bound at the actual cutoff N^θ. -/
private theorem interval_density (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ d₀ ≤ 1 ∧ ∀ a b : ℝ, 0 < a → a < b →
      ∀ᶠ X : ℝ in atTop, ∀ N : ℝ, 0 < N → X ≤ N^2 →
        (b-a) * d₀ * X ≤ (((Icc ⌈a * X⌉₊ ⌊b * X⌋₊).filter
          fun n => matchFlag N θ n = true).card:ℝ) := by
  obtain ⟨ρ,hρ,_,_,hDick⟩ := Slim.de_bruijn
  have hu : 1 ≤ 2 / θ := by rw [le_div_iff₀ hθ]; linarith
  have hd := hρ (2 / θ) (by positivity)
  have hmain := hDick (2 / θ) hu
  rw [show 1 / (2 / θ) = 2 * (θ / 4) by field_simp; ring] at hmain
  obtain ⟨hd1,hlim⟩ :=
    Conjectures.Goldbach.GranvilleMovingSmoothDensity (θ/4) (ρ (2/θ)) (by positivity) hd hmain
  refine ⟨ρ (2/θ) / 2, by positivity, by linarith, ?_⟩
  intro a b ha hab
  have hgap : (b-a) * (ρ (2/θ) / 2) < (b-a) * ρ (2/θ) :=
    mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr hab)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (hlim a b ha hab).eventually (lt_mem_nhds hgap)] with X hx hx'
  intro N hN hX
  have hcut : X ^ (2*(θ/4)) ≤ N ^ θ := by
    calc
      _ ≤ (N^2) ^ (2*(θ/4)) := Real.rpow_le_rpow hx.le hX (by positivity)
      _ = N ^ θ := by
        rw [← Real.rpow_natCast N 2, ← Real.rpow_mul hN.le]
        congr 1
        push_cast
        ring
  have hm := Nat.smoothNumbers_mono (Nat.succ_le_succ (Nat.floor_mono hcut))
  apply le_trans ((le_div_iff₀ hx).mp (le_of_lt hx'))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hi,hp⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hi,by simp [matchFlag, hm hp]⟩

theorem match_density (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ d₀ ≤ 1 ∧
      ∀ H : ℕ, 5 ≤ H → ∃ Z : ℝ, 1 ≤ Z ∧
        ∀ N c : ℝ, 3 ≤ N → 0 < c → c ≤ 1 → Z ≤ c*N → matchY N c H ≤ N^2 →
          d₀ ≤ matchD (matchFlag N θ) (matchY N c H) ∧
          d₀ * (c*N) / (6 * (H:ℝ)) ≤ ((matchS (matchFlag N θ) N c H).card:ℝ) := by
  obtain ⟨d₀,hd,hd1,h⟩ := interval_density θ hθ hθ'
  refine ⟨d₀,hd,hd1,?_⟩
  intro H hH
  have hh : (5:ℝ) ≤ H := by exact_mod_cast hH
  have hp : (0:ℝ) < H := by linarith
  have hab : 1 / (3 * (H:ℝ)) < 1 / (2 * (H:ℝ)) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  obtain ⟨Z₁,h₁⟩ := eventually_atTop.mp (h 1 2 (by norm_num) (by norm_num))
  obtain ⟨Z₂,h₂⟩ := eventually_atTop.mp (h _ _ (by positivity) hab)
  refine ⟨max 1 (max Z₁ Z₂), le_max_left _ _, ?_⟩
  intro N c hN hc hc' hZ hY
  have hn : 0 < N := by linarith
  have hcn : c*N ≤ N := mul_le_of_le_one_left hn.le hc'
  have hy : N ≤ matchY N c H := by
    rw [matchY, le_div_iff₀ hc, mul_comm N c]
    exact hcn.trans (le_mul_of_one_le_left hn.le (by linarith))
  have hmax := (le_max_right _ _).trans hZ
  constructor
  · have hy' := h₁ (matchY N c H) ((le_max_left _ _).trans (hmax.trans (hcn.trans hy)))
      N hn hY
    rw [one_mul, show (2:ℝ)-1 = 1 by norm_num, one_mul] at hy'
    apply le_min hd1
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, one_div, inv_mul_eq_div]
    exact (le_div_iff₀ (hn.trans_le hy)).mpr hy'
  · have hs := h₂ (c*N) ((le_max_right _ _).trans hmax) N hn
      (hcn.trans (by nlinarith))
    rw [show 1 / (3 * (H:ℝ)) * (c*N) = c*N / (3 * H) by ring,
      show 1 / (2 * (H:ℝ)) * (c*N) = c*N / (2 * H) by ring] at hs
    exact le_trans (le_of_eq (by field_simp; ring)) hs
end Slim

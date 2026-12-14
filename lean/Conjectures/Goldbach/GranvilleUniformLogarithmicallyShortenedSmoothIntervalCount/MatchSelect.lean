import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.MatchDefs
import Conjectures.Goldbach.GranvilleFiniteMovingWindowThinPairSelection

/-!
Convert the lower density and the strip variance into a matching.
The finite selection theorem handles injectivity and both product endpoints.
-/

open Finset
open scoped Classical

namespace Slim

private lemma flag_smooth {N θ α : ℝ} (hN : 3 ≤ N) (hθ : 0 < θ) (hα : θ ≤ α)
    {m : ℕ} (hm : matchFlag N θ m = true) :
    m ∈ Nat.smoothNumbers (⌊(N ^ 2) ^ α⌋₊ + 1) := by
  have hp : 1 ≤ N := by linarith
  have hb : N ^ θ ≤ (N ^ 2) ^ α :=
    (Real.rpow_le_rpow_of_exponent_le hp hα).trans
      (Real.rpow_le_rpow (by linarith) (le_self_pow₀ hp (by norm_num)) (hθ.le.trans hα))
  apply Nat.smoothNumbers_mono (Nat.add_le_add_right (Nat.floor_mono hb) 1)
  simpa only [matchFlag, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not] using hm

private lemma match_count (H d₀ d X E S : ℝ) (hH : 0 < H) (hd₀ : 0 < d₀)
    (hd : d₀ ≤ d) (hX : 0 ≤ X) (hS : d₀ * X / (6*H) ≤ S)
    (hE : E ≤ d₀^3 * X / 12) :
    d₀ / (12*H) * X ≤ S - E / (H * d ^ 2) := by
  have hdp : 0 < d := hd₀.trans_le hd
  have he : E / (H * d ^ 2) ≤ d₀ / (12 * H) * X := by
    apply (div_le_iff₀ (by positivity : 0 < H * d ^ 2)).mpr
    calc
      E ≤ d₀^3 * X / 12 := hE
      _ = d₀ / (12 * H) * X * (H * d₀ ^ 2) := by field_simp
      _ ≤ _ := by gcongr
  have hx : d₀ * X / (6 * H) = 2 * (d₀ / (12 * H) * X) := by ring
  linarith

theorem match_select (N c α θ d₀ d : ℝ) (H : ℕ)
    (hN : 3 ≤ N) (hc : 0 < c) (hc' : c ≤ 1) (hθ : 0 < θ) (hα : θ ≤ α)
    (hd₀ : 0 < d₀) (hd : d₀ ≤ d) (hH : 5 ≤ H)
    (hs : d₀ * (c*N) / (6 * (H:ℝ)) ≤ ((matchS (matchFlag N θ) N c H).card:ℝ))
    (hvar : (∑ n ∈ strip N c H, (matchAvg (matchFlag N θ) H n - d)^2) ≤
      d₀^3 * (c*N)/12) :
    ∃ P : Finset (ℕ × ℕ), Matching N c α H P ∧
      d₀ / (12 * (H:ℝ)) * (c*N) ≤ (P.card : ℝ) := by
  have hNp : 0 < N := by linarith
  have hHp : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  obtain ⟨P, hfst, hsnd, hmem, hcard⟩ :=
    Conjectures.Goldbach.GranvilleFiniteMovingWindowThinPairSelection
      N c d H (matchFlag N θ) hN hc hc' (hd₀.trans_le hd) hH
  refine ⟨P, ⟨hfst, hsnd, ?_⟩,
    (match_count H d₀ d (c*N) _ _ hHp hd₀ hd (by positivity) hs hvar).trans hcard⟩
  intro z hz
  obtain ⟨hm, hs', hl, hprod⟩ := hmem z hz
  obtain ⟨hi, hflag⟩ := mem_filter.mp hm
  obtain ⟨hm₁, hm₂⟩ := mem_Icc.mp hi
  exact ⟨Nat.ceil_le.mp hm₁, (Nat.le_floor_iff (by positivity)).mp hm₂, hs',
    flag_smooth hN hθ hα hflag, flag_smooth hN hθ hα hl, hprod⟩

end Slim

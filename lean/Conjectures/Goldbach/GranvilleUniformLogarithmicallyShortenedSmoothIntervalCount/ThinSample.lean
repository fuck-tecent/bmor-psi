import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.Products
import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.Prune
import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.Concentration
import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.Strip
import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.StripLoss
import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.PowerScale
import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.LogScale

open Finset Filter
noncomputable section

namespace Slim

private theorem sample_ranges {N c α : ℝ} {H Z : ℕ} {P : Finset (ℕ × ℕ)}
    (hp : Matching N c α H P)
    (hN : 3 ≤ N) (hc : 0 < c) (hc1 : c ≤ 1) (hH : 5 ≤ H)
    (hZ : 2 ≤ (Z:ℝ)) (hhi : N ≤ (Z:ℝ)^32)
    (hr : 2*(2*H*N/c) ≤ (Z:ℝ)^64) :
    (∀ u ∈ P.image Prod.fst, 0 < u ∧ u ≤ Z^64) ∧
    (∀ u ∈ P.image Prod.snd, 0 < u ∧ u ≤ Z^64) ∧
    P.image Prod.snd ⊆ strip N c H := by
  have hn : 0 < N := by linarith
  have hh : (5:ℝ) ≤ H := by exact_mod_cast hH
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    obtain ⟨_, h, _, hs, _⟩ := hp.mem z hz
    refine ⟨Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hs), ?_⟩
    have h' : (z.1 : ℝ) ≤ (Z:ℝ)^64 := calc
      _ ≤ c*N := h.trans (div_le_self (by positivity) (by linarith))
      _ ≤ N := mul_le_of_le_one_left hn.le hc1
      _ ≤ (Z:ℝ)^32 := hhi
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact_mod_cast h'
  · intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    obtain ⟨_,_,hzs,_,hs,_⟩ := hp.mem z hz
    have hz' : (z.2:ℝ) ≤ (Z:ℝ)^64 :=
      ((Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hzs).1).2).trans
        (Nat.floor_le (by positivity : (0:ℝ) ≤ 2*(2*H*N/c)))).trans hr
    exact ⟨Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hs), by exact_mod_cast hz'⟩
  · intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    exact (hp.mem z hz).2.2.1

/-- On a positive proportion of the matching both factors have small local divisor counts. -/
theorem good_matching (α b δ ε : ℝ) (H : ℕ) (hb : 0 < b) (hε : 0 < ε) (hH : 5 ≤ H) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ N : ℝ in atTop,
      ∀ c : ℝ, (Real.log (N^2)) ^ (-δ) ≤ c → c ≤ 1 →
      ∀ P : Finset (ℕ × ℕ), Matching N c α H P → b*(c*N) ≤ P.card →
        ∃ Q : Finset (ℕ × ℕ), Q ⊆ P ∧ b*(c*N)/2 ≤ Q.card ∧
          ∀ z ∈ Q, Good K ((Real.log (N^2))^(Real.log 2 + ε)) z.1 ∧
            Good K ((Real.log (N^2))^(Real.log 2 + ε)) z.2 := by
  obtain ⟨C,hC,hs⟩ := strip_bound
  have hC0 : 0 < C := by linarith
  let ρ := b/(4*C)
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨K,hK,J,hJ,hy⟩ := concentration ρ ε hρ hε
  obtain ⟨y₀,hmin⟩ := eventually_atTop.1 hy
  refine ⟨K, hK, ?_⟩
  filter_upwards [power_scale J y₀ hJ, log_scale δ H, eventually_ge_atTop (3:ℝ)] with N hscale hc' hN
  obtain ⟨y,hy₀,hys⟩ := hscale
  let Z := y^J
  obtain ⟨hZ,hlo,hhi,hzn,hrp⟩ := hys
  intro c hcδ hc1 P hp hcard
  obtain ⟨hc,hw⟩ := hc' c hcδ
  have hn : 0 < N := by linarith
  let B := C * (c*N)
  let E := 1+C*(2*H*N/c)*Real.sqrt (2*H*N/c)/N
  have hB : 0 < B := by unfold B; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  obtain ⟨herr, hr⟩ := strip_loss N c C H Z hN hc hH hC hZ hlo hhi
    (hw.trans (mul_le_mul_of_nonneg_left hrp hc.le))
  obtain ⟨hu,hv,hv'⟩ := sample_ranges hp hN hc hc1 hH hZ hhi hr
  have hl := left_bound N c α C E H Z P hp hN hc hH hC hE
  have hs' := hs N c H Z hN hc hc1 hH hzn
  have hd : DivBound (P.image Prod.snd) B E Z := fun r hr₀ hrZ =>
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hv'))).trans (hs' r hr₀ hrZ)
  obtain ⟨U,_,hu₁,hu₂⟩ := hmin y hy₀ _ B E hB hE herr hu hl
  obtain ⟨V,_,hv₁,hv₂⟩ := hmin y hy₀ _ B E hB hE herr hv hd
  obtain ⟨Q,hQ,hUV,hpq⟩ := prune P U V hp.fst hp.snd
  refine ⟨Q,hQ,?_,?_⟩
  · have hpq' : (P.card:ℝ) ≤ (Q.card:ℝ) + ((P.image Prod.fst \ U).card:ℝ) +
        ((P.image Prod.snd \ V).card:ℝ) := by exact_mod_cast hpq
    have heq : ρ * B = b*(c*N)/4 := by unfold ρ B; field_simp
    linarith only [hu₁,hv₁,hpq',hcard,heq]
  · have hzpos : 1 ≤ (Z : ℝ) := by linarith only [hZ]
    have hpow : (Real.log (Z:ℝ)) ^ (Real.log 2 + ε) ≤
        (Real.log (N^2)) ^ (Real.log 2 + ε) := by
      refine Real.rpow_le_rpow (Real.log_nonneg hzpos) (Real.log_le_log (by linarith only [hzpos]) ?_)
        (add_nonneg (Real.log_nonneg (by norm_num)) hε.le)
      exact hzn.trans (by nlinarith only [hN])
    have up : ∀ u : ℕ, Good K ((Real.log (Z:ℝ)) ^ (Real.log 2 + ε)) u →
        Good K ((Real.log (N^2)) ^ (Real.log 2 + ε)) u := by
      rintro u ⟨s,t,h₁,h₂,h₃,h₄,h₅⟩
      exact ⟨s,t,h₁,h₂,h₃,h₄,h₅.trans hpow⟩
    intro z hz
    exact ⟨up _ (hu₂ _ (hUV z hz).1),up _ (hv₂ _ (hUV z hz).2)⟩

end Slim

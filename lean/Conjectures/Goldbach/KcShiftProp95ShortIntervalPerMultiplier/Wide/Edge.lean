import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Wide.Major
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Wide.Raw
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Wide.Diag
namespace KcShift95.Wide.Edge
open ChowlaRUON ChowlaRMC Classical KcThm26.CM KcThm26.CM.K95W KcSec10 KcSec10.MW
noncomputable section
local instance (P : ModelParamsW) (q : P.primes) : Fact q.val.Prime := P.primeFact q
set_option maxHeartbeats 8000000 in
/-- The edge operator of the model with cells: norm at most `L^(-t) (υ₁ υ₂)^(1/2)`. -/
theorem edge_A11 {θ₂ ι ϱ t A₀ d₁ γ₀ B₀ : ℝ} (hθ₂ : 0 < θ₂) (hθ₂' : θ₂ < 1 / 2) (hι : 0 < ι)
    (hθι : θ₂ + ι < ϱ) (hϱ : ϱ < 1 - θ₂) (ht : 0 < t) (hd₁ : 0 ≤ d₁) (hA₀ : t + d₁ + 3 ≤ A₀)
    (k : ℕ) (hk : 1 ≤ k) (hk1 : 2 * t + ϱ < ι * k) (hk2 : t + d₁ + ϱ < ι * k)
    (hB₀ : 2 ≤ B₀) (hBf : BfunA11 k t A₀ d₁ ≤ B₀) (η ψ : ℝ → ℝ)
    (hη : KcThm26.IsBump η) (hψ : KcThm26.IsCutoff ψ) :
    ∃ N₀ : ℕ, ∀ H : ℕ, N₀ ≤ H → ∀ lam : ℕ → ℝ, KcThm26.Family H k lam B₀ θ₂ →
    ∀ (Nr x : ℝ) (M₁ M₂ Y D : ℕ) (s t₀ r g₁ g₂ : ℝ) (U : Finset ℕ) (Tc : ℕ → ℝ × ℝ) (l υ₁ : ℝ),
      1 ≤ M₁ → 1 ≤ M₂ → 1 ≤ Y → (KcThm26.AY H k lam Y).Nonempty → 1 ≤ D →
      D ≤ (4 * Y) ^ (2 * ⌊Real.log (H : ℝ) ^ ι⌋₊) →
      s ∈ Set.Icc (1 : ℝ) 16 → t₀ ∈ Set.Icc (1 : ℝ) 2 → r ∈ Set.Icc (0 : ℝ) 1 →
      Born.IsCells x l Tc → 0 < υ₁ → υ₁ ≤ 1 →
      Real.log (H : ℝ) ^ (-(2 * d₁)) ≤ υ₁ * min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ))) →
      x * Real.log (H : ℝ) ^ (-γ₀ - 1) ≤ (M₁ : ℝ) * (M₂ : ℝ) →
      (∀ b ∈ U, b ∈ KcThm26.AY H k lam Y → Born.nuY H Nr k lam Tc Y b ≤ υ₁) →
      let P := Born.modelA11 lam H Nr k ι ϱ A₀ η ψ M₁ M₂ Y D s t₀ r g₁ g₂ d₁ γ₀ U Tc
      weightedBound P.weight (P.matrix (k * (2 * P.R)))
        (Real.log (H : ℝ) ^ (-t) * Real.sqrt (υ₁ * min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ))))) := by
  have hϱ0 : 0 < ϱ := by linarith
  obtain ⟨N₁, h₁⟩ := Raw.raw_A11 (γ₀ := γ₀) hθ₂ hθ₂' hι hθι hϱ ht hd₁ hA₀ k hk hk1 hk2 hB₀ hBf η ψ
    hη hψ
  obtain ⟨N₂, h₂⟩ := Diag.diag_boundW_cell hθ₂ hθ₂' hι hθι hϱ ht hd₁ hA₀ k hBf η ψ hη hψ
  obtain ⟨N₃, h₃⟩ := major_boundW (θ₂ := θ₂) (ι := ι) (B₀ := B₀) hϱ0 (by linarith) (by linarith : 0 < t + d₁)
    (by linarith : t + d₁ + 1 ≤ A₀) k (by rw [bfun_shift]; exact hBf) η ψ hη hψ
  obtain ⟨N₄, h₄⟩ := edge_setupW hθ₂ hθ₂' hι hϱ0 hB₀ k hk
  refine ⟨max (max N₁ N₂) (max N₃ N₄), ?_⟩
  intro H hN lam hF Nr x M₁ M₂ Y D s t₀ r g₁ g₂ U Tc l υ₁ hM₁ hM₂ hY1 hAYne hD1 hDhi hs ht₀ hr
    hcells hυ0 hυ1 hυL hX hA26 P
  have hN₁ : N₁ ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂ : N₂ ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₃ : N₃ ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN₄ : N₄ ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hE := h₄ H hN₄ lam hF A₀ η ψ M₁ M₂ Y D hY1 hAYne hD1 s hs t₀ ht₀ r hr
    (Born.testA11 lam H Nr k M₁ M₂ Y D s t₀ r g₁ g₂ d₁ γ₀ Tc)
    (cellW U Tc (((D * Y * M₁ : ℕ) : ℝ) * s) ((M₂ : ℝ) * t₀) Nr r)
    (Born.posOne Nr M₁ M₂ Y D s t₀ r)
  have hd := h₂ lam H M₁ M₂ Y D Nr x s t₀ r (Born.testA11 lam H Nr k M₁ M₂ Y D s t₀ r g₁ g₂ d₁ γ₀ Tc) U l Tc
    hN₂ hM₁ hM₂ hDhi hcells hE (k * (2 * P.R))
  have hm := h₃ lam H M₁ M₂ Y D s t₀ r (Born.testA11 lam H Nr k M₁ M₂ Y D s t₀ r g₁ g₂ d₁ γ₀ Tc)
    (cellW U Tc (((D * Y * M₁ : ℕ) : ℝ) * s) ((M₂ : ℝ) * t₀) Nr r)
    (Born.posOne Nr M₁ M₂ Y D s t₀ r) hN₃ hE
  have hr' := h₁ H hN₁ lam hF Nr x M₁ M₂ Y D s t₀ r g₁ g₂ U Tc l υ₁ hM₁ hM₂ hcells hυ0 hυ1 hυL hX
    hA26 hE
  have hfull := edge_norm_of_partsW P (k * (2 * P.R)) hd hr' hm
  refine P.weighted_bound_mono _ hfull ?_
  set L := Real.log (H : ℝ) with hLdef
  have hL20 : Real.exp 20 ≤ L := hE.hL
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL20
  set υ := υ₁ * min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ))) with hυ
  have hsq := rpow_le_sqrt hLpos hυL
  have e1 : L ^ (-t - d₁) = L ^ (-t) * L ^ (-d₁) := by
    rw [← Real.rpow_add hLpos]; ring_nf
  have e2 : L ^ (-(t + d₁)) = L ^ (-t) * L ^ (-d₁) := by
    rw [← Real.rpow_add hLpos]; ring_nf
  have hLt : 0 ≤ L ^ (-t) := by positivity
  have h1 : L ^ (-t) * L ^ (-d₁) ≤ L ^ (-t) * Real.sqrt υ := mul_le_mul_of_nonneg_left hsq hLt
  rw [e1, e2]
  linarith

end
end KcShift95.Wide.Edge

import Mathlib
import Conjectures.Tfc.Tf022Part02
import Conjectures.Tfc.Tf023.PeakAndAligned

open MeasureTheory Set Filter TF022Prior
open scoped Topology

noncomputable section

namespace Tf034Case2

abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

def bubbleScale (N : ℕ) (α : ℝ) : ℝ := CriticalScale.bubbleScale N α

def bubbleV (N : ℕ) (α : ℝ) (x : Euc N) : ℝ :=
  (1 + ‖x‖ ^ (2 : ℕ) / (bubbleScale N α) ^ (2 : ℕ)) ^ (-((N : ℝ) - α) / 2)

def bubbleRho (N : ℕ) (α : ℝ) (x : Euc N) : ℝ :=
  (1 + ‖x‖ ^ (2 : ℕ) / (bubbleScale N α) ^ (2 : ℕ)) ^ (-((N : ℝ) + α) / 2)

def bubbleW (N : ℕ) (α : ℝ) (x : Euc N) : ℝ :=
  (1 + ‖x‖ ^ (2 : ℕ) / (bubbleScale N α) ^ (2 : ℕ)) ^ (-((N : ℝ) + α) / 4)

def jointKappa (N : ℕ) (α : ℝ) : ℝ :=
  let r0 : ℝ := 4 * (N : ℝ) / ((N : ℝ) + α)
  let b0 : ℝ := 2 * ((N : ℝ) - α) / ((N : ℝ) + α)
  (2 / (r0 * b0)) *
    (∫ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ) / (bubbleScale N α) ^ (2 : ℕ)) ^ (-(N : ℝ))) /
    (∫ x : Euc N, bubbleRho N α x)

structure JointBubbleOutput (N : ℕ) (α : ℝ) (p q : ℕ → ℝ) (u : ℕ → Euc N → ℝ) where
  z : ℕ → Euc N
  v : ℕ → Euc N → ℝ
  R : ℕ → ℝ
  hW : ∀ j, CriticalScale.CenteredWitness ⟨N, α, p j, q j⟩ (u j) (z j) (v j) (R j)
  hM_pos : ∀ j, 0 < essSup (u j) volume
  hM_top : Tendsto (fun j => essSup (u j) volume) atTop atTop
  hlog : Tendsto (fun j => (q j - 2 * (N : ℝ) * p j / ((N : ℝ) + α)) *
      Real.log (essSup (u j) volume)) atTop (𝓝 0)
  hS_top : Tendsto (fun j => R j / (essSup (u j) volume) ^ ((q j - 2 * p j) / α)) atTop atTop
  hV_loc : TendstoLocallyUniformly
    (fun j (x : Euc N) =>
      let M := essSup (u j) volume
      let ℓ := M ^ ((q j - 2 * p j) / α)
      TfcTf000.potential ⟨N, α, p j, q j⟩ (fun y => v j (ℓ • y) / M) x)
    (bubbleV N α) atTop
  hρ_Lt : Tendsto
    (fun j => eLpNorm
      (fun x : Euc N =>
        let M := essSup (u j) volume
        let ℓ := M ^ ((q j - 2 * p j) / α)
        (v j (ℓ • x) / M) ^ (p j) - bubbleRho N α x)
      (ENNReal.ofReal (2 * (N : ℝ) / ((N : ℝ) + α))) volume)
    atTop (𝓝 0)
  h_edge_lim : Tendsto (fun j => TF022B.edgeValue (p j) (q j)) atTop (𝓝 1)
  h_bubble_pde : ∀ x : Euc N,
    bubbleV N α x = ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * bubbleRho N α y

structure JointEnvelopeOutput (N : ℕ) (α : ℝ) (p q : ℕ → ℝ) (u : ℕ → Euc N → ℝ)
    (B : JointBubbleOutput N α p q u) where
  hR_lim : Tendsto (fun j => B.R j * (essSup (u j) volume) ^ (p j / ((N : ℝ) + α)))
    atTop (𝓝 (bubbleScale N α))
  hκ_pos : 0 < jointKappa N α
  hμ_ratio : Tendsto
    (fun j => (essSup (u j) volume) ^ (2 - q j) / (q j - 2 * (N : ℝ) * p j / ((N : ℝ) + α)))
    atTop (𝓝 (jointKappa N α))
  hdecay : ∃ β C : ℝ, (N : ℝ) < β ∧ 0 < C ∧ ∀ᶠ j in atTop, ∀ x : Euc N,
    let M := essSup (u j) volume
    let ℓ := M ^ ((q j - 2 * p j) / α)
    let w := fun y => B.v j (ℓ • y) / M
    (w x) ^ (p j) ≤ C * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β / 2) ∧
    TfcTf000.potential ⟨N, α, p j, q j⟩ w x ≤ C * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-((N : ℝ) - α) / 2)
  hV_Xm : ∀ e : ℝ, 0 < e → ∀ᶠ j in atTop, ∀ x : Euc N,
    let M := essSup (u j) volume
    let ℓ := M ^ ((q j - 2 * p j) / α)
    let w := fun y => B.v j (ℓ • y) / M
    (1 + ‖x‖ ^ (2 : ℕ)) ^ (((N : ℝ) - α) / 2) *
      |TfcTf000.potential ⟨N, α, p j, q j⟩ w x - bubbleV N α x| < e

structure JointAlignedData (N : ℕ) (α : ℝ) (p q : ℕ → ℝ) (u₁ u₂ : ℕ → Euc N → ℝ) where
  z₁ : ℕ → Euc N
  v₁ : ℕ → Euc N → ℝ
  R₁ : ℕ → ℝ
  z₂ : ℕ → Euc N
  v₂ : ℕ → Euc N → ℝ
  R₂ : ℕ → ℝ
  hW₁ : ∀ j, CriticalScale.CenteredWitness ⟨N, α, p j, q j⟩ (u₁ j) (z₁ j) (v₁ j) (R₁ j)
  hW₂ : ∀ j, CriticalScale.CenteredWitness ⟨N, α, p j, q j⟩ (u₂ j) (z₂ j) (v₂ j) (R₂ j)
  hM₁_pos : ∀ j, 0 < essSup (u₁ j) volume
  hM₂_pos : ∀ j, 0 < essSup (u₂ j) volume
  hM₁_top : Tendsto (fun j => essSup (u₁ j) volume) atTop atTop
  hM₂_top : Tendsto (fun j => essSup (u₂ j) volume) atTop atTop
  hM_ratio : Tendsto (fun j => essSup (u₁ j) volume / essSup (u₂ j) volume) atTop (𝓝 1)
  hR₁_lim : Tendsto (fun j => R₁ j * (essSup (u₁ j) volume) ^ (p j / ((N : ℝ) + α)))
    atTop (𝓝 (bubbleScale N α))
  hR₂_lim : Tendsto (fun j => R₂ j * (essSup (u₂ j) volume) ^ (p j / ((N : ℝ) + α)))
    atTop (𝓝 (bubbleScale N α))
  hlam_lim : Tendsto (fun j => R₂ j / R₁ j) atTop (𝓝 1)
  hrho_top : Tendsto (fun j => R₁ j / (essSup (u₁ j) volume) ^ ((q j - 2 * p j) / α)) atTop atTop
  hlog₁ : Tendsto (fun j => (q j - 2 * (N : ℝ) * p j / ((N : ℝ) + α)) *
      Real.log (essSup (u₁ j) volume)) atTop (𝓝 0)
  hmass_eq : ∀ j, TfcTf000.massL2 (v₁ j) = TfcTf000.massL2 (v₂ j)
  hdecay : ∃ β C : ℝ, (N : ℝ) < β ∧ 0 < C ∧ ∀ᶠ j in atTop, ∀ x : Euc N,
    let M₁ := essSup (u₁ j) volume
    let ℓ₁ := M₁ ^ ((q j - 2 * p j) / α)
    let lam := R₂ j / R₁ j
    let w₁ := fun y => v₁ j (ℓ₁ • y) / M₁
    let w₂ := fun y => v₂ j ((lam * ℓ₁) • y) / M₁
    let Φ₁ := fun y => TfcTf000.potential ⟨N, α, p j, q j⟩ w₁ y
    let Φ₂ := fun y => lam ^ α * TfcTf000.potential ⟨N, α, p j, q j⟩ w₂ y
    (w₁ x) ^ (p j) ≤ C * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β / 2) ∧
    (w₂ x) ^ (p j) ≤ C * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β / 2) ∧
    Φ₁ x ≤ C * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-((N : ℝ) - α) / 2) ∧
    Φ₂ x ≤ C * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-((N : ℝ) - α) / 2)
  hV₁_lim : ∀ e : ℝ, 0 < e → ∀ᶠ j in atTop, ∀ x : Euc N,
    let M₁ := essSup (u₁ j) volume
    let ℓ₁ := M₁ ^ ((q j - 2 * p j) / α)
    let w₁ := fun y => v₁ j (ℓ₁ • y) / M₁
    (1 + ‖x‖ ^ (2 : ℕ)) ^ (((N : ℝ) - α) / 2) *
      |TfcTf000.potential ⟨N, α, p j, q j⟩ w₁ x - bubbleV N α x| < e
  hV₂_lim : ∀ e : ℝ, 0 < e → ∀ᶠ j in atTop, ∀ x : Euc N,
    let M₁ := essSup (u₁ j) volume
    let ℓ₁ := M₁ ^ ((q j - 2 * p j) / α)
    let lam := R₂ j / R₁ j
    let w₂ := fun y => v₂ j ((lam * ℓ₁) • y) / M₁
    (1 + ‖x‖ ^ (2 : ℕ)) ^ (((N : ℝ) - α) / 2) *
      |TfcTf000.potential ⟨N, α, p j, q j⟩ w₂ x - bubbleV N α x| < e
  h_w_lim : ∀ x : Euc N, x ≠ 0 →
    Tendsto (fun j => v₁ j ((essSup (u₁ j) volume ^ ((q j - 2 * p j) / α)) • x) / essSup (u₁ j) volume)
      atTop (𝓝 (bubbleW N α x)) ∧
    Tendsto (fun j => v₂ j (((R₂ j / R₁ j) * (essSup (u₁ j) volume ^ ((q j - 2 * p j) / α))) • x) / essSup (u₁ j) volume)
      atTop (𝓝 (bubbleW N α x))
  h_bubble_pde : ∀ x : Euc N,
    bubbleV N α x = ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * bubbleRho N α y
  h_eq : ∀ j,
    let M₁ := essSup (u₁ j) volume
    let ℓ₁ := M₁ ^ ((q j - 2 * p j) / α)
    let lam := R₂ j / R₁ j
    let ρ := R₁ j / ℓ₁
    let μ := M₁ ^ (2 - q j)
    let w₁ := fun y => v₁ j (ℓ₁ • y) / M₁
    let w₂ := fun y => v₂ j ((lam * ℓ₁) • y) / M₁
    let Φ₁ := fun y => TfcTf000.potential ⟨N, α, p j, q j⟩ w₁ y
    let Φ₂ := fun y => lam ^ α * TfcTf000.potential ⟨N, α, p j, q j⟩ w₂ y
    (∀ x : Euc N, 0 < ‖x‖ → ‖x‖ < ρ →
      TfcTf023.scaledJump (p j) (q j) μ ≤ w₁ x ∧
      TfcTf023.scaledJump (p j) (q j) μ ≤ w₂ x ∧
      TfcTf023.scaledBoundary (p j) (q j) μ (w₁ x) = Φ₁ x ∧
      TfcTf023.scaledBoundary (p j) (q j) μ (w₂ x) = Φ₂ x) ∧
    (∀ x : Euc N, ρ ≤ ‖x‖ → w₁ x = 0 ∧ w₂ x = 0) ∧
    (∀ x : Euc N, ‖x‖ = ρ → Φ₁ x = Φ₂ x)
  h_nontriv : ∀ j,
    let M₁ := essSup (u₁ j) volume
    let ℓ₁ := M₁ ^ ((q j - 2 * p j) / α)
    let lam := R₂ j / R₁ j
    let w₁ := fun y => v₁ j (ℓ₁ • y) / M₁
    let w₂ := fun y => v₂ j ((lam * ℓ₁) • y) / M₁
    let Φ₁ := fun y => TfcTf000.potential ⟨N, α, p j, q j⟩ w₁ y
    let Φ₂ := fun y => lam ^ α * TfcTf000.potential ⟨N, α, p j, q j⟩ w₂ y
    ¬ (lam = 1 ∧ ∀ x : Euc N, Φ₁ x = Φ₂ x)

structure JointWeightedLimit (N : ℕ) (α : ℝ) (p q : ℕ → ℝ) (u₁ u₂ : ℕ → Euc N → ℝ)
    (D : JointAlignedData N α p q u₁ u₂) where
  φ : ℕ → ℕ
  hφ : StrictMono φ
  s : ℕ → ℝ
  hs_pos : ∀ n, 0 < s n
  γ : ℝ
  hγ_ne : γ ≠ 0
  h_unif : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ x : Euc N,
    let j := φ n
    let M₁ := essSup (u₁ j) volume
    let ℓ₁ := M₁ ^ ((q j - 2 * p j) / α)
    let lam := D.R₂ j / D.R₁ j
    let w₁ := fun y => D.v₁ j (ℓ₁ • y) / M₁
    let w₂ := fun y => D.v₂ j ((lam * ℓ₁) • y) / M₁
    let Φ₁ := fun y => TfcTf000.potential ⟨N, α, p j, q j⟩ w₁ y
    let Φ₂ := fun y => lam ^ α * TfcTf000.potential ⟨N, α, p j, q j⟩ w₂ y
    (1 + ‖x‖ ^ (2 : ℕ)) ^ (((N : ℝ) - α) / 2) *
      |(Φ₁ x - Φ₂ x) / s n - 2 * γ / (1 + ‖x‖ ^ (2 : ℕ) / (bubbleScale N α) ^ (2 : ℕ)) ^
        (((N : ℝ) - α) / 2 + 1)| < e
  h_lamN : Tendsto (fun n => ((D.R₂ (φ n) / D.R₁ (φ n)) ^ N - 1) / s n) atTop
    (𝓝 (2 * (N : ℝ) / ((N : ℝ) - α) * γ))

end Tf034Case2

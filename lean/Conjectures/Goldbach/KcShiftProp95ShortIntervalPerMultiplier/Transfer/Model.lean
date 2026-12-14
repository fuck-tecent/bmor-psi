import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.Scale
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.Main
namespace KcShift95.Transfer
noncomputable section
lemma model_eq (P : PrmW) (s t r : ℝ) :
    M_RW P s t r = KcShift95.Wide.Moment.M_RW P.toPrmW (P.N : ℝ) s t r := by rfl
/-- Uniform actual/model estimates, with both previously proved engines instantiated. -/
theorem moments_localized (N : ℤ) (θ₂ ι ϱ δ F t A₀ d₁ γ₀ B₀ : ℝ) (k : ℕ)
    (hθ : 0 < θ₂) (hθ2 : θ₂ < 1/2) (hι : 0 < ι) (hθι : θ₂+ι < ϱ) (hϱ : ϱ < 1-θ₂)
    (hδ : 0 < δ) (hδ2 : δ ≤ 1/2) (hF : 0 < F) (hFt : F < t)
    (hd : 0 ≤ d₁) (hγ : 0 ≤ γ₀) (hA : t+d₁+3 ≤ A₀)
    (hk : 1 ≤ k) (h2t : 2*t+ϱ < ι*k) (htd : t+d₁+ϱ < ι*k)
    (η ψ : ℝ → ℝ) (hη : KcThm26.IsBump η) (hψ : KcThm26.IsCutoff ψ)
    (hB2 : 2 ≤ B₀) (hB : KcSec10.MW.BfunA11 k t A₀ d₁ ≤ B₀) :
    ∃ C₂ C₄ : ℝ, 0 < C₂ ∧ 0 < C₄ ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧
    ∀ P : PrmW, P.θ₂ = θ₂ → P.ι = ι → P.ϱ = ϱ → P.δ = δ → P.k = k →
      P.A₀ = A₀ → P.η = η → P.ψ = ψ → P.N = N → HypW P → H₀ ≤ P.H →
      1/5 ≤ P.g₁ → P.g₂ ≤ 7/10 → KcThm26.Family P.H k P.lam B₀ θ₂ →
    ∀ xmax l υ₁ : ℝ,
      xmax*(Lg P)^(-γ₀-1) ≤ (P.M : ℝ)*P.N₀ → KcShift95.Wide.Born.IsCells xmax l P.T → 0 < υ₁ → υ₁ ≤ 1 →
      (Lg P)^(-(2*d₁)) ≤ υ₁*min 1 (l/((P.M : ℝ)*P.N₀)) →
      (∀ b ∈ P.U, b ∈ A_Y P → KcShift95.Wide.Born.nuY P.H (N : ℝ) k P.lam P.T P.Y b ≤ υ₁) →
      (∀ c ρ, P.ext c ρ ↔ KcShift95.Wide.Born.G3 P.H (N : ℝ) k P.lam P.T P.Y P.D d₁ γ₀
        ((P.M : ℝ)*P.N₀) c ρ) →
      ‖T_RW P / (((P.D : ℝ)*P.Y*P.M*P.N₀) : ℂ)-avgMW P‖ ≤
        C₂*(Lg P)^(-(2*(RR P : ℝ))*(F+d₁)) ∧
      ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        ‖M_RW P s t₀ r‖ ≤ C₄*((Lg P)^(-F)*
          Real.sqrt (υ₁*min 1 (l/((P.M : ℝ)*P.N₀))))^(2*RR P) := by
  obtain ⟨C₂,hC₂,H₂,hH₂,he₂⟩ := minTransferAt_w N θ₂ ι ϱ δ k (F+d₁)
    hθ hι hθι hϱ hδ hδ2 hk (by linarith)
  obtain ⟨C₄,hC₄,H₄,he₄⟩ := KcShift95.Wide.Moment.propA11 θ₂ ι ϱ hθ hθ2 hι hθι hϱ
    F t A₀ d₁ γ₀ hF hFt hd hγ hA k hk h2t htd η ψ hη hψ B₀ hB2 hB
  refine ⟨C₂,C₄,hC₂,hC₄,max H₂ H₄,hH₂.trans (le_max_left _ _),?_⟩
  intro P hθP hιP hϱP hδP hkP hAP hηP hψP hNP hP hHP hg1 hg2 hFam xmax l υ₁ hX hT hu hu1 hud hov hext
  have hM : 1 ≤ P.M := by
    have hH : (1 : ℝ) ≤ P.H := by exact_mod_cast (by omega : 1 ≤ P.H)
    have hm := (Real.one_le_rpow hH hP.hδ0.le).trans hP.hM
    exact_mod_cast hm
  have hN₀ : 1 ≤ P.N₀ := by
    have hH : (1 : ℝ) ≤ P.H := by exact_mod_cast (by omega : 1 ≤ P.H)
    have hm := (Real.one_le_rpow hH hP.hδ0.le).trans hP.hN
    exact_mod_cast hm
  refine ⟨he₂ P hθP hιP hϱP hδP hkP hP hNP ((le_max_left _ _).trans hHP),?_⟩
  intro s hs t₀ ht r hr
  rw [model_eq]
  exact he₄ P.toPrmW (P.N : ℝ) xmax hθP hιP hϱP hkP hAP hηP hψP hg1 hg2
    ((le_max_right _ _).trans hHP) hFam hM hN₀ hP.hY1 (by simpa only [A_Y,hkP] using hP.hAY) hP.hD1 hP.hDhi hX l υ₁ hT hu hu1 hud
    (by simpa only [hNP,A_Y,hkP] using hov) (by simpa only [hNP] using hext) s hs t₀ ht r hr
end
end KcShift95.Transfer

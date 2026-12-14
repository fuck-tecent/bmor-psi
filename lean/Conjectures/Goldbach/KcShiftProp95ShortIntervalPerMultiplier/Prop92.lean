import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.LocalMinor
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Reduction.DyadicFinal
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Major.Final
namespace KcShift95
open scoped BigOperators
open Classical Finset Filter
open KcShiftTII KcShift95.Transfer KcShift95.Reduction
noncomputable section

set_option maxHeartbeats 7000000 in
/-- Localized weighted square at a fixed signed shift (the analytic core of Proposition 9.2).
The logarithmic height is identical for the actual sums, all arcs, and the model. -/
theorem prop92_square (N : ℤ) (hN : N ≠ 0) (θ ζ ι ϱ δ C E d₁ γ₀ t A A₁ A₂ B : ℝ) (k : ℕ)
    (hθ : 0 < θ) (hθ2 : θ < 1/2) (hθζ : θ < ζ) (hζh : 1/2 ≤ ζ) (hζ1 : ζ < 1)
    (hι : 0 < ι) (hθι : θ+ι < ϱ) (hϱ : ϱ < 1-θ) (hδ : 0 < δ) (hδ2 : δ ≤ 1/2)
    (hC : 0 < C) (hE : 0 < E) (hd : 0 ≤ d₁) (hγ : 0 ≤ γ₀) (hk : 1 ≤ k)
    (hF : 0 < E+4*C-2*ζ) (ht : E+4*C-2*ζ < t) (hA : t+d₁+3 ≤ A)
    (ht2 : 2*t+ϱ < ι*k) (htd : t+d₁+ϱ < ι*k)
    (hB2 : 2 ≤ B) (hBbad : 12*(2*(k:ℝ)*ι+(E+d₁+3)+4*C+3*A+3) ≤ B)
    (hB3 : g3Budget k ι d₁ γ₀ (E+d₁+1) C A ≤ B)
    (hBA11 : KcSec10.MW.BfunA11 k t A d₁ ≤ B)
    (hA₁ : 2*A₁ = (E+d₁+3)+10*A+1+2*C+2)
    (hA₂ : 2*A₂ = (E+d₁+3)+10*A+1+A+4*C+4)
    (hBM : 600*(4*A₂+2*(k:ℝ)+3)/δ^3 ≤ B)
    (η ψ : ℝ → ℝ) (hη : IsBump η) (hψ : IsCutoff ψ) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ᶠ H : ℕ in atTop,
    ∀ lam : ℕ → ℝ, KcThm26.Family H k lam B θ →
      (∀ p : ℕ, p.Prime → 2 < p → ¬ p ∣ H) →
    ∀ M N₀ a b c e Y : ℕ, Ranges (H:ℝ) δ M N₀ a b c e →
      a ≤ b → c ≤ e → 1 ≤ Y → (AY (H:ℝ) N k lam Y).Nonempty →
      |(N:ℝ)| ≤ (Y:ℝ)*M*N₀ →
    ∀ α β : ℕ → ℂ, Coeffs (H:ℝ) N C ζ ζ a b c e α β →
      (∀ τ : ℝ, |τ| ≤ (H:ℝ)^((5:ℝ)/2) →
        CondMStar (H:ℝ) N A A₁ M (KcSec10.Cells.tw α τ)) →
    ∀ U : Finset ℕ, ∀ T : ℕ → ℝ × ℝ, ∀ xmax l v : ℝ, xmax ≤ H →
      xmax*(Real.log (H:ℝ))^(-γ₀-1) ≤ (M:ℝ)*N₀ →
      Wide.Born.IsCells xmax l T → 0 < v → v ≤ 1 →
      (Real.log (H:ℝ))^(-(2*d₁)) ≤ v*min 1 (l/((M:ℝ)*N₀)) →
      (∀ b' ∈ U, b' ∈ KcThm26.AY H k lam Y → Wide.Born.nuY H (N:ℝ) k lam T Y b' ≤ v) →
    QYc (H:ℝ) N k lam η
      (fun a' n => ((KcSec10.W.setInd U a' * KcSec10.W.cellInd T a' n : ℝ):ℂ))
      (Ioc a b) (Ioc c e) α β Y ≤
      Cs*Vmass (H:ℝ) N k lam^2*((M:ℝ)*N₀)*(Y:ℝ)*
        (Real.log (H:ℝ))^(-E)*Real.sqrt (v*min 1 (l/((M:ℝ)*N₀))) := by
  let Er := E+d₁+1
  let En := E+d₁+3
  have hEr : 0 < Er := by unfold Er; linarith
  have hA0 : 1 < A := by linarith
  have hA₂0 : 0 < A₂ := by linarith
  have hi : 0 ≤ (k:ℝ)*ι := by positivity
  have hi' : 0 ≤ (k:ℝ)*ι-ι := by
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have h := mul_le_mul_of_nonneg_right hk1 hι.le
    linarith
  obtain ⟨C₄,hC₄,hminor⟩ := local_minor_sum N hN θ ζ ι ϱ δ C E d₁ γ₀ t A B k
    hθ hθ2 hθζ hζh hζ1 hι hθι hϱ hδ hδ2 hC hE hd hγ hk hF ht hA ht2 htd
    hB2 (by linarith) hB3 hBA11 η ψ hη hψ
  obtain ⟨C₁,hC₁,x₁,hx₁,hexc⟩ := excise_weighted θ ζ δ C Er ζ A B k
    hθ hθ2 hθζ hζ1 hδ hδ2 hC hEr hk (by linarith) hB2
    (by dsimp only [Er]; linarith) (by linarith) (by dsimp only [Er]; linarith)
    η ψ hη hψ N hN
  obtain ⟨C₂,hC₂,x₂,hx₂,hdy⟩ := weighted_dyadic θ ζ ι δ C Er ζ A B k
    hθ hθ2 hθζ hζh hι hδ hδ2 hC (by linarith) hB2 (by dsimp [Er]; linarith) hk η ψ hη hψ N hN
  obtain ⟨C₃,hC₃,x₃,hx₃,hmaj⟩ := KcShift95.Major.major_cells θ ζ δ C Er En ζ A A₁ A₂ B k
    hθ hθ2 hθζ hζ1 hδ hδ2 hC hEr (by dsimp [Er,En]; linarith) hk hA0 hA₂0 hA₁ hA₂
    hB2 (by linarith) hBM η ψ hη hψ N hN
  refine ⟨C₁+C₂+C₃+C₄,by positivity,?_⟩
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hminor,tendsto_natCast_atTop_atTop.eventually_ge_atTop x₁,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop x₂,tendsto_natCast_atTop_atTop.eventually_ge_atTop x₃,
    hlog.eventually_ge_atTop (1:ℝ)] with H hm hx1 hx2 hx3 hL
  intro lam hFam hf2 M N₀ a b c e Y hRg hab hce hY hAY hNY α β hCo hTw U T xmax l v hXmax hX hcell hv hv1 hvL hov
  let Q := QYc (H:ℝ) N k lam η
    (fun a' n => ((KcSec10.W.setInd U a' * KcSec10.W.cellInd T a' n:ℝ):ℂ))
    (Ioc a b) (Ioc c e) α β Y
  have hQ : 0 ≤ Q := by unfold Q QYc; exact sum_nonneg fun _ _ => sq_nonneg _
  have hcellQ : QYw (H:ℝ) N k lam η (KcSec10.W.cellTW U T) (Ioc a b) (Ioc c e) α β Y = (Q:ℂ) :=
    cell_square_eq (H:ℝ) N k lam η (Ioc a b) (Ioc c e) α β Y hY U T
  have hD : TIIData (H:ℝ) N k lam B θ δ C ζ ζ M N₀ a b c e α β := ⟨hFam,hRg,hCo⟩
  have hT : ∀ a, 0 ≤ (T a).1 ∧ (T a).1 ≤ (T a).2 ∧ (T a).2 ≤ (H:ℝ) :=
    fun a => let h := hcell.2.2 a; ⟨h.1,h.2.1,h.2.2.1.trans hXmax⟩
  have he := hexc (H:ℝ) hx1 lam M N₀ a b c e α β hD (KcSec10.W.cellTW U T) Y hY hAY
  rw [hcellQ] at he
  have hd' := hdy (H:ℝ) hx2 lam M N₀ a b c e α β hD (KcSec10.W.cellTW U T) Y hY hAY
  have hmaj' := hmaj (H:ℝ) hx3 lam M N₀ a b c e α β hD hTw Y hY hAY U T hT
  have hmin := hm lam hFam hf2 M N₀ a b c e Y hRg hab hce hY hAY hNY α β hCo U T xmax l v hX hcell hv hv1 hvL hov
  change 1 ≤ Real.log (H:ℝ) at hL
  obtain ⟨hu,hud⟩ := sqrthyp (Real.log (H:ℝ)) d₁ _ (zero_lt_one.trans_le hL) hvL
  let mass := Vmass (H:ℝ) N k lam^2*((M:ℝ)*N₀)*(Y:ℝ)
  let u := Real.sqrt (v*min 1 (l/((M:ℝ)*N₀)))
  have hM : 0 ≤ mass := by unfold mass; positivity
  have hmin' : _ ≤ C₄*mass*((Real.log (H:ℝ))^(-E)*u) := hmin.trans_eq (by unfold mass u; ring)
  have hreassoc (Ct : ℝ) : Ct*Vmass (H:ℝ) N k lam^2*((M:ℝ)*N₀)*(Y:ℝ)*(Real.log (H:ℝ))^(-Er) =
      Ct*mass*(Real.log (H:ℝ))^(-(E+d₁+1)) := by
    dsimp only [mass,Er]
    ring
  rw [hreassoc] at he hd' hmaj'
  exact (square_join hQ hM hL hud hC₁.le hC₂.le hC₃.le he hd' hmaj' hmin').trans_eq (by dsimp only [mass,u]; ring)
end
end KcShift95

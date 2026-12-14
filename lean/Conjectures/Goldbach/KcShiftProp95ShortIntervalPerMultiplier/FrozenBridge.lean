import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Uniform
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.BudgetMargin
namespace KcShift95
open scoped BigOperators
open Finset Filter Classical
noncomputable section

set_option maxHeartbeats 3000000 in
theorem prop95_core (γ : ℝ) (hγ : 0 < γ) (k : ℕ) (hk : 7+4*γ < (k:ℝ))
    (B : ℝ) (hB : budget (rho γ k) (rho γ k) (Fval γ k) (2*γ+1) (energy γ k) (coeff γ k) k ≤ B)
    (N : ℤ) (hN : N ≠ 0) (hNe : Even N) :
    ∃ K : ℝ, 0 < K ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ l : ℝ, 0 < l → l ≤ x → Real.sqrt (x*l) ≤ l*Real.log x^(γ+1/2) →
      ∀ u v : ℕ → ℝ, (∀ a ∈ stdSet k B x, 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ x ∧ v a-u a ≤ l) →
        ∑ a ∈ stdSet k B x,|err x N a (u a) (v a)| ≤
          K*(Real.sqrt (x*l)*Real.log x^(-γ-gap γ k/4-coeff γ k)*(Real.log (Real.log x))^2+
             x*Real.log x^(-5*γ-5)) := by
  obtain ⟨hg,hC,hCsm,_,hι,hιρ,hρ,hF,_,_⟩ := parameter_bounds hγ hk
  obtain ⟨t,B',ht,ht2,htd,hB',hB2,hBB'⟩ := inner_budget hγ hk hB
  let d := 2*γ+1
  let C := coeff γ k
  let E := energy γ k
  let ζ := 1-C
  let ι := iota γ k
  let ϱ := rho γ k
  let A := t+d+3
  let A₁ := ((E+d+3)+10*A+1+2*C+2)/2
  let A₂ := ((E+d+3)+10*A+1+A+4*C+4)/2
  let θ := min ((ϱ-ι)/2) (min ((1-ϱ)/2) (1/4))
  have hk1 : 1 ≤ k := by
    have hh : (1:ℝ) ≤ k := by linarith
    exact_mod_cast hh
  have hE : 0 < E := by unfold E energy; linarith
  have hζh : 1/2 ≤ ζ := by unfold ζ C; linarith
  have hζ1 : ζ < 1 := by unfold ζ C; linarith
  have hθ : 0 < θ := lt_min (by dsimp [ι,ϱ]; linarith) (lt_min (by dsimp [ϱ]; linarith) (by norm_num))
  have hθ4 : θ ≤ 1/4 := (min_le_right _ _).trans (min_le_right _ _)
  have hθι : θ+ι < ϱ := by
    have h := min_le_left ((ϱ-ι)/2) (min ((1-ϱ)/2) (1/4:ℝ))
    change θ ≤ (ϱ-ι)/2 at h
    change ι < ϱ at hιρ
    linarith
  have hϱ : ϱ < 1-θ := by
    have h : θ ≤ (1-ϱ)/2 := (min_le_right _ _).trans (min_le_left _ _)
    change ϱ < 1 at hρ
    linarith
  have hbud : 12*(2*(k:ℝ)*ι+(E+d+3)+4*C+3*A+3) ≤ B' ∧
      KcSec10.MW.BfunA11 k t A d ≤ B' ∧ 600*(4*A₂+2*(k:ℝ)+3)/(1/11:ℝ)^3 ≤ B' := by
    change max (max (12*(2*(k:ℝ)*ι+(E+d+3)+4*C+3*A+3))
      (10*(2*(k:ℝ)+3*A+1+t+d+2))) (600*(4*A₂+2*(k:ℝ)+3)/(1/11:ℝ)^3) ≤ B' at hB'
    rcases max_le_iff.mp hB' with ⟨h1,h3⟩
    rcases max_le_iff.mp h1 with ⟨h1,h2⟩
    exact ⟨h1,h2,h3⟩
  have hG3 : Transfer.g3Budget k ι d (5*γ+7) (E+d+1) C A ≤ B' := by
    refine le_trans ?_ hbud.1
    unfold Transfer.g3Budget KcSec10.Cells.K0of
    have hKi : 0 ≤ (k:ℝ)*ι := by positivity
    have hA : d+3 ≤ A := by
      have h : 0 < t := hF.trans ht
      unfold A
      linarith
    unfold d at *
    nlinarith only [hKi,hE,hC,hA,hγ]
  have hA₁ : 2*A₁ = (E+d+3)+10*A+1+2*C+2 := by unfold A₁; ring
  have hA₂ : 2*A₂ = (E+d+3)+10*A+1+A+4*C+4 := by unfold A₂; ring
  obtain ⟨K,hK,hU⟩ := uniform_intervals γ k hk1 hγ θ ζ ι ϱ C E t A A₁ A₂ B B'
    hθ (by linarith) (by linarith) hζh hζ1 hι hθι hϱ hC hE hF ht (le_refl _) ht2 htd hB2 hBB'
    hbud.1 hG3 hbud.2.1 hA₁ hA₂ hbud.2.2 N hN hNe
  have hh : ∀ᶠ x : ℝ in atTop, ∀ l : ℝ, 0 < l → l ≤ x → Real.sqrt (x*l) ≤ l*Real.log x^(γ+1/2) →
      ∀ u v : ℕ → ℝ, (∀ a ∈ stdSet k B x, 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ x ∧ v a-u a ≤ l) →
        ∑ a ∈ stdSet k B x,|err x N a (u a) (v a)| ≤
          (4*K)*(Real.sqrt (x*l)*Real.log x^(-γ-gap γ k/4-C)*(Real.log (Real.log x))^2+x*Real.log x^(-5*γ-5)) := by
    filter_upwards [hU,eventually_ge_atTop (4:ℝ),
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1] with x hU' hx hxLL
    intro l hl hlx hshort u v huv
    obtain ⟨hlog1,hlog2⟩ := analyticH_log hx
    let Lx := Real.log x
    let L := Real.log (analyticH x:ℝ)
    have hLx : 0 < Lx := Real.log_pos (by linarith)
    have hL := hLx.trans_le hlog1
    have hj := Real.log_le_log hL hlog2
    have hxLL' : 1 ≤ Real.log Lx := hxLL
    have hj' : 0 ≤ Real.log L ∧ Real.log L ≤ 2*Real.log Lx := by
      change Real.log L ≤ Real.log (2*Lx) at hj
      rw [Real.log_mul (by norm_num) hLx.ne'] at hj
      refine ⟨(by linarith : 0 ≤ Real.log Lx).trans (Real.log_le_log hLx hlog1),by linarith [Real.log_two_lt_d9]⟩
    have he : 5/2-C-E/2 = -γ-gap γ k/4-C := by unfold E energy; ring
    have h1 : L^(5/2-C-E/2) ≤ Lx^(-γ-gap γ k/4-C) := by
      rw [he]; exact Real.rpow_le_rpow_of_nonpos hLx hlog1 (by linarith)
    have h2 : L^(-5*γ-5) ≤ Lx^(-5*γ-5) :=
      Real.rpow_le_rpow_of_nonpos hLx hlog1 (by linarith)
    refine (hU' l hl hlx hshort u v huv).trans ?_
    have hm : Real.sqrt (x*l)*L^(5/2-C-E/2)*(Real.log L)^2 ≤
        Real.sqrt (x*l)*Lx^(-γ-gap γ k/4-C)*(2*Real.log Lx)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))
        (pow_le_pow_left₀ hj'.1 hj'.2 _) (sq_nonneg _) (by positivity)
    have hr : x*L^(-5*γ-5) ≤ x*Lx^(-5*γ-5) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have hn : 0 ≤ x*Lx^(-5*γ-5) := by positivity
    have hs := mul_le_mul_of_nonneg_left (add_le_add hm hr) hK.le
    exact hs.trans (by nlinarith [mul_nonneg hK.le hn])
  obtain ⟨x₁,hx₁⟩ := eventually_atTop.mp hh
  exact ⟨4*K,by positivity,max 3 x₁,le_max_left _ _,fun x hx => hx₁ x ((le_max_right _ _).trans hx)⟩
end
end KcShift95

import Conjectures.TriangleLogSaving.Am38.Contour

noncomputable section
namespace GramSum
open Complex Finset ArithmeticFunction
open scoped Classical

lemma frozenPt (t : ℝ) : pt (1/2) t = (1/2:ℂ)+I*t := by
  unfold pt
  push_cast
  ring

lemma CW_critical {y T : ℝ} (hy : 0 < y) (hT : 0 < T) (t : ℝ) :
    CW y T (pt (1/2) t) =
      (Gamma ((1/4:ℂ)+I*t/2)/Gamma ((1/4:ℂ)-I*t/2) *
        exp (I*(-t*Real.log Real.pi:ℝ))) * exp (I*(-t*Real.log y:ℝ)) *
        (Real.sin (Real.pi*(t/T-1)):ℂ)^4 := by
  rw [CW,sinWin,swArg_eq hT,multiplier]
  have h₁ : (Real.pi*(1/2-(1/2))/T:ℝ)=0 := by simp
  rw [h₁,ofReal_zero,mul_zero,add_zero,← ofReal_sin,frozenPt]
  have h₂ : ((1/2:ℂ)+I*t)/2 = (1/4:ℂ)+I*t/2 := by ring
  have h₃ : (1-((1/2:ℂ)+I*t))/2 = (1/4:ℂ)-I*t/2 := by ring
  have h₄ : ((1/2:ℂ)-((1/2:ℂ)+I*t))*(Real.log (Real.pi*y):ℂ) =
      I*(-t*Real.log Real.pi:ℝ)+I*(-t*Real.log y:ℝ) := by
    rw [Real.log_mul Real.pi_ne_zero hy.ne']
    push_cast
    ring
  rw [h₂,h₃,h₄,exp_add]
  ring

lemma seal_main (a q : ℕ) :
    -mainLimit a q = ((-3*(moebius q:ℝ))/(16*Real.pi*Real.sqrt ((a:ℝ)/q)*(q.totient:ℝ)):ℝ) := by
  unfold mainLimit
  push_cast
  ring

end GramSum

theorem Conjectures.TriangleLogSaving.Am38 : (
open MeasureTheory in
open scoped Classical in
RiemannHypothesis →
let ρ := fun y : ℝ => (1/2:ℂ)+Complex.I*y
let m := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full := fun (Γ : Finset ℝ) (I : Set ℝ) => ∀ y, y ∈ Γ ↔ y ∈ I ∧ 0 < m y
let e := fun u : ℝ => Complex.exp (Complex.I*u)

∀ a q : ℕ, 0 < a → 0 < q → Nat.Coprime a q →
let y := (a:ℝ)/q
let χ := fun g : ℝ =>
  Complex.Gamma ((1/4:ℂ)+Complex.I*g/2) /
  Complex.Gamma ((1/4:ℂ)-Complex.I*g/2) * e (-g*Real.log Real.pi)
∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 10 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
∃ Γ : Finset ℝ, full Γ (Set.Ioo T (2*T)) ∧
let W := ∑ g ∈ Γ, (m g:ℂ) * χ g * e (-g*Real.log y) *
 ((Real.sin (Real.pi*(g/T-1)):ℝ):ℂ)^4
let main := -3 * (ArithmeticFunction.moebius q:ℝ) /
  (16 * Real.pi * Real.sqrt y * Nat.totient q)
‖W/(T:ℂ) - main‖ ≤ ε
) := by
  intro rh
  dsimp only
  intro a q ha hq hc ε hε
  obtain ⟨B,hB,h⟩ := GramSum.limit_zero rh ha hq hc ε hε
  refine ⟨B,hB,fun T hT => ?_⟩
  obtain ⟨Γ,hΓ,he⟩ := h T hT
  refine ⟨Γ,?_,?_⟩
  · exact (by simpa only [GramSum.Full,GramSum.zeroMass,GramSum.frozenPt] using hΓ)
  · have hp : 0 < T := by linarith
    have hy : 0 < (a:ℝ)/q := by positivity
    have hs : GramSum.Szero ((a:ℝ)/q) T Γ =
        ∑ g ∈ Γ, (analyticOrderNatAt riemannZeta ((1/2:ℂ)+Complex.I*g):ℂ) *
          (Complex.Gamma ((1/4:ℂ)+Complex.I*g/2)/Complex.Gamma ((1/4:ℂ)-Complex.I*g/2) *
           Complex.exp (Complex.I*(-g*Real.log Real.pi:ℝ))) *
          Complex.exp (Complex.I*(-g*Real.log ((a:ℝ)/q):ℝ)) *
          (Real.sin (Real.pi*(g/T-1)):ℂ)^4 := by
      unfold GramSum.Szero
      apply Finset.sum_congr rfl
      intro g hg
      rw [GramSum.zeroMass,GramSum.CW_critical hy hp,GramSum.frozenPt]
      ring
    rw [hs,← sub_neg_eq_add,GramSum.seal_main] at he
    exact he
end

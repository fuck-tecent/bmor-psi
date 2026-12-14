import Mathlib
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.VanDerCorput
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.BilinearRemainder
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.FinalAssembly

private lemma hL3t_il : IwaniecLaborde.Lemma3TrivProp :=
  IwaniecLaborde.lemma3_trivial_bound

private lemma hL3p_il : IwaniecLaborde.Lemma3PoissonProp :=
  IwaniecLaborde.lemma3_poisson_b

private lemma hV4_il : IwaniecLaborde.Vdc4SqrtProp :=
  IwaniecLaborde.vdc_fourth_deriv_sqrt

private lemma hBil_il : IwaniecLaborde.BilinearRemProp := by
  intro ε J hε0 hε1
  obtain ⟨δ, hδ, C, hC, hbound⟩ :=
    IwaniecLaborde.bilinear_remA_of_expansion hL3t_il hL3p_il hV4_il ε hε0 hε1 J
  exact ⟨δ, C, hδ, hC, fun x y A B c cost hx hy1 hy2 _ _ hA hB hcost hexp =>
    hbound x y A B c cost hx hy1 hy2 hA hB hcost hexp⟩

private lemma hVDC_il : IwaniecLaborde.VdcInvProp :=
  IwaniecLaborde.vdc_inv_sum

theorem Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20 : (letI := Classical.propDecidable;
∃ (c : ℝ) (X₀ : ℕ), 0 < c ∧ 16 ≤ X₀ ∧
  ∀ (X : ℕ), X₀ ≤ X →
    let H : ℕ := Nat.floor ((X : ℝ) ^ ((9 : ℝ) / 20));
    c * (H : ℝ) / Real.log (X : ℝ) ≤
      (((Finset.Ioc X (X + H)).filter (fun n : ℕ =>
          n.primeFactorsList.length ≤ 2)).card : ℝ)) :=
  IwaniecLaborde.iwaniec_laborde_of_analytic hBil_il hVDC_il

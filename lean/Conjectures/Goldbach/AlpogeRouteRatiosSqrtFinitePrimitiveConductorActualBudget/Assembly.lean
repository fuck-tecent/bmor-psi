import Conjectures.Goldbach.AlpogeRouteRatiosSqrtFinitePrimitiveConductorActualBudget.Scalar
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtFinitePrimitiveConductorActualBudget.Support
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Totient
open MeasureTheory
namespace FiniteActualBudget
set_option maxHeartbeats 1200000 in
theorem assemble (actual : (by
  classical
  exact
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let point := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let S := fun (q : ℕ) [NeZero q] (s t : ℂ) =>
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q) * (deriv χ.LFunction s / χ.LFunction s) *
          (deriv (χ⁻¹).LFunction t / (χ⁻¹).LFunction t)
    let k : ℝ := 5/4
    let A := fun (a b x : ℝ) =>
      a/k + (5*a+b)*(x/k+1/k^2) +
      (4*a+5*b)*(x^2/k+2*x/k^2+2/k^3) +
      4*b*(x^3/k+3*x^2/k^2+6*x/k^3+6/k^4)
    ∀ (η : ℝ), 0 < η → η ≤ 1/16 → ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      let L := Real.log (2*(q : ℝ))
      let m := 3/(2*η)-1
      let a := 2+5*(3/2-η)+m*(4+L/2)
      let b := m/4
      let f := fun p : ℝ × ℝ => W (point η p.1) (point η p.2) *
        S q (point η p.1) (point η p.2)
      MeasureTheory.Integrable f ∧ ∀ T : ℝ, 0 ≤ T →
        (∫ p : ℝ × ℝ in {p : ℝ × ℝ | T < |p.1| ∨ T < |p.2|}, ‖f p‖) ≤
          8 * Real.exp 20 * (20 : ℝ)^(-2-2*η) * (q : ℝ) *
            Real.exp (-k*T) * A a b 0 * A a b T)) : (by
  classical
  exact
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let point := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let S := fun (q : ℕ) [NeZero q] (s t : ℂ) =>
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q) * (deriv χ.LFunction s / χ.LFunction s) *
          (deriv (χ⁻¹).LFunction t / (χ⁻¹).LFunction t)
    ∀ N : ℕ, 4000000000000000000 ≤ N →
      let η : ℝ := 1/32
      let mass := fun (q : ℕ) [NeZero q] =>
        ∫ p : ℝ × ℝ, ‖W (point η p.1) (point η p.2)*S q (point η p.1) (point η p.2)‖
      let Q := N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 24)
      (N : ℝ)^(2*η)/((N.totient : ℝ)*(2*Real.pi)^2) *
        (∑ q ∈ Q, if hq : q = 0 then 0 else @mass q ⟨hq⟩) ≤ 1/80) := by
  classical
  intro sinc w W point S N hN η mass Q
  have hN0 : 0 < N := by omega
  have hN' : (4000000000000000000:ℝ) ≤ N := by exact_mod_cast hN
  have hφ : 0 < (N.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hN0
  have hrestrict : (volume : Measure (ℝ×ℝ)).restrict {p | 0 < |p.1| ∨ 0 < |p.2|} = volume := by
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [(volume : Measure (ℝ×ℝ)).ae_ne (0,0)] with p hp
    change 0 < |p.1| ∨ 0 < |p.2|
    by_cases h : p.1=0
    · right
      exact abs_pos.mpr (fun h' => hp (Prod.ext h h'))
    · exact Or.inl (abs_pos.mpr h)
  let f := fun q : ℕ => if hq : q=0 then 0 else @mass q ⟨hq⟩
  have hsub : Q ⊆ Finset.Icc (3:ℕ) 24 := fun q h => Finset.mem_Icc.mpr (Finset.mem_filter.mp h).2
  have hloc (q : ℕ) (hq : q ∈ Q) : f q ≤ cap*(q:ℝ) := by
    obtain ⟨hq3,hq12⟩ := Finset.mem_Icc.mp (hsub hq)
    have hq0 : q ≠ 0 := by omega
    letI : NeZero q := ⟨hq0⟩
    have h := (actual η (by norm_num [η]) (by norm_num [η]) q hq3).2 0 le_rfl
    rw [hrestrict] at h
    simp only [f,dif_neg hq0]
    exact h.trans (local_est (by exact_mod_cast hq3) (by exact_mod_cast hq12))
  let good := Q.filter (fun q => q % 4 ≠ 2)
  let allGood := (Finset.Icc (3:ℕ) 24).filter (fun q => q % 4 ≠ 2)
  have hgood : good ⊆ allGood := by
    intro q hq
    obtain ⟨hqQ,hq2⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hsub hqQ,hq2⟩
  have hsum : (∑ q ∈ Q, f q) ≤ cap*227 := by
    calc
      _ = ∑ q ∈ good, f q := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ Q)
        intro q hqQ hq
        have h2 : q % 4 = 2 := by
          by_contra h
          exact hq (Finset.mem_filter.mpr ⟨hqQ,h⟩)
        obtain ⟨h3,h24⟩ := Finset.mem_Icc.mp (hsub hqQ)
        have h0 : q ≠ 0 := by omega
        letI : NeZero q := ⟨h0⟩
        have he : (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)) = ∅ :=
          Finset.filter_eq_empty_iff.mpr (fun χ _ => imprimitive_small h3 h24 h2 χ)
        simp [f,h0,mass,S,he]
      _ ≤ ∑ q ∈ good, cap*(q:ℝ) :=
        Finset.sum_le_sum (fun q hq => hloc q (Finset.mem_filter.mp hq).1)
      _ ≤ ∑ q ∈ allGood, cap*(q:ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hgood
        (fun q _ _ => mul_nonneg (by norm_num [cap]) (Nat.cast_nonneg q))
      _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        rw [← Nat.cast_sum]
        norm_num [allGood,show (∑ q ∈ (Finset.Icc (3:ℕ) 24).filter (fun q => q % 4 ≠ 2), q) = 227 by decide]
  rw [show 2*η = (1/16:ℝ) by norm_num [η]]
  exact normalize hN' hφ (SqrtPrincipalEndpoint.totient_bound hN0) hsum


end FiniteActualBudget

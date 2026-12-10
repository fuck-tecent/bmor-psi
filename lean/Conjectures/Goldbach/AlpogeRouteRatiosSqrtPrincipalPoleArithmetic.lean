import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalPoleArithmetic.Selector
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalPoleArithmetic.Geometric
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalPoleArithmetic.Compare
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalPoleArithmetic.Reindex
import Conjectures.Goldbach.AlpogeRouteRatiosPrincipalPositiveDivisorBudget

open MeasureTheory SqrtPole PositiveDivisors


theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalPoleArithmetic : (by
  classical
  exact
    let C₀ : ℝ := ∏' p : ℕ,
      if Nat.Prime p ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let a := fun d : ℕ =>
      if Odd d ∧ Squarefree d then
        ∏ p ∈ d.primeFactors, (1 : ℝ)/((p : ℝ)-2)
      else 0
    let SS := fun h : ℕ =>
      if Even h then 2*C₀*∑ d ∈ (h/2).divisors, a d else 0
    let sinc : ℝ → ℝ := fun u =>
      if u=1 then 1 else Real.sin (Real.pi*(u-1))/(Real.pi*(u-1))
    let F := fun u : ℝ =>
      (Real.pi/8)*u^2*Real.exp (20*(1-u))*(sinc u)^2
    ∀ N : ℕ, 1 ≤ N →
      Summable (fun h : ℕ => SS h*F ((h : ℝ)/N)) ∧
      |(∑' h : ℕ, SS h*F ((h : ℝ)/N)) -
        (N : ℝ)*(∫ u in Set.Ioi (0 : ℝ), F u)| ≤ 20*Real.exp 20*(1+Real.log (N : ℝ))) := by

  classical
  let C : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2<p then 1-1/((p:ℝ)-1)^2 else 1
  let J : ℝ := ∫ u in Set.Ioi (0:ℝ), F u
  let SS := fun h : ℕ => if Even h then 2*C*(∑ d ∈ (h/2).divisors, a d) else 0
  dsimp only
  have hw (u : ℝ) : (Real.pi/8)*u^2*Real.exp (20*(1-u))*
        (if u=1 then 1 else Real.sin (Real.pi*(u-1))/(Real.pi*(u-1)))^2 = F u := by
    unfold F SelectorDraft.w SelectorDraft.sinc; ring
  simp_rw [hw]
  intro N hN
  change Summable (fun h => SS h*F ((h:ℝ)/N)) ∧
      |(∑' h : ℕ, SS h*F ((h:ℝ)/N))-(N:ℝ)*J| ≤ 20*Real.exp 20*(1+Real.log N)
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  let δ := fun d : ℕ => 2*(d:ℝ)/(N:ℝ)
  let T := fun d : ℕ => ∑' k : ℕ, F (((k:ℝ)+1)*δ d)
  have hδ {d : ℕ} (hd : 0<d) : 0 < δ d := by dsimp [δ]; positivity
  have hJ : 0 ≤ J := integral_nonneg (fun u => positive u)
  have hT (d : ℕ) (hd : 0<d) : 0 ≤ T d ∧ T d ≤ Real.exp 20*(N:ℝ)/(2*d) := by
    refine ⟨tsum_nonneg (fun _ => positive _),?_⟩
    have h := geometric_grid (hδ hd) (Real.exp_nonneg 20) (fun _ hu => envelope hu) (grid (hδ hd)).1
    apply h.trans_eq
    dsimp only [δ]; simp only [div_div_eq_mul_div]
  have hdiff (d : ℕ) (hd : 0<d) : |T d-J*(N:ℝ)/(2*d)| ≤ Real.exp 20 := by
    have he : J*(N:ℝ)/(2*d) = J/δ d := by dsimp only [δ]; simp only [div_div_eq_mul_div]
    rw [he]
    exact (grid (hδ hd)).2
  let S := ∑' d : ℕ, a d/(d:ℝ)
  have hs : Summable (fun d : ℕ => a d/(d:ℝ)) := euler.1
  have hS : 1 ≤ S := by
    have h := hs.le_tsum 1 (fun d _ => div_nonneg (a_nonneg _) (Nat.cast_nonneg _))
    simpa [S,a] using h
  have hC : C*S=1 := euler.2
  have he : C = 1/S := (eq_div_iff (by linarith)).2 hC
  have hC0 : 0 ≤ C := by rw [he]; positivity
  have hC1 : C ≤ 1 := by rw [he,div_le_iff₀ (by linarith : 0<S)]; linarith
  have ha0 : a 0=0 := by simp [a]
  have hcmp := compare a T N (Real.exp 20) J C hN (Real.exp_nonneg 20) hJ main_mass.2
    a_nonneg ha0 hs hC0 hC1 hC (estimates N hN).1 (estimates N hN).2 hT hdiff
  have hr := regroup a (fun h : ℕ => F ((h:ℝ)/N)) T a_nonneg (fun _ => positive _) ha0 (by
    intro d hd
    apply (grid (hδ hd)).1.hasSum.congr_fun
    intro k
    apply congrArg F
    dsimp only [δ]; push_cast; ring) hcmp.1
  have hss : HasSum (fun h => SS h*F ((h:ℝ)/N)) ((2*C)*(∑' d, a d*T d)) := by
    apply (hr.mul_left (2*C)).congr_fun
    intro h; dsimp [SS]; split_ifs <;> ring
  exact ⟨hss.summable,by rw [hss.tsum_eq]; exact hcmp.2⟩

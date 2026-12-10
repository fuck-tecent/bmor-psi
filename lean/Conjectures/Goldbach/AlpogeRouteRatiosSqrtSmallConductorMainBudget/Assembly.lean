import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSmallConductorMainBudget.Scalar
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Totient
open MeasureTheory
namespace SmallConductorMain
set_option maxHeartbeats 1100000 in
theorem assemble (single : (by
  classical
  exact
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let a := fun d : ℕ =>
      if Odd d ∧ Squarefree d then ∏ p ∈ d.primeFactors, (1 : ℝ)/((p : ℝ)-2) else 0
    let C := fun q : ℕ => ∏' p : ℕ,
      if p.Prime ∧ 2 < p ∧ ¬ p ∣ q then 1-1/((p : ℝ)-1)^2 else 1
    let SS := fun (q h : ℕ) =>
      let b : ℕ := if Even q then 1 else 2
      if b ∣ h then (b : ℝ)*C q*(∑ d ∈ (h/b).divisors.filter (fun d => d.Coprime q), a d)
      else 0
    let F : ℝ → ℝ := fun u => (Real.pi/8)*u^2*(w u).re
    let K : ℕ → ℂ → ℂ := fun q z =>
      ((q : ℂ)/(q.totient : ℂ))^2 * riemannZeta z *
        (∏' p : ℕ, if p.Prime ∧ ¬ p ∣ q then
          (1-2/(p : ℂ)+(p : ℂ)^(-1-z))/(1-1/(p : ℂ))^2 else 1) *
        (∏ p ∈ q.primeFactors, (1-(p : ℂ)^(z-1)))
    ∀ N q : ℕ, 2 ≤ q → q ∣ N → 0 < N → ∀ δ : ℝ, 0 < δ → δ ≤ 1/8 →
      let z := fun y : ℝ => (δ : ℂ)+(y : ℂ)*Complex.I
      let f := fun y : ℝ => ((N : ℂ)/q)^(z y)*K q (z y)*((Real.pi/8 : ℝ) : ℂ)*mellin w (z y+2)
      MeasureTheory.Integrable f ∧
        ‖(∫ y : ℝ, f y)/((2*Real.pi : ℝ) : ℂ)‖ ≤
        ((q : ℝ)/(q.totient : ℝ))^2*(∑ d ∈ q.divisors, 1/(d : ℝ))*
          20*Real.exp 20*(1+Real.log (N : ℝ)))) : (by
  classical
  exact
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let a := fun d : ℕ =>
      if Odd d ∧ Squarefree d then ∏ p ∈ d.primeFactors, (1 : ℝ)/((p : ℝ)-2) else 0
    let C := fun q : ℕ => ∏' p : ℕ,
      if p.Prime ∧ 2 < p ∧ ¬ p ∣ q then 1-1/((p : ℝ)-1)^2 else 1
    let SS := fun (q h : ℕ) =>
      let b : ℕ := if Even q then 1 else 2
      if b ∣ h then (b : ℝ)*C q*(∑ d ∈ (h/b).divisors.filter (fun d => d.Coprime q), a d)
      else 0
    let F : ℝ → ℝ := fun u => (Real.pi/8)*u^2*(w u).re
    let K : ℕ → ℂ → ℂ := fun q z =>
      ((q : ℂ)/(q.totient : ℂ))^2 * riemannZeta z *
        (∏' p : ℕ, if p.Prime ∧ ¬ p ∣ q then
          (1-2/(p : ℂ)+(p : ℂ)^(-1-z))/(1-1/(p : ℂ))^2 else 1) *
        (∏ p ∈ q.primeFactors, (1-(p : ℂ)^(z-1)))
    let count : ℕ → ℕ := fun q =>
      if hq : q = 0 then 0 else
        letI : NeZero q := ⟨hq⟩
        if q=1 then 1 else (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card
    ∀ N : ℕ, 4000000000000000000 ≤ N → ∀ δ : ℝ, 0 < δ → δ ≤ 1/8 →
      let z := fun y : ℝ => (δ : ℂ)+(y : ℂ)*Complex.I
      let f := fun y : ℝ =>
        (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 12),
          (count q : ℂ)*((N : ℂ)/q)^(z y)*K q (z y)) *
          ((Real.pi/8 : ℝ) : ℂ)*mellin w (z y+2)
      MeasureTheory.Integrable f ∧
      ‖(∫ y : ℝ, f y)/(((N.totient : ℝ)*(2*Real.pi) : ℝ) : ℂ)‖ ≤ 1/256) := by
  classical
  intro sinc w a C SS F K count N hN δ hδ hδ1 z f
  have hN0 : 0<N := by omega
  have hφ : 0 < (N.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hN0
  have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  let Q := N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 12)
  let g := fun (q : ℕ) (y : ℝ) => ((N:ℂ)/q)^(z y)*K q (z y)*((Real.pi/8:ℝ):ℂ)*mellin w (z y+2)
  let Iq := fun q : ℕ => (∫ y : ℝ, g q y)/((2*Real.pi:ℝ):ℂ)
  have hs (q : ℕ) (hq : q ∈ Q) := single N q (by have hh := (Finset.mem_filter.mp hq).2.1; omega)
    (Nat.mem_divisors.mp (Finset.mem_filter.mp hq).1).1 hN0 δ hδ hδ1
  have hi (q : ℕ) (hq : q ∈ Q) : MeasureTheory.Integrable (fun y => (count q:ℂ)*g q y) :=
    ((hs q hq).1 : MeasureTheory.Integrable (g q)).const_mul _
  have hfeq : f = fun y : ℝ => ∑ q ∈ Q, (count q:ℂ)*g q y := by
    funext y
    dsimp only [f,g,Q]
    rw [Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [hfeq]
  refine ⟨MeasureTheory.integrable_finsetSum Q hi,?_⟩
  have heq : (∫ y : ℝ, ∑ q ∈ Q, (count q:ℂ)*g q y)/(((N.totient:ℝ)*(2*Real.pi):ℝ):ℂ) =
      (∑ q ∈ Q, (count q:ℂ)*Iq q)/(N.totient:ℂ) := by
    rw [MeasureTheory.integral_finsetSum _ hi,Finset.sum_div,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro q _
    rw [MeasureTheory.integral_const_mul]
    dsimp only [Iq]
    push_cast
    ring
  rw [heq,norm_div,Complex.norm_natCast]
  apply normalized (by exact_mod_cast hN) hφ (SqrtPrincipalEndpoint.totient_bound hN0)
  let c : ℝ := 36*20*500000000*(1+Real.log N)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hloc (q : ℕ) (hq : q ∈ Q) : ‖(count q:ℂ)*Iq q‖ ≤ c*(q:ℝ) := by
    obtain ⟨hq3,hq12⟩ := (Finset.mem_filter.mp hq).2
    have hq0 : q ≠ 0 := by omega
    letI : NeZero q := ⟨hq0⟩
    have hcount : count q ≤ q := by
      simp only [count,dite_eq_right hq0,ite_eq_right (show q ≠ 1 by omega)]
      exact local_count q
    have hsingle : ‖Iq q‖ ≤ ((q:ℝ)/q.totient)^2*(∑ d ∈ q.divisors,1/(d:ℝ))*20*Real.exp 20*(1+Real.log N) :=
      (hs q hq).2
    have hφratio := local_ratio hq3 hq12
    have hdivSum := local_divisors hq12
    have hdivSum0 : 0 ≤ ∑ d ∈ q.divisors,1/(d:ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
    have hab := mul_le_mul hφratio hdivSum hdivSum0 (by norm_num)
    have hval : ‖Iq q‖ ≤ c := by
      apply hsingle.trans
      apply mul_le_mul_of_nonneg_right _ (by linarith : 0 ≤ 1+Real.log (N:ℝ))
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hab]) (by norm_num)) exp_bound
        (Real.exp_nonneg _) (by norm_num)
    rw [norm_mul,Complex.norm_natCast,mul_comm c]
    exact mul_le_mul (by exact_mod_cast hcount) hval (norm_nonneg _) (by positivity)
  have hsub : Q ⊆ Finset.Icc (3:ℕ) 12 := fun q hq => Finset.mem_Icc.mpr (Finset.mem_filter.mp hq).2
  calc
    _ ≤ ∑ q ∈ Q, ‖(count q:ℂ)*Iq q‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ Q, c*(q:ℝ) := Finset.sum_le_sum hloc
    _ ≤ ∑ q ∈ Finset.Icc (3:ℕ) 12, c*(q:ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => mul_nonneg hc (Nat.cast_nonneg q))
    _ = c*75 := by
      rw [← Finset.mul_sum,← Nat.cast_sum]
      norm_num [show (∑ q ∈ Finset.Icc (3:ℕ) 12,q) = 75 by decide]
    _ = _ := by dsimp only [c]; ring

end SmallConductorMain

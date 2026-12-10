import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedZeroKernelDerivative

open Set MeasureTheory

namespace SignedZeroStieltjes
noncomputable section

private def step (m : ℝ → ℤ) (γ t : ℝ) : ℝ := if γ ≤ t then m γ else 0

private theorem summation {a b : ℝ} (hab : a≤b) (G : Finset ℝ) (m : ℝ → ℤ)
    (hG : ∀ γ ∈ G, γ ∈ Icc a b) (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) :
    let d := fun t => ∑ γ ∈ G, step m γ t
    (∑ γ ∈ G, (m γ:ℂ)*f γ) =
      (d b:ℂ)*f b - ∫ t in a..b, (d t:ℂ)*deriv f t := by
  classical
  intro d
  let term := fun γ => (Ici γ).indicator (fun t => (m γ:ℂ)*deriv f t)
  have hi (γ l r : ℝ) (hlr : l≤r) : IntervalIntegrable (term γ) volume l r := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).mpr
    exact ((continuous_const.mul hf.continuous_deriv_one).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).indicator measurableSet_Ici
  have atom (γ : ℝ) (hg : γ ∈ Icc a b) :
      (∫ t in a..b, term γ t) = (m γ:ℂ)*(f b-f γ) := by
    have left : (∫ t in a..γ, term γ t) = ∫ _ in a..γ, (0:ℂ) :=
      intervalIntegral.integral_congr_Ioo_of_le hg.1 (fun t ht =>
        Set.indicator_of_notMem (not_le.mpr ht.2) _)
    have right : (∫ t in γ..b, term γ t) = ∫ t in γ..b, (m γ:ℂ)*deriv f t :=
      intervalIntegral.integral_congr_Ioo_of_le hg.2 (fun t ht =>
        Set.indicator_of_mem ht.1.le _)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi γ a γ hg.1) (hi γ γ b hg.2),
      left,right,intervalIntegral.integral_zero,zero_add,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_deriv_eq_sub (fun t _ => (hf.differentiable (by norm_num)) t)
        (hf.continuous_deriv_one.intervalIntegrable ..)]
  have terms (t : ℝ) : (d t:ℂ)*deriv f t = ∑ γ ∈ G, term γ t := by
    simp only [d,Complex.ofReal_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro γ _
    by_cases h : γ≤t <;> simp [term,step,Set.indicator,Set.mem_Ici,h]
  simp_rw [terms]
  rw [intervalIntegral.integral_finsetSum (fun γ _ => hi γ a b hab)]
  have edge : (d b:ℂ) = ∑ γ ∈ G, (m γ:ℂ) := by
    simp only [d,Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun γ h => by simp [step,(hG γ h).2])
  rw [edge,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro γ h
  rw [atom γ (hG γ h)]
  ring
end
end SignedZeroStieltjes

open SignedZeroStieltjes

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedSignedZeroStieltjes : (by
  classical
  exact
    let M := fun j : ℕ => (j.factorial : ℝ)/(84 : ℝ)^(j+1)
    let A := fun j : ℕ => (j : ℝ)+1+5/2
    let Q := fun j k : ℕ =>
      (A j)^2*M (j+k)+(2*A j+1)*91*M (j+k+1)+91^2*M (j+k+2)
    let simple := fun (N j : ℕ) => Real.log (N : ℝ)*M j+M (j+1)
    let B := fun (N j : ℕ) =>
      (5/2 : ℝ)*(1/(N : ℝ))^(j+1)*Real.exp (-84/(N : ℝ))+2*Q j 0
    let C := fun (N j : ℕ) =>
      2*(Real.log (N : ℝ)*Q j 0+Q j 1+2*(A j*M j+91*M (j+1)))
    let H := fun (N j : ℕ) (η θ γ : ℝ) =>
      ∫ u : ℝ in Set.Ioi (0 : ℝ),
        let x := Real.exp u/(N : ℝ)
        let rate := (84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I
        (((1-Real.exp (-(5/2-η)*u))*x^(j+1) : ℝ) : ℂ)*
          Complex.exp (-rate*(x : ℂ))*Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
    let cap := fun (N j : ℕ) (γ : ℝ) =>
      if γ = 0 then M j else min (M j) (B N j/γ^2)
    let rateCap := fun (N j : ℕ) (γ : ℝ) =>
      if γ = 0 then simple N j else min (simple N j) (C N j/γ^2)
    ∀ (N j : ℕ) (η θ R : ℝ), 2 ≤ N → 0 < η → η ≤ 1/16 → |θ| ≤ 1 → 0 ≤ R →
      ∀ (G : Finset ℝ) (m : ℝ → ℤ), (∀ γ ∈ G, γ ∈ Set.Icc (-R) R) →
        let Δ := fun t : ℝ => ∑ γ ∈ G.filter (fun γ => γ ≤ t), (m γ : ℝ)
        let total := ∑ γ ∈ G, (m γ : ℂ)*H N j η θ γ
        total = (Δ R : ℂ)*H N j η θ R -
            (∫ t in (-R)..R, (Δ t : ℂ)*deriv (H N j η θ) t) ∧
        ‖total‖ ≤ abs (Δ R)*cap N j R+
          (∫ t in (-R)..R, abs (Δ t)*rateCap N j t)) := by
  classical
  intro M A Q simple B C H cap rateCap N j η θ R hN he he' ht hR G m hG Δ total
  have hk := Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedZeroKernelDerivative
    N j η θ hN he he' ht
  let f := H N j η θ
  have hf : ContDiff ℝ 1 f := hk.1
  have hb (t : ℝ) : ‖f t‖ ≤ cap N j t ∧ ‖deriv f t‖ ≤ rateCap N j t := hk.2 t
  have hab : -R ≤ R := by linarith
  have hd (t : ℝ) : Δ t = ∑ γ ∈ G, step m γ t := by simp [Δ,Finset.sum_filter,step]
  have eqn : total = (Δ R:ℂ)*f R - ∫ t in (-R)..R, (Δ t:ℂ)*deriv f t := by
    simp_rw [hd]
    exact summation hab G m hG f hf
  refine ⟨eqn,?_⟩
  have hdm : Measurable Δ := by
    simp_rw [show Δ = fun t => ∑ γ ∈ G, step m γ t from funext hd]
    have hs (γ : ℝ) : Measurable (step m γ) :=
      Measurable.ite (measurableSet_Ici (a:=γ)) measurable_const measurable_const
    fun_prop
  let K : ℝ := ∑ γ ∈ G, |(m γ:ℝ)|
  have hdK (t : ℝ) : |Δ t|≤K := by
    rw [hd]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
    intro γ _
    by_cases h : γ≤t <;> simp [step,h]
  have hp (t : ℝ) : 0≤rateCap N j t := (norm_nonneg _).trans (hb t).2
  have htop (t : ℝ) : rateCap N j t ≤ simple N j := by
    dsimp only [rateCap]
    split <;> simp
  have hm : Measurable (rateCap N j) := by
    apply Measurable.ite (measurableSet_singleton (0:ℝ)) measurable_const
    fun_prop
  have hi : IntervalIntegrable (fun t => |Δ t| *rateCap N j t) volume (-R) R := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    apply ((continuous_const (y:=K*simple N j)).integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono'
      (hdm.abs.mul hm).aestronglyMeasurable
    filter_upwards with t
    change ‖|Δ t| * rateCap N j t‖ ≤ K*simple N j
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (hp t))]
    exact mul_le_mul (hdK t) (htop t) (hp t) ((abs_nonneg _).trans (hdK t))
  have hpoint (t : ℝ) : ‖(Δ t:ℂ)*deriv f t‖ ≤ |Δ t| *rateCap N j t := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb t).2 (abs_nonneg _)
  have hnorm : IntervalIntegrable (fun t => ‖(Δ t:ℂ)*deriv f t‖) volume (-R) R := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hi).mono' (by
      have hcont := hf.continuous_deriv_one
      fun_prop)
    filter_upwards with t
    simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hpoint t
  rw [eqn]
  apply (norm_sub_le _ _).trans
  exact add_le_add (by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
                       exact mul_le_mul_of_nonneg_left (hb R).1 (abs_nonneg _))
    ((intervalIntegral.norm_integral_le_integral_norm hab).trans
      (intervalIntegral.integral_mono_on hab hnorm hi (fun t _ => hpoint t)))

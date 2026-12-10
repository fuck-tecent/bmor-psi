import Mathlib
open Complex Real Set MeasureTheory Filter
namespace ConcZeroChange
noncomputable def integrand (s r : ℂ) (x : ℝ) := (x:ℂ)^s*Complex.exp (-r*(x:ℂ))
lemma norm_integrand {x : ℝ} (hx : 0<x) (s r : ℂ) :
    ‖integrand s r x‖ = x^s.re*Real.exp (-(r.re*x)) := by
  simp [integrand,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx,Complex.norm_exp,Complex.mul_re]
lemma integrable {a : ℝ} (ha : 0<a) (s r : ℂ) (hr : 0<r.re) :
    IntegrableOn (integrand s r) (Ioi a) := by
  have hm : AEStronglyMeasurable (integrand s r) (volume.restrict (Ioi a)) := by unfold integrand; fun_prop
  by_cases h : 0 ≤ s.re
  · have hi : IntegrableOn (fun x : ℝ => x^s.re*Real.exp (-(r.re*x))) (Ioi 0) := by
      simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s:=s.re) (p:=1) (b:=r.re)
        (by linarith) (by norm_num) hr
    apply (hi.mono_set (Ioi_subset_Ioi ha.le)).mono' hm
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    exact (norm_integrand (ha.trans hx) s r).le
  · have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) a).const_mul (a^s.re)
    apply hi.mono' hm
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    rw [norm_integrand (ha.trans hx),← neg_mul]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ha (le_of_lt hx) (le_of_not_ge h)) (Real.exp_pos _).le

lemma power {n x : ℝ} (hn : 0<n) (hx : 0<x) (p : ℝ) (β : ℂ) :
    (x:ℂ)*((n:ℂ)^β*(x:ℂ)^((p:ℂ)+β-1)) =
    Complex.exp (β*((Real.log n+Real.log x:ℝ):ℂ))*((x^p:ℝ):ℂ) := by
  have hx' : (x:ℂ)≠0 := by exact_mod_cast hx.ne'
  have hn' : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_sub _ _ hx',Complex.cpow_one,Complex.cpow_add _ _ hx',Complex.ofReal_cpow hx.le]
  rw [Complex.cpow_def_of_ne_zero hn',Complex.cpow_def_of_ne_zero hx' β,← Complex.ofReal_log hn.le,
    ← Complex.ofReal_log hx.le]
  have h : β*((Real.log n+Real.log x:ℝ):ℂ) = (Real.log n:ℂ)*β+(Real.log x:ℂ)*β := by push_cast; ring
  rw [h,Complex.exp_add];field_simp
end ConcZeroChange
open ConcZeroChange
set_option maxRecDepth 5000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedZeroMomentCutoffTransform : (by
  classical
  exact
    let Q := fun (a : ℝ) (s rate : ℂ) =>
      ∫ x : ℝ in Set.Ioi a, (x : ℂ)^(s-1)*Complex.exp (-rate*(x : ℂ))
    let F := fun (N j : ℕ) (η θ u : ℝ) =>
      let x := Real.exp u/(N : ℝ)
      let rate := (84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I
      ((x^(1+η+(j : ℝ)) : ℝ) : ℂ)*Complex.exp (-rate*(x : ℂ))
    ∀ (N j : ℕ) (η θ d γ : ℝ), 2 ≤ N →
      let h := fun u : ℝ =>
        Complex.exp (((-(d : ℝ) : ℂ)+(γ : ℂ)*Complex.I)*(u : ℂ))*F N j η θ u
      let β := (-(d : ℝ) : ℂ)+(γ : ℂ)*Complex.I
      let rate := (84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I
      MeasureTheory.IntegrableOn h (Set.Ioi (0 : ℝ)) ∧
      (∫ u : ℝ in Set.Ioi (0 : ℝ), h u) =
        (N : ℂ)^β*Q (1/(N : ℝ)) (((1+η+(j : ℝ) : ℝ) : ℂ)+β) rate) := by
  intro Q F N j η θ d γ hN h β rate
  let n : ℝ := N
  let p : ℝ := 1+η+(j:ℝ)
  let X (u : ℝ) := Real.exp u/n
  have hn : 0<n := by dsimp [n]; exact_mod_cast (by omega : 0<N)
  have hx (u : ℝ) : 0<X u := div_pos (Real.exp_pos _) hn
  let g (x : ℝ) := (n:ℂ)^β*integrand ((p:ℂ)+β-1) rate x
  have hi : IntegrableOn g (Ioi (1/n)) :=
    (integrable (one_div_pos.mpr hn) _ rate (by dsimp [rate]; simp [Complex.mul_re])).const_mul _
  have himg : X '' (Ioi (0:ℝ)) = Ioi (1/n) := by
    ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact (div_lt_div_iff_of_pos_right hn).mpr (Real.one_lt_exp_iff.mpr hu)
    · intro hy
      change 1/n < y at hy
      have hny : 1<n*y := by simpa only [mul_comm y n] using ((div_lt_iff₀ hn).mp hy : (1:ℝ)<y*n)
      refine ⟨Real.log (n*y),Real.log_pos hny,?_⟩
      dsimp only [X]; rw [Real.exp_log (by linarith)]; field_simp
  have hder (u : ℝ) (_ : u ∈ Ioi 0) : HasDerivWithinAt X (X u) (Ioi 0) u :=
    ((Real.hasDerivAt_exp u).div_const n).hasDerivWithinAt
  have hinj : (Ioi (0:ℝ)).InjOn X := fun _ _ _ _ he =>
    Real.exp_injective ((div_left_inj' hn.ne').mp he)
  have he (u : ℝ) : |X u| • g (X u) = h u := by
    rw [abs_of_pos (hx u),Complex.real_smul]
    have hlog : Real.log n + Real.log (X u) = u := by
      dsimp [X];rw [Real.log_div (Real.exp_pos _).ne' hn.ne',Real.log_exp];ring
    have hpow := power hn (hx u) p β
    rw [hlog] at hpow
    change (X u:ℂ)*((n:ℂ)^β*((X u:ℂ)^((p:ℂ)+β-1)*Complex.exp (-rate*(X u:ℂ)))) =
      Complex.exp (β*(u:ℂ))*((((X u)^p:ℝ):ℂ)*Complex.exp (-rate*(X u:ℂ)))
    linear_combination Complex.exp (-rate*(X u:ℂ))*hpow
  have hh := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hder hinj g)
  rw [himg] at hh
  have hv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hinj g
  rw [himg] at hv
  simp only [he] at hh hv
  refine ⟨hh.mp hi,hv.symm.trans ?_⟩
  unfold g;rw [integral_const_mul];rfl

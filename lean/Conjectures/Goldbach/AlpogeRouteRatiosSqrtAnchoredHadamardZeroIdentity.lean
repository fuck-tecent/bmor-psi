import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity.Archimedean
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity.GBLinnikMajorAnalyticHadamardBridge
import Mathlib

open Complex Filter
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive
open GBLinnikMajorAnalyticGlobalRow GBLinnikMajorAnalyticHadamardInputs
open GBLinnikMajorAnalyticHadamardBridge GBLinnikWeilRightDecomp

set_option maxHeartbeats 2000000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let point := fun (u y : ℝ) => ((1/2+u : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let G := fun z : ℂ => deriv Complex.Gamma z / Complex.Gamma z
    let P := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
      if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1
    let M := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (γ : ℝ) =>
      (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat
    let D := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) =>
      deriv χ.LFunction z / χ.LFunction z
    let K := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u y γ : ℝ) =>
      (M q χ γ : ℂ)*((point u y-point 0 γ)⁻¹-(point (5/2) y-point 0 γ)⁻¹)
    GRH → ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ (u y : ℝ), 0 < u →
      let s := point u y
      let S := point (5/2) y
      let a := P q χ
      let Z := fun γ : ℝ => (M q χ γ : ℝ)*u/(u^2+(y-γ)^2)
      Summable (fun γ => ‖K q χ u y γ‖) ∧
      D q χ s-D q χ S =
        (∑' γ : ℝ, K q χ u y γ)+(G ((S+a)/2)-G ((s+a)/2))/2 ∧
      Summable Z ∧
      (∑' γ : ℝ, Z γ) =
        (D q χ s).re + Real.log ((q : ℝ)/Real.pi)/2+(G ((s+a)/2)).re/2) := by
  classical
  dsimp only
  simp only [add_zero]
  intro grh q inst hq χ hp u y hu
  have hr : rightNonvanishing := by
    intro N _ ψ s hs hs1
    by_cases h : 1 ≤ s.re
    · exact ψ.LFunction_ne_zero_of_one_le_re hs1 h
    · intro hz
      linarith [grh N ψ s (by linarith) (lt_of_not_ge h) hz]
  have hc : χ ≠ 1 := by
    intro he
    have hh := hp
    rw [he, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hh
    omega
  let z (t : ℝ) := point (1/2) t
  let hgt (w : zeros χ) := w.val.im
  have hz (w : zeros χ) : z (hgt w) = w.val := by
    apply Complex.ext
    · simp [z,point,Complex.mul_re,zero_re χ hc hp hr w]
    · simp [z,hgt,point,Complex.mul_im]
  have hinj : Function.Injective hgt := by
    intro a b e
    apply Subtype.ext
    rw [← hz a, ← hz b, e]
  let m (t : ℝ) := analyticOrderNatAt χ.completedLFunction (z t)
  have hm (w : zeros χ) : m (hgt w) = mult χ w := by
    unfold m mult analyticOrderNatAt
    rw [hz]
    congr 1
    change _ = analyticOrderAt (fun s : ℂ => (q:ℂ)^(s/2) * χ.completedLFunction s) _
    rw [analyticOrderAt_fun_mul (factor_analytic _) ((χ.differentiable_completedLFunction hc).analyticAt _),
        (factor_analytic (q := q) w.val).analyticOrderAt_eq_zero.mpr (factor_nonzero w.val), zero_add]
  have hm0 (t : ℝ) (h : t ∉ Set.range hgt) : m t = 0 := by
    have hn : χ.completedLFunction (z t) ≠ 0 := by
      intro he
      apply h
      exact ⟨⟨z t, by simp [completion,he]⟩, by simp [hgt,z,point,Complex.mul_im]⟩
    simp [m,analyticOrderNatAt,analyticOrderAt_eq_zero.mpr (.inr hn)]
  let s := point (1/2+u) y
  let S := point (1/2+5/2) y
  have hsr : 1/2 < s.re := by simp [s,point,Complex.mul_re]; linarith
  have hSr : 1/2 < S.re := by norm_num [S,point,Complex.mul_re]
  have nz (v : ℂ) (hv : 1/2 < v.re) : completion χ v ≠ 0 :=
    mul_ne_zero (factor_nonzero _) (completed_nonzero_right χ hr hc hv)
  let k (t : ℝ) := (m t : ℂ) * ((s-z t)⁻¹-(S-z t)⁻¹)
  let b (t : ℝ) := (m t : ℝ)*u/(u^2+(y-t)^2)
  have can := actual_canonical χ hc hp hr
  obtain ⟨B,hB⟩ := can
  obtain ⟨hs,e⟩ := hB s (nz s hsr)
  obtain ⟨hS,E⟩ := hB S (nz S hSr)
  have hsub : HasSum k (logDeriv (completion χ) s-logDeriv (completion χ) S) := by
    apply (hinj.hasSum_iff (f := k) (by intro t ht; simp [k,hm0 t ht])).mp
    rw [e,E,add_sub_add_left_eq_sub]
    convert hs.hasSum.sub hS.hasSum using 1
    funext w
    simp [Function.comp_def,k,hm,hz,term,mul_sub]
    ring
  have hb : HasSum b (logDeriv (completion χ) s).re := by
    apply (hinj.hasSum_iff (f := b) (by intro t ht; simp [b,hm0 t ht])).mp
    have row := (GBLinnikMajorAnalyticActualRow.dirichlet_row χ hc hp hr
      (actual_canonical χ hc hp hr) (σ := 1/2+u) (by linarith) y).div_const 2
    convert row using 1
    · funext w
      simp [Function.comp_def,b,hm,mult_eq_actual χ hc hp hr,hgt,lorentz]
      ring
    · ring
  let a : ℂ := if χ.Even then 0 else 1
  have decomp (v : ℂ) (hv : 1/2 < v.re) :
      logDeriv (completion χ) v = Complex.log (q:ℂ)/2 +
       (-Complex.log (Real.pi:ℂ)+Complex.digamma ((v+a)/2))/2 + logDeriv χ.LFunction v := by
    rw [log_deriv_normalized_nonzero χ hc (by linarith) (completed_nonzero_right χ hr hc hv),
        logDeriv_gammaFactor_eq_digamma (GBLinnikWeilRightDecomp.gamma_nonzero χ (by linarith))]
  refine ⟨hsub.summable.norm, ?_, hb.summable, ?_⟩
  · change logDeriv χ.LFunction s - logDeriv χ.LFunction S =
        (∑' t, k t) + (Complex.digamma ((S+a)/2)-Complex.digamma ((s+a)/2))/2
    rw [hsub.tsum_eq,decomp s hsr,decomp S hSr]
    ring
  · change (∑' t, b t) = (logDeriv χ.LFunction s).re + Real.log ((q:ℝ)/Real.pi)/2 +
        (Complex.digamma ((s+a)/2)).re/2
    rw [hb.tsum_eq,decomp s hsr,Real.log_div (by positivity) Real.pi_ne_zero]
    simp [Complex.add_re,Complex.log_re,abs_of_pos Real.pi_pos]
    ring

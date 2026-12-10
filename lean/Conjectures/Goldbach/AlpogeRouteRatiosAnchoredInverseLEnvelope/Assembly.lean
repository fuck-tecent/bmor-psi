import Conjectures.Goldbach.AlpogeRouteRatiosAnchoredInverseLEnvelope.Euler
import Conjectures.Goldbach.AlpogeRouteRatiosAnchoredInverseLEnvelope.Variation
namespace AnchoredInverse
set_option maxHeartbeats 1100000 in
theorem assemble (input : ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
  ∀ s : ℂ, 1/2 < s.re → s.re ≤ 2 →
    let x := s.re-1/2
    χ.LFunction s ≠ 0 ∧
    ‖deriv χ.LFunction s / χ.LFunction s‖ ≤
      2 + 5*(3/2-x) + (3/(2*x)-1)*(4+Real.log ((q : ℝ)*(2+|s.im|))/2)) : (by
  classical
  exact
    ∀ (η r : ℝ), 0 < η → η ≤ 1/16 → 1/2 < r → r ≤ 3/2 →
    let j := (3/2 : ℝ)*Real.log (r/η)-(r-η)
    let h := 2*(r-η)+5*((3/2)*(r-η)-(r^2-η^2)/2)
    let D := (1+1/(r-1/2))*Real.exp (h+4*j)
    0 ≤ j ∧ 0 < D ∧
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
        ∀ s : ℂ, s.re = 1/2+η →
          max ‖χ.LFunction s‖ ‖(χ.LFunction s)⁻¹‖ ≤
            D*((q : ℝ)*(2+|s.im|))^(j/2)) := by
  intro η r hη hη' hr hr' j h D
  have hηr : η ≤ r := by linarith
  have hr0 : 0 < r := hη.trans_le hηr
  have hc0 : 0 < 1+1/(r-1/2) := by positivity
  refine ⟨exponent_nonneg hη hηr hr', mul_pos hc0 (Real.exp_pos _), ?_⟩
  intro q _ hq χ hprim s hs
  let z : ℝ → ℂ := fun x => (x:ℂ)+((1/2:ℂ)+(s.im:ℂ)*Complex.I)
  have zre (x : ℝ) : (z x).re = x+1/2 := by simp [z]
  have zim (x : ℝ) : (z x).im = s.im := by simp [z]
  have zη : z η = s := by apply Complex.ext <;> simp only [zre,zim,hs] <;> ring
  let Q : ℝ := (q:ℝ)*(2+|s.im|)
  have hQ : 0<Q := by dsimp [Q]; positivity
  let k : ℝ := 4+Real.log Q/2
  let v := fun x : ℝ => (deriv χ.LFunction (z x)/χ.LFunction (z x)).re
  let F := fun x : ℝ => Real.log ‖χ.LFunction (z x)‖
  have hstrip (x : ℝ) (hx : x ∈ Set.Icc η r) :=
    input q hq χ hprim (z x) (by rw [zre]; linarith [hx.1]) (by rw [zre]; linarith [hx.2])
  have hχ : χ ≠ 1 := by
    intro he
    have h1 := (DirichletCharacter.isPrimitive_def _).mp hprim
    rw [he,DirichletCharacter.conductor_one] at h1
    omega
  have hd (x : ℝ) (hx : x ∈ Set.Icc η r) : HasDerivAt F (v x) x := by
    refine @hasDerivAt_log_norm (fun u : ℝ => χ.LFunction (z u)) (deriv χ.LFunction (z x)) x ?_ (hstrip x hx).1
    let c : ℂ := 1/2+(s.im:ℂ)*Complex.I
    have hL := (DirichletCharacter.differentiable_LFunction hχ (z x)).hasDerivAt
    have hz : HasDerivAt (fun u : ℂ => u+c) 1 (x:ℂ) := (hasDerivAt_id _).add_const _
    exact (by simpa only [Function.comp_def,mul_one] using hL.comp (↑x:ℂ) hz :
      HasDerivAt (fun u : ℂ => χ.LFunction (u+c)) (deriv χ.LFunction (z x)) (x:ℂ)).comp_ofReal
  have hv (x : ℝ) (hx : x ∈ Set.Icc η r) :
      |v x| ≤ 2+5*(3/2-x)+(3/(2*x)-1)*k := by
    apply (Complex.abs_re_le_norm (deriv χ.LFunction (z x) / χ.LFunction (z x))).trans
    simpa only [zre,zim,add_sub_cancel_right,Q,k] using (hstrip x hx).2
  have hb := anchor χ (s:=z r) (by rw [zre]; linarith)
  rw [zre,show r+1/2-1 = r-1/2 by ring,norm_inv] at hb
  have hpos (x : ℝ) (hx : x ∈ Set.Icc η r) := norm_pos_iff.mpr (hstrip x hx).1
  have hvar := variation hη hηr hd hv
  have hh := extend_anchor (hpos η (Set.left_mem_Icc.mpr hηr))
    (hpos r (Set.right_mem_Icc.mpr hηr)) hb hvar
  rw [zη] at hh
  rw [norm_inv]
  change max ‖χ.LFunction s‖ ‖χ.LFunction s‖⁻¹ ≤ D*Q^(j/2)
  apply hh.trans_eq
  change (1+1/(r-1/2))*Real.exp (h+j*k) = ((1+1/(r-1/2))*Real.exp (h+4*j))*Q^(j/2)
  rw [Real.rpow_def_of_pos hQ,show h+j*k = (h+4*j)+(Real.log Q*(j/2)) by dsimp [k]; ring,Real.exp_add]
  ring

end AnchoredInverse

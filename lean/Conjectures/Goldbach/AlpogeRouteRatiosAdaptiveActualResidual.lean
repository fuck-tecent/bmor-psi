import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Residual

open Filter Set
open scoped Topology

namespace GoldbachAdaptiveTransfer

theorem derivative_of_punctured_eq (f g : ℂ → ℂ) (h : f =ᶠ[𝓝[≠] (0 : ℂ)] g)
    (hg : ContinuousAt g 0) : deriv f 0 = 0 ∨ deriv f 0 = deriv g 0 := by
  by_cases hf : DifferentiableAt ℂ f 0
  · right
    have hc : f 0 = g 0 := tendsto_nhds_unique_of_eventuallyEq
      (hf.continuousAt.continuousWithinAt) (hg.continuousWithinAt) h
    have hd := hf.hasDerivAt.tendsto_slope_zero
    have hg' : HasDerivAt g (deriv f 0) 0 := by
      apply hasDerivAt_iff_tendsto_slope_zero.mpr
      refine hd.congr' ?_
      filter_upwards [h] with t ht
      simp only [zero_add, hc, ht]
    exact hg'.deriv.symm
  · exact Or.inl (deriv_zero_of_not_differentiableAt hf)

theorem derivative_of_eventually_either (f g : ℂ → ℂ)
    (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 ∨ f z = g z)
    (hg : ContinuousAt g 0) : deriv f 0 = 0 ∨ deriv f 0 = deriv g 0 := by
  by_cases he : f =ᶠ[𝓝[≠] (0 : ℂ)] g
  · exact derivative_of_punctured_eq f g he hg
  by_cases hf : DifferentiableAt ℂ f 0
  · left
    have hh : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ g z := by
      simpa only [Filter.Frequently, Filter.EventuallyEq, not_not] using he
    have hzero : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 :=
      (hh.and_eventually h).mono fun _ hz => hz.2.resolve_right hz.1
    have hc : f 0 = 0 := tendsto_nhds_unique_of_frequently_eq
      hf.continuousAt.continuousWithinAt tendsto_const_nhds hzero
    apply tendsto_nhds_unique_of_frequently_eq hf.hasDerivAt.tendsto_slope_zero tendsto_const_nhds
    apply hzero.mono
    intro z hz
    simp [hc,hz]
  · exact Or.inl (deriv_zero_of_not_differentiableAt hf)

theorem mixed_derivative_norm_le (f g : ℂ → ℂ → ℂ)
    (h : ∀ᶠ v in 𝓝[≠] (0 : ℂ), (fun u => f u v) =ᶠ[𝓝[≠] (0 : ℂ)] (fun u => g u v))
    (hcg : ∀ᶠ v in 𝓝[≠] (0 : ℂ), ContinuousAt (fun u => g u v) 0)
    (hdg : ContinuousAt (fun v => deriv (fun u => g u v) 0) 0) :
    ‖deriv (fun v => deriv (fun u => f u v) 0) 0‖ ≤
      ‖deriv (fun v => deriv (fun u => g u v) 0) 0‖ := by
  have he : ∀ᶠ v in 𝓝[≠] (0 : ℂ),
      deriv (fun u => f u v) 0 = 0 ∨
        deriv (fun u => f u v) 0 = deriv (fun u => g u v) 0 := by
    filter_upwards [h,hcg] with v hv hcv
    exact derivative_of_punctured_eq _ _ hv hcv
  rcases derivative_of_eventually_either _ _ he hdg with hz | heq
  · rw [hz,norm_zero]
    exact norm_nonneg _
  · rw [heq]

end GoldbachAdaptiveTransfer

open scoped Topology
open Complex Set Metric Filter
namespace GoldbachAdaptiveTransfer
noncomputable section
theorem inner_continuity {f:ℂ→ℂ→ℂ} {r C:ℝ} (hr:0<r) (_hC:0≤C)
    (hfirst:∀ v∈ball (0:ℂ) r, DifferentiableOn ℂ (fun u=>f u v) (ball 0 r))
    (hsecond:∀ u∈ball (0:ℂ) r, DifferentiableOn ℂ (fun v=>f u v) (ball 0 r))
    (hbound:∀ u∈ball (0:ℂ) r, ∀ v∈ball (0:ℂ) r, ‖f u v‖≤C) :
    ContinuousAt (fun v:ℂ=>deriv (fun u:ℂ=>f u v) 0) 0 := by
  have hz : (0:ℂ)∈ball (0:ℂ) r := mem_ball_self hr
  have hdiff (u:ℂ) (hu:u∈ball (0:ℂ) r) (v:ℂ) (hv:v∈ball (0:ℂ) r) :
      ‖f u v-f u 0‖≤2*C/r*‖v‖ := by
    have hmaps : MapsTo (f u) (ball (0:ℂ) r) (closedBall (f u 0) (2*C)) := by
      intro w hw
      rw [mem_closedBall,dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hbound u hu w hw,hbound u hu 0 hz])
    have hh:=Complex.norm_dslope_le_div_of_mapsTo_ball (hsecond u hu) hmaps hv
    by_cases hv0 : v=0
    · subst v
      simp
    · rw [dslope_of_ne (f u) hv0,slope_def_field,sub_zero,norm_div] at hh
      exact (div_le_iff₀ (norm_pos_iff.mpr hv0)).mp hh
  have hderivdiff (v:ℂ) (hv:v∈ball (0:ℂ) r) :
      ‖deriv (fun u:ℂ=>f u v) 0-deriv (fun u:ℂ=>f u 0) 0‖≤4*C/r^2*‖v‖ := by
    let g : ℂ→ℂ := fun u=>f u v-f u 0
    have hg : DifferentiableOn ℂ g (ball 0 r) := (hfirst v hv).sub (hfirst 0 hz)
    have hmaps : MapsTo g (ball (0:ℂ) r) (closedBall (g 0) (4*C/r*‖v‖)) := by
      intro u hu
      rw [mem_closedBall,dist_eq_norm]
      apply (norm_sub_le _ _).trans
      have hh:=hdiff u hu v hv
      have hh0:=hdiff 0 hz v hv
      change ‖f u v-f u 0‖+‖f 0 v-f 0 0‖≤_
      calc
        _ ≤ 2*C/r*‖v‖+2*C/r*‖v‖ := add_le_add hh hh0
        _ = _ := by ring
    have hh:=Complex.norm_deriv_le_div_of_mapsTo_ball hg hmaps hr
    have hvd := (hfirst v hv).differentiableAt (isOpen_ball.mem_nhds hz)
    have h0d := (hfirst 0 hz).differentiableAt (isOpen_ball.mem_nhds hz)
    have he : deriv g 0=deriv (fun u:ℂ=>f u v) 0-deriv (fun u:ℂ=>f u 0) 0 := deriv_sub hvd h0d
    rw [he] at hh
    apply hh.trans_eq
    field_simp
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
  · filter_upwards [ball_mem_nhds (0:ℂ) hr] with v hv
    exact hderivdiff v hv
  · simpa only [norm_zero, mul_zero] using
      (continuousAt_const (y := 4*C/r^2)).tendsto.mul (continuous_norm.continuousAt (x := (0:ℂ))).tendsto

end
end GoldbachAdaptiveTransfer
open scoped Classical Topology
open Complex Metric GouResidual GouDoubleMellin GouParityRecovery GouMainParity GouMainAnalytic

-- Disk estimates and coefficients follow AlpogeRouteRatiosRegularizedAdaptiveResidual
-- by fboostr, commit 1f0e34578e6867b8c5028f80facf563d1e1775f7.
-- The continuity estimate above follows GouMixedCauchy.mixed_bound by kronos-00 (a606aaa77).
private noncomputable def ordinaryResidual (q : ℕ) [NeZero q] (s t u v : ℂ) : ℂ :=
  doubleMellin s t * (parityRatio q (s+u) (t+v) s t -
    signedH q (s+u) (t+v) * GouRatiosInput.Zratio q (1-t-v) (1-s-u) s t)

private theorem ordinary_eq {q : ℕ} [NeZero q] (hq : 1 < q) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/16)
    {s t : ℂ} (hs : s.re = 1/2+η) (ht : t.re = 1/2+η)
    {u v : ℂ} (hu : ‖u‖ ≤ η/4) (hv : ‖v‖ ≤ η/4) (hu0 : u ≠ 0) (hv0 : v ≠ 0) :
    ordinaryResidual q s t u v = residual q (s+u) (t+v) s t := by
  have hsu := GouDiskBounds.shift_geometry hη hη1 hs hu
  have htv := GouDiskBounds.shift_geometry hη hη1 ht hv
  rw [residual_eq q hq (s+u) (t+v) s t
    (by linarith [hsu.1.1]) (by linarith [hsu.1.2]) (by linarith [htv.1.1]) (by linarith [htv.1.2])
    (by linarith [hsu.2.1.1,htv.2.1.1]) (by linarith [hsu.2.1.2,htv.2.1.2])]
  have h1 : 1-(t+v)+t ≠ 1 := by intro hh; apply hv0; linear_combination -hh
  have h2 : 1-(s+u)+s ≠ 1 := by intro hh; apply hu0; linear_combination -hh
  have ha : (1-(t+v))+(1-(s+u)) = 2-(s+u)-(t+v) := by ring
  have ho1 : 1-t-v = 1-(t+v) := by ring
  have ho2 : 1-s-u = 1-(s+u) := by ring
  rw [ordinaryResidual, ho1, ho2, GouRatiosInput.Zratio, ha,
    GouMainAnalytic.B_eq q (1-(t+v)) (1-(s+u)) s t h1 h2]
  simp only [div_eq_mul_inv]
  ring

private theorem smallerDisk (hGRH:GouRatioBounds.GRH) (q:ℕ) [NeZero q] (hq:1<q)
    {η ρ C:ℝ} (hρ:0<ρ) (hρη:ρ≤η/4) (hη:0<η) (hη1:η≤1/16) (hC:0≤C) (s t:ℂ)
    (hs:s.re=1/2+η) (ht:t.re=1/2+η)
    (hb:∀ u v:ℂ, ‖u‖≤ρ → ‖v‖≤ρ → ‖residual q (s+u) (t+v) s t‖≤C) :
    ‖deriv (fun v : ℂ => deriv (fun u : ℂ => ordinaryResidual q s t u v) 0) 0‖ ≤ 4*C/ρ^2 := by
  let g (u v : ℂ) := residual q (s+u) (t+v) s t
  have first : ∀ v ∈ ball (0:ℂ) ρ, DifferentiableOn ℂ (fun u => g u v) (ball 0 ρ) := by
    intro v hv
    have hvn : ‖v‖≤η/4 := (by simpa only [mem_ball,dist_zero_right] using hv : ‖v‖<ρ).le.trans hρη
    apply residual_curve_diff hGRH q hq isOpen_ball
      ((differentiableOn_const s).add differentiableOn_id) (differentiableOn_const (t+v))
    · intro u hu
      exact (GouDiskBounds.shift_geometry hη hη1 hs ((by simpa only [mem_ball,dist_zero_right] using hu : ‖u‖<ρ).le.trans hρη)).1
    · intro u hu
      exact (GouDiskBounds.shift_geometry hη hη1 ht hvn).1
    · intro u hu
      have hun : ‖u‖≤η/4 := (by simpa only [mem_ball,dist_zero_right] using hu : ‖u‖<ρ).le.trans hρη
      have hsu:=GouDiskBounds.shift_geometry hη hη1 hs hun
      have htv:=GouDiskBounds.shift_geometry hη hη1 ht hvn
      change 1<(s+u).re+(t+v).re
      linarith [hsu.2.1.1,htv.2.1.1]
    · rw [hs]; linarith
    · rw [ht]; linarith
  have second : ∀ u ∈ ball (0:ℂ) ρ, DifferentiableOn ℂ (fun v => g u v) (ball 0 ρ) := by
    intro u hu
    have hun : ‖u‖≤η/4 := (by simpa only [mem_ball,dist_zero_right] using hu : ‖u‖<ρ).le.trans hρη
    apply residual_curve_diff hGRH q hq isOpen_ball
      (differentiableOn_const (s+u)) ((differentiableOn_const t).add differentiableOn_id)
    · intro v hv
      exact (GouDiskBounds.shift_geometry hη hη1 hs hun).1
    · intro v hv
      exact (GouDiskBounds.shift_geometry hη hη1 ht ((by simpa only [mem_ball,dist_zero_right] using hv : ‖v‖<ρ).le.trans hρη)).1
    · intro v hv
      have hvn : ‖v‖≤η/4 := (by simpa only [mem_ball,dist_zero_right] using hv : ‖v‖<ρ).le.trans hρη
      have hsu:=GouDiskBounds.shift_geometry hη hη1 hs hun
      have htv:=GouDiskBounds.shift_geometry hη hη1 ht hvn
      change 1<(s+u).re+(t+v).re
      linarith [hsu.2.1.1,htv.2.1.1]
    · rw [hs]; linarith
    · rw [ht]; linarith
  have bound : ∀ u ∈ ball (0:ℂ) ρ, ∀ v ∈ ball (0:ℂ) ρ, ‖g u v‖≤C := by
    intro u hu v hv
    exact hb u v (by simpa only [mem_ball,dist_zero_right] using hu : ‖u‖<ρ).le
      (by simpa only [mem_ball,dist_zero_right] using hv : ‖v‖<ρ).le

  have hnb : ball (0:ℂ) ρ ∈ 𝓝[≠] (0:ℂ) :=
    nhdsWithin_le_nhds (ball_mem_nhds _ hρ)
  have he : ∀ᶠ v in 𝓝[≠] (0:ℂ), (fun u => ordinaryResidual q s t u v) =ᶠ[𝓝[≠] (0:ℂ)] (fun u => g u v) := by
    filter_upwards [hnb, self_mem_nhdsWithin] with v hv hv0
    filter_upwards [hnb, self_mem_nhdsWithin] with u hu hu0
    exact ordinary_eq hq hη hη1 hs ht
      ((by simpa only [mem_ball, dist_zero_right] using hu : ‖u‖ < ρ).le.trans hρη)
      ((by simpa only [mem_ball, dist_zero_right] using hv : ‖v‖ < ρ).le.trans hρη)
      hu0 hv0
  have hc : ∀ᶠ v in 𝓝[≠] (0:ℂ), ContinuousAt (fun u => g u v) 0 := by
    filter_upwards [hnb] with v hv
    exact ((first v hv).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).continuousAt
  exact (GoldbachAdaptiveTransfer.mixed_derivative_norm_le _ g he hc
    (GoldbachAdaptiveTransfer.inner_continuity hρ hC first second bound)).trans
    (GouMixedCauchy.mixed_bound hρ hC first second bound)

private theorem selectorSinc (x : ℝ) : Real.sinc (Real.pi*(x-1)) =
    if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1)) := by
  by_cases hx : x=1
  · simp [hx]
  · rw [if_neg hx, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hx))]

set_option maxHeartbeats 1400000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosAdaptiveActualResidual : (by
  classical
  exact let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let Zq := fun (q : ℕ) (a b c d : ℂ) => ζq q (a + b) * ζq q (c + d) / (ζq q (a + d) * ζq q (b + c)) * Aq q a b c d
    let prim := fun (q : ℕ) [NeZero q] => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let Me := fun (q : ℕ) [NeZero q] (e : ℕ) => ((prim q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    let Xqe := fun (q e : ℕ) (s : ℂ) => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) * Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)
    let Hq := fun (q : ℕ) [NeZero q] (a b : ℂ) => (Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b + (Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b
    let raw := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ) * Zq q a b s t + Hq q a b * Zq q (1-b) (1-a) s t
    let box := fun (q : ℕ) (η : ℝ) (a b s t : ℂ) =>
      a.re = 1/2 ∧ b.re = 1/2 ∧ s.re = 1/2+η ∧ t.re = 1/2+η ∧
      max (max |a.im| |b.im|) (max |s.im| |t.im|) ≤ 100 * Real.log (2 * (q : ℝ))
    let M := fun (q : ℕ) [NeZero q] (a b s t V : ℂ) =>
      if a+b=1 then Filter.Tendsto (fun z : ℂ => raw q z b s t)
        (nhdsWithin a {a}ᶜ) (nhds V) else V = raw q a b s t
    let RC := fun (ω : ℝ) =>
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (q : ℕ) [NeZero q], 1 < q → ∀ a b s t : ℂ, box q η a b s t → ∃ V : ℂ,
          M q a b s t V ∧
          ‖(∑ χ ∈ prim q, DirichletCharacter.LFunction χ a * DirichletCharacter.LFunction (star χ) b /
              (DirichletCharacter.LFunction χ s * DirichletCharacter.LFunction (star χ) t)) - V‖ ≤
            C * (q : ℝ) ^ (1 - ω + ε) * (1 + max (max |a.im| |b.im|) (max |s.im| |t.im|)) ^ B
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma s * Complex.Gamma t / Complex.Gamma (s+t) * mellin w (s+t)
    let signedH := fun (q : ℕ) [NeZero q] (a b : ℂ) =>
      (Me q 0 : ℂ)*Xqe q 0 a*Xqe q 0 b-(Me q 1 : ℂ)*Xqe q 1 a*Xqe q 1 b
    let signedR := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ∑ χ ∈ prim q, χ (-1 : ZMod q) *
        (χ.LFunction a * (star χ).LFunction b / (χ.LFunction s * (star χ).LFunction t))
    let F := fun (q : ℕ) [NeZero q] (s t u v : ℂ) =>
      W s t * (signedR q (s+u) (t+v) s t -
        signedH q (s+u) (t+v) * Zq q (1-t-v) (1-s-u) s t)
    ∀ ω : ℝ, 0 < ω → ω ≤ 1/2 → RC ω → GRH →
      ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1/16 ∧ ∀ η : ℝ, 0 < η → η < η₁ →
        ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
          ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ s t : ℂ,
            s.re = 1/2+η → t.re = 1/2+η →
            |s.im| ≤ 5*Real.log (2*(q : ℝ)) → |t.im| ≤ 5*Real.log (2*(q : ℝ)) →
            ‖deriv (fun v : ℂ => deriv (fun u : ℂ => F q s t u v) 0) 0‖ ≤
              C*Real.exp 2*(q : ℝ)^(1-ω+84*η+ε) *
                max ((4/η)^2) ((42*Real.log (q : ℝ))^2) *
                (1+|s.im|)^3*(1+|t.im|)^3) := by
  classical
  dsimp only
  intro ω hω hω' hRC hGRH
  have hinput : GouRatiosInput.RC ω := by
    simpa only [GouRatiosInput.RC, GouRatiosInput.box, GouRatiosInput.mainValue,
      GouRatiosInput.raw, GouRatiosInput.Zratio, GouMainAnalytic.Z, GouMainAnalytic.H,
      GouMainAnalytic.Me, GouMainAnalytic.P, GouMainAnalytic.X, GouReciprocalKernel.finiteEuler,
      GouEulerStrip.A, GouEulerStrip.factor, GouParityRecovery.ratio, GouParityRecovery.prim,
      MulChar.star_eq_inv] using hRC
  obtain ⟨η₀,hη₀,B,hB,hin⟩ := hinput
  refine ⟨min η₀ (1/16), lt_min hη₀ (by norm_num), min_le_right _ _, ?_⟩
  intro η hη hsmall ε hε
  have hη1 := lt_of_lt_of_le hsmall (min_le_right _ _)
  let ρ := min (η/4) (ε/168)
  have hρ : 0<ρ := lt_min (by positivity) (by positivity)
  have hρη : ρ≤η/4 := min_le_left _ _
  have hρε : ρ≤ε/168 := min_le_right _ _
  obtain ⟨C,hC,bound⟩ := GouContinuedPair.continued_pair hGRH hω' hB hin hη
    (lt_of_lt_of_le hsmall (min_le_left _ _)) (by linarith) (show 0<ε/2 by positivity)
  obtain ⟨K,hK,weighted⟩ := GouParityError.weighted_bound η hη
  obtain ⟨D,hD,directBound⟩ := direct_disk_bound hGRH hη hη1.le
  refine ⟨4*(K*C+D)/ρ^2,by positivity,?_⟩
  intro q _ hq s t hs ht hS hT
  let P := (q:ℝ)^(1-ω+84*η+ε)
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1≤q by omega)
  have hP : 1≤P := Real.one_le_rpow hq' (by linarith)
  have hexp : (q:ℝ)^(1-ω+8*(η+ρ)*(10+ω)+ε/2) ≤ P := by
    apply Real.rpow_le_rpow_of_exponent_le hq'
    nlinarith [mul_nonneg (show 0≤η+ρ by positivity) (show 0≤1/2-ω by linarith)]
  let W := (1+|s.im|)^3*(1+|t.im|)^3
  have hW : 0≤W := by dsimp [W]; positivity
  have normBound (u v : ℂ) (hu : ‖u‖≤ρ) (hv : ‖v‖≤ρ) :
      ‖residual q (s+u) (t+v) s t‖ ≤ (K*C+D)*P*W := by
    have hδ : 0 < η+ρ := by positivity
    have hδ' : η+ρ ≤ 1/8 := by linarith
    have hlog : 1 ≤ Real.log (2*(q:ℝ)) := by
      have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
      have hh := Real.log_le_log (Real.exp_pos 1)
        (show Real.exp 1 ≤ 2*(q:ℝ) by linarith [Real.exp_one_lt_three])
      simpa only [Real.log_exp] using hh
    have shifted (x w : ℂ) (hx : x.re=1/2+η) (hw : ‖w‖≤ρ)
        (hh : |x.im|≤5*Real.log (2*(q:ℝ))) :
        |(x+w).re-1/2| ≤ η+ρ ∧ 1/2+η-ρ ≤ (x+w).re ∧
        |(x+w).im| ≤ 10*Real.log (2*(q:ℝ)) := by
      have hr := abs_le.mp ((Complex.abs_re_le_norm w).trans hw)
      have hi := (Complex.abs_im_le_norm w).trans hw
      simp only [Complex.add_re, Complex.add_im, hx]
      refine ⟨abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩,
        by linarith [hr.1], by linarith [abs_add_le x.im w.im]⟩
    obtain ⟨hA,hAl,hAi⟩ := shifted s u hs hu hS
    obtain ⟨hB',hBl,hBi⟩ := shifted t v ht hv hT
    have hz : η+ρ ≤ |(s+u).re+(t+v).re-1| := by
      apply le_trans _ (le_abs_self _)
      linarith
    have hS' : |s.im|≤10*Real.log (2*(q:ℝ)) := by linarith
    have hT' : |t.im|≤10*Real.log (2*(q:ℝ)) := by linarith
    have direct := bound q hq (η+ρ) hδ hδ' (s+u) (t+v) s t hA hB' hz hs ht hAi hBi hS' hT'
    have refl (x : ℂ) : |(1-x).re-1/2| = |x.re-1/2| := by
      rw [Complex.sub_re, Complex.one_re, show 1-x.re-1/2 = -(x.re-1/2) by ring, abs_neg]
    have reflIm (x : ℂ) : |(1-x).im| = |x.im| := by simp
    have hz' : η+ρ ≤ |(1-(t+v)).re+(1-(s+u)).re-1| := by
      simpa only [Complex.sub_re, Complex.one_re,
        show 1-(t+v).re+(1-(s+u).re)-1 = -((s+u).re+(t+v).re-1) by ring, abs_neg] using hz
    have reflected := bound q hq (η+ρ) hδ hδ' (1-(t+v)) (1-(s+u)) s t
      (by simpa only [refl] using hB') (by simpa only [refl] using hA) hz' hs ht
      (by simpa only [reflIm] using hBi) (by simpa only [reflIm] using hAi) hS' hT'
    have hsu := GouDiskBounds.shift_geometry hη hη1.le hs (hu.trans hρη)
    have htv := GouDiskBounds.shift_geometry hη hη1.le ht (hv.trans hρη)
    have hw := weighted q (s+u) (t+v) s t
      (by linarith [hsu.1.1]) (by linarith [hsu.1.2]) (by linarith [htv.1.1]) (by linarith [htv.1.2])
      (by rw [hs]; linarith) (by rw [hs]; linarith) (by rw [ht]; linarith) (by rw [ht]; linarith)
      (by linarith [hsu.2.1.1,htv.2.1.1]) (by linarith [hsu.2.1.2,htv.2.1.2])
      hsu.2.2.2 htv.2.2.2 (C*P) (by positivity)
      (direct.trans (mul_le_mul_of_nonneg_left hexp hC.le))
      (reflected.trans (mul_le_mul_of_nonneg_left hexp hC.le))
    have hd := directBound q s t hs ht u v (hu.trans hρη) (hv.trans hρη)
    have hpow (x : ℝ) : (1+|x|)^2 ≤ (1+|x|)^3 :=
      pow_le_pow_right₀ (by linarith [abs_nonneg x]) (by omega)
    have hw' : ‖GouParityError.weightedError q (s+u) (t+v) s t‖ ≤ (K*(C*P))*W := by
      apply hw.trans
      calc
        _ ≤ K*(C*P)*(1+|s.im|)^3*(1+|t.im|)^3 := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hpow s.im) (by positivity))
            (hpow t.im) (sq_nonneg _) (by positivity)
        _ = _ := by dsimp only [W]; ring
    have hd' : ‖directWeighted q (s+u) (t+v) s t‖ ≤ (D*P)*W := by
      apply hd.trans
      rw [mul_assoc D]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hD.le hP) hW
    unfold GouResidual.residual
    calc
      _ ≤ ‖GouParityError.weightedError q (s+u) (t+v) s t‖ + ‖directWeighted q (s+u) (t+v) s t‖ := norm_add_le _ _
      _ ≤ (K*(C*P))*W+(D*P)*W := add_le_add hw' hd'
      _ = _ := by ring
  have hh := smallerDisk hGRH q (by omega) hρ hρη hη hη1.le (by positivity) s t hs ht normBound
  have hfactor : 1 ≤ max ((4/η)^2) ((42*Real.log (q:ℝ))^2) := by
    apply le_trans _ (le_max_left _ _)
    have hr : 1 ≤ 4/η := (le_div_iff₀ hη).mpr (by linarith)
    nlinarith [sq_nonneg (4/η-1)]
  have hcoef : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have htarg : ‖deriv (fun v : ℂ => deriv (fun u : ℂ => ordinaryResidual q s t u v) 0) 0‖ ≤
      (4*(K*C+D)/ρ^2)*Real.exp 2*(q:ℝ)^(1-ω+84*η+ε)*
        max ((4/η)^2) ((42*Real.log (q:ℝ))^2)*(1+|s.im|)^3*(1+|t.im|)^3 := by
    apply hh.trans
    calc
      _ = (4*(K*C+D)/ρ^2)*1*P*1*(1+|s.im|)^3*(1+|t.im|)^3 := by dsimp [W]; ring
      _ ≤ _ := by dsimp [P]; gcongr
  have hform := GouDoubleMellin.doubleMellin_formula (s:=s) (t:=t) (by linarith) (by linarith)
  simpa only [ordinaryResidual,hform,GouExactSelector.select,selectorSinc,GouParityRecovery.parityRatio,
    GouParityRecovery.prim,GouMainParity.signedH,GouMainAnalytic.Me,GouMainAnalytic.P,GouMainAnalytic.X,
    GouRatiosInput.Zratio,GouMainAnalytic.Z,GouReciprocalKernel.finiteEuler,GouEulerStrip.A,
    GouEulerStrip.factor,MulChar.star_eq_inv,← sub_sub] using htarg

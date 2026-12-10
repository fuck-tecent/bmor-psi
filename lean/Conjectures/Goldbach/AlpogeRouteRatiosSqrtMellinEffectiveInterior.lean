import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinExplicitParity
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinWideBox
import Conjectures.Goldbach.AlpogeRouteRatiosSharpMixedCauchy
import Conjectures.Goldbach.AlpogeRouteRatiosExplicitAffineTransfer

open scoped Classical Topology
open Complex Metric GouResidual GouDoubleMellin GouParityRecovery GouMainParity GouMainAnalytic
private theorem invZetaAt (q : ℕ) (s : ℂ) :
    GouReciprocalKernel.invZetaQ q s =
      if s = 1 then 0 else (GouMainAnalytic.Z q s)⁻¹ := by
  by_cases h : s = 1 <;>
    simp [GouReciprocalKernel.invZetaQ, GouReciprocalKernel.invZeta,
      GouMainAnalytic.Z, h, div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 1200000 in
private theorem smallerDisk (hGRH:GouRatioBounds.GRH) (q:ℕ) [NeZero q] (hq:1<q)
    {η ρ C:ℝ} (hρ:0<ρ) (hρη:ρ≤η/4) (hη:0<η) (hη1:η≤1/16) (hC:0≤C) (s t:ℂ)
    (hs:s.re=1/2+η) (ht:t.re=1/2+η)
    (hb:∀ u v:ℂ, ‖u‖≤ρ → ‖v‖≤ρ → ‖SqrtWideCore.shiftedError q (s+u) (t+v) s t‖≤C) :
    ‖deriv (fun v : ℂ => deriv (fun u : ℂ => SqrtWideCore.shiftedError q (s+u) (t+v) s t) 0) 0‖≤C/ρ^2 := by
  apply Conjectures.Goldbach.AlpogeRouteRatiosSharpMixedCauchy _ _ _ hρ hC
  · intro v hv
    have hvn : ‖v‖≤η/4 := hv.le.trans hρη
    apply SqrtWideCore.shifted_curve_diff hGRH q hq isOpen_ball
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
  · intro u hu
    have hun : ‖u‖≤η/4 := hu.le.trans hρη
    apply SqrtWideCore.shifted_curve_diff hGRH q hq isOpen_ball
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
  · intro u v hu hv
    exact hb u v hu.le hv.le

private noncomputable def written (q : ℕ) [NeZero q] (s t u v : ℂ) :=
  SqrtWideCore.sw s t * (parityRatio q (s+u) (t+v) s t -
    ((Me q 0:ℂ)-(Me q 1:ℂ))*Z q ((s+u)+(t+v))*B q (s+u) (t+v) s t -
    signedH q (s+u) (t+v)*Z q (2-(s+u)-(t+v))*B q (1-(t+v)) (1-(s+u)) s t)
private theorem mixedWritten (q : ℕ) [NeZero q] (hq : 1<q) {η : ℝ} (hη : 0<η)
    (hη1 : η≤1/16) (s t : ℂ) (hs : s.re=1/2+η) (ht : t.re=1/2+η) :
    deriv (fun v : ℂ => deriv (fun u : ℂ => SqrtWideCore.shiftedError q (s+u) (t+v) s t) 0) 0 = deriv (fun v : ℂ => deriv (fun u : ℂ => written q s t u v) 0) 0 := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [ball_mem_nhds (0:ℂ) (show 0<η/4 by positivity)] with v hv
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [ball_mem_nhds (0:ℂ) (show 0<η/4 by positivity)] with u hu
  have hsu := GouDiskBounds.shift_geometry hη hη1 hs
    (by simpa only [mem_ball,dist_zero_right] using hu : ‖u‖<η/4).le
  have htv := GouDiskBounds.shift_geometry hη hη1 ht
    (by simpa only [mem_ball,dist_zero_right] using hv : ‖v‖<η/4).le
  rw [SqrtWideCore.shifted_error_eq q hq (s+u) (t+v) s t
    (by linarith [hsu.1.1]) (by linarith [hsu.1.2]) (by linarith [htv.1.1]) (by linarith [htv.1.2])
    (by linarith [hsu.2.1.1,htv.2.1.1]) (by linarith [hsu.2.1.2,htv.2.1.2])]
  unfold written parityMain
  ring

set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinEffectiveInterior : (by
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
    let invq : ℕ → ℂ → ℂ := fun q z => if z=1 then 0 else (ζq q z)⁻¹
    let Bq := fun (q : ℕ) (a b s t : ℂ) =>
      ζq q (s+t) * invq q (a+t) * invq q (b+s) * Aq q a b s t
    let regularMain := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ) * ζq q (a+b) * Bq q a b s t +
        Hq q a b * ζq q (2-a-b) * Bq q (1-b) (1-a) s t
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let R := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ∑ χ ∈ prim q, χ.LFunction a * (star χ).LFunction b /
        (χ.LFunction s * (star χ).LFunction t)
    let E := fun (q : ℕ) [NeZero q] (a b s t : ℂ) => R q a b s t-regularMain q a b s t
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
      Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let signedH := fun (q : ℕ) [NeZero q] (a b : ℂ) =>
      (Me q 0 : ℂ)*Xqe q 0 a*Xqe q 0 b-(Me q 1 : ℂ)*Xqe q 1 a*Xqe q 1 b
    let signedR := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ∑ χ ∈ prim q, χ (-1 : ZMod q) *
        (χ.LFunction a * (star χ).LFunction b / (χ.LFunction s * (star χ).LFunction t))
    let F := fun (q : ℕ) [NeZero q] (s t u v : ℂ) =>
      let a := s+u
      let b := t+v
      W s t * (signedR q a b s t -
        ((Me q 0 : ℂ)-(Me q 1 : ℂ))*ζq q (a+b)*Bq q a b s t -
        signedH q a b * ζq q (2-a-b) * Bq q (1-b) (1-a) s t)
    GRH → ∀ (η C₀ C₁ B ω ε : ℝ), 0 < η → η ≤ 1/16 → 0 < C₀ → 0 < C₁ →
      0 ≤ B → 0 < ω → ω ≤ 1/2 → 0 < ε → ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      let L := Real.log (2*(q : ℝ))
      let A := C₀*(q : ℝ)^(1-ω+ε)*(1+100*L)^B
      let U := C₁*(q : ℝ)^11*(4+400*L)^10
      ∀ s t : ℂ, s.re = 1/2+η → t.re = 1/2+η → |s.im| ≤ 90*L → |t.im| ≤ 90*L →
        (∀ a b : ℂ, a.re = 1/2 → b.re = 1/2 → |a.im| ≤ 100*L → |b.im| ≤ 100*L →
          a+b ≠ 1 → ‖E q a b s t‖ ≤ A) →
        (∀ a b : ℂ, |a.re-1/2| ≤ 1/8 → |b.re-1/2| ≤ 1/8 →
          |a.im| ≤ 100*L → |b.im| ≤ 100*L → a+b ≠ 1 → ‖E q a b s t‖ ≤ U) →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ η/4 →
          let δ := η+ρ
          let I := A^(1-8*δ)*U^(8*δ)*
            (max 1 (U/A))^(Real.sqrt 2/Real.cosh (36*Real.pi*L))
          ‖deriv (fun v : ℂ => deriv (fun u : ℂ => F q s t u v) 0) 0‖ ≤
            Real.exp 21/η * (64*(q : ℝ)^(-(3/2)*η)+1/8) *
              I/ρ^2 * (1+|s.im|)^2 * (1+|t.im|)^2 *
              Real.exp (-(5/4)*|(s+t).im|)) := by

  classical
  dsimp only
  intro hGRH η C₀ C₁ B ω ε hη hη1 hC₀ hC₁ hB hω hω' hε q _ hq s t hs ht hS hT hLeft hCoarse ρ hρ hρη
  let L := Real.log (2*(q:ℝ))
  let A := C₀*(q:ℝ)^(1-ω+ε)*(1+100*L)^B
  let U := C₁*(q:ℝ)^11*(4+400*L)^10
  let I := A^(1-8*(η+ρ))*U^(8*(η+ρ))*(max 1 (U/A))^(Real.sqrt 2/Real.cosh (36*Real.pi*L))
  let H := (1+|s.im|)^2*(1+|t.im|)^2
  let J := Real.exp (-(5/4)*|(s+t).im|)
  let P := (q:ℝ)^(-(3/2)*η)
  have hqR : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hL : 0 < L := Real.log_pos (by linarith)
  have hI : 0 ≤ I := by
    have hqR : (0:ℝ) < q := by exact_mod_cast (show 0<q by omega)
    have hA : 0 < A := by dsimp [A]; positivity
    have hU : 0 < U := by dsimp [U]; positivity
    dsimp only [I]
    positivity
  have hH : 0≤H := by dsimp [H]; positivity
  have hP : 0≤P := Real.rpow_nonneg (by positivity) _
  have hJ : 0≤J := (Real.exp_pos _).le
  have hS' : |s.im|≤91*L := by change |s.im| ≤ 90*L at hS; linarith
  have hT' : |t.im|≤91*L := by change |t.im| ≤ 90*L at hT; linarith
  have hδ : 0 < η+ρ := by linarith
  have hδ' : η+ρ ≤ 1/8 := by linarith
  have bound := Conjectures.Goldbach.AlpogeRouteRatiosExplicitAffineTransfer hGRH η C₀ C₁ B ω ε
    hη hη1 hC₀ hC₁ hB hω hω' hε q hq s t hs ht hS' hT' hLeft hCoarse (η+ρ) hδ hδ'
  have normBound (u v : ℂ) (hu : ‖u‖≤ρ) (hv : ‖v‖≤ρ) :
      ‖SqrtWideCore.shiftedError q (s+u) (t+v) s t‖ ≤
        (Real.exp 21/η*(64*P+1/8)*I)*(H*J) := by
    have hlog : 1 ≤ Real.log (2*(q:ℝ)) := by
      have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
      have hh := Real.log_le_log (Real.exp_pos 1)
        (show Real.exp 1 ≤ 2*(q:ℝ) by linarith [Real.exp_one_lt_three])
      simpa only [Real.log_exp] using hh
    have shifted (x w : ℂ) (hx : x.re=1/2+η) (hw : ‖w‖≤ρ)
        (hh : |x.im|≤90*Real.log (2*(q:ℝ))) :
        |(x+w).re-1/2| ≤ η+ρ ∧ 1/2+η-ρ ≤ (x+w).re ∧
        |(x+w).im| ≤ 91*Real.log (2*(q:ℝ)) := by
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
    have direct := bound (s+u) (t+v) hA hB' hz hAi hBi
    have refl (x : ℂ) : |(1-x).re-1/2| = |x.re-1/2| := by
      rw [Complex.sub_re, Complex.one_re, show 1-x.re-1/2 = -(x.re-1/2) by ring, abs_neg]
    have reflIm (x : ℂ) : |(1-x).im| = |x.im| := by simp
    have hz' : η+ρ ≤ |(1-(t+v)).re+(1-(s+u)).re-1| := by
      simpa only [Complex.sub_re, Complex.one_re,
        show 1-(t+v).re+(1-(s+u).re)-1 = -((s+u).re+(t+v).re-1) by ring, abs_neg] using hz
    have reflected := bound (1-(t+v)) (1-(s+u))
      (by simpa only [refl] using hB') (by simpa only [refl] using hA) hz'
      (by simpa only [reflIm] using hBi) (by simpa only [reflIm] using hAi)

    have hraw1 : ‖GouParityError.error q (s+u) (t+v) s t‖ ≤ I := by
      simpa only [GouParityError.error,GouParityRecovery.ratio,GouMainAnalytic.rawRegularized,
        GouMainAnalytic.Z,GouMainAnalytic.H,GouMainAnalytic.P,GouMainAnalytic.Me,GouMainAnalytic.X,
        GouMainAnalytic.B,invZetaAt,GouParityRecovery.prim,GouReciprocalKernel.finiteEuler,
        GouEulerStrip.A,GouEulerStrip.factor,MulChar.star_eq_inv,I,U,A,L] using direct
    have hraw2 : ‖GouParityError.error q (1-(t+v)) (1-(s+u)) s t‖ ≤ I := by
      simpa only [GouParityError.error,GouParityRecovery.ratio,GouMainAnalytic.rawRegularized,
        GouMainAnalytic.Z,GouMainAnalytic.H,GouMainAnalytic.P,GouMainAnalytic.Me,GouMainAnalytic.X,
        GouMainAnalytic.B,invZetaAt,GouParityRecovery.prim,GouReciprocalKernel.finiteEuler,
        GouEulerStrip.A,GouEulerStrip.factor,MulChar.star_eq_inv,I,U,A,L] using reflected
    have hc := Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinExplicitParity η ρ hη hη1 hρ.le hρη q hq s t u v hs ht hu hv
    let d := GouParityRecovery.h q 0 (s+u) (t+v)-GouParityRecovery.h q 1 (s+u) (t+v)
    let e := GouParityRecovery.h q 0 (s+u) (t+v)+GouParityRecovery.h q 1 (s+u) (t+v)
    have hc1 : ‖SqrtWideCore.sw s t/d‖ ≤ 32*Real.exp 21/η*P*(1+|s.im|)^2*(1+|t.im|)^2*J := hc.2.1
    have hc2 : ‖SqrtWideCore.sw s t*e/d‖ ≤ Real.exp 21/(8*η)*(1+|s.im|)^2*(1+|t.im|)^2*J := hc.2.2
    unfold SqrtWideCore.shiftedError
    apply (norm_sub_le _ _).trans
    simp only [norm_mul, show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
    change 2*‖SqrtWideCore.sw s t/d‖* _ + ‖SqrtWideCore.sw s t*e/d‖* _ ≤ _
    calc
      _ ≤ 2*(32*Real.exp 21/η*P*(1+|s.im|)^2*(1+|t.im|)^2*J)*I +
        (Real.exp 21/(8*η)*(1+|s.im|)^2*(1+|t.im|)^2*J)*I := by gcongr
      _ = _ := by dsimp [H]; ring
  have hh := smallerDisk hGRH q (by omega) hρ hρη hη hη1 (by positivity) s t hs ht normBound
  rw [mixedWritten q (by omega) hη hη1 s t hs ht] at hh
  have hrw : (Real.exp 21/η*(64*P+1/8)*I)*(H*J)/ρ^2 =
      Real.exp 21/η*(64*P+1/8)*I/ρ^2*(1+|s.im|)^2*(1+|t.im|)^2*J := by dsimp [H]; ring
  rw [hrw] at hh
  simpa only [written,SqrtWideCore.sw,GouParityRecovery.parityRatio,GouParityRecovery.prim,
    GouMainParity.signedH,GouMainAnalytic.Me,GouMainAnalytic.P,GouMainAnalytic.X,GouMainAnalytic.Z,
    GouMainAnalytic.B,invZetaAt,GouReciprocalKernel.finiteEuler,GouEulerStrip.A,
    GouEulerStrip.factor,MulChar.star_eq_inv,I,U,A,L,J,P] using hh

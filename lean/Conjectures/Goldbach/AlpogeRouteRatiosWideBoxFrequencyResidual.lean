import Conjectures.Goldbach.AlpogeRouteRatiosWideBoxFrequencyResidual.Coefficients
import Conjectures.Goldbach.AlpogeRouteRatiosWideBoxFrequencyResidual.Bounds

open scoped Classical Topology
open Complex Metric GouResidual GouDoubleMellin GouParityRecovery GouMainParity GouMainAnalytic

-- 圆盘估计及核恒等式引用题库已核验的 GouRatiosPointwiseContinuation。
private theorem invZetaAt (q : ℕ) (s : ℂ) :
    GouReciprocalKernel.invZetaQ q s =
      if s = 1 then 0 else (GouMainAnalytic.Z q s)⁻¹ := by
  by_cases h : s = 1 <;>
    simp [GouReciprocalKernel.invZetaQ, GouReciprocalKernel.invZeta,
      GouMainAnalytic.Z, h, div_eq_mul_inv, mul_comm]

private theorem smallerDisk (hGRH:GouRatioBounds.GRH) (q:ℕ) [NeZero q] (hq:1<q)
    {η ρ C:ℝ} (hρ:0<ρ) (hρη:ρ≤η/4) (hη:0<η) (hη1:η≤1/16) (hC:0≤C) (s t:ℂ)
    (hs:s.re=1/2+η) (ht:t.re=1/2+η)
    (hb:∀ u v:ℂ, ‖u‖≤ρ → ‖v‖≤ρ → ‖residual q (s+u) (t+v) s t‖≤C) :
    ‖mixedResidual q s t‖≤4*C/ρ^2 := by
  apply GouMixedCauchy.mixed_bound hρ hC
  · intro v hv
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
  · intro u hu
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
  · intro u hu v hv
    exact hb u v (by simpa only [mem_ball,dist_zero_right] using hu : ‖u‖<ρ).le
      (by simpa only [mem_ball,dist_zero_right] using hv : ‖v‖<ρ).le


private noncomputable def writtenResidual (q : ℕ) [NeZero q] (s t u v : ℂ) :=
  doubleMellin s t * (parityRatio q (s+u) (t+v) s t -
    signedH q (s+u) (t+v) * Z q (2-(s+u)-(t+v)) * B q (1-(t+v)) (1-(s+u)) s t)

private theorem mixedWritten (q : ℕ) [NeZero q] (hq : 1<q) {η : ℝ} (hη : 0<η)
    (hη1 : η≤1/16) (s t : ℂ) (hs : s.re=1/2+η) (ht : t.re=1/2+η) :
    mixedResidual q s t = deriv (fun v : ℂ => deriv (fun u : ℂ => writtenResidual q s t u v) 0) 0 := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [ball_mem_nhds (0:ℂ) (show 0<η/4 by positivity)] with v hv
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [ball_mem_nhds (0:ℂ) (show 0<η/4 by positivity)] with u hu
  have hsu := GouDiskBounds.shift_geometry hη hη1 hs
    (by simpa only [mem_ball,dist_zero_right] using hu : ‖u‖<η/4).le
  have htv := GouDiskBounds.shift_geometry hη hη1 ht
    (by simpa only [mem_ball,dist_zero_right] using hv : ‖v‖<η/4).le
  exact residual_eq q hq (s+u) (t+v) s t
    (by linarith [hsu.1.1]) (by linarith [hsu.1.2]) (by linarith [htv.1.1]) (by linarith [htv.1.2])
    (by linarith [hsu.2.1.1,htv.2.1.1]) (by linarith [hsu.2.1.2,htv.2.1.2])

private theorem selectorSinc (x : ℝ) : Real.sinc (Real.pi*(x-1)) =
    if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1)) := by
  by_cases hx : x=1
  · simp [hx]
  · rw [if_neg hx, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hx))]



private theorem dampPowers (s t : ℂ) :
    ((1+|s.im|)^3*(1+|t.im|)^3)*Real.exp (-(Real.pi/3)*(|s.im|+|t.im|)) ≤
      16^6*Real.exp (-(Real.pi/4)*|(s+t).im|) := by
  have h (x : ℝ) : (1+|x|)^3 ≤ (16:ℝ)^3*Real.exp (3*|x|/16) := by
    have hx : 1+|x|≤16*Real.exp (|x|/16) := by linarith [Real.add_one_le_exp (|x|/16)]
    have hh := pow_le_pow_left₀ (by positivity : 0≤1+|x|) hx 3
    rw [mul_pow,← Real.exp_nat_mul] at hh
    convert hh using 2 <;> push_cast <;> ring
  calc
    _ ≤ (((16:ℝ)^3*Real.exp (3*|s.im|/16))*(16^3*Real.exp (3*|t.im|/16)))*
        Real.exp (-(Real.pi/3)*(|s.im|+|t.im|)) := by gcongr <;> apply h
    _ = 16^6*Real.exp ((3/16-Real.pi/3)*(|s.im|+|t.im|)) := by
      rw [show (3/16-Real.pi/3)*(|s.im|+|t.im|) = 3*|s.im|/16+3*|t.im|/16+(-(Real.pi/3)*(|s.im|+|t.im|)) by ring,
        Real.exp_add,Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      rw [Complex.add_im]
      nlinarith only [mul_nonneg (show 0≤Real.pi/12-3/16 by linarith [Real.pi_gt_three])
        (add_nonneg (abs_nonneg s.im) (abs_nonneg t.im)),
        mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (abs_add_le s.im t.im))]

private theorem directDecay (hGRH:GouRatioBounds.GRH) {η:ℝ} (hη:0<η) (hη1:η≤1/16) :
    ∃ K:ℝ, 0<K ∧ ∀ (q:ℕ) [NeZero q], ∀ s t:ℂ, s.re=1/2+η → t.re=1/2+η →
      ∀ u v:ℂ, ‖u‖≤η/4 → ‖v‖≤η/4 →
      ‖directWeighted q (s+u) (t+v) s t‖≤K*Real.exp (-(Real.pi/4)*|(s+t).im|) := by
  obtain ⟨K,hK,hD⟩:=GouDirectKernelBound.direct_bound hGRH hη
  obtain ⟨M,hM,hW⟩:=GouMellinUniform.doubleMellin_decay
  refine ⟨8*M*K*16^6,by positivity,?_⟩
  intro q _ s t hs ht u v hu hv
  have hsu:=GouDiskBounds.shift_geometry hη hη1 hs hu
  have htv:=GouDiskBounds.shift_geometry hη hη1 ht hv
  have hd:=hD q (s+u) (t+v) s t
    (by rw [Complex.add_re]; linarith [hsu.2.1.1,htv.2.1.1])
    (by rw [Complex.add_re,hs,ht]; linarith)
    (by rw [Complex.add_re,ht]; linarith [hsu.2.1.1])
    (by rw [Complex.add_re,hs]; linarith [htv.2.1.1])
  have h1 : 1+|((s+u)+t).im|≤2*(1+|s.im|)*(1+|t.im|) := by
    have hi:|u.im|≤1:=(Complex.abs_im_le_norm u).trans (by linarith)
    simp only [Complex.add_im]
    nlinarith [abs_add_le s.im u.im,abs_add_le (s.im+u.im) t.im,
      abs_nonneg s.im,abs_nonneg t.im,mul_nonneg (abs_nonneg s.im) (abs_nonneg t.im)]
  have h2 : 1+|((t+v)+s).im|≤2*(1+|s.im|)*(1+|t.im|) := by
    have hi:|v.im|≤1:=(Complex.abs_im_le_norm v).trans (by linarith)
    simp only [Complex.add_im]
    nlinarith [abs_add_le t.im v.im,abs_add_le (t.im+v.im) s.im,
      abs_nonneg s.im,abs_nonneg t.im,mul_nonneg (abs_nonneg s.im) (abs_nonneg t.im)]
  have hm:=hW s t (by rw [hs]; linarith) (by rw [hs]; linarith)
    (by rw [ht]; linarith) (by rw [ht]; linarith)
  rw [directWeighted,norm_mul,norm_mul]
  calc
    _ ≤ (M*(1+|s.im|)*(1+|t.im|)*Real.exp (-(Real.pi/3)*(|s.im|+|t.im|)))*2*
        (K*(2*(1+|s.im|)*(1+|t.im|))*(2*(1+|s.im|)*(1+|t.im|))) := by
      apply mul_le_mul (mul_le_mul hm (GouDelta.parity_bound q) (norm_nonneg _) (by positivity))
        (hd.trans ?_) (norm_nonneg _) (by positivity)
      gcongr
    _ = (8*M*K)*(((1+|s.im|)^3*(1+|t.im|)^3)*Real.exp (-(Real.pi/3)*(|s.im|+|t.im|))) := by ring
    _ ≤ _ := by
      rw [mul_assoc (8*M*K)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply dampPowers

set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosWideBoxFrequencyResidual : (by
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
        signedH q (s+u) (t+v) * ζq q (2-(s+u)-(t+v)) * Bq q (1-t-v) (1-s-u) s t)
    ∀ ω : ℝ, 0 < ω → ω ≤ 1/2 → RC ω → GRH →
      ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1/16 ∧ ∀ η : ℝ, 0 < η → η < η₁ →
        ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
          ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ s t : ℂ,
            s.re = 1/2+η → t.re = 1/2+η →
            |s.im| ≤ 90*Real.log (2*(q : ℝ)) → |t.im| ≤ 90*Real.log (2*(q : ℝ)) →
            ‖deriv (fun v : ℂ => deriv (fun u : ℂ => F q s t u v) 0) 0‖ ≤
              C*Real.exp 2*(q : ℝ)^(1-ω+84*η+ε) *
                max ((4/η)^2) ((42*Real.log (q : ℝ))^2) *
                (1+|s.im|)^η * (1+|t.im|)^η * Real.exp (-(Real.pi/4)*|(s+t).im|)) := by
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
  obtain ⟨C,hC,bound⟩ := WideResidualBounds.continued_pair hGRH hω' hB hin hη
    (lt_of_lt_of_le hsmall (min_le_left _ _)) (by linarith) (show 0<ε/2 by positivity)
  obtain ⟨K,hK,coeff⟩ := ResidualFrequencyCoefficients.both_coefficients
  obtain ⟨D,hD,directBound⟩ := directDecay hGRH hη hη1.le
  refine ⟨4*(3*(K/η)*C+D)/ρ^2,by positivity,?_⟩
  intro q _ hq s t hs ht hS hT
  let P := (q:ℝ)^(1-ω+84*η+ε)
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1≤q by omega)
  have hP : 1≤P := Real.one_le_rpow hq' (by linarith)
  have hexp : (q:ℝ)^(1-ω+8*(η+ρ)*(10+ω)+ε/2) ≤ P := by
    apply Real.rpow_le_rpow_of_exponent_le hq'
    nlinarith [mul_nonneg (show 0≤η+ρ by positivity) (show 0≤1/2-ω by linarith)]
  let J := Real.exp (-(Real.pi/4)*|(s+t).im|)
  let H := (1+|s.im|)^η*(1+|t.im|)^η
  let W := H*J
  have hH : 1≤H := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by linarith [abs_nonneg s.im]) hη.le) (Real.one_le_rpow (by linarith [abs_nonneg t.im]) hη.le)
  have hW : 0≤W := by exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have normBound (u v : ℂ) (hu : ‖u‖≤ρ) (hv : ‖v‖≤ρ) :
      ‖residual q (s+u) (t+v) s t‖ ≤ (3*(K/η)*C+D)*P*W := by
    have hδ : 0 < η+ρ := by positivity
    have hδ' : η+ρ ≤ 1/8 := by linarith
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
    have hS' : |s.im|≤91*Real.log (2*(q:ℝ)) := by linarith
    have hT' : |t.im|≤91*Real.log (2*(q:ℝ)) := by linarith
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
    have hc := coeff η ρ hη hη1.le hρ.le hρη q hq s t u v hs ht hu hv
    have hform := GouDoubleMellin.doubleMellin_formula (s:=s) (t:=t) (by linarith) (by linarith)
    have hWdef : ResidualFrequencyCoefficients.mellinW s t = doubleMellin s t := by
      rw [hform]
      simp only [ResidualFrequencyCoefficients.mellinW, ResidualFrequencyCoefficients.damp,
        ResidualFrequencyCoefficients.sinc,GouExactSelector.select,selectorSinc]
      rfl
    dsimp only at hc
    rw [hWdef] at hc
    have hJ : Real.exp (-(Real.pi/3)*|(s+t).im|) ≤ J := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg Real.pi_pos.le (abs_nonneg (s+t).im)]
    have hcoef := div_pos hK hη
    have hheight (x : ℂ) : (1+|x.im|)^ρ ≤ (1+|x.im|)^η :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg x.im]) (by linarith)
    have hqpow : (q:ℝ)^(-(3/2)*η)≤1 := Real.rpow_le_one_of_one_le_of_nonpos hq' (by linarith)
    let d := GouParityRecovery.h q 0 (s+u) (t+v)-GouParityRecovery.h q 1 (s+u) (t+v)
    let e := GouParityRecovery.h q 0 (s+u) (t+v)+GouParityRecovery.h q 1 (s+u) (t+v)
    have h1 : ‖doubleMellin s t/d‖ ≤ (K/η)*W := by
      apply hc.2.1.trans
      dsimp only [W,H,ResidualFrequencyCoefficients.height]
      calc
        _ ≤ K/η*1*((1+|s.im|)^η)*((1+|t.im|)^η)*J := by gcongr <;> linarith [abs_nonneg s.im,abs_nonneg t.im]
        _ = _ := by ring
    have h2 : ‖doubleMellin s t*e/d‖ ≤ (K/η)*W := by
      apply hc.2.2.trans
      dsimp only [W,H,ResidualFrequencyCoefficients.height]
      calc
        _ ≤ K/η*((1+|s.im|)^η)*((1+|t.im|)^η)*J := by gcongr
        _ = _ := by ring
    have he1 : ‖GouParityError.error q (s+u) (t+v) s t‖ ≤ C*P :=
      direct.trans (mul_le_mul_of_nonneg_left hexp hC.le)
    have he2 : ‖GouParityError.error q (1-(t+v)) (1-(s+u)) s t‖ ≤ C*P :=
      reflected.trans (mul_le_mul_of_nonneg_left hexp hC.le)
    have hw' : ‖GouParityError.weightedError q (s+u) (t+v) s t‖ ≤ (3*(K/η)*(C*P))*W := by
      unfold GouParityError.weightedError
      apply (norm_sub_le _ _).trans
      simp only [norm_mul, show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
      change 2*‖doubleMellin s t/d‖* _ + ‖doubleMellin s t*e/d‖* _ ≤ _
      calc
        _ ≤ 2*((K/η)*W)*(C*P) + ((K/η)*W)*(C*P) := by gcongr
        _ = _ := by ring
    have hd' : ‖directWeighted q (s+u) (t+v) s t‖ ≤ (D*P)*W := by
      apply (directBound q s t hs ht u v (hu.trans hρη) (hv.trans hρη)).trans
      change D*J ≤ (D*P)*(H*J)
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      calc
        D ≤ D*P := le_mul_of_one_le_right hD.le hP
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hH
    unfold GouResidual.residual
    calc
      _ ≤ ‖GouParityError.weightedError q (s+u) (t+v) s t‖ + ‖directWeighted q (s+u) (t+v) s t‖ := norm_add_le _ _
      _ ≤ (3*(K/η)*(C*P))*W+(D*P)*W := add_le_add hw' hd'
      _ = _ := by ring
  have hh := smallerDisk hGRH q (by omega) hρ hρη hη hη1.le (by positivity) s t hs ht normBound
  rw [mixedWritten q (by omega) hη hη1.le s t hs ht] at hh
  have hfactor : 1 ≤ max ((4/η)^2) ((42*Real.log (q:ℝ))^2) := by
    apply le_trans _ (le_max_left _ _)
    have hr : 1 ≤ 4/η := (le_div_iff₀ hη).mpr (by linarith)
    nlinarith [sq_nonneg (4/η-1)]
  have hcoef : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have htarg : ‖deriv (fun v : ℂ => deriv (fun u : ℂ => writtenResidual q s t u v) 0) 0‖ ≤
      (4*(3*(K/η)*C+D)/ρ^2)*Real.exp 2*(q:ℝ)^(1-ω+84*η+ε)*
        max ((4/η)^2) ((42*Real.log (q:ℝ))^2)*(1+|s.im|)^η*(1+|t.im|)^η*Real.exp (-(Real.pi/4)*|(s+t).im|) := by
    apply hh.trans
    calc
      _ = (4*(3*(K/η)*C+D)/ρ^2)*1*P*1*(1+|s.im|)^η*(1+|t.im|)^η*Real.exp (-(Real.pi/4)*|(s+t).im|) := by dsimp [W,H,J]; ring
      _ ≤ _ := by dsimp [P]; gcongr
  have hform := GouDoubleMellin.doubleMellin_formula (s:=s) (t:=t) (by linarith) (by linarith)
  simpa only [writtenResidual,hform,GouExactSelector.select,selectorSinc,GouParityRecovery.parityRatio,
    GouParityRecovery.prim,GouMainParity.signedH,GouMainAnalytic.Me,GouMainAnalytic.P,GouMainAnalytic.X,
    GouMainAnalytic.Z,GouMainAnalytic.B,invZetaAt,GouReciprocalKernel.finiteEuler,GouEulerStrip.A,
    GouEulerStrip.factor,MulChar.star_eq_inv,← sub_sub] using htarg

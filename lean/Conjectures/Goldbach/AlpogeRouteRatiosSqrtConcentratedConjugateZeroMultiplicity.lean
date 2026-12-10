import Conjectures.Goldbach.GmDirichletZeroCount

open Complex Filter Conjectures.Goldbach.GmDirichletZeroCountAux
open scoped ComplexConjugate Topology

namespace ConjugateMultiplicity
private theorem order_le {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hg : AnalyticAt ℂ g (conj z)) (heq : ∀ w, g (conj w) = conj (f w))
    (n : ℕ) (hn : n ≤ analyticOrderAt f z) : n ≤ analyticOrderAt g (conj z) := by
  obtain ⟨h,hh,he⟩ := (natCast_le_analyticOrderAt hf).mp hn
  have ht : Tendsto conj (𝓝 (conj z)) (𝓝 z) := by
    simpa only [ContinuousAt,conj_conj] using (continuous_conj.continuousAt (x:=conj z))
  apply (natCast_le_analyticOrderAt hg).mpr
  refine ⟨fun w => conj (h (conj w)), Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_, ?_⟩
  · filter_upwards [ht.eventually (Complex.analyticAt_iff_eventually_differentiableAt.mp hh)] with w hw
    simpa only [Function.comp_def,conj_conj] using hw.hasDerivAt.conj_conj.differentiableAt
  · filter_upwards [ht.eventually he] with w hw
    have hgw := heq (conj w)
    simpa only [conj_conj,hw,smul_eq_mul,map_mul,map_pow,map_sub] using hgw

theorem order {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g (conj z))
    (heq : ∀ w, g (conj w) = conj (f w)) : analyticOrderAt g (conj z) = analyticOrderAt f z := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  refine ⟨?_,order_le hf hg heq n⟩
  have hrev (w : ℂ) : f (conj w) = conj (g w) := by
    simpa only [conj_conj] using (congrArg conj (heq (conj w))).symm
  simpa only [conj_conj] using order_le hg (by simpa only [conj_conj] using hf) hrev n

noncomputable def pt (γ : ℝ) : ℂ := ((1/2+(0:ℝ):ℝ):ℂ)+(γ:ℂ)*I
private theorem pt_neg (γ : ℝ) : pt (-γ) = conj (pt γ) := by simp only [pt,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,neg_mul,mul_neg]

-- 完成函数的共轭公式取自 GmDirichletZeroCount.lean（版本 e8e5b889）的 DirichletBasics.completedLFunction_conj。
end ConjugateMultiplicity
open ConjugateMultiplicity

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedConjugateZeroMultiplicity : (by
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
    let m := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R γ : ℝ) =>
      if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R then M q χ γ else 0
    let Z := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R u : ℝ) =>
      ∑' γ : ℝ, (m q χ R γ : ℂ)*Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
    let B := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η u : ℝ) =>
      let a : ℝ := (P q χ).re
      let e := Real.exp (-η*u)-Real.exp (-(5/2)*u)
      let b := (Real.exp (-(1/2+a+η)*u)-Real.exp (-(3+a)*u))/(1-Real.exp (-2*u))
      (e : ℂ)*Z q χ R u+(b : ℂ)
    let T := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η y : ℝ) =>
      let a := P q χ
      let s := point η y
      let S := point (5/2) y
      (G ((S+a)/2)-G ((s+a)/2))/2 +
        ∑' γ : ℝ, if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R
          then K q χ η y γ else 0
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((x^64*Real.exp (84*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let J := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (j : ℕ) (R η θ : ℝ) =>
      ∫ u : ℝ in Set.Ioi (0 : ℝ),
        let x := Real.exp u/(N : ℝ)
        B q χ R η u *
          ((x^(1+η+(j : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84+2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*(x : ℂ))
    ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
        (star χ).IsPrimitive ∧ P q (star χ) = P q χ ∧
        (∀ (γ : ℝ), (star χ).completedLFunction (point 0 (-γ)) =
          star (χ.completedLFunction (point 0 γ))) ∧
        (∀ (γ : ℝ), (analyticOrderAt (star χ).completedLFunction (point 0 (-γ))) =
          analyticOrderAt χ.completedLFunction (point 0 γ)) ∧
        (∀ (R u : ℝ), Z q (star χ) R u = star (Z q χ R u))) := by
  classical
  dsimp only
  intro q _ hq χ hp
  have hprim : (star χ).IsPrimitive := by rw [MulChar.star_eq_inv];exact hp.inv
  have hχ := DirichletBasics.ne_one_of_isPrimitive_of_two_le (by omega : 2≤q) hp
  have hχ' := DirichletBasics.ne_one_of_isPrimitive_of_two_le (by omega : 2≤q) hprim
  have heq (w : ℂ) : (star χ).completedLFunction (conj w) = conj (χ.completedLFunction w) := by
    simpa only [MulChar.star_eq_inv,inv_inv] using DirichletBasics.completedLFunction_conj (star χ) hχ' w
  have hv (γ : ℝ) : (star χ).completedLFunction (pt (-γ)) = conj (χ.completedLFunction (pt γ)) := by
    rw [pt_neg,heq]
  have ho (γ : ℝ) : analyticOrderAt (star χ).completedLFunction (pt (-γ)) = analyticOrderAt χ.completedLFunction (pt γ) := by
    rw [pt_neg]
    exact order ((DirichletCharacter.differentiable_completedLFunction hχ).analyticAt _)
      ((DirichletCharacter.differentiable_completedLFunction hχ').analyticAt _) heq
  refine ⟨hprim,?_,hv,ho,?_⟩
  · simp only [MulChar.star_eq_inv,MulChar.inv_apply_eq_inv',inv_eq_one]
  · intro R u
    let m (ψ : DirichletCharacter ℂ q) (γ : ℝ) :=
      if ψ.completedLFunction (pt γ)=0 ∧ |γ|≤R then (analyticOrderAt ψ.completedLFunction (pt γ)).toNat else 0
    have hm (γ : ℝ) : m (star χ) (-γ) = m χ γ := by simp [m,hv,ho,abs_neg]
    let wave (γ : ℝ) := Complex.exp (((γ*u:ℝ):ℂ)*I)
    have hw (γ : ℝ) : wave (-γ) = conj (wave γ) := by
      simp [wave,← Complex.exp_conj]
    let F (ψ : DirichletCharacter ℂ q) (γ : ℝ) := (m ψ γ:ℂ)*wave γ
    change (∑' γ, F (star χ) γ) = conj (∑' γ, F χ γ)
    rw [← (Equiv.neg ℝ).tsum_eq (F (star χ)),Complex.conj_tsum]
    apply tsum_congr
    intro γ
    simp only [Equiv.neg_apply,F,hm,hw,map_mul,map_natCast]

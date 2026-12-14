import Conjectures.Tfc.Tf055.PackForceEq
import Conjectures.Tfc.Tf055.PackGraph

-- Conjectures.Tfc.Tf055.Residual
section UnitConjecturesTfcTf055Residual
open Filter Topology
open scoped BoundedContinuousFunction

namespace TF55

private def RemainderAt {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) : Prop :=
  AnalyticAt ℝ f 0 ∧ f 0 = 0 ∧ HasFDerivAt f (0 : E →L[ℝ] F) 0

private theorem rProd {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : E → G} (a : RemainderAt f) (b : RemainderAt g) :
    RemainderAt (fun x => (f x,g x)) := by
  refine ⟨a.1.prod b.1,Prod.ext a.2.1 b.2.1,?_⟩
  exact a.2.2.prodMk b.2.2

variable {ι : Type} [TopologicalSpace ι]

private theorem rPow (r : ℝ) :
    ∃ A : (ι →ᵇ ℝ) → (ι →ᵇ ℝ), RemainderAt A ∧ ∀ᶠ z in 𝓝 0, ∀ i, A z i = (1+z i)^r-1-r*z i := by
  obtain ⟨P,a,e,d,h⟩ := algebraPow ι r
  refine ⟨fun z => P z-1-r • z,⟨(a.sub analyticAt_const).sub
    (analyticAt_id.const_smul (c := r)),by simp [e],?_⟩,?_⟩
  · simpa only [sub_self] using! (d.sub_const 1).sub ((hasFDerivAt_id (𝕜 := ℝ) (0 : (ι →ᵇ ℝ))).const_smul r)
  filter_upwards [h] with z hz i
  change P z i-1-r*z i = _
  rw [hz]

private theorem rLog (U : (ι →ᵇ ℝ) → (ι →ᵇ ℝ)) (a : AnalyticAt ℝ U 0) (e : U 0 = 1) :
    ∃ B : (ι →ᵇ ℝ) → (ι →ᵇ ℝ), RemainderAt B ∧
      ∀ᶠ z in 𝓝 0, ∀ i, B z i = U z i*Real.log (1+z i)-z i := by
  obtain ⟨L,b,l,d,h⟩ := algebraLog ι
  refine ⟨fun z => U z*L z-z,⟨(a.mul b).sub analyticAt_id,by simp [l],?_⟩,?_⟩
  · have hd := (a.differentiableAt.hasFDerivAt.mul d).sub (hasFDerivAt_id (𝕜 := ℝ) (0 : (ι →ᵇ ℝ)))
    rw [e,l] at hd
    convert hd using 1 <;> ext x i <;> simp
  filter_upwards [h] with z hz i
  change U z i*L z i-z i = _
  rw [hz]

private theorem rLift {A : (ι →ᵇ ℝ) → (ι →ᵇ ℝ)} (h : RemainderAt A) (Z : State ι →L[ℝ] (ι →ᵇ ℝ)) :
    RemainderAt (fun x => A (Z x)) := by
  refine ⟨h.1.comp_of_eq (Z.analyticAt _) (map_zero Z),by simp [h.2.1],?_⟩
  have d : HasFDerivAt A (0 : (ι →ᵇ ℝ) →L[ℝ] (ι →ᵇ ℝ)) (Z 0) := by rw [map_zero]; exact h.2.2
  exact d.comp 0 Z.hasFDerivAt


private theorem rAdd {A B : State ι → (ι →ᵇ ℝ)} (a : RemainderAt A) (b : RemainderAt B) :
    RemainderAt (fun x => A x + B x) := by
  refine ⟨a.1.add b.1, by simp [a.2.1,b.2.1],?_⟩
  simpa only [zero_add] using! a.2.2.add b.2.2

private theorem rMul (F : (ι →ᵇ ℝ)) {A : State ι → (ι →ᵇ ℝ)} (a : RemainderAt A) :
    RemainderAt (fun x => F*A x) := by
  refine ⟨analyticAt_const.mul a.1,by simp [a.2.1],?_⟩
  have hd := (hasFDerivAt_const (𝕜 := ℝ) F 0).mul a.2.2
  rw [smul_zero,smul_zero,zero_add] at hd
  exact hd

private theorem rCoef (L : ℝ) (T : State ι →L[ℝ] ℝ) {A : State ι → (ι →ᵇ ℝ)}
    (a : RemainderAt A) : RemainderAt (fun x => (L+T x) • A x) := by
  refine ⟨(analyticAt_const.add (T.analyticAt 0)).smul a.1,by simp [a.2.1],?_⟩
  have hd := ((hasFDerivAt_const (𝕜 := ℝ) L 0).add T.hasFDerivAt).smul a.2.2
  rw [smul_zero,a.2.1,ContinuousLinearMap.smulRight_zero,zero_add] at hd
  exact hd

private theorem rTwo (T : State ι →L[ℝ] ℝ) (Z : State ι →L[ℝ] (ι →ᵇ ℝ)) :
    RemainderAt (fun x => T x • Z x) := by
  refine ⟨(T.analyticAt 0).smul (Z.analyticAt 0),by simp,?_⟩
  have hd := (T.hasFDerivAt (x := 0)).smul Z.hasFDerivAt
  rw [map_zero,map_zero,zero_smul,ContinuousLinearMap.smulRight_zero,zero_add] at hd
  exact hd


private theorem rSquare (Z : State ι →L[ℝ] (ι →ᵇ ℝ)) :
    RemainderAt (fun x => Z x * Z x) := by
  refine ⟨(Z.analyticAt 0).mul (Z.analyticAt 0),by simp,?_⟩
  have hd := (Z.hasFDerivAt (x := 0)).mul Z.hasFDerivAt
  rw [map_zero] at hd
  convert hd using 1
  apply ContinuousLinearMap.ext
  intro x
  simp

set_option maxHeartbeats 700000 in
theorem residual (m t L k : ℝ) (F G : (ι →ᵇ ℝ)) :
    ∃ R : State ι → Rem ι, AnalyticAt ℝ R 0 ∧ R 0 = 0 ∧
      HasFDerivAt R (0 : State ι →L[ℝ] Rem ι) 0 ∧
      ∀ᶠ x in 𝓝 0, ∀ i,
        (R x).1 i = (x.2.2 i)^2 ∧
        (R x).2.1 i = (1+x.2.2 i)^m-1-m*x.2.2 i ∧
        (R x).2.2.1 i = (1+x.2.2 i)^2*Real.log (1+x.2.2 i)-x.2.2 i ∧
        (R x).2.2.2 i = rem4 m t L k (F i) (G i) x.1 x.2.1 (x.2.2 i) := by
  let T : State ι →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ _ _
  let J : State ι →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let Z : State ι →L[ℝ] (ι →ᵇ ℝ) := (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let U := fun z : (ι →ᵇ ℝ) => 1+z
  have au : AnalyticAt ℝ U 0 := analyticAt_const.add analyticAt_id
  obtain ⟨A,a,ea⟩ := rPow (ι := ι) (m-1)
  obtain ⟨P,b,eb⟩ := rPow (ι := ι) m
  obtain ⟨B,c,ec⟩ := rLog U au (by simp [U])
  obtain ⟨D,d,ed⟩ := rLog (U*U) (au.mul au) (by simp [U])
  have h4 := rAdd (rAdd (rAdd (rAdd (rMul F (rTwo (J-k • T) Z))
    (rCoef L (k • T) (rLift a Z))) (rTwo ((m-1) • (k • T)) Z))
    (rMul G (rTwo T Z))) (rMul F (rAdd (rCoef t T (rLift c Z)) (rTwo T Z)))
  have h := rProd (rSquare Z) (rProd (rLift b Z) (rProd (rLift d Z) h4))
  refine ⟨_,h.1,h.2.1,h.2.2,?_⟩
  have hz : Tendsto Z (𝓝 0) (𝓝 0) := by simpa using Z.continuous.continuousAt (x := 0) |>.tendsto
  filter_upwards [hz.eventually ea,hz.eventually eb,hz.eventually ec,hz.eventually ed]
    with x xa xb xc xd i
  refine ⟨(sq _).symm,xb i,?_,?_⟩
  · rw [xd]
    change (1+x.2.2 i)*(1+x.2.2 i)*Real.log (1+x.2.2 i)-x.2.2 i = _
    rw [sq]
  change F i*((x.2.1-k*x.1)*x.2.2 i)+(L+k*x.1)*A (Z x) i+
    ((m-1)*(k*x.1))*x.2.2 i+G i*(x.1*x.2.2 i)+F i*((t+x.1)*B (Z x) i+x.1*x.2.2 i) = _
  rw [xa,xc]
  change F i*((x.2.1-k*x.1)*x.2.2 i)+(L+k*x.1)*((1+x.2.2 i)^(m-1)-1-(m-1)*x.2.2 i)+
    ((m-1)*(k*x.1))*x.2.2 i+G i*(x.1*x.2.2 i)+
      F i*((t+x.1)*((1+x.2.2 i)*Real.log (1+x.2.2 i)-x.2.2 i)+x.1*x.2.2 i) = _
  unfold rem4
  ring

end TF55
end UnitConjecturesTfcTf055Residual

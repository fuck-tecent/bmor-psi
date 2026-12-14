import Conjectures.Tfc.Tf055.PackGraph
import Conjectures.Tfc.Tf055.PackEntropyChart
import Conjectures.Tfc.Tf055.PackNoModel

-- Conjectures.Tfc.Tf055.AnalyticSpan
section UnitConjecturesTfcTf055AnalyticSpan
open Filter Topology
open scoped BoundedContinuousFunction
namespace TF55


private theorem graphSub {ι : Type} [TopologicalSpace ι] [DiscreteTopology ι]
    {E : Type} [AddCommGroup E] [Module ℝ E] (U : Submodule ℝ E) {R : State ι → Rem ι}
    (hr : AnalyticAt ℝ R 0) (hz : R 0 = 0) (hd : HasFDerivAt R (0 : State ι →L[ℝ] Rem ι) 0)
    (A : E →ₗ[ℝ] State ι) (L : E →ₗ[ℝ] (ℝ × Rem ι))
    {C : ℝ} (bound : ∀ x ∈ U, ‖A x‖ ≤ C * ‖L x‖) :
    ∃ H : ℝ → State ι, AnalyticAt ℝ H 0 ∧ H 0 = 0 ∧
      ∀ᶠ x in 𝓝 (0 : State ι), ∀ v ∈ U, A v = x → ∀ s, L v = (s,R x) → H s = x :=
  by
    obtain ⟨H,ha,h0,hl⟩ := graph (A.comp U.subtype) (L.comp U.subtype)
      (C:=C) (fun x=>bound x.val x.property) hr hz hd
    refine ⟨H,ha,h0,?_⟩
    filter_upwards [hl] with x hx
    intro v hv
    exact hx (⟨v,hv⟩ : U)

private theorem makeGraph {ι : Type} [TopologicalSpace ι] [DiscreteTopology ι]
    (U : Submodule ℝ (Bundle ι)) {R : State ι → Rem ι}
    (hr : AnalyticAt ℝ R 0) (hz : R 0 = 0) (hd : HasFDerivAt R (0 : State ι →L[ℝ] Rem ι) 0)
    {C : ℝ} (hC : ∀ w ∈ U, ‖w.1‖ ≤ C*‖w.2‖) :
    ∃ H : ℝ → State ι, AnalyticAt ℝ H 0 ∧ H 0 = 0 ∧
      ∀ᶠ x in 𝓝 (0 : State ι), ∀ s : ℝ, (x,s,R x) ∈ U → H s=x := by
  let A := LinearMap.fst ℝ (State ι) (ℝ × Rem ι)
  let L := LinearMap.snd ℝ (State ι) (ℝ × Rem ι)
  obtain ⟨H,ha,h0,hl⟩ := graphSub U hr hz hd A L hC
  refine ⟨H,ha,h0,?_⟩
  filter_upwards [hl] with x hx
  intro s hs
  exact hx (x,s,R x) hs rfl s rfl

private theorem spanGraph {ι : Type} [TopologicalSpace ι] [DiscreteTopology ι]
    (U : Submodule ℝ (Bundle ι)) {R : State ι → Rem ι}
    {a b : ℕ → State ι} {s u : ℕ → ℝ}
    (hr : AnalyticAt ℝ R 0) (hz : R 0 = 0) (hd : HasFDerivAt R (0 : State ι →L[ℝ] Rem ι) 0)
    (ta : Tendsto a atTop (𝓝 0)) (tb : Tendsto b atTop (𝓝 0))
    (he : ∀ᶠ i in atTop, (a i,s i,R (a i))∈U ∧ (b i,u i,R (b i))∈U ∧
      a i ≠ b i ∧ (a i).1=(b i).1 ∧ (a i).2.1=(b i).2.1 ∧
      (a i).1*s i≤0 ∧ (b i).1*u i≤0 ∧ ((a i).1=0→(a i).2.1=0))
    (hbound : (∃ C : ℝ, ∀ w ∈ U, ‖w.1‖ ≤ C*‖w.2‖) ∨
      (∃ C : ℝ, ∀ w ∈ U, ‖w.1‖ ≤ C*‖(w.1.1,w.1.2.1,w.2.2)‖))
    : ∃ H : ℝ → State ι, AnalyticAt ℝ H 0 ∧ H 0 = 0 ∧
        ∀ᶠ i in atTop, H (s i) = a i ∧ H (u i) = b i ∧ s i ≠ u i := by
  have hb : ∃ C : ℝ, ∀ w ∈ U, ‖w.1‖ ≤ C*‖w.2‖ := by
    rcases hbound with h|⟨_,h⟩
    · exact h
    have tmp := noModel (U:=U) (R:=R) h hr hd
    have evt := (ta.prodMk_nhds tb).eventually tmp
    obtain ⟨i,⟨ha,hb,hne,e1,e2,_⟩,hi⟩ := (he.and evt).exists
    exact (hne (hi (s i) (u i) ha hb e1 e2)).elim
  obtain ⟨C,hC⟩ := hb
  obtain ⟨H,ha,h0,hl⟩ := makeGraph U hr hz hd hC
  have ev : ∀ᶠ i in atTop, H (s i) = a i ∧ H (u i) = b i ∧ s i ≠ u i := by
    filter_upwards [he,ta.eventually hl,tb.eventually hl] with i hi ax bx
    have h1 := ax _ hi.1
    have h2 := bx _ hi.2.1
    exact ⟨h1,h2,fun e => hi.2.2.1 (h1.symm.trans ((congrArg H e).trans h2))⟩
  exact ⟨H,ha,h0,ev⟩

private theorem spanZero {ι : Type} [TopologicalSpace ι] [DiscreteTopology ι]
    (U : Submodule ℝ (Bundle ι)) {R : State ι → Rem ι}
    {a b : ℕ → State ι} {s u : ℕ → ℝ}
    (ts : Tendsto s atTop (𝓝 0)) (tu : Tendsto u atTop (𝓝 0))
    (he : ∀ᶠ i in atTop, (a i,s i,R (a i))∈U ∧ (b i,u i,R (b i))∈U ∧
      a i ≠ b i ∧ (a i).1=(b i).1 ∧ (a i).2.1=(b i).2.1 ∧
      (a i).1*s i≤0 ∧ (b i).1*u i≤0 ∧ ((a i).1=0→(a i).2.1=0))
    {H : ℝ → State ι} (ha : AnalyticAt ℝ H 0) (h0 : H 0 = 0)
    (ev : ∀ᶠ i in atTop, H (s i) = a i ∧ H (u i) = b i ∧ s i ≠ u i) :
    (∀ᶠ x in 𝓝 (0:ℝ), (H x).1=0) ∧ (∀ᶠ x in 𝓝 (0:ℝ), (H x).2.1=0) := by
  have h1 : AnalyticAt ℝ (fun x => (H x).1) 0 :=
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × (ι →ᵇ ℝ))).analyticAt _).comp ha
  have h2 : AnalyticAt ℝ (fun x => (H x).2.1) 0 :=
    ((ContinuousLinearMap.fst ℝ ℝ (ι →ᵇ ℝ)).analyticAt _).comp
      (((ContinuousLinearMap.snd ℝ ℝ (ℝ × (ι →ᵇ ℝ))).analyticAt _).comp ha)
  have z1 : ∀ᶠ x in 𝓝 (0:ℝ), (H x).1=0 := by
    apply analyticZero h1 (by rw [h0];rfl) ts tu
    filter_upwards [ev,he] with i ei hi
    obtain ⟨_,_,_,e,_,p,q,_⟩ := hi
    rw [ei.1,ei.2.1]
    exact ⟨ei.2.2,e,p,q⟩
  have z2 : ∀ᶠ x in 𝓝 (0:ℝ), (H x).2.1=0 := by
    apply analyticZero h2 (by rw [h0];rfl) ts tu
    filter_upwards [ev,he,ts.eventually z1] with i ei hi zi
    obtain ⟨_,_,_,_,e,_,_,h⟩ := hi
    rw [ei.1] at zi
    simp only [ei.1,ei.2.1,←e,h zi,zero_mul,le_refl,and_true]
    exact ei.2.2
  exact ⟨z1,z2⟩

theorem analyticSpan {ι : Type} [TopologicalSpace ι] [DiscreteTopology ι]
    (U : Submodule ℝ (Bundle ι)) {R : State ι → Rem ι}
    {a b : ℕ → State ι} {s u : ℕ → ℝ}
    (hr : AnalyticAt ℝ R 0) (hz : R 0 = 0) (hd : HasFDerivAt R (0 : State ι →L[ℝ] Rem ι) 0)
    (ta : Tendsto a atTop (𝓝 0)) (tb : Tendsto b atTop (𝓝 0))
    (ts : Tendsto s atTop (𝓝 0)) (tu : Tendsto u atTop (𝓝 0))
    (he : ∀ᶠ i in atTop, (a i,s i,R (a i))∈U ∧ (b i,u i,R (b i))∈U ∧
      a i ≠ b i ∧ (a i).1=(b i).1 ∧ (a i).2.1=(b i).2.1 ∧
      (a i).1*s i≤0 ∧ (b i).1*u i≤0 ∧ ((a i).1=0→(a i).2.1=0))
    (hbound : (∃ C : ℝ, ∀ w ∈ U, ‖w.1‖ ≤ C*‖w.2‖) ∨
      (∃ C : ℝ, ∀ w ∈ U, ‖w.1‖ ≤ C*‖(w.1.1,w.1.2.1,w.2.2)‖))
    {O : Set (State ι)} (hO : O ∈ 𝓝 0) :
    ∃ V : Submodule ℝ (Bundle ι), V ≤ U ∧ (∀ w ∈ V,w.1.1=0 ∧ w.1.2.1=0) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∃ x : State ι, (x,t,R x)∈V.topologicalClosure ∧
        x.1=0 ∧ x.2.1=0 ∧ x∈O := by
  obtain ⟨H,ha,h0,ev⟩ := spanGraph U hr hz hd ta tb he hbound
  obtain ⟨z1,z2⟩ := spanZero U ts tu he ha h0 ev
  let P := LinearMap.fst ℝ (State ι) (ℝ × Rem ι)
  let P₁ := (LinearMap.fst ℝ ℝ (ℝ × (ι →ᵇ ℝ))).comp P
  let P₂ := (LinearMap.fst ℝ ℝ (ι →ᵇ ℝ)).comp ((LinearMap.snd ℝ ℝ (ℝ × (ι →ᵇ ℝ))).comp P)
  let V : Submodule ℝ (Bundle ι) := U ⊓ (LinearMap.ker P₁ ⊓ LinearMap.ker P₂)
  refine ⟨V,inf_le_left,?_,?_⟩
  · intro w hw
    exact ⟨hw.2.1,hw.2.2⟩
  let v := fun i => if s i = 0 then u i else s i
  have tv : Tendsto v atTop (𝓝 0) := by
    intro Z hZ
    change ∀ᶠ i in atTop, v i ∈ Z
    have sz : ∀ᶠ i in atTop, s i ∈ Z := ts hZ
    have uz : ∀ᶠ i in atTop, u i ∈ Z := tu hZ
    filter_upwards [sz,uz] with i si ui
    unfold v
    split <;> assumption
  have hv : ∀ᶠ i in atTop, v i ≠ 0 ∧ (H (v i),v i,R (H (v i))) ∈ V := by
    filter_upwards [ev,he,tv.eventually z1,tv.eventually z2] with i ei hi p q
    refine ⟨?_,?_,p,q⟩
    · unfold v
      split
      · exact fun h => ei.2.2 (by exact Eq.trans (by assumption) h.symm)
      · assumption
    · unfold v
      split
      · rw [ei.2.1];exact hi.2.1
      · rw [ei.1];exact hi.1
  obtain ⟨φ,hφ,hh⟩ := extraction_of_frequently_atTop hv.frequently
  have step := graphClosure V ha h0 hr (tv.comp hφ.tendsto_atTop)
    (fun i => (hh i).1) (fun i => (hh i).2)
  have ho := ha.continuousAt.preimage_mem_nhds (show O ∈ 𝓝 (H 0) by rwa [h0])
  filter_upwards [step,z1,z2,ho] with t ht p q h
  exact ⟨H t,ht,p,q,h⟩
end TF55
end UnitConjecturesTfcTf055AnalyticSpan

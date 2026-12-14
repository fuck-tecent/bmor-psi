import Mathlib
import Conjectures.Tfc.Tf055.PackForceEq

-- Conjectures.Tfc.Tf055.Inverse
section UnitConjecturesTfcTf055Inverse
open Filter Topology
namespace TF55

theorem inverse {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {G : E → F} {x : E} {i : E ≃L[ℝ] F}
    (ha : AnalyticAt ℝ G x) (hd : HasFDerivAt G i.toContinuousLinearMap x) :
    ∃ H : F → E, AnalyticAt ℝ H (G x) ∧
      (∀ᶠ y in 𝓝 x, H (G y) = y) ∧ (∀ᶠ z in 𝓝 (G x), G (H z) = z) := by
  have hs : HasStrictFDerivAt G i.toContinuousLinearMap x := by
    rw [← hd.fderiv]
    exact ha.hasStrictFDerivAt
  refine ⟨hs.localInverse G i x, ?_, hs.eventually_left_inverse, hs.eventually_right_inverse⟩
  exact (hs.toOpenPartialHomeomorph G).analyticAt_symm' (i := i)
    hs.mem_toOpenPartialHomeomorph_source ha hd.fderiv

end TF55
end UnitConjecturesTfcTf055Inverse

-- Conjectures.Tfc.Tf055.AlgebraLog
section UnitConjecturesTfcTf055AlgebraLog
open Filter Topology
open scoped BoundedContinuousFunction

namespace TF55

theorem algebraExp {ι : Type*} [TopologicalSpace ι] (z : ι →ᵇ ℝ) (i : ι) :
    NormedSpace.exp z i = Real.exp (z i) := by
  let e : (ι →ᵇ ℝ) →+* ℝ :=
    { toFun := fun x => x i
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.map_exp e (BoundedContinuousFunction.evalCLM ℝ i).continuous z

theorem algebraLog (ι : Type*) [TopologicalSpace ι] :
    ∃ L : (ι →ᵇ ℝ) → (ι →ᵇ ℝ), AnalyticAt ℝ L 0 ∧ L 0 = 0 ∧
      HasFDerivAt L (ContinuousLinearMap.id ℝ _) 0 ∧
      ∀ᶠ z in 𝓝 0, ∀ i, L z i = Real.log (1+z i) := by
  let G := fun x : ι →ᵇ ℝ => NormedSpace.exp x - 1
  have a : AnalyticAt ℝ G 0 := (NormedSpace.exp_analytic _).sub analyticAt_const
  have d : HasFDerivAt G (ContinuousLinearMap.id ℝ _) 0 :=
    (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := ι →ᵇ ℝ)).sub_const 1
  have e : G 0 = 0 := by simp [G]
  obtain ⟨L,b,u,v⟩ := inverse (i := ContinuousLinearEquiv.refl ℝ _) a d
  have l := u.self_of_nhds
  rw [e] at b l v
  refine ⟨L,b,l,?_,?_⟩
  · have hd := b.differentiableAt.hasFDerivAt
    rw [← e] at hd
    have he : HasFDerivAt (L ∘ G) (ContinuousLinearMap.id ℝ _) 0 :=
      (hasFDerivAt_id _).congr_of_eventuallyEq u
    have eq := (hd.comp 0 d).unique he
    rw [e] at eq
    exact eq ▸ b.differentiableAt.hasFDerivAt
  filter_upwards [v] with z hz i
  have h : Real.exp (L z i) - 1 = z i := by
    rw [← algebraExp]
    exact congrArg (fun w : ι →ᵇ ℝ => w i) hz
  rw [show 1+z i = Real.exp (L z i) by linarith,Real.log_exp]

theorem algebraPow (ι : Type*) [TopologicalSpace ι] (r : ℝ) :
    ∃ P : (ι →ᵇ ℝ) → (ι →ᵇ ℝ), AnalyticAt ℝ P 0 ∧ P 0 = 1 ∧
      HasFDerivAt P (r • ContinuousLinearMap.id ℝ _) 0 ∧
      ∀ᶠ z in 𝓝 0, ∀ i, P z i = (1+z i)^r := by
  obtain ⟨L,a,l,d,h⟩ := algebraLog ι
  have u : AnalyticAt ℝ (r • L) 0 := (analyticAt_const (v := r)).smul a
  have v : (r • L) 0 = 0 := by simp [l]
  refine ⟨NormedSpace.exp ∘ (r • L),(NormedSpace.exp_analytic _).comp u,
    by rw [Function.comp_apply,v,NormedSpace.exp_zero],?_,?_⟩
  · have e : HasFDerivAt NormedSpace.exp (ContinuousLinearMap.id ℝ _) ((r • L) 0) := by
      rw [v]
      exact hasFDerivAt_exp_zero
    exact e.comp 0 (d.const_smul r)
  filter_upwards [h,Metric.ball_mem_nhds (0 : ι →ᵇ ℝ) zero_lt_one] with z hz zb i
  have hn : ‖z‖ < 1 := by simpa using zb
  have hi := (z.norm_coe_le_norm i).trans_lt hn
  have hp : 0 < 1 + z i := by linarith [(abs_lt.mp hi).1]
  rw [Function.comp_apply,algebraExp,Real.rpow_def_of_pos hp,← hz,mul_comm]
  rfl

end TF55
end UnitConjecturesTfcTf055AlgebraLog

-- Conjectures.Tfc.Tf055.Extension
section UnitConjecturesTfcTf055Extension
open scoped BoundedContinuousFunction
namespace TF55

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace ι] [DiscreteTopology ι]

theorem extensionBound (S : Submodule ℝ E) (A : S →ₗ[ℝ] (ι →ᵇ ℝ))
    {C : ℝ} (h : ∀ x, ‖A x‖ ≤ C * ‖x‖) :
    ∃ B : E →L[ℝ] (ι →ᵇ ℝ), (∀ x : S, B (x : E) = A x) ∧ ‖B‖ ≤ max C 0 := by
  have hc : 0 ≤ max C 0 := le_max_right _ _
  let a : ι → S →L[ℝ] ℝ := fun i =>
    (BoundedContinuousFunction.evalCLM ℝ i).comp (A.mkContinuous C h)
  have ha (i : ι) : ‖a i‖ ≤ max C 0 := by
    apply (a i).opNorm_le_bound hc
    intro x
    exact ((A x).norm_coe_le_norm i).trans ((h x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  choose b hb hn using fun i => exists_extension_norm_eq S (a i)
  have bound (x : E) (i : ι) : ‖b i x‖ ≤ max C 0 * ‖x‖ :=
    ((b i).le_opNorm x).trans (mul_le_mul_of_nonneg_right
      ((hn i).le.trans (ha i)) (norm_nonneg _))
  let L : E →ₗ[ℝ] (ι →ᵇ ℝ) :=
    { toFun := fun x => BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (fun i => b i x) (max C 0 * ‖x‖) (bound x)
      map_add' := by
        intro x y
        ext i
        exact map_add (b i) x y
      map_smul' := by
        intro r x
        ext i
        exact map_smul (b i) r x }
  have hL (x : E) : ‖L x‖ ≤ max C 0 * ‖x‖ :=
    (BoundedContinuousFunction.norm_le (mul_nonneg hc (norm_nonneg x))).2 (bound x)
  refine ⟨L.mkContinuous _ hL, ?_, (L.mkContinuous _ hL).opNorm_le_bound hc hL⟩
  intro x
  ext i
  exact hb i x

theorem extension (S : Submodule ℝ E) (A : S →ₗ[ℝ] (ι →ᵇ ℝ))
    {C : ℝ} (h : ∀ x, ‖A x‖ ≤ C * ‖x‖) :
    ∃ B : E →L[ℝ] (ι →ᵇ ℝ), ∀ x : S, B (x : E) = A x := by
  obtain ⟨B, hB, _⟩ := extensionBound S A h
  exact ⟨B, hB⟩

end TF55
end UnitConjecturesTfcTf055Extension

-- Conjectures.Tfc.Tf055.Parametrize
section UnitConjecturesTfcTf055Parametrize
open Filter Topology
namespace TF55
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

-- Only a bounded left inverse on the span of the data is needed.
theorem parametrize (B : (ℝ × Y) →L[ℝ] E) {R : E → Y}
    (hr : AnalyticAt ℝ R 0) (hz : R 0 = 0) (hd : HasFDerivAt R (0 : E →L[ℝ] Y) 0) :
    ∃ H : ℝ → E, AnalyticAt ℝ H 0 ∧ H 0 = 0 ∧
      ∀ᶠ x in 𝓝 (0:E), ∀ s : ℝ, B (s,R x) = x → H s = x := by
  let L : Y →L[ℝ] E := B.comp (ContinuousLinearMap.inr ℝ ℝ Y)
  let K : ℝ →L[ℝ] E := B.comp (ContinuousLinearMap.inl ℝ ℝ Y)
  let G : E → E := fun x => x - L (R x)
  have ha : AnalyticAt ℝ G 0 := analyticAt_id.sub ((L.analyticAt _).comp hr)
  have gz : G 0 = 0 := by simp [G,hz]
  have hg : HasFDerivAt G (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap 0 := by
    have h := (hasFDerivAt_id (𝕜:=ℝ) (0:E)).sub (L.hasFDerivAt.comp 0 hd)
    rw [ContinuousLinearMap.comp_zero,sub_zero] at h
    exact h
  obtain ⟨P,hp,hleft,_⟩ := inverse ha hg
  have h₀ := hleft.self_of_nhds
  rw [gz] at hp h₀
  refine ⟨P ∘ K,(show AnalyticAt ℝ P (K 0) by simpa using hp).comp (K.analyticAt _),
    by simp [h₀],?_⟩
  filter_upwards [hleft] with x hx s hs
  have eq : K s + L (R x) = x := by
    change B (s,0) + B (0,R x) = x
    rw [← map_add]
    simpa using hs
  have e : K s = G x := eq_sub_iff_add_eq.mpr eq
  exact (congrArg P e).trans hx

end TF55
end UnitConjecturesTfcTf055Parametrize

-- Conjectures.Tfc.Tf055.LiftBound
section UnitConjecturesTfcTf055LiftBound
open scoped BoundedContinuousFunction
namespace TF55

theorem liftBound {V E ι : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace ι] [DiscreteTopology ι]
    (A : V →ₗ[ℝ] (ι →ᵇ ℝ)) (L : V →ₗ[ℝ] E) {C : ℝ}
    (h : ∀ x, ‖A x‖ ≤ C * ‖L x‖) :
    ∃ B : E →L[ℝ] (ι →ᵇ ℝ), ∀ x : V, B (L x) = A x := by
  obtain ⟨g, hg⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  have hs (y : LinearMap.range L) : L (g y) = y :=
    congrArg Subtype.val (LinearMap.congr_fun hg y)
  have hb (y : LinearMap.range L) : ‖(A.comp g) y‖ ≤ C * ‖y‖ := by
    have h' := h (g y)
    rw [hs] at h'
    exact h'
  obtain ⟨B, hB⟩ := extension (LinearMap.range L) (A.comp g) hb
  refine ⟨B, fun x => (hB (L.rangeRestrict x)).trans ?_⟩
  change A (g (L.rangeRestrict x)) = A x
  apply sub_eq_zero.mp
  rw [← map_sub, ← norm_le_zero_iff]
  refine (h _).trans ?_
  rw [map_sub, hs]
  change C * ‖L x - L x‖ ≤ 0
  rw [sub_self, norm_zero, mul_zero]

end TF55
end UnitConjecturesTfcTf055LiftBound

-- Conjectures.Tfc.Tf055.Graph
section UnitConjecturesTfcTf055Graph
open Filter Topology
open scoped BoundedContinuousFunction
namespace TF55

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {ι : Type} [TopologicalSpace ι] [DiscreteTopology ι]

private theorem liftScalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : V →ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] E) {C : ℝ} (h : ∀ x, ‖A x‖ ≤ C * ‖L x‖) :
    ∃ B : E →L[ℝ] ℝ, ∀ x, B (L x) = A x := by
  let a : V →ₗ[ℝ] (Unit →ᵇ ℝ) :=
    { toFun := fun v => BoundedContinuousFunction.const Unit (A v)
      map_add' := by intro x y; ext; exact map_add A x y
      map_smul' := by intro c x; ext; exact map_smul A c x }
  have hb : ∀ x, ‖a x‖ ≤ C * ‖L x‖ :=
    fun x => (BoundedContinuousFunction.norm_const_le (A x)).trans (h x)
  obtain ⟨b,he⟩ := liftBound a L hb
  exact ⟨(BoundedContinuousFunction.evalCLM ℝ ()).comp b,
    fun x => congrArg (fun f : Unit →ᵇ ℝ => f ()) (he x)⟩

theorem graph (A : V →ₗ[ℝ] State ι) (L : V →ₗ[ℝ] (ℝ × Rem ι))
    {C : ℝ} (h : ∀ x, ‖A x‖ ≤ C * ‖L x‖) {R : State ι → Rem ι}
    (hr : AnalyticAt ℝ R 0) (hz : R 0 = 0)
    (hd : HasFDerivAt R (0 : State ι →L[ℝ] Rem ι) 0) :
    ∃ H : ℝ → State ι, AnalyticAt ℝ H 0 ∧ H 0 = 0 ∧
      ∀ᶠ x in 𝓝 (0 : State ι), ∀ v, A v = x → ∀ s, L v = (s,R x) → H s = x := by
  let A' := (LinearMap.snd ℝ ℝ (ℝ × (ι →ᵇ ℝ))).comp A
  have hs (x) : ‖A' x‖ ≤ C * ‖L x‖ := (norm_snd_le (A x)).trans (h x)
  obtain ⟨B₁,h₁⟩ := liftScalar ((LinearMap.fst ℝ ℝ _).comp A) L
    (fun x => (norm_fst_le (A x)).trans (h x))
  obtain ⟨B₂,h₂⟩ := liftScalar ((LinearMap.fst ℝ ℝ _).comp A') L
    (fun x => (norm_fst_le (A' x)).trans (hs x))
  obtain ⟨B₃,h₃⟩ := liftBound ((LinearMap.snd ℝ ℝ _).comp A') L
    (fun x => (norm_snd_le (A' x)).trans (hs x))
  let B := B₁.prod (B₂.prod B₃)
  have hB (v : V) : B (L v) = A v :=
    Prod.ext (h₁ v) (Prod.ext (h₂ v) (h₃ v))
  obtain ⟨H,ha,hz',hl⟩ := parametrize B hr hz hd
  refine ⟨H,ha,hz',?_⟩
  filter_upwards [hl] with x hx v hv s he
  exact hx s (he ▸ (hB v).trans hv)

private theorem graphContinuation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Submodule ℝ E) {G : ℝ → E} (hg : AnalyticAt ℝ G 0)
    {s : ℕ → ℝ} (ht : Tendsto s atTop (𝓝 0)) (hn : ∀ i, s i ≠ 0)
    (hu : ∀ i, G (s i) ∈ U) :
    ∀ᶠ x in 𝓝 (0 : ℝ), G x ∈ U.topologicalClosure := by
  let W := U.topologicalClosure
  have : IsClosed (W : Set E) := U.isClosed_topologicalClosure
  have ha := (W.mkQL.analyticAt _).comp hg
  have he : ∀ᶠ x in 𝓝 (0 : ℝ), (W.mkQL ∘ G) x = 0 := by
    apply ha.eventually_eq_zero_or_eventually_ne_zero.resolve_right
    intro h
    have hs : Tendsto s atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall hn⟩
    obtain ⟨i,hi⟩ := (hs.eventually h).exists
    exact hi ((Submodule.Quotient.mk_eq_zero W).mpr (U.le_topologicalClosure (hu i)))
  exact he.mono fun _ hx => (Submodule.Quotient.mk_eq_zero W).mp hx

omit [DiscreteTopology ι] in
theorem graphClosure (U : Submodule ℝ (State ι × ℝ × Rem ι))
    {H : ℝ → State ι} {R : State ι → Rem ι} (ha : AnalyticAt ℝ H 0) (hz : H 0 = 0)
    (hr : AnalyticAt ℝ R 0) {s : ℕ → ℝ} (ht : Tendsto s atTop (𝓝 0))
    (hn : ∀ i, s i ≠ 0) (hu : ∀ i, (H (s i), s i, R (H (s i))) ∈ U) :
    ∀ᶠ x in 𝓝 (0 : ℝ), (H x, x, R (H x)) ∈ U.topologicalClosure := by
  have hg : AnalyticAt ℝ (fun x => (H x, x, R (H x))) 0 :=
    ha.prod (analyticAt_id.prod (hr.comp_of_eq ha hz))
  exact graphContinuation U hg ht hn hu

end TF55
end UnitConjecturesTfcTf055Graph

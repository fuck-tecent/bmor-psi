import Mathlib
import Conjectures.Tfc.Tf055.PackForceEq

-- Conjectures.Tfc.Tf055.Support
section UnitConjecturesTfcTf055Support
open MeasureTheory TopologicalSpace Set
namespace TF55

variable {X I : Type*} [MeasurableSpace X] [Countable I]

theorem tupleSupport (μ : Measure X) (tuple : X → I → ℝ) :
    ∃ S : Set X, (∀ᵐ x ∂μ, x ∈ S) ∧ ∀ x ∈ S, ∀ H : (I → ℝ) → ℝ, Continuous H →
      (∀ᵐ y ∂μ, H (tuple y) ≤ 0) → H (tuple x) ≤ 0 := by
  obtain ⟨U,hU⟩ := exists_seq_basis (I → ℝ)
  let S := {x | ∀ n, (∀ᵐ y ∂μ, tuple y ∉ U n) → tuple x ∉ U n}
  refine ⟨S,ae_all_iff.mpr ?_,?_⟩
  · intro n
    by_cases he : ∀ᵐ y ∂μ, tuple y ∉ U n
    · exact he.mono fun _ hx _ => hx
    exact Filter.Eventually.of_forall fun _ h => (he h).elim
  intro x hx H hc ha
  by_contra! h
  obtain ⟨_,⟨n,rfl⟩,hn,hs⟩ := hU.mem_nhds_iff.mp
    ((isOpen_lt continuous_const hc).mem_nhds (show tuple x ∈ {v | 0 < H v} from h))
  exact hx n (ha.mono fun _ hle hmem => hle.not_gt (hs hmem)) hn

theorem spanSupport (μ : Measure X) (D : I → X → ℝ) :
    ∃ S : Set X, (∀ᵐ x ∂μ, x ∈ S) ∧ ∀ z ∈ Submodule.span ℝ (Set.range D),
      ∀ C : ℝ, (∀ᵐ y ∂μ, |z y| ≤ C) → ∀ x ∈ S, |z x| ≤ C := by
  let tuple := fun x i => D i x
  obtain ⟨S,ha,hs⟩ := tupleSupport μ tuple
  refine ⟨S,ha,?_⟩
  intro z hz C hb x hx
  have lift : ∃ F : (I → ℝ) → ℝ, Continuous F ∧ ∀ y, F (tuple y) = z y := by
    clear hb
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      exact ⟨_,continuous_apply i,fun _ => rfl⟩
    | zero => exact ⟨fun _ => 0,continuous_const,fun _ => rfl⟩
    | add u v _ _ hu hv =>
      obtain ⟨F,hF,eF⟩ := hu
      obtain ⟨G,hG,eG⟩ := hv
      exact ⟨fun t => F t+G t,hF.add hG,fun y => congrArg₂ (· + ·) (eF y) (eG y)⟩
    | smul a u _ hu =>
      obtain ⟨F,hF,eF⟩ := hu
      exact ⟨fun t => a*F t,continuous_const.mul hF,fun y => congrArg (a * ·) (eF y)⟩
  obtain ⟨F,hF,eF⟩ := lift
  rw [← eF x]
  apply sub_nonpos.mp
  exact hs x hx (fun t => |F t| - C) (hF.abs.sub continuous_const)
    (hb.mono fun y hy => sub_nonpos.mpr (by rwa [eF y]))

end TF55
end UnitConjecturesTfcTf055Support

-- Conjectures.Tfc.Tf055.MakeRead
section UnitConjecturesTfcTf055MakeRead
open MeasureTheory TfcTf000 Filter Set
open scoped BoundedContinuousFunction
namespace TF55

variable {N : ℕ} {I : Type} [Countable I]

omit [Countable I] in
private theorem liftSpan {ι : Type} [TopologicalSpace ι] (p : ι → Space N)
    (D : I → Profile N) (W : I → Bundle ι) (hw : ∀ i a, (W i).1.2.2 a = D i (p a))
    (v : Bundle ι) (hv : v ∈ Submodule.span ℝ (range W)) :
    ∃ z ∈ Submodule.span ℝ (range D), ∀ a, v.1.2.2 a = z (p a) := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨D i, Submodule.subset_span (mem_range_self i), hw i⟩
  | zero => exact ⟨0, Submodule.zero_mem _,fun _ => rfl⟩
  | add u v _ _ hu hv =>
    obtain ⟨x,hx,ex⟩ := hu
    obtain ⟨y,hy,ey⟩ := hv
    exact ⟨x+y,Submodule.add_mem _ hx hy,fun a => congrArg₂ (·+·) (ex a) (ey a)⟩
  | smul c u _ hu =>
    obtain ⟨x,hx,ex⟩ := hu
    exact ⟨c • x, Submodule.smul_mem _ c hx, fun a => congrArg (c * ·) (ex a)⟩

theorem makeRead (D : I → Profile N) (F G : Profile N)
    (hd : ∀ i, ∃ C : ℝ, ∀ᵐ x ∂volume, |D i x| ≤ C)
    (hf : ∃ C : ℝ, ∀ᵐ x ∂volume, |F x| ≤ C)
    (hg : ∃ C : ℝ, ∀ᵐ x ∂volume, |G x| ≤ C) :
    ∃ (ι : Type) (_ : TopologicalSpace ι) (_ : DiscreteTopology ι)
      (E : Readout N ι) (z : I → ι →ᵇ ℝ) (A B : ι →ᵇ ℝ),
      GoodRead E ∧ (∀ i, E (z i) =ᵐ[volume] D i) ∧ E A =ᵐ[volume] F ∧ E B =ᵐ[volume] G ∧
      (∀ᵐ x ∂volume, ∃ a : ι, ∀ v, E v x = v a) ∧
      (∀ W : I → Bundle ι, (∀ i, (W i).1.2.2 = z i) →
        Faithful E (Submodule.span ℝ (range W))) ∧
      (∀ i, ∀ C : ℝ, 0 ≤ C → (∀ᵐ x ∂volume, |D i x| ≤ C) → ‖z i‖ ≤ C) := by
  classical
  obtain ⟨S, hs, hsup⟩ := spanSupport volume D
  obtain ⟨c,hc⟩ := hf
  obtain ⟨d,hd'⟩ := hg
  let T := {x ∈ S | |F x| ≤ c ∧ |G x| ≤ d}
  have ht : ∀ᵐ x ∂volume, x ∈ T := hs.and (hc.and hd')
  let ι := ↥T
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let p : ι → Space N := fun a => a.val
  let E : Readout N ι :=
    { toFun := fun v x => if hx : x ∈ T then v ⟨x,hx⟩ else 0
      map_add' := by
        intro u v
        ext x
        by_cases h : x ∈ T <;> simp [h]
      map_smul' := by
        intro r v
        ext x
        by_cases h : x ∈ T <;> simp [h] }
  have he (x) (hx : x ∈ T) (v : ι →ᵇ ℝ) : E v x = v ⟨x,hx⟩ := dite_eq_left hx
  have hD (i : I) : D i ∈ Submodule.span ℝ (range D) :=
    Submodule.subset_span (mem_range_self i)
  choose K hK using hd
  let z : I → ι →ᵇ ℝ := fun i => BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun a => D i (p a)) (K i) (fun a => by
      rw [Real.norm_eq_abs]
      exact hsup _ (hD i) _ (hK i) _ a.property.1)
  let A : ι →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun a => F (p a)) c (fun a => by rw [Real.norm_eq_abs]; exact a.property.2.1)
  let B : ι →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun a => G (p a)) d (fun a => by rw [Real.norm_eq_abs]; exact a.property.2.2)
  refine ⟨ι, inferInstance, inferInstance, E,z,A,B,?_,fun i => ?_,?_,?_,?_,?_,?_⟩
  · intro v x
    by_cases hx : x ∈ T
    · rw [he x hx,← Real.norm_eq_abs]
      exact v.norm_coe_le_norm _
    change |if hx : x ∈ T then v ⟨x,hx⟩ else 0| ≤ _
    rw [dite_eq_right hx,abs_zero]
    exact norm_nonneg _
  · exact ht.mono fun x hx => he x hx (z i)
  · exact ht.mono fun x hx => he x hx A
  · exact ht.mono fun x hx => he x hx B
  · exact ht.mono fun x hx => ⟨⟨x,hx⟩,he x hx⟩
  · intro W hw v hv C hC hb
    obtain ⟨u,hu,eu⟩ := liftSpan p D W (fun i a => by rw [hw i]; rfl) v hv
    have bu : ∀ᵐ x ∂volume, |u x| ≤ C := by
      filter_upwards [ht,hb] with x hx bx
      rw [he x hx,eu] at bx
      exact bx
    apply (BoundedContinuousFunction.norm_le hC).mpr
    intro a
    rw [eu, Real.norm_eq_abs]
    exact hsup _ hu C bu _ a.property.1
  intro i C hC hb
  apply (BoundedContinuousFunction.norm_le hC).mpr
  intro a
  rw [Real.norm_eq_abs]
  exact hsup _ (hD i) C hb _ a.property.1

end TF55
end UnitConjecturesTfcTf055MakeRead

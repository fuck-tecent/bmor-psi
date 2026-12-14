import Conjectures.Goldbach.ZwsSharp.SamplingTracks

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: ShapeBoxExtra, SamplingAE. Grouped and scoped for this proof. -/
/- ShapeBoxExtra.lean -/
section
noncomputable section
namespace SpectralChen.Sampling
open Filter Shape ShapeBox MeasureTheory
open scoped Classical Topology ENNReal

def attach : ℕ → Stream × ℝ → Stream
  | 0, p => push (p.2,p.1)
  | n+1, p => push (p.1 0,attach n (fun i => p.1 (i+1),p.2))

theorem measurable_attach (n : ℕ) : Measurable (attach n) := by
  induction n with
  | zero => exact measurable_push.comp measurable_swap
  | succ n ih =>
    have ht : Measurable (fun p : Stream × ℝ => fun i : ℕ => p.1 (i+1)) := by fun_prop
    exact measurable_push.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk
      (ih.comp (ht.prodMk measurable_snd)))

theorem push_mp (n : ℕ) : MeasurePreserving push ((seg 1).prod (cube n)) (cube (n+1)) :=
  ⟨measurable_push,(cube.eq_2 n).symm⟩

theorem attach_mp (n : ℕ) :
    MeasurePreserving (attach n) ((cube n).prod (seg 1)) (cube (n+1)) := by
  induction n with
  | zero =>
    exact (push_mp 0).comp Measure.measurePreserving_swap
  | succ n ih =>
    have h₁ := (push_mp n).prod (MeasurePreserving.id (seg 1))
    have h₂ := (push_mp (n+1)).comp (((MeasurePreserving.id (seg 1)).prod ih).comp
      (measurePreserving_prodAssoc (seg 1) (cube n) (seg 1)))
    refine ⟨measurable_attach _,?_⟩
    rw [← h₁.map_eq,Measure.map_map (measurable_attach _) h₁.measurable]
    exact h₂.map_eq

theorem attach_lengths (n : ℕ) (r : Stream) (x z : ℝ) :
    lengths n (attach n (r,x)) z = lengths n r z ∧
    Shape.residual n (attach n (r,x)) z = Shape.residual n r z := by
  induction n generalizing r z with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    specialize ih (fun i => r (i+1)) (z-z*clip (r 0))
    simp only [attach,push,lengths,Shape.residual,ih.1,ih.2,and_self]

theorem attach_fixed (F : Form) (j n : ℕ) (r : Stream) (x : ℝ) :
    layerFunction F j n (attach n (r,x)) = layerFunction F j n r := by
  obtain ⟨hl,hr⟩ := attach_lengths n r x 1
  simp only [layerFunction,compactSet,Set.mem_ofPred,liftShape,hl,hr]

theorem drop_extra {F : Form} {j n : ℕ}
    (h : Integrable (layerFunction F j n) (cube (n+1))) :
    Integrable (layerFunction F j n) (cube n) ∧
    (∫ r, layerFunction F j n r ∂cube (n+1)) = ∫ r, layerFunction F j n r ∂cube n := by
  have hp := attach_mp n
  rw [← hp.map_eq] at h ⊢
  have hs := (integrable_map_measure h.aestronglyMeasurable hp.measurable.aemeasurable).mp h
  have hv : seg 1 Set.univ = 1 := by simp [seg]
  have hne : NeZero (seg 1) := ⟨fun e => by simp [e] at hv⟩
  obtain ⟨x,hx⟩ := hs.prod_left_ae.exists
  constructor
  · simpa only [Function.comp_apply,attach_fixed] using hx
  rw [integral_map hp.measurable.aemeasurable h.aestronglyMeasurable]
  refine (integral_prod _ hs).trans ?_
  simp only [Function.comp_apply,attach_fixed,integral_const,Measure.real,hv,
    ENNReal.toReal_one,one_smul]

theorem layers_of_extra (h : ExtraLayerLaw) : LayerLaw := by
  intro F hf j n hn
  obtain ⟨hi,ht⟩ := h F hf j n hn
  obtain ⟨hi',he⟩ := drop_extra hi
  exact ⟨hi',he ▸ ht⟩

end SpectralChen.Sampling
end
end


/- SamplingAE.lean -/
section
noncomputable section
namespace SpectralChen.Sampling
open Shape Filter MeasureTheory Set
open scoped Topology ENNReal

def eraseDraw : ℕ → Stream → Stream
  | 0, r => fun i => r (i+1)
  | n+1, r => push (r 0,eraseDraw n (fun i => r (i+1)))

theorem measurable_eraseDraw (n : ℕ) : Measurable (eraseDraw n) := by
  induction n with
  | zero =>
    change Measurable (fun r : Stream => fun i : ℕ => r (i+1))
    fun_prop
  | succ n ih =>
    have ht : Measurable (fun r : Stream => fun i : ℕ => r (i+1)) := by fun_prop
    exact measurable_push.comp ((measurable_pi_apply 0).prodMk (ih.comp ht))

theorem erase_attach (n : ℕ) : eraseDraw n ∘ attach n = Prod.fst := by
  funext p
  rcases p with ⟨r,x⟩
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have h : eraseDraw n (attach n (fun i => r (i+1),x)) = fun i => r (i+1) := ih _
    simp only [Function.comp_apply,attach,eraseDraw,push,h]
    ext i
    cases i <;> rfl

theorem erase_mp (n : ℕ) : MeasurePreserving (eraseDraw n) (cube (n+1)) (cube n) := by
  refine ⟨measurable_eraseDraw n,?_⟩
  rw [← (attach_mp n).map_eq,Measure.map_map (measurable_eraseDraw _) (measurable_attach _),
    erase_attach]
  ext s hs
  rw [Measure.map_apply measurable_fst hs,
    show Prod.fst ⁻¹' s = s ×ˢ (univ : Set ℝ) from by ext; simp,Measure.prod_prod]
  simp [seg]

theorem erase_lengths (n : ℕ) (r : Stream) (z : ℝ) :
    lengths n (eraseDraw n r) z = lengths n r z := by
  induction n generalizing r z with
  | zero => rfl
  | succ n ih => simp only [eraseDraw,lengths,push,ih]

theorem ae_coordinate (n i : ℕ) (hi : i < n) :
    ∀ᵐ r ∂cube n, r i ∈ Ioo (0:ℝ) 1 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have hs : MeasurableSet {r : Stream | r i ∈ Ioo (0:ℝ) 1} :=
      measurable_pi_apply i measurableSet_Ioo
    rw [cube,ae_map_iff (p:=fun r => r i ∈ Ioo (0:ℝ) 1) measurable_push.aemeasurable hs,
      Measure.ae_prod_iff_ae_ae (p:=fun p => push p i ∈ Ioo (0:ℝ) 1) (measurable_push hs)]
    cases i with
    | zero =>
      filter_upwards [ae_interior 1] with x hx
      exact Eventually.of_forall fun _ => hx
    | succ i => exact Eventually.of_forall fun _ => ih i (by omega)

theorem ae_paths (n j : ℕ) :
    ∀ᵐ r ∂Shape.cube (n+1), (∀ i : ℕ, i ≤ n → r i ∈ Set.Ioo (0:ℝ) 1) ∧
      (Shape.lengths n r 1).Nodup ∧ (1/((j:ℝ)+2)) ∉ Shape.lengths n r 1 := by
  have hs : 1/((j:ℝ)+2) ≠ 1 := by
    apply ne_of_lt
    rw [div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have he := erase_mp n
  have hp := he.quasiMeasurePreserving.ae (ae_good n zero_lt_one)
  have ha := he.quasiMeasurePreserving.ae
    (avoid n zero_lt_one (1/((j:ℝ)+2)) (fun _ => hs))
  have hu : ∀ᵐ r ∂cube (n+1), ∀ i : ℕ, i ≤ n → r i ∈ Ioo (0:ℝ) 1 := by
    rw [ae_all_iff]
    intro i
    by_cases h : i ≤ n
    · exact (ae_coordinate _ _ (Nat.lt_succ_of_le h)).mono fun _ hr _ => hr
    exact Eventually.of_forall fun _ hi => (h hi).elim
  filter_upwards [hu,hp,ha] with r hi ht hv
  rw [erase_lengths] at ht hv
  exact ⟨hi,ht.1,hv⟩

end SpectralChen.Sampling
end
end

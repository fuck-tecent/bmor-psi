import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.DiscreteSubset
open MeasureTheory Set Filter Topology
open scoped Classical

private lemma m3local {f : ℝ → ℝ} {x d : ℝ} (hd : HasStrictDerivAt f d x) (hn : d ≠ 0) :
    ∃ u : Set ℝ, IsOpen u ∧ x ∈ u ∧ InjOn f u := by
  obtain ⟨u, hu, ho, hx⟩ := mem_nhds_iff.mp (hd.eventually_left_inverse hn)
  exact ⟨u, ho, hx, fun a ha b hb hab => (hu ha : _ = a).symm.trans
    ((congrArg (hd.localInverse f d x hn) hab).trans (hu hb))⟩

private lemma m3finite {f : ℝ → ℝ} {I : Set ℝ} (hI : IsCompact I)
    (hf : ContDiff ℝ 1 f) (θ : ℝ)
    (hr : ∀ x ∈ I, Real.cos (f x+θ) = 0 → deriv f x ≠ 0) :
    {x ∈ I | Real.cos (f x+θ) = 0}.Finite := by
  have hc : Continuous fun x => Real.cos (f x+θ) := Real.continuous_cos.comp (hf.continuous.add continuous_const)
  apply (hI.inter_right (isClosed_eq hc continuous_const)).finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  have hn : Real.sin (f x+θ) ≠ 0 := by
    intro h
    have H := Real.sin_sq_add_cos_sq (f x+θ)
    rw [h, show Real.cos (f x+θ) = 0 from hx.2] at H
    norm_num at H
  obtain ⟨u, ho, hu, hi⟩ := m3local (((hf.hasStrictDerivAt (x := x) one_ne_zero).add_const θ).cos)
    (mul_ne_zero (neg_ne_zero.mpr hn) (hr x hx.1 hx.2))
  exact ⟨u, ho, eq_singleton_iff_unique_mem.mpr ⟨⟨hu,hx⟩, fun y hy =>
    hi hy.1 hu (Eq.trans hy.2.2 (Eq.symm hx.2))⟩⟩

private noncomputable def m3shift (f : ℝ → ℝ) (k : ℤ) (x : ℝ) :=
  Real.pi / 2 - f x + k • Real.pi

private lemma m3zero (f : ℝ → ℝ) (x θ : ℝ) :
    Real.cos (f x + θ) = 0 ↔ ∃ k, m3shift f k x = θ := by
  simp only [Real.cos_eq_zero_iff, m3shift, zsmul_eq_mul]
  exact exists_congr fun k => by constructor <;> intro h <;> linarith

private lemma m3ae {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (I : Set ℝ) :
    ∀ᵐ θ : ℝ, ∀ x ∈ I, Real.cos (f x+θ) = 0 → deriv f x ≠ 0 := by
  let D := {x | deriv f x = 0}
  have h (k : ℤ) : volume (m3shift f k '' D) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => 0)
    · intro x hx
      have hd : HasDerivAt (m3shift f k) (-(deriv f x)) x :=
        (((hf.differentiable one_ne_zero x).hasDerivAt.const_sub _).add_const _)
      rw [show deriv f x = 0 from hx, neg_zero] at hd
      simpa using hd.hasFDerivAt.hasFDerivWithinAt (s := D)
    · intro x _
      simp [ContinuousLinearMap.det]
  filter_upwards [ae_all_iff.mpr (fun k => ae_iff.mpr (show volume {θ | ¬ θ ∉ m3shift f k '' D} = 0 by
    simpa only [not_not,ofPred_mem_eq] using h k))] with θ hθ
  intro x _ he hz
  obtain ⟨k, hk⟩ := (m3zero f x θ).mp he
  exact hθ k ⟨x, hz, hk⟩

private lemma m3partition {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {S : Set ℝ}
    (hs : MeasurableSet S) (hr : ∀ x ∈ S, deriv f x ≠ 0) (c : ℝ) :
    ∃ (s : ℕ → Set ℝ) (k : ℕ → ℤ), (⋃ i, s i) = S ∧
      Pairwise (Function.onFun Disjoint s) ∧ (∀ i, MeasurableSet (s i)) ∧
      ∀ i, InjOn (m3shift f (k i)) (s i) ∧
        MapsTo (m3shift f (k i)) (s i) (Ico c (c+Real.pi)) := by
  have aux (x : ℝ) : ∃ u : Set ℝ, IsOpen u ∧ (x ∈ S → x ∈ u) ∧ InjOn f u := by
    by_cases h : x ∈ S
    · obtain ⟨u,ho,hx,hi⟩ := m3local (hf.hasStrictDerivAt one_ne_zero) (hr x h)
      exact ⟨u,ho,fun _ => hx,hi⟩
    · exact ⟨∅,isOpen_empty,fun hx => (h hx).elim,injOn_empty _⟩
  choose u ho hx hi using aux
  obtain ⟨t,_,ht,hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := S) (f := u) (fun x h => mem_nhdsWithin_of_mem_nhds ((ho x).mem_nhds (hx x h)))
  obtain ⟨e, he⟩ := ((ht.insert 0).prod (countable_univ (α := ℤ))).exists_eq_range
    ⟨(0,0), by simp⟩
  let k := fun n => (e n).2
  let A := fun n => S ∩ u (e n).1 ∩ (m3shift f (k n) ⁻¹' Ico c (c+Real.pi))
  have hm (n : ℕ) : MeasurableSet (A n) := by
    have hc : Continuous (m3shift f (k n)) :=
      (continuous_const.sub hf.continuous).add continuous_const
    exact (hs.inter (ho _).measurableSet).inter (measurableSet_Ico.preimage hc.measurable)
  refine ⟨disjointed A, k, ?_, disjoint_disjointed A, MeasurableSet.disjointed hm, ?_⟩
  · rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun n x h => h.1.1) ?_
    intro x h
    obtain ⟨y, hy, hu⟩ := mem_iUnion₂.mp (hcov h)
    obtain ⟨j, hj, _⟩ := existsUnique_add_zsmul_mem_Ico Real.pi_pos (Real.pi/2-f x) c
    obtain ⟨n, hn⟩ := he.subset (show (y,j) ∈ insert 0 t ×ˢ (univ : Set ℤ) from
      ⟨Or.inr hy, mem_univ _⟩)
    exact mem_iUnion.mpr ⟨n, by simpa only [A,k,hn,mem_inter_iff,mem_preimage,m3shift] using And.intro (And.intro h hu) hj⟩
  · intro n
    refine ⟨?_, fun _ h => (disjointed_subset A n h).2⟩
    intro x h y g hxy
    exact hi _ (disjointed_subset A n h).1.2 (disjointed_subset A n g).1.2
      (sub_right_inj.mp (add_right_cancel hxy))

private noncomputable def m3piece (w g : ℝ → ℝ) (s : Set ℝ) :=
  (g '' s).indicator (fun θ => w (Function.invFunOn g s θ))

private lemma m3count {f w : ℝ → ℝ} {I : Set ℝ} {s : ℕ → Set ℝ} {k : ℕ → ℤ}
    {c θ : ℝ} (ht : θ ∈ Ico c (c+Real.pi))
    (hu : (⋃ i, s i) = {x ∈ I | deriv f x ≠ 0})
    (hd : Pairwise (Function.onFun Disjoint s))
    (hp : ∀ i, InjOn (m3shift f (k i)) (s i) ∧
      MapsTo (m3shift f (k i)) (s i) (Ico c (c+Real.pi)))
    (hfin : {x ∈ I | Real.cos (f x+θ) = 0}.Finite)
    (hr : ∀ x ∈ I, Real.cos (f x+θ) = 0 → deriv f x ≠ 0) :
    (∑ᶠ x : ℝ, if x ∈ I ∧ Real.cos (f x+θ) = 0 ∧ deriv f x ≠ 0 then w x else 0) =
      ∑' i, m3piece w (m3shift f (k i)) (s i) θ := by
  let g := fun i => m3shift f (k i)
  let T := {i | θ ∈ g i '' s i}
  let r := fun i => Function.invFunOn (g i) (s i) θ
  have h (i : ℕ) (hi : i ∈ T) : r i ∈ s i ∧ g i (r i) = θ := by
    obtain ⟨x,hx,he⟩ := hi
    have hrx : r i = x := by
      unfold r
      rw [← he]
      exact (hp i).1.leftInvOn_invFunOn hx
    rw [hrx]
    exact ⟨hx,he⟩
  have hm : MapsTo r T {x ∈ I | Real.cos (f x+θ) = 0} := by
    intro i hi
    have ha := hu.subset (mem_iUnion.mpr ⟨i,(h i hi).1⟩)
    exact ⟨ha.1,(m3zero f _ _).mpr ⟨k i,(h i hi).2⟩⟩
  have hi : InjOn r T := by
    intro i a j b e
    by_contra ne
    exact disjoint_left.mp (hd ne) (h i a).1 (e.symm ▸ (h j b).1 : r i ∈ s j)
  have htfin := Set.Finite.of_injOn hm hi hfin
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by
    intro x hx
    simp only [Function.mem_support, ne_eq, Finset.mem_coe, Set.Finite.mem_toFinset] at *
    split_ifs at hx with h'
    · exact ⟨h'.1,h'.2.1⟩
    · exact (hx rfl).elim), tsum_eq_sum (s := htfin.toFinset) (by
      intro i hi'
      exact indicator_of_notMem (show θ ∉ g i '' s i from fun a => hi' (htfin.mem_toFinset.mpr a)) _)]
  symm
  refine Finset.sum_bij (fun i _ => r i) (fun i hi' =>
    hfin.mem_toFinset.mpr (hm (htfin.mem_toFinset.mp hi'))) (fun i a j b e =>
    hi (htfin.mem_toFinset.mp a) (htfin.mem_toFinset.mp b) e) ?_ ?_
  · intro x hx
    obtain ⟨hx,hz⟩ := hfin.mem_toFinset.mp hx
    obtain ⟨i,hi'⟩ := mem_iUnion.mp (hu.symm.subset ⟨hx,hr x hx hz⟩)
    obtain ⟨j,hj⟩ := (m3zero f x θ).mp hz
    have eq : k i = j := (existsUnique_add_zsmul_mem_Ico Real.pi_pos (Real.pi/2-f x) c).unique
      ((hp i).2 hi') (show m3shift f j x ∈ Ico c (c+Real.pi) from hj.symm ▸ ht)
    have e : g i x = θ := by simpa only [g,eq] using hj
    refine ⟨i, htfin.mem_toFinset.mpr ⟨x,hi',e⟩, ?_⟩
    exact (hp i).1 (h i ⟨x,hi',e⟩).1 hi' ((h i ⟨x,hi',e⟩).2.trans e.symm)
  · intro i hi'
    have a := htfin.mem_toFinset.mp hi'
    have b := hm a
    rw [if_pos (And.intro b.1 (And.intro b.2 (hr _ b.1 b.2)))]
    exact indicator_of_mem (show θ ∈ g i '' s i from a) _

private lemma m3change {f w : ℝ → ℝ} {s J : Set ℝ} (hf : ContDiff ℝ 1 f)
    (hs : MeasurableSet s) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hint : IntegrableOn (fun x => w x * |deriv f x|) s) (k : ℤ)
    (hi : InjOn (m3shift f k) s) (ht : MapsTo (m3shift f k) s J) :
    IntegrableOn (m3piece w (m3shift f k) s) J ∧
    (∀ θ, 0 ≤ m3piece w (m3shift f k) s θ) ∧
    (∫ θ in J, m3piece w (m3shift f k) s θ) = ∫ x in s, w x * |deriv f x| := by
  let g := m3shift f k
  let v := fun θ => w (Function.invFunOn g s θ)
  have hg : Continuous g := (continuous_const.sub hf.continuous).add continuous_const
  have hm := hs.image_of_continuousOn_injOn hg.continuousOn hi
  have hd : ∀ x ∈ s, HasDerivWithinAt g (-deriv f x) s x :=
    fun x _ => (((hf.differentiable one_ne_zero x).hasDerivAt.const_sub
      (Real.pi/2)).add_const (k • Real.pi)).hasDerivWithinAt
  have he : EqOn (fun x => w x * |deriv f x|) (fun x => |-(deriv f x)| • v (g x)) s := by
    intro x hx
    simp only [v, show Function.invFunOn g s (g x) = x from hi.leftInvOn_invFunOn hx, abs_neg, smul_eq_mul, mul_comm]
  have hv : IntegrableOn v (g '' s) :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul hs hd hi v).mpr
      (hint.congr_fun he hs)
  refine ⟨((integrable_indicator_iff hm).mpr hv).integrableOn, ?_, ?_⟩
  · intro θ
    by_cases h : θ ∈ g '' s
    · obtain ⟨x,hx,rfl⟩ := h
      change 0 ≤ (g '' s).indicator v (g x)
      rw [indicator_of_mem (mem_image_of_mem g hx)]
      simpa only [v,show Function.invFunOn g s (g x) = x from hi.leftInvOn_invFunOn hx] using hw x hx
    · exact le_of_eq (indicator_of_notMem h v).symm
  · change (∫ θ in J, (g '' s).indicator v θ) = _
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun θ h =>
      indicator_of_notMem (fun hm' => h (ht.image_subset hm')) v),
      integral_indicator hm, integral_image_eq_integral_abs_deriv_smul hs hd hi v]
    exact setIntegral_congr_fun hs he.symm

private lemma m3sum {μ : Measure ℝ} {F : ℕ → ℝ → ℝ} {b : ℝ}
    (hint : ∀ i, Integrable (F i) μ) (hn : ∀ i x, 0 ≤ F i x)
    (hs : HasSum (fun i => ∫ x, F i x ∂μ) b) :
    Integrable (fun x => ∑' i, F i x) μ ∧ (∫ x, ∑' i, F i x ∂μ) = b := by
  have hsn : Summable (fun i => ∫ x, ‖F i x‖ ∂μ) := by
    simp only [Real.norm_of_nonneg (hn _ _)]
    exact hs.summable
  have he := (hasSum_integral_of_summable_integral_norm hint hsn).unique hs
  refine ⟨?_,he⟩
  by_contra hbad
  have hb : b = 0 := he.symm.trans (integral_undef hbad)
  have ha : ∀ᵐ x ∂μ, ∀ i, F i x = 0 := by
    apply ae_all_iff.mpr
    intro i
    have hi := hs.summable.le_tsum i (fun j _ => integral_nonneg (hn j))
    rw [hs.tsum_eq,hb] at hi
    exact (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall (hn i)) (hint i)).mp
      (le_antisymm hi (integral_nonneg (hn i)))
  apply hbad
  refine (integrable_zero ℝ ℝ μ).congr ?_
  filter_upwards [ha] with x hx
  simp [hx]

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SM3 : (∀ (f w : ℝ → ℝ) (a b M : ℝ), a < b → ContDiff ℝ 1 f → Measurable w →
 (∀ x ∈ Set.Icc a b, 0 ≤ w x ∧ w x ≤ M) →
 let I := Set.Icc a b
 let J := Set.Icc 0 (2*Real.pi)
 let N : ℝ → ℝ := fun θ => ∑ᶠ t : ℝ, if t ∈ I ∧ Real.cos (f t+θ) = 0 ∧ deriv f t ≠ 0 then w t else 0
 (∀ᵐ θ ∂(MeasureTheory.volume.restrict J), ∀ t ∈ I, Real.cos (f t+θ) = 0 → deriv f t ≠ 0) ∧
 MeasureTheory.IntegrableOn N J ∧
 (∫ θ in J, N θ)/(2*Real.pi) = (∫ t in I, w t*|deriv f t|)/Real.pi) := by
  intro f w a b M _ hf hw hb I J N
  have ha := m3ae hf I
  refine ⟨ae_restrict_of_ae ha, ?_⟩
  let V := fun x => w x * |deriv f x|
  let S := {x ∈ I | deriv f x ≠ 0}
  have hd := hf.continuous_deriv (by simp)
  have hm : MeasurableSet S := measurableSet_Icc.inter
    ((measurableSet_eq_fun hd.measurable measurable_const).compl)
  have hv : IntegrableOn V I := by
    have hi : IntegrableOn (fun x => M * |deriv f x|) I :=
      (continuous_const.mul hd.abs).continuousOn.integrableOn_Icc
    apply Integrable.mono' hi (hw.mul hd.abs.measurable).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)] with x hx
    change ‖V x‖ ≤ M * |deriv f x|
    rw [Real.norm_of_nonneg (show 0 ≤ V x from mul_nonneg (hb x hx).1 (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hb x hx).2 (abs_nonneg _)
  have eq : (∫ x in S, V x) = ∫ x in I, V x := by
    have he : S.indicator V = I.indicator V := by
      funext x
      by_cases h : deriv f x = 0
      · simp [S, indicator,V,h]
      · simp [S, indicator,h]
    rw [← integral_indicator hm,he,integral_indicator (show MeasurableSet I from measurableSet_Icc)]
  have half (c : ℝ) : IntegrableOn N (Ico c (c+Real.pi)) ∧
      (∫ θ in Ico c (c+Real.pi), N θ) = ∫ x in I, V x := by
    obtain ⟨s,k,hu,hdis,hs,hp⟩ := m3partition hf hm (fun _ h => h.2) c
    let F := fun i => m3piece w (m3shift f (k i)) (s i)
    let B := Ico c (c+Real.pi)
    have sub : (⋃ i, s i) ⊆ I := hu.subset.trans (fun _ h => h.1)
    have hh (i : ℕ) := m3change hf (hs i)
      (fun x h => (hb x (sub (mem_iUnion.mpr ⟨i,h⟩))).1)
      (hv.mono_set ((subset_iUnion s i).trans sub)) (k i) (hp i).1 (hp i).2
    have hsum : HasSum (fun i => ∫ θ in B, F i θ) (∫ x in I, V x) := by
      have hh' := hasSum_integral_iUnion hs hdis (hv.mono_set sub)
      rw [hu, eq] at hh'
      exact hh'.congr_fun (fun i => (hh i).2.2)
    have H := m3sum (F := F) (μ := volume.restrict B)
      (fun i => (hh i).1) (fun i => (hh i).2.1) hsum
    have he : N =ᵐ[volume.restrict B] (fun θ => ∑' i, F i θ) := by
      filter_upwards [ae_restrict_mem (show MeasurableSet B from measurableSet_Ico),
        ae_restrict_of_ae ha] with θ hθ hr
      refine Eq.trans ?_ (m3count (w := w) hθ hu hdis hp (m3finite isCompact_Icc hf θ hr) hr)
      unfold N
      apply congrArg finsum
      funext x
      split_ifs <;> first | rfl | grind
    exact ⟨H.1.congr he.symm, (integral_congr_ae he).trans H.2⟩
  have h₁ := half 0
  rw [zero_add] at h₁
  have h₂ := half Real.pi
  have he : Ico 0 Real.pi ∪ Ico Real.pi (Real.pi+Real.pi) =ᵐ[volume] J := by
    rw [Ico_union_Ico_eq_Ico Real.pi_pos.le (le_add_of_nonneg_right Real.pi_pos.le), ← two_mul]
    exact Ico_ae_eq_Icc
  refine ⟨(integrableOn_congr_set_ae he).mp (integrableOn_union.mpr ⟨h₁.1,h₂.1⟩), ?_⟩
  have hdj : Disjoint (Ico 0 Real.pi) (Ico Real.pi (Real.pi+Real.pi)) :=
    disjoint_left.mpr (fun _ hx hy => (not_lt_of_ge hy.1) hx.2)
  rw [← setIntegral_congr_set he, setIntegral_union hdj measurableSet_Ico h₁.1 h₂.1,
    h₁.2, h₂.2]
  change ((∫ x in I, V x) + ∫ x in I, V x) / (2*Real.pi) = (∫ x in I, V x) / Real.pi
  rw [← two_mul,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

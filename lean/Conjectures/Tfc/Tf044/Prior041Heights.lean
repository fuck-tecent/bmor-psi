import Mathlib
import Conjectures.Tfc.Tf039.CriticalProfileAttainment

namespace Tf44Prior041

section
open MeasureTheory Metric Set Function Filter Topology Real
open scoped ENNReal
noncomputable section
namespace Height033

abbrev seg (b : ℝ) : Measure ℝ := volume.restrict (Ioo 0 b)

theorem on_seg {b : ℝ} : ∀ᵐ s ∂seg b, s ∈ Ioo 0 b :=
  ae_restrict_mem measurableSet_Ioo

def front (μ : Measure ℝ) (x : ℝ) : ℝ := μ.real (Iic x)

theorem front_mono (μ : Measure ℝ) [IsFiniteMeasure μ] : Monotone (front μ) :=
  fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)

theorem front_cont (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] : Continuous (front μ) := by
  let F : ℝ → ℝ → ℝ := fun t => (Iic t).indicator 1
  have heq : front μ = fun t => ∫ x, F t x ∂μ :=
    funext fun _ => (integral_indicator_one measurableSet_Iic).symm
  rw [heq, continuous_iff_continuousAt]
  intro t
  apply continuousAt_of_dominated (bound := fun _ => (1:ℝ))
  · exact .of_forall fun x => (measurable_one.indicator measurableSet_Iic).aestronglyMeasurable
  · refine .of_forall fun x => .of_forall fun y => ?_
    simp only [F,indicator,Pi.one_apply]
    split <;> simp
  · exact integrable_const _
  · filter_upwards [μ.ae_ne t] with x hx
    rcases lt_or_gt_of_ne hx with hx|hx
    · apply (continuousAt_const (y := (1:ℝ))).congr
      filter_upwards [lt_mem_nhds hx] with s hs
      exact (indicator_of_mem (show x ∈ Iic s from hs.le) (1 : ℝ → ℝ)).symm
    · apply (continuousAt_const (y := (0:ℝ))).congr
      filter_upwards [gt_mem_nhds hx] with s hs
      exact (indicator_of_notMem (show x ∉ Iic s from not_le.mpr hs) (1 : ℝ → ℝ)).symm

theorem measurable_mono_zero {f : ℝ → ℝ} {b : ℝ}
    (hm : MonotoneOn f (Ioo 0 b)) (hz : ∀ s ∉ Ioo 0 b, f s = 0) : Measurable f := by
  apply measurable_of_restrict_of_restrict_compl (measurableSet_Ioo (a := (0:ℝ)) (b := b))
  · have h : Monotone ((Ioo 0 b).domRestrict f) := fun s hs hst => hm s.property hs.property hst
    exact h.measurable
  · have heq : (Ioo 0 b)ᶜ.domRestrict f = fun _ => 0 := funext fun s => hz _ s.property
    rw [heq]
    exact measurable_const

theorem quantile (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] {b L : ℝ}
    (hL : μ.real univ = L) (hb : 0 ≤ b) (h : ∀ᵐ x ∂μ, x ∈ Ioo 0 b) :
    ∃ Q : ℝ → ℝ, MeasurePreserving Q (seg L) μ ∧ StrictMonoOn Q (Ioo 0 L) ∧
      ∀ s ∈ Ioo 0 L, Q s ∈ Ioo 0 b ∧ front μ (Q s) = s := by
  classical
  have h0 : front μ 0 = 0 := by
    have he : Iic (0:ℝ) =ᵐ[μ] ∅ := by
      filter_upwards [h] with x hx
      exact (iff_of_false (not_le.mpr hx.1) (notMem_empty _))
    rw [front,measureReal_congr he]; simp
  have h1 : front μ b = L := by
    have he : Iic b =ᵐ[μ] univ := by
      filter_upwards [h] with x hx
      exact (iff_of_true hx.2.le (mem_univ x))
    rw [front,measureReal_congr he,hL]
  have hh (s : ℝ) (hs : s ∈ Ioo 0 L) : ∃ x ∈ Ioo 0 b, front μ x = s := by
    have hi : s ∈ Icc (front μ 0) (front μ b) := by rw [h0,h1]; exact ⟨hs.1.le,hs.2.le⟩
    obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hb (front_cont μ).continuousOn hi
    refine ⟨x,⟨?_,?_⟩,hx'⟩
    · exact (front_mono μ).reflect_lt (by rw [h0,hx']; exact hs.1)
    · exact (front_mono μ).reflect_lt (by rw [h1,hx']; exact hs.2)
  let Q := fun s => if h : s ∈ Ioo 0 L then (hh s h).choose else 0
  have hQ (s : ℝ) (hs : s ∈ Ioo 0 L) : Q s ∈ Ioo 0 b ∧ front μ (Q s) = s := by
    rw [show Q s = _ from dite_eq_left hs]
    exact (hh s hs).choose_spec
  have hmono : StrictMonoOn Q (Ioo 0 L) := by
    intro s hs t ht hlt
    exact (front_mono μ).reflect_lt (by rwa [(hQ s hs).2,(hQ t ht).2])
  have hm : Measurable Q := measurable_mono_zero hmono.monotoneOn (fun _ hs => dite_eq_right hs)
  refine ⟨Q,⟨hm,Measure.ext_of_Iic _ _ ?_⟩,hmono,hQ⟩
  intro x
  have hu : front μ x ≤ L := hL ▸ measureReal_mono (subset_univ _)
  rw [Measure.map_apply hm measurableSet_Iic,Measure.restrict_apply (hm measurableSet_Iic)]
  have he : Q ⁻¹' Iic x ∩ Ioo 0 L =ᵐ[volume] Ioo 0 (front μ x) := by
    filter_upwards [volume.ae_ne (front μ x)] with s hs
    constructor
    · rintro ⟨hxs,hs'⟩
      exact ⟨hs'.1,lt_of_le_of_ne ((hQ s hs').2 ▸ front_mono μ hxs) hs⟩
    · rintro ⟨hs₁,hs₂⟩
      have hst : s ∈ Ioo 0 L := ⟨hs₁,hs₂.trans_le hu⟩
      refine ⟨?_,hst⟩
      exact ((front_mono μ).reflect_lt (by rwa [(hQ s hst).2])).le
  rw [measure_congr he,Real.volume_Ioo,sub_zero,front,ofReal_measureReal (measure_ne_top μ _)]

end Height033
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open scoped ENNReal
noncomputable section
namespace Height033

def flux (b : ℝ) (A : ℝ → ℝ) := (seg b).withDensity (fun s => ENNReal.ofReal (A s))

def prefixH (A : ℝ → ℝ) (s : ℝ) := ∫ t in Iic s, A t ∂seg 1

variable {b : ℝ} {A : ℝ → ℝ}

theorem flux_finite (hA : Integrable A (seg b)) : IsFiniteMeasure (flux b A) :=
  isFiniteMeasure_withDensity ((lintegral_mono
    (fun x => ENNReal.ofReal_le_ofReal (le_abs_self (A x)))).trans_lt
      (by simpa only [Real.norm_eq_abs] using
        (hasFiniteIntegral_iff_norm _).mp hA.hasFiniteIntegral)).ne

theorem flux_abs (b : ℝ) (A : ℝ → ℝ) : flux b A ≪ seg b := withDensity_absolutelyContinuous _ _

instance flux_singleton : NullSingletonClass (flux b A) :=
  ⟨fun _ => flux_abs b A (measure_singleton _)⟩

theorem flux_real (hA : Integrable A (seg b)) (hn : 0 ≤ᵐ[seg b] A)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (flux b A).real s = ∫ t in s, A t ∂seg b := by
  rw [measureReal_def,flux,withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hA.integrableOn (ae_restrict_of_ae hn),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hn))]

theorem flux_integral (hA : AEMeasurable A (seg b)) (hn : 0 ≤ᵐ[seg b] A) (g : ℝ → ℝ) :
    (∫ t, g t ∂flux b A) = ∫ t, A t * g t ∂seg b := by
  rw [flux,integral_withDensity_eq_integral_toReal_smul₀ hA.ennreal_ofReal
    (.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [hn] with t ht
  rw [ENNReal.toReal_ofReal ht,smul_eq_mul]

theorem flux_total (hA : Integrable A (seg b)) (hn : 0 ≤ᵐ[seg b] A) :
    (flux b A).real univ = ∫ s, A s ∂seg b := by
  rw [flux_real hA hn MeasurableSet.univ,setIntegral_univ]

theorem flux_transport (hA : Integrable A (seg 1)) (hn : 0 ≤ᵐ[seg 1] A) :
    MeasurePreserving (prefixH A) (flux 1 A) (seg (∫ s, A s ∂seg 1)) := by
  let _ := flux_finite hA
  have he : prefixH A = front (flux 1 A) :=
    funext fun _ => (flux_real hA hn measurableSet_Iic).symm
  rw [he]
  obtain ⟨Q,hQ,_,hQ'⟩ := quantile _ (flux_total hA hn) zero_le_one
    ((flux_abs 1 A).ae_le on_seg)
  have hm := (front_cont (flux 1 A)).measurable
  refine ⟨hm,?_⟩
  calc
    _ = Measure.map (front (flux 1 A)) (Measure.map Q (seg (∫ s, A s ∂seg 1))) :=
      congrArg _ hQ.map_eq.symm
    _ = _ := by
      rw [Measure.map_map hm hQ.measurable]
      refine (Measure.map_congr ?_).trans Measure.map_id
      filter_upwards [on_seg] with t ht
      exact (hQ' t ht).2

theorem integral_transport {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {Q : X → Y} (hQ : MeasurePreserving Q μ ν)
    {g : Y → ℝ} (hg : Measurable g) : (∫ t, g (Q t) ∂μ) = ∫ s, g s ∂ν := by
  exact (integral_map hQ.measurable.aemeasurable hg.aestronglyMeasurable).symm.trans
    (congrArg (fun m => ∫ s, g s ∂m) hQ.map_eq)

theorem prefix_power {m : ℝ} (hm : 0 < m) (hA : Integrable A (seg 1))
    (hn : 0 ≤ᵐ[seg 1] A) :
    Integrable (fun s => A s * (prefixH A s)^(m-1)) (seg 1) ∧
    (∫ s, A s * (prefixH A s)^(m-1) ∂seg 1) = (∫ s, A s ∂seg 1)^m / m := by
  let L := ∫ s, A s ∂seg 1
  have hp : 0 ≤ L := integral_nonneg_of_ae hn
  have he : (∫ s, A s * (prefixH A s)^(m-1) ∂seg 1) = L^m/m := by
    rw [← flux_integral hA.aemeasurable hn (fun s => (prefixH A s)^(m-1)),
      integral_transport (flux_transport hA hn) (g := fun t => t^(m-1)) (by fun_prop)]
    change (∫ t in Ioo 0 L, t^(m-1)) = L^m/m
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le hp,
      integral_rpow (Or.inl (by linarith : -1 < m-1)),sub_add_cancel,Real.zero_rpow hm.ne',sub_zero]
  refine ⟨?_,he⟩
  rcases hp.eq_or_lt with h|h
  · have hz : A =ᵐ[seg 1] 0 := (integral_eq_zero_iff_of_nonneg_ae hn hA).mp h.symm
    apply (integrable_zero ℝ ℝ (seg 1)).congr
    filter_upwards [hz] with x hx
    simp only [hx,Pi.zero_apply,zero_mul]
  · by_contra hbad
    rw [integral_undef hbad] at he
    exact (div_pos (Real.rpow_pos_of_pos h _) hm).ne he

end Height033
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile

namespace Height033

def unitBall (N : ℕ) (u : ℝ) : Profile N :=
  (Metric.ball (0 : Space N) (volumeRadius N (ENNReal.ofReal u⁻¹))).indicator (fun _ => u)

def cross (N : ℕ) (u v : ℝ) (z : Space N) :=
  ∫ x, unitBall N u x * unitBall N v (x-z)

def nearPair (N : ℕ) (u v : ℝ) (z : Space N) :=
  criticalNearKernel N 0 z * (min u v - cross N u v z)

def farPair (N : ℕ) (u v : ℝ) (z : Space N) :=
  criticalFarKernel N 0 z * cross N u v z

def bal (N : ℕ) (u v : ℝ) :=
  (∫ z, farPair N u v z) - ∫ z, nearPair N u v z

end Height033
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height033

structure Ladder (A : ℝ → ℝ) : Prop where
  meas : Measurable A
  int : Integrable A (seg 1)
  pos : ∀ s ∈ Ioo 0 1, 0 < A s
  mono : MonotoneOn A (Ioo 0 1)

def layer (N : ℕ) (A : ℝ → ℝ) (x : Space N) := ∫ s, unitBall N (A s) x ∂seg 1
def blend (A B : ℝ → ℝ) (s : ℝ) := (A s + B s)/2

variable {A B : ℝ → ℝ} {N : ℕ} {s t u v : ℝ}

theorem Ladder.nn (h : Ladder A) : 0 ≤ᵐ[seg 1] A :=
  on_seg.mono fun s hs => (h.pos s hs).le

theorem Ladder.mid (h : Ladder A) (g : Ladder B) : Ladder (blend A B) := by
  refine ⟨(h.meas.add g.meas).div_const _, (h.int.add g.int).div_const _,
    fun t ht => half_pos (add_pos (h.pos t ht) (g.pos t ht)),?_⟩
  exact fun _ hs _ ht hst => div_le_div_of_nonneg_right
    (add_le_add (h.mono hs ht hst) (g.mono hs ht hst)) (by norm_num)

theorem Ladder.pre_mid (h : Ladder A) (g : Ladder B) (s : ℝ) :
    prefixH (blend A B) s = (prefixH A s + prefixH B s)/2 := by
  rw [prefixH, prefixH, prefixH]
  simp only [blend, integral_div, integral_add h.int.integrableOn g.int.integrableOn]

theorem Ladder.pre_cont (h : Ladder A) : Continuous (prefixH A) := by
  let _ := flux_finite h.int
  have he : prefixH A = front (flux 1 A) :=
    funext fun _ => (flux_real h.int h.nn measurableSet_Iic).symm
  rw [he]
  exact front_cont _

theorem Ladder.pre_pos (h : Ladder A) (hs : s ∈ Ioo 0 1) : 0 < prefixH A s := by
  have hp : 0 < (seg 1) (Iic s) := by
    rw [seg,Measure.restrict_apply measurableSet_Iic]
    refine lt_of_lt_of_le ?_ (measure_mono (show Ioo 0 s ⊆ Iic s ∩ Ioo 0 1 from
      fun _ hx => ⟨hx.2.le,hx.1,hx.2.trans hs.2⟩))
    rw [Real.volume_Ioo,sub_zero]
    exact ENNReal.ofReal_pos.mpr hs.1
  have he : ∀ᵐ x ∂(seg 1).restrict (Iic s), 0 < A x :=
    ae_restrict_of_ae (on_seg.mono fun x hx => h.pos x hx)
  let _ : NeZero ((seg 1).restrict (Iic s)) := ⟨by
    intro hz
    have h0 := congrArg (fun μ : Measure ℝ => μ univ) hz
    simp only [Measure.restrict_apply_univ,FunLike.coe_zero,Pi.zero_apply] at h0
    exact hp.ne' h0⟩
  have hn : 0 ≤ᵐ[(seg 1).restrict (Iic s)] A := he.mono fun _ hx => hx.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro h0
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn h.int.integrableOn).mp h0.symm
  obtain ⟨x,hx,hz⟩ := (he.and hz).exists
  exact hx.ne' hz

theorem rad_mono (N : ℕ) (hu : 0 < u) (hv : u ≤ v) :
    volumeRadius N (ENNReal.ofReal v⁻¹) ≤ volumeRadius N (ENNReal.ofReal u⁻¹) := by
  have h := unitVolume_pos N
  rw [volumeRadius,volumeRadius,ENNReal.toReal_ofReal (inv_nonneg.mpr hu.le),
    ENNReal.toReal_ofReal (inv_nonneg.mpr (hu.le.trans hv))]
  exact Real.rpow_le_rpow (div_nonneg (inv_nonneg.mpr (hu.le.trans hv)) h.le)
    (div_le_div_of_nonneg_right (by simpa only [one_div] using one_div_le_one_div_of_le hu hv) h.le) (by positivity)

theorem atom_bounds (N : ℕ) (hu : 0 < u) (x : Space N) :
    0 ≤ unitBall N u x ∧ unitBall N u x ≤ u := by
  unfold unitBall
  simp only [indicator]
  split <;> simp [hu.le]

theorem atom_mass (hN : 1 ≤ N) (hu : 0 < u) : (∫ x, unitBall N u x) = 1 := by
  rw [unitBall,integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,measureReal_def]
  change (lebesgue N (Metric.ball (0 : Space N) (volumeRadius N (ENNReal.ofReal u⁻¹)))).toReal * u = 1
  rw [volumeRadius_ball_measure hN ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity),
    inv_mul_cancel₀ hu.ne']

theorem atom_meas {X : Type*} [MeasurableSpace X] {f : X → ℝ} {x : X → Space N}
    (hf : Measurable f) (hx : Measurable x) :
    Measurable (fun t => unitBall N (f t) (x t)) := by
  simp only [unitBall,indicator,Metric.mem_ball,dist_zero_right,volumeRadius]
  apply Measurable.ite _ hf measurable_const
  apply measurableSet_lt hx.norm
  fun_prop

theorem Ladder.point_int (h : Ladder A) (x : Space N) :
    Integrable (fun s => unitBall N (A s) x) (seg 1) := by
  refine h.int.mono' (atom_meas h.meas measurable_const).aestronglyMeasurable ?_
  filter_upwards [on_seg] with s hs
  obtain ⟨hn,hle⟩ := atom_bounds N (h.pos s hs) x
  rwa [Real.norm_eq_abs,abs_of_nonneg hn]

theorem Ladder.nonneg (h : Ladder A) (x : Space N) : 0 ≤ layer N A x :=
  integral_nonneg_of_ae (on_seg.mono fun s hs => (atom_bounds N (h.pos s hs) x).1)

theorem Ladder.bound (h : Ladder A) (x : Space N) : layer N A x ≤ ∫ s, A s ∂seg 1 :=
  integral_mono_ae (h.point_int x) h.int (on_seg.mono fun s hs => (atom_bounds N (h.pos s hs) x).2)

theorem Ladder.layer_meas (h : Ladder A) (N : ℕ) : Measurable (layer N A) :=
  (atom_meas (h.meas.comp measurable_snd) (measurable_fst (α := Space N))).stronglyMeasurable.integral_prod_right'.measurable

end Height033
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height033

theorem nn_fubini {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {F : X → Y → ℝ} {a : X → ℝ} {b : Y → ℝ}
    (hm : Measurable (uncurry F))
    (hx : ∀ᵐ x ∂μ, Integrable (F x) ν ∧ (∀ᵐ y ∂ν, 0 ≤ F x y) ∧ (∫ y, F x y ∂ν) = a x)
    (hy : ∀ᵐ y ∂ν, Integrable (fun x => F x y) μ ∧ (∀ᵐ x ∂μ, 0 ≤ F x y) ∧ (∫ x, F x y ∂μ) = b y) :
    (Integrable a μ ↔ Integrable b ν) ∧
    (Integrable a μ → (∫ x, a x ∂μ) = ∫ y, b y ∂ν) := by
  have h₁ : Integrable (uncurry F) (μ.prod ν) ↔ Integrable a μ := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    simp only [uncurry]
    rw [and_iff_right (hx.mono fun _ h => h.1)]
    apply integrable_congr
    filter_upwards [hx] with x hx'
    refine (integral_congr_ae ?_).trans hx'.2.2
    filter_upwards [hx'.2.1] with y hy'
    exact Real.norm_of_nonneg hy'
  have h₂ : Integrable (uncurry F) (μ.prod ν) ↔ Integrable b ν := by
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    simp only [uncurry]
    rw [and_iff_right (hy.mono fun _ h => h.1)]
    apply integrable_congr
    filter_upwards [hy] with y hy'
    refine (integral_congr_ae ?_).trans hy'.2.2
    filter_upwards [hy'.2.1] with x hx'
    exact Real.norm_of_nonneg hx'
  refine ⟨h₁.symm.trans h₂,fun hi => ?_⟩
  exact (integral_congr_ae (hx.mono fun _ h => h.2.2)).symm.trans
    ((integral_integral_swap (h₁.mpr hi)).trans (integral_congr_ae (hy.mono fun _ h => h.2.2)))

variable {A : ℝ → ℝ} {N : ℕ} {s t u m : ℝ}

theorem atom_int (hN : 1 ≤ N) (hu : 0 < u) : Integrable (unitBall N u) volume := by
  by_contra h
  have he := atom_mass hN hu
  rw [integral_undef h] at he
  exact zero_ne_one he

theorem Ladder.point_chain (h : Ladder A) (x : Space N) (hm : 0 < m) :
    Integrable (fun s => unitBall N (A s) x * (prefixH A s)^(m-1)) (seg 1) ∧
    (∫ s, unitBall N (A s) x * (prefixH A s)^(m-1) ∂seg 1) = |layer N A x|^m / m := by
  let F := fun s => unitBall N (A s) x
  have hn : 0 ≤ᵐ[seg 1] F := on_seg.mono fun s hs => (atom_bounds N (h.pos s hs) x).1
  have he : (fun s => F s * (prefixH F s)^(m-1)) =ᵐ[seg 1]
      (fun s => F s * (prefixH A s)^(m-1)) := by
    filter_upwards [on_seg] with s hs
    by_cases hx : x ∈ ball (0 : Space N) (volumeRadius N (ENNReal.ofReal (A s)⁻¹))
    · have hh : prefixH F s = prefixH A s := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Iic,ae_restrict_of_ae on_seg] with t ht ht'
        exact indicator_of_mem
          (ball_subset_ball (rad_mono N (h.pos t ht') (h.mono ht' hs ht)) hx) _
      rw [hh]
    · rw [show F s = 0 from indicator_of_notMem hx _,zero_mul,zero_mul]
  obtain ⟨hi,hi'⟩ := prefix_power hm (h.point_int x) hn
  rw [abs_of_nonneg (h.nonneg x)]
  exact ⟨hi.congr he,(integral_congr_ae he).symm.trans hi'⟩

def weight (m : ℝ) (A : ℝ → ℝ) (s : ℝ) := (prefixH A s)^(m-1)

theorem Ladder.moments (h : Ladder A) (hN : 1 ≤ N) (hm : 0 < m) :
    (Integrable (fun x => |layer N A x|^m) volume ↔ Integrable (weight m A) (seg 1)) ∧
    (Integrable (weight m A) (seg 1) → localLq m (layer N A) = m * ∫ s, weight m A s ∂seg 1) := by
  let F := fun s (x : Space N) => unitBall N (A s) x * weight m A s
  have hmF : Measurable (uncurry F) := by
    exact (atom_meas (h.meas.comp measurable_fst) measurable_snd).mul
      ((h.pre_cont.measurable.comp measurable_fst).pow_const _)
  have hn (s : ℝ) (hs : s ∈ Ioo 0 1) (x : Space N) : 0 ≤ F s x :=
    mul_nonneg (atom_bounds N (h.pos s hs) x).1 (Real.rpow_nonneg (h.pre_pos hs).le _)
  have hx : ∀ᵐ s ∂seg 1, Integrable (F s) volume ∧ (∀ᵐ x ∂volume, 0 ≤ F s x) ∧
      (∫ x, F s x) = weight m A s := by
    filter_upwards [on_seg] with s hs
    refine ⟨(atom_int hN (h.pos s hs)).mul_const _,.of_forall (hn s hs),?_⟩
    simp only [F,integral_mul_const,atom_mass hN (h.pos s hs),one_mul]
  have hy : ∀ᵐ x ∂volume, Integrable (fun s => F s x) (seg 1) ∧
      (∀ᵐ s ∂seg 1, 0 ≤ F s x) ∧ (∫ s, F s x ∂seg 1) = |layer N A x|^m/m :=
    .of_forall fun x => ⟨(h.point_chain x hm).1,on_seg.mono fun s hs => hn s hs x,
      (h.point_chain x hm).2⟩
  obtain ⟨hi,he⟩ := nn_fubini hmF hx hy
  refine ⟨⟨fun h' => hi.mpr (h'.div_const _),fun h' => ?_⟩,fun h' => ?_⟩
  · simpa only [div_mul_cancel₀ _ hm.ne'] using (hi.mp h').mul_const m
  · rw [he h',integral_div,mul_div_cancel₀ _ hm.ne']
    rfl

end Height033
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height033

structure Field {N : ℕ} (p : ℝ) (v : Profile N) : Prop where
  nonnegative : NonnegativeAE v
  lm : MemLp v (ENNReal.ofReal (2/p)) volume
  l2 : MemLp v 2 volume
  l1 : Integrable v volume
  one : (∫ x, v x) = 1
  unit : massL2 v = 1
  near : FiniteNearForm v

def profit {N : ℕ} (p : ℝ) (v : Profile N) :=
  criticalForm v - (p/((N:ℝ)*(p-1))) * Real.log (localLq (2/p) v)

structure Bright {N : ℕ} (p : ℝ) (v : Profile N) : Prop extends Field p v where
  rad : ∃ F : ℝ → ℝ, AntitoneOn F (Set.Ici 0) ∧ ∀ᵐ x ∂volume, v x = F ‖x‖
  win : ∀ w : Profile N, Field p w → profit p w ≤ profit p v

end Height033
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height033

variable {N : ℕ} {v : Profile N} {p b t : ℝ}
open TfcTf000.OriginalRearrangement

theorem Bright.quantile_ae (h : Bright p v) (hN : 1 ≤ N) :
    v =ᵐ[volume] quantileRadialRepresentative v ∧
      ∃ b : ℝ, 0 ≤ b ∧ ∀ᵐ x ∂volume, v x ≤ b := by
  obtain ⟨F,hF,hv⟩ := h.rad
  let w : Profile N := fun x => max 0 (F ‖x‖)
  have he : v =ᵐ[volume] w := by
    filter_upwards [hv,h.nonnegative] with x hx hx'
    change v x = max 0 (F ‖x‖)
    rw [← hx,max_eq_right hx']
  have hm : IsSymmetricDecreasingRearrangement v w := by
    refine ⟨h.l2.aemeasurable,h.nonnegative,fun _ ht => superlevelDistribution_lt_top h.l2 ht,
      h.l2.aemeasurable.congr he,fun _ => le_max_left _ _,?_,?_⟩
    · refine ⟨fun r => max 0 (F r),fun r hr s hs hrs =>
        max_le_max le_rfl (hF (mem_Ici.mpr (mem_Ioi.mp hr).le) (mem_Ici.mpr (mem_Ioi.mp hs).le) hrs),fun _ _ => le_max_left _ _,fun _ _ => rfl⟩
    · intro t ht
      apply measure_congr
      filter_upwards [he] with x hx
      exact (show t < w x ↔ t < v x from by rw [hx])
  have hm' : IsSymmetricDecreasingRearrangement v (quantileRadialRepresentative v) := by
    refine ⟨h.l2.aemeasurable,h.nonnegative,fun _ ht => superlevelDistribution_lt_top h.l2 ht,
      (quantileRadialRepresentative_measurable hN h.l2).aemeasurable,
      quantileRadialRepresentative_nonnegative h.l2,?_,?_⟩
    · refine ⟨quantileRadialProfile v,quantileRadialProfile_antitoneOn h.l2,
        fun _ hr => quantileRadialProfile_nonnegative h.l2 hr,?_⟩
      intro x hx
      simp only [quantileRadialRepresentative,radialRepresentative,ite_eq_right hx]
    · exact fun _ ht => quantileRadialRepresentative_superlevel_measure hN h.l2 ht
  refine ⟨he.trans (IsSymmetricDecreasingRearrangement.unique_ae hN hm hm'),max 0 (F 0),le_max_left _ _,?_⟩
  filter_upwards [hv] with x hx
  rw [hx]
  exact (hF (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr (norm_nonneg x)) (norm_nonneg x)).trans (le_max_right _ _)

def breadth {N : ℕ} (v : Profile N) (t : ℝ) := (superlevelDistribution v t).toReal

theorem breadth_meas (v : Profile N) : Measurable (breadth v) :=
  (superlevelDistribution_antitone v).measurable.ennreal_toReal

theorem breadth_nn (v : Profile N) (t : ℝ) : 0 ≤ breadth v t :=
  ENNReal.toReal_nonneg

theorem Bright.breadth_anti (h : Bright p v) :
    AntitoneOn (breadth v) (Ioi 0) := by
  intro x hx y hy hxy
  exact ENNReal.toReal_mono (superlevelDistribution_lt_top h.l2 hx).ne
    (superlevelDistribution_antitone v hxy)

theorem seg_below {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ b) :
    (∫ t, (Iio x).indicator (1 : ℝ → ℝ) t ∂seg b) = x := by
  have he : Iio x ∩ Ioo 0 b = Ioo 0 x := by
    ext t
    simp only [mem_inter_iff,mem_Iio,mem_Ioo]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans_le hb⟩⟩
  rw [integral_indicator_one measurableSet_Iio,measureReal_restrict_apply measurableSet_Iio,he,
    Real.volume_real_Ioo,sub_zero,max_eq_left hx]

theorem Bright.breadth_mass (h : Bright p v) (hN : 1 ≤ N)
    (he : v =ᵐ[volume] quantileRadialRepresentative v) (hb : ∀ᵐ x ∂volume, v x ≤ b) :
    Integrable (breadth v) (seg b) ∧ (∫ t, breadth v t ∂seg b) = 1 := by
  let q := quantileRadialRepresentative v
  let F : Space N → ℝ → ℝ := fun x t => if t < q x then 1 else 0
  have hq : Measurable q := quantileRadialRepresentative_measurable hN h.l2
  have hm : Measurable (uncurry F) :=
    Measurable.ite (measurableSet_lt measurable_snd (hq.comp measurable_fst))
      measurable_const measurable_const
  have hx : ∀ᵐ x ∂volume, Integrable (F x) (seg b) ∧
      (∀ᵐ t ∂seg b, 0 ≤ F x t) ∧ (∫ t, F x t ∂seg b) = v x := by
    filter_upwards [he,hb,h.nonnegative] with x hx hb' hx'
    have hf : F x = (Iio (v x)).indicator 1 := by
      ext t
      simp only [F,q,indicator,mem_Iio,Pi.one_apply,hx]
    rw [hf]
    refine ⟨(integrable_const (1:ℝ)).indicator measurableSet_Iio,.of_forall ?_,seg_below hx' hb'⟩
    intro t
    simp only [indicator,Pi.one_apply]
    split <;> simp
  have hy : ∀ᵐ t ∂seg b, Integrable (fun x => F x t) volume ∧
      (∀ᵐ x ∂volume, 0 ≤ F x t) ∧ (∫ x, F x t) = breadth v t := by
    filter_upwards [on_seg] with t ht
    have hs : MeasurableSet {x | t < q x} := measurableSet_lt measurable_const hq
    have heq := quantileRadialRepresentative_superlevel_measure hN h.l2 ht.1
    have hef : (fun x => F x t) = {x | t < q x}.indicator 1 := by
      ext x
      simp only [F,indicator,mem_ofPred_eq,Pi.one_apply]
    have hfin : volume {x | t < q x} < ∞ := heq.trans_lt (superlevelDistribution_lt_top h.l2 ht.1)
    rw [hef]
    refine ⟨(integrable_indicator_iff hs).mpr (integrableOn_const hfin.ne),.of_forall ?_,?_⟩
    · intro x
      change 0 ≤ if t < q x then (1:ℝ) else 0
      split <;> simp
    · rw [integral_indicator_one hs,measureReal_def]
      exact congrArg ENNReal.toReal heq
  obtain ⟨hi,hj⟩ := nn_fubini hm hx hy
  exact ⟨hi.mp h.l1,(hj h.l1).symm.trans h.one⟩

end Height033
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height033

variable {N : ℕ} {v : Profile N} {p b t : ℝ}

theorem Bright.at_level (h : Bright p v) (hN : 1 ≤ N) (ht : 0 < t) {x : Space N}
    (hx : x ≠ 0) :
    breadth v t * unitBall N (breadth v t)⁻¹ x =
      (Iio (quantileRadialRepresentative v x)).indicator (1 : ℝ → ℝ) t := by
  have hp := (superlevelDistribution_lt_top h.l2 ht).ne
  have he : ENNReal.ofReal (breadth v t) = superlevelDistribution v t :=
    ENNReal.ofReal_toReal hp
  let r := volumeRadius N (superlevelDistribution v t)
  have hb : t < quantileRadialRepresentative v x ↔ x ∈ Metric.ball (0 : Space N) r := by
    change x ∈ {y | t < quantileRadialRepresentative v y} ↔ _
    rw [quantileRadialRepresentative_superlevel_eq hN h.l2 ht,Set.mem_sdiff,mem_singleton_iff,
      and_iff_left hx]
  rw [unitBall,inv_inv,he]
  by_cases hxt : t < quantileRadialRepresentative v x
  · have hpos : breadth v t ≠ 0 := by
      intro hz
      have hx' := hb.mp hxt
      rw [hz,ENNReal.ofReal_zero] at he
      unfold r at hx'
      rw [← he,volumeRadius_zero hN,Metric.mem_ball,dist_zero_right] at hx'
      exact not_lt_of_ge (norm_nonneg x) hx'
    rw [indicator_of_mem (hb.mp hxt),indicator_of_mem (mem_Iio.mpr hxt),
      Pi.one_apply,mul_inv_cancel₀ hpos]
  · rw [indicator_of_notMem (mt hb.mpr hxt),indicator_of_notMem (mt mem_Iio.mp hxt),mul_zero]

theorem Bright.breadth_pos (h : Bright p v) (ht : 0 < t)
    (h1 : (flux b (breadth v)).real univ = 1)
    (hs : front (flux b (breadth v)) t < 1) : 0 < breadth v t := by
  by_contra! hz
  have he : Iic t =ᵐ[flux b (breadth v)] univ := by
    apply (ae_withDensity_iff (breadth_meas v).ennreal_ofReal).mpr
    filter_upwards [on_seg] with s hs'
    intro hne
    refine iff_of_true ?_ (mem_univ s)
    by_contra hle
    have hst : t ≤ s := le_of_not_ge hle
    exact hne (ENNReal.ofReal_eq_zero.mpr ((h.breadth_anti ht hs'.1 hst).trans hz))
  exact hs.ne (by rw [front,measureReal_congr he,h1])

theorem Bright.represent (h : Bright p v) (hN : 1 ≤ N) :
    ∃ A : ℝ → ℝ, Ladder A ∧ v =ᵐ[volume] layer N A := by
  obtain ⟨he,b,hb,hb'⟩ := h.quantile_ae hN
  obtain ⟨hi,h1⟩ := h.breadth_mass hN he hb'
  let W := breadth v
  have hW : Measurable W := breadth_meas _
  have hn : 0 ≤ᵐ[seg b] W := .of_forall (breadth_nn _)
  have htot : (flux b W).real univ = 1 := (flux_total hi hn).trans h1
  let _ := flux_finite hi
  obtain ⟨Q,hQ,hm,hq⟩ := quantile _ htot hb ((flux_abs b W).ae_le on_seg)
  have hpos (s : ℝ) (hs : s ∈ Ioo 0 1) : 0 < W (Q s) :=
    h.breadth_pos (hq s hs).1.1 htot (by rw [(hq s hs).2]; exact hs.2)
  let A := fun s => (W (Q s))⁻¹
  have hmA : Measurable A := (hW.comp hQ.measurable).inv
  have hpA (s : ℝ) (hs : s ∈ Ioo 0 1) : 0 < A s := inv_pos.mpr (hpos s hs)
  have hmon : MonotoneOn A (Ioo 0 1) := by
    intro s hs t ht hst
    exact one_div_le_one_div_of_le (hpos t ht) (h.breadth_anti (hq s hs).1.1 (hq t ht).1.1
      (hm.monotoneOn hs ht hst)) |>.trans_eq (one_div (W (Q t))) |>
        (fun hh => (one_div (W (Q s))).symm.le.trans hh)
  have hv : Integrable (fun t => (W t)⁻¹) (flux b W) := by
    apply (integrable_withDensity_iff_integrable_smul' hW.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards with t
    rw [ENNReal.toReal_ofReal (breadth_nn v t),smul_eq_mul]
    by_cases hz : W t = 0
    · simp [hz]
    · rw [mul_inv_cancel₀ hz,Real.norm_of_nonneg zero_le_one]
  have hiA : Integrable A (seg 1) := hQ.integrable_comp_of_integrable hv
  refine ⟨A,⟨hmA,hiA,hpA,hmon⟩,?_⟩
  let _ : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  filter_upwards [he,hb',h.nonnegative,volume.ae_ne (0 : Space N)] with x hx hb'' hn' hx'
  have hfun : Measurable (fun t => unitBall N (W t)⁻¹ x) := atom_meas hW.inv measurable_const
  change v x = ∫ s, unitBall N (W (Q s))⁻¹ x ∂seg 1
  rw [integral_transport hQ hfun,flux_integral hW.aemeasurable hn]
  refine (seg_below hn' hb'').symm.trans ?_
  apply integral_congr_ae
  filter_upwards [on_seg] with t ht
  rw [hx]
  exact (h.at_level hN ht.1 hx').symm

end Height033
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height033

variable {A B : ℝ → ℝ} {N : ℕ} {m : ℝ}

theorem Ladder.weight_pos (h : Ladder A) (m : ℝ) (hi : Integrable (weight m A) (seg 1)) :
    0 < ∫ s, weight m A s ∂seg 1 := by
  have hp : ∀ᵐ s ∂seg 1, 0 < weight m A s :=
    on_seg.mono fun _ hs => Real.rpow_pos_of_pos (h.pre_pos hs) _
  have hn : 0 ≤ᵐ[seg 1] weight m A := hp.mono fun _ hs => hs.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro h0
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp h0.symm
  let _ : NeZero (seg 1) := ⟨by
    intro he
    have h1 := congrArg (fun μ : Measure ℝ => μ univ) he
    simp [seg,Real.volume_Ioo] at h1⟩
  obtain ⟨s,hs,he⟩ := (hp.and hz).exists
  exact hs.ne' he
end Height033
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height033

variable {A B : ℝ → ℝ} {N : ℕ} {m : ℝ}

theorem Ladder.mass (h : Ladder A) (hN : 1 ≤ N) :
    Integrable (layer N A) volume ∧ (∫ x, layer N A x) = 1 := by
  have hi : weight 1 A = fun _ => 1 := by ext; simp [weight]
  have hi' : Integrable (weight 1 A) (seg 1) := hi.symm ▸ integrable_const _
  have hi'' := (h.moments hN zero_lt_one).1.mpr hi'
  have he := (h.moments hN zero_lt_one).2 hi'
  simp only [Real.rpow_one,abs_of_nonneg (h.nonneg _)] at hi''
  refine ⟨hi'',?_⟩
  change (∫ x, |layer N A x|^(1:ℝ)) = 1 * ∫ s, weight 1 A s ∂seg 1 at he
  simpa only [Real.rpow_one,abs_of_nonneg (h.nonneg _),hi,integral_const,measureReal_def,
    seg,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,
    ENNReal.toReal_one,smul_eq_mul,one_mul] using he

theorem Ladder.l2 (h : Ladder A) (hN : 1 ≤ N) : MemLp (layer N A) 2 volume := by
  have hj := (h.mass hN).1.const_mul (∫ s, A s ∂seg 1)
  apply (memLp_two_iff_integrable_sq (h.layer_meas N).aestronglyMeasurable).mpr
  refine hj.mono' ((h.layer_meas N).pow_const _).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul_of_nonneg_right (h.bound x) (h.nonneg x)

theorem Ladder.quadratic (h : Ladder A) (hN : 1 ≤ N) :
    massL2 (layer N A) = 2 * ∫ s, prefixH A s ∂seg 1 ∧ Integrable (prefixH A) (seg 1) := by
  obtain ⟨hi,he⟩ := h.moments hN two_pos
  have hw : weight 2 A = prefixH A := by ext; simp [weight, show (2:ℝ) - 1 = 1 by norm_num]
  have h' := (memLp_two_iff_integrable_sq (h.layer_meas N).aestronglyMeasurable).mp (h.l2 hN)
  have h'' := hi.mp (by simpa only [Real.rpow_two,sq_abs] using h')
  have h₁ := he h''
  unfold localLq at h₁
  rw [hw] at h'' h₁
  exact ⟨by simpa only [massL2,absPow,Real.rpow_two] using h₁,h''⟩

theorem Ladder.quadratic_mid (h : Ladder A) (g : Ladder B) (hN : 1 ≤ N) :
    massL2 (layer N (blend A B)) = (massL2 (layer N A)+massL2 (layer N B))/2 := by
  rw [((h.mid g).quadratic hN).1,(h.quadratic hN).1,(g.quadratic hN).1]
  simp only [h.pre_mid g,integral_div,integral_add (h.quadratic hN).2 (g.quadratic hN).2]
  ring

end Height033
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height033

variable {N : ℕ} {p : ℝ} {f g : Profile N}

theorem Bright.congr (h : Bright p f) (he : f =ᵐ[volume] g) : Bright p g := by
  have hu : massL2 g = massL2 f := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  have hm : localLq (2/p) g = localLq (2/p) f := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    simp only [absPow,hx]
  have hp : profit p g = profit p f := by rw [profit,profit,hm,criticalForm_congr_ae he]
  obtain ⟨F,hF,hr⟩ := h.rad
  refine ⟨⟨?_,h.lm.ae_eq he,h.l2.ae_eq he,h.l1.congr he,(integral_congr_ae he.symm).trans h.one,
    hu.trans h.unit,(finiteNearForm_congr_ae he).mp h.near⟩,⟨F,hF,he.symm.trans hr⟩,
    fun w hw => (h.win w hw).trans_eq hp.symm⟩
  filter_upwards [h.nonnegative,he] with x hx he'
  rwa [← he']

theorem Field.power (h : Field p f) (hm : 0 < 2/p) : Integrable (fun x => |f x|^(2/p)) volume := by
  have hi := (integrable_norm_rpow_iff h.lm.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top).mpr h.lm
  simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hm.le] using hi
end Height033
end
end

end Tf44Prior041

-- Adapted from lean/Conjectures/Tfc/Tf041/Heights.lean by @kamyururi (bc30d7a98, Apache-2.0).
-- Relocated the module and namespace to keep the proof package self-contained.

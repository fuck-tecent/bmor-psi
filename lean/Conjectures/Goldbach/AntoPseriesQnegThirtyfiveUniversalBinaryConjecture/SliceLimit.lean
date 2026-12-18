import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.PrimeBands
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Models
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Repetitions

/-! Annular product limits. We transport the weighted atoms of a band
to consecutive intervals with density 1/(b+x). The distribution function
of the transported variable converges at each interior point. This makes
dominated convergence available also for moving test functions. -/
open Finset Filter Topology Real MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace Disc35
open Grid
namespace Slice

def endpoint (b t : ℝ) := b * exp t - b

theorem endpoint_mono {b : ℝ} (hb : 0 < b) : Monotone (endpoint b) :=
  fun _ _ h => sub_le_sub (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) hb.le) le_rfl

@[simp] theorem endpoint_zero (b : ℝ) : endpoint b 0 = 0 := by simp [endpoint]
theorem endpoint_nonneg {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) : 0 ≤ endpoint b t :=
  (endpoint_zero b).symm.le.trans (endpoint_mono hb ht)

theorem step_integral {b t u c : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (hu : 0 ≤ u) (hc : 0 ≤ c) :
    (∫⁻ x in Set.Ioc (endpoint b t) (endpoint b (t+u)),
      ENNReal.ofReal (1/(b+x)*c)) = ENNReal.ofReal (u*c) := by
  have he := endpoint_mono hb (le_add_of_nonneg_right (a:=t) hu)
  have h₁ := endpoint_nonneg hb ht
  have hn (x : ℝ) (hx : x ∈ Set.uIcc (endpoint b t) (endpoint b (t+u))) : b+x ≠ 0 := by
    rw [Set.uIcc_of_le he] at hx
    exact (add_pos_of_pos_of_nonneg hb (h₁.trans hx.1)).ne'
  have hI : IntervalIntegrable (fun x => 1/(b+x)*c) volume (endpoint b t) (endpoint b (t+u)) :=
    ((continuousOn_const.div (continuousOn_const.add continuousOn_id) hn).mul
      continuousOn_const).intervalIntegrable
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le he).mp hI),
    ← intervalIntegral.integral_of_le he,intervalIntegral.integral_mul_const]
  · simp only [one_div]
    have hx : 0 ∉ Set.uIcc (b + endpoint b t) (b + endpoint b (t+u)) := by
      rw [Set.uIcc_of_le (by gcongr)]
      exact fun h => (add_pos_of_pos_of_nonneg hb h₁).not_ge h.1
    rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) b,integral_inv hx,
      endpoint,endpoint,add_sub_cancel,add_sub_cancel,mul_div_mul_left _ _ hb.ne',
      ← exp_sub,log_exp,add_sub_cancel_left]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have h : 0 ≤ x := h₁.trans hx.1.le
  exact mul_nonneg (by positivity) hc

/-- The quantile includes the endpoint convention also in the presence
of equal marks. No injectivity of the norm map is used. -/
structure Transport {α : Type*} (b : ℝ) (s : Finset α) (w v : α → ℝ) (q : ℝ → ℝ) : Prop where
  simple : ∀ f : ℝ → ℝ, Measurable (fun x => f (q x))
  cut : ∀ x ∈ Set.Ioc 0 (endpoint b (∑ p ∈ s, w p)), ∀ y : ℝ,
    q x ≤ y ↔ x ≤ endpoint b (∑ p ∈ s with v p ≤ y, w p)
  integral : ∀ f : ℝ → ℝ, (∀ y, 0 ≤ f y) →
    (∫⁻ x in Set.Ioc 0 (endpoint b (∑ p ∈ s, w p)),
      ENNReal.ofReal (1/(b+x) * f (q x))) = ENNReal.ofReal (∑ p ∈ s, w p * f (v p))

theorem transport_exists {α : Type*} (s : Finset α) (w v : α → ℝ)
    {b : ℝ} (hb : 0 < b) (hw : ∀ p ∈ s, 0 ≤ w p) :
    ∃ q : ℝ → ℝ, Transport b s w v q := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hs]
      refine ⟨fun _ => 0,fun _ => measurable_const,?_,?_⟩ <;> simp
    obtain ⟨p,hp,hmax⟩ := s.exists_max_image v hs
    let t := s.erase p
    have sub : t ⊆ s := erase_subset _ _
    have ht : ∀ i ∈ t, 0 ≤ w i := fun i hi => hw i (sub hi)
    obtain ⟨q,hq⟩ := ih t (erase_ssubset hp) ht
    let r := ∑ i ∈ t, w i
    have hr : 0 ≤ r := sum_nonneg ht
    have he : ∑ i ∈ s, w i = r + w p := (sum_erase_add _ _ hp).symm
    let q' (x : ℝ) := if x ≤ endpoint b r then q x else v p
    refine ⟨q',?_,?_,?_⟩
    · intro f
      simp only [q',apply_ite f]
      exact Measurable.ite measurableSet_Iic (hq.simple f) measurable_const
    · intro x hx y
      have hey : (∑ i ∈ s with v i ≤ y, w i) =
          (∑ i ∈ t with v i ≤ y, w i) + if v p ≤ y then w p else 0 := by
        simp only [sum_filter]
        exact (sum_erase_add s _ hp).symm
      by_cases hy : v p ≤ y
      · have hv (i) (hi : i ∈ s) : v i ≤ y := (hmax i hi).trans hy
        rw [filter_true_of_mem hv,iff_true_intro hx.2,iff_true]
        unfold q'
        split
        · rename_i h
          apply (hq.cut x ⟨hx.1,h⟩ y).mpr
          rw [filter_true_of_mem (fun i hi => hv i (sub hi))]
          exact h
        exact hy
      rw [hey,ite_eq_right hy,add_zero]
      unfold q'
      split
      · rename_i h; exact hq.cut x ⟨hx.1,h⟩ y
      rename_i h
      have hl : ∑ i ∈ t with v i ≤ y, w i ≤ r :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun i hi _ => ht i hi)
      exact iff_of_false hy (fun e => h (e.trans (endpoint_mono hb hl)))
    intro f hf
    have h₁ := endpoint_nonneg hb hr
    have h₂ := endpoint_mono hb (le_add_of_nonneg_right (a:=r) (hw p hp))
    rw [he,← Set.Ioc_union_Ioc_eq_Ioc h₁ h₂,lintegral_union measurableSet_Ioc
      (Set.Ioc_disjoint_Ioc_of_le le_rfl),← sum_erase_add s (fun i => w i*f (v i)) hp,
      ENNReal.ofReal_add (sum_nonneg (fun i hi => mul_nonneg (ht i hi) (hf _)))
        (mul_nonneg (hw p hp) (hf _))]
    congr 1
    · refine Eq.trans (setLIntegral_congr_fun measurableSet_Ioc ?_) (hq.integral f hf)
      intro x hx
      simp only [q',ite_eq_left hx.2]
    refine Eq.trans (setLIntegral_congr_fun measurableSet_Ioc ?_)
      (step_integral hb hr (hw p hp) (hf (v p)))
    intro x hx
    simp only [q',ite_eq_right (not_le.mpr hx.1)]

theorem ae_distinct (b : ℝ) : ∀ᵐ x : ℝ, x ≠ b := by
  rw [ae_iff]
  simp

theorem quantile_limit {α : Type*} {b u : ℝ} {s : ℕ → Finset α} {w : α → ℝ}
    {v : ℕ → α → ℝ} {q : ℕ → ℝ → ℝ}
    (hq : ∀ n, Transport b (s n) w (v n) (q n))
    (ht : Tendsto (fun n => endpoint b (∑ p ∈ s n, w p)) atTop (𝓝 u))
    (hc : ∀ y ∈ Set.Icc 0 u, Tendsto (fun n => endpoint b
      (∑ p ∈ s n with v n p ≤ y, w p)) atTop (𝓝 y))
    {x : ℝ} (hx : 0 < x) (hx' : x < u) : Tendsto (fun n => q n x) atTop (𝓝 x) := by
  rw [tendsto_order]
  constructor
  · intro z hz
    let y := max z 0
    have hy : y < x := max_lt hz hx
    filter_upwards [ht.eventually_const_lt hx',
      (hc y ⟨le_max_right ..,(hy.trans hx').le⟩).eventually_lt_const hy] with n h h'
    exact lt_of_le_of_lt (le_max_left z 0)
      (lt_of_not_ge (fun he => h'.not_ge (((hq n).cut x ⟨hx,h.le⟩ y).mp he)))
  intro z hz
  obtain ⟨y,hy,hy'⟩ := exists_between (lt_min hz hx')
  filter_upwards [ht.eventually_const_lt hx',
    (hc y ⟨(hx.trans hy).le,(lt_min_iff.mp hy').2.le⟩).eventually_const_lt hy] with n h h'
  exact (((hq n).cut x ⟨hx,h.le⟩ y).mpr h'.le).trans_lt (lt_min_iff.mp hy').1

def spanLen (i : ℕ) : ℝ := 2 * (width i : ℝ)
theorem span_pos (i : ℕ) : 0 < spanLen i := mul_pos (by norm_num) (Nat.cast_pos.mpr (width_pos i))

def Moving (F : ℕ → ℝ → ℝ) (g : ℝ → ℝ) :=
  ∀ᵐ x : ℝ, ∀ y : ℕ → ℝ, Tendsto y atTop (𝓝 x) → Tendsto (fun n => F n (y n)) atTop (𝓝 (g x))

def Bounded (F : ℕ → ℝ → ℝ) :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ x, 0 ≤ F n x ∧ F n x ≤ B

theorem transfer {α : Type*} (i : ℕ) (s : ℕ → Finset α) (w : α → ℝ) (v : ℕ → α → ℝ)
    (hw : ∀ n, ∀ p ∈ s n, 0 ≤ w p)
    (ht : Tendsto (fun n => endpoint (left i) (∑ p ∈ s n, w p)) atTop (𝓝 (spanLen i)))
    (hc : ∀ y ∈ Set.Icc 0 (spanLen i), Tendsto (fun n => endpoint (left i)
      (∑ p ∈ s n with v n p ≤ y, w p)) atTop (𝓝 y))
    {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hb : Bounded F) (hF : Moving F g) :
    Tendsto (fun n => ∑ p ∈ s n, w p * F n (v n p)) atTop
      (𝓝 (Model.posInt Set.univ (fun x => Model.band i x * g x))) := by
  let b : ℝ := left i
  let T (n : ℕ) := endpoint b (∑ p ∈ s n, w p)
  have hpos : 1 ≤ b := by unfold b; exact_mod_cast (show 1 ≤ left i from left_pos i)
  choose q hq using fun n => transport_exists (s n) w (v n) (zero_lt_one.trans_le hpos) (hw n)
  obtain ⟨B,hB,hb⟩ := hb
  let D (n : ℕ) := (Set.Ioc 0 (T n)).indicator
    (fun x => ENNReal.ofReal (1/(b+x)*F n (q n x)))
  let D' (x : ℝ) := ENNReal.ofReal (Model.band i x * g x)
  let H := (Set.Ioc 0 (spanLen i + 1)).indicator (fun _ => ENNReal.ofReal B)
  have hm (n) : Measurable (D n) := by
    refine Measurable.indicator (Measurable.ennreal_ofReal (Measurable.mul ?_
      ((hq n).simple (F n)))) measurableSet_Ioc
    change Measurable (fun x : ℝ => 1/(b+x))
    exact measurable_const.div (measurable_const.add measurable_id)
  have hfin : ∫⁻ x, H x ≠ ∞ := by
    unfold H
    rw [lintegral_indicator measurableSet_Ioc,setLIntegral_const,Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hub : ∀ᶠ n in atTop, D n ≤ H := by
    filter_upwards [hb,ht.eventually_lt_const (lt_add_one (spanLen i))] with n hn hT
    intro x
    by_cases hx : x ∈ Set.Ioc 0 (T n)
    · have hx' : x ∈ Set.Ioc 0 (spanLen i + 1) := ⟨hx.1,hx.2.trans hT.le⟩
      unfold D H
      rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx']
      refine ENNReal.ofReal_le_ofReal ?_
      apply le_trans _ (hn (q n x)).2
      exact mul_le_of_le_one_left (hn _).1
        (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
          (hpos.trans (le_add_of_nonneg_right hx.1.le)) |>.trans (by norm_num))
    unfold D
    rw [Set.indicator_of_notMem hx]
    exact bot_le
  have hlim : ∀ᵐ x : ℝ, Tendsto (fun n => D n x) atTop (𝓝 (D' x)) := by
    filter_upwards [hF,ae_distinct (spanLen i)] with x hf hne
    by_cases hx : 0 < x ∧ x ≤ spanLen i
    · have hx' : x < spanLen i := hx.2.lt_of_ne hne
      have h := hf _ (quantile_limit hq ht hc hx.1 hx')
      unfold D'
      unfold spanLen at hx
      rw [Model.band,ite_eq_left hx]
      apply (ENNReal.tendsto_ofReal (h.const_mul (1/(b+x)))).congr'
      filter_upwards [ht.eventually_const_lt hx'] with n hn
      symm
      exact Set.indicator_of_mem (show x ∈ Set.Ioc 0 (T n) from ⟨hx.1,hn.le⟩) _
    unfold D'
    unfold spanLen at hx
    rw [Model.band,ite_eq_right hx,zero_mul,ENNReal.ofReal_zero]
    apply tendsto_const_nhds.congr'
    have hn : ∀ᶠ n in atTop, x ∉ Set.Ioc 0 (T n) := by
      by_cases hx' : 0 < x
      · have hy : spanLen i < x := lt_of_not_ge (fun h' => hx ⟨hx',h'⟩)
        exact (ht.eventually_lt_const hy).mono fun _ h h' => h.not_ge h'.2
      exact Eventually.of_forall fun _ h => hx' h.1
    filter_upwards [hn] with n h
    symm; exact Set.indicator_of_notMem h _
  have hi := tendsto_lintegral_filter_of_dominated_convergence H
    (Eventually.of_forall hm) (hub.mono fun _ h => Eventually.of_forall h) hfin hlim
  have hn : ∫⁻ x, D' x ≠ ∞ :=
    ne_of_lt ((le_of_tendsto hi (hub.mono fun _ h => lintegral_mono h)).trans_lt (lt_top_iff_ne_top.mpr hfin))
  rw [Model.posInt,Measure.restrict_univ]
  apply ((ENNReal.tendsto_toReal hn).comp hi).congr'
  filter_upwards [hb] with n h
  simp only [Function.comp_apply,D,lintegral_indicator measurableSet_Ioc,T]
  rw [(hq n).integral _ (fun x => (h x).1),ENNReal.toReal_ofReal
    (sum_nonneg (fun p hp => mul_nonneg (hw n p hp) (h _).1))]

def offset (X j : ℕ) (p : Idl) := coord X p - left (forget j)

theorem right_eq (i : ℕ) : (right i:ℝ) = (left i:ℝ) + spanLen i := by
  simp [right,spanLen]

theorem offset_mem {X j : ℕ} (hx : 1 < X) {p : Idl} (hp : p ∈ slot X j) :
    offset X j p ∈ Set.Ioc 0 (spanLen (forget j)) := by
  obtain ⟨_,_,h₁,h₂⟩ := (mem_slot hx).mp hp
  rw [right_eq] at h₂
  rw [Set.mem_Ioc,offset]
  constructor <;> linarith

theorem slot_filter {X : ℕ} (hx : 1 < X) (j : ℕ) {y : ℝ} (hy : y ≤ spanLen (forget j)) :
    (slot X j).filter (fun p => offset X j p ≤ y) =
      classBand (digitClass j) (left (forget j)*logScale X)
        (((left (forget j):ℝ)+y)*logScale X) := by
  ext p
  rw [mem_filter,mem_slot hx,InBin,right_eq,mem_classBand,offset]
  have hl := logScale_pos hx
  rw [← lt_div_iff₀ hl,← div_le_iff₀ hl]
  unfold coord
  constructor
  · rintro ⟨⟨hp,hc,h,_⟩,h'⟩
    exact ⟨hp,hc,h,by linarith⟩
  rintro ⟨hp,hc,h,h'⟩
  exact ⟨⟨hp,hc,h,by linarith⟩,by linarith⟩

structure BandWeight (w : Idl → ℝ) : Prop where
  nn : ∀ p, Prime p → 0 ≤ w p
  band : ∀ (C : Cl) {a b : ℝ}, 0 < a → a ≤ b →
    Tendsto (fun L => ∑ p ∈ classBand C (a*L) (b*L), w p) atTop (𝓝 (1/2 * log (b/a)))

theorem inv_weight : BandWeight invN :=
  ⟨fun _ h => one_div_nonneg.mpr (massN_pos h.ne_zero).le,fun C _ _ => class_band_limit C⟩

theorem freq_weight : BandWeight freq :=
  ⟨fun _ h => (freq_pos h).le,fun C _ _ => class_freq_limit C⟩

theorem BandWeight.slot_partial {w : Idl → ℝ} (h : BandWeight w) (j : ℕ)
    (y : ℝ) (hy : y ∈ Set.Icc 0 (spanLen (forget j))) :
    Tendsto (fun X => ∑ p ∈ slot X j with offset X j p ≤ y, w p) atTop
      (𝓝 (1/2 * log (((left (forget j):ℝ)+y)/left (forget j)))) := by
  apply ((h.band (digitClass j) (Nat.cast_pos.mpr (left_pos (forget j)))
    (le_add_of_nonneg_right hy.1)).comp logScale_top).congr'
  filter_upwards [eventually_gt_atTop 1] with X hx
  rw [slot_filter hx j hy.2]
  rfl

theorem BandWeight.slot_total {w : Idl → ℝ} (h : BandWeight w) (j : ℕ) :
    Tendsto (fun X => ∑ p ∈ slot X j, w p) atTop
      (𝓝 (1/2 * log ((right (forget j):ℝ)/left (forget j)))) := by
  rw [right_eq]
  apply (h.slot_partial j _ ⟨(span_pos _).le,le_rfl⟩).congr'
  filter_upwards [eventually_gt_atTop 1] with X hx
  rw [filter_true_of_mem (fun p hp => (offset_mem hx hp).2)]

theorem BandWeight.endpoint_limit {w : Idl → ℝ} (h : BandWeight w) (j : ℕ)
    (y : ℝ) (hy : y ∈ Set.Icc 0 (spanLen (forget j))) :
    Tendsto (fun X => endpoint (left (forget j))
      (∑ p ∈ slot X j with offset X j p ≤ y, 2*w p)) atTop (𝓝 y) := by
  let b : ℝ := left (forget j)
  have hb : 0 < b := Nat.cast_pos.mpr (left_pos _)
  have hu := (((h.slot_partial j y hy).const_mul 2).rexp.const_mul b).sub_const b
  have he : b * exp (2 * (1/2 * log ((b + y)/b))) - b = y := by
    rw [← mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul,
      exp_log (div_pos (add_pos_of_pos_of_nonneg hb hy.1) hb),mul_div_cancel₀ _ hb.ne', add_sub_cancel_left]
  simp only [endpoint,← mul_sum]
  rw [show b = (left (forget j):ℝ) from rfl] at he hu
  rw [he] at hu
  exact hu

theorem weighted_step {w : Idl → ℝ} (hw : BandWeight w) (j : ℕ)
    {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hb : Bounded F) (hF : Moving F g) :
    Tendsto (fun X => ∑ p ∈ slot X j, w p * F X (offset X j p)) atTop
      (𝓝 (1/2 * Model.posInt Set.univ (fun x => Model.band (forget j) x * g x))) := by
  have ht : Tendsto (fun X => endpoint (left (forget j)) (∑ p ∈ slot X j, 2*w p))
      atTop (𝓝 (spanLen (forget j))) := by
    apply (hw.endpoint_limit j _ ⟨(span_pos _).le,le_rfl⟩).congr'
    filter_upwards [eventually_gt_atTop 1] with X hx
    rw [filter_true_of_mem (fun p hp => (offset_mem hx hp).2)]
  have h := transfer (forget j) (fun X => slot X j) (fun p => 2*w p) (fun X => offset X j)
    (fun _ p hp => mul_nonneg (by norm_num) (hw.nn p (mem_band.mp hp).1)) ht
    (hw.endpoint_limit j) hb hF
  apply (h.const_mul (1/2)).congr
  intro X
  simp only [mul_assoc,← mul_sum]
  ring

theorem step_bound {w : Idl → ℝ} (hw : BandWeight w) (j : ℕ)
    {F : ℕ → ℝ → ℝ} (hF : Bounded F) (u : ℕ → Idl → ℝ → ℝ) :
    Bounded (fun X t => ∑ p ∈ slot X j, w p * F X (u X p t)) := by
  obtain ⟨C,hc,h⟩ := hF
  let a := 1/2 * log ((right (forget j):ℝ)/left (forget j))
  refine ⟨(|a|+1)*C,by positivity,?_⟩
  filter_upwards [h,(hw.slot_total j).eventually_lt_const
    (show a < |a|+1 by linarith [le_abs_self a])] with X hX h'
  intro t
  have hn (p) (hp : p ∈ slot X j) := hw.nn p (mem_band.mp hp).1
  refine ⟨sum_nonneg (fun p hp => mul_nonneg (hn p hp) (hX _).1),?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right h'.le hc)
  rw [sum_mul]
  exact sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (hX _).2 (hn p hp))

/-! The last prime supplies a short interval. Every preceding prime
rescales that interval by its norm, supplying the reciprocal factor. -/

def window (X : ℕ) (a : List ℕ) (Y : ℝ) :=
  (packet X a).filter fun l => Y/2 < massN l.prod ∧ massN l.prod ≤ Y

def height (X : ℕ) (a : List ℕ) (t : ℝ) :=
  exp (((bottom (a.map forget):ℝ) + t)*logScale X)

def spread (a : List ℕ) (X : ℕ) (t : ℝ) :=
  logScale X * (window X a (height X a t)).card / height X a t

theorem window_single (X j : ℕ) (Y : ℝ) :
    (window X [j] Y).card = ((slot X j).filter fun p => Y/2 < massN p ∧ massN p ≤ Y).card := by
  rw [window,card_filter,packet,sum_rows_cons,card_filter]
  simp only [rows,sum_singleton,List.prod_cons,List.prod_nil,mul_one]

theorem window_cons (X j : ℕ) (a : List ℕ) (Y : ℝ) :
    (window X (j::a) Y).card = ∑ p ∈ slot X j, (window X a (Y/massN p)).card := by
  rw [window,card_filter,packet,sum_rows_cons]
  apply sum_congr rfl
  intro p hp
  have hn := massN_pos (mem_band.mp hp).1.ne_zero
  rw [window,card_filter,packet]
  apply sum_congr rfl
  intro l _
  rw [List.prod_cons,massN_mul,mul_comm (massN p),div_right_comm Y (massN p) 2]
  simp only [div_lt_iff₀ hn,le_div_iff₀ hn]

theorem height_single (X j : ℕ) (t : ℝ) :
    height X [j] t = exp (((left (forget j):ℝ) + t)*logScale X) := by
  simp [height,bottom]

theorem height_cons {X : ℕ} (hx : 1 < X) {p : Idl} (hp : p ≠ 0)
    (j : ℕ) (a : List ℕ) (t : ℝ) :
    height X a (t - offset X j p) = height X (j::a) t / massN p := by
  have he : coord X p * logScale X = log (massN p) :=
    div_mul_cancel₀ _ (logScale_pos hx).ne'
  have h : bottom ((j::a).map forget) = left (forget j) + bottom (a.map forget) := by
    simp [bottom]
  rw [height,height,h,Nat.cast_add,offset]
  rw [show (((bottom (a.map forget):ℝ) + (t-(coord X p-left (forget j))))*logScale X) =
      (((left (forget j):ℝ) + bottom (a.map forget) + t)*logScale X - log (massN p))
        by rw [← he]; ring,exp_sub,exp_log (massN_pos hp)]

theorem spread_cons {X : ℕ} (hx : 1 < X) (j : ℕ) (a : List ℕ) (t : ℝ) :
    spread (j::a) X t = ∑ p ∈ slot X j, invN p * spread a X (t-offset X j p) := by
  rw [spread,window_cons,Nat.cast_sum,mul_sum,sum_div]
  refine sum_congr rfl fun p hp => ?_
  have hn := (mem_band.mp hp).1.ne_zero
  rw [spread,height_cons hx hn,invN]
  have h := massN_pos hn
  field_simp

theorem slot_N {X j : ℕ} (hx : 1 < X) {p : Idl} :
    p ∈ slot X j ↔ Prime p ∧ cl p = digitClass j ∧
      exp (left (forget j)*logScale X) < massN p ∧
      massN p ≤ exp (right (forget j)*logScale X) := by
  rw [mem_slot hx]
  exact and_congr_right fun h => and_congr_right fun _ => and_congr
    (coord_gt_iff hx h.ne_zero _) (coord_le_iff hx h.ne_zero _)

theorem window_below {X j : ℕ} (hx : 1 < X) {Y : ℝ}
    (h : Y ≤ exp (left (forget j)*logScale X)) : (window X [j] Y).card = 0 := by
  rw [window_single,card_eq_zero]
  refine eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨h₁,_,h₂⟩ := mem_filter.mp hp
  exact ((slot_N hx).mp h₁).2.2.1.not_ge (h₂.trans h)

theorem window_above {X j : ℕ} (hx : 1 < X) {Y : ℝ}
    (h : exp (right (forget j)*logScale X) ≤ Y/2) : (window X [j] Y).card = 0 := by
  rw [window_single,card_eq_zero]
  refine eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨h₁,h₂,_⟩ := mem_filter.mp hp
  exact h₂.not_ge (((slot_N hx).mp h₁).2.2.2.trans h)

theorem window_inside {X j : ℕ} (hx : 1 < X) {Y : ℝ}
    (hl : exp (left (forget j)*logScale X) ≤ Y/2)
    (hu : Y ≤ exp (right (forget j)*logScale X)) :
    (window X [j] Y).card = (halfClass (digitClass j) Y).card := by
  have hy : 0 ≤ Y := by linarith [exp_pos (left (forget j)*logScale X)]
  rw [window_single]
  congr 1
  ext p
  rw [mem_filter,slot_N hx,mem_halfClass hy]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩, fun h =>
    ⟨⟨h.1,h.2.1,hl.trans_lt h.2.2.1,h.2.2.2.trans hu⟩,h.2.2⟩⟩

theorem single_bound (j : ℕ) : Bounded (spread [j]) := by
  obtain ⟨M,_,hM⟩ := class_theta_upper (digitClass j)
  have hb : (1:ℝ) ≤ left (forget j) := by exact_mod_cast (show 1 ≤ left _ from left_pos _)
  have ht := tendsto_exp_atTop.comp (logScale_top.const_mul_atTop (zero_lt_one.trans_le hb))
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [eventually_gt_atTop 1,ht.eventually (eventually_ge_atTop M)] with X hx hX
  intro t
  let Y := height X [j] t
  have hy : 0 < Y := exp_pos _
  have hs := logScale_pos hx
  refine ⟨div_nonneg (mul_nonneg hs.le (Nat.cast_nonneg _)) hy.le,(div_le_one hy).mpr ?_⟩
  by_cases h : Y ≤ exp (left (forget j)*logScale X)
  · rw [window_below hx h,Nat.cast_zero,mul_zero]
    exact hy.le
  rw [window_single,mul_comm,← nsmul_eq_mul,← sum_const]
  let s := (slot X j).filter fun p => Y/2 < massN p ∧ massN p ≤ Y
  have hsub : s ⊆ normClass (digitClass j) Y := by
    intro p hp
    obtain ⟨h₁,_,h₂⟩ := mem_filter.mp hp
    obtain ⟨hp',hc,_⟩ := (mem_slot hx).mp h₁
    exact (mem_normClass hy.le).mpr ⟨hp',hc,h₂⟩
  apply le_trans _ (hM Y (le_trans hX (le_of_not_ge h)))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=ell) hsub
    (fun _ hp _ => (ell_pos ((mem_normClass hy.le).mp hp).1).le))
  apply sum_le_sum
  intro p hp
  have h₁ := ((mem_slot hx).mp (mem_filter.mp hp).1).2.2.1
  exact (one_le_div hs).mp (hb.trans h₁.le)

theorem spread_bound (j : ℕ) (a : List ℕ) : Bounded (spread (j::a)) := by
  induction a generalizing j with
  | nil => exact single_bound j
  | cons k a ih =>
    obtain ⟨B,hB,h⟩ := step_bound inv_weight j (ih k) (fun X p t => t-offset X j p)
    refine ⟨B,hB,?_⟩
    filter_upwards [h,eventually_gt_atTop 1] with X hX hx
    intro t
    rw [spread_cons hx]
    exact hX t

theorem half_lower {y : ℕ → ℝ} {t z : ℝ} (hy : Tendsto y atTop (𝓝 t))
    (j : ℕ) (hz : z < t) :
    ∀ᶠ X in atTop, exp (((left (forget j):ℝ)+z)*logScale X) ≤ height X [j] (y X) / 2 := by
  have h := hy.sub (logScale_top.const_div_atTop (log 2))
  rw [sub_zero] at h
  filter_upwards [h.eventually_const_lt hz,eventually_gt_atTop 1] with X hx hX
  have hs := logScale_pos hX
  have he := (div_lt_iff₀ hs).mp (show log 2 / logScale X < y X - z by linarith)
  rw [height_single,show exp (((left (forget j):ℝ)+y X)*logScale X)/2 =
    exp (((left (forget j):ℝ)+y X)*logScale X - log 2) by
      rw [exp_sub,exp_log (by norm_num : (0:ℝ) < 2)],exp_le_exp]
  linarith

theorem single_interior (j : ℕ) {y : ℕ → ℝ} {t : ℝ} (hy : Tendsto y atTop (𝓝 t))
    (h₁ : 0 < t) (h₂ : t < spanLen (forget j)) :
    Tendsto (fun X => spread [j] X (y X)) atTop
      (𝓝 (1/4 * (1/((left (forget j):ℝ)+t)))) := by
  let b : ℝ := left (forget j)
  have hb : 0 < b := Nat.cast_pos.mpr (left_pos _)
  have ha := hy.const_add b
  have he : Tendsto (fun X => height X [j] (y X)) atTop atTop := by
    simp only [height_single]
    exact tendsto_exp_atTop.comp (ha.pos_mul_atTop (add_pos hb h₁) logScale_top)
  have h := ((class_short_limit (digitClass j)).comp he).mul
    (tendsto_const_nhds (x:=(1:ℝ)) |>.div ha (add_pos hb h₁).ne')
  apply h.congr'
  filter_upwards [half_lower hy j h₁,hy.eventually_lt_const h₂,hy.eventually_const_lt h₁,
    eventually_gt_atTop 1] with X hl hu hy' hx
  rw [add_zero] at hl
  have hu' : height X [j] (y X) ≤ exp (right (forget j)*logScale X) := by
    rw [height_single,right_eq,exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith) (logScale_pos hx).le
  simp only [Function.comp_apply,Pi.div_apply,spread,window_inside hx hl hu']
  rw [height_single,log_exp]
  have hn := add_pos hb hy'
  change 0 < (left (forget j):ℝ) + y X at hn
  unfold b
  field_simp

theorem single_limit (j : ℕ) {y : ℕ → ℝ} {t : ℝ} (hy : Tendsto y atTop (𝓝 t))
    (h₁ : t ≠ 0) (h₂ : t ≠ spanLen (forget j)) :
    Tendsto (fun X => spread [j] X (y X)) atTop (𝓝 (1/4 * Model.band (forget j) t)) := by
  rw [Model.band]
  rcases lt_or_gt_of_ne h₁ with ht|ht
  · rw [ite_eq_right (by exact fun h => ht.not_ge h.1.le),mul_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [hy.eventually_lt_const ht,eventually_gt_atTop 1] with X hu hx
    have he : height X [j] (y X) ≤ exp (left (forget j)*logScale X) := by
      rw [height_single,exp_le_exp]
      exact mul_le_mul_of_nonneg_right (by linarith) (logScale_pos hx).le
    rw [spread,window_below hx he,Nat.cast_zero,mul_zero,zero_div]
  rcases lt_or_gt_of_ne h₂ with hu|hu
  · rw [ite_eq_left ⟨ht,hu.le⟩]
    exact single_interior j hy ht hu
  rw [ite_eq_right (by exact fun h => hu.not_ge h.2),mul_zero]
  apply tendsto_const_nhds.congr'
  filter_upwards [half_lower hy j hu,eventually_gt_atTop 1] with X he hx
  rw [← right_eq] at he
  rw [spread,window_above hx he,Nat.cast_zero,mul_zero,zero_div]

theorem posInt_mul {c : ℝ} (hc : 0 ≤ c) (s : Set ℝ) (f : ℝ → ℝ) :
    Model.posInt s (fun x => c * f x) = c * Model.posInt s f := by
  unfold Model.posInt
  simp only [ENNReal.ofReal_mul hc,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hc]

def share (a : List ℕ) : ℝ := (1/2:ℝ)^(a.length+1)

theorem spread_limit (j : ℕ) (a : List ℕ) {y : ℕ → ℝ} {t : ℝ}
    (hy : Tendsto y atTop (𝓝 t)) (he : a = [] → t ≠ 0 ∧ t ≠ spanLen (forget j)) :
    Tendsto (fun X => spread (j::a) X (y X)) atTop
      (𝓝 (share (j::a) * Model.dens ((j::a).map forget) t)) := by
  induction a generalizing j t y with
  | nil =>
    rw [show share [j] = 1/4 by norm_num [share],List.map_cons,List.map_nil,Model.dens]
    exact single_limit j hy (he rfl).1 (he rfl).2
  | cons k a ih =>
    let F (X : ℕ) (x : ℝ) := spread (k::a) X (y X - x)
    let g (x : ℝ) := share (k::a) * Model.dens ((k::a).map forget) (t-x)
    have hb : Bounded F := by
      obtain ⟨B,hB,h⟩ := spread_bound k a
      exact ⟨B,hB,h.mono fun X hX x => hX (y X - x)⟩
    have hm : Moving F g := by
      filter_upwards [ae_distinct t,ae_distinct (t - spanLen (forget k))] with x h₁ h₂
      intro z hz
      exact ih k (hy.sub hz) (fun _ => ⟨fun h => h₁ (by linarith),fun h => h₂ (by linarith)⟩)
    have h := weighted_step inv_weight j hb hm
    have hc : 0 ≤ share (k::a) := by unfold share; positivity
    have hh : Model.posInt Set.univ (fun x => Model.band (forget j) x * g x) =
        share (k::a) * Model.dens ((j::k::a).map forget) t := by
      rw [List.map_cons,List.map_cons,Model.dens,Model.conv,← posInt_mul hc]
      exact congrArg (Model.posInt Set.univ) (funext fun x => mul_left_comm ..)
    have hs : share (j::k::a) = 1/2 * share (k::a) := by
      rw [share,share,List.length_cons,pow_succ,mul_comm]
    rw [hh,← mul_assoc,← hs] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 1] with X hx
    exact (spread_cons hx j (k::a) (y X)).symm

theorem posInt_zero {f : ℝ → ℝ} (he : ∀ᵐ x : ℝ, f x = 0) :
    Model.posInt Set.univ f = 0 := by
  have h : (fun x => ENNReal.ofReal (f x)) =ᵐ[volume] (fun _ => 0) :=
    he.mono fun _ h => by simp only [h,ENNReal.ofReal_zero]
  rw [Model.posInt,Measure.restrict_univ,lintegral_congr_ae h,lintegral_zero,ENNReal.toReal_zero]

theorem dens_zero_left (p : List ℕ) {t : ℝ} (ht : t ≤ 0) : Model.dens p t = 0 := by
  induction p generalizing t with
  | nil => rfl
  | cons i p ih =>
    cases p with
    | nil => rw [Model.dens,Model.band,ite_eq_right (fun h => h.1.not_ge ht)]
    | cons j p =>
      rw [Model.dens,Model.conv]
      apply posInt_zero
      apply Eventually.of_forall
      intro x
      rw [Model.band]
      split
      · rename_i hx; rw [ih (by linarith [hx.1]),mul_zero]
      rw [zero_mul]

theorem extent_cons (i : ℕ) (p : List ℕ) :
    (top (i::p):ℝ) - bottom (i::p) = spanLen i + ((top p:ℝ) - bottom p) := by
  simp only [top,bottom,List.map_cons,List.sum_cons,Nat.cast_add,right_eq]
  ring

theorem dens_zero_right (p : List ℕ) {t : ℝ} (ht : (top p:ℝ) - bottom p < t) :
    Model.dens p t = 0 := by
  induction p generalizing t with
  | nil => rfl
  | cons i p ih =>
    rw [extent_cons] at ht
    cases p with
    | nil =>
      simp only [top,bottom,List.map_nil,List.sum_nil,Nat.cast_zero,sub_zero,add_zero,spanLen] at ht
      rw [Model.dens,Model.band,ite_eq_right (fun h => ht.not_ge h.2)]
    | cons j p =>
      rw [Model.dens,Model.conv]
      apply posInt_zero
      apply Eventually.of_forall
      intro x
      rw [Model.band]
      split
      · rename_i hx
        have he : x ≤ spanLen i := hx.2
        rw [ih (by linarith),mul_zero]
      rw [zero_mul]

theorem slice_real (p : List ℕ) :
    Model.slice p = Model.dens p (64 - (bottom p:ℝ)) := by
  rw [Model.slice]
  rcases le_total (bottom p) 64 with h|h
  · rw [Nat.cast_sub h,Nat.cast_ofNat]
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,dens_zero_left p le_rfl,
    dens_zero_left p (sub_nonpos.mpr (by exact_mod_cast h))]

theorem slice_off {p : List ℕ} (h : 64 ≤ bottom p) : Model.slice p = 0 := by
  rw [slice_real,dens_zero_left p (sub_nonpos.mpr (by exact_mod_cast h))]

theorem slice_top {p : List ℕ} (hn : 2 ≤ p.length) (hu : top p ≤ 64) : Model.slice p = 0 := by
  obtain _|⟨i,_|⟨j,p⟩⟩ := p
  · simp at hn
  · simp at hn
  rw [slice_real,Model.dens,Model.conv]
  apply posInt_zero
  filter_upwards [ae_distinct (spanLen i)] with x hx
  rw [Model.band]
  split
  · rename_i h
    have h' : x < spanLen i := lt_of_le_of_ne h.2 hx
    have hh := extent_cons i (j::p)
    have ht : (top (i::j::p):ℝ) ≤ 64 := by exact_mod_cast hu
    rw [dens_zero_right _ (by linarith),mul_zero]
  rw [zero_mul]

theorem left_ne_64 (i : ℕ) : left i ≠ 64 := by unfold left; split_ifs <;> omega

theorem right_ne_64 (i : ℕ) : right i ≠ 64 := by
  unfold right width left; split_ifs <;> omega

theorem single_nonedge (i : ℕ) :
    (64:ℝ) - left i ≠ 0 ∧ (64:ℝ) - left i ≠ spanLen i := by
  have hl : (left i:ℝ) ≠ 64 := by exact_mod_cast left_ne_64 i
  have hr : (right i:ℝ) ≠ 64 := by exact_mod_cast right_ne_64 i
  rw [right_eq] at hr
  exact ⟨fun h => hl (by linarith),fun h => hr (by linarith)⟩

theorem height_at {X : ℕ} (hx : 1 < X) (a : List ℕ) :
    height X a (64-(bottom (a.map forget):ℝ)) = X := by
  have hn : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  rw [height,add_sub_cancel,logScale,mul_div_cancel₀ _ (by norm_num : (64:ℝ) ≠ 0),exp_log hn]

end Slice

open Slice in
/-- One prescribed class in each slot. The factor four in the prime
normalization accounts for the half annulus and the two classes. -/
theorem distinguished_prime_limit (a : List ℕ) (hn : a ≠ []) :
    Tendsto (fun X : ℕ => 4 * log X / X * (window X a X).card) atTop
      (𝓝 (64 * Model.slice (a.map forget) / (2:ℝ)^(a.length-1))) := by
  cases a with
  | nil => contradiction
  | cons j a =>
    let t := (64:ℝ) - bottom ((j::a).map forget)
    have he : a = [] → t ≠ 0 ∧ t ≠ spanLen (forget j) := by
      rintro rfl; simpa [t,bottom] using single_nonedge (forget j)
    have h := (spread_limit j a (tendsto_const_nhds (x:=t)) he).const_mul 256
    have hu : 256 * (share (j::a) * Model.dens ((j::a).map forget) t) =
        64 * Model.slice ((j::a).map forget) / (2:ℝ)^((j::a).length-1) := by
      rw [slice_real,share,List.length_cons,Nat.add_sub_cancel,pow_succ,pow_succ,div_pow,one_pow]
      unfold t
      ring
    rw [hu] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 1] with X hx
    unfold t
    rw [spread,height_at hx,logScale]
    ring

end Disc35
end

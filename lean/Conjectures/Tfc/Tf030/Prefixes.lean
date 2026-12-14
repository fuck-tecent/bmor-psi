import Conjectures.Tfc.Tf030.Angular

namespace Tf030Proof

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}

open Height033
def powMean (β a b : ℝ) := ((a^β + b^β)/2)^(1/β)
def bridge (β : ℝ) (A B : ℝ → ℝ) : ℝ → ℝ := fun s => powMean β (A s) (B s)

def LayerCost (d n k : ℝ) (A : ℝ → ℝ) :=
  ∫ s, (prefixH A s)^d + k*(prefixH A s)^n ∂seg 1

structure Cover (C β d : ℝ) (A : ℝ → ℝ) : Prop where
  ladder : Ladder A
  bounds : ∀ s ∈ Ioo (0:ℝ) 1,
    (1/C)*s^(β/(β-d)) ≤ prefixH A s ∧ prefixH A s ≤ C*s^(β/(β-d))

def PrefixResult : Prop :=
  ∀ {L U C : ℝ}, 2 < L → L ≤ U → 1 ≤ C →
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {β d n k ℓ : ℝ} {f : Profile 2},
      Window L U β d n k → Normal U β d n k ℓ f → Tails C β d f →
      ∃ A : ℝ → ℝ, Cover D β d A ∧
        dilate ((∫ x, f x)^(-(2:ℝ)⁻¹)) f =ᵐ[volume] layer 2 A

def StrictCostResult : Prop :=
  ∀ {L U C : ℝ}, 2 < L → L ≤ U → 1 ≤ C →
    ∃ b : ℝ, 0 < b ∧ ∀ {β d n k : ℝ} {A B : ℝ → ℝ},
      Window L U β d n k → β < b → Cover C β d A → Cover C β d B →
      ¬(A =ᵐ[seg 1] B) →
      LayerCost d n k (bridge β A B) < (LayerCost d n k A + LayerCost d n k B)/2

def ActResult : Prop :=
  ∀ {β : ℝ} {A B : ℝ → ℝ}, 0 < β → β ≤ 1/16 → Ladder A → Ladder B →
    Ladder (bridge β A B) ∧
    (Height036.act (2-2*β) (layer 2 A) + Height036.act (2-2*β) (layer 2 B))/2 ≤
      Height036.act (2-2*β) (layer 2 (bridge β A B))

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}
open Height033
variable {A B P : ℝ → ℝ}

theorem seg_mass (hs : s ∈ Ioo (0:ℝ) 1) :
    (∫ _t in Iic s, (1:ℝ) ∂seg 1) = s := by
  rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
  have h := seg_below hs.1.le hs.2.le
  rw [integral_indicator measurableSet_Iio] at h
  exact h

theorem pre_cap (a : Ladder A) (hs : s ∈ Ioo (0:ℝ) 1) (x : Space 2) :
    (∫ t in Iic s, unitBall 2 (A t) x ∂seg 1) =
      min (layer 2 A x) (prefixH A s) := by
  let F := fun t => unitBall 2 (A t) x
  have hn : 0 ≤ᵐ[seg 1] F := on_seg.mono fun t ht => (atom_bounds 2 (a.pos _ ht) x).1
  have h₁ : (∫ t in Iic s, F t ∂seg 1) ≤ layer 2 A x :=
    setIntegral_le_integral (a.point_int x) hn
  have h₂ : (∫ t in Iic s, F t ∂seg 1) ≤ prefixH A s :=
    integral_mono_ae (a.point_int x).integrableOn a.int.integrableOn
      (ae_restrict_of_ae (on_seg.mono fun t ht => (atom_bounds 2 (a.pos _ ht) x).2))
  change (∫ t in Iic s, F t ∂seg 1) = _
  by_cases hx : x ∈ ball (0:Space 2) (volumeRadius 2 (ENNReal.ofReal (A s)⁻¹))
  · have hh : (∫ t in Iic s, F t ∂seg 1) = prefixH A s := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Iic,ae_restrict_of_ae on_seg] with t ht ht'
      exact indicator_of_mem
        (ball_subset_ball (rad_mono 2 (a.pos t ht') (a.mono ht' hs ht)) hx) _
    rw [hh,min_eq_right (hh.symm.trans_le h₁)]
  have hh : (∫ t in Iic s, F t ∂seg 1) = layer 2 A x := by
    rw [← integral_indicator measurableSet_Iic]
    apply integral_congr_ae
    filter_upwards [on_seg] with t ht
    by_cases ht' : t ∈ Iic s
    · exact indicator_of_mem ht' F
    have hst := (not_le.mp (mt mem_Iic.mpr ht')).le
    have hnot : x ∉ ball (0:Space 2) (volumeRadius 2 (ENNReal.ofReal (A t)⁻¹)) :=
      fun hz => hx (ball_subset_ball (rad_mono 2 (a.pos _ hs) (a.mono hs ht hst)) hz)
    rw [indicator_of_notMem ht',unitBall,indicator_of_notMem hnot]
  rw [hh,min_eq_left (hh.symm.trans_le h₂)]

theorem prefix_integral (a : Ladder A) (hs : s ∈ Ioo (0:ℝ) 1) :
    (∫ x, min (layer 2 A x) (prefixH A s)) = s := by
  let F := fun t (x : Space 2) => unitBall 2 (A t) x
  let μ := (seg 1).restrict (Iic s)
  have hm : Measurable (uncurry F) := atom_meas (a.meas.comp measurable_fst) measurable_snd
  have hn : ∀ᵐ t ∂μ, t ∈ Ioo 0 1 := ae_restrict_of_ae on_seg
  have ht : ∀ᵐ t ∂μ, Integrable (F t) volume ∧ (∀ᵐ x ∂volume, 0 ≤ F t x) ∧
      (∫ x, F t x) = 1 := by
    filter_upwards [hn] with t ht
    exact ⟨atom_int (by decide : 1 ≤ 2) (a.pos _ ht),
      .of_forall fun x => (atom_bounds 2 (a.pos _ ht) x).1,atom_mass (by decide : 1 ≤ 2) (a.pos _ ht)⟩
  have hx : ∀ᵐ x ∂volume, Integrable (fun t => F t x) μ ∧
      (∀ᵐ t ∂μ, 0 ≤ F t x) ∧ (∫ t, F t x ∂μ) = min (layer 2 A x) (prefixH A s) :=
    .of_forall fun x => ⟨(a.point_int x).integrableOn,hn.mono fun _ h => (atom_bounds 2 (a.pos _ h) x).1,
      pre_cap a hs x⟩
  exact ((nn_fubini hm ht hx).2 (integrable_const _)).symm.trans (seg_mass hs)

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}
open Height033
variable {A B P : ℝ → ℝ}

def spread (β d : ℝ) := 1-d/β

theorem Window.dfrac (h : Window L U β d n k) : 0 < d/β ∧ d/β ≤ 1/2 := by
  have he := (le_div_iff₀ h.dp).mp h.dl
  exact ⟨div_pos h.dp h.bp,(div_le_iff₀ h.bp).mpr
    (by linarith [mul_lt_mul_of_pos_right h.lo h.dp])⟩

theorem Window.spread_lb (h : Window L U β d n k) :
    1/2 ≤ spread β d ∧ spread β d < 1 := by
  unfold spread; constructor <;> linarith [h.dfrac.1,h.dfrac.2]

theorem Window.spread_inv (h : Window L U β d n k) :
    (spread β d)⁻¹ = β/(β-d) := by
  have hp := h.bp
  rw [spread,← div_self hp.ne',← sub_div,inv_div]

theorem Window.spread_max (h : Window L U β d n k) : (spread β d)⁻¹ ≤ 2 := by
  have he := h.spread_lb.1
  exact (inv_le_iff_one_le_mul₀ (show 0 < spread β d by linarith)).mpr (by linarith)

def footprint (C β d t : ℝ) := (C/t)^((2*(β/d))⁻¹)
theorem foot_size (h : Window L U β d n k) (ht : 0 < t) (ht' : t ≤ C) :
    1 ≤ footprint C β d t ∧ footprint C β d t ^ (2*(β/d)) = C/t ∧
    t * (footprint C β d t)^2 = C^(d/β) * t^(spread β d) := by
  have hp : 0 < 2*(β/d) := mul_pos two_pos (div_pos h.bp h.dp)
  have hc := ht.trans_le ht'
  unfold footprint
  refine ⟨Real.one_le_rpow ((one_le_div ht).mpr ht') (inv_pos.mpr hp).le,
    Real.rpow_inv_rpow (by positivity) hp.ne',?_⟩
  have hb := h.bp
  have hd := h.dp
  rw [← Real.rpow_two,← Real.rpow_mul (div_pos hc ht).le,
    show (2*(β/d))⁻¹*2=d/β by field_simp,Real.div_rpow hc.le ht.le,
    spread,Real.rpow_sub ht,Real.rpow_one]
  ring

theorem recover_cover (h : Window L U β d n k)
    (hC : 1 ≤ C) (ha : 0 < a) (hs : 0 < s)
    (h₁ : s ≤ C * a^(spread β d)) (h₂ : a^(spread β d) ≤ C*s) :
    (1/C^2)*s^(β/(β-d)) ≤ a ∧ a ≤ C^2*s^(β/(β-d)) := by
  have ht : 0 < spread β d := by linarith [h.spread_lb.1]
  have hc := zero_lt_one.trans_le hC
  have hz := Real.rpow_le_rpow_of_exponent_le hC h.spread_max
  rw [Real.rpow_two] at hz
  rw [← h.spread_inv]
  constructor
  · have he := Real.rpow_le_rpow hs.le h₁ (inv_pos.mpr ht).le
    rw [Real.mul_rpow hc.le (by positivity),Real.rpow_rpow_inv ha.le ht.ne'] at he
    rw [one_div,inv_mul_le_iff₀ (sq_pos_of_pos hc)]
    exact he.trans (mul_le_mul_of_nonneg_right hz ha.le)
  · have he := Real.rpow_le_rpow (by positivity) h₂ (inv_pos.mpr ht).le
    rw [Real.rpow_rpow_inv ha.le ht.ne',Real.mul_rpow hc.le hs.le] at he
    exact he.trans (mul_le_mul_of_nonneg_right hz (by positivity))

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}
open Height033
variable {A B P : ℝ → ℝ}

open Height036.UniformWork35

theorem normalize_center (hs : 0 < s) (hc : centered f) : centered (dilate s f) := by
  obtain ⟨F,hF,hf⟩ := hc
  have hi := (inv_pos.mpr hs).le
  refine ⟨fun r => F (s⁻¹*r),?_,?_⟩
  · intro x hx y hy hxy
    exact hF (mem_Ici.mpr (mul_nonneg hi (mem_Ici.mp hx)))
      (mem_Ici.mpr (mul_nonneg hi (mem_Ici.mp hy))) (mul_le_mul_of_nonneg_left hxy hi)
  have hqp := Measure.quasiMeasurePreserving_smul (volume : Measure (Space 2))
    (inv_ne_zero hs.ne')
  filter_upwards [hqp.ae hf] with x hx
  rw [dilate,hx,norm_smul,Real.norm_of_nonneg hi]

theorem unit_blow (hs : 0 < s) (f : Profile 2) :
    (∫ x, dilate (s^(-(2:ℝ)⁻¹)) f x) = s⁻¹ * ∫ x, f x := by
  have hp : 0 < s^(-(2:ℝ)⁻¹) := Real.rpow_pos_of_pos hs _
  change (∫ x, blow _ f x) = _
  rw [blow_integral hp, Nat.cast_ofNat, Real.rpow_two, Real.rpow_neg hs.le,inv_pow,
    ← Real.rpow_two,Real.rpow_inv_rpow hs.le (by norm_num)]

theorem normal_ladder (h : Window L U β d n k) (hf : Normal U β d n k ℓ f)
    (hC : 1 ≤ C) (hT : Tails C β d f) :
    ∃ A : ℝ → ℝ, Ladder A ∧ (∫ t, A t ∂seg 1) ≤ C ∧
      dilate ((∫ x, f x)^(-(2:ℝ)⁻¹)) f =ᵐ[volume] layer 2 A := by
  let M := ∫ x, f x
  let r := M^(-(2:ℝ)⁻¹)
  have hM : 0 < M := (one_div_pos.mpr (zero_lt_one.trans_le hC)).trans_le hT.mass
  have hr : 0 < r := Real.rpow_pos_of_pos hM _
  have hp : 0 < 2*(β/d) := mul_pos two_pos (div_pos h.bp h.dp)
  have hqp := Measure.quasiMeasurePreserving_smul (volume : Measure (Space 2)) (inv_ne_zero hr.ne')
  have hn' : ∀ᵐ x ∂volume, 0 ≤ f x := hf.pos.mono fun _ h => h.le
  have hn : NonnegativeAE (dilate r f) := by
    filter_upwards [hqp.ae hn'] with x hx
    exact hx
  have hi : Integrable (dilate r f) volume := blow_int hr hT.int
  have hm : (∫ x, dilate r f x) = 1 := (unit_blow hM f).trans (inv_mul_cancel₀ hM.ne')
  have hc' : ∀ᵐ x ∂volume, f x ≤ C := by
    filter_upwards [hT.rows,hf.pos] with x hx hx'
    exact (le_mul_of_one_le_right hx'.le (Real.one_le_rpow (rad_one _) hp.le)).trans hx.2
  have hc : ∀ᵐ x ∂volume, dilate r f x ≤ C := by
    filter_upwards [hqp.ae hc'] with x hx
    exact hx
  obtain ⟨A,a,he,ha,_⟩ := ladder_of_cap (by decide : 1 ≤ 2) hC hn
    (normalize_center hr hf.center) hi hm hc
  exact ⟨A,a,ha,he⟩

theorem prefix_mass (a : Ladder A) (hM : 0 < ∫ x, f x)
    (he : dilate ((∫ x, f x)^(-(2:ℝ)⁻¹)) f =ᵐ[volume] layer 2 A) (hs : s ∈ Ioo (0:ℝ) 1) :
    (∫ x, min (f x) (prefixH A s)) = (∫ x, f x)*s := by
  have ht := unit_blow hM (fun x => min (f x) (prefixH A s))
  have hl : (∫ x, dilate ((∫ x, f x)^(-(2:ℝ)⁻¹))
      (fun y => min (f y) (prefixH A s)) x) = s := by
    refine Eq.trans (integral_congr_ae ?_) (prefix_integral a hs)
    filter_upwards [he] with x hx
    exact congrArg (fun y => min y (prefixH A s)) hx
  have hw := congrArg ((∫ x, f x) * ·) (ht.symm.trans hl)
  rwa [mul_inv_cancel_left₀ hM.ne'] at hw

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036.UniformWork35

theorem min_int (hf : Normal U β d n k ℓ f) (hT : Tails C β d f) (ht : 0 < t) :
    Integrable (fun x => min (f x) t) volume := by
  apply hT.int.mono' (hf.meas.inf aestronglyMeasurable_const)
  filter_upwards [hf.pos] with x hx
  change ‖min (f x) t‖ ≤ f x
  rw [Real.norm_of_nonneg (le_min hx.le ht.le)]
  exact min_le_left _ _

theorem min_mass_upper (h : Window L U β d n k) (hf : Normal U β d n k ℓ f)
    (hT : Tails C β d f) (ht : 0 < t) (ht' : t ≤ C) :
    (∫ x, min (f x) t) ≤ C^(d/β) * t^(spread β d) * ∫ x, shield 4 x := by
  let r := footprint C β d t
  obtain ⟨hr,heq,hpow⟩ := foot_size h ht ht'
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hi := blow_int hr' (shield_int (by norm_num : (2:ℝ)<4))
  calc
    _ ≤ ∫ x, t * blow r (shield 4) x := by
      apply integral_mono_ae (min_int hf hT ht) (hi.const_mul _)
      filter_upwards [hT.rows,hf.pos] with x hx hp
      rw [blow,shield,rad,blow_norm hr']
      rcases le_total ‖x‖ r with hh|hh
      · rw [max_eq_left ((div_le_one hr').mpr hh),Real.one_rpow,mul_one]
        exact min_le_right _ _
      have hw := (one_le_div hr').mpr hh
      rw [max_eq_right hw,Real.rpow_neg (by positivity),← div_eq_mul_inv,
        le_div_iff₀ (by positivity)]
      refine (mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow_of_exponent_le hw
        (show 4 ≤ 2*(β/d) by linarith [h.lo,h.dl])) (by positivity) hp.le).trans ?_
      rw [Real.div_rpow (norm_nonneg _) hr'.le,← mul_div_assoc,
        div_le_iff₀ (by positivity),show r^(2*(β/d)) = C/t from heq,mul_div_cancel₀ _ ht.ne']
      simpa only [rad,max_eq_right (hr.trans hh)] using hx.2
    _ = _ := by
      rw [integral_const_mul,blow_integral hr',Real.rpow_natCast,← mul_assoc]
      exact congrArg (· * ∫ x, shield 4 x) hpow

theorem min_mass_lower (h : Window L U β d n k) (hf : Normal U β d n k ℓ f)
    (hC : 1 ≤ C) (hT : Tails C β d f) (ht : 0 < t) (ht' : t ≤ C) :
    C^(d/β) * t^(spread β d) * unitVolume 2 / C^2 ≤ ∫ x, min (f x) t := by
  let r := footprint C β d t
  obtain ⟨hr,heq,hpow⟩ := foot_size h ht ht'
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hc := ht.trans_le ht'
  let v := ball (0:Space 2) r
  have hl : Integrable (v.indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  have hv : (∫ y, v.indicator (fun _ => (1:ℝ)) y) = r^2 * unitVolume 2 := by
    change (∫ y, (ball (0:Space 2) r).indicator (1:Profile 2) y) = _
    rw [integral_indicator_one measurableSet_ball]
    exact ball_real_eq hr'
  calc
    _ = ∫ x, (t/C^2)*v.indicator (fun _ => (1:ℝ)) x := by
      rw [integral_const_mul,hv,← hpow]
      unfold r;ring
    _ ≤ _ := by
      apply integral_mono_ae (hl.const_mul _) (min_int hf hT ht)
      filter_upwards [hT.rows,hf.pos] with x hx hp
      by_cases hh : x ∈ v
      · rw [indicator_of_mem hh,mul_one]
        refine le_min ?_ (div_le_self ht.le (one_le_pow₀ hC))
        have he := hx.1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (rad_pos x).le (show rad x ≤ r from
            max_le hr (mem_ball_zero_iff.mp hh).le)
              (by have := h.bp; have := h.dp; positivity : 0 ≤ 2*(β/d))) hp.le)
        rw [show r^(2*(β/d)) = C/t from heq] at he
        field_simp at he ⊢
        linarith only [he]
      rw [indicator_of_notMem hh,mul_zero]
      exact le_min hp.le ht.le

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}
open Height033
variable {A B P : ℝ → ℝ}

theorem prefix_bounds : PrefixResult := by
  intro L U C _ _ hC
  let W := ∫ x, shield 4 x
  let K := max 1 (max (C^2*W) (C^3/unitVolume 2))
  have hK : 1 ≤ K := le_max_left _ _
  have hk₁ : C^2*W ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hk₂ : C^3/unitVolume 2 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hc := zero_lt_one.trans_le hC
  have hW : 0 ≤ W := integral_nonneg (shield_nn _)
  refine ⟨K^2,one_le_pow₀ hK,?_⟩
  intro β d n k ℓ f h hf hT
  obtain ⟨A,a,ha,he⟩ := normal_ladder h hf hC hT
  refine ⟨A,⟨a,?_⟩,he⟩
  intro s hs
  let t := prefixH A s
  have ht : 0 < t := a.pre_pos hs
  have ht' : t ≤ C := (setIntegral_le_integral a.int a.nn).trans ha
  have hm := prefix_mass a ((one_div_pos.mpr hc).trans_le hT.mass) he hs
  have hv := unitVolume_pos 2
  have hz : 0 < t^(spread β d) := by positivity
  apply recover_cover h hK ht hs.1
  · have hu := min_mass_upper h hf hT ht ht'
    have hc' : C^(d/β) ≤ C :=
      Real.rpow_le_self_of_one_le hC (by linarith [h.dfrac.2])
    rw [hm] at hu
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk₁ hz.le)
    have he' := (mul_le_mul_of_nonneg_right hT.mass hs.1.le).trans (hu.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hz.le) hW))
    rw [one_div,inv_mul_le_iff₀ hc] at he'
    linarith only [he']
  · have hl := min_mass_lower h hf hC hT ht ht'
    have hc' : 1 ≤ C^(d/β) := Real.one_le_rpow hC h.dfrac.1.le
    rw [hm] at hl
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk₂ hs.1.le)
    have he' := ((div_le_iff₀ (sq_pos_of_pos hc)).mp
      (hl.trans (mul_le_mul_of_nonneg_right hT.mass_le hs.1.le)))
    have he'' := (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hz.le hc') hv.le).trans he'
    rw [div_mul_eq_mul_div,le_div_iff₀ hv]
    linarith only [he'']

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}
open Height033
variable {A B P : ℝ → ℝ}

theorem mean_pos (β : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < powMean β a b :=
  Real.rpow_pos_of_pos (by positivity) _
theorem mean_eq (hβ : 0 < β) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (powMean β a b)^β = (a^β+b^β)/2 := by
  rw [powMean,one_div,Real.rpow_inv_rpow (by positivity) hβ.ne']
theorem mean_mono (hβ : 0 < β) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hac : a ≤ c) (hbd : b ≤ d) : powMean β a b ≤ powMean β c d := by
  unfold powMean
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  exact div_le_div_of_nonneg_right
    (add_le_add (Real.rpow_le_rpow ha hac hβ.le) (Real.rpow_le_rpow hb hbd hβ.le)) (by norm_num)

theorem mean_le (hβ : 0 < β) (hβ' : β ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    powMean β a b ≤ (a+b)/2 := by
  have hm := (Real.concaveOn_rpow hβ.le hβ').2 (mem_Ici.mpr ha.le) (mem_Ici.mpr hb.le)
    (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)
  simp only [smul_eq_mul] at hm
  apply (Real.rpow_le_rpow_iff (mean_pos β ha hb).le (by positivity) hβ).mp
  rw [mean_eq hβ ha.le hb.le,show (a+b)/2=1/2*a+1/2*b by ring]
  linarith only [hm]

theorem mean_self (hβ : 0 < β) (ha : 0 < a) : powMean β a a = a := by
  rw [powMean,add_self_div_two,one_div,Real.rpow_rpow_inv ha.le hβ.ne']

theorem bridge_ladder (hβ : 0 < β) (hβ' : β ≤ 1) (a : Ladder A) (b : Ladder B) :
    Ladder (bridge β A B) := by
  have hm : Measurable (bridge β A B) :=
    (((a.meas.pow_const β).add (b.meas.pow_const β)).div_const _).pow_const _
  refine ⟨hm,?_,fun s hs => mean_pos β (a.pos _ hs) (b.pos _ hs),?_⟩
  · refine (a.mid b).int.mono' hm.aestronglyMeasurable ?_
    filter_upwards [on_seg] with s hs
    rw [Real.norm_of_nonneg (show 0 ≤ bridge β A B s from (mean_pos β (a.pos _ hs) (b.pos _ hs)).le)]
    exact mean_le hβ hβ' (a.pos _ hs) (b.pos _ hs)
  · intro s hs t ht hst
    exact mean_mono hβ (a.pos s hs).le (b.pos s hs).le (a.mono hs ht hst) (b.mono hs ht hst)

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}
open Height033
variable {A B P : ℝ → ℝ}

open Height035
def lineShape (β x : ℝ) := F 2 (2-2*β) (x^(-(1/β)))

theorem inv_mix (hβ : 0 < β) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : c+d=1) :
    (c*a+d*b)^(-(1/β)) ≤ c*a^(-(1/β))+d*b^(-(1/β)) := by
  have hw := Real.geom_mean_le_arith_mean2_weighted hc hd ha.le hb.le he
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hw
    (neg_nonpos.mpr (one_div_pos.mpr hβ).le)).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul ha.le,← Real.rpow_mul hb.le,mul_comm c (-(1/β)),mul_comm d (-(1/β)),
    Real.rpow_mul ha.le,Real.rpow_mul hb.le]
  exact Real.geom_mean_le_arith_mean2_weighted hc hd (by positivity) (by positivity) he

theorem shape_mixed (hβ : 0 < β) (hβ' : β ≤ 1/16) :
    ConcaveOn ℝ (Ici 1) (lineShape β) := by
  have hn : 2 ≤ 2 := le_rfl
  have h₁ : 0 < 2-2*β := by linarith
  have h₂ : 2-2*β < 2 := by linarith
  have hm {x : ℝ} (hx : x ∈ Ici (1:ℝ)) : x^(-(1/β)) ∈ Ioc (0:ℝ) 1 := by
    have ht := mem_Ici.mp hx
    exact ⟨Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) _,
      Real.rpow_le_one_of_one_le_of_nonpos ht (by simp [hβ.le])⟩
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy w z hw hz he
  have hi := (convex_Ici (𝕜:=ℝ) (1:ℝ)) hx hy hw hz he
  have hj := (convex_Ioc (𝕜:=ℝ) (0:ℝ) 1) (hm hx) (hm hy) hw hz he
  exact ((F_bend hn h₁ h₂).2 (hm hx) (hm hy) hw hz he).trans
    (F_anti hn h₁ h₂ (hm hi) hj (inv_mix hβ (zero_lt_one.trans_le hx)
      (zero_lt_one.trans_le hy) hw hz he))

theorem shape_lift (hβ : 0 < β) (hβ' : β ≤ 1/16)
    (ha : 0 < a) (hb : a ≤ b) :
    atomAct 2 (2-2*β) a b = a^β*lineShape β (b^β/a^β) := by
  have ht := ha.trans_le hb
  rw [atom_F (by decide) (by linarith) (by linarith) ha hb,lineShape,
    show beta 2 (2-2*β) = β by unfold beta;push_cast;ring,
    ← Real.div_rpow ht.le ha.le,← Real.rpow_mul (div_pos ht ha).le,
    show β * -(1/β) = -(2*(↑(2:ℕ):ℝ)⁻¹) by push_cast;field_simp]

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}
open Height033
variable {A B P : ℝ → ℝ}

theorem perspective (hβ : 0 < β) (hβ' : β ≤ 1/16)
    (ha : 0 < a) (hc : 0 < c) (hb : a ≤ b) (hd : c ≤ d) :
    (a*lineShape β (b/a) + c*lineShape β (d/c))/2 ≤
      ((a+c)/2)*lineShape β (((b+d)/2)/((a+c)/2)) := by
  have ht : 0 < a+c := by positivity
  have hu : 0 ≤ a/(a+c) := by positivity
  have hv : 0 ≤ c/(a+c) := by positivity
  have he := (shape_mixed hβ hβ').2
    (mem_Ici.mpr ((one_le_div ha).mpr hb)) (mem_Ici.mpr ((one_le_div hc).mpr hd))
    hu hv (by field_simp)
  simp only [smul_eq_mul] at he
  rw [show a/(a+c)*(b/a) + c/(a+c)*(d/c) = ((b+d)/2)/((a+c)/2) by field_simp] at he
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (show 0 ≤ (a+c)/2 by positivity))
  field_simp

theorem atom_mean (hβ : 0 < β) (hβ' : β ≤ 1/16)
    (ha : 0 < a) (hc : 0 < c) (hb : a ≤ b) (hd : c ≤ d) :
    (atomAct 2 (2-2*β) a b + atomAct 2 (2-2*β) c d)/2 ≤
      atomAct 2 (2-2*β) (powMean β a c) (powMean β b d) := by
  rw [shape_lift hβ hβ' ha hb,shape_lift hβ hβ' hc hd,shape_lift hβ hβ'
    (mean_pos _ ha hc) (mean_mono hβ ha.le hc.le hb hd),mean_eq hβ ha.le hc.le,
    mean_eq hβ (ha.le.trans hb) (hc.le.trans hd)]
  exact perspective hβ hβ' (by positivity) (by positivity)
    (Real.rpow_le_rpow ha.le hb hβ.le) (Real.rpow_le_rpow hc.le hd hβ.le)

theorem atom_swap (β a b : ℝ) :
    atomAct 2 (2-2*β) a b = atomAct 2 (2-2*β) b a :=
  pairEnergy_even_swap (rieszKernel_neg 2 (2-2*β)) _ _

theorem energy_concave : ActResult := by
  intro β A B hβ hβ' a b
  have hp := bridge_ladder hβ (by linarith) a b
  have hn : 1 ≤ 2 := by decide
  have hα : 0 < 2-2*β := by linarith
  have hαN : 2-2*β < (↑(2:ℕ):ℝ) := by push_cast;linarith
  obtain ⟨hi,ei⟩ := tileAct_spec hn hα hαN a
  obtain ⟨hj,ej⟩ := tileAct_spec hn hα hαN b
  obtain ⟨hk,ek⟩ := tileAct_spec hn hα hαN hp
  refine ⟨hp,?_⟩
  rw [← ei,← ej,← ek,← integral_add hi hj,← integral_div]
  refine integral_mono_ae ((hi.add hj).div_const _) hk ?_
  filter_upwards [on_tile] with z hz
  simp only [tileAct,bridge]
  rcases le_total z.1 z.2 with hs|hs
  · exact atom_mean hβ hβ' (a.pos _ hz.1) (b.pos _ hz.1)
      (a.mono hz.1 hz.2 hs) (b.mono hz.1 hz.2 hs)
  rw [atom_swap β (A z.1),atom_swap β (B z.1),atom_swap β (powMean β (A z.1) (B z.1))]
  exact atom_mean hβ hβ' (a.pos _ hz.2) (b.pos _ hz.2)
    (a.mono hz.2 hz.1 hs) (b.mono hz.2 hz.1 hs)

end Height030
end
end

end Tf030Proof

import Conjectures.Tfc.Tf044.Prior45Radial
import Conjectures.Tfc.Tf039.AlphaZeroCorrelation

-- Adapted from Goldbach Proofs Tf045.WeightApprox (Apache-2.0).
section Prior45WeightApprox
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000
namespace TF45
variable {N : ℕ} {m γ c C : ℝ}

private def envelope (A : ℝ → ℝ) (j : ℕ) (r : ℝ) :=
  ⨅ t : ℝ, A t + (j:ℝ) * max (r-t) 0

private theorem lowerApprox {A : ℝ → ℝ} (h : Monotone A) (h0 : ∀ t, A 0 ≤ A t) :
    (∀ j, Continuous (envelope A j) ∧ Monotone (envelope A j) ∧ ∀ r, envelope A j r ≤ A r) ∧
      ∀ x, ContinuousAt A x → Tendsto (fun j => envelope A j x) atTop (𝓝 (A x)) := by
  have b (j : ℕ) (r : ℝ) : BddBelow (range fun t => A t+(j:ℝ)*max (r-t) 0) := by
    refine ⟨A 0,?_⟩
    rintro _ ⟨t,rfl⟩
    exact (h0 t).trans (le_add_of_nonneg_right (by positivity))
  have le (j : ℕ) (r : ℝ) : envelope A j r ≤ A r := by
    simpa [envelope] using ciInf_le (b j r) r
  constructor
  · intro j
    have d (x y : ℝ) : envelope A j x - (j:ℝ)*|x-y| ≤ envelope A j y := by
      apply le_ciInf
      intro t
      have d' : max (x-t) 0 ≤ max (y-t) 0 + |x-y| := by
        apply max_le
        · linarith [le_max_left (y-t) 0,le_abs_self (x-y)]
        · positivity
      rw [sub_le_iff_le_add]
      exact (ciInf_le (b j x) t).trans (by linarith [mul_le_mul_of_nonneg_left d' (Nat.cast_nonneg j)])
    refine ⟨?_,?_,le j⟩
    · apply Metric.continuous_iff.mpr
      intro x ε he
      refine ⟨ε/((j:ℝ)+1),by positivity,?_⟩
      intro y hy
      rw [Real.dist_eq,lt_div_iff₀ (by positivity)] at hy
      rw [Real.dist_eq,abs_lt]
      have dy := d x y
      rw [abs_sub_comm] at dy
      constructor <;> linarith [d y x,abs_nonneg (y-x)]
    · intro x y hxy
      apply le_ciInf
      intro t
      exact (ciInf_le (b j x) t).trans (by gcongr)
  · intro x hc
    apply tendsto_order.mpr
    refine ⟨?_,fun a ha => .of_forall fun j => (le j x).trans_lt ha⟩
    intro a ha
    obtain ⟨y,hy,hxy⟩ := ((hc.continuousWithinAt (s:=Iio x)).eventually (lt_mem_nhds ha) |>.and
      self_mem_nhdsWithin).exists
    have pos := sub_pos.mpr hxy
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((A y - A 0)/(x-y))] with j hj
    refine lt_of_lt_of_le hy (le_ciInf ?_)
    intro t
    rcases le_total y t with ht|ht
    · exact (h ht).trans (le_add_of_nonneg_right (by positivity))
    · have ht' := mul_le_mul_of_nonneg_left
        ((sub_le_sub_left ht x).trans (le_max_left (x-t) 0)) (Nat.cast_nonneg j : (0:ℝ) ≤ j)
      linarith [(div_le_iff₀ pos).mp hj,h0 t]

theorem approxWeight {A : ℝ → ℝ} (h : Monotone A) (h0 : ∀ t, A 0 ≤ A t)
    (hg : 0 < γ) (hc : 0<c) (hl : ∀ r : ℝ, 0 ≤ r → c*(1+r)^γ-C ≤ A r) :
    ∃ V : ℕ → ℝ → ℝ, (∀ j, Continuous (V j) ∧ StrictMono (V j) ∧ ∀ r : ℝ,
      0 ≤ r → c*(1+r)^γ-C ≤ V j r) ∧
      ∀ r : ℝ, 0 ≤ r → ContinuousAt A r →
      (∀ j, V j r ≤ A r + 1/((j:ℝ)+1)) ∧ Tendsto (fun j => V j r) atTop (𝓝 (A r)) := by
  obtain ⟨h1,h2⟩ := lowerApprox h h0
  let D := fun r : ℝ => c*(1+max r 0)^γ-C
  let S := fun r : ℝ => 1/(1+Real.exp (-r))
  have hd : Continuous D := by
    unfold D
    exact (continuous_const.mul ((continuous_const.add (continuous_id.max continuous_const)).rpow_const
      (fun _ => Or.inr hg.le))).sub continuous_const
  have hmd : Monotone D := by intro x y hxy; unfold D; gcongr
  have hms : StrictMono S := by
    intro x y hxy
    exact one_div_lt_one_div_of_lt (by positivity) (by gcongr)
  let V := fun (j : ℕ) r => max (envelope A j r) (D r) + (1/((j:ℝ)+1))*S r
  refine ⟨V,?_,?_⟩
  · intro j
    refine ⟨((h1 j).1.max hd).add (continuous_const.mul (show Continuous S by unfold S; fun_prop (disch := intro x; positivity))),?_,?_⟩
    · intro x y hxy
      exact add_lt_add_of_le_of_lt (max_le_max ((h1 j).2.1 hxy.le) (hmd hxy.le))
        (mul_lt_mul_of_pos_left (hms hxy) (by positivity))
    · intro r hr
      have e : D r = c*(1+r)^γ-C := by simp [D,hr]
      rw [← e]
      exact (le_max_right _ _).trans (le_add_of_nonneg_right (by unfold S; positivity))
  intro r hr hz
  have le : D r ≤ A r := by simpa [D,hr] using hl r hr
  refine ⟨fun j => add_le_add (max_le ((h1 j).2.2 _) le) ?_,?_⟩
  · exact mul_le_of_le_one_right (by positivity) ((div_le_iff₀ (by positivity)).mpr (by simp; positivity))
  · simpa only [max_eq_left le,zero_mul,add_zero] using
      ((h2 r hz).max (tendsto_const_nhds (x:=D r))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (S r))
end TF45
end
end Prior45WeightApprox

-- Adapted from Goldbach Proofs Tf045.WeightLp (Apache-2.0).
section Prior45WeightLp
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000
namespace TF45
variable {N : ℕ} {m γ c C : ℝ}

-- The choice of exponent is the same as in Tf014.NormWeight.
private lemma powerLp (hN : 1 ≤ N) (hg : 0 < γ) :
    ∃ t : ℝ, 1 < t ∧ MemLp (fun x : Space N => (1+‖x‖)^(-γ)) (ENNReal.ofReal t) volume := by
  let t := (N:ℝ)/γ+2
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have ht : 1 < t := by unfold t; linarith [div_pos hn hg]
  have htp := zero_lt_one.trans ht
  refine ⟨t,ht,?_⟩
  have hm : Continuous (fun x : Space N => (1+‖x‖)^(-γ)) :=
    (continuous_const.add continuous_norm).rpow_const (fun x => Or.inl (add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)).ne')
  rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr htp).ne' ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal htp.le]
  have hh : (Module.finrank ℝ (Space N) : ℝ) < γ * t := by
    rw [finrank_euclideanSpace_fin,mul_comm]
    exact (div_lt_iff₀ hg).mp (by unfold t; linarith)
  refine (integrable_one_add_norm hh).congr ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),← Real.rpow_mul (by positivity),
    neg_mul]

theorem wtEventually (hN : 1 ≤ N) (hg : 0 < γ) (hc : 0 < c)
    {V : ℕ → ℝ → ℝ}
    (hv : ∀ j, Continuous (V j) ∧ StrictMono (V j) ∧ ∀ r : ℝ, 0 ≤ r → c*(1+r)^γ-C ≤ V j r)
    (α : ℕ → ℝ) (ha : ∀ j, 0 < α j) (ht : Tendsto α atTop (𝓝 0)) :
    ∀ᶠ j in atTop, N11.Wt N (α j) (fun r => 1/(1+α j*V j r)) := by
  obtain ⟨t,ht1,hi⟩ := powerLp hN hg
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have ht' : Tendsto (fun j => α j*C) atTop (𝓝 0) := by simpa using ht.mul_const C
  have ht'' : Tendsto (fun j => t*α j) atTop (𝓝 0) := by simpa using ht.const_mul t
  filter_upwards [ht'.eventually_lt_const one_pos,ht''.eventually_lt_const hn,
    ht.eventually_lt_const (lt_min two_pos hn)] with j hC hN' ha'
  obtain ⟨hcv,hsv,hl⟩ := hv j
  have le (r : ℝ) (hr : 0 ≤ r) : α j*c*(1+r)^γ ≤ 1+α j*V j r := by
    nlinarith [mul_le_mul_of_nonneg_left (hl r hr) (ha j).le]
  have pos (r : ℝ) (hr : 0 ≤ r) : 0 < 1+α j*V j r :=
    lt_of_lt_of_le (mul_pos (mul_pos (ha j) hc) (Real.rpow_pos_of_pos (by linarith) _)) (le r hr)
  have co : Continuous (fun r => 1+α j*V j r) := continuous_const.add (continuous_const.mul hcv)
  refine ⟨hN,ha j,ha',fun r hr => one_div_pos.mpr (pos r hr),?_,?_,
    t,ht1,(lt_div_iff₀ (ha j)).mpr hN',?_⟩
  · intro x hx y _ hxy
    exact one_div_lt_one_div_of_lt (pos _ hx) (by gcongr; exact ha j; exact hsv hxy)
  · exact continuousOn_const.div co.continuousOn fun x hx => (pos x hx).ne'
  · apply hi.of_le_mul (c := 1/(α j*c))
    · exact (continuous_const.div (co.comp continuous_norm) fun x => (pos _ (norm_nonneg x)).ne').aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_of_nonneg (one_div_pos.mpr (pos _ (norm_nonneg x))).le,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),Real.rpow_neg (by positivity),
        one_div,one_div,← mul_inv]
      exact inv_anti₀ (mul_pos (mul_pos (ha j) hc)
        (Real.rpow_pos_of_pos (by positivity) _)) (le _ (norm_nonneg x))
end TF45
end
end Prior45WeightLp

-- Adapted from Goldbach Proofs Tf045.WeightGrowth (Apache-2.0).
section Prior45WeightGrowth
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000
namespace TF45
variable {N : ℕ} {m γ c C : ℝ}

open Metric
theorem radialPos [NeZero N] {f : Profile N} {F : ℝ → ℝ}
    (hf : AntitoneOn F (Ici 0)) (he : ∀ᵐ x ∂volume, f x=F ‖x‖)
    (hp : ∀ᵐ x ∂volume, 0<f x) (r : ℝ) (hr : 0≤r) : 0<F r := by
    obtain ⟨x,hx⟩ := exists_norm_eq (Space N) (by linarith : 0≤r+1)
    have hx' : r<‖x‖ := by linarith
    obtain ⟨y,⟨hy,ey⟩,py⟩ := (Measure.dense_of_ae (hp.and he)).exists_mem_open
      (U:={y : Space N | r<‖y‖}) (isOpen_lt continuous_const continuous_norm) ⟨x,hx'⟩
    exact lt_of_lt_of_le (hy.trans_eq ey) (hf hr (norm_nonneg y) (le_of_lt py))

theorem uniformGrowth [NeZero N] (hm : 1 < m) (hm' : m<2) (μ L : ℝ) (hL : 0<L) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ {f : Profile N} {F : ℝ → ℝ}, AntitoneOn F (Ici 0) →
      (∀ᵐ x ∂volume, f x=F ‖x‖) → (∫ x, |f x|^m)=1 → (∀ r, 0≤r → 0<F r) →
      ∀ r : ℝ, 0≤r → c*(1+r)^((N:ℝ)*(2-m)/m)-C ≤ μ+L*(F r)^(m-2) := by
  let b := volume.real (ball (0:Space N) 1)
  have hv : 0 < b := ENNReal.toReal_pos
    (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hm0 : 0 < m := zero_lt_one.trans hm
  let k := (2-m)/m
  let d := (N:ℝ)*(2-m)/m
  have hk : 0<k := div_pos (sub_pos.mpr hm') hm0
  have hd : 0≤d := by unfold d; exact div_nonneg (mul_nonneg (by positivity) (by linarith)) hm0.le
  have hd' : d = (N:ℝ)*k := by unfold d k; ring
  let c := L*b^k/(2:ℝ)^d
  have hc : 0<c := by unfold c; positivity
  refine ⟨c,|μ| + c*(2:ℝ)^d,hc,by positivity,?_⟩
  intro f F hf he hi hp
  have hb (r : ℝ) (hr : 0<r) : r^(N:ℝ)*b*(F r)^m ≤ 1 := by
    have vs : volume.real (ball (0:Space N) r) = r^(N:ℝ)*b := by
      rw [measureReal_def,Measure.addHaar_ball volume _ hr.le,ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity),finrank_euclideanSpace_fin,Real.rpow_natCast]
      rfl
    have hfi : Integrable (fun x => |f x|^m) volume := by
      by_contra h; exact one_ne_zero (hi.symm.trans (integral_undef h))
    rw [← vs,← smul_eq_mul,← setIntegral_const,← hi]
    refine (integral_mono_ae (integrableOn_const measure_ball_lt_top.ne) hfi.integrableOn ?_).trans
      (setIntegral_le_integral hfi (.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _))
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae he] with x hx ex
    have hx' : ‖x‖ < r := by simpa [Metric.mem_ball] using hx
    rw [ex,abs_of_pos (hp _ (norm_nonneg _))]
    exact Real.rpow_le_rpow (hp _ hr.le).le (hf (norm_nonneg _) hr.le hx'.le) hm0.le
  intro r hr
  have hp' := hp r hr
  rcases le_total r 1 with h|h
  · have h1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (by linarith : 0≤1+r) (by linarith : 1+r≤2) hd) hc.le
    linarith [neg_le_abs μ,mul_pos hL (Real.rpow_pos_of_pos hp' (m-2))]
  have hr' := one_pos.trans_le h
  have le : r^d*b^k ≤ F r^(m-2) := by
    rw [show m-2= -(m*k) by unfold k; field_simp; ring,Real.rpow_neg hp'.le,
      Real.rpow_mul hp'.le,← one_div,le_div_iff₀ (by positivity),hd',Real.rpow_mul hr]
    have key := Real.rpow_le_rpow (by positivity) (hb r hr') hk.le
    rwa [Real.one_rpow,Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hv.le] at key
  have le' : c*(1+r)^d ≤ L*(F r)^(m-2) := by
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith : 0≤1+r)
      (by linarith : 1+r≤2*r) hd) hc.le).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hr]
    unfold c
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity),mul_assoc,mul_comm (b^k)]
    exact mul_le_mul_of_nonneg_left le hL.le
  linarith [neg_le_abs μ,mul_pos hc (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) d)]
end TF45
end
end Prior45WeightGrowth

-- Adapted from Goldbach Proofs Tf045.Weight (Apache-2.0).
section Prior45Weight
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000
namespace TF45
variable {N : ℕ} {m γ c C : ℝ}

theorem weights {f : Profile N} (hN : 1≤N) (hm : 1 < m) (hm' : m<2)
    (hf : ∃ F : ℝ→ℝ, AntitoneOn F (Ici 0) ∧ ∀ᵐ x ∂volume, f x=F ‖x‖)
    (hi : (∫ x, |f x|^m)=1) (hp : ∀ᵐ x ∂volume, 0<f x) (μ L : ℝ) (hL : 0<L) :
    ∃ (V : ℕ→ℝ→ℝ) (c C : ℝ), 0<c ∧ 0<C ∧
      (∀ j, Continuous (V j) ∧ StrictMono (V j) ∧ ∀ r : ℝ, 0≤r →
        c*(1+r)^((N:ℝ)*(2-m)/m)-C ≤ V j r) ∧
      (∀ᵐ x ∂volume, (∀ j, V j ‖x‖ ≤ μ+L*(f x)^(m-2)+1/((j:ℝ)+1)) ∧
        Tendsto (fun j => V j ‖x‖) atTop (𝓝 (μ+L*(f x)^(m-2)))) ∧
      (∀ α:ℕ→ℝ,(∀ j,0<α j)→ Tendsto α atTop (𝓝 0) →
        ∀ᶠ j in atTop,N11.Wt N (α j) (fun r=>1/(1+α j*V j r))) := by
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨F,hf,he⟩ := hf
  have hF := radialPos hf he hp
  obtain ⟨c,C,hc,hC,hl'⟩ := uniformGrowth (N:=N) hm hm' μ L hL
  have hl := hl' hf he hi hF
  let A := fun t : ℝ => μ+L*(F (max t 0))^(m-2)
  have ha : Monotone A := by
    intro x y hxy
    exact add_le_add_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (hF _ (le_max_right y 0)) (hf (le_max_right x 0) (le_max_right y 0)
        (max_le_max hxy le_rfl)) (by linarith)) hL.le) _
  have h0 (r : ℝ) : A 0 ≤ A r := by
    simpa only [A,max_eq_left (le_max_right r 0),max_self] using ha (le_max_right r 0)
  have hg : 0<(N:ℝ)*(2-m)/m :=
    div_pos (mul_pos (by exact_mod_cast hN) (sub_pos.mpr hm')) (by linarith)
  obtain ⟨V,hv,ht⟩ := approxWeight ha h0 hg hc (C:=C) (fun r hr => by simpa [A,hr] using hl r hr)
  refine ⟨V,c,C,hc,hC,hv,?_,wtEventually hN hg hc hv⟩
  have hj : ∀ᵐ x : Space N ∂volume, ∀ a ∈ {t | ¬ ContinuousAt A t}, ‖x‖ ≠ a := by
    apply (ae_ball_iff ha.countable_not_continuousAt).mpr
    intro a _
    have e : ∀ᵐ x : Space N ∂volume, x ∉ Metric.sphere 0 a :=
      ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using
        Measure.addHaar_sphere (volume : Measure (Space N)) 0 a)
    simpa only [Metric.mem_sphere,dist_zero_right] using e
  filter_upwards [hj,he] with x hx ex
  have hz : ContinuousAt A ‖x‖ := by
    by_contra h
    exact hx _ h rfl
  simpa only [A,max_eq_left (norm_nonneg x),ex] using ht _ (norm_nonneg x) hz
end TF45
end
end Prior45Weight

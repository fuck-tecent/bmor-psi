import Conjectures.Tfc.Tf000.KernelIntegrability
import Conjectures.Tfc.Tf044.Prior45Radial
import Conjectures.Tfc.Tf079Part01.Galerkin
import Mathlib

-- Adapted from Goldbach Proofs Tf045.BaseRadius (Apache-2.0).
section Prior45BaseRadius
section PartRadiusScale
noncomputable section
open MeasureTheory TfcTf000 Metric Filter Set
namespace TF45Base
variable {N : ℕ} {α : ℝ}

def cost (N : ℕ) (α r : ℝ) := rieszConstant N α * r^(α-(N:ℝ))

lemma cost_pos (ha : 0<α) (han : α < (N:ℝ)) {r : ℝ} (hr : 0<r) :
    0 < cost N α r := mul_pos (rieszConstant_pos ha han) (Real.rpow_pos_of_pos hr _)

lemma large (ha : 0<α) (han : α < (N:ℝ)) (c : ℝ) {a b : ℝ} (ha' : 0<a) (hb : a<b) :
    ∀ᶠ r : ℝ in atTop, c < (cost N α (a*r)-cost N α (b*r))*
      volume.real (ball (0:Space N) r) := by
  let _ : NeZero N := ⟨by intro h; rw [h,Nat.cast_zero] at han; exact (ha.trans han).false⟩
  have hp : 0 < cost N α a - cost N α b := sub_pos.mpr
    (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg ha' hb (sub_neg.mpr han))
      (rieszConstant_pos ha han))
  have hv : 0 < volume.real (ball (0:Space N) 1) := ENNReal.toReal_pos
    (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  filter_upwards [eventually_gt_atTop (0:ℝ), (tendsto_rpow_atTop ha).eventually
    (eventually_gt_atTop (c/((cost N α a - cost N α b)*volume.real (ball (0:Space N) 1))))]
    with r hr hx
  have h := (div_lt_iff₀ (mul_pos hp hv)).mp hx
  convert h using 1
  have vs : volume.real (ball (0:Space N) r) =
      r^(N:ℝ)*volume.real (ball (0:Space N) 1) := by
    rw [measureReal_def,Measure.addHaar_ball volume _ hr.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity),finrank_euclideanSpace_fin,Real.rpow_natCast]
    rfl
  rw [vs,show r^α = r^(α-(N:ℝ))*r^(N:ℝ) by rw [← Real.rpow_add hr,sub_add_cancel]]
  unfold cost
  rw [Real.mul_rpow ha'.le hr.le,Real.mul_rpow (ha'.trans hb).le hr.le]
  ring

lemma separated {r : ℝ} (hr : 0<r) :
    cost N α (12*r)^2 = cost N α (4*r)*cost N α (36*r) := by
  unfold cost
  rw [mul_pow,sq ((12*r)^(α-(N:ℝ))),← Real.mul_rpow (by positivity) (by positivity),
    show (12*r)*(12*r) = 4*r*(36*r) by ring,Real.mul_rpow (by positivity) (by positivity)]
  ring

lemma shellVolume (hn : 1 ≤ N) {r : ℝ} (hr : 0<r) :
    volume.real (ball (0:Space N) r) ≤ volume.real
      {x : Space N | 13*r < ‖x‖ ∧ ‖x‖ < 15*r} := by
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨x,hx⟩ := exists_norm_eq (Space N) (show 0≤14*r by positivity)
  rw [← Measure.addHaar_real_ball_center volume x r]
  apply measureReal_mono
  · intro y hy
    have he := abs_le.mp (abs_norm_sub_norm_le y x)
    rw [mem_ball,dist_eq_norm] at hy
    exact ⟨by linarith [he.1],by linarith [he.2]⟩
  · exact (measure_mono (show {x : Space N | 13*r < ‖x‖ ∧ ‖x‖ < 15*r} ⊆
      ball 0 (15*r) from fun _ h => mem_ball_zero_iff.mpr h.2)).trans_lt measure_ball_lt_top |>.ne

end TF45Base
end
end PartRadiusScale

section PartRadiusKernel
noncomputable section
open MeasureTheory TfcTf000 Metric Filter Set
namespace TF45Base
variable {N : ℕ} {α : ℝ}

variable {A : Set (Space N)} {R b : ℝ}

def bump (A : Set (Space N)) := A.indicator (fun _ => (1:ℝ))

def row (α : ℝ) (A : Set (Space N)) (x : Space N) :=
  ∫ y, rieszKernel N α (x-y)*bump A y

lemma rowInt (hn : 1 ≤ N) (ha : 0<α) (han : α < (N:ℝ))
    (hm : MeasurableSet A) (hb : A ⊆ ball 0 R) (x : Space N) :
    Integrable (fun y => rieszKernel N α (x-y)*bump A y) volume := by
  apply rieszKernel_convolution_integrable_of_bounded_compact_density hn ha han
    (measurable_const.indicator hm).aestronglyMeasurable _ (M:=1)
  · filter_upwards with y
    by_cases h : y ∈ A <;> simp [indicator,h]
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
    exact fun y hy => ball_subset_closedBall (hb (mem_of_indicator_ne_zero hy))

lemma rowLo (hn : 1 ≤ N) (ha : 0<α) (han : α < (N:ℝ))
    (hm : MeasurableSet A) (hb : A ⊆ ball 0 R) (x : Space N)
    (hd : ∀ y ∈ A, ‖x-y‖ ≤ b) :
    cost N α b * volume.real A ≤ row α A x := by
  let _ : NeZero N := ⟨by omega⟩
  have hi := (integrable_indicator_iff hm).mpr
    (integrableOn_const (C:=cost N α b) (μ:=volume)
      ((measure_mono hb).trans_lt measure_ball_lt_top).ne)
  have h := integral_mono_ae hi (rowInt hn ha han hm hb x) (by
    filter_upwards [volume.ae_ne x] with y hy
    by_cases h : y ∈ A
    · simp only [indicator_of_mem h,bump,mul_one,rieszKernel,rieszKernelWithOrigin,
        ite_eq_right (sub_ne_zero.mpr hy.symm)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
        (norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)) (hd y h) (sub_nonpos.mpr han.le))
        (rieszConstant_pos ha han).le
    · simp [bump,h])
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_comm] at h
  exact h

lemma rowHi (hn : 1 ≤ N) (ha : 0<α) (han : α < (N:ℝ))
    (hm : MeasurableSet A) (hb : A ⊆ ball 0 R) (x : Space N)
    (hp : 0<b) (hd : ∀ y ∈ A, b ≤ ‖x-y‖) :
    0 ≤ row α A x ∧ row α A x ≤ cost N α b * volume.real A := by
  refine ⟨integral_nonneg fun y => mul_nonneg (rieszKernel_nonneg ha han _)
    (indicator_nonneg (fun _ _ => zero_le_one) _),?_⟩
  have hi := (integrable_indicator_iff hm).mpr
    (integrableOn_const (C:=cost N α b) (μ:=volume)
      ((measure_mono hb).trans_lt measure_ball_lt_top).ne)
  have h := integral_mono_ae (rowInt hn ha han hm hb x) hi (by
    filter_upwards with y
    by_cases h : y ∈ A
    · simp only [indicator_of_mem h,bump,mul_one,rieszKernel,rieszKernelWithOrigin,
        ite_eq_right (norm_pos_iff.mp (hp.trans_le (hd y h)))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hp
        (hd y h) (sub_nonpos.mpr han.le)) (rieszConstant_pos ha han).le
    · simp [bump,h])
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_comm] at h
  exact h
end TF45Base
end
end PartRadiusKernel

section PartRadiusTest
noncomputable section
open MeasureTheory TfcTf000 Metric Filter Set
namespace TF45Base
variable {N : ℕ} {α : ℝ}
open N11
variable {w : ℝ → ℝ} {T : Op N} {c R : ℝ} {A B : Set (Space N)}

def test (w : ℝ → ℝ) (A : Set (Space N)) (x : Space N) :=
  bump A x / Real.sqrt (w ‖x‖)

lemma getTest (hw : Wt N α w) (hm : MeasurableSet A) (hb : A ⊆ ball 0 R)
    (hrad : ∀ x y, ‖x‖=‖y‖ → (x ∈ A ↔ y ∈ A)) :
    ∃ f : H N, f.val =ᵐ[volume] test w A := by
  let _ : NeZero N := ⟨by have := hw.dim; omega⟩
  have hl : MemLp (test w A) 2 volume := by
    have im := memLp_indicator_const 2 hm.nullMeasurableSet (1/Real.sqrt (w R))
      (Or.inr ((measure_mono hb).trans_lt (measure_ball_lt_top (μ:=volume))).ne)
    refine im.mono ((measurable_const.indicator hm).div
      (C11.measurable hw).sqrt).aestronglyMeasurable ?_
    filter_upwards with x
    by_cases h : x ∈ A
    · have hR := mem_ball_zero_iff.mp (hb h)
      have hp := hw.pos R (le_trans (norm_nonneg x) hR.le)
      have hl := hw.anti.antitoneOn (show ‖x‖ ∈ Ici 0 from norm_nonneg x)
        (show R ∈ Ici 0 from (norm_nonneg x).trans hR.le) hR.le
      simp only [test,bump,indicator_of_mem h,Real.norm_eq_abs,abs_div,abs_one,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp) (Real.sqrt_le_sqrt hl)
    · simp [test,bump,h]
  refine ⟨⟨hl.toLp _,?_⟩,hl.coeFn_toLp⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space N) one_pos.le
  refine ⟨fun r => test w A (r • e),?_⟩
  filter_upwards [hl.coeFn_toLp] with x hx
  have hn : ‖‖x‖ • e‖ = ‖x‖ := by rw [norm_smul,he,norm_norm,mul_one]
  by_cases h : x ∈ A
  · simp [hx,test,bump,h,(hrad _ _ hn).mpr h,hn]
  · simp [hx,test,bump,h,mt (hrad _ _ hn).mp h,hn]

lemma evalTest (hw : Wt N α w) (ht : Acts α w T)
    {f g : H N} (hf : f.val =ᵐ[volume] test w A) (hg : g.val =ᵐ[volume] test w B) :
    let F := fun x : Space N => bump A x * (bump B x / w ‖x‖ - row α B x)
    Integrable F volume ∧ inner ℝ f ((ContinuousLinearMap.id ℝ (H N)-T) g) = ∫ x, F x := by
  intro F
  let L := ContinuousLinearMap.id ℝ (H N)-T
  have eq : (fun x => (L g).val x * f.val x) =ᵐ[volume] F := by
    have ec (x : Space N) :
        (∫ y, rieszKernel N α (x-y)*Real.sqrt (w ‖y‖)*g.val y) = row α B x := by
      apply integral_congr_ae
      filter_upwards [hg] with y hy
      rw [hy,test,mul_assoc,mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hw.pos _ (norm_nonneg y))).ne']
    filter_upwards [hf,hg,Lp.coeFn_sub g.val (T g).val,ht.act g] with x hx hy hz ha
    change (g.val - (T g).val) x * f.val x = _
    rw [hz,Pi.sub_apply,hx,hy,ha,ec]
    have hp := hw.pos _ (norm_nonneg x)
    dsimp only [F,test]
    have hp' := Real.sqrt_pos.mpr hp
    field_simp
    rw [Real.sq_sqrt hp.le]
    ring
  refine ⟨((Lp.memLp (L g).val).integrable_mul (Lp.memLp f.val)).congr eq,?_⟩
  change inner ℝ f.val (L g).val = _
  rw [L2.inner_def]
  exact integral_congr_ae eq

end TF45Base
end
end PartRadiusTest

section PartRadiusForm
noncomputable section
open MeasureTheory TfcTf000 Metric Filter Set
namespace TF45Base
variable {N : ℕ} {α : ℝ}
open N11
variable {w : ℝ → ℝ} {T : Op N} {c R : ℝ} {A B : Set (Space N)}

lemma diagonal (hw : Wt N α w) (ht : Acts α w T)
    (hc : 0<c) (hh : c ≤ w R) (hm : MeasurableSet A) (hb : A ⊆ ball 0 R)
    {f : H N} (hf : f.val =ᵐ[volume] test w A)
    {b D : ℝ} (hd : ∀ x ∈ A, ∀ y ∈ A, ‖x-y‖ ≤ b)
    (hr : 1/c < (cost N α b - D) * volume.real A) :
    inner ℝ f ((ContinuousLinearMap.id ℝ (H N)-T) f) < -(D * (volume.real A)^2) := by
  obtain ⟨hi,eq⟩ := evalTest hw ht hf hf
  let C := 1/c-cost N α b*volume.real A
  have hC := (integrable_indicator_iff hm).mpr
    (integrableOn_const (C:=C) (μ:=volume) ((measure_mono hb).trans_lt measure_ball_lt_top).ne)
  have hu := integral_mono_ae hi hC (by
    filter_upwards with x
    by_cases h : x ∈ A
    · have ht' := mem_ball_zero_iff.mp (hb h)
      have hc' := hh.trans (hw.anti.antitoneOn ((norm_nonneg x) : ‖x‖ ∈ Ici 0)
        ((norm_nonneg x).trans ht'.le : R ∈ Ici 0) ht'.le)
      simp only [bump,indicator_of_mem h,one_mul]
      exact sub_le_sub (one_div_le_one_div_of_le hc hc')
        (rowLo hw.dim hw.ap (lt_min_iff.mp hw.alt).2 hm hb x (hd x h))
    · simp [bump,h])
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul] at hu
  have hp : 0 < volume.real A := (measureReal_nonneg).lt_of_ne fun e => by
    rw [← e,mul_zero] at hr
    exact (one_div_pos.mpr hc).not_ge hr.le
  rw [eq]
  apply hu.trans_lt
  unfold C
  linarith only [mul_lt_mul_of_pos_left hr hp]

lemma cross (hw : Wt N α w) (ht : Acts α w T)
    (hm : MeasurableSet A) (hb : A ⊆ ball 0 R) (hm' : MeasurableSet B) (hb' : B ⊆ ball 0 R)
    {f g : H N} (hf : f.val =ᵐ[volume] test w A) (hg : g.val =ᵐ[volume] test w B)
    {b : ℝ} (hp : 0 < b) (hd : ∀ x ∈ A, ∀ y ∈ B, b ≤ ‖x-y‖) :
    |inner ℝ f ((ContinuousLinearMap.id ℝ (H N)-T) g)| ≤
      volume.real A * (cost N α b * volume.real B) := by
  obtain ⟨hi,eq⟩ := evalTest hw ht hf hg
  rw [eq]
  apply abs_integral_le_integral_abs.trans
  have hC := (integrable_indicator_iff hm).mpr
    (integrableOn_const (C:=cost N α b*volume.real B) (μ:=volume)
      ((measure_mono hb).trans_lt measure_ball_lt_top).ne)
  have hu := integral_mono_ae hi.abs hC (by
    filter_upwards with x
    by_cases h : x ∈ A
    · have hx : x ∉ B := by
        intro he
        have := hd x h x he
        simp [hp.not_ge] at this
      obtain ⟨lo,up⟩ := rowHi hw.dim hw.ap (lt_min_iff.mp hw.alt).2 hm' hb' x hp (hd x h)
      simpa [bump,h,hx,abs_of_nonneg lo] using up
    · simp [bump,h])
  rwa [integral_indicator hm,setIntegral_const,smul_eq_mul] at hu
end TF45Base
end
end PartRadiusForm

section PartRadiusNeg
noncomputable section
open Spectral079.Gal
namespace TF45Base

lemma obstruction {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : H →L[ℝ] H} (hs : L.toLinearMap.IsSymmetric) (hn : Negative L)
    (x y : H) (hx : inner ℝ x (L x) < 0) :
    inner ℝ x (L x) * inner ℝ y (L y) ≤ inner ℝ x (L y)^2 := by
  obtain ⟨g,_,hg⟩ := hn
  have hne : inner ℝ g (L x) ≠ 0 := fun e => hx.not_ge (hg x e)
  let a := inner ℝ g (L y) / inner ℝ g (L x)
  have eq : inner ℝ g (L (y-a • x)) = 0 := by
    rw [map_sub,map_smul,inner_sub_right,real_inner_smul_right,div_mul_cancel₀ _ hne,sub_self]
  have sy : inner ℝ y (L x) = inner ℝ x (L y) := (real_inner_comm _ _).trans (hs x y)
  have h := hg _ eq
  unfold quad at h
  rw [map_sub,map_smul,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_smul_right,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,sy] at h
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg hx.le h,
    sq_nonneg (inner ℝ x (L y) - a*inner ℝ x (L x))]

end TF45Base
end
end PartRadiusNeg

section PartRadius
noncomputable section
open MeasureTheory TfcTf000 Metric Filter Set
namespace TF45Base
variable {N : ℕ} {α : ℝ}
open N11

theorem radius (hN : 1 ≤ N) (ha : 0<α) (ham : α < min 2 (N:ℝ)) {c : ℝ} (hc : 0<c) :
    ∃ R : ℝ, 0<R ∧ ∀ (w : ℝ→ℝ) (T : Op N), Wt N α w → Acts α w T → Neg T → w R < c := by
  have han := (lt_min_iff.mp ham).2
  obtain ⟨r,hr,ha',hb'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((large ha han (1/c) (a:=2) (b:=4) (by norm_num) (by norm_num)).and
     (large ha han (1/c) (a:=30) (b:=36) (by norm_num) (by norm_num)))).exists
  refine ⟨15*r, by positivity, ?_⟩
  intro w T hw ht hn
  by_contra! hh
  let A := ball (0:Space N) r
  let B := {x : Space N | 13*r < ‖x‖ ∧ ‖x‖ < 15*r}
  have hA : MeasurableSet A := measurableSet_ball
  have hB : MeasurableSet B := (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)
  have haR : A ⊆ ball 0 (15*r) := ball_subset_ball (by linarith)
  have hbR : B ⊆ ball 0 (15*r) := fun _ hx => mem_ball_zero_iff.mpr hx.2
  obtain ⟨f,hf⟩ := getTest hw hA haR (by intros x y h; simp only [A,mem_ball_zero_iff,h])
  obtain ⟨g,hg⟩ := getTest hw hB hbR (by intros x y h; simp only [B,mem_ofPred_eq,h])
  have hfa := diagonal hw ht hc hh hA haR hf (b:=2*r) (by
    intro x hx y hy
    linarith [norm_sub_le x y,mem_ball_zero_iff.mp hx,mem_ball_zero_iff.mp hy]) ha'
  have hb'' : 1/c < (cost N α (30*r) - cost N α (36*r))*volume.real B := by
    have hp := pos_of_mul_pos_left ((one_div_pos.mpr hc).trans hb' ) measureReal_nonneg
    exact hb'.trans_le (mul_le_mul_of_nonneg_left (shellVolume hN hr) hp.le)
  have hgb := diagonal hw ht hc hh hB hbR hg (b:=30*r) (by
    intro x hx y hy
    linarith [norm_sub_le x y,hx.2,hy.2]) hb''
  have hfg := cross hw ht hA haR hB hbR hf hg (b:=12*r) (by positivity) (by
    intro x hx y hy
    linarith [mem_ball_zero_iff.mp hx,hy.1,(abs_le.mp (abs_norm_sub_norm_le x y)).1])
  have hf0 := hfa.trans_le (neg_nonpos.mpr (mul_nonneg
    (cost_pos ha han (by positivity)).le (sq_nonneg _)))
  have hneg := obstruction (LinearMap.IsSymmetric.id.sub ht.sym) hn f g hf0
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hfg 2
  rw [sq_abs,mul_pow,mul_pow,separated hr] at hsq
  have hmul := (mul_le_mul_of_nonneg_left (neg_lt_neg hgb).le
    (show 0 ≤ -(-(cost N α (4*r)*volume.real A^2)) by
      rw [neg_neg]
      exact mul_nonneg (cost_pos ha han (by positivity)).le (sq_nonneg _))).trans_lt
    (mul_lt_mul_of_pos_right (neg_lt_neg hfa) (neg_pos.mpr (hgb.trans_le
      (neg_nonpos.mpr (mul_nonneg (cost_pos ha han (by positivity)).le (sq_nonneg _))))))
  linarith only [hmul,hneg,hsq]

end TF45Base
end
end PartRadius

section PartRadiusUniform
noncomputable section
open MeasureTheory TfcTf000 Metric Filter Set
namespace TF45Base
variable {N : ℕ} {α : ℝ}
open N11

private lemma small {P : Parameters} (h : P.IsAdmissible) (hp : P.p<2) (hq : P.q ≤ 2*P.p)
    {η : ℝ} (he : 0<η) {u : ℝ→ℝ} {r : ℝ} (hu : 0<u r)
    (hs : wt P.p P.q u r < min 1 η / 4) : u r ^ P.p ≤ η := by
  have hp1 := h.p_gt_one
  have hq1 := h.q_gt_two
  have hqp := h.q_gt_p
  have ht := Real.rpow_pos_of_pos hu (P.q-2)
  have hm : 0 < min 1 η := lt_min one_pos he
  unfold wt at hs
  rw [div_lt_iff₀ (by exact add_pos (sub_pos.mpr hp) (mul_pos (sub_pos.mpr hqp) ht))] at hs
  have H : P.p*(u r)^(2*P.p-2) < (min 1 η / 4) * (1 + 2*(u r)^(P.q-2)) :=
    hs.trans_le (mul_le_mul_of_nonneg_left (add_le_add (by linarith)
      (mul_le_mul_of_nonneg_right (by linarith) ht.le)) (by positivity))
  have hh := le_mul_of_one_le_left (Real.rpow_pos_of_pos hu (2*P.p-2)).le hp1.le
  rcases le_total (u r) 1 with hsmall|hbig
  · have ht' : (u r)^(P.q-2) ≤ 1 := Real.rpow_le_one hu.le hsmall (by linarith)
    have hu' : (u r)^P.p ≤ (u r)^(2*P.p-2) :=
      Real.rpow_le_rpow_of_exponent_ge hu hsmall (by linarith)
    apply hu'.trans (hh.trans (H.le.trans _))
    nlinarith only [he,min_le_right (1:ℝ) η,mul_le_mul_of_nonneg_left ht' hm.le]
  · have ht' := Real.one_le_rpow hbig (show 0 ≤ P.q-2 by linarith)
    have hu' : (u r)^(P.q-2) ≤ (u r)^(2*P.p-2) :=
      Real.rpow_le_rpow_of_exponent_le hbig (by linarith)
    have hmin := mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) η)
      (show 0 ≤ 1+2*(u r)^(P.q-2) by positivity)
    linarith only [ht',hu',hh,H,hmin]

theorem uniformRadius (hN : 1 ≤ N) (ha : 0<α) (ham : α < min 2 (N:ℝ)) {η : ℝ} (he : 0<η) :
    ∃ R : ℝ, 1≤R ∧ ∀ (P : Parameters), P.N=N → P.alpha=α → P.IsAdmissible →
      P.p<2 → P.q≤2*P.p → ∀ (u v : ℝ→ℝ) (T : Op P.N), Slide015.Full P u v →
      Wt P.N P.alpha (wt P.p P.q u) → Acts P.alpha (wt P.p P.q u) T → Neg T →
      ∀ x : Space P.N, R≤‖x‖ → u ‖x‖^P.p ≤ η := by
  obtain ⟨R,hR,h⟩ := radius hN ha ham (c:=min 1 η / 4) (by positivity)
  refine ⟨max 1 R,le_max_left _ _,?_⟩
  intro P hN' ha' had hp hq u v T hf hw ht hn x hx
  subst N α
  apply small had hp hq he (hf.pos _ (norm_nonneg x))
  exact (hw.anti.antitoneOn (show R ∈ Ici 0 from hR.le) (norm_nonneg x)
    ((le_max_right _ _).trans hx)).trans_lt (h _ T hw ht hn)

end TF45Base
end
end PartRadiusUniform
end Prior45BaseRadius

-- Adapted from Goldbach Proofs Tf045.BaseIndex (Apache-2.0).
section Prior45BaseIndex
section PartIndexBase
namespace TF45Base
noncomputable section
open Filter Topology N11
open Spectral079.Gal hiding H
variable {N : ℕ} {T : Op N} {U : ℕ → Op N}


lemma indexSym {A : Op N} (hs : A.toLinearMap.IsSymmetric) :
    (IdH N-A).toLinearMap.IsSymmetric := by
  have h : (IdH N).toLinearMap.IsSymmetric := fun _ _ => rfl
  exact h.sub hs

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma projected (T : (E →L[ℝ] E)) (hs : T.toLinearMap.IsSymmetric)
    (x g : E) (b : ℝ) :
    quad T (x-b • g) = quad T x-2*b*inner ℝ g (T x)+b^2*quad T g := by
  unfold quad
  rw [map_sub,map_smul,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_smul_right,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,symmetric hs x g]
  ring

lemma negHyper {L : (E →L[ℝ] E)} (hs : L.toLinearMap.IsSymmetric)
    {g : E} (hg : quad L g<0)
    {f : E →ₗ[ℝ] ℝ} (hf : ∀ x, f x=0 → 0≤quad L x) :
    ∀ x, inner ℝ g (L x)=0 → 0≤quad L x := by
  have hfg : f g ≠ 0 := fun h => hg.not_ge (hf g h)
  intro x hx
  let b := f x/f g
  have h := hf (x-b • g) (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hfg,sub_self])
  rw [projected L hs,hx,mul_zero,sub_zero] at h
  exact le_trans h (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hg.le))

lemma indexAdjust {L : (E →L[ℝ] E)} (hs : L.toLinearMap.IsSymmetric)
    {g : E} (hg : quad L g<0)
    (hr : ∀ x, inner ℝ g (L x)=0 → 0≤quad L x) (x : E) :
    0 ≤ quad L x - (inner ℝ g (L x))^2 / quad L g := by
  let b := inner ℝ g (L x)/quad L g
  have h := hr (x-b • g) (by
    rw [map_sub,map_smul,inner_sub_right,real_inner_smul_right]
    change inner ℝ g (L x) - b*quad L g=0
    unfold b;rw [div_mul_cancel₀ _ hg.ne,sub_self])
  rw [projected L hs] at h
  apply h.trans
  apply le_of_eq
  unfold b
  have hn := hg.ne
  field_simp
  ring

lemma indexForm (g : E) (L : (E →L[ℝ] E)) :
    ∃ f : E →ₗ[ℝ] ℝ, ∀ x, f x=inner ℝ g (L x) :=
  ⟨{ toFun := fun x => inner ℝ g (L x)
     map_add' := fun x y => by rw [map_add,inner_add_right]
     map_smul' := fun b x => by simp only [map_smul,real_inner_smul_right,RingHom.id_apply,smul_eq_mul] },
   fun _ => rfl⟩

theorem negClosedAux {T : E →L[ℝ] E} {U : ℕ → E →L[ℝ] E} (hs : ∀ᶠ j in atTop, (U j).toLinearMap.IsSymmetric)
    (h : Tendsto U atTop (𝓝 T)) (hn : ∀ᶠ j in atTop, Negative (ContinuousLinearMap.id ℝ E-U j))
    (he : ∃ g, quad (ContinuousLinearMap.id ℝ E-T) g < 0) : Negative (ContinuousLinearMap.id ℝ E-T) := by
  obtain ⟨g,hg⟩ := he
  refine ⟨g,hg,?_⟩
  intro x hx
  have hsym (j) (hj : (U j).toLinearMap.IsSymmetric) :
      (ContinuousLinearMap.id ℝ E-U j).toLinearMap.IsSymmetric := by
    have h0 : (ContinuousLinearMap.id ℝ E).toLinearMap.IsSymmetric := fun _ _ => rfl
    exact h0.sub hj
  have hl := h.const_sub (ContinuousLinearMap.id ℝ E)
  have happ (z : E) : Continuous (fun A : E →L[ℝ] E => A z) :=
    continuous_id.clm_apply continuous_const
  have hq (z : E) : Tendsto (fun j => quad (ContinuousLinearMap.id ℝ E-U j) z) atTop
      (𝓝 (quad (ContinuousLinearMap.id ℝ E-T) z)) := tendsto_const_nhds.inner (𝕜:=ℝ) (((happ z).tendsto _).comp hl)
  have hb : Tendsto (fun j => inner ℝ g ((ContinuousLinearMap.id ℝ E-U j) x)) atTop
      (𝓝 (inner ℝ g ((ContinuousLinearMap.id ℝ E-T) x))) :=
    tendsto_const_nhds.inner (𝕜:=ℝ) (((happ x).tendsto _).comp hl)
  have hh := (hq x).sub ((hb.pow 2).div (hq g) hg.ne)
  change inner ℝ g ((ContinuousLinearMap.id ℝ E-T) x) = 0 at hx
  rw [hx,zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero] at hh
  apply ge_of_tendsto hh
  filter_upwards [hs,hn,(hq g).eventually (gt_mem_nhds hg)] with j hj hnj hgj
  obtain ⟨y,_,hy⟩ := hnj
  obtain ⟨f,hf⟩ := indexForm y (ContinuousLinearMap.id ℝ E-U j)
  exact indexAdjust (hsym j hj) hgj (negHyper (hsym j hj) hgj (f:=f)
    (fun z hz => hy z ((hf z).symm.trans hz))) x

theorem negClosed (hs : ∀ᶠ j in atTop, (U j).toLinearMap.IsSymmetric)
    (h : Tendsto U atTop (𝓝 T)) (hn : ∀ᶠ j in atTop, N11.Neg (U j))
    (he : ∃ g, quad (IdH N-T) g < 0) : N11.Neg T := by
  exact negClosedAux hs h hn he

end
end TF45Base
end PartIndexBase

section PartIndex
namespace TF45Base
noncomputable section
open Filter Topology N11
open Spectral079.Gal hiding H
variable {N : ℕ} {T : Op N} {U : ℕ → Op N}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma indexGap {A : E →L[ℝ] E} (hc : IsCompactOperator A)
    (he : ¬∃x:E,A x=x ∧ x≠0) :
    ∃ c : ℝ, 0<c ∧ ∀ x:E,c*‖x‖ ≤ ‖(ContinuousLinearMap.id ℝ E - A) x‖ := by
  have hn : ¬ Module.End.HasEigenvalue A.toLinearMap (1:ℝ) := by
    intro h
    obtain ⟨x,hx,hne⟩ := h.exists_hasEigenvector
    exact he ⟨x,by simpa using Module.End.mem_eigenspace_iff.mp hx,hne⟩
  have h := IsCompactOperator.antilipschitz_of_not_hasEigenvalue (T:=A) hc one_ne_zero hn
  rw [antilipschitzWith_iff_exists_mul_le_norm] at h
  obtain ⟨c,hc',hh⟩ := h
  refine ⟨c,hc',fun x => ?_⟩
  rw [sub_apply,norm_sub_rev]
  simpa only [one_smul,sub_apply,one_apply_eq_self,ContinuousLinearMap.id_apply] using hh x

lemma indexUpper {L : E →L[ℝ] E} (hs : L.toLinearMap.IsSymmetric)
    {g : E} (hg : quad L g<0) (x : E) :
    quad L x - (inner ℝ g (L x))^2 / quad L g ≤
      (‖L‖+‖L g‖^2/(-quad L g))*‖x‖^2 := by
  have hu : |inner ℝ g (L x)| ≤ ‖L g‖*‖x‖ := by
    rw [←hs.apply_clm,←Real.norm_eq_abs]
    exact norm_inner_le_norm _ _
  have hb := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs,mul_pow] at hb
  rw [add_mul,div_mul_eq_mul_div,div_neg,←sub_eq_add_neg]
  exact sub_le_sub (upper L x) (div_le_div_of_nonpos_of_le hg.le hb)

set_option maxHeartbeats 500000 in
lemma indexCoercive {L : E →L[ℝ] E} (hs : L.toLinearMap.IsSymmetric)
    {g : E} (hg : quad L g<0)
    (hr : ∀ x, inner ℝ g (L x)=0 → 0≤quad L x)
    {c : ℝ} (hc : 0<c) (hL : ∀ x:E,c*‖x‖ ≤ ‖L x‖) :
    ∃ η : ℝ, 0<η ∧ ∀ x,inner ℝ g (L x)=0 → η*‖x‖^2 ≤ quad L x := by
  let d := ‖L‖+‖L g‖^2/(-quad L g)
  have hd : 0<d+1 := by have := neg_pos.mpr hg; unfold d;positivity
  let b := (d+1)⁻¹
  have hb : 0<b := inv_pos.mpr hd
  refine ⟨b*c^2,by positivity,fun x hx => ?_⟩
  have h := indexAdjust hs hg hr (x-b • L x)
  rw [projected L hs,map_sub,map_smul,inner_sub_right,real_inner_smul_right,hx,zero_sub,neg_sq,
    real_inner_self_eq_norm_sq,mul_pow] at h
  have h1 : b*‖L x‖^2 ≤ quad L x := by
    have hu := mul_le_mul_of_nonneg_left (indexUpper hs hg (L x)) (sq_nonneg b)
    change b^2*_ ≤ b^2*(d*‖L x‖^2) at hu
    have hh : b*(d+1)=1 := inv_mul_cancel₀ hd.ne'
    linear_combination h + hu + b*‖L x‖^2 * hh + mul_nonneg (sq_nonneg b) (sq_nonneg ‖L x‖)
  rw [mul_assoc,←mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hL x) 2) hb.le).trans h1

lemma indexOpenAux {A : E →L[ℝ] E} (hs : A.toLinearMap.IsSymmetric)
    (hc : IsCompactOperator A) (hn : Negative (ContinuousLinearMap.id ℝ E-A))
    (he : ¬∃x:E,A x=x ∧ x≠0) :
    ∀ᶠ B in 𝓝 A, B.toLinearMap.IsSymmetric → Negative (ContinuousLinearMap.id ℝ E-B) := by
  let I := ContinuousLinearMap.id ℝ E
  obtain ⟨g,hg,hr⟩ := hn
  obtain ⟨c,hc0,hc1⟩ := indexGap hc he
  have hi : I.toLinearMap.IsSymmetric := fun _ _ => rfl
  obtain ⟨η,hη,hη1⟩ := indexCoercive (L:=I-A) (hi.sub hs) hg hr hc0 hc1
  obtain ⟨f,hf⟩ := indexForm g (I-A)
  have hq : Continuous (fun B : E →L[ℝ] E => quad (I-B) g) :=
    continuous_const.inner ((continuous_const.sub continuous_id).clm_apply continuous_const)
  filter_upwards [(hq.tendsto A).eventually (gt_mem_nhds hg), Metric.ball_mem_nhds A hη] with B hB hlt
  intro hsym
  refine ⟨g,hB,negHyper (L:=I-B) (hi.sub hsym) hB (f:=f) ?_⟩
  intro x hx
  have h1 := hη1 x ((hf x).symm.trans hx)
  have h2 := upper (B-A) x
  have hb : ‖B-A‖ < η := by rwa [Metric.mem_ball,dist_eq_norm] at hlt
  have h3 := h2.trans ((mul_le_mul_of_nonneg_right hb.le (sq_nonneg _)).trans h1)
  change 0≤quad (I-B) x
  simp only [quad,sub_apply,inner_sub_right] at h3 ⊢
  linarith

theorem negOpen (hs : T.toLinearMap.IsSymmetric) (hc : IsCompactOperator T)
    (hn : N11.Neg T) (he : ¬∃f:H N,T f=f ∧ f≠0) :
    ∀ᶠ A in 𝓝 T, A.toLinearMap.IsSymmetric → N11.Neg A :=
  indexOpenAux hs hc hn he

end
end TF45Base
end PartIndex

section PartNormCompact
open Filter Topology ContinuousLinearMap
namespace TF45Base

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem leftNorm {L : E →L[ℝ] E} (hc : IsCompactOperator L)
    (F : ℕ → E →L[ℝ] E) (C : ℝ) (hb : ∀ n, ‖F n‖ ≤ C)
    (hl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 0)) :
    Tendsto (fun n => ‖(F n).comp L‖) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => .of_forall fun _ => ha.trans_le (norm_nonneg _),?_⟩
  intro ε he
  by_contra h
  rw [not_eventually] at h
  obtain ⟨k,hk,hbad⟩ := extraction_of_frequently_atTop h
  have hex (n) : ∃ x : E, ‖x‖ = 1 ∧ ε/2 < ‖F (k n) (L x)‖ := by
    by_contra! hx
    exact hbad n ((opNorm_le_of_unit_norm (f:=(F (k n)).comp L)
      (show 0≤ε/2 by positivity) hx).trans_lt (by linarith))
  choose x hx hx' using hex
  obtain ⟨S,hS,hsub⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f:=L.toLinearMap) hc 1
  obtain ⟨z,_,j,hj,ht⟩ := hS.tendsto_subseq (x:=fun i => L (x i))
    (fun i => hsub ⟨x i,by simp [hx],rfl⟩)
  have hf := ((hl z).comp (hk.tendsto_atTop.comp hj.tendsto_atTop)).norm
  have hg := (tendsto_iff_norm_sub_tendsto_zero.mp ht).const_mul C
  have hle := ge_of_tendsto' (hg.add hf) (b:=ε/2) (fun n =>
    (hx' (j n)).le.trans ((norm_le_norm_sub_add _ (F (k (j n)) z)).trans
      (add_le_add_left (by
        rw [← map_sub]
        exact ((F _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))) _)))
  simp only [mul_zero,norm_zero,zero_add] at hle
  linarith

theorem sandwich {L : E →L[ℝ] E} (hc : IsCompactOperator L) (hs : adjoint L = L)
    (F : ℕ → E →L[ℝ] E) (G : E →L[ℝ] E) (C : ℝ)
    (hb : ∀ n, ‖F n‖ ≤ C) (hf : ∀ n, adjoint (F n) = F n) (hg : adjoint G = G)
    (hl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (G x))) :
    Tendsto (fun n => (F n).comp (L.comp (F n))) atTop (𝓝 (G.comp (L.comp G))) := by
  have ht := leftNorm hc (fun n => F n-G) (C+‖G‖)
    (fun n => (norm_sub_le _ _).trans (add_le_add_left (hb n) _))
    (fun x => by simpa using (hl x).sub_const (G x))
  have hm : Tendsto (fun n => ‖(F n-G).comp L‖ * C + ‖G‖ * ‖(F n-G).comp L‖) atTop (𝓝 0) :=
    by simpa only [mul_zero,zero_mul,add_zero] using (ht.mul_const C).add (ht.const_mul ‖G‖)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hm
  apply (norm_sub_le_norm_sub_add_norm_sub _ (G.comp (L.comp (F n))) _).trans
  rw [← sub_comp,← comp_sub,← comp_sub]
  have e : ‖L.comp (F n-G)‖ = ‖(F n-G).comp L‖ := by
    rw [← adjoint.norm_map,adjoint_comp,map_sub,hf,hg,hs]
  apply add_le_add
  · rw [← comp_assoc]
    exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))
  · exact (opNorm_comp_le _ _).trans_eq (by rw [e])
end TF45Base
end PartNormCompact

section PartNormWeight
noncomputable section
open TfcTf000 MeasureTheory Filter Topology Set N11
namespace TF45Base
variable {N : ℕ} {α γ C : ℝ}

theorem powerWt (hn : 1≤N) (ha : 0<α) (ham : α < min 2 (N:ℝ)) (hg : α<γ) :
    Wt N α (fun r => (1+r)^(-γ)) := by
  have han := (lt_min_iff.mp ham).2
  have hg' := ha.trans hg
  refine ⟨hn,ha,ham,?_,?_,?_,?_⟩
  · intro r hr
    exact Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg one_pos hr) _
  · intro x hx y _ hxy
    exact Real.rpow_lt_rpow_of_neg (add_pos_of_pos_of_nonneg one_pos hx)
      (by linarith) (neg_neg_of_pos hg')
  · exact (continuousOn_const.add continuousOn_id).rpow_const fun x hx =>
      Or.inl (add_pos_of_pos_of_nonneg one_pos hx).ne'
  have hp : (0:ℝ) < N := ha.trans han
  obtain ⟨t,ht,ht'⟩ := exists_between (show max 1 ((N:ℝ)/γ) < N/α from
    max_lt (by rw [lt_div_iff₀ ha]; linarith) (div_lt_div_of_pos_left hp ha hg))
  obtain ⟨ht1,ht2⟩ := max_lt_iff.mp ht
  have htp : 0<t := by linarith
  refine ⟨t,ht1,ht',?_⟩
  have hm : Continuous (fun x : Space N => (1+‖x‖)^(-γ)) :=
    (continuous_const.add continuous_norm).rpow_const (fun x => Or.inl (add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)).ne')
  rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr htp).ne' ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal htp.le]
  have hh : (Module.finrank ℝ (Space N) : ℝ) < γ * t := by
    rw [finrank_euclideanSpace_fin,mul_comm]
    exact (div_lt_iff₀ hg').mp ht2
  refine (integrable_one_add_norm hh).congr ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),← Real.rpow_mul (by positivity),
    neg_mul]

end TF45Base
end
end PartNormWeight

section PartNormFactor
noncomputable section
open TfcTf000 MeasureTheory Filter Topology Set N11
namespace TF45Base
variable {N : ℕ} {α γ C : ℝ}

open ContinuousLinearMap

def ratio (γ : ℝ) (w : ℝ → ℝ) (x : Space N) :=
  Real.sqrt (w ‖x‖) / Real.sqrt ((1+‖x‖)^(-γ))

set_option maxHeartbeats 600000 in
lemma factor {L : Op N} (hL : Acts α (fun r => (1+r)^(-γ)) L)
    (hc : 0<C) (w : ℝ→ℝ) (hm : Measurable (fun x:Space N => w ‖x‖))
    (hb : ∀ᵐ x:Space N ∂volume,0≤w ‖x‖ ∧ w ‖x‖≤C*(1+‖x‖)^(-γ)) :
    ∃ M : Op N, adjoint M = M ∧ ‖M‖ ≤ Real.sqrt C ∧
      (∀ f : H N,∀ᵐ x ∂volume, (M f).val x=ratio γ w x*f.val x) ∧
      (∀ᵐ x : Space N ∂volume, ‖ratio γ w x‖ ≤ Real.sqrt C) ∧
      Acts α w (M.comp (L.comp M)) := by
  have hp (x : Space N) : 0 < (1+‖x‖)^(-γ) := by positivity
  have hr : Measurable (ratio (N:=N) γ w) :=
    hm.sqrt.div (((measurable_const.add measurable_norm).pow_const _).sqrt)
  have hr' : ∀ᵐ x : Space N ∂volume, ‖ratio γ w x‖ ≤ Real.sqrt C := by
    filter_upwards [hb] with x hx
    unfold ratio
    rw [Real.norm_of_nonneg (by positivity),div_le_iff₀ (Real.sqrt_pos.mpr (hp x)),
      ← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt hx.2
  obtain ⟨M,hs,hM⟩ := Spectral079.mul_radial hr.aestronglyMeasurable hr'
    ⟨fun r => Real.sqrt (w r) / Real.sqrt ((1+r)^(-γ)),.of_forall fun _ => rfl⟩
  have had : adjoint M = M := isSelfAdjoint_iff_isSymmetric.mpr hs
  refine ⟨M,had,?_,hM,hr',?_,(hL.cp.comp_clm M).clm_comp M,?_⟩
  · apply M.opNorm_le_bound (Real.sqrt_nonneg C)
    intro f
    apply Lp.norm_le_mul_norm_of_ae_le_mul (f:=(M f).val) (g:=f.val)
    filter_upwards [hM f,hr'] with x hx hu
    rw [hx,norm_mul]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  · apply isSelfAdjoint_iff_isSymmetric.mp
    have hl : adjoint L = L := isSelfAdjoint_iff_isSymmetric.mpr hL.sym
    change adjoint (M.comp (L.comp M)) = M.comp (L.comp M)
    rw [adjoint_comp,adjoint_comp,had,hl,comp_assoc]
  · intro f
    have e (x : Space N) :
        ratio γ w x * Real.sqrt ((1+‖x‖)^(-γ)) = Real.sqrt (w ‖x‖) :=
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hp x)).ne'
    filter_upwards [hM (L (M f)),hL.act (M f)] with x hx hy
    rw [comp_apply,comp_apply,hx,hy,← mul_assoc,e]
    congr 1
    apply integral_congr_ae
    filter_upwards [hM f] with y hy
    rw [hy,← e y]
    ring

lemma acts_unique {w : ℝ→ℝ} {T U : Op N} (ht : Acts α w T) (hu : Acts α w U) :
    T = U := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [ht.act f,hu.act f] with x hx hy using hx.trans hy.symm
end TF45Base
end
end PartNormFactor

section PartNormStrong
noncomputable section
open TfcTf000 MeasureTheory Filter Topology Set N11
namespace TF45Base
variable {N : ℕ} {α γ C : ℝ}

theorem multStrong (M : ℕ→Op N) (P : Op N)
    (a : ℕ→Space N→ℝ) (b : Space N→ℝ)
    (hm : ∀ n,∀ f : H N,∀ᵐ x ∂volume,(M n f).val x=a n x*f.val x)
    (hp : ∀ f : H N,∀ᵐ x ∂volume,(P f).val x=b x*f.val x)
    (hb : ∀ n,∀ᵐ x ∂volume, ‖a n x‖ ≤ C)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => a n x) atTop (𝓝 (b x))) (f : H N) :
    Tendsto (fun n => M n f) atTop (𝓝 (P f)) := by
  let F := fun n => (M n f).val - (P f).val
  have hF (n) : ∀ᵐ x ∂volume, F n x = (a n x - b x)*f.val x := by
    filter_upwards [Lp.coeFn_sub (M n f).val (P f).val, hm n f, hp f] with x hx hy hz
    simpa only [F,Pi.sub_apply,sub_mul,hy,hz] using hx
  have hbb : ∀ᵐ x ∂volume, ‖b x‖ ≤ C := by
    filter_upwards [ae_all_iff.mpr hb,hl] with x hx hy
    exact le_of_tendsto' hy.norm hx
  have h : Tendsto (fun n => ∫ x, (F n x)^2) atTop (𝓝 (∫ _x : Space N, (0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun x => (C+C)^2 * (f.val x)^2)
    · exact fun n => (Lp.aestronglyMeasurable (F n)).pow 2
    · exact ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f.val)).mp
        (Lp.memLp f.val)).const_mul _
    · intro n
      filter_upwards [hF n,hb n,hbb] with x hx hy hz
      rw [hx,Real.norm_of_nonneg (sq_nonneg _),mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((norm_sub_le _ _).trans (add_le_add hy hz)) _
    · filter_upwards [ae_all_iff.mpr hF,hl] with x hx hy
      simp only [hx]
      simpa using (((hy.sub_const (b x)).mul_const (f.val x)).pow 2)
  simp only [integral_zero,← Spectral079.norm_sq_integral] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  change Tendsto (fun n => ‖F n‖) atTop (𝓝 0)
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h.sqrt
end TF45Base
end
end PartNormStrong

section PartNorm
noncomputable section
open TfcTf000 MeasureTheory Filter Topology Set N11
namespace TF45Base
variable {N : ℕ} {α γ C : ℝ}

set_option maxHeartbeats 600000 in
theorem normLimit (hn : 1≤N) (ha : 0<α) (ham : α < min 2 (N:ℝ))
    (hg : α<γ) (hc : 0<C) (w : ℕ→ℝ→ℝ) (v : ℝ→ℝ) (T : ℕ→Op N)
    (ht : ∀ n, Acts α (w n) (T n)) (hm : ∀ n,Measurable (fun x:Space N => w n ‖x‖))
    (hm' : Measurable (fun x:Space N => v ‖x‖))
    (hb : ∀ n,∀ᵐ x:Space N ∂volume,0≤w n ‖x‖ ∧ w n ‖x‖≤C*(1+‖x‖)^(-γ))
    (hl : ∀ᵐ x:Space N ∂volume,Tendsto (fun n=> w n ‖x‖) atTop (𝓝 (v ‖x‖))) :
    ∃ U : Op N, Acts α v U ∧ Tendsto T atTop (𝓝 U) := by
  obtain ⟨L,hL,_⟩ := C11.construct (powerWt hn ha ham hg)
  have hb' : ∀ᵐ x:Space N ∂volume,0≤v ‖x‖ ∧ v ‖x‖≤C*(1+‖x‖)^(-γ) := by
    filter_upwards [hl,ae_all_iff.mpr hb] with x hx hy
    exact ⟨ge_of_tendsto' hx (fun n => (hy n).1),le_of_tendsto' hx (fun n => (hy n).2)⟩
  obtain ⟨P,hP,_,hp,_,hu⟩ := factor hL hc v hm' hb'
  choose M hs hM he hbound ht' using fun n => factor hL hc (w n) (hm n) (hb n)
  refine ⟨_,hu,?_⟩
  have hlim : ∀ᵐ x : Space N ∂volume,
      Tendsto (fun n => ratio γ (w n) x) atTop (𝓝 (ratio γ v x)) := by
    filter_upwards [hl] with x hx
    exact hx.sqrt.div_const _
  have H := sandwich hL.cp (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hL.sym)
    M P _ hM hs hP (multStrong _ _ _ _ he hp hbound hlim)
  exact H.congr' (.of_forall fun n => acts_unique (ht' n) (ht n))

end TF45Base
end
end PartNorm
end Prior45BaseIndex

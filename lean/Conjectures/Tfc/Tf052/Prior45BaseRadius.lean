import Conjectures.Tfc.Tf000.KernelIntegrability
import Conjectures.Tfc.Tf052.Prior45Radial
import Conjectures.Tfc.Tf079Part01.Galerkin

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

import Conjectures.Tfc.Tf074.Tf072KernelGeometry
import Mathlib
/- Adapted from the archived TF075 package, Git revision 884101853b057dca7e8bc5fad8cdc1dce5cba2fe. Local module paths changed. -/

/- Adapted from Tf072 by kamyururi (b85dd8cba), Apache-2.0, with local module paths. -/
namespace TF075Prior

-- Conjectures.Tfc.Tf072.NearRows
section
/- Uniform slope control and estimates on the first interval after contact. -/

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def edgeK (s : ℝ) := 2*s^2/(s^2-1)-K 1 s
def edgeErr (t T s : ℝ) :=
  (K t s-K 1 s) + (T-1)*K 1 s + 2*(Ioc 1 t).indicator (K 1) s

lemma edge_nonneg {s : ℝ} (hs : 1 < s) : 0 ≤ edgeK s := by
  have hp := zero_lt_one.trans hs
  have hh := (log_ratio_bound zero_le_one hs).2
  simp only [one_pow,mul_one] at hh
  rw [edgeK,sub_nonneg,K,div_one,abs_of_pos (sub_pos.mpr hs)]
  exact (mul_le_mul_of_nonneg_left hh hp.le).trans_eq (by ring)

lemma K1_lower {s : ℝ} (hs : 1 < s) : 2 ≤ K 1 s := by
  have hp := zero_lt_one.trans hs
  have hh := (log_ratio_bound zero_le_one hs).1
  rw [K,div_one,abs_of_pos (sub_pos.mpr hs)]
  exact le_trans (by field_simp; exact le_rfl) (mul_le_mul_of_nonneg_left hh hp.le)

lemma edge_linear {s : ℝ} (hs : 1 < s) : edgeK s * (s-1) ≤ s := by
  have hp := zero_lt_one.trans hs
  have hsq : 0 < s^2-1 := by nlinarith
  have he : 2*s^2/(s^2-1)*(s-1)=2*s^2/(s+1) := by field_simp; ring
  rw [edgeK,sub_mul,he]
  have hb := mul_le_mul_of_nonneg_right (K1_lower hs) (sub_pos.mpr hs).le
  apply le_trans (sub_le_sub_left hb _)
  field_simp
  nlinarith

lemma edge_log {t s : ℝ} (ht : 1 < t) (hs : t < s) :
    (s-t)*(t*K t s-K 1 s) ≤ 2*(t-1)*s^2/(s+1) := by
  have hp := zero_lt_one.trans ht
  have hs' := hp.trans hs
  have h₁ := sub_pos.mpr (ht.trans hs)
  have h₂ := sub_pos.mpr hs
  have h₃ : 0 < (s+t)/(s-t) := by positivity
  have h₄ : 0 < (s+1)/(s-1) := by positivity
  have he : t*K t s-K 1 s =
      s*Real.log (((s+t)/(s-t))/((s+1)/(s-1))) := by
    rw [Real.log_div h₃.ne' h₄.ne',K,K,abs_of_pos h₁,abs_of_pos h₂]
    field_simp
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos h₃ h₄)) hs'.le) h₂.le)
  exact le_of_eq (by field_simp; ring)

lemma edge_far {t s T : ℝ} (ht : 1 < t) (ht' : t ≤ T) (hs : t < s) :
    0 ≤ edgeErr t T s ∧
    ((K t s-K 1 s)/(t-1)-edgeK s/t)*(s-1) ≤ edgeErr t T s := by
  have hp := zero_lt_one.trans ht
  have hs' := hp.trans hs
  have h₁ := sub_pos.mpr (ht.trans hs)
  have h₂ := sub_pos.mpr ht
  have hsq : 0 < s^2-1 := by nlinarith
  have hm : s ∉ Ioc 1 t := fun h => not_le.mpr hs h.2
  have hK := K_nonneg072 zero_lt_one hs'.le
  rw [edgeErr,indicator_of_notMem hm,mul_zero,add_zero]
  refine ⟨add_nonneg (sub_nonneg.mpr (K_peak_right ht hs))
    (mul_nonneg (h₂.le.trans (sub_le_sub_right ht' _)) hK),?_⟩
  have H := edge_log ht hs
  have he : ((K t s-K 1 s)/(t-1)-edgeK s/t)*(s-1) =
      ((s-t)*(t*K t s-K 1 s) - 2*(t-1)*s^2/(s+1))/(t*(t-1)) +
        (K t s-K 1 s)+(t-1)/t*K 1 s := by
    unfold edgeK
    field_simp
    ring
  rw [he]
  apply add_le_add
  · exact add_le_of_nonpos_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr H) (by positivity))
  · exact mul_le_mul_of_nonneg_right
      ((div_le_self h₂.le ht.le).trans (sub_le_sub_right ht' _)) hK

lemma edge_point {t T s C f : ℝ} (ht : 1 < t) (ht' : t ≤ T) (hs : 1 < s)
    (hf : 0 ≤ f) (hb : f ≤ C*(s-1)) (hc : 0 ≤ C) :
    |K t s-K 1 s| * f/(t-1) ≤ edgeK s/t*f + C*edgeErr t T s := by
  have hp := zero_lt_one.trans ht
  have hs' := zero_lt_one.trans hs
  have hd := sub_pos.mpr ht
  rcases le_or_gt s t with h|h
  · have h₁ := K_nonneg072 zero_lt_one hs'.le
    have h₂ := K_nonneg072 hp hs'.le
    have he : K t s + K 1 s ≤ edgeErr t T s := by
      rw [edgeErr,indicator_of_mem (show s ∈ Ioc 1 t from ⟨hs,h⟩)]
      linarith [mul_nonneg (sub_nonneg.mpr (ht.le.trans ht')) h₁]
    have hab : |K t s-K 1 s| ≤ K t s + K 1 s := abs_sub_le_iff.mpr (by constructor <;> linarith)
    have hfb : f/(t-1) ≤ C := (div_le_iff₀ hd).mpr
      (hb.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right h _) hc))
    rw [mul_div_assoc]
    apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (div_nonneg (edge_nonneg hs) hp.le) hf))
    rw [mul_comm C]
    exact mul_le_mul (hab.trans he) hfb (div_nonneg hf hd.le) ((abs_nonneg _).trans (hab.trans he))
  · obtain ⟨hn,he⟩ := edge_far ht ht' h
    rw [abs_of_nonneg (sub_nonneg.mpr (K_peak_right ht h)),mul_div_right_comm,
      ← sub_le_iff_le_add',← sub_mul]
    rcases le_total ((K t s-K 1 s)/(t-1)-edgeK s/t) 0 with hl|hl
    · exact (mul_nonpos_of_nonpos_of_nonneg hl hf).trans (mul_nonneg hc hn)
    · exact (mul_le_mul_of_nonneg_left hb hl).trans
        (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left he hc)

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

lemma edgeK_primitive {s : ℝ} (hs : 1 < s) :
    HasDerivAt (fun r => ballSlope r 1) (edgeK s) s := by
  have hp := zero_lt_one.trans hs
  have hm := sub_pos.mpr hs
  have hsq : 0 < s^2-1 := by nlinarith
  have h₁ := ((hasDerivAt_id' s).add_const 1).log (by positivity)
  have h₂ := ((hasDerivAt_id' s).sub_const 1).log hm.ne'
  have hc := ((((hasDerivAt_id' s).pow 2).add_const (1^2)).div_const (2*1^2))
  have hd := ((hasDerivAt_id' s).div_const 1).sub (hc.mul (h₁.sub h₂))
  convert hd using 1
  · rfl
  dsimp only [edgeK,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply]
  rw [K,abs_of_pos hm,Real.log_div (by positivity) hm.ne']
  field_simp
  ring

lemma edgeK_cont : ContinuousOn edgeK (Ioi (1:ℝ)) := by
  have c₁ : ContinuousOn (fun s : ℝ => 2*s^2) (Ioi 1) := by fun_prop
  have c₂ : ContinuousOn (fun s : ℝ => s^2-1) (Ioi 1) := by fun_prop
  refine (c₁.div c₂ ?_).sub ?_
  · intro s hs
    have hp := mem_Ioi.mp hs
    exact ne_of_gt (show 0 < s^2-1 by nlinarith)
  · exact fun s hs => (K1_deriv hs).continuousAt.continuousWithinAt

lemma edgeK_int {a b : ℝ} (ha : 1 < a) : IntegrableOn edgeK (Ioc a b) :=
  (edgeK_cont.mono (show Icc a b ⊆ Ioi 1 from fun _ hx => ha.trans_le hx.1)).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

lemma edgeK_set {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ s in Ioc a b, edgeK s) = ballSlope b 1 - ballSlope a 1 := by
  rw [← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro s hs
    rw [uIcc_of_le hab] at hs
    exact edgeK_primitive (ha.trans_le hs.1)
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (edgeK_int ha)

lemma slope_deriv_t {s t : ℝ} (ht : 0 < t) (hs : t < s) :
    HasDerivAt (ballSlope s)
      (s^2/t^3*((Real.log (s+t)-Real.log (s-t))-2*s*t/(s^2-t^2))) t := by
  have hp := ht.trans hs
  have hm := sub_pos.mpr hs
  have hsq : 0 < s^2-t^2 := by nlinarith
  have h₁ := ((hasDerivAt_id' t).const_add s).log (by positivity)
  have h₂ := ((hasDerivAt_id' t).const_sub s).log hm.ne'
  have hg := (hasDerivAt_id' t).pow 2
  have hc := (hg.const_add (s^2)).div (hg.const_mul 2) (show 2*t^2 ≠ 0 by positivity)
  have hd := ((hasDerivAt_const t s).div (hasDerivAt_id' t) ht.ne').sub (hc.mul (h₁.sub h₂))
  convert hd using 1
  · rfl
  dsimp only [Pi.sub_apply,Pi.div_apply,Pi.pow_apply]
  field_simp
  ring

lemma slope_anti_t {s : ℝ} : AntitoneOn (ballSlope s) (Ioo 0 s) := by
  let D := fun t => s^2/t^3*((Real.log (s+t)-Real.log (s-t))-2*s*t/(s^2-t^2))
  have hd (t : ℝ) (ht : t ∈ Ioo 0 s) : HasDerivAt (ballSlope s) (D t) t :=
    slope_deriv_t ht.1 ht.2
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f':=D) (convex_Ioo _ _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) ?_
  intro t ht
  have h : t ∈ Ioo 0 s := interior_subset ht
  have hp := h.1
  have hq := hp.trans h.2
  have hb := (log_ratio_bound hp.le h.2).2
  rw [Real.log_div (by positivity) (sub_pos.mpr h.2).ne'] at hb
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hb)

lemma ballK_loss {t T b : ℝ} (ht : 1 < t) (ht' : t ≤ T) (hb : T < b) :
    (ballK 1 b - ballK t b)/(t-1) ≤ -ballSlope b T := by
  have hp := zero_lt_one.trans ht
  have hb' := (hp.trans_le ht').trans hb
  have hc : ContinuousOn (fun r => ballK r b) (Icc 1 t) :=
    (ballK_cont_t b).mono (fun _ hx => zero_lt_one.trans_le hx.1)
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope (fun z => ballK z b) (ballSlope b)
    ht hc (fun z hz => ballK_deriv_t hb'.le (zero_lt_one.trans hz.1)
      (((hz.2.trans_le ht').trans hb).ne))
  have hs := slope_anti_t (s:=b) (a:=r) (b:=T)
    ⟨zero_lt_one.trans hr.1,(hr.2.trans_le ht').trans hb⟩ ⟨hp.trans_le ht',hb⟩ (hr.2.le.trans ht')
  rw [← neg_sub,neg_div,← he]
  exact neg_le_neg hs

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def errorBound (T b : ℝ) := 2*ballK 1 T - 1 - ballK T 1 +
  (T-1)*(ballK 1 b-1)

lemma edgeErr_int {t T b : ℝ} (ht : 1 < t) (htb : t ≤ b) :
    IntegrableOn (edgeErr t T) (Ioc 1 b) := by
  have hK := K_Ioc_int zero_lt_one zero_le_one (ht.le.trans htb)
  have hL := K_Ioc_int (zero_lt_one.trans ht) zero_le_one (ht.le.trans htb)
  have hI := (K_Ioc_int zero_lt_one zero_le_one ht.le).integrable_indicator measurableSet_Ioc
  exact ((hL.sub hK).add (hK.const_mul (T-1))).add (hI.integrableOn.const_mul 2)

lemma edgeErr_bound {t T b : ℝ} (ht : 1 < t) (ht' : t ≤ T) (hb : T ≤ b) :
    (∫ s in Ioc 1 b, edgeErr t T s) ≤ errorBound T b := by
  have hp := zero_lt_one.trans ht
  have hT := ht.le.trans ht'
  have hb' := hT.trans hb
  have hK := K_Ioc_int zero_lt_one zero_le_one hb'
  have hL := K_Ioc_int hp zero_le_one hb'
  have hI := (K_Ioc_int zero_lt_one zero_le_one ht.le).integrable_indicator measurableSet_Ioc
  have hD : IntegrableOn (fun s => K t s-K 1 s) (Ioc 1 b) := hL.sub hK
  have hA : IntegrableOn (fun s => K t s-K 1 s+(T-1)*K 1 s) (Ioc 1 b) :=
    hD.add (hK.const_mul (T-1))
  unfold edgeErr errorBound
  rw [integral_add hA (hI.integrableOn.const_mul 2),
    integral_add hD (hK.const_mul (T-1)),integral_sub hL hK,
    integral_const_mul,integral_const_mul,setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (Ioc_subset_Ioc_right (ht'.trans hb)),
    K_ball_set hp zero_le_one hb',K_ball_set zero_lt_one zero_le_one hb',
    K_ball_set zero_lt_one zero_le_one ht.le,ballK_diag]
  linarith only [ballK_anti (zero_le_one.trans hb') zero_lt_one ht.le,
    ballK_mono zero_lt_one hp.le ht',ballK_anti zero_le_one hp ht']

lemma errorBound_nonneg {T b : ℝ} (hT : 1 ≤ T) (hb : T ≤ b) :
    0 ≤ errorBound T b := by
  have h₁ := ballK_mono zero_lt_one zero_le_one hT
  have h₂ := ballK_anti zero_le_one zero_lt_one hT
  have h₃ := ballK_mono zero_lt_one zero_le_one (hT.trans hb)
  rw [ballK_diag] at h₁ h₂ h₃
  exact add_nonneg (by linarith) (mul_nonneg (sub_nonneg.mpr hT) (sub_nonneg.mpr h₃))

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def deficit (h : ℝ → ℝ) (s : ℝ) := 1-(h s)^3
def gapK (h : ℝ → ℝ) (t s : ℝ) := (K t s-K 1 s)*deficit h s

lemma deficit_nn {h : ℝ → ℝ} (hh : shape h) {s : ℝ} (hs : 1 ≤ s) :
    0 ≤ deficit h s := by
  rw [deficit,sub_nonneg]
  exact pow_le_one₀ (hh.1 s hs).1 (hh.1 s hs).2

lemma deficit_le {h : ℝ → ℝ} (hh : shape h) {s : ℝ} (hs : 1 ≤ s) :
    deficit h s ≤ 3*(1-h s) := by
  have h₁ := (hh.1 s hs).1
  have h₂ := (hh.1 s hs).2
  unfold deficit
  nlinarith [mul_nonneg (sq_nonneg (1-h s)) (show 0 ≤ 2+h s by linarith)]

lemma gapK_int {R : ℝ} {h : ℝ → ℝ} (hm : model R h) {t b : ℝ}
    (ht : 1 < t) (hb : t ≤ b) : IntegrableOn (gapK h t) (Ioc 1 b) := by
  have h₁ := (K_Ioc_int (zero_lt_one.trans ht) zero_le_one (ht.le.trans hb)).sub
    (K_Ioc_int zero_lt_one zero_le_one (ht.le.trans hb))
  have h₂ := ((hm.2 t ht.le).1.sub (hm.2 1 le_rfl).1).mono_set
    (show Ioc 1 b ⊆ Ioi 1 from Ioc_subset_Ioi_self)
  apply (h₁.sub h₂).congr
  refine Eventually.of_forall fun s => ?_
  dsimp only [Pi.sub_apply,gapK,deficit]
  ring

lemma gapK_mass {R : ℝ} {h : ℝ → ℝ} (hm : model R h) {t b : ℝ}
    (ht : 1 < t) (hb : t ≤ b) :
    ballK 1 b-ballK t b + (∫ s in Ioc 1 b, gapK h t s) =
      core 1-core t + (∫ s in Ioc 1 b, K 1 s*(h s)^3)-(∫ s in Ioc 1 b, K t s*(h s)^3) := by
  have h₁ := K_Ioc_int (zero_lt_one.trans ht) zero_le_one (ht.le.trans hb)
  have h₂ := K_Ioc_int zero_lt_one zero_le_one (ht.le.trans hb)
  have h₃ := (hm.2 t ht.le).1.mono_set (show Ioc 1 b ⊆ Ioi 1 from Ioc_subset_Ioi_self)
  have h₄ := (hm.2 1 le_rfl).1.mono_set (show Ioc 1 b ⊆ Ioi 1 from Ioc_subset_Ioi_self)
  have he : gapK h t = fun s => (K t s-K 1 s)-(K t s*(h s)^3-K 1 s*(h s)^3) := by
    funext s
    unfold gapK deficit
    ring
  have hl : IntegrableOn (fun s => K t s-K 1 s) (Ioc 1 b) := h₁.sub h₂
  have hg : IntegrableOn (fun s => K t s*(h s)^3-K 1 s*(h s)^3) (Ioc 1 b) := h₃.sub h₄
  rw [he,integral_sub hl hg,integral_sub h₁ h₂,integral_sub h₃ h₄,
    K_ball_set (zero_lt_one.trans ht) zero_le_one (ht.le.trans hb),
    K_ball_set zero_lt_one zero_le_one (ht.le.trans hb),core_eq zero_lt_one,
    core_eq (zero_lt_one.trans ht)]
  ring

lemma edge_loss {R : ℝ} {h : ℝ → ℝ} (hR : 0 < R) (hm : model R h) (hh : shape h)
    {t b : ℝ} (ht : 1 < t) (hb : t ≤ b) :
    1-h t ≤ R/Real.pi*(ballK 1 b-ballK t b + (∫ s in Ioc 1 b, gapK h t s)) := by
  have hsplit (r : ℝ) (hr : 1 ≤ r) : exterior h r =
      (∫ s in Ioc 1 b, K r s*(h s)^3)+(∫ s in Ioi b, K r s*(h s)^3) := by
    have hD : Disjoint (Ioc (1:ℝ) b) (Ioi b) :=
      disjoint_left.mpr fun _ ha hb => not_lt_of_ge ha.2 hb
    have hi := (hm.2 r hr).1
    unfold exterior
    rw [← Ioc_union_Ioi_eq_Ioi (ht.le.trans hb),setIntegral_union hD measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi (ht.le.trans hb)))]
  have hs : (∫ s in Ioi b, K 1 s*(h s)^3) ≤ ∫ s in Ioi b, K t s*(h s)^3 := by
    have hs := Ioi_subset_Ioi (ht.le.trans hb)
    refine setIntegral_mono_on ((hm.2 1 le_rfl).1.mono_set hs) ((hm.2 t ht.le).1.mono_set hs)
      measurableSet_Ioi ?_
    intro s hsb
    exact mul_le_mul_of_nonneg_right (K_peak_right ht (hb.trans_lt hsb))
      (pow_nonneg (hh.1 s (ht.le.trans (hb.trans (le_of_lt hsb)))).1 _)
  have he := (hm.2 1 le_rfl).2
  rw [hm.1,hsplit 1 le_rfl] at he
  rw [gapK_mass hm ht hb,(hm.2 t ht.le).2,hsplit t ht.le]
  have hp := mul_le_mul_of_nonneg_left hs (div_pos hR Real.pi_pos).le
  linarith only [he,hp]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def edgeCost (h : ℝ → ℝ) (a b : ℝ) := ∫ s in Ioc a b, edgeK s*deficit h s
def edgeFee (T a b : ℝ) := a*(a-1)+errorBound T b
def adjGap (h : ℝ → ℝ) (t T C s : ℝ) := gapK h t s/(t-1)-C*edgeErr t T s

lemma edgeCost_int {h : ℝ → ℝ} (hc : Continuous h) {a b : ℝ} (ha : 1 < a) :
    IntegrableOn (fun s => edgeK s*deficit h s) (Ioc a b) := by
  have hf : Continuous (deficit h) := by unfold deficit; fun_prop
  have hd := edgeK_cont.mono (show Icc a b ⊆ Ioi 1 from fun _ hx => ha.trans_le hx.1)
  exact (hd.mul hf.continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self

lemma edgeCost_cell {h : ℝ → ℝ} (hh : shape h) (hc : Continuous h)
    {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    edgeCost h a b ≤ (ballSlope b 1-ballSlope a 1)*deficit h b := by
  rw [edgeCost,← edgeK_set ha hab,← integral_mul_const]
  apply setIntegral_mono_on (edgeCost_int hc ha) ((edgeK_int ha).mul_const _) measurableSet_Ioc
  intro s hs
  have hp := ha.trans hs.1
  have hb := ha.le.trans hab
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (pow_le_pow_left₀ (hh.1 b hb).1 (hh.2 hp.le hb hs.2) 3) 1)
    (edge_nonneg hp)

lemma edgeCost_join {h : ℝ → ℝ} (hc : Continuous h)
    {a b c : ℝ} (ha : 1 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    edgeCost h a c = edgeCost h a b + edgeCost h b c := by
  have hd : Disjoint (Ioc a b) (Ioc b c) := disjoint_left.mpr fun _ hs ht =>
    not_lt_of_ge hs.2 ht.1
  unfold edgeCost
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc,setIntegral_union hd measurableSet_Ioc
    (edgeCost_int hc ha) (edgeCost_int hc (ha.trans_le hab))]

lemma adjGap_le {h : ℝ → ℝ} (hh : shape h) {t T C s : ℝ} (ht : 1 < t) (ht' : t ≤ T)
    (hs : 1 < s) (hC : 0 ≤ C) (hf : deficit h s ≤ C*(s-1)) :
    adjGap h t T C s ≤ edgeK s*deficit h s := by
  have hp := zero_lt_one.trans ht
  have hn := deficit_nn hh hs.le
  rw [adjGap,sub_le_iff_le_add,gapK]
  exact le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) hn) (sub_pos.mpr ht).le)
    ((edge_point ht ht' hs hn hf hC).trans (add_le_add_left
      (mul_le_mul_of_nonneg_right (div_le_self (edge_nonneg hs) ht.le) hn) _))

lemma gapK_rate {R : ℝ} {h : ℝ → ℝ} (hm : model R h) (hh : shape h) (hc : Continuous h)
    {t T a b C : ℝ} (ht : 1 < t) (ht' : t ≤ T) (hT : T ≤ b) (ha : 1 < a)
    (hab : a ≤ b) (hC : 0 ≤ C) (hf : ∀ s, 1 < s → deficit h s ≤ C*(s-1)) :
    (∫ s in Ioc 1 b, gapK h t s)/(t-1) ≤ edgeCost h a b + C*edgeFee T a b := by
  have hi := gapK_int hm ht (ht'.trans hT)
  have hj := edgeErr_int (T:=T) ht (ht'.trans hT)
  have hA : IntegrableOn (adjGap h t T C) (Ioc 1 b) :=
    (hi.div_const (t-1)).sub (hj.const_mul C)
  have hA₁ := hA.mono_set (Ioc_subset_Ioc_right hab)
  have hA₂ := hA.mono_set (Ioc_subset_Ioc_left ha.le)
  have h₁ : (∫ s in Ioc 1 a, adjGap h t T C s) ≤ C*a*(a-1) := by
    have hm' : IntegrableOn (fun _ : ℝ => C*a) (Ioc (1:ℝ) a) :=
      integrableOn_const (measure_Ioc_lt_top.ne)
    have hv : (∫ _s in Ioc (1:ℝ) a, C*a) = C*a*(a-1) := by
      rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le ha.le,mul_comm]
    rw [← hv]
    refine setIntegral_mono_on hA₁ hm' measurableSet_Ioc ?_
    intro s hs
    refine (adjGap_le hh ht ht' hs.1 hC (hf _ hs.1)).trans ?_
    calc
      _ ≤ edgeK s*(C*(s-1)) := mul_le_mul_of_nonneg_left (hf _ hs.1) (edge_nonneg hs.1)
      _ = C*(edgeK s*(s-1)) := by ring
      _ ≤ C*a := mul_le_mul_of_nonneg_left ((edge_linear hs.1).trans hs.2) hC
  have h₂ : (∫ s in Ioc a b, adjGap h t T C s) ≤ edgeCost h a b := by
    refine setIntegral_mono_on hA₂ (edgeCost_int hc ha) measurableSet_Ioc ?_
    intro s hs
    exact adjGap_le hh ht ht' (ha.trans hs.1) hC (hf _ (ha.trans hs.1))
  have hd : Disjoint (Ioc 1 a) (Ioc a b) :=
    disjoint_left.mpr fun _ hs hu => not_lt_of_ge hs.2 hu.1
  have hf' : (∫ s in Ioc 1 b, adjGap h t T C s) ≤ C*a*(a-1)+edgeCost h a b := by
    rw [← Ioc_union_Ioc_eq_Ioc ha.le hab,setIntegral_union hd measurableSet_Ioc hA₁ hA₂]
    exact add_le_add h₁ h₂
  unfold adjGap at hf'
  rw [integral_sub (hi.div_const (t-1)) (hj.const_mul C),integral_div,integral_const_mul] at hf'
  unfold edgeFee
  linarith only [hf',mul_le_mul_of_nonneg_left (edgeErr_bound ht ht' hT) hC]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def slopeBudget (h : ℝ → ℝ) (R T a b C : ℝ) :=
  R/Real.pi*(-ballSlope b T + edgeCost h a b + C*edgeFee T a b)

theorem slope_budget {R : ℝ} {h : ℝ → ℝ} (hR : 0 < R) (hm : model R h)
    (hh : shape h) (hc : Continuous h) {t T a b C : ℝ} (ht : 1 < t)
    (ht' : t ≤ T) (hT : T < b) (ha : 1 < a) (hab : a ≤ b)
    (hC : 0 ≤ C) (hf : ∀ s, 1 < s → deficit h s ≤ C*(s-1)) :
    (1-h t)/(t-1) ≤ slopeBudget h R T a b C := by
  apply le_trans (div_le_div_of_nonneg_right
    (edge_loss hR hm hh ht (ht'.trans hT.le)) (sub_pos.mpr ht).le)
  rw [mul_div_assoc,add_div,slopeBudget,add_assoc (-ballSlope b T)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (ballK_loss ht ht' hT) (gapK_rate hm hh hc ht ht' hT.le ha hab hC hf))
    (div_pos hR Real.pi_pos).le

lemma slope_rough {R : ℝ} {h : ℝ → ℝ} (hR : 0 < R) (hm : model R h)
    (hh : shape h) {t : ℝ} (ht : 1 < t) :
    (1-h t)/(t-1) ≤ R/Real.pi*(1+(t+1)^2/(2*t)*Real.log ((t+1)/(t-1))) := by
  have hp := zero_lt_one.trans ht
  have hg : (∫ s in Ioc 1 t, gapK h t s) ≤ ∫ s in Ioc 1 t, K t s := by
    apply setIntegral_mono_on (gapK_int hm ht le_rfl) (K_Ioc_int hp zero_le_one ht.le)
      measurableSet_Ioc
    intro s hs
    have hx := zero_lt_one.trans hs.1
    have hk := K_nonneg072 hp hx.le
    have hd := deficit_nn hh hs.1.le
    have hde : deficit h s ≤ 1 := sub_le_self _ (pow_nonneg (hh.1 s hs.1.le).1 _)
    simpa only [mul_one,gapK] using mul_le_mul (sub_le_self (K t s) (K_nonneg072 zero_lt_one hx.le))
      hde hd hk
  rw [K_ball_set hp zero_le_one ht.le] at hg
  have hg' : ballK 1 t-ballK t t + (∫ s in Ioc 1 t, gapK h t s) ≤ ballK 1 t-ballK t 1 := by
    linarith only [hg]
  have hd := (edge_loss hR hm hh ht le_rfl).trans
    (mul_le_mul_of_nonneg_left hg' (div_pos hR Real.pi_pos).le)
  apply le_trans (div_le_div_of_nonneg_right hd (sub_pos.mpr ht).le)
  have hx := sub_pos.mpr ht
  rw [mul_div_assoc,ballK_log zero_lt_one hp.le,ballK_log hp zero_le_one,
    abs_of_pos hx,abs_of_neg (sub_neg.mpr ht),neg_sub,add_comm (1:ℝ) t]
  apply le_of_eq
  field_simp
  ring

lemma rough_weight {t : ℝ} (ht : 1 < t) (ht' : t ≤ 2) : (t+1)^2/(2*t) ≤ 9/4 := by
  have hp := zero_lt_one.trans ht
  field_simp
  nlinarith

lemma log_201 : Real.log 201 ≤ 27/5 := by
  rw [Real.log_le_iff_le_exp (by norm_num),show (27:ℝ)/5=5*(1:ℝ)+2/5 by norm_num,
    Real.exp_add]
  have h₁ : (271:ℝ)/100 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h₂ := Real.add_one_le_exp ((2:ℝ)/5)
  have h₃ : (271/100:ℝ)^5 ≤ Real.exp (5*1) := by
    rw [show (5:ℝ)*1=((5:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h₁.le _
  exact le_trans (by norm_num)
    (mul_le_mul h₃ h₂ (by norm_num) (Real.exp_pos _).le)

lemma log_52 : Real.log 52 ≤ 4 := by
  rw [Real.log_le_iff_le_exp (by norm_num),show (4:ℝ)=((4:ℕ):ℝ)*1 by norm_num,
    Real.exp_nat_mul]
  have h₁ : (271:ℝ)/100 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h₁.le 4)

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

lemma log_41 : Real.log 41 ≤ 4 :=
  (Real.log_le_log (by norm_num : (0:ℝ) < 41) (by norm_num : (41:ℝ) ≤ 52)).trans log_52

lemma fee_starter : edgeFee (101/100) (21/20) (21/20) ≤ 1/4 := by
  unfold edgeFee errorBound
  rw [ballK_log zero_lt_one (by norm_num : (0:ℝ)≤101/100),
    ballK_log (by norm_num : (0:ℝ)<101/100) zero_le_one,
    ballK_log zero_lt_one (by norm_num : (0:ℝ)≤21/20)]
  norm_num
  linarith only [log_41,log_201]

lemma loss_starter : -ballSlope (21/20) (101/100) ≤ 4 := by
  unfold ballSlope
  rw [← Real.log_div (by norm_num) (by norm_num)]
  have hlog := (Real.log_le_log (by norm_num : (0:ℝ)<103/2)
    (by norm_num : (103:ℝ)/2 ≤ 52)).trans log_52
  norm_num
  linarith only [hlog]

lemma slope_starter_large {R : ℝ} {h : ℝ → ℝ} (hR : 0 < R) (hr : R/Real.pi ≤ 3/4)
    (hm : model R h) (hh : shape h) {t : ℝ} (ht : 101/100 ≤ t) :
    (1-h t)/(t-1) ≤ 10 := by
  have hp : 1 < t := by linarith
  have hd := sub_pos.mpr hp
  rcases le_total t 2 with hl|hl
  · have hb : (t+1)/(t-1) ≤ 201 := (div_le_iff₀ hd).mpr (by linarith)
    have h₁ : 0 < (t+1)/(t-1) := div_pos (by linarith) hd
    have h₂ := (Real.log_le_log h₁ hb).trans log_201
    have h₃ : 0 ≤ Real.log ((t+1)/(t-1)) :=
      Real.log_nonneg ((one_le_div hd).mpr (by linarith))
    have h₄ := rough_weight hp hl
    have h₅ := mul_le_mul h₄ h₂ h₃ (by norm_num)
    have h₆ := mul_le_mul_of_nonneg_left (add_le_add_right h₅ 1) (div_pos hR Real.pi_pos).le
    exact (slope_rough hR hm hh hp).trans (h₆.trans (by linarith only [hr]))
  · exact (div_le_iff₀ hd).mpr (by linarith [(hh.1 t hp.le).1])

lemma slope_starter_small {R : ℝ} {h : ℝ → ℝ} (hR : 0 < R) (hr : R/Real.pi ≤ 3/4)
    (hm : model R h) (hh : shape h) (hc : Continuous h)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ s, 1 < s → 1-h s ≤ M*(s-1))
    {t : ℝ} (ht : 1 < t) (ht' : t ≤ 101/100) : (1-h t)/(t-1) ≤ 3+9/16*M := by
  have hf (s : ℝ) (hs : 1 < s) : deficit h s ≤ 3*M*(s-1) := by
    rw [mul_assoc]
    exact (deficit_le hh hs.le).trans (mul_le_mul_of_nonneg_left (hB s hs) (by norm_num))
  have hs := slope_budget (a:=21/20) (b:=21/20) hR hm hh hc ht ht' (by norm_num)
    (by norm_num) le_rfl (by positivity) hf
  have hz : edgeCost h (21/20) (21/20) = 0 := by simp [edgeCost]
  rw [slopeBudget,hz,add_zero] at hs
  have hb := add_le_add loss_starter (mul_le_mul_of_nonneg_left fee_starter
    (show 0 ≤ 3*M by positivity))
  refine hs.trans ((mul_le_mul_of_nonneg_left hb (div_pos hR Real.pi_pos).le).trans ?_)
  exact (mul_le_mul_of_nonneg_right hr (by positivity)).trans_eq (by ring)

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

theorem slope_uniform {R : ℝ} {h : ℝ → ℝ} (hR : 0 < R) (hr : R/Real.pi ≤ 3/4)
    (hm : model R h) (hh : shape h) (hc : Continuous h) (hl : LipAtOne h)
    {t : ℝ} (ht : 1 < t) : (1-h t)/(t-1) ≤ 10 := by
  let F := fun s => (1-h s)/(s-1)
  let S := F '' (Ioi 1)
  let M := sSup S
  have b : BddAbove S := by
    obtain ⟨A,_,hA⟩ := hl
    refine ⟨max A 10,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    have hs' : 1 < s := hs
    rcases le_total s 2 with hj|hj
    · apply le_trans _ (le_max_left _ _)
      rw [show F s = (1-h s)/(s-1) from rfl,div_le_iff₀ (sub_pos.mpr hs')]
      have ha := hA s hs' hj
      rw [abs_sub_comm] at ha
      exact (le_abs_self _).trans ha
    · exact le_trans (slope_starter_large hR hr hm hh (by linarith : 101/100 ≤ s))
        (le_max_right _ _)
  have hB (s : ℝ) (hs : 1 < s) : 1-h s ≤ M*(s-1) :=
    (div_le_iff₀ (sub_pos.mpr hs)).mp (le_csSup b (mem_image_of_mem F hs))
  have ht' : F t ∈ S := mem_image_of_mem F ht
  apply (le_csSup b ht').trans
  change M ≤ 10
  by_contra! hM
  have h0 : 0 ≤ M := by linarith
  have hq : M ≤ max 10 (3+9/16*M) := by
    apply csSup_le ⟨F t,ht'⟩
    rintro _ ⟨s,hs,rfl⟩
    rcases le_total (101/100) s with hp|hp
    · exact le_trans (slope_starter_large hR hr hm hh hp) (le_max_left _ _)
    · exact le_trans (slope_starter_small hR hr hm hh hc h0 hB hs hp) (le_max_right _ _)
  exact (not_lt_of_ge hq) (max_lt hM (by linarith))

lemma edge_ray_cont {u : X → ℝ} (hu : cap u) (R : ℝ) (e : X) : Continuous (ray u R e) :=
  (pot_cont hu).comp (show Continuous (fun t : ℝ => (R*t) • e) by fun_prop)

lemma cap_deficit_le {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R) {e : X}
    (he : ‖e‖=1) (s : ℝ) (hs : 1 < s) : deficit (ray u R e) s ≤ 30*(s-1) := by
  have hh := ray_shape hu hc he
  have hm := slope_uniform hc.1 (radius_upper hu hc) (cap_model hu hc he) hh
    (edge_ray_cont hu R e) (cap_lip_at_one hu hc he) hs
  have hs' := (div_le_iff₀ (sub_pos.mpr hs)).mp hm
  linarith only [hs',deficit_le hh hs.le]

theorem cap_slope_budget {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {t T a b : ℝ} (ht : 1 < t) (ht' : t ≤ T) (hT : T < b)
    (ha : 1 < a) (hab : a ≤ b) :
    (1-ray u R e t)/(t-1) ≤ slopeBudget (ray u R e) R T a b 30 :=
  slope_budget hc.1 (cap_model hu hc he) (ray_shape hu hc he) (edge_ray_cont hu R e)
    ht ht' hT ha hab (by norm_num) (cap_deficit_le hu hc he)

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def edgeMain (h g : ℝ → ℝ) (s : ℝ) := 2/(s*(s+1))*Q h g s
def edgeTilt (h g : ℝ → ℝ) (s : ℝ) := K 1 s*(Q h g s*w s)
def edgeMult (M T : ℝ) := max 0 (M-1/T)

lemma edgeQ_le {h g : ℝ → ℝ} (hh : shape h) (hg : shape g) {s : ℝ} (hs : 1 ≤ s) :
    Q h g s ≤ 3 := by
  obtain ⟨ha,hb⟩ := hh.1 s hs
  obtain ⟨hc,hd⟩ := hg.1 s hs
  unfold Q
  nlinarith [mul_le_mul hb hd hc zero_le_one]

lemma edgeQw_le {h g : ℝ → ℝ} (hh : shape h) (hg : shape g) {s : ℝ} (hs : 1 < s) :
    Q h g s*w s ≤ 3*(s-1) := by
  have hw : w s ≤ s-1 := div_le_self (sub_pos.mpr hs).le (one_le_pow₀ hs.le)
  exact mul_le_mul (edgeQ_le hh hg hs.le) hw (weight_pos hs).le (by norm_num)

lemma edgeMain_weight (h g : ℝ → ℝ) {s : ℝ} (hs : 1 < s) :
    edgeK s*(Q h g s*w s) = edgeMain h g s-edgeTilt h g s := by
  have hp := zero_lt_one.trans hs
  have hsq : 0 < s^2-1 := by nlinarith
  unfold edgeK edgeTilt edgeMain w
  field_simp
  ring

lemma edgeMain_pos (h g : ℝ → ℝ) {s : ℝ} (hs : 1 < s) : 0 ≤ edgeMain h g s := by
  have hp := zero_lt_one.trans hs
  exact mul_nonneg (by positivity) (Q_pos h g s)

lemma edgeTilt_pos (h g : ℝ → ℝ) {s : ℝ} (hs : 1 < s) : 0 ≤ edgeTilt h g s :=
  mul_nonneg (K_nonneg072 zero_lt_one (zero_lt_one.trans hs).le)
    (mul_nonneg (Q_pos h g s) (weight_pos hs).le)

lemma edge_row_point {h g : ℝ → ℝ} (hh : shape h) (hg : shape g)
    {t s T M : ℝ} (ht : 1 < t) (ht' : t ≤ T) (hs : 1 < s)
    (hl : (1-h t)/(t-1) ≤ M) :
    row h g t s/(t-1) ≤ edgeMain h g s + edgeMult M T * edgeTilt h g s + 3*edgeErr t T s := by
  have hp := zero_lt_one.trans ht
  have hs' := zero_lt_one.trans hs
  have hd := sub_pos.mpr ht
  have hk := K_nonneg072 zero_lt_one hs'.le
  have hh' := sub_nonneg.mpr (hh.1 t ht.le).2
  have hn := mul_nonneg (Q_pos h g s) (weight_pos hs).le
  have hw := edge_point ht ht' hs hn (edgeQw_le hh hg hs) (by norm_num)
  have ha : |L h t s| ≤ |K t s-K 1 s| + (1-h t)*K 1 s := by
    rw [L,show K t s-h t*K 1 s=K t s-K 1 s+(1-h t)*K 1 s by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (mul_nonneg hh' hk)])
  have hj : (1-h t)/(t-1)-1/t ≤ edgeMult M T :=
    (sub_le_sub hl (one_div_le_one_div_of_le hp ht')).trans (le_max_right _ _)
  calc
    _ ≤ (|K t s-K 1 s| + (1-h t)*K 1 s)*(Q h g s*w s)/(t-1) := by
      rw [row,mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha hn) hd.le
    _ = |K t s-K 1 s| *(Q h g s*w s)/(t-1)+(1-h t)/(t-1)*edgeTilt h g s := by
      unfold edgeTilt; ring
    _ ≤ edgeK s/t*(Q h g s*w s)+3*edgeErr t T s+(1-h t)/(t-1)*edgeTilt h g s := by
      exact add_le_add_left hw _
    _ = edgeMain h g s/t + ((1-h t)/(t-1)-1/t)*edgeTilt h g s + 3*edgeErr t T s := by
      rw [div_mul_eq_mul_div,edgeMain_weight _ _ hs]
      ring
    _ ≤ _ := add_le_add_left (add_le_add (div_le_self (edgeMain_pos h g hs) ht.le)
      (mul_le_mul_of_nonneg_right hj (edgeTilt_pos h g hs))) _

lemma edge_far_rate {s t : ℝ} (ht : 1 < t) (hs : t < s) :
    (K t s-K 1 s)/(t-1) ≤ 2/(s-t) := by
  have hp := zero_lt_one.trans ht
  have hs' := hp.trans hs
  have hd := sub_pos.mpr ht
  have hz := sub_pos.mpr hs
  have he := edge_log ht hs
  have hb : 2*(t-1)*s^2/(s+1) ≤ 2*(t-1)*s := by
    field_simp
    linarith
  have hc : (s-t)*(t-1)*2 ≤ (s-t)*(t-1)*K 1 s :=
    mul_le_mul_of_nonneg_left (K1_lower (ht.trans hs)) (by positivity)
  rw [div_le_div_iff₀ hd hz]
  apply le_of_mul_le_mul_left _ hp
  linarith only [he,hb,hc]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def edgeItem (h g : ℝ → ℝ) (M T s : ℝ) :=
  edgeMain h g s + edgeMult M T*edgeTilt h g s
def edgePrice (h g : ℝ → ℝ) (M T a b : ℝ) :=
  ∫ s in Ioc a b, edgeItem h g M T s
def edgeCell (h g : ℝ → ℝ) (M T a b : ℝ) :=
  edgeMain h g a*(b-a)+edgeMult M T*envelope h g a b*(ballK 1 b-ballK 1 a)

lemma edgeMain_anti {h g : ℝ → ℝ} (hh : shape h) (hg : shape g) :
    AntitoneOn (edgeMain h g) (Ici 1) := by
  intro a ha b hb hab
  have hp := zero_lt_one.trans_le (mem_Ici.mp ha)
  have ht := hp.trans_le hab
  have hh' := mul_le_mul hab (add_le_add_left hab 1) (by positivity) ht.le
  exact mul_le_mul (div_le_div_of_nonneg_left zero_le_two (by positivity) hh')
    (Q_anti hh hg ha hb hab) (Q_pos _ _ _) (by positivity)

lemma edgeItem_nn (h g : ℝ → ℝ) (M T : ℝ) {s : ℝ} (hs : 1 < s) :
    0 ≤ edgeItem h g M T s := add_nonneg (edgeMain_pos h g hs)
      (mul_nonneg (le_max_left _ _) (edgeTilt_pos h g hs))

lemma edgeItem_ceiling {h g : ℝ → ℝ} (hh : shape h) (hg : shape g) (M T : ℝ)
    {a b s : ℝ} (ha : 1 ≤ a) (hs : s ∈ Ioc a b) :
    edgeItem h g M T s ≤ edgeMain h g a + (edgeMult M T*envelope h g a b)*K 1 s := by
  have hp := zero_lt_one.trans (ha.trans_lt hs.1)
  unfold edgeItem edgeTilt
  rw [mul_assoc (edgeMult M T) (envelope h g a b),mul_comm (envelope h g a b)]
  exact add_le_add (edgeMain_anti hh hg ha (ha.trans hs.1.le) hs.1.le)
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (cell_ub hh hg ha hs) (K_nonneg072 zero_lt_one hp.le))
      (le_max_left _ _))

lemma edgeItem_majorant (h g : ℝ → ℝ) (M T : ℝ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntegrableOn (fun s => edgeMain h g a + (edgeMult M T*envelope h g a b)*K 1 s) (Ioc a b) :=
  (integrableOn_const measure_Ioc_lt_top.ne).add
    ((K_Ioc_int zero_lt_one (zero_le_one.trans ha) hab).const_mul _)

lemma edgeItem_int {h g : ℝ → ℝ} (hh : shape h) (hg : shape g)
    (hc : Continuous h) (hd : Continuous g) (M T : ℝ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntegrableOn (edgeItem h g M T) (Ioc a b) := by
  have hI := edgeItem_majorant h g M T ha hab
  have hm : Measurable (edgeItem h g M T) := by
    unfold edgeItem edgeMain edgeTilt Q K w
    fun_prop
  apply hI.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs,abs_of_nonneg (edgeItem_nn h g M T (ha.trans_lt hs.1))]
  exact edgeItem_ceiling hh hg M T ha hs

lemma edgePrice_cell {h g : ℝ → ℝ} (hh : shape h) (hg : shape g)
    (hc : Continuous h) (hd : Continuous g) (M T : ℝ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    edgePrice h g M T a b ≤ edgeCell h g M T a b := by
  have hK := K_Ioc_int zero_lt_one (zero_le_one.trans ha) hab
  have h₁ : IntegrableOn (fun _ : ℝ => edgeMain h g a) (Ioc a b) :=
    integrableOn_const measure_Ioc_lt_top.ne
  apply le_trans (setIntegral_mono_on (edgeItem_int hh hg hc hd M T ha hab)
    (edgeItem_majorant h g M T ha hab) measurableSet_Ioc (fun _ hs => edgeItem_ceiling hh hg M T ha hs))
  rw [integral_add h₁ (hK.const_mul _),setIntegral_const,smul_eq_mul,
    Real.volume_real_Ioc_of_le hab,integral_const_mul,K_ball_set zero_lt_one (zero_le_one.trans ha) hab,
    edgeCell,mul_comm (b-a)]

lemma edgePrice_join {h g : ℝ → ℝ} (hh : shape h) (hg : shape g)
    (hc : Continuous h) (hd : Continuous g) (M T : ℝ) {a b c : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    edgePrice h g M T a c = edgePrice h g M T a b + edgePrice h g M T b c := by
  have hi : Disjoint (Ioc a b) (Ioc b c) :=
    disjoint_left.mpr fun _ hs hu => not_lt_of_ge hs.2 hu.1
  unfold edgePrice
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc,setIntegral_union hi measurableSet_Ioc
    (edgeItem_int hh hg hc hd M T ha hab) (edgeItem_int hh hg hc hd M T (ha.trans hab) hbc)]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def edgeTailPrice (h g : ℝ → ℝ) (M T b : ℝ) :=
  (2/(b-T)+M*K 1 b)*Q h g b*(1/b-1/(2*b^2))

lemma edge_M_pos {h : ℝ → ℝ} (hh : shape h) {M t : ℝ} (ht : 1 < t)
    (hM : (1-h t)/(t-1) ≤ M) : 0 ≤ M :=
  le_trans (div_nonneg (sub_nonneg.mpr (hh.1 t ht.le).2) (sub_pos.mpr ht).le) hM

lemma edge_tail {h g : ℝ → ℝ} (hh : shape h) (hg : shape g) (hr : regularRow h g)
    {M t T b : ℝ} (ht : 1 < t) (ht' : t ≤ T) (hb : T < b)
    (hM : (1-h t)/(t-1) ≤ M) :
    (∫ s in Ioi b, row h g t s)/(t-1) ≤ edgeTailPrice h g M T b := by
  have h1 := (ht.trans_le ht').trans hb
  have hp := zero_lt_one.trans h1
  have hd := sub_pos.mpr hb
  have hm := edge_M_pos hh ht hM
  have hk := K_nonneg072 zero_lt_one hp.le
  rw [edgeTailPrice,← w_far_mass hp,← integral_const_mul,← integral_div]
  apply setIntegral_mono_on (((hr t ht).mono_set (Ioi_subset_Ioi h1.le)).div_const _)
    ((w_far_int hp).const_mul _) measurableSet_Ioi
  intro s hs
  have hs' := mem_Ioi.mp hs
  have hst := (ht'.trans_lt hb).trans hs'
  have hL : |L h t s|/(t-1) ≤ 2/(b-T)+M*K 1 b := by
    rw [abs_of_nonneg (L_far_nonneg072 (hh.1 t ht.le).2 ht hst),L,
      show K t s-h t*K 1 s=K t s-K 1 s+(1-h t)*K 1 s by ring,add_div,
      mul_div_right_comm (1-h t) (K 1 s)]
    exact add_le_add ((edge_far_rate ht hst).trans
      (div_le_div_of_nonneg_left zero_le_two hd (sub_le_sub hs'.le ht')))
      (mul_le_mul hM (K_far_anti zero_lt_one h1 hs'.le)
        (K_nonneg072 zero_lt_one (hp.trans hs').le) hm)
  rw [row,mul_div_right_comm,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hL
    (Q_anti hh hg h1.le (h1.trans hs').le hs'.le) (Q_pos _ _ _)
    (add_nonneg (div_nonneg zero_le_two hd.le) (mul_nonneg hm hk))) (weight_pos (h1.trans hs')).le

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def nearPrice (h g : ℝ → ℝ) (M T b : ℝ) :=
  edgePrice h g M T 1 b + 3*errorBound T b + edgeTailPrice h g M T b

lemma edge_row_aggregate {h g : ℝ → ℝ} (hh : shape h) (hg : shape g)
    (hc : Continuous h) (hd : Continuous g) (hr : regularRow h g)
    {M t T b : ℝ} (ht : 1 < t) (ht' : t ≤ T) (hb : T < b)
    (hM : (1-h t)/(t-1) ≤ M) :
    (∫ s in Ioi 1, row h g t s)/(t-1) ≤ nearPrice h g M T b := by
  have htb := ht'.trans hb.le
  have h1 := ht.le.trans htb
  have hi := row_Ioc_int (b:=b) hr ht le_rfl
  have hI := edgeItem_int hh hg hc hd M T le_rfl h1
  have hj := edgeErr_int (T:=T) ht htb
  have hD : Disjoint (Ioc 1 b) (Ioi b) :=
    disjoint_left.mpr fun _ hs hu => not_lt_of_ge hs.2 hu
  unfold nearPrice
  rw [← Ioc_union_Ioi_eq_Ioi h1,setIntegral_union hD measurableSet_Ioi hi
    ((hr t ht).mono_set (Ioi_subset_Ioi h1)),add_div]
  refine add_le_add ?_ (edge_tail hh hg hr ht ht' hb hM)
  apply le_trans _ (add_le_add_right
    (mul_le_mul_of_nonneg_left (edgeErr_bound ht ht' hb.le) (by norm_num : (0:ℝ) ≤ 3))
    (edgePrice h g M T 1 b))
  rw [edgePrice,← integral_div,← integral_const_mul,← integral_add hI (hj.const_mul 3)]
  refine setIntegral_mono_on (hi.div_const _) (hI.add (hj.const_mul 3)) measurableSet_Ioc ?_
  intro s hs
  exact edge_row_point hh hg ht ht' hs.1 hM

lemma edge_rate_nonneg {h g : ℝ → ℝ} {t : ℝ} (ht : 1 < t) :
    0 ≤ (∫ s in Ioi 1, row h g t s)/(t-1) := by
  apply div_nonneg _ (sub_pos.mpr ht).le
  apply setIntegral_nonneg measurableSet_Ioi
  intro s hs
  exact mul_nonneg (mul_nonneg (abs_nonneg _) (Q_pos _ _ _)) (weight_pos hs).le

theorem row_near_bound {h g : ℝ → ℝ} (hh : shape h) (hg : shape g)
    (hc : Continuous h) (hd : Continuous g) (hr : regularRow h g)
    {S M t T b : ℝ} (hS : 0 < S) (ht : 1 < t) (ht' : t ≤ T) (hb : T < b)
    (hM : (1-h t)/(t-1) ≤ M) :
    S/Real.pi/w t * (∫ s in Ioi 1, row h g t s) ≤
      S/Real.pi*T^3*nearPrice h g M T b := by
  have hp := zero_lt_one.trans ht
  have hn := div_pos hS Real.pi_pos
  have he : S/Real.pi/w t * (∫ s in Ioi 1, row h g t s) =
      S/Real.pi*t^3*((∫ s in Ioi 1, row h g t s)/(t-1)) := by
    rw [w,div_div_eq_mul_div]
    ring
  rw [he]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le ht' 3) hn.le)
    (edge_row_aggregate hh hg hc hd hr ht ht' hb hM)
    (edge_rate_nonneg ht) (mul_nonneg hn.le (pow_nonneg (hp.le.trans ht') 3))

def nearCertificate (R S : ℝ) (h g : ℝ → ℝ) (T : ℝ) : Prop :=
  ∃ M a b B : ℝ, 1 < a ∧ a ≤ b ∧ T < b ∧ T < B ∧
    slopeBudget h R T a b 30 ≤ M ∧
    S/Real.pi*T^3*nearPrice h g M T B ≤ 1589/1600

theorem cap_near_bound {u v : X → ℝ} (hu : cap u) (hv : cap v)
    {R S : ℝ} {e : X} (hc : contact u R) (hd : contact v S) (he : ‖e‖=1)
    {T : ℝ} (hn : nearCertificate R S (ray u R e) (ray v S e) T)
    {t : ℝ} (ht : 1 < t) (ht' : t ≤ T) :
    S/Real.pi/w t * (∫ s in Ioi 1, row (ray u R e) (ray v S e) t s) ≤ 1589/1600 := by
  obtain ⟨M,a,b,B,ha,hab,hb,hB,hM,hq⟩ := hn
  have hr := ray_regular hc hd he (pot_cont hu) (pot_cont hv)
  exact (row_near_bound (ray_shape hu hc he) (ray_shape hv hd he)
    (edge_ray_cont hu R e) (edge_ray_cont hv S e) hr hd.1 ht ht' hB
    ((cap_slope_budget hu hc he ht ht' hb ha hab).trans hM)).trans hq

end
end Scout072
end
end

end TF075Prior

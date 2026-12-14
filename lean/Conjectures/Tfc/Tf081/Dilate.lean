import Conjectures.Tfc.Tf082SmoothTests.Estimates
import Conjectures.Tfc.Tf086SmoothTests
open MeasureTheory Filter Topology Set TF082Q
open Tf086LocalProof.DotSpherical
namespace TF081
set_option maxHeartbeats 700000 in
theorem ae_dilate {f : ℕ → X → ℝ} {a b : ℕ → ℝ} (hf : ∀ n, TF082.centered (f n))
    (hc : ∀ᵐ x ∂volume, Tendsto (fun n => f n x) atTop (𝓝 (trialBubble x)))
    (ha : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝 1)) :
    ∀ᵐ x ∂volume, Tendsto (fun n => a n * f n (b n • x)) atTop (𝓝 (trialBubble x)) := by
  choose F hF hr using hf
  have he : ∀ᵐ x ∂volume, Tendsto (fun n => F n ‖x‖) atTop (𝓝 (trialBubble x)) := by
    filter_upwards [hc,ae_all_iff.mpr hr] with x hx h
    exact hx.congr' (.of_forall h)
  have hd : ∀ᵐ x ∂volume, ∀ n, 0 < b n → f n (b n • x) = F n ‖b n • x‖ := by
    apply ae_all_iff.mpr
    intro n
    by_cases hn : 0 < b n
    · filter_upwards [(volume : Measure X).quasiMeasurePreserving_smul hn.ne' |>.ae (hr n)]
        with x hx using fun _ => hx
    · exact .of_forall fun _ h => (hn h).elim
  let r := fun k : ℕ => 1/((k:ℝ)+2)
  have hr0 : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ (n:ℝ)+2 by linarith) tendsto_natCast_atTop_atTop)
  have h1 (k : ℕ) : 0 < r k ∧ r k < 1 := by
    unfold r
    exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) k])⟩
  have hp (c : ℕ → ℝ) (h : ∀ k, 0 < c k) : ∀ᵐ x ∂volume, ∀ k,
      Tendsto (fun n => F n ‖c k • x‖) atTop (𝓝 (trialBubble (c k • x))) :=
    ae_all_iff.mpr fun k => (volume : Measure X).quasiMeasurePreserving_smul (h k).ne' |>.ae he
  have hct : Continuous trialBubble := by
    unfold trialBubble Tf086LocalProof.TF082.dilation unitBubble unitProfile bubbleProfile
    fun_prop (disch:= first | positivity | intro x; positivity)
  filter_upwards [hd,hp (fun k => 1+r k) (fun k => by have := (h1 k).1; positivity),
    hp (fun k => 1-r k) (fun k => sub_pos.mpr (h1 k).2)] with x hx hplus hminus
  suffices h : Tendsto (fun n => f n (b n • x)) atTop (𝓝 (trialBubble x)) by
    simpa using ha.mul h
  have hh : Tendsto (fun c : ℝ => trialBubble (c • x)) (𝓝 1) (𝓝 (trialBubble x)) := by
    simpa using (show Continuous (fun c : ℝ => trialBubble (c • x)) by fun_prop).tendsto 1
  apply tendsto_order.2
  constructor
  · intro l hl
    obtain ⟨k,hk⟩ := ((hh.comp (show Tendsto (fun k => 1+r k) atTop (𝓝 1) by
      simpa using tendsto_const_nhds.add hr0)).eventually (lt_mem_nhds hl)).exists
    filter_upwards [(hplus k).eventually (lt_mem_nhds hk), hb.eventually (lt_mem_nhds zero_lt_one),
      hb.eventually (gt_mem_nhds (show 1 < 1+r k by linarith [(h1 k).1]))] with n hn hn' hn''
    rw [hx n hn']
    apply lt_of_lt_of_le hn
    apply hF n (norm_nonneg _) (norm_nonneg _)
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hn'.le,Real.norm_of_nonneg (hn'.trans hn'').le]
    exact mul_le_mul_of_nonneg_right hn''.le (norm_nonneg x)
  · intro l hl
    obtain ⟨k,hk⟩ := ((hh.comp (show Tendsto (fun k => 1-r k) atTop (𝓝 1) by
      simpa using tendsto_const_nhds.sub hr0)).eventually (gt_mem_nhds hl)).exists
    have hp' := sub_pos.mpr (h1 k).2
    filter_upwards [(hminus k).eventually (gt_mem_nhds hk),
      hb.eventually (lt_mem_nhds (show 1-r k < 1 by linarith [(h1 k).1]))] with n hn hn'
    rw [hx n (hp'.trans hn')]
    apply lt_of_le_of_lt _ hn
    apply hF n (norm_nonneg _) (norm_nonneg _)
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hp'.le,Real.norm_of_nonneg (hp'.trans hn').le]
    exact mul_le_mul_of_nonneg_right hn'.le (norm_nonneg x)
end TF081

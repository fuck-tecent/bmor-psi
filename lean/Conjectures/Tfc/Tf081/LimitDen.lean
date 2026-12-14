import Conjectures.Tfc.Tf081.Limit

open MeasureTheory Filter Topology Set TF082Q
open Tf086LocalProof.DotSpherical
noncomputable section
namespace TF081

def loss : ℝ := 4 * (M trialBubble / 2 + 5)
theorem loss_pos : 0 < loss := by
  have hm : 0 ≤ M trialBubble := integral_nonneg fun _ => sq_nonneg _
  unfold loss
  positivity

theorem denEventually (hup : UpperInput) {t r : ℝ} {k e s : ℕ → ℝ}
    {u : ℕ → X → ℝ} {y : ℕ → X}
    (sharp : RadialSharp) (ht : 0 < t) (_ht1 : t ≤ 1)
    (hk : Tendsto k atTop (𝓝 r)) (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (hd : data (t/2) (2*t) k e s u y) :
    ∀ᶠ n in atTop, Real.log (den (k n) (e n) (s n) (profile e u y n)) /
      (k n*(e n)^2) < s n * loss := by
  by_contra h
  obtain ⟨sub,hsub,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  have ha : 0 < t/2 := by positivity
  obtain ⟨j,f,hj,hf,hr,_,_,cap⟩ := hup.rawCap ha hk he hs hd sub hsub
  have hv : J f ≤ J trialBubble := by
    unfold J
    rw [coef]
    exact (sharp f hf hr).1
  have hb : TF082.valid trialBubble :=
    (Tf086LocalProof.TF086transfer.adm_iff _).mp trialBubble_admissible
  have hu := lower_all ha hk he hs hd hb (sub_lt_self _ ht)
  have hn := (hsub.comp hj).tendsto_atTop.eventually hu
  obtain ⟨n,h₁,h₂⟩ := (hn.and (cap _ (lt_add_of_pos_right _ ht))).exists
  have hmin : 1/2 ≤ r := ge_of_tendsto' hk (fun i => (hd i).1)
  have htr : t/r ≤ 2*t := (div_le_iff₀ (by linarith : 0 < r)).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_left hmin ht.le])
  have hm : 0 ≤ M trialBubble := integral_nonneg fun _ => sq_nonneg _
  have hl := mul_le_mul_of_nonneg_right (hd (sub (j n))).2.2.2.2.1 loss_pos.le
  unfold loss at hl
  unfold F at h₁
  simp only [Function.comp_apply] at h₁
  apply hbad (j n)
  unfold loss
  linarith only [h₁,h₂,hv,hl,ht,mul_le_mul_of_nonneg_right htr hm]

end TF081

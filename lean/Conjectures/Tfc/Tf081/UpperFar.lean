import Conjectures.Tfc.Tf081.BudgetPrice
import Conjectures.Tfc.Tf081.UpperGround

/- Adapted from Tf082SmoothTests.GroundProfile and Estimates.
   The interaction order is k*e^2, while the perturbed exponents still use e. -/
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF081
open TF082 TF082.Seq TfcTf000.AlphaZero
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)
open TF082Q (profile)

private lemma clip81 {F : ℕ → X → ℝ} {f : X → ℝ} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hv : valid f)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    ∀ᵐ z ∂μ, Tendsto (fun n => clippedGap (e n) (F n) z) atTop (𝓝 (gap f z)) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hl,
    Measure.quasiMeasurePreserving_snd.ae hl,(gap_int hv).2.1] with z hx hy hz
  have ht : Tendsto (fun n => far (F n) (F n) z) atTop (𝓝 (far f f z)) := by
    unfold far
    by_cases h : 1 ≤ ‖z.1-z.2‖
    · simp only [h,ite_true]; exact (hx.mul hy).div_const _
    · simp [h]
  have hp : Tendsto (fun n => hiFar (e n) (F n) z) atTop (𝓝 (far f f z)) := by
    by_cases h : 1 ≤ ‖z.1-z.2‖
    · have hne := (zero_lt_one.trans_le h).ne'
      have hu := (tendsto_const_nhds (x := ‖z.1-z.2‖)).rpow he (.inl hne)
      simpa only [hiFar,Real.rpow_zero,one_mul] using hu.mul ht
    · simp [hiFar,far,h]
  have hg : Tendsto (fun n => gap (F n) z) atTop (𝓝 (gap f z)) :=
    ((((hx.pow 2).mul (hy.pow 2)).add
      (fee_tendsto (norm_nonneg (z.1-z.2)) hx)).add
      (fee_tendsto (norm_nonneg (z.2-z.1)) hy)).sub ht
  have hg' := (tendsto_const_nhds (x := (0:ℝ))).max ((hg.add ht).sub hp)
  rw [add_sub_cancel_right,max_eq_right hz] at hg'
  exact hg'

theorem farPass {F : ℕ → X → ℝ} {f : X → ℝ} {k e s : ℕ → ℝ} {c C : ℝ}
    (hk : ∀ n, 1/2 ≤ k n) (hk' : ∀ n, k n ≤ 2)
    (hc : 0 < c) (hc1 : c ≤ 1) (he : Tendsto e atTop (𝓝 0)) (hp : ∀ n, 0 < e n)
    (hs : ∀ n, c ≤ s n) (hf : ∀ n, valid (F n)) (hr : ∀ n, decreasing (F n))
    (hv : valid f) (hcap : ∀ n, caps (e n) (s n) (F n))
    (hi : ∀ n, Integrable (hiFar (k n * e n^2) (F n)) μ) (hM : ∀ n, M (F n) ≤ C)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hm : Tendsto (fun n => excess (e n) (s n) (F n)) atTop (𝓝 1))
    (a : ℝ) (ha : (∫ z, fr 1 f z) < a) :
    ∀ᶠ n in atTop, (∫ z, hiFar (k n * e n^2) (F n) z ∂μ) < a := by
  let d := (a - (∫ z, fr 1 f z))/4
  have hdp : 0 < d := by unfold d; linarith
  have hδ : (∫ z, gap f z ∂μ) - d < ∫ z, gap f z ∂μ := sub_lt_self _ hdp
  have hα := order_limit he hk hk'
  have hh := lower_pass (fun n => clippedGap_int (hf n) (hi n)) (gap_int hv).1
    (fun n => .of_forall fun _ => le_max_left _ _) (clip81 hα hv hl) hδ
  have hcost := (ent_limit hf hr hM hl).2.2
  have h₁ := ((he.pow 2).const_mul (12*Real.exp 2)).const_mul σ
  have h₂ := (hm.sub_const 1).const_mul (σ * (96/c^2))
  have hupper := hcost.add (h₁.add h₂)
  simp only [zero_pow (by decide : 2 ≠ 0),sub_self,mul_zero,add_zero] at hupper
  have hsmall : ∀ᶠ n in atTop, 8*e n ≤ c :=
    (he.const_mul 8).eventually_le_const (by linarith)
  filter_upwards [hh,hsmall,hupper.eventually_lt_const
    (show (∫ x, entropyCost (f x)) < (∫ x, entropyCost (f x)) + d by linarith)]
    with n hn hsmall' hu
  obtain ⟨hpi,hpb⟩  := TF081.price_int (hf n) (hcap n) (hp n) hc hc1 (hs n) (hk n) (hk' n) hsmall'
  obtain ⟨hpos,hlt⟩ := order_small (hk n) (hk' n) (hp n) (by linarith only [hsmall',hc1])
  obtain ⟨hsi,hsn,hse⟩ := slack_int hpos.le hlt.le (hf n) hpi (hi n)
  have hsl := integral_mono_ae (clippedGap_int (hf n) (hi n)) hsi
    (hsn.mono fun _ hz => clippedGap_le hpos.le hz)
  have hlow := hn.trans_le hsl
  have hhigh := hpb.trans_lt hu
  rw [hse,(gap_int hv).2.2] at hlow
  unfold d at hlow hhigh
  linarith only [hlow,hhigh,ha]

end TF081

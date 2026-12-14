import Conjectures.Tfc.Tf081.CompactBase
import Conjectures.Tfc.Tf081.CompactWindow
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Tfc.Tf086SmoothTests.Upstream.Compactness by
kamyururi (KamyuRuri), PR 10170, adapted there by mili-ux for TF086.
Here each member of the sequence has its own kernel.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
open Tf086LocalProof.TF086compact
noncomputable section
namespace TF081
private theorem point_kernel {a b c d u v r : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hur : u ≤ r) :
    u * (a - c)^2 - 2 * (a - c) * (u*b - u*d) ≤
      2 * (v * (a - b) * (a - b) + r * (c - d) * (c - d)) := by
  nlinarith only [mul_nonneg hu (sq_nonneg (b - d)),
    mul_le_mul_of_nonneg_right huv (sq_nonneg (a-b)),
    mul_le_mul_of_nonneg_right hur (sq_nonneg (c-d)),
    mul_nonneg hu (sq_nonneg ((a-b)+(c-d)))]

private theorem coerce {w f h : ℝ → ℝ} (hm : Measurable w) (hi : Integrable w volume)
    (hw : MemLp w 2 volume) {a b : ℝ}
    (hk : ∀ s, 0 ≤ w s ∧ w s ≤ K a s / a) (hk' : ∀ s, 0 ≤ w s ∧ w s ≤ K b s / b)
    (hf : MemLp f 2 volume) (hh : MemLp h 2 volume)
    (ef : Integrable (Ek a f) ν) (eh : Integrable (Ek b h) ν)
    (hd : Integrable (D w f h) volume) :
    ((∫ s, w s) - 1) * (∫ x, (ρ x * f x - ρ x * h x)^2) ≤
      2 * ((∫ z, Ek a f z ∂ν) + (∫ z, Ek b h z ∂ν)) + ∫ x, D w f h x := by
  have hi' : Integrable (fun x => (ρ x * f x - ρ x * h x)^2) volume :=
    ((weight_mem hf).sub (weight_mem hh)).integrable_sq
  have hj : Integrable (fun x => (∫ y, Ek a f (x,y)) + (∫ y, Ek b h (x,y))) volume :=
    ef.integral_prod_left.add eh.integral_prod_left
  rw [← integral_const_mul, integral_prod (Ek a f) ef, integral_prod (Ek b h) eh,
      ← integral_add ef.integral_prod_left eh.integral_prod_left,
      ← integral_const_mul,
      ← integral_add (hj.const_mul 2) hd]
  apply integral_mono_ae (hi'.const_mul _) (((ef.integral_prod_left.add
    eh.integral_prod_left).const_mul 2).add hd)
  filter_upwards [ef.prod_right_ae, eh.prod_right_ae] with x hfx hhx
  let g := f x - h x
  let q := conv w f x - conv w h x
  let L := ∫ s, w s
  let J := 2 * ((∫ y, Ek a f (x,y)) + (∫ y, Ek b h (x,y)))
  have hJ : 0 ≤ J := by
    have hp (s : ℝ) (hs : ∀ r, 0 ≤ w r ∧ w r ≤ K s r / s) (u : ℝ → ℝ) :
        0 ≤ (∫ y, Ek s u (x,y)) :=
      integral_nonneg fun y => by
        rw [Ek,mul_assoc]
        exact mul_nonneg ((hs _).1.trans (hs _).2) (mul_self_nonneg _)
    exact mul_nonneg (by norm_num) (add_nonneg (hp a hk _) (hp b hk' _))
  have hrow : L * g ^ 2 - 2 * g * q ≤ J := by
    have hf' : Integrable (fun y => w (x-y) * f y) volume := (row_mem hm hw x).integrable_mul hf
    have hh' : Integrable (fun y => w (x-y) * h y) volume := (row_mem hm hw x).integrable_mul hh
    have hsub : Integrable (fun y => w (x-y) * f y - w (x-y) * h y) volume := hf'.sub hh'
    unfold L q J conv
    rw [← integral_sub_left_eq_self w volume x, ← integral_mul_const,
      ← integral_sub hf' hh', ← integral_const_mul, ← integral_sub ((hi.comp_sub_left x).mul_const _)
        (hsub.const_mul _), ← integral_add hfx hhx, ← integral_const_mul]
    refine integral_mono (((hi.comp_sub_left x).mul_const _).sub (hsub.const_mul _))
      ((hfx.add hhx).const_mul 2) (fun y => ?_)
    exact point_kernel (a := f x) (b := f y) (c := h x) (d := h y)
      (hk (x-y)).1 (hk (x-y)).2 (hk' (x-y)).2
  have hb : (L - 1) * g^2 ≤ J + q^2 := by nlinarith [sq_nonneg (g-q)]
  have hp := ρ_pos x
  have hl := ρ_le x
  have h2 : (ρ x)^2 ≤ ρ x := by nlinarith
  change (L - 1) * (ρ x * f x - ρ x * h x)^2 ≤ J + ρ x * q^2
  rw [← mul_sub, mul_pow, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hb (sq_nonneg (ρ x))).trans (by
    rw [mul_add]
    exact add_le_add (mul_le_of_le_one_left hJ (h2.trans hl))
      (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)))

theorem kernelCauchy {a : ℕ → ℝ} (hap : ∀ n, 0<a n ∧ a n<1)
    (hat : Tendsto a atTop (𝓝 0)) {H : ℕ → ℝ → ℝ} {B M : ℝ}
    (hH : ∀ n, MemLp (H n) 2 volume) (hB : ∀ n, (∫ x, (H n x)^2) ≤ B)
    (hE : ∀ n, Integrable (Ek (a n) (H n)) ν) (hM : ∀ n, (∫ z, Ek (a n) (H n) z ∂ν) ≤ M)
    (hweak : ∀ v : ℝ → ℝ, MemLp v 2 volume →
      ∃ L : ℝ, Tendsto (fun n => ∫ x, v x * H n x) atTop (𝓝 L)) :
    CauchySeq (fun n => (weight_mem (hH n)).toLp _) := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let R := 1 + (4 * |M| + 1) / ε^2
  have hR : 1 < R := by unfold R; exact lt_add_of_pos_right _ (by positivity)
  obtain ⟨w, hm, hi, hw, hwR, hk⟩ := window hap hat R (by linarith)
  obtain ⟨hd, ht⟩ := D_vanish hm hw hH hB hweak
  have hf : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have hg : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  filter_upwards [hf.eventually hk,hg.eventually hk,ht.eventually (gt_mem_nhds zero_lt_one)] with p hp1 hp2 hp
  change (∫ x, D w (H p.1) (H p.2) x) < 1 at hp
  have h := coerce hm hi hw hp1 hp2 (hH p.1) (hH p.2) (hE p.1) (hE p.2) (hd p.1 p.2)

  have hs : (R - 1) * ε^2 = 4 * |M| + 1 := by
    unfold R
    rw [add_sub_cancel_left, div_mul_cancel₀ _ (by positivity)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  rw [dist_eq_norm, ← MemLp.toLp_sub, l2sq]
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hR.le)
  rw [hs]
  refine (le_trans (mul_le_mul_of_nonneg_right (sub_le_sub hwR le_rfl)
    (integral_nonneg (fun x => sq_nonneg _))) h).trans_lt ?_
  linarith [hM p.1, hM p.2, le_abs_self M]

private theorem local_weight {I : Set ℝ} (hI : MeasurableSet I) {R : ℝ}
    (hR : ∀ x ∈ I, |x| ≤ R) {f : ℝ → ℝ} (hf : MemLp (fun x => ρ x * f x) 2 volume) :
    MemLp (I.indicator f) 2 volume := by
  have hm : AEStronglyMeasurable f volume := by
    have he : f = (fun x => (ρ x * f x) / ρ x) := by
      funext x
      rw [mul_comm, mul_div_cancel_right₀ _ (ρ_pos x).ne']
    rw [he]
    exact (hf.aemeasurable.div ρ_cont.measurable.aemeasurable).aestronglyMeasurable
  refine (hf.const_mul (Real.exp R)).mono (hm.indicator hI) (.of_forall fun x => ?_)
  by_cases hi : x ∈ I
  · rw [indicator_of_mem hi, ← mul_assoc, norm_mul, Real.norm_eq_abs (Real.exp R * ρ x), abs_of_pos
      (mul_pos (Real.exp_pos _) (ρ_pos _))]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    rw [ρ, ← Real.exp_add, Real.one_le_exp_iff]
    linarith [hR x hi]
  · rw [indicator_of_notMem hi, norm_zero]
    exact norm_nonneg _

private theorem local_restore {H : ℕ → ℝ → ℝ} {h : ℝ → ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) {R : ℝ} (hR : ∀ x ∈ I, |x| ≤ R)
    (hH : ∀ n, MemLp (fun x => ρ x * H n x) 2 volume)
    (hh : MemLp (fun x => ρ x * h x) 2 volume)
    (ht : Tendsto (fun n => (hH n).toLp _) atTop (𝓝 (hh.toLp _))) :
    Tendsto (fun n => ∫ x in I, (H n x - h x)^2) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x in I, (H n x)^2) atTop (𝓝 (∫ x in I, (h x)^2)) := by
  have hi (n : ℕ) := local_weight hI hR (hH n)
  have hj := local_weight hI hR hh
  have hb (n : ℕ) : dist ((hi n).toLp _) (hj.toLp _) ≤
      Real.exp R * dist ((hH n).toLp _) (hh.toLp _) := by
    rw [dist_eq_norm, dist_eq_norm, ← Real.norm_of_nonneg (Real.exp_pos R).le, ← norm_smul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub ((hi n).toLp _) (hj.toLp _), (hi n).coeFn_toLp,
      hj.coeFn_toLp, Lp.coeFn_smul (Real.exp R) ((hH n).toLp _ - hh.toLp _),
      Lp.coeFn_sub ((hH n).toLp _) (hh.toLp _), (hH n).coeFn_toLp, hh.coeFn_toLp]
      with x hx hy hz ht' ha hb hc
    rw [hx, ht', Pi.sub_apply, Pi.smul_apply, ha, Pi.sub_apply, hy, hz, hb, hc, smul_eq_mul]
    by_cases hx' : x ∈ I
    · rw [indicator_of_mem hx', indicator_of_mem hx', ← mul_sub, ← mul_assoc,
        norm_mul, Real.norm_eq_abs (Real.exp R * ρ x), abs_of_pos (mul_pos (Real.exp_pos _) (ρ_pos _))]
      refine le_mul_of_one_le_left (norm_nonneg _) ?_
      rw [ρ, ← Real.exp_add, Real.one_le_exp_iff]
      linarith [hR x hx']
    · rw [indicator_of_notMem hx', indicator_of_notMem hx', sub_self, norm_zero]
      exact norm_nonneg _
  have ht' : Tendsto (fun n => (hi n).toLp _) atTop (𝓝 (hj.toLp _)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hu := (tendsto_iff_dist_tendsto_zero.mp ht).const_mul (Real.exp R)
    rw [mul_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => dist_nonneg) hb
  have hs {f : ℝ → ℝ} (hf : MemLp (I.indicator f) 2 volume) :
      ‖hf.toLp _‖ ^ 2 = ∫ x in I, (f x)^2 := by
    rw [l2sq, ← integral_indicator hI]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ I <;> simp [hx]
  constructor
  · have hu := ((tendsto_iff_dist_tendsto_zero.mp ht').pow 2)
    rw [zero_pow (by decide : 2 ≠ 0)] at hu
    refine hu.congr' (.of_forall fun n => ?_)
    dsimp only
    rw [dist_eq_norm, ← MemLp.toLp_sub, l2sq, ← integral_indicator hI]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ I <;> simp [hx]
  · have hu := ht'.norm.pow 2
    rw [hs hj] at hu
    exact hu.congr' (.of_forall fun n => hs (hi n))

private theorem limit_bound {H : ℕ → ℝ → ℝ} {B : ℝ} {h : ℝ → ℝ}
    (hH : ∀ n, MemLp (H n) 2 volume) (hB : ∀ n, (∫ x, (H n x)^2) ≤ B)
    (ht : ∀ᵐ x ∂volume, Tendsto (fun n => H n x) atTop (𝓝 (h x))) :
    MemLp h 2 volume ∧ (∫ x, (h x)^2) ≤ B := by
  have hB' := (integral_nonneg (fun x => sq_nonneg (H 0 x))).trans (hB 0)
  have hm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hH n).aestronglyMeasurable) ht
  have hb : (∫⁻ x, ENNReal.ofReal ((h x)^2)) ≤ ENNReal.ofReal B := by
    calc
      _ = (∫⁻ x, liminf (fun n => ENNReal.ofReal ((H n x)^2)) atTop) := by
        apply lintegral_congr_ae
        filter_upwards [ht] with x hx using (ENNReal.tendsto_ofReal (hx.pow 2)).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal ((H n x)^2)) atTop :=
        lintegral_liminf_le' (fun n => (hH n).integrable_sq.aemeasurable.ennreal_ofReal)
      _ ≤ ENNReal.ofReal B := by
        refine liminf_le_of_frequently_le (Eventually.frequently (.of_forall fun n => ?_))
        change (∫⁻ x, ENNReal.ofReal ((H n x)^2)) ≤ _
        rw [← ofReal_integral_eq_lintegral_ofReal (hH n).integrable_sq
          (.of_forall fun _ => sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hB n)
  have hp : 0 ≤ᵐ[volume] (fun x => (h x)^2) := .of_forall fun _ => sq_nonneg _
  have hi : Integrable (fun x => (h x)^2) volume :=
    ⟨hm.pow 2, (hasFiniteIntegral_iff_ofReal hp).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp] at hb
  exact ⟨(memLp_two_iff_integrable_sq hm).mpr hi, (ENNReal.ofReal_le_ofReal_iff hB').mp hb⟩

/-- Local compactness of the maximal Mellin kinetic form. One and the same
subsequence converges a.e. on the line and strongly on every bounded window.
The limit may lose mass at infinity. -/
theorem localCompact {a : ℕ → ℝ} (hap : ∀ n, 0<a n ∧ a n<1)
    (hat : Tendsto a atTop (𝓝 0)) {H : ℕ → ℝ → ℝ} {B M : ℝ}
    (hH : ∀ n, MemLp (H n) 2 volume) (hB : ∀ n, (∫ x, (H n x)^2) ≤ B)
    (hE : ∀ n, Integrable (Ek (a n) (H n)) ν) (hM : ∀ n, (∫ z, Ek (a n) (H n) z ∂ν) ≤ M) :
    ∃ (φ : ℕ → ℕ) (h : ℝ → ℝ), StrictMono φ ∧ MemLp h 2 volume ∧ (∫ x, (h x)^2) ≤ B ∧
      (∀ᵐ x ∂volume, Tendsto (fun n => H (φ n) x) atTop (𝓝 (h x))) ∧
      ∀ I : Set ℝ, MeasurableSet I → ∀ R : ℝ, (∀ x ∈ I, |x| ≤ R) →
        Tendsto (fun n => ∫ x in I, (H (φ n) x - h x)^2) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ x in I, (H (φ n) x)^2) atTop (𝓝 (∫ x in I, (h x)^2)) := by
  obtain ⟨σ, hs, hw⟩ := weak_extract hH hB
  let A := fun n => H (σ n)
  have ha (n : ℕ) : MemLp (fun x => ρ x * A n x) 2 volume := weight_mem (hH (σ n))
  have hc : CauchySeq (fun n => (ha n).toLp _) :=
    kernelCauchy (a:=a ∘ σ) (fun n => hap _) (hat.comp hs.tendsto_atTop) (H := A) (fun n => hH (σ n)) (fun n => hB (σ n))
      (fun n => hE (σ n)) (fun n => hM (σ n)) hw
  obtain ⟨u, ht⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨τ, htau, hae⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  let h := fun x => u x / ρ x
  have he : (fun x => ρ x * h x) = (u : ℝ → ℝ) := by
    funext x
    exact mul_div_cancel₀ _ (ρ_pos x).ne'
  have hi : MemLp (fun x => ρ x * h x) 2 volume := by rw [he]; exact Lp.memLp u
  have hu : hi.toLp _ = u := by
    apply Lp.ext
    exact hi.coeFn_toLp.trans (EventuallyEq.of_eq he)
  have hh : ∀ᵐ x ∂volume, Tendsto (fun n => H ((σ ∘ τ) n) x) atTop (𝓝 (h x)) := by
    have he' : ∀ᵐ x ∂volume, ∀ n, ((ha n).toLp _ : Y) x = ρ x * A n x :=
      ae_all_iff.mpr fun n => (ha n).coeFn_toLp
    filter_upwards [hae, he'] with x hx hxe
    refine (hx.div_const (ρ x)).congr' (.of_forall fun n => ?_)
    change ((ha (τ n)).toLp _ : Y) x / ρ x = A (τ n) x
    rw [hxe, mul_comm, mul_div_cancel_right₀ _ (ρ_pos x).ne']
  obtain ⟨hl, hlb⟩ := limit_bound (H := H ∘ (σ ∘ τ)) (fun n => hH _) (fun n => hB _) hh
  refine ⟨σ ∘ τ, h, hs.comp htau, hl, hlb, hh, ?_⟩
  intro I hI R hR
  apply local_restore (H := A ∘ τ) hI hR (fun n => ha (τ n)) hi
  rw [hu]
  exact ht.comp htau.tendsto_atTop

end TF081
end

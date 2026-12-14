import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYMixedGridBound
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMHomogeneousBounds
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMSiegelLattice

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardMixedKernel

open NumberField Filter Topology CMGold
open scoped ContDiff Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K]

def shapeProduct (x : Arch K) : ℝ := ∏ v, ‖x v‖ ^ v.mult

theorem shapeProduct_pos {x : Arch K} (hx : ∀ v, x v ≠ 0) : 0 < shapeProduct x :=
  Finset.prod_pos fun v _ => pow_pos (norm_pos_iff.mpr (hx v)) _

theorem shapeProduct_smul (r : ℝ) (x : Arch K) :
    shapeProduct (r • x) = |r|^deg K * shapeProduct x := by
  simp only [shapeProduct, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, deg_eq]

theorem contDiffAt_shapeProduct {x : Arch K} (hx : ∀ v, x v ≠ 0) :
    ContDiffAt ℝ ∞ shapeProduct x := by
  unfold shapeProduct
  apply contDiffAt_prod
  intro v _
  exact ((contDiff_apply ℝ (fun _ : InfinitePlace K => ℂ) v).contDiffAt.norm ℝ (hx v)).pow _

def shapeKernel (s : ℂ) (x : Arch K) : ℂ :=
  ((Real.smoothTransition (2 * shapeEnergy x - 1) * shape x : ℝ) : ℂ) *
    Complex.exp (((Real.log (shapeProduct x)) : ℂ) * (-s))

theorem shapeKernel_zero (s : ℂ) : shapeKernel s (0 : Arch K) = 0 := by
  rw [shapeKernel, shape_zero, mul_zero, Complex.ofReal_zero, zero_mul]

theorem differentiable_shapeKernel (x : Arch K) :
    Differentiable ℂ (fun s => shapeKernel s x) := by
  unfold shapeKernel
  exact (differentiable_const _).mul ((differentiable_const _).mul differentiable_neg).cexp

theorem shapeKernel_eq_of_one_le {x : Arch K} (hx : 1 ≤ ‖x‖) (s : ℂ) :
    shapeKernel s x =
      (shape x : ℂ) * Complex.exp (((Real.log (shapeProduct x)) : ℂ) * (-s)) := by
  have hclip : Real.smoothTransition (2*shapeEnergy x-1) = 1 :=
    Real.smoothTransition.one_of_one_le (by
      linarith only [pi_norm_sq_le_shapeEnergy x,one_le_pow₀ hx (n:=2)])
  rw [shapeKernel,hclip,one_mul]

private theorem shape_emb_one_le {z : 𝓞 K} (hz : z ≠ 0) : 1 ≤ ‖emb z‖ := by
  have hn : 1 ≤ (nrm z : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt nrm_eq_zero.mp hz)
  by_contra! h
  have hlt : (∏ v, ‖emb z v‖ ^ v.mult) < ∏ _v : InfinitePlace K, (1 : ℝ) :=
    Finset.prod_lt_prod_of_nonempty₀
      (fun i _ => pow_pos (norm_pos_iff.mpr (emb_ne_zero hz i)) _)
      (fun i _ => pow_lt_one₀ (norm_nonneg _) ((norm_le_pi_norm (emb z) i).trans_lt h)
        InfinitePlace.mult_ne_zero) Finset.univ_nonempty
  rw [prod_norm_emb, Finset.prod_const_one] at hlt
  exact hn.not_gt hlt

theorem shapeKernel_emb (s : ℂ) {z : 𝓞 K} (hz : z ≠ 0) :
    shapeKernel s (emb z) = (shape (emb z) : ℂ) * (nrm z : ℂ)^(-s) := by
  have hn : (nrm z : ℂ) ≠ 0 := by exact_mod_cast mt nrm_eq_zero.mp hz
  rw [shapeKernel_eq_of_one_le (shape_emb_one_le hz), shapeProduct, prod_norm_emb,
    Complex.ofReal_log (by positivity), Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero hn]

theorem shapeKernel_emb_all (s : ℂ) (z : 𝓞 K) :
    shapeKernel s (emb z) = (shape (emb z) : ℂ) * (nrm z : ℂ)^(-s) := by
  by_cases hz : z = 0
  · rw [hz,emb_zero,shapeKernel_zero,shape_zero,Complex.ofReal_zero,zero_mul]
  exact shapeKernel_emb s hz

theorem shapeKernel_scale (s : ℂ) (r : ℝ) (hr : 1 ≤ r) (x : Arch K) (hx : 1 < ‖x‖) :
    shapeKernel s (r • x) = (((r ^ deg K : ℝ) : ℂ) ^ (-s)) * shapeKernel s x := by
  have hr0 := zero_lt_one.trans_le hr
  have hh : 1 ≤ ‖r • x‖ := by
    rw [norm_smul_of_nonneg hr0.le]
    exact one_le_mul_of_one_le_of_one_le hr hx.le
  rw [shapeKernel_eq_of_one_le hh, shapeKernel_eq_of_one_le hx.le, shape_smul hr0]
  by_cases h : ∀ v, x v ≠ 0
  · have hr' := pow_pos hr0 (deg K)
    rw [shapeProduct_smul,abs_of_pos hr0, Real.log_mul hr'.ne' (shapeProduct_pos h).ne', Complex.ofReal_add,
      Complex.ofReal_log hr'.le, add_mul, Complex.exp_add,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr'.ne')]
    ring
  push Not at h
  obtain ⟨_, hv⟩ := h
  rw [shape_of_zero hv,Complex.ofReal_zero,zero_mul,zero_mul,mul_zero]

theorem contDiff_uncurry_shapeKernel (K : Type) [Field K] [NumberField K] :
    ContDiff ℝ ∞ (Function.uncurry (shapeKernel (K := K))) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨s,x⟩
  by_cases hx : x = 0
  · subst x
    have hc : ContinuousAt (fun p : ℂ × Arch K => shapeEnergy p.2) (s,0) :=
      ((contDiff_shapeEnergy K).continuous.comp continuous_snd).continuousAt
    have hlt : shapeEnergy (0 : Arch K) < 1/2 := by rw [shapeEnergy_zero]; norm_num
    refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually (gt_mem_nhds hlt)] with p hp
    have hzero : Real.smoothTransition (2*shapeEnergy p.2-1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith only [hp])
    rw [Function.uncurry_apply_pair,shapeKernel,hzero,zero_mul,Complex.ofReal_zero,zero_mul]
  by_cases h : ∀ v, x v ≠ 0
  · have hc : ContDiffAt ℝ ∞ (fun p : ℂ × Arch K =>
        Real.smoothTransition (2*shapeEnergy p.2-1) * shape p.2) (s,x) := by
      have he : ContDiffAt ℝ ∞ (fun p : ℂ × Arch K => 2*shapeEnergy p.2-1) (s,x) :=
        (contDiffAt_const.mul ((contDiff_shapeEnergy K).contDiffAt.comp _ contDiffAt_snd)).sub
          contDiffAt_const
      exact (Real.smoothTransition.contDiffAt.comp _ he).mul
        ((MaynardMixedShape.contDiffAt_shape hx).comp (f := fun p : ℂ × Arch K => p.2) (s,x) contDiffAt_snd)
    have hl : ContDiffAt ℝ ∞ (fun p : ℂ × Arch K => Real.log (shapeProduct p.2)) (s,x) :=
      ((contDiffAt_shapeProduct h).log (shapeProduct_pos h).ne').comp
        (f := fun p : ℂ × Arch K => p.2) (s,x) contDiffAt_snd
    have hneg : ContDiffAt ℝ ∞ (fun p : ℂ × Arch K => -p.1) (s,x) := contDiffAt_fst.neg
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ hc).mul
      (((Complex.ofRealCLM.contDiff.contDiffAt.comp _ hl).mul hneg).cexp)
  push Not at h
  obtain ⟨_,hv⟩ := h
  have heq : (fun p : ℂ × Arch K => shape p.2) =ᶠ[𝓝 (s,x)] fun _ => 0 :=
    (shape_eventually_zero hx hv).comp_tendsto continuous_snd.continuousAt
  refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [heq] with p hp
  rw [Function.uncurry_apply_pair,shapeKernel,hp,mul_zero,Complex.ofReal_zero,zero_mul]

theorem contDiff_shapeKernel (s : ℂ) : ContDiff ℝ ∞ (shapeKernel (K := K) s) :=
  (contDiff_uncurry_shapeKernel K).comp (f := fun x : Arch K => (s,x))
    (contDiff_const.prodMk contDiff_id)

theorem shapeKernel_deriv_bound (K : Type) [Field K] [NumberField K] (k : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 0 < s.re → ‖s‖ ≤ R → ∀ x : Arch K,
      ‖iteratedFDeriv ℝ k (shapeKernel s) x‖ ≤ C * (1 + ‖x‖)^(-((deg K : ℝ) * s.re + k)) :=
  homogeneous_deriv_bound (contDiff_uncurry_shapeKernel K) (deg K) k shapeKernel_scale R

theorem shapeKernel_deriv_compact (K : Type) [Field K] [NumberField K]
    (S : Set ℂ) (hS : IsCompact S) (hpos : ∀ s ∈ S, 0 < s.re) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ s ∈ S, ∀ x : Arch K,
      ‖iteratedFDeriv ℝ (deg K) (shapeKernel s) x‖ ≤ C * (1 + ‖x‖)^(-(deg K:ℝ)-σ) :=
  compact_deriv_bound (deg_pos K) (shapeKernel_deriv_bound K (deg K)) S hS hpos

theorem summable_shapeKernel (K : Type) [Field K] [NumberField K] (s : ℂ) (hs : 1 < s.re) :
    Summable (fun z : 𝓞 K => shapeKernel s (emb z)) := by
  obtain ⟨C,_,hb⟩ := shapeKernel_deriv_bound K 0 ‖s‖
  have hd : 0 < (deg K:ℝ) := by exact_mod_cast deg_pos K
  have hr : -((deg K:ℝ)*s.re) < -(deg K:ℝ) := by nlinarith
  refine Summable.of_norm_bounded ((summable_one_add_norm_emb_rpow K hr).mul_left C) fun z => ?_
  simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero] using
    hb s (zero_lt_one.trans hs) le_rfl (emb z)

end
end MaynardMixedKernel

namespace MaynardPeriodic

open NumberField CMGold Filter Topology
open Finset hiding tsum_subtype
open scoped ContDiff Classical nonZeroDivisors

noncomputable section

structure Kernel (K : Type) [Field K] [NumberField K] where
  g : ℂ → Arch K → ℂ
  hol : ∀ x, Differentiable ℂ fun s => g s x
  smooth : ∀ s, ContDiff ℝ ∞ (g s)
  bound : ∀ S : Set ℂ, IsCompact S → (∀ s ∈ S, 0 < s.re) →
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ s ∈ S, ∀ x : Arch K,
      ‖iteratedFDeriv ℝ (deg K) (g s) x‖ ≤ C * (1 + ‖x‖)^(-(deg K : ℝ) - σ)
  summable : ∀ s : ℂ, 1 < s.re → Summable (fun z : 𝓞 K => g s (emb z))

variable {K : Type} [Field K] [NumberField K] {A : Type*} [Fintype A]

omit [NumberField K] in
private theorem weighted_sum {w f : 𝓞 K → ℂ} {B : ℝ}
    (hw : ∀ x, ‖w x‖ ≤ B) (hf : Summable f) : Summable (fun x => w x * f x) := by
  refine Summable.of_norm_bounded (hf.norm.mul_left B) fun x => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hw x) (norm_nonneg _)

omit [NumberField K] in
private theorem translated_sum_zero {w f : 𝓞 K → ℂ} {B : ℝ}
    (hw : ∀ x, ‖w x‖ ≤ B) (rep : A → 𝓞 K) (hz : ∀ x, (∑ i, w (x - rep i)) = 0)
    (hf : Summable f) : (∑ i, ∑' x, w x * f (x + rep i)) = 0 := by
  have ht (i : A) : (∑' x, w x * f (x + rep i)) = ∑' x, w (x - rep i) * f x := by
    simpa using (Equiv.addRight (rep i)).tsum_eq (fun x => w (x-rep i)*f x)
  have hs (i : A) : Summable fun x => w (x-rep i) * f x :=
    weighted_sum (w := fun x => w (x - rep i)) (fun _ => hw _) hf
  simp_rw [ht]
  rw [← Summable.tsum_finsetSum fun i _ => hs i]
  simp_rw [← Finset.sum_mul, hz, zero_mul, tsum_zero]

private theorem many_shift_sum {w : 𝓞 K → ℂ} {B : ℝ}
    (hw : ∀ x, ‖w x‖ ≤ B) (rep : A → 𝓞 K) (hz : ∀ x, (∑ i, w (x - rep i)) = 0)
    {g : Arch K → ℂ} (hg : Summable (fun x => g (emb x))) (n : ℕ) :
    ∑' x, w x * manyDiff (fun i => emb (rep i)) n g (emb x) =
      (Fintype.card A:ℂ)^n * ∑' x, w x * g (emb x) := by
  induction n generalizing g with
  | zero => simp [manyDiff]
  | succ n ih =>
    have hs (i : A) : Summable fun x => g (emb (x + rep i)) :=
      hg.comp_injective (Equiv.addRight (rep i)).injective
    have hd : Summable (fun x => shiftDiff (fun i => emb (rep i)) g (emb x)) := by
      simp only [shiftDiff, ← emb_add]
      exact summable_sum fun i _ => hg.sub (hs i)
    rw [manyDiff, ih hd, pow_succ, mul_assoc]
    congr 1
    have h₀ := weighted_sum hw hg
    have h₁ (i : A) := weighted_sum hw (hs i)
    simp only [shiftDiff, ← emb_add, Finset.mul_sum, mul_sub]
    rw [Summable.tsum_finsetSum fun i _ => h₀.sub (h₁ i)]
    simp_rw [fun i => h₀.tsum_sub (h₁ i)]
    rw [sum_sub_distrib, translated_sum_zero hw rep hz hg, sub_zero,
      sum_const, card_univ, nsmul_eq_mul]

theorem continuation_of_shifts [Nonempty A] (g : Kernel K) (w : 𝓞 K → ℂ)
    {B : ℝ} (hw : ∀ x, ‖w x‖ ≤ B) (rep : A → 𝓞 K)
    (hz : ∀ x, (∑ i, w (x - rep i)) = 0) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → F s = ∑' x, w x * g.g s (emb x) := by
  let v := fun i => emb (rep i)
  let N := (Fintype.card A:ℂ)^deg K
  have hN : N ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  let T := fun (x : 𝓞 K) (s : ℂ) => w x * manyDiff v (deg K) (g.g s) (emb x)
  have ha (x : 𝓞 K) : Differentiable ℂ (T x) :=
    (differentiable_const _).mul (differentiable_manyDiff v (deg K) g.hol (emb x))
  have hd : DifferentiableOn ℂ (fun s => ∑' x, T x s) {s : ℂ | 0 < s.re} := by
    intro z hz'
    change 0 < z.re at hz'
    let S := Metric.closedBall z (z.re / 2)
    have hS (s : ℂ) (hs : s ∈ S) : 0 < s.re := by
      have h := Complex.re_le_norm (z-s)
      rw [Complex.sub_re, norm_sub_rev, ← dist_eq_norm_sub] at h
      linarith only [h,Metric.mem_closedBall.mp hs,hz']
    obtain ⟨C,σ,hC,hσ,hb⟩ := g.bound S (isCompact_closedBall _ _) hS
    have hr : -(deg K:ℝ) - σ < -(deg K:ℝ) := by linarith only [hσ]
    obtain ⟨D,hD,hd⟩ := manyDiff_bound v (deg K)
      (hr.le.trans (neg_nonpos.mpr (Nat.cast_nonneg _))) hC.le
    let U := Metric.ball z (z.re / 2)
    have hs := (summable_one_add_norm_emb_rpow K hr).mul_left (B*D)
    have he (x : 𝓞 K) (s : ℂ) (h : s ∈ U) :
        ‖T x s‖ ≤ B*D*(1+‖emb x‖)^(-(deg K:ℝ)-σ) := by
      dsimp only [T]
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (hw x)
        (hd _ (g.smooth s) (hb s (Metric.ball_subset_closedBall h)) (emb x))
        (norm_nonneg _) ((norm_nonneg _).trans (hw x))
    have hsum := Complex.differentiableOn_tsum_of_summable_norm hs
      (fun x => (ha x).differentiableOn) Metric.isOpen_ball he
    exact (hsum.differentiableAt (Metric.ball_mem_nhds _ (half_pos hz'))).differentiableWithinAt
  refine ⟨fun s => N⁻¹ * ∑' x, T x s, (differentiableOn_const _).mul hd, ?_⟩
  intro s hs
  exact (congrArg (N⁻¹ * ·) (many_shift_sum hw rep hz (g.summable s hs) (deg K))).trans
    (inv_mul_cancel_left₀ hN _)

theorem periodic_continuation [AddCommGroup A] (g : Kernel K)
    (π : 𝓞 K →+ A) (hπ : Function.Surjective π) (w : A → ℂ) (hw : ∑ i, w i = 0) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → F s = ∑' x, w (π x) * g.g s (emb x) := by
  choose rep hrep using hπ
  have hb (x : 𝓞 K) : ‖w (π x)‖ ≤ ∑ i, ‖w i‖ :=
    single_le_sum (f:=fun i => ‖w i‖) (fun _ _ => norm_nonneg _) (mem_univ _)
  exact continuation_of_shifts g (fun x => w (π x)) hb rep (fun x =>
    (Fintype.sum_equiv (Equiv.subLeft (π x)) _ w fun i => by
      simp only [map_sub,hrep,Equiv.subLeft_apply]).trans hw)

theorem sublattice_continuation (g : Kernel K) (J : (Ideal (𝓞 K))⁰) :
    ∃ E : ℂ → ℂ, DifferentiableOn ℂ E {s : ℂ | 0 < s.re} ∧ ∀ s : ℂ, 1 < s.re →
      E s = (J.val.absNorm:ℂ) * (∑' x : ↥J.val, g.g s (emb x.val)) -
        ∑' x : 𝓞 K, g.g s (emb x) := by
  let A := 𝓞 K ⧸ J.val
  let : Finite A := Ring.HasFiniteQuotients.finiteQuotient (nonZeroDivisors.coe_ne_zero J)
  let : Fintype A := Fintype.ofFinite _
  let π : 𝓞 K →+ A := (Ideal.Quotient.mk J.val).toAddMonoidHom
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  let w (u : A) : ℂ := (if u = 0 then (J.val.absNorm:ℂ) else 0) - 1
  have hw : ∑ u, w u = 0 := by
    unfold w
    rw [Finset.sum_sub_distrib]
    rw [Fintype.sum_ite_eq' 0 (fun _ => (J.val.absNorm:ℂ)),sum_const,card_univ,nsmul_one]
    have hcard : J.val.absNorm = Fintype.card A := by
      rw [Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card]
    rw [hcard,sub_self]
  obtain ⟨E,hd,he⟩ := periodic_continuation g π hπ w hw
  refine ⟨E,hd,fun s hs => ?_⟩
  let f (x : 𝓞 K) := g.g s (emb x)
  let U : Set (𝓞 K) := J.val
  have hterm (x : 𝓞 K) : w (π x)*f x = (J.val.absNorm:ℂ)*U.indicator f x - f x := by
    have hzero : π x = 0 ↔ x ∈ U := Ideal.Quotient.eq_zero_iff_mem
    simp only [w, Set.indicator_apply,hzero]
    split <;> ring
  have hf : Summable f := g.summable s hs
  rw [he s hs]
  change (∑' x, w (π x) * f x) = (J.val.absNorm:ℂ) * (∑' x : U, f x.val) - ∑' x, f x
  simp_rw [hterm]
  rw [Summable.tsum_sub ((hf.indicator U).mul_left _) hf,tsum_mul_left,tsum_subtype]

end
end MaynardPeriodic

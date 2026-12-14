import Conjectures.Tfc.Remark11SphereTransport.Rodrigues
import Conjectures.Tfc.Remark11SphereTransport.Stereo
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped Pointwise BigOperators

noncomputable section

namespace TfcRemark11SphereAux

/-! ### Section 5: Gaussian IBP and Harmonic Spherical Average ODE -/

lemma integrable_pow_mul_exp_neg_half_sq (k : ℕ) :
    Integrable (fun t : ℝ => t ^ k * Real.exp (-t ^ (2 : ℕ) / 2)) volume := by
  have hIoi : IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-t ^ (2 : ℕ) / 2)) (Set.Ioi (0 : ℝ)) volume := by
    have h0 := integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num) (s := (k : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
    refine h0.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht0 : 0 < t := ht
    dsimp only
    rw [abs_of_pos ht0, Real.rpow_natCast]
    congr 2; ring
  have hIio : IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-t ^ (2 : ℕ) / 2)) (Set.Iio (0 : ℝ)) volume := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ))
    rw [← hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding]
    have hpre : (fun t : ℝ => -t) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext t; simp [Set.mem_Iio, Set.mem_Ioi]
    rw [hpre]
    refine hIoi.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp [Function.comp_apply, abs_neg, neg_sq]
  have habs_int : Integrable (fun t : ℝ => |t| ^ k * Real.exp (-t ^ (2 : ℕ) / 2)) volume := by
    rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
      integrableOn_Ici_iff_integrableOn_Ioi]
    exact ⟨hIio, hIoi⟩
  refine habs_int.mono' ?_ (ae_of_all _ fun t => ?_)
  · exact ((continuous_pow k).mul (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const 2))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]

lemma integral_gaussian_ibp_1d (c : ℕ) :
    ∫ t : ℝ, ((c : ℝ) * ((c : ℝ) - 1) * t ^ (c - 2)) * Real.exp (-t ^ (2 : ℕ) / 2) =
      ∫ t : ℝ, (t ^ (2 : ℕ) - 1) * t ^ c * Real.exp (-t ^ (2 : ℕ) / 2) := by
  let F : ℝ → ℝ := fun t =>
    (-(t ^ (c + 1)) - (if c = 0 then (0 : ℝ) else (c : ℝ) * t ^ (c - 1))) * Real.exp (-t ^ (2 : ℕ) / 2)
  let F' : ℝ → ℝ := fun t =>
    ((t ^ (2 : ℕ) - 1) * t ^ c - (c : ℝ) * ((c : ℝ) - 1) * t ^ (c - 2)) * Real.exp (-t ^ (2 : ℕ) / 2)
  have hderiv : ∀ t : ℝ, HasDerivAt F (F' t) t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s ^ (2 : ℕ) / 2)) (-t * Real.exp (-t ^ (2 : ℕ) / 2)) t := by
      have harg : HasDerivAt (fun s : ℝ => -s ^ (2 : ℕ) / 2) (-t) t := by
        have := ((hasDerivAt_pow 2 t).neg).div_const (2 : ℝ)
        refine this.congr_deriv ?_; ring
      refine (harg.exp).congr_deriv ?_; ring
    cases c with
    | zero =>
      have hF : F = fun s => (-s) * Real.exp (-s ^ (2 : ℕ) / 2) := by ext s; simp [F]
      rw [hF]
      have hd1 : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
      refine (hd1.mul hexp).congr_deriv ?_
      dsimp only [F']; simp; ring
    | succ c' =>
      cases c' with
      | zero =>
        have hF : F = fun s => (-(s ^ (2 : ℕ)) - 1) * Real.exp (-s ^ (2 : ℕ) / 2) := by ext s; simp [F]
        rw [hF]
        have hd1 : HasDerivAt (fun s : ℝ => -(s ^ (2 : ℕ)) - 1) (-2 * t) t := by
          have := ((hasDerivAt_pow 2 t).neg).sub (hasDerivAt_const t (1 : ℝ))
          refine this.congr_deriv ?_; ring
        refine (hd1.mul hexp).congr_deriv ?_
        dsimp only [F']; simp; ring
      | succ m =>
        have hF : F = fun s => (-(s ^ (m + 3)) - ((m + 2 : ℕ) : ℝ) * s ^ (m + 1)) * Real.exp (-s ^ (2 : ℕ) / 2) := by
          ext s
          simp only [F, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        rw [hF]
        have hd1 : HasDerivAt (fun s : ℝ => -(s ^ (m + 3)) - ((m + 2 : ℕ) : ℝ) * s ^ (m + 1))
            (-(((m + 3 : ℕ) : ℝ) * t ^ (m + 2)) - ((m + 2 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * t ^ m)) t := by
          have ha := (hasDerivAt_pow (m + 3) t).neg
          have hb := (hasDerivAt_pow (m + 1) t).const_mul ((m + 2 : ℕ) : ℝ)
          exact ha.sub hb
        refine (hd1.mul hexp).congr_deriv ?_
        dsimp only [F']
        have hsub : m + 1 + 1 - 2 = m := by omega
        rw [hsub]
        push_cast
        have hp1 : t ^ (m + 3) = t * t ^ (m + 2) := by rw [pow_succ']
        have hp2 : t ^ (m + 2) = t * t ^ (m + 1) := by rw [pow_succ']
        have hp3 : t ^ (m + 1) = t * t ^ m := by rw [pow_succ']
        rw [hp1, hp2, hp3]; ring
  have hF_int : Integrable F volume := by
    have h1 : Integrable (fun t : ℝ => -(t ^ (c + 1) * Real.exp (-t ^ (2 : ℕ) / 2))) volume :=
      (integrable_pow_mul_exp_neg_half_sq (c + 1)).neg
    have h2 : Integrable (fun t : ℝ => (if c = 0 then (0 : ℝ) else (c : ℝ)) * (t ^ (c - 1) * Real.exp (-t ^ (2 : ℕ) / 2))) volume :=
      (integrable_pow_mul_exp_neg_half_sq (c - 1)).const_mul _
    refine (h1.sub h2).congr (ae_of_all _ fun t => ?_)
    dsimp only [Pi.sub_apply, F]
    split_ifs <;> ring
  have h1_int : Integrable (fun t : ℝ => (t ^ (2 : ℕ) - 1) * t ^ c * Real.exp (-t ^ (2 : ℕ) / 2)) volume := by
    have h := (integrable_pow_mul_exp_neg_half_sq (c + 2)).sub (integrable_pow_mul_exp_neg_half_sq c)
    refine h.congr (ae_of_all _ fun t => ?_)
    dsimp only [Pi.sub_apply]
    rw [pow_add]; ring
  have h2_int : Integrable (fun t : ℝ => ((c : ℝ) * ((c : ℝ) - 1) * t ^ (c - 2)) * Real.exp (-t ^ (2 : ℕ) / 2)) volume := by
    have h := (integrable_pow_mul_exp_neg_half_sq (c - 2)).const_mul ((c : ℝ) * ((c : ℝ) - 1))
    refine h.congr (ae_of_all _ fun t => ?_); dsimp only; ring
  have hF'_int : Integrable F' volume := by
    refine (h1_int.sub h2_int).congr (ae_of_all _ fun t => ?_)
    dsimp only [Pi.sub_apply, F']; ring
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hF'_int hF_int
  have hsplit : ∫ t : ℝ, F' t =
      (∫ t : ℝ, (t ^ (2 : ℕ) - 1) * t ^ c * Real.exp (-t ^ (2 : ℕ) / 2)) -
      (∫ t : ℝ, ((c : ℝ) * ((c : ℝ) - 1) * t ^ (c - 2)) * Real.exp (-t ^ (2 : ℕ) / 2)) := by
    have hfun : F' = fun t =>
        (t ^ (2 : ℕ) - 1) * t ^ c * Real.exp (-t ^ (2 : ℕ) / 2) -
        ((c : ℝ) * ((c : ℝ) - 1) * t ^ (c - 2)) * Real.exp (-t ^ (2 : ℕ) / 2) := by
      ext t; dsimp only [F']; ring
    rw [hfun, integral_sub h1_int h2_int]
  linarith

lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have h1 := hf a (Finset.mem_cons_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have hfun : (fun x => ∑ i ∈ Finset.cons a s ha, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_cons]
    rw [hfun]
    exact h1.add h2

lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have h1 := hf a (Finset.mem_cons_self a s)
    have h2 : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_aux s fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have hfun : (fun x => ∑ i ∈ Finset.cons a s ha, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_cons]
    rw [hfun, integral_add h1 h2, Finset.sum_cons, ih fun i hi => hf i (Finset.mem_cons_of_mem hi)]

lemma continuous_eval_mvPoly {M : ℕ} (P : MvPolynomial (Fin M) ℝ) :
    Continuous (fun y : Metric.sphere (0 : Euc M) 1 => MvPolynomial.eval (fun i => (y : Euc M) i) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa using (continuous_const : Continuous (fun _ : Metric.sphere (0 : Euc M) 1 => a))
  | add p q hp hq =>
    have hfn : (fun y : Metric.sphere (0 : Euc M) 1 => MvPolynomial.eval (fun i => (y : Euc M) i) (p + q)) =
        fun y : Metric.sphere (0 : Euc M) 1 =>
          MvPolynomial.eval (fun i => (y : Euc M) i) p + MvPolynomial.eval (fun i => (y : Euc M) i) q :=
      funext fun y => map_add _ _ _
    rw [hfn]
    exact hp.add hq
  | mul_X p i hp =>
    have hX : Continuous (fun y : Metric.sphere (0 : Euc M) 1 => (y : Euc M) i) :=
      (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
    have hfn : (fun y : Metric.sphere (0 : Euc M) 1 => MvPolynomial.eval (fun j => (y : Euc M) j) (p * MvPolynomial.X i)) =
        fun y : Metric.sphere (0 : Euc M) 1 =>
          MvPolynomial.eval (fun j => (y : Euc M) j) p * (y : Euc M) i :=
      funext fun y => by rw [map_mul, MvPolynomial.eval_X]
    rw [hfn]
    exact hp.mul hX

lemma weight_one_eq_sum {M : ℕ} (m : Fin M →₀ ℕ) :
    Finsupp.weight (1 : Fin M → ℕ) m = ∑ i : Fin M, m i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp

lemma integrable_mvPoly_mul_gaussian {N : ℕ} (P : MvPolynomial (Fin N) ℝ) :
    Integrable (fun x : Euc N => MvPolynomial.eval (fun i => x i) P * Real.exp (-‖x‖ ^ (2 : ℕ) / 2)) volume := by
  have hvp := PiLp.volume_preserving_toLp (Fin N)
  rw [← hvp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurableEmbedding]
  have hexp : ∀ y : Fin N → ℝ, Real.exp (-‖WithLp.toLp 2 y‖ ^ (2 : ℕ) / 2) =
      ∏ i : Fin N, Real.exp (-(y i) ^ (2 : ℕ) / 2) := fun y => by
    rw [norm_sq_euc, ← Real.exp_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  have hsum : (fun y : Fin N → ℝ =>
        MvPolynomial.eval (fun i => (WithLp.toLp 2 y) i) P * Real.exp (-‖WithLp.toLp 2 y‖ ^ (2 : ℕ) / 2)) =
      fun y => ∑ d ∈ P.support, P.coeff d * ∏ i : Fin N, ((y i) ^ (d i) * Real.exp (-(y i) ^ (2 : ℕ) / 2)) := by
    ext y
    rw [hexp y]
    conv_lhs => rw [P.as_sum]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      mul_assoc, ← Finset.prod_mul_distrib]
  change Integrable (fun y : Fin N → ℝ =>
      MvPolynomial.eval (fun i => (WithLp.toLp 2 y) i) P * Real.exp (-‖WithLp.toLp 2 y‖ ^ (2 : ℕ) / 2)) volume
  rw [hsum]
  have hfin : ∀ {s : Finset (Fin N →₀ ℕ)} {G : (Fin N →₀ ℕ) → (Fin N → ℝ) → ℝ},
      (∀ d ∈ s, Integrable (G d) volume) → Integrable (fun y => ∑ d ∈ s, G d y) volume := by
    intro s G hG
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      have h1 := hG a (Finset.mem_cons_self a s)
      have h2 := ih fun d hd => hG d (Finset.mem_cons_of_mem hd)
      have hfun' : (fun y => ∑ d ∈ Finset.cons a s ha, G d y) = fun y => G a y + ∑ d ∈ s, G d y := by
        ext y; rw [Finset.sum_cons]
      rw [hfun']
      exact h1.add h2
  refine hfin fun d _ => ?_
  have hprod : Integrable (fun y : Fin N → ℝ => ∏ i : Fin N, ((y i) ^ (d i) * Real.exp (-(y i) ^ (2 : ℕ) / 2)))
      volume :=
    Integrable.fintype_prod (f := fun i (t : ℝ) => t ^ (d i) * Real.exp (-t ^ (2 : ℕ) / 2))
      fun i => integrable_pow_mul_exp_neg_half_sq (d i)
  exact hprod.const_mul (P.coeff d)

lemma integral_gaussian_laplacian_mvPoly {N : ℕ} (Q : MvPolynomial (Fin N) ℝ) :
    ∫ x : Euc N,
        (MvPolynomial.eval (fun i => x i) (∑ k : Fin N, MvPolynomial.pderiv k (MvPolynomial.pderiv k Q))) *
          Real.exp (-‖x‖ ^ (2 : ℕ) / 2) =
      ∫ x : Euc N,
        (‖x‖ ^ (2 : ℕ) - (N : ℝ)) * MvPolynomial.eval (fun i => x i) Q *
          Real.exp (-‖x‖ ^ (2 : ℕ) / 2) := by
  have hvp := PiLp.volume_preserving_toLp (Fin N)
  have hexp : ∀ y : Fin N → ℝ, Real.exp (-‖WithLp.toLp 2 y‖ ^ (2 : ℕ) / 2) =
      ∏ i : Fin N, Real.exp (-(y i) ^ (2 : ℕ) / 2) := fun y => by
    rw [norm_sq_euc, ← Real.exp_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  -- Reduce to a single coordinate k and a single monomial d
  have hcoord : ∀ (k : Fin N) (d : Fin N →₀ ℕ),
      ∫ x : Euc N,
          (MvPolynomial.eval (fun i => x i)
            (MvPolynomial.pderiv k (MvPolynomial.pderiv k (MvPolynomial.monomial d (1 : ℝ))))) *
            Real.exp (-‖x‖ ^ (2 : ℕ) / 2) =
        ∫ x : Euc N,
          ((x k) ^ (2 : ℕ) - 1) * MvPolynomial.eval (fun i => x i) (MvPolynomial.monomial d (1 : ℝ)) *
            Real.exp (-‖x‖ ^ (2 : ℕ) / 2) := by
    intro k d
    rw [← hvp.integral_comp (MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurableEmbedding,
      ← hvp.integral_comp (MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurableEmbedding]
    have hpd2 : ∀ y : Fin N → ℝ,
        MvPolynomial.eval y (MvPolynomial.pderiv k (MvPolynomial.pderiv k (MvPolynomial.monomial d (1 : ℝ)))) *
          (∏ i : Fin N, Real.exp (-(y i) ^ (2 : ℕ) / 2)) =
        ∏ i : Fin N, (if i = k then ((d k : ℝ) * ((d k : ℝ) - 1) * (y i) ^ (d i - 2)) else (y i) ^ (d i)) *
          Real.exp (-(y i) ^ (2 : ℕ) / 2) := by
      intro y
      rw [MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial]
      have hval : MvPolynomial.eval y
          (MvPolynomial.monomial (d - Finsupp.single k 1 - Finsupp.single k 1)
            ((1 : ℝ) * (d k : ℝ) * (((d - Finsupp.single k 1 : Fin N →₀ ℕ) k : ℕ) : ℝ))) =
          ∏ i : Fin N, (if i = k then ((d k : ℝ) * ((d k : ℝ) - 1) * (y i) ^ (d i - 2)) else (y i) ^ (d i)) := by
        rw [MvPolynomial.eval_monomial,
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
        have hdk : (1 : ℝ) * (d k : ℝ) * (((d - Finsupp.single k 1 : Fin N →₀ ℕ) k : ℕ) : ℝ) = (d k : ℝ) * ((d k : ℝ) - 1) := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, one_mul]
          cases h : d k with
          | zero => simp
          | succ m => push_cast; ring
        rw [hdk, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        simp only [ite_true]
        have hsubk : (d - Finsupp.single k 1 - Finsupp.single k 1 : Fin N →₀ ℕ) k = d k - 2 := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        rw [hsubk, ← mul_assoc]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have hik : i ≠ k := Finset.ne_of_mem_erase hi
        have heq_i : (d - Finsupp.single k 1 - Finsupp.single k 1 : Fin N →₀ ℕ) i = d i := by
          simp only [Finsupp.tsub_apply, Finsupp.single_apply, if_neg hik.symm, Nat.sub_zero]
        rw [if_neg hik, heq_i]
      rw [hval, ← Finset.prod_mul_distrib]
    have hrhs_fn : ∀ y : Fin N → ℝ,
        ((y k) ^ (2 : ℕ) - 1) * MvPolynomial.eval y (MvPolynomial.monomial d (1 : ℝ)) *
          (∏ i : Fin N, Real.exp (-(y i) ^ (2 : ℕ) / 2)) =
        ∏ i : Fin N, (if i = k then ((y i) ^ (2 : ℕ) - 1) * (y i) ^ (d i) else (y i) ^ (d i)) *
          Real.exp (-(y i) ^ (2 : ℕ) / 2) := by
      intro y
      rw [MvPolynomial.eval_monomial, one_mul,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      have h1 : ((y k) ^ (2 : ℕ) - 1) * ∏ i : Fin N, (y i) ^ (d i) =
          ∏ i : Fin N, (if i = k then ((y i) ^ (2 : ℕ) - 1) * (y i) ^ (d i) else (y i) ^ (d i)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        simp only [ite_true, mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun i hi => ?_
        have hik : i ≠ k := Finset.ne_of_mem_erase hi
        simp [hik]
      rw [h1, ← Finset.prod_mul_distrib]
    simp only [Function.comp_apply, hexp]
    have hlhs : ∫ y : Fin N → ℝ,
          MvPolynomial.eval (fun i => (WithLp.toLp 2 y) i)
            (MvPolynomial.pderiv k (MvPolynomial.pderiv k (MvPolynomial.monomial d (1 : ℝ)))) *
            ∏ i : Fin N, Real.exp (-(y i) ^ (2 : ℕ) / 2) =
        ∏ i : Fin N, ∫ t : ℝ,
          (if i = k then ((d k : ℝ) * ((d k : ℝ) - 1) * t ^ (d i - 2)) else t ^ (d i)) *
            Real.exp (-t ^ (2 : ℕ) / 2) := by
      rw [← integral_fintype_prod_volume_eq_prod]
      congr 1; funext y; exact hpd2 y
    have hrhs : ∫ y : Fin N → ℝ,
          ((WithLp.toLp 2 y k) ^ (2 : ℕ) - 1) *
            MvPolynomial.eval (fun i => (WithLp.toLp 2 y) i) (MvPolynomial.monomial d (1 : ℝ)) *
            ∏ i : Fin N, Real.exp (-(y i) ^ (2 : ℕ) / 2) =
        ∏ i : Fin N, ∫ t : ℝ,
          (if i = k then (t ^ (2 : ℕ) - 1) * t ^ (d i) else t ^ (d i)) *
            Real.exp (-t ^ (2 : ℕ) / 2) := by
      rw [← integral_fintype_prod_volume_eq_prod]
      congr 1; funext y; exact hrhs_fn y
    rw [hlhs, hrhs]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hik : i = k
    · subst hik; simp only [ite_true]; exact integral_gaussian_ibp_1d (d i)
    · simp [hik]
  -- Sum over k : Fin N for a single monomial, then sum over Q.support
  have hmono : ∀ d : Fin N →₀ ℕ,
      ∫ x : Euc N,
          (MvPolynomial.eval (fun i => x i)
            (∑ k : Fin N, MvPolynomial.pderiv k (MvPolynomial.pderiv k (MvPolynomial.monomial d (1 : ℝ))))) *
            Real.exp (-‖x‖ ^ (2 : ℕ) / 2) =
        ∫ x : Euc N,
          (‖x‖ ^ (2 : ℕ) - (N : ℝ)) * MvPolynomial.eval (fun i => x i) (MvPolynomial.monomial d (1 : ℝ)) *
            Real.exp (-‖x‖ ^ (2 : ℕ) / 2) := by
    intro d
    have hl : (fun x : Euc N =>
          (MvPolynomial.eval (fun i => x i)
            (∑ k : Fin N, MvPolynomial.pderiv k (MvPolynomial.pderiv k (MvPolynomial.monomial d (1 : ℝ))))) *
            Real.exp (-‖x‖ ^ (2 : ℕ) / 2)) =
        fun x => ∑ k : Fin N,
          (MvPolynomial.eval (fun i => x i)
            (MvPolynomial.pderiv k (MvPolynomial.pderiv k (MvPolynomial.monomial d (1 : ℝ))))) *
            Real.exp (-‖x‖ ^ (2 : ℕ) / 2) := by
      ext x; rw [map_sum, Finset.sum_mul]
    have hr : (fun x : Euc N =>
          (‖x‖ ^ (2 : ℕ) - (N : ℝ)) * MvPolynomial.eval (fun i => x i) (MvPolynomial.monomial d (1 : ℝ)) *
            Real.exp (-‖x‖ ^ (2 : ℕ) / 2)) =
        fun x => ∑ k : Fin N,
          ((x k) ^ (2 : ℕ) - 1) * MvPolynomial.eval (fun i => x i) (MvPolynomial.monomial d (1 : ℝ)) *
            Real.exp (-‖x‖ ^ (2 : ℕ) / 2) := by
      ext x
      rw [norm_sq_euc]
      have hsub : (∑ k : Fin N, (x k) ^ (2 : ℕ)) - (N : ℝ) = ∑ k : Fin N, ((x k) ^ (2 : ℕ) - 1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [hsub, Finset.sum_mul, Finset.sum_mul]
    rw [hl, hr, integral_finset_sum_aux _ fun k _ => integrable_mvPoly_mul_gaussian _,
      integral_finset_sum_aux _ fun k _ => ?_]
    · exact Finset.sum_congr rfl fun k _ => hcoord k d
    · have hP : ∀ x : Euc N,
          MvPolynomial.eval (fun i => x i) ((MvPolynomial.X k ^ (2 : ℕ) - 1) * MvPolynomial.monomial d (1 : ℝ)) *
            Real.exp (-‖x‖ ^ (2 : ℕ) / 2) =
          ((x k) ^ (2 : ℕ) - 1) * MvPolynomial.eval (fun i => x i) (MvPolynomial.monomial d (1 : ℝ)) *
            Real.exp (-‖x‖ ^ (2 : ℕ) / 2) := fun x => by simp
      exact (integrable_mvPoly_mul_gaussian ((MvPolynomial.X k ^ (2 : ℕ) - 1) * MvPolynomial.monomial d (1 : ℝ))).congr
        (ae_of_all _ hP)
  -- Linear combination over Q.support
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  have hlhs_sum : (fun x : Euc N =>
        (MvPolynomial.eval (fun i => x i)
          (∑ k : Fin N, MvPolynomial.pderiv k (MvPolynomial.pderiv k
            (∑ d ∈ Q.support, MvPolynomial.monomial d (Q.coeff d))))) *
          Real.exp (-‖x‖ ^ (2 : ℕ) / 2)) =
      fun x => ∑ d ∈ Q.support,
        Q.coeff d * ((MvPolynomial.eval (fun i => x i)
          (∑ k : Fin N, MvPolynomial.pderiv k (MvPolynomial.pderiv k (MvPolynomial.monomial d (1 : ℝ))))) *
          Real.exp (-‖x‖ ^ (2 : ℕ) / 2)) := by
    ext x
    have h1 : ∑ k : Fin N, MvPolynomial.pderiv k (MvPolynomial.pderiv k
          (∑ d ∈ Q.support, MvPolynomial.monomial d (Q.coeff d))) =
        ∑ d ∈ Q.support, MvPolynomial.C (Q.coeff d) *
          (∑ k : Fin N, MvPolynomial.pderiv k (MvPolynomial.pderiv k (MvPolynomial.monomial d (1 : ℝ)))) := by
      simp_rw [map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hm : MvPolynomial.monomial d (Q.coeff d) = MvPolynomial.C (Q.coeff d) * MvPolynomial.monomial d (1 : ℝ) := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [hm, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_C_mul]
    rw [h1, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => by simp [mul_assoc]
  have hrhs_sum : (fun x : Euc N =>
        (‖x‖ ^ (2 : ℕ) - (N : ℝ)) * MvPolynomial.eval (fun i => x i)
          (∑ d ∈ Q.support, MvPolynomial.monomial d (Q.coeff d)) *
          Real.exp (-‖x‖ ^ (2 : ℕ) / 2)) =
      fun x => ∑ d ∈ Q.support,
        Q.coeff d * ((‖x‖ ^ (2 : ℕ) - (N : ℝ)) *
          MvPolynomial.eval (fun i => x i) (MvPolynomial.monomial d (1 : ℝ)) *
          Real.exp (-‖x‖ ^ (2 : ℕ) / 2)) := by
    ext x
    rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hm : MvPolynomial.monomial d (Q.coeff d) = MvPolynomial.C (Q.coeff d) * MvPolynomial.monomial d (1 : ℝ) := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hm, map_mul, MvPolynomial.eval_C]; ring
  rw [hlhs_sum, hrhs_sum,
    integral_finset_sum_aux _ fun d _ => (integrable_mvPoly_mul_gaussian _).const_mul _,
    integral_finset_sum_aux _ fun d _ => ?_]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [integral_const_mul, integral_const_mul, hmono d]
  · have hP : ∀ x : Euc N,
        Q.coeff d * (MvPolynomial.eval (fun i => x i)
          (((∑ k : Fin N, MvPolynomial.X k ^ (2 : ℕ)) - MvPolynomial.C (N : ℝ)) * MvPolynomial.monomial d (1 : ℝ)) *
          Real.exp (-‖x‖ ^ (2 : ℕ) / 2)) =
        Q.coeff d * ((‖x‖ ^ (2 : ℕ) - (N : ℝ)) * MvPolynomial.eval (fun i => x i) (MvPolynomial.monomial d (1 : ℝ)) *
          Real.exp (-‖x‖ ^ (2 : ℕ) / 2)) := fun x => by
      rw [norm_sq_euc]; simp
    exact ((integrable_mvPoly_mul_gaussian
      (((∑ k : Fin N, MvPolynomial.X k ^ (2 : ℕ)) - MvPolynomial.C (N : ℝ)) * MvPolynomial.monomial d (1 : ℝ))).const_mul (Q.coeff d)).congr
      (ae_of_all _ hP)

def radialGauss (k : ℕ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), r ^ k * Real.exp (-r ^ (2 : ℕ) / 2)

lemma radialGauss_pos (k : ℕ) : 0 < radialGauss k := by
  unfold radialGauss
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (fun r : ℝ => r ^ k * Real.exp (-r ^ (2 : ℕ) / 2)) := by
      intro r hr
      have hr0 : 0 < r := hr
      exact (mul_pos (pow_pos hr0 k) (Real.exp_pos _)).ne'
    have hinter : Function.support (fun r : ℝ => r ^ k * Real.exp (-r ^ (2 : ℕ) / 2)) ∩ Set.Ioi (0 : ℝ) =
        Set.Ioi (0 : ℝ) := Set.inter_eq_right.mpr hsub
    rw [hinter, Real.volume_Ioi]; exact ENNReal.zero_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (pow_nonneg (le_of_lt hr) k) (Real.exp_pos _).le
  · exact (integrable_pow_mul_exp_neg_half_sq k).integrableOn

lemma radialGauss_add_two (k : ℕ) : radialGauss (k + 2) = ((k : ℝ) + 1) * radialGauss k := by
  let F : ℝ → ℝ := fun r => -(r ^ (k + 1)) * Real.exp (-r ^ (2 : ℕ) / 2)
  let F' : ℝ → ℝ := fun r => (r ^ (k + 2) - ((k : ℝ) + 1) * r ^ k) * Real.exp (-r ^ (2 : ℕ) / 2)
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F' r) r := by
    intro r _
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s ^ (2 : ℕ) / 2)) (-r * Real.exp (-r ^ (2 : ℕ) / 2)) r := by
      have harg : HasDerivAt (fun s : ℝ => -s ^ (2 : ℕ) / 2) (-r) r := by
        have := ((hasDerivAt_pow 2 r).neg).div_const (2 : ℝ)
        refine this.congr_deriv ?_; ring
      refine (harg.exp).congr_deriv ?_; ring
    have hpow : HasDerivAt (fun s : ℝ => -(s ^ (k + 1))) (-(((k + 1 : ℕ) : ℝ) * r ^ k)) r :=
      (hasDerivAt_pow (k + 1) r).neg
    refine (hpow.mul hexp).congr_deriv ?_
    dsimp only [F']; push_cast; rw [pow_succ', pow_succ']; ring
  have hF_int : IntegrableOn F (Set.Ioi (0 : ℝ)) volume := by
    have h := (integrable_pow_mul_exp_neg_half_sq (k + 1)).neg.integrableOn (s := Set.Ioi (0 : ℝ))
    refine h.congr_fun (fun r _ => by dsimp [F]; ring) measurableSet_Ioi
  have h1_int : IntegrableOn (fun r : ℝ => r ^ (k + 2) * Real.exp (-r ^ (2 : ℕ) / 2)) (Set.Ioi (0 : ℝ)) volume :=
    (integrable_pow_mul_exp_neg_half_sq (k + 2)).integrableOn
  have h2_int : IntegrableOn (fun r : ℝ => ((k : ℝ) + 1) * (r ^ k * Real.exp (-r ^ (2 : ℕ) / 2))) (Set.Ioi (0 : ℝ)) volume :=
    ((integrable_pow_mul_exp_neg_half_sq k).const_mul ((k : ℝ) + 1)).integrableOn
  have hF'_int : IntegrableOn F' (Set.Ioi (0 : ℝ)) volume := by
    refine (h1_int.sub h2_int).congr_fun (fun r _ => by dsimp [F']; ring) measurableSet_Ioi
  have hF_top : Filter.Tendsto F Filter.atTop (nhds 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hderiv hF'_int hF_int
  have hF_zero : ContinuousWithinAt F (Set.Ici (0 : ℝ)) 0 :=
    (((continuous_pow (k + 1)).neg).mul (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const 2))).continuousWithinAt
  have hF0 : F 0 = 0 := by simp [F, zero_pow (Nat.succ_ne_zero k)]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hF_zero hderiv hF'_int hF_top
  rw [hF0, sub_zero] at hftc
  have hsplit : ∫ r in Set.Ioi (0 : ℝ), F' r = radialGauss (k + 2) - ((k : ℝ) + 1) * radialGauss k := by
    have hfun : Set.EqOn F' (fun r => r ^ (k + 2) * Real.exp (-r ^ (2 : ℕ) / 2) -
        ((k : ℝ) + 1) * (r ^ k * Real.exp (-r ^ (2 : ℕ) / 2))) (Set.Ioi (0 : ℝ)) := fun r _ => by
      dsimp [F']; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_sub h1_int h2_int, integral_const_mul]
    rfl
  linarith

lemma eval_smul_homogeneous {N d : ℕ} {Q : MvPolynomial (Fin N) ℝ} (hQ : Q.IsHomogeneous d)
    (r : ℝ) (u : Euc N) :
    MvPolynomial.eval (fun i => (r • u) i) Q = r ^ d * MvPolynomial.eval (fun i => u i) Q := by
  have h1 : (fun i => (r • u) i) = r • (fun i => u i) := rfl
  rw [h1]
  exact hQ.eval_smul r (fun i => u i)

lemma isHomogeneous_pderiv_pderiv {N d : ℕ} (hd : 2 ≤ d) {Q : MvPolynomial (Fin N) ℝ}
    (hQ : Q.IsHomogeneous d) (k : Fin N) :
    (MvPolynomial.pderiv k (MvPolynomial.pderiv k Q)).IsHomogeneous (d - 2) := by
  intro c hc
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv] at hc
  have hcoeff_ne : Q.coeff (c + Finsupp.single k 1 + Finsupp.single k 1) ≠ 0 := by
    intro h0; simp [h0] at hc
  have hdeg := hQ hcoeff_ne
  rw [weight_one_eq_sum] at hdeg ⊢
  simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at hdeg
  omega

set_option maxHeartbeats 600000 in
lemma integral_sphere_laplacian_homogeneous {N d : ℕ} (hN : 0 < N) (hd : 2 ≤ d)
    {Q : MvPolynomial (Fin N) ℝ} (hQ : Q.IsHomogeneous d) :
    let S₀ := Metric.sphere (0 : Euc N) 1
    let σ₀ := (volume : Measure (Euc N)).toSphere
    let μ₀ : Measure S₀ := (σ₀ Set.univ)⁻¹ • σ₀
    ∫ u : S₀, MvPolynomial.eval (fun i => (u : Euc N) i)
        (∑ k : Fin N, MvPolynomial.pderiv k (MvPolynomial.pderiv k Q)) ∂μ₀ =
      (d : ℝ) * ((d : ℝ) + (N : ℝ) - 2) * ∫ u : S₀, MvPolynomial.eval (fun i => (u : Euc N) i) Q ∂μ₀ := by
  intro S₀ σ₀ μ₀
  haveI : Nontrivial (Euc N) := by
    have hdim : 0 < Module.finrank ℝ (Euc N) := by rw [finrank_euclideanSpace_fin]; exact hN
    exact Module.finrank_pos_iff.mp hdim
  have hdim : Module.finrank ℝ (Euc N) = N := finrank_euclideanSpace_fin
  have hmp := (volume : Measure (Euc N)).measurePreserving_homeomorphUnitSphereProd
  rw [hdim] at hmp
  -- Helper: polar integral of homogeneous polynomial P of degree m times r^(2*s) * exp(-r^2/2)
  have hpol : ∀ {m : ℕ} (P : MvPolynomial (Fin N) ℝ), P.IsHomogeneous m → ∀ (s : ℕ),
      ∫ x : Euc N, ‖x‖ ^ (2 * s) * MvPolynomial.eval (fun i => x i) P * Real.exp (-‖x‖ ^ (2 : ℕ) / 2) =
        radialGauss (m + 2 * s + N - 1) * ∫ u : S₀, MvPolynomial.eval (fun i => (u : Euc N) i) P ∂σ₀ := by
    intro m P hP s
    let G : Euc N → ℝ := fun x => ‖x‖ ^ (2 * s) * MvPolynomial.eval (fun i => x i) P * Real.exp (-‖x‖ ^ (2 : ℕ) / 2)
    have h1 : ∫ x : Euc N, G x ∂volume =
        ∫ p : S₀ × Set.Ioi (0 : ℝ), G (p.2.1 • (p.1 : Euc N)) ∂(σ₀.prod (Measure.volumeIoiPow (N - 1))) := by
      calc ∫ x : Euc N, G x ∂volume
          = ∫ x : ({(0 : Euc N)}ᶜ : Set (Euc N)), G x.1 ∂((volume : Measure (Euc N)).comap Subtype.val) := by
            rw [integral_subtype_comap (measurableSet_singleton _).compl G, restrict_compl_singleton]
        _ = ∫ p : S₀ × Set.Ioi (0 : ℝ), G (p.2.1 • (p.1 : Euc N)) ∂(σ₀.prod (Measure.volumeIoiPow (N - 1))) := by
            have hcomp := hmp.integral_comp (Homeomorph.measurableEmbedding _)
              (fun p : S₀ × Set.Ioi (0 : ℝ) => G (p.2.1 • (p.1 : Euc N)))
            rw [← hcomp]
            refine integral_congr_ae (ae_of_all _ fun x => ?_)
            dsimp only [Function.comp_apply]
            congr 1
            symm
            have hxne : (x : Euc N) ≠ 0 := x.2
            simp [homeomorphUnitSphereProd, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hxne)]
    have hfac : ∀ p : S₀ × Set.Ioi (0 : ℝ), G (p.2.1 • (p.1 : Euc N)) =
        (MvPolynomial.eval (fun i => (p.1 : Euc N) i) P) *
          (p.2.1 ^ (m + 2 * s) * Real.exp (-p.2.1 ^ (2 : ℕ) / 2)) := fun p => by
      have hr : 0 < p.2.1 := p.2.2
      have hu : ‖(p.1 : Euc N)‖ = 1 := by simp [Metric.mem_sphere, dist_zero_right]
      have hnorm : ‖p.2.1 • (p.1 : Euc N)‖ = p.2.1 := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one]
      dsimp only [G]
      rw [hnorm, eval_smul_homogeneous hP, pow_add]
      ring
    change ∫ x : Euc N, G x ∂volume = _
    rw [h1]
    simp_rw [hfac]
    rw [integral_prod_mul (f := fun u : S₀ => MvPolynomial.eval (fun i => (u : Euc N) i) P)
      (g := fun r : Set.Ioi (0 : ℝ) => r.1 ^ (m + 2 * s) * Real.exp (-r.1 ^ (2 : ℕ) / 2))]
    simp only [Measure.volumeIoiPow]
    have hm_dens : Measurable (fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (N - 1))) :=
      ENNReal.measurable_ofReal.comp ((continuous_subtype_val.pow (N - 1)).measurable)
    rw [integral_withDensity_eq_integral_toReal_smul hm_dens
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_subtype_comap measurableSet_Ioi (fun r : ℝ =>
        (ENNReal.ofReal (r ^ (N - 1))).toReal • (r ^ (m + 2 * s) * Real.exp (-r ^ (2 : ℕ) / 2)))]
    have hrad : ∫ r in Set.Ioi (0 : ℝ),
          (ENNReal.ofReal (r ^ (N - 1))).toReal • (r ^ (m + 2 * s) * Real.exp (-r ^ (2 : ℕ) / 2)) =
        radialGauss (m + 2 * s + N - 1) := by
      unfold radialGauss
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hr0 : 0 < r := hr
      rw [ENNReal.toReal_ofReal (pow_nonneg hr0.le _), smul_eq_mul, ← mul_assoc, ← pow_add]
      have hexp : N - 1 + (m + 2 * s) = m + 2 * s + N - 1 := by omega
      rw [hexp]
    rw [hrad, mul_comm]
  have hΔQ_hom : (∑ k : Fin N, MvPolynomial.pderiv k (MvPolynomial.pderiv k Q)).IsHomogeneous (d - 2) :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => isHomogeneous_pderiv_pderiv hd hQ k
  have hL := hpol (∑ k : Fin N, MvPolynomial.pderiv k (MvPolynomial.pderiv k Q)) hΔQ_hom 0
  have hR1 := hpol Q hQ 1
  have hR0 := hpol Q hQ 0
  simp only [mul_zero, pow_zero, one_mul, add_zero] at hL hR0
  simp only [mul_one] at hR1
  have hibp := integral_gaussian_laplacian_mvPoly Q
  have hrhs_split : ∫ x : Euc N, (‖x‖ ^ (2 : ℕ) - (N : ℝ)) * MvPolynomial.eval (fun i => x i) Q *
        Real.exp (-‖x‖ ^ (2 : ℕ) / 2) =
      (∫ x : Euc N, ‖x‖ ^ (2 : ℕ) * MvPolynomial.eval (fun i => x i) Q * Real.exp (-‖x‖ ^ (2 : ℕ) / 2)) -
      (N : ℝ) * (∫ x : Euc N, MvPolynomial.eval (fun i => x i) Q * Real.exp (-‖x‖ ^ (2 : ℕ) / 2)) := by
    have hI1 : Integrable (fun x : Euc N => ‖x‖ ^ (2 : ℕ) * MvPolynomial.eval (fun i => x i) Q * Real.exp (-‖x‖ ^ (2 : ℕ) / 2)) volume := by
      have hP : ∀ x : Euc N,
          MvPolynomial.eval (fun i => x i) ((∑ k : Fin N, MvPolynomial.X k ^ (2 : ℕ)) * Q) * Real.exp (-‖x‖ ^ (2 : ℕ) / 2) =
          ‖x‖ ^ (2 : ℕ) * MvPolynomial.eval (fun i => x i) Q * Real.exp (-‖x‖ ^ (2 : ℕ) / 2) := fun x => by
        rw [norm_sq_euc]; simp
      exact (integrable_mvPoly_mul_gaussian ((∑ k : Fin N, MvPolynomial.X k ^ (2 : ℕ)) * Q)).congr
        (ae_of_all _ hP)
    have hI0 := integrable_mvPoly_mul_gaussian Q
    have hfun : (fun x : Euc N => (‖x‖ ^ (2 : ℕ) - (N : ℝ)) * MvPolynomial.eval (fun i => x i) Q * Real.exp (-‖x‖ ^ (2 : ℕ) / 2)) =
        fun x => (‖x‖ ^ (2 : ℕ) * MvPolynomial.eval (fun i => x i) Q * Real.exp (-‖x‖ ^ (2 : ℕ) / 2)) -
          (N : ℝ) * (MvPolynomial.eval (fun i => x i) Q * Real.exp (-‖x‖ ^ (2 : ℕ) / 2)) := by
      ext x; ring
    rw [hfun, integral_sub hI1 (hI0.const_mul (N : ℝ)), integral_const_mul]
  rw [hrhs_split, hL, hR1, hR0] at hibp
  have he1 : d + 2 + N - 1 = (d + N - 1) + 2 := by omega
  have he2 : d + N - 1 = (d - 2 + N - 1) + 2 := by omega
  have hrec1 : radialGauss (d + 2 + N - 1) = (((d + N - 1 : ℕ) : ℝ) + 1) * radialGauss (d + N - 1) := by
    rw [he1]; exact radialGauss_add_two (d + N - 1)
  have hrec2 : radialGauss (d + N - 1) = (((d - 2 + N - 1 : ℕ) : ℝ) + 1) * radialGauss (d - 2 + N - 1) := by
    rw [he2]; exact radialGauss_add_two (d - 2 + N - 1)
  have hc1 : ((d + N - 1 : ℕ) : ℝ) + 1 = (d : ℝ) + (N : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
  have hc2 : ((d - 2 + N - 1 : ℕ) : ℝ) + 1 = (d : ℝ) + (N : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub hd, Nat.cast_one, Nat.cast_ofNat]; ring
  rw [hrec1, hc1, hrec2, hc2] at hibp
  have hrad_ne : radialGauss (d - 2 + N - 1) ≠ 0 := (radialGauss_pos _).ne'
  have hσ_eq : ∫ u : S₀, MvPolynomial.eval (fun i => (u : Euc N) i)
        (∑ k : Fin N, MvPolynomial.pderiv k (MvPolynomial.pderiv k Q)) ∂σ₀ =
      (d : ℝ) * ((d : ℝ) + (N : ℝ) - 2) * ∫ u : S₀, MvPolynomial.eval (fun i => (u : Euc N) i) Q ∂σ₀ := by
    have hmul : radialGauss (d - 2 + N - 1) *
          (∫ u : S₀, MvPolynomial.eval (fun i => (u : Euc N) i)
            (∑ k : Fin N, MvPolynomial.pderiv k (MvPolynomial.pderiv k Q)) ∂σ₀) =
        radialGauss (d - 2 + N - 1) *
          ((d : ℝ) * ((d : ℝ) + (N : ℝ) - 2) * ∫ u : S₀, MvPolynomial.eval (fun i => (u : Euc N) i) Q ∂σ₀) := by
      linarith
    exact mul_left_cancel₀ hrad_ne hmul
  dsimp only [μ₀]
  rw [integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul, hσ_eq]
  ring

def extFinsupp {N : ℕ} (c : Fin N →₀ ℕ) (k : ℕ) : Fin (N + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.lastCases k (fun i : Fin N => c i))

lemma extFinsupp_castSucc {N : ℕ} (c : Fin N →₀ ℕ) (k : ℕ) (i : Fin N) :
    extFinsupp c k i.castSucc = c i := by
  simp [extFinsupp]

lemma extFinsupp_last {N : ℕ} (c : Fin N →₀ ℕ) (k : ℕ) :
    extFinsupp c k (Fin.last N) = k := by
  simp [extFinsupp]

def slicePoly (N l d : ℕ) (f : MvPolynomial (Fin (N + 1)) ℝ) : MvPolynomial (Fin N) ℝ :=
  ∑ m ∈ f.support.filter (fun m => m (Fin.last N) = l - d),
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i : Fin N => m i.castSucc)) (f.coeff m)

lemma coeff_slicePoly {N l d : ℕ} (f : MvPolynomial (Fin (N + 1)) ℝ) (c : Fin N →₀ ℕ) :
    (slicePoly N l d f).coeff c = f.coeff (extFinsupp c (l - d)) := by
  unfold slicePoly
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ m : Fin (N + 1) →₀ ℕ,
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i : Fin N => m i.castSucc)) (f.coeff m)).coeff c =
        if Finsupp.equivFunOnFinite.symm (fun i : Fin N => m i.castSucc) = c then f.coeff m else 0 := fun m => by
    rw [MvPolynomial.coeff_monomial]
  simp_rw [hterm]
  by_cases hmem : extFinsupp c (l - d) ∈ f.support.filter (fun m => m (Fin.last N) = l - d)
  · rw [Finset.sum_eq_single (extFinsupp c (l - d))]
    · have heq : Finsupp.equivFunOnFinite.symm (fun i : Fin N => extFinsupp c (l - d) i.castSucc) = c := by
        ext i; simp [extFinsupp_castSucc]
      rw [if_pos heq]
    · intro m hm hne
      rw [if_neg]
      intro hceq
      apply hne
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [extFinsupp_last]
        exact (Finset.mem_filter.mp hm).2
      · rw [extFinsupp_castSucc]
        have := congr_arg (fun g : Fin N →₀ ℕ => g j) hceq
        simpa using this
    · intro hnot; exact absurd hmem hnot
  · have hzero : f.coeff (extFinsupp c (l - d)) = 0 := by
      by_contra hne
      apply hmem
      exact Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hne, extFinsupp_last c (l - d)⟩
    rw [hzero]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [if_neg]
    intro hceq
    have hm_eq : m = extFinsupp c (l - d) := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [extFinsupp_last]; exact (Finset.mem_filter.mp hm).2
      · rw [extFinsupp_castSucc]
        have := congr_arg (fun g : Fin N →₀ ℕ => g j) hceq
        simpa using this
    exact hmem (hm_eq ▸ hm)

lemma isHomogeneous_slicePoly {N l d : ℕ} (hdl : d ≤ l) {f : MvPolynomial (Fin (N + 1)) ℝ}
    (hf : f.IsHomogeneous l) : (slicePoly N l d f).IsHomogeneous d := by
  intro c hc
  rw [coeff_slicePoly] at hc
  have hdeg := hf hc
  rw [weight_one_eq_sum] at hdeg ⊢
  rw [Fin.sum_univ_castSucc] at hdeg
  simp only [extFinsupp_castSucc, extFinsupp_last] at hdeg
  omega

lemma eval_eq_sum_slicePoly {N l : ℕ} {f : MvPolynomial (Fin (N + 1)) ℝ} (hf : f.IsHomogeneous l)
    (ρ t : ℝ) (u : Euc N) :
    MvPolynomial.eval (fun i => ((WithLp.toLp 2 (Fin.lastCases t (fun j : Fin N => ρ * u j)) : Euc (N + 1)) i)) f =
      ∑ d ∈ Finset.range (l + 1), ρ ^ d * t ^ (l - d) * MvPolynomial.eval (fun j => u j) (slicePoly N l d f) := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  have hpart : ∀ m ∈ f.support, m (Fin.last N) ≤ l := by
    intro m hm
    have hdeg := hf (MvPolynomial.mem_support_iff.mp hm)
    rw [weight_one_eq_sum, Fin.sum_univ_castSucc] at hdeg
    omega
  have hsplit : ∑ m ∈ f.support,
        MvPolynomial.eval (fun i => ((WithLp.toLp 2 (Fin.lastCases t (fun j : Fin N => ρ * u j)) : Euc (N + 1)) i))
          (MvPolynomial.monomial m (f.coeff m)) =
      ∑ d ∈ Finset.range (l + 1), ∑ m ∈ f.support.filter (fun m => m (Fin.last N) = l - d),
        MvPolynomial.eval (fun i => ((WithLp.toLp 2 (Fin.lastCases t (fun j : Fin N => ρ * u j)) : Euc (N + 1)) i))
          (MvPolynomial.monomial m (f.coeff m)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun m : Fin (N + 1) →₀ ℕ => l - m (Fin.last N))
      (t := Finset.range (l + 1)) (fun m _ => Finset.mem_range.mpr (by omega))]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdl : d ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext m
    simp only [Finset.mem_filter]
    refine and_congr_right fun hm => ?_
    have hml := hpart m hm
    omega
  rw [hsplit]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdl : d ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  unfold slicePoly
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rcases Finset.mem_filter.mp hm with ⟨hm_supp, hm_last⟩
  have hdeg := hf (MvPolynomial.mem_support_iff.mp hm_supp)
  rw [weight_one_eq_sum, Fin.sum_univ_castSucc] at hdeg
  have hsum_cast : ∑ j : Fin N, m j.castSucc = d := by omega
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, hm_last]
  have hprod : ∏ j : Fin N, (ρ * u j) ^ m j.castSucc =
      ρ ^ d * ∏ j : Fin N, (u j) ^ m j.castSucc := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_cast]
  have heq_u : (∏ j : Fin N, (u j) ^ (Finsupp.equivFunOnFinite.symm (fun i : Fin N => m i.castSucc) j)) =
      ∏ j : Fin N, (u j) ^ m j.castSucc := by
    refine Finset.prod_congr rfl fun j _ => by simp
  rw [hprod, heq_u]
  ring

lemma eval_slicePoly_zero {N l : ℕ} {f : MvPolynomial (Fin (N + 1)) ℝ} (hf : f.IsHomogeneous l) (u : Euc N) :
    MvPolynomial.eval (fun j => u j) (slicePoly N l 0 f) =
      MvPolynomial.eval (fun i => (northPole N) i) f := by
  have h := eval_eq_sum_slicePoly hf 0 1 u
  have hnp : WithLp.toLp 2 (Fin.lastCases (1 : ℝ) (fun j : Fin N => (0 : ℝ) * u j)) = northPole N := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [northPole]
  rw [hnp, Finset.sum_range_succ'] at h
  have hrest : ∑ d ∈ Finset.range l,
      (0 : ℝ) ^ (d + 1) * (1 : ℝ) ^ (l - (d + 1)) * MvPolynomial.eval (fun j => u j) (slicePoly N l (d + 1) f) = 0 := by
    refine Finset.sum_eq_zero fun d _ => by simp [zero_pow (Nat.succ_ne_zero d)]
  rw [hrest, zero_add] at h
  simpa using h.symm

lemma slicePoly_harmonic_recurrence {N l d : ℕ} (hd2 : 2 ≤ d) (hdl : d ≤ l)
    {f : MvPolynomial (Fin (N + 1)) ℝ}
    (hharm : (∑ i : Fin (N + 1), MvPolynomial.pderiv i (MvPolynomial.pderiv i f)) = 0) :
    (∑ k : Fin N, MvPolynomial.pderiv k (MvPolynomial.pderiv k (slicePoly N l d f))) +
      MvPolynomial.C (((l - d + 2 : ℕ) : ℝ) * ((l - d + 1 : ℕ) : ℝ)) * slicePoly N l (d - 2) f = 0 := by
  ext c
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
  have hm := congr_arg (fun P : MvPolynomial (Fin (N + 1)) ℝ => P.coeff (extFinsupp c (l - d))) hharm
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum, Fin.sum_univ_castSucc] at hm
  have hcast : ∀ k : Fin N,
      (MvPolynomial.pderiv k (MvPolynomial.pderiv k (slicePoly N l d f))).coeff c =
        (MvPolynomial.pderiv k.castSucc (MvPolynomial.pderiv k.castSucc f)).coeff (extFinsupp c (l - d)) := by
    intro k
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
      coeff_slicePoly]
    have heq : extFinsupp (c + Finsupp.single k 1 + Finsupp.single k 1) (l - d) =
        extFinsupp c (l - d) + Finsupp.single k.castSucc 1 + Finsupp.single k.castSucc 1 := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [extFinsupp_last, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last k)]
      · simp only [extFinsupp_castSucc, Finsupp.add_apply, Finsupp.single_apply, Fin.castSucc_inj]
    rw [heq]
    simp only [extFinsupp_castSucc, Finsupp.add_apply, Finsupp.single_eq_same]
  have hlast : (((l - d + 2 : ℕ) : ℝ) * ((l - d + 1 : ℕ) : ℝ)) * (slicePoly N l (d - 2) f).coeff c =
      (MvPolynomial.pderiv (Fin.last N) (MvPolynomial.pderiv (Fin.last N) f)).coeff (extFinsupp c (l - d)) := by
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, coeff_slicePoly]
    have heq : extFinsupp c (l - (d - 2)) =
        extFinsupp c (l - d) + Finsupp.single (Fin.last N) 1 + Finsupp.single (Fin.last N) 1 := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [extFinsupp_last, Finsupp.add_apply, Finsupp.single_eq_same]; omega
      · simp [extFinsupp_castSucc, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j).symm]
    rw [heq]
    simp only [extFinsupp_last, Finsupp.add_apply, Finsupp.single_eq_same]
    push_cast; ring
  simp_rw [hcast]
  rw [hlast]
  exact hm

lemma integral_sphere_odd_homogeneous_zero {N d : ℕ} (hodd : Odd d)
    {Q : MvPolynomial (Fin N) ℝ} (hQ : Q.IsHomogeneous d) :
    let S₀ := Metric.sphere (0 : Euc N) 1
    let σ₀ := (volume : Measure (Euc N)).toSphere
    let μ₀ : Measure S₀ := (σ₀ Set.univ)⁻¹ • σ₀
    ∫ u : S₀, MvPolynomial.eval (fun i => (u : Euc N) i) Q ∂μ₀ = 0 := by
  intro S₀ σ₀ μ₀
  let negIso : Euc N ≃ₗᵢ[ℝ] Euc N := LinearIsometryEquiv.neg ℝ
  let negS : S₀ → S₀ := fun u => ⟨-u.1, by
    have hu : ‖(u : Euc N)‖ = 1 := by simp [Metric.mem_sphere, dist_zero_right]
    rw [Metric.mem_sphere, dist_zero_right, norm_neg, hu]⟩
  have hcont : Continuous negS := (continuous_neg.comp continuous_subtype_val).subtype_mk _
  have hmp_σ : MeasurePreserving negS σ₀ σ₀ := by
    refine ⟨hcont.measurable, ?_⟩
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply hcont.measurable hA,
      Measure.toSphere_apply' volume (hcont.measurable hA),
      Measure.toSphere_apply' volume hA]
    congr 1
    have hpre : Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S₀ → Euc N) '' (negS ⁻¹' A)) =
        negIso ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S₀ → Euc N) '' A)) := by
      ext z
      constructor
      · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨r, hr, -u.1, ⟨negS u, hu, rfl⟩, by simp [negIso, smul_neg]⟩
      · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, hz⟩
        refine ⟨r, hr, -u.1, ⟨negS u, by
          change negS (negS u) ∈ A
          have : negS (negS u) = u := Subtype.ext (neg_neg u.1)
          rwa [this], rfl⟩, ?_⟩
        have h1 : r • u.1 = -z := hz
        calc r • (-u.1) = -(r • u.1) := smul_neg r u.1
          _ = -(-z) := by rw [h1]
          _ = z := neg_neg z
    rw [hpre]
    exact negIso.measurePreserving.measure_preimage_emb negIso.toHomeomorph.measurableEmbedding _
  have hmp : MeasurePreserving negS μ₀ μ₀ := hmp_σ.smul_measure _
  have hinv : ∫ u : S₀, MvPolynomial.eval (fun i => (u : Euc N) i) Q ∂μ₀ =
      ∫ u : S₀, MvPolynomial.eval (fun i => (negS u : Euc N) i) Q ∂μ₀ := by
    let hhe : Homeomorph S₀ S₀ :=
      { toFun := negS
        invFun := negS
        left_inv := fun u => Subtype.ext (neg_neg u.1)
        right_inv := fun u => Subtype.ext (neg_neg u.1)
        continuous_toFun := hcont
        continuous_invFun := hcont }
    have hme : MeasurableEmbedding negS := hhe.measurableEmbedding
    exact (hmp.integral_comp hme (fun u : S₀ => MvPolynomial.eval (fun i => (u : Euc N) i) Q)).symm
  have hneg : ∀ u : S₀, MvPolynomial.eval (fun i => (negS u : Euc N) i) Q =
      -MvPolynomial.eval (fun i => (u : Euc N) i) Q := fun u => by
    have hsmul : (negS u : Euc N) = (-1 : ℝ) • (u : Euc N) := by simp [negS]
    rw [hsmul, eval_smul_homogeneous hQ, hodd.neg_one_pow]
    ring
  simp_rw [hneg] at hinv
  rw [integral_neg] at hinv
  linarith

lemma gegenbauer_ode_basis_poly (N l r : ℕ) (h2r : 2 * r ≤ l) :
    let u : Polynomial ℝ := (1 - Polynomial.X ^ (2 : ℕ)) ^ r * Polynomial.X ^ (l - 2 * r)
    (1 - Polynomial.X ^ (2 : ℕ)) * Polynomial.derivative (Polynomial.derivative u) -
      Polynomial.C (N : ℝ) * Polynomial.X * Polynomial.derivative u +
      Polynomial.C ((l : ℝ) * ((l : ℝ) + (N : ℝ) - 1)) * u =
    (if r = 0 then 0 else
      Polynomial.C ((2 * (r : ℝ)) * (2 * (r : ℝ) + (N : ℝ) - 2)) *
        (1 - Polynomial.X ^ (2 : ℕ)) ^ (r - 1) * Polynomial.X ^ (l - 2 * r)) +
    (if l - 2 * r < 2 then 0 else
      Polynomial.C (((l - 2 * r : ℕ) : ℝ) * (((l - 2 * r : ℕ) : ℝ) - 1)) *
        (1 - Polynomial.X ^ (2 : ℕ)) ^ r * Polynomial.X ^ (l - 2 * r - 2)) := by
  intro u
  set k : ℕ := l - 2 * r
  have hl_eq : (l : ℝ) = 2 * (r : ℝ) + (k : ℝ) := by
    have : l = 2 * r + k := by omega
    exact_mod_cast this
  let W : Polynomial ℝ := 1 - Polynomial.X ^ (2 : ℕ)
  -- Evaluate at any t ∈ ℝ and use Polynomial.funext
  refine Polynomial.funext fun t => ?_
  have hX2 : t ^ (2 : ℕ) = 1 - (1 - t ^ (2 : ℕ)) := by ring
  -- Compute derivatives via HasDerivAt at t!
  have hd_u : ∀ s : ℝ, HasDerivAt (fun x : ℝ => u.eval x) ((Polynomial.derivative u).eval s) s :=
    fun s => Polynomial.hasDerivAt u s
  have hd_u1 : ∀ s : ℝ,
      (Polynomial.derivative u).eval s =
        (if r = 0 then 0 else -2 * (r : ℝ) * s * (1 - s ^ (2 : ℕ)) ^ (r - 1) * s ^ k) +
        (if k = 0 then 0 else (k : ℝ) * (1 - s ^ (2 : ℕ)) ^ r * s ^ (k - 1)) := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ => (1 - x ^ (2 : ℕ)) ^ r)
        (if r = 0 then 0 else -2 * (r : ℝ) * s * (1 - s ^ (2 : ℕ)) ^ (r - 1)) s := by
      cases r with
      | zero => simpa using hasDerivAt_const s (1 : ℝ)
      | succ r' =>
        have hpoly : HasDerivAt (fun x : ℝ => 1 - x ^ (2 : ℕ)) (-2 * s) s := by
          have := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s)
          refine this.congr_deriv ?_; ring
        refine (hpoly.pow (r' + 1)).congr_deriv ?_
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]; push_cast; ring
    have h2 : HasDerivAt (fun x : ℝ => x ^ k) (if k = 0 then 0 else (k : ℝ) * s ^ (k - 1)) s := by
      cases k with
      | zero => simpa using hasDerivAt_const s (1 : ℝ)
      | succ k' =>
        refine (hasDerivAt_pow (k' + 1) s).congr_deriv ?_
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    have hmul : HasDerivAt (fun x : ℝ => u.eval x)
        ((if r = 0 then 0 else -2 * (r : ℝ) * s * (1 - s ^ (2 : ℕ)) ^ (r - 1)) * s ^ k +
          (1 - s ^ (2 : ℕ)) ^ r * (if k = 0 then 0 else (k : ℝ) * s ^ (k - 1))) s := by
      have heq : (fun x : ℝ => u.eval x) = fun x => (1 - x ^ (2 : ℕ)) ^ r * x ^ k := by
        ext x; simp [u, k]
      rw [heq]; exact h1.mul h2
    have := (hd_u s).unique hmul
    rw [this]
    split_ifs <;> ring
  have hd_u2 : (Polynomial.derivative (Polynomial.derivative u)).eval t =
      (if r = 0 then 0 else
        (if r = 1 then 0 else 4 * (r : ℝ) * ((r : ℝ) - 1) * t ^ (2 : ℕ) * (1 - t ^ (2 : ℕ)) ^ (r - 2) * t ^ k) -
        2 * (r : ℝ) * (2 * (k : ℝ) + 1) * (1 - t ^ (2 : ℕ)) ^ (r - 1) * t ^ k) +
      (if k < 2 then 0 else (k : ℝ) * ((k : ℝ) - 1) * (1 - t ^ (2 : ℕ)) ^ r * t ^ (k - 2)) := by
    have hA : HasDerivAt (fun s : ℝ => if r = 0 then 0 else -2 * (r : ℝ) * s * (1 - s ^ (2 : ℕ)) ^ (r - 1) * s ^ k)
        (if r = 0 then 0 else
          (if r = 1 then 0 else 4 * (r : ℝ) * ((r : ℝ) - 1) * t ^ (2 : ℕ) * (1 - t ^ (2 : ℕ)) ^ (r - 2) * t ^ k) -
          2 * (r : ℝ) * ((k : ℝ) + 1) * (1 - t ^ (2 : ℕ)) ^ (r - 1) * t ^ k) t := by
      cases r with
      | zero => simpa using hasDerivAt_const t (0 : ℝ)
      | succ r' =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        have hfn : (fun s : ℝ => -2 * ((r' + 1 : ℕ) : ℝ) * s * (1 - s ^ (2 : ℕ)) ^ r' * s ^ k) =
            fun s => (-2 * ((r' + 1 : ℕ) : ℝ)) * ((1 - s ^ (2 : ℕ)) ^ r' * s ^ (k + 1)) := by
          ext s; rw [pow_succ]; ring
        rw [hfn]
        have h1 : HasDerivAt (fun s : ℝ => (1 - s ^ (2 : ℕ)) ^ r')
            (if r' = 0 then 0 else -2 * (r' : ℝ) * t * (1 - t ^ (2 : ℕ)) ^ (r' - 1)) t := by
          cases r' with
          | zero => simpa using hasDerivAt_const t (1 : ℝ)
          | succ r'' =>
            have hpoly : HasDerivAt (fun x : ℝ => 1 - x ^ (2 : ℕ)) (-2 * t) t := by
              have := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
              refine this.congr_deriv ?_; ring
            refine (hpoly.pow (r'' + 1)).congr_deriv ?_
            simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]; push_cast; ring
        have h2 := hasDerivAt_pow (k + 1) t
        refine ((h1.mul h2).const_mul (-2 * ((r' + 1 : ℕ) : ℝ))).congr_deriv ?_
        cases r' with
        | zero => simp; push_cast; ring
        | succ r'' =>
          simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Nat.succ.injEq,
            show r'' + 1 + 1 - 2 = r'' by omega]
          rw [pow_succ]; push_cast; ring
    have hB : HasDerivAt (fun s : ℝ => if k = 0 then 0 else (k : ℝ) * (1 - s ^ (2 : ℕ)) ^ r * s ^ (k - 1))
        ((if r = 0 then 0 else -2 * (r : ℝ) * (k : ℝ) * (1 - t ^ (2 : ℕ)) ^ (r - 1) * t ^ k) +
          (if k < 2 then 0 else (k : ℝ) * ((k : ℝ) - 1) * (1 - t ^ (2 : ℕ)) ^ r * t ^ (k - 2))) t := by
      cases k with
      | zero => simpa using hasDerivAt_const t (0 : ℝ)
      | succ k' =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        have hfn : (fun s : ℝ => ((k' + 1 : ℕ) : ℝ) * (1 - s ^ (2 : ℕ)) ^ r * s ^ k') =
            fun s => ((k' + 1 : ℕ) : ℝ) * ((1 - s ^ (2 : ℕ)) ^ r * s ^ k') := by ext s; ring
        rw [hfn]
        have h1 : HasDerivAt (fun s : ℝ => (1 - s ^ (2 : ℕ)) ^ r)
            (if r = 0 then 0 else -2 * (r : ℝ) * t * (1 - t ^ (2 : ℕ)) ^ (r - 1)) t := by
          cases r with
          | zero => simpa using hasDerivAt_const t (1 : ℝ)
          | succ r' =>
            have hpoly : HasDerivAt (fun x : ℝ => 1 - x ^ (2 : ℕ)) (-2 * t) t := by
              have := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
              refine this.congr_deriv ?_; ring
            refine (hpoly.pow (r' + 1)).congr_deriv ?_
            simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]; push_cast; ring
        have h2 : HasDerivAt (fun s : ℝ => s ^ k') (if k' = 0 then 0 else (k' : ℝ) * t ^ (k' - 1)) t := by
          cases k' with
          | zero => simpa using hasDerivAt_const t (1 : ℝ)
          | succ k'' =>
            refine (hasDerivAt_pow (k'' + 1) t).congr_deriv ?_
            simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        refine ((h1.mul h2).const_mul ((k' + 1 : ℕ) : ℝ)).congr_deriv ?_
        cases k' with
        | zero =>
          simp only [ite_true, mul_zero, add_zero, pow_zero, pow_one,
            show (1 : ℕ) < 2 by omega, Nat.cast_one]
          split_ifs <;> ring
        | succ k'' =>
          have hnot : ¬ (k'' + 1 + 1 < 2) := by omega
          simp only [Nat.succ_ne_zero, ite_false, hnot, Nat.add_sub_cancel,
            show k'' + 1 + 1 - 2 = k'' by omega]
          rw [pow_succ]; push_cast
          split_ifs <;> ring
    have hsum := hA.add hB
    have hfn : (fun s : ℝ => (Polynomial.derivative u).eval s) =
        (fun s : ℝ => if r = 0 then 0 else -2 * (r : ℝ) * s * (1 - s ^ (2 : ℕ)) ^ (r - 1) * s ^ k) +
          (fun s : ℝ => if k = 0 then 0 else (k : ℝ) * (1 - s ^ (2 : ℕ)) ^ r * s ^ (k - 1)) := funext hd_u1
    rw [← hfn] at hsum
    have heq := (Polynomial.hasDerivAt (Polynomial.derivative u) t).unique hsum
    rw [heq]
    split_ifs <;> ring
  -- Now evaluate LHS and RHS at t and check algebraically by cases on r (0, 1, ≥2) and k (0, 1, ≥2)!
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow, hd_u1 t, hd_u2]
  have hu_t : u.eval t = (1 - t ^ (2 : ℕ)) ^ r * t ^ k := by simp [u, k]
  rw [hu_t, hl_eq]
  -- Simplify the 9 combinations of (r = 0, r = 1, r = r'' + 2) and (k = 0, k = 1, k = k'' + 2)
  rcases r with _ | (_ | r'') <;> rcases k with _ | (_ | k'')
  · simp
  · simp
  · have hnot : ¬ (k'' + 2 < 2) := by omega
    simp only [ite_true, hnot, ite_false, Nat.add_sub_cancel,
      show k'' + 2 - 2 = k'' by omega, pow_zero, one_mul, Nat.cast_zero,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_zero]
    rw [pow_succ, pow_succ]; push_cast; ring
  · simp; ring
  · simp; ring
  · have hnot : ¬ (k'' + 2 < 2) := by omega
    simp only [Nat.succ_ne_zero, ite_true, hnot, ite_false, Nat.add_sub_cancel,
      show k'' + 2 - 2 = k'' by omega, pow_zero,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_zero]
    rw [pow_succ, pow_succ]; push_cast; ring
  · simp only [Nat.succ_ne_zero, ite_true, ite_false, Nat.add_sub_cancel,
      show r'' + 2 - 2 = r'' by omega, pow_zero, mul_one, Nat.cast_zero,
      show (0 : ℕ) < 2 by omega,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_zero]
    rw [pow_succ (1 - t ^ (2 : ℕ)) (r'' + 1), pow_succ (1 - t ^ (2 : ℕ)) r'']; push_cast; ring
  · simp only [Nat.succ_ne_zero, ite_true, ite_false, Nat.add_sub_cancel,
      show r'' + 2 - 2 = r'' by omega, pow_zero, mul_one,
      show (1 : ℕ) < 2 by omega,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_zero]
    rw [pow_succ (1 - t ^ (2 : ℕ)) (r'' + 1), pow_succ (1 - t ^ (2 : ℕ)) r'']; push_cast; ring
  · have hnot : ¬ (k'' + 2 < 2) := by omega
    have hrne1 : r'' + 2 ≠ 1 := by omega
    simp only [Nat.succ_ne_zero, hnot, hrne1, ite_false, Nat.add_sub_cancel,
      show r'' + 2 - 2 = r'' by omega, show k'' + 2 - 2 = k'' by omega,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_zero]
    rw [pow_succ (1 - t ^ (2 : ℕ)) (r'' + 1), pow_succ (1 - t ^ (2 : ℕ)) r'',
      pow_succ t (k'' + 1), pow_succ t k'']
    push_cast; ring

lemma harmonic_eigenvalue_at_northPole {N : ℕ} {α : ℝ} (hN : 0 < N) (hα0 : 0 < α) (hαn : α < (N : ℝ))
    (l : ℕ) (f : MvPolynomial (Fin (N + 1)) ℝ) (hf : f.IsHomogeneous l)
    (hharm : (∑ i : Fin (N + 1), MvPolynomial.pderiv i (MvPolynomial.pderiv i f)) = 0) :
    let S := Metric.sphere (0 : Euc (N + 1)) 1
    let σ := (volume : Measure (Euc (N + 1))).toSphere
    let μ : Measure S := (σ Set.univ)⁻¹ • σ
    let m := (N : ℝ) - α
    let β := m / 2
    let k : ℕ → ℝ := fun l => ∏ j ∈ Finset.range l, ((j : ℝ) + β) / ((j : ℝ) + (N : ℝ) - β)
    let np : S := ⟨northPole N, northPole_mem_sphere⟩
    let chord : S → ℝ := fun y => if np = y then 0 else ‖(np : Euc (N + 1)) - (y : Euc (N + 1))‖ ^ (-m)
    let L := ∫ y : S, chord y ∂μ
    0 < L ∧
      (∫ y : S, chord y * MvPolynomial.eval (fun i => (y : Euc (N + 1)) i) f ∂μ) / L =
        k l * MvPolynomial.eval (fun i => (northPole N) i) f := by
  intro S σ μ m β k np chord L
  haveI : Nontrivial (Euc N) := by
    have hdim : 0 < Module.finrank ℝ (Euc N) := by rw [finrank_euclideanSpace_fin]; exact hN
    exact Module.finrank_pos_iff.mp hdim
  haveI : Nontrivial (Euc (N + 1)) := by
    have hdim : 0 < Module.finrank ℝ (Euc (N + 1)) := by rw [finrank_euclideanSpace_fin]; omega
    exact Module.finrank_pos_iff.mp hdim
  let S₀ := Metric.sphere (0 : Euc N) 1
  let σ₀ := (volume : Measure (Euc N)).toSphere
  let μ₀ : Measure S₀ := (σ₀ Set.univ)⁻¹ • σ₀
  have hσ_ne : σ Set.univ ≠ 0 := by
    dsimp only [σ]
    rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)) (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
  have hσ_lt : σ Set.univ < ⊤ := measure_lt_top σ Set.univ
  have hσ_pos : 0 < (σ Set.univ).toReal := ENNReal.toReal_pos hσ_ne hσ_lt.ne
  have hσ₀_ne : σ₀ Set.univ ≠ 0 := by
    dsimp only [σ₀]
    rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
  have hσ₀_lt : σ₀ Set.univ < ⊤ := measure_lt_top σ₀ Set.univ
  have hσ₀_pos : 0 < (σ₀ Set.univ).toReal := ENNReal.toReal_pos hσ₀_ne hσ₀_lt.ne
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by
    constructor
    dsimp only [μ₀]
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hσ₀_ne hσ₀_lt.ne]
  have hμ₀_one : μ₀.real Set.univ = 1 := by
    rw [Measure.real, hμ₀_prob.measure_univ]; simp
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have ha_pos : 0 < (N : ℝ) / 2 - β := by dsimp [β, m]; linarith
  have hb_pos : 0 < (N : ℝ) / 2 := by positivity
  -- Step 1: Evaluate L using integral_chord_mul_continuous with F = 1
  have hL_eq : L = (σ Set.univ).toReal⁻¹ * ((σ₀ Set.univ).toReal * (2 : ℝ) ^ (-β) *
      betaInt ((N : ℝ) / 2 - β) ((N : ℝ) / 2)) := by
    have h1 := integral_chord_mul_continuous hN hα0 hαn (fun _ => (1 : ℝ)) continuous_const
    dsimp only [L, μ]
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    have hmul1 : (∫ y : S, chord y ∂σ) = ∫ y : S, chord y * (1 : ℝ) ∂σ := by simp
    rw [hmul1, h1]
    congr 2
    unfold betaInt
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h2t : 0 < 1 + t := by linarith [ht.1]
    rw [integral_const, hμ₀_one, smul_eq_mul, mul_one, mul_one,
      show 1 - t ^ (2 : ℕ) = (1 - t) * (1 + t) by ring, Real.mul_rpow h1t.le h2t.le,
      ← mul_assoc, ← Real.rpow_add h1t, show -β + ((N : ℝ) / 2 - 1) = (N : ℝ) / 2 - β - 1 by ring]
  have hbeta_pos : 0 < betaInt ((N : ℝ) / 2 - β) ((N : ℝ) / 2) := betaInt_pos ha_pos hb_pos
  have hL_pos : 0 < L := by
    rw [hL_eq]
    have h2b : 0 < (2 : ℝ) ^ (-β) := Real.rpow_pos_of_pos two_pos (-β)
    positivity
  refine ⟨hL_pos, ?_⟩
  -- Step 2: Define the spherical average polynomial avgPoly
  let a : ℕ → ℝ := fun r => ∫ u : S₀, MvPolynomial.eval (fun j => (u : Euc N) j) (slicePoly N l (2 * r) f) ∂μ₀
  let avgPoly : Polynomial ℝ :=
    ∑ r ∈ Finset.range (l / 2 + 1),
      Polynomial.C (a r) * (1 - Polynomial.X ^ (2 : ℕ)) ^ r * Polynomial.X ^ (l - 2 * r)
  have havg_eval : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      (∫ u : S₀, MvPolynomial.eval (fun i => (spherePtS N t u : Euc (N + 1)) i) f ∂μ₀) =
        avgPoly.eval t := by
    intro t ht
    have h1t : 0 ≤ 1 - t ^ (2 : ℕ) := by nlinarith [ht.1, ht.2]
    have hfun : ∀ u : S₀,
        MvPolynomial.eval (fun i => (spherePtS N t u : Euc (N + 1)) i) f =
          ∑ d ∈ Finset.range (l + 1),
            (Real.sqrt (1 - t ^ (2 : ℕ))) ^ d * t ^ (l - d) *
              MvPolynomial.eval (fun j => (u : Euc N) j) (slicePoly N l d f) := fun u => by
      have hpt : (spherePtS N t u : Euc (N + 1)) = spherePt N t u := by simp [spherePtS, ht]
      rw [hpt]
      exact eval_eq_sum_slicePoly hf (Real.sqrt (1 - t ^ (2 : ℕ))) t (u : Euc N)
    simp_rw [hfun]
    have hint_d : ∀ d ∈ Finset.range (l + 1),
        Integrable (fun u : S₀ => (Real.sqrt (1 - t ^ (2 : ℕ))) ^ d * t ^ (l - d) *
          MvPolynomial.eval (fun j => (u : Euc N) j) (slicePoly N l d f)) μ₀ := fun d _ => by
      have hc : Continuous (fun u : S₀ => (Real.sqrt (1 - t ^ (2 : ℕ))) ^ d * t ^ (l - d) *
          MvPolynomial.eval (fun j => (u : Euc N) j) (slicePoly N l d f)) :=
        continuous_const.mul (continuous_eval_mvPoly (slicePoly N l d f))
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_finset_sum_aux _ hint_d]
    have hterm : ∀ d ∈ Finset.range (l + 1),
        (∫ u : S₀, (Real.sqrt (1 - t ^ (2 : ℕ))) ^ d * t ^ (l - d) *
            MvPolynomial.eval (fun j => (u : Euc N) j) (slicePoly N l d f) ∂μ₀) =
          if Even d then (1 - t ^ (2 : ℕ)) ^ (d / 2) * t ^ (l - d) * a (d / 2) else 0 := by
      intro d hd
      rw [integral_const_mul]
      by_cases hev : Even d
      · rw [if_pos hev]
        rcases hev with ⟨r, hr⟩
        have hdr : d = 2 * r := by omega
        have hdiv : d / 2 = r := by omega
        rw [hdiv, hdr, pow_mul, Real.sq_sqrt h1t]
      · rw [if_neg hev]
        have hodd : Odd d := Nat.not_even_iff_odd.mp hev
        have hdl : d ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        rw [integral_sphere_odd_homogeneous_zero hodd (isHomogeneous_slicePoly hdl hf), mul_zero]
    rw [Finset.sum_congr rfl hterm]
    -- Match sum over even d ≤ l with sum over r ≤ l / 2
    have heval_sum : avgPoly.eval t = ∑ r ∈ Finset.range (l / 2 + 1),
        a r * (1 - t ^ (2 : ℕ)) ^ r * t ^ (l - 2 * r) := by
      change (Polynomial.evalRingHom t) avgPoly = _
      rw [show avgPoly = ∑ r ∈ Finset.range (l / 2 + 1),
        Polynomial.C (a r) * (1 - Polynomial.X ^ (2 : ℕ)) ^ r * Polynomial.X ^ (l - 2 * r) from rfl, map_sum]
      refine Finset.sum_congr rfl fun r _ => by simp
    rw [heval_sum]
    have hbij : ∑ d ∈ Finset.range (l + 1), (if Even d then (1 - t ^ (2 : ℕ)) ^ (d / 2) * t ^ (l - d) * a (d / 2) else 0) =
        ∑ r ∈ Finset.range (l / 2 + 1), (1 - t ^ (2 : ℕ)) ^ r * t ^ (l - 2 * r) * a r := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij (fun d => d / 2) ?_ ?_ ?_ ?_
      · intro d hd
        have hdl : d < l + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
        exact Finset.mem_range.mpr (by omega)
      · intro d₁ hd₁ d₂ hd₂ heq
        dsimp only at heq
        rcases (Finset.mem_filter.mp hd₁).2 with ⟨r₁, hr₁⟩
        rcases (Finset.mem_filter.mp hd₂).2 with ⟨r₂, hr₂⟩
        omega
      · intro r hr
        have hrl : 2 * r < l + 1 := by
          have := Finset.mem_range.mp hr; omega
        refine ⟨2 * r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrl, ⟨r, by omega⟩⟩, by dsimp only; omega⟩
      · intro d hd
        rcases (Finset.mem_filter.mp hd).2 with ⟨r, hr⟩
        have h2 : 2 * (d / 2) = d := by omega
        rw [h2]
    rw [hbij]
    refine Finset.sum_congr rfl fun r _ => by ring
  -- Step 3: avgPoly.eval 1 = eval northPole f
  have havg_one : avgPoly.eval 1 = MvPolynomial.eval (fun i => (northPole N) i) f := by
    have h := havg_eval 1 (by norm_num)
    rw [← h]
    have hfun : ∀ u : S₀, MvPolynomial.eval (fun i => (spherePtS N 1 u : Euc (N + 1)) i) f =
        MvPolynomial.eval (fun i => (northPole N) i) f := fun u => by
      have hpt : (spherePtS N 1 u : Euc (N + 1)) = northPole N := by
        have h1 : (spherePtS N 1 u : Euc (N + 1)) = spherePt N 1 u := by simp [spherePtS]
        rw [h1]
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [spherePt, northPole]
      rw [hpt]
    simp_rw [hfun]
    rw [integral_const, hμ₀_one, smul_eq_mul, one_mul]
  -- Step 4: Recurrence on a r from Δ f = 0 + sphere average identity
  have ha_rec : ∀ r : ℕ, 2 * (r + 1) ≤ l →
      (2 * ((r + 1 : ℕ) : ℝ)) * (2 * ((r + 1 : ℕ) : ℝ) + (N : ℝ) - 2) * a (r + 1) +
        (((l - 2 * r : ℕ) : ℝ) * (((l - 2 * r : ℕ) : ℝ) - 1)) * a r = 0 := by
    intro r h2r1
    have hrec := slicePoly_harmonic_recurrence (N := N) (l := l) (d := 2 * (r + 1)) (by omega) h2r1 hharm
    have hint1 : Integrable (fun u : S₀ =>
        MvPolynomial.eval (fun j => (u : Euc N) j)
          (∑ k : Fin N, MvPolynomial.pderiv k (MvPolynomial.pderiv k (slicePoly N l (2 * (r + 1)) f)))) μ₀ :=
      (continuous_eval_mvPoly _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun u : S₀ =>
        MvPolynomial.eval (fun j => (u : Euc N) j) (slicePoly N l (2 * r) f)) μ₀ :=
      (continuous_eval_mvPoly _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint0 : (∫ u : S₀, MvPolynomial.eval (fun j => (u : Euc N) j)
        ((∑ k : Fin N, MvPolynomial.pderiv k (MvPolynomial.pderiv k (slicePoly N l (2 * (r + 1)) f))) +
          MvPolynomial.C (((l - 2 * (r + 1) + 2 : ℕ) : ℝ) * ((l - 2 * (r + 1) + 1 : ℕ) : ℝ)) *
            slicePoly N l (2 * (r + 1) - 2) f) ∂μ₀) = 0 := by
      rw [hrec]; simp
    have hsub2 : 2 * (r + 1) - 2 = 2 * r := by omega
    rw [hsub2] at hint0
    have hsplit : (∫ u : S₀, MvPolynomial.eval (fun j => (u : Euc N) j)
          ((∑ k : Fin N, MvPolynomial.pderiv k (MvPolynomial.pderiv k (slicePoly N l (2 * (r + 1)) f))) +
            MvPolynomial.C (((l - 2 * (r + 1) + 2 : ℕ) : ℝ) * ((l - 2 * (r + 1) + 1 : ℕ) : ℝ)) *
              slicePoly N l (2 * r) f) ∂μ₀) =
        (∫ u : S₀, MvPolynomial.eval (fun j => (u : Euc N) j)
          (∑ k : Fin N, MvPolynomial.pderiv k (MvPolynomial.pderiv k (slicePoly N l (2 * (r + 1)) f))) ∂μ₀) +
        (((l - 2 * (r + 1) + 2 : ℕ) : ℝ) * ((l - 2 * (r + 1) + 1 : ℕ) : ℝ)) * a r := by
      have hfun : (fun u : S₀ => MvPolynomial.eval (fun j => (u : Euc N) j)
            ((∑ k : Fin N, MvPolynomial.pderiv k (MvPolynomial.pderiv k (slicePoly N l (2 * (r + 1)) f))) +
              MvPolynomial.C (((l - 2 * (r + 1) + 2 : ℕ) : ℝ) * ((l - 2 * (r + 1) + 1 : ℕ) : ℝ)) *
                slicePoly N l (2 * r) f)) =
          fun u : S₀ => MvPolynomial.eval (fun j => (u : Euc N) j)
              (∑ k : Fin N, MvPolynomial.pderiv k (MvPolynomial.pderiv k (slicePoly N l (2 * (r + 1)) f))) +
            (((l - 2 * (r + 1) + 2 : ℕ) : ℝ) * ((l - 2 * (r + 1) + 1 : ℕ) : ℝ)) *
              MvPolynomial.eval (fun j => (u : Euc N) j) (slicePoly N l (2 * r) f) := by
        ext u; simp
      rw [hfun, integral_add hint1 (hint2.const_mul _), integral_const_mul]
    rw [hsplit, integral_sphere_laplacian_homogeneous hN (by omega) (isHomogeneous_slicePoly h2r1 hf)] at hint0
    have hc1 : l - 2 * (r + 1) + 2 = l - 2 * r := by omega
    have hc2 : ((l - 2 * (r + 1) + 1 : ℕ) : ℝ) = ((l - 2 * r : ℕ) : ℝ) - 1 := by
      have hnat : l - 2 * (r + 1) + 1 = l - 2 * r - 1 := by omega
      rw [hnat, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hc1, hc2, Nat.cast_mul, Nat.cast_ofNat] at hint0
    exact hint0
  -- Step 5: avgPoly satisfies the Gegenbauer ODE!
  have havg_ode :
      (1 - Polynomial.X ^ (2 : ℕ)) * Polynomial.derivative (Polynomial.derivative avgPoly) -
        Polynomial.C (N : ℝ) * Polynomial.X * Polynomial.derivative avgPoly +
        Polynomial.C ((l : ℝ) * ((l : ℝ) + (N : ℝ) - 1)) * avgPoly = 0 := by
    let uPoly : ℕ → Polynomial ℝ := fun r => (1 - Polynomial.X ^ (2 : ℕ)) ^ r * Polynomial.X ^ (l - 2 * r)
    have hlin : (1 - Polynomial.X ^ (2 : ℕ)) * Polynomial.derivative (Polynomial.derivative avgPoly) -
          Polynomial.C (N : ℝ) * Polynomial.X * Polynomial.derivative avgPoly +
          Polynomial.C ((l : ℝ) * ((l : ℝ) + (N : ℝ) - 1)) * avgPoly =
        ∑ r ∈ Finset.range (l / 2 + 1), Polynomial.C (a r) *
          ((1 - Polynomial.X ^ (2 : ℕ)) * Polynomial.derivative (Polynomial.derivative (uPoly r)) -
            Polynomial.C (N : ℝ) * Polynomial.X * Polynomial.derivative (uPoly r) +
            Polynomial.C ((l : ℝ) * ((l : ℝ) + (N : ℝ) - 1)) * uPoly r) := by
      have havg_eq : avgPoly = ∑ r ∈ Finset.range (l / 2 + 1), Polynomial.C (a r) * uPoly r := by
        dsimp only [avgPoly, uPoly]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [havg_eq, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Polynomial.derivative_C_mul]
      ring
    rw [hlin]
    have hterm : ∀ r ∈ Finset.range (l / 2 + 1),
        Polynomial.C (a r) *
          ((1 - Polynomial.X ^ (2 : ℕ)) * Polynomial.derivative (Polynomial.derivative (uPoly r)) -
            Polynomial.C (N : ℝ) * Polynomial.X * Polynomial.derivative (uPoly r) +
            Polynomial.C ((l : ℝ) * ((l : ℝ) + (N : ℝ) - 1)) * uPoly r) =
        (if r = 0 then 0 else
          Polynomial.C (a r * (2 * (r : ℝ)) * (2 * (r : ℝ) + (N : ℝ) - 2)) *
            (1 - Polynomial.X ^ (2 : ℕ)) ^ (r - 1) * Polynomial.X ^ (l - 2 * r)) +
        (if l - 2 * r < 2 then 0 else
          Polynomial.C (a r * ((l - 2 * r : ℕ) : ℝ) * (((l - 2 * r : ℕ) : ℝ) - 1)) *
            (1 - Polynomial.X ^ (2 : ℕ)) ^ r * Polynomial.X ^ (l - 2 * r - 2)) := by
      intro r hr
      have h2r : 2 * r ≤ l := by have := Finset.mem_range.mp hr; omega
      rw [gegenbauer_ode_basis_poly N l r h2r, mul_add]
      congr 1
      · split_ifs
        · simp
        · simp only [map_mul]; ring
      · split_ifs
        · simp
        · simp only [map_mul]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    -- Re-index the first sum (r = s + 1 for s ∈ range (l / 2)) and the second sum (r = s for s ∈ range (l / 2))
    have hsum1 : ∑ r ∈ Finset.range (l / 2 + 1),
          (if r = 0 then 0 else
            Polynomial.C (a r * (2 * (r : ℝ)) * (2 * (r : ℝ) + (N : ℝ) - 2)) *
              (1 - Polynomial.X ^ (2 : ℕ)) ^ (r - 1) * Polynomial.X ^ (l - 2 * r)) =
        ∑ s ∈ Finset.range (l / 2),
          Polynomial.C (a (s + 1) * (2 * ((s + 1 : ℕ) : ℝ)) * (2 * ((s + 1 : ℕ) : ℝ) + (N : ℝ) - 2)) *
            (1 - Polynomial.X ^ (2 : ℕ)) ^ s * Polynomial.X ^ (l - 2 * s - 2) := by
      rw [Finset.sum_range_succ']
      simp only [ite_true, add_zero, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun s _ => ?_
      have he : l - 2 * (s + 1) = l - 2 * s - 2 := by omega
      rw [he]
    have hsum2 : ∑ r ∈ Finset.range (l / 2 + 1),
          (if l - 2 * r < 2 then 0 else
            Polynomial.C (a r * ((l - 2 * r : ℕ) : ℝ) * (((l - 2 * r : ℕ) : ℝ) - 1)) *
              (1 - Polynomial.X ^ (2 : ℕ)) ^ r * Polynomial.X ^ (l - 2 * r - 2)) =
        ∑ s ∈ Finset.range (l / 2),
          Polynomial.C (a s * ((l - 2 * s : ℕ) : ℝ) * (((l - 2 * s : ℕ) : ℝ) - 1)) *
            (1 - Polynomial.X ^ (2 : ℕ)) ^ s * Polynomial.X ^ (l - 2 * s - 2) := by
      rw [Finset.sum_range_succ]
      have hlast : l - 2 * (l / 2) < 2 := by omega
      rw [if_pos hlast, add_zero]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' : ¬ (l - 2 * s < 2) := by have := Finset.mem_range.mp hs; omega
      rw [if_neg hs']
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s hs => ?_
    have h2s1 : 2 * (s + 1) ≤ l := by have := Finset.mem_range.mp hs; omega
    have hzero : a (s + 1) * (2 * ((s + 1 : ℕ) : ℝ)) * (2 * ((s + 1 : ℕ) : ℝ) + (N : ℝ) - 2) +
        a s * ((l - 2 * s : ℕ) : ℝ) * (((l - 2 * s : ℕ) : ℝ) - 1) = 0 := by
      linarith [ha_rec s h2s1]
    calc Polynomial.C (a (s + 1) * (2 * ((s + 1 : ℕ) : ℝ)) * (2 * ((s + 1 : ℕ) : ℝ) + (N : ℝ) - 2)) *
            (1 - Polynomial.X ^ (2 : ℕ)) ^ s * Polynomial.X ^ (l - 2 * s - 2) +
          Polynomial.C (a s * ((l - 2 * s : ℕ) : ℝ) * (((l - 2 * s : ℕ) : ℝ) - 1)) *
            (1 - Polynomial.X ^ (2 : ℕ)) ^ s * Polynomial.X ^ (l - 2 * s - 2)
        = Polynomial.C (a (s + 1) * (2 * ((s + 1 : ℕ) : ℝ)) * (2 * ((s + 1 : ℕ) : ℝ) + (N : ℝ) - 2) +
            a s * ((l - 2 * s : ℕ) : ℝ) * (((l - 2 * s : ℕ) : ℝ) - 1)) *
            (1 - Polynomial.X ^ (2 : ℕ)) ^ s * Polynomial.X ^ (l - 2 * s - 2) := by rw [map_add]; ring
      _ = 0 := by rw [hzero, map_zero, zero_mul, zero_mul]
  -- Step 6: Identify avgPoly = C (eval northPole f / G(1)) * G via ODE uniqueness!
  let ν : ℝ := (N : ℝ) / 2 - 1
  let G : Polynomial ℝ := rodriguesPoly l ν
  have hG1_ne : G.eval 1 ≠ 0 := by
    rw [rodriguesPoly_eval_one]
    refine mul_ne_zero (pow_ne_zero l (by norm_num)) ?_
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    dsimp only [ν]; linarith
  let Qdiff : Polynomial ℝ := Polynomial.C (G.eval 1) * avgPoly - Polynomial.C (avgPoly.eval 1) * G
  have hQdiff_ode :
      (1 - Polynomial.X ^ (2 : ℕ)) * Polynomial.derivative (Polynomial.derivative Qdiff) -
        Polynomial.C (N : ℝ) * Polynomial.X * Polynomial.derivative Qdiff +
        Polynomial.C ((l : ℝ) * ((l : ℝ) + (N : ℝ) - 1)) * Qdiff = 0 := by
    have hG_ode := rodriguesPoly_gegenbauer_ode N l
    dsimp only [Qdiff]
    simp only [map_sub, Polynomial.derivative_C_mul]
    calc (1 - Polynomial.X ^ (2 : ℕ)) *
            (Polynomial.C (G.eval 1) * Polynomial.derivative (Polynomial.derivative avgPoly) -
              Polynomial.C (avgPoly.eval 1) * Polynomial.derivative (Polynomial.derivative G)) -
          Polynomial.C (N : ℝ) * Polynomial.X *
            (Polynomial.C (G.eval 1) * Polynomial.derivative avgPoly -
              Polynomial.C (avgPoly.eval 1) * Polynomial.derivative G) +
          Polynomial.C ((l : ℝ) * ((l : ℝ) + (N : ℝ) - 1)) *
            (Polynomial.C (G.eval 1) * avgPoly - Polynomial.C (avgPoly.eval 1) * G)
        = Polynomial.C (G.eval 1) *
            ((1 - Polynomial.X ^ (2 : ℕ)) * Polynomial.derivative (Polynomial.derivative avgPoly) -
              Polynomial.C (N : ℝ) * Polynomial.X * Polynomial.derivative avgPoly +
              Polynomial.C ((l : ℝ) * ((l : ℝ) + (N : ℝ) - 1)) * avgPoly) -
          Polynomial.C (avgPoly.eval 1) *
            ((1 - Polynomial.X ^ (2 : ℕ)) * Polynomial.derivative (Polynomial.derivative G) -
              Polynomial.C (N : ℝ) * Polynomial.X * Polynomial.derivative G +
              Polynomial.C ((l : ℝ) * ((l : ℝ) + (N : ℝ) - 1)) * G) := by ring
      _ = 0 := by rw [havg_ode, hG_ode]; ring
  have hQdiff_1 : Qdiff.eval 1 = 0 := by
    simp [Qdiff]; ring
  have hQdiff_zero : Qdiff = 0 := gegenbauer_ode_unique hN Qdiff hQdiff_ode hQdiff_1
  have havg_eq_G : ∀ t : ℝ, avgPoly.eval t = (MvPolynomial.eval (fun i => (northPole N) i) f / G.eval 1) * G.eval t := by
    intro t
    have ht := congr_arg (fun P : Polynomial ℝ => P.eval t) hQdiff_zero
    simp only [Qdiff, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero] at ht
    rw [havg_one] at ht
    field_simp [hG1_ne]
    linarith
  -- Step 7: Plug into integral_chord_mul_continuous + rodrigues_ibp!
  have hF_cont : Continuous (fun y : S => MvPolynomial.eval (fun i => (y : Euc (N + 1)) i) f) :=
    continuous_eval_mvPoly f
  have hint_f := integral_chord_mul_continuous hN hα0 hαn
    (fun y : S => MvPolynomial.eval (fun i => (y : Euc (N + 1)) i) f) hF_cont
  have hnum_eq : (∫ y : S, chord y * MvPolynomial.eval (fun i => (y : Euc (N + 1)) i) f ∂μ) =
      (σ Set.univ).toReal⁻¹ * ((σ₀ Set.univ).toReal * (2 : ℝ) ^ (-β) *
        ((MvPolynomial.eval (fun i => (northPole N) i) f / G.eval 1) *
          (G.eval 1 * k l * betaInt ((N : ℝ) / 2 - β) ((N : ℝ) / 2)))) := by
    dsimp only [μ]
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, hint_f]
    congr 2
    have hcongr : ∫ t in Set.Ioo (-1 : ℝ) 1,
          (1 - t) ^ (-β) * (1 - t ^ (2 : ℕ)) ^ ((N : ℝ) / 2 - 1) *
            (∫ u : S₀, MvPolynomial.eval (fun i => (spherePtS N t u : Euc (N + 1)) i) f ∂μ₀) =
        (MvPolynomial.eval (fun i => (northPole N) i) f / G.eval 1) *
          ∫ t in Set.Ioo (-1 : ℝ) 1, (1 - t) ^ (-β) * (1 - t ^ (2 : ℕ)) ^ ν * G.eval t := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      rw [havg_eval t (Set.Ioo_subset_Icc_self ht), havg_eq_G t]
      dsimp only [ν]; ring
    rw [hcongr, rodrigues_ibp hN hα0 hαn l]
  rw [hnum_eq, hL_eq]
  set B : ℝ := betaInt ((N : ℝ) / 2 - β) ((N : ℝ) / 2)
  have hB : B ≠ 0 := hbeta_pos.ne'
  have h2b : (2 : ℝ) ^ (-β) ≠ 0 := (Real.rpow_pos_of_pos two_pos (-β)).ne'
  have hσ_ne' : (σ Set.univ).toReal ≠ 0 := hσ_pos.ne'
  have hσ₀_ne' : (σ₀ Set.univ).toReal ≠ 0 := hσ₀_pos.ne'
  field_simp [hG1_ne, hB, h2b, hσ_ne', hσ₀_ne']

end TfcRemark11SphereAux

/-! ### Section 7: Main Theorem -/

theorem Conjectures.Tfc.Remark11SphereTransport : (by
    classical
    exact
    ∀ (N : ℕ) (α : ℝ), 0 < N → 0 < α → α < (N : ℝ) →
    let n : ℝ := N
    let X := EuclideanSpace ℝ (Fin N)
    let Z := EuclideanSpace ℝ (Fin (N+1))
    let ω : X → Z := fun x => WithLp.toLp 2
      (Fin.lastCases ((1-‖x‖^(2:ℕ))/(1+‖x‖^(2:ℕ)))
        (fun i : Fin N => 2*x i/(1+‖x‖^(2:ℕ))))
    let Ω : X → ℝ := fun x => 2/(1+‖x‖^(2:ℕ))
    let S := Metric.sphere (0 : Z) 1
    let σ := (MeasureTheory.volume : MeasureTheory.Measure Z).toSphere
    let μ : MeasureTheory.Measure S := (σ Set.univ)⁻¹ • σ
    let m := n-α
    let β := m/2
    let p := (n+α+2)/(n+1)
    let q := 2*(n+2)/(n+1)
    let d := 2-p
    let c := p*(n+α)/d
    let k : ℕ → ℝ := fun l => ∏ j ∈ Finset.range l, ((j:ℝ)+β)/((j:ℝ)+n-β)
    let chord := fun (x y : S) => if x=y then 0 else ‖(x:Z)-(y:Z)‖^(-m)
    (∀ x : X, ‖ω x‖ = 1) ∧
    (∀ x y : X, ‖ω x-ω y‖^(2:ℕ) = Ω x*Ω y*‖x-y‖^(2:ℕ)) ∧
    (∀ hω : ∀ x : X, ω x ∈ S,
      MeasureTheory.Measure.map (fun x : X => (⟨ω x,hω x⟩ : S))
        ((MeasureTheory.volume : MeasureTheory.Measure X).withDensity (fun x => ENNReal.ofReal ((Ω x)^N))) = σ) ∧
    (∀ l, 0 < k l ∧ k (l+1) < k l) ∧
    (∀ pole : S,
      let L := ∫ y : S, chord pole y ∂μ
      let op := fun (F : S → ℝ) x => (∫ y : S, chord x y * F y ∂μ)/L
      0 < L ∧
      ∀ (l : ℕ) (f : MvPolynomial (Fin (N+1)) ℝ), f.IsHomogeneous l →
        (∑ i : Fin (N+1), MvPolynomial.pderiv i (MvPolynomial.pderiv i f)) = 0 →
        ∀ x : S, op (fun y : S => MvPolynomial.eval (fun i => (y:Z) i) f) x =
          k l * MvPolynomial.eval (fun i => (x:Z) i) f) ∧
    (∀ x : X,
      let s := ‖x‖^(2:ℕ)
      let h := 1+ω x (Fin.last N)
      0 < h ∧
      p*(n+α)/α / (d*(1+s)+(q-p)*m/α) = c/(n+2+α*s) ∧
      (c/(n+2+α*s))⁻¹ = k 2+(k 1-k 2)/h)) := by
  classical
  intro N α hN hα0 hαn n X Z ω Ω S σ μ m β p q d c k chord
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1a: ‖ω x‖ = 1
    exact fun x => TfcRemark11SphereAux.norm_omegaFun x
  · -- Part 1b: ‖ω x - ω y‖^2 = Ω x * Ω y * ‖x - y‖^2
    exact fun x y => TfcRemark11SphereAux.dist_sq_omegaFun x y
  · -- Part 2: Stereographic Jacobian pushforward
    intro hω
    exact TfcRemark11SphereAux.map_omegaFun_withDensity_eq_toSphere hN hω
  · -- Part 3: Eigenvalue positivity and strict decrease
    exact TfcRemark11SphereAux.k_pos_and_strictAnti hα0 hαn
  · -- Part 4/5: Funk-Hecke spherical harmonic eigenvalues
    intro pole L op
    let np : S := ⟨TfcRemark11SphereAux.northPole N, TfcRemark11SphereAux.northPole_mem_sphere⟩
    -- Helper: orthogonal invariance of ∫ chord x y * F y ∂μ
    have hrot : ∀ (x : S) (F : S → ℝ),
        let U := TfcRemark11SphereAux.householderIso (TfcRemark11SphereAux.northPole N) (x : Z)
          TfcRemark11SphereAux.norm_northPole (by simpa [Metric.mem_sphere, dist_zero_right] using x.2)
        (∫ y : S, chord x y * F y ∂μ) =
          ∫ y : S, chord np y * F (TfcRemark11SphereAux.sphereMapOfIso U y) ∂μ := by
      intro x F U
      have hU_np : TfcRemark11SphereAux.sphereMapOfIso U np = x := by
        apply Subtype.ext
        exact TfcRemark11SphereAux.householderIso_apply _ _ _ _
      have hmp := TfcRemark11SphereAux.measurePreserving_probSphere_of_iso U
      let hhe : Homeomorph S S :=
        { toFun := TfcRemark11SphereAux.sphereMapOfIso U
          invFun := TfcRemark11SphereAux.sphereMapOfIso U.symm
          left_inv := fun y => Subtype.ext (U.symm_apply_apply y.1)
          right_inv := fun y => Subtype.ext (U.apply_symm_apply y.1)
          continuous_toFun := (U.continuous.comp continuous_subtype_val).subtype_mk _
          continuous_invFun := (U.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
      have hme : MeasurableEmbedding (TfcRemark11SphereAux.sphereMapOfIso U) := hhe.measurableEmbedding
      have hcomp := hmp.integral_comp hme (fun y : S => chord x y * F y)
      rw [← hcomp]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have hchord_inv : chord x (TfcRemark11SphereAux.sphereMapOfIso U y) = chord np y := by
        dsimp only [chord]
        rw [← hU_np]
        have hiff : TfcRemark11SphereAux.sphereMapOfIso U np = TfcRemark11SphereAux.sphereMapOfIso U y ↔ np = y := by
          constructor
          · intro h; exact Subtype.ext (U.injective (congr_arg Subtype.val h))
          · intro h; rw [h]
        by_cases hny : np = y
        · rw [if_pos (hiff.mpr hny), if_pos hny]
        · rw [if_neg (fun h => hny (hiff.mp h)), if_neg hny]
          have hnorm : ‖(TfcRemark11SphereAux.sphereMapOfIso U np : Z) - (TfcRemark11SphereAux.sphereMapOfIso U y : Z)‖ =
              ‖(np : Z) - (y : Z)‖ := by
            change ‖U (np : Z) - U (y : Z)‖ = ‖(np : Z) - (y : Z)‖
            rw [← map_sub, U.norm_map]
          rw [hnorm]
      change chord x (TfcRemark11SphereAux.sphereMapOfIso U y) * F (TfcRemark11SphereAux.sphereMapOfIso U y) =
          chord np y * F (TfcRemark11SphereAux.sphereMapOfIso U y)
      rw [hchord_inv]
    -- L is independent of pole
    have hL_np : L = ∫ y : S, chord np y ∂μ := by
      have h := hrot pole (fun _ => (1 : ℝ))
      simpa [L] using h
    have hnp0 := TfcRemark11SphereAux.harmonic_eigenvalue_at_northPole hN hα0 hαn 0 (0 : MvPolynomial (Fin (N + 1)) ℝ)
      (MvPolynomial.isHomogeneous_zero _ _ 0) (by simp)
    have hL_pos : 0 < L := by
      rw [hL_np]; exact hnp0.1
    refine ⟨hL_pos, ?_⟩
    intro l f hf hharm x
    let U := TfcRemark11SphereAux.householderIso (TfcRemark11SphereAux.northPole N) (x : Z)
      TfcRemark11SphereAux.norm_northPole (by simpa [Metric.mem_sphere, dist_zero_right] using x.2)
    let g := TfcRemark11SphereAux.mvPolyCompIso U f
    have hg_hom : g.IsHomogeneous l := TfcRemark11SphereAux.isHomogeneous_mvPolyCompIso U hf
    have hg_harm : (∑ i : Fin (N + 1), MvPolynomial.pderiv i (MvPolynomial.pderiv i g)) = 0 := by
      rw [TfcRemark11SphereAux.laplacian_mvPolyCompIso, hharm, TfcRemark11SphereAux.mvPolyCompIso, map_zero]
    have heig := (TfcRemark11SphereAux.harmonic_eigenvalue_at_northPole hN hα0 hαn l g hg_hom hg_harm).2
    have hU_np : U (TfcRemark11SphereAux.northPole N) = (x : Z) :=
      TfcRemark11SphereAux.householderIso_apply _ _ _ _
    have hg_np : MvPolynomial.eval (fun i => (TfcRemark11SphereAux.northPole N) i) g =
        MvPolynomial.eval (fun i => (x : Z) i) f := by
      rw [TfcRemark11SphereAux.eval_mvPolyCompIso, hU_np]
    dsimp only [op]
    rw [hL_np, hrot x (fun y : S => MvPolynomial.eval (fun i => (y : Z) i) f)]
    have hfun : ∀ y : S, MvPolynomial.eval (fun i => ((TfcRemark11SphereAux.sphereMapOfIso U y : S) : Z) i) f =
        MvPolynomial.eval (fun i => (y : Z) i) g := fun y =>
      (TfcRemark11SphereAux.eval_mvPolyCompIso U f (y : Z)).symm
    have hfun_eq : (fun y : S => chord np y * MvPolynomial.eval (fun i => ((TfcRemark11SphereAux.sphereMapOfIso U y : S) : Z) i) f) =
        fun y : S => chord np y * MvPolynomial.eval (fun i => (y : Z) i) g :=
      funext fun y => by rw [hfun y]
    rw [hfun_eq, heig, hg_np]
  · -- Part 6: Multiplier identities
    exact fun x => TfcRemark11SphereAux.multiplier_identities hN hα0 hαn x

end

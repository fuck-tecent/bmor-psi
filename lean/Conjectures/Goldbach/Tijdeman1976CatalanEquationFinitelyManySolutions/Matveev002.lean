import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.RingTheory.Ideal.Norm.RelNorm

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.ExactInterp -/
section
open Complex Metric Set Filter Topology

namespace Matveev

lemma exists_eq_pow_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a : ℂ} {n : ℕ}
    (hn : (n : ℕ∞) ≤ analyticOrderAt f a) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, f z = (z - a) ^ n * g z := by
  classical
  have hfa : AnalyticAt ℂ f a := hf.analyticAt a
  obtain ⟨g₀, hg₀, hev⟩ := (natCast_le_analyticOrderAt hfa).mp hn
  set g : ℂ → ℂ := fun z ↦ if z = a then g₀ a else f z / (z - a) ^ n with hg
  have hfg : ∀ z, f z = (z - a) ^ n * g z := by
    intro z
    by_cases hz : z = a
    · subst hz
      have := hev.self_of_nhds
      simp only [smul_eq_mul] at this
      rw [this]
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp [hg]
      · simp [hg, zero_pow hpos.ne']
    · have : (z - a) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
      simp only [hg, hz, ↓reduceIte]
      field_simp
  refine ⟨g, fun z ↦ ?_, hfg⟩
  by_cases hz : z = a
  · subst hz
    
    have heq : g =ᶠ[𝓝 z] g₀ := by
      filter_upwards [hev] with w hw
      by_cases hwa : w = z
      · simp [hg, hwa]
      · have : (w - z) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hwa)
        simp only [hg, hwa, ↓reduceIte, smul_eq_mul] at hw ⊢
        rw [hw]; field_simp
    exact (hg₀.differentiableAt).congr_of_eventuallyEq heq
  · 
    have heq : g =ᶠ[𝓝 z] fun w ↦ f w / (w - a) ^ n := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simp [hg, hw]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
    exact (hf z).div ((differentiableAt_id.sub_const a).pow n)
      (pow_ne_zero _ (sub_ne_zero.mpr hz))

noncomputable def prodPow (Z : Finset ℂ) (m : ℕ) (ζ : ℂ) : ℂ := ∏ a ∈ Z, (ζ - a) ^ m

lemma exists_eq_prodPow_mul {G : ℂ → ℂ} (hG : Differentiable ℂ G) (Z : Finset ℂ) (m : ℕ)
    (hz : ∀ a ∈ Z, (m : ℕ∞) ≤ analyticOrderAt G a) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ ζ, G ζ = prodPow Z m ζ * g ζ := by
  classical
  induction Z using Finset.induction with
  | empty => exact ⟨G, hG, fun ζ ↦ by simp [prodPow]⟩
  | insert b s hb ih =>
    obtain ⟨g, hg, hGg⟩ := ih fun a ha ↦ hz a (Finset.mem_insert_of_mem ha)
    
    have hPb : prodPow s m b ≠ 0 := by
      unfold prodPow
      exact Finset.prod_ne_zero_iff.mpr fun a ha ↦
        pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hb (h ▸ ha))
    have hPan : AnalyticAt ℂ (prodPow s m) b := by
      unfold prodPow
      exact Finset.analyticAt_fun_prod _ fun a _ ↦ (analyticAt_id.sub analyticAt_const).pow m
    have hord : analyticOrderAt G b = analyticOrderAt g b := by
      have hfun : G = prodPow s m * g := funext hGg
      rw [hfun, analyticOrderAt_mul hPan (hg.analyticAt b),
        analyticOrderAt_eq_zero.mpr (Or.inr hPb), zero_add]
    obtain ⟨g', hg', hgg'⟩ := exists_eq_pow_mul hg (hord ▸ hz b (Finset.mem_insert_self b s))
    refine ⟨g', hg', fun ζ ↦ ?_⟩
    rw [hGg, hgg', prodPow, prodPow, Finset.prod_insert hb]
    ring

theorem norm_le_of_exact_zeros {G : ℂ → ℂ} (hG : Differentiable ℂ G) (Z : Finset ℂ) (m : ℕ)
    (hz : ∀ a ∈ Z, (m : ℕ∞) ≤ analyticOrderAt G a) {R M : ℝ} (hR : 0 < R)
    (hZR : ∀ a ∈ Z, ‖a‖ < R) (hM : ∀ ζ : ℂ, ‖ζ‖ = R → ‖G ζ‖ ≤ M * ‖prodPow Z m ζ‖)
    {z : ℂ} (hzR : ‖z‖ ≤ R) : ‖G z‖ ≤ M * ‖prodPow Z m z‖ := by
  obtain ⟨g, hg, hGg⟩ := exists_eq_prodPow_mul hG Z m hz
  have hQ : ∀ ζ : ℂ, ‖ζ‖ = R → prodPow Z m ζ ≠ 0 := by
    intro ζ hζ
    unfold prodPow
    refine Finset.prod_ne_zero_iff.mpr fun a ha ↦ pow_ne_zero _ (sub_ne_zero.mpr ?_)
    rintro rfl; have := hZR ζ ha; linarith
  
  have hgC : ∀ ζ ∈ frontier (ball (0 : ℂ) R), ‖g ζ‖ ≤ M := by
    intro ζ hζ
    rw [frontier_ball 0 hR.ne', mem_sphere_zero_iff_norm] at hζ
    have h := hM ζ hζ
    rw [hGg, norm_mul] at h
    have hq : 0 < ‖prodPow Z m ζ‖ := norm_pos_iff.mpr (hQ ζ hζ)
    nlinarith [norm_nonneg (g ζ)]
  have hgz : ‖g z‖ ≤ M :=
    norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg.diffContOnCl hgC
      (by rw [closure_ball 0 hR.ne', mem_closedBall_zero_iff]; exact hzR)
  rw [hGg, norm_mul]
  calc ‖prodPow Z m z‖ * ‖g z‖ ≤ ‖prodPow Z m z‖ * M :=
        mul_le_mul_of_nonneg_left hgz (norm_nonneg _)
    _ = M * ‖prodPow Z m z‖ := mul_comm _ _

end Matveev
end

/- Matveev.HeightBaseChange -/
section
open Finset

namespace Matveev

namespace HeightBaseChange

open NumberField NumberField.InfinitePlace

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

lemma liesOver_iff_comap (w : InfinitePlace L) (v : InfinitePlace K) :
    w.LiesOver v ↔ w.comap (algebraMap K L) = v := by
  rw [InfinitePlace.LiesOver, AbsoluteValue.liesOver_iff]
  constructor
  · intro h; ext x
    rw [comap_apply]
    exact (congrArg (fun u : AbsoluteValue K ℝ ↦ u x) h).symm.trans rfl |>.symm
  · intro h; subst h; ext x; rfl

variable [NumberField K] [NumberField L]

open scoped Classical in
 
lemma sum_mult_fiber (v : InfinitePlace K) :
    ∑ w ∈ univ.filter (fun w : InfinitePlace L ↦ w.comap (algebraMap K L) = v), w.mult =
      Module.finrank K L * v.mult := by
  classical
  have key := unramifiedPlacesOver_ncard_add_eq_finrank L v
  set s := univ.filter (fun w : InfinitePlace L ↦ w.comap (algebraMap K L) = v)
  have hu : (unramifiedPlacesOver L v).ncard = (s.filter fun w ↦ w.IsUnramified K).card := by
    rw [← Set.ncard_coe_finset]; congr 1
    ext w; simp [s, unramifiedPlacesOver, liesOver_iff_comap]
  have hr : (ramifiedPlacesOver L v).ncard = (s.filter fun w ↦ ¬ w.IsUnramified K).card := by
    rw [← Set.ncard_coe_finset]; congr 1
    ext w; simp [s, ramifiedPlacesOver, liesOver_iff_comap, IsRamified]
  rw [hu, hr] at key
  rw [← sum_filter_add_sum_filter_not s fun w ↦ w.IsUnramified K]
  have h1 : ∑ w ∈ s.filter (fun w ↦ w.IsUnramified K), w.mult =
      (s.filter fun w ↦ w.IsUnramified K).card * v.mult := by
    rw [card_eq_sum_ones, sum_mul, one_mul]
    refine sum_congr rfl fun w hw ↦ ?_
    simp only [mem_filter, s, mem_univ, true_and] at hw
    rw [← hw.1]; exact hw.2.symm
  have h2 : ∑ w ∈ s.filter (fun w ↦ ¬ w.IsUnramified K), w.mult =
      (s.filter fun w ↦ ¬ w.IsUnramified K).card * 2 := by
    rw [card_eq_sum_ones, sum_mul, one_mul]
    refine sum_congr rfl fun w hw ↦ ?_
    simp only [mem_filter, s, mem_univ, true_and] at hw
    exact mult_isComplex ⟨w, (isRamified_iff.1 hw.2).1⟩
  rw [h1, h2]
  rcases v.isReal_or_isComplex with hv | hv
  · rw [mult, if_pos hv] at *; linarith
  · have h0 : (s.filter fun w ↦ ¬ w.IsUnramified K).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro w hw hram
      simp only [s, mem_filter, mem_univ, true_and] at hw
      have := (isRamified_iff.1 hram).2
      rw [hw] at this
      exact not_isReal_iff_isComplex.mpr hv this
    rw [h0] at key ⊢
    rw [mult, if_neg (not_isReal_iff_isComplex.mpr hv)]
    linarith

lemma prod_infinitePlace_comap {M : Type*} [CommMonoid M] (g : InfinitePlace K → M) :
    ∏ w : InfinitePlace L, g (w.comap (algebraMap K L)) ^ w.mult =
      (∏ v : InfinitePlace K, g v ^ v.mult) ^ Module.finrank K L := by
  classical
  rw [← prod_fiberwise univ (fun w : InfinitePlace L ↦ w.comap (algebraMap K L)), ← prod_pow]
  refine prod_congr rfl fun v _ ↦ ?_
  have : ∏ w ∈ univ.filter (fun w : InfinitePlace L ↦ w.comap (algebraMap K L) = v),
      g (w.comap (algebraMap K L)) ^ w.mult =
      ∏ w ∈ univ.filter (fun w : InfinitePlace L ↦ w.comap (algebraMap K L) = v), g v ^ w.mult :=
    prod_congr rfl fun w hw ↦ by rw [(mem_filter.1 hw).2]
  rw [this, prod_pow_eq_pow_sum, sum_mult_fiber, ← pow_mul, mul_comm]

lemma finrank_ringOfIntegers : Module.finrank (𝓞 K) (𝓞 L) = Module.finrank K L :=
  (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L).symm

open Height in
 
theorem mulHeight₁_algebraMap (x : K) :
    mulHeight₁ (algebraMap K L x) = mulHeight₁ x ^ Module.finrank K L := by
  classical
  obtain ⟨n, hn, a, ha, -⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnL : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn
  set t : Fin 2 → 𝓞 K := ![a, (n : 𝓞 K)] with ht
  set t' : Fin 2 → 𝓞 L := fun i ↦ algebraMap (𝓞 K) (𝓞 L) (t i) with ht'
  have hx : x = (a : K) / n := by rw [← ha]; field_simp
  have hxL : algebraMap K L x = ((algebraMap (𝓞 K) (𝓞 L) a : 𝓞 L) : L) / n := by
    rw [hx, map_div₀, map_natCast]; rfl
  have eK : ![(a : K), (n : K)] = fun i ↦ (t i : K) := by
    funext i; fin_cases i <;> simp [t]
  have eL : ![((algebraMap (𝓞 K) (𝓞 L) a : 𝓞 L) : L), (n : L)] = fun i ↦ (t' i : L) := by
    funext i; fin_cases i <;> simp [t', t]
  have h0K : (fun i ↦ (t i : K)) ≠ 0 := fun h ↦ hnK (by simpa [t] using congrFun h 1)
  have h0L : (fun i ↦ (t' i : L)) ≠ 0 := fun h ↦ hnL (by simpa [t', t] using congrFun h 1)
  rw [hxL, hx, mulHeight₁_div_eq_mulHeight, mulHeight₁_div_eq_mulHeight, eK, eL,
    NumberField.mulHeight_eq h0K, NumberField.mulHeight_eq h0L]
  
  have hinf : ∏ w : InfinitePlace L, (⨆ i, w (t' i : L)) ^ w.mult =
      (∏ v : InfinitePlace K, (⨆ i, v (t i : K)) ^ v.mult) ^ Module.finrank K L := by
    rw [← prod_infinitePlace_comap (L := L) fun v : InfinitePlace K ↦ ⨆ i, v (t i : K)]
    rfl
  
  have hfK := absNorm_mul_finprod_finitePlace_eq_one (x := t) (fun h ↦ h0K (by
    funext i; simp [h]))
  have hfL := absNorm_mul_finprod_finitePlace_eq_one (x := t') (fun h ↦ h0L (by
    funext i; simp [h]))
  have hspan : Ideal.span (Set.range t') = (Ideal.span (Set.range t)).map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  rw [hspan, Ideal.absNorm_algebraMap, finrank_ringOfIntegers] at hfL
  set N := (Ideal.span (Set.range t)).absNorm with hN
  have hN0 : (N : ℝ) ≠ 0 := by
    intro h; rw [h, zero_mul] at hfK; exact zero_ne_one hfK
  have hFK : ∏ᶠ v : FinitePlace K, ⨆ i, v (t i : K) = (N : ℝ)⁻¹ := by
    exact eq_inv_of_mul_eq_one_right (by exact_mod_cast hfK)
  have hFL : ∏ᶠ w : FinitePlace L, ⨆ i, w (t' i : L) = ((N : ℝ) ^ Module.finrank K L)⁻¹ := by
    exact eq_inv_of_mul_eq_one_right (by exact_mod_cast hfL)
  rw [hinf, hFK, hFL, mul_pow, inv_pow]

open Height in
 
theorem logHeight₁_ringHom' {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (f : K →+* L) (x : K) :
    (Module.finrank ℚ K : ℝ) * logHeight₁ (f x) = Module.finrank ℚ L * logHeight₁ x := by
  let := f.toAlgebra
  have h := mulHeight₁_algebraMap (K := K) (L := L) x
  have e : f x = algebraMap K L x := rfl
  rw [e, logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁, h, Real.log_pow,
    ← Module.finrank_mul_finrank ℚ K L]
  push_cast; ring

end HeightBaseChange

end Matveev
end

/- Matveev.JetCalc -/
section
open Polynomial Finset Complex

namespace Matveev

lemma iteratedDeriv_eval_mul (q : ℂ[X]) (c : ℂ) (m : ℕ) :
    iteratedDeriv m (fun z ↦ q.eval (c * z)) = fun z ↦ c ^ m * (derivative^[m] q).eval (c * z) := by
  induction m generalizing q with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have hd : deriv (fun z ↦ q.eval (c * z)) = fun z ↦ c * (derivative q).eval (c * z) := by
      funext z
      have h0 := (q.hasDerivAt (c * z)).comp z ((hasDerivAt_id z).const_mul c)
      have h : HasDerivAt (fun z ↦ q.eval (c * z)) (c * (derivative q).eval (c * z)) z := by
        rw [show c * (derivative q).eval (c * z) = (derivative q).eval (c * z) * (c * 1) by ring]
        exact h0
      exact h.deriv
    rw [hd]
    have : (fun z ↦ c * (derivative q).eval (c * z)) =
        fun z ↦ (C c * derivative q).eval (c * z) := by funext z; simp
    rw [this, ih, Function.iterate_succ_apply]
    funext z
    rw [iterate_derivative_C_mul]
    simp only [eval_mul, eval_C]
    ring

lemma iteratedDeriv_exp_mul (β : ℂ) (m : ℕ) :
    iteratedDeriv m (fun z ↦ exp (β * z)) = fun z ↦ β ^ m * exp (β * z) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    have h0 := (((hasDerivAt_id z).const_mul β).cexp).const_mul (β ^ m)
    have h : HasDerivAt (fun z ↦ β ^ m * exp (β * z)) (β ^ (m + 1) * exp (β * z)) z := by
      rw [show β ^ (m + 1) * exp (β * z) = β ^ m * (exp (β * id z) * (β * 1)) by
        simp only [id, pow_succ]; ring]
      exact h0
    exact h.deriv

theorem jet_poly_exp (q : ℂ[X]) (c β x : ℂ) (τ : ℕ) :
    iteratedDeriv τ (fun z ↦ q.eval (c * z) * exp (β * z)) x / τ.factorial =
      ∑ i ∈ range (τ + 1), c ^ i * (hasseDeriv i q).eval (c * x) *
        (β ^ (τ - i) / (τ - i).factorial) * exp (β * x) := by
  have hdf : Differentiable ℂ (fun z ↦ q.eval (c * z)) := fun z ↦
    (q.differentiableAt).comp z (differentiableAt_id.const_mul c)
  have hdg : Differentiable ℂ (fun z ↦ exp (β * z)) := fun z ↦
    (differentiableAt_id.const_mul β).cexp
  have hf : ContDiffAt ℂ τ (fun z ↦ q.eval (c * z)) x := hdf.contDiff.contDiffAt
  have hg : ContDiffAt ℂ τ (fun z ↦ exp (β * z)) x := hdg.contDiff.contDiffAt
  have hmul := iteratedDeriv_mul hf hg
  have e : (fun z ↦ q.eval (c * z) * exp (β * z)) =
      (fun z ↦ q.eval (c * z)) * fun z ↦ exp (β * z) := rfl
  rw [e, hmul, sum_div]
  simp only [iteratedDeriv_eval_mul, iteratedDeriv_exp_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ τ := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hh : (derivative^[i] q) = i.factorial • hasseDeriv i q := by
    rw [← factorial_smul_hasseDeriv]; rfl
  rw [hh]
  have hfac : (τ.choose i : ℂ) * i.factorial * (τ - i).factorial = τ.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
  have h2 : ((τ - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h3 : (τ.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos τ).ne'
  have h4 : (τ.choose i : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi').ne'
  simp only [nsmul_eq_mul, eval_mul, eval_natCast]
  rw [← hfac]
  field_simp

end Matveev
end

/- Matveev.KernelCompletion -/
section
open Matrix Finset

namespace Matveev

variable {𝕜 : Type*} [RCLike 𝕜]

section Hadamard

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
lemma prod_le_one_of_sum_le (z : κ → ℝ) (hz : ∀ i, 0 ≤ z i) (hs : ∑ i, z i ≤ Fintype.card κ) :
    ∏ i, z i ≤ 1 := by
  rcases isEmpty_or_nonempty κ with h | h
  · simp
  have hn : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have h1 := Real.geom_mean_le_arith_mean univ (fun _ : κ ↦ (1 : ℝ)) z (fun _ _ ↦ zero_le_one)
    (by simpa using hn) (fun i _ ↦ hz i)
  simp only [Real.rpow_one, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at h1
  have hP : 0 ≤ ∏ i, z i := prod_nonneg fun i _ ↦ hz i
  have h2 : (∏ i, z i) ^ ((Fintype.card κ : ℝ)⁻¹) ≤ 1 :=
    h1.trans ((div_le_one hn).mpr hs)
  calc ∏ i, z i = ((∏ i, z i) ^ ((Fintype.card κ : ℝ)⁻¹)) ^ Fintype.card κ :=
        (Real.rpow_inv_natCast_pow hP Fintype.card_ne_zero).symm
    _ ≤ 1 := pow_le_one₀ (Real.rpow_nonneg hP _) h2

open scoped ComplexOrder in
 
lemma norm_det_le_one (B : Matrix κ κ 𝕜) (hB : ∀ i, ∑ j, ‖B i j‖ ^ 2 ≤ 1) : ‖B.det‖ ≤ 1 := by
  have hG := posSemidef_self_mul_conjTranspose B
  have hdet : (B * Bᴴ).det = ((‖B.det‖ ^ 2 : ℝ) : 𝕜) := by
    rw [det_mul, det_conjTranspose, RCLike.star_def, RCLike.mul_conj]
    push_cast
    rfl
  have htr : (B * Bᴴ).trace = ((∑ i, ∑ j, ‖B i j‖ ^ 2 : ℝ) : 𝕜) := by
    simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, RCLike.star_def,
      RCLike.mul_conj]
    push_cast
    rfl
  have h1 : ‖B.det‖ ^ 2 = ∏ i, hG.1.eigenvalues i := by
    have h := hG.1.det_eq_prod_eigenvalues
    rw [hdet] at h
    exact_mod_cast h
  have h2 : ∑ i, ∑ j, ‖B i j‖ ^ 2 = ∑ i, hG.1.eigenvalues i := by
    have h := hG.1.trace_eq_sum_eigenvalues
    rw [htr] at h
    exact_mod_cast h
  have h3 : ‖B.det‖ ^ 2 ≤ 1 := by
    rw [h1]
    refine prod_le_one_of_sum_le _ hG.eigenvalues_nonneg ?_
    rw [← h2]
    calc ∑ i, ∑ j, ‖B i j‖ ^ 2 ≤ ∑ _i : κ, (1 : ℝ) := sum_le_sum fun i _ ↦ hB i
      _ = _ := by simp
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp h3

theorem norm_det_le_prod (A : Matrix κ κ 𝕜) : ‖A.det‖ ≤ ∏ i, √(∑ j, ‖A i j‖ ^ 2) := by
  by_cases h0 : ∃ i, ∑ j, ‖A i j‖ ^ 2 = 0
  · obtain ⟨i, hi⟩ := h0
    have hrow : ∀ j, A i j = 0 := fun j ↦ by
      have := (sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖A i j‖).mp hi j (mem_univ j)
      simpa using this
    rw [det_eq_zero_of_row_eq_zero i hrow, norm_zero]
    exact prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  push Not at h0
  have hpos : ∀ i, 0 < ∑ j, ‖A i j‖ ^ 2 := fun i ↦
    lt_of_le_of_ne (sum_nonneg fun _ _ ↦ sq_nonneg _) (h0 i).symm
  set c : κ → ℝ := fun i ↦ √(∑ j, ‖A i j‖ ^ 2) with hc
  have hc0 : ∀ i, 0 < c i := fun i ↦ Real.sqrt_pos.mpr (hpos i)
  set B : Matrix κ κ 𝕜 := of fun i j ↦ ((c i)⁻¹ : 𝕜) * A i j with hBdef
  have hAB : A = of fun i j ↦ (c i : 𝕜) * B i j := by
    ext i j
    have : (c i : 𝕜) ≠ 0 := by exact_mod_cast (hc0 i).ne'
    simp [hBdef, this]
  have hB : ∀ i, ∑ j, ‖B i j‖ ^ 2 ≤ 1 := fun i ↦ by
    have : ∀ j, ‖B i j‖ ^ 2 = (c i ^ 2)⁻¹ * ‖A i j‖ ^ 2 := fun j ↦ by
      rw [hBdef, of_apply, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos (hc0 i), mul_pow,
        inv_pow]
    simp only [this]
    rw [← mul_sum, hc, Real.sq_sqrt (hpos i).le, inv_mul_cancel₀ (hpos i).ne']
  have hP : 0 ≤ ∏ i, c i := prod_nonneg fun i _ ↦ (hc0 i).le
  calc ‖A.det‖ = (∏ i, c i) * ‖B.det‖ := by
        rw [hAB, det_mul_column, norm_mul, norm_prod]
        congr 1
        refine prod_congr rfl fun i _ ↦ ?_
        rw [RCLike.norm_ofReal, abs_of_pos (hc0 i)]
    _ ≤ (∏ i, c i) * 1 := by gcongr; exact norm_det_le_one B hB
    _ = _ := mul_one _

end Hadamard

section Completion

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def stack {R : Type*} {M : ℕ} (e : J ≃ I ⊕ Fin M) (A : Matrix I J R) (E : Fin M → J → R) :
    Matrix J J R :=
  of fun r j ↦ Sum.elim (fun i ↦ A i j) (fun m ↦ E m j) (e r)

omit [DecidableEq J] in
 
theorem exists_completion {M : ℕ} (e : J ≃ I ⊕ Fin M) (A : Matrix I J 𝕜) (B : Matrix J I 𝕜)
    (hAB : A * B = 1) :
    ∃ E : Fin M → J → 𝕜, (∀ m, ∑ j, ‖E m j‖ ^ 2 = 1) ∧
      ∀ p : J → 𝕜, A *ᵥ p = 0 → ∑ j, ‖p j‖ ^ 2 = ∑ m, ‖∑ j, E m j * p j‖ ^ 2 := by
  let T : EuclideanSpace 𝕜 J →ₗ[𝕜] (I → 𝕜) :=
    A.mulVecLin ∘ₗ (WithLp.linearEquiv 2 𝕜 (J → 𝕜)).toLinearMap
  have hT : ∀ p, T p = A *ᵥ p.ofLp := fun p ↦ rfl
  have hsurj : LinearMap.range T = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨WithLp.toLp 2 (B *ᵥ y), ?_⟩
    rw [hT, mulVec_mulVec, hAB, one_mulVec]
  have hfin : Module.finrank 𝕜 (LinearMap.ker T) = M := by
    have h := LinearMap.finrank_range_add_finrank_ker T
    rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card, finrank_euclideanSpace,
      Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin] at h
    omega
  let b := (stdOrthonormalBasis 𝕜 (LinearMap.ker T)).reindex (finCongr hfin)
  refine ⟨fun m j ↦ star ((b m : EuclideanSpace 𝕜 J).ofLp j), fun m ↦ ?_, fun p hp ↦ ?_⟩
  · have h : ‖(b m : EuclideanSpace 𝕜 J)‖ = 1 := b.orthonormal.1 m
    have h2 := EuclideanSpace.norm_sq_eq (b m : EuclideanSpace 𝕜 J)
    rw [h, one_pow] at h2
    simp only [norm_star]
    exact h2.symm
  · let x : LinearMap.ker T := ⟨WithLp.toLp 2 p, by rw [LinearMap.mem_ker, hT]; exact hp⟩
    have h := b.sum_sq_norm_inner_right x
    have h2 : ‖x‖ ^ 2 = ∑ j, ‖p j‖ ^ 2 := by
      rw [show ‖x‖ = ‖(x : EuclideanSpace 𝕜 J)‖ from rfl, EuclideanSpace.norm_sq_eq]
    rw [← h2, ← h]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [Submodule.coe_inner, PiLp.inner_apply]
    congr 2
    refine sum_congr rfl fun j _ ↦ ?_
    simp [x, mul_comm]

omit [DecidableEq I] in
 
theorem norm_det_stack_le {M : ℕ} (e : J ≃ I ⊕ Fin M) (A : Matrix I J 𝕜) (E : Fin M → J → 𝕜)
    (hE : ∀ m, ∑ j, ‖E m j‖ ^ 2 = 1) :
    ‖(stack e A E).det‖ ≤ ∏ i, √(∑ j, ‖A i j‖ ^ 2) := by
  refine (norm_det_le_prod _).trans_eq ?_
  rw [← e.symm.prod_comp, Fintype.prod_sum_type]
  simp [stack, hE]

omit [Fintype I] [DecidableEq I] in
 
theorem det_stack_ne_zero {M : ℕ} (e : J ≃ I ⊕ Fin M) (A : Matrix I J 𝕜) (E : Fin M → J → 𝕜)
    (hE : ∀ p : J → 𝕜, A *ᵥ p = 0 → ∑ j, ‖p j‖ ^ 2 = ∑ m, ‖∑ j, E m j * p j‖ ^ 2) :
    (stack e A E).det ≠ 0 := by
  intro h
  obtain ⟨p, hp0, hp⟩ := exists_mulVec_eq_zero_iff.mpr h
  have hAp : A *ᵥ p = 0 := by
    funext i
    have := congrFun hp (e.symm (Sum.inl i))
    simpa [stack, mulVec, dotProduct] using this
  have hEp : ∀ m, ∑ j, E m j * p j = 0 := fun m ↦ by
    have := congrFun hp (e.symm (Sum.inr m))
    simpa [stack, mulVec, dotProduct] using this
  have h0 := hE p hAp
  simp only [hEp, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sum_const_zero] at h0
  apply hp0
  funext j
  have := (sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖p j‖).mp h0 j (mem_univ j)
  simpa using this

end Completion

end Matveev
end

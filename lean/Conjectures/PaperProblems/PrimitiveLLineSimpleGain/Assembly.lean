import Mathlib
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.PaperProblems.PrimitiveLLineSimpleGain.Kernel
import Conjectures.PaperProblems.PrimitiveLLineSimpleGain.QuarticMellin
import Conjectures.PaperProblems.PrimitiveLLineSimpleGain.ExplicitFormula
import Conjectures.PaperProblems.PrimitiveLLineSimpleGain.OneSidedZeroCount
import Conjectures.PaperProblems.PrimitiveLLineSimpleGain.MeanSquare

noncomputable section

open Complex Real Filter MeasureTheory Set
open scoped Topology BigOperators Classical
open Conjectures.PaperProblems.PrimitiveLLineSimpleGain.Kernel
open Conjectures.PaperProblems.PrimitiveLLineSimpleGain.QuarticMellin
open Conjectures.PaperProblems.PrimitiveLLineSimpleGain.ExplicitFormula
open Conjectures.PaperProblems.PrimitiveLLineSimpleGain.OneSidedZeroCount
open Conjectures.PaperProblems.PrimitiveLLineSimpleGain.MeanSquare

namespace Conjectures.PaperProblems.PrimitiveLLineSimpleGain.Assembly

/-! ### 1. Pointwise spectral lower bound at fixed height t -/

private def zeroCoeff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (z : ℂ) : ℝ :=
  if 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 then
    (analyticOrderNatAt χ.LFunction z : ℝ) * psi (t - z.im)
  else 0

private lemma zeroCoeff_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (z : ℂ) :
    0 ≤ zeroCoeff χ t z := by
  unfold zeroCoeff
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (psi_nonneg _)
  · exact le_rfl

private lemma summable_zeroCoeff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    Summable (zeroCoeff χ t) := by
  refine (summable_norm_zeroSum χ 1 t).congr fun z => ?_
  unfold zeroCoeff
  split_ifs with hz
  · rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (psi_nonneg _), Complex.norm_exp_ofReal_mul_I, mul_one]
  · simp

private lemma rHat_le_integral_norm_r (u : ℝ) : rHat u ≤ ∫ α : ℝ, ‖r α‖ := by
  have h1 : ‖(rHat u : ℂ)‖ = rHat u := by
    rw [Complex.norm_real, Real.norm_of_nonneg (rHat_nonneg u)]
  rw [← h1, ← integral_r_mul_cexp u]
  calc
    ‖∫ α : ℝ, (r α : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * u : ℂ) * (α : ℂ))‖
      ≤ ∫ α : ℝ, ‖(r α : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * u : ℂ) * (α : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ α : ℝ, ‖r α‖ := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun α => ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real]
        have hexp : Complex.I * (2 * Real.pi * u : ℂ) * (α : ℂ) = ((2 * Real.pi * u * α : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma r_mul_norm_zeroSum_sq_eq_tsum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T : ℝ} (hTpos : 0 < T) (t α : ℝ) :
    ((r α * ‖zeroSum χ (T ^ α) t‖ ^ 2 : ℝ) : ℂ) =
      ∑' p : ℂ × ℂ,
        ((zeroCoeff χ t p.1 * zeroCoeff χ t p.2 : ℝ) : ℂ) *
          ((r α : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * ((p.1.im - p.2.im) * Real.log T / (2 * Real.pi)) : ℂ) * (α : ℂ))) := by
  have hc_sum : Summable (zeroCoeff χ t) := summable_zeroCoeff χ t
  let u : ℂ → ℂ := fun z =>
    (zeroCoeff χ t z : ℂ) * Complex.exp (((z.im * Real.log T * α : ℝ) : ℂ) * I)
  have hzs : zeroSum χ (T ^ α) t = ∑' z : ℂ, u z := by
    unfold zeroSum
    congr 1; ext z
    dsimp [u, zeroCoeff]
    split_ifs with hz
    · rw [Real.log_rpow hTpos α]; push_cast; ring_nf
    · simp
  have hu_norm : Summable (fun z : ℂ => ‖u z‖) := by
    refine hc_sum.congr fun z => ?_
    dsimp [u]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zeroCoeff_nonneg χ t z),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcu_norm : Summable (fun z : ℂ => ‖starRingEnd ℂ (u z)‖) := by
    simpa only [Complex.norm_conj] using hu_norm
  have hmul : ((‖zeroSum χ (T ^ α) t‖ ^ 2 : ℝ) : ℂ) = ∑' p : ℂ × ℂ, u p.1 * starRingEnd ℂ (u p.2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hzs, Complex.conj_tsum]
    exact tsum_mul_tsum_of_summable_norm hu_norm hcu_norm
  rw [Complex.ofReal_mul, hmul, ← tsum_mul_left]
  congr 1; ext p
  dsimp [u]
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hexp_eq : Complex.exp (((p.1.im * Real.log T * α : ℝ) : ℂ) * I) *
      Complex.exp (((p.2.im * Real.log T * α : ℝ) : ℂ) * -I) =
      Complex.exp (Complex.I * (2 * Real.pi * ((p.1.im - p.2.im) * Real.log T / (2 * Real.pi)) : ℂ) * (α : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    push_cast
    field_simp [h2pi]
    ring
  calc
    (r α : ℂ) * ((zeroCoeff χ t p.1 : ℂ) * Complex.exp (((p.1.im * Real.log T * α : ℝ) : ℂ) * I) *
        ((zeroCoeff χ t p.2 : ℂ) * Complex.exp (((p.2.im * Real.log T * α : ℝ) : ℂ) * -I)))
      = ((zeroCoeff χ t p.1 : ℂ) * (zeroCoeff χ t p.2 : ℂ)) *
        ((r α : ℂ) * (Complex.exp (((p.1.im * Real.log T * α : ℝ) : ℂ) * I) *
          Complex.exp (((p.2.im * Real.log T * α : ℝ) : ℂ) * -I))) := by ring
    _ = _ := by rw [hexp_eq, Complex.ofReal_mul]

private lemma integrable_r_mul_zeroSum_sq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T : ℝ} (hTpos : 0 < T) (t : ℝ) :
    Integrable (fun α : ℝ => r α * ‖zeroSum χ (T ^ α) t‖ ^ 2) volume := by
  let S0 : ℝ := ∑' z : ℂ, if 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 then
    (analyticOrderNatAt χ.LFunction z : ℝ) / (2 + |z.im|) ^ 3 else 0
  let M : ℝ := 48 * (2 + |t|) ^ 4 * S0
  have h1 := (continuous_zeroSum_pair χ hTpos).comp (continuous_id.prodMk (continuous_const (y := t)))
  have hcont : Continuous (fun α : ℝ => r α * ‖zeroSum χ (T ^ α) t‖ ^ 2) :=
    r_continuous.mul ((continuous_norm.comp h1).pow 2)
  refine (integrable_r.norm.const_mul (M ^ 2)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun α => ?_)
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), mul_comm ‖r α‖]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_zeroSum_le_const χ (T ^ α) t) 2

private lemma spectral_lower_bound_fixed_t {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T : ℝ} (hT : 1 < T) (t : ℝ) :
    rHat 0 * ∑ z ∈ ZFinset χ T, (analyticOrderNatAt χ.LFunction z : ℝ) ^ 2 * (psi (t - z.im)) ^ 2 ≤
      ∫ α : ℝ, r α * ‖zeroSum χ (T ^ α) t‖ ^ 2 := by
  have hTpos : 0 < T := by linarith
  have hc_sum : Summable (zeroCoeff χ t) := summable_zeroCoeff χ t
  have hc_norm : Summable (fun z : ℂ => ‖zeroCoeff χ t z‖) :=
    hc_sum.congr fun z => (Real.norm_of_nonneg (zeroCoeff_nonneg χ t z)).symm
  have hc_prod : Summable (fun p : ℂ × ℂ => zeroCoeff χ t p.1 * zeroCoeff χ t p.2) :=
    summable_mul_of_summable_norm hc_norm hc_norm
  let F : ℂ × ℂ → ℝ → ℂ := fun p α =>
    ((zeroCoeff χ t p.1 * zeroCoeff χ t p.2 : ℝ) : ℂ) *
      ((r α : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * ((p.1.im - p.2.im) * Real.log T / (2 * Real.pi)) : ℂ) * (α : ℂ)))
  have hpt_α : ∀ α : ℝ,
      ((r α * ‖zeroSum χ (T ^ α) t‖ ^ 2 : ℝ) : ℂ) = ∑' p : ℂ × ℂ, F p α :=
    fun α => r_mul_norm_zeroSum_sq_eq_tsum χ hTpos t α
  have hF_norm : ∀ p : ℂ × ℂ, ∀ α : ℝ,
      ‖F p α‖ = (zeroCoeff χ t p.1 * zeroCoeff χ t p.2) * ‖r α‖ := by
    intro p α
    dsimp [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (zeroCoeff_nonneg χ t p.1) (zeroCoeff_nonneg χ t p.2))]
    have hexp : Complex.I * (2 * Real.pi * ((p.1.im - p.2.im) * Real.log T / (2 * Real.pi)) : ℂ) * (α : ℂ) =
        (((2 * Real.pi * ((p.1.im - p.2.im) * Real.log T / (2 * Real.pi)) * α) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]
  have hF_int : ∀ p : ℂ × ℂ, Integrable (F p) volume := by
    intro p
    have hcont : Continuous (F p) := by
      dsimp [F]
      refine continuous_const.mul ((Complex.continuous_ofReal.comp r_continuous).mul ?_)
      exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    refine (integrable_r.norm.const_mul (zeroCoeff χ t p.1 * zeroCoeff χ t p.2)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun α => by rw [hF_norm p α])
  have hF_sum : Summable (fun p : ℂ × ℂ => ∫ α : ℝ, ‖F p α‖) := by
    have heq : (fun p : ℂ × ℂ => ∫ α : ℝ, ‖F p α‖) =
        fun p : ℂ × ℂ => (zeroCoeff χ t p.1 * zeroCoeff χ t p.2) * (∫ α : ℝ, ‖r α‖) := by
      ext p; simp_rw [hF_norm p]; exact integral_const_mul _ _
    rw [heq]
    exact hc_prod.mul_right (∫ α : ℝ, ‖r α‖)
  let Supp : Set (ℂ × ℂ) := Function.support (zeroCoeff χ t) ×ˢ Function.support (zeroCoeff χ t)
  have : Countable Supp := (hc_sum.countable_support.prod hc_sum.countable_support).to_subtype
  have hF_zero_off : ∀ p : ℂ × ℂ, p ∉ Supp → ∀ α : ℝ, F p α = 0 := by
    intro p hp α
    have hmul0 : zeroCoeff χ t p.1 * zeroCoeff χ t p.2 = 0 := by
      rw [Set.mem_prod, not_and_or, Function.mem_support, Function.mem_support, not_not, not_not] at hp
      rcases hp with h1 | h2
      · simp [h1]
      · simp [h2]
    dsimp [F]
    rw [hmul0, Complex.ofReal_zero, zero_mul]
  have hswap : (∫ α : ℝ, ∑' p : ℂ × ℂ, F p α) = ∑' p : ℂ × ℂ, ∫ α : ℝ, F p α := by
    have hsub_lhs : (fun α : ℝ => ∑' p : ℂ × ℂ, F p α) = fun α : ℝ => ∑' q : Supp, F q.1 α := by
      ext α
      refine (tsum_subtype_eq_of_support_subset ?_).symm
      intro p hp
      by_contra hnot
      exact hp (hF_zero_off p hnot α)
    have hsub_rhs : (∑' p : ℂ × ℂ, ∫ α : ℝ, F p α) = ∑' q : Supp, ∫ α : ℝ, F q.1 α := by
      refine (tsum_subtype_eq_of_support_subset ?_).symm
      intro p hp
      by_contra hnot
      apply hp
      have h0 : (fun α : ℝ => F p α) = 0 := funext (hF_zero_off p hnot)
      simp [h0]
    rw [hsub_lhs, hsub_rhs]
    have hF_sum_sub : Summable (fun q : Supp => ∫ α : ℝ, ‖F q.1 α‖) :=
      hF_sum.comp_injective Subtype.val_injective
    exact (MeasureTheory.integral_tsum_of_summable_integral_norm
      (F := fun q : Supp => F q.1) (fun q => hF_int q.1) hF_sum_sub).symm
  have hint_eq : ((∫ α : ℝ, r α * ‖zeroSum χ (T ^ α) t‖ ^ 2 : ℝ) : ℂ) =
      ∑' p : ℂ × ℂ, ((zeroCoeff χ t p.1 * zeroCoeff χ t p.2 *
        rHat ((p.1.im - p.2.im) * Real.log T / (2 * Real.pi)) : ℝ) : ℂ) := by
    have hlhs : ((∫ α : ℝ, r α * ‖zeroSum χ (T ^ α) t‖ ^ 2 : ℝ) : ℂ) =
        ∫ α : ℝ, ((r α * ‖zeroSum χ (T ^ α) t‖ ^ 2 : ℝ) : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm (integrable_r_mul_zeroSum_sq χ hTpos t)).symm
    have hrew : (∫ α : ℝ, ((r α * ‖zeroSum χ (T ^ α) t‖ ^ 2 : ℝ) : ℂ)) =
        ∫ α : ℝ, ∑' p : ℂ × ℂ, F p α :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt_α)
    rw [hlhs, hrew, hswap]
    congr 1; ext p
    dsimp [F]
    have hu : (((p.1.im - p.2.im) * Real.log T / (2 * Real.pi) : ℝ) : ℂ) =
        ((p.1.im : ℂ) - (p.2.im : ℂ)) * (Real.log T : ℂ) / (2 * (Real.pi : ℂ)) := by
      push_cast; rfl
    rw [integral_const_mul, ← hu, integral_r_mul_cexp, ← Complex.ofReal_mul]
  have hreal_eq : (∫ α : ℝ, r α * ‖zeroSum χ (T ^ α) t‖ ^ 2) =
      ∑' p : ℂ × ℂ, zeroCoeff χ t p.1 * zeroCoeff χ t p.2 *
        rHat ((p.1.im - p.2.im) * Real.log T / (2 * Real.pi)) := by
    rw [← Complex.ofReal_tsum] at hint_eq
    exact Complex.ofReal_injective hint_eq
  rw [hreal_eq]
  have hterm_nn : ∀ p : ℂ × ℂ, 0 ≤ zeroCoeff χ t p.1 * zeroCoeff χ t p.2 *
      rHat ((p.1.im - p.2.im) * Real.log T / (2 * Real.pi)) := fun p =>
    mul_nonneg (mul_nonneg (zeroCoeff_nonneg χ t p.1) (zeroCoeff_nonneg χ t p.2)) (rHat_nonneg _)
  have hreal_sum : Summable (fun p : ℂ × ℂ => zeroCoeff χ t p.1 * zeroCoeff χ t p.2 *
      rHat ((p.1.im - p.2.im) * Real.log T / (2 * Real.pi))) := by
    refine Summable.of_nonneg_of_le hterm_nn (fun p => ?_) (hc_prod.mul_right (∫ α : ℝ, ‖r α‖))
    exact mul_le_mul_of_nonneg_left (rHat_le_integral_norm_r _)
      (mul_nonneg (zeroCoeff_nonneg χ t p.1) (zeroCoeff_nonneg χ t p.2))
  have hsub := hreal_sum.sum_le_tsum ((ZFinset χ T).image (fun z => (z, z))) (fun p _ => hterm_nn p)
  have hdiag : (∑ p ∈ (ZFinset χ T).image (fun z => (z, z)),
      zeroCoeff χ t p.1 * zeroCoeff χ t p.2 * rHat ((p.1.im - p.2.im) * Real.log T / (2 * Real.pi))) =
      rHat 0 * ∑ z ∈ ZFinset χ T, (analyticOrderNatAt χ.LFunction z : ℝ) ^ 2 * (psi (t - z.im)) ^ 2 := by
    rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hzset : z ∈ ZSet χ T := (mem_ZFinset_iff χ T).mp hz
    have hcond : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 := ⟨hzset.2.1, hzset.2.2.1, hzset.1⟩
    have hc : zeroCoeff χ t z = (analyticOrderNatAt χ.LFunction z : ℝ) * psi (t - z.im) := by
      unfold zeroCoeff; exact ite_eq_left_iff.mpr fun h => (h hcond).elim
    rw [hc, sub_self, zero_mul, zero_div]
    ring
  linarith

/-! ### 2. Integration over t, Fubini swap, and folding [-beta, beta] -/

private lemma four_le_log_of_hundred_le_asm {T : ℝ} (hT : 100 ≤ T) : 4 ≤ Real.log T := by
  have he4 : Real.exp 4 ≤ 100 := by
    have h := Real.exp_bound (x := (1 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h
    have he1 : Real.exp 1 ≤ 2.75 := by linarith [(abs_le.mp h).2]
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have hp := pow_le_pow_left₀ (Real.exp_pos 1).le he1 4
    norm_num at hp
    linarith
  calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
    _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 4) (he4.trans hT)

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t => ∑ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hrew : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hrew : (fun t => ∑ i ∈ insert x s, f i t) = fun t => f x t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert hx
    rw [hrew]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hrew : (fun t => ∑ i ∈ insert x s, f i t) = fun t => f x t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert hx
    have hi_x : IntervalIntegrable (f x) volume a b := hf x (Finset.mem_insert_self x s)
    have hi_s : IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b :=
      intervalIntegrable_sum_finset s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [hrew, intervalIntegral.integral_add hi_x hi_s,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hx]

private lemma integrable_zeroSum_prod {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T A B : ℝ} (hTpos : 0 < T) :
    Integrable (fun p : ℝ × ℝ => r p.2 * ‖zeroSum χ (T ^ p.2) p.1‖ ^ 2)
      ((volume.restrict (Set.Ioc A B)).prod volume) := by
  let μt : Measure ℝ := volume.restrict (Set.Ioc A B)
  have : IsFiniteMeasure μt := ⟨by
    dsimp [μt]
    rw [Measure.restrict_apply_univ]
    exact measure_Ioc_lt_top⟩
  let S0 : ℝ := ∑' z : ℂ, if 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 then
    (analyticOrderNatAt χ.LFunction z : ℝ) / (2 + |z.im|) ^ 3 else 0
  have hS0_nn : 0 ≤ S0 := tsum_nonneg fun z => by split_ifs <;> positivity
  let M : ℝ := 48 * (2 + max |A| |B|) ^ 4 * S0
  have hzero_unif : ∀ t ∈ Set.Ioc A B, ∀ α : ℝ, ‖zeroSum χ (T ^ α) t‖ ^ 2 ≤ M ^ 2 := by
    intro t ht α
    have h1 := norm_zeroSum_le_const χ (T ^ α) t
    have ht_abs : |t| ≤ max |A| |B| := by
      rw [abs_le]
      have hA : -max |A| |B| ≤ A := by linarith [neg_abs_le A, le_max_left |A| |B|]
      have hB : B ≤ max |A| |B| := (le_abs_self B).trans (le_max_right |A| |B|)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hpow : (2 + |t|) ^ 4 ≤ (2 + max |A| |B|) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 4
    have h2 : ‖zeroSum χ (T ^ α) t‖ ≤ M := by
      refine h1.trans ?_
      dsimp [M, S0]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) hS0_nn
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hG_cont : Continuous (fun p : ℝ × ℝ => r p.2 * ‖zeroSum χ (T ^ p.2) p.1‖ ^ 2) := by
    have h1 := r_continuous.comp (continuous_snd (X := ℝ) (Y := ℝ))
    have h2 := (continuous_zeroSum_pair χ hTpos).comp (continuous_swap (X := ℝ) (Y := ℝ))
    have h3 := (continuous_norm.comp h2).pow 2
    exact h1.mul h3
  have hdom : Integrable (fun p : ℝ × ℝ => M ^ 2 * ‖r p.2‖) (μt.prod volume) :=
    (integrable_const (μ := μt) (M ^ 2)).mul_prod integrable_r.norm
  refine hdom.mono' hG_cont.aestronglyMeasurable ?_
  have hmem : ∀ᵐ p : ℝ × ℝ ∂(μt.prod volume), p.1 ∈ Set.Ioc A B :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hmem] with p hp
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), mul_comm ‖r p.2‖]
  exact mul_le_mul_of_nonneg_right (hzero_unif p.1 hp p.2) (norm_nonneg _)

private lemma fubini_zeroSum_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T : ℝ} (hT : 100 ≤ T) :
    rHat 0 * (11 * Real.pi / 48 - 2 / Real.log T) *
        (∑ z ∈ ZFinset χ T, (analyticOrderNatAt χ.LFunction z : ℝ) ^ 2) ≤
      2 * ∫ α in (0 : ℝ)..beta, r α *
        ∫ t in (T - Real.log T)..(2 * T + Real.log T), ‖zeroSum χ (T ^ α) t‖ ^ 2 := by
  have hTpos : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hlogT_ge : 4 ≤ Real.log T := four_le_log_of_hundred_le_asm hT
  have hlogT_pos : 0 < Real.log T := by linarith
  let A : ℝ := T - Real.log T
  let B : ℝ := 2 * T + Real.log T
  have hAB : A ≤ B := by dsimp [A, B]; linarith
  let μt : Measure ℝ := volume.restrict (Set.Ioc A B)
  let G : ℝ × ℝ → ℝ := fun p => r p.2 * ‖zeroSum χ (T ^ p.2) p.1‖ ^ 2
  have hG_int : Integrable G (μt.prod volume) := integrable_zeroSum_prod χ hTpos
  -- Step A: integrate spectral_lower_bound_fixed_t over t in [A, B]
  have hrhs_int : IntervalIntegrable (fun t : ℝ => ∫ α : ℝ, r α * ‖zeroSum χ (T ^ α) t‖ ^ 2) volume A B := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hAB]
    exact hG_int.integral_prod_left
  have hlhs_cont : Continuous (fun t : ℝ => rHat 0 * ∑ z ∈ ZFinset χ T,
      (analyticOrderNatAt χ.LFunction z : ℝ) ^ 2 * (psi (t - z.im)) ^ 2) := by
    refine continuous_const.mul (continuous_sum_finset (ZFinset χ T)
      (fun z t => (analyticOrderNatAt χ.LFunction z : ℝ) ^ 2 * (psi (t - z.im)) ^ 2) fun z _ => ?_)
    exact continuous_const.mul ((psi_continuous.comp (continuous_id.sub continuous_const)).pow 2)
  have hmono_t := intervalIntegral.integral_mono_on hAB
    (hlhs_cont.intervalIntegrable A B) hrhs_int
    (fun t _ => spectral_lower_bound_fixed_t χ hT1 t)
  have hlhs_ge : rHat 0 * (11 * Real.pi / 48 - 2 / Real.log T) *
      (∑ z ∈ ZFinset χ T, (analyticOrderNatAt χ.LFunction z : ℝ) ^ 2) ≤
      ∫ t in A..B, rHat 0 * ∑ z ∈ ZFinset χ T,
        (analyticOrderNatAt χ.LFunction z : ℝ) ^ 2 * (psi (t - z.im)) ^ 2 := by
    rw [intervalIntegral.integral_const_mul,
      integral_sum_finset (ZFinset χ T)
        (fun z t => (analyticOrderNatAt χ.LFunction z : ℝ) ^ 2 * (psi (t - z.im)) ^ 2)
        (fun z _ =>
          (continuous_const.mul ((psi_continuous.comp (continuous_id.sub continuous_const)).pow 2)).intervalIntegrable A B),
      mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ rHat_zero_pos.le
    refine Finset.sum_le_sum fun z hz => ?_
    rw [intervalIntegral.integral_const_mul, mul_comm (11 * Real.pi / 48 - 2 / Real.log T)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hzset : z ∈ ZSet χ T := (mem_ZFinset_iff χ T).mp hz
    have hL : A ≤ z.im - Real.log T := by dsimp [A]; linarith [hzset.2.2.2.1]
    have hM : z.im - Real.log T ≤ z.im + Real.log T := by linarith
    have hR : z.im + Real.log T ≤ B := by dsimp [B]; linarith [hzset.2.2.2.2]
    have hcont_psi : Continuous (fun t : ℝ => (psi (t - z.im)) ^ 2) :=
      (psi_continuous.comp (continuous_id.sub continuous_const)).pow 2
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (hcont_psi.intervalIntegrable (μ := volume) A (z.im - Real.log T))
      (hcont_psi.intervalIntegrable (μ := volume) (z.im - Real.log T) B)).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      (hcont_psi.intervalIntegrable (μ := volume) (z.im - Real.log T) (z.im + Real.log T))
      (hcont_psi.intervalIntegrable (μ := volume) (z.im + Real.log T) B)).symm
    have hnn1 : 0 ≤ ∫ t in A..(z.im - Real.log T), (psi (t - z.im)) ^ 2 :=
      intervalIntegral.integral_nonneg hL fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∫ t in (z.im + Real.log T)..B, (psi (t - z.im)) ^ 2 :=
      intervalIntegral.integral_nonneg hR fun _ _ => sq_nonneg _
    have hshift : (∫ t in (z.im - Real.log T)..(z.im + Real.log T), (psi (t - z.im)) ^ 2) =
        ∫ u in (-Real.log T)..(Real.log T), (psi u) ^ 2 := by
      have h := intervalIntegral.integral_comp_sub_right (fun u : ℝ => (psi u) ^ 2)
        (a := z.im - Real.log T) (b := z.im + Real.log T) z.im
      rw [show z.im - Real.log T - z.im = -Real.log T by ring,
        show z.im + Real.log T - z.im = Real.log T by ring] at h
      exact h
    have hge := integral_psi_sq_ge hlogT_pos
    linarith
  -- Step B: Fubini swap
  have hfubini : (∫ t in A..B, ∫ α : ℝ, r α * ‖zeroSum χ (T ^ α) t‖ ^ 2) =
      ∫ α : ℝ, r α * ∫ t in A..B, ‖zeroSum χ (T ^ α) t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hAB]
    change (∫ t, ∫ α, G (t, α) ∂volume ∂μt) = _
    rw [MeasureTheory.integral_integral_swap hG_int]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun α => ?_)
    dsimp [G]
    rw [← intervalIntegral.integral_of_le hAB, intervalIntegral.integral_const_mul]
  -- Step C: drop |α| > beta and fold [-beta, beta] to 2 * [0, beta]
  let H : ℝ → ℝ := fun α => ∫ t in A..B, ‖zeroSum χ (T ^ α) t‖ ^ 2
  have hH_nn : ∀ α : ℝ, 0 ≤ H α := fun α =>
    intervalIntegral.integral_nonneg hAB fun _ _ => sq_nonneg _
  have hH_cont : Continuous H := by
    have hjoint : Continuous (Function.uncurry fun α t : ℝ => ‖zeroSum χ (T ^ α) t‖ ^ 2) :=
      (continuous_norm.comp (continuous_zeroSum_pair χ hTpos)).pow 2
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint A B
  have hrH_int : Integrable (fun α : ℝ => r α * H α) volume := by
    have heq : (fun α : ℝ => r α * H α) = fun α : ℝ => ∫ t, G (t, α) ∂μt := by
      ext α; dsimp [G, H]; rw [← intervalIntegral.integral_of_le hAB, intervalIntegral.integral_const_mul]
    rw [heq]
    exact hG_int.integral_prod_right
  have hind_int : Integrable ((Set.Icc (-beta) beta).indicator (fun α : ℝ => r α * H α)) volume :=
    hrH_int.indicator measurableSet_Icc
  have hdrop : (∫ α : ℝ, r α * H α) ≤ ∫ α in (-beta)..beta, r α * H α := by
    have hmono := MeasureTheory.integral_mono hrH_int hind_int (fun α => by
      by_cases hmem : α ∈ Set.Icc (-beta) beta
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]
        have habs : beta ≤ |α| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
          rcases hmem with h1 | h2
          · rw [abs_of_neg (by linarith [beta_pos])]; linarith
          · rw [abs_of_pos (by linarith [beta_pos])]; linarith
        exact mul_nonpos_of_nonpos_of_nonneg (r_nonpos_of_abs_ge habs) (hH_nn α))
    rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [beta_pos])] at hmono
    exact hmono
  have hfold : (∫ α in (-beta)..beta, r α * H α) = 2 * ∫ α in (0 : ℝ)..beta, r α * H α := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      ((r_continuous.mul hH_cont).intervalIntegrable (μ := volume) (-beta) 0)
      ((r_continuous.mul hH_cont).intervalIntegrable (μ := volume) 0 beta)).symm
    have heven : ∀ α : ℝ, r (-α) * H (-α) = r α * H α := fun α => by
      rw [r_even]
      apply congrArg (r α * ·)
      dsimp only [H]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [Real.rpow_neg hTpos.le, norm_zeroSum_inv χ (Real.rpow_pos_of_pos hTpos α) t]
    have hleft : (∫ α in (-beta)..(0 : ℝ), r α * H α) = ∫ α in (0 : ℝ)..beta, r α * H α := by
      have hneg := intervalIntegral.integral_comp_neg (f := fun α : ℝ => r α * H α) (a := -beta) (b := 0)
      rw [neg_zero, neg_neg] at hneg
      have hcongr : (∫ α in (-beta)..(0 : ℝ), r (-α) * H (-α)) = ∫ α in (-beta)..(0 : ℝ), r α * H α :=
        intervalIntegral.integral_congr fun α _ => heven α
      linarith
    dsimp only [Pi.mul_apply] at hsplit
    linarith
  linarith

/-! ### 3. Asymptotic second-moment bound M2(T) <= (1326/1000) * N(T) -/

private lemma exists_M2_le_1326_mul_N {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive)
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) :
    ∃ T0 : ℝ, 100 ≤ T0 ∧ ∀ T : ℝ, T0 ≤ T →
      (∑ z ∈ ZFinset χ T, (analyticOrderNatAt χ.LFunction z : ℝ) ^ 2) ≤
        (1326 / 1000 : ℝ) * (∑ z ∈ ZFinset χ T, analyticOrderNatAt χ.LFunction z : ℝ) := by
  obtain ⟨e1, he1_tend, hupper⟩ := exists_zeroSum_meanSquare_upper χ hχ hRH hGRH
  obtain ⟨CN, hCN_pos, hN_low⟩ := one_sided_zero_count_lower hχ
  have hrat : (r 0 + 2 * ∫ α in (0 : ℝ)..beta, α * r α) / rHat 0 < (1326 / 1000 : ℝ) :=
    kernel_ratio_lt_MT.1
  let L_lim : ℝ := (11 / 96 : ℝ) * (r 0 + 2 * ∫ α in (0 : ℝ)..beta, α * r α)
  let R_lim : ℝ := (1326 / 1000 : ℝ) * rHat 0 * (11 * Real.pi / 48) * (1 / (2 * Real.pi))
  have hLR : L_lim < R_lim := by
    dsimp [L_lim, R_lim]
    have hR_eq : (1326 / 1000 : ℝ) * rHat 0 * (11 * Real.pi / 48) * (1 / (2 * Real.pi)) =
        (11 / 96 : ℝ) * ((1326 / 1000 : ℝ) * rHat 0) := by
      field_simp [Real.pi_pos.ne']; ring
    rw [hR_eq]
    have hmul : r 0 + 2 * ∫ α in (0 : ℝ)..beta, α * r α < (1326 / 1000 : ℝ) * rHat 0 :=
      (div_lt_iff₀ rHat_zero_pos).mp hrat
    linarith
  have hlog_inv : Tendsto (fun T : ℝ => (Real.log T)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hL_tend : Tendsto (fun T : ℝ => L_lim + e1 T) atTop (𝓝 L_lim) := by
    simpa only [add_zero] using tendsto_const_nhds.add he1_tend
  have hfac1_tend : Tendsto (fun T : ℝ => 11 * Real.pi / 48 - 2 / Real.log T) atTop (𝓝 (11 * Real.pi / 48)) := by
    have h2 : Tendsto (fun T : ℝ => 2 / Real.log T) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using hlog_inv.const_mul (2 : ℝ)
    simpa only [sub_zero] using tendsto_const_nhds.sub h2
  have hfac2_tend : Tendsto (fun T : ℝ => 1 / (2 * Real.pi) - CN / Real.log T) atTop (𝓝 (1 / (2 * Real.pi))) := by
    have h2 : Tendsto (fun T : ℝ => CN / Real.log T) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using hlog_inv.const_mul CN
    simpa only [sub_zero] using tendsto_const_nhds.sub h2
  have hR_tend : Tendsto (fun T : ℝ =>
      (1326 / 1000 : ℝ) * rHat 0 * (11 * Real.pi / 48 - 2 / Real.log T) *
        (1 / (2 * Real.pi) - CN / Real.log T)) atTop (𝓝 R_lim) := by
    exact (hfac1_tend.const_mul ((1326 / 1000 : ℝ) * rHat 0)).mul hfac2_tend
  have hev_lt : ∀ᶠ T : ℝ in atTop,
      L_lim + e1 T < (1326 / 1000 : ℝ) * rHat 0 * (11 * Real.pi / 48 - 2 / Real.log T) *
        (1 / (2 * Real.pi) - CN / Real.log T) :=
    hL_tend.eventually_lt hR_tend hLR
  have hev_p1 : ∀ᶠ T : ℝ in atTop, 0 < 11 * Real.pi / 48 - 2 / Real.log T :=
    hfac1_tend.eventually (lt_mem_nhds (by positivity))
  have hev_p2 : ∀ᶠ T : ℝ in atTop, 0 < 1 / (2 * Real.pi) - CN / Real.log T :=
    hfac2_tend.eventually (lt_mem_nhds (by positivity))
  have hev_all := ((hev_lt.and hev_p1).and hev_p2).and (eventually_ge_atTop (100 : ℝ))
  obtain ⟨T0, hT0_spec⟩ := eventually_atTop.mp hev_all
  refine ⟨max T0 100, le_max_right _ _, fun T hT => ?_⟩
  have hspec := hT0_spec T ((le_max_left T0 100).trans hT)
  have hT100 : 100 ≤ T := hspec.2
  have hlt : L_lim + e1 T < (1326 / 1000 : ℝ) * rHat 0 * (11 * Real.pi / 48 - 2 / Real.log T) *
      (1 / (2 * Real.pi) - CN / Real.log T) := hspec.1.1.1
  have hp1 : 0 < 11 * Real.pi / 48 - 2 / Real.log T := hspec.1.1.2
  have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hTlog_pos : 0 < T * Real.log T := mul_pos (by linarith) hlog_pos
  have hfub := fubini_zeroSum_bound χ hT100
  have hup := hupper T hT100
  have hlow := hN_low T hT100
  have hlow' : (1 / (2 * Real.pi) - CN / Real.log T) * (T * Real.log T) ≤
      (∑ z ∈ ZFinset χ T, analyticOrderNatAt χ.LFunction z : ℝ) := by
    have heq : (1 / (2 * Real.pi) - CN / Real.log T) * (T * Real.log T) =
        (T / (2 * Real.pi)) * Real.log T - CN * T := by
      field_simp [Real.pi_pos.ne', hlog_pos.ne']
    rw [heq]; exact hlow
  have hfac_pos : 0 < rHat 0 * (11 * Real.pi / 48 - 2 / Real.log T) := mul_pos rHat_zero_pos hp1
  have hchain : rHat 0 * (11 * Real.pi / 48 - 2 / Real.log T) *
      (∑ z ∈ ZFinset χ T, (analyticOrderNatAt χ.LFunction z : ℝ) ^ 2) ≤
      rHat 0 * (11 * Real.pi / 48 - 2 / Real.log T) *
        ((1326 / 1000 : ℝ) * (∑ z ∈ ZFinset χ T, analyticOrderNatAt χ.LFunction z : ℝ)) := by
    calc
      rHat 0 * (11 * Real.pi / 48 - 2 / Real.log T) *
          (∑ z ∈ ZFinset χ T, (analyticOrderNatAt χ.LFunction z : ℝ) ^ 2)
        ≤ (L_lim + e1 T) * (T * Real.log T) := hfub.trans hup
      _ ≤ ((1326 / 1000 : ℝ) * rHat 0 * (11 * Real.pi / 48 - 2 / Real.log T) *
            (1 / (2 * Real.pi) - CN / Real.log T)) * (T * Real.log T) :=
          mul_le_mul_of_nonneg_right hlt.le hTlog_pos.le
      _ = ((1326 / 1000 : ℝ) * (rHat 0 * (11 * Real.pi / 48 - 2 / Real.log T))) *
            ((1 / (2 * Real.pi) - CN / Real.log T) * (T * Real.log T)) := by ring
      _ ≤ ((1326 / 1000 : ℝ) * (rHat 0 * (11 * Real.pi / 48 - 2 / Real.log T))) *
            (∑ z ∈ ZFinset χ T, analyticOrderNatAt χ.LFunction z : ℝ) :=
          mul_le_mul_of_nonneg_left hlow' (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_left hchain hfac_pos

/-! ### 4. Final theorems for simple critical-line zeros and distinct zeros -/

private lemma analyticOrderAt_eq_one_iff_nat {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs1 : s.re < 1) :
    analyticOrderAt χ.LFunction s = 1 ↔ analyticOrderNatAt χ.LFunction s = 1 := by
  have hne1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs1; exact lt_irrefl _ hs1
  have hA := GoldbachR581.analyticAt_dirichletL_of_regular_parameter (χ := χ) (.inl hne1)
  have hntop : analyticOrderAt χ.LFunction s ≠ ⊤ := by
    intro htop
    exact GoldbachR581.meromorphicOrderAt_dirichletL_ne_top χ s
      (by rw [hA.meromorphicOrderAt_eq, htop, ENat.map_top])
  constructor
  · intro h
    unfold analyticOrderNatAt
    rw [h]; rfl
  · intro h
    unfold analyticOrderNatAt at h
    rw [← ENat.natCast_toNat hntop, h]; rfl

theorem simple_gain_of_grh
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (hGRH : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) :
    ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ.IsPrimitive →
    let f := DirichletCharacter.LFunction χ
    let Z := fun T : ℝ => {s : ℂ | f s = 0 ∧ 0 < s.re ∧ s.re < 1 ∧ T < s.im ∧ s.im ≤ 2 * T}
    let N := fun T : ℝ => ∑ᶠ s ∈ Z T, analyticOrderNatAt f s
    let a := Real.tan (1 / Real.sqrt 2)
    let C := Real.sqrt 2 * a / (1 + a / Real.sqrt 2)
    ∃ c : ℝ, 2 - C⁻¹ < c ∧
    ∃ e : ℝ → ℝ, Filter.Tendsto e Filter.atTop (nhds 0) ∧
      ∀ T : ℝ, 0 < T → (c - e T) * (N T : ℝ) ≤
        {s ∈ Z T | s.re = 1 / 2 ∧ analyticOrderAt f s = 1}.ncard := by
  intro m _ χ hχ
  dsimp only
  let c : ℝ := 2 - (1326 / 1000 : ℝ)
  have hc_gt : 2 - (Real.sqrt 2 * Real.tan (1 / Real.sqrt 2) /
      (1 + Real.tan (1 / Real.sqrt 2) / Real.sqrt 2))⁻¹ < c := by
    dsimp [c]; linarith [kernel_ratio_lt_MT.2]
  obtain ⟨T0, _, hM2⟩ := exists_M2_le_1326_mul_N χ hχ hRH (hGRH m χ)
  let e : ℝ → ℝ := fun T => if T < T0 then c else 0
  have he_tend : Filter.Tendsto e Filter.atTop (nhds 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop T0] with T hT
      dsimp [e]; simp only [not_lt.mpr hT, ↓reduceIte])
  refine ⟨c, hc_gt, e, he_tend, fun T _ => ?_⟩
  by_cases hlt : T < T0
  · dsimp [e]; simp only [hlt, ↓reduceIte, sub_self, zero_mul]
    exact Nat.cast_nonneg _
  · have hge : T0 ≤ T := not_lt.mp hlt
    dsimp [e]; simp only [hlt, ↓reduceIte, sub_zero]
    have hN_eq : (∑ᶠ s ∈ ZSet χ T, analyticOrderNatAt χ.LFunction s) =
        ∑ s ∈ ZFinset χ T, analyticOrderNatAt χ.LFunction s := finsum_ZSet_eq_sum_ZFinset χ T
    change c * ((∑ᶠ s ∈ ZSet χ T, analyticOrderNatAt χ.LFunction s : ℕ) : ℝ) ≤
      ({s ∈ ZSet χ T | s.re = 1 / 2 ∧ analyticOrderAt χ.LFunction s = 1}.ncard : ℝ)
    rw [hN_eq, Nat.cast_sum]
    let SFin : Finset ℂ := (ZFinset χ T).filter fun s => analyticOrderNatAt χ.LFunction s = 1
    have hS_eq : {s ∈ ZSet χ T | s.re = 1 / 2 ∧ analyticOrderAt χ.LFunction s = 1} = (SFin : Set ℂ) := by
      ext s
      simp only [SFin, Set.mem_sep_iff, Finset.mem_coe, Finset.mem_filter, mem_ZFinset_iff]
      constructor
      · rintro ⟨hsZ, _, ho1⟩
        exact ⟨hsZ, (analyticOrderAt_eq_one_iff_nat χ hsZ.2.2.1).mp ho1⟩
      · rintro ⟨hsZ, ho1⟩
        exact ⟨hsZ, hGRH m χ s hsZ.2.1 hsZ.2.2.1 hsZ.1, (analyticOrderAt_eq_one_iff_nat χ hsZ.2.2.1).mpr ho1⟩
    rw [hS_eq, Set.ncard_coe_finset]
    have hcomb : 2 * (∑ s ∈ ZFinset χ T, (analyticOrderNatAt χ.LFunction s : ℝ)) -
        (∑ s ∈ ZFinset χ T, (analyticOrderNatAt χ.LFunction s : ℝ) ^ 2) ≤ (SFin.card : ℝ) := by
      have hcard : (SFin.card : ℝ) = ∑ s ∈ ZFinset χ T,
          if analyticOrderNatAt χ.LFunction s = 1 then (1 : ℝ) else 0 := by
        dsimp [SFin]; rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs <;> simp
      rw [hcard, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      set k : ℕ := analyticOrderNatAt χ.LFunction s
      by_cases hk1 : k = 1
      · simp only [hk1, ↓reduceIte]; norm_num
      · simp only [hk1, ↓reduceIte]
        by_cases hk0 : k = 0
        · rw [hk0]; norm_num
        · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
          nlinarith
    have hM := hM2 T hge
    dsimp [c]
    linarith

theorem distinct_gain_of_grh
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (hGRH : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) :
    ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ.IsPrimitive →
    let f := DirichletCharacter.LFunction χ
    let Z := fun T : ℝ => {s : ℂ | f s = 0 ∧ 0 < s.re ∧ s.re < 1 ∧ T < s.im ∧ s.im ≤ 2 * T}
    let N := fun T : ℝ => ∑ᶠ s ∈ Z T, analyticOrderNatAt f s
    let a := Real.tan (1 / Real.sqrt 2)
    let C := Real.sqrt 2 * a / (1 + a / Real.sqrt 2)
    ∃ c : ℝ, (3 - C⁻¹) / 2 < c ∧
    ∃ e : ℝ → ℝ, Filter.Tendsto e Filter.atTop (nhds 0) ∧
      ∀ T : ℝ, 0 < T → (c - e T) * (N T : ℝ) ≤
        (Z T).ncard := by
  intro m _ χ hχ
  dsimp only
  let c : ℝ := (3 - (1326 / 1000 : ℝ)) / 2
  have hc_gt : (3 - (Real.sqrt 2 * Real.tan (1 / Real.sqrt 2) /
      (1 + Real.tan (1 / Real.sqrt 2) / Real.sqrt 2))⁻¹) / 2 < c := by
    dsimp [c]; linarith [kernel_ratio_lt_MT.2]
  obtain ⟨T0, _, hM2⟩ := exists_M2_le_1326_mul_N χ hχ hRH (hGRH m χ)
  let e : ℝ → ℝ := fun T => if T < T0 then c else 0
  have he_tend : Filter.Tendsto e Filter.atTop (nhds 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop T0] with T hT
      dsimp [e]; simp only [not_lt.mpr hT, ↓reduceIte])
  refine ⟨c, hc_gt, e, he_tend, fun T _ => ?_⟩
  by_cases hlt : T < T0
  · dsimp [e]; simp only [hlt, ↓reduceIte, sub_self, zero_mul]
    exact Nat.cast_nonneg _
  · have hge : T0 ≤ T := not_lt.mp hlt
    dsimp [e]; simp only [hlt, ↓reduceIte, sub_zero]
    have hN_eq : (∑ᶠ s ∈ ZSet χ T, analyticOrderNatAt χ.LFunction s) =
        ∑ s ∈ ZFinset χ T, analyticOrderNatAt χ.LFunction s := finsum_ZSet_eq_sum_ZFinset χ T
    change c * ((∑ᶠ s ∈ ZSet χ T, analyticOrderNatAt χ.LFunction s : ℕ) : ℝ) ≤ ((ZSet χ T).ncard : ℝ)
    rw [hN_eq, Nat.cast_sum]
    have hZ_eq : ZSet χ T = (ZFinset χ T : Set ℂ) := by
      ext s; exact (mem_ZFinset_iff χ T).symm
    rw [hZ_eq, Set.ncard_coe_finset]
    have hcomb : (3 * (∑ s ∈ ZFinset χ T, (analyticOrderNatAt χ.LFunction s : ℝ)) -
        (∑ s ∈ ZFinset χ T, (analyticOrderNatAt χ.LFunction s : ℝ) ^ 2)) / 2 ≤ ((ZFinset χ T).card : ℝ) := by
      have hcard : ((ZFinset χ T).card : ℝ) = ∑ _s ∈ ZFinset χ T, (1 : ℝ) := by simp
      rw [hcard, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_le_sum fun s _ => ?_
      set k : ℕ := analyticOrderNatAt χ.LFunction s
      by_cases hk0 : k = 0
      · rw [hk0]; norm_num
      · by_cases hk1 : k = 1
        · rw [hk1]; norm_num
        · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
          nlinarith
    have hM := hM2 T hge
    dsimp [c]
    linarith

end Conjectures.PaperProblems.PrimitiveLLineSimpleGain.Assembly

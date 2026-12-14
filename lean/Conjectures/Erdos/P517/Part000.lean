import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.Positivity
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.NumberTheory.NumberField.House
import Mathlib.Tactic

-- Erdős 517. Fabry gaps and entire functions.
-- Based on the mathematics of Liam Price and Jordan Rippon.
-- See the main theorem file for attribution and references.

-- Fabry gaps. Coefficients and changes of variable.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open scoped NNReal ENNReal
open FormalMultilinearSeries

abbrev Entire (f : ℂ → ℂ) := Differentiable ℂ f

def power (f : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ z : ℂ, HasSum (fun j => a j * z ^ j) (f z)

def cf (f : ℂ → ℂ) (j : ℕ) : ℂ := iteratedDeriv j f 0 / j.factorial

variable {f g : ℂ → ℂ} {a b : ℕ → ℂ}

theorem expand (hf : Entire f) : power f (cf f) := by
  intro z
  refine (Complex.hasSum_taylorSeries_of_entire hf 0 z).congr_fun fun i => ?_
  simp only [cf, sub_zero, smul_eq_mul, div_eq_mul_inv]
  ring

theorem power.mass (h : power f a) {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun n => ‖a n‖ * r ^ n) := by
  simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr] using
    (h (r : ℂ)).summable.norm

theorem power.disc (h : power f a) :
    HasFPowerSeriesOnBall f (ofScalars ℂ a) 0 ∞ := by
  have he : (ofScalars ℂ a).radius = ∞ := by
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    apply le_radius_of_summable
    simpa only [ofScalars_norm] using h.mass r.coe_nonneg
  refine ⟨he.ge, by simp, ?_⟩
  intro z _
  simpa only [zero_add, ofScalars_apply_eq, smul_eq_mul] using h z

theorem power.hol (h : power f a) : Entire f := by
  intro z
  exact (h.disc.analyticOnNhd z (by simp)).differentiableAt

theorem power.equal (h : power f a) (g' : power f b) : a = b :=
  ofScalars_series_injective ℂ ℂ (h.disc.hasFPowerSeriesAt.eq_formalMultilinearSeries
    g'.disc.hasFPowerSeriesAt)

theorem power.coeffs (h : power f a) : cf f = a := (expand h.hol).equal h

@[simp] theorem cf_at_zero (f : ℂ → ℂ) : cf f 0 = f 0 := by simp [cf]

theorem power.rescale (h : power f a) (w : ℂ) :
    power (fun z => f (w*z)) (fun j => a j * w ^ j) := fun z =>
  (h (w*z)).congr_fun (by intro n; rw [mul_pow, mul_assoc])

theorem power.plus (h : power f a) (h' : power g b) :
    power (fun z => f z + g z) (fun j => a j + b j) := fun z =>
  ((h z).add (h' z)).congr_fun (by intro n; rw [add_mul])

theorem power.minus (h : power f a) (h' : power g b) :
    power (fun z => f z - g z) (fun j => a j - b j) := fun z =>
  ((h z).sub (h' z)).congr_fun (by intro n; rw [sub_mul])

theorem power.const (w : ℂ) : power (fun _ => w) (fun n => if n = 0 then w else 0) := by
  refine fun z => (hasSum_ite_eq 0 w).congr_fun ?_
  intro j
  split <;> simp_all

theorem power.product (ha : power f a) (hb : power g b) :
    power (fun z => f z * g z) (fun n => ∑ i ∈ Finset.range (n+1), a i * b (n-i)) := by
  intro z
  have hp := hasSum_sum_range_mul_of_summable_norm (ha z).summable.norm (hb z).summable.norm
  rw [(ha z).tsum_eq, (hb z).tsum_eq] at hp
  refine hp.congr_fun ?_
  intro n
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc
    _ = a i * b (n-i) * (z ^ i * z ^ (n-i)) := by rw [← pow_add, Nat.add_sub_of_le hi']
    _ = _ := by ring

theorem power.from_gaps {n : ℕ → ℕ} (h : StrictMono n)
    (hs : ∀ z : ℂ, HasSum (fun i => a i * z ^ n i) (f z)) :
    power f (Function.extend n a 0) := by
  intro z
  apply (h.injective.hasSum_iff (f := fun j => Function.extend n a 0 j * z ^ j) ?_).mp
  · simpa only [Function.comp_def, h.injective.extend_apply] using hs z
  · intro j hj
    rw [Function.extend_apply' _ _ _ hj, Pi.zero_apply, zero_mul]

end FabryGap
end

-- The shifted function has sparse Taylor support. All windows use natural endpoints.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real

def supportedFar (F : ℂ → ℂ) : Prop := ∀ K : ℕ, ∃ j, K < j ∧ cf F j ≠ 0

def mass (F : ℂ → ℂ) (r : ℝ) (i : ℕ) := ‖cf F i‖ * r ^ i

def marked (F : ℂ → ℂ) (r X : ℝ) :=
  (Finset.range (⌊X⌋₊ + 1)).filter fun n => exp (-X) ≤ mass F r n

def sparseUpTo (F : ℂ → ℂ) (r X δ : ℝ) (M : ℕ) : Prop :=
  ∀ y : ℕ, M ≤ y → (y : ℝ) ≤ X → ∃ k : ℕ, y ≤ 2*k ∧ k ≤ y ∧
    ((Finset.range k).filter (· ∈ marked F r X)).card ≤ δ * (k : ℝ)

theorem mem_marked {F : ℂ → ℂ} {r X : ℝ} {i : ℕ} (hp : 0 ≤ X) :
    i ∈ marked F r X ↔ (i : ℝ) ≤ X ∧ exp (-X) ≤ mass F r i := by
  rw [marked, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hp]

theorem marked_ne {F : ℂ → ℂ} {r X : ℝ} {i : ℕ}
    (hm : i ∈ marked F r X) : cf F i ≠ 0 := by
  have hh := (Finset.mem_filter.mp hm).2
  intro hz
  exact (exp_pos (-X)).not_ge (by simpa [mass, hz] using hh)

section
variable {n : ℕ → ℕ} {a : ℕ → ℂ} {F : ℂ → ℂ}

private theorem rangeBound (hn : Tendsto (fun j => (n j : ℝ) / (j+1)) atTop atTop)
    {δ : ℝ} (hp : 0 < δ) :
    ∃ M : ℕ, ∀ y : ℕ, M ≤ y → 2 ≤ δ * y ∧
      ∀ j, n j < y → j < ⌊δ * (y:ℝ) / 2⌋₊ := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hn.eventually (eventually_ge_atTop (2/δ)))
  obtain ⟨M,hM⟩ := exists_nat_gt (2 * ((K:ℝ)+1) / δ)
  refine ⟨M, fun y hy => ?_⟩
  have hky : 2 * ((K:ℝ)+1) ≤ δ * y := by
    rw [mul_comm δ]
    exact ((div_lt_iff₀ hp).mp (hM.trans_le (by exact_mod_cast hy))).le
  refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) K], fun j hj => ?_⟩
  apply Nat.lt_of_succ_le
  apply Nat.le_floor
  push_cast
  rcases le_total j K with h|h
  · linarith [show (j:ℝ) ≤ K by exact_mod_cast h]
  · have h₀ := (le_div_iff₀ (by positivity : (0:ℝ) < j+1)).mp (hK j h)
    have h₁ := (div_le_iff₀ hp).mp (show 2 * ((j:ℝ)+1) / δ ≤ n j by
      rw [div_mul_eq_mul_div] at h₀
      exact h₀)
    nlinarith only [h₁,mul_le_mul_of_nonneg_right (show (n j:ℝ) ≤ y by exact_mod_cast hj.le) hp.le]

theorem translateData (hm : StrictMono n)
    (hn : Tendsto (fun j => (n j : ℝ) / (j+1)) atTop atTop)
    (ha : ∀ j, a j ≠ 0)
    (hs : ∀ z : ℂ, HasSum (fun i => a i * z ^ n i) (F z)) (w : ℂ) :
    let G := fun z => F z - w
    Entire G ∧ supportedFar G ∧ ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ r X, sparseUpTo G r X δ M := by
  intro G
  have h := (power.from_gaps hm hs).minus (power.const w)
  have co (j : ℕ) (hj : j ≠ 0) : cf G j = Function.extend n a 0 j := by
    unfold G
    simp only [h.coeffs, if_neg hj, sub_zero]
  refine ⟨h.hol, ?_, ?_⟩
  · intro K
    have hlt := lt_of_lt_of_le (Nat.lt_succ_self K) (hm.id_le (K+1))
    refine ⟨_,hlt,?_⟩
    rw [co _ (by omega), hm.injective.extend_apply]
    exact ha _
  · intro δ hp
    obtain ⟨M,hM⟩ := rangeBound hn hp
    refine ⟨M, fun r X y hy _ => ⟨y, by omega, le_rfl, ?_⟩⟩
    obtain ⟨h₂, hidx⟩ := hM y hy
    let B := ⌊δ * (y:ℝ) / 2⌋₊
    have sub : ((Finset.range y).filter (· ∈ marked G r X)) ⊆
        insert 0 ((Finset.range B).image n) := by
      intro i hi
      obtain ⟨hy',ht⟩ := Finset.mem_filter.mp hi
      by_cases hz : i = 0
      · simp [hz]
      have hr : i ∈ Set.range n := by
        by_contra hw
        exact marked_ne ht (by rw [co _ hz, Function.extend_apply' _ _ _ hw]; rfl)
      obtain ⟨j,rfl⟩ := hr
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨j, Finset.mem_range.mpr (hidx j (Finset.mem_range.mp hy')), rfl⟩)
    have hc := (Finset.card_le_card sub).trans
      ((Finset.card_insert_le ..).trans (Nat.add_le_add_right Finset.card_image_le 1))
    rw [Finset.card_range] at hc
    have hb : (B:ℝ) ≤ δ * y / 2 := Nat.floor_le (by positivity)
    refine (Nat.cast_le (α := ℝ) |>.mpr hc).trans ?_
    push_cast
    linarith
end

end FabryGap
end

-- Factoring an entire function with a finite zero set.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Polynomial

theorem poly_expansion (P : ℂ[X]) : power (fun z => P.eval z) P.coeff := by
  intro z
  change HasSum _ (P.eval z)
  rw [Polynomial.eval_eq_sum_range]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  rw [Finset.mem_range, not_lt] at hj
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

theorem poly_tail {F : ℂ → ℂ} (h : Entire F) (hF : ¬supportedFar F) :
    ∃ P : ℂ[X], F = fun z => P.eval z := by
  unfold supportedFar at hF
  push Not at hF
  obtain ⟨K, hk⟩ := hF
  let P : ℂ[X] := ∑ i ∈ Finset.range (K+1), C (cf F i) * X ^ i
  refine ⟨P, ?_⟩
  funext z
  have e : HasSum (fun i => cf F i * z ^ i) (∑ i ∈ Finset.range (K+1), cf F i * z ^ i) := by
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    rw [Finset.mem_range, not_lt] at hi
    rw [hk i hi, zero_mul]
  rw [(expand h z).unique e]
  simp [P, Polynomial.eval_finsetSum]

variable {F : ℂ → ℂ}

lemma zero_removed (hF : Entire F) (nz : ∃ z, F z ≠ 0) (a : ℂ) :
    ∃ m : ℕ, ∃ H : ℂ → ℂ, Entire H ∧ H a ≠ 0 ∧ ∀ z, F z = (z - a)^m * H z := by
  have hnot : ¬∀ᶠ z in 𝓝 a, F z = 0 := by
    intro hz
    obtain ⟨x,hx⟩ := nz
    have hu : AnalyticOnNhd ℂ F univ := fun z _ => hF.analyticAt z
    exact hx (hu.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (0 : ℂ)))
      isPreconnected_univ (mem_univ a) hz (mem_univ x))
  obtain ⟨m,u,hu,hn,he⟩ :=
    (hF.analyticAt a).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnot
  let H := fun z => if z = a then u z else F z / (z-a)^m
  refine ⟨m, H, ?_, by simpa [H] using hn, ?_⟩
  · intro z
    by_cases hb : z = a
    · subst z
      apply hu.differentiableAt.congr_of_eventuallyEq
      filter_upwards [he] with t ht
      dsimp only [H]
      split
      · rfl
      · rename_i ne
        rw [ht, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr ne))]
    · have dd : DifferentiableAt ℂ (fun b => (b-a)^m) z := by fun_prop
      have hd := (hF z).div dd (pow_ne_zero _ (sub_ne_zero.mpr hb))
      apply hd.congr_of_eventuallyEq
      filter_upwards [isOpen_ne.mem_nhds hb] with t ht
      exact if_neg ht
  · intro z
    dsimp only [H]
    split
    · subst z
      exact he.self_of_nhds
    · rename_i hz
      exact (mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hz))).symm

private theorem strip_finite (A : Finset ℂ) (hf : Entire F) (hz : ∀ z, F z = 0 → z ∈ A) :
    ∃ P : ℂ[X], ∃ U : ℂ → ℂ, Entire U ∧ (∀ z, U z ≠ 0) ∧
      ∀ z, F z = P.eval z * U z := by
  classical
  induction A using Finset.induction_on generalizing F with
  | empty =>
    exact ⟨1,F,hf,fun z h => Finset.notMem_empty z (hz _ h),by simp⟩
  | @insert a A _ ih =>
    obtain ⟨z,hz'⟩ := ((insert a A : Finset ℂ).finite_toSet).exists_notMem
    obtain ⟨m,H,hH,ha,he⟩ := zero_removed hf ⟨z,fun h => hz' (hz _ h)⟩ a
    have hsub : ∀ z, H z = 0 → z ∈ A := by
      intro w hw
      have hne : w ≠ a := by rintro rfl; contradiction
      exact (Finset.mem_insert.mp (hz w (by rw [he,hw,mul_zero]))).resolve_left hne
    obtain ⟨Q,U,hu,hn,hq⟩ := ih hH hsub
    refine ⟨(X-C a)^m * Q,U,hu,hn, fun w => ?_⟩
    rw [he, hq]
    simp [mul_assoc]

private theorem exp_part {U : ℂ → ℂ} (h : Entire U) (hn : ∀ z, U z ≠ 0) :
    ∃ g : ℂ → ℂ, Entire g ∧ g 0 = 0 ∧ ∀ z, U z = U 0 * Complex.exp (g z) := by
  have hh : Differentiable ℂ (fun z => deriv U z / U z) := h.deriv.div h hn
  obtain ⟨v,hv⟩ := hh.isExactOn_univ
  let g := fun z => v z - v 0
  have hg (z) : HasDerivAt g (deriv U z / U z) z := (hv z trivial).sub_const _
  have h0 : g 0 = 0 := sub_self _
  let V := fun z => U z * Complex.exp (-g z)
  have hV (z) : HasDerivAt V 0 z := by
    have he := (h z).hasDerivAt.mul (hg z).neg.cexp
    have hz := hn z
    convert he using 1
    field_simp
    <;> ring
  refine ⟨g, fun z => (hg z).differentiableAt,h0,fun z => ?_⟩
  have e := is_const_of_deriv_eq_zero (fun z => (hV z).differentiableAt)
    (fun z => (hV z).deriv) z 0
  change V z = V 0 at e
  simp only [V, h0, neg_zero, Complex.exp_zero, mul_one, Complex.exp_neg, ← div_eq_mul_inv, div_one] at e
  exact (div_eq_iff (Complex.exp_ne_zero _)).mp e

theorem finite_fibre (h : Entire F) (s : {z | F z = 0}.Finite) :
    ∃ P : ℂ[X], P ≠ 0 ∧ ∃ g : ℂ → ℂ, Entire g ∧ g 0 = 0 ∧
      F = (fun z => P.eval z * Complex.exp (g z)) := by
  obtain ⟨Q,U,hu,hn,hq⟩ := strip_finite s.toFinset h (fun z hz => s.mem_toFinset.mpr hz)
  obtain ⟨g,hg,hg0,he⟩ := exp_part hu hn
  have eq : F = (fun z => (Q*C (U 0)).eval z * Complex.exp (g z)) := by
    funext z
    rw [hq, he z, eval_mul, eval_C, mul_assoc]
  refine ⟨Q*C (U 0), ?_, g, hg, hg0, eq⟩
  intro hz
  obtain ⟨x,hx⟩ := s.exists_notMem
  apply hx
  change F x = 0
  rw [eq,hz]
  simp

end FabryGap
end

-- A differential equation bounds the gap before a nonzero coefficient.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Polynomial
open scoped Classical

def theta (F : ℂ → ℂ) (z : ℂ) := z * deriv F z

lemma cd1 {F : ℂ → ℂ} (j : ℕ) :
    cf (deriv F) j = (↑(j+1) : ℂ) * cf F (j+1) := by
  simp only [cf, iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
  field_simp

lemma theta_power {F : ℂ → ℂ} (h : Entire F) :
    power (theta F) (fun i => (i:ℂ) * cf F i) := by
  intro z
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  refine ((expand h.deriv z).mul_left z).congr_fun fun j => ?_
  rw [cd1, pow_succ]
  ring

def pe (P : ℂ[X]) (g : ℂ → ℂ) (z : ℂ) := P.eval z * Complex.exp (g z)

lemma entire_pe (P : ℂ[X]) {g : ℂ → ℂ} (h : Entire g) : Entire (pe P g) :=
  P.differentiable.mul h.cexp

lemma diff_relation (P Q : ℂ[X]) :
    let F := pe P (fun z => Q.eval z)
    let H := X * (derivative P + P * derivative Q)
    ∀ j, ∑ i ∈ Finset.range (j+1),
      (P.coeff i * ((j-i : ℕ):ℂ) - H.coeff i) * cf F (j-i) = 0 := by
  intro F H j
  have hh : Entire F := entire_pe P Q.differentiable
  have he : (fun z => P.eval z * theta F z) = (fun z => H.eval z * F z) := by
    funext z
    have hd : deriv F z = (derivative P).eval z * Complex.exp (Q.eval z) +
        P.eval z * (Complex.exp (Q.eval z) * (derivative Q).eval z) :=
      ((P.hasDerivAt z).mul (Q.hasDerivAt z).cexp).deriv
    rw [theta,hd]
    simp only [F,pe,H,eval_add,eval_mul,eval_X]
    ring
  have hL := (poly_expansion P).product (theta_power hh)
  rw [he] at hL
  have hR := (poly_expansion H).product (expand hh)
  have e := congrFun (hL.equal hR) j
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr e

-- A differential relation with polynomial coefficients cannot restart after an arbitrarily long gap.
lemma previous_term (P Q : ℂ[X]) (hP : P ≠ 0) :
    let F := pe P (fun z => Q.eval z)
    ∃ M : ℕ, ∀ n : ℕ, M < n → cf F n ≠ 0 →
      ∃ m, m < n ∧ n ≤ m + M ∧ cf F m ≠ 0 := by
  intro F
  let H := X * (derivative P + P * derivative Q)
  have hx : ∃ s, P.coeff s ≠ 0 ∨ H.coeff s ≠ 0 :=
    ⟨_, Or.inl (coeff_natTrailingDegree_ne_zero.mpr hP)⟩
  let s := Nat.find hx
  have hs : P.coeff s ≠ 0 ∨ H.coeff s ≠ 0 := Nat.find_spec hx
  have ht : ∃ B : ℕ, ∀ n : ℕ, B < n → P.coeff s * n ≠ H.coeff s := by
    by_cases ha : ∃ n : ℕ, P.coeff s * n = H.coeff s
    · obtain ⟨m,hm⟩ := ha
      have hne : P.coeff s ≠ 0 := by
        intro ez
        rw [ez, zero_mul] at hm
        exact hs.elim (fun z => z ez) (fun z => z hm.symm)
      refine ⟨m, fun n hn equ => hn.ne ?_⟩
      exact_mod_cast mul_left_cancel₀ hne (hm.trans equ.symm)
    · exact ⟨0, fun n _ h => ha ⟨n,h⟩⟩
  obtain ⟨B,hB⟩ := ht
  let M := max B (max P.natDegree H.natDegree)
  refine ⟨M, fun n hn hcf => ?_⟩
  by_contra! prev
  let term := fun i => (P.coeff i * ((n+s-i : ℕ):ℂ) - H.coeff i) * cf F (n+s-i)
  have vanishes (i : ℕ) (_ : i ∈ Finset.range (n+s+1)) (hi : i ≠ s) : term i = 0 := by
    rcases lt_or_gt_of_ne hi with lt | gt
    · have hz : ¬ (P.coeff i ≠ 0 ∨ H.coeff i ≠ 0) := Nat.find_min hx lt
      push Not at hz
      simp [term,hz]
    by_cases le : i ≤ M
    · exact mul_eq_zero_of_right _ (prev (n+s-i) (by omega) (by omega))
    · have pz : P.natDegree < i := by unfold M at le; omega
      have qz : H.natDegree < i := by unfold M at le; omega
      simp [term,coeff_eq_zero_of_natDegree_lt pz,coeff_eq_zero_of_natDegree_lt qz]
  have hzero : ∑ i ∈ Finset.range (n+s+1), term i = 0 := diff_relation P Q (n+s)
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_range.mpr (by omega)) vanishes] at hzero
  dsimp only [term] at hzero
  rw [Nat.add_sub_cancel] at hzero
  exact mul_ne_zero (sub_ne_zero.mpr (hB n ((le_max_left ..).trans_lt hn))) hcf hzero

end FabryGap
end

-- Pass from a finite fibre to a nonpolynomial logarithm.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Polynomial Real

private lemma wide {n : ℕ → ℕ}
    (hn : Tendsto (fun k => (n k : ℝ) / (k+1)) atTop atTop) (L : ℕ) :
    ∃ j, n j + L < n (j+1) := by
  by_contra! h
  have lin (i) : n i ≤ n 0 + L * i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ]
      exact (h i).trans (by omega)
  obtain ⟨i, hi⟩ := (hn.eventually (eventually_gt_atTop ((n 0:ℝ)+L))).exists
  have hk : (n i : ℝ) ≤ n 0 + L*i := by exact_mod_cast lin i
  have hu := (lt_div_iff₀ (show (0:ℝ) < i+1 by positivity)).mp hi
  nlinarith only [hu,hk,mul_nonneg (Nat.cast_nonneg (α := ℝ) (n 0)) (Nat.cast_nonneg (α := ℝ) i),
    Nat.cast_nonneg (α := ℝ) L]

def NoSparseFactor : Prop :=
  ∀ P : ℂ[X], P ≠ 0 → ∀ g : ℂ → ℂ, Entire g → g 0 = 0 → supportedFar g →
    ¬ ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ r X, sparseUpTo (pe P g) r X δ M

theorem preimage_infinite (main : NoSparseFactor)
    {F : ℂ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n ∧ Tendsto (fun k => (n k : ℝ) / (k+1)) atTop atTop)
    {a : ℕ → ℂ} (ha : ∀ j, a j ≠ 0)
    (hs : ∀ z : ℂ, HasSum (fun j => a j * z ^ n j) (F z)) (w : ℂ) :
    {z | F z = w}.Infinite := by
  intro hfin
  let G := fun z => F z - w
  have hz : {z | G z = 0}.Finite := by simpa only [G,sub_eq_zero] using hfin
  obtain ⟨hG, _, small⟩ := translateData hn.1 hn.2 ha hs w
  obtain ⟨P,hP,g,hg,hg0,e⟩ := finite_fibre hG hz
  change G = pe P g at e
  have tail : supportedFar g := by
    by_contra bounded
    obtain ⟨Q,rfl⟩ := poly_tail hg bounded
    obtain ⟨M,hM⟩ := previous_term P Q hP
    obtain ⟨j, hj⟩ := wide hn.2 M
    rw [← e] at hM
    have initial := (power.from_gaps hn.1 hs).minus (power.const w)
    have coeff (i : ℕ) (hi : i ≠ 0) : cf G i = Function.extend n a 0 i := by
      dsimp only [G]
      simp only [initial.coeffs,if_neg hi, sub_zero]
    have hne : cf G (n (j+1)) ≠ 0 := by
      rw [coeff _ (by omega),hn.1.injective.extend_apply]
      exact ha _
    obtain ⟨m,lt,le,hm⟩ := hM _ (by omega) hne
    have out : ¬∃ r, n r = m := by
      rintro ⟨r,rfl⟩
      have hr : r ≤ j := Nat.le_of_lt_succ (hn.1.lt_iff_lt.mp lt)
      have := hn.1.monotone hr
      omega
    exact hm (by rw [coeff _ (by omega), Function.extend_apply' _ _ _ out]; rfl)
  apply main P hP g hg hg0 tail
  rwa [← e]

end FabryGap
end

-- Maximum modulus, a coefficient bound, and a change of radius.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real

def peak (f : ℂ → ℂ) (r : ℝ) : ℝ := sSup ((fun z => ‖f z‖) '' sphere 0 r)

def height (f : ℂ → ℂ) (t : ℝ) := log (peak f (exp t))

variable {f : ℂ → ℂ} {r R t : ℝ} {z : ℂ}

lemma on_circle (hf : Entire f) (hr : 0 ≤ r) :
    ∃ z : ℂ, ‖z‖ = r ∧ ‖f z‖ = peak f r ∧ ∀ y, ‖y‖ = r → ‖f y‖ ≤ ‖f z‖ := by
  have hn : (sphere (0 : ℂ) r).Nonempty :=
    ⟨r, by simp [Complex.norm_real, Real.norm_of_nonneg hr]⟩
  obtain ⟨x,hx,hmax⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMaxOn hn hf.continuous.norm.continuousOn
  have hsup : IsGreatest ((fun z => ‖f z‖) '' sphere 0 r) ‖f x‖ := by
    refine ⟨⟨x,hx,rfl⟩, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hmax hy
  exact ⟨x,by simpa using hx, hsup.csSup_eq.symm, fun _ h => hmax (by simpa using h)⟩

lemma peak_le (hf : Entire f) (hr : 0 ≤ r) {C : ℝ} (h : ∀ z, ‖z‖ = r → ‖f z‖ ≤ C) :
    peak f r ≤ C := by
  obtain ⟨x,hx,he,_⟩ := on_circle hf hr
  exact he ▸ h _ hx

lemma peak_sphere (hf : Entire f) (hz : ‖z‖ = r) : ‖f z‖ ≤ peak f r := by
  obtain ⟨x,_,he,hh⟩ := on_circle hf ((norm_nonneg _).trans_eq hz)
  exact (hh z hz).trans_eq he

lemma disc_max {C : ℝ} (hf : Entire f) (hr : 0 < r)
    (top : ∀ y, ‖y‖ = r → ‖f y‖ ≤ C) (hz : ‖z‖ ≤ r) : ‖f z‖ ≤ C := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := ball (0 : ℂ) r) isBounded_ball hf.diffContOnCl
  · rw [frontier_ball _ hr.ne']
    simpa
  · rw [closure_ball _ hr.ne']
    simpa using hz

lemma peak_disc (hf : Entire f) (hr : 0 < r) (hz : ‖z‖ ≤ r) : ‖f z‖ ≤ peak f r :=
  disc_max hf hr (fun _ h => peak_sphere hf h) hz

lemma peak_mono (hf : Entire f) (hr : 0 ≤ r) (h : r ≤ R) (hR : 0 < R) :
    peak f r ≤ peak f R :=
  peak_le hf hr fun _ hz => peak_disc hf hR (hz.le.trans h)

lemma cauchy_mass (hf : Entire f) (hr : 0 < r) (j : ℕ) :
    mass f r j ≤ peak f r := by
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (c := 0) (C := peak f r) j hr hf.diffContOnCl (fun z hz => peak_sphere hf (by simpa using hz))
  have hfac : (0 : ℝ) < j.factorial := by positivity
  rw [mass, cf, norm_div, Complex.norm_natCast, div_mul_eq_mul_div, div_le_iff₀ hfac, mul_comm (peak f r)]
  exact (le_div_iff₀ (pow_pos hr j)).mp hc

lemma peak_pos (hf : Entire f) (nonzero : ∃ j, cf f j ≠ 0) (hr : 0 < r) :
    0 < peak f r := by
  obtain ⟨i,hi⟩ := nonzero
  exact (mul_pos (norm_pos_iff.mpr hi) (pow_pos hr i)).trans_le (cauchy_mass hf hr i)

lemma height_lower (hf : Entire f) {i : ℕ} (hi : cf f i ≠ 0) (t : ℝ) :
    (i:ℝ) * t + log ‖cf f i‖ ≤ height f t := by
  have h := log_le_log (mul_pos (norm_pos_iff.mpr hi) (pow_pos (exp_pos t) i))
    (cauchy_mass hf (exp_pos t) i)
  rw [log_mul (norm_ne_zero_iff.mpr hi) (by positivity), log_pow, log_exp, add_comm] at h
  exact h

lemma mass_bound (hf : Entire f) (s t : ℝ) (j : ℕ) :
    mass f (exp s) j ≤ exp (height f t + j * (s - t)) := by
  have ht := cauchy_mass hf (exp_pos t) j
  have hp : 0 ≤ peak f (exp t) := (mul_nonneg (norm_nonneg _) (pow_nonneg (exp_pos t).le j)).trans ht
  have hc := mul_le_mul_of_nonneg_right (ht.trans (Real.le_exp_log _)) (exp_pos (j*(s-t))).le
  rw [exp_add]
  refine le_trans (le_of_eq ?_) hc
  rw [mass, mass, mul_assoc, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
  ring_nf

end FabryGap
end

-- Three lines on the logarithmic covering of an annulus.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Complex.HadamardThreeLines

variable {f : ℂ → ℂ}

lemma exp_height (hf : Entire f) (hn : ∃ j, cf f j ≠ 0) (t : ℝ) :
    exp (height f t) = peak f (exp t) :=
  exp_log (peak_pos hf hn (exp_pos _))

theorem height_mono (hf : Entire f) (hn : ∃ j, cf f j ≠ 0) : Monotone (height f) :=
  fun _ _ h => log_le_log (peak_pos hf hn (exp_pos _))
    (peak_mono hf (exp_pos _).le (exp_le_exp.mpr h) (exp_pos _))

theorem convex_height (hf : Entire f) (hn : ∃ j, cf f j ≠ 0) :
    ConvexOn ℝ Set.univ (height f) := by
  rw [convexOn_iff_slope_mono_adjacent]
  refine ⟨convex_univ, fun x y z _ _ hxy hyz => ?_⟩
  obtain ⟨w, hw, hw', _⟩ := on_circle hf (exp_pos y).le
  let G := f ∘ Complex.exp
  have hG : Entire G := hf.comp Complex.differentiable_exp
  have bd : BddAbove (norm ∘ G '' verticalClosedStrip x z) := by
    refine ⟨peak f (exp z), ?_⟩
    rintro _ ⟨p,hp,rfl⟩
    apply peak_disc hf (exp_pos _)
    rw [Complex.norm_exp]
    exact exp_le_exp.mpr hp.2
  have atSide (c : ℝ) : ∀ p ∈ Complex.re ⁻¹' ({c} : Set ℝ), ‖G p‖ ≤ exp (height f c) := by
    intro p hp
    change p.re = c at hp
    rw [exp_height hf hn]
    exact peak_sphere hf (by rw [Complex.norm_exp,hp])
  have he : (Complex.log w).re = y := by rw [Complex.log_re, hw, log_exp]
  have hc : Complex.log w ∈ verticalClosedStrip x z := by
    change x ≤ (Complex.log w).re ∧ (Complex.log w).re ≤ z
    rw [he]
    exact ⟨hxy.le,hyz.le⟩
  have hw0 := norm_pos_iff.mp (hw.trans_gt (exp_pos _))
  have h := norm_le_interp_of_mem_verticalClosedStrip' (hxy.trans hyz) hc
    hG.diffContOnCl bd (atSide x) (atSide z)
  dsimp only [G,Function.comp_apply] at h
  rw [Complex.exp_log hw0,hw',← exp_height hf hn,he,
    rpow_def_of_pos (exp_pos _),rpow_def_of_pos (exp_pos _),log_exp,log_exp,
    ← exp_add,exp_le_exp] at h
  rw [div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz)]
  have hpos := sub_pos.mpr (hxy.trans hyz)
  field_simp at h
  linarith

theorem height_continuous (hf : Entire f) (hn : ∃ j, cf f j ≠ 0) :
    Continuous (height f) := by
  have h := (convex_height hf hn).continuousOn_interior
  simpa [continuousOn_univ] using h

lemma envelope (h : Entire f) {s : ℝ} {z : ℂ} (hz : ‖z‖ ≤ exp s) :
    ‖f z‖ ≤ exp (height f s) :=
  (peak_disc h (exp_pos _) hz).trans (le_exp_log _)

end FabryGap
end

-- Selecting a circle by tangency to a reciprocal-power barrier.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
namespace SupportCircle

-- A moving barrier gives a regular circle without a differentiability or exceptional-set argument.
def fee (u : ℝ) := u⁻¹ ^ 99 / 99

private lemma fee_nonneg {s : ℝ} (h : 0 < s) : 0 ≤ fee s := by
  unfold fee
  positivity

theorem contact {f : ℝ → ℝ} {a : ℝ} (h : ConvexOn ℝ univ f) (inc : Monotone f)
    (ha : 1 ≤ a) (h0 : f 0 + 1 ≤ f (a-1)) (hp : 1 ≤ f (a-1)) :
    ∃ t : ℝ, 0 < t ∧ t < a ∧ f (a-1) - 1 / 99 ≤ f t - fee (a-t) ∧
      ∀ s : ℝ, s < a → f s - fee (a-s) ≤ f t - fee (a-t) := by
  have hfa : 1 ≤ f a := hp.trans (inc (by linarith))
  let d := (99 * f a)⁻¹
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hcont : Continuous f := by
    simpa [continuousOn_univ] using h.continuousOn_interior
  have hk : ContinuousOn (fun s => f s - fee (a-s)) (Icc 0 (a-d)) := by
    apply hcont.continuousOn.sub
    have hz : ∀ x ∈ Icc 0 (a-d), a-x ≠ 0 := fun x hx => by linarith [hx.2]
    exact (((continuous_const.sub continuous_id).continuousOn.inv₀ hz).pow 99).div_const _
  obtain ⟨t, ht, max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show 0 ≤ a-d by linarith)) hk
  have probe := max (show a-1 ∈ Icc 0 (a-d) from ⟨by linarith,by linarith⟩)
  have hl : f (a-1) - 1/99 ≤ f t - fee (a-t) := by
    simpa [fee] using probe
  have hta : t < a := by linarith [ht.2]
  have hpos : 0 < t := by
    by_contra! hn
    linarith [inc hn,fee_nonneg (sub_pos.mpr hta)]
  refine ⟨t,hpos,hta,hl, fun s hs => ?_⟩
  rcases le_or_gt s 0 with n|p
  · linarith [inc n,fee_nonneg (sub_pos.mpr hs)]
  rcases le_or_gt s (a-d) with l|r
  · exact max ⟨p.le,l⟩
  have hr : 99*f a ≤ (a-s)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) (sub_pos.mpr hs)]
    change a-s ≤ d
    linarith
  have hbig := hr.trans (le_self_pow₀ (show 1 ≤ (a-s)⁻¹ by linarith) (by decide : 99 ≠ 0))
  have hpay : f a ≤ fee (a-s) := by unfold fee; linarith only [hbig]
  linarith [inc hs.le]

private lemma fee_upper {w u : ℝ} (hw : 0 < w) (hz : 99 * w * u ≤ 1/2) :
    fee (w⁻¹-u) - fee w⁻¹ ≤ w^100 * u / (1 - 99 * w * u) := by
  have hminor : 0 < 1 - 99 * w * u := by linarith
  have hmain : 0 < 1 - w * u := by linarith
  have bern : 1 - 99 * w * u ≤ (1-w*u)^99 := by
    have H := one_add_mul_le_pow (a := -(w*u)) (by linarith) 99
    push_cast at H
    simpa only [mul_neg, ← mul_assoc, ← sub_eq_add_neg] using H
  have hr : (w⁻¹-u)⁻¹ = w / (1 - w*u) := by field_simp
  unfold fee
  rw [hr, inv_inv, div_pow]
  calc
    _ ≤ (w ^ 99 / (1-99*w*u)) / 99 - w^99 / 99 := by
      gcongr
    _ = _ := by
      rw [eq_div_iff hminor.ne', sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hminor.ne']
      ring

theorem slope_step {f : ℝ → ℝ} {a t : ℝ} (ha : t < a)
    (hc : ∀ s : ℝ, s < a → f s - fee (a-s) ≤ f t - fee (a-t))
    {u : ℝ} (hu : 99 * (a-t)⁻¹ * u ≤ 1/2) :
    f (t+u) - f t ≤ ((a-t)⁻¹)^100 * u / (1 - 99 * (a-t)⁻¹ * u) := by
  have hp := sub_pos.mpr ha
  have hh : (a-t)⁻¹ * u < 1 := by linarith
  rw [inv_mul_lt_iff₀ hp, mul_one] at hh
  have fee_b := fee_upper (inv_pos.mpr hp) hu
  rw [inv_inv, sub_sub] at fee_b
  linarith only [fee_b,hc (t+u) (by linarith)]
end SupportCircle

end FabryGap
end

-- Quantitative contact. The slope is w to the hundredth power.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
namespace SupportCircle
variable {f : ℝ → ℝ} {a t : ℝ}

lemma slope_floor (h : ConvexOn ℝ univ f) (ht : 0 < t) (ha : t < a)
    (hc : ∀ s : ℝ, s < a → f s - fee (a-s) ≤ f t - fee (a-t)) :
    f t - f 0 ≤ 2 * t * ((a-t)⁻¹)^100 := by
  let u := (a-t)/198
  have hu : 0 < u := by unfold u; linarith
  have hd : 0 < a-t := by linarith
  have he : 99 * (a-t)⁻¹ * u = 1/2 := by unfold u; field_simp; ring
  have hstep := slope_step ha hc he.le
  rw [he, show (1:ℝ)-1/2=1/2 by norm_num] at hstep
  have hsec := (convexOn_iff_slope_mono_adjacent.mp h).2 (mem_univ 0)
    (mem_univ (t+u)) ht (lt_add_of_pos_right t hu)
  rw [sub_zero,add_sub_cancel_left] at hsec
  have hbound : (f t - f 0) / t ≤ 2 * ((a-t)⁻¹) ^ 100 := by
    refine hsec.trans ((div_le_iff₀ hu).mpr ?_)
    linarith only [hstep]
  rw [div_le_iff₀ ht] at hbound
  linarith only [hbound]

set_option maxRecDepth 4500 in
private lemma small_error {w u : ℝ} (hw : 1000 ≤ w) (hu : |u| ≤ 1 / w^65) :
    99 * w * u ≤ 1/2 ∧ w^100*u / (1 - 99*w*u) ≤ w^100*u + 1 := by
  have wp : 0 < w := by linarith
  have large (n : ℕ) (hn : n ≠ 0) : 198 ≤ w^n :=
    (by linarith : (198:ℝ) ≤ w).trans (le_self_pow₀ (by linarith) hn)
  have hl : 99*w*u ≤ 1/2 := by
    have hu' : u ≤ 1 / w^65 := (le_abs_self u).trans hu
    refine (mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ 99*w)).trans ?_
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
    have hm := mul_le_mul_of_nonneg_right (large 64 (by decide)) wp.le
    rw [← pow_succ,show 64+1=65 from rfl] at hm
    linarith only [hm]
  refine ⟨hl, ?_⟩
  have hm : 99 * w^101 * u^2 ≤ 1/2 := by
    have hs : u^2 ≤ 1 / w^130 := by
      have hz := pow_le_pow_left₀ (abs_nonneg _) hu 2
      rw [sq_abs,div_pow,one_pow,← pow_mul] at hz
      exact hz
    refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 99*w^101)).trans ?_
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
    have hz := mul_le_mul_of_nonneg_left (large 29 (by decide)) (pow_pos wp 101).le
    rw [← pow_add,show 101+29=130 from rfl] at hz
    linarith only [hz]
  rw [div_le_iff₀ (by linarith)]
  linarith only [hm,hl]

structure Band (g : ℂ → ℂ) (t L w : ℝ) : Prop where
  big : 1000 ≤ w
  height_eq : height g t = L
  margin : w^98 ≤ L
  control : ∀ u : ℝ, |u| ≤ 1 / w^65 →
    height g (t+u) ≤ L + w^100*u + 1

set_option maxRecDepth 4500 in
lemma extract {g : ℂ → ℂ} (hg : Entire g) (hn : ∃ j, cf g j ≠ 0) (ha : 1 ≤ a)
    (hbase : height g 0 + 1 ≤ height g (a-1)) (hp : 1 ≤ height g (a-1))
    {T q₀ : ℝ} (haT : a ≤ T) (hq : 1000 ≤ q₀)
    (hlarge : height g 0 + 2*T*q₀^100 + 1 ≤ height g (a-1)) :
    ∃ t L w : ℝ, 0 < t ∧ t < a ∧ w = (a-t)⁻¹ ∧ q₀ ≤ w ∧
      height g (a-1) - 1/99 ≤ L ∧ L - height g 0 ≤ 2*T*w^100 ∧ Band g t L w := by
  have cv := convex_height hg hn
  obtain ⟨t,ht,hta,hl,hc⟩ := contact cv (height_mono hg hn) ha hbase hp
  let w := (a-t)⁻¹
  have hw : 0 < w := inv_pos.mpr (sub_pos.mpr hta)
  have hL := slope_floor cv ht hta hc
  have hL' : height g t - height g 0 ≤ 2*T*w^100 :=
    hL.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity : 0 ≤ w^100))
  have hpay : fee (a-t) = w^99 / 99 := rfl
  rw [hpay] at hl
  have hz : height g (a-1) - 1/99 ≤ height g t := by
    linarith only [hl, pow_pos hw 99]
  have hw' : q₀ ≤ w := by
    by_contra! hlt
    have hT : 0 < T := by linarith
    have hq' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hlt.le 100)
      (show 0 ≤ 2*T by positivity)
    linarith only [hq',hL',hz,hlarge]
  have hb := hq.trans hw'
  refine ⟨t,_,w,ht,hta,rfl,hw',hz,hL',hb,rfl,?_,?_⟩
  · have hww := mul_le_mul_of_nonneg_left (show 99 ≤ w by linarith) (pow_pos hw 98).le
    rw [← pow_succ,show 98+1=99 from rfl] at hww
    linarith only [hww,hl,hp]
  · intro u hu
    obtain ⟨h1,h2⟩ := small_error hb hu
    have h3 := (slope_step hta hc h1).trans h2
    linarith only [h3]
end SupportCircle

end FabryGap
end

-- Restriction of logarithmic Taylor series.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped Classical

def mask (g : ℂ → ℂ) (p : ℕ → Prop) (z : ℂ) : ℂ :=
  ∑' i, (if p i then cf g i else 0) * z ^ i

def trim (g : ℂ → ℂ) (d : ℕ) := mask g (fun i => ¬ d ∣ i)

def sizeOne (g : ℂ → ℂ) := ∑' i, ‖cf g i‖

variable {g : ℂ → ℂ}

lemma mass_summable (h : Entire g) {r : ℝ} (hr : 0 ≤ r) : Summable (mass g r) :=
  (expand h).mass hr

theorem power_mask (h : Entire g) (p : ℕ → Prop) :
    power (mask g p) (fun i => if p i then cf g i else 0) := by
  intro z
  have hh : Summable (fun i => (if p i then cf g i else 0) * z ^ i) := by
    refine (mass_summable h (norm_nonneg z)).of_norm_bounded ?_
    intro i
    by_cases hi : p i
    · simp [hi,norm_mul,mass]
    · simp only [hi,↓reduceIte,zero_mul,norm_zero]
      exact mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
  exact hh.hasSum

lemma sizeOne_summable (h : Entire g) : Summable (fun i => ‖cf g i‖) := by
  simpa using (expand h).mass (show (0:ℝ) ≤ 1 by norm_num)

lemma sizeOne_mask (h : Entire g) (p : ℕ → Prop) :
    sizeOne (mask g p) ≤ sizeOne g := by
  refine Summable.tsum_le_tsum ?_ (sizeOne_summable (power_mask h p).hol) (sizeOne_summable h)
  intro i
  rw [(power_mask h p).coeffs]
  by_cases hi : p i <;> simp [hi]

lemma height_base_le (h : Entire g) : height g 0 ≤ sizeOne g := by
  rw [height,exp_zero]
  apply (Real.log_le_self (Real.sSup_nonneg (by
    rintro _ ⟨_,_,rfl⟩
    exact norm_nonneg _))).trans
  refine peak_le h zero_le_one fun x hx => ?_
  have sum := expand h x
  rw [← sum.tsum_eq]
  exact (norm_tsum_le_tsum_norm sum.summable.norm).trans (by simp [norm_mul,hx,sizeOne])

theorem trim_hol (hg : Entire g) (d : ℕ) : Entire (trim g d) := (power_mask hg _).hol
theorem trim_coeff (hg : Entire g) (d i : ℕ) :
    cf (trim g d) i = if ¬ d ∣ i then cf g i else 0 := by
  unfold trim
  rw [(power_mask hg _).coeffs]
  by_cases hi : d ∣ i <;> simp [hi]

theorem trim_zero (hg : Entire g) (d : ℕ) : trim g d 0 = 0 := by
  rw [← cf_at_zero (trim g d),trim_coeff hg]
  simp

theorem trim_keep (hg : Entire g) {k d : ℕ} (hk : 0 < k) (h : k < d) :
    cf (trim g d) k = cf g k := by
  rw [trim_coeff hg, if_pos (Nat.not_dvd_of_pos_of_lt hk h)]

theorem trim_rest (hg : Entire g) (d : ℕ) :
    (fun z => trim g d z - g z) = fun z => -mask g (fun j => d ∣ j) z := by
  funext z
  have hm := (power_mask hg (fun i => ¬d ∣ i)).minus (expand hg) z
  refine hm.unique (((power_mask hg (fun i => d ∣ i) z).neg).congr_fun ?_)
  intro i
  by_cases hi : d ∣ i <;> simp [hi]

end FabryGap
end

-- One-step interface and a potential that pays for every loss in the iteration.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial SupportCircle
-- The quantitative transfer property is proved later. It has no dependence on the protected index.
def Transfer : Prop :=
  ∀ P : ℂ[X], P ≠ 0 → ∀ S : ℝ, 0 ≤ S →
  ∃ w₀ : ℝ, 1000 ≤ w₀ ∧ ∀ M : ℕ, ∃ L₀ : ℝ, 1 ≤ L₀ ∧
  ∀ g : ℂ → ℂ, Entire g → g 0 = 0 → sizeOne g ≤ S →
  ∀ t L w a X δ : ℝ, Band g t L w → w₀ ≤ w → L₀ ≤ L →
    1 ≤ t → a ≤ L → a - t = 1 / w → 0 < δ → δ ≤ 1/4 →
    exp (height g a) * height g a ^ 20 ≤ X →
    sparseUpTo (pe P g) (exp a) X δ M →
    ∃ (b : ℝ) (d : ℕ) (Y : ℝ),
      t ≤ b ∧ b ≤ a ∧ 1 ≤ (d:ℝ) * (δ * (1 + 1 / w)) ∧
      height (trim g d) b ≤ L / 5 ∧ exp (height (trim g d) b) * L ^ 20 ≤ Y ∧
      sparseUpTo (pe P (trim g d)) (exp b) Y (δ * (1 + 1 / w)) M

namespace Iteration

def slack (T H : ℝ) := (4*T/H)^(1/100 : ℝ)

theorem slack_pos {T H : ℝ} (ht : 0 < T) (hh : 0 < H) : 0 < slack T H :=
  rpow_pos_of_pos (by positivity) _

lemma slack_pow {T H : ℝ} (ht : 0 < T) (hh : 0 < H) :
    slack T H ^ 100 = 4*T/H := by
  unfold slack
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

set_option maxRecDepth 4500 in
lemma slack_small {T H k : ℝ} (ht : 0 < T) (hh : 0 < H)
    (hk : 8 * (2000:ℝ)^100 ≤ k) (lo : k*T/2 ≤ H) :
    slack T H ≤ 1/2000 := by
  apply le_of_pow_le_pow_left₀ (n := 100) (by decide) (by norm_num)
  rw [slack_pow ht hh, div_pow, one_pow, div_le_div_iff₀ hh (by norm_num)]
  linarith only [lo,mul_le_mul_of_nonneg_right hk ht.le]

set_option maxRecDepth 4500 in
lemma gain {T A B L w : ℝ} (hT : 0 < T) (hw : 0 < w)
    (hB : 0 < B) (drop : B ≤ L / 5) (init : L ≤ A) (sl : L ≤ 4*T*w^100) :
    1000 * slack T A + 1/w ≤ 1000 * slack T B := by
  have hL : 0 < L := by linarith
  have hA := hL.trans_le init
  have h1 : 1/w ≤ slack T L := by
    apply le_of_pow_le_pow_left₀ (n := 100) (by decide) (slack_pos hT hL).le
    rw [div_pow, one_pow, slack_pow hT hL, div_le_div_iff₀ (pow_pos hw _) hL, one_mul]
    exact sl
  have h2 : 1001/1000 * slack T L ≤ slack T B := by
    apply le_of_pow_le_pow_left₀ (n := 100) (by decide) (slack_pos hT hB).le
    rw [mul_pow, slack_pow hT hL, slack_pow hT hB, ← mul_div_assoc,
      div_le_div_iff₀ hL hB,mul_assoc]
    have hn : (1001/1000:ℝ)^100 ≤ 5 := by norm_num
    calc
      _ ≤ 5 * (4 * T * B) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left drop hT.le]
  have h3 : slack T A ≤ slack T L := rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_left (by positivity) hL init) (by norm_num)
  linarith only [h1,h2,h3]
end Iteration

end FabryGap
end

-- Data held fixed during the iteration and the growth circle of a state.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial SupportCircle
namespace Iteration

structure Data where
  P : ℂ[X]
  T : ℝ
  S : ℝ
  M : ℕ
  k : ℕ
  w₀ : ℝ
  L₀ : ℝ
  c : ℂ
  δ₀ : ℝ
  huge : 8 * (2000:ℝ)^100 ≤ k
  fast : 16 * w₀^100 ≤ k
  many : 16 ≤ (k:ℝ)
  wmin : 1000 ≤ w₀
  tm : 4 ≤ T
  s_le : S ≤ T
  l_le : L₀ ≤ T
  cnz : c ≠ 0
  term : k*T/2 ≤ k * (T - 2) + log ‖c‖
  small : 0 < δ₀
  tiny : (k:ℝ) * δ₀ ≤ 1/16

structure Seed (D : Data) where
  f : ℂ → ℂ
  a : ℝ
  X : ℝ
  δ : ℝ
  h : Entire f
  h0 : f 0 = 0
  bound : sizeOne f ≤ D.S
  keep : cf f D.k = D.c
  top : a ≤ D.T
  bot : D.T - 1 ≤ a
  moved : D.T - a ≤ 1000 * slack D.T (height f a)
  good : 0 < δ
  budget : δ ≤ D.δ₀ * (1 + 2000 * slack D.T (height f a))
  cutoff : exp (height f a) * height f a ^ 20 ≤ X
  count : sparseUpTo (pe D.P f) (exp a) X δ D.M

def Rule (D : Data) : Prop :=
  ∀ g : ℂ → ℂ, Entire g → g 0 = 0 → sizeOne g ≤ D.S →
  ∀ t L w a X δ : ℝ, Band g t L w → D.w₀ ≤ w → D.L₀ ≤ L →
    1 ≤ t → a ≤ L → a - t = 1 / w → 0 < δ → δ ≤ 1/4 →
    exp (height g a) * height g a ^ 20 ≤ X →
    sparseUpTo (pe D.P g) (exp a) X δ D.M →
    ∃ (b : ℝ) (d : ℕ) (Y : ℝ),
      t ≤ b ∧ b ≤ a ∧ 1 ≤ (d:ℝ) * (δ * (1 + 1 / w)) ∧
      height (trim g d) b ≤ L / 5 ∧ exp (height (trim g d) b) * L ^ 20 ≤ Y ∧
      sparseUpTo (pe D.P (trim g d)) (exp b) Y (δ * (1 + 1 / w)) D.M

variable {D : Data}
lemma floor_cost (D : Data) :
    D.T + 2*D.T*D.w₀^100 + 1 ≤ D.k*D.T/2 ∧ 8*D.T ≤ D.k*D.T/2 := by
  have ht := D.tm
  have h0 : 0 ≤ D.T := by linarith
  have h1 := mul_le_mul_of_nonneg_left D.many h0
  have h2 := mul_le_mul_of_nonneg_left D.fast h0
  constructor <;> linarith only [ht,h1,h2]

lemma floor_signal {f : ℂ → ℂ} {s : ℝ} (hf : Entire f)
    (hr : cf f D.k = D.c) (hs : D.T - 2 ≤ s) : D.k*D.T/2 ≤ height f s := by
  have hu := height_lower hf (hr.trans_ne D.cnz) s
  rw [hr] at hu
  exact D.term.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)) _).trans hu)

lemma Seed.minHeight (z : Seed D) : D.k*D.T/2 ≤ height z.f z.a :=
  floor_signal z.h z.keep (by linarith only [z.bot])

lemma Seed.control (z : Seed D) : z.δ ≤ 2 * D.δ₀ ∧ z.δ ≤ 1/4 := by
  have tp : 0 < D.T := by linarith [D.tm]
  have hl := z.minHeight
  have hh := slack_small tp (by linarith [(floor_cost D).2] : 0 < height z.f z.a) D.huge hl
  have h1 := mul_le_mul_of_nonneg_left hh D.small.le
  have h2 := mul_le_mul_of_nonneg_right D.many D.small.le
  constructor <;> linarith only [z.budget,h1,h2,D.tiny]

set_option maxRecDepth 4500 in
lemma Seed.regular (z : Seed D) :
    ∃ t L w : ℝ, Band z.f t L w ∧ D.w₀ ≤ w ∧ D.L₀ ≤ L ∧
    D.T - 2 ≤ t ∧ z.a - t = 1/w ∧ z.a ≤ L ∧ L ≤ height z.f z.a ∧ L ≤ 4*D.T*w^100 := by
  have hh : D.k*D.T/2 ≤ height z.f (z.a-1) :=
    floor_signal z.h z.keep (by linarith only [z.bot])
  have base := (height_base_le z.h).trans (z.bound.trans D.s_le)
  obtain ⟨u,v⟩ := floor_cost D
  have hn : ∃ i, cf z.f i ≠ 0 := ⟨_, z.keep.trans_ne D.cnz⟩
  have ht := D.tm
  obtain ⟨t,L,w,t0,ta,we,hw,hl,hs,hb⟩ :=
    extract z.h hn (by linarith only [z.bot,ht]) (by linarith) (by linarith)
      z.top D.wmin (by linarith only [base,u,hh])
  have he : z.a-t = 1 / w := by rw [we,one_div,inv_inv]
  have w1 : 1 ≤ w := by linarith [hb.big]
  have dist : z.a-t ≤ 1 := he.le.trans (one_div_le_one_div_of_le zero_lt_one w1 |>.trans (by simp))
  have hupper := (height_mono z.h hn ta.le)
  rw [hb.height_eq] at hupper
  have sw := mul_le_mul_of_nonneg_left (one_le_pow₀ w1 (n := 100))
    (show 0 ≤ D.T by linarith)
  refine ⟨t,L,w,hb,hw,?_,?_,he,?_,hupper,?_⟩
  · linarith only [hl,hh,v,ht,D.l_le]
  · linarith only [z.bot,dist]
  · linarith only [hl,hh,v,ht,z.top]
  · linarith only [base,hs,sw,ht]

end Iteration

end FabryGap
end

-- The least possible logarithmic size forbids endless deletion.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial SupportCircle
namespace Iteration
variable {D : Data}

lemma Seed.lower (s : Seed D) : 8 * D.T ≤ height s.f s.a :=
  (floor_cost D).2.trans s.minHeight

set_option maxRecDepth 4500 in
set_option maxHeartbeats 500000 in
lemma descend (rule : Rule D) (s : Seed D) :
    ∃ y : Seed D, height y.f y.a ≤ height s.f s.a / 5 := by
  obtain ⟨t,L,w,band,hw,hL,hmin,he,ha,hhi,hq⟩ := s.regular
  have tp : 0 < D.T := by linarith [D.tm]
  have ht : 1 ≤ t := by linarith only [D.tm,hmin]
  have wp : 0 < w := by linarith only [band.big]
  have hh : 1/w ≤ 1 := by rw [div_le_iff₀ wp]; linarith only [band.big]
  obtain ⟨b,d,Y,tb,ba,hd,hshrink,hcut,hnew⟩ :=
    rule s.f s.h s.h0 s.bound _ _ _ _ _ _ band hw hL ht ha he s.good s.control.2 s.cutoff s.count
  let δ := s.δ * (1 + 1 / w)
  have δpos : 0 < δ := mul_pos s.good (by positivity)
  have δle : δ ≤ 4 * D.δ₀ := by
    unfold δ
    linarith only [s.control.1,mul_le_mul_of_nonneg_left hh s.good.le]
  have hkd : D.k < d := by
    by_contra! hn
    have hk : (d:ℝ) * δ ≤ (D.k:ℝ) * (4 * D.δ₀) :=
      mul_le_mul (Nat.cast_le.mpr hn) δle δpos.le (by positivity)
    change 1 ≤ (d:ℝ) * δ at hd
    linarith only [hk, hd, D.tiny]
  have hk : 0 < D.k := by exact_mod_cast (show 0 < (D.k : ℝ) by linarith [D.many])
  let f' := trim s.f d
  have hf' : Entire f' := trim_hol s.h d
  have hr : cf f' D.k = D.c := (trim_keep s.h hk hkd).trans s.keep
  have floor' := floor_signal hf' hr (hmin.trans tb)
  have hpos : 0 < height f' b := by linarith only [floor',tp,(floor_cost D).2]
  have pay := gain tp wp hpos hshrink hhi hq
  have budget : δ ≤ D.δ₀ * (1 + 2000 * slack D.T (height f' b)) := by
    have addCost := mul_le_mul_of_nonneg_right s.control.1 (by positivity : 0 ≤ 1/w)
    have inherit := mul_le_mul_of_nonneg_left pay D.small.le
    unfold δ
    linarith only [addCost, inherit, s.budget]
  have time : D.T - b ≤ 1000 * slack D.T (height f' b) := by
    linarith only [s.moved, pay, he, tb]
  have travel := slack_small tp hpos D.huge floor'
  have newradius : D.T - 1 ≤ b := by linarith only [time,travel]
  have cp : exp (height f' b) * height f' b ^ 20 ≤ Y := by
    refine le_trans ?_ hcut
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le
      (show height f' b ≤ L by unfold f' at *; linarith only [hpos,hshrink]) 20) (exp_pos _).le
  exact ⟨⟨f',b,Y,δ,hf',trim_zero s.h d,(sizeOne_mask s.h _).trans s.bound,hr,ba.trans s.top,
    newradius,time,δpos,budget,cp,hnew⟩,
    hshrink.trans (by gcongr)⟩

theorem impossible (rule : Rule D) (s : Seed D) : False := by
  let B := Set.range (fun z : Seed D => height z.f z.a)
  have bound : ∀ v ∈ B, 8 * D.T ≤ v := by
    rintro _ ⟨w,rfl⟩
    exact w.lower
  have nb : B.Nonempty := ⟨_,s,rfl⟩
  have floor : BddBelow B := ⟨_,bound⟩
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := exists_lt_of_csInf_lt nb (lt_add_one (sInf B))
  obtain ⟨y,hy⟩ := descend rule x
  have yl := csInf_le floor (show height y.f y.a ∈ B from ⟨y,rfl⟩)
  change height x.f x.a < _ at hx
  linarith only [x.lower,D.tm,hy,hx,yl]
end Iteration

end FabryGap
end

-- The required theorem follows from a uniform transfer step.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial Iteration

theorem noSparse_of_transfer (r : Transfer) : NoSparseFactor := by
  intro P hP g hg hz unbounded thin
  let S := sizeOne g
  have hS : 0 ≤ S := tsum_nonneg (fun _ => norm_nonneg _)
  obtain ⟨w,hw,applyAt⟩ := r P hP S hS
  let size : ℝ := max 16 (max (8 * 2000^100) (16 * w^100))
  obtain ⟨k,hk,nonzero⟩ := unbounded ⌈size⌉₊
  have hl : size ≤ (k : ℝ) := (Nat.le_ceil size).trans (Nat.cast_le.mpr hk.le)
  have m : 16 ≤ (k : ℝ) := (le_max_left ..).trans hl
  have pos : 0 < (k:ℝ) := by linarith
  let e : ℝ := 1 / (16 * k)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨M,ready⟩ := thin e he
  obtain ⟨L₀,hL₀,compress⟩ := applyAt M
  let T := max 4 (max S (max L₀ (4 - 2*log ‖cf g k‖ / k)))
  have t4 : 4 ≤ T := le_max_left ..
  have tS : S ≤ T := (le_max_left ..).trans (le_max_right ..)
  have tL : L₀ ≤ T := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have bound : 4 - 2*log ‖cf g k‖ / k ≤ T :=
    (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have trm : (k:ℝ)*T/2 ≤ k * (T-2) + log ‖cf g k‖ := by
    have h := (le_div_iff₀ pos).mp (show 4-T ≤ 2*log ‖cf g k‖ / k by linarith only [bound])
    linarith only [h]
  let D : Data :=
    ⟨P,T,S,M,k,w,L₀,cf g k,e,(le_max_left ..).trans ((le_max_right ..).trans hl),
      (le_max_right ..).trans ((le_max_right ..).trans hl), m,hw,t4,tS,tL,nonzero,trm,he, by
        unfold e; field_simp; norm_num⟩
  have h0 : 0 < T := by linarith
  have hH : 0 < height g T := by
    have := floor_signal (D := D) hg rfl (show D.T - 2 ≤ T by change T - 2 ≤ T; linarith)
    change (k:ℝ)*T/2 ≤ _ at this
    exact (by positivity : (0:ℝ) < k*T/2).trans_le this
  have hslack := slack_pos h0 hH
  have good : e ≤ e * (1 + 2000 * slack T (height g T)) :=
    le_mul_of_one_le_right he.le (le_add_of_nonneg_right (by positivity))
  have start : T - T ≤ 1000 * slack T (height g T) := by linarith
  exact impossible (D := D) compress
    ⟨g,T,_,e,hg,hz,le_rfl,rfl,le_rfl,sub_le_self T zero_le_one,start,he,good,le_rfl,ready _ _⟩

theorem fibres_of_transfer (r : Transfer)
    {F : ℂ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n ∧ Tendsto (fun k => (n k : ℝ) / (k+1)) atTop atTop)
    {a : ℕ → ℂ} (ha : ∀ j, a j ≠ 0)
    (hs : ∀ z : ℂ, HasSum (fun j => a j * z ^ n j) (F z)) (w : ℂ) :
    {z | F z = w}.Infinite :=
  preimage_infinite (noSparse_of_transfer r) hn ha hs w

end FabryGap
end

-- Fourier row spaces. Every interval of as many consecutive powers as points is independent.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Module
abbrev Vec (I : Finset ℂ) := (↥I → ℂ)

def pureTone (I : Finset ℂ) (n : ℕ) : Vec I := fun i => i.val ^ n

def freqSpace (I : Finset ℂ) (A : Finset ℕ) : Submodule ℂ (Vec I) :=
  Submodule.span ℂ (pureTone I '' (A : Set ℕ))

def dimFreq (I : Finset ℂ) (A : Finset ℕ) := finrank ℂ (freqSpace I A)

def same (I : Finset ℂ) (d : ℕ) := ∀ x ∈ I, ∀ y ∈ I, x ^ d = y ^ d

def phases (I : Finset ℂ) := ∀ z ∈ I, ‖z‖ = 1

variable {I : Finset ℂ} {A B : Finset ℕ} {m n d : ℕ}

lemma phases.nz (hi : phases I) (x : ↥I) : x.val ≠ 0 :=
  norm_ne_zero_iff.mp ((hi _ x.prop).trans_ne one_ne_zero)

lemma phases.of_subset (hi : phases I) {J : Finset ℂ} (hj : J ⊆ I) : phases J :=
  fun _ hz => hi _ (hj hz)

lemma tone_mem (I : Finset ℂ) (hm : m ∈ A) : pureTone I m ∈ freqSpace I A :=
  Submodule.subset_span ⟨m,hm,rfl⟩

lemma dimFreq_mono (I : Finset ℂ) (h : A ⊆ B) : dimFreq I A ≤ dimFreq I B :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (show (A:Set ℕ) ⊆ B from h)))

lemma df_le (I : Finset ℂ) (A : Finset ℕ) : dimFreq I A ≤ I.card := by
  simpa [Vec,dimFreq] using (freqSpace I A).finrank_le

lemma tone_independent (I : Finset ℂ) :
    LinearIndependent ℂ (fun j : Fin I.card => pureTone I j.val) := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let p : Vec I →ₗ[ℂ] (Fin I.card → ℂ) :=
    { toFun := fun x => x ∘ e
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let x : Fin I.card → ℂ := fun i => (e i).val
  have hx : Function.Injective x := Subtype.val_injective.comp e.injective
  apply LinearIndependent.of_comp p
  convert Matrix.linearIndependent_cols_of_det_ne_zero
    (Matrix.det_vandermonde_ne_zero_iff.mpr hx) using 1
  ext j i
  simp [pureTone,p,Matrix.col,Matrix.vandermonde_apply,x]

lemma tone_shift_independent (hi : phases I) (k : ℕ) :
    LinearIndependent ℂ (fun j : Fin I.card => pureTone I (k + j.val)) := by
  let u : Vec I →ₗ[ℂ] Vec I :=
    { toFun := fun f i => (i.val ^ k)⁻¹ * f i
      map_add' := by intros; ext; simp [mul_add]
      map_smul' := by intros; ext; simp [mul_left_comm] }
  apply LinearIndependent.of_comp u
  suffices u ∘ (fun j : Fin I.card => pureTone I (k + j.val)) =
      (fun j : Fin I.card => pureTone I j.val) by
    rw [this]
    exact tone_independent I
  ext j i
  change (i.val ^ k)⁻¹ * i.val ^ (k + j.val) = _
  rw [pow_add, inv_mul_cancel_left₀ (pow_ne_zero _ (hi.nz i))]
  rfl

lemma tone_equiv (hi : phases I) (hp : same I d) (hd : 0 < d) (hx : I.Nonempty)
    (eq : m ≡ n [MOD d]) (hn : n ∈ A) : pureTone I m ∈ freqSpace I A := by
  obtain ⟨z, hz⟩ := hx
  have nz : z ≠ 0 := hi.nz ⟨z,hz⟩
  let s := z^d
  have split (r : ℕ) (i : ↥I) : (i.val : ℂ)^r = i.val^(r % d) * s^(r/d) := by
    have he : i.val ^ d = s := hp _ i.prop z hz
    rw [← he, ← pow_mul, ← pow_add, Nat.mod_add_div]
  have ident : pureTone I m = (s^(m/d) / s^(n/d)) • pureTone I n := by
    ext i
    change i.val ^ m = _ * i.val ^ n
    rw [split m,split n,show m % d = n % d from eq]
    have hsz : s ≠ 0 := pow_ne_zero _ nz
    field_simp
  rw [ident]
  exact Submodule.smul_mem _ _ (tone_mem I hn)

end FabryGap
end

-- Uncertainty from cyclic translates of short Vandermonde windows.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Module

def slots (d : ℕ) (A : Finset ℕ) : Finset (ZMod d) := A.image Nat.cast

lemma in_slots {d n : ℕ} {A : Finset ℕ} :
    (n : ZMod d) ∈ slots d A ↔ ∃ j ∈ A, n ≡ j [MOD d] := by
  simp only [slots,Finset.mem_image, Nat.cast, eq_comm (b := (n : ZMod d)), ZMod.natCast_eq_natCast_iff]

private lemma window_rank {I : Finset ℂ} {d : ℕ} [NeZero d]
    (hi : phases I) (hx : I.Nonempty) (hp : same I d) (A : Finset ℕ) (k : ZMod d) :
    (∑ j : Fin I.card, if k + j.val ∈ slots d A then (1:ℕ) else 0) ≤ dimFreq I A := by
  let W := Finset.univ.filter fun j : Fin I.card => k + j.val ∈ slots d A
  have toV (j : ↥W) : pureTone I (k.val + j.val.val) ∈ freqSpace I A := by
    have hk : ((k.val + j.val.val : ℕ) : ZMod d) ∈ slots d A := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
      exact (Finset.mem_filter.mp j.prop).2
    obtain ⟨r,hr,hm⟩ := in_slots.mp hk
    exact tone_equiv hi hp (NeZero.pos _) hx hm hr
  let family : ↥W → freqSpace I A := fun j => ⟨_,toV j⟩
  have free : LinearIndependent ℂ family :=
    LinearIndependent.of_comp (freqSpace I A).subtype
      ((tone_shift_independent hi k.val).comp Subtype.val Subtype.val_injective)
  have bound := free.fintype_card_le_finrank
  rw [Fintype.card_coe] at bound
  rw [← Finset.card_filter]
  exact bound

-- Double count residue hits over all cyclic shifts of a Vandermonde basis.
theorem uncertainty {I : Finset ℂ} {d : ℕ} (hi : phases I) (hx : I.Nonempty)
    (hp : same I d) (hd : 0 < d) (A : Finset ℕ) :
    I.card * (slots d A).card ≤ d * dimFreq I A := by
  letI : NeZero d := ⟨hd.ne'⟩
  let f : ZMod d → ℕ := fun i => if i ∈ slots d A then 1 else 0
  have hshift (j : Fin I.card) : ∑ k : ZMod d, f (k+j.val) = (slots d A).card := by
    calc
      _ = ∑ k : ZMod d, f k := Equiv.sum_comp (Equiv.addRight (j.val:ZMod d)) f
      _ = _ := by
        change (∑ k : ZMod d, if k ∈ slots d A then (1:ℕ) else 0) = _
        rw [← Finset.card_filter]
        simp
  calc
    _ = ∑ j : Fin I.card, ∑ k : ZMod d, f (k+j.val) := by simp [hshift]
    _ = ∑ k : ZMod d, ∑ j : Fin I.card, f (k+j.val) := Finset.sum_comm
    _ ≤ ∑ _k : ZMod d, dimFreq I A := Finset.sum_le_sum (fun k _ => window_rank hi hx hp A k)
    _ = _ := by simp [ZMod.card]

end FabryGap
end

-- Annihilating the complementary frequencies restricts the dimension.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Module Matrix
open scoped Classical

def samples (I : Finset ℂ) (A : Finset ℕ) : Matrix (↥A) (↥I) ℂ :=
  Matrix.of fun n z => z.val ^ n.val

lemma samples_space (I : Finset ℂ) (A : Finset ℕ) :
    Submodule.span ℂ (Set.range (samples I A).row) = freqSpace I A := by
  unfold freqSpace
  congr 1
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,x.prop,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩

theorem samples_rank (I : Finset ℂ) (A : Finset ℕ) :
    (samples I A).rank = dimFreq I A := by
  rw [rank_eq_finrank_span_row,samples_space]
  rfl

def constraints {h : ℕ} (B : Finset (ZMod h)) : Finset ℕ :=
  (Finset.range h).filter fun j => -(j : ZMod h) ∉ B

theorem constraint_count {h : ℕ} [NeZero h] (B : Finset (ZMod h)) :
    (slots h (constraints B)).card + B.card = h := by
  have eq : slots h (constraints B) = Bᶜ.image (fun v => -v) := by
    ext a
    simp only [slots,constraints,Finset.mem_image,Finset.mem_filter,Finset.mem_range,
      Finset.mem_compl]
    constructor
    · rintro ⟨j,⟨_,h⟩,rfl⟩
      exact ⟨_,h,neg_neg _⟩
    · rintro ⟨x,hx,rfl⟩
      refine ⟨(-x).val,⟨ZMod.val_lt _,?_⟩,ZMod.natCast_zmod_val _⟩
      rwa [ZMod.natCast_zmod_val,neg_neg]
  rw [eq,Finset.card_image_of_injective _ neg_injective,Finset.card_compl]
  have hc := Finset.card_le_univ B
  rw [Nat.sub_add_cancel hc,ZMod.card]

abbrev silence (I : Finset ℂ) {h : ℕ} (B : Finset (ZMod h)) :=
  (samples I (constraints B)).mulVecLin.ker

theorem silence_bound {I : Finset ℂ} {h : ℕ} [NeZero h] (hi : phases I)
    (hne : I.Nonempty) (hu : same I h) (B : Finset (ZMod h)) :
    h * finrank ℂ (silence I B) ≤ I.card * B.card := by
  have lo := uncertainty hi hne hu (NeZero.pos _) (constraints B)
  have total := (samples I (constraints B)).mulVecLin.finrank_range_add_finrank_ker
  change (samples I (constraints B)).rank + finrank ℂ (silence I B) = _ at total
  rw [samples_rank,finrank_pi,Fintype.card_coe] at total
  have hc := constraint_count B
  nlinarith only [lo, congrArg (fun x : ℕ => I.card * x) hc,
    congrArg (fun x : ℕ => h * x) total]

lemma df_positive {I : Finset ℂ} (hi : phases I) (hx : I.Nonempty)
    {A : Finset ℕ} (ha : A.Nonempty) : 0 < dimFreq I A := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨n,hn⟩ := ha
  let x : freqSpace I A := ⟨_,tone_mem I hn⟩
  have h : x ≠ 0 := by
    intro e
    have eq := congrFun (congrArg Subtype.val e) (⟨z,hz⟩ : ↥I)
    exact pow_ne_zero n (hi.nz ⟨z,hz⟩) eq
  letI : Nontrivial (freqSpace I A) := ⟨x,0,h⟩
  exact Module.finrank_pos

end FabryGap
end

-- An optimal coordinate block controls the dimension supported on each smaller set.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Module
open scoped Classical
variable {I J : Finset ℂ}

def restrict (h : J ⊆ I) : Vec I →ₗ[ℂ] Vec J where
  toFun f z := f ⟨z.val,h z.prop⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def readOn (h : J ⊆ I) (A : Finset ℕ) : (freqSpace I A) →ₗ[ℂ] Vec J :=
  (restrict h).comp (freqSpace I A).subtype

theorem read_range (h : J ⊆ I) (A : Finset ℕ) :
    LinearMap.range (readOn h A) = freqSpace J A := by
  rw [readOn, LinearMap.range_comp, Submodule.range_subtype, freqSpace, Submodule.map_span,
    Set.image_image]
  rfl

def supported (h : J ⊆ I) (A : Finset ℕ) : Submodule ℂ (Vec J) :=
  Submodule.map (readOn h A)
    (LinearMap.ker (readOn (show I \ J ⊆ I from Finset.sdiff_subset) A))

lemma supported_mem (h : J ⊆ I) {A : Finset ℕ} {v : Vec I}
    (hv : v ∈ freqSpace I A) (hz : ∀ i : ↥I, i.val ∉ J → v i = 0) :
    restrict h v ∈ supported h A := by
  refine ⟨⟨v,hv⟩,?_,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext i
  exact hz _ (Finset.mem_sdiff.mp i.prop).2

lemma dimension_difference (h : J ⊆ I) (A : Finset ℕ) :
    dimFreq (I \ J) A + finrank ℂ (supported h A) ≤ dimFreq I A := by
  let g := readOn (show I \ J ⊆ I from Finset.sdiff_subset) A
  have count := g.finrank_range_add_finrank_ker
  change finrank ℂ g.range + finrank ℂ g.ker = dimFreq I A at count
  have hR : g.range = freqSpace (I \ J) A := read_range .. 
  rw [hR] at count
  exact (Nat.add_le_add_left (Submodule.finrank_map_le (readOn h A) g.ker) _).trans_eq count

def economy (I : Finset ℂ) (A : Finset ℕ) (δ : ℝ) :=
  (dimFreq I A : ℝ) ≤ δ * I.card

lemma economy_of_subset {A B : Finset ℕ} {δ : ℝ} (h : economy I B δ) (ha : A ⊆ B) :
    economy I A δ := (Nat.cast_le.mpr (dimFreq_mono _ ha)).trans h

-- Maximize the defect at the required density.
theorem optim {A : Finset ℕ} {δ : ℝ} (hx : I.Nonempty) (hr : economy I A δ) :
    ∃ U : Finset ℂ, U ⊆ I ∧ U.Nonempty ∧ economy U A δ ∧
      ∀ S : Finset ℂ, ∀ h : S ⊆ U, (finrank ℂ (supported h A) : ℝ) ≤ δ * S.card := by
  let gain (J : Finset ℂ) := δ * J.card - dimFreq J A
  let T := I.powerset.filter Finset.Nonempty
  have hI : I ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,hx⟩
  obtain ⟨U,hU,best⟩ := Finset.exists_max_image T gain ⟨I,hI⟩
  obtain ⟨sub,hu⟩ := Finset.mem_filter.mp hU
  have hi := Finset.mem_powerset.mp sub
  have pos : 0 ≤ gain U := (sub_nonneg.mpr hr).trans (best I hI)
  refine ⟨U,hi,hu,sub_nonneg.mp pos,fun S h => ?_⟩
  have hy : gain (U \ S) ≤ gain U := by
    by_cases hne : (U \ S).Nonempty
    · exact best _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.sdiff_subset.trans hi),hne⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact le_trans (by simp [gain]) pos
  have diff := Nat.cast_le (α := ℝ) |>.mpr (dimension_difference h A)
  rw [Nat.cast_add] at diff
  dsimp [gain] at hy
  rw [Finset.card_sdiff_of_subset h,Nat.cast_sub (Finset.card_le_card h)] at hy
  linarith only [diff,hy]

end FabryGap
end

-- The least period detects every exceptional frequency with a quantitative gap.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open scoped Classical
variable {I : Finset ℂ} {n d h : ℕ}

lemma same.mod (hi : phases I) (hd : same I d) (hn : same I n) :
    same I (n % d) := by
  intro x hx y hy
  have nz := pow_ne_zero (n/d) (pow_ne_zero d (hi.nz ⟨x,hx⟩))
  apply mul_right_cancel₀ nz
  change x^(n % d) * (x^d)^(n/d) = y^(n % d) * (x^d)^(n/d)
  conv_rhs => rw [hd x hx y hy]
  rw [←pow_mul,←pow_add,Nat.mod_add_div,←pow_mul,←pow_add,Nat.mod_add_div]
  exact hn _ hx _ hy

theorem least_period (hi : phases I) (hp : same I h) (hh : 0 < h) :
    ∃ d : ℕ, 0 < d ∧ d ≤ h ∧ same I d ∧ ∀ n, same I n → d ∣ n := by
  have ex : ∃ k : ℕ, 0 < k ∧ same I k := ⟨h,hh,hp⟩
  obtain ⟨pos,eq⟩ := Nat.find_spec ex
  refine ⟨_,pos,Nat.find_min' ex ⟨hh,hp⟩,eq,fun n hn => Nat.dvd_of_mod_eq_zero ?_⟩
  by_contra ne
  exact Nat.find_min ex (Nat.mod_lt n pos) ⟨Nat.pos_of_ne_zero ne,eq.mod hi hn⟩

lemma phase_dist (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (n : ℕ) :
    ‖x^n - y^n‖ ≤ n * ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,show x^n*x-y^n*y = (x^n-y^n)*x+y^n*(x-y) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow,hy,hx,one_pow,one_mul,mul_one,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add_left ih _

lemma gap_one {u : ℂ} (hu : ‖u‖ = 1) (h₁ : u ≠ 1) (hd : 0 < d) (he : u^d = 1) :
    1 ≤ d * ‖u - 1‖ := by
  have sum := geom_sum_mul u d
  rw [he,sub_self] at sum
  have hs := (mul_eq_zero.mp sum).resolve_right (sub_ne_zero.mpr h₁)
  have eq : (∑ n ∈ Finset.range d, (u^n - 1)) = -(d:ℂ) := by
    rw [Finset.sum_sub_distrib,hs]
    simp
  have hD : (0:ℝ) < d := by exact_mod_cast hd
  apply le_of_mul_le_mul_left _ hD
  calc
    _ = ‖∑ n ∈ Finset.range d, (u^n-1)‖ := by simp [eq]
    _ ≤ ∑ n ∈ Finset.range d, ‖u^n - 1‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range d, d * ‖u - 1‖ := by
      refine Finset.sum_le_sum fun n hn => ?_
      have e := phase_dist u 1 hu norm_one n
      rw [one_pow] at e
      exact e.trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.mem_range.mp hn).le) (norm_nonneg _))
    _ = _ := by simp

lemma phase_gap {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ne : x ≠ y)
    (hd : 0 < d) (he : x^d = y^d) : 1 ≤ d * ‖x - y‖ := by
  have hn : y ≠ 0 := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  have hg := gap_one (u := x/y) (by rw [norm_div,hx,hy,div_one])
    (mt (div_eq_one_iff_eq hn).mp ne) hd (by rw [div_pow,he,div_self (pow_ne_zero _ hn)])
  rwa [div_sub_one hn,norm_div,hy,div_one] at hg

end FabryGap
end

-- A residue bound counts complete periods with no rounding loss.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

variable {I : Finset ℂ} {A B : Finset ℕ} {δ : ℝ} {d : ℕ}

theorem economy.slots_bound (hc : economy I A δ) (hi : phases I)
    (hx : I.Nonempty) (hp : same I d) (hd : 0 < d) :
    ((slots d A).card:ℝ) ≤ δ*d := by
  have co : (I.card:ℝ) * (slots d A).card ≤ (d:ℝ) * dimFreq I A := by
    exact_mod_cast uncertainty hi hx hp hd A
  have p : 0 < (I.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hx)
  apply le_of_mul_le_mul_left _ p
  exact co.trans ((mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans_eq (by ring))

lemma slots_min (ha : A.Nonempty) (hc : ((slots d A).card:ℝ) ≤ δ*d) : 1 ≤ (d:ℝ)*δ := by
  rw [mul_comm]
  have h : 1 ≤ (slots d A).card := Finset.card_pos.mpr (ha.image _)
  exact le_trans (by exact_mod_cast h) hc

lemma cover_count (hd : 0 < d) (k : ℕ)
    (hb : ∀ n ∈ B, (n : ZMod d) ∈ slots d A) :
    ((Finset.range (k*d)).filter (· ∈ B)).card ≤ k * (slots d A).card := by
  let f (n : ℕ) := (n / d, (n : ZMod d))
  conv_rhs => rw [←Finset.card_range k,←Finset.card_product]
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    obtain ⟨hk,hi⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      ((Nat.div_lt_iff_lt_mul hd).mpr (Finset.mem_range.mp hk)),hb i hi⟩
  · intro i _ j _ e
    obtain ⟨h1,h2⟩ := Prod.mk.inj e
    have h3 : i % d = j % d := (ZMod.natCast_eq_natCast_iff i j d).mp h2
    exact (Nat.mod_add_div i d).symm.trans (by rw [h1,h3,Nat.mod_add_div])

theorem cover_extend (hd : 0 < d)
    (hb : ∀ n ∈ B, (n : ZMod d) ∈ slots d A)
    (hc : ((slots d A).card:ℝ) ≤ δ*d)
    {y : ℕ} (hy : d ≤ y) :
    ∃ k : ℕ, y ≤ 2*k ∧ k ≤ y ∧
      (((Finset.range k).filter (· ∈ B)).card:ℝ) ≤ δ*(k:ℝ) := by
  have h : 1 ≤ y / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa)
  have hh := Nat.mul_le_mul_right d h
  rw [one_mul] at hh
  have hw := Nat.mod_add_div y d
  rw [mul_comm d] at hw
  refine ⟨y/d*d,by have := Nat.mod_lt y hd; omega,Nat.div_mul_le_self y d,?_⟩
  refine (Nat.cast_le.mpr (cover_count hd _ hb)).trans ?_
  push_cast
  exact (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans_eq (by ring)

end FabryGap
end

-- The compensating exponential changes no coefficient before the first period.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Polynomial
variable {g : ℂ → ℂ} {d n : ℕ}

def correction (g : ℂ → ℂ) (d : ℕ) (z : ℂ) := Complex.exp (trim g d z - g z)

lemma correct_entire (hg : Entire g) (d : ℕ) : Entire (correction g d) :=
  ((trim_hol hg d).sub hg).cexp

theorem correct_zero (hg : Entire g) (h₀ : g 0 = 0) (d : ℕ) :
    cf (correction g d) 0 = 1 := by simp [correction,trim_zero hg,h₀]

lemma correct_support (hg : Entire g) (hd : 0 < d) (hn : ¬ d ∣ n) :
    cf (correction g d) n = 0 := by
  let u := Complex.exp (2 * Real.pi * Complex.I / d)
  have hp : IsPrimitiveRoot u d := Complex.isPrimitiveRoot_exp d hd.ne'
  have invariant : (fun z => correction g d (u*z)) = correction g d := by
    let p := fun j => d ∣ j
    have hw := power_mask hg p
    have eq : (fun z => mask g p (u*z)) = mask g p := by
      funext z
      refine ((hw.rescale u) z).unique ((hw z).congr_fun ?_)
      intro j
      by_cases hj : d ∣ j
      · simp only [(hp.pow_eq_one_iff_dvd j).mpr hj,mul_one]
      · simp [p,hj]
    funext z
    have r := trim_rest hg d
    have ht := congrFun eq z
    change mask g p (u*z) = _ at ht
    unfold correction
    rw [congrFun r (u*z),congrFun r z,ht]
  have ha := (expand (correct_entire hg d)).rescale u
  rw [invariant] at ha
  have eq := congrFun ha.coeffs n
  change cf (correction g d) n = cf (correction g d) n * u^n at eq
  by_contra hnz
  exact hn ((hp.pow_eq_one_iff_dvd n).mp (mul_left_cancel₀ hnz
    (eq.symm.trans (mul_one _).symm)))

theorem corrected (P : ℂ[X]) (hg : Entire g) (d n : ℕ) :
    cf (pe P (trim g d)) n = ∑ i ∈ Finset.range (n+1),
      cf (pe P g) i * cf (correction g d) (n-i) := by
  have h := (expand (entire_pe P hg)).product (expand (correct_entire hg d))
  have he : (fun z => pe P g z * correction g d z) = pe P (trim g d) := by
    funext z
    rw [pe,correction,mul_assoc,←Complex.exp_add,add_sub_cancel,pe]
  rw [he] at h
  exact congrFun h.coeffs n

lemma corrected_low (P : ℂ[X]) (hg : Entire g) (h₀ : g 0 = 0) (hn : n < d) :
    cf (pe P (trim g d)) n = cf (pe P g) n := by
  rw [corrected P hg,Finset.sum_range_succ]
  have hs : (∑ i ∈ Finset.range n, cf (pe P g) i * cf (correction g d) (n-i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [correct_support hg (by omega) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)),mul_zero]
  rw [hs,zero_add,Nat.sub_self,correct_zero hg h₀,mul_one]

end FabryGap
end

-- Logarithmic radial displacement gives a geometric majorant for the tail.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
variable {g : ℂ → ℂ} {r s t H u : ℝ}

lemma mass_nn (g : ℂ → ℂ) (hr : 0 ≤ r) (n : ℕ) : 0 ≤ mass g r n :=
  mul_nonneg (norm_nonneg _) (pow_nonneg hr _)

lemma by_mass (hg : Entire g) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖g z‖ ≤ ∑' n, mass g r n := by
  have h := expand hg z
  rw [← h.tsum_eq]
  refine (norm_tsum_le_tsum_norm h.summable.norm).trans (Summable.tsum_le_tsum
    (fun n => ?_) h.summable.norm (mass_summable hg ((norm_nonneg _).trans hz)))
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (norm_nonneg _)

lemma peak_by_mass (hg : Entire g) (hr : 0 ≤ r) : peak g r ≤ ∑' n, mass g r n :=
  peak_le hg hr fun _ hz => by_mass hg hz.le

lemma geo_cost (hu : 0 < u) : (1-exp (-u))⁻¹ ≤ 1 + 1/u := by
  have h : exp (-u) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hu)
  rw [inv_eq_one_div,div_le_iff₀ (sub_pos.mpr h),exp_neg]
  have he := add_one_le_exp u
  field_simp
  linarith

lemma exp_tail {v : ℕ → ℝ} (hs : Summable v) (hu : 0 < u) (k : ℕ)
    (hv : ∀ n : ℕ, v n ≤ exp (H - n*u)) :
    (∑' n, v (n+k)) ≤ exp (H-k*u) * (1+1/u) := by
  have hg := hasSum_geometric_of_lt_one (exp_pos (-u)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos hu))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (geo_cost hu) (exp_pos (H-k*u)).le)
  rw [← hg.tsum_eq,← tsum_mul_left]
  refine Summable.tsum_le_tsum ?_ ((summable_nat_add_iff k).mpr hs) (hg.summable.mul_left _)
  intro n
  refine (hv _).trans_eq ?_
  rw [←exp_nat_mul,←exp_add,Nat.cast_add]
  ring_nf

lemma cauchy_tail (hg : Entire g) (hu : 0 < u) (hh : height g (s+u) ≤ H) (k : ℕ) :
    (∑' n, mass g (exp s) (n+k)) ≤ exp (H-k*u) * (1+1/u) := by
  apply exp_tail (mass_summable hg (exp_pos _).le) hu
  intro n
  refine (mass_bound hg s (s+u) n).trans (exp_le_exp.mpr ?_)
  linarith only [hh]

lemma mask_peak (hg : Entire g) (p : ℕ → Prop) (hr : 0 ≤ r) :
    peak (mask g p) r ≤ ∑' n, mass g r n := by
  have hm := power_mask hg p
  apply (peak_by_mass hm.hol hr).trans
  refine Summable.tsum_le_tsum ?_ (mass_summable hm.hol hr) (mass_summable hg hr)
  intro n
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
  rw [hm.coeffs]
  by_cases hn : p n <;> simp [hn]

end FabryGap
end

-- A contracted circle controls the Taylor coefficients of the correction.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
variable {g : ℂ → ℂ} {s H : ℝ}

lemma mass_contract (hg : Entire g) (hz : g 0 = 0) (hH : 2 ≤ H)
    (hh : height g s ≤ H) :
    (∑' i, mass g (exp (s - 2*H)) i) ≤ 1 := by
  have hp := mass_summable hg (exp_pos (s-2*H)).le
  have he := cauchy_tail hg (show 0 < 2*H by linarith)
    (s := s - 2*H) (H := H) (by simpa using hh) 1
  rw [← hp.sum_add_tsum_nat_add 1,Finset.sum_range_one]
  rw [show mass g (exp (s - 2*H)) 0 = 0 by simp [mass,hz],zero_add]
  refine he.trans ?_
  rw [Nat.cast_one,show H-1*(2*H) = -H by ring,exp_neg,inv_mul_le_iff₀ (exp_pos H),mul_one]
  refine le_trans ?_ (add_one_le_exp H)
  have hu : 1/(2*H) ≤ 1 := by rw [div_le_iff₀ (by linarith : 0 < 2*H)]; linarith
  linarith

theorem correct_bound (hg : Entire g) (hz : g 0 = 0) (hH : 2 ≤ H)
    (hh : height g s ≤ H) (d n : ℕ) :
    mass (correction g d) (exp s) n ≤ exp (1 + n*(2*H)) := by
  let t := s - 2*H
  have he : peak (correction g d) (exp t) ≤ exp 1 := by
    refine peak_le (correct_entire hg d) (exp_pos _).le fun z ht => ?_
    rw [correction,congrFun (trim_rest hg d) z]
    refine (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr ?_)
    rw [norm_neg]
    exact (peak_sphere (power_mask hg _).hol ht).trans
      ((mask_peak hg _ (exp_pos _).le).trans (mass_contract hg hz hH hh))
  have hp : 0 < peak (correction g d) (exp t) := peak_pos (correct_entire hg d)
    ⟨0,(correct_zero hg hz d).trans_ne one_ne_zero⟩ (exp_pos t)
  have hh' : height (correction g d) t ≤ 1 := (Real.log_le_iff_le_exp hp).mpr he
  refine (mass_bound (correct_entire hg d) s t n).trans (exp_le_exp.mpr ?_)
  rw [show s-t = 2*H by unfold t; ring]
  exact add_le_add_left hh' _

end FabryGap
end

-- Propagate the significant residues across a convolution at a lower threshold.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial
variable {g F U V : ℂ → ℂ} {s r X Y H : ℝ} {d n : ℕ}

lemma bound_mul_mass (hr : 0 ≤ r)
    (he : cf F n = ∑ i ∈ Finset.range (n+1), cf U i * cf V (n-i)) {C : ℝ}
    (hb : ∀ i ≤ n, mass U r i * mass V r (n-i) ≤ C) :
    mass F r n ≤ (n+1:ℝ) * C := by
  rw [mass,he]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr n)).trans ?_
  rw [Finset.sum_mul]
  have hc : (n+1:ℝ)*C = ∑ _ ∈ Finset.range (n+1), C := by simp
  rw [hc]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine le_trans (le_of_eq ?_) (hb _ hi')
  rw [norm_mul,mass,mass,mul_mul_mul_comm ‖cf U i‖ (r^i),←pow_add,Nat.add_sub_of_le hi']

lemma corrected_slots (P : ℂ[X]) (hg : Entire g) (hz : g 0 = 0) (hH : 2 ≤ H)
    (hh : height g s ≤ H) (hd : 0 < d) (hY : 0 ≤ Y) (hx : Y ≤ X)
    (hm : 1 + (2+2*H)*Y < X) (hn : n ∈ marked (pe P (trim g d)) (exp s) Y) :
    (n : ZMod d) ∈ slots d (marked (pe P g) (exp s) X) := by
  obtain ⟨hy,hmass⟩ := (mem_marked hY).mp hn
  by_contra h
  have hb : mass (pe P (trim g d)) (exp s) n ≤ (n+1:ℝ) * (exp (-X)*exp (1 + Y*(2*H))) := by
    apply bound_mul_mass (exp_pos _).le (corrected P hg d n)
    intro i hi
    by_cases hdv : d ∣ n-i
    · have hi' : i ∉ marked (pe P g) (exp s) X :=
        fun hh => h (in_slots.mpr ⟨i,hh,((Nat.modEq_iff_dvd' hi).mpr hdv).symm⟩)
      have hIX := (Nat.cast_le (α := ℝ) |>.mpr hi).trans (hy.trans hx)
      have hi'' := lt_of_not_ge fun e => hi' ((mem_marked (hY.trans hx)).mpr ⟨hIX,e⟩)
      have hien : ((n-i:ℕ):ℝ) ≤ Y := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hy
      exact mul_le_mul hi''.le ((correct_bound hg hz hH hh d _).trans
        (exp_le_exp.mpr (by nlinarith))) (mass_nn _ (exp_pos _).le _) (exp_pos _).le
    · rw [mass,mass,correct_support hg hd hdv,norm_zero,zero_mul,mul_zero]
      positivity
  apply not_lt_of_ge (hmass.trans hb)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    ((add_one_le_exp n).trans (exp_le_exp.mpr hy)) (by positivity)) ?_
  rw [←exp_add,←exp_add,exp_lt_exp]
  linarith only [hm]

end FabryGap
end

-- Preserve the old coefficients in short windows and count full periods in long ones.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial
variable {g : ℂ → ℂ} {s a B X Y H δ ε : ℝ} {d M : ℕ}

theorem sparse_next {P : ℂ[X]} (hg : Entire g) (hz : g 0 = 0) (hH : 2 ≤ H)
    (hh : height g s ≤ H) (hd : 0 < d) (hY : 0 ≤ Y) (hx : Y ≤ X)
    (hm : 1 + (2+2*H)*Y < X)
    (hc : ((slots d (marked (pe P g) (exp s) X)).card:ℝ) ≤ ε*d)
    (hsa : s ≤ a) (hB : Y ≤ B) (hδε : δ ≤ ε)
    (hs : sparseUpTo (pe P g) (exp a) B δ M) :
    sparseUpTo (pe P (trim g d)) (exp s) Y ε M := by
  intro y hy h
  rcases le_or_gt d y with hy' | hy'
  · exact cover_extend hd (fun _ hn => corrected_slots P hg hz hH hh hd hY hx hm hn) hc hy'
  obtain ⟨k,hlo,hi,hs'⟩ := hs y hy (h.trans hB)
  refine ⟨k,hlo,hi,?_⟩
  refine le_trans ?_ (hs'.trans (mul_le_mul_of_nonneg_right hδε (Nat.cast_nonneg _)))
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hk,hmark⟩ := Finset.mem_filter.mp hn
  obtain ⟨hn',hme⟩ := (mem_marked hY).mp hmark
  refine Finset.mem_filter.mpr ⟨hk,(mem_marked (hY.trans hB)).mpr
    ⟨hn'.trans hB,(exp_le_exp.mpr (neg_le_neg hB)).trans (hme.trans ?_)⟩⟩
  rw [mass,corrected_low P hg hz ((Finset.mem_range.mp hk).trans_le hi |>.trans hy')]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le
    (exp_le_exp.mpr hsa) _) (norm_nonneg _)

lemma first_cf (P : ℂ[X]) (hg : Entire g) (hz : g 0 = 0) :
    cf (pe P g) P.natTrailingDegree = P.trailingCoeff := by
  have he := congrFun ((poly_expansion P).product (expand hg.cexp)).coeffs P.natTrailingDegree
  refine he.trans ?_
  rw [Finset.sum_eq_single_of_mem P.natTrailingDegree (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · simp [hz,trailingCoeff]
  intro i hi ne
  rw [coeff_eq_zero_of_lt_natTrailingDegree
    (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) ne),zero_mul]

lemma first_visible {P : ℂ[X]} (hp : P ≠ 0) (hg : Entire g) (hz : g 0 = 0)
    (hs : 0 ≤ s) (h1 : (P.natDegree:ℝ) ≤ X) (h2 : -log ‖P.trailingCoeff‖ ≤ X) :
    (marked (pe P g) (exp s) X).Nonempty := by
  have hx := (Nat.cast_nonneg _).trans h1
  refine ⟨P.natTrailingDegree,(mem_marked hx).mpr
    ⟨(Nat.cast_le.mpr P.natTrailingDegree_le_natDegree).trans h1,?_⟩⟩
  rw [mass,first_cf P hg hz]
  have ht := norm_pos_iff.mpr (trailingCoeff_ne_zero.mpr hp)
  refine ((exp_le_exp.mpr (show -X ≤ log ‖P.trailingCoeff‖ by linarith only [h2])).trans_eq
    (exp_log ht)).trans ?_
  exact le_mul_of_one_le_right ht.le (one_le_pow₀ (one_le_exp_iff.mpr hs))

end FabryGap
end

-- Closeness of rotations bounds all coefficients that see a nontrivial phase.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

def diff (g : ℂ → ℂ) (x y : ℂ) (z : ℂ) := g (x*z) - g (y*z)

def closeOrbit (g : ℂ → ℂ) (I : Finset ℂ) (r E : ℝ) :=
  ∀ x ∈ I, ∀ y ∈ I, peak (diff g x y) r ≤ E

variable {I : Finset ℂ} {g : ℂ → ℂ} {r E : ℝ} {d n : ℕ}

lemma diff_power (hg : Entire g) (x y : ℂ) :
    power (diff g x y) (fun i => cf g i * x^i - cf g i * y^i) :=
  ((expand hg).rescale x).minus ((expand hg).rescale y)

lemma diff_hol (hg : Entire g) (x y : ℂ) : Entire (diff g x y) := (diff_power hg x y).hol

lemma diff_mass (hg : Entire g) (x y : ℂ) (r : ℝ) (n : ℕ) :
    mass (diff g x y) r n = ‖x^n-y^n‖ * mass g r n := by
  simp only [mass,(diff_power hg x y).coeffs,←mul_sub,norm_mul]
  ring

lemma closeOrbit.coeff (he : closeOrbit g I r E) (hg : Entire g) (hr : 0 < r)
    (hi : phases I) (hd : 0 < d) (hp : same I d) (hn : ¬ same I n) :
    mass g r n ≤ d*E := by
  unfold same at hn
  push Not at hn
  obtain ⟨x,hx,y,hy,hne⟩ := hn
  have gap := phase_gap (x := x^n) (y := y^n) (by simp [norm_pow,hi _ hx])
    (by simp [norm_pow,hi _ hy]) hne hd
    (by rw [←pow_mul,←pow_mul,mul_comm n,pow_mul,pow_mul,hp x hx y hy])
  have hmass := (cauchy_mass (diff_hol hg x y) hr n).trans (he x hx y hy)
  rw [diff_mass hg] at hmass
  calc
    _ ≤ (d * ‖x^n-y^n‖) * mass g r n := le_mul_of_one_le_left (mass_nn _ hr.le _) gap
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _)

lemma peak_truncate (hg : Entire g) (hr : 0 ≤ r) {k : ℕ} {C B : ℝ}
    (tail : (∑' n, mass g r (n+k)) ≤ B) (head : ∀ n < k, mass g r n ≤ C) :
    peak g r ≤ k*C+B := by
  refine (peak_by_mass hg hr).trans ?_
  rw [←(mass_summable hg hr).sum_add_tsum_nat_add k]
  apply add_le_add _ tail
  simpa using Finset.sum_le_card_nsmul (Finset.range k) (mass g r) C
    (fun _ h => head _ (Finset.mem_range.mp h))

lemma trim_mass (hg : Entire g) (hr : 0 ≤ r) (d n : ℕ) :
    mass (trim g d) r n ≤ mass g r n := by
  unfold mass
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
  rw [trim_coeff hg]
  split <;> simp

end FabryGap
end

-- First bound the period with the coarse gap, then use the period itself.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

variable {I : Finset ℂ} {g : ℂ → ℂ} {r E : ℝ} {h k : ℕ}

theorem closeOrbit.reduce (he : closeOrbit g I r E) (hg : Entire g) (hz : g 0 = 0)
    (hr : 0 < r) (hE : 0 ≤ E) (hi : phases I) (hh : 0 < h) (hp : same I h)
    (tail : (∑' n, mass g r (n+k)) ≤ 1) (big : k*(h*E)+1 < peak g r) :
    ∃ d, 0 < d ∧ same I d ∧ peak (trim g d) r ≤ k*(k*E)+1 := by
  obtain ⟨d,hd,hdh,hp',minimal⟩ := least_period hi hp hh
  have hdk : d ≤ k := by
    by_contra! hlarge
    apply big.not_ge
    apply peak_truncate hg hr.le tail
    intro n hn
    by_cases h₀ : n = 0
    · simpa [mass,h₀,hz] using mul_nonneg (Nat.cast_nonneg (α := ℝ) h) hE
    apply he.coeff hg hr hi hh hp
    exact fun hw => (not_le.mpr (hn.trans hlarge)) (Nat.le_of_dvd (Nat.pos_of_ne_zero h₀) (minimal _ hw))
  refine ⟨d,hd,hp',peak_truncate (trim_hol hg d) hr.le (k := k) ?_ ?_⟩
  · refine le_trans ?_ tail
    exact Summable.tsum_le_tsum (fun n => trim_mass hg hr.le d (n+k))
      ((summable_nat_add_iff _).mpr (mass_summable (trim_hol hg d) hr.le))
      ((summable_nat_add_iff _).mpr (mass_summable hg hr.le))
  · intro n _
    by_cases hv : d ∣ n
    · simp only [mass,trim_coeff hg,if_neg (not_not.mpr hv),norm_zero,zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) hE
    exact (trim_mass hg hr.le d n).trans ((he.coeff hg hr hi hd hp'
      (fun hn => hv (minimal _ hn))).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdk) hE))

end FabryGap
end

-- Use exponents as common coordinates for the scale estimates.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
variable {L a b c x y : ℝ}

structure Grand (L : ℝ) : Prop where
  large : 1000000 ≤ L
  logs : 1000000 ≤ log L
  square : 10^26 * (log L)^2 ≤ L

lemma grand_eventual : ∀ᶠ L : ℝ in atTop, Grand L := by
  filter_upwards [eventually_ge_atTop (1000000:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1000000),
    (isLittleO_pow_log_id_atTop (n := 2)).bound (by norm_num : (0:ℝ) < 1/10^26)]
    with L h l sq
  refine ⟨h,l,?_⟩
  simp only [id,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ L by linarith),
    abs_of_nonneg (sq_nonneg (log L))] at sq
  linarith only [sq]

lemma Grand.pos (hl : Grand L) : 0 < L := by linarith only [hl.large]
lemma Grand.lp (hl : Grand L) : 0 < log L := by linarith only [hl.logs]
lemma Grand.one (hl : Grand L) : 1 ≤ L := by linarith only [hl.large]
lemma Grand.logroom (hl : Grand L) : 10^26 * log L ≤ L := by
  have hs := hl.square
  nlinarith only [hs,hl.logs]

lemma Grand.lpow (hl : Grand L) (n : ℕ) : L^n = exp ((n:ℝ)*log L) := by
  rw [exp_nat_mul,exp_log hl.pos]

lemma exp_reduce (hx : x ≤ exp a) (hy : y ≤ exp a)
    (h : a + 1 ≤ b) : x + y ≤ exp b := by
  calc
    _ ≤ exp a * (1+1) := by linarith only [hx,hy]
    _ ≤ exp a * exp 1 := mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
    _ ≤ exp b := by rw [←exp_add]; exact exp_le_exp.mpr h

lemma exp_sum (hx : x ≤ exp a) (hy : y ≤ exp b)
    (ha : a + 1 ≤ c) (hb : b + 1 ≤ c) : x + y ≤ exp c :=
  exp_reduce (hx.trans (exp_le_exp.mpr (show a ≤ c-1 by linarith only [ha])))
    (hy.trans (exp_le_exp.mpr (show b ≤ c-1 by linarith only [hb]))) (by linarith)

lemma exp_sum_one (hx : x ≤ exp a) (ha : a + 1 ≤ b) (hb : 1 ≤ b) :
    x + 1 ≤ exp b :=
  exp_sum hx (le_of_eq exp_zero.symm) ha (by linarith only [hb])

lemma exp_factor (hx : |x| ≤ exp a) (h : a + 1 ≤ b) : 2*x ≤ exp b := by
  rw [two_mul]
  exact exp_reduce ((le_abs_self _).trans hx) ((le_abs_self _).trans hx) h

lemma exp_chop (ha : a + 1 ≤ b) : exp a + exp a ≤ exp b :=
  exp_reduce le_rfl le_rfl ha

lemma exp_lift (h : 0 ≤ a) (hle : a ≤ b) : a ≤ exp b :=
  le_trans (by linarith only [hle]) (add_one_le_exp _)

lemma exp_big (h : a+1 ≤ b) : a < exp b :=
  lt_of_lt_of_le (by linarith only [h]) (add_one_le_exp _)

end FabryGap
end

-- A polynomial number of terms already tracks the peak up to absolute error one.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
variable {L x y a b v s H : ℝ} {g : ℂ → ℂ}

lemma exp_mul_le (hx : x ≤ exp a) (hy : y ≤ exp b) (hy0 : 0 ≤ y) :
    x*y ≤ exp (a+b) := by
  rw [exp_add]
  exact mul_le_mul hx hy hy0 (exp_pos _).le

lemma exp_mul_to (hx : x ≤ exp a) (hy : y ≤ exp b) (hy0 : 0 ≤ y)
    (he : a+b ≤ v) : x*y ≤ exp v := (exp_mul_le hx hy hy0).trans (exp_le_exp.mpr he)

lemma ceil_exp (ha : 0 ≤ a) : (⌈exp a⌉₊:ℝ) ≤ exp (a+1) :=
  (Nat.ceil_lt_add_one (exp_pos a).le).le.trans
    (exp_sum_one le_rfl le_rfl (by linarith))

lemma cauchy_tail_exp (hg : Entire g) (hv : 0 ≤ v)
    (hh : height g (s+exp (-v)) ≤ H) (k : ℕ) :
    (∑' n, mass g (exp s) (n+k)) ≤ exp (H - k*exp (-v) + (v+1)) := by
  refine (cauchy_tail hg (exp_pos _) hh k).trans ?_
  apply exp_mul_le le_rfl _ (by positivity)
  rw [one_div,exp_neg,inv_inv,add_comm]
  exact exp_sum_one le_rfl le_rfl (by linarith only [hv])

lemma small_tail (hl : Grand L) (hg : Entire g) (hh : height g (s+exp (-(3*log L))) ≤ 2*L) :
    ∃ k : ℕ, (k:ℝ) ≤ exp (7*log L) ∧ (∑' n, mass g (exp s) (n+k)) ≤ 1 := by
  let k := ⌈exp (6*log L)⌉₊
  have hlog := hl.logs
  refine ⟨k,(ceil_exp (by linarith : 0 ≤ 6*log L)).trans (exp_le_exp.mpr (by linarith)),?_⟩
  refine (cauchy_tail_exp hg (by linarith : 0 ≤ 3*log L) hh k).trans (exp_le_one_iff.mpr ?_)
  have lo : L^3 ≤ k*exp (-(3*log L)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (exp_pos _).le)
    rw [hl.lpow 3,←exp_add]
    norm_num
    linarith
  have co : L^2 ≤ L^3 := pow_le_pow_right₀ hl.one (by decide)
  nlinarith only [lo,co,hl.large,hl.logroom]

end FabryGap
end

-- At a terminal orbit the new height leaves room for the next counting threshold.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
variable {g : ℂ → ℂ} {I : Finset ℂ} {h : ℕ} {L s x : ℝ}

lemma height_of_peak (hg : Entire g) (hs : peak g (exp s) ≤ exp x)
    (hx : 0 ≤ x) : height g s ≤ x := by
  unfold height
  have nn := (norm_nonneg _).trans (peak_disc hg (exp_pos s)
    (show ‖(0:ℂ)‖ ≤ exp s by simpa using (exp_pos s).le))
  rcases nn.eq_or_lt with h | h
  · rwa [←h,log_zero]
  exact (log_le_iff_le_exp h).mpr hs

lemma peak_of_height (hg : Entire g) (hs : x ≤ height g s) (hx : 0 < x) :
    exp x ≤ peak g (exp s) := by
  have hp : 0 ≤ peak g (exp s) := (mass_nn g (exp_pos s).le 0).trans (cauchy_mass hg (exp_pos s) 0)
  rcases hp.eq_or_lt with h|h
  · rw [height,←h,log_zero] at hs
    exact False.elim (hx.not_ge hs)
  exact (exp_le_exp.mpr hs).trans_eq (exp_log h)

theorem terminal_height (hg : Entire g) (hz : g 0 = 0) (hl : Grand L)
    (ho : height g (s+exp (-(3*log L))) ≤ 2*L) (ht : L ≤ height g s)
    (hlx : L/10 ≤ x) (hxu : x ≤ L/8) (hi : phases I)
    (hh : 0 < h) (hp : same I h) (hh' : (h:ℝ) ≤ exp (L/1000))
    (he : closeOrbit g I (exp s) (exp (x - 100*log L))) :
    ∃ d, 0 < d ∧ same I d ∧ height (trim g d) s ≤ x - 30*log L := by
  obtain ⟨k,hk,tail⟩ := small_tail hl hg ho
  have big : k*(h*exp (x - 100*log L))+1 < peak g (exp s) := by
    refine lt_of_lt_of_le ?_ (peak_of_height hg ht hl.pos)
    refine lt_of_le_of_lt (b := exp (L/2)) ?_ (exp_lt_exp.mpr (by linarith only [hl.large]))
    exact exp_sum_one (exp_mul_le hk (exp_mul_le hh' le_rfl (exp_pos _).le) (by positivity))
      (by linarith only [hl.logs,hxu,hl.large]) (by linarith only [hl.large])
  obtain ⟨d,hd,hd',e⟩ := he.reduce hg hz (exp_pos _) (exp_pos _).le hi hh hp tail big
  have hc : 1 ≤ x-30*log L := by linarith only [hlx,hl.logroom,hl.large]
  refine ⟨d,hd,hd',height_of_peak (trim_hol hg _) (e.trans ?_) (by linarith only [hc])⟩
  exact exp_sum_one (exp_mul_le hk (exp_mul_le hk le_rfl (exp_pos _).le) (by positivity))
    (by linarith only [hl.logs]) hc

end FabryGap
end

-- Fixed circle data for the rank argument.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial

structure Frame (P : ℂ[X]) (g : ℂ → ℂ) (s L : ℝ) : Prop where
  large : Grand L
  hol : Entire g
  vanish : g 0 = 0
  small : 2*sizeOne g ≤ exp (L/100)
  spos : 0 ≤ s
  top : s ≤ L
  high : L ≤ height g s
  outer : height g (s+exp (-(3*log L))) ≤ 2*L
  pol : ∀ z : ℂ, ‖z‖ ≤ exp (2*L) → ‖P.eval z‖ ≤ exp (L^3)
  nonzero : P ≠ 0
  degree : (P.natDegree:ℝ) ≤ L
  lowest : -log ‖P.trailingCoeff‖ ≤ L

def tagged (P : ℂ[X]) (g : ℂ → ℂ) (s x : ℝ) := marked (pe P g) (exp s) (exp x)

structure Orbit (I : Finset ℂ) (h : ℕ) (L : ℝ) : Prop where
  inhabit : I.Nonempty
  units : phases I
  pos : 0 < h
  bound : (h:ℝ) ≤ exp (L/1000)
  roots : ∀ x ∈ I, x^h = 1
  size : (I.card:ℝ) ≤ L^3

variable {I J : Finset ℂ} {h : ℕ} {P : ℂ[X]} {g : ℂ → ℂ} {s L x : ℝ}

lemma Orbit.common (o : Orbit I h L) : same I h :=
  fun x hx y hy => (o.roots x hx).trans (o.roots y hy).symm

lemma Orbit.sub (o : Orbit I h L) (hji : J ⊆ I) (hj : J.Nonempty) : Orbit J h L :=
  ⟨hj,o.units.of_subset hji,o.pos,o.bound,fun _ hz => o.roots _ (hji hz),
    (Nat.cast_le.mpr (Finset.card_le_card hji)).trans o.size⟩

lemma Frame.up (f : Frame P g s L) {z : ℂ}
    (hz : ‖z‖ ≤ exp (s + exp (-(3*log L)))) : ‖g z‖ ≤ exp (2*L) :=
  (envelope f.hol hz).trans (exp_le_exp.mpr f.outer)

lemma Frame.below (f : Frame P g s L) {r : ℝ} (hr : r ≤ s + exp (-(3*log L))) :
    height g r ≤ 2*L :=
  height_of_peak f.hol (peak_le f.hol (exp_pos _).le
    fun _ hz => f.up (hz.le.trans (exp_le_exp.mpr hr))) (by linarith only [f.large.large])

lemma Frame.tag (f : Frame P g s L) (hx : L/10 ≤ x) : (tagged P g s x).Nonempty := by
  have h : L ≤ exp x := (exp_log f.large.pos).symm.le.trans
    (exp_le_exp.mpr (by linarith only [hx,f.large.logroom,f.large.large]))
  exact first_visible f.nonzero f.hol f.vanish f.spos (f.degree.trans h) (f.lowest.trans h)

lemma cutoff_cost (hl : Grand L) (hx : L/10 ≤ x) :
    1 + (2+2*(2*L))*exp (x-4*log L) < exp x := by
  have hc : 2+2*(2*L) ≤ exp (2*log L) := by
    rw [show (2:ℝ) = (↑(2:ℕ)) by norm_num,←hl.lpow 2]
    push_cast
    nlinarith only [hl.large]
  rw [add_comm]
  exact lt_of_le_of_lt (exp_sum_one (exp_mul_le hc le_rfl (exp_pos _).le)
    (show 2*log L+(x-4*log L)+1 ≤ x-1 by linarith only [hl.logs])
    (by linarith only [hx,hl.large])) (exp_lt_exp.mpr (by linarith))

end FabryGap
end

-- The terminal orbit supplies all outputs of one descent.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial
variable {I : Finset ℂ} {h M : ℕ} {P : ℂ[X]} {g : ℂ → ℂ} {s L x t a B δ ε : ℝ}

def Reduced (P : ℂ[X]) (g : ℂ → ℂ) (s L ε : ℝ) (M : ℕ) : Prop :=
  ∃ (d : ℕ) (Y : ℝ), 1 ≤ d*ε ∧ height (trim g d) s ≤ L/5 ∧
    exp (height (trim g d) s) * L^20 ≤ Y ∧ sparseUpTo (pe P (trim g d)) (exp s) Y ε M

theorem terminal_case (f : Frame P g s L) (o : Orbit I h L)
    (hsa : s ≤ a) (hB : exp L ≤ B) (hδε : δ ≤ ε)
    (hs : sparseUpTo (pe P g) (exp a) B δ M)
    (hx : L/10 ≤ x) (hy : x ≤ L/8)
    (hr : economy I (tagged P g s x) ε)
    (he : closeOrbit g I (exp s) (exp (x - 100*log L))) :
    Reduced P g s L ε M := by
  have hl := f.large
  obtain ⟨d,hd,hp,hcut⟩ := terminal_height f.hol f.vanish hl f.outer f.high hx hy
    o.units o.pos o.common o.bound he
  have hsl := hr.slots_bound o.units o.inhabit hp hd
  have hu : exp (x-4*log L) ≤ exp x := exp_le_exp.mpr (by linarith only [hl.logs])
  refine ⟨d,exp (x-4*log L),slots_min (f.tag hx) hsl,?_,?_,?_⟩
  · linarith only [hcut,hy,hl.large,hl.logs]
  · rw [hl.lpow 20,←exp_add,exp_le_exp]
    push_cast
    linarith only [hcut,hl.logs]
  · have hg := f.below (r := s) (le_add_of_nonneg_right (exp_pos _).le)
    exact sparse_next f.hol f.vanish (by linarith only [hl.large]) hg hd (exp_pos _).le hu
      (cutoff_cost hl hx) hsl hsa
      (hu.trans ((exp_le_exp.mpr (by linarith only [hy,hl.large])).trans hB)) hδε hs

def Fracture : Prop :=
  ∀ {P g s L}, Frame P g s L → ∀ {I h}, Orbit I h L → ∀ {x : ℝ}, L/10 ≤ x → x ≤ L/8 →
  ¬ closeOrbit g I (exp s) (exp (x - 100*log L)) →
  ∃ J : Finset ℂ, ∃ y : ℝ, ∃ hj : J ⊆ I, J.Nonempty ∧ 2*J.card ≤ I.card ∧
    x-10^15*log L ≤ y ∧ y ≤ x ∧
    dimFreq J (tagged P g s y) ≤ Module.finrank ℂ (supported hj (tagged P g s x))

def survived (L x : ℝ) (I : Finset ℂ) :=
  L/10 + 2*10^15*log L*log I.card ≤ x ∧ x ≤ L/8

end FabryGap
end

-- Minimizing cardinality with a logarithmic size allowance finishes rank descent.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial
open scoped Classical
variable {I J : Finset ℂ} {h M : ℕ} {P : ℂ[X]} {g : ℂ → ℂ} {s L x y a B δ ε : ℝ}

lemma survived.start (hl : Grand L) (o : Orbit I h L) : survived L (L/8) I := by
  have hp : 0 < (I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr o.inhabit)
  have h0 := Real.log_le_log hp o.size
  rw [Real.log_pow] at h0
  push_cast at h0
  refine ⟨?_,le_rfl⟩
  linarith only [mul_le_mul_of_nonneg_left h0 hl.lp.le,hl.square,hl.large]

lemma survived.lower (hi : I.Nonempty) (hl : Grand L) (hs : survived L x I) : L/10 ≤ x := by
  have hi' : (1:ℝ) ≤ I.card := by exact_mod_cast (Finset.card_pos.mpr hi : 1 ≤ I.card)
  have h := log_nonneg hi'
  have hp := hl.lp
  exact le_trans (le_add_of_nonneg_right (by positivity)) hs.1

lemma survived.shrink (hl : Grand L) (hs : survived L x I) (hj : J.Nonempty)
    (hij : 2*J.card ≤ I.card) (hy : x-10^15*log L ≤ y) (hy' : y ≤ x) :
    survived L y J := by
  have hp : 0 < (J.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hj)
  have hm : (2:ℝ)*J.card ≤ I.card := by exact_mod_cast hij
  have hlog := log_le_log (by positivity) hm
  rw [log_mul (by norm_num) hp.ne'] at hlog
  have step : 1/2 + log J.card ≤ log I.card := by linarith only [log_two_gt_d9,hlog]
  exact ⟨by linarith only [hs.1,hy,mul_le_mul_of_nonneg_left step hl.lp.le],hy'.trans hs.2⟩

theorem reduce_rank (r : Fracture) (f : Frame P g s L) (o : Orbit I h L)
    (hsa : s ≤ a) (hB : exp L ≤ B) (hδε : δ ≤ ε)
    (hs : sparseUpTo (pe P g) (exp a) B δ M)
    (hr : economy I (tagged P g s (L/8)) ε) :
    Reduced P g s L ε M := by
  let cand := I.powerset.filter fun J => J.Nonempty ∧
    ∃ x, survived L x J ∧ economy J (tagged P g s x) ε
  have hI : I ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,
    o.inhabit,L/8,survived.start f.large o,hr⟩
  obtain ⟨U,hU,least⟩ := Finset.exists_min_image cand Finset.card ⟨I,hI⟩
  obtain ⟨hai,hu,x,hx,ec⟩ := Finset.mem_filter.mp hU
  have hui := Finset.mem_powerset.mp hai
  obtain ⟨V,hv,hv0,hvr,small⟩ := optim hu ec
  have ov := o.sub (hv.trans hui) hv0
  have lo := hx.lower hu f.large
  by_cases hc : closeOrbit g V (exp s) (exp (x - 100*log L))
  · exact terminal_case f ov hsa hB hδε hs lo hx.2 hvr hc
  obtain ⟨J,y,hj,hj0,hj',hy,hy',hjrank⟩ := r f ov lo hx.2 hc
  have hc' := hj'.trans (Finset.card_le_card hv)
  have mem : J ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    ((hj.trans hv).trans hui),hj0,y,hx.shrink f.large hj0 hc' hy hy',
    (Nat.cast_le.mpr hjrank).trans (small J hj)⟩
  have hu' := least J mem
  have hjpos := Finset.card_pos.mpr hj0
  omega

end FabryGap
end

-- An algebraic integer with bounded conjugates cannot be too small.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Matrix Real
open scoped Classical
variable {ι : Type} [Fintype ι]

lemma product_cost {C : ℝ} (s : Finset ι) (f : ι → ℂ) (b : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∏ i ∈ s, f i‖ ≤ C^s.card := by
  rw [norm_prod,←Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) b

lemma det_sign (u : ℤˣ) : ‖((u:ℤ):ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or u with h|h <;> simp [h]

lemma det_cost [DecidableEq ι] (M : Matrix ι ι ℂ) {C : ℝ}
    (b : ∀ i j, ‖M i j‖ ≤ C) :
    ‖M.det‖ ≤ (Fintype.card ι).factorial * C^(Fintype.card ι) := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  have h (σ : Equiv.Perm ι) : ‖((σ.sign:ℤ):ℂ) * ∏ i, M (σ i) i‖ ≤ C^(Fintype.card ι) := by
    rw [norm_mul,det_sign,one_mul]
    exact product_cost Finset.univ _ (fun i _ => b _ _)
  simpa [Fintype.card_perm] using Finset.sum_le_card_nsmul Finset.univ
    (fun σ : Equiv.Perm ι => ‖((σ.sign:ℤ):ℂ) * ∏ i, M (σ i) i‖) _
    (fun σ _ => h σ)

lemma rational_min {x : ℚ} (hx : IsIntegral ℤ x) (hne : x ≠ 0) :
    1 ≤ ‖algebraMap ℚ ℂ x‖ := by
  obtain ⟨n,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx
  have hn : n ≠ 0 := fun h => hne (by simp [h])
  simpa [Complex.norm_intCast] using (show (1:ℝ) ≤ |(n:ℝ)| by exact_mod_cast Int.one_le_abs hn)

lemma embedding_min {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    {u : K} (f : K →ₐ[ℚ] ℂ) (hx : IsIntegral ℤ u) (hne : u ≠ 0)
    {b : ℝ} (hb : 1 ≤ b) (hs : ∀ φ : K →ₐ[ℚ] ℂ, ‖φ u‖ ≤ b) :
    1 ≤ b^(Module.finrank ℚ K) * ‖f u‖ := by
  have he := Algebra.norm_eq_prod_embeddings ℚ ℂ u
  have hi : IsIntegral ℤ (Algebra.norm ℚ u) := by
    apply IsIntegral.tower_bot (algebraMap ℚ ℂ).injective
    rw [he]
    exact IsIntegral.prod _ fun φ _ => hx.map φ
  have lo := rational_min hi (Algebra.norm_ne_zero_iff.mpr hne)
  rw [he,←Finset.prod_erase_mul _ _ (Finset.mem_univ f),norm_mul] at lo
  refine lo.trans (mul_le_mul_of_nonneg_right ((product_cost _ _ fun φ _ => hs φ).trans ?_)
    (norm_nonneg _))
  apply pow_le_pow_right₀ hb
  rw [←AlgHom.card ℚ K ℂ]
  exact Finset.card_erase_le

end FabryGap
end

-- Apply the norm argument inside a single cyclotomic field.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Matrix Polynomial Real
open scoped Classical
variable {h : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

lemma cyclo_rat [NeZero h] : IsCyclotomicExtension {h} ℚ (CyclotomicField h ℚ) := by
  letI : NeZero (h:ℚ) := NeZero.charZero
  have he : CyclotomicField.algebra h ℚ = (inferInstance : Algebra ℚ (CyclotomicField h ℚ)) :=
    Subsingleton.elim _ _
  have e := CyclotomicField.isCyclotomicExtension h ℚ
  rw [he] at e
  exact e

lemma lift_phase [NeZero h] (f : CyclotomicField h ℚ →ₐ[ℚ] ℂ) {z : ℂ} (hz : z^h = 1) :
    ∃ u, f u = z ∧ u^h = 1 := by
  letI : NeZero (h:ℚ) := NeZero.charZero
  letI := cyclo_rat (h := h)
  have hp := IsCyclotomicExtension.zeta_spec h ℚ (CyclotomicField h ℚ)
  obtain ⟨n,_,he⟩ := (hp.map_of_injective f.injective).eq_pow_of_pow_eq_one hz
  exact ⟨_,(map_pow f _ n).trans he,by rw [←pow_mul,mul_comm,pow_mul,hp.pow_eq_one,one_pow]⟩

theorem root_min (M : Matrix ι ι ℂ) (hh : 0 < h) (hm : ∀ i j, M i j ^ h = 1)
    (hn : M.det ≠ 0) :
    1 ≤ ((Fintype.card ι).factorial:ℝ)^h * ‖M.det‖ := by
  letI : NeZero h := ⟨hh.ne'⟩
  let K := CyclotomicField h ℚ
  letI : NeZero (h:ℚ) := NeZero.charZero
  letI := cyclo_rat (h := h)
  let f : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  choose u hu hu' using fun i j => lift_phase f (hm i j)
  let A : Matrix ι ι K := Matrix.of u
  have det (φ : K →ₐ[ℚ] ℂ) :
      φ A.det = (Matrix.of fun i j => φ (u i j)).det := φ.toRingHom.map_det A
  have df : f A.det = M.det := by rw [det]; congr 1; ext; exact hu _ _
  have hnz : A.det ≠ 0 := by intro hz; apply hn; rw [←df,hz,map_zero]
  have hi : IsIntegral ℤ A.det := by
    refine IsIntegral.det fun i j => IsIntegral.of_pow hh ?_
    change IsIntegral ℤ (u i j ^ h)
    rw [hu']
    exact isIntegral_one
  have cost (φ : K →ₐ[ℚ] ℂ) : ‖φ A.det‖ ≤ (Fintype.card ι).factorial := by
    rw [det]
    have h₁ (i j : ι) : ‖φ (u i j)‖ ≤ 1 :=
      (Complex.norm_eq_one_of_pow_eq_one (show φ (u i j)^h = 1 by
        rw [←map_pow,hu',map_one]) hh.ne').le
    simpa using det_cost (Matrix.of fun i j => φ (u i j)) h₁
  have hb : (1:ℝ) ≤ (Fintype.card ι).factorial := by
    exact_mod_cast Nat.factorial_pos (Fintype.card ι)
  have hfin : Module.finrank ℚ K ≤ h := by
    rw [IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat hh)]
    exact Nat.totient_le _
  rw [←df]
  exact (embedding_min f hi hnz hb cost).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hfin) (norm_nonneg _))

end FabryGap
end

-- One size allowance for every Fourier minor and its inverse.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Matrix Real
variable {L b : ℝ} {m h : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

def toll (L : ℝ) := exp (L/100)

lemma toll_pos (L : ℝ) : 0 < toll L := exp_pos _

lemma poly_toll (hl : Grand L) {n : ℕ} (hn : n ≤ 1000000) : L^n ≤ toll L := by
  have hb : (n:ℝ) ≤ 1000000 := by exact_mod_cast hn
  rw [hl.lpow,toll,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hb hl.lp.le,hl.logroom,hl.large]

lemma fact_exp (m : ℕ) : (m.factorial:ℝ) ≤ exp ((m:ℝ)^2) := by
  have h : (m.factorial:ℝ) ≤ (m:ℝ)^m := by exact_mod_cast Nat.factorial_le_pow m
  rw [sq,exp_nat_mul]
  exact h.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only [add_one_le_exp m]) _)

lemma fact_small (hl : Grand L) (hm : (m:ℝ) ≤ L^3) :
    (m.factorial:ℝ) ≤ exp (toll L) := by
  refine (fact_exp _).trans (exp_le_exp.mpr ?_)
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2
  rw [←pow_mul] at h
  exact h.trans (poly_toll hl (by decide))

lemma inversion_cost (hl : Grand L) (hm : (m:ℝ) ≤ L^3)
    (hh : (h:ℝ) ≤ exp (L/1000)) : (m.factorial:ℝ)^h ≤ exp (toll L) := by
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (fact_exp _) _).trans ?_
  rw [←exp_nat_mul,exp_le_exp]
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2
  rw [←pow_mul,hl.lpow] at h₂
  push_cast at h₂
  exact exp_mul_to hh h₂ (sq_nonneg _) (by linarith only [hl.logroom,hl.large])

theorem minor_size (hl : Grand L) (hm : (Fintype.card ι : ℝ) ≤ L^3)
    (hh : (h:ℝ) ≤ exp (L/1000)) (hp : 0 < h)
    (M : Matrix ι ι ℂ) (hu : ∀ i j, M i j ^ h = 1) (hn : M.det ≠ 0) :
    exp (-toll L) ≤ ‖M.det‖ := by
  rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _),mul_comm]
  exact (root_min M hp hu hn).trans (mul_le_mul_of_nonneg_right
    (inversion_cost hl hm hh) (norm_nonneg _))

end FabryGap
end

-- Take a full-rank minor by first choosing a column basis, then a row basis.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Matrix Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [Fintype κ]

lemma index_basis [AddCommGroup V] [Module ℂ V] (v : ι → V) {m : ℕ}
    (he : finrank ℂ (Submodule.span ℂ (Set.range v)) = m) :
    ∃ f : Fin m → ι, LinearIndependent ℂ (v ∘ f) ∧
      Submodule.span ℂ (Set.range (v ∘ f)) = Submodule.span ℂ (Set.range v) := by
  obtain ⟨α,a,ha,hsp,hli⟩ := exists_linearIndependent' ℂ v
  letI := Fintype.ofInjective a ha
  have hm : Fintype.card α = m := (finrank_span_eq_card hli).symm.trans (by rwa [hsp])
  let e := (Fintype.equivFinOfCardEq hm).symm
  refine ⟨a ∘ e,hli.comp _ e.injective,?_⟩
  rw [←Function.comp_assoc,e.surjective.range_comp]
  exact hsp

theorem minor_basis (M : Matrix ι κ ℂ) :
    ∃ (a : Fin M.rank → ι) (b : Fin M.rank → κ), (M.submatrix a b).det ≠ 0 ∧
      Submodule.span ℂ (Set.range (M.col ∘ b)) = Submodule.span ℂ (Set.range M.col) := by
  obtain ⟨b,hb,spanb⟩ := index_basis M.col M.rank_eq_finrank_span_cols.symm
  let N := M.submatrix id b
  have rankN : N.rank = M.rank := by
    rw [rank_eq_finrank_span_cols]
    exact (finrank_span_eq_card hb).trans (Fintype.card_fin _)
  obtain ⟨a,ha,_⟩ := index_basis N.row (N.rank_eq_finrank_span_row.symm.trans rankN)
  have h : LinearIndependent ℂ (M.submatrix a b).row := ha
  exact ⟨a,b,((M.submatrix a b).isUnit_iff_isUnit_det.mp
    (linearIndependent_rows_iff_isUnit.mp h)).ne_zero,spanb⟩

lemma minor_rows (I : Finset ℂ) (A : Finset ℕ) (n : ℕ) (hm : dimFreq I A = n) :
    ∃ (a : Fin n → ↥A) (b : Fin n → ↥I), ((samples I A).submatrix a b).det ≠ 0 := by
  rw [←samples_rank] at hm
  subst n
  obtain ⟨a,b,h,_⟩ := minor_basis (samples I A)
  exact ⟨a,b,h⟩

end FabryGap
end

-- Cramer's formula uses only one exceptional column.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Matrix Real
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L B : ℝ} {h : ℕ}

lemma column_cost (A : Matrix ι ι ℂ) (ha : ∀ i j, ‖A i j‖ ≤ 1)
    (v : ι → ℂ) (hv : ∀ i, ‖v i‖ ≤ B) (j : ι) :
    ‖A.cramer v j‖ ≤ (Fintype.card ι).factorial * B := by
  let M := A.updateCol j v
  rw [cramer_apply,det_apply']
  refine (norm_sum_le _ _).trans ?_
  have bound (σ : Equiv.Perm ι) : ‖((σ.sign:ℤ):ℂ) * ∏ i, M (σ i) i‖ ≤ B := by
    rw [norm_mul,det_sign,one_mul,←Finset.prod_erase_mul _ _ (Finset.mem_univ j),norm_mul]
    have u : ‖∏ i ∈ Finset.univ.erase j, M (σ i) i‖ ≤ 1 := by
      apply le_trans (product_cost _ _ (C := 1) ?_)
      · simp
      intro i hi
      dsimp [M]
      rw [updateCol_ne (Finset.mem_erase.mp hi).1]
      exact ha _ _
    change _ * ‖A.updateCol j v (σ j) j‖ ≤ _
    rw [updateCol_self]
    exact (mul_le_of_le_one_left (norm_nonneg _) u).trans (hv _)
  simpa [Fintype.card_perm,M] using Finset.sum_le_card_nsmul Finset.univ
    (fun σ : Equiv.Perm ι => ‖((σ.sign:ℤ):ℂ) * ∏ i, M (σ i) i‖) B (fun σ _ => bound σ)

lemma solve_square (hl : Grand L) (hm : (Fintype.card ι:ℝ) ≤ L^3)
    (hh : (h:ℝ) ≤ exp (L/1000)) (hp : 0 < h)
    (A : Matrix ι ι ℂ) (ha : ∀ i j, A i j ^ h = 1) (hn : A.det ≠ 0)
    (x : ι → ℂ) (hx : ∀ i, ‖(A.mulVec x) i‖ ≤ exp B) (i : ι) :
    ‖x i‖ ≤ exp (B+2*toll L) := by
  have ha' := fun i j => (Complex.norm_eq_one_of_pow_eq_one (ha i j) hp.ne').le
  have hcost := column_cost A ha' _ hx i
  have eq : A.cramer (A.mulVec x) = A.det • x := by
    rw [cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  rw [eq,Pi.smul_apply,smul_eq_mul,norm_mul] at hcost
  apply le_of_mul_le_mul_left _ (exp_pos (-toll L))
  calc
    _ ≤ ‖A.det‖ * ‖x i‖ := mul_le_mul_of_nonneg_right (minor_size hl hm hh hp A ha hn) (norm_nonneg _)
    _ ≤ (Fintype.card ι).factorial * exp B := hcost
    _ ≤ exp (toll L + B) := exp_mul_le (fact_small hl hm) le_rfl (exp_pos _).le
    _ = _ := by rw [←exp_add]; ring_nf

end FabryGap
end

-- A quantitative lift for a linear map through bounded generators.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Matrix Real
variable {ι κ V : Type} [Fintype ι] [Fintype κ] {L B : ℝ} {h : ℕ}

theorem solve_span (hl : Grand L) (hh : (h:ℝ) ≤ exp (L/1000)) (hp : 0 < h)
    (M : Matrix ι κ ℂ) (hm : (M.rank:ℝ) ≤ L^3) (hu : ∀ i j, M i j ^ h = 1)
    (y : ι → ℂ) (hy : y ∈ Submodule.span ℂ (Set.range M.col)) (hb : ∀ i, ‖y i‖ ≤ exp B) :
    ∃ (b : Fin M.rank → κ) (c : Fin M.rank → ℂ), (∑ j, c j • M.col (b j)) = y ∧
      ∀ j, ‖c j‖ ≤ exp (B+2*toll L) := by
  obtain ⟨a,b,hn,hsp⟩ := minor_basis M
  rw [←hsp] at hy
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hy
  refine ⟨b,c,hc,solve_square hl (by simpa) hh hp (M.submatrix a b)
    (fun _ _ => hu _ _) hn c ?_⟩
  intro i
  have e : (M.submatrix a b).mulVec c i = y (a i) := by
    rw [←hc]
    simp only [mulVec,dotProduct,submatrix_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Function.comp_apply,col_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [e]
  exact hb _

theorem solve_lift [NormedAddCommGroup V] [NormedSpace ℂ V]
    (hl : Grand L) (hh : (h:ℝ) ≤ exp (L/1000)) (hp : 0 < h)
    (M : Matrix ι κ ℂ) (hm : (M.rank:ℝ) ≤ L^3) (hu : ∀ i j, M i j ^ h = 1)
    (T : V →ₗ[ℂ] (ι → ℂ)) (v : κ → V) (hv : ∀ j, ‖v j‖ ≤ 1) (he : ∀ j, T (v j) = M.col j)
    (y : ι → ℂ) (hy : y ∈ Submodule.span ℂ (Set.range M.col)) (hb : ∀ i, ‖y i‖ ≤ exp B) :
    ∃ z, T z = y ∧ ‖z‖ ≤ exp (B+3*toll L) := by
  obtain ⟨b,c,hc,bc⟩ := solve_span hl hh hp M hm hu y hy hb
  refine ⟨∑ j, c j • v (b j),by simp only [map_sum,map_smul,he,hc],?_⟩
  have hi (j) : ‖c j • v (b j)‖ ≤ exp (B+2*toll L) := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hv _)).trans (bc j)
  refine (norm_sum_le _ _).trans ?_
  have ho := Finset.sum_le_card_nsmul Finset.univ (fun j => ‖c j • v (b j)‖)
    _ (fun j _ => hi j)
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ho
  have hcost : (M.rank:ℝ) ≤ exp (toll L) := (hm.trans (poly_toll hl (by decide))).trans
    (exp_lift (toll_pos _).le le_rfl)
  exact ho.trans (exp_mul_to hcost le_rfl (exp_pos _).le (by linarith))

end FabryGap
end

-- Recover a nearby vector with vanishing complementary moments.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Matrix Real
open scoped Classical
variable {I J : Finset ℂ} {A : Finset ℕ} {h : ℕ} {L B C : ℝ}

def Near (V : Submodule ℂ (Vec I)) (x : Vec I) (C : ℝ) : Prop :=
  ∃ v ∈ V, ‖x-v‖ ≤ C

lemma Near.weaken {V : Submodule ℂ (Vec I)} {x : Vec I} (n : Near V x B) (hb : B ≤ C) :
    Near V x C := by
  obtain ⟨v,hv,hn⟩ := n
  exact ⟨v,hv,hn.trans hb⟩

lemma Near.quot {V : Submodule ℂ (Vec I)} {x : Vec I} (n : Near V x B) : ‖V.mkQL x‖ ≤ B := by
  obtain ⟨v,hv,h⟩ := n
  have eq : V.mkQL v = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hv
  have hq : ‖V.mkQL (x-v)‖ ≤ B := (Submodule.Quotient.norm_mk_le _ _).trans h
  rwa [map_sub,eq,sub_zero] at hq

lemma near_of_quot {V : Submodule ℂ (Vec I)} {x : Vec I} (n : ‖V.mkQL x‖ ≤ B) (hb : B < C) :
    Near V x C := by
  obtain ⟨z,hz,h⟩ := Submodule.Quotient.norm_mk_lt (V.mkQL x) (sub_pos.mpr hb)
  refine ⟨x-z,(Submodule.Quotient.mk_eq_zero _).mp ?_,?_⟩
  · rw [Submodule.Quotient.mk_sub,hz]
    exact sub_self _
  rw [sub_sub_cancel]
  linarith only [n,h]

theorem silence_near (hl : Grand L) (o : Orbit I h L) (A : Finset (ZMod h))
    (x : Vec I) (hb : ∀ i, ‖(samples I (constraints A)).mulVec x i‖ ≤ exp B) :
    Near (silence I A) x (exp (B+3*toll L)) := by
  let M := samples I (constraints A)
  have hm : (M.rank:ℝ) ≤ L^3 := (Nat.cast_le.mpr M.rank_le_card_width).trans
    (by simpa using o.size)
  have hu (i j) : M i j ^ h = 1 := by
    change (j.val^i.val)^h = 1
    rw [←pow_mul,mul_comm,pow_mul,o.roots _ j.prop,one_pow]
  let v : ↥I → Vec I := fun j => Pi.single j 1
  have hv (j) : ‖v j‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    simp only [v,Pi.single_apply]
    split <;> simp
  have he (j) : M.mulVecLin (v j) = M.col j := by simp [mulVec_single,v]
  have hy : M.mulVec x ∈ Submodule.span ℂ (Set.range M.col) := by
    rw [←range_mulVecLin]
    exact ⟨x,rfl⟩
  obtain ⟨z,eh,nh⟩ := solve_lift hl o.bound o.pos M hm hu M.mulVecLin v hv he _ hy hb
  refine ⟨x-z,LinearMap.mem_ker.mpr ?_,by rwa [sub_sub_cancel]⟩
  change M.mulVecLin (x-z) = 0
  rw [map_sub,eh,mulVecLin_apply,sub_self]

end FabryGap
end

-- Cancel the coordinates discarded at a split.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Matrix Real
open scoped Classical
variable {I J : Finset ℂ} {A : Finset ℕ} {h : ℕ} {L B : ℝ}

lemma read_correct (hl : Grand L) (o : Orbit I h L) (hj : J ⊆ I)
    {v : Vec I} (hv : v ∈ freqSpace I A) (hb : ∀ i : ↥I, i.val ∈ J → ‖v i‖ ≤ exp B) :
    ∃ y ∈ freqSpace I A, (∀ i : ↥I, i.val ∈ J → y i = v i) ∧ ‖y‖ ≤ exp (B + 3*toll L) := by
  let M := (samples J A)ᵀ
  have hm : (M.rank:ℝ) ≤ L^3 := (Nat.cast_le.mpr M.rank_le_card_height).trans (by
    rw [Fintype.card_coe]
    exact (Nat.cast_le.mpr (Finset.card_le_card hj)).trans o.size)
  have hu (i j) : M i j ^ h = 1 := by
    change (i.val^j.val)^h = 1
    rw [←pow_mul,mul_comm,pow_mul,o.roots _ (hj i.prop),one_pow]
  let f : ↥A → freqSpace I A := fun j => ⟨_,tone_mem I j.prop⟩
  have hf (j) : ‖f j‖ ≤ 1 := by
    rw [Submodule.coe_norm]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    change ‖i.val ^ j.val‖ ≤ 1
    rw [norm_pow,o.units _ i.prop,one_pow]
  have he (j) : readOn hj A (f j) = M.col j := rfl
  have hr : restrict hj v ∈ Submodule.span ℂ (Set.range M.col) := by
    rw [show M = (samples J A)ᵀ from rfl,col_transpose,samples_space,←read_range hj]
    exact ⟨⟨v,hv⟩,rfl⟩
  obtain ⟨z,ez,nz⟩ := solve_lift hl o.bound o.pos M hm hu (readOn hj A) f hf he _ hr
    (fun i => hb _ i.prop)
  exact ⟨z.val,z.prop,fun i hi => congrFun ez ⟨i.val,hi⟩,nz⟩

lemma toll_one (hl : Grand L) : 1 ≤ toll L := one_le_exp_iff.mpr (by linarith only [hl.large])

theorem supported_near (hl : Grand L) (o : Orbit I h L) (hj : J ⊆ I)
    {x : Vec I} (hx : Near (freqSpace I A) x (exp B))
    (hb : ∀ i : ↥I, i.val ∉ J → ‖x i‖ ≤ exp B) :
    Near (supported hj A) (restrict hj x) (exp (B + 5*toll L)) := by
  obtain ⟨v,hv,hxv⟩ := hx
  have hb' (i : ↥I) (hi : i.val ∈ I \ J) : ‖v i‖ ≤ exp (B+1) := by
    have he := (norm_le_pi_norm (x-v) i).trans hxv
    rw [Pi.sub_apply] at he
    calc
      _ = ‖(v i - x i) + x i‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (exp_reduce ((norm_sub_rev (v i) (x i)).le.trans he)
        (hb i (Finset.mem_sdiff.mp hi).2) le_rfl)
  obtain ⟨y,hy,ey,ny⟩ := read_correct hl o (show I \ J ⊆ I from Finset.sdiff_subset) hv hb'
  refine ⟨restrict hj (v-y),supported_mem hj ((freqSpace I A).sub_mem hv hy)
    (fun i hi => sub_eq_zero.mpr (ey i (Finset.mem_sdiff.mpr ⟨i.prop,hi⟩)).symm),?_⟩
  have he : ‖x-(v-y)‖ ≤ exp (B + 5*toll L) := by
    rw [←sub_add]
    exact (norm_add_le (x-v) y).trans (exp_sum (c := B + 5*toll L) hxv ny (by linarith only [toll_one hl])
      (by linarith only [toll_one hl]))
  rw [←map_sub]
  exact (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr fun i =>
    (norm_le_pi_norm (x-(v-y)) ⟨i.val,hj i.prop⟩).trans he

end FabryGap
end


import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.BinaryReduction
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field

/- CovPower -/
section

/- Entrywise powers of finite covariance kernels. Each additional power
is obtained by averaging over one more centered sample. -/
namespace GBLin.CP
open scoped BigOperators ComplexConjugate
open Finset

private theorem gram_power {ι α : Type} [Fintype ι] [Fintype α]
    (W : ι → α → ℂ) (G : ι → ι → ℂ)
    (hG : ∀ i j, G i j = (∑ a, W i a * conj (W j a)) / (Fintype.card α : ℂ))
    (v : ι → ℂ) (k : ℕ) :
    0 ≤ (∑ i, ∑ j, v i * conj (v j) * G i j ^ k).re := by
  induction k generalizing v with
  | zero =>
    simp only [pow_zero, mul_one, ← mul_sum, ← sum_mul, ← map_sum, Complex.mul_conj,
      Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  | succ k ih =>
    have he : (∑ i, ∑ j, v i * conj (v j) * G i j ^ (k+1)) =
        (∑ a, ∑ i, ∑ j, (v i * W i a) * conj (v j * W j a) * G i j ^ k) /
          (Fintype.card α : ℂ) := by
      symm
      rw [sum_comm, sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm, sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [pow_succ, ← mul_assoc (v i * conj (v j)), hG i j, ← mul_div_assoc, mul_sum]
      congr 1
      exact sum_congr rfl fun a _ => by rw [map_mul]; ring
    rw [he, Complex.div_natCast_re, Complex.re_sum]
    exact div_nonneg (sum_nonneg fun a _ => ih (fun i => v i * W i a)) (Nat.cast_nonneg _)

theorem cov_power {ι α : Type} [Fintype ι] [Fintype α] [Nonempty α]
    (U : ι → α → ℂ) (x : ι → ℝ)
    (hm : ∀ i, (∑ a, U i a) / (Fintype.card α : ℂ) = (x i : ℂ))
    (v : ι → ℂ) (k : ℕ) :
    0 ≤ (∑ i, ∑ j, v i * conj (v j) *
       ((∑ a, U i a * conj (U j a)) / (Fintype.card α : ℂ) -
        (x i : ℂ) * (x j : ℂ)) ^ k).re := by
  refine gram_power (fun i a => U i a - (x i : ℂ))
    (fun i j => (∑ a, U i a * conj (U j a)) / (Fintype.card α : ℂ) -
      (x i : ℂ) * (x j : ℂ)) ?_ v k
  intro i j
  have hn : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h (l : ι) := (div_eq_iff hn).mp (hm l)
  simp only [map_sub, Complex.conj_ofReal, mul_sub, sub_mul, sum_sub_distrib, sum_const,
    card_univ, nsmul_eq_mul, ← sum_mul, ← mul_sum, ← map_sum, h, map_mul, map_natCast]
  field_simp
  ring

end GBLin.CP

end

/- CovCancel -/
section

/-! Cancellation of the constant and linear terms of the covariance polynomial. -/

namespace GBLin.CP

open scoped BigOperators ComplexConjugate
open Finset

private theorem cov_row (z H c : ℂ) {k : ℕ} (hk : k ≤ 10) :
    c * z^(10-k) * (H - z)^k =
      (∑ j ∈ (range (k+1)).filter (fun j => 2 ≤ j),
        c * (k.choose j : ℂ) * (-1:ℂ)^(k-j) * z^(10-j) * H^j) +
      ((-1:ℂ)^k * c * z^10 - (-1:ℂ)^k * (k:ℂ) * c * (z^9 * H)) := by
  let F (j : ℕ) := c * (k.choose j : ℂ) * (-1:ℂ)^(k-j) * z^(10-j) * H^j
  have hbin : c * z^(10-k) * (H - z)^k = ∑ j ∈ range (k+1), F j := by
    rw [sub_eq_add_neg, add_pow, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    dsimp [F]
    rw [← neg_one_mul z, mul_pow, show 10-j = (10-k)+(k-j) by omega, pow_add]
    ring
  rw [hbin, ← sum_filter_add_sum_filter_not _ (fun j => 2 ≤ j)]
  congr 1
  by_cases h : k = 0
  · subst k
    rw [show (range (0+1)).filter (fun j => ¬2 ≤ j) = {0} by decide, sum_singleton]
    simp [F]
  · have hset : (range (k+1)).filter (fun j => ¬2 ≤ j) = {0, 1} := by
      ext j
      simp only [mem_filter, mem_range, mem_insert, mem_singleton]
      omega
    rw [hset, sum_pair (by decide : (0 : ℕ) ≠ 1)]
    have hs : (-1 : ℂ)^k = (-1 : ℂ)^(k-1) * (-1) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    simp [F, hs]
    ring

theorem cov_cancel (x y H : ℂ) (G : ℕ → ℂ)
    (h0 : (∑ k ∈ range 11, (-1:ℂ)^k * G k) = 0)
    (h1 : (∑ k ∈ range 11, (-1:ℂ)^k * (k:ℂ) * G k) = 0) :
    (∑ k ∈ range 11, G k * (x*y)^(10-k) * (H - x*y)^k) =
    ∑ k ∈ range 11, ∑ j ∈ (range (k+1)).filter (fun j => 2 ≤ j),
      G k * (k.choose j : ℂ) * (-1:ℂ)^(k-j) * (x*y)^(10-j) * H^j := by
  rw [sum_congr rfl (fun k hk => cov_row (x*y) H (G k) (show k ≤ 10 by
    rw [mem_range] at hk
    omega))]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, h0, h1]
  ring

theorem cov_replace (x : ℂ) (G : ℕ → ℂ)
    (h0 : (∑ k ∈ range 11, (-1:ℂ)^k * G k) = 0)
    (h1 : (∑ k ∈ range 11, (-1:ℂ)^k * (k:ℂ) * G k) = 0) :
    (∑ k ∈ range 11, G k * x^(20-k) * (1-x)^k) =
    ∑ k ∈ range 11, ∑ j ∈ (range (k+1)).filter (fun j => 2 ≤ j),
      G k * (k.choose j : ℂ) * (-1:ℂ)^(k-j) * (x*x)^(10-j) * x^j := by
  rw [← cov_cancel x x x G h0 h1]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [show x - x*x = x * (1-x) by ring, mul_pow, mul_pow,
    show 20-k = ((10-k)+(10-k))+k by omega, pow_add, pow_add]
  ring

end GBLin.CP

end

/- CovKernel -/
section

/-!
Joint comparison of different powers of a covariance kernel. All powers
are entrywise. Averaging over the same auxiliary index gives two exact
cancellations, even between distinct frequencies.
-/

namespace GBLin.CP
open scoped BigOperators ComplexConjugate
open Finset

noncomputable section
variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]

def kernel (U : ι → α → ℂ) (i j : ι) : ℂ :=
  (∑ a, U i a * conj (U j a)) / (Fintype.card α : ℂ)

def innerGram (v : ℕ → β → ι → ℝ) (k : ℕ) (i j : ι) : ℂ :=
  ∑ b, (v k b i : ℂ) * (v k b j : ℂ)

def compKernel (x : ι → ℝ) (U : ι → α → ℂ) (v : ℕ → β → ι → ℝ)
    (i j : ι) : ℂ :=
  ∑ k ∈ range 11, ∑ l ∈ (range (k+1)).filter (fun l => 2 ≤ l),
    innerGram v k i j * (k.choose l : ℂ) * (-1:ℂ)^(k-l) *
      ((x i : ℂ)*(x j : ℂ))^(10-l) * kernel U i j ^ l

def CovMean (U : ι → α → ℂ) (x : ι → ℝ) : Prop :=
  ∀ i, (∑ a, U i a) / (Fintype.card α : ℂ) = (x i : ℂ)

structure Neutralizes (v : ℕ → β → ι → ℝ) : Prop where
  unit : ∃ b, ∀ i, v 0 b i = 1
  zero : ∀ i j, (∑ k ∈ range 11, (-1:ℂ)^k * innerGram v k i j) = 0
  one : ∀ i j, (∑ k ∈ range 11, (-1:ℂ)^k * (k:ℂ) * innerGram v k i j) = 0

private def term (x : ι → ℝ) (U : ι → α → ℂ) (v : ℕ → β → ι → ℝ)
    (w : ι → ℂ) (k : ℕ) (b : β) : ℂ :=
  let u := fun i => w i * (x i : ℂ)^(10-k) * (v k b i : ℂ)
  ∑ i, ∑ j, u i * conj (u j) * (kernel U i j - (x i : ℂ) * (x j : ℂ))^k

private theorem sum_term (x : ι → ℝ) (U : ι → α → ℂ) (v : ℕ → β → ι → ℝ)
    (w : ι → ℂ) (hv : Neutralizes v) :
    (∑ k ∈ range 11, ∑ b, term x U v w k b) =
      ∑ i, ∑ j, w i * conj (w j) * compKernel x U v i j := by
  unfold term
  dsimp only
  conv_lhs =>
    enter [2, k]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs =>
    enter [2, k]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  unfold compKernel
  rw [← cov_cancel _ _ _ _ (hv.zero i j) (hv.one i j), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold innerGram
  rw [sum_mul, sum_mul, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [map_mul, map_pow, Complex.conj_ofReal, mul_pow]
  ring

theorem kernel_comparison [Nonempty α] (x : ι → ℝ) (U : ι → α → ℂ)
    (v : ℕ → β → ι → ℝ) (w : ι → ℂ) (hm : CovMean U x) (hv : Neutralizes v) :
    ‖∑ i, w i * (x i : ℂ)^10‖ ^ 2 ≤
      (∑ i, ∑ j, w i * conj (w j) * compKernel x U v i j).re := by
  rw [← sum_term _ _ _ _ hv, Complex.re_sum]
  obtain ⟨b, hb⟩ := hv.unit
  have ht (k : ℕ) (a : β) : 0 ≤ (term x U v w k a).re :=
    cov_power U x hm (fun i => w i * (x i : ℂ)^(10-k) * (v k a i : ℂ)) k
  have hn (k : ℕ) (_ : k ∈ range 11) : 0 ≤ (∑ a, term x U v w k a).re := by
    rw [Complex.re_sum]
    exact sum_nonneg fun a _ => ht k a
  refine le_trans ?_ (single_le_sum hn (show 0 ∈ range 11 by simp))
  rw [Complex.re_sum]
  refine le_trans ?_ (single_le_sum (fun a _ => ht 0 a) (mem_univ b))
  simp only [term, hb, Complex.ofReal_one, mul_one, pow_zero, Nat.sub_zero,
    ← mul_sum, ← sum_mul, ← map_sum, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, le_refl]

end
end GBLin.CP

end

/- CovDiag -/
section

/-! Evaluation on the diagonal. All exponents are nonnegative even at the
endpoints, so the comparison does not require an inverse multiplier. -/

namespace GBLin.CP
open scoped BigOperators ComplexConjugate
open Finset

noncomputable section
variable {ι α β : Type} [Fintype α] [Fintype β]

def CovSecond (U : ι → α → ℂ) (x : ι → ℝ) : Prop :=
  ∀ i, kernel U i i = x i

def diagMass (x : ι → ℝ) (v : ℕ → β → ι → ℝ) (i : ι) : ℝ :=
  ∑ k ∈ range 11, (∑ b, v k b i ^ 2) * x i ^ (20-k) * (1-x i)^k

def effectiveMass (x : ι → ℝ) (v : ℕ → β → ι → ℝ) (i : ι) : ℝ :=
  ∑ k ∈ range 11, x i ^ 3 * ((1-x i) / x i)^k * (∑ b, v k b i ^ 2)

theorem compKernel_diag (x : ι → ℝ) (U : ι → α → ℂ)
    (v : ℕ → β → ι → ℝ) (hs : CovSecond U x) (hv : Neutralizes v) (i : ι) :
    compKernel x U v i i = (diagMass x v i : ℂ) := by
  unfold compKernel diagMass
  simp only [hs i]
  rw [← cov_replace _ _ (hv.zero i i) (hv.one i i)]
  simp only [innerGram, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_sub, Complex.ofReal_one, sq]

theorem diagMass_eq (x : ι → ℝ) (v : ℕ → β → ι → ℝ) (i : ι) :
    diagMass x v i = x i^17 * effectiveMass x v i := by
  unfold diagMass effectiveMass
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  by_cases h : x i = 0
  · simp [h, show 20-k ≠ 0 by omega]
  rw [div_pow, ← mul_assoc, ← mul_assoc, ← pow_add]
  rw [show 17 + 3 = 20-k + k by omega, pow_add]
  field_simp

theorem diagMass_le (x : ι → ℝ) (v : ℕ → β → ι → ℝ) (g : ι → ℝ)
    (i : ι) (B : ℝ) (hB : 0 ≤ B) (hx : 0 ≤ x i)
    (hg : 0 ≤ g i) (hcap : x i^7 * g i ≤ 1)
    (hm : 0 < x i → effectiveMass x v i ≤ B) :
    g i^2 * diagMass x v i ≤ B * (x i^10 * g i) := by
  rw [diagMass_eq]
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  calc
    _ = (x i^7 * g i) * effectiveMass x v i * (x i^10 * g i) := by ring
    _ ≤ 1 * B * (x i^10 * g i) :=
      mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (hm h) (by positivity : 0 ≤ x i^7 * g i)).trans
          (mul_le_mul_of_nonneg_right hcap hB))
        (by positivity)
    _ = _ := by ring

end
end GBLin.CP

end

/- CovEval -/
section

/-! Summing the finite covariance inequality with nonnegative weights.
An orthogonal system evaluates the contribution of the comparison measure
exactly, leaving an error against the difference of the two weights. -/

namespace GBLin.CP
open scoped BigOperators ComplexConjugate
open Finset
open scoped Classical

noncomputable section
variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]

variable {τ : Type} [Fintype τ]

def evalSum (F : τ → ι → ℂ) (w : ι → ℂ) (K : ι → ι → ℂ) (W : τ → ℝ) : ℂ :=
  ∑ t, (W t : ℂ) * ∑ i, ∑ j, (w i * F t i) * conj (w j * F t j) * K i j

def sysTest (F : τ → ι → ℂ) (w : ι → ℂ) (x : ι → ℝ) (t : τ) : ℂ :=
  ∑ i, w i * F t i * (x i : ℂ)^10

def OrthSys (F : τ → ι → ℂ) (T : ℝ) : Prop :=
  ∀ i j, (∑ t, F t i * conj (F t j)) = if i = j then (T : ℂ) else 0

theorem evalSum_rewrite (F : τ → ι → ℂ) (w : ι → ℂ) (K : ι → ι → ℂ)
    (W : τ → ℝ) :
    evalSum F w K W =
      ∑ i, ∑ j, w i * conj (w j) * K i j *
        ∑ t, (W t : ℂ) * F t i * conj (F t j) := by
  simp only [evalSum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun t _ => ?_
  rw [map_mul]
  ring

theorem evalSum_sub (F : τ → ι → ℂ) (w : ι → ℂ) (K : ι → ι → ℂ)
    (W Z : τ → ℝ) :
    evalSum F w K (W - Z) = evalSum F w K W - evalSum F w K Z := by
  simp only [evalSum, Pi.sub_apply, Complex.ofReal_sub, sub_mul, sum_sub_distrib]

theorem evalSum_orth (F : τ → ι → ℂ) (T : ℝ) (w : ι → ℂ)
    (K : ι → ι → ℂ) (ho : OrthSys F T) :
    evalSum F w K 1 = ∑ i, ((‖w i‖^2 : ℝ) : ℂ) * K i i * (T : ℂ) := by
  unfold OrthSys at ho
  rw [evalSum_rewrite]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.one_apply, Complex.ofReal_one, one_mul, ho, mul_ite, mul_zero,
    sum_ite_eq, mem_univ, ite_true, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem eval_comparison [Nonempty α] (F : τ → ι → ℂ) (T : ℝ) (w : ι → ℂ)
    (x : ι → ℝ) (U : ι → α → ℂ) (v : ℕ → β → ι → ℝ) (W : τ → ℝ)
    (hm : CovMean U x) (hs : CovSecond U x) (hv : Neutralizes v)
    (ho : OrthSys F T) (hw : ∀ t, 0 ≤ W t) :
    ∑ t, W t * ‖sysTest F w x t‖ ^ 2 ≤
      (∑ i, ‖w i‖^2 * diagMass x v i * T) +
        (evalSum F w (compKernel x U v) (W - 1)).re := by
  rw [evalSum_sub, evalSum_orth _ _ _ _ ho, Complex.sub_re, Complex.re_sum]
  simp only [compKernel_diag _ _ _ hs hv, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [add_comm, sub_add_cancel]
  unfold evalSum
  rw [Complex.re_sum]
  refine sum_le_sum fun t _ => ?_
  rw [Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left
    (kernel_comparison x U v (fun i => w i * F t i) hm hv) (hw t)

end
end GBLin.CP

end

/- CovSieve -/
section

/-! The scalar Cauchy–Schwarz step and the resulting quadratic bound. -/

namespace GBLin.CP
open scoped BigOperators ComplexConjugate
open Finset

theorem cov_sieve {ι : Type} [Fintype ι]
    (w X s : ι → ℝ) (f : ι → ℂ) (c : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hX : ∀ i, 0 ≤ X i)
    (hs : ∀ i, 0 ≤ s i) (hu : ∀ i, s i ≤ c * X i) :
    ‖∑ i, ((w i * (s i - X i) : ℝ) : ℂ) * f i‖ ^ 2 ≤
       (∑ i, w i * ((c - 2) * s i + X i)) * ∑ i, w i * X i * ‖f i‖^2 := by
  have hsq (i : ι) : (s i - X i)^2 ≤ ((c - 2) * s i + X i) * X i := by
    linarith only [mul_le_mul_of_nonneg_right (hu i) (hs i)]
  have hpos (i : ι) : 0 ≤ (c - 2) * s i + X i := by
    rcases (hX i).eq_or_lt with hz | hp
    · have hzero : s i = 0 := le_antisymm (by simpa [← hz] using hu i) (hs i)
      simp [hzero, ← hz]
    · exact nonneg_of_mul_nonneg_left ((sq_nonneg _).trans (hsq i)) hp
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun i _ => mul_nonneg (hw i) (hpos i))
    (fun i _ => mul_nonneg (mul_nonneg (hw i) (hX i)) (sq_nonneg _)) ?_
  intro i _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
  calc
    _ ≤ w i ^ 2 * (((c - 2) * s i + X i) * X i) * ‖f i‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hsq i) (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

theorem cov_budget (A B D E α β : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hE : 0 ≤ E) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hAB : A ≤ D + E) (hCS : D^2 ≤ α * B) (hBnd : B ≤ β * A + E) :
    A ≤ α * β + E + Real.sqrt (α * (β + 1) * E) := by
  have hD : D ^ 2 ≤ α * (β * (D + E) + E) :=
    hCS.trans (mul_le_mul le_rfl
      (hBnd.trans (add_le_add_left (mul_le_mul le_rfl hAB hA hβ) E)) hB hα)
  by_cases h : D ≤ α * β
  · linarith only [hAB, h, Real.sqrt_nonneg (α * (β + 1) * E)]
  have hs : D - α * β ≤ Real.sqrt (α * (β + 1) * E) := by
    apply (Real.le_sqrt (sub_nonneg.mpr (le_of_not_ge h)) (by positivity)).mpr
    linarith only [hD, mul_nonneg (mul_nonneg hα hβ) (sub_nonneg.mpr (le_of_not_ge h))]
  linarith only [hAB, hs]

end GBLin.CP

end

/- CovSlice -/
section

/-! A finite comparison on a single residue class. The three error terms
are a high-frequency estimate, a weight replacement after at least two
shifts, and a linear test of the comparison weight. -/

namespace GBLin.CP
open scoped BigOperators ComplexConjugate
open Finset

noncomputable section
variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]

variable {τ : Type} [Fintype τ]

def testMass (r : ι → ℂ) (x g : ι → ℝ) (T : ℝ) : ℝ :=
  ∑ i, ‖r i‖ ^ 2 * (x i ^ 10 * g i) * T

def testCoeffs (r : ι → ℂ) (g : ι → ℝ) : ι → ℂ :=
  fun i => r i * (g i : ℂ)

def upperTail (r : ι → ℂ) (x g : ι → ℝ) (T : ℝ)
    (v : ℕ → β → ι → ℝ) (u : ℝ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => u < x i), ‖testCoeffs r g i‖^2 * diagMass x v i * T

theorem growth_control (T : ℝ) (r : ι → ℂ) (x g : ι → ℝ)
    (v : ℕ → β → ι → ℝ) (u B : ℝ)
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hx : ∀ i, 0 ≤ x i)
    (hg : ∀ i, 0 ≤ g i) (hcap : ∀ i, x i^7 * g i ≤ 1)
    (hb : ∀ i, 0 < x i → x i ≤ u → effectiveMass x v i ≤ B) :
    ∑ i, ‖testCoeffs r g i‖^2 * diagMass x v i * T ≤
      B * testMass r x g T + upperTail r x g T v u := by
  unfold testMass upperTail
  rw [mul_sum, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split_ifs with h
  · exact le_add_of_nonneg_left (by have := hx i; have := hg i; positivity)
  rw [add_zero, testCoeffs, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have ht := diagMass_le x v g i B hB (hx i) (hg i) (hcap i)
    (fun hp => hb i hp (le_of_not_gt h))
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (sq_nonneg ‖r i‖)) hT]

theorem energy_comparison [Nonempty α] (F : τ → ι → ℂ) (T : ℝ) (r : ι → ℂ)
    (x g : ι → ℝ) (U : ι → α → ℂ) (v : ℕ → β → ι → ℝ) (X : τ → ℝ) (u B : ℝ)
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hx : ∀ i, 0 ≤ x i)
    (hg : ∀ i, 0 ≤ g i) (hcap : ∀ i, x i^7 * g i ≤ 1)
    (hb : ∀ i, 0 < x i → x i ≤ u → effectiveMass x v i ≤ B)
    (hm : CovMean U x) (hs : CovSecond U x) (hv : Neutralizes v)
    (ho : OrthSys F T) (hw : ∀ t, 0 ≤ X t) :
    ∑ t, X t * ‖sysTest F (testCoeffs r g) x t‖ ^ 2 ≤
      B * testMass r x g T + upperTail r x g T v u +
      (evalSum F (testCoeffs r g) (compKernel x U v) (X - 1)).re :=
  (eval_comparison F T _ x U v X hm hs hv ho hw).trans
    (add_le_add_left (growth_control T r x g v u B hT hB hx hg hcap hb) _)

end
end GBLin.CP

end

/- CovPairing -/
section

/-! Evaluation of the linear test using an orthogonal expansion, and a
dimension-free mass bound with explicit error terms. -/

namespace GBLin.CP
open scoped BigOperators ComplexConjugate
open Finset

noncomputable section
variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]

variable {τ : Type} [Fintype τ]

def linearTest (Y : τ → ℝ) (f : τ → ℂ) : ℂ := ∑ t, (Y t : ℂ) * conj (f t)

theorem orth_pairing (F : τ → ι → ℂ) (T : ℝ) (r w : ι → ℂ)
    (ho : OrthSys F T) :
    ∑ t, (∑ i, r i * F t i) * conj (∑ j, w j * F t j) =
      ∑ i, r i * conj (w i) * (T : ℂ) := by
  classical
  unfold OrthSys at ho
  simp only [map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_eq_single i]
  · simp_rw [show ∀ t, r i * F t i * (conj (w i) * conj (F t i)) =
        r i * conj (w i) * (F t i * conj (F t i)) by intro; ring]
    rw [← mul_sum, ho, ite_eq_left rfl]
  · intro j _ hji
    simp_rw [show ∀ t, r j * F t j * (conj (w i) * conj (F t i)) =
        r j * conj (w i) * (F t j * conj (F t i)) by intro; ring]
    rw [← mul_sum, ho, ite_eq_right hji, mul_zero]
  · simp

theorem linearTest_eq (F : τ → ι → ℂ) (T : ℝ) (r : ι → ℂ) (x g : ι → ℝ)
    (Y : τ → ℝ) (ho : OrthSys F T) (hy : ∀ t, (Y t : ℂ) = ∑ i, r i * F t i) :
    linearTest Y (sysTest F (testCoeffs r g) x) = (testMass r x g T : ℂ) := by
  let w := fun i => r i * ((x i ^ 10 * g i : ℝ) : ℂ)
  have h (t : τ) : sysTest F (testCoeffs r g) x t = ∑ i, w i * F t i := by
    unfold sysTest testCoeffs
    refine sum_congr rfl fun i _ => ?_
    simp only [w, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  unfold linearTest testMass
  simp only [hy, h, orth_pairing F T r w ho, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  change r i * conj (r i * _) * _ = _
  rw [map_mul, Complex.conj_ofReal, ← mul_assoc, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, ← Complex.ofReal_mul]

theorem linearTest_triangle (s X I : τ → ℝ) (f : τ → ℂ) :
    ‖linearTest (s - I) f‖ ≤ ‖linearTest (s - X) f‖ + ‖linearTest (X - I) f‖ := by
  have e : linearTest (s - I) f = linearTest (s - X) f + linearTest (X - I) f := by
    unfold linearTest
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    simp only [Pi.sub_apply, Complex.ofReal_sub]
    ring
  rw [e]
  exact norm_add_le _ _

theorem linearTest_cs (c : ℝ) (s X : τ → ℝ) (f : τ → ℂ) (hs : ∀ t, 0 ≤ s t)
    (hx : ∀ t, 0 ≤ X t) (hu : ∀ t, s t ≤ c * X t) :
    ‖linearTest (s - X) f‖ ^ 2 ≤
      (∑ t, ((c - 2) * s t + X t)) * ∑ t, X t * ‖f t‖ ^ 2 := by
  simpa only [one_mul, linearTest, Pi.sub_apply, RCLike.norm_conj] using
    (cov_sieve (fun _ => 1) X s (fun t => conj (f t)) c (fun _ => zero_le_one) hx hs hu)

end
end GBLin.CP

end

/- CovTransfer -/
section

/-! Explicit finite transfer for the third moment on one residue class.
The mass parameter α can be taken arbitrarily close to c−1 if both
positive measures have normalized mean tending to one. -/

namespace GBLin.CP
open scoped BigOperators ComplexConjugate
open Finset

noncomputable section
variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]

variable {τ : Type} [Fintype τ]

theorem slice_transfer [Nonempty α]
    (F : τ → ι → ℂ) (T : ℝ) (r : ι → ℂ)
    (x g : ι → ℝ) (U : ι → α → ℂ) (v : ℕ → β → ι → ℝ)
    (s X I : τ → ℝ) (u B c m A E : ℝ)
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hm : 0 ≤ m) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hx : ∀ i, 0 ≤ x i) (hg : ∀ i, 0 ≤ g i) (hcap : ∀ i, x i^7 * g i ≤ 1)
    (hb : ∀ i, 0 < x i → x i ≤ u → effectiveMass x v i ≤ B)
    (hmn : CovMean U x) (hsq : CovSecond U x) (hv : Neutralizes v)
    (ho : OrthSys F T) (hy : ∀ t, ((s - I) t : ℂ) = ∑ i, r i * F t i)
    (hs : ∀ t, 0 ≤ s t) (hw : ∀ t, 0 ≤ X t) (hu : ∀ t, s t ≤ c * X t)
    (ha : m * ∑ t, ((c - 2) * s t + X t) ≤ A)
    (he : m * ‖linearTest (X - I) (sysTest F (testCoeffs r g) x)‖ ≤ E)
    (he' : m * (upperTail r x g T v u +
      (evalSum F (testCoeffs r g) (compKernel x U v) (X - 1)).re) ≤ E) :
    m * testMass r x g T ≤ A * B + E + Real.sqrt (A * (B + 1) * E) := by
  let f := sysTest F (testCoeffs r g) x
  let Y := ∑ t, X t * ‖f t‖ ^ 2
  have hpos : 0 ≤ Y := sum_nonneg fun t _ => mul_nonneg (hw t) (sq_nonneg _)
  have htm : 0 ≤ testMass r x g T := by
    unfold testMass
    exact sum_nonneg (fun i _ => mul_nonneg
      (mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg (hx i) _) (hg i))) hT)
  apply cov_budget _ (m * Y) (m * ‖linearTest (s - X) f‖) E A B
    (mul_nonneg hm htm) (mul_nonneg hm hpos) hE hA hB
  · have hl := linearTest_triangle s X I f
    rw [show linearTest (s - I) f = _ from linearTest_eq F T r x g _ ho hy,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htm] at hl
    exact (mul_le_mul_of_nonneg_left hl hm).trans (by
      rw [mul_add]
      exact add_le_add_right he _)
  · have h := linearTest_cs c s X f hs hw hu
    calc
      _ ≤ m^2 * ((∑ t, ((c - 2) * s t + X t)) * Y) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left h (sq_nonneg m)
      _ = (m * ∑ t, ((c - 2) * s t + X t)) * (m * Y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ha (mul_nonneg hm hpos)
  · have hl : Y ≤ _ := energy_comparison F T r x g U v X u B hT hB hx hg hcap hb
      hmn hsq hv ho hw
    linarith only [mul_le_mul_of_nonneg_left hl hm, he']

end
end GBLin.CP

end

/- NeutralPoly -/
section

/-! # Integer coefficient lists, real evaluation, Gram forms and Bernstein bounds

Generic, kernel-friendly tools for the finite `M6even` certificate (team c18,
round29 `minor/psd.md` §3).  Polynomials are coefficient lists in ascending
order.  Every arithmetic operation is structurally recursive, so finite
identities reduce in the kernel with `decide +kernel`; the lemmas below transfer
them to real evaluation. -/

namespace GBLin.Neutral

open Finset

/-! ## List arithmetic -/

/-- Sum of coefficient lists. -/
def padd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

/-- Scalar multiple of a coefficient list. -/
def psmul (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => (c * a) :: psmul c p

/-- Product of coefficient lists. -/
def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => padd (psmul a q) (0 :: pmul p q)

/-- Power of a coefficient list. -/
def ppow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => pmul p (ppow p n)

/-- `x ^ m` as a coefficient list. -/
def xpow (m : ℕ) : List ℤ := List.replicate m 0 ++ [1]

/-- All coefficients vanish. -/
def pzero : List ℤ → Bool
  | [] => true
  | a :: p => a == 0 && pzero p

/-- All coefficients are nonnegative. -/
def pnonneg : List ℤ → Bool
  | [] => true
  | a :: p => decide (0 ≤ a) && pnonneg p

/-- Indexed sum of coefficient lists over `0, …, n - 1`. -/
def lsum (f : ℕ → List ℤ) : ℕ → List ℤ
  | 0 => []
  | n + 1 => padd (lsum f n) (f n)

/-- Indexed sum over `0, …, n - 1` in an additive monoid, by plain recursion. -/
def rsum {α : Type} [Add α] [Zero α] (f : ℕ → α) : ℕ → α
  | 0 => 0
  | n + 1 => rsum f n + f n

/-- Entry of a matrix stored as a list of rows; missing entries are zero. -/
def ent {α : Type} [Zero α] (M : List (List α)) (j l : ℕ) : α := (M.getD j []).getD l 0

/-- Bernstein-type sum `∑ᵢ cᵢ (N x - A)^(i₀+i) (B - N x)^(n-(i₀+i))`. -/
def bernAux (A B N : ℤ) (n : ℕ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | i, c :: cs => padd (psmul c (pmul (ppow [-A, N] i) (ppow [B, -N] (n - i))))
      (bernAux A B N n (i + 1) cs)

/-! ## Real evaluation -/

/-- Horner evaluation of a coefficient list at a real point. -/
noncomputable def pe : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => (a : ℝ) + x * pe p x

@[simp] theorem pe_nil (x : ℝ) : pe [] x = 0 := rfl

@[simp] theorem pe_cons (a : ℤ) (p : List ℤ) (x : ℝ) : pe (a :: p) x = a + x * pe p x := rfl

theorem pe_padd (p q : List ℤ) (x : ℝ) : pe (padd p q) x = pe p x + pe q x := by
  induction p generalizing q with
  | nil => simp [padd]
  | cons a p ih =>
    cases q with
    | nil => simp [padd]
    | cons b q =>
      simp only [padd, pe_cons, ih]
      push_cast
      ring

theorem pe_psmul (c : ℤ) (p : List ℤ) (x : ℝ) : pe (psmul c p) x = c * pe p x := by
  induction p with
  | nil => simp [psmul]
  | cons a p ih =>
    simp only [psmul, pe_cons, ih]
    push_cast
    ring

theorem pe_pmul (p q : List ℤ) (x : ℝ) : pe (pmul p q) x = pe p x * pe q x := by
  induction p with
  | nil => simp [pmul]
  | cons a p ih =>
    simp only [pmul, pe_padd, pe_psmul, pe_cons, ih]
    push_cast
    ring

theorem pe_ppow (p : List ℤ) (n : ℕ) (x : ℝ) : pe (ppow p n) x = pe p x ^ n := by
  induction n with
  | zero => simp [ppow]
  | succ n ih =>
    simp only [ppow, pe_pmul, ih]
    ring

theorem pe_xpow (m : ℕ) (x : ℝ) : pe (xpow m) x = x ^ m := by
  induction m with
  | zero => simp [xpow]
  | succ m ih =>
    simp only [xpow, List.replicate_succ, List.cons_append, pe_cons] at ih ⊢
    rw [ih]
    push_cast
    ring

theorem pe_of_pzero {p : List ℤ} (h : pzero p = true) (x : ℝ) : pe p x = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [pzero, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, ih h.2]

/-- Two lists evaluate equally when their difference is the zero list. -/
theorem pe_eq_of_pzero {p q : List ℤ} (h : pzero (padd p (psmul (-1) q)) = true) (x : ℝ) :
    pe p x = pe q x := by
  have h0 := pe_of_pzero h x
  rw [pe_padd, pe_psmul] at h0
  push_cast at h0
  linarith

/-- Leading zero coefficients factor out a power of `x`. -/
theorem pe_eq_pow_mul_drop (m : ℕ) :
    ∀ (p : List ℤ), pzero (p.take m) = true → ∀ x : ℝ, pe p x = x ^ m * pe (p.drop m) x := by
  induction m with
  | zero => intro p _ x; simp
  | succ m ih =>
    intro p hp x
    cases p with
    | nil => simp
    | cons a p =>
      simp only [List.take_succ_cons, pzero, Bool.and_eq_true, beq_iff_eq] at hp
      simp only [pe_cons, List.drop_succ_cons, hp.1, ih p hp.2 x]
      push_cast
      ring

theorem pe_lsum (f : ℕ → List ℤ) (n : ℕ) (x : ℝ) :
    pe (lsum f n) x = ∑ i ∈ range n, pe (f i) x := by
  induction n with
  | zero => simp [lsum]
  | succ n ih => rw [lsum, pe_padd, ih, sum_range_succ]

theorem rsum_eq {α : Type} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    rsum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [rsum]
  | succ n ih => rw [rsum, ih, sum_range_succ]

/-! ## Bernstein-type nonnegativity -/

theorem pe_bernAux_nonneg (A B N : ℤ) (n : ℕ) {x : ℝ} (hA : (A : ℝ) ≤ N * x)
    (hB : (N : ℝ) * x ≤ B) : ∀ (cs : List ℤ) (i : ℕ), pnonneg cs = true →
      0 ≤ pe (bernAux A B N n i cs) x := by
  intro cs
  induction cs with
  | nil => intro i _; simp [bernAux]
  | cons c cs ih =>
    intro i h
    simp only [pnonneg, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [bernAux, pe_padd, pe_psmul, pe_pmul, pe_ppow, pe_ppow]
    have h1 : 0 ≤ pe [-A, N] x := by simp; linarith
    have h2 : 0 ≤ pe [B, -N] x := by simp; linarith
    have hc : (0 : ℝ) ≤ c := by exact_mod_cast h.1
    have := ih (i + 1) h.2
    positivity

/-- Certificate form of a Bernstein bound on `[A / N, B / N]`:
`S · q = ∑ᵢ cᵢ (N x - A)^i (B - N x)^(n-i)` with `S > 0` and every `cᵢ ≥ 0`. -/
theorem pe_nonneg_of_bern {q cs : List ℤ} {A B N S : ℤ} {n : ℕ} (hS : 0 < S)
    (hc : pnonneg cs = true)
    (h : pzero (padd (psmul S q) (psmul (-1) (bernAux A B N n 0 cs))) = true)
    {x : ℝ} (hA : (A : ℝ) ≤ N * x) (hB : (N : ℝ) * x ≤ B) : 0 ≤ pe q x := by
  have e := pe_eq_of_pzero h x
  rw [pe_psmul] at e
  have hb := pe_bernAux_nonneg A B N n hA hB cs 0 hc
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  rw [← e] at hb
  exact nonneg_of_mul_nonneg_right (by linarith) hS'

/-! ## Polynomials -/

/-- The real polynomial with the given integer coefficient list. -/
noncomputable def toPoly : List ℤ → Polynomial ℝ
  | [] => 0
  | a :: p => Polynomial.C (a : ℝ) + Polynomial.X * toPoly p

@[simp] theorem eval_toPoly (p : List ℤ) (x : ℝ) : (toPoly p).eval x = pe p x := by
  induction p with
  | nil => simp [toPoly]
  | cons a p ih => simp [toPoly, ih]

/-! ## Gram forms -/

/-- A weighted Gram decomposition of a matrix gives the bilinear form. -/
theorem gram_bilin (m r : ℕ) (w : ℕ → ℝ) (c : ℕ → ℕ → ℝ) (M : ℕ → ℕ → ℝ)
    (hM : ∀ j < m, ∀ l < m, M j l = ∑ i ∈ range r, w i * c i j * c i l) (f g : ℕ → ℝ) :
    ∑ i ∈ range r, w i * (∑ j ∈ range m, c i j * f j) * (∑ l ∈ range m, c i l * g l) =
      ∑ j ∈ range m, ∑ l ∈ range m, M j l * f j * g l := by
  have hR : ∑ j ∈ range m, ∑ l ∈ range m, M j l * f j * g l =
      ∑ j ∈ range m, ∑ l ∈ range m, ∑ i ∈ range r, w i * c i j * c i l * f j * g l := by
    refine sum_congr rfl fun j hj => sum_congr rfl fun l hl => ?_
    rw [hM j (mem_range.1 hj) l (mem_range.1 hl), sum_mul, sum_mul]
  rw [hR]
  have hL : ∑ i ∈ range r, w i * (∑ j ∈ range m, c i j * f j) * (∑ l ∈ range m, c i l * g l) =
      ∑ i ∈ range r, ∑ j ∈ range m, ∑ l ∈ range m, w i * c i j * c i l * f j * g l := by
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    ring
  rw [hL, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]

/-- A Gram form with square-root weights. -/
theorem sqrt_weight_mul {w a b : ℝ} (hw : 0 ≤ w) :
    (Real.sqrt w * a) * (Real.sqrt w * b) = w * a * b := by
  have := Real.mul_self_sqrt hw
  calc (Real.sqrt w * a) * (Real.sqrt w * b) = (Real.sqrt w * Real.sqrt w) * a * b := by ring
    _ = w * a * b := by rw [this]

end GBLin.Neutral

end

/- NeutralData -/
section

/-! # Data and kernel checks for the `M6even` certificate

Team c18.  Source: round29 `minor/psd.md` §3 and `minor/exact_psd.py`
(dictionary `M6even`, denominator `D = 10^9`, `n = 6`).  The basis is
`F_j(x) = C(6,j) (2x)^j (1-2x)^(6-j)`.  `Jd 0` is `H`; `Jd k` for `k = 1, 2, 3, 4, 10`
are the integer matrices `D · M_k` (corner blocks padded by zero rows and columns);
`M_0 = J + H / D` adds the all-ones block.  Each `Jd k` has the exact weighted Gram
decomposition `Jd k = ∑ᵢ (Wd k)ᵢ (Cd k)ᵢ (Cd k)ᵢᵀ` with nonnegative rational
weights (fraction-free LDLᵀ).  The bound polynomial is checked by four
degree-15 Bernstein certificates on `[s · 5221/40000, (s+1) · 5221/40000]`. -/

namespace GBLin.Neutral

/-- Coefficient lists of the degree-6 Bernstein basis on `[0, 1/2]`. -/
def Fl : ℕ → List ℤ
  | 0 => [1, -12, 60, -160, 240, -192, 64]
  | 1 => [0, 12, -120, 480, -960, 960, -384]
  | 2 => [0, 0, 60, -480, 1440, -1920, 960]
  | 3 => [0, 0, 0, 160, -960, 1920, -1280]
  | 4 => [0, 0, 0, 0, 240, -960, 960]
  | 5 => [0, 0, 0, 0, 0, 192, -384]
  | 6 => [0, 0, 0, 0, 0, 0, 64]
  | _ => []

/-- Integer matrix `Jd 0` of the certificate. -/
def Hm : List (List ℤ) := [
    [1038126991, -455866087, 798749845, -234209569, -5038961, -78964750, -42459215],
    [-455866087, 1181284624, -600254814, 554470313, -259075095, -15263695, -18482013],
    [798749845, -600254814, 900089373, -399854828, 131156188, -50732269, -40149811],
    [-234209569, 554470313, -399854828, 380615507, -99163006, 73057570, -2705467],
    [-5038961, -259075095, 131156188, -99163006, 223880343, 116999812, -3419860],
    [-78964750, -15263695, -50732269, 73057570, 116999812, 120338175, -499229],
    [-42459215, -18482013, -40149811, -2705467, -3419860, -499229, 5034114]]

/-- Integer matrix `Jd 1` of the certificate. -/
def J1m : List (List ℤ) := [
    [4376904347, 1337312397, 3839715659, 1654437931, 2008329168, 1899643144, 1704332021],
    [1337312397, 4621853951, 955815674, 3226894322, 1426953584, 1979039370, 1722723720],
    [3839715659, 955815674, 3997444453, 1207069380, 2179174524, 1843945170, 1643150867],
    [1654437931, 3226894322, 1207069380, 2695282064, 1523968820, 1935726051, 1624828443],
    [2008329168, 1426953584, 2179174524, 1523968820, 1968608852, 1812452545, 1501943510],
    [1899643144, 1979039370, 1843945170, 1935726051, 1812452545, 1878349685, 1553187558],
    [1704332021, 1722723720, 1643150867, 1624828443, 1501943510, 1553187558, 1300776733]]

/-- Integer matrix `Jd 2` of the certificate. -/
def J2m : List (List ℤ) := [
    [2639427721, 1042223055, 2283181783, 1011504569, 1031775219, 1036180538, 536041687],
    [1042223055, 2703984245, 715834767, 1808273659, 655486876, 1027775872, 527801954],
    [2283181783, 715834767, 2313855512, 636163807, 1026511655, 886106253, 461504411],
    [1011504569, 1808273659, 636163807, 1337618371, 471559838, 775639869, 396433946],
    [1031775219, 655486876, 1026511655, 471559838, 516258679, 482551513, 251718937],
    [1036180538, 1027775872, 886106253, 775639869, 482551513, 584697040, 301023352],
    [536041687, 527801954, 461504411, 396433946, 251718937, 301023352, 155119642]]

/-- Integer matrix `Jd 3` of the certificate. -/
def J3m : List (List ℤ) := [
    [300650365, 249044571, 242215969, 122857069, 18407090, 57572644, -210749549],
    [249044571, 267545133, 163203256, 153745604, -6187380, 57378854, -186495304],
    [242215969, 163203256, 235735157, 51700162, 40124490, 37447920, -167043023],
    [122857069, 153745604, 51700162, 111852578, -25438808, 36331865, -92439305],
    [18407090, -6187380, 40124490, -25438808, 22151562, -4521641, -11992372],
    [57572644, 57378854, 37447920, 36331865, -4521641, 14501895, -41357726],
    [-210749549, -186495304, -167043023, -92439305, -11992372, -41357726, 151339509]]

/-- Integer matrix `Jd 4` of the certificate. -/
def J4m : List (List ℤ) := [
    [0, 0, 0, 0, 0, 0, 0],
    [0, 4130215, 3438977, 17895954, 24354423, 23906047, 26908475],
    [0, 3438977, 19234725, 22460563, 61631171, 46019106, 54753244],
    [0, 17895954, 22460563, 88900764, 126133180, 123360477, 138660659],
    [0, 24354423, 61631171, 126133180, 250611290, 208335199, 242332015],
    [0, 23906047, 46019106, 123360477, 208335199, 187617060, 214331569],
    [0, 26908475, 54753244, 138660659, 242332015, 214331569, 245844814]]

/-- Integer matrix `Jd 10` of the certificate. -/
def J10m : List (List ℤ) := [
    [0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 10102, 44380, -679954],
    [0, 0, 0, 0, 44380, 199305, -3025860],
    [0, 0, 0, 0, -679954, -3025860, 46117672]]

/-- The certificate matrices, indexed by `k`; zero for unused `k`. -/
def Jd : ℕ → List (List ℤ)
  | 0 => Hm
  | 1 => J1m
  | 2 => J2m
  | 3 => J3m
  | 4 => J4m
  | 10 => J10m
  | _ => []

/-- Gram weights for `Jd 0`. -/
def WHm : List ℚ := [
    (1 / 1038126991 : ℚ),
    (1 / 1057342267891041327752551665 : ℚ),
    (1 / 230364861382586687007942922035407755069296885 : ℚ),
    (1 / 3602845564698826724991346150250254723287380103453268637569391 : ℚ),
    (1 / 23898464632559945115931194415811594679013962179276451340524472198382256608215 : ℚ),
    (1 / 9564185845243577956751593361108266162226314065966918522161189663978950179349450011257148510 : ℚ),
    (3952870428544518386581631885286469758840754395960221 / 6374887555343288163613911739909421838716209577706 : ℚ)]

/-- Gram vectors for `Jd 0`. -/
def CHm : List (List ℤ) := [
    [1038126991, -455866087, 798749845, -234209569, -5038961, -78964750, -42459215],
    [0, 1018509562950994815, -259017757559078159, 468842397875531680, -271249940249004752, -51843005355324995, -38542392742454588],
    [0, 0, 226178398085075811162615179, -106737782854818330033192175, 69854457619288867394005097, -2725191017115927388108240, -17236066878805263805876702],
    [0, 0, 0, 15929220452536918993491357756534829, 11838908400451278355006150005741306, 17408458819384020407735531265608640, -719357245417753492806125990057714],
    [0, 0, 0, 0, 1500290909010166195113514760236791170994835, 747703761398306418189362482305270090494026, -94352493939533092600713253322582873982919],
    [0, 0, 0, 0, 0, 6374887555343288163613911739909421838716209577706, 908050922395714656473538933553634218311756399601],
    [0, 0, 0, 0, 0, 0, 1]]

/-- Gram weights for `Jd 1`. -/
def WJ1m : List ℚ := [
    (1 / 4376904347 : ℚ),
    (1 / 80714528963101745781810119636 : ℚ),
    (1 / 210086519407266648259860111956916644327881106220 : ℚ),
    (1 / 9634888610423462831943698737629267429740527693532625048241705 : ℚ),
    (1 / 47853513073623919697711703566820802084528053253051884059461026486604378205822964 : ℚ),
    (1 / 3769161625517684429634609941005225399245027897365450382854888547611804816197868179179269104021900 : ℚ),
    (15927011571198195960733719491455782106735898906254749093 / 5395716545198085350362067944296736402203736998770075 : ℚ)]

/-- Gram vectors for `Jd 1`. -/
def CJ1m : List (List ℤ) := [
    [4376904347, 1337312397, 3839715659, 1654437931, 2008329168, 1899643144, 1704332021],
    [0, 18441008202161139388, -951385573274389745, 11911307430078087127, 3559875851153733952, 6121649695089885222, 5260972598460646503],
    [0, 0, 11392355401840024141350854565, -1916316880901295778389149631, 8469828735519665888053882384, 4602990755938844126761812746, 3872744311445823565462038045],
    [0, 0, 0, 53281166277400328134312538526074891, 57278331088321502402376805820742776, 64424557040625265803931331987739729, 43318052992966684600803553008497275],
    [0, 0, 0, 0, 99792429101457406992624046682773231647404156, 49029186776591837099468105068873045868714995, 35595127840497816966043344121983570477178134],
    [0, 0, 0, 0, 0, 5395716545198085350362067944296736402203736998770075, 2445573002917416400069807193427693162095873272955338],
    [0, 0, 0, 0, 0, 0, 1]]

/-- Gram weights for `Jd 2`. -/
def WJ2m : List ℚ := [
    (1 / 2639427721 : ℚ),
    (1 / 15970496370725448941005749020 : ℚ),
    (1 / 2963618400621814629213799841550206923020069280 : ℚ),
    (1 / 8666990742038956597651845780259519570481618373454899898191072 : ℚ),
    (1 / 5988402225127664082495230858503249852054283195782714586506818352284304096104 : ℚ),
    (1 / 2973510204371884964443610656592990055441607964766494584907088118743505569162367916823394 : ℚ),
    (7442952739070208930683075832337624315711509232685 / 8786444316100114674273741368165580844733458993 : ℚ)]

/-- Gram vectors for `Jd 2`. -/
def CJ2m : List (List ℤ) := [
    [2639427721, 1042223055, 2283181783, 1011504569, 1031775219, 1036180538, 536041687],
    [0, 6050742077026722620, -490190565323231058, 3718594240669062844, 654770310446615551, 1632808881685844122, 834420103953073049],
    [0, 0, 979588408461168008505725488, -377204395782294976344974644, 466189301586472059345396779, 120701924896094621777517868, 70866394238197206167241301],
    [0, 0, 0, 17695168026036367507283028543575988, -8310820851322571944949432690279999, 6721339392418918853977986063986780, 2811171927323570620256920499371215],
    [0, 0, 0, 0, 169210097816433036892085758627996948371329, -70262351865753718125362991305868194299970, -17218035099439116237706529272493808887949],
    [0, 0, 0, 0, 0, 8786444316100114674273741368165580844733458993, 2242958174452575312833719145034887408525297392],
    [0, 0, 0, 0, 0, 0, 1]]

/-- Gram weights for `Jd 3`. -/
def WJ3m : List ℚ := [
    (1 / 300650365 : ℚ),
    (1 / 5536279108295047612668960 : ℚ),
    (1 / 6006448504133329591933706669890471107552 : ℚ),
    (1 / 421541368447792247535927247767024680237460043732300811 : ℚ),
    (1 / 1498488223164368072902127115929110382872389882368756192325000230294 : ℚ),
    (1 / 527775901909219749753999016764567684080991725397666415151822482057849016474 : ℚ),
    (266994841477084008105488657668165695720047901 / 131544516649838318645050980366697524708943 : ℚ)]

/-- Gram vectors for `Jd 3`. -/
def CJ3m : List (List ℤ) := [
    [300650365, 249044571, 242215969, 122857069, 18407090, 57572644, -210749549],
    [0, 18414343545849504, -11255453603365859, 15626785916323061, -6444423887802090, 2912818972065986, -3583850199237481],
    [0, 0, 326183145718879098109763, -285580606921837449296885, 224530823653663872273450, -55483179220614469666178, -83616694884537854957879],
    [0, 0, 0, 1292345646856620916073273292697, -1335733481782338473924464148184, 634674427491739969714439693933, -58347194451470633667560513203],
    [0, 0, 0, 0, 1159510404054169892243172260429981702, -737568866252131388205001639023181353, -413905870666863974000344414841756918],
    [0, 0, 0, 0, 0, 7737912744108136390885351786276324982879, -218824329722425869044651987848260063620],
    [0, 0, 0, 0, 0, 0, 1]]

/-- Gram weights for `Jd 4`. -/
def WJ4m : List ℚ := [
    (1 / 4130215 : ℚ),
    (1 / 279272693587784489390 : ℚ),
    (1 / 35972706824766106956096744568806082 : ℚ),
    (1 / 638885610284741135475438447999832709224933187811 : ℚ),
    (1 / 2804249704589915536377467488681544835868080306165012561245 : ℚ),
    (27016830065129758160105959268151893 / 21016161139976857764016276452135 : ℚ)]

/-- Gram vectors for `Jd 4`. -/
def CJ4m : List (List ℤ) := [
    [0, 4130215, 3438977, 17895954, 24354423, 23906047, 26908475],
    [0, 0, 67616986909346, 31223180011987, 170795686386494, 107856456093871, 133605043037385],
    [0, 0, 0, 532006947795450643217, 102222271572026880126, 521907262970490386267, 482156489982557256661],
    [0, 0, 0, 0, 1200897117851896679542242483, -40186762939217020713100524, 310070124330998184583160792],
    [0, 0, 0, 0, 0, 7005387046658952588005425484045, 3289348582246156952639943141882],
    [0, 0, 0, 0, 0, 0, 1]]

/-- Gram weights for `Jd 10`. -/
def WJ10m : List ℚ := [
    (2 / 5051 : ℚ),
    (5 / 22120708021 : ℚ),
    (23662540094 / 4379471 : ℚ)]

/-- Gram vectors for `Jd 10`. -/
def CJ10m : List (List ℤ) := [
    [0, 0, 0, 0, 5051, 22190, -339977],
    [0, 0, 0, 0, 0, 4379471, -39087920],
    [0, 0, 0, 0, 0, 0, 1]]

/-- Gram weights, indexed by `k`. -/
def Wd : ℕ → List ℚ
  | 0 => WHm
  | 1 => WJ1m
  | 2 => WJ2m
  | 3 => WJ3m
  | 4 => WJ4m
  | 10 => WJ10m
  | _ => []

/-- Gram vectors, indexed by `k`. -/
def Cd : ℕ → List (List ℤ)
  | 0 => CHm
  | 1 => CJ1m
  | 2 => CJ2m
  | 3 => CJ3m
  | 4 => CJ4m
  | 10 => CJ10m
  | _ => []

/-- The scaled full matrices `D · M_k`; `M_0` includes the all-ones block. -/
def Mz (k j l : ℕ) : ℤ := ent (Jd k) j l + if k = 0 then 1000000000 else 0

/-- Exact weighted Gram decompositions. -/
theorem ldl_ok : ∀ k < 11, ∀ j < 7, ∀ l < 7,
    ((ent (Jd k) j l : ℤ) : ℚ) =
      rsum (fun i => (Wd k).getD i 0 * ((ent (Cd k) i j : ℤ) : ℚ) * ((ent (Cd k) i l : ℤ) : ℚ)) 7 := by
  decide +kernel

/-- The Gram weights are nonnegative. -/
theorem w_nonneg : ∀ k < 11, ∀ i < 7, (0 : ℚ) ≤ (Wd k).getD i 0 := by
  decide +kernel

/-- `∑ₖ (-1)^k M_k = 0`. -/
theorem lin0 : ∀ j < 7, ∀ l < 7, rsum (fun k => (-1 : ℤ) ^ k * Mz k j l) 11 = 0 := by
  decide +kernel

/-- `∑ₖ (-1)^k k M_k = 0`. -/
theorem lin1 : ∀ j < 7, ∀ l < 7, rsum (fun k => (-1 : ℤ) ^ k * (k : ℤ) * Mz k j l) 11 = 0 := by
  decide +kernel

/-- The basis is a partition of unity. -/
theorem Fl_sum : pzero (padd (lsum Fl 7) [-1]) = true := by
  decide +kernel

/-- `D · G_k(x, x)` as a coefficient list. -/
def qf (k : ℕ) : List ℤ :=
  lsum (fun j => lsum (fun l => psmul (Mz k j l) (pmul (Fl j) (Fl l))) 7) 7

/-- `x^(k-3)` divides `D · G_k(x, x)`. -/
theorem qf_low : ∀ k < 11, pzero ((qf k).take (k - 3)) = true := by
  decide +kernel

/-- `D · x^3 ((1-x)/x)^k G_k(x, x)` as a coefficient list. -/
def tk (k : ℕ) : List ℤ := pmul (xpow (3 - k)) (pmul (ppow [1, -1] k) ((qf k).drop (k - 3)))

/-- `368 · 10^6 - D · b(x)`, padded to degree 15. -/
def qc : List ℤ := [67349635, -1675563730, 34854305472, -666694152192, 9014704017280, -81996533073904, 514085661165696, -2276083792618368, 7197690302780672, -16196196003569920, 25359623386599424, -26271249834838016, 16183715979948032, -4486725939761152, 0, 0]

theorem qc_eq : pzero (padd qc (psmul (-1) (padd [368000000] (psmul (-1) (lsum tk 11))))) = true := by
  decide +kernel

/-- Scale `(5221 · 40000)^15` of the Bernstein certificates. -/
def bS : ℤ := 62691010197675978333160970913108960509729206301967211884156289024000000000000000000000000000000000000000000000000000000000000

/-- Bernstein coefficients on `[0/40000, 5221/40000]`. -/
def bc0 : List ℤ := [
    72316119930634240000000000000000000000000000000000000000000000000000000000000,
    849911288222084759552000000000000000000000000000000000000000000000000000000000,
    4943158686749244144253665280000000000000000000000000000000000000000000000000000,
    18231100183104886160403472580608000000000000000000000000000000000000000000000000,
    46672511161941647683509073238556672000000000000000000000000000000000000000000000,
    86956981286698041476720143764298882088960000000000000000000000000000000000000000,
    121375087950218936745895378571515978164731904000000000000000000000000000000000000,
    129219839838119786991444404164629293816215712563200000000000000000000000000000000,
    105928063864797391988009915859029356553696004307681280000000000000000000000000000,
    66973494927988258064949372200734181797103491588507566080000000000000000000000000,
    32442993348568544010006173017425908984006305572239303088537600000000000000000000,
    11838574377760619523897777656777255022283999502793061136822435840000000000000000,
    3152038249583170405571269037227462647994946488244094659822838611968000000000000,
    578141424576958192820822732688481497055115811295397792396468745948364800000000,
    65294127230256238485386604425621062717346190710677189926165015992729600000000,
    3420182549190285942868508444905191528187093079329929067699042012364800000000]

theorem bc0_nonneg : pnonneg bc0 = true := by
  decide +kernel

theorem bern0 : pzero (padd (psmul bS qc) (psmul (-1) (bernAux 0 5221 40000 15 0 bc0))) = true := by
  decide +kernel

/-- Bernstein coefficients on `[5221/40000, 10442/40000]`. -/
def bc1 : List ℤ := [
    3420182549190285942868508444905191528187093079329929067699042012364800000000,
    37311349245452339800668648921534683128266601669220682104806244378214400000000,
    186382532789703611234771355631272182808001564715006682897445943345152000000000,
    562040956657112631130768741201886608925069995510692615785795886343782400000000,
    1130069235585164473086445711445226894295422412172574302327108867876454400000000,
    1570245031494246002912653035731572309331092965720190563595330730957209600000000,
    1500476235472216078948751928149361243699626150078481673111934228076953600000000,
    934775299055442371857553894961602850770312981659518560974506220847104000000000,
    322611377390231833600887709280190945538980157758089706233992463358361600000000,
    35146989729996476139055236007604802586955180712102637568495793576345600000000,
    26444764075789569276797929088370233275573450360298317899221466664140800000000,
    65284088116601816756133792849307668928511872917672200172063266806169600000000,
    52602350568998584852281371977446851397536243241131728299258418298880000000000,
    21307314809316620128026182091608027154149868830951274384432219920793600000000,
    4502108164381113048693292501354696597638485659459322194569077561753600000000,
    397757487507291266638274753011288316606090044023127445799144364441600000000]

theorem bc1_nonneg : pnonneg bc1 = true := by
  decide +kernel

theorem bern1 : pzero (padd (psmul bS qc) (psmul (-1) (bernAux 5221 10442 40000 15 0 bc1))) = true := by
  decide +kernel

/-- Bernstein coefficients on `[10442/40000, 15663/40000]`. -/
def bc2 : List ℤ := [
    397757487507291266638274753011288316606090044023127445799144364441600000000,
    7430616460837624950454950088983952900544215661234501179405253371494400000000,
    62306430959707786752689388318417615394830088855803780172138681257164800000000,
    310457717165048599315360992872341765516119326564592029581720553730867200000000,
    1027594447448861325830602519793948049836137431506865514600872902498713600000000,
    2391060066763005822279645900825537207697861971932180369759097767277363200000000,
    4030916466435141879641917606565850229309627150970923834156302747251507200000000,
    4990524799719663157889779203418215873848227343830924230811527651157606400000000,
    4539406762565089179515723928992804338869297590742757102075192673933721600000000,
    2995450063565405956759541700665252477111463800946056650149558911028428800000000,
    1393156585649355028230574792190985287657945899301151466137553225436364800000000,
    433097148407745873399447485388086172562377631518215101661442054186598400000000,
    81965497310878755840386716942508908537876700968114372665113927732428800000000,
    8215867300667683719883648500681846947993485605253415533479621538611200000000,
    577168666830265617677332867436368525288365252260669035026697525657600000000,
    84837140996794382096678665862789863021541583443567611768187709030400000000]

theorem bc2_nonneg : pnonneg bc2 = true := by
  decide +kernel

theorem bern2 : pzero (padd (psmul bS qc) (psmul (-1) (bernAux 10442 15663 40000 15 0 bc2))) = true := by
  decide +kernel

/-- Bernstein coefficients on `[15663/40000, 20884/40000]`. -/
def bc3 : List ℤ := [
    84837140996794382096678665862789863021541583443567611768187709030400000000,
    1967945563073565845223027108447327365357882251046359318018933745254400000000,
    27686743848073886905523367874835270708966723588253079495370928612966400000000,
    230364851008595886873949324068936070303400336680177009291841593802752000000000,
    1201403812315228880148933363449234078178052884946984215163826079164006400000000,
    4202570306451141805031234252974400847623610125723399082913647641703219200000000,
    10343237185053128958742267100934490465044474856964203846957640588879462400000000,
    18445740952288192964498951507820980100587378943729033993453025800644198400000000,
    24202719631841415848086929991414760428294579135202420735080037265440768000000000,
    23446064568490116393158037182488295374192742040155705272705158304130662400000000,
    16631578796729150088186995122155812662923079602901463156192922489480806400000000,
    8442153038451580524204860464417393448433808713400108594223866107763097600000000,
    2924720980529581741204237232849612149389688627841806703620827473615257600000000,
    625809635368081393556991482048967573160563887127690667398439869874176000000000,
    63307792076328216527994659410613719536498245589797692213788231178649600000000,
    68481913121881015730275827800822271499689551212017032182992417587200000000]

theorem bc3_nonneg : pnonneg bc3 = true := by
  decide +kernel

theorem bern3 : pzero (padd (psmul bS qc) (psmul (-1) (bernAux 15663 20884 40000 15 0 bc3))) = true := by
  decide +kernel

end GBLin.Neutral

end

/- NeutralCert -/
section

/-! # The `M6even` polynomial Gram certificate

Team c18.  Source: round29 `minor/psd.md` §3 and `minor/exact_psd.py` (`M6even`).

Main result `neutral_m6even`: there are `n = 8` and real polynomials `v k i`
(`k : ℕ`, `i : Fin 8`) such that, with `G k x y = ∑ i, (v k i).eval x * (v k i).eval y`,

* `v 0 0 = 1`;
* `∑_{k < 11} (-1)^k G k x y = 0` and `∑_{k < 11} (-1)^k k G k x y = 0` for all real `x, y`;
* `∑_{k < 11} x^3 ((1-x)/x)^k G k x x ≤ 368/1000` for `0 < x ≤ 5221/10000`.

Only `k = 0, 1, 2, 3, 4, 10` carry nonzero vectors.  The vectors are
`v k (i+1) = √(wR k i) · ∑ⱼ (Cd k)ᵢⱼ F_j` from the exact weighted Gram decompositions
in `NeutralData`; `v k 0` is `1` for `k = 0` and `0` otherwise. -/

namespace GBLin.Neutral

open Finset Polynomial

/-- Real Gram weights `Wd / D`. -/
noncomputable def wR (k i : ℕ) : ℝ := (((Wd k).getD i 0 : ℚ) : ℝ) / 1000000000

theorem wR_nonneg {k i : ℕ} (hk : k < 11) (hi : i < 7) : 0 ≤ wR k i := by
  unfold wR
  have h : (0 : ℝ) ≤ (((Wd k).getD i 0 : ℚ) : ℝ) := by exact_mod_cast w_nonneg k hk i hi
  positivity

/-- The real polynomials `∑ⱼ (Cd k)ᵢⱼ F_j`. -/
noncomputable def U (k i : ℕ) : Polynomial ℝ :=
  ∑ j ∈ range 7, C ((ent (Cd k) i j : ℤ) : ℝ) * toPoly (Fl j)

theorem eval_U (k i : ℕ) (x : ℝ) :
    (U k i).eval x = ∑ j ∈ range 7, ((ent (Cd k) i j : ℤ) : ℝ) * pe (Fl j) x := by
  simp [U, eval_finsetSum]

/-- The certificate vectors; coordinate `0` is the constant `1` for `k = 0`. -/
noncomputable def vN (k : ℕ) (i : Fin 8) : Polynomial ℝ :=
  Fin.cases (motive := fun _ => Polynomial ℝ) (if k = 0 then 1 else 0)
    (fun i : Fin 7 => C (Real.sqrt (wR k i)) * U k i) i

/-- The Gram form `G k x y` of the certificate vectors. -/
noncomputable def GN (k : ℕ) (x y : ℝ) : ℝ := ∑ i : Fin 8, (vN k i).eval x * (vN k i).eval y

/-- The bilinear form `F(x)ᵀ M_k F(y)` of the full certificate matrices. -/
noncomputable def BN (k : ℕ) (x y : ℝ) : ℝ :=
  ∑ j ∈ range 7, ∑ l ∈ range 7, ((Mz k j l : ℤ) : ℝ) / 1000000000 * pe (Fl j) x * pe (Fl l) y

theorem vN_zero_zero : vN 0 0 = 1 := by
  simp [vN]

theorem Fl_sum_real (x : ℝ) : ∑ j ∈ range 7, pe (Fl j) x = 1 := by
  have h := pe_of_pzero Fl_sum x
  rw [pe_padd, pe_lsum] at h
  simp only [pe_cons, pe_nil, mul_zero, add_zero] at h
  push_cast at h
  linarith

theorem ldl_real {k : ℕ} (hk : k < 11) {j l : ℕ} (hj : j < 7) (hl : l < 7) :
    ((ent (Jd k) j l : ℤ) : ℝ) / 1000000000 =
      ∑ i ∈ range 7, wR k i * ((ent (Cd k) i j : ℤ) : ℝ) * ((ent (Cd k) i l : ℤ) : ℝ) := by
  have h := ldl_ok k hk j hj l hl
  rw [rsum_eq] at h
  have h' := congrArg (fun q : ℚ => (q : ℝ)) h
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] at h'
  rw [h', sum_div]
  refine sum_congr rfl fun i _ => ?_
  unfold wR
  ring

theorem GN_eq_BN {k : ℕ} (hk : k < 11) (x y : ℝ) : GN k x y = BN k x y := by
  unfold GN
  rw [Fin.sum_univ_succ]
  simp only [vN, Fin.cases_zero, Fin.cases_succ, eval_mul, eval_C]
  have hs : ∑ i : Fin 7, (Real.sqrt (wR k ↑i) * (U k ↑i).eval x) *
        (Real.sqrt (wR k ↑i) * (U k ↑i).eval y) =
      ∑ i ∈ range 7, wR k i * (∑ j ∈ range 7, ((ent (Cd k) i j : ℤ) : ℝ) * pe (Fl j) x) *
        (∑ l ∈ range 7, ((ent (Cd k) i l : ℤ) : ℝ) * pe (Fl l) y) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (Real.sqrt (wR k i) * (U k i).eval x) *
      (Real.sqrt (wR k i) * (U k i).eval y)) 7]
    refine sum_congr rfl fun i hi => ?_
    rw [sqrt_weight_mul (wR_nonneg hk (mem_range.1 hi)), eval_U, eval_U]
  rw [hs, gram_bilin 7 7 (wR k) (fun i j => ((ent (Cd k) i j : ℤ) : ℝ))
    (fun j l => ((ent (Jd k) j l : ℤ) : ℝ) / 1000000000) (fun j hj l hl => ldl_real hk hj hl)]
  unfold BN Mz
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte, eval_one, one_mul]
    push_cast
    have e : ∀ j l : ℕ, (((ent (Jd 0) j l : ℤ) : ℝ) + 1000000000) / 1000000000 * pe (Fl j) x *
        pe (Fl l) y = ((ent (Jd 0) j l : ℤ) : ℝ) / 1000000000 * pe (Fl j) x * pe (Fl l) y +
          pe (Fl j) x * pe (Fl l) y := by
      intro j l
      ring
    simp only [e, sum_add_distrib]
    rw [← sum_mul_sum, Fl_sum_real, Fl_sum_real]
    ring
  · simp [hk0]

/-- Integer linear relations between the matrices give the real relations. -/
theorem BN_comb (a : ℕ → ℝ) (az : ℕ → ℤ) (ha : ∀ k, a k = (az k : ℝ))
    (h : ∀ j < 7, ∀ l < 7, rsum (fun k => az k * Mz k j l) 11 = 0) (x y : ℝ) :
    ∑ k ∈ range 11, a k * BN k x y = 0 := by
  unfold BN
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j hj => ?_
  rw [sum_comm]
  refine sum_eq_zero fun l hl => ?_
  have hz := h j (mem_range.1 hj) l (mem_range.1 hl)
  rw [rsum_eq] at hz
  have hr : ∑ k ∈ range 11, ((az k * Mz k j l : ℤ) : ℝ) = 0 := by exact_mod_cast hz
  calc ∑ k ∈ range 11, a k * (((Mz k j l : ℤ) : ℝ) / 1000000000 * pe (Fl j) x * pe (Fl l) y)
      = (∑ k ∈ range 11, ((az k * Mz k j l : ℤ) : ℝ)) *
          (pe (Fl j) x * pe (Fl l) y / 1000000000) := by
        rw [sum_mul]
        refine sum_congr rfl fun k _ => ?_
        rw [ha k]
        push_cast
        ring
    _ = 0 := by rw [hr, zero_mul]

theorem GN_alt0 (x y : ℝ) : ∑ k ∈ range 11, (-1 : ℝ) ^ k * GN k x y = 0 := by
  have e : ∀ k ∈ range 11, (-1 : ℝ) ^ k * GN k x y = (-1 : ℝ) ^ k * BN k x y :=
    fun k hk => by rw [GN_eq_BN (mem_range.1 hk)]
  rw [sum_congr rfl e]
  exact BN_comb (fun k => (-1 : ℝ) ^ k) (fun k => (-1 : ℤ) ^ k) (fun k => by push_cast; rfl)
    lin0 x y

theorem GN_alt1 (x y : ℝ) : ∑ k ∈ range 11, (-1 : ℝ) ^ k * (k : ℝ) * GN k x y = 0 := by
  have e : ∀ k ∈ range 11, (-1 : ℝ) ^ k * (k : ℝ) * GN k x y =
      (-1 : ℝ) ^ k * (k : ℝ) * BN k x y :=
    fun k hk => by rw [GN_eq_BN (mem_range.1 hk)]
  rw [sum_congr rfl e]
  exact BN_comb (fun k => (-1 : ℝ) ^ k * (k : ℝ)) (fun k => (-1 : ℤ) ^ k * (k : ℤ))
    (fun k => by push_cast; rfl) lin1 x y

theorem BN_diag (k : ℕ) (x : ℝ) : BN k x x = pe (qf k) x / 1000000000 := by
  unfold BN qf
  rw [pe_lsum, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [pe_lsum, sum_div]
  refine sum_congr rfl fun l _ => ?_
  rw [pe_psmul, pe_pmul]
  ring

theorem term_eq {k : ℕ} (hk : k < 11) {x : ℝ} (hx : x ≠ 0) :
    x ^ 3 * ((1 - x) / x) ^ k * BN k x x = pe (tk k) x / 1000000000 := by
  rw [BN_diag, pe_eq_pow_mul_drop (k - 3) (qf k) (qf_low k hk) x]
  unfold tk
  rw [pe_pmul, pe_pmul, pe_xpow, pe_ppow]
  have h1 : pe [1, -1] x = 1 - x := by simp; ring
  rw [h1]
  have key : x ^ 3 * x ^ (k - 3) = x ^ k * x ^ (3 - k) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hxk : ((1 - x) / x) ^ k * x ^ k = (1 - x) ^ k := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k hx)]
  calc x ^ 3 * ((1 - x) / x) ^ k * (x ^ (k - 3) * pe ((qf k).drop (k - 3)) x / 1000000000)
      = (x ^ 3 * x ^ (k - 3)) * ((1 - x) / x) ^ k * pe ((qf k).drop (k - 3)) x / 1000000000 := by
        ring
    _ = (((1 - x) / x) ^ k * x ^ k) * x ^ (3 - k) * pe ((qf k).drop (k - 3)) x / 1000000000 := by
        rw [key]
        ring
    _ = x ^ (3 - k) * ((1 - x) ^ k * pe ((qf k).drop (k - 3)) x) / 1000000000 := by
        rw [hxk]
        ring

theorem qc_nonneg {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 5221 / 10000) : 0 ≤ pe qc x := by
  have hS : (0 : ℤ) < bS := by decide +kernel
  rcases le_total (40000 * x) 5221 with h1 | h1
  · exact pe_nonneg_of_bern hS bc0_nonneg bern0 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total (40000 * x) 10442 with h2 | h2
  · exact pe_nonneg_of_bern hS bc1_nonneg bern1 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total (40000 * x) 15663 with h3 | h3
  · exact pe_nonneg_of_bern hS bc2_nonneg bern2 (by push_cast; linarith) (by push_cast; linarith)
  · exact pe_nonneg_of_bern hS bc3_nonneg bern3 (by push_cast; linarith) (by push_cast; linarith)

theorem bound_sum {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 5221 / 10000) :
    ∑ k ∈ range 11, x ^ 3 * ((1 - x) / x) ^ k * GN k x x ≤ 368 / 1000 := by
  have hx : x ≠ 0 := ne_of_gt hx0
  have e : ∑ k ∈ range 11, x ^ 3 * ((1 - x) / x) ^ k * GN k x x =
      pe (lsum tk 11) x / 1000000000 := by
    rw [pe_lsum, sum_div]
    refine sum_congr rfl fun k hk => ?_
    rw [GN_eq_BN (mem_range.1 hk), term_eq (mem_range.1 hk) hx]
  rw [e]
  have hq := pe_eq_of_pzero qc_eq x
  simp only [pe_padd, pe_psmul, pe_cons, pe_nil, mul_zero, add_zero] at hq
  push_cast at hq
  have hpos := qc_nonneg hx0 hx1
  have hP : pe (lsum tk 11) x ≤ 368000000 := by linarith
  linarith

/-- **`M6even` certificate.**  There are a positive `n` and real polynomials `v k i`
whose Gram forms `G k x y = ∑ i, (v k i).eval x * (v k i).eval y` satisfy: `v 0` has a
coordinate equal to `1`; `∑_{k<11} (-1)^k G k = 0` and `∑_{k<11} (-1)^k k G k = 0`
identically; and `∑_{k<11} x^3 ((1-x)/x)^k G k x x ≤ 368/1000` for `0 < x ≤ 5221/10000`. -/
theorem neutral_m6even :
    ∃ n : ℕ, 0 < n ∧ ∃ v : ℕ → Fin n → Polynomial ℝ,
      (∃ i, v 0 i = 1) ∧
      (∀ x y : ℝ, ∑ k ∈ range 11,
        (-1 : ℝ) ^ k * (∑ i, (v k i).eval x * (v k i).eval y) = 0) ∧
      (∀ x y : ℝ, ∑ k ∈ range 11,
        (-1 : ℝ) ^ k * (k : ℝ) * (∑ i, (v k i).eval x * (v k i).eval y) = 0) ∧
      (∀ x : ℝ, 0 < x → x ≤ 5221 / 10000 →
        ∑ k ∈ range 11,
          x ^ 3 * ((1 - x) / x) ^ k * (∑ i, (v k i).eval x * (v k i).eval x) ≤ 368 / 1000) :=
  ⟨8, by norm_num, vN, ⟨0, vN_zero_zero⟩, GN_alt0, GN_alt1, fun _ hx0 hx1 => bound_sum hx0 hx1⟩

end GBLin.Neutral

end

/- CovNeutral -/
section

/-! Evaluate the real Gram certificate at each frequency, then bound the
unrestricted part of the diagonal by compactness of the unit interval. -/

namespace GBLin.CP
open Finset

noncomputable def polyeval {n : ℕ} {ι : Type} (v : ℕ → Fin n → Polynomial ℝ)
    (x : ι → ℝ) (k : ℕ) (b : Fin n) (i : ι) : ℝ := (v k b).eval (x i)

theorem poly_neutral :
    ∃ n : ℕ, 0 < n ∧ ∃ v : ℕ → Fin n → Polynomial ℝ,
      ∀ {ι : Type} (x : ι → ℝ), Neutralizes (polyeval v x) ∧
        (∀ i, 0 < x i → x i ≤ 5221 / 10000 →
          effectiveMass x (polyeval v x) i ≤ 368/1000) := by
  obtain ⟨n, hn, v, ⟨b, hb⟩, h₀, h₁, hdiag⟩ := Neutral.neutral_m6even
  refine ⟨n, hn, v, ?_⟩
  intro ι x
  refine ⟨⟨⟨b, fun i => by simp [polyeval, hb]⟩, ?_, ?_⟩, ?_⟩
  · intro i j
    simpa only [innerGram, polyeval, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero] using
      congrArg Complex.ofReal (h₀ (x i) (x j))
  · intro i j
    simpa only [innerGram, polyeval, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast,
      Complex.ofReal_zero] using congrArg Complex.ofReal (h₁ (x i) (x j))
  · intro i hi hu
    simpa only [effectiveMass, polyeval, sq] using hdiag (x i) hi hu

theorem upperTail_poly {n : ℕ} (v : ℕ → Fin n → Polynomial ℝ) (g : Polynomial ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι] (r : ι → ℂ) (x : ι → ℝ) (T u : ℝ),
      (∀ i, 0 ≤ x i) → (∀ i, x i ≤ 1) → 0 ≤ T →
      upperTail r x (fun i => g.eval (x i)) T (polyeval v x) u ≤
        C * ∑ i ∈ univ.filter (fun i => u < x i), ‖r i‖^2 * T := by
  let F : ℝ → ℝ := fun y => g.eval y ^ 2 *
    ∑ k ∈ range 11, (∑ b, (v k b).eval y ^ 2) * y ^ (20-k) * (1-y)^k
  have hc : Continuous F := by unfold F; fun_prop
  obtain ⟨z, _, hz⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show (0:ℝ) ≤ 1 from zero_le_one)) hc.continuousOn
  refine ⟨max 1 (F z), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro ι hι r x T u hx hx' hT
  rw [upperTail, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hi : F (x i) ≤ max 1 (F z) :=
    (hz (show x i ∈ Set.Icc (0:ℝ) 1 from ⟨hx i, hx' i⟩)).trans (le_max_right _ _)
  rw [testCoeffs, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  calc
    _ = F (x i) * (‖r i‖^2 * T) := by unfold F diagMass polyeval; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hi (by positivity)

end GBLin.CP

end

/- CovGeom -/
section

/-! Approximate the cubic spectral weight by a polynomial vanishing to
order ten at zero. The error is uniform relative to the quadratic weight. -/

namespace GBLin.CP
open Finset Polynomial

private theorem geom_remainder {x ε : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hε : 0 < ε) {n : ℕ} (hn : 7 / ε < n) :
    x * (1 - (1 - (1-x)^n)^7) ≤ ε := by
  obtain ⟨hx₀, hx₁⟩ := hx
  have h₀ := sub_nonneg.mpr hx₁
  have h₁ := sub_le_self (1:ℝ) hx₀
  have hs : (n:ℝ) * (1-x)^n ≤ ∑ i ∈ range n, (1-x)^i := by
    simpa only [sum_const, card_range, nsmul_eq_mul] using
      sum_le_sum (s := range n) (f := fun _ => (1-x)^n) (g := fun i => (1-x)^i)
        (fun _ hi => pow_le_pow_of_le_one h₀ h₁ (mem_range.mp hi).le)
  have ht := mul_le_mul_of_nonneg_right hs hx₀
  have he := geom_sum_mul_neg (1-x) n
  rw [sub_sub_cancel] at he
  rw [he] at ht
  have hp : (1-x)^n ≤ 1 := pow_le_one₀ h₀ h₁
  have hb := one_add_mul_le_pow (by linarith : -2 ≤ -((1-x)^n)) 7
  rw [← sub_eq_add_neg] at hb
  push_cast at hb
  calc
    _ ≤ 7 * (1-x)^n * x := by nlinarith only [mul_le_mul_of_nonneg_left hb hx₀]
    _ ≤ (n:ℝ) * ε * (1-x)^n * x := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp hn).le (pow_nonneg h₀ _)) hx₀
    _ ≤ ε := by
      have hh := ht.trans (sub_le_self _ (pow_nonneg h₀ n))
      nlinarith only [mul_le_mul_of_nonneg_left hh hε.le]

theorem geom_filter (ε : ℝ) (hε : 0 < ε) :
    ∃ g : Polynomial ℝ, ∀ x ∈ Set.Icc (0:ℝ) 1,
      0 ≤ g.eval x ∧ x^7 * g.eval x ≤ 1 ∧ x^3 ≤ x^10 * g.eval x + ε*x^2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (7/ε)
  refine ⟨(∑ i ∈ range n, (1-X : Polynomial ℝ)^i)^7, ?_⟩
  intro x hx
  simp only [eval_pow, eval_finsetSum, eval_sub, eval_one, eval_X]
  have h₀ := sub_nonneg.mpr hx.2
  have h₁ := sub_le_self (1:ℝ) hx.1
  have he : x^7 * (∑ i ∈ range n, (1-x)^i)^7 = (1 - (1-x)^n)^7 := by
    have ht := geom_sum_mul_neg (1-x) n
    rw [sub_sub_cancel, mul_comm] at ht
    rw [← mul_pow, ht]
  refine ⟨pow_nonneg (sum_nonneg fun _ _ => pow_nonneg h₀ _) _, ?_, ?_⟩
  · rw [he]
    exact pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ h₀ h₁)) (sub_le_self _ (pow_nonneg h₀ _))
  · have h := mul_le_mul_of_nonneg_right (geom_remainder hx hε hn) (sq_nonneg x)
    rw [← he] at h
    linarith only [h]

theorem mass_le_testMass {ι : Type} [Fintype ι] (T : ℝ) (r : ι → ℂ) (x : ι → ℝ)
    {ε : ℝ} {g : Polynomial ℝ} (hT : 0 ≤ T)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ y ∈ Set.Icc (0:ℝ) 1,
      0 ≤ g.eval y ∧ y^7 * g.eval y ≤ 1 ∧ y^3 ≤ y^10 * g.eval y + ε*y^2) :
    ∑ i, ‖r i‖^2 * x i^3 * T ≤
      testMass r x (fun i => g.eval (x i)) T + ε * (∑ i, ‖r i‖^2 * x i^2 * T) := by
  unfold testMass
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hg _ (hx i)).2.2 (sq_nonneg ‖r i‖)) hT).trans_eq (by ring)

end GBLin.CP

end

/- CovBound -/
section

/-! Finite cubic estimate for arbitrary orthogonal systems. The polynomial
and vector family are selected before the cardinalities or multipliers. -/

namespace GBLin.CP
open scoped BigOperators ComplexConjugate
open Finset

theorem cubic_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (v : ℕ → Fin n → Polynomial ℝ) (g : Polynomial ℝ) (C : ℝ), 0 < C ∧
    ∀ {ι τ α : Type} [Fintype ι] [Fintype τ] [Fintype α] [Nonempty α]
      (F : τ → ι → ℂ) (T : ℝ) (r : ι → ℂ) (x : ι → ℝ)
      (U : ι → α → ℂ) (s X I : τ → ℝ) (c m A E : ℝ),
      0 ≤ T → 0 ≤ m → 0 ≤ A → 0 ≤ E →
      (∀ i, x i ∈ Set.Icc (0:ℝ) 1) →
      CovMean U x → CovSecond U x → OrthSys F T →
      (∀ t, ((s - I) t : ℂ) = ∑ i, r i * F t i) →
      (∀ t, 0 ≤ s t) → (∀ t, 0 ≤ X t) → (∀ t, s t ≤ c * X t) →
      m * (∑ t, ((c - 2) * s t + X t)) ≤ A →
      let w := testCoeffs r (fun i => g.eval (x i))
      m * ‖linearTest (X - I) (sysTest F w x)‖ ≤ E →
      m * (C * (∑ i ∈ univ.filter (fun i => 5221/10000 < x i), ‖r i‖^2 * T) +
        (evalSum F w (compKernel x U (polyeval v x)) (X - 1)).re) ≤ E →
      m * (∑ i, ‖r i‖^2 * x i^3 * T) ≤
        A * (368/1000) + E + Real.sqrt (A * (368/1000 + 1) * E) +
          ε * (m * ∑ i, ‖r i‖^2 * x i^2 * T) := by
  obtain ⟨n, _, v, hv⟩ := poly_neutral
  obtain ⟨g, hg⟩ := geom_filter ε hε
  obtain ⟨C, hC, htail⟩ := upperTail_poly v g
  refine ⟨n, v, g, C, hC, ?_⟩
  intro ι τ α _ _ _ _ F T r x U s X I c m A E hT hm hA hE hx hmn hsq ho hy hs hw hu ha
  dsimp only
  intro hlin herr
  obtain ⟨hn, hb⟩ := hv x
  have ht := htail r x T (5221/10000) (fun i => (hx i).1) (fun i => (hx i).2) hT
  have hf := slice_transfer F T r x (fun i => g.eval (x i)) U (polyeval v x) s X I
    (5221/10000) (368/1000) c m A E hT (by norm_num) hm hA hE (fun i => (hx i).1)
    (fun i => (hg _ (hx i)).1) (fun i => (hg _ (hx i)).2.1)
    hb hmn hsq hn ho hy hs hw hu ha hlin
    ((mul_le_mul_of_nonneg_left (add_le_add_left ht _) hm).trans herr)
  have he := mul_le_mul_of_nonneg_left (mass_le_testMass T r x hT hx hg) hm
  rw [mul_add, mul_left_comm m ε] at he
  exact he.trans (add_le_add_left hf _)

end GBLin.CP

end

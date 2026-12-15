import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C018PrimeTwist
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C028Paths

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.PrimeTwist.ExpPoly
/-!
# Polynomial approximation in the logarithmic variable

An affine multiple of exp(i u/Y) with coefficients of size Y^A admits
a degree A+2 approximation on the required fixed interval. For i=0 the
formula is exact with arbitrary coefficients.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Polynomial

variable {N A i : ℕ} {Y u a b : ℝ}

/-- The degree A+1 truncation of exp(y u) as a polynomial in u. -/
def expPoly (A : ℕ) (y : ℝ) : ℝ[X] :=
  ∑ j ∈ range (A + 2), C (y ^ j / j.factorial) * X ^ j

theorem expPoly_degree (A : ℕ) (y : ℝ) : (expPoly A y).natDegree ≤ A+1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.le_of_lt_succ (mem_range.mp hj)

theorem expPoly_eval (A : ℕ) (y u : ℝ) :
    (expPoly A y).eval u = ∑ j ∈ range (A+2), (y * u) ^ j / j.factorial := by
  rw [expPoly, eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_pow, div_mul_eq_mul_div]

theorem expPoly_zero (A : ℕ) (u : ℝ) : (expPoly A 0).eval u = 1 := by
  rw [expPoly_eval, zero_mul, sum_eq_single 0]
  · simp
  · exact fun j _ hj => by simp [zero_pow hj]
  · simp

def affineExpPoly (A : ℕ) (a b y : ℝ) : ℝ[X] := (C a + C b * X) * expPoly A y

theorem affineExpPoly_degree (A : ℕ) (a b y : ℝ) :
    (affineExpPoly A a b y).natDegree ≤ A+2 := by
  have h : (C a + C b * X).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans ?_
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  refine natDegree_mul_le.trans ((Nat.add_le_add h (expPoly_degree _ _)).trans ?_)
  omega

theorem affineExpPoly_eval (A : ℕ) (a b y u : ℝ) :
    (affineExpPoly A a b y).eval u = (a + b * u) * (expPoly A y).eval u := by
  simp only [affineExpPoly, eval_mul, eval_add, eval_C, eval_X]

/-- A fixed bound for the Taylor error on one chart term. -/
def expPolyCost (N A : ℕ) : ℝ :=
  (1 + ((A + 3 : ℕ) : ℝ)) * ((N : ℝ) * ((A + 3 : ℕ) : ℝ)) ^ (A+2) *
    (((A + 2).succ : ℕ) / (((A + 2).factorial : ℝ) * (A + 2 : ℕ)))

theorem expPolyCost_nonneg (N A : ℕ) : 0 ≤ expPolyCost N A := by
  unfold expPolyCost
  positivity

theorem affineExp_error (hY : 1 ≤ Y) (hN : (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y)
    (hi : i ≤ N) (ha : i ≠ 0 → |a| ≤ Y ^ A) (hb : i ≠ 0 → |b| ≤ Y ^ A)
    (hu : |u| ≤ ((A + 3 : ℕ) : ℝ)) :
    |(a + b * u) * Real.exp ((i : ℝ) / Y * u) -
      (affineExpPoly A a b ((i : ℝ) / Y)).eval u| ≤ expPolyCost N A := by
  rw [affineExpPoly_eval]
  by_cases hz : i = 0
  · subst i
    simpa only [Nat.cast_zero, zero_div, zero_mul, Real.exp_zero, expPoly_zero,
      sub_self, abs_zero] using expPolyCost_nonneg N A
  have hY₀ : 0 < Y := by linarith
  let M : ℝ := ((A + 3 : ℕ) : ℝ)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hv : |(i : ℝ) / Y * u| ≤ (N : ℝ) * M / Y := by
    rw [div_mul_eq_mul_div, abs_div, abs_of_pos hY₀, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr hi) hu
      (abs_nonneg _) (Nat.cast_nonneg _)) hY₀.le
  have h₁ : |(i : ℝ) / Y * u| ≤ 1 := hv.trans ((div_le_one hY₀).mpr hN)
  have hcoef : |a + b * u| ≤ (1 + M) * Y ^ A := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, add_mul, one_mul, mul_comm M]
    exact add_le_add (ha hz) (mul_le_mul (hb hz) hu (abs_nonneg _) (by positivity))
  have hpow : Y ^ A * |(i : ℝ) / Y * u| ^ (A+2) ≤ ((N : ℝ) * M) ^ (A+2) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hv (A+2))
      (by positivity)).trans ?_
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY (by omega)) (by positivity)
  rw [← mul_sub, abs_mul, expPoly_eval]
  refine (mul_le_mul hcoef (Real.exp_bound h₁ (show 0 < A+2 by omega))
    (abs_nonneg _) (by positivity)).trans ?_
  rw [← mul_assoc, mul_assoc (1 + M)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
    (by positivity)

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ExpChart
/-!
# Replacing exponential charts by polynomial charts

Taylor truncation at the coefficient growth exponent gives an error
depending only on that exponent and the number of frequencies.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Polynomial

variable {N A : ℕ} {Y u : ℝ} {f : ℝ → ℝ}

/-- A finite sum of affine multiples of real exponentials with
polynomially bounded coefficients away from the zero frequency. -/
def ExpChart (N A : ℕ) (Y : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ a b : ℕ → ℝ,
    (∀ i ∈ range (N+1), i ≠ 0 → |a i| ≤ Y ^ A ∧ |b i| ≤ Y ^ A) ∧
    ∀ u, f u = ∑ i ∈ range (N+1), (a i + b i * u) * Real.exp ((i : ℝ) / Y * u)

def chartApproxError (N A : ℕ) : ℝ := ((N+1 : ℕ) : ℝ) * expPolyCost N A

theorem chartApproxError_nonneg (N A : ℕ) : 0 ≤ chartApproxError N A :=
  mul_nonneg (Nat.cast_nonneg _) (expPolyCost_nonneg _ _)

theorem ExpChart.approximate (h : ExpChart N A Y f) (hY : 1 ≤ Y)
    (hN : (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y) :
    ∃ p : ℝ[X], p.natDegree ≤ A+2 ∧ ∀ u, |u| ≤ ((A + 3 : ℕ) : ℝ) →
      |f u - p.eval u| ≤ chartApproxError N A := by
  obtain ⟨a, b, hab, he⟩ := h
  let g := fun i : ℕ => affineExpPoly A (a i) (b i) ((i : ℝ) / Y)
  refine ⟨∑ i ∈ range (N+1), g i, ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun _ _ => affineExpPoly_degree _ _ _ _
  · intro u hu
    rw [he, eval_finsetSum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range (N+1), expPolyCost N A := by
        refine sum_le_sum fun i hi => affineExp_error hY hN
          (Nat.le_of_lt_succ (mem_range.mp hi)) ?_ ?_ hu
        · exact fun h => (hab i hi h).1
        · exact fun h => (hab i hi h).2
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_range, chartApproxError]

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ExpGraph
/-!
# Horizontal obstruction for exponential charts

The displacement is precisely the logarithm of the ratio of
the labelled positions. The approximation step uses the A+3 samples
required to descend in the polynomial degree.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift ErdosGRH

variable {α ι : Type*} [Fintype α] {J N A : ℕ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {Z : ι → ℝ → ℝ}
  {W L : α → ℝ} {D K F R Y Q : ℝ}

/-- Exponential charts together with their prescribed affine edge drifts.
Only the A+3 consecutive integer samples 0 through A+2 are used. -/
structure ExpGraph (N A : ℕ) (W L : α → ℝ) (K F Y : ℝ) (X : ι → ℝ)
    (Z : ι → ℝ → ℝ) (E : Edges ι) (V : Finset ι) : Prop where
  chart : ∀ i ∈ V, ExpChart N A Y (Z i)
  edge : ∀ i ∈ V, ∀ j ∈ V, ∀ ⦃p q⦄, (p,q) ∈ E i j →
    ∃ (v : α → ℝ) (b : ℝ), EdgeLift W K (delta Y X i j p q) v ∧
      ∀ t ∈ range (A+2+1), |Z i t - Z j ((t : ℝ) - delta Y X i j p q) - b -
        (∑ r, L r * v r) * t| ≤ F

theorem ExpGraph.approximate (h : ExpGraph N A W L K F Y X Z E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hN : (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y) :
    ∃ P : ι → Polynomial ℝ, ChartGraph (A+2) W L K (F + 2 * chartApproxError N A) Y X P E V := by
  have hv : ∀ i, ∃ p : Polynomial ℝ, p.natDegree ≤ A+2 ∧
      ∀ u, i ∈ V → |u| ≤ ((A+3 : ℕ) : ℝ) → |Z i u - p.eval u| ≤ chartApproxError N A := by
    intro i
    by_cases hi : i ∈ V
    · obtain ⟨p, hdeg, hu⟩ := (h.chart i hi).approximate hp.hY hN
      exact ⟨p, hdeg, fun u _ => hu u⟩
    · exact ⟨0, by simp, fun u h => (hi h).elim⟩
  choose P hdeg hu using hv
  refine ⟨P, fun i _ => hdeg i, ?_⟩
  intro i hi j hj p q hpq
  obtain ⟨v, b, hv, he⟩ := h.edge i hi j hj hpq
  refine ⟨v, b, hv, ?_⟩
  intro t ht
  have ht' : (t : ℝ) + 1 ≤ ((A+3 : ℕ) : ℝ) := by
    exact_mod_cast (mem_range.mp ht)
  have h₁ : |(t : ℝ)| ≤ ((A+3 : ℕ) : ℝ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    linarith
  have h₂ : |(t : ℝ) - delta Y X i j p q| ≤ ((A+3 : ℕ) : ℝ) :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith [delta_small hp hpq])
  have hx := hu i _ hi h₁
  have hy := hu j _ hj h₂
  have hh := he t ht
  rw [abs_le] at hx hy hh ⊢
  constructor <;> linarith

theorem ExpGraph.obstruction (h : ExpGraph N A W L K F Y X Z E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hN : (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y)
    (hs : HorizontalGap W R → StripBudget W Y Q K R J)
    (hF : 0 < F) (hc : HasColumn W L D)
    (hd : ((A : ℝ) + 1) * 12 * stripCost Q J * Y < edgeMass Q E V) :
    HorizontalObstruction W (max D (2 * R + 2))
      (max (chartMargin A R (F + 2 * chartApproxError N A)) (2 * R + 1)) := by
  obtain ⟨P, hg⟩ := h.approximate hp hN
  have hf := chartApproxError_nonneg N A
  exact hg.obstruction hp hs (by positivity) hc hd

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ChartCoordinates
/-!
# Polynomial coordinates and the logarithmic chart

At positive indices only, bound the coefficients after rescaling by
the local center. The change of coordinates turns the edge dilation
into a translation by the exact logarithmic displacement.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α : Type*} [Fintype α]
  {B : Bracket α} {W : α → ℝ} {Y h x : ℝ} {N A : ℕ}

/-- A coordinate polynomial expressed through degree N. -/
def coeffEval (N : ℕ) (a : ℕ → ℝ) (t : ℝ) := ∑ i ∈ range (N+1), a i * t ^ i

def vectorEval (N : ℕ) (a : ℕ → α → ℝ) (t : ℝ) :=
  fun j => coeffEval N (fun i => a i j) t

def chartPoint (h x Y u : ℝ) : ℝ := h * x * Real.exp (u / Y)

def chartValue (B : Bracket α) (W : α → ℝ) (N : ℕ)
    (v : ℕ → α → ℝ) (z : ℕ → ℝ) (h x Y u : ℝ) : ℝ :=
  corrected B W u (vectorEval N v (chartPoint h x Y u)) (coeffEval N z (chartPoint h x Y u))

theorem Bracket.eval_vector (B : Bracket α) (W : α → ℝ) (N : ℕ) (v : ℕ → α → ℝ) (t : ℝ) :
    B.apply W (vectorEval N v t) = ∑ i ∈ range (N+1), B.apply W (v i) * t ^ i := by
  simp only [apply, vectorEval, coeffEval]
  conv_lhs =>
    arg 2
    ext j
    rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

/-- A coefficient restriction only at positive indices. -/
def ChartHeight (B : Bracket α) (W : α → ℝ) (N A : ℕ) (h x Y : ℝ)
    (v : ℕ → α → ℝ) (z : ℕ → ℝ) : Prop :=
  ∀ i ∈ range (N+1), i ≠ 0 →
    |z i * (h*x)^i| ≤ Y ^ A ∧ |B.apply W (v i) * (h*x)^i| ≤ Y ^ A

theorem ChartHeight.chart {v : ℕ → α → ℝ} {z : ℕ → ℝ}
    (hh : ChartHeight B W N A h x Y v z) :
    ExpChart N A Y (chartValue B W N v z h x Y) := by
  refine ⟨fun i => z i * (h*x)^i, fun i => B.apply W (v i) * (h*x)^i, hh, ?_⟩
  intro u
  rw [chartValue, corrected, B.eval_vector, coeffEval, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [chartPoint, mul_pow, ← Real.exp_nat_mul, show (i : ℝ) / Y * u = i * (u/Y) by ring]
  ring

theorem chartPoint_shift (h : ℝ) {p q : ℕ} {x y u : ℝ}
    (hY : 0 < Y) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y) :
    chartPoint h y Y (u - Y * Real.log ((q * y) / (p * x))) =
      p * (chartPoint h x Y u / q) := by
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hp
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [chartPoint, chartPoint, sub_div, mul_div_cancel_left₀ _ hY.ne', Real.exp_sub,
    Real.exp_log (by positivity)]
  field_simp

theorem chartPoint_right (h x Y u : ℝ) {q : ℕ} (hq : 0 < q) :
    (q : ℝ) * (chartPoint h x Y u / q) = chartPoint h x Y u :=
  mul_div_cancel₀ _ (by positivity)

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.HorizontalForm
/-!
# Returning to the original time interval

A small integer combination of the logarithmic horizontal direction
controls the same combination of the original polynomial coordinates
on the entire local interval.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α : Type*} [Fintype α]
  {W : α → ℝ} {D L h x Y t K : ℝ} {N : ℕ}

def localTime (h x Y t : ℝ) : ℝ := Y * Real.log (t / (h*x))

theorem localTime_bound (hY : 2 ≤ Y) (hx : Y ≤ x) (hh : 0 < h)
    (ht : |t - h*x| ≤ h) : |localTime h x Y t| ≤ 2 := by
  have hY₀ : 0 < Y := by linarith
  have hx₀ := hY₀.trans_le hx
  have htx : h * (Y/2) ≤ t := by
    rw [abs_le] at ht
    nlinarith [mul_le_mul_of_nonneg_left hx hh.le]
  have hxx : h * (Y/2) ≤ h*x := mul_le_mul_of_nonneg_left (by linarith) hh.le
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) htx
  rw [localTime, abs_mul, abs_of_pos hY₀, Real.log_div ht₀.ne' (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((abs_log_sub_le (by positivity) htx hxx).trans
    (div_le_div_of_nonneg_right ht (by positivity))) hY₀.le).trans ?_
  exact le_of_eq (by field_simp)

theorem localTime_point (hY : 2 ≤ Y) (hx : Y ≤ x) (hh : 0 < h)
    (ht : |t - h*x| ≤ h) : chartPoint h x Y (localTime h x Y t) = t := by
  have hY₀ : 0 < Y := by linarith
  have hx₀ := hY₀.trans_le hx
  have ht₀ : 0 < t := by
    rw [abs_le] at ht
    nlinarith [mul_le_mul_of_nonneg_left hx hh.le]
  rw [chartPoint, localTime, mul_div_cancel_left₀ _ hY₀.ne', Real.exp_log (by positivity),
    mul_div_cancel₀ _ (by positivity)]

def formSize (r : ℕ) (D L K : ℝ) : ℝ := (r : ℝ) * D * K + 2 * L

theorem form_bound (hY : 2 ≤ Y) (hx : Y ≤ x) (hh : 0 < h)
    {m : α → ℤ} (hm : ∀ r, |(m r : ℝ)| ≤ D) (hD : 0 ≤ D)
    (hL : |∑ r, (m r : ℝ) * W r| ≤ L)
    {v : ℕ → α → ℝ} (hv : ∀ u, |u| ≤ 2 →
      ∀ r, |chartResidual W u (vectorEval N v (chartPoint h x Y u)) r| ≤ K)
    (ht : |t - h*x| ≤ h) :
    |∑ r, (m r : ℝ) * vectorEval N v t r| ≤ formSize (Fintype.card α) D L K := by
  let u := localTime h x Y t
  have hu := localTime_bound hY hx hh ht
  have hf := hv u hu
  rw [show chartPoint h x Y u = t from localTime_point hY hx hh ht] at hf
  let e := chartResidual W u (vectorEval N v t)
  have he : ∀ r, vectorEval N v t r = e r + u * W r :=
    fun r => (sub_add_cancel _ _).symm
  have hid : (∑ r, (m r : ℝ) * vectorEval N v t r) =
      (∑ r, (m r : ℝ) * e r) + u * ∑ r, (m r : ℝ) * W r := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [he r]
    ring
  rw [hid]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : α, D * K := by
        exact sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul (hm i) (hf i) (abs_nonneg _) hD
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]
  · rw [abs_mul]
    exact mul_le_mul hu hL (abs_nonneg _) (by norm_num)

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.CentralGraph
/-!
# From central comparisons to corrected exponential charts

A constant integral right horizontal factor and a constant real central
factor suffice. Only finitely many bounded-error comparisons are needed.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α ι : Type*} [Fintype α] {J N A : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}
  {D K R h Y Q : ℝ}

/-- Comparison with a constant right factor and a bounded left factor
at common parameter t. -/
def CentralComparison (B : Bracket α) (N : ℕ)
    (vx vy : ℕ → α → ℝ) (zx zy : ℕ → ℝ) (p q : ℕ) (c : α → ℝ) (b K t : ℝ) : Prop :=
  ∃ (e : α → ℝ) (g : ℝ), (∀ r, |e r| ≤ K) ∧ |g| ≤ K ∧
    vectorEval N vx (q * t) = e + vectorEval N vy (p * t) + c ∧
    coeffEval N zx (q * t) - coeffEval N zy (p * t) = b + g +
      B.apply e (vectorEval N vy (p * t)) + B.apply (e + vectorEval N vy (p * t)) c

structure CentralGraph (B : Bracket α) (W : α → ℝ) (N A : ℕ) (K h Y : ℝ)
    (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ) (E : Edges ι) (V : Finset ι) : Prop where
  height : ∀ i ∈ V, ChartHeight B W N A h (X i) Y (v i) (z i)
  horizontal : ∀ i ∈ V, ∀ u : ℝ, |u| ≤ ((A+3 : ℕ) : ℝ) →
    ∀ r, |chartResidual W u (vectorEval N (v i) (chartPoint h (X i) Y u)) r| ≤ K
  edge : ∀ i ∈ V, ∀ j ∈ V, ∀ ⦃p q⦄, (p,q) ∈ E i j →
    ∃ (c : α → ℤ) (b : ℝ),
      (∀ r, |(c r : ℝ) - delta Y X i j p q * W r| ≤ K) ∧
      ∀ t ∈ range (A+2+1),
        CentralComparison B N (v i) (v j) (z i) (z j) p q (fun r => c r) b K
          (chartPoint h (X i) Y t / q)

theorem CentralGraph.expGraph (g : CentralGraph B W N A K h Y X v z E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hB : B.Bounded D) (hK : 0 ≤ K) :
    ExpGraph N A W (B.row W) K (driftError (Fintype.card α) D K) Y X
      (fun i => chartValue B W N (v i) (z i) h (X i) Y) E V := by
  refine ⟨fun i hi => (g.height i hi).chart, ?_⟩
  intro i hi j hj p q hpq
  obtain ⟨c, b, hc, he⟩ := g.edge i hi j hj hpq
  let C := fun r => (c r : ℝ)
  let Δ := delta Y X i j p q
  refine ⟨chartResidual W Δ C, b - Δ * B.apply W (chartResidual W Δ C),
    ⟨hc, fun r => ⟨c r, ?_⟩⟩, ?_⟩
  · change (c r : ℝ) - Δ * W r + W r * Δ = c r
    ring
  intro t ht
  obtain ⟨hp', hq'⟩ := hp.labels hpq
  have hp₀ := (hp.primes p hp').pos
  have hq₀ := (hp.primes q hq').pos
  have hs : chartPoint h (X j) Y ((t : ℝ) - Δ) =
      p * (chartPoint h (X i) Y t / q) :=
    chartPoint_shift h hp.ypos hp₀ hq₀ (hp.xpos i) (hp.xpos j)
  obtain ⟨e, a, he', ha, hxy, hz⟩ := he t ht
  rw [chartPoint_right _ _ _ _ hq₀, ← hs] at hxy hz
  have ht' : (t : ℝ) + 1 ≤ ((A+3 : ℕ) : ℝ) := by exact_mod_cast mem_range.mp ht
  have ht'' : |(t : ℝ) - Δ| ≤ ((A+3 : ℕ) : ℝ) :=
    (abs_sub _ _).trans (by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      unfold Δ
      linarith [delta_small hp hpq])
  exact corrected_bound hB hK hxy hz he' ha (g.horizontal j hj _ ht'') hc

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ChartWindow
/-!
# The comparison window and logarithmic time

The opposite vertex stays in a fixed logarithmic window on the
original comparison interval. Required samples at larger bounded times
lie within a fixed enlargement.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {ι : Type*} {X : ι → ℝ} {E : Edges ι} {P : Finset ℕ} {h Y Q u t x Z : ℝ}
  {i j : ι} {p q : ℕ}

theorem chartPoint_window (hy : 0 < Y) (hx : 0 < x) (hx' : x ≤ 2 * Y)
    (hh : 0 < h) (hu : |u| ≤ Z) (hZ : Z ≤ Y) :
    |chartPoint h x Y u - h*x| ≤ 4 * Z * h := by
  have hZ₀ := (abs_nonneg _).trans hu
  have hu' : |u / Y| ≤ Z / Y := by
    rw [abs_div, abs_of_pos hy]
    exact div_le_div_of_nonneg_right hu hy.le
  have h₁ := hu'.trans ((div_le_one hy).mpr hZ)
  have he := (Real.abs_exp_sub_one_le h₁).trans
    (mul_le_mul_of_nonneg_left hu' (by norm_num))
  have hid : chartPoint h x Y u - h*x = h * x * (Real.exp (u/Y) - 1) := by
    unfold chartPoint; ring
  rw [hid, abs_mul, abs_of_pos (by positivity : 0 < h * x)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hx' hh.le) he (abs_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by field_simp; ring)

theorem chartPoint_div_window (hp : Positions E X P Y Q) (hh : 0 < h)
    (hq : q ∈ P) (i : ι) (hu : |u| ≤ Z) (hZ : Z ≤ Y) :
    |chartPoint h (X i) Y u / q - h * X i / q| ≤ 4 * Z * (h / Q) := by
  have hQ := hp.qpos
  have hq' := (hp.band q hq).1
  have hZ₀ := (abs_nonneg _).trans hu
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q), ← mul_div_assoc]
  exact div_le_div₀ (by positivity)
    (chartPoint_window hp.ypos (hp.xpos i) (hp.scale i).2 hh hu hZ) hQ hq'

theorem opposite_window (hp : Positions E X P Y Q) (hh : 0 < h) (he : (p,q) ∈ E i j)
    (ht : |t - h * X i / q| ≤ h / Q) : |p * t - h * X j| ≤ 3 * h := by
  obtain ⟨hp', hq'⟩ := hp.labels he
  have hQ := hp.qpos
  have hq₀ := hQ.trans_le (hp.band q hq').1
  have ha : |(p : ℝ) * (t - h * X i / q)| ≤ 2 * h := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul (hp.band p hp').2 ht (abs_nonneg _) (by positivity)).trans
      (le_of_eq (by field_simp))
  have hb : |h * ((p : ℝ) * X i - q * X j) / q| ≤ h := by
    rw [abs_div, abs_mul, abs_of_pos hh, abs_of_pos hq₀, div_le_iff₀ hq₀]
    exact mul_le_mul_of_nonneg_left ((hp.loc he).trans (by linarith [(hp.band q hq').1])) hh.le
  have hid : p * t - h * X j =
      (p : ℝ) * (t - h * X i / q) + h * ((p : ℝ) * X i - q * X j) / q := by
    field_simp
    ring
  rw [hid]
  exact (abs_add_le _ _).trans (by linarith)

theorem localTime_extended (hY : 12 ≤ Y) (hx : Y ≤ x) (hh : 0 < h)
    (ht : |t - h*x| ≤ 3*h) :
    |localTime h x Y t| ≤ 4 ∧ chartPoint h x Y (localTime h x Y t) = t := by
  have hY₀ : 0 < Y := by linarith
  have hx₀ := hY₀.trans_le hx
  have htx : h * (3 * Y / 4) ≤ t := by
    rw [abs_le] at ht
    nlinarith [mul_le_mul_of_nonneg_left hx hh.le]
  have hxx : h * (3 * Y / 4) ≤ h*x := mul_le_mul_of_nonneg_left (by linarith) hh.le
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) htx
  constructor
  · rw [localTime, abs_mul, abs_of_pos hY₀, Real.log_div ht₀.ne' (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((abs_log_sub_le (by positivity) htx hxx).trans
      (div_le_div_of_nonneg_right ht (by positivity))) hY₀.le).trans ?_
    exact le_of_eq (by field_simp)
  · rw [chartPoint, localTime, mul_div_cancel_left₀ _ hY₀.ne', Real.exp_log (by positivity),
      mul_div_cancel₀ _ (by positivity)]

theorem edge_center_le (hp : Positions E X P Y Q) (hh : 0 < h) (hh' : h ≤ Y)
    (hq : q ∈ P) (i : ι) :
    |h * X i / q| ≤ 2 * Y ^ 2 := by
  have hq' : 1 ≤ (q : ℝ) := hp.hQ.trans (hp.band q hq).1
  have hx := hp.xpos i
  rw [abs_of_nonneg (by positivity : 0 ≤ h * X i / q)]
  refine (div_le_self (by positivity) hq').trans ?_
  exact (mul_le_mul hh' (hp.scale i).2 hx.le hp.ypos.le).trans (le_of_eq (by ring))

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.CentralObstruction
/-!
# Terminal obstruction after the central lift

The size of the obstruction is explicit, as are the graph density,
height and inverse-polynomial loss required for this step.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift ErdosGRH

variable {α ι : Type*} [Fintype α] {J N A : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}
  {D K R h Y Q : ℝ}

/-- The size of a central comparison error after correction and truncation. -/
def centralLoss (r N A : ℕ) (D K : ℝ) :=
  driftError r D K + 2 * chartApproxError N A

def centralMargin (r N A : ℕ) (D K R : ℝ) :=
  max (chartMargin A R (centralLoss r N A D K)) (2 * R + 1)

theorem CentralGraph.obstruction (g : CentralGraph B W N A K h Y X v z E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hB : B.Bounded D)
    (hN : (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y) (hK : 1 ≤ K)
    (hs : HorizontalGap W R → StripBudget W Y Q K R J)
    (hd : ((A : ℝ) + 1) * 12 * stripCost Q J * Y < edgeMass Q E V) :
    HorizontalObstruction W (max (2 * D) (2 * R + 2))
      (centralMargin (Fintype.card α) N A D K R) := by
  have hK' := zero_lt_one.trans_le hK
  have hD := hB.nonneg
  exact (g.expGraph hp hB hK'.le).obstruction hp hN hs
    (by unfold driftError; positivity) (hB.column W) hd

/-- Uniform terminal geometry for bounded degree and polynomial height,
including the actual sharp prime interval and its logarithmic cutoff. -/
theorem eventually_central_obstruction (hGRH : DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q K R : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → 1 ≤ K → R ≤ Y →
    ∀ {α ι : Type*} [Fintype α] (B : Bracket α) (W : α → ℝ) (J N A : ℕ) (D h : ℝ)
      (E : Edges ι) (V : Finset ι) (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ),
      (Fintype.card α : ℝ) ≤ Y → (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y → 0 < J →
      (cellCount (Fintype.card α) K : ℝ) ^ Fintype.card α * J ≤ R →
      (∀ t, |W t| ≤ Y ^ C) → B.Bounded D →
      Positions E X (dyadicPrimes Q) Y Q → CentralGraph B W N A K h Y X v z E V →
      ((A : ℝ) + 1) * 12 * stripCost Q J * Y < edgeMass Q E V →
      HorizontalObstruction W (max (2 * D) (2 * R + 2))
        (centralMargin (Fintype.card α) N A D K R) := by
  filter_upwards [eventually_stripBudget hGRH C hC] with Y hs
  intro Q K R hQ₁ hQ₂ hK hRY α ι _ B W J N A D h E V X v z hα hN hJ hR hW hB hp g hd
  exact g.obstruction hp hB hN hK (fun hg => hs Q K R hQ₁ hQ₂ hK hRY W J hα hJ hR hg hW) hd

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ClearOne
/-!
# Removing one lifted central coefficient

After dividing by the full lift power, unequal products give a rational
approximation at every vertex. The denominator separation estimate then
identifies every prescribed integer, preserving the original real error.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {ι : Type*} [DecidableEq ι] {V : Finset ι} {E : Edges ι} {P : Finset ℕ}
  {d N M l : ℕ} {H U : ℝ} {z : ι → ℝ} {τ : ι → ℤ}

def normalizedCoeff (M d : ℕ) (z : ι → ℝ) (τ : ι → ℤ) (x : ι) : ℝ :=
  (z x + τ x) / (M : ℝ)^d

def congruenceError (d : ℕ) (z : ι → ℝ) (x y : ι) (p q : ℕ) (c : ℤ) : ℝ :=
  (q : ℝ)^d * z x - (p : ℝ)^d * z y - c

def CorrectedFactor (M d : ℕ) (τ : ι → ℤ) (x y : ι) (p q : ℕ) (c : ℤ) : Prop :=
  (M : ℤ)^d ∣ c + (q : ℤ)^d * τ x - (p : ℤ)^d * τ y

omit [DecidableEq ι] in
theorem corrected_factor_eq {x y : ι} {p q : ℕ} {c : ℤ}
    (hc : CorrectedFactor M d τ x y p q c) (hM : 0 < (M : ℝ) ^ d) (z : ι → ℝ) :
    ∃ m : ℤ,
      (q : ℝ)^d * normalizedCoeff M d z τ x - (p : ℝ)^d * normalizedCoeff M d z τ y - m =
      congruenceError d z x y p q c / (M : ℝ)^d := by
  obtain ⟨m, hm⟩ := hc
  refine ⟨m, ?_⟩
  have hmr : (c : ℝ) + (q : ℝ)^d * τ x - (p : ℝ)^d * τ y = (M : ℝ)^d * m := by
    exact_mod_cast hm
  rw [normalizedCoeff, normalizedCoeff, congruenceError, ← mul_div_assoc, ← mul_div_assoc,
    ← sub_div, sub_eq_iff_eq_add, div_eq_iff hM.ne', add_mul, div_mul_cancel₀ _ hM.ne']
  linear_combination hmr

/-- All prescribed integers for this coefficient lift exactly. A single
rational choice per vertex works even when an edge has several labels. -/
theorem LoopBudget.clear_one (h : LoopBudget E P V N M l U H)
    (hd₀ : 0 < d) (hd : d ≤ N)
    (he : ∀ ⦃x y p q⦄, (p,q) ∈ E x y →
      ∃ c : ℤ, CorrectedFactor M d τ x y p q c ∧ |congruenceError d z x y p q c| ≤ H) :
    ∃ β : ι → ℝ, (∀ x ∈ V, |β x| ≤ residueBound l U H) ∧
      ∀ x ∈ V, ∀ y ∈ V, ∀ ⦃p q⦄, (p,q) ∈ E x y →
        ∀ c : ℤ, CorrectedFactor M d τ x y p q c → |congruenceError d z x y p q c| ≤ H →
        (q : ℝ)^d * β x - (p : ℝ)^d * β y = congruenceError d z x y p q c := by
  obtain ⟨hM, huniq, hs⟩ := h.small hd₀
  let φ := normalizedCoeff M d z τ
  let ε := H / (M : ℝ)^d
  have hε : 0 ≤ ε := div_nonneg h.scale hM.le
  have hφ : Phase E φ d ε := by
    intro x y p q hpq
    obtain ⟨c, hc, hbound⟩ := he hpq
    obtain ⟨m, hm⟩ := corrected_factor_eq hc hM z
    refine ⟨m, ?_⟩
    unfold φ
    rw [hm, abs_div, abs_of_pos hM]
    exact div_le_div_of_nonneg_right hbound hM.le
  have hwalk : ∀ x, ∃ a : ℚ, x ∈ V → (a.den : ℝ) ≤ loopBound l U ∧
      |φ x - (a : ℝ)| ≤ 2 * l * loopBound l U * ε := by
    intro x
    by_cases hx : x ∈ V
    · obtain ⟨a, ha⟩ := rational_of_walks h.labels hφ hd₀ hε h.first (h.label_power hd)
        h.degree h.size hx
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun hh => (hx hh).elim⟩
  choose a ha using hwalk
  obtain ⟨hExact, hReal⟩ := split_edges h.labels hφ hε (zero_le_one.trans h.first)
    (h.label_power hd) (fun x hx => ha x hx) hs
  refine ⟨fun x => (φ x - a x) * (M : ℝ)^d, ?_, ?_⟩
  · intro x hx
    rw [abs_mul, abs_of_pos hM]
    refine (mul_le_mul_of_nonneg_right (ha x hx).2 hM.le).trans (le_of_eq ?_)
    rw [mul_assoc, show ε * (M : ℝ)^d = H from div_mul_cancel₀ _ hM.ne']
    rfl
  · intro x hx y hy p q hpq c hc hbound
    obtain ⟨m, hm⟩ := corrected_factor_eq hc hM z
    have hm' : (q : ℝ)^d * φ x - (p : ℝ)^d * φ y - m =
        congruenceError d z x y p q c / (M : ℝ)^d := hm
    have ha' : |(q : ℝ)^d * φ x - (p : ℝ)^d * φ y - m| ≤ ε := by
      rw [hm', abs_div, abs_of_pos hM]
      exact div_le_div_of_nonneg_right hbound hM.le
    have hb := prescribed_integer ha' (hExact hx hy hpq)
      (by convert hReal hx hy hpq using 2; ring) huniq
    rw [← mul_assoc, ← mul_assoc ((p : ℝ)^d), ← sub_mul,
      show (q : ℝ)^d * (φ x - a x) - (p : ℝ)^d * (φ y - a y) =
        (q : ℝ)^d * φ x - (p : ℝ)^d * φ y - m by rw [← hb]; ring,
      hm', div_mul_cancel₀ _ hM.ne']

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ClearAll
/-!
# Simultaneous clearance of all positive central coefficients

All degrees and all edges share one assignment to the vertices.
The constant coefficient is kept exactly as supplied.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {ι : Type*} [DecidableEq ι] {V : Finset ι} {E : Edges ι} {P : Finset ℕ}
  {N M l : ℕ} {H U : ℝ} {z : ι → ℕ → ℝ} {τ : ι → ℕ → ℤ}

/-- Conditions on a prescribed right factor in physical coordinates. -/
def LiftedFactor (N M : ℕ) (H : ℝ) (z : ι → ℕ → ℝ) (τ : ι → ℕ → ℤ)
    (x y : ι) (p q : ℕ) (D : ℕ → ℤ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ N →
    (M : ℤ)^i ∣ D i + (q : ℤ)^i * τ x i - (p : ℤ)^i * τ y i ∧
    |(q : ℝ)^i * z x i - (p : ℝ)^i * z y i - D i| ≤ H

/-- A choice of corrected real coefficients, independent of the edge. -/
structure Cleared (N M l : ℕ) (U H : ℝ) (z : ι → ℕ → ℝ) (τ : ι → ℕ → ℤ)
    (E : Edges ι) (V : Finset ι) (β : ι → ℕ → ℝ) : Prop where
  constant : ∀ x, β x 0 = z x 0
  bound : ∀ x ∈ V, ∀ i, 0 < i → i ≤ N → |β x i| ≤ residueBound l U H
  preserved : ∀ x ∈ V, ∀ y ∈ V, ∀ ⦃p q⦄, (p,q) ∈ E x y →
    ∀ D : ℕ → ℤ, LiftedFactor N M H z τ x y p q D →
    ∀ i, 0 < i → i ≤ N →
      (q : ℝ)^i * β x i - (p : ℝ)^i * β y i =
        (q : ℝ)^i * z x i - (p : ℝ)^i * z y i - D i

theorem LoopBudget.clear (h : LoopBudget E P V N M l U H)
    (he : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → ∃ D : ℕ → ℤ, LiftedFactor N M H z τ x y p q D) :
    ∃ β : ι → ℕ → ℝ, Cleared N M l U H z τ E V β := by
  have each : ∀ i : ℕ, ∃ b : ι → ℝ, (i = 0 → ∀ x, b x = z x 0) ∧
      (0 < i → i ≤ N → ∀ x ∈ V, |b x| ≤ residueBound l U H) ∧
      (0 < i → i ≤ N → ∀ x ∈ V, ∀ y ∈ V, ∀ ⦃p q⦄, (p,q) ∈ E x y →
        ∀ D : ℕ → ℤ, LiftedFactor N M H z τ x y p q D →
        (q : ℝ)^i * b x - (p : ℝ)^i * b y =
          (q : ℝ)^i * z x i - (p : ℝ)^i * z y i - D i) := by
    intro i
    by_cases hi : 0 < i ∧ i ≤ N
    · have hh : ∀ ⦃x y p q⦄, (p,q) ∈ E x y →
          ∃ c : ℤ, CorrectedFactor M i (fun x => τ x i) x y p q c ∧
            |congruenceError i (fun x => z x i) x y p q c| ≤ H := by
        intro x y p q hpq
        obtain ⟨D, hD⟩ := he hpq
        exact ⟨D i, hD i hi.1 hi.2⟩
      obtain ⟨b, hb, h'⟩ := h.clear_one hi.1 hi.2 hh
      refine ⟨b, fun h => (hi.1.ne' h).elim, fun _ _ => hb, ?_⟩
      intro _ _ x hx y hy p q hpq D hD
      exact h' x hx y hy hpq (D i) (hD i hi.1 hi.2).1 (hD i hi.1 hi.2).2
    · exact ⟨fun x => z x 0, fun _ _ => rfl, fun h₁ h₂ => (hi ⟨h₁, h₂⟩).elim,
        fun h₁ h₂ => (hi ⟨h₁, h₂⟩).elim⟩
  choose b hb using each
  refine ⟨fun x i => b i x, (hb 0).1 rfl, fun x hx i h₁ h₂ => (hb i).2.1 h₁ h₂ x hx, ?_⟩
  intro x hx y hy p q hpq D hD i hi hiN
  exact (hb i).2.2 hi hiN x hx y hy hpq D hD

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ClearEval
/-!
# Central identities after rational clearance

After removing the lifted positive coefficients the right factor keeps
its original constant. Evaluation commutes with this replacement exactly.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {ι : Type*} {V : Finset ι} {E : Edges ι}
  {N M l : ℕ} {H U : ℝ} {z β : ι → ℕ → ℝ} {τ : ι → ℕ → ℤ}

def rightEval (N : ℕ) (D : ℕ → ℤ) (t : ℝ) := coeffEval N (fun i => (D i : ℝ)) t

theorem Cleared.eval (h : Cleared N M l U H z τ E V β)
    {x y : ι} (hx : x ∈ V) (hy : y ∈ V) {p q : ℕ} (hpq : (p,q) ∈ E x y)
    {D : ℕ → ℤ} (hD : LiftedFactor N M H z τ x y p q D) (t : ℝ) :
    coeffEval N (β x) (q * t) - coeffEval N (β y) (p * t) =
      coeffEval N (z x) (q * t) - coeffEval N (z y) (p * t) - rightEval N D t + D 0 := by
  have h₀ : (D 0 : ℝ) = ∑ i ∈ range (N+1), if i = 0 then (D 0 : ℝ) else 0 := by simp
  unfold rightEval coeffEval
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, h₀, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  by_cases hi₀ : i = 0
  · subst i
    simp [h.constant]
  · rw [ite_eq_right hi₀, add_zero, mul_pow, mul_pow]
    have he := h.preserved x hx y hy hpq D hD i (Nat.pos_of_ne_zero hi₀)
      (Nat.le_of_lt_succ (mem_range.mp hi))
    linear_combination t ^ i * he

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.CentralDiff
/-!
# Recovering central coefficient errors from real comparisons

The physical comparison polynomial has degree bounded by the supplied
coordinate and right-factor degrees. Its coefficients follow from a
bound on the original short window.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Polynomial

variable {N : ℕ} {z w : ℕ → ℝ} {p q : ℕ} {D : ℕ → ℤ} {H c r Z : ℝ}

/-- Physical left side of the comparison after subtracting its right
polynomial in the original time variable. -/
def centralDiff (N : ℕ) (z w : ℕ → ℝ) (p q : ℕ) (D : ℕ → ℤ) : ℝ[X] :=
  ∑ i ∈ range (N+1), C ((q : ℝ)^i * z i - (p : ℝ)^i * w i - D i) * X ^ i

theorem centralDiff_degree (N : ℕ) (z w : ℕ → ℝ) (p q : ℕ) (D : ℕ → ℤ) :
    (centralDiff N z w p q D).natDegree ≤ N := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.le_of_lt_succ (mem_range.mp hi)

theorem centralDiff_eval (N : ℕ) (z w : ℕ → ℝ) (p q : ℕ) (D : ℕ → ℤ) (t : ℝ) :
    (centralDiff N z w p q D).eval t =
      coeffEval N z (q*t) - coeffEval N w (p*t) - rightEval N D t := by
  rw [centralDiff, eval_finsetSum, rightEval, coeffEval, coeffEval, coeffEval,
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_pow, mul_pow]
  ring

theorem centralDiff_bound (hh : 0 ≤ H) (hr : 1 ≤ r)
    (hv : ∀ t : ℝ, |t - c| ≤ r →
      |coeffEval N z (q*t) - coeffEval N w (p*t) - rightEval N D t| ≤ H)
    (hc : (N : ℝ) + |c| ≤ Z) (hZ : 1 ≤ Z) {i : ℕ} (hi : i ≤ N) :
    |(q : ℝ)^i * z i - (p : ℝ)^i * w i - D i| ≤ remoteCost N Z H := by
  have he := window_coeff (centralDiff_degree N z w p q D) hh hr
    (fun s hs => by rw [centralDiff_eval]; exact hv s hs) hc hZ hi
  simpa only [centralDiff, finsetSum_coeff, coeff_C_mul_X_pow,
    Finset.sum_ite_eq, mem_range, Nat.lt_succ_of_le hi, ite_true] using he

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.PolynomialEdge
/-!
# Polynomial comparison edges

The left factors are degree-bounded but may vary with both labels.
Their bounds extend to the finite enlarged window by interpolation.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α : Type*} [Fintype α] {B : Bracket α} {N : ℕ}
  {vx vy : ℕ → α → ℝ} {zx zy : ℕ → ℝ} {p q : ℕ} {c : α → ℤ} {D : ℕ → ℤ}
  {K b r t Z : ℝ}

/-- Polynomial left factor and the exact group identity. The bound on
the left factor is imposed only on the original comparison window. -/
structure PolynomialEdge (B : Bracket α) (N : ℕ)
    (vx vy : ℕ → α → ℝ) (zx zy : ℕ → ℝ) (p q : ℕ)
    (c : α → ℤ) (D : ℕ → ℤ) (K b r : ℝ) where
  e : α → Polynomial ℝ
  g : Polynomial ℝ
  edeg : ∀ i, (e i).natDegree ≤ N
  gdeg : g.natDegree ≤ N
  esmall : ∀ t : ℝ, |t - b| ≤ r → ∀ i, |(e i).eval t| ≤ K
  gsmall : ∀ t : ℝ, |t - b| ≤ r → |g.eval t| ≤ K
  horizontal : ∀ t : ℝ, vectorEval N vx (q * t) =
    (fun i => (e i).eval t) + vectorEval N vy (p * t) + fun i => (c i : ℝ)
  central : ∀ t : ℝ,
    coeffEval N zx (q * t) - coeffEval N zy (p * t) = rightEval N D t + g.eval t +
      B.apply (fun i => (e i).eval t) (vectorEval N vy (p * t)) +
      B.apply ((fun i => (e i).eval t) + vectorEval N vy (p * t)) (fun i => c i)

theorem PolynomialEdge.comparison
    (e : PolynomialEdge B N vx vy zx zy p q c D K b r) (ht : |t - b| ≤ r) :
    CentralComparison B N vx vy zx zy p q (fun i => c i) (rightEval N D t) K t :=
  ⟨_, _, e.esmall t ht, e.gsmall t ht, e.horizontal t, e.central t⟩

theorem PolynomialEdge.enlarge
    (e : PolynomialEdge B N vx vy zx zy p q c D K b r) (hK : 0 ≤ K) (hr : 0 < r)
    (ht : |t - b| ≤ Z * r) (hZ : 1 ≤ Z)
    {K' : ℝ} (hm : windowCost N * K * (((N : ℝ) + 1) * Z) ^ N ≤ K') :
    CentralComparison B N vx vy zx zy p q (fun i => c i) (rightEval N D t) K' t :=
  ⟨fun i => (e.e i).eval t, e.g.eval t,
    fun i => (window_extension (e.edeg i) hK hr (fun s hs => e.esmall s hs i) ht hZ).trans hm,
    (window_extension e.gdeg hK hr e.gsmall ht hZ).trans hm, e.horizontal t, e.central t⟩

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.LiftedGraph
/-!
# Terminal geometry from lifted central comparisons

The integer coefficient adjustment appears only in divisibility.
The graph and every prescribed comparison survive clearance with exactly
the same horizontal and left factors.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α ι : Type*} [Fintype α] [DecidableEq ι]
  {J N A M l : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}
  {τ : ι → ℕ → ℤ} {D K R h U H Y Q : ℝ}

/-- The output conditions at the last central lift. The original
polynomials and prescribed integer right factors are unchanged.
Only positive right coefficients enter the precision assumptions. -/
structure LiftedGraph (B : Bracket α) (W : α → ℝ) (N A M : ℕ) (K H h Y : ℝ)
    (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ) (τ : ι → ℕ → ℤ)
    (E : Edges ι) (V : Finset ι) : Prop where
  horizontal : ∀ i ∈ V, ∀ u : ℝ, |u| ≤ ((A+3 : ℕ) : ℝ) →
    ∀ r, |chartResidual W u (vectorEval N (v i) (chartPoint h (X i) Y u)) r| ≤ K
  edge : ∀ ⦃i j p q⦄, (p,q) ∈ E i j →
    ∃ (c : α → ℤ) (D : ℕ → ℤ), LiftedFactor N M H z τ i j p q D ∧
      (∀ r, |(c r : ℝ) - delta Y X i j p q * W r| ≤ K) ∧
      ∀ t ∈ range (A+2+1),
        let s := chartPoint h (X i) Y t / q
        CentralComparison B N (v i) (v j) (z i) (z j) p q (fun r => c r) (rightEval N D s) K s

def ClearanceHeight (B : Bracket α) (W : α → ℝ) (N A l : ℕ) (h Y U H : ℝ)
    (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (V : Finset ι) : Prop :=
  ∀ i ∈ V, ∀ j ∈ range (N+1), j ≠ 0 →
    residueBound l U H * |(h * X i)^j| ≤ Y ^ A ∧
      |B.apply W (v i j) * (h * X i)^j| ≤ Y ^ A

theorem LiftedGraph.clear (g : LiftedGraph B W N A M K H h Y X v z τ E V)
    (hb : LoopBudget E (dyadicPrimes Q) V N M l U H)
    (hheight : ClearanceHeight B W N A l h Y U H X v V) :
    ∃ β, CentralGraph B W N A K h Y X v β E V := by
  have he : ∀ ⦃x y p q⦄, (p,q) ∈ E x y →
      ∃ D : ℕ → ℤ, LiftedFactor N M H z τ x y p q D := by
    intro x y p q hpq
    obtain ⟨_, D, hD, _⟩ := g.edge hpq
    exact ⟨D, hD⟩
  obtain ⟨β, hβ⟩ := hb.clear he
  refine ⟨β, ?_, g.horizontal, ?_⟩
  · intro i hi j hj hj₀
    obtain ⟨hb', hv⟩ := hheight i hi j hj hj₀
    refine ⟨?_, hv⟩
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right
      (hβ.bound i hi j (Nat.pos_of_ne_zero hj₀) (Nat.le_of_lt_succ (mem_range.mp hj)))
      (abs_nonneg _)).trans hb'
  · intro i hi j hj p q hpq
    obtain ⟨c, D, hD, hc, hcomp⟩ := g.edge hpq
    refine ⟨c, (D 0 : ℝ), hc, ?_⟩
    intro t ht
    obtain ⟨e, a, he, ha, hv, hz⟩ := hcomp t ht
    refine ⟨e, a, he, ha, hv, ?_⟩
    rw [hβ.eval hi hj hpq hD, hz]
    ring

theorem LiftedGraph.obstruction (g : LiftedGraph B W N A M K H h Y X v z τ E V)
    (hb : LoopBudget E (dyadicPrimes Q) V N M l U H)
    (hheight : ClearanceHeight B W N A l h Y U H X v V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hB : B.Bounded D)
    (hN : (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y) (hK : 1 ≤ K)
    (hs : HorizontalGap W R → StripBudget W Y Q K R J)
    (hd : ((A : ℝ) + 1) * 12 * stripCost Q J * Y < edgeMass Q E V) :
    HorizontalObstruction W (max (2 * D) (2 * R + 2))
      (centralMargin (Fintype.card α) N A D K R) := by
  obtain ⟨β, hg⟩ := g.clear hb hheight
  exact hg.obstruction hp hB hN hK hs hd

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.RawGraph
/-!
# Raw comparison graph at the terminal level

Central divisibility, polynomial comparisons and a horizontal chart
bound imply the hypotheses needed for rational clearance.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α ι : Type*} [Fintype α] {N M A : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}
  {τ : ι → ℕ → ℤ} {D K h Y Q : ℝ}

def HorizontalControl (W : α → ℝ) (N A : ℕ) (K h Y x : ℝ) (v : ℕ → α → ℝ) : Prop :=
  ∀ u : ℝ, |u| ≤ ((A+3 : ℕ) : ℝ) →
    ∀ r, |chartResidual W u (vectorEval N v (chartPoint h x Y u)) r| ≤ K

/-- Every prescribed comparison, before rational clearance. The same
coefficient adjustment works on all of them. -/
structure RawGraph (B : Bracket α) (W : α → ℝ) (N A M : ℕ) (K h Y Q : ℝ)
    (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ) (τ : ι → ℕ → ℤ)
    (E : Edges ι) (V : Finset ι) : Prop where
  support : ∀ ⦃i j p q⦄, (p,q) ∈ E i j → i ∈ V ∧ j ∈ V
  horizontal : ∀ i ∈ V, HorizontalControl W N A K h Y (X i) (v i)
  edge : ∀ ⦃i j p q⦄, (p,q) ∈ E i j →
    ∃ (c : α → ℤ) (D : ℕ → ℤ),
      Nonempty (PolynomialEdge B N (v i) (v j) (z i) (z j) p q c D K (h * X i / q) (h/Q)) ∧
      ∀ s, 0 < s → s ≤ N →
        (M : ℤ)^s ∣ D s + (q : ℤ)^s * τ i s - (p : ℤ)^s * τ j s

omit [Fintype α] in
/-- Capping the horizontal coordinate anywhere on the comparison window. -/
theorem HorizontalControl.opposite {x t R : ℝ} {w : ℕ → α → ℝ}
    (hv : HorizontalControl W N A K h Y x w)
    (hA : 1 ≤ A) (hY : 12 ≤ Y) (hx : Y ≤ x) (hh : 0 < h)
    (hW : ∀ i, |W i| ≤ R) (ht : |t - h * x| ≤ 3 * h) :
    ∀ i, |vectorEval N w t i| ≤ K + 4 * R := by
  obtain ⟨hu, hpt⟩ := localTime_extended hY hx hh ht
  have hc : (4 : ℝ) ≤ ((A+3 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ A+3 by omega)
  have hb := hv _ (hu.trans hc)
  rw [hpt] at hb
  intro i
  let u := localTime h x Y t
  have hid : vectorEval N w t i =
      chartResidual W u (vectorEval N w t) i + u * W i :=
    (sub_add_cancel _ _).symm
  rw [hid]
  refine (abs_add_le _ _).trans (add_le_add (hb i) ?_)
  rw [abs_mul]
  exact mul_le_mul hu (hW i) (abs_nonneg _) (by norm_num)

variable {i j : ι} {p q : ℕ} {c : α → ℤ} {P : ℕ → ℤ}

/-- The edge horizontal constant tracks the exact logarithmic displacement. -/
theorem horizontal_edge (hp : Positions E X (dyadicPrimes Q) Y Q) (hh : 0 < h)
    (he : (p,q) ∈ E i j)
    (hc : PolynomialEdge B N (v i) (v j) (z i) (z j) p q c P K (h * X i / q) (h/Q))
    (hi : HorizontalControl W N A K h Y (X i) (v i))
    (hj : HorizontalControl W N A K h Y (X j) (v j)) :
    ∀ r, |(c r : ℝ) - delta Y X i j p q * W r| ≤ 3 * K := by
  have hQ := hp.qpos
  obtain ⟨hp', hq'⟩ := hp.labels he
  have hp₀ := (hp.primes p hp').pos
  have hq₀ := (hp.primes q hq').pos
  let Δ := delta Y X i j p q
  have hd := delta_small hp he
  have ht : |0 - Δ| ≤ ((A+3 : ℕ) : ℝ) := by
    rw [zero_sub, abs_neg]
    exact hd.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) A])
  have hs : chartPoint h (X j) Y (0 - Δ) =
      p * (chartPoint h (X i) Y 0 / q) :=
    chartPoint_shift h hp.ypos hp₀ hq₀ (hp.xpos i) (hp.xpos j)
  have hu : chartPoint h (X i) Y 0 = h * X i := by simp [chartPoint]
  have hw : |chartPoint h (X i) Y 0 / q - h * X i / q| ≤ h/Q := by
    rw [hu, sub_self, abs_zero]
    positivity
  have hrel := hc.horizontal (chartPoint h (X i) Y 0 / q)
  rw [chartPoint_right _ _ _ _ hq₀, ← hs] at hrel
  intro r
  have ha := hi 0 (by rw [abs_zero]; positivity) r
  have hb := hj _ ht r
  have hg := hc.esmall _ hw r
  have hr := congrFun hrel r
  simp only [chartResidual, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
    zero_mul, zero_sub, sub_zero] at ha hb hr
  rw [abs_le] at ha hb hg ⊢
  change -(3 * K) ≤ (c r : ℝ) - Δ * W r ∧ (c r : ℝ) - Δ * W r ≤ 3*K
  constructor <;> linarith

def windowError (r : ℕ) (D K R : ℝ) :=
  K + 2 * (r : ℝ)^2 * D * (4*K + 4*R)^2

theorem central_window {R : ℝ} (hp : Positions E X (dyadicPrimes Q) Y Q)
    (hh : 0 < h) (hY : 12 ≤ Y) (hK : 0 ≤ K) (hR : 0 ≤ R) (hA : 1 ≤ A)
    (hB : B.Bounded D) (hW : ∀ t, |W t| ≤ R)
    (he : (p,q) ∈ E i j)
    (hc : PolynomialEdge B N (v i) (v j) (z i) (z j) p q c P K (h * X i / q) (h/Q))
    (hj : HorizontalControl W N A K h Y (X j) (v j))
    (hcv : ∀ t, |(c t : ℝ) - delta Y X i j p q * W t| ≤ 3 * K)
    {s : ℝ} (hs : |s - h * X i / q| ≤ h/Q) :
    |coeffEval N (z i) (q*s) - coeffEval N (z j) (p*s) - rightEval N P s| ≤
      windowError (Fintype.card α) D K R := by
  obtain ⟨e, g, he', hg, _, hz⟩ := hc.comparison hs
  let y := vectorEval N (v j) (p*s)
  have hy : ∀ t, |y t| ≤ K + 4 * R :=
    hj.opposite hA hY (hp.scale j).1 hh hW (opposite_window hp hh he hs)
  have hv : ∀ t, |(c t : ℝ)| ≤ 4*K + 4*R := by
    intro t
    have hm : |delta Y X i j p q * W t| ≤ R := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((delta_small hp he).trans (by norm_num))).trans
        (hW t)
    have ht := hcv t
    rw [abs_le] at hm ht ⊢
    constructor <;> linarith
  have h₁ := hB.eval (show 0 ≤ 4*K + 4*R by positivity) (x := e) (y := y)
    (fun t => (he' t).trans (by linarith)) (fun t => (hy t).trans (by linarith))
  have h₂ := hB.eval (show 0 ≤ 4*K + 4*R by positivity)
    (x := e+y) (y := fun r => (c r : ℝ))
    (fun t => (abs_add_le (e t) (y t)).trans (by linarith only [he' t, hy t, hK])) hv
  rw [hz, windowError, abs_le]
  rw [abs_le] at hg h₁ h₂
  unfold y at h₁ h₂
  constructor <;> linarith

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.RawBounds
/-!
# From original polynomial comparisons to the clearance hypotheses

No coefficient estimates for the central terms are assumed. They follow
from the window interpolation and the bounded horizontal residuals.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α ι : Type*} [Fintype α] {N M A : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}
  {τ : ι → ℕ → ℤ} {D K h Y Q R : ℝ}

def enlargedError (N A : ℕ) (K : ℝ) :=
  max (3*K) (windowCost N * K * (((N : ℝ) + 1) * (4 * ((A+2 : ℕ) : ℝ))) ^ N)

def physicalError (r N : ℕ) (D K R Y : ℝ) :=
  remoteCost N ((N : ℝ) + 2 * Y^2) (windowError r D K R)

theorem enlargedError_ge (N A : ℕ) (hK : 0 ≤ K) : K ≤ enlargedError N A K :=
  le_trans (by linarith : K ≤ 3*K) (le_max_left _ _)

theorem physicalError_nonneg (r N : ℕ) (hD : 0 ≤ D) (hK : 0 ≤ K) (R Y : ℝ) :
    0 ≤ physicalError r N D K R Y := by
  have hw := windowCost_pos N
  unfold physicalError remoteCost windowError
  positivity

theorem RawGraph.lifted (g : RawGraph B W N A M K h Y Q X v z τ E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hh : Q ≤ h) (hh' : h ≤ Y)
    (hY : 12 ≤ Y) (hK : 0 ≤ K) (hR : 0 ≤ R) (hA : 1 ≤ A)
    (hAY : ((A+2 : ℕ) : ℝ) ≤ Y) (hB : B.Bounded D) (hW : ∀ t, |W t| ≤ R) :
    LiftedGraph B W N A M (enlargedError N A K)
      (physicalError (Fintype.card α) N D K R Y) h Y X v z τ E V := by
  have hQ := hp.qpos
  have hh₀ := hQ.trans_le hh
  have hrad : 1 ≤ h / Q := (one_le_div hQ).mpr hh
  have hd := hB.nonneg
  refine ⟨fun i hi u hu r =>
    (g.horizontal i hi u hu r).trans (enlargedError_ge _ _ hK), ?_⟩
  intro i j p q hpq
  obtain ⟨hi, hj⟩ := g.support hpq
  obtain ⟨c, P, ⟨e⟩, hdiv⟩ := g.edge hpq
  have hc := horizontal_edge hp hh₀ hpq e (g.horizontal i hi) (g.horizontal j hj)
  have hq := (hp.labels hpq).2
  refine ⟨c, P, ?_, fun r => (hc r).trans (le_max_left _ _), ?_⟩
  · intro s hs hsN
    refine ⟨hdiv s hs hsN, ?_⟩
    refine centralDiff_bound (H := windowError (Fintype.card α) D K R)
      (by unfold windowError; positivity) hrad
      (c := h * X i / q) (fun t ht =>
        central_window hp hh₀ hY hK hR hA hB hW hpq e (g.horizontal j hj) hc ht)
      (add_le_add le_rfl (edge_center_le hp hh₀ hh' hq i)) ?_ hsN
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  · intro t ht
    have ht' : |(t : ℝ)| ≤ ((A+2 : ℕ) : ℝ) := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Nat.le_of_lt_succ (mem_range.mp ht)
    exact e.enlarge hK (by positivity) (chartPoint_div_window hp hh₀ hq i ht' hAY)
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) A]) (le_max_right _ _)

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.GeometryHeight
/-!
# Choosing one height exponent for real coordinates

A single exponent controls every positive coefficient after clearance.
The exponent depends on the degree and the input polynomial growth,
independently of the lift level and the vertex constants.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α ι : Type*} [Fintype α] [DecidableEq ι]
  {N a M l : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ}
  {D h U H Y Q : ℝ}

/-- A common polynomial exponent for the real chart correction. -/
def geometryHeight (N a : ℕ) := 3 * a + 2 + 3 * N

theorem loop_residue_height (hY : 2 ≤ Y) (hH : 0 ≤ H)
    (hl : (l : ℝ) ≤ Y ^ a) (hu : loopBound l U ≤ Y ^ a) (hh : H ≤ Y ^ a) :
    residueBound l U H ≤ Y ^ (3 * a + 2) := by
  have hY₀ : 1 ≤ Y := by linarith
  have hp : 0 ≤ loopBound l U := by unfold loopBound; positivity
  have h₂ : 2 ≤ Y ^ 2 := by nlinarith
  calc
    _ ≤ (Y ^ 2 * Y ^ a * Y ^ a) * Y ^ a := by
      unfold residueBound
      gcongr
    _ = _ := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega

theorem point_height (hY : 2 ≤ Y) (hh₁ : 0 ≤ h) (hh₂ : h ≤ Y)
    {x : ℝ} (hx₁ : 0 ≤ x) (hx₂ : x ≤ 2 * Y) {j : ℕ} (hj : j ≤ N) :
    |(h*x)^j| ≤ Y ^ (3 * N) := by
  have hY₁ : 1 ≤ Y := by linarith
  have hY₀ : 0 ≤ Y := by linarith
  have h₁ : h*x ≤ Y^3 := by
    exact (mul_le_mul hh₂ hx₂ hx₁ hY₀).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hY (sq_nonneg Y)])
  rw [abs_of_nonneg (by positivity : 0 ≤ (h*x)^j), pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h₁ j).trans
    (pow_le_pow_right₀ (one_le_pow₀ hY₁) hj)

theorem bracket_height (hY : 2 ≤ Y) (hr : (Fintype.card α : ℝ) ≤ Y)
    (hB : B.Bounded D) (hD : D ≤ Y ^ a)
    (hW : ∀ t, |W t| ≤ Y ^ a) {v : α → ℝ} (hv : ∀ t, |v t| ≤ Y ^ a) :
    |B.apply W v| ≤ Y ^ (3 * a + 2) := by
  have hY₀ : 0 < Y := by linarith
  have hD₀ := hB.nonneg
  refine (hB.eval (by positivity) hW hv).trans ?_
  calc
    _ ≤ Y ^ 2 * Y ^ a * (Y ^ a) ^ 2 := by gcongr
    _ = _ := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega

theorem LoopBudget.height (hb : LoopBudget E (dyadicPrimes Q) V N M l U H)
    (hp : Positions E X (dyadicPrimes Q) Y Q)
    (hY : 2 ≤ Y) (hr : (Fintype.card α : ℝ) ≤ Y)
    (hh₁ : 0 ≤ h) (hh₂ : h ≤ Y)
    (hl : (l : ℝ) ≤ Y ^ a) (hu : loopBound l U ≤ Y ^ a) (hH : H ≤ Y ^ a)
    (hB : B.Bounded D) (hD : D ≤ Y ^ a) (hW : ∀ t, |W t| ≤ Y ^ a)
    (hv : ∀ i ∈ V, ∀ j ∈ range (N+1), j ≠ 0 → ∀ t, |v i j t| ≤ Y ^ a) :
    ClearanceHeight B W N (geometryHeight N a) l h Y U H X v V := by
  intro i hi j hj hj₀
  have hY₀ := hp.ypos
  have hx := point_height hY hh₁ hh₂ (hp.xpos i).le (hp.scale i).2
    (Nat.le_of_lt_succ (mem_range.mp hj))
  have hz := loop_residue_height hY hb.scale hl hu hH
  have hv' := bracket_height hY hr hB hD hW (hv i hi j hj hj₀)
  rw [geometryHeight, pow_add, abs_mul]
  exact ⟨mul_le_mul hz hx (abs_nonneg _) (by positivity),
    mul_le_mul hv' hx (abs_nonneg _) (by positivity)⟩

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Terminal
/-!
# A common small form after the last central lift

The degree, chart height and the polynomial bound for the resulting
integer form are explicit. Only a fixed number of coefficient layers
and finitely many sampled comparisons are used.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift ErdosGRH

variable {α ι : Type*} [Fintype α] [DecidableEq ι]
  {N A M l a : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}
  {τ : ι → ℕ → ℤ} {D K R h U H Y Q ρ : ℝ}

/-- Conditions at one scale, after iteration of the central lift.
The only assumptions depending on the eventual scale are explicit
inequalities on the supplied numbers. -/
structure Terminal (B : Bracket α) (W : α → ℝ) (N a M l : ℕ) (D K U H h Y Q ρ : ℝ)
    (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ) (τ : ι → ℕ → ℤ)
    (E : Edges ι) (V : Finset ι) : Prop where
  positions : Positions E X (dyadicPrimes Q) Y Q
  loops : LoopBudget E (dyadicPrimes Q) V N M l U H
  graph : LiftedGraph B W N (geometryHeight N a) M K H h Y X v z τ E V
  coeff : ∀ i ∈ V, ∀ j ∈ range (N+1), j ≠ 0 → ∀ t, |v i j t| ≤ Y ^ a
  direction : ∀ t, |W t| ≤ Y ^ a
  bracket : B.Bounded D
  matrix : D ≤ Y ^ a
  length : 0 < h ∧ h ≤ Y
  walks : (l : ℝ) ≤ Y ^ a
  denominators : loopBound l U ≤ Y ^ a
  error : H ≤ Y ^ a
  unit : 1 ≤ K
  density : 0 < ρ
  edges : ρ * Y ≤ edgeMass Q E V
  primes : primeThreshold (geometryHeight N a) Q ≤ ρ
  size : testHeight (Fintype.card α) (geometryHeight N a) K ρ ≤ Y
  dimension : (Fintype.card α : ℝ) ≤ Y
  degree : (N : ℝ) * ((geometryHeight N a + 3 : ℕ) : ℝ) ≤ Y

def formHeight (r N a : ℕ) (D K ρ : ℝ) :=
  max (2*D) (2 * testHeight r (geometryHeight N a) K ρ + 2)

def formMargin (r N a : ℕ) (D K ρ : ℝ) :=
  centralMargin r N (geometryHeight N a) D K (testHeight r (geometryHeight N a) K ρ)

/-- One small integral form working on every retained vertex, on
the entire physical time interval. -/
def SmallForm (N : ℕ) (h : ℝ) (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (V : Finset ι)
    (M C : ℝ) : Prop :=
  ∃ m : α → ℤ, m ≠ 0 ∧ (∀ t, |(m t : ℝ)| ≤ M) ∧
    ∀ i ∈ V, ∀ s : ℝ, |s - h * X i| ≤ h →
      |∑ t, (m t : ℝ) * vectorEval N (v i) s t| ≤ C

theorem Terminal.obstruction (g : Terminal B W N a M l D K U H h Y Q ρ X v z τ E V)
    (hY : 2 ≤ Y)
    (hs : ∀ K R : ℝ, 1 ≤ K → R ≤ Y →
      ∀ J : ℕ, 0 < J → (cellCount (Fintype.card α) K : ℝ) ^ Fintype.card α * J ≤ R →
        HorizontalGap W R → StripBudget W Y Q K R J) :
    HorizontalObstruction W (formHeight (Fintype.card α) N a D K ρ)
      (formMargin (Fintype.card α) N a D K ρ) := by
  let A := geometryHeight N a
  let R := testHeight (Fintype.card α) A K ρ
  let J := testCount A ρ
  have hb := LoopBudget.height g.loops g.positions hY g.dimension g.length.1.le g.length.2
    g.walks g.denominators g.error g.bracket g.matrix g.direction g.coeff
  have hs' := hs K R g.unit g.size J (testCount_pos _ _) le_rfl
  have hd := (mul_lt_mul_of_pos_right
    (strip_cost_lt g.density g.primes) g.positions.ypos).trans_le g.edges
  exact g.graph.obstruction g.loops hb g.positions g.bracket g.degree g.unit hs' hd

theorem Terminal.smallForm (g : Terminal B W N a M l D K U H h Y Q ρ X v z τ E V)
    (hY : 2 ≤ Y)
    (hs : ∀ K R : ℝ, 1 ≤ K → R ≤ Y →
      ∀ J : ℕ, 0 < J → (cellCount (Fintype.card α) K : ℝ) ^ Fintype.card α * J ≤ R →
        HorizontalGap W R → StripBudget W Y Q K R J) :
    let r := Fintype.card α
    SmallForm N h X v V (formHeight r N a D K ρ)
      (formSize r (formHeight r N a D K ρ) (formMargin r N a D K ρ) K) := by
  obtain ⟨m, hm, hc, hL⟩ := g.obstruction hY hs
  refine ⟨m, hm, hc, ?_⟩
  have hD := g.bracket.nonneg
  intro i hi s hs
  refine form_bound hY (g.positions.scale i).1 g.length.1 hc
    (le_trans (by positivity) (le_max_left _ _)) hL.le ?_ hs
  intro u hu
  exact g.graph.horizontal i hi u
    (hu.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) (geometryHeight N a)]))

/-- The full final step, with thresholds uniform over arbitrary finite
vertex sets, matrices, integral lifts and chart families. -/
theorem eventually_terminal_geometry (hGRH : DirichletLNonvanishingRightOfHalf) (a : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y →
    ∀ {α ι : Type*} [Fintype α] [DecidableEq ι] (B : Bracket α) (W : α → ℝ)
      (N M l : ℕ) (D K U H h ρ : ℝ) (X : ι → ℝ) (v : ι → ℕ → α → ℝ)
      (z : ι → ℕ → ℝ) (τ : ι → ℕ → ℤ) (E : Edges ι) (V : Finset ι),
      Terminal B W N a M l D K U H h Y Q ρ X v z τ E V →
      let r := Fintype.card α
      SmallForm N h X v V (formHeight r N a D K ρ)
        (formSize r (formHeight r N a D K ρ) (formMargin r N a D K ρ) K) := by
  filter_upwards [eventually_ge_atTop 2, eventually_stripBudget hGRH (a : ℝ) (Nat.cast_nonneg _)]
    with Y hY hs
  intro Q hQ₁ hQ₂ α ι _ _ B W N M l D K U H h ρ X v z τ E V g
  refine g.smallForm hY ?_
  intro K' R hK hR J hJ hcount hgap
  exact hs Q K' R hQ₁ hQ₂ hK hR W J g.dimension hJ hcount hgap
    (by simpa only [Real.rpow_natCast] using g.direction)

theorem Terminal.vertex_count (g : Terminal B W N a M l D K U H h Y Q ρ X v z τ E V) :
    ρ * Y ≤ V.card := by
  refine g.edges.trans ?_
  have hh : ∑ i ∈ V, ∑ j ∈ V, (E i j).card ≤ V.card * (dyadicPrimes Q).card ^ 2 := by
    calc
      _ ≤ ∑ _i ∈ V, (dyadicPrimes Q).card ^ 2 := by
        exact sum_le_sum fun i _ => (row_card _ _ _).symm.le.trans (g.loops.labels.row_le V i)
      _ = _ := by simp
  unfold edgeMass
  by_cases h : (dyadicPrimes Q).card = 0
  · simp [h]
  · rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hh

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Delete
/-!
# Deleting all vertices with a local witness

An ordered pair of prime labels determines at most one neighbor of a given
vertex. On a balanced graph, deleting a vertex therefore costs at most twice
the number of ordered pairs of labels. If every sufficiently large induced
graph contains a witness, the full graph has many witnesses.
-/

noncomputable section
open Finset Chowla.Lift
namespace Chowla.PrimeTwist.Spectrum

variable {ι : Type*} {E : Edges ι} {P : Finset ℕ} {S : Finset ι}
  {Y T : ℝ}

private theorem mass_rows_le (h : Labelling E P) (U V : Finset ι) :
    countEdges E U V ≤ U.card * (P.card:ℝ)^2 := by
  classical
  rw [count_rows]
  calc
    _ ≤ ∑ _i ∈ U, (P.card:ℝ)^2 := sum_le_sum fun i _ => by exact_mod_cast h.row_le V i
    _ = _ := by rw [sum_const,nsmul_eq_mul]

private theorem mass_symm (h : Balanced E) (U V : Finset ι) :
    countEdges E U V = countEdges E V U := by
  unfold countEdges
  rw [sum_comm]
  exact congrArg Nat.cast (sum_congr rfl fun j _ => sum_congr rfl fun i _ => h.card i j)

private theorem mass_partition (E : Edges ι) (U V : Finset ι)
    (f : ι → Prop) [DecidablePred f] :
    countEdges E U V =
      countEdges E (U.filter f) V + countEdges E (U.filter fun i => ¬ f i) V := by
  unfold countEdges
  rw [← Nat.cast_add, sum_filter_add_sum_filter_not]

theorem delete_bound (hl : Labelling E P) (hb : Balanced E) (S : Finset ι)
    (f : ι → Prop) [DecidablePred f] :
    countEdges E S S ≤ 2 * (S.filter f).card * (P.card:ℝ)^2 +
      countEdges E (S.filter fun i => ¬ f i) (S.filter fun i => ¬ f i) := by
  let U := S.filter f
  let V := S.filter fun i => ¬ f i
  have h₁ : countEdges E S S = countEdges E U S + countEdges E V S :=
    mass_partition E S S f
  have h₂ : countEdges E V S = countEdges E U V + countEdges E V V :=
    (mass_symm hb V S).trans (mass_partition E S V f)
  change countEdges E S S ≤ 2 * U.card * (P.card:ℝ)^2 + countEdges E V V
  rw [h₁,h₂]
  linarith only [mass_rows_le hl U S,mass_rows_le hl U V]

/-- If every subset retaining at least a fraction `T⁻²` of the reference mass
contains a witness, there are at least `Y / T³` vertices with witnesses. -/
theorem many_of_supported (hl : Labelling E P) (hb : Balanced E)
    (ht : 2 ≤ T) (hm : Y * (P.card:ℝ)^2 ≤ T * countEdges E S S)
    (f : ι → Prop)
    (hs : ∀ U ⊆ S, Y * (P.card:ℝ)^2 ≤ T^2 * countEdges E U U → ∃ i ∈ U, f i) :
    ∃ V ⊆ S, Y ≤ T^3 * V.card ∧ ∀ i ∈ V, f i := by
  classical
  let U := S.filter fun i => ¬ f i
  let V := S.filter f
  have ht₀ : 0 ≤ T := by linarith
  have hu : T^2 * countEdges E U U < Y * (P.card:ℝ)^2 := by
    apply lt_of_not_ge
    intro h
    obtain ⟨i,hi,hf⟩ := hs U (filter_subset _ _) h
    exact (mem_filter.mp hi).2 hf
  have hu' : 2*T * countEdges E U U < Y * (P.card:ℝ)^2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show 2*T ≤ T^2 by nlinarith) (by unfold countEdges; positivity)) hu
  have hd : countEdges E S S ≤ 2 * V.card * (P.card:ℝ)^2 + countEdges E U U :=
    delete_bound hl hb S f
  have hy : Y ≤ 4*T * V.card := by
    by_contra! hn
    linarith only [hm,hu',mul_le_mul_of_nonneg_left hd ht₀,
      mul_le_mul_of_nonneg_right hn.le (sq_nonneg (P.card:ℝ))]
  refine ⟨V, filter_subset _ _, hy.trans ?_, fun i hi => (mem_filter.mp hi).2⟩
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (by nlinarith) ht₀

end Chowla.PrimeTwist.Spectrum
end

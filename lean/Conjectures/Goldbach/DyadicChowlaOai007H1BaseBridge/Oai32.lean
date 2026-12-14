import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai06
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai10
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai12
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai18
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai24
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai26
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai30
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai31

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai32: 21 source units.
-/

namespace DyadicChowlaOai007

section MCircuitsCircuitRestrictionDecay
namespace TwoPointCorrelations

open scoped Classical

lemma restricted_error_le_degree_failure {n t : ℕ} (f : BooleanCube n → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1) (L : Finset (Fin n)) (y : BooleanCube n) :
    cubeAverage (fun x => (f (restrictCube L y x) -
      walshTruncation (fun z => f (restrictCube L y z)) t x) ^ 2) ≤
      if WalshDegreeLE (fun x => f (restrictCube L y x)) t then (0 : ℝ) else 1 := by
  split_ifs with h
  · rw [walshTruncation_error_eq_zero h]
  · apply (walshTruncation_error_le_square _ _).trans
    calc
      cubeAverage (fun x => (f (restrictCube L y x)) ^ 2) ≤
          cubeAverage (fun _ : BooleanCube n => (1 : ℝ)) := by
        apply cubeAverage_mono
        intro x
        rcases hf (restrictCube L y x) with hx | hx <;> simp [hx]
      _ = 1 := cubeAverage_const 1

theorem fourier_tail_le_degree_failure {n : ℕ} (f : BooleanCube n → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (t d : ℕ)
    (ht : 2 * (t : ℝ) ≤ p * (d + 1)) (hd : 8 ≤ p * (d + 1)) :
    cubeAverage (fun x => (f x - walshTruncation f d x) ^ 2) ≤
      2 * (bernoulliCubeLaw n p hp hp1).average (fun mask => cubeAverage (fun y =>
        if WalshDegreeLE (fun x => f (restrictCube (sampledCoordinates mask) y x)) t
          then (0 : ℝ) else 1)) := by
  apply (fourier_tail_le_random_restriction f p hp hp1 t d ht hd).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply FiniteLaw.average_mono
  intro mask
  apply cubeAverage_mono
  intro y
  exact restricted_error_le_degree_failure f hf _ y

lemma degree_failure_le_decision_tree_failure {n t : ℕ} (f : BooleanCube n → ℝ) :
    (if WalshDegreeLE f t then (0 : ℝ) else 1) ≤
      if ∃ c : BooleanDecisionTree n, c.depth ≤ t ∧ c.indicator = f then 0 else 1 := by
  by_cases h : ∃ c : BooleanDecisionTree n, c.depth ≤ t ∧ c.indicator = f
  · obtain ⟨c, hc, rfl⟩ := h
    have hd := c.indicator_degree.mono hc
    simp only [hd, ite_true]
    split_ifs <;> norm_num
  · simp only [h, ite_false]
    split_ifs <;> norm_num

end TwoPointCorrelations
end MCircuitsCircuitRestrictionDecay

section MCircuitsCircuitFourierSwitching
namespace TwoPointCorrelations

open scoped Classical

theorem fourier_tail_le_small_tree_failure {n : ℕ} (f : BooleanCube n → Bool)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (r D : ℕ)
    (hr : 2 * (r : ℝ) ≤ p * (D + 1)) (hD : 8 ≤ p * (D + 1)) :
    cubeAverage (fun x => ((if f x then (1 : ℝ) else 0) -
      walshTruncation (fun y => if f y then 1 else 0) D x) ^ 2) ≤
      2 * (restrictionLaw n p hp hp1).probability
        (fun ρ => ¬ HasSmallDecisionTree (fun x => f (ρ.apply x)) r) := by
  have hf (x) : (if f x then (1 : ℝ) else 0) = 0 ∨
      (if f x then (1 : ℝ) else 0) = 1 := by cases f x <;> simp
  apply (fourier_tail_le_degree_failure _ hf p hp hp1 r D hr hD).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [FiniteLaw.probability, restrictionLaw_average]
  apply FiniteLaw.average_mono
  intro mask
  apply cubeAverage_mono
  intro y
  by_cases h : HasSmallDecisionTree
      (fun x => f ((partialAssignmentOfMask mask y).apply x)) r
  · obtain ⟨T, hT, he⟩ := h
    have hd : WalshDegreeLE
        (fun x => if f (restrictCube (sampledCoordinates mask) y x) then (1 : ℝ) else 0) r := by
      have hi : (fun x => if f (restrictCube (sampledCoordinates mask) y x)
          then (1 : ℝ) else 0) = T.indicator := by
        funext x
        simp only [BooleanDecisionTree.indicator, he, partialAssignmentOfMask_apply]
      rw [hi]
      exact T.indicator_degree.mono hT
    simp only [hd, ite_true]
    split_ifs <;> norm_num
  · simp only [h, not_false_eq_true, ite_true]
    split_ifs <;> norm_num

theorem AC0Circuit.fourier_tail_switching {n : ℕ} (c : AC0Circuit n)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1) (r : ℕ) (hr : 1 ≤ r)
    (hq : ((3 * (2 * r + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p)) ≤ 1 / 2)
    (d D : ℕ) (hc : c.depth ≤ d)
    (hDr : 2 * (r : ℝ) ≤ p ^ d * (D + 1)) (hD : 8 ≤ p ^ d * (D + 1)) :
    cubeAverage (fun x => (c.indicator x - walshTruncation c.indicator D x) ^ 2) ≤
      4 * (c.size : ℝ) *
        (((3 * (2 * r + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p))) ^ (r + 1) := by
  have hf := fourier_tail_le_small_tree_failure c.eval (p ^ d) (pow_nonneg hp _)
    (pow_le_one₀ hp hp1.le) r D hDr hD
  apply hf.trans
  have hh := c.restriction_shallow p hp hp1 r hr hq d hc
  have hmul := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 2 by norm_num)
  convert hmul using 1
  ring

end TwoPointCorrelations
end MCircuitsCircuitFourierSwitching

section MCircuitsCircuitFourierDegree
namespace TwoPointCorrelations

open scoped Classical

def switchingDenominator (r : ℕ) : ℕ := 24 * (2 * r + 3) ^ 2

def switchingDegree (d r : ℕ) : ℕ := 8 * (r + 1) * switchingDenominator r ^ d

lemma switchingDenominator_pos (r : ℕ) : 0 < switchingDenominator r := by
  unfold switchingDenominator
  positivity

theorem AC0Circuit.fourier_tail_polynomial_degree {n : ℕ} (c : AC0Circuit n)
    (d r : ℕ) (hc : c.depth ≤ d) (hr : 1 ≤ r) :
    cubeAverage (fun x => (c.indicator x -
      walshTruncation c.indicator (switchingDegree d r) x) ^ 2) ≤
      4 * (c.size : ℝ) * (1 / 2 : ℝ) ^ (r + 1) := by
  let R : ℝ := switchingDenominator r
  let p : ℝ := 1 / R
  have hR : 0 < R := by
    dsimp [R]
    exact_mod_cast switchingDenominator_pos r
  have hR2 : 2 ≤ R := by
    dsimp [R, switchingDenominator]
    push_cast
    nlinarith [sq_nonneg (2 * (r : ℝ) + 2), show (0 : ℝ) ≤ r from Nat.cast_nonneg r]
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hphalf : p ≤ 1 / 2 := by
    dsimp [p]
    exact (div_le_div_iff₀ hR (by norm_num)).mpr (by linarith)
  have hp1 : p < 1 := lt_of_le_of_lt hphalf (by norm_num)
  have hRp : R * p = 1 := by dsimp [p]; field_simp
  have hA : ((3 * (2 * r + 3) ^ 2 : ℕ) : ℝ) * 8 = R := by
    dsimp [R, switchingDenominator]
    push_cast
    ring
  have hq : ((3 * (2 * r + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p)) ≤ 1 / 2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 1 - p by linarith)).mpr
    rw [← hA] at hRp
    nlinarith [hRp]
  have hmain : p ^ d * (switchingDegree d r : ℝ) = 8 * (r + 1 : ℝ) := by
    dsimp [switchingDegree, p, R]
    push_cast
    field_simp [ne_of_gt (show (0 : ℝ) < switchingDenominator r from hR)]
    rw [← mul_pow]
    simp [ne_of_gt (show (0 : ℝ) < switchingDenominator r from hR)]
  have hprod : 8 * (r + 1 : ℝ) ≤ p ^ d * ((switchingDegree d r : ℝ) + 1) := by
    calc
      _ = p ^ d * (switchingDegree d r : ℝ) := hmain.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hp _)
  have hh := c.fourier_tail_switching p hp hp1 r hr hq d (switchingDegree d r) hc
    (by nlinarith [show (0 : ℝ) ≤ r by positivity]) (by linarith)
  apply hh.trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq _)
    (by positivity)

end TwoPointCorrelations
end MCircuitsCircuitFourierDegree

section MCircuitsCircuitDyadicBudgets
namespace TwoPointCorrelations

open scoped Classical

def bravermanSamples (j : ℕ) : ℕ := 40 * (j + 1)
def bravermanBase (j : ℕ) : ℕ := bravermanSamples j * (j + 3)
def bravermanNormExponent (j : ℕ) : ℕ :=
  (2 * j + 3) * (2 * bravermanBase j + 2) ^ 22
def bravermanErrorExponent (j : ℕ) : ℕ := 20 * (j + 3)
def bravermanSwitches (j : ℕ) : ℕ :=
  2 * bravermanNormExponent j + bravermanErrorExponent j + j + 10
def bravermanDegree (j : ℕ) : ℕ :=
  2 * (bravermanBase j ^ 22 + switchingDegree 89 (bravermanSwitches j))

lemma bravermanSamples_pos (j : ℕ) : 1 ≤ bravermanSamples j := by
  unfold bravermanSamples
  omega

lemma bravermanBase_pos (j : ℕ) : 1 ≤ bravermanBase j := by
  unfold bravermanBase
  have := bravermanSamples_pos j
  nlinarith

lemma bravermanSwitches_pos (j : ℕ) : 1 ≤ bravermanSwitches j := by
  unfold bravermanSwitches
  omega

lemma nat_log_le_of_dyadic {m j : ℕ} (hm : m ≤ 2 ^ j) : Nat.log 2 m ≤ j := by
  simpa only [Nat.log_pow (by norm_num : 1 < 2)] using Nat.log_mono_right (b := 2) hm

lemma braverman_error_size_budget {m j : ℕ} (hm : m ≤ 2 ^ j) :
    AC0Circuit.exceptionPolynomialBound m (bravermanSamples j) * m ≤
      2 ^ bravermanErrorExponent j := by
  have hj : j + 1 ≤ 2 ^ j := Nat.succ_le_of_lt j.lt_two_pow_self
  have hs : bravermanSamples j ≤ 2 ^ (j + 6) := by
    unfold bravermanSamples
    calc
      40 * (j + 1) ≤ 64 * 2 ^ j := Nat.mul_le_mul (by norm_num) hj
      _ = 2 ^ (j + 6) := by rw [pow_add]; ring
  have hl : Nat.log 2 m + 3 ≤ 2 ^ (j + 2) := by
    have hh := nat_log_le_of_dyadic hm
    rw [pow_add]
    norm_num
    omega
  have hp : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
  have hbracket : 1 + m * (1 + m) ≤ 2 ^ (2 * j + 2) := by
    calc
      1 + m * (1 + m) ≤ 4 * (2 ^ j) ^ 2 := by nlinarith [hm]
      _ = 2 ^ (2 * j + 2) := by
        rw [pow_add, show 2 * j = j * 2 by omega, pow_mul]
        ring
  have hadd : 5 + m ≤ 2 ^ (4 * j + 10) := by
    calc
      5 + m ≤ 8 * 2 ^ j := by omega
      _ = 2 ^ (j + 3) := by rw [pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hprod : bravermanSamples j * (Nat.log 2 m + 3) * (1 + m * (1 + m)) ≤
      2 ^ (4 * j + 10) := by
    calc
      _ ≤ 2 ^ (j + 6) * 2 ^ (j + 2) * 2 ^ (2 * j + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hs hl) hbracket
      _ = _ := by simp only [← pow_add]; congr 1; omega
  calc
    _ ≤ (2 ^ (4 * j + 10) + 2 ^ (4 * j + 10)) * 2 ^ j :=
      Nat.mul_le_mul (Nat.add_le_add hadd hprod) hm
    _ = 2 ^ (5 * j + 11) := by simp only [pow_succ]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold bravermanErrorExponent; omega)

end TwoPointCorrelations
end MCircuitsCircuitDyadicBudgets

section MCircuitsCircuitDyadicApproximation
namespace TwoPointCorrelations

open scoped Classical

lemma braverman_approx_degree_bound {m j d : ℕ} (hm : m ≤ 2 ^ j) (hd : d ≤ 22) :
    (bravermanSamples j * (Nat.log 2 m + 3)) ^ d ≤ bravermanBase j ^ 22 := by
  have hbase : bravermanSamples j * (Nat.log 2 m + 3) ≤ bravermanBase j :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (nat_log_le_of_dyadic hm) 3)
  exact (Nat.pow_le_pow_left hbase _).trans
    (Nat.pow_le_pow_right (bravermanBase_pos j) hd)

lemma braverman_norm_power_bound {m j d : ℕ} (hm : m ≤ 2 ^ j) (hd : d ≤ 22) :
    (2 * (bravermanSamples j * (Nat.log 2 m + 3)) + 2) ^ d ≤
      (2 * bravermanBase j + 2) ^ 22 := by
  have hbase : bravermanSamples j * (Nat.log 2 m + 3) ≤ bravermanBase j :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (nat_log_le_of_dyadic hm) 3)
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hbase) 2) _).trans
    (Nat.pow_le_pow_right (by omega) hd)

lemma braverman_norm_base_bound {m j : ℕ} (hm : m ≤ 2 ^ j) :
    2 * ((m : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ (2 * j + 3) := by
  have hmreal : (m : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hm
  have htwo : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hsum : (m : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ j := by linarith only [hmreal, htwo]
  calc
    _ ≤ 2 * (2 * (2 : ℝ) ^ j) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg m) zero_le_one) hsum 2) (by norm_num)
    _ = _ := by
      rw [pow_add, show 2 * j = j * 2 by omega, pow_mul]
      ring

theorem AC0Circuit.dyadic_approximation {n j : ℕ}
    (ν : FiniteLaw (BooleanCube n)) (c : AC0Circuit n)
    (hc : c.depth ≤ 22) (hm : c.size ≤ 2 ^ j) :
    ∃ (P : BooleanCube n → ℝ) (E : AC0Circuit n),
      WalshDegreeLE P (bravermanBase j ^ 22) ∧
      E.depth ≤ 89 ∧ E.size ≤ 2 ^ bravermanErrorExponent j ∧
      ν.probability (fun x => E.eval x = true) ≤
        (2 : ℝ) ^ j * (7 / 8 : ℝ) ^ bravermanSamples j ∧
      (∀ x, E.eval x ≠ true → P x = c.indicator x) ∧
      ∀ x, |P x| ≤ (2 : ℝ) ^ bravermanNormExponent j := by
  obtain ⟨P, E, hP, hd, hsize, hprob, he, hnorm⟩ :=
    c.polynomial_error_approximation ν (bravermanSamples j) (bravermanSamples_pos j)
  have hmreal : (c.size : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hm
  have h89 : E.depth ≤ 89 := hd.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hc) 1)
  refine ⟨P, E, hP.mono (braverman_approx_degree_bound hm hc), h89,
    hsize.trans (braverman_error_size_budget hm), ?_, he, ?_⟩
  · exact hprob.trans (mul_le_mul_of_nonneg_right hmreal (by positivity))
  · intro x
    calc
      |P x| ≤ _ := hnorm x
      _ ≤ ((2 : ℝ) ^ (2 * j + 3)) ^
          ((2 * (bravermanSamples j * (Nat.log 2 c.size + 3)) + 2) ^ c.depth) :=
        pow_le_pow_left₀ (by positivity) (braverman_norm_base_bound hm) _
      _ ≤ ((2 : ℝ) ^ (2 * j + 3)) ^ ((2 * bravermanBase j + 2) ^ 22) :=
        pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (braverman_norm_power_bound hm hc)
      _ = _ := by rw [← pow_mul]; rfl

end TwoPointCorrelations
end MCircuitsCircuitDyadicApproximation

section MCircuitsCircuitDyadicErrors
namespace TwoPointCorrelations

lemma dyadic_cancel (a b : ℕ) :
    (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (a + b) = (1 / 2 : ℝ) ^ b := by
  rw [pow_add]
  calc
    _ = (2 * (1 / 2) : ℝ) ^ a * (1 / 2 : ℝ) ^ b := by rw [mul_pow]; ring
    _ = _ := by norm_num

lemma braverman_exception_loss (j : ℕ) :
    8 * ((2 : ℝ) ^ j * (7 / 8 : ℝ) ^ bravermanSamples j) ≤
      (1 / 2 : ℝ) ^ (j + 1) := by
  have hsmall : (7 / 8 : ℝ) ^ bravermanSamples j ≤ (1 / 2 : ℝ) ^ (2 * j + 4) := by
    calc
      _ = ((7 / 8 : ℝ) ^ 40) ^ (j + 1) := by rw [← pow_mul]; rfl
      _ ≤ ((1 / 2 : ℝ) ^ 5) ^ (j + 1) :=
        pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ = (1 / 2 : ℝ) ^ (5 * (j + 1)) := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc
    _ ≤ 8 * ((2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (2 * j + 4)) := by gcongr
    _ = (2 : ℝ) ^ (j + 3) * (1 / 2 : ℝ) ^ ((j + 3) + (j + 1)) := by
      have hcoef : 8 * (2 : ℝ) ^ j = (2 : ℝ) ^ (j + 3) := by rw [pow_add]; ring
      rw [← mul_assoc, hcoef]
      congr 2
      omega
    _ = _ := dyadic_cancel _ _

lemma braverman_spectral_loss (j : ℕ) :
    2 * ((2 : ℝ) ^ bravermanNormExponent j) ^ 2 *
      (4 * (2 : ℝ) ^ bravermanErrorExponent j *
        (1 / 2 : ℝ) ^ (bravermanSwitches j + 1)) ≤
      (1 / 2 : ℝ) ^ (j + 1) := by
  let a := 2 * bravermanNormExponent j + bravermanErrorExponent j + 3
  have he : bravermanSwitches j + 1 = a + (j + 8) := by
    dsimp [bravermanSwitches, a]
    omega
  have hcoef : 2 * ((2 : ℝ) ^ bravermanNormExponent j) ^ 2 *
      (4 * (2 : ℝ) ^ bravermanErrorExponent j) = (2 : ℝ) ^ a := by
    dsimp [a]
    rw [pow_add, pow_add, show 2 * bravermanNormExponent j =
      bravermanNormExponent j * 2 by omega, pow_mul]
    ring
  calc
    _ = (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (a + (j + 8)) := by
      rw [he]
      rw [← mul_assoc, hcoef]
    _ = (1 / 2 : ℝ) ^ (j + 8) := dyadic_cancel _ _
    _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

lemma braverman_total_loss (j : ℕ) :
    8 * ((2 : ℝ) ^ j * (7 / 8 : ℝ) ^ bravermanSamples j) +
      2 * ((2 : ℝ) ^ bravermanNormExponent j) ^ 2 *
        (4 * (2 : ℝ) ^ bravermanErrorExponent j *
          (1 / 2 : ℝ) ^ (bravermanSwitches j + 1)) ≤ (1 / 2 : ℝ) ^ j := by
  have h₁ := braverman_exception_loss j
  have h₂ := braverman_spectral_loss j
  have he : (1 / 2 : ℝ) ^ (j + 1) + (1 / 2 : ℝ) ^ (j + 1) =
      (1 / 2 : ℝ) ^ j := by rw [pow_succ]; ring
  exact (add_le_add h₁ h₂).trans_eq he

end TwoPointCorrelations
end MCircuitsCircuitDyadicErrors

section MCircuitsCircuitDyadicComparison
namespace TwoPointCorrelations

open scoped Classical

theorem AC0Circuit.dyadic_comparison_lower {n j t : ℕ} (c : AC0Circuit n)
    (hc : c.depth ≤ 22) (hm : c.size ≤ 2 ^ j) (ht : bravermanDegree j ≤ t)
    (g : BooleanCube n → ℝ) (hg : ∀ x, 0 ≤ g x) (hmean : cubeAverage g = 1)
    (hwise : TWiseUniformDensity g t) :
    cubeAverage c.indicator - (1 / 2 : ℝ) ^ j ≤
      cubeAverage (fun x => g x * c.indicator x) := by
  obtain ⟨P, E, hP, hdepth, hsize, hprob, hexact, hnorm⟩ :=
    c.dyadic_approximation (mixedCubeLaw g hg hmean) hc hm
  let D := switchingDegree 89 (bravermanSwitches j)
  have herror : cubeAverage (fun x => (E.indicator x - walshTruncation E.indicator D x) ^ 2) ≤
      4 * (2 : ℝ) ^ bravermanErrorExponent j *
        (1 / 2 : ℝ) ^ (bravermanSwitches j + 1) := by
    apply (E.fourier_tail_polynomial_degree 89 (bravermanSwitches j) hdepth
      (bravermanSwitches_pos j)).trans
    have hreal : (E.size : ℝ) ≤ (2 : ℝ) ^ bravermanErrorExponent j := by
      exact_mod_cast hsize
    gcongr
  have hF (x) : c.indicator x = 0 ∨ c.indicator x = 1 := by
    cases he : c.eval x <;> simp [AC0Circuit.indicator, he]
  have hbound : 1 ≤ (2 : ℝ) ^ bravermanNormExponent j := one_le_pow₀ (by norm_num)
  have hdegree : (bravermanBase j ^ 22 + D) + (bravermanBase j ^ 22 + D) ≤ t := by
    dsimp [bravermanDegree] at ht
    dsimp [D]
    omega
  have hh := hwise.approximation_lower hg hmean hF hP
    (walshTruncation_degree E.indicator D) hdegree
    (fun x hx => hexact x (by simp [hx])) hbound hnorm hprob herror
  have hloss := braverman_total_loss j
  linarith

theorem AC0Circuit.dyadic_comparison {n j t : ℕ} (c : AC0Circuit n)
    (hc : c.depth ≤ 22) (hm : c.size ≤ 2 ^ j) (ht : bravermanDegree j ≤ t)
    (g : BooleanCube n → ℝ) (hg : ∀ x, 0 ≤ g x) (hmean : cubeAverage g = 1)
    (hwise : TWiseUniformDensity g t) :
    |cubeAverage (fun x => g x * c.indicator x) - cubeAverage c.indicator| ≤
      (1 / 2 : ℝ) ^ j := by
  have hlo := c.dyadic_comparison_lower hc hm ht g hg hmean hwise
  have hhi := c.negate.dyadic_comparison_lower (by simpa [AC0Circuit.negate_depth] using hc)
    (by simpa [AC0Circuit.negate_size] using hm) ht g hg hmean hwise
  have hu : cubeAverage c.negate.indicator = 1 - cubeAverage c.indicator := by
    change cubeAverage (fun x => c.negate.indicator x) = _
    simp_rw [AC0Circuit.negate_indicator]
    rw [cubeAverage_sub, cubeAverage_const]
  have hgneg : cubeAverage (fun x => g x * c.negate.indicator x) =
      1 - cubeAverage (fun x => g x * c.indicator x) := by
    simp_rw [AC0Circuit.negate_indicator, mul_sub, mul_one]
    rw [cubeAverage_sub, hmean]
  rw [hu, hgneg] at hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end TwoPointCorrelations
end MCircuitsCircuitDyadicComparison

section MCircuitsCircuitPolynomialGrowth
namespace TwoPointCorrelations

def NatPolynomialGrowth (f : ℕ → ℕ) : Prop :=
  ∃ K C : ℕ, ∀ j, f j ≤ K * (j + 1) ^ C

namespace NatPolynomialGrowth

theorem const (a : ℕ) : NatPolynomialGrowth (fun _ => a) :=
  ⟨a, 0, fun _ => by simp⟩

theorem id : NatPolynomialGrowth (fun j => j) :=
  ⟨1, 1, fun _ => by simp⟩

theorem add {f g : ℕ → ℕ} (hf : NatPolynomialGrowth f) (hg : NatPolynomialGrowth g) :
    NatPolynomialGrowth (fun j => f j + g j) := by
  obtain ⟨K, C, hK⟩ := hf
  obtain ⟨L, D, hL⟩ := hg
  refine ⟨K + L, C + D, fun j => ?_⟩
  calc
    _ ≤ K * (j + 1) ^ C + L * (j + 1) ^ D := Nat.add_le_add (hK j) (hL j)
    _ ≤ K * (j + 1) ^ (C + D) + L * (j + 1) ^ (C + D) := by
      gcongr <;> omega
    _ = _ := by ring

theorem mul {f g : ℕ → ℕ} (hf : NatPolynomialGrowth f) (hg : NatPolynomialGrowth g) :
    NatPolynomialGrowth (fun j => f j * g j) := by
  obtain ⟨K, C, hK⟩ := hf
  obtain ⟨L, D, hL⟩ := hg
  refine ⟨K * L, C + D, fun j => ?_⟩
  calc
    _ ≤ (K * (j + 1) ^ C) * (L * (j + 1) ^ D) := Nat.mul_le_mul (hK j) (hL j)
    _ = _ := by rw [pow_add]; ring

theorem pow {f : ℕ → ℕ} (hf : NatPolynomialGrowth f) (k : ℕ) :
    NatPolynomialGrowth (fun j => f j ^ k) := by
  obtain ⟨K, C, hK⟩ := hf
  refine ⟨K ^ k, C * k, fun j => ?_⟩
  calc
    _ ≤ (K * (j + 1) ^ C) ^ k := Nat.pow_le_pow_left (hK j) k
    _ = _ := by rw [mul_pow, pow_mul]

end NatPolynomialGrowth

theorem bravermanDegree_polynomial : NatPolynomialGrowth bravermanDegree := by
  have hid := NatPolynomialGrowth.id
  have hbase : NatPolynomialGrowth bravermanBase :=
    ((NatPolynomialGrowth.const 40).mul (hid.add (NatPolynomialGrowth.const 1))).mul
      (hid.add (NatPolynomialGrowth.const 3))
  have hnorm : NatPolynomialGrowth bravermanNormExponent :=
    ((NatPolynomialGrowth.const 2).mul hid |>.add (NatPolynomialGrowth.const 3)).mul
      (((NatPolynomialGrowth.const 2).mul hbase |>.add (NatPolynomialGrowth.const 2)).pow 22)
  have herror : NatPolynomialGrowth bravermanErrorExponent :=
    (NatPolynomialGrowth.const 20).mul (hid.add (NatPolynomialGrowth.const 3))
  have hr : NatPolynomialGrowth bravermanSwitches :=
    ((((NatPolynomialGrowth.const 2).mul hnorm).add herror).add hid).add
      (NatPolynomialGrowth.const 10)
  have hden : NatPolynomialGrowth (fun j => switchingDenominator (bravermanSwitches j)) :=
    (NatPolynomialGrowth.const 24).mul
      ((((NatPolynomialGrowth.const 2).mul hr).add (NatPolynomialGrowth.const 3)).pow 2)
  have hD : NatPolynomialGrowth (fun j => switchingDegree 89 (bravermanSwitches j)) :=
    (((NatPolynomialGrowth.const 8).mul (hr.add (NatPolynomialGrowth.const 1))).mul
      (hden.pow 89))
  exact (NatPolynomialGrowth.const 2).mul ((hbase.pow 22).add hD)

theorem bravermanDegree_polynomial_positive :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ j, bravermanDegree j ≤ K * (j + 1) ^ C := by
  obtain ⟨K, C, h⟩ := bravermanDegree_polynomial
  refine ⟨K + 1, C + 1, by omega, by omega, fun j => (h j).trans ?_⟩
  exact Nat.mul_le_mul (Nat.le_succ K) (Nat.pow_le_pow_right (by omega) (Nat.le_succ C))

end TwoPointCorrelations
end MCircuitsCircuitPolynomialGrowth

section MCircuitsCircuitLogarithmicBudget
namespace TwoPointCorrelations

lemma dyadic_index_of_ratio (m : ℕ) (hm : 1 ≤ m) (ε : ℝ)
    (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    ∃ j : ℕ, m ≤ 2 ^ j ∧ (1 / 2 : ℝ) ^ j ≤ ε ∧
      (j : ℝ) + 1 ≤ 6 * Real.log ((m : ℝ) / ε) := by
  let L := Real.log ((m : ℝ) / ε)
  have hmreal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hratio : (2 : ℝ) ≤ (m : ℝ) / ε := by
    apply (le_div_iff₀ hε).mpr
    linarith
  have hlogtwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hL : 1 / 2 ≤ L := hlogtwo.trans (Real.log_le_log (by norm_num) hratio)
  let j := ⌈2 * L⌉₊
  have hjlo : 2 * L ≤ (j : ℝ) := Nat.le_ceil _
  have hjhi : (j : ℝ) < 2 * L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hlogbound : L ≤ (j : ℝ) * Real.log 2 := by
    nlinarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
  have hx : (m : ℝ) / ε ≤ (2 : ℝ) ^ j := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    simpa only [Real.log_pow] using hlogbound
  have hmul : (m : ℝ) ≤ (2 : ℝ) ^ j * ε := (div_le_iff₀ hε).mp hx
  have hmle : (m : ℝ) ≤ (2 : ℝ) ^ j := by nlinarith [show (0 : ℝ) < 2 ^ j by positivity]
  have heps : (1 / 2 : ℝ) ^ j ≤ ε := by
    have hh : (1 : ℝ) / (2 : ℝ) ^ j ≤ ε :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    simpa only [div_pow, one_pow] using hh
  exact ⟨j, by exact_mod_cast hmle, heps, by linarith⟩

theorem bravermanDegree_logarithmic_budget :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
        (K : ℝ) * (Real.log ((m : ℝ) / ε)) ^ C ≤ (t : ℝ) →
        ∃ j : ℕ, m ≤ 2 ^ j ∧ (1 / 2 : ℝ) ^ j ≤ ε ∧ bravermanDegree j ≤ t := by
  obtain ⟨K, C, hK, hC, hbound⟩ := bravermanDegree_polynomial_positive
  refine ⟨K * 6 ^ C, C, by positivity, hC, ?_⟩
  intro m hm ε hε hεhalf t ht
  obtain ⟨j, hmj, hjε, hjlog⟩ := dyadic_index_of_ratio m hm ε hε hεhalf
  refine ⟨j, hmj, hjε, ?_⟩
  have hj : (bravermanDegree j : ℝ) ≤ (K : ℝ) * ((j : ℝ) + 1) ^ C := by
    exact_mod_cast hbound j
  have hdeg : (bravermanDegree j : ℝ) ≤ (t : ℝ) := by
    calc
      _ ≤ _ := hj
      _ ≤ (K : ℝ) * (6 * Real.log ((m : ℝ) / ε)) ^ C := by gcongr
      _ = ((K * 6 ^ C : ℕ) : ℝ) * (Real.log ((m : ℝ) / ε)) ^ C := by
        push_cast
        rw [mul_pow]
        ring
      _ ≤ _ := ht
  exact_mod_cast hdeg

end TwoPointCorrelations
end MCircuitsCircuitLogarithmicBudget

section MCircuitsBravermanDepth22Theorem
namespace TwoPointCorrelations

theorem bravermanDepth22Input : BravermanDepth22Input := by
  obtain ⟨K, C, hK, hC, hbudget⟩ := bravermanDegree_logarithmic_budget
  refine ⟨K, C, hK, hC, ?_⟩
  intro n c hc ε hε hεhalf t ht g hg hmean hwise
  obtain ⟨j, hmj, hεj, htj⟩ := hbudget c.size c.size_pos ε hε hεhalf t ht
  exact (c.dyadic_comparison hc hmj htj g hg hmean hwise).trans hεj

end TwoPointCorrelations
end MCircuitsBravermanDepth22Theorem

section MBoundsPrimeRowMoments
namespace TwoPointCorrelations

open Finset
open scoped Classical

namespace FiniteLaw

lemma independent_average_grouped {ι A : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [Fintype A]
    (μ : (i : ι) → κ i → FiniteLaw A) (F : ((i : ι) → κ i → A) → ℝ) :
    (independent (fun p : Sigma κ => μ p.1 p.2)).average
      (fun x => F (fun i k => x ⟨i, k⟩)) =
        (dependentIndependent (fun i => independent (μ i))).average F := by
  let e := Equiv.piCurry (fun (i : ι) (_ : κ i) => A)
  calc
    _ = ∑ x : (i : ι) → κ i → A,
        (independent (fun p : Sigma κ => μ p.1 p.2)).weight (e.symm x) * F x :=
      (e.symm.sum_comp (fun x : Sigma κ → A =>
        (independent (fun p : Sigma κ => μ p.1 p.2)).weight x *
          F (fun i k => x ⟨i, k⟩))).symm
    _ = _ := by
      simp only [average, dependentIndependent, independent, Fintype.prod_sigma]
      rfl

lemma independent_average_disjoint_products {ι I A : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    {κ : I → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [Fintype A]
    (μ : ι → FiniteLaw A) (e : (i : I) → κ i → ι)
    (he : Function.Injective (fun p : Sigma κ => e p.1 p.2))
    (f : (i : I) → (κ i → A) → ℝ) :
    (independent μ).average (fun x => ∏ i, f i (fun k => x (e i k))) =
      ∏ i, (independent (fun k => μ (e i k))).average (f i) := by
  have hb := independent_average_embedding (fun p : Sigma κ => e p.1 p.2) he μ
    (fun x : Sigma κ → A => ∏ i, f i (fun k => x ⟨i, k⟩))
  rw [independent_average_grouped (fun i k => μ (e i k))
    (fun x => ∏ i, f i (x i)), dependentIndependent_average_product] at hb
  exact hb

end FiniteLaw

lemma prime_band_row_second_moment {J : ℕ} (P : Fin J → Finset ℕ)
    (hP : ∀ j p, p ∈ P j → 2 ≤ p) (ambient : Finset ℕ)
    (hambient : ∀ p ∈ ambient, 2 ≤ p) (hsub : ∀ j, P j ⊆ ambient)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    (paddingOriginalLaw ambient hambient).average (fun x =>
      ∏ j : Fin J, (booleanCount (fun p : P j => x ⟨p.val, hsub j p.property⟩) +
        primeHarmonicMass (P j)) ^ 2) ≤
      ∏ j : Fin J, (4 * (primeHarmonicMass (P j)) ^ 2 + primeHarmonicMass (P j)) := by
  let e : (j : Fin J) → P j → ambient := fun j p => ⟨p.val, hsub j p.property⟩
  have he : Function.Injective (fun p : Sigma (fun j => P j) => e p.1 p.2) := by
    rintro ⟨j, p⟩ ⟨l, q⟩ hpq
    have hv : p.val = q.val := congrArg Subtype.val hpq
    have hjl : j = l := by
      by_contra hne
      exact disjoint_left.mp (hdisjoint j l (Ne.symm hne)) p.property (hv.symm ▸ q.property)
    subst l
    exact congrArg (Sigma.mk j) (Subtype.ext hv)
  rw [paddingOriginalLaw,
    FiniteLaw.independent_average_disjoint_products
      (fun p : ambient => paddingOriginalPrimeLaw p (hambient p p.property)) e he
      (fun j a => (booleanCount a + primeHarmonicMass (P j)) ^ 2)]
  apply prod_le_prod₀
  · intro j _
    exact FiniteLaw.average_nonneg _ (fun _ => sq_nonneg _)
  · intro j _
    have hm : (∑ p : P j, 1 / (p.val : ℝ)) = primeHarmonicMass (P j) := by
      simp only [primeHarmonicMass, one_div]
    simpa only [paddingOriginalPrimeLaw, e, hm] using
      independent_boolean_shifted_count_square
        (fun p : P j => 1 / (p.val : ℝ)) (fun _ => by positivity)
        (fun p => by
          apply (div_le_one (by exact_mod_cast (show 0 < p.val by have := hP j p p.property; omega))).mpr
          exact_mod_cast (show 1 ≤ p.val by have := hP j p p.property; omega))

noncomputable def primeRowMajorant {J : ℕ} (P : Fin J → Finset ℕ) (Q : Finset ℕ)
    (n : ℤ) : ℝ :=
  actualPaddingWeight Q n *
    ∏ j : Fin J, ((actualPaddingDegree (P j) n : ℝ) + primeHarmonicMass (P j))

namespace ProhibitedPrimeFamily

variable {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)

theorem prime_row_second_moment (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (P : Fin J → Finset ℕ) (hsub : ∀ j, P j ⊆ data.P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (site : ℤ) :
    (data.residueLaw B hB).average (fun x =>
      (primeRowMajorant P data.Q (data.residueOrigin x + site)) ^ 2) ≤
      (∏ q : data.Q, (1 + 24 / (q.val : ℝ))) *
        ∏ j : Fin J, (4 * (primeHarmonicMass (P j)) ^ 2 + primeHarmonicMass (P j)) := by
  let F := fun x : data.P → Bool =>
    ∏ j : Fin J, (booleanCount (fun p : P j => x ⟨p.val, hsub j p.property⟩) +
      primeHarmonicMass (P j)) ^ 2
  let g := fun n : ℤ => (actualPaddingWeight data.Q n) ^ 2
  have he (x : ↥(data.P ∪ data.Q) → Fin B) :
      (primeRowMajorant P data.Q (data.residueOrigin x + site)) ^ 2 =
        F (fun p => decide ((p.val : ℤ) ∣ data.residueOrigin x + site)) *
          g (data.residueOrigin x + site) := by
    simp only [primeRowMajorant, mul_pow, prod_pow, F, g, actualPrimeDegree_eq_count]
    ring
  simp_rw [he]
  rw [data.residue_average_prime_boolean_padding hB site F g
    (fun n m hnm => congrArg (fun t : ℝ => t ^ 2)
      (actualPaddingWeight_residue_congr data.Q n m hnm))]
  have hq : (data.paddingResidueLaw B hB).average
      (fun z => g (data.paddingResidueOrigin z + site)) =
        ∏ q : data.Q, (1 + 24 / (q.val : ℝ)) := by
    have hl (z : data.Q → Fin B) : g (data.paddingResidueOrigin z + site) =
        (paddingTiltWeight data.Q (paddingResidueAvailable data.Q B site z)) ^ 2 := by
      dsimp only [g]
      rw [actualPaddingWeight_lift data.Q B site z (data.paddingResidueOrigin z + site)
        (fun p => by rw [Int.cast_add, data.paddingResidueOrigin_spec])]
    simp_rw [hl]
    rw [paddingResidueLaw, padding_residue_average data.Q B
      (fun p hp => (data.primeQ p hp).two_le)
      (fun p hp => hB p (mem_union_right _ hp)) site
      (fun a => (paddingTiltWeight data.Q a) ^ 2)]
    exact padding_weight_square_average data.Q _
  rw [hq, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun _ _ => by positivity))
  exact prime_band_row_second_moment P
    (fun j p hp => (data.primeP p (hsub j hp)).two_le) data.P
    (fun p hp => (data.primeP p hp).two_le) hsub hdisjoint

end ProhibitedPrimeFamily

end TwoPointCorrelations
end MBoundsPrimeRowMoments

section MBoundsPositiveRowMajorant
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma positivePrimeWeight_tuple {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (d : (j : Fin J) → P j) (n : ℤ) :
    positivePrimeWeight (∏ j, (d j).val).primeFactors n =
      ∏ j, ((if ((d j).val : ℤ) ∣ n then 1 else 0) + 1 / ((d j).val : ℝ)) := by
  have hinj := selectedPrimeValues_injective d hdisjoint
  have hf : (∏ j, (d j).val).primeFactors = univ.image (fun j => (d j).val) :=
    familyTuple_primeFactors (fun j (p : P j) => p.val)
      (fun j p => hprime j _ p.property) d hinj
  rw [positivePrimeWeight, hf]
  rw [prod_image]
  intro i _ j _ hij
  exact hinj hij

lemma positivePrimeWeight_tuple_sum {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (n : ℤ) :
    (∑ d ∈ primeTupleDivisors P, positivePrimeWeight d.primeFactors n) =
      ∏ j, ((actualPaddingDegree (P j) n : ℝ) + primeHarmonicMass (P j)) := by
  rw [primeTupleDivisors, sum_image]
  · simp_rw [positivePrimeWeight_tuple P hprime hdisjoint]
    have he := (Fintype.prod_sum (fun j (p : P j) =>
      (if (p.val : ℤ) ∣ n then (1 : ℝ) else 0) + 1 / (p.val : ℝ))).symm
    apply he.trans
    apply prod_congr rfl
    intro j _
    rw [sum_add_distrib, actualPrimeDegree_eq_count]
    simp only [booleanCount, primeHarmonicMass, decide_eq_true_eq, one_div]
  · intro x _ y _ hxy
    exact primeTuple_injective hprime hdisjoint hxy

lemma positivePrimeWeight_tuple_sum_le {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (n : ℤ) (W : ℝ)
    (hV : ∀ j, primeHarmonicMass (P j) ≤ 2 * W)
    (hdegree : (actualPaddingDegree (univ.biUnion P) n : ℝ) ≤ 6 * W * J) :
    (∑ d ∈ primeTupleDivisors P, positivePrimeWeight d.primeFactors n) ≤ (8 * W) ^ J := by
  rw [positivePrimeWeight_tuple_sum P hprime hdisjoint]
  have hd : (∑ j, (actualPaddingDegree (P j) n : ℝ)) ≤ 6 * W * J := by
    rw [← Nat.cast_sum, ← actualPaddingDegree_biUnion P hdisjoint]
    exact hdegree
  have hb := nonneg_product_le_power_card
    (fun j => (actualPaddingDegree (P j) n : ℝ) + primeHarmonicMass (P j)) (8 * W)
    (fun j => add_nonneg (Nat.cast_nonneg _) (by unfold primeHarmonicMass; positivity))
    (sum_degree_budget (fun j => (actualPaddingDegree (P j) n : ℝ))
      (fun j => primeHarmonicMass (P j)) W hV (by simpa only [Fintype.card_fin] using hd))
  simpa only [Fintype.card_fin] using hb

lemma abs_centeredTuple_sum_le {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (n : ℤ) (W : ℝ)
    (hV : ∀ j, primeHarmonicMass (P j) ≤ 2 * W)
    (hdegree : (actualPaddingDegree (univ.biUnion P) n : ℝ) ≤ 6 * W * J) :
    (∑ d ∈ primeTupleDivisors P, |centeredTuple d.primeFactors n|) ≤ (8 * W) ^ J := by
  exact (sum_le_sum (fun d _ => abs_centeredTuple_le_positivePrimeWeight d.primeFactors n)).trans
    (positivePrimeWeight_tuple_sum_le P hprime hdisjoint n W hV hdegree)

lemma positive_tuple_padding_row_bound {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (Q D : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (hD : D ⊆ primeTupleDivisors P)
    (padding : ℕ → Finset ℕ) (hpadding : ∀ d ∈ D, padding d ⊆ retainedPrimeDivisors Q)
    (n : ℤ) :
    (∑ d ∈ D, ∑ q ∈ padding d,
      actualPaddingCoefficient q * positivePrimeWeight d.primeFactors n *
        if (q : ℤ) ∣ n then 1 else 0) ≤ primeRowMajorant P Q n := by
  calc
    _ ≤ ∑ d ∈ D, positivePrimeWeight d.primeFactors n * actualPaddingWeight Q n := by
      apply sum_le_sum
      intro d hd
      calc
        _ = positivePrimeWeight d.primeFactors n *
            (∑ q ∈ padding d, if (q : ℤ) ∣ n then actualPaddingCoefficient q else 0) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro q _
          split_ifs <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by
          rw [actualPaddingWeight_eq_divisor_sum Q hQ n]
          exact sum_le_sum_of_subset_of_nonneg (hpadding d hd) (by
            intro q _ _
            split_ifs
            · exact actualPaddingCoefficient_nonneg q
            · exact le_rfl)) (positivePrimeWeight_nonneg _ _)
    _ ≤ ∑ d ∈ primeTupleDivisors P,
        positivePrimeWeight d.primeFactors n * actualPaddingWeight Q n :=
      sum_le_sum_of_subset_of_nonneg hD (by
        intro d _ _
        exact mul_nonneg (positivePrimeWeight_nonneg _ _) (by
          exact zero_le_one.trans (actualPaddingWeight_one_le Q n)))
    _ = _ := by
      rw [← sum_mul, positivePrimeWeight_tuple_sum P hprime hdisjoint]
      exact mul_comm _ _

end TwoPointCorrelations
end MBoundsPositiveRowMajorant

section MBoundsGraphTesting
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma matrixOperator_sum {D V : Type*} [Fintype D] [Fintype V] [DecidableEq V]
    (A : D → V → V → ℂ) :
    matrixOperator (fun i j => ∑ d, A d i j) = ∑ d, matrixOperator (A d) := by
  ext v i
  have hsum : ∀ s : Finset D, (∑ d ∈ s, matrixOperator (A d)) v = ∑ d ∈ s, matrixOperator (A d) v := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih => simp [ih]
  rw [hsum univ]
  simp only [matrixOperator_apply, WithLp.ofLp_sum, Finset.sum_apply, sum_mul]
  rw [sum_comm]

lemma sum_familyCenter_abs_le {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (n : ℤ) (W : ℝ)
    (hV : ∀ j, primeHarmonicMass (P j) ≤ 2 * W)
    (hdegree : (actualPaddingDegree (univ.biUnion P) n : ℝ) ≤ 6 * W * J) :
    (∑ d : (j : Fin J) → P j,
      |familyCenter (fun j (p : P j) => p.val) (fun _ _ => 0) d n|) ≤ (8 * W) ^ J := by
  have hb := abs_centeredTuple_sum_le P hprime hdisjoint n W hV hdegree
  rw [primeTupleDivisors, sum_image] at hb
  · simpa only [familyCenter_zero_eq_centeredTuple _ (fun j p => hprime j _ p.property)
      _ (selectedPrimeValues_injective _ hdisjoint), familyTuple] using hb
  · intro d _ e _ hde
    exact primeTuple_injective hprime hdisjoint hde

theorem prime_graph_test_deterministic {J : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (P : Fin J → Finset ℕ) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (site : V → ℤ) (hinj : Function.Injective site)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → V → V → Prop)
    (hL : 0 < L) (hK : 0 ≤ K) (hW : 0 ≤ W)
    (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hV : ∀ j, primeHarmonicMass (P j) ≤ 2 * W)
    (v : EuclideanSpace ℂ V) (hv : ∀ i, ‖v i‖ ≤ g (site i))
    (hdegree : ∀ i, v i ≠ 0 →
      (actualPaddingDegree (univ.biUnion P) (site i) : ℝ) ≤ 6 * W * J)
    (G : ℝ) (hG : 0 ≤ G) (hweight : ∀ i, v i ≠ 0 → (g (site i)) ^ 2 ≤ G) :
    ‖inner ℂ v ((∑ d, primeFamilyGraphOperator (fun j (p : P j) => p.val)
      (fun _ _ => 0) site Q u eligible g L K extra h gate d) v)‖ ≤
        Fintype.card V * (2 * K * (8 * W) ^ J) * G := by
  let A (d : (j : Fin J) → P j) := maskedIntegerEdgeMatrix site Q u
    (eligible (familyTuple (fun j (p : P j) => p.val) d)) g
    (familyCenter (fun j (p : P j) => p.val) (fun _ _ => 0) d)
    L K (extra (familyTuple (fun j (p : P j) => p.val) d)) h
    (familyTuple (fun j (p : P j) => p.val) d)
    (gate (familyTuple (fun j (p : P j) => p.val) d))
  have hrow (i : V) (hi : v i ≠ 0) :
      (∑ j, ‖∑ d, A d i j‖ * g (site j) / g (site i)) ≤ 2 * K * (8 * W) ^ J := by
    calc
      _ ≤ ∑ j, (∑ d, ‖A d i j‖) * g (site j) / g (site i) := by
        apply sum_le_sum
        intro j _
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (hg _).le) (hg _).le
      _ = ∑ d, ∑ j, ‖A d i j‖ * g (site j) / g (site i) := by
        simp only [sum_mul, sum_div]
        rw [sum_comm]
      _ ≤ ∑ d : (j : Fin J) → P j,
          2 * K * |familyCenter (fun j (p : P j) => p.val) (fun _ _ => 0) d (site i)| := by
        apply sum_le_sum
        intro d _
        exact maskedIntegerEdgeMatrix_weighted_row site hinj Q u _ g _ L K _ h _ _
          hL hK hu hg (fun q _ n => familyCenter_padding_periodic _ _ d h q n) i
      _ = 2 * K * ∑ d : (j : Fin J) → P j,
          |familyCenter (fun j (p : P j) => p.val) (fun _ _ => 0) d (site i)| := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_familyCenter_abs_le P hprime hdisjoint (site i) W hV (hdegree i hi)) (by positivity)
  have ht := weighted_matrix_test_uniform (fun i j => ∑ d, A d i j)
    (fun i => g (site i)) (2 * K * (8 * W) ^ J) G
    (fun i => hg _) (by positivity) hG v hv hrow hweight
  rw [matrixOperator_sum] at ht
  exact ht

end TwoPointCorrelations
end MBoundsGraphTesting

section MBoundsPrimeRowMomentScale
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma prime_row_moment_product_bound {J : ℕ} (Q : Finset ℕ) (V : Fin J → ℝ)
    (L W : ℝ) (hL : 1 ≤ L) (hW : 10 ≤ W)
    (hQ : (∑ p ∈ Q, 1 / (p : ℝ)) ≤ Real.log L)
    (hV0 : ∀ j, 0 ≤ V j) (hV : ∀ j, V j ≤ 2 * W)
    (hJ : (J : ℝ) * (6 * W) ≤ Real.log L) :
    (∏ q : Q, (1 + 24 / (q.val : ℝ))) *
      (∏ j : Fin J, (4 * (V j) ^ 2 + V j)) ≤ L ^ (25 : ℕ) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hQprod : (∏ q : Q, (1 + 24 / (q.val : ℝ))) ≤ Real.exp (24 * Real.log L) := by
    calc
      _ ≤ ∏ q : Q, Real.exp (24 / (q.val : ℝ)) := by
        apply prod_le_prod₀
        · intro q _
          positivity
        · intro q _
          simpa only [add_comm] using Real.add_one_le_exp (24 / (q.val : ℝ))
      _ = Real.exp (24 * ∑ p ∈ Q, 1 / (p : ℝ)) := by
        rw [← Real.exp_sum, ← sum_coe_sort Q (fun p : ℕ => 1 / (p : ℝ)), mul_sum]
        congr 1
        apply sum_congr rfl
        intro q _
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hbase : 18 * W ^ 2 ≤ Real.exp (6 * W) := by
    have hE : W ≤ Real.exp W := by linarith [Real.add_one_le_exp W]
    have hE4 : (18 : ℝ) ≤ Real.exp (4 * W) := by
      linarith [Real.add_one_le_exp (4 * W)]
    calc
      _ ≤ Real.exp (4 * W) * (Real.exp W) ^ 2 :=
        mul_le_mul hE4 (pow_le_pow_left₀ (by linarith) hE 2)
          (sq_nonneg W) (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
  have hVprod : (∏ j : Fin J, (4 * (V j) ^ 2 + V j)) ≤ Real.exp (Real.log L) := by
    calc
      _ ≤ ∏ _j : Fin J, Real.exp (6 * W) := by
        apply prod_le_prod₀
        · intro j _
          exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hV0 j)
        · intro j _
          have hv : 4 * (V j) ^ 2 + V j ≤ 18 * W ^ 2 := by
            have hs := mul_nonneg (hV0 j) (sub_nonneg.mpr (hV j))
            have ht := sq_nonneg (2 * W - V j)
            nlinarith [hV j, hV0 j]
          exact hv.trans hbase
      _ = Real.exp ((J : ℝ) * (6 * W)) := by
        simp only [prod_const, card_univ, Fintype.card_fin]
        rw [Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr hJ
  calc
    _ ≤ Real.exp (24 * Real.log L) * Real.exp (Real.log L) :=
      mul_le_mul hQprod hVprod (prod_nonneg (fun j _ => add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hV0 j))) (Real.exp_pos _).le
    _ = L ^ (25 : ℕ) := by
      rw [← Real.exp_add]
      rw [show 24 * Real.log L + Real.log L = (25 : ℕ) * Real.log L by norm_num; ring]
      rw [Real.exp_nat_mul, Real.exp_log hLp]

namespace FiniteLaw

lemma square_event_average_le {α : Type*} [Fintype α] (μ : FiniteLaw α)
    (f : α → ℝ) (E : α → Prop) :
    (μ.average (fun x => f x * if E x then 1 else 0)) ^ 2 ≤
      μ.average (fun x => (f x) ^ 2) * μ.probability E := by
  have hh := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (f := fun x => μ.weight x * (f x) ^ 2)
    (g := fun x => μ.weight x * if E x then 1 else 0)
    (r := fun x => μ.weight x * (f x * if E x then 1 else 0))
    (fun x _ => mul_nonneg (μ.nonneg x) (sq_nonneg _))
    (fun x _ => mul_nonneg (μ.nonneg x) (by split_ifs <;> norm_num))
    (fun x _ => by split_ifs <;> ring_nf <;> exact le_rfl)
  exact hh

end FiniteLaw

namespace ProhibitedPrimeFamily

variable {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)

theorem prime_row_second_moment_polynomial (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (P : Fin J → Finset ℕ) (hsub : ∀ j, P j ⊆ data.P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (site : ℤ)
    (L W : ℝ) (hL : 1 ≤ L) (hW : 10 ≤ W)
    (hQ : (∑ p ∈ data.Q, 1 / (p : ℝ)) ≤ Real.log L)
    (hV : ∀ j, primeHarmonicMass (P j) ≤ 2 * W)
    (hJ : (J : ℝ) * (6 * W) ≤ Real.log L) :
    (data.residueLaw B hB).average (fun x =>
      (primeRowMajorant P data.Q (data.residueOrigin x + site)) ^ 2) ≤ L ^ (25 : ℕ) := by
  apply (data.prime_row_second_moment hB P hsub hdisjoint site).trans
  exact prime_row_moment_product_bound data.Q (fun j => primeHarmonicMass (P j)) L W
    hL hW hQ (fun j => by unfold primeHarmonicMass; positivity) hV hJ

theorem prime_row_rare_square_bound (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (P : Fin J → Finset ℕ) (hsub : ∀ j, P j ⊆ data.P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (site : ℤ)
    (L W : ℝ) (hL : 1 ≤ L) (hW : 10 ≤ W)
    (hQ : (∑ p ∈ data.Q, 1 / (p : ℝ)) ≤ Real.log L)
    (hV : ∀ j, primeHarmonicMass (P j) ≤ 2 * W)
    (hJ : (J : ℝ) * (6 * W) ≤ Real.log L)
    (E : (↥(data.P ∪ data.Q) → Fin B) → Prop)
    (hE : (data.residueLaw B hB).probability E ≤
      Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ))) :
    ((data.residueLaw B hB).average (fun x =>
      primeRowMajorant P data.Q (data.residueOrigin x + site) * if E x then 1 else 0)) ^ 2 ≤
        L ^ (25 : ℕ) * Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) := by
  apply ((data.residueLaw B hB).square_event_average_le _ E).trans
  exact mul_le_mul (data.prime_row_second_moment_polynomial hB P hsub hdisjoint site
    L W hL hW hQ hV hJ) hE
      ((data.residueLaw B hB).probability_nonneg E) (by positivity)

end ProhibitedPrimeFamily

end TwoPointCorrelations
end MBoundsPrimeRowMomentScale

section MBoundsRareRowDecay
namespace TwoPointCorrelations

open Filter

lemma eventually_rare_row_exponent (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop,
      (2 * C + 25) * Real.log L + 2 * L ^ (9 / 10 : ℝ) ≤
        (1 / 2 : ℝ) * L ^ (199 / 200 : ℝ) := by
  have hlog := (isLittleO_log_rpow_atTop (show 0 < (199 / 200 : ℝ) by norm_num)).bound
    (show 0 < 1 / (8 * (2 * C + 26)) by positivity)
  have hpower := (tendsto_rpow_atTop (y := (19 / 200 : ℝ)) (by norm_num)).eventually
    (eventually_ge_atTop (8 : ℝ))
  filter_upwards [hlog, hpower, eventually_ge_atTop (1 : ℝ)] with L hl hp hL
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hln : 0 ≤ Real.log L := Real.log_nonneg hL
  have hR : 0 ≤ L ^ (199 / 200 : ℝ) := Real.rpow_nonneg hLp.le _
  rw [Real.norm_eq_abs, abs_of_nonneg hln, Real.norm_eq_abs, abs_of_nonneg hR] at hl
  have hc : (2 * C + 25) * Real.log L ≤ (1 / 8 : ℝ) * L ^ (199 / 200 : ℝ) := by
    calc
      _ ≤ (2 * C + 26) * Real.log L := by nlinarith
      _ ≤ (2 * C + 26) * ((1 / (8 * (2 * C + 26))) * L ^ (199 / 200 : ℝ)) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by field_simp
  have hh := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hLp.le (9 / 10 : ℝ))
  have he : L ^ (9 / 10 : ℝ) * L ^ (19 / 200 : ℝ) = L ^ (199 / 200 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  rw [he] at hh
  nlinarith

theorem eventually_rare_row_decay (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ A x : ℝ, 0 ≤ A → 0 ≤ x →
      A ≤ Real.exp (C * Real.log L) →
      x ^ 2 ≤ L ^ (25 : ℕ) * Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) →
      A * x ≤ Real.exp (-L ^ (9 / 10 : ℝ)) := by
  filter_upwards [eventually_rare_row_exponent C hC, eventually_ge_atTop (1 : ℝ)]
      with L hscale hL
  intro A x hA hx hAbound hxbound
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hA2 := pow_le_pow_left₀ hA hAbound 2
  have hh := mul_le_mul hA2 hxbound (sq_nonneg x)
    (sq_nonneg (Real.exp (C * Real.log L)))
  have hL25 : Real.exp ((25 : ℕ) * Real.log L) = L ^ (25 : ℕ) := by
    rw [Real.exp_nat_mul, Real.exp_log hLp]
  have he : (Real.exp (C * Real.log L)) ^ 2 *
      (L ^ (25 : ℕ) * Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ))) =
        Real.exp ((2 * C + 25) * Real.log L -
          (1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) := by
    rw [← Real.exp_nat_mul, ← hL25, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [he] at hh
  have hexp := Real.exp_le_exp.mpr
    (show (2 * C + 25) * Real.log L - (1 / 2 : ℝ) * L ^ (199 / 200 : ℝ) ≤
      -(2 * L ^ (9 / 10 : ℝ)) by linarith)
  have hsq : (A * x) ^ 2 ≤ (Real.exp (-L ^ (9 / 10 : ℝ))) ^ 2 := by
    calc
      _ = A ^ 2 * x ^ 2 := mul_pow _ _ _
      _ ≤ Real.exp ((2 * C + 25) * Real.log L -
          (1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) := hh
      _ ≤ Real.exp (-(2 * L ^ (9 / 10 : ℝ))) := hexp
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hAx : 0 ≤ A * x := mul_nonneg hA hx
  have hpos := Real.exp_pos (-L ^ (9 / 10 : ℝ))
  nlinarith

end TwoPointCorrelations
end MBoundsRareRowDecay

section MBoundsActualRareRow
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma primeRowMajorant_nonneg {J : ℕ} (P : Fin J → Finset ℕ) (Q : Finset ℕ) (n : ℤ) :
    0 ≤ primeRowMajorant P Q n := by
  apply mul_nonneg (zero_le_one.trans (actualPaddingWeight_one_le Q n))
  apply prod_nonneg
  intro j _
  apply add_nonneg (Nat.cast_nonneg _)
  unfold primeHarmonicMass
  positivity

theorem ModFiveThetaInput.eventually_actual_row_second_moment (hP : ModFiveThetaInput)
    (E : Finset ℕ) (W : ℝ) (hW : 10 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (h M B : ℕ)
      (data : ProhibitedPrimeFamily h (primeSupplyCount W L) M),
      data.P = centeredPrimePool E (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L) →
      data.Q = paddingPrimeSupply E L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (site : ℤ),
      (data.residueLaw B hB).average (fun x =>
        (primeRowMajorant (centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L))
          data.Q (data.residueOrigin x + site)) ^ 2) ≤ L ^ (25 : ℕ) := by
  filter_upwards [hP.eventually_actual_prime_supplies E W (by linarith),
    hP.eventually_padding_pool_mass E, eventually_ge_atTop (1 : ℝ)] with L hs hq hL
  intro h M B data hp hqeq hB site
  let J := primeSupplyCount W L
  let A := L ^ (199 / 200 : ℝ)
  let P := centeredPrimeBands E A W J
  have hA : 0 ≤ A := Real.rpow_nonneg (by linarith) _
  have hsub (j : Fin J) : P j ⊆ data.P := by
    rw [hp]
    exact centeredPrimeBand_subset_pool E A W J j
  have hdisjoint (j l : Fin J) (hne : l ≠ j) : Disjoint (P j) (P l) :=
    centeredPrimeBands_disjoint E A W J hA (by linarith) j l hne
  have hV (j : Fin J) : primeHarmonicMass (P j) ≤ 2 * W := by
    simpa only [P, centeredPrimeBands, primeHarmonicMass_eq_sum, A] using (hs.2.2 j.val).2.2
  have hQ : (∑ p ∈ data.Q, 1 / (p : ℝ)) ≤ Real.log L := by
    rw [hqeq, ← primeHarmonicMass_eq_sum]
    exact hq
  have hJ : (J : ℝ) * (6 * W) ≤ Real.log L := by
    have hj := primeSupplyCount_mul_bound W L (by linarith) hL
    have hl := Real.log_nonneg hL
    change (J : ℝ) * (6 * W) ≤ (1 / 200 : ℝ) * Real.log L at hj
    linarith
  exact data.prime_row_second_moment_polynomial hB P hsub hdisjoint site L W hL hW hQ hV hJ

theorem ModFiveThetaInput.eventually_actual_rare_row (hP : ModFiveThetaInput)
    (E : Finset ℕ) (W C : ℝ) (hW : 10 ≤ W) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (h M B : ℕ)
      (data : ProhibitedPrimeFamily h (primeSupplyCount W L) M),
      data.P = centeredPrimePool E (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L) →
      data.Q = paddingPrimeSupply E L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (site : ℤ)
        (bad : (↥(data.P ∪ data.Q) → Fin B) → Prop),
      (data.residueLaw B hB).probability bad ≤
        Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) →
      ∀ A : ℝ, 0 ≤ A → A ≤ Real.exp (C * Real.log L) →
      A * (data.residueLaw B hB).average (fun x =>
        primeRowMajorant (centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L))
          data.Q (data.residueOrigin x + site) * if bad x then 1 else 0) ≤
            Real.exp (-L ^ (9 / 10 : ℝ)) := by
  filter_upwards [hP.eventually_actual_row_second_moment E W hW,
    eventually_rare_row_decay C hC, eventually_ge_atTop (1 : ℝ)] with L hm hd hL
  intro h M B data hp hq hB site bad hbad A hA hAcap
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L)
  let F := fun x : ↥(data.P ∪ data.Q) → Fin B =>
    primeRowMajorant P data.Q (data.residueOrigin x + site)
  have hF : ∀ x, 0 ≤ F x := fun x => primeRowMajorant_nonneg P data.Q _
  have hs := (data.residueLaw B hB).square_event_average_le F bad
  have hL0 : 0 ≤ L := by linarith
  have hmoment : (data.residueLaw B hB).average (fun x => (F x) ^ 2) ≤ L ^ (25 : ℕ) :=
    hm h M B data hp hq hB site
  have hsq := hs.trans (mul_le_mul hmoment hbad
    ((data.residueLaw B hB).probability_nonneg bad) (by positivity))
  exact hd A _ hA ((data.residueLaw B hB).average_nonneg (fun x =>
    mul_nonneg (hF x) (by split_ifs <;> norm_num))) hAcap hsq

end TwoPointCorrelations
end MBoundsActualRareRow

section MBoundsRareRowSum
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma positive_rare_row_bound {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (Q D : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (hD : D ⊆ primeTupleDivisors P)
    (padding : ℕ → Finset ℕ) (hpadding : ∀ d ∈ D, padding d ⊆ retainedPrimeDivisors Q)
    (n : ℤ) (bad : Prop) :
    (∑ d ∈ D, ∑ q ∈ padding d,
      actualPaddingCoefficient q * positivePrimeWeight d.primeFactors n *
        if (q : ℤ) ∣ n ∧ bad then 1 else 0) ≤
      primeRowMajorant P Q n * if bad then 1 else 0 := by
  by_cases hb : bad
  · simp only [hb, and_true, ite_true, mul_one]
    exact positive_tuple_padding_row_bound P hprime hdisjoint Q D hQ hD padding hpadding n
  · simp only [hb, and_false, ite_false, mul_zero, sum_const_zero, le_refl]

theorem ModFiveThetaInput.eventually_actual_rare_row_sum (hP : ModFiveThetaInput)
    (E : Finset ℕ) (W C : ℝ) (hW : 10 ≤ W) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (h M B : ℕ)
      (data : ProhibitedPrimeFamily h (primeSupplyCount W L) M),
      data.P = centeredPrimePool E (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L) →
      data.Q = paddingPrimeSupply E L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (site : ℤ) (bins : Finset ℤ),
      (bins.card : ℝ) ≤ Real.exp (C * Real.log L) →
      ∀ (bad : ℤ → (↥(data.P ∪ data.Q) → Fin B) → Prop),
      (∀ j ∈ bins, (data.residueLaw B hB).probability (bad j) ≤
        Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ))) →
      (∑ j ∈ bins, (data.residueLaw B hB).average (fun x =>
        primeRowMajorant (centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L))
          data.Q (data.residueOrigin x + site) * if bad j x then 1 else 0)) ≤
        Real.exp (-L ^ (9 / 10 : ℝ)) := by
  filter_upwards [hP.eventually_actual_rare_row E W C hW hC] with L hb
  intro h M B data hp hq hB site bins hbins bad hbad
  by_cases hempty : bins = ∅
  · subst bins
    simp only [sum_empty]
    exact (Real.exp_pos _).le
  have hcard : 0 < (bins.card : ℝ) := by
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hempty)
  have hs : (bins.card : ℝ) *
      (∑ j ∈ bins, (data.residueLaw B hB).average (fun x =>
        primeRowMajorant (centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L))
          data.Q (data.residueOrigin x + site) * if bad j x then 1 else 0)) ≤
      (bins.card : ℝ) * Real.exp (-L ^ (9 / 10 : ℝ)) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _j ∈ bins, Real.exp (-L ^ (9 / 10 : ℝ)) := by
        apply sum_le_sum
        intro j hj
        exact hb h M B data hp hq hB site (bad j) (hbad j hj) bins.card hcard.le hbins
      _ = _ := by simp only [sum_const, nsmul_eq_mul]
  exact le_of_mul_le_mul_left hs hcard

end TwoPointCorrelations
end MBoundsRareRowSum

section MBoundsResidueMatrixMoment
namespace TwoPointCorrelations

open Finset
open scoped Classical

variable {D V : Type*} [DecidableEq D] [Fintype V]

theorem physicalClosedPair_average_abs_le {h J M B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (embed : V → D × ℤ) (Q : Finset ℕ) (tuple : D → ℕ)
    (gate : D → ℤ → ℤ → Prop) (weight : SignedStep → ℤ → ℝ)
    (hflip : ∀ t n, weight t.flip (n + t.displacement h) = weight t n)
    {k : ℕ} (x : D × ℤ) (a b : Fin k → D × (Q × Bool))
    (hend : shiftWordEnd (integerShiftNext Q tuple h) x a =
      shiftWordEnd (integerShiftNext Q tuple h) x b)
    (hperiod : ∀ t ∈ integerClosedWordCode Q tuple (a, b), ∀ n m : ℤ,
      (∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = (m : ZMod p.val)) →
        weight t n = weight t m) :
    |(data.residueLaw B hB).average (fun r =>
      shiftWordWeight embed (integerShiftNext Q tuple h)
        (physicalShiftWeight Q tuple h gate
          (fun t n => weight t (n + data.residueOrigin r))) x a *
      shiftWordWeight embed (integerShiftNext Q tuple h)
        (physicalShiftWeight Q tuple h gate
          (fun t n => weight t (n + data.residueOrigin r))) x b)| ≤
      |(data.residueLaw B hB).average (fun r =>
        scalarWalkProduct h weight (data.residueOrigin r) (integerClosedWordCode Q tuple (a, b)))| := by
  have htrans := data.residue_average_translate hB
    (fun n => scalarWalkProduct h weight n (integerClosedWordCode Q tuple (a, b)))
    (fun n m hnm => scalarWalkProduct_residue_congr (data.P ∪ data.Q) h weight _
      (fun t ht z z' hz => hperiod t ht z z' (fun p => hz p.val p.property)) n m
      (fun p hp => hnm ⟨p, hp⟩)) x.2
  have hpair : (data.residueLaw B hB).average (fun r =>
      shiftWordWeight embed (integerShiftNext Q tuple h)
        (physicalShiftWeight Q tuple h gate
          (fun t n => weight t (n + data.residueOrigin r))) x a *
      shiftWordWeight embed (integerShiftNext Q tuple h)
        (physicalShiftWeight Q tuple h gate
          (fun t n => weight t (n + data.residueOrigin r))) x b) =
      (integerPathMask embed Q tuple h gate x a * integerPathMask embed Q tuple h gate x b) *
        (data.residueLaw B hB).average (fun r =>
          scalarWalkProduct h weight (data.residueOrigin r) (integerClosedWordCode Q tuple (a, b))) := by
    calc
      _ = (data.residueLaw B hB).average (fun r =>
          (integerPathMask embed Q tuple h gate x a * integerPathMask embed Q tuple h gate x b) *
            scalarWalkProduct h weight (data.residueOrigin r + x.2)
              (integerClosedWordCode Q tuple (a, b))) := by
        apply congrArg (data.residueLaw B hB).average
        funext r
        rw [physicalShiftWord_closed_pair embed Q tuple h gate weight hflip _ x a b hend, add_comm x.2]
      _ = _ := by
        rw [← htrans]
        simp only [FiniteLaw.average, mul_sum]
        apply sum_congr rfl
        intro r _
        ring
  rw [hpair]
  rcases integerPathMask_zero_or_one embed Q tuple h gate x a with ha | ha <;>
    rcases integerPathMask_zero_or_one embed Q tuple h gate x b with hb | hb <;>
    simp [ha, hb]

variable [Fintype D] [DecidableEq V]

theorem physicalResidueMatrix_moment_le {h J M B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (embed : V → D × ℤ) (hinj : Function.Injective embed)
    (Q : Finset ℕ) (tuple : D → ℕ) (gate : D → ℤ → ℤ → Prop)
    (weight : SignedStep → ℤ → ℝ)
    (hflip : ∀ t n, weight t.flip (n + t.displacement h) = weight t n) (k : ℕ)
    (hperiod : ∀ (a b : Fin k → D × (Q × Bool)),
      ∀ t ∈ integerClosedWordCode Q tuple (a, b), ∀ n m : ℤ,
        (∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = (m : ZMod p.val)) →
          weight t n = weight t m) :
    (data.residueLaw B hB).average (fun r =>
      matrixFrobeniusSq (shiftMatrix embed (integerShiftNext Q tuple h)
        (physicalShiftWeight Q tuple h gate (fun t n => weight t (n + data.residueOrigin r))) ^ k)) ≤
      ∑ i : V, ∑ a : Fin k → D × (Q × Bool), ∑ b : Fin k → D × (Q × Bool),
        if shiftWordEnd (integerShiftNext Q tuple h) (embed i) a =
          shiftWordEnd (integerShiftNext Q tuple h) (embed i) b ∧
            integerPathMask embed Q tuple h gate (embed i) a ≠ 0 ∧
            integerPathMask embed Q tuple h gate (embed i) b ≠ 0 then
          |(data.residueLaw B hB).average (fun r => scalarWalkProduct h weight
            (data.residueOrigin r) (integerClosedWordCode Q tuple (a, b)))| else 0 := by
  rw [average_shiftMatrix_moment embed hinj]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro b _
  by_cases hend : shiftWordEnd (integerShiftNext Q tuple h) (embed i) a =
      shiftWordEnd (integerShiftNext Q tuple h) (embed i) b
  · by_cases ha : integerPathMask embed Q tuple h gate (embed i) a = 0
    · simp only [shiftClosedWeight, hend, ite_true, physicalShiftWord_product, ha,
        zero_mul, ne_eq, not_true_eq_false, false_and, and_false, ite_false,
        FiniteLaw.average_const, le_refl]
    · by_cases hb : integerPathMask embed Q tuple h gate (embed i) b = 0
      · simp only [shiftClosedWeight, hend, ite_true, physicalShiftWord_product, hb,
          zero_mul, mul_zero, ne_eq, not_true_eq_false, and_false, ite_false,
          FiniteLaw.average_const, le_refl]
      · simp only [shiftClosedWeight, hend, ha, hb, ne_eq, not_false_eq_true,
          and_self, ite_true]
        exact (le_abs_self _).trans
          (physicalClosedPair_average_abs_le data hB embed Q tuple gate weight hflip
            (embed i) a b hend (hperiod a b))
  · simp [shiftClosedWeight, hend]

end TwoPointCorrelations
end MBoundsResidueMatrixMoment

section MBoundsPrimeMatrixResidues
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem primeClosedPair_residue_congr {h J M B k : ℕ} {P : Fin J → Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (hP : ∀ j, P j ⊆ data.P) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (s : ℕ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop)
    (hsq : ∀ q ∈ Q, Squarefree q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ data.Q)
    (hg : ∀ n m : ℤ, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) → g n = g m)
    (hextra : ∀ d n m, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) →
      (extra d n ↔ extra d m))
    (a b : Fin k → ((j : Fin J) → P j) × (Q × Bool))
    (t : SignedStep)
    (ht : t ∈ integerClosedWordCode Q (fun d => ∏ j, (d j).val) (a, b))
    (n m : ℤ) (hnm : ∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = (m : ZMod p.val)) :
    maskedSignedIntegerWeight Q u eligible g (fun d => centeredTuple d.primeFactors)
      L K extra h (fun z => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) z) t n =
    maskedSignedIntegerWeight Q u eligible g (fun d => centeredTuple d.primeFactors)
      L K extra h (fun z => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) z) t m := by
  rw [← closedTraceEncoding_word Q (a, b)] at ht
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
  apply maskedSignedIntegerWeight_residue_congr data hB s Q u eligible g L K extra
    hsq hpool hg hextra _ _ n m hnm
  rw [columnTuple_primeFactors _ i hprime hdisjoint]
  intro p hp
  obtain ⟨j, _, rfl⟩ := mem_image.mp hp
  exact hP j ((closedTraceEncoding Q (a, b)).2.1 j i).property

lemma maskedSignedIntegerWeight_pairs (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ) (center : ℕ → ℤ → ℝ)
    (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ) (keep : ℤ → Prop)
    (pairs : Finset (ℕ × ℕ)) (hallowed : ∀ d q, eligible d q → (d, q) ∈ pairs)
    (t : SignedStep) (n : ℤ)
    (hw : maskedSignedIntegerWeight Q u eligible g center L K extra h keep t n ≠ 0) :
    (t.tuple, t.padding) ∈ pairs := by
  have hs := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hw).1).2
  exact hallowed _ _ (signedIntegerWeight_nonzero Q u (eligible t.tuple) g
    (center t.tuple) L K (extra t.tuple) h t n hs).2.1

lemma scalarWalkProduct_pairs (h : ℕ) (weight : SignedStep → ℤ → ℝ)
    (pairs : Finset (ℕ × ℕ))
    (hsupport : ∀ t n, weight t n ≠ 0 → (t.tuple, t.padding) ∈ pairs)
    (w : List SignedStep) (n : ℤ) (hw : scalarWalkProduct h weight n w ≠ 0) :
    ∀ t ∈ w, (t.tuple, t.padding) ∈ pairs := by
  induction w generalizing n with
  | nil => simp
  | cons t w ih =>
      have hp := mul_ne_zero_iff.mp hw
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hsupport _ _ hp.1
      · exact ih _ hp.2 a ha

end TwoPointCorrelations
end MBoundsPrimeMatrixResidues

section MBoundsActualClosedPairCatalog
namespace TwoPointCorrelations

open Finset
open scoped Classical

variable {D V : Type*} [DecidableEq D] [Fintype D] [Fintype V]

def closedPairNumericalTest (embed : V → D × ℤ) (Q : Finset ℕ) (tuple : D → ℕ)
    (h : ℕ) (gate : D → ℤ → ℤ → Prop) {k : ℕ} (x : D × ℤ)
    (p : (Fin k → D × (Q × Bool)) × (Fin k → D × (Q × Bool))) : Prop :=
  shiftWordEnd (integerShiftNext Q tuple h) x p.1 =
      shiftWordEnd (integerShiftNext Q tuple h) x p.2 ∧
    integerPathMask embed Q tuple h gate x p.1 ≠ 0 ∧
    integerPathMask embed Q tuple h gate x p.2 ≠ 0

noncomputable def actualClosedPairCatalog (embed : V → D × ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (h : ℕ) (gate : D → ℤ → ℤ → Prop) (pairs : Finset (ℕ × ℕ))
    (k : ℕ) (x : D × ℤ) :
    Finset ((Fin k → D × (Q × Bool)) × (Fin k → D × (Q × Bool))) :=
  univ.filter (fun p => closedPairNumericalTest embed Q tuple h gate x p ∧
    ∀ t ∈ integerClosedWordCode Q tuple p, (t.tuple, t.padding) ∈ pairs)

omit [DecidableEq D] [Fintype V] in
theorem actualClosedPairCatalog_sum {h J M B k : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (embed : V → D × ℤ) (Q : Finset ℕ) (tuple : D → ℕ)
    (gate : D → ℤ → ℤ → Prop) (weight : SignedStep → ℤ → ℝ)
    (hsupport : ∀ t n, weight t n ≠ 0 → (t.tuple, t.padding) ∈ data.pairs)
    (x : D × ℤ) :
    (∑ a : Fin k → D × (Q × Bool), ∑ b : Fin k → D × (Q × Bool),
      if closedPairNumericalTest embed Q tuple h gate x (a, b) then
        |(data.residueLaw B hB).average (fun r => scalarWalkProduct h weight
          (data.residueOrigin r) (integerClosedWordCode Q tuple (a, b)))| else 0) =
      ∑ p ∈ actualClosedPairCatalog embed Q tuple h gate data.pairs k x,
        |(data.residueLaw B hB).average (fun r => scalarWalkProduct h weight
          (data.residueOrigin r) (integerClosedWordCode Q tuple p))| := by
  simp only [actualClosedPairCatalog, sum_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases hv : closedPairNumericalTest embed Q tuple h gate x (a, b)
  · by_cases hp : ∀ t ∈ integerClosedWordCode Q tuple (a, b), (t.tuple, t.padding) ∈ data.pairs
    · rw [ite_eq_left hv, ite_eq_left ⟨hv, hp⟩]
    · have hz (r : ↥(data.P ∪ data.Q) → Fin B) :
          scalarWalkProduct h weight (data.residueOrigin r) (integerClosedWordCode Q tuple (a, b)) = 0 := by
        by_contra hne
        exact hp (scalarWalkProduct_pairs h weight data.pairs hsupport _ _ hne)
      simp only [hv, hp, and_false, ite_true, ite_false, hz, FiniteLaw.average_const, abs_zero]
  · simp only [hv, false_and, ite_false]

omit [DecidableEq D] [Fintype V] in
theorem actualClosedPairCatalog_closed {h k : ℕ}
    (embed : V → D × ℤ) (Q : Finset ℕ) (tuple : D → ℕ)
    (gate : D → ℤ → ℤ → Prop) (pairs : Finset (ℕ × ℕ)) (x : D × ℤ)
    (p : (Fin k → D × (Q × Bool)) × (Fin k → D × (Q × Bool)))
    (hp : p ∈ actualClosedPairCatalog embed Q tuple h gate pairs k x) :
    wordDisplacement h (integerClosedWordCode Q tuple p) = 0 := by
  exact integer_closed_word_displacement Q tuple h x p.1 p.2 (mem_filter.mp hp).2.1.1

theorem actualClosedPairCatalog_chains {h k : ℕ}
    (embed : V → D × ℤ) (Q : Finset ℕ) (tuple : D → ℕ) (hinj : Function.Injective tuple)
    (gate : D → ℤ → ℤ → Prop) (pairs : Finset (ℕ × ℕ)) (x : D × ℤ)
    (p : (Fin k → D × (Q × Bool)) × (Fin k → D × (Q × Bool)))
    (hp : p ∈ actualClosedPairCatalog embed Q tuple h gate pairs k x) :
    ((integerClosedWordCode Q tuple p).take k).IsChain (fun a b => a.tuple ≠ b.tuple) ∧
      ((integerClosedWordCode Q tuple p).drop k).IsChain (fun a b => a.tuple ≠ b.tuple) := by
  have ht := (mem_filter.mp hp).2.1
  have ha := integerPathMask_tuple_chain embed Q tuple hinj h gate x p.1 ht.2.1
  have hb := integerPathMask_tuple_chain embed Q tuple hinj h gate x p.2 ht.2.2
  have hlen : (integerStepWord Q tuple p.1).length = k := by
    simp only [integerStepWord, List.length_map, List.length_ofFn]
  have htake : (integerStepWord Q tuple p.1).take k = integerStepWord Q tuple p.1 := by
    simpa only [hlen] using (List.take_length (l := integerStepWord Q tuple p.1))
  have hdrop : (integerStepWord Q tuple p.1).drop k = [] := by
    simpa only [hlen] using (List.drop_length (l := integerStepWord Q tuple p.1))
  simp only [integerClosedWordCode, List.take_append, List.drop_append, hlen, Nat.sub_self,
    List.take_zero, List.drop_zero, List.append_nil, List.nil_append, htake, hdrop]
  exact ⟨ha, reverseWord_chain hb⟩

end TwoPointCorrelations
end MBoundsActualClosedPairCatalog

section MBoundsStateCostComparison
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem BravermanDepth22Input.eventually_state_cost_comparison
    (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (S : Finset ℕ), S ⊆ data.P ∪ data.Q → (S.card : ℝ) ≤ L ^ 2 →
      ∀ (q : ℕ), q ∈ retainedPrimeDivisors data.Q →
      (q.primeFactors.card : ℝ) ≤ 100 * Real.log L →
      ∀ (D : ℕ), (D : ℝ) ≤ 400 * Real.log L →
      ∀ (E : Finset (Fin (Fintype.card data.Q)) → Prop) (site : ℤ) (a N : ℕ),
      Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun n : ℤ => actualPaddingCoefficient q * positivePrimeWeight S (n + site) *
        if (q : ℤ) ∣ n + site ∧ actualPaddingDegree data.Q (n + site) ≤ D ∧
          E (paddingActiveState data.Q (Fintype.equivFin data.Q).symm (n + site))
          then 1 else 0
      |uniformAverage (fun x : Fin N => F (a + x.val)) -
        (data.residueLaw B hB).average (fun x => F (data.residueOrigin x))| ≤
          Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.eventually_positive_prime_cost_comparison
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (4800 : ℝ)] with L hb hL
  intro h J M B data hB hpool hBL S hS hSL q hq hqdegree D hD E site a N hN
  let U := data.P ∪ data.Q
  let hQU : data.Q ⊆ U := subset_union_right
  let literal : Fin (Fintype.card U) → U × ℤ :=
    fun i => ((Fintype.equivFin U).symm i, site)
  let index := primeSubsetIndex U S hS
  let qindex := primeSubsetIndex U data.Q hQU
  let dindex := primeSubsetIndex U q.primeFactors
    ((retainedPrimeDivisor_factors data.Q data.primeQ hq).trans hQU)
  let c := stateDivisorCircuit qindex dindex D E
  let bad := fun n : ℤ => (q : ℤ) ∣ n + site ∧ actualPaddingDegree data.Q (n + site) ≤ D ∧
    E (paddingActiveState data.Q (Fintype.equivFin data.Q).symm (n + site))
  have hindex (i : Fin (Fintype.card S)) :
      (literal (index i)).1.val = ((Fintype.equivFin S).symm i).val ∧
        (literal (index i)).2 = site :=
    ⟨primeSubsetIndex_value U S hS i, rfl⟩
  have hQcard : (Fintype.card data.Q : ℝ) ≤ Real.exp L := by
    have hbound : data.Q.card ≤ B := (card_le_card hQU).trans
      (primePool_card_bound U (fun p hp => data.prime ⟨p, hp⟩) B hB)
    have hbound' : (data.Q.card : ℝ) ≤ B := by exact_mod_cast hbound
    simpa only [Fintype.card_coe] using hbound'.trans hBL
  have hqcard : (Fintype.card q.primeFactors : ℝ) ≤ 100 * Real.log L := by
    simpa only [Fintype.card_coe] using hqdegree
  have hsize : (c.size : ℝ) ≤ Real.exp (L ^ 3) :=
    stateDivisorCircuit_size_exp qindex dindex D E L hL hQcard hqcard hD
  have hc : c.depth ≤ 19 := (stateDivisorCircuit_depth qindex dindex D E).trans (by norm_num)
  have hbad (n : ℤ) : c.eval
      (fun i => decide (((literal i).1.val : ℤ) ∣ n + (literal i).2)) = true ↔ bad n :=
    stateDivisorCircuit_integer U data.Q hQU data.primeQ q hq D E (n + site)
  have hh := hb h J M B data hB hpool hBL S hS hSL q.primeFactors.card
    (Fintype.card U) hqdegree literal index site hindex c hc hsize bad hbad a N hN
  simpa [actualPaddingCoefficient, bad] using hh

theorem BravermanDepth22Input.eventually_density_cost_comparison
    (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (S : Finset ℕ), S ⊆ data.P ∪ data.Q → (S.card : ℝ) ≤ L ^ 2 →
      ∀ (q : ℕ), q ∈ retainedPrimeDivisors data.Q →
      (q.primeFactors.card : ℝ) ≤ 100 * Real.log L →
      ∀ (D : Finset ℕ), D ⊆ retainedPrimeDivisors data.Q →
      ∀ (eligible : ℕ → Prop) (K : ℝ) (site : ℤ) (a N : ℕ),
      Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun n : ℤ => actualPaddingCoefficient q * positivePrimeWeight S (n + site) *
        if (q : ℤ) ∣ n + site ∧ actualPaddingDegreeCut data.Q L (n + site) ∧
          K / L < paddingDensity D actualPaddingCoefficient eligible
            (actualPaddingVertex data.Q) (n + site) then 1 else 0
      |uniformAverage (fun x : Fin N => F (a + x.val)) -
        (data.residueLaw B hB).average (fun x => F (data.residueOrigin x))| ≤
          Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.eventually_state_cost_comparison
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with L hb hL
  intro h J M B data hB hpool hBL S hS hSL q hq hqdegree D hD eligible K site a N hN
  have hlog : 0 ≤ 400 * Real.log L :=
    mul_nonneg (by norm_num) (Real.log_nonneg hL)
  let E := fun T : Finset (Fin (Fintype.card data.Q)) =>
    K / L < paddingStateDensity data.Q D (Fintype.equivFin data.Q).symm eligible T
  have hh := hb h J M B data hB hpool hBL S hS hSL q hq hqdegree
    ⌊400 * Real.log L⌋₊ (Nat.floor_le hlog) E site a N hN
  have he (n : ℤ) : (actualPaddingDegree data.Q n ≤ ⌊400 * Real.log L⌋₊ ∧
      E (paddingActiveState data.Q (Fintype.equivFin data.Q).symm n)) ↔
      (actualPaddingDegreeCut data.Q L n ∧
        K / L < paddingDensity D actualPaddingCoefficient eligible (actualPaddingVertex data.Q) n) := by
    rw [Nat.le_floor_iff hlog, paddingDensity_eq_state data.Q D data.primeQ hD
      (Fintype.equivFin data.Q).symm eligible n]
    rfl
  simpa only [he] using hh

end TwoPointCorrelations
end MBoundsStateCostComparison

end DyadicChowlaOai007

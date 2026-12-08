import Conjectures.Erdos.P408.Unit10
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit13
import Conjectures.Erdos.P408.Unit15
import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit28
import Conjectures.Erdos.P408.Unit29
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit31
import Conjectures.Erdos.P408.Unit33
import Conjectures.Erdos.P408.Unit34
import Conjectures.Erdos.P408.Unit35
import Conjectures.Erdos.P408.Unit36
import Conjectures.Erdos.P408.Unit37
import Conjectures.Erdos.P408.Unit38
import Conjectures.Erdos.P408.Unit39
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit40
import Conjectures.Erdos.P408.Unit41
import Conjectures.Erdos.P408.Unit43
import Conjectures.Erdos.P408.Unit44
import Conjectures.Erdos.P408.Unit45
import Conjectures.Erdos.P408.Unit48
import Conjectures.Erdos.P408.Unit49
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit50
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Star
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Squarefree
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

section
noncomputable section
open Filter
namespace Erdos821.P5Core
theorem moment_numerical_bound (L Y P a b A C: ℝ)
    (hL : Real.exp 1 ≤ L) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hA : 0 < A) (hC : 0 < C) (hY : 0 < Y)
    (hYlo : L / 2 ≤ Real.log Y) (hYhi : Real.log Y ≤ 2 * L)
    (hP : 0 < P) (hPlo : Real.exp (L ^ a) / 2 ≤ P)
    (hPhi : P ≤ Real.exp (L ^ b)) (hsub : L ^ b + Real.log 2 ≤ L / 2) :
    let m := ⌊Real.log Y / Real.log (2 * P)⌋₊
    C * Y * (1 + Real.log (2 * Y)) ^ 3 *
      Nat.factorial m * (3 / P) ^ m / (L ^ (-A)) ^ (2 * m) ≤
      Real.exp ((|Real.log C| + 30 + 4 * A) *
        (L ^ b + L ^ (1 - a) * Real.log L)) := by
  dsimp only
  let m := ⌊Real.log Y / Real.log (2 * P)⌋₊
  let B := 1 + Real.log (2 * Y)
  let R := C * Y * B ^ 3 * Nat.factorial m * (3 / P) ^ m / (L ^ (-A)) ^ (2 * m)
  have hL1 : 1 ≤ L := by
    have h : (1 : ℝ) ≤ Real.exp 1 := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 by norm_num)
    exact h.trans hL
  have hLpos : 0 < L := by linarith
  have hlogL : 1 ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hL
  have hlogLpos : 0 ≤ Real.log L := by linarith
  obtain ⟨hm1, _, hmlength, hresid, hlogm⟩ :=
    moment_power_choice L Y P a b hL1 ha hab hb hY hYlo hYhi hP hPlo hPhi hsub
  change 1 ≤ m at hm1
  change (m : ℝ) ≤ 2 * L ^ (1 - a) at hmlength
  change Real.log Y - m * Real.log P ≤ Real.log 2 + L ^ b + m * Real.log 2 at hresid
  change Real.log (m : ℝ) ≤ Real.log 2 + Real.log L at hlogm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm1)
  have hfactpos : (0 : ℝ) < Nat.factorial m := by exact_mod_cast Nat.factorial_pos m
  have hlogYpos : 0 < Real.log Y := by linarith
  have hlog2nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hlog3le : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  have hBpos : 0 < B := by
    dsimp [B]
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hY.ne']
    linarith
  have hBup : B ≤ 4 * L := by
    dsimp [B]
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hY.ne']
    linarith
  have hlogB : Real.log B ≤ 4 * Real.log L := by
    have h := Real.log_le_log hBpos hBup
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hLpos.ne'] at h
    have hlog4 : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
    linarith
  have hfact : Real.log (Nat.factorial m : ℝ) ≤ (m : ℝ) * (Real.log 2 + Real.log L) := by
    have hfac : (Nat.factorial m : ℝ) ≤ (m : ℝ) ^ m := by
      exact_mod_cast Nat.factorial_le_pow m
    have h := Real.log_le_log hfactpos hfac
    rw [Real.log_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left hlogm hmpos.le)
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hlogR : Real.log R = Real.log C + Real.log Y + 3 * Real.log B +
      Real.log (Nat.factorial m : ℝ) + m * (Real.log 3 - Real.log P) +
      2 * A * m * Real.log L := by
    dsimp [R]
    rw [Real.log_div (by positivity) (by positivity)]
    repeat rw [Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
    rw [Real.log_div (by norm_num : (3 : ℝ) ≠ 0) hP.ne', Real.log_rpow hLpos]
    push_cast
    ring
  have hsmall : Real.log 3 + 2 * Real.log 2 ≤ 4 * Real.log L := by linarith
  have hsmallm := mul_le_mul_of_nonneg_left hsmall hmpos.le
  have hpre : Real.log R ≤ |Real.log C| + 1 + L ^ b + 12 * Real.log L +
      (5 + 2 * A) * m * Real.log L := by
    rw [hlogR]
    have hCabs := le_abs_self (Real.log C)
    nlinarith only [hresid, hfact, hlogB, hCabs, hsmallm, hlog2le]
  have hunit : 1 ≤ L ^ (1 - a) := Real.one_le_rpow hL1 (by linarith)
  have hunitb : 1 ≤ L ^ b := Real.one_le_rpow hL1 (by linarith)
  have hunitlog := mul_le_mul_of_nonneg_right hunit hlogLpos
  have hmlog := mul_le_mul_of_nonneg_right hmlength hlogLpos
  have hlarge : (5 + 2 * A) * (m : ℝ) * Real.log L ≤
      (10 + 4 * A) * L ^ (1 - a) * Real.log L := by
    have h := mul_le_mul_of_nonneg_left hmlog (show 0 ≤ 5 + 2 * A by linarith)
    convert h using 1 <;> ring
  have hconstant : |Real.log C| + 1 ≤ (|Real.log C| + 1) * L ^ b := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hunitb
      (show 0 ≤ |Real.log C| + 1 by positivity)
  have hfinal : Real.log R ≤ (|Real.log C| + 30 + 4 * A) *
      (L ^ b + L ^ (1 - a) * Real.log L) := by
    have hpowb : 0 ≤ L ^ b := Real.rpow_nonneg hLpos.le b
    have hpowlog : 0 ≤ L ^ (1 - a) * Real.log L := by positivity
    have hsecond : 12 * Real.log L + (5 + 2 * A) * (m : ℝ) * Real.log L ≤
        (22 + 4 * A) * (L ^ (1 - a) * Real.log L) := by
      nlinarith only [hunitlog, hlarge]
    have hcomb : Real.log R ≤ (|Real.log C| + 2) * L ^ b +
        (22 + 4 * A) * (L ^ (1 - a) * Real.log L) := by
      nlinarith only [hpre, hsecond, hconstant]
    have hcoefb := mul_le_mul_of_nonneg_right
      (show |Real.log C| + 2 ≤ |Real.log C| + 30 + 4 * A by linarith) hpowb
    have hcoeflog := mul_le_mul_of_nonneg_right
      (show 22 + 4 * A ≤ |Real.log C| + 30 + 4 * A by linarith [abs_nonneg (Real.log C)])
      hpowlog
    nlinarith only [hcomb, hcoefb, hcoeflog]
  have h := Real.exp_le_exp.mpr hfinal
  rw [Real.exp_log hRpos] at h
  exact h
end Erdos821.P5Core
end
end

section
noncomputable section
open scoped BigOperators
open Filter
namespace Erdos821.P5Core
open Blueprint.Analytic
theorem eventual_moment_scales (a b: ℝ) (ha: 0 < a) (hb: b < 1) :
    ∀ᶠ x : ℝ in atTop, 2 ≤ x ∧ Real.exp 1 ≤ L x ∧
      Real.log 2 ≤ L x ^ a ∧ L x ^ b + Real.log 2 ≤ L x / 2 := by
  have hL := Real.tendsto_log_atTop.eventually_ge_atTop (max 4 (Real.exp 1))
  have hLa := ((tendsto_rpow_atTop ha).comp Real.tendsto_log_atTop).eventually_ge_atTop
    (Real.log 2)
  have hgap := ((tendsto_rpow_atTop (show 0 < 1 - b by linarith)).comp
    Real.tendsto_log_atTop).eventually_ge_atTop 4
  filter_upwards [eventually_ge_atTop (2 : ℝ), hL, hLa, hgap] with x hx hL hLa hgap
  have hL4 : 4 ≤ L x := (le_max_left _ _).trans hL
  have hLexp : Real.exp 1 ≤ L x := (le_max_right _ _).trans hL
  have hLpos : 0 < L x := by linarith
  have hpowpos : 0 < L x ^ b := Real.rpow_pos_of_pos hLpos b
  have hratio : L x ^ (1 - b) = L x / L x ^ b := by
    rw [Real.rpow_sub hLpos, Real.rpow_one]
  change 4 ≤ L x ^ (1 - b) at hgap
  change Real.log 2 ≤ L x ^ a at hLa
  rw [hratio] at hgap
  have hpow : 4 * L x ^ b ≤ L x := (le_div_iff₀ hpowpos).mp hgap
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  exact ⟨hx, hLexp, hLa, by linarith⟩
end Erdos821.P5Core
namespace Erdos821.Blueprint.Analytic
open Erdos821.P5Core
theorem exceptional_times (a b A: ℝ) (ha: 0 < a) (hab: a < b) (hb: b < 1)
    (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in atTop, ∀ (Y P Tmax : ℝ)
      (s : Finset ℕ) (coeff : ℕ → ℂ),
      x ^ (1 / 2 : ℝ) ≤ Y → Y ≤ x ^ (2 : ℕ) → 0 ≤ Tmax → Tmax ≤ Y →
      Real.exp (L x ^ a) / 2 ≤ P → P ≤ Real.exp (L x ^ b) →
      (∀ p ∈ s, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P) →
      (∀ p ∈ s, ‖coeff p‖ ≤ 1) →
      (occupied s coeff (L x ^ (-A)) Tmax).Finite ∧
      ((occupied s coeff (L x ^ (-A)) Tmax).ncard : ℝ) ≤
        Real.exp (K * (L x ^ b + L x ^ (1 - a) * Real.log (L x))) := by
  classical
  obtain ⟨C, hC, hcount⟩ := occupied_count_bound Erdos821.Classical.blueprint_meanSquares
  refine ⟨|Real.log C| + 30 + 4 * A, by positivity, ?_⟩
  filter_upwards [eventual_moment_scales a b ha hb] with x hx
  intro Y P Tmax s coeff hYlo hYhi hT hTY hPlo hPhi hs hcoeff
  have hxpos : 0 < x := by linarith [hx.1]
  have hx1 : 1 ≤ x := by linarith [hx.1]
  have hYpos : 0 < Y := (Real.rpow_pos_of_pos hxpos (1 / 2 : ℝ)).trans_le hYlo
  have hY1 : 1 ≤ Y := (Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans hYlo
  have hYloglo : L x / 2 ≤ Real.log Y := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hxpos (1 / 2 : ℝ)) hYlo
    rw [Real.log_rpow hxpos] at h
    change Real.log x / 2 ≤ Real.log Y
    linarith
  have hYloghi : Real.log Y ≤ 2 * L x := by
    have h := Real.log_le_log hYpos hYhi
    rw [Real.log_pow] at h
    exact h
  have hP1 : 1 ≤ P := by
    have h := (Real.log_le_iff_le_exp (show (0 : ℝ) < 2 by norm_num)).mp hx.2.2.1
    linarith
  have hPpos : 0 < P := by linarith
  have hL1 : 1 ≤ L x := by
    have h : (1 : ℝ) ≤ Real.exp 1 := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 by norm_num)
    exact h.trans hx.2.1
  have hLpos : 0 < L x := by linarith
  let m := ⌊Real.log Y / Real.log (2 * P)⌋₊
  have hchoice := moment_power_choice (L x) Y P a b hL1 ha hab hb hYpos hYloglo hYloghi
    hPpos hPlo hPhi hx.2.2.2
  have hsup : ((s.sup id : ℕ) : ℝ) ≤ 2 * P := by
    have hsup' : s.sup id ≤ ⌊2 * P⌋₊ :=
      Finset.sup_le (fun p hp => Nat.le_floor (hs p hp).2.2)
    have hsup'' : ((s.sup id : ℕ) : ℝ) ≤ (⌊2 * P⌋₊ : ℝ) := by exact_mod_cast hsup'
    exact hsup''.trans (Nat.floor_le (by positivity))
  have hlength : (((s.sup id) ^ m : ℕ) : ℝ) ≤ Y := by
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hsup m).trans hchoice.2.1
  have hδ : 0 < L x ^ (-A) := Real.rpow_pos_of_pos hLpos (-A)
  refine ⟨occupied_finite _ _ _ _, ?_⟩
  exact (hcount s coeff m P (L x ^ (-A)) Tmax Y hP1 hδ hT hTY hY1 hlength hs hcoeff).trans
    (moment_numerical_bound (L x) Y P a b A C hx.2.1 ha hab hb hA hC hYpos
      hYloglo hYloghi hPpos hPlo hPhi hx.2.2.2)
end Erdos821.Blueprint.Analytic
end
end

section
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace Erdos821.P5Core
open Blueprint.Analytic
def MellinCutoffTask: Prop :=
  Blueprint.FourierSeparation →
  ∀ (C lo hi : ℝ) (bounds : ℕ → ℝ),
    0 < C → 0 < lo → lo < hi → (∀ j, 0 ≤ bounds j) →
    ∃ Cf K : ℝ, 0 < Cf ∧ 0 < K ∧
      ∀ A : ℝ, 0 < A → ∃ KA : ℝ, 0 < KA ∧
        ∀ᶠ x : ℝ in atTop, ∀ Ψ : ℝ → ℂ,
          CutoffBound x C lo hi Ψ bounds →
          ∃ a : (Fin 1 → ℝ) → ℂ,
            Integrable a ∧ (∫ ξ, ‖a ξ‖) ≤ L x ^ K ∧
            (∀ y : ℝ, 0 < y →
              Ψ y = ∫ ξ, a ξ * mellin y (2 * Real.pi * ξ 0)) ∧
            (∫ ξ in {ξ : Fin 1 → ℝ | L x ^ Cf < ‖ξ‖}, ‖a ξ‖) ≤
              KA * L x ^ (-A)
end Erdos821.P5Core
end
end

section
open MeasureTheory
open scoped BigOperators ContDiff
namespace Erdos821.P5Mellin
open Erdos821.Blueprint.Analytic
noncomputable section
def coordinateEval: (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
def expCompDerivativeConstant (hi: ℝ) (bounds: ℕ → ℝ) (n: ℕ): ℝ :=
  ∑ c : OrderedFinpartition n, bounds c.length * (max 1 hi) ^ n
def piExpCompDerivativeConstant (hi: ℝ) (bounds: ℕ → ℝ) (n: ℕ): ℝ :=
  expCompDerivativeConstant hi bounds n * ‖coordinateEval‖ ^ n
theorem expCompDerivativeConstant_nonneg (hi: ℝ) (bounds: ℕ → ℝ)
    (hbounds : ∀ j, 0 ≤ bounds j) (n : ℕ) :
    0 ≤ expCompDerivativeConstant hi bounds n := by
  apply Finset.sum_nonneg
  intro c hc
  exact mul_nonneg (hbounds c.length) (pow_nonneg (le_trans (by norm_num) (le_max_left 1 hi)) _)
theorem piExpCompDerivativeConstant_nonneg (hi: ℝ) (bounds: ℕ → ℝ)
    (hbounds : ∀ j, 0 ≤ bounds j) (n : ℕ) :
    0 ≤ piExpCompDerivativeConstant hi bounds n := by
  exact mul_nonneg (expCompDerivativeConstant_nonneg hi bounds hbounds n)
    (pow_nonneg (norm_nonneg coordinateEval) _)
theorem exp_comp_iteratedDeriv_bound (x C lo hi: ℝ) (bounds: ℕ → ℝ)
    (Ψ : ℝ → ℂ) (hC : 0 < C)
    (hbounds : ∀ j, 0 ≤ bounds j)
    (hcut : CutoffBound x C lo hi Ψ bounds) (hL : 1 ≤ L x) :
    ∀ n r, ‖iteratedDeriv n (fun u : ℝ => Ψ (Real.exp u)) r‖ ≤
      expCompDerivativeConstant hi bounds n * L x ^ (C * ((n : ℝ) + 1)) := by
  intro n r
  let H : ℝ := max 1 hi
  have hH1 : 1 ≤ H := le_max_left 1 hi
  have hHhi : hi ≤ H := le_max_right 1 hi
  have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one hL
  have hΨsmooth : ContDiff ℝ ∞ Ψ := hcut.1
  have hExpSmooth : ContDiff ℝ ∞ Real.exp := Real.contDiff_exp
  have hΨtsupport : tsupport Ψ ⊆ Set.Icc lo hi := by
    change closure (Function.support Ψ) ⊆ Set.Icc lo hi
    exact closure_minimal hcut.2.1 isClosed_Icc
  have hformula := iteratedDeriv_scomp_eq_sum_orderedFinpartition
    (g := Ψ) (f := Real.exp) (x := r) (i := n)
    (hΨsmooth.contDiffAt) (hExpSmooth.contDiffAt) (by simp : (n : ℕ∞ω) ≤ ∞)
  change ‖iteratedDeriv n (Ψ ∘ Real.exp) r‖ ≤ _
  rw [hformula]
  calc
    _ ≤ ∑ c : OrderedFinpartition n,
        bounds c.length * H ^ n * L x ^ (C * ((n : ℝ) + 1)) := by
      calc
        _ ≤ ∑ c : OrderedFinpartition n,
            ‖(∏ j : Fin c.length, iteratedDeriv (c.partSize j) Real.exp r) •
                iteratedDeriv c.length Ψ (Real.exp r)‖ := norm_sum_le _ _
        _ ≤ ∑ c : OrderedFinpartition n,
            bounds c.length * H ^ n * L x ^ (C * ((n : ℝ) + 1)) := by
          apply Finset.sum_le_sum
          intro c hc
          have hExpDeriv (k : ℕ) : iteratedDeriv k Real.exp r = Real.exp r := by
            simpa using congrFun (iteratedDeriv_exp_const_mul k 1) r
          have hTermBound :
              ‖(∏ j : Fin c.length, iteratedDeriv (c.partSize j) Real.exp r) •
                  iteratedDeriv c.length Ψ (Real.exp r)‖ ≤
                bounds c.length * H ^ n * L x ^ (C * ((n : ℝ) + 1)) := by
            by_cases hzero : iteratedDeriv c.length Ψ (Real.exp r) = 0
            · have hnonneg :
                  0 ≤ bounds c.length * H ^ n * L x ^ (C * ((n : ℝ) + 1)) :=
                mul_nonneg (mul_nonneg (hbounds c.length)
                  (pow_nonneg (le_trans (by norm_num) hH1) _))
                  (Real.rpow_nonneg hLpos.le _)
              simpa [hzero] using hnonneg
            · have hExpLeH : Real.exp r ≤ H := by
                by_contra hnot
                have hgt : H < Real.exp r := lt_of_not_ge hnot
                have hgtHi : hi < Real.exp r := lt_of_le_of_lt hHhi hgt
                have hfd : iteratedFDeriv ℝ c.length Ψ (Real.exp r) ≠ 0 := by
                  intro hfd
                  apply hzero
                  apply norm_eq_zero.mp
                  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, hfd]
                  simp
                have hts : Real.exp r ∈ tsupport Ψ :=
                  (support_iteratedFDeriv_subset c.length) (Function.mem_support.mpr hfd)
                have hinterval := hΨtsupport hts
                exact (not_le_of_gt hgtHi) hinterval.2
              have hFactor :
                  ‖∏ j : Fin c.length, iteratedDeriv (c.partSize j) Real.exp r‖ ≤ H ^ n := by
                rw [show (∏ j : Fin c.length, iteratedDeriv (c.partSize j) Real.exp r) =
                  Real.exp r ^ c.length by simp [hExpDeriv]]
                rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.exp_pos r).le _)]
                calc
                  Real.exp r ^ c.length ≤ H ^ c.length :=
                    pow_le_pow_left₀ (Real.exp_pos r).le hExpLeH _
                  _ ≤ H ^ n := by
                    apply pow_le_pow_right₀ hH1
                    exact OrderedFinpartition.length_le c
              have hLogPow :
                  L x ^ (C * ((c.length : ℝ) + 1)) ≤ L x ^ (C * ((n : ℝ) + 1)) := by
                apply Real.rpow_le_rpow_of_exponent_le hL
                have hlen : (c.length : ℝ) ≤ (n : ℝ) := by
                  exact_mod_cast OrderedFinpartition.length_le c
                nlinarith
              have hDerivativeNorm :
                  ‖iteratedDeriv c.length Ψ (Real.exp r)‖ ≤
                    bounds c.length * L x ^ (C * ((c.length : ℝ) + 1)) :=
                hcut.2.2 c.length (Real.exp r)
              calc
                _ = ‖∏ j : Fin c.length, iteratedDeriv (c.partSize j) Real.exp r‖ *
                      ‖iteratedDeriv c.length Ψ (Real.exp r)‖ := norm_smul _ _
                _ ≤ H ^ n * (bounds c.length * L x ^ (C * ((c.length : ℝ) + 1))) :=
                  mul_le_mul hFactor hDerivativeNorm (norm_nonneg _)
                    (pow_nonneg (le_trans (by norm_num) hH1) _)
                _ ≤ H ^ n * (bounds c.length * L x ^ (C * ((n : ℝ) + 1))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hLogPow (hbounds c.length))
                    (pow_nonneg (le_trans (by norm_num) hH1) _)
                _ = bounds c.length * H ^ n * L x ^ (C * ((n : ℝ) + 1)) := by ring
          exact hTermBound
    _ = expCompDerivativeConstant hi bounds n * L x ^ (C * ((n : ℝ) + 1)) := by
      simp only [expCompDerivativeConstant, H]
      rw [Finset.sum_mul]
theorem pi_exp_comp_iteratedFDeriv_bound (x C lo hi: ℝ) (bounds: ℕ → ℝ)
    (Ψ : ℝ → ℂ) (hC : 0 < C) (hbounds : ∀ j, 0 ≤ bounds j)
    (hcut : CutoffBound x C lo hi Ψ bounds) (hL : 1 ≤ L x) :
    ∀ j y, ‖iteratedFDeriv ℝ j
        ((Ψ ∘ Real.exp) ∘ coordinateEval) y‖ ≤
      piExpCompDerivativeConstant hi bounds j * L x ^ (C * ((j : ℝ) + 1)) := by
  intro j y
  have hscalar := exp_comp_iteratedDeriv_bound x C lo hi bounds Ψ hC hbounds hcut hL j
    (coordinateEval y)
  have hcomp := coordinateEval.iteratedFDeriv_comp_right
    (hcut.1.comp Real.contDiff_exp) y (i := j) (by simp)
  calc
    _ = ‖(iteratedFDeriv ℝ j (Ψ ∘ Real.exp) (coordinateEval y)).compContinuousLinearMap
          (fun _ : Fin j => coordinateEval)‖ := by rw [hcomp]
    _ ≤ ‖iteratedFDeriv ℝ j (Ψ ∘ Real.exp) (coordinateEval y)‖ *
          ∏ _ : Fin j, ‖coordinateEval‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedDeriv j (Ψ ∘ Real.exp) (coordinateEval y)‖ *
          ‖coordinateEval‖ ^ j := by simp [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    _ ≤ expCompDerivativeConstant hi bounds j * L x ^ (C * ((j : ℝ) + 1)) *
          ‖coordinateEval‖ ^ j :=
        mul_le_mul_of_nonneg_right hscalar (pow_nonneg (norm_nonneg _) _)
    _ = piExpCompDerivativeConstant hi bounds j * L x ^ (C * ((j : ℝ) + 1)) := by
        simp only [piExpCompDerivativeConstant]
        ring
end
end Erdos821.P5Mellin
end

section
namespace Erdos821.P5Mellin
open Erdos821.Blueprint.Analytic
theorem mellinCharacter_eq_fourier (ξ: Fin 1 → ℝ) (t: ℝ) :
    e (∑ i, ξ i * Real.log t) = mellin t (2 * Real.pi * ξ 0) := by
  rw [Erdos821.Blueprint.Analytic.e, Erdos821.Blueprint.Analytic.mellin]
  congr 1
  simp
  ring
end Erdos821.P5Mellin
end

section
open MeasureTheory Filter
open scoped BigOperators ContDiff
namespace Erdos821.P5Mellin
open Erdos821.Blueprint.Analytic
noncomputable section
theorem mellinCutoffTask_proof: Erdos821.P5Core.MellinCutoffTask := by
  intro hFourier C lo hi bounds hC hlo hlohi hbounds
  let R : ℝ := |Real.log lo| + |Real.log hi| + 1
  have hR : 0 < R := by
    dsimp [R]
    positivity
  let bounds₁ : ℕ → ℝ := fun j => piExpCompDerivativeConstant hi bounds j
  have hbounds₁ : ∀ j, 0 ≤ bounds₁ j := by
    intro j
    exact piExpCompDerivativeConstant_nonneg hi bounds hbounds j
  obtain ⟨Cf, K, hCf, hK, hFourierA⟩ :=
    hFourier 1 C R hC hR bounds₁ hbounds₁
  have hCfpos : 0 < Cf := lt_trans hC hCf
  refine ⟨Cf, K, hCfpos, hK, ?_⟩
  intro A hA
  obtain ⟨KA, hKA, hEvent⟩ := hFourierA A hA
  refine ⟨KA, hKA, ?_⟩
  have hLlarge : ∀ᶠ x : ℝ in atTop, 1 ≤ L x := by
    apply Filter.eventually_atTop.2
    refine ⟨Real.exp 1, ?_⟩
    intro x hx
    change 1 ≤ Real.log x
    rw [← Real.log_exp (1 : ℝ)]
    exact Real.log_le_log (Real.exp_pos 1) hx
  filter_upwards [hEvent, hLlarge] with x hx hL
  intro Ψ hcut
  let F : (Fin 1 → ℝ) → ℂ := (Ψ ∘ Real.exp) ∘ coordinateEval
  have hFsmooth : ContDiff ℝ ∞ F := by
    dsimp [F]
    exact (hcut.1.comp Real.contDiff_exp).comp_continuousLinearMap
      (g := coordinateEval)
  have hFsupport : Function.support F ⊆ Metric.closedBall 0 R := by
    intro y hy
    have hFne : F y ≠ 0 := Function.mem_support.mp hy
    have hΨne : Ψ (Real.exp (y 0)) ≠ 0 := by
      simpa [F, coordinateEval] using hFne
    have hinterval := hcut.2.1 (Function.mem_support.mpr hΨne)
    have hloglo : Real.log lo ≤ y 0 := by
      calc
        Real.log lo ≤ Real.log (Real.exp (y 0)) := Real.log_le_log hlo hinterval.1
        _ = y 0 := Real.log_exp _
    have hloghi : y 0 ≤ Real.log hi := by
      calc
        y 0 = Real.log (Real.exp (y 0)) := (Real.log_exp _).symm
        _ ≤ Real.log hi := Real.log_le_log (Real.exp_pos _) hinterval.2
    have habs : |y 0| ≤ R := by
      apply abs_le.mpr
      constructor <;> dsimp [R] <;>
        nlinarith [neg_abs_le (Real.log lo), le_abs_self (Real.log hi),
          abs_nonneg (Real.log lo), abs_nonneg (Real.log hi)]
    have hyNorm : ‖y‖ ≤ R := by
      apply (pi_norm_le_iff_of_nonneg (x := y) (r := R) hR.le).2
      intro i
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst i
      change |y 0| ≤ R
      exact habs
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    exact hyNorm
  have hFderiv : ∀ j y,
      ‖iteratedFDeriv ℝ j F y‖ ≤ bounds₁ j * L x ^ (C * ((j : ℝ) + 1)) := by
    intro j y
    change ‖iteratedFDeriv ℝ j ((Ψ ∘ Real.exp) ∘ coordinateEval) y‖ ≤ _
    exact pi_exp_comp_iteratedFDeriv_bound x C lo hi bounds Ψ hC hbounds hcut hL j y
  obtain ⟨a, ha, hMass, hRepresentation, hTail⟩ :=
    hx  F hFsmooth hFsupport hFderiv
  refine ⟨a, ha, hMass, ?_, hTail⟩
  intro t ht
  let y : Fin 1 → ℝ := fun _ => Real.log t
  calc
    Ψ t = F y := by
      simp [F, y, coordinateEval, Real.exp_log ht]
    _ = ∫ ξ, a ξ * e (∑ i, ξ i * y i) := hRepresentation y
    _ = ∫ ξ, a ξ * mellin t (2 * Real.pi * ξ 0) := by
      apply integral_congr_ae
      filter_upwards with ξ
      rw [show e (∑ i, ξ i * y i) = mellin t (2 * Real.pi * ξ 0) by
        simpa [y] using mellinCharacter_eq_fourier ξ t]
end
end Erdos821.P5Mellin
end

section
noncomputable section
open scoped BigOperators ContDiff
open Filter
open scoped Classical
namespace Erdos821.Blueprint
open Analytic
structure BandData where
  geometry : Geometry
  groups : ℝ → PrimeGroups
  r₀ : ℕ
  c₁ : ℝ
  c₂ : ℝ
  s' : ℝ
  ratio : ℝ
  last : ℝ → ℕ
namespace BandData
variable (D: BandData)
def scale (x: ℝ) (j: ℕ): ℝ := D.s' * L x / D.ratio ^ j
def band (x: ℝ) (j: ℕ): Finset ℕ :=
  (Finset.Icc ⌈Real.exp (D.c₁ * D.scale x j)⌉₊
    ⌊Real.exp (D.c₂ * D.scale x j)⌋₊).filter Nat.Prime
def Valid: Prop :=
  1 ≤ D.r₀ ∧ 0 < D.c₁ ∧ D.c₁ < D.c₂ ∧ 0 < D.s' ∧
  1 < D.ratio ∧ D.c₂ * D.s' < 1 / 4 ∧
  ((D.r₀ : ℝ) - 1) * D.c₁ / D.ratio ≥ D.c₂ + 1 ∧
  Tendsto D.last atTop atTop ∧
  ∃ cmin cmax : ℝ, 0 < cmin ∧ 0 < cmax ∧ ∀ᶠ x : ℝ in atTop,
    Admissible D.geometry x (D.groups x) ∧
    cmin * T x ≤ D.scale x (D.last x) ∧ D.scale x (D.last x) ≤ cmax * T x ∧
    (∀ i ≤ D.last x, ∀ j ≤ D.last x, i ≠ j → Disjoint (D.band x i) (D.band x j)) ∧
    (∀ j ≤ D.last x, ∀ g, Disjoint (D.band x j) ((D.groups x).primes g))
abbrev Slot (x: ℝ) := Fin (D.last x + 1) × Fin D.r₀
def slotValues (x: ℝ) (jstar: ℕ) (s: D.Slot x): Finset ℕ :=
  let lo := Real.exp (D.c₁ * D.scale x s.1.val)
  let hi := Real.exp (D.c₂ * D.scale x s.1.val)
  if s.1.val = jstar ∧ s.2.val = 0 then
    (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (rough (W x))
  else D.band x s.1.val
abbrev SlotValue (x: ℝ) (jstar: ℕ) (s: D.Slot x) :=
  {v : ℕ // v ∈ D.slotValues x jstar s}
abbrev Lists (x: ℝ) (jstar: ℕ) := (s: D.Slot x) → D.SlotValue x jstar s
def listProduct {x: ℝ} {jstar: ℕ} (z: D.Lists x jstar): ℕ := ∏ s, (z s).val
def aQ (x: ℝ) (jstar v: ℕ): ℝ :=
  ((D.r₀.factorial : ℝ) ^ (D.last x + 1))⁻¹ *
    (Finset.univ.filter (fun z : D.Lists x jstar => D.listProduct z = v)).card
def weight (x: ℝ) (jstar u: ℕ): ℝ :=
  D.aQ x jstar (groupFreePart (D.groups x) u) *
    markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) u
def harmonicQ (x: ℝ) (jstar: ℕ): ℝ :=
  ((D.r₀.factorial : ℝ) ^ (D.last x + 1))⁻¹ *
    ∏ s : D.Slot x, ∑ v ∈ D.slotValues x jstar s, (v : ℝ)⁻¹
def harmonicP (x: ℝ): ℝ := ∑' r: ℕ,
  if 0 < r ∧ groupFreePart (D.groups x) r = 1 then
    markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) r / r
  else 0
end BandData
structure CandidateData where
  bands : BandData
  j₀ : ℕ
  prefixLen : ℕ
  micro : ℕ
  theta : ℝ
  psi : ℝ → ℝ
namespace CandidateData
variable (C: CandidateData)
def Geometry (δ: ℝ): Prop :=
  C.bands.Valid ∧ C.bands.c₁ = 1 ∧ C.bands.c₂ = 6 / 5 ∧ C.bands.ratio = 2 ∧
  C.bands.s' = 1 / ((C.bands.r₀ : ℝ) * (C.bands.c₁ + C.bands.c₂)) ∧
  C.bands.c₂ * C.bands.s' < δ ∧
  (∀ᶠ x : ℝ in atTop,
    20 * T x ≤ C.bands.c₁ * C.bands.scale x (C.bands.last x) ∧
    C.bands.c₁ * C.bands.scale x (C.bands.last x + 1) < 20 * T x) ∧
  C.prefixLen < C.j₀ ∧
  2 * C.bands.r₀ * C.bands.c₂ * C.bands.s' / 2 ^ (C.prefixLen + 1) <
    (C.bands.c₂ - C.bands.c₁) * C.bands.s' / 24 ∧
  C.bands.geometry.q = 1 / 2 ∧ C.bands.geometry.ell = 1 ∧
  C.bands.geometry.a = 1 / 10 ∧ C.bands.geometry.b = 1 / 5 ∧
  C.bands.geometry.c = 3 / 10 ∧ C.bands.geometry.d = 2 / 5 ∧
  C.micro ≤ C.j₀ ∧ C.bands.c₂ * C.bands.s' / 2 ^ C.micro < C.theta ∧
  C.theta < 2 * C.bands.c₁ * C.bands.s' / 2 ^ C.micro ∧
  10 * C.theta ≤ 1 / 20 ∧
  2 * C.bands.r₀ * C.bands.c₂ * C.bands.s' / 2 ^ C.micro ≤ 1 / 25 ∧
  ContDiff ℝ ∞ C.psi ∧ Function.support C.psi ⊆ Set.Icc 1 2 ∧
  (∀ y, 0 ≤ C.psi y) ∧
  (∃ a b c : ℝ, 1 < a ∧ a < b ∧ b < 2 ∧ 0 < c ∧
    ∀ y ∈ Set.Icc a b, c ≤ C.psi y)
def weighted (x: ℝ) (jstar u: ℕ): ℝ := C.bands.weight x jstar u * C.psi (u / x)
def mass (x: ℝ) (jstar: ℕ): ℝ := ∑ u ∈ Finset.Icc 1 ⌊2 * x⌋₊, C.weighted x jstar u
def primeMass (x: ℝ) (jstar: ℕ): ℝ :=
  ∑ u ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun u => Nat.Prime (2 * u + 1)), C.weighted x jstar u
def Bounds (δ: ℝ): Prop :=
  ∃ K CA cmin cmax : ℝ, 0 < K ∧ 0 < cmin ∧ 0 < cmax ∧
    ∀ jstar : ℕ, C.j₀ ≤ jstar → ∀ᶠ x : ℝ in atTop,
      x * L x ^ (-CA) ≤ C.mass x jstar ∧
      cmin * (x / L x) * C.bands.harmonicQ x jstar * C.bands.harmonicP x ≤ C.mass x jstar ∧
      C.mass x jstar ≤ cmax * (x / L x) * C.bands.harmonicQ x jstar * C.bands.harmonicP x ∧
      (∀ u : ℕ, 0 ≤ C.weighted x jstar u) ∧
      (∀ u : ℕ, C.weighted x jstar u ≤ Real.exp (K * Real.sqrt (L x))) ∧
      (∀ u : ℕ, C.weighted x jstar u ≠ 0 → x ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * x ∧
        ∀ p : ℕ, p.Prime → p ∣ u → L x ^ (20 : ℕ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ^ δ)
def remainder (x: ℝ) (jstar d: ℕ): ℝ :=
  (∑ u ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun u => d ∣ 2 * u + 1), C.weighted x jstar u) -
    C.mass x jstar / (Nat.totient d : ℝ)
def TypeI: Prop :=
  ∀ θ D : ℝ, θ < 1 / 2 → 0 < D →
    ∀ jstar : ℕ, C.j₀ ≤ jstar → ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      (∑ d ∈ (Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun d => Odd d ∧ Squarefree d),
        |C.remainder x jstar d|) ≤
        K * (x * L x ^ (-D) + C.mass x jstar * L x ^ (-18 : ℝ))
end CandidateData
abbrev candidate_geometry_statement: Prop :=
  ∀ (_hc : ClassicalInputs) (δ : ℝ) (_ : 0 < δ) (_ : δ < 1 / 4),
    ∃ C : CandidateData, C.Geometry δ
abbrev candidate_bounds_statement: Prop :=
  ∀ (_hc : ClassicalInputs) (δ : ℝ) (C : CandidateData)
    (_hC : C.Geometry δ),
    C.Bounds δ
abbrev candidate_typeI_statement: Prop :=
  ∀ (_hc : ClassicalInputs) (δ : ℝ) (C : CandidateData)
    (_hC : C.Geometry δ) (_hb : C.Bounds δ),
    C.TypeI
end Erdos821.Blueprint
end
end

section
noncomputable section
open scoped BigOperators
open Classical
namespace Erdos821.P5Marked
open Blueprint.Analytic
def tri (f1 f3 f4: ℕ → ℂ) (N k: ℕ): ℂ :=
  ∑ m ∈ Finset.Icc 1 N, ∑ p ∈ Finset.Icc 1 N, ∑ r ∈ Finset.Icc 1 N,
    if m * p * r = k then f1 m * f3 p * f4 r else 0
def quad (f1 f2 f3 f4: ℕ → ℂ) (N n: ℕ): ℂ :=
  ∑ m ∈ Finset.Icc 1 N, ∑ s ∈ Finset.Icc 1 N, ∑ p ∈ Finset.Icc 1 N, ∑ r ∈ Finset.Icc 1 N,
    if m * s * p * r = n then f1 m * f2 s * f3 p * f4 r else 0
def A0 (E: Endpoint) (m: ℕ): ℂ :=
  E.alpha m * E.chi (m : ZMod E.modulus) * Blueprint.Analytic.mellin m E.sigma₀
def P0 (E: Endpoint) (x: ℝ) (p: ℕ): ℂ :=
  if E.lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ E.hi ∧ rough (W x) p then Blueprint.Analytic.mellin p E.sigma₁ else 0
def S0 (G: PrimeGroups) (gs: Fin G.size) (s: ℕ): ℂ :=
  if s ∈ G.primes gs then ((mass G gs)⁻¹ : ℝ) else 0
def Wtil (G: PrimeGroups) (gs: Fin G.size) (Wr: ℕ → ℂ) (n: ℕ): ℂ :=
  ∑ p : Label G gs, if p.val ∣ n then ((mass G gs)⁻¹ : ℝ) * Wr (n / p.val) else 0
theorem e_int (k: ℤ): e (k: ℝ) = 1 := by
  unfold e
  have : (2 * (Real.pi : ℂ) * ((k : ℝ) : ℂ) * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]
theorem e_add' (a b: ℝ): e (a + b) = e a * e b := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring
theorem e_periodic (a: ℝ) (k: ℤ): e (a + k) = e a := by
  rw [e_add', e_int, mul_one]
def cchi (r: ℕ) (u: ℤ) (χ: DirichletCharacter ℂ r) (k: ℕ): ℂ :=
  ((Nat.totient r : ℂ))⁻¹ * ∑ a ∈ (Finset.range r).filter (fun a => Nat.Coprime a r),
    χ ((a : ZMod r)⁻¹) * e (u * a * k / r)
theorem norm_cchi_le (r: ℕ) (u: ℤ) (χ: DirichletCharacter ℂ r) (k: ℕ): ‖cchi r u χ k‖ ≤ 1 := by
  unfold cchi
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hcard : ((Finset.range r).filter (fun a => Nat.Coprime a r)).card = Nat.totient r := by
    rw [Nat.totient]
    congr 1
    ext a
    simp only [Finset.mem_filter]
    rw [Nat.coprime_comm]
  rcases Nat.eq_zero_or_pos (Nat.totient r) with h0 | hpos
  · rw [h0]; simp
  · rw [inv_mul_le_iff₀ (by exact_mod_cast hpos), mul_one]
    calc ‖∑ a ∈ (Finset.range r).filter (fun a => Nat.Coprime a r), χ ((a : ZMod r)⁻¹) *
          e (u * a * k / r)‖
        ≤ ∑ a ∈ (Finset.range r).filter (fun a => Nat.Coprime a r), ‖χ ((a : ZMod r)⁻¹) *
          e (u * a * k / r)‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ (Finset.range r).filter (fun a => Nat.Coprime a r), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro a _
          rw [norm_mul]
          have h1 := χ.norm_le_one ((a : ZMod r)⁻¹)
          have h2 : ‖e (u * a * k / r)‖ = 1 := by
            unfold e; rw [Complex.norm_exp]; simp
          rw [h2, mul_one]; exact h1
      _ = Nat.totient r := by rw [Finset.sum_const, hcard]; simp
theorem e_eq_sum_cchi (r: ℕ) (hr: 1 ≤ r) (u: ℤ) (v k: ℕ) (hv: Nat.Coprime v r) :
    e (u * (v * k : ℕ) / r) = ∑ χ : DirichletCharacter ℂ r, cchi r u χ k * χ (v : ZMod r) := by
  have : NeZero r := ⟨by omega⟩
  unfold cchi
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ a ∈ (Finset.range r).filter (fun a => Nat.Coprime a r),
      ∑ χ : DirichletCharacter ℂ r, ((Nat.totient r : ℂ))⁻¹ * (χ ((a : ZMod r)⁻¹) *
        e (u * a * k / r)) * χ (v : ZMod r) =
      if a = v % r then e (u * a * k / r) else 0 := by
    intro a ha
    have hau : IsUnit (a : ZMod r) :=
      (ZMod.isUnit_iff_coprime a r).mpr (Finset.mem_filter.mp ha).2
    have horth := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hau (v : ZMod r)
    have hrw : ∀ χ : DirichletCharacter ℂ r, ((Nat.totient r : ℂ))⁻¹ * (χ ((a : ZMod r)⁻¹) *
        e (u * a * k / r)) * χ (v : ZMod r) =
        ((Nat.totient r : ℂ))⁻¹ * e (u * a * k / r) * (χ ((a : ZMod r)⁻¹) * χ (v : ZMod r)) := by
      intro χ; ring
    rw [Finset.sum_congr rfl (fun χ _ => hrw χ), ← Finset.mul_sum, horth]
    have hiff : (a : ZMod r) = (v : ZMod r) ↔ a = v % r := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (Finset.mem_range.mp
        (Finset.mem_filter.mp ha).1)]
    have htot : (Nat.totient r : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
    by_cases h : a = v % r
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; field_simp
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h, mul_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  have hmem : v % r ∈ (Finset.range r).filter (fun a => Nat.Coprime a r) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    show Nat.gcd (v % r) r = 1
    rw [← Nat.gcd_rec r v]
    exact hv.symm
  rw [ite_eq_left hmem]
  have hdecomp : (u : ℝ) * ((v * k : ℕ) : ℝ) / r =
      (u : ℝ) * ((v % r : ℕ) : ℝ) * k / r + ((u * ((v / r : ℕ) : ℤ) * k : ℤ) : ℝ) := by
    have hv' : (v : ℝ) = ((v % r : ℕ) : ℝ) + r * ((v / r : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div v r).symm
    have hrpos : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [hv']
    field_simp
  rw [hdecomp, e_periodic]
end Erdos821.P5Marked
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Filter Finset Real
variable {K: ℕ}
theorem sum_crudeKernel_le' (A₀: ℝ) {x Y U V u v r: ℝ} (hL: 0 < Real.log x) (hY: 1 ≤ Y)
    (hU : 0 < U) {w : ℤ × ℤ} (hw : w ∈ rootPositions U V u v r) {D : ℕ} (hD : 0 < D)
    (b a : ℕ) :
    ∑ z : ↥(rootPositions U V u v r), crudeKernel A₀ x Y D b a (z.1.1 * w.2 - z.1.2 * w.1) ≤
      16 * (1 + 52 * Real.log x ^ (3 * A₀)) := by
  rw [sum_coe_sort (rootPositions U V u v r)
    (fun z => crudeKernel A₀ x Y D b a (z.1 * w.2 - z.2 * w.1))]
  refine (sum_dvd_le_of_card_le (card_filter_det_le' hU hw) hD (crudeTerm_nonneg A₀ x Y b a)
    (fun t ht => mem_Icc_of_crudeTerm_ne_zero (by linarith) ht)).trans ?_
  exact mul_le_mul_of_nonneg_left (sum_crudeTerm_le A₀ hL hY b a) (by norm_num)
section Facts
variable {q x: ℝ} {d: Data K} {N: ℕ}
private theorem mem_bandPrimes_of_mem_band {i: Fin K} {p: ℕ} (hp: p ∈ band x (d.a i)) :
    p ∈ bandPrimes x d :=
  mem_biUnion.2 ⟨i, mem_univ i, hp⟩
private theorem primeMass_nonneg' (p: ℕ): 0 ≤ primeMass x d p :=
  sum_nonneg fun i _ => by
    split_ifs
    · exact sum_nonneg fun p _ => by positivity
    · exact le_rfl
private theorem half_le_primeMass' (hV: ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i))) {i: Fin K}
    {p : ℕ} (hp : p ∈ band x (d.a i)) : 1 / 2 ≤ primeMass x d p :=
  calc 1 / 2 ≤ harmonicMass (band x (d.a i)) := hV i
    _ = if p ∈ band x (d.a i) then harmonicMass (band x (d.a i)) else 0 := (ite_eq_left hp).symm
    _ ≤ primeMass x d p :=
        single_le_sum (f := fun i => if p ∈ band x (d.a i) then harmonicMass (band x (d.a i))
          else 0) (fun j _ => by
            split_ifs
            · exact sum_nonneg fun p _ => by positivity
            · exact le_rfl) (mem_univ i)
private theorem primeWeight_nonneg' (hb: ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p) (p: ℕ) :
    0 ≤ primeWeight q x d N p := by
  unfold primeWeight
  by_cases hp : p ∈ bandPrimes x d
  · have := hb p hp
    exact one_div_nonneg.2 (mul_nonneg (mul_nonneg (primeMass_nonneg' p) (by positivity))
      (by linarith))
  · have h0 : primeMass x d p = 0 :=
      sum_eq_zero fun i _ => ite_eq_right fun hpi => hp (mem_bandPrimes_of_mem_band hpi)
    rw [h0]
    simp
private theorem primeWeight_pos_le (hV: ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)))
    (hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p) {i : Fin K} {p : ℕ}
    (hp : p ∈ band x (d.a i)) :
    0 < primeWeight q x d N p ∧ primeWeight q x d N p ≤ 4 * (1 / p) := by
  have hV₁ := half_le_primeMass' hV hp
  have hb₁ := hb p (mem_bandPrimes_of_mem_band hp)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (TypeII.band_prime hp).pos
  unfold primeWeight
  refine ⟨one_div_pos.2 (mul_pos (mul_pos (by linarith) (by positivity)) (by linarith)), ?_⟩
  calc 1 / (primeMass x d p * ((p : ℝ) + 1) * baseline q N p)
      ≤ 1 / (1 / 2 * p * (1 / 2)) :=
        one_div_le_one_div_of_le (by positivity)
          (mul_le_mul (mul_le_mul hV₁ (by linarith) hp0.le (by linarith)) hb₁ (by norm_num)
            (mul_nonneg (by linarith) (by linarith)))
    _ = 4 * (1 / p) := by field_simp; norm_num
private theorem sum_primeWeight_band_le (hV: ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)))
    (hV₁ : ∀ i, harmonicMass (band x (d.a i)) ≤ 1)
    (hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p) (i : Fin K) :
    ∑ p ∈ band x (d.a i), primeWeight q x d N p ≤ 4 :=
  calc ∑ p ∈ band x (d.a i), primeWeight q x d N p ≤ ∑ p ∈ band x (d.a i), 4 * (1 / (p : ℝ)) :=
        sum_le_sum fun p hp => (primeWeight_pos_le hV hb hp).2
    _ = 4 * harmonicMass (band x (d.a i)) := (mul_sum _ _ _).symm
    _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left (hV₁ i) (by norm_num)
    _ = 4 := mul_one 4
end Facts
section Coef
variable {q A₀ x: ℝ} {d: Data K} {Y d₀ u v r: ℝ} {B N: ℕ}
variable (q x d Y d₀ u v r B N) in
def crudeWeight (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r): ℝ :=
  ∏ i, if (c.2.2.2.1 i).2 then
    (∑ xp : Particle x d, if xp.1 = edgePromoted c i then (s.2.2.1 xp : ℝ) else 0) /
      primeMass x d (c.2.2.2.1 i).1
  else primeWeight q x d N (c.2.2.2.1 i).1
theorem crudeWeight_nonneg (hν: ∀ p, 0 ≤ primeWeight q x d N p)
    (s : ChainState x d Y d₀ u v r B) (c : EdgeChoice x d Y d₀ u v r) :
    0 ≤ crudeWeight q x d Y d₀ u v r B N s c :=
  prod_nonneg fun i _ => by
    split_ifs
    · exact div_nonneg (sum_nonneg fun xp _ => by split_ifs <;> positivity) (primeMass_nonneg' _)
    · exact hν _
private theorem abs_dyadicBump_le (y: ℝ): |dyadicBump y| ≤ 1 := by
  unfold dyadicBump
  have h₁ := smoothTransition.nonneg (y - 1)
  have h₂ := smoothTransition.le_one (y - 1)
  have h₃ := smoothTransition.nonneg (y / 2 - 1)
  have h₄ := smoothTransition.le_one (y / 2 - 1)
  exact abs_le.2 ⟨by linarith, by linarith⟩
private theorem mul_le_one_of_le {a b: ℝ} (ha: a ≤ 1) (hb0: 0 ≤ b) (hb: b ≤ 1): a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha hb0).trans (by rw [one_mul]; exact hb)
theorem norm_chainEdgeCoef_le_crude (hq: 0 < q) (hq₁: q < 1) (hd₀: 0 < d₀)
    (hν : ∀ p, 0 ≤ primeWeight q x d N p) (s : ChainState x d Y d₀ u v r B)
    (c : EdgeChoice x d Y d₀ u v r) :
    ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N s c‖ ≤
      (((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 * crudeWeight q x d Y d₀ u v r B N s c *
        crudeKernel A₀ x Y (edgePad s c) (∏ i, edgeSrc s c i (Fin.last _))
          (∏ i, (c.2.2.2.1 i).1) (edgeDet s c) := by
  classical
  have hW := crudeWeight_nonneg hν s c
  have hρ0 : 0 ≤ pendingWeight q := (Real.rpow_pos_of_pos hq _).le
  have hρ1 : pendingWeight q ≤ 1 := Real.rpow_le_one hq.le hq₁.le (by norm_num)
  have hR : 0 ≤ (((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 *
      crudeWeight q x d Y d₀ u v r B N s c *
        crudeKernel A₀ x Y (edgePad s c) (∏ i, edgeSrc s c i (Fin.last _))
          (∏ i, (c.2.2.2.1 i).1) (edgeDet s c) :=
    mul_nonneg (mul_nonneg (by positivity) hW) (crudeKernel_nonneg _ _ _ _ _ _ _)
  unfold chainEdgeCoef
  split_ifs with hv
  · obtain ⟨-, -, hD₀, -, hdvd, -⟩ := hv
    have hD : 0 < (edgePad s c : ℝ) := hd₀.trans_le hD₀
    rw [crudeKernel, ite_eq_left hdvd, crudeTerm]
    unfold crudeWeight at hW ⊢
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    set r₀ := (((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 with hr₀
    set W := ∏ i, if (c.2.2.2.1 i).2 then
      (∑ xp : Particle x d, if xp.1 = edgePromoted c i then (s.2.2.1 xp : ℝ) else 0) /
        primeMass x d (c.2.2.2.1 i).1
      else primeWeight q x d N (c.2.2.2.1 i).1 with hWdef
    set ψ := plateau ((edgeDet s c / edgePad s c : ℤ) / Y) with hψ
    set k := ‖(if edgeDet s c / (edgePad s c : ℤ) = ((∏ i, edgeSrc s c i (Fin.last _) : ℕ) : ℤ) -
        ((∏ i, (c.2.2.2.1 i).1 : ℕ) : ℤ) then (1 : ℂ) else 0) -
      arcIntegral A₀ x Y (edgeDet s c / (edgePad s c : ℤ) -
        ((∏ i, edgeSrc s c i (Fin.last _) : ℕ) : ℤ) + ((∏ i, (c.2.2.2.1 i).1 : ℕ) : ℤ))‖ with hk
    have hr0 : 0 ≤ r₀ := by positivity
    have hψ0 : 0 ≤ ψ := smoothTransition.nonneg _
    have hdD0 : 0 ≤ d₀ / (edgePad s c : ℝ) := div_nonneg hd₀.le hD.le
    have hdD1 : d₀ / (edgePad s c : ℝ) ≤ 1 := (div_le_one hD).2 hD₀
    simp only [abs_mul, abs_of_nonneg hr0, abs_of_nonneg hW, abs_of_nonneg hψ0,
      abs_of_nonneg hdD0, abs_of_nonneg (pow_nonneg hρ0 _)]
    have h1 : pendingWeight q ^ pendingHits x d s.1.1 s.2.2.1 *
        pendingWeight q ^ pendingHits x d c.2.2.1.1 (edgeMem s c) * (d₀ / (edgePad s c : ℝ)) *
          |dyadicBump ((∏ i, edgeSrc s c i (Fin.last _) : ℕ) / Y)| *
            |dyadicBump ((∏ i, (c.2.2.2.1 i).1 : ℕ) / Y)| ≤ 1 :=
      mul_le_one_of_le (mul_le_one_of_le (mul_le_one_of_le (mul_le_one_of_le
        (pow_le_one₀ hρ0 hρ1) (pow_nonneg hρ0 _) (pow_le_one₀ hρ0 hρ1)) hdD0 hdD1)
          (abs_nonneg _) (abs_dyadicBump_le _)) (abs_nonneg _) (abs_dyadicBump_le _)
    calc r₀ * pendingWeight q ^ pendingHits x d s.1.1 s.2.2.1 *
          pendingWeight q ^ pendingHits x d c.2.2.1.1 (edgeMem s c) * W *
            (d₀ / (edgePad s c : ℝ)) *
            |dyadicBump ((∏ i, edgeSrc s c i (Fin.last _) : ℕ) / Y)| *
            |dyadicBump ((∏ i, (c.2.2.2.1 i).1 : ℕ) / Y)| * ψ * k
        = r₀ * W * (ψ * k) * (pendingWeight q ^ pendingHits x d s.1.1 s.2.2.1 *
            pendingWeight q ^ pendingHits x d c.2.2.1.1 (edgeMem s c) *
              (d₀ / (edgePad s c : ℝ)) *
              |dyadicBump ((∏ i, edgeSrc s c i (Fin.last _) : ℕ) / Y)| *
              |dyadicBump ((∏ i, (c.2.2.2.1 i).1 : ℕ) / Y)|) := by ring
      _ ≤ r₀ * W * (ψ * k) * 1 :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hr0 hW)
            (mul_nonneg hψ0 (norm_nonneg _)))
      _ = r₀ * W * (ψ * k) := mul_one _
  · rw [norm_zero]
    exact hR
end Coef
section Row
variable {q A₀ x: ℝ} {d: Data K} {Y d₀ u v r: ℝ} {B N: ℕ}
variable (x d) in
def primeMult (S: Particle x d → ℕ) (p: ℕ): ℝ :=
  ∑ xp : Particle x d, if xp.1.1 = p then (S xp : ℝ) else 0
theorem primeMult_nonneg (S: Particle x d → ℕ) (p: ℕ): 0 ≤ primeMult x d S p :=
  sum_nonneg fun xp _ => by split_ifs <;> positivity
theorem sum_primeMult_le (S: Particle x d → ℕ) (T: Finset ℕ) :
    ∑ p ∈ T, primeMult x d S p ≤ memSize S := by
  classical
  unfold primeMult memSize
  rw [sum_comm, Nat.cast_sum]
  refine sum_le_sum fun xp _ => ?_
  rw [sum_ite_eq]
  split_ifs
  exacts [le_rfl, by positivity]
theorem mem_band_of_mem_edgeChoices {c: EdgeChoice x d Y d₀ u v r}
    (hc : c ∈ edgeChoices x d Y d₀ u v r) (i : Fin K) : (c.2.2.2.1 i).1 ∈ band x (d.a i) := by
  simp only [edgeChoices, mem_product, Fintype.mem_piFinset, mem_univ, true_and,
    and_true] at hc
  exact hc i
theorem mem_band_edgeSrc (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r)
    (i : Fin K) (h : Fin (padCount x + 1)) : edgeSrc s c i h ∈ band x (d.a i) :=
  mem_band_of_mem_lists s.2.1.2 i _
theorem sum_norm_chainEdgeCoef_le (hq: 0 < q) (hq₁: q < 1) (hd₀: 0 < d₀) (hY: 1 ≤ Y)
    (hU : 0 < d₀ * Y * d.Hm) (hL : 0 < Real.log x) (hν : ∀ p, 0 ≤ primeWeight q x d N p)
    (hνi : ∀ i, ∑ p ∈ band x (d.a i), primeWeight q x d N p ≤ 4)
    (hV : ∀ i, ∀ p ∈ band x (d.a i), 1 / 2 ≤ primeMass x d p) (s : ChainState x d Y d₀ u v r B) :
    ∑ c ∈ edgeChoices x d Y d₀ u v r, ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N s c‖ ≤
      2 ^ K * (2 * B + 4) ^ K * (16 * (1 + 52 * Real.log x ^ (3 * A₀))) := by
  classical
  set M := padCount x with hM
  set r₀ := (((M + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 with hr₀
  set Kz := 16 * (1 + 52 * Real.log x ^ (3 * A₀)) with hKz
  set ω : ℕ × Bool → ℝ := fun pf =>
    if pf.2 then 2 * primeMult x d s.2.2.1 pf.1 else primeWeight q x d N pf.1 with hω
  set Dσ : (Fin K → Equiv.Perm (Fin (M + 1))) → ℕ :=
    fun σ => ∏ i, ∏ h : Fin M, s.2.1.1 i (σ i h.castSucc) with hDσ
  set bσ : (Fin K → Equiv.Perm (Fin (M + 1))) → ℕ :=
    fun σ => ∏ i, s.2.1.1 i (σ i (Fin.last M)) with hbσ
  set F : (Fin K → Equiv.Perm (Fin (M + 1))) → ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) →
      (Fin K → ℕ × Bool) → ℝ := fun σ z' lab =>
    r₀ * (∏ i, ω (lab i)) * crudeKernel A₀ x Y (Dσ σ) (bσ σ) (∏ i, (lab i).1)
      (s.1.1.1 * z'.1.2 - s.1.1.2 * z'.1.1) with hF
  have hr0 : 0 ≤ r₀ := by positivity
  have hω0 : ∀ pf, 0 ≤ ω pf := fun pf => by
    simp only [hω]
    split_ifs
    exacts [mul_nonneg (by norm_num) (primeMult_nonneg _ _), hν _]
  have hD0 : ∀ σ, 0 < Dσ σ := fun σ =>
    prod_pos fun i _ => prod_pos fun h _ =>
      (TypeII.band_prime (mem_band_of_mem_lists s.2.1.2 i _)).pos
  have hpt : ∀ c ∈ edgeChoices x d Y d₀ u v r,
      ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N s c‖ ≤ F c.1 c.2.2.1 c.2.2.2.1 := by
    intro c hc
    refine (norm_chainEdgeCoef_le_crude hq hq₁ hd₀ hν s c).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hr0)
      (crudeKernel_nonneg _ _ _ _ _ _ _)
    refine prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · split_ifs
      · exact div_nonneg (sum_nonneg fun xp _ => by split_ifs <;> positivity)
          (primeMass_nonneg' _)
      · exact hν _
    · have hVi := hV i _ (mem_band_of_mem_edgeChoices hc i)
      simp only [hω]
      split_ifs with hf
      · have hnum : (∑ xp : Particle x d,
            if xp.1 = edgePromoted c i then (s.2.2.1 xp : ℝ) else 0) ≤
              primeMult x d s.2.2.1 (c.2.2.2.1 i).1 := by
          refine sum_le_sum fun xp _ => ?_
          split_ifs with h₁ h₂ h₂
          · exact le_rfl
          · exact absurd (congrArg Prod.fst h₁) h₂
          · positivity
          · exact le_rfl
        rw [div_le_iff₀ (by linarith)]
        have hm := primeMult_nonneg s.2.2.1 (c.2.2.2.1 i).1
        calc (∑ xp : Particle x d, if xp.1 = edgePromoted c i then (s.2.2.1 xp : ℝ) else 0)
            ≤ primeMult x d s.2.2.1 (c.2.2.2.1 i).1 * 1 := by rw [mul_one]; exact hnum
          _ ≤ primeMult x d s.2.2.1 (c.2.2.2.1 i).1 * (2 * primeMass x d (c.2.2.2.1 i).1) :=
              mul_le_mul_of_nonneg_left (by linarith) hm
          _ = 2 * primeMult x d s.2.2.1 (c.2.2.2.1 i).1 * primeMass x d (c.2.2.2.1 i).1 := by
              ring
      · exact le_rfl
  have hlab : ∀ i, ∑ pf ∈ band x (d.a i) ×ˢ (univ : Finset Bool), ω pf ≤ 2 * B + 4 := by
    intro i
    rw [sum_product]
    simp only [Fintype.sum_bool, hω, ite_true, Bool.false_eq_true, ite_false, sum_add_distrib,
      ← mul_sum]
    have h₁ := sum_primeMult_le s.2.2.1 (band x (d.a i))
    have h₂ : (memSize s.2.2.1 : ℝ) ≤ B := by exact_mod_cast mem_memStates.1 s.2.2.2
    linarith [hνi i]
  have hinner : ∀ σ, ∑ z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r),
      ∑ lab ∈ Fintype.piFinset (fun i => band x (d.a i) ×ˢ (univ : Finset Bool)),
        ∑ _σ' : Fin K → Equiv.Perm (Fin (M + 1)), F σ z' lab ≤
          (((M + 1).factorial ^ K : ℕ) : ℝ) * (r₀ * ((2 * B + 4) ^ K * Kz)) := by
    intro σ
    have hcard : (Fintype.card (Fin K → Equiv.Perm (Fin (M + 1))) : ℝ) =
        (((M + 1).factorial ^ K : ℕ) : ℝ) := by
      simp [Fintype.card_perm]
    simp only [sum_const, card_univ, nsmul_eq_mul, hcard]
    rw [sum_comm]
    simp only [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ lab ∈ Fintype.piFinset (fun i => band x (d.a i) ×ˢ (univ : Finset Bool)),
          ∑ z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r), F σ z' lab
        ≤ ∑ lab ∈ Fintype.piFinset (fun i => band x (d.a i) ×ˢ (univ : Finset Bool)),
            r₀ * (∏ i, ω (lab i)) * Kz := by
          refine sum_le_sum fun lab _ => ?_
          simp only [hF, ← mul_sum]
          exact mul_le_mul_of_nonneg_left
            (sum_crudeKernel_le A₀ hL hY hU s.1.2 (hD0 σ) _ _)
            (mul_nonneg hr0 (prod_nonneg fun i _ => hω0 _))
      _ = r₀ * Kz * ∏ i, ∑ pf ∈ band x (d.a i) ×ˢ (univ : Finset Bool), ω pf := by
          rw [prod_univ_sum, mul_sum]
          exact sum_congr rfl fun lab _ => by ring
      _ ≤ r₀ * Kz * ∏ _i : Fin K, (2 * (B : ℝ) + 4) :=
          mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => sum_nonneg fun pf _ => hω0 pf)
            fun i _ => hlab i) (mul_nonneg hr0 (by positivity))
      _ = r₀ * ((2 * B + 4) ^ K * Kz) := by
          rw [prod_const, card_univ, Fintype.card_fin]
          ring
  calc ∑ c ∈ edgeChoices x d Y d₀ u v r, ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N s c‖
      ≤ ∑ c ∈ edgeChoices x d Y d₀ u v r, F c.1 c.2.2.1 c.2.2.2.1 := sum_le_sum hpt
    _ = ∑ σ : Fin K → Equiv.Perm (Fin (M + 1)), ∑ _st : Finset (Fin K),
          ∑ z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r),
            ∑ lab ∈ Fintype.piFinset (fun i => band x (d.a i) ×ˢ (univ : Finset Bool)),
              ∑ _σ' : Fin K → Equiv.Perm (Fin (M + 1)), F σ z' lab := by
        simp only [edgeChoices, sum_product]
        rfl
    _ ≤ ∑ _σ : Fin K → Equiv.Perm (Fin (M + 1)), ∑ _st : Finset (Fin K),
          (((M + 1).factorial ^ K : ℕ) : ℝ) * (r₀ * ((2 * B + 4) ^ K * Kz)) :=
        sum_le_sum fun σ _ => sum_le_sum fun _ _ => hinner σ
    _ = 2 ^ K * (2 * B + 4) ^ K * Kz := by
        have hf : (((M + 1).factorial ^ K : ℕ) : ℝ) ≠ 0 := by positivity
        simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_finset, Fintype.card_fin,
          hr₀]
        rw [show (Fintype.card (Fin K → Equiv.Perm (Fin (M + 1))) : ℝ) =
          (((M + 1).factorial ^ K : ℕ) : ℝ) by simp [Fintype.card_perm]]
        field_simp
        push_cast
        ring
end Row
section Adjoint
private theorem pow_div_factorial_mul_eq {a P Q: ℕ} (y: ℝ) (hP: P ≤ 1) (hQ: Q ≤ 1)
    (hPa : P ≤ a) :
    y ^ a / (a.factorial : ℝ) * (a : ℝ) ^ P * y ^ Q =
      y ^ (a - P + Q) / ((a - P + Q).factorial : ℝ) * y ^ P * ((a - P + Q : ℕ) : ℝ) ^ Q := by
  interval_cases P <;> interval_cases Q
  · simp
  · rw [Nat.sub_zero, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.add_zero]
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
private theorem memWeight_mul_eq {X: Type*} [Fintype X] [DecidableEq X] (ν: X → ℝ)
    (S P Q : X → ℕ) (hP : ∀ x, P x ≤ 1) (hQ : ∀ x, Q x ≤ 1) (hPS : ∀ x, P x ≤ S x) :
    memWeight ν S * (∏ x, (S x : ℝ) ^ P x) * ∏ x, ν x ^ Q x =
      memWeight ν (fun x => S x - P x + Q x) * (∏ x, ν x ^ P x) *
        ∏ x, ((S x - P x + Q x : ℕ) : ℝ) ^ Q x := by
  unfold memWeight
  simp only [← prod_mul_distrib]
  exact prod_congr rfl fun x _ => pow_div_factorial_mul_eq (ν x) (hP x) (hQ x) (hPS x)
private theorem prod_pow_card_filter {α ι M: Type*} [DecidableEq α] [CommMonoid M]
    {T : Finset α} (F : Finset ι) (g : ι → α) (f : ↥T → M) :
    ∏ y : ↥T, f y ^ (F.filter fun i => g i = y.1).card =
      ∏ i ∈ F, ∏ y : ↥T with y.1 = g i, f y := by
  calc ∏ y : ↥T, f y ^ (F.filter fun i => g i = y.1).card
      = ∏ y : ↥T, ∏ i ∈ F, if g i = y.1 then f y else 1 :=
        prod_congr rfl fun y _ => by rw [← prod_const, prod_filter]
    _ = ∏ i ∈ F, ∏ y : ↥T, if g i = y.1 then f y else 1 := prod_comm
    _ = ∏ i ∈ F, ∏ y : ↥T with y.1 = g i, f y :=
        prod_congr rfl fun i _ => by
          rw [prod_filter]
          exact prod_congr rfl fun y _ => by simp only [eq_comm]
private theorem filter_val_eq {α: Type*} [DecidableEq α] {T: Finset α} {y: α} (z: ↥T)
    (hz : z.1 = y) : (univ.filter fun w : ↥T => w.1 = y) = {z} := by
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_singleton, ← hz, Subtype.ext_iff]
variable {q x: ℝ} {d: Data K} {Y d₀ u v r: ℝ} {B N: ℕ}
theorem chainEdgeOut_of_valid {s: ChainState x d Y d₀ u v r B} {c: EdgeChoice x d Y d₀ u v r}
    (hv : EdgeValid x d Y d₀ u v r B s c) :
    chainEdgeOut x d Y d₀ u v r B s c =
      (c.2.2.1, ⟨edgeTgt s c, hv.1⟩, ⟨edgeMem s c, hv.2.2.2.2.2.2.2.2.2⟩) := by
  unfold chainEdgeOut
  rw [dite_eq_left hv]
theorem edgeTgt_symm (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r)
    (i : Fin K) (h : Fin (padCount x + 1)) :
    edgeTgt s c i ((c.2.2.2.2 i).symm h) =
      if h = Fin.last _ then (c.2.2.2.1 i).1 else edgeSrc s c i h := by
  simp only [edgeTgt, Equiv.apply_symm_apply]
theorem edgePad_eq_tgt (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r) :
    edgePad s c = ∏ i, ∏ h : Fin (padCount x), edgeTgt s c i ((c.2.2.2.2 i).symm h.castSucc) := by
  simp only [edgePad, edgeTgt_symm, Fin.castSucc_ne_last, ↓reduceIte]
theorem label_eq_tgt (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r)
    (i : Fin K) : (c.2.2.2.1 i).1 = edgeTgt s c i ((c.2.2.2.2 i).symm (Fin.last _)) := by
  simp only [edgeTgt_symm, ↓reduceIte]
theorem edgeSrc_eq_tgt (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r)
    (i : Fin K) {h : Fin (padCount x + 1)} (hh : h ≠ Fin.last _) :
    edgeSrc s c i h = edgeTgt s c i ((c.2.2.2.2 i).symm h) := by
  rw [edgeTgt_symm, ite_eq_right hh]
theorem prod_edgeTgt_mul (f: ℕ → ℝ) (s: ChainState x d Y d₀ u v r B)
    (c : EdgeChoice x d Y d₀ u v r) :
    (∏ i, ∏ h, f (s.2.1.1 i h)) * ∏ i, f (c.2.2.2.1 i).1 =
      (∏ i, ∏ h, f (edgeTgt s c i h)) * ∏ i, f (edgeSrc s c i (Fin.last _)) := by
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have h₁ : ∏ h, f (s.2.1.1 i h) =
      (∏ h : Fin (padCount x), f (edgeSrc s c i h.castSucc)) * f (edgeSrc s c i (Fin.last _)) := by
    rw [← Fin.prod_univ_castSucc (fun h => f (edgeSrc s c i h))]
    exact (Equiv.prod_comp (c.1 i) (fun h => f (s.2.1.1 i h))).symm
  have h₂ : ∏ h, f (edgeTgt s c i h) =
      (∏ h : Fin (padCount x), f (edgeSrc s c i h.castSucc)) * f (c.2.2.2.1 i).1 := by
    rw [← Equiv.prod_comp (c.2.2.2.2 i).symm, Fin.prod_univ_castSucc]
    simp only [edgeTgt_symm, Fin.castSucc_ne_last, ↓reduceIte]
  rw [h₁, h₂]
  ring
end Adjoint
section Col
variable {q A₀ x: ℝ} {d: Data K} {Y d₀ u v r: ℝ} {B N: ℕ}
variable (q x d N) in
def colFactor (S' : Particle x d → ℕ) (st f: Bool) (b: ℕ): ℝ :=
  (if st then primeMult x d S' b else primeWeight q x d N b) * (if f then 2 else 1)
theorem card_promoted_le_one
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    {c : EdgeChoice x d Y d₀ u v r} (hc : c ∈ edgeChoices x d Y d₀ u v r) (xp : Particle x d) :
    (univ.filter fun i => (c.2.2.2.1 i).2 ∧ edgePromoted c i = xp.1).card ≤ 1 :=
  card_le_one.2 fun i hi j hj => by
    by_contra hij
    have hij' := congrArg Prod.fst ((mem_filter.1 hi).2.2.trans (mem_filter.1 hj).2.2.symm)
    change (c.2.2.2.1 i).1 = (c.2.2.2.1 j).1 at hij'
    refine disjoint_left.1 (hdisj i j hij) (mem_band_of_mem_edgeChoices hc i) ?_
    rw [hij']
    exact mem_band_of_mem_edgeChoices hc j
theorem card_promoted_le
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    {s : ChainState x d Y d₀ u v r B} {c : EdgeChoice x d Y d₀ u v r}
    (hc : c ∈ edgeChoices x d Y d₀ u v r) (hv : EdgeValid x d Y d₀ u v r B s c)
    (xp : Particle x d) :
    (univ.filter fun i => (c.2.2.2.1 i).2 ∧ edgePromoted c i = xp.1).card ≤ s.2.2.1 xp := by
  classical
  rcases Nat.eq_zero_or_pos
    (univ.filter fun i => (c.2.2.2.1 i).2 ∧ edgePromoted c i = xp.1).card with h0 | hpos
  · rw [h0]
    exact Nat.zero_le _
  · obtain ⟨i, hi⟩ := card_pos.1 hpos
    obtain ⟨hf, he⟩ := (mem_filter.1 hi).2
    obtain ⟨yp, hyp, hS1⟩ := hv.2.2.2.2.2.2.2.1 i hf
    have hyx : yp = xp := Subtype.ext (hyp.trans he)
    rw [← hyx]
    exact (card_promoted_le_one hdisj hc yp).trans hS1
theorem crudeWeight_le_col
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, ∀ p ∈ band x (d.a i), 1 / 2 ≤ primeMass x d p)
    (hν : ∀ p, 0 ≤ primeWeight q x d N p)
    (hνpos : ∀ i, ∀ p ∈ band x (d.a i), 0 < primeWeight q x d N p)
    {s : ChainState x d Y d₀ u v r B} {c : EdgeChoice x d Y d₀ u v r}
    (hc : c ∈ edgeChoices x d Y d₀ u v r) (hv : EdgeValid x d Y d₀ u v r B s c) :
    (∏ i, ∏ h, primeWeight q x d N (s.2.1.1 i h)) *
        memWeight (fun xp : Particle x d => primeWeight q x d N xp.1.1) s.2.2.1 *
        crudeWeight q x d Y d₀ u v r B N s c ≤
      (∏ i, ∏ h, primeWeight q x d N (edgeTgt s c i h)) *
        memWeight (fun xp : Particle x d => primeWeight q x d N xp.1.1) (edgeMem s c) *
        ∏ i, colFactor q x d N (edgeMem s c) (decide (i ∈ c.2.1)) (c.2.2.2.1 i).2
          (edgeSrc s c i (Fin.last _)) := by
  classical
  set ν := primeWeight q x d N with hνdef
  set S := s.2.2.1 with hS
  set S' := edgeMem s c with hS'
  set P : Particle x d → ℕ := fun xp =>
    (univ.filter fun i => (c.2.2.2.1 i).2 ∧ edgePromoted c i = xp.1).card with hPdef
  set Q : Particle x d → ℕ := fun xp =>
    (c.2.1.filter fun i => edgeStored s c i = xp.1).card with hQdef
  have hprom := hv.2.2.2.2.2.2.2.1
  have hstore := hv.2.2.2.2.2.2.2.2.1
  have hP1 : ∀ xp, P xp ≤ 1 := card_promoted_le_one hdisj hc
  have hQ1 : ∀ xp, Q xp ≤ 1 := fun xp => card_le_one.2 fun i hi j hj => by
    by_contra hij
    have hij' := congrArg Prod.fst ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm)
    change edgeSrc s c i (Fin.last _) = edgeSrc s c j (Fin.last _) at hij'
    refine disjoint_left.1 (hdisj i j hij) (mem_band_edgeSrc s c i (Fin.last _)) ?_
    rw [hij']
    exact mem_band_edgeSrc s c j (Fin.last _)
  have hPS : ∀ xp, P xp ≤ S xp := card_promoted_le hdisj hc hv
  have hfibP : ∀ f : Particle x d → ℝ, ∏ xp, f xp ^ P xp =
      ∏ i, if (c.2.2.2.1 i).2 = true then
        ∏ xp : Particle x d with xp.1 = edgePromoted c i, f xp else 1 := by
    intro f
    have hP' : ∀ xp, P xp = ((univ.filter fun i => (c.2.2.2.1 i).2 = true).filter
        fun i => edgePromoted c i = xp.1).card := fun xp => by rw [filter_filter]
    rw [prod_congr rfl fun xp _ => by rw [hP' xp], prod_pow_card_filter, prod_filter]
  have hii : ∏ xp, (S xp : ℝ) ^ P xp = ∏ i, if (c.2.2.2.1 i).2 = true then
      (∑ xp : Particle x d, if xp.1 = edgePromoted c i then (S xp : ℝ) else 0) else 1 := by
    rw [hfibP]
    refine prod_congr rfl fun i _ => ?_
    split_ifs with hf
    · obtain ⟨yp, hyp, -⟩ := hprom i hf
      rw [filter_val_eq yp hyp, prod_singleton, ← sum_filter, filter_val_eq yp hyp,
        sum_singleton]
    · rfl
  have hiii : ∏ xp : Particle x d, ν xp.1.1 ^ P xp =
      ∏ i, if (c.2.2.2.1 i).2 = true then ν (c.2.2.2.1 i).1 else 1 := by
    rw [hfibP]
    refine prod_congr rfl fun i _ => ?_
    split_ifs with hf
    · obtain ⟨yp, hyp, -⟩ := hprom i hf
      rw [filter_val_eq yp hyp, prod_singleton, hyp]
      rfl
    · rfl
  have hiv : ∏ xp : Particle x d, ν xp.1.1 ^ Q xp =
      ∏ i, if i ∈ c.2.1 then ν (edgeSrc s c i (Fin.last _)) else 1 := by
    rw [prod_pow_card_filter, prod_ite_mem, univ_inter]
    refine prod_congr rfl fun i hi => ?_
    rw [filter_val_eq ⟨_, hstore i hi⟩ rfl, prod_singleton]
    rfl
  have hv' : ∏ xp : Particle x d, ((S' xp : ℕ) : ℝ) ^ Q xp ≤
      ∏ i, if i ∈ c.2.1 then primeMult x d S' (edgeSrc s c i (Fin.last _)) else 1 := by
    rw [prod_pow_card_filter, prod_ite_mem, univ_inter]
    refine prod_le_prod₀ (fun i _ => prod_nonneg fun _ _ => by positivity) fun i hi => ?_
    rw [filter_val_eq ⟨_, hstore i hi⟩ rfl, prod_singleton]
    unfold primeMult
    calc ((S' ⟨_, hstore i hi⟩ : ℕ) : ℝ)
        = if (⟨_, hstore i hi⟩ : Particle x d).1.1 = edgeSrc s c i (Fin.last _) then
            ((S' ⟨_, hstore i hi⟩ : ℕ) : ℝ) else 0 := (ite_eq_left rfl).symm
      _ ≤ ∑ xp : Particle x d, if xp.1.1 = edgeSrc s c i (Fin.last _) then (S' xp : ℝ) else 0 :=
          single_le_sum (f := fun xp : Particle x d =>
            if xp.1.1 = edgeSrc s c i (Fin.last _) then (S' xp : ℝ) else 0)
            (fun _ _ => by split_ifs <;> positivity) (mem_univ _)
  have hmw := memWeight_mul_eq (fun xp : Particle x d => ν xp.1.1) S P Q hP1 hQ1 hPS
  change memWeight _ S * _ * _ = memWeight _ S' * _ * ∏ xp, ((S' xp : ℕ) : ℝ) ^ Q xp at hmw
  set A := ∏ i, if (c.2.2.2.1 i).2 = true then
      (∑ xp : Particle x d, if xp.1 = edgePromoted c i then (S xp : ℝ) else 0) else 1 with hAdef
  set T := ∏ i, if i ∈ c.2.1 then ν (edgeSrc s c i (Fin.last _)) else 1 with hTdef
  set Bν := ∏ i, if (c.2.2.2.1 i).2 = true then ν (c.2.2.2.1 i).1 else 1 with hBdef
  set Mm := ∏ i, if i ∈ c.2.1 then primeMult x d S' (edgeSrc s c i (Fin.last _)) else 1
    with hMdef
  set mW := memWeight (fun xp : Particle x d => ν xp.1.1) S with hmW
  set mW' := memWeight (fun xp : Particle x d => ν xp.1.1) S' with hmW'
  have hmW'0 : 0 ≤ mW' := memWeight_nonneg (fun xp => hν _) _
  have hA : mW * A * T ≤ mW' * Bν * Mm := by
    rw [← hii, ← hiv, hmw, hiii]
    exact mul_le_mul_of_nonneg_left hv'
      (mul_nonneg hmW'0 (prod_nonneg fun i _ => by split_ifs; exacts [hν _, zero_le_one]))
  set E := ∏ i, if (c.2.2.2.1 i).2 = true then (primeMass x d (c.2.2.2.1 i).1)⁻¹
    else ν (c.2.2.2.1 i).1 with hEdef
  set G := ∏ i, if (c.2.2.2.1 i).2 = true then (primeMass x d (c.2.2.2.1 i).1)⁻¹ else 1
    with hGdef
  set Na := ∏ i, ν (c.2.2.2.1 i).1 with hNa
  set Nb := ∏ i, ν (edgeSrc s c i (Fin.last _)) with hNb
  set Cm := ∏ i, if i ∈ c.2.1 then primeMult x d S' (edgeSrc s c i (Fin.last _))
    else ν (edgeSrc s c i (Fin.last _)) with hCm
  set Two := ∏ i, if (c.2.2.2.1 i).2 = true then (2 : ℝ) else 1 with hTwo
  have hW : crudeWeight q x d Y d₀ u v r B N s c = A * E := by
    rw [hAdef, hEdef, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    split_ifs
    · rw [div_eq_mul_inv]
    · rw [one_mul]
  have hBE : Bν * E = Na * G := by
    rw [hBdef, hEdef, hNa, hGdef, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    split_ifs
    · rfl
    · rw [one_mul, mul_one]
  have hNbM : Nb * Mm = Cm * T := by
    rw [hNb, hMdef, hCm, hTdef, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    split_ifs
    · rw [mul_comm]
    · rfl
  have hcol : ∏ i, colFactor q x d N S' (decide (i ∈ c.2.1)) (c.2.2.2.1 i).2
      (edgeSrc s c i (Fin.last _)) = Cm * Two := by
    rw [hCm, hTwo, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp only [colFactor, decide_eq_true_eq]
    rfl
  have hG : G ≤ Two := by
    rw [hGdef, hTwo]
    refine prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · split_ifs
      exacts [inv_nonneg.2 (primeMass_nonneg' _), zero_le_one]
    · split_ifs
      · have := hV i _ (mem_band_of_mem_edgeChoices hc i)
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      · exact le_rfl
  have hT : 0 < T := prod_pos fun i _ => by
    split_ifs
    exacts [hνpos i _ (mem_band_edgeSrc s c i _), zero_lt_one]
  have hΛ0 : 0 ≤ ∏ i, ∏ h, ν (s.2.1.1 i h) := prod_nonneg fun i _ => prod_nonneg fun h _ => hν _
  have hΛ'0 : 0 ≤ ∏ i, ∏ h, ν (edgeTgt s c i h) :=
    prod_nonneg fun i _ => prod_nonneg fun h _ => hν _
  have hE0 : 0 ≤ E := prod_nonneg fun i _ => by
    split_ifs
    exacts [inv_nonneg.2 (primeMass_nonneg' _), hν _]
  have hCm0 : 0 ≤ Cm := prod_nonneg fun i _ => by
    split_ifs
    exacts [primeMult_nonneg _ _, hν _]
  have hΛ := prod_edgeTgt_mul ν s c
  rw [← hNa, ← hNb] at hΛ
  rw [hW, hcol]
  refine le_of_mul_le_mul_right ?_ hT
  calc (∏ i, ∏ h, ν (s.2.1.1 i h)) * mW * (A * E) * T
      = (∏ i, ∏ h, ν (s.2.1.1 i h)) * E * (mW * A * T) := by ring
    _ ≤ (∏ i, ∏ h, ν (s.2.1.1 i h)) * E * (mW' * Bν * Mm) :=
        mul_le_mul_of_nonneg_left hA (mul_nonneg hΛ0 hE0)
    _ = (∏ i, ∏ h, ν (s.2.1.1 i h)) * mW' * Mm * (Bν * E) := by ring
    _ = ((∏ i, ∏ h, ν (s.2.1.1 i h)) * Na) * mW' * G * Mm := by rw [hBE]; ring
    _ = (∏ i, ∏ h, ν (edgeTgt s c i h)) * mW' * G * (Nb * Mm) := by rw [hΛ]; ring
    _ = (∏ i, ∏ h, ν (edgeTgt s c i h)) * mW' * Cm * T * G := by rw [hNbM]; ring
    _ ≤ (∏ i, ∏ h, ν (edgeTgt s c i h)) * mW' * Cm * T * Two :=
        mul_le_mul_of_nonneg_left hG
          (mul_nonneg (mul_nonneg (mul_nonneg hΛ'0 hmW'0) hCm0) hT.le)
    _ = (∏ i, ∏ h, ν (edgeTgt s c i h)) * mW' * (Cm * Two) * T := by ring
open scoped Classical in
theorem sum_col_chainEdgeCoef_le (hq: 0 < q) (hq₁: q < 1) (hd₀: 0 < d₀) (hY: 1 ≤ Y)
    (hU : 0 < d₀ * Y * d.Hm) (hL : 0 < Real.log x)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, ∀ p ∈ band x (d.a i), 1 / 2 ≤ primeMass x d p)
    (hν : ∀ p, 0 ≤ primeWeight q x d N p)
    (hνpos : ∀ i, ∀ p ∈ band x (d.a i), 0 < primeWeight q x d N p)
    (hνi : ∀ i, ∑ p ∈ band x (d.a i), primeWeight q x d N p ≤ 4)
    (s' : ChainState x d Y d₀ u v r B) :
    ∑ s, ∑ c ∈ edgeChoices x d Y d₀ u v r with chainEdgeOut x d Y d₀ u v r B s c = s',
        chainMeasure q x d Y d₀ u v r B N s * ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N s c‖ ≤
      3 ^ K * (B + 4) ^ K * (16 * (1 + 52 * Real.log x ^ (3 * A₀))) *
        chainMeasure q x d Y d₀ u v r B N s' := by
  classical
  set r₀ := (((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 with hr₀
  set Kz := 16 * (1 + 52 * Real.log x ^ (3 * A₀)) with hKz
  have hr0 : 0 ≤ r₀ := by positivity
  have hμ0 : ∀ s : ChainState x d Y d₀ u v r B, 0 ≤ chainMeasure q x d Y d₀ u v r B N s :=
    fun s => mul_nonneg (prod_nonneg fun i _ => prod_nonneg fun h _ => hν _)
      (memWeight_nonneg (fun xp => hν _) _)
  let Dp : (Fin K → Equiv.Perm (Fin (padCount x + 1))) → ℕ :=
    fun σ' => ∏ i, ∏ h : Fin (padCount x), s'.2.1.1 i ((σ' i).symm h.castSucc)
  let ap : (Fin K → Equiv.Perm (Fin (padCount x + 1))) → ℕ :=
    fun σ' => ∏ i, s'.2.1.1 i ((σ' i).symm (Fin.last _))
  let F : (Fin K → Equiv.Perm (Fin (padCount x + 1))) ×
      (Fin K → Equiv.Perm (Fin (padCount x + 1))) × (Fin K → Bool × Bool × ℕ) ×
        ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) → ℝ := fun y =>
    chainMeasure q x d Y d₀ u v r B N s' * r₀ *
      (∏ i, colFactor q x d N s'.2.2.1 (y.2.2.1 i).1 (y.2.2.1 i).2.1 (y.2.2.1 i).2.2) *
      crudeKernel A₀ x Y (Dp y.2.1) (∏ i, (y.2.2.1 i).2.2) (ap y.2.1)
        (y.2.2.2.1.1 * s'.1.1.2 - y.2.2.2.1.2 * s'.1.1.1)
  let φ : ChainState x d Y d₀ u v r B × EdgeChoice x d Y d₀ u v r →
      (Fin K → Equiv.Perm (Fin (padCount x + 1))) ×
        (Fin K → Equiv.Perm (Fin (padCount x + 1))) × (Fin K → Bool × Bool × ℕ) ×
          ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) := fun p =>
    (p.2.1, p.2.2.2.2.2, fun i => (decide (i ∈ p.2.2.1), (p.2.2.2.2.1 i).2,
      edgeSrc p.1 p.2 i (Fin.last _)), p.1.1)
  let A := ((univ ×ˢ edgeChoices x d Y d₀ u v r).filter fun p =>
      chainEdgeOut x d Y d₀ u v r B p.1 p.2 = s').filter fun p =>
    EdgeValid x d Y d₀ u v r B p.1 p.2
  let Params := (univ : Finset (Fin K → Equiv.Perm (Fin (padCount x + 1)))) ×ˢ
    (univ : Finset (Fin K → Equiv.Perm (Fin (padCount x + 1)))) ×ˢ
      Fintype.piFinset (fun i => (univ : Finset Bool) ×ˢ (univ : Finset Bool) ×ˢ
        band x (d.a i)) ×ˢ (univ : Finset ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r))
  have hcolF0 : ∀ st f b, 0 ≤ colFactor q x d N s'.2.2.1 st f b := fun st f b =>
    mul_nonneg (by split_ifs; exacts [primeMult_nonneg _ _, hν _]) (by split_ifs <;> norm_num)
  have hF0 : ∀ y, 0 ≤ F y := fun y =>
    mul_nonneg (mul_nonneg (mul_nonneg (hμ0 s') hr0) (prod_nonneg fun i _ => hcolF0 _ _ _))
      (crudeKernel_nonneg _ _ _ _ _ _ _)
  have hfacts : ∀ p ∈ A, p.2 ∈ edgeChoices x d Y d₀ u v r ∧ EdgeValid x d Y d₀ u v r B p.1 p.2 ∧
      s'.1 = p.2.2.2.1 ∧ s'.2.1.1 = edgeTgt p.1 p.2 ∧ s'.2.2.1 = edgeMem p.1 p.2 := by
    intro p hp
    simp only [A, mem_filter, mem_product, mem_univ, true_and] at hp
    obtain ⟨⟨hc, hout⟩, hv⟩ := hp
    have he := hout.symm.trans (chainEdgeOut_of_valid hv)
    exact ⟨hc, hv, congrArg (fun t => t.1) he, congrArg (fun t => t.2.1.1) he,
      congrArg (fun t => t.2.2.1) he⟩
  have hinj : Set.InjOn φ A := by
    rintro ⟨s₁, c₁⟩ hp₁ ⟨s₂, c₂⟩ hp₂ h
    obtain ⟨hc₁, hv₁, hz₁, htgt₁, hmem₁⟩ : c₁ ∈ edgeChoices x d Y d₀ u v r ∧
        EdgeValid x d Y d₀ u v r B s₁ c₁ ∧ s'.1 = c₁.2.2.1 ∧ s'.2.1.1 = edgeTgt s₁ c₁ ∧
          s'.2.2.1 = edgeMem s₁ c₁ := hfacts _ hp₁
    obtain ⟨-, hv₂, hz₂, htgt₂, hmem₂⟩ : c₂ ∈ edgeChoices x d Y d₀ u v r ∧
        EdgeValid x d Y d₀ u v r B s₂ c₂ ∧ s'.1 = c₂.2.2.1 ∧ s'.2.1.1 = edgeTgt s₂ c₂ ∧
          s'.2.2.1 = edgeMem s₂ c₂ := hfacts _ hp₂
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨hσ, hσ', htr, hz⟩ := h
    have htr' := fun i => congrFun htr i
    simp only [Prod.mk.injEq] at htr'
    have hst : c₁.2.1 = c₂.2.1 := Finset.ext fun i => by simpa using (htr' i).1
    have hb : ∀ i, edgeSrc s₁ c₁ i (Fin.last _) = edgeSrc s₂ c₂ i (Fin.last _) :=
      fun i => (htr' i).2.2
    have htgt : edgeTgt s₁ c₁ = edgeTgt s₂ c₂ := htgt₁.symm.trans htgt₂
    have hlab : c₁.2.2.2.1 = c₂.2.2.2.1 := funext fun i => Prod.ext
      (by rw [label_eq_tgt s₁ c₁, label_eq_tgt s₂ c₂, htgt, hσ']) (htr' i).2.1
    have hc : c₁ = c₂ :=
      Prod.ext hσ (Prod.ext hst (Prod.ext (hz₁.symm.trans hz₂) (Prod.ext hlab hσ')))
    subst hc
    have hact : s₁.2.1.1 = s₂.2.1.1 := by
      funext i h
      have key : ∀ s : ChainState x d Y d₀ u v r B,
          s.2.1.1 i h = edgeSrc s c₁ i ((c₁.1 i).symm h) := fun s => by
        simp only [edgeSrc, Equiv.apply_symm_apply]
      rw [key s₁, key s₂]
      by_cases hl : (c₁.1 i).symm h = Fin.last _
      · rw [hl]
        exact hb i
      · rw [edgeSrc_eq_tgt s₁ c₁ i hl, edgeSrc_eq_tgt s₂ c₁ i hl, htgt]
    have hS : ∀ xp, s₁.2.2.1 xp = s₂.2.2.1 xp := by
      intro xp
      have h₁ := congrFun (hmem₁.symm.trans hmem₂) xp
      have hQ : (c₁.2.1.filter fun i => edgeStored s₁ c₁ i = xp.1) =
          (c₁.2.1.filter fun i => edgeStored s₂ c₁ i = xp.1) :=
        filter_congr fun i _ => by simp only [edgeStored, hb i, hz]
      simp only [edgeMem, hQ] at h₁
      have hP₁ := card_promoted_le hdisj hc₁ hv₁ xp
      have hP₂ := card_promoted_le hdisj hc₁ hv₂ xp
      omega
    exact Prod.ext (Prod.ext hz (Prod.ext (Subtype.ext hact) (Subtype.ext (funext hS)))) rfl
  have hpt : ∀ p ∈ A, chainMeasure q x d Y d₀ u v r B N p.1 *
      ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N p.1 p.2‖ ≤ F (φ p) := by
    rintro ⟨s, c⟩ hp
    obtain ⟨hc, hv, hz, htgt, hmem⟩ : c ∈ edgeChoices x d Y d₀ u v r ∧
        EdgeValid x d Y d₀ u v r B s c ∧ s'.1 = c.2.2.1 ∧ s'.2.1.1 = edgeTgt s c ∧
          s'.2.2.1 = edgeMem s c := hfacts _ hp
    have hD : edgePad s c = Dp c.2.2.2.2 := by
      rw [edgePad_eq_tgt]
      simp only [Dp, htgt]
    have ha : ∏ i, (c.2.2.2.1 i).1 = ap c.2.2.2.2 := by
      simp only [ap, htgt]
      exact prod_congr rfl fun i _ => label_eq_tgt s c i
    have hdet : edgeDet s c = s.1.1.1 * s'.1.1.2 - s.1.1.2 * s'.1.1.1 := by
      rw [hz]
      rfl
    have hμ' : chainMeasure q x d Y d₀ u v r B N s' =
        (∏ i, ∏ h, primeWeight q x d N (edgeTgt s c i h)) *
          memWeight (fun xp : Particle x d => primeWeight q x d N xp.1.1) (edgeMem s c) := by
      rw [chainMeasure, htgt, hmem]
    have hw := crudeWeight_le_col hdisj hV hν hνpos hc hv
    rw [← hμ', ← hmem] at hw
    calc chainMeasure q x d Y d₀ u v r B N s * ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N s c‖
        ≤ chainMeasure q x d Y d₀ u v r B N s *
            (r₀ * crudeWeight q x d Y d₀ u v r B N s c *
              crudeKernel A₀ x Y (edgePad s c) (∏ i, edgeSrc s c i (Fin.last _))
                (∏ i, (c.2.2.2.1 i).1) (edgeDet s c)) :=
          mul_le_mul_of_nonneg_left (norm_chainEdgeCoef_le_crude hq hq₁ hd₀ hν s c) (hμ0 s)
      _ = r₀ * (chainMeasure q x d Y d₀ u v r B N s * crudeWeight q x d Y d₀ u v r B N s c) *
            crudeKernel A₀ x Y (Dp c.2.2.2.2) (∏ i, edgeSrc s c i (Fin.last _))
              (ap c.2.2.2.2) (s.1.1.1 * s'.1.1.2 - s.1.1.2 * s'.1.1.1) := by
          rw [hD, ha, hdet]
          ring
      _ ≤ r₀ * (chainMeasure q x d Y d₀ u v r B N s' *
            ∏ i, colFactor q x d N s'.2.2.1 (decide (i ∈ c.2.1)) (c.2.2.2.1 i).2
              (edgeSrc s c i (Fin.last _))) *
            crudeKernel A₀ x Y (Dp c.2.2.2.2) (∏ i, edgeSrc s c i (Fin.last _))
              (ap c.2.2.2.2) (s.1.1.1 * s'.1.1.2 - s.1.1.2 * s'.1.1.1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hr0)
            (crudeKernel_nonneg _ _ _ _ _ _ _)
      _ = F (φ (s, c)) := by
          simp only [F, φ]
          ring
  have himage : A.image φ ⊆ Params := by
    intro y hy
    obtain ⟨⟨s, c⟩, -, rfl⟩ := mem_image.1 hy
    simp only [Params, φ, mem_product, mem_univ, true_and, and_true, Fintype.mem_piFinset]
    exact fun i => mem_band_edgeSrc s c i (Fin.last _)
  have hDp : ∀ σ', 0 < Dp σ' := fun σ' =>
    prod_pos fun i _ => prod_pos fun h _ =>
      (TypeII.band_prime (mem_band_of_mem_lists s'.2.1.2 i _)).pos
  have hgroup : ∀ i, ∑ t ∈ (univ : Finset Bool) ×ˢ (univ : Finset Bool) ×ˢ band x (d.a i),
      colFactor q x d N s'.2.2.1 t.1 t.2.1 t.2.2 ≤ 3 * (B + 4) := by
    intro i
    have h₁ := sum_primeMult_le s'.2.2.1 (band x (d.a i))
    have h₂ : (memSize s'.2.2.1 : ℝ) ≤ B := by exact_mod_cast mem_memStates.1 s'.2.2.2
    have h₃ := hνi i
    rw [sum_product, Fintype.sum_bool, sum_product, sum_product, Fintype.sum_bool,
      Fintype.sum_bool]
    simp only [colFactor, ↓reduceIte, Bool.false_eq_true, ← sum_mul]
    linarith
  have hparams : ∑ y ∈ Params, F y ≤
      3 ^ K * (B + 4) ^ K * Kz * chainMeasure q x d Y d₀ u v r B N s' := by
    have hinner : ∀ σ σ', ∑ tr ∈ Fintype.piFinset (fun i => (univ : Finset Bool) ×ˢ
        (univ : Finset Bool) ×ˢ band x (d.a i)),
        ∑ z : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r), F (σ, σ', tr, z) ≤
          chainMeasure q x d Y d₀ u v r B N s' * r₀ * (Kz * (3 * (B + 4)) ^ K) := by
      intro σ σ'
      calc ∑ tr ∈ Fintype.piFinset (fun i => (univ : Finset Bool) ×ˢ
            (univ : Finset Bool) ×ˢ band x (d.a i)),
            ∑ z : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r), F (σ, σ', tr, z)
          ≤ ∑ tr ∈ Fintype.piFinset (fun i => (univ : Finset Bool) ×ˢ
              (univ : Finset Bool) ×ˢ band x (d.a i)),
              chainMeasure q x d Y d₀ u v r B N s' * r₀ *
                (∏ i, colFactor q x d N s'.2.2.1 (tr i).1 (tr i).2.1 (tr i).2.2) * Kz := by
            refine sum_le_sum fun tr _ => ?_
            simp only [F, ← mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_crudeKernel_le' A₀ hL hY hU s'.1.2 (hDp σ') _ _)
              (mul_nonneg (mul_nonneg (hμ0 s') hr0) (prod_nonneg fun i _ => hcolF0 _ _ _))
        _ = chainMeasure q x d Y d₀ u v r B N s' * r₀ * Kz *
              ∏ i, ∑ t ∈ (univ : Finset Bool) ×ˢ (univ : Finset Bool) ×ˢ band x (d.a i),
                colFactor q x d N s'.2.2.1 t.1 t.2.1 t.2.2 := by
            rw [prod_univ_sum, mul_sum]
            exact sum_congr rfl fun tr _ => by ring
        _ ≤ chainMeasure q x d Y d₀ u v r B N s' * r₀ * Kz * ∏ _i : Fin K, (3 * ((B : ℝ) + 4)) :=
            mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => sum_nonneg fun t _ =>
              hcolF0 _ _ _) fun i _ => hgroup i)
              (mul_nonneg (mul_nonneg (hμ0 s') hr0) (by positivity))
        _ = chainMeasure q x d Y d₀ u v r B N s' * r₀ * (Kz * (3 * (B + 4)) ^ K) := by
            rw [prod_const, card_univ, Fintype.card_fin]
            ring
    have hcard : (Fintype.card (Fin K → Equiv.Perm (Fin (padCount x + 1))) : ℝ) =
        (((padCount x + 1).factorial ^ K : ℕ) : ℝ) := by
      simp [Fintype.card_perm]
    have hf : (((padCount x + 1).factorial ^ K : ℕ) : ℝ) ≠ 0 := by positivity
    calc ∑ y ∈ Params, F y
        = ∑ σ : Fin K → Equiv.Perm (Fin (padCount x + 1)),
            ∑ σ' : Fin K → Equiv.Perm (Fin (padCount x + 1)),
              ∑ tr ∈ Fintype.piFinset (fun i => (univ : Finset Bool) ×ˢ
                (univ : Finset Bool) ×ˢ band x (d.a i)),
                ∑ z : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r), F (σ, σ', tr, z) := by
          simp only [Params, sum_product]
      _ ≤ ∑ _σ : Fin K → Equiv.Perm (Fin (padCount x + 1)),
            ∑ _σ' : Fin K → Equiv.Perm (Fin (padCount x + 1)),
              chainMeasure q x d Y d₀ u v r B N s' * r₀ * (Kz * (3 * (B + 4)) ^ K) :=
          sum_le_sum fun σ _ => sum_le_sum fun σ' _ => hinner σ σ'
      _ = 3 ^ K * (B + 4) ^ K * Kz * chainMeasure q x d Y d₀ u v r B N s' := by
          simp only [sum_const, card_univ, nsmul_eq_mul, hcard, hr₀, mul_pow]
          field_simp
  calc ∑ s, ∑ c ∈ edgeChoices x d Y d₀ u v r with chainEdgeOut x d Y d₀ u v r B s c = s',
        chainMeasure q x d Y d₀ u v r B N s * ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N s c‖
      = ∑ p ∈ A, chainMeasure q x d Y d₀ u v r B N p.1 *
          ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N p.1 p.2‖ := by
        have hne : ∀ p ∈ (univ ×ˢ edgeChoices x d Y d₀ u v r).filter
            (fun p => chainEdgeOut x d Y d₀ u v r B p.1 p.2 = s'),
            chainMeasure q x d Y d₀ u v r B N p.1 *
              ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N p.1 p.2‖ ≠ 0 →
            EdgeValid x d Y d₀ u v r B p.1 p.2 := by
          intro p _ h
          by_contra hnv
          apply h
          rw [chainEdgeCoef, ite_eq_right hnv, norm_zero, mul_zero]
        simp only [A]
        rw [sum_filter_of_ne hne, sum_filter, sum_product]
        simp only [sum_filter]
        congr! 3
    _ ≤ ∑ p ∈ A, F (φ p) := sum_le_sum hpt
    _ = ∑ y ∈ A.image φ, F y := (sum_image hinj).symm
    _ ≤ ∑ y ∈ Params, F y := sum_le_sum_of_subset_of_nonneg himage fun y _ _ => hF0 y
    _ ≤ _ := hparams
end Col
section Assembly
variable {q A₀ x: ℝ} {d: Data K} {Y d₀ u v r: ℝ} {B N: ℕ}
theorem normLe_edgeChoiceOp (hq: 0 < q) (hq₁: q < 1) (hd₀: 0 < d₀) (hY: 1 ≤ Y)
    (hU : 0 < d₀ * Y * d.Hm) (hL : 0 < Real.log x)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, ∀ p ∈ band x (d.a i), 1 / 2 ≤ primeMass x d p)
    (hν : ∀ p, 0 ≤ primeWeight q x d N p)
    (hνpos : ∀ i, ∀ p ∈ band x (d.a i), 0 < primeWeight q x d N p)
    (hνi : ∀ i, ∑ p ∈ band x (d.a i), primeWeight q x d N p ≤ 4)
    {a : ChainState x d Y d₀ u v r B → EdgeChoice x d Y d₀ u v r → ℂ}
    (ha : ∀ s c, ‖a s c‖ ≤ ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N s c‖) :
    NormLe (fun s => chainMeasure q x d Y d₀ u v r B N s)
      (fun s => chainMeasure q x d Y d₀ u v r B N s)
      (choiceOp (edgeChoices x d Y d₀ u v r) a (chainEdgeOut x d Y d₀ u v r B))
      (Real.sqrt ((2 ^ K * (2 * B + 4) ^ K * (16 * (1 + 52 * Real.log x ^ (3 * A₀)))) *
        (3 ^ K * (B + 4) ^ K * (16 * (1 + 52 * Real.log x ^ (3 * A₀)))))) := by
  classical
  have hκ : 0 ≤ 16 * (1 + 52 * Real.log x ^ (3 * A₀)) := by positivity
  have hμ0 : ∀ s : ChainState x d Y d₀ u v r B, 0 ≤ chainMeasure q x d Y d₀ u v r B N s :=
    fun s => mul_nonneg (prod_nonneg fun i _ => prod_nonneg fun h _ => hν _)
      (memWeight_nonneg (fun xp => hν _) _)
  refine normLe_choiceOp (h := fun _ => 1) (h' := fun _ => 1) (by positivity) (by positivity)
    hμ0 (fun _ => one_pos) (fun s => ?_) (fun s' => ?_)
  ·
    simp only [mul_one]
    exact (sum_le_sum fun c _ => ha s c).trans
      (sum_norm_chainEdgeCoef_le hq hq₁ hd₀ hY hU hL hν hνi hV s)
  ·
    simp only [mul_one]
    refine le_trans (le_of_eq ?_) ((sum_le_sum fun s _ => sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (ha s c) (hμ0 s)).trans
        (sum_col_chainEdgeCoef_le (A₀ := A₀) hq hq₁ hd₀ hY hU hL hdisj hV hν hνpos hνi s'))
    congr! 3
private theorem dampDefect_mem_Icc' (hq: 0 < q) (hq₁: q < 1) (N j: ℕ) :
    0 ≤ dampDefect q N j ∧ dampDefect q N j ≤ 1 := by
  have hs : Real.sqrt q ≤ 1 := Real.sqrt_le_one.2 hq₁.le
  unfold dampDefect
  split_ifs <;> constructor <;> linarith [Real.sqrt_nonneg q]
private theorem half_le_baseline' (hq: 0 < q) (hq₁: q < 1) {N p: ℕ}
    (hp : 2 * N + 1 ≤ p) : 1 / 2 ≤ baseline q N p := by
  have hp1 : (0 : ℝ) < p + 1 := by positivity
  have hNp : 2 * ((N : ℝ) + 1) ≤ p + 1 := by exact_mod_cast (show 2 * (N + 1) ≤ p + 1 by omega)
  have hsum : ∑ j ∈ range (N + 1), dampDefect q N j ≤ (N : ℝ) + 1 :=
    calc ∑ j ∈ range (N + 1), dampDefect q N j ≤ ∑ _j ∈ range (N + 1), (1 : ℝ) :=
          sum_le_sum fun j _ => (dampDefect_mem_Icc' hq hq₁ N j).2
      _ = (N : ℝ) + 1 := by simp
  have h₁ : ((p : ℝ) + 1)⁻¹ * ∑ j ∈ range (N + 1), dampDefect q N j ≤ 1 / 2 := by
    rw [inv_mul_le_iff₀ hp1]
    linarith
  unfold baseline
  linarith
private theorem eventually_two_mul_add_one_le' {C CX alo ahi g: ℝ} (halo: 1 / 10 < alo) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d →
      ∀ p ∈ bandPrimes x d, 2 * (2 * momentPower x) + 1 ≤ p := by
  have hL := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop
  filter_upwards [eventually_rpow_lt_of_mem_band (by linarith : 0 < alo) 1,
    hL.eventually_ge_atTop 8, Real.tendsto_log_atTop.eventually_gt_atTop 0]
    with x hbig hs8 hL0 d hd p hp
  obtain ⟨i, -, hpi⟩ := mem_biUnion.1 hp
  have hLp := hbig (d.a i) (hd.window i).1 p hpi
  rw [Real.rpow_one] at hLp
  set s := Real.log x ^ (1 / 2 : ℝ) with hs
  have hs8' : 8 ≤ s := hs8
  have hss : s * s = Real.log x := by
    rw [hs, ← Real.rpow_add hL0]
    norm_num
  have hR : (momentPower x : ℝ) < s / 2 + 1 := by
    unfold momentPower
    exact Nat.ceil_lt_add_one (by linarith)
  have h8 : 8 * s ≤ s * s := mul_le_mul_of_nonneg_right hs8' (by linarith)
  have : ((2 * (2 * momentPower x) + 1 : ℕ) : ℝ) < p := by
    push_cast
    linarith
  exact_mod_cast this.le
theorem exists_edgeChoiceOp_normLe {q C CX alo ahi g: ℝ} (A₀: ℝ) (hq: 0 < q) (hq₁: q < 1)
    (halo : 1 / 10 < alo) (hg : 0 < g) :
    ∃ Ce : ℝ, ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d →
      ∀ (Y d₀ u v r : ℝ) (B : ℕ), 1 ≤ Y → 0 < d₀ → (B : ℝ) ≤ Real.log x ^ 3 →
      ∀ a : ChainState x d Y d₀ u v r B → EdgeChoice x d Y d₀ u v r → ℂ,
        (∀ s c, ‖a s c‖ ≤
          ‖chainEdgeCoef q A₀ x d Y d₀ u v r B (2 * momentPower x) s c‖) →
        NormLe (fun s => chainMeasure q x d Y d₀ u v r B (2 * momentPower x) s)
          (fun s => chainMeasure q x d Y d₀ u v r B (2 * momentPower x) s)
          (choiceOp (edgeChoices x d Y d₀ u v r) a (chainEdgeOut x d Y d₀ u v r B))
          (Real.log x ^ Ce) := by
  set A := max A₀ 0 with hA
  set c₀ : ℝ := 180 ^ K * 848 ^ 2 with hc₀
  have hc₀1 : 1 ≤ c₀ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (by norm_num)
  refine ⟨3 * K + 3 * A + 1, ?_⟩
  filter_upwards [eventually_harmonicMass_band halo.le, eventually_band_disjoint hg,
    eventually_two_mul_add_one_le' halo, Real.tendsto_log_atTop.eventually_ge_atTop c₀,
    eventually_gt_atTop 0] with x hV hdisj hbig hLc hx d hd Y d₀ u v r B hY hd₀ hB a ha
  set N := 2 * momentPower x with hN
  set L := Real.log x with hLdef
  have hL1 : 1 ≤ L := hc₀1.trans hLc
  have hL0 : 0 < L := by linarith
  have hV₀ : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)) := fun i => (hV _ (hd.window i).1).1
  have hV₁ : ∀ i, harmonicMass (band x (d.a i)) ≤ 1 := fun i => (hV _ (hd.window i).1).2
  have hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p :=
    fun p hp => half_le_baseline' hq hq₁ (hbig d hd p hp)
  have hdisj' : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdisj _ _ (hd.gap i j h)
    · exact (hdisj _ _ (hd.gap j i h)).symm
  have hHm : 0 < d.Hm := (Real.rpow_pos_of_pos hx _).trans_le hd.Hm_ge
  have hU : 0 < d₀ * Y * d.Hm := by positivity
  have hnorm := normLe_edgeChoiceOp (A₀ := A₀) hq hq₁ hd₀ hY hU hL0 hdisj'
    (fun i p hp => half_le_primeMass' hV₀ hp) (primeWeight_nonneg' hb)
    (fun i p hp => (primeWeight_pos_le hV₀ hb hp).1)
    (sum_primeWeight_band_le hV₀ hV₁ hb) ha
  have hLA : L ^ (3 * A₀) ≤ L ^ (3 * A) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hA]; linarith [le_max_left A₀ 0])
  have hLA1 : 1 ≤ L ^ (3 * A) := Real.one_le_rpow hL1 (by rw [hA]; linarith [le_max_right A₀ 0])
  have hκ : 16 * (1 + 52 * L ^ (3 * A₀)) ≤ 848 * L ^ (3 * A) := by linarith
  have hκ0 : 0 ≤ 16 * (1 + 52 * L ^ (3 * A₀)) := by positivity
  have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hR : 2 ^ K * (2 * (B : ℝ) + 4) ^ K * (16 * (1 + 52 * L ^ (3 * A₀))) ≤
      2 ^ K * (6 * L ^ 3) ^ K * (848 * L ^ (3 * A)) := by
    gcongr
    linarith
  have hC : 3 ^ K * ((B : ℝ) + 4) ^ K * (16 * (1 + 52 * L ^ (3 * A₀))) ≤
      3 ^ K * (5 * L ^ 3) ^ K * (848 * L ^ (3 * A)) := by
    gcongr
    linarith
  have hpow : L ^ (3 * (K : ℝ) + 3 * A + 1) = (L ^ 3) ^ K * L ^ (3 * A) * L := by
    rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one, ← pow_mul,
      show 3 * (K : ℝ) = ((3 * K : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hfin : (2 ^ K * (2 * (B : ℝ) + 4) ^ K * (16 * (1 + 52 * L ^ (3 * A₀)))) *
      (3 ^ K * ((B : ℝ) + 4) ^ K * (16 * (1 + 52 * L ^ (3 * A₀)))) ≤
        (L ^ (3 * (K : ℝ) + 3 * A + 1)) ^ 2 := by
    calc (2 ^ K * (2 * (B : ℝ) + 4) ^ K * (16 * (1 + 52 * L ^ (3 * A₀)))) *
          (3 ^ K * ((B : ℝ) + 4) ^ K * (16 * (1 + 52 * L ^ (3 * A₀))))
        ≤ (2 ^ K * (6 * L ^ 3) ^ K * (848 * L ^ (3 * A))) *
            (3 ^ K * (5 * L ^ 3) ^ K * (848 * L ^ (3 * A))) :=
          mul_le_mul hR hC (by positivity) (by positivity)
      _ = c₀ * ((L ^ 3) ^ K * L ^ (3 * A)) ^ 2 := by
          rw [hc₀, mul_pow, mul_pow, show (180 : ℝ) = 2 * 6 * 3 * 5 by norm_num, mul_pow,
            mul_pow, mul_pow]
          ring
      _ ≤ L ^ 2 * ((L ^ 3) ^ K * L ^ (3 * A)) ^ 2 := by
          gcongr
          calc c₀ ≤ L := hLc
            _ ≤ L ^ 2 := by
                rw [sq]
                exact le_mul_of_one_le_left hL0.le hL1
      _ = (L ^ (3 * (K : ℝ) + 3 * A + 1)) ^ 2 := by rw [hpow]; ring
  intro f
  refine (hnorm f).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · rw [Real.sq_sqrt (mul_nonneg (by positivity) (by positivity))]
    exact hfin
  · exact sum_nonneg fun s _ => mul_nonneg (mul_nonneg
      (prod_nonneg fun i _ => prod_nonneg fun h _ => primeWeight_nonneg' hb _)
      (memWeight_nonneg (fun xp => primeWeight_nonneg' hb _) _)) (sq_nonneg _)
end Assembly
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset
variable {K: ℕ}
def boxRoots (U V a₁ b₁ a₂ b₂ a₃ b₃: ℝ): Finset (ℕ × ℕ) :=
  (Icc ⌈a₁ * U⌉₊ ⌊b₁ * U⌋₊ ×ˢ Icc ⌈a₂ * V⌉₊ ⌊b₂ * V⌋₊).filter fun P =>
    Nat.Coprime P.1 P.2 ∧ (P.1 : ℝ) < b₁ * U ∧ (P.2 : ℝ) < b₂ * V ∧
      a₃ ≤ (rootC P.1 P.2 : ℝ) / P.1 ∧ (rootC P.1 P.2 : ℝ) / P.1 < b₃
def RootEquidist (K: ℕ) (C₀: ℝ): Prop :=
  ∀ (x : ℝ) (d : Data K) (U V : ℝ), 2 ≤ U → 2 ≤ V →
    ∀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ, 1 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ 16 → 1 ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ 2 →
      0 ≤ a₃ → a₃ ≤ b₃ → b₃ ≤ 1 →
    ∀ P : Finset ℕ, P ⊆ bandPrimes x d → ∀ (G : (ℕ → ℕ) → ℂ) (M : ℝ),
      (∀ ℓ ℓ' : ℕ → ℕ, (∀ p ∈ P, ℓ p = ℓ' p) → G ℓ = G ℓ') → (∀ ℓ, ‖G ℓ‖ ≤ M) →
      ‖∑ P₀ ∈ boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃, G (rootLines P₀) -
          ((primitiveDensity * U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) : ℝ) : ℂ) *
            lineAverage x d G‖ ≤
        M * (∏ p ∈ P, (p : ℝ)) ^ 6 * (C₀ * U * V * min U V ^ (-(1 / 5 : ℝ)))
theorem lineOf_val_eq {S p: ℕ} [NeZero S] (hp: p ∣ S) (u c: ℕ) :
    lineOf p ((((c : ZMod S).val : ℕ) : ℤ), -(((u : ZMod S).val : ℕ) : ℤ)) =
      lineOf p ((c : ℤ), -(u : ℤ)) := by
  simp only [lineOf, Int.cast_natCast, Int.cast_neg]
  simp only [ZMod.natCast_val, ZMod.cast_natCast hp]
theorem card_SL_le (S: ℕ) [NeZero S] :
    (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) : ℝ) ≤ (S : ℝ) ^ 4 := by
  have h := Fintype.card_le_of_injective _
    (Subtype.val_injective (p := fun A : Matrix (Fin 2) (Fin 2) (ZMod S) => A.det = 1))
  have hcard : Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod S)) = S ^ 4 := by
    rw [Fintype.card_eq_nat_card]
    simp [Matrix, ← pow_mul]
  exact_mod_cast h.trans hcard.le
theorem exists_rootEquidist (K: ℕ): ∃ C₀: ℝ, 0 ≤ C₀ ∧ RootEquidist K C₀ := by
  obtain ⟨C, hC⟩ := abs_rootCount_sub_le
  refine ⟨max C 0, le_max_right _ _, fun x d U V hU hV a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hab₁ hb₁ ha₂ hab₂
    hb₂ ha₃ hab₃ hb₃ P hP G M hG hM => ?_⟩
  classical
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => by
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 (hP hp)
    exact prime_of_mem_band hi
  set S := ∏ p ∈ P, p with hS
  have : NeZero S := ⟨prod_ne_zero_iff.2 fun p hp => (hPp p hp).ne_zero⟩
  have hSsq : Squarefree S := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.1
      ((Nat.coprime_primes (hPp p hp) (hPp q hq)).2 hpq))
    fun p hp => (hPp p hp).prime.squarefree
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set mat : ℕ × ℕ → Matrix (Fin 2) (Fin 2) (ZMod S) := fun P₀ =>
    !![(P₀.1 : ZMod S), (rootC P₀.1 P₀.2 : ZMod S); (P₀.2 : ZMod S),
      (rootD P₀.1 P₀.2 : ZMod S)]
  set cls : ℕ × ℕ → Matrix.SpecialLinearGroup (Fin 2) (ZMod S) := fun P₀ =>
    if h : (mat P₀).det = 1 then ⟨mat P₀, h⟩ else 1
  have hdet : ∀ P₀ ∈ boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃, (mat P₀).det = 1 := by
    intro P₀ hP₀
    obtain ⟨hbox, hco, -⟩ := mem_filter.1 hP₀
    have h₁ : ⌈a₁ * U⌉₊ ≤ P₀.1 := (mem_Icc.1 (mem_product.1 hbox).1).1
    have h₂ : 0 < ⌈a₁ * U⌉₊ := Nat.ceil_pos.2 (by nlinarith)
    exact RootResidue.det_root_matrix (h₂.trans_le h₁) hco
  have hcls : ∀ P₀ ∈ boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃, (cls P₀).1 = mat P₀ := fun P₀ hP₀ => by
    simp only [cls, hdet P₀ hP₀, ↓reduceDIte]
  have hlines : ∀ P₀ ∈ boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃,
      G (rootLines P₀) = G (fun p => matLine p (cls P₀).1) := fun P₀ hP₀ =>
    hG _ _ fun p hp => by
      rw [hcls P₀ hP₀, rootLines, matLine, ← lineOf_val_eq (dvd_prod_of_mem (fun p => p) hp)]
      rfl
  have hsum : ∑ P₀ ∈ boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃, G (rootLines P₀) =
      ∑ g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S),
        (rootCount U V a₁ b₁ a₂ b₂ a₃ b₃ S g₀ : ℂ) * G (fun p => matLine p g₀.1) := by
    rw [sum_congr rfl hlines, ← sum_fiberwise_of_maps_to (t := univ) (g := cls)
      fun _ _ => mem_univ _]
    refine sum_congr rfl fun g₀ _ => ?_
    rw [sum_congr rfl fun P₀ hP₀ => by rw [(mem_filter.1 hP₀).2], sum_const, nsmul_eq_mul]
    refine congrArg (fun n : ℕ => (n : ℂ) * G (fun p => matLine p g₀.1)) ?_
    rw [rootCount, boxRoots, filter_filter]
    refine congrArg card (filter_congr fun P₀ hP₀ => ?_)
    constructor
    · rintro ⟨hQ, hg⟩
      have hP₀' : P₀ ∈ boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃ := mem_filter.2 ⟨hP₀, hQ⟩
      exact ⟨hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1, hQ.2.2.2.2, by rw [← hg, hcls P₀ hP₀']⟩
    · rintro ⟨h₁, h₂, h₃, h₄, h₅, hg⟩
      have hP₀' : P₀ ∈ boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃ :=
        mem_filter.2 ⟨hP₀, h₁, h₂, h₃, h₄, h₅⟩
      exact ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, Subtype.ext ((hcls P₀ hP₀').trans hg)⟩
  have hmain := average_matLine_eq_lineAverage x d hP S rfl G hG
  have hdiff : ∑ P₀ ∈ boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃, G (rootLines P₀) -
      ((primitiveDensity * U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) : ℝ) : ℂ) *
        lineAverage x d G =
      ∑ g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S),
        (((rootCount U V a₁ b₁ a₂ b₂ a₃ b₃ S g₀ : ℝ) -
          primitiveDensity * U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) /
            Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) : ℝ) : ℂ) *
          G (fun p => matLine p g₀.1) := by
    rw [hsum, ← hmain, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun g₀ _ => ?_
    push_cast
    ring
  set E := max C 0 * U * V * min U V ^ (-(1 / 5 : ℝ))
  have hE : 0 ≤ E := by
    have : 0 ≤ min U V ^ (-(1 / 5 : ℝ)) := Real.rpow_nonneg (by positivity) _
    have : 0 ≤ max C 0 := le_max_right _ _
    positivity
  have hterm : ∀ g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S),
      ‖(((rootCount U V a₁ b₁ a₂ b₂ a₃ b₃ S g₀ : ℝ) -
          primitiveDensity * U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) /
            Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) : ℝ) : ℂ) *
          G (fun p => matLine p g₀.1)‖ ≤ (S : ℝ) ^ 2 * E * M := by
    intro g₀
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul ((hC U V hU hV S hSsq g₀ a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ ha₃
      hab₃ hb₃).trans ?_) (hM _) (norm_nonneg _) (by positivity)
    have : 0 ≤ U * V * (S : ℝ) ^ 2 * min U V ^ (-(1 / 5 : ℝ)) := by
      have : 0 ≤ min U V ^ (-(1 / 5 : ℝ)) := Real.rpow_nonneg (by positivity) _
      positivity
    calc C * U * V * (S : ℝ) ^ 2 * min U V ^ (-(1 / 5 : ℝ))
        = C * (U * V * (S : ℝ) ^ 2 * min U V ^ (-(1 / 5 : ℝ))) := by ring
      _ ≤ max C 0 * (U * V * (S : ℝ) ^ 2 * min U V ^ (-(1 / 5 : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) this
      _ = (S : ℝ) ^ 2 * E := by ring
  have hS4 := card_SL_le S
  have hSR : (∏ p ∈ P, (p : ℝ)) = (S : ℝ) := by rw [hS, Nat.cast_prod]
  rw [hdiff, hSR]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun g₀ _ => hterm g₀).trans ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  have hEM : 0 ≤ E * M := mul_nonneg hE hM0
  have hS2 : 0 ≤ (S : ℝ) ^ 2 := by positivity
  calc (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) : ℝ) * ((S : ℝ) ^ 2 * E * M)
      = (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) : ℝ) * (S : ℝ) ^ 2 *
          (E * M) := by ring
    _ ≤ (S : ℝ) ^ 4 * (S : ℝ) ^ 2 * (E * M) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS4 hS2) hEM
    _ = M * (S : ℝ) ^ 6 * E := by ring
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset
variable {K: ℕ}
def dampMass (x: ℝ) (d: Data K) (act: Finset ℕ) (lam: ℕ → ℕ → ℝ): ℝ :=
  ∑ p ∈ bandPrimes x d \ act, ((p : ℝ) + 1)⁻¹ * ∑ l ∈ range (p + 1), (1 - lam p l)
theorem dampMass_nonneg {x: ℝ} {d: Data K} {act: Finset ℕ} {lam: ℕ → ℕ → ℝ}
    (hlam : ∀ p ∈ bandPrimes x d, ∀ l, lam p l ≤ 1) : 0 ≤ dampMass x d act lam :=
  sum_nonneg fun p hp => mul_nonneg (by positivity)
    (sum_nonneg fun l _ => sub_nonneg.2 (hlam p (mem_sdiff.1 hp).1 l))
theorem lineAverage_ofReal (x: ℝ) (d: Data K) (g: (ℕ → ℕ) → ℝ) :
    lineAverage x d (fun ℓ => (g ℓ : ℂ)) =
      (((lineAssignments x d).card : ℝ)⁻¹ * ∑ ℓ ∈ lineAssignments x d, g ℓ : ℝ) := by
  push_cast [lineAverage]
  rfl
theorem lineAssignments_prod (x: ℝ) (d: Data K) {I: Finset ℕ} (hI: I ⊆ bandPrimes x d)
    (f : ℕ → ℕ → ℝ) :
    ((lineAssignments x d).card : ℝ)⁻¹ * ∑ ℓ ∈ lineAssignments x d, ∏ p ∈ I, f p (ℓ p) =
      ∏ p ∈ I, (((p : ℝ) + 1)⁻¹ * ∑ l ∈ range (p + 1), f p l) := by
  classical
  have h := lineAverage_prod x d fun p l => if p ∈ I then (f p l : ℂ) else 1
  have hl : (fun ℓ : ℕ → ℕ => ∏ p ∈ bandPrimes x d, if p ∈ I then (f p (ℓ p) : ℂ) else 1) =
      fun ℓ => ((∏ p ∈ I, f p (ℓ p) : ℝ) : ℂ) := by
    funext ℓ
    rw [prod_ite_mem, inter_eq_right.2 hI]
    push_cast
    rfl
  have hr : ∏ p ∈ bandPrimes x d,
      (((p : ℂ) + 1)⁻¹ * ∑ l ∈ range (p + 1), if p ∈ I then (f p l : ℂ) else 1) =
        ((∏ p ∈ I, (((p : ℝ) + 1)⁻¹ * ∑ l ∈ range (p + 1), f p l) : ℝ) : ℂ) := by
    have hp1 : ∀ p : ℕ, (p : ℂ) + 1 ≠ 0 := fun p => by exact_mod_cast Nat.succ_ne_zero p
    rw [prod_congr rfl fun (p : ℕ) _ => show ((p : ℂ) + 1)⁻¹ *
        ∑ l ∈ range (p + 1), (if p ∈ I then (f p l : ℂ) else 1) =
          if p ∈ I then ((p : ℂ) + 1)⁻¹ * ∑ l ∈ range (p + 1), (f p l : ℂ) else 1 by
        by_cases hp : p ∈ I <;> simp [hp, hp1], prod_ite_mem, inter_eq_right.2 hI]
    push_cast
    rfl
  rw [hl, hr, lineAverage_ofReal] at h
  exact_mod_cast h
theorem abs_boxRoots_sub_le {C₀: ℝ} (hC₀: 0 ≤ C₀) (hE: RootEquidist K C₀) (x: ℝ)
    (d : Data K) {U V : ℝ} (hU : 2 ≤ U) (hV : 2 ≤ V) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (ha₁ : 1 ≤ a₁)
    (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ 16) (ha₂ : 1 ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ 2)
    (ha₃ : 0 ≤ a₃) (hab₃ : a₃ ≤ b₃) (hb₃ : b₃ ≤ 1) {S : Finset ℕ} (hS : S ⊆ bandPrimes x d)
    (g : (ℕ → ℕ) → ℝ) (hg : ∀ ℓ ℓ' : ℕ → ℕ, (∀ p ∈ S, ℓ p = ℓ' p) → g ℓ = g ℓ')
    (hg₁ : ∀ ℓ, |g ℓ| ≤ 1) {pmax : ℝ} (hpmax₁ : 1 ≤ pmax)
    (hpmax : ∀ p ∈ bandPrimes x d, (p : ℝ) ≤ pmax) {k : ℕ} (hk : S.card ≤ k) :
    |(U * V)⁻¹ * ∑ P₀ ∈ boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃, g (rootLines P₀) -
        primitiveDensity * ((b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃)) *
          (((lineAssignments x d).card : ℝ)⁻¹ * ∑ ℓ ∈ lineAssignments x d, g ℓ)| ≤
      C₀ * pmax ^ (6 * k) * min U V ^ (-(1 / 5 : ℝ)) := by
  have h := hE x d U V hU hV a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ ha₃ hab₃ hb₃ S hS
    (fun ℓ => (g ℓ : ℂ)) 1 (fun ℓ ℓ' h => by rw [hg ℓ ℓ' h])
    (fun ℓ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hg₁ ℓ)
  rw [lineAverage_ofReal] at h
  set L := ((lineAssignments x d).card : ℝ)⁻¹ * ∑ ℓ ∈ lineAssignments x d, g ℓ
  set R₀ := ∑ P₀ ∈ boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃, g (rootLines P₀)
  have hc : ∑ P₀ ∈ boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃, (g (rootLines P₀) : ℂ) -
      ((primitiveDensity * U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) : ℝ) : ℂ) * (L : ℂ) =
        ((R₀ - primitiveDensity * U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) * L : ℝ) : ℂ) := by
    simp only [R₀]
    push_cast
    rfl
  rw [hc, Complex.norm_real, Real.norm_eq_abs] at h
  have hprod : ∏ p ∈ S, (p : ℝ) ≤ pmax ^ k :=
    calc ∏ p ∈ S, (p : ℝ) ≤ ∏ _p ∈ S, pmax :=
          prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun p hp => hpmax p (hS hp)
      _ = pmax ^ S.card := prod_const _
      _ ≤ pmax ^ k := pow_le_pow_right₀ hpmax₁ hk
  have hprod6 : (∏ p ∈ S, (p : ℝ)) ^ 6 ≤ pmax ^ (6 * k) := by
    rw [mul_comm, pow_mul]
    exact pow_le_pow_left₀ (prod_nonneg fun _ _ => Nat.cast_nonneg _) hprod 6
  have hUV : 0 < U * V := by positivity
  have hm : 0 ≤ C₀ * min U V ^ (-(1 / 5 : ℝ)) :=
    mul_nonneg hC₀ (Real.rpow_nonneg (le_min (by linarith) (by linarith)) _)
  have hid : (U * V)⁻¹ * R₀ - primitiveDensity * ((b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃)) * L =
      (U * V)⁻¹ * (R₀ - primitiveDensity * U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) * L) := by
    field_simp
  rw [hid, abs_mul, abs_of_pos (inv_pos.2 hUV)]
  calc (U * V)⁻¹ * |R₀ - primitiveDensity * U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) * L|
      ≤ (U * V)⁻¹ * (1 * (∏ p ∈ S, (p : ℝ)) ^ 6 * (C₀ * U * V * min U V ^ (-(1 / 5 : ℝ)))) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 hUV.le)
    _ = (∏ p ∈ S, (p : ℝ)) ^ 6 * (C₀ * min U V ^ (-(1 / 5 : ℝ))) := by
        field_simp
    _ ≤ pmax ^ (6 * k) * (C₀ * min U V ^ (-(1 / 5 : ℝ))) :=
        mul_le_mul_of_nonneg_right hprod6 hm
    _ = C₀ * pmax ^ (6 * k) * min U V ^ (-(1 / 5 : ℝ)) := by ring
theorem card_powerset_card_lt_add_le (s: Finset ℕ) (T: ℕ) :
    ((s.powerset.filter fun I => I.card < T).card + (s.powersetCard T).card : ℝ) ≤
      ((s.card : ℝ) + 1) ^ T := by
  have hlt : (s.powerset.filter fun I => I.card < T).card =
      ∑ k ∈ range T, (s.powersetCard k).card := by
    rw [card_eq_sum_card_fiberwise (f := card) (t := range T)
      (fun I hI => mem_range.2 (mem_filter.1 hI).2)]
    refine sum_congr rfl fun k hk => ?_
    rw [powersetCard_eq_filter, filter_filter]
    exact congrArg _ (filter_congr fun I _ => ⟨fun h => h.2, fun h => ⟨h ▸ mem_range.1 hk, h⟩⟩)
  have hnat : (s.powerset.filter fun I => I.card < T).card + (s.powersetCard T).card ≤
      (s.card + 1) ^ T := by
    rw [hlt, ← sum_range_succ (fun k => (s.powersetCard k).card), add_pow]
    refine sum_le_sum fun k hk => ?_
    rw [card_powersetCard, one_pow, mul_one]
    exact (Nat.choose_le_pow _ _).trans
      (Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hk))))
  exact_mod_cast hnat
theorem norm_boxRoots_prod_sub_le {C₀: ℝ} (hC₀: 0 ≤ C₀) (hE: RootEquidist K C₀) (x: ℝ)
    (d : Data K) {U V : ℝ} (hU : 2 ≤ U) (hV : 2 ≤ V) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (ha₁ : 1 ≤ a₁)
    (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ 16) (ha₂ : 1 ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ 2)
    (ha₃ : 0 ≤ a₃) (hab₃ : a₃ ≤ b₃) (hb₃ : b₃ ≤ 1) (lam : ℕ → ℕ → ℝ)
    (hlam : ∀ p ∈ bandPrimes x d, ∀ l, 0 ≤ lam p l ∧ lam p l ≤ 1) (act : Finset ℕ)
    (hact : act ⊆ bandPrimes x d) (T : ℕ) {pmax : ℝ} (hpmax₁ : 1 ≤ pmax)
    (hpmax : ∀ p ∈ bandPrimes x d, (p : ℝ) ≤ pmax) :
    ‖((U * V : ℝ) : ℂ)⁻¹ * ∑ P₀ ∈ boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃,
          ∏ p ∈ bandPrimes x d, (lam p (rootLines P₀ p) : ℂ) -
        ((primitiveDensity * ((b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃)) : ℝ) : ℂ) *
          lineAverage x d (fun ℓ => ∏ p ∈ bandPrimes x d, (lam p (ℓ p) : ℂ))‖ ≤
      4 * ((b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃)) * dampMass x d act lam ^ T / T.factorial +
        (((bandPrimes x d).card : ℝ) + 1) ^ T * C₀ * pmax ^ (6 * (act.card + T)) *
          min U V ^ (-(1 / 5 : ℝ)) := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : (ℕ → ℕ) → ℝ, F = fun ℓ => ∏ p ∈ bandPrimes x d, lam p (ℓ p) :=
    ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Finset ℕ → (ℕ → ℕ) → ℝ, g = fun I ℓ =>
      (-1) ^ I.card * ((∏ p ∈ act, lam p (ℓ p)) * ∏ p ∈ I, (1 - lam p (ℓ p))) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Finset ℕ → (ℕ → ℕ) → ℝ, h = fun I ℓ => ∏ p ∈ I, (1 - lam p (ℓ p)) :=
    ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset ℕ, Q = bandPrimes x d \ act := ⟨_, rfl⟩
  have hQP : Q ⊆ bandPrimes x d := hQ ▸ sdiff_subset
  have hgoal : ((U * V : ℝ) : ℂ)⁻¹ * ∑ P₀ ∈ boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃,
          ∏ p ∈ bandPrimes x d, (lam p (rootLines P₀ p) : ℂ) -
        ((primitiveDensity * ((b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃)) : ℝ) : ℂ) *
          lineAverage x d (fun ℓ => ∏ p ∈ bandPrimes x d, (lam p (ℓ p) : ℂ)) =
      (((U * V)⁻¹ * ∑ P₀ ∈ boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃, F (rootLines P₀) -
        primitiveDensity * ((b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃)) *
          (((lineAssignments x d).card : ℝ)⁻¹ * ∑ ℓ ∈ lineAssignments x d, F ℓ) : ℝ) : ℂ) := by
    subst hF
    push_cast [lineAverage]
    rfl
  rw [hgoal, Complex.norm_real, Real.norm_eq_abs]
  set box := boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃ with hbox
  set LA := lineAssignments x d with hLA
  set w := (U * V)⁻¹ with hw
  set z := (LA.card : ℝ)⁻¹ with hz
  set vol := (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) with hvol
  set c := primitiveDensity with hc
  have hw0 : 0 ≤ w := inv_nonneg.2 (by positivity)
  have hz0 : 0 ≤ z := inv_nonneg.2 (Nat.cast_nonneg _)
  have hvol0 : 0 ≤ vol :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 hab₁) (sub_nonneg.2 hab₂)) (sub_nonneg.2 hab₃)
  have hc2 : |c| ≤ 2 := RootResidue.abs_primitiveDensity_le
  have herr : 0 ≤ C₀ * pmax ^ (6 * (act.card + T)) * min U V ^ (-(1 / 5 : ℝ)) :=
    mul_nonneg (mul_nonneg hC₀ (pow_nonneg (by linarith) _))
      (Real.rpow_nonneg (le_min (by linarith) (by linarith)) _)
  have hact₀ : ∀ ℓ : ℕ → ℕ, 0 ≤ ∏ p ∈ act, lam p (ℓ p) := fun ℓ =>
    prod_nonneg fun p hp => (hlam p (hact hp) (ℓ p)).1
  have hact₁ : ∀ ℓ : ℕ → ℕ, ∏ p ∈ act, lam p (ℓ p) ≤ 1 := fun ℓ =>
    prod_le_one₀ (fun p hp => (hlam p (hact hp) (ℓ p)).1) fun p hp => (hlam p (hact hp) (ℓ p)).2
  have hX : ∀ ℓ : ℕ → ℕ, ∀ p ∈ Q, 0 ≤ 1 - lam p (ℓ p) ∧ 1 - lam p (ℓ p) ≤ 1 := fun ℓ p hp => by
    obtain ⟨h0, h1⟩ := hlam p (hQP hp) (ℓ p)
    constructor <;> linarith
  have hh₀ : ∀ ℓ, ∀ I ⊆ Q, 0 ≤ h I ℓ := fun ℓ I hI => by
    rw [hh]
    exact prod_nonneg fun p hp => (hX ℓ p (hI hp)).1
  have hh₁ : ∀ ℓ, ∀ I ⊆ Q, h I ℓ ≤ 1 := fun ℓ I hI => by
    rw [hh]
    exact prod_le_one₀ (fun p hp => (hX ℓ p (hI hp)).1) fun p hp => (hX ℓ p (hI hp)).2
  have hFB : ∀ ℓ, |F ℓ - ∑ I ∈ Q.powerset.filter (fun I => I.card < T), g I ℓ| ≤
      ∑ I ∈ Q.powersetCard T, h I ℓ := by
    intro ℓ
    have hB := abs_prod_one_sub_sub_le Q (fun p => 1 - lam p (ℓ p)) (hX ℓ) T
    simp only [sub_sub_cancel] at hB
    have hid : F ℓ - ∑ I ∈ Q.powerset.filter (fun I => I.card < T), g I ℓ =
        (∏ p ∈ act, lam p (ℓ p)) * (∏ p ∈ Q, lam p (ℓ p) -
          ∑ I ∈ Q.powerset.filter (fun I => I.card < T),
            (-1) ^ I.card * ∏ p ∈ I, (1 - lam p (ℓ p))) := by
      simp only [hF, hg]
      rw [← prod_sdiff hact, ← hQ, mul_sub, mul_sum]
      congr 1
      · ring
      · exact sum_congr rfl fun I _ => by ring
    have hE₀ : 0 ≤ ∑ I ∈ Q.powersetCard T, h I ℓ :=
      sum_nonneg fun I hI => hh₀ ℓ I (mem_powersetCard.1 hI).1
    rw [hid, abs_mul, abs_of_nonneg (hact₀ ℓ)]
    calc (∏ p ∈ act, lam p (ℓ p)) * |∏ p ∈ Q, lam p (ℓ p) -
          ∑ I ∈ Q.powerset.filter (fun I => I.card < T),
            (-1) ^ I.card * ∏ p ∈ I, (1 - lam p (ℓ p))|
        ≤ (∏ p ∈ act, lam p (ℓ p)) * ∑ I ∈ Q.powersetCard T, h I ℓ := by
          rw [hh]
          exact mul_le_mul_of_nonneg_left hB (hact₀ ℓ)
      _ ≤ 1 * ∑ I ∈ Q.powersetCard T, h I ℓ := mul_le_mul_of_nonneg_right (hact₁ ℓ) hE₀
      _ = ∑ I ∈ Q.powersetCard T, h I ℓ := one_mul _
  have hgI : ∀ I ∈ Q.powerset.filter (fun I => I.card < T),
      |w * ∑ P₀ ∈ box, g I (rootLines P₀) - c * vol * (z * ∑ ℓ ∈ LA, g I ℓ)| ≤
        C₀ * pmax ^ (6 * (act.card + T)) * min U V ^ (-(1 / 5 : ℝ)) := by
    intro I hI
    obtain ⟨hIQ, hIT⟩ := mem_filter.1 hI
    have hIQ' := mem_powerset.1 hIQ
    refine abs_boxRoots_sub_le hC₀ hE x d hU hV ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ ha₃ hab₃ hb₃
      (union_subset hact (hIQ'.trans hQP)) (g I) (fun ℓ ℓ' hl => ?_) (fun ℓ => ?_) hpmax₁ hpmax
      ((card_union_le _ _).trans (by omega))
    · have h1 : ∏ p ∈ act, lam p (ℓ p) = ∏ p ∈ act, lam p (ℓ' p) :=
        prod_congr rfl fun p hp => by rw [hl p (mem_union_left _ hp)]
      have h2 : ∏ p ∈ I, (1 - lam p (ℓ p)) = ∏ p ∈ I, (1 - lam p (ℓ' p)) :=
        prod_congr rfl fun p hp => by rw [hl p (mem_union_right _ hp)]
      simp only [hg]
      rw [h1, h2]
    · have h0 := hh₀ ℓ I hIQ'
      have h1 := hh₁ ℓ I hIQ'
      rw [hh] at h0 h1
      simp only [hg]
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (mul_nonneg (hact₀ ℓ) h0)]
      calc (∏ p ∈ act, lam p (ℓ p)) * ∏ p ∈ I, (1 - lam p (ℓ p)) ≤ 1 * 1 :=
            mul_le_mul (hact₁ ℓ) h1 h0 zero_le_one
        _ = 1 := one_mul 1
  have hhI : ∀ I ∈ Q.powersetCard T,
      |w * ∑ P₀ ∈ box, h I (rootLines P₀) - c * vol * (z * ∑ ℓ ∈ LA, h I ℓ)| ≤
        C₀ * pmax ^ (6 * (act.card + T)) * min U V ^ (-(1 / 5 : ℝ)) := by
    intro I hI
    obtain ⟨hIQ, hIT⟩ := mem_powersetCard.1 hI
    refine abs_boxRoots_sub_le hC₀ hE x d hU hV ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ ha₃ hab₃ hb₃
      (hIQ.trans hQP) (h I) (fun ℓ ℓ' hl => ?_) (fun ℓ => ?_) hpmax₁ hpmax (by omega)
    · simp only [hh]
      exact prod_congr rfl fun p hp => by rw [hl p hp]
    · rw [abs_of_nonneg (hh₀ ℓ I hIQ)]
      exact hh₁ ℓ I hIQ
  have hsum : ∀ (s : Finset (Finset ℕ)) (f : Finset ℕ → (ℕ → ℕ) → ℝ),
      w * ∑ P₀ ∈ box, ∑ I ∈ s, f I (rootLines P₀) - c * vol * (z * ∑ ℓ ∈ LA, ∑ I ∈ s, f I ℓ) =
        ∑ I ∈ s, (w * ∑ P₀ ∈ box, f I (rootLines P₀) - c * vol * (z * ∑ ℓ ∈ LA, f I ℓ)) := by
    intro s f
    rw [sum_comm, sum_comm (s := LA), mul_sum s, mul_sum s, mul_sum s, ← sum_sub_distrib]
  have hdev : ∀ (s : Finset (Finset ℕ)) (f : Finset ℕ → (ℕ → ℕ) → ℝ),
      (∀ I ∈ s, |w * ∑ P₀ ∈ box, f I (rootLines P₀) - c * vol * (z * ∑ ℓ ∈ LA, f I ℓ)| ≤
        C₀ * pmax ^ (6 * (act.card + T)) * min U V ^ (-(1 / 5 : ℝ))) →
      |w * ∑ P₀ ∈ box, ∑ I ∈ s, f I (rootLines P₀) - c * vol * (z * ∑ ℓ ∈ LA, ∑ I ∈ s, f I ℓ)| ≤
        s.card * (C₀ * pmax ^ (6 * (act.card + T)) * min U V ^ (-(1 / 5 : ℝ))) := by
    intro s f hf
    rw [hsum]
    calc _ ≤ ∑ I ∈ s, |w * ∑ P₀ ∈ box, f I (rootLines P₀) - c * vol * (z * ∑ ℓ ∈ LA, f I ℓ)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _I ∈ s, C₀ * pmax ^ (6 * (act.card + T)) * min U V ^ (-(1 / 5 : ℝ)) := sum_le_sum hf
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hdB := hdev _ g hgI
  have hdE := hdev _ h hhI
  have hRgap : |w * ∑ P₀ ∈ box, (F (rootLines P₀) -
      ∑ I ∈ Q.powerset.filter (fun I => I.card < T), g I (rootLines P₀))| ≤
        w * ∑ P₀ ∈ box, ∑ I ∈ Q.powersetCard T, h I (rootLines P₀) := by
    rw [abs_mul, abs_of_nonneg hw0]
    exact mul_le_mul_of_nonneg_left
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun P₀ _ => hFB _)) hw0
  have hAgap : |z * ∑ ℓ ∈ LA, (F ℓ - ∑ I ∈ Q.powerset.filter (fun I => I.card < T), g I ℓ)| ≤
      z * ∑ ℓ ∈ LA, ∑ I ∈ Q.powersetCard T, h I ℓ := by
    rw [abs_mul, abs_of_nonneg hz0]
    exact mul_le_mul_of_nonneg_left
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ℓ _ => hFB _)) hz0
  have hAE₀ : 0 ≤ z * ∑ ℓ ∈ LA, ∑ I ∈ Q.powersetCard T, h I ℓ :=
    mul_nonneg hz0 (sum_nonneg fun ℓ _ => sum_nonneg fun I hI =>
      hh₀ ℓ I (mem_powersetCard.1 hI).1)
  have hAE : z * ∑ ℓ ∈ LA, ∑ I ∈ Q.powersetCard T, h I ℓ ≤
      dampMass x d act lam ^ T / T.factorial := by
    rw [sum_comm, mul_sum]
    have hσ : dampMass x d act lam =
        ∑ p ∈ Q, ((p : ℝ) + 1)⁻¹ * ∑ l ∈ range (p + 1), (1 - lam p l) := by
      rw [hQ]
      rfl
    rw [hσ]
    calc ∑ I ∈ Q.powersetCard T, z * ∑ ℓ ∈ LA, h I ℓ =
        ∑ I ∈ Q.powersetCard T,
          ∏ p ∈ I, (((p : ℝ) + 1)⁻¹ * ∑ l ∈ range (p + 1), (1 - lam p l)) := by
          refine sum_congr rfl fun I hI => ?_
          simp only [hh]
          exact lineAssignments_prod x d ((mem_powersetCard.1 hI).1.trans hQP)
            fun p l => 1 - lam p l
      _ ≤ _ := sum_powersetCard_prod_le Q _ (fun p hp => mul_nonneg (by positivity)
          (sum_nonneg fun l _ => sub_nonneg.2 (hlam p (hQP hp) l).2)) T
  have hcard : ((Q.powerset.filter fun I => I.card < T).card + (Q.powersetCard T).card : ℝ) ≤
      (((bandPrimes x d).card : ℝ) + 1) ^ T :=
    (card_powerset_card_lt_add_le Q T).trans (pow_le_pow_left₀ (by positivity)
      (by gcongr) T)
  have hsplitR : w * ∑ P₀ ∈ box, F (rootLines P₀) =
      w * ∑ P₀ ∈ box, (F (rootLines P₀) -
        ∑ I ∈ Q.powerset.filter (fun I => I.card < T), g I (rootLines P₀)) +
      w * ∑ P₀ ∈ box, ∑ I ∈ Q.powerset.filter (fun I => I.card < T), g I (rootLines P₀) := by
    rw [← mul_add, ← sum_add_distrib]
    simp only [sub_add_cancel]
  have hsplitA : z * ∑ ℓ ∈ LA, F ℓ =
      z * ∑ ℓ ∈ LA, (F ℓ - ∑ I ∈ Q.powerset.filter (fun I => I.card < T), g I ℓ) +
      z * ∑ ℓ ∈ LA, ∑ I ∈ Q.powerset.filter (fun I => I.card < T), g I ℓ := by
    rw [← mul_add, ← sum_add_distrib]
    simp only [sub_add_cancel]
  rw [hsplitR, hsplitA]
  set a := w * ∑ P₀ ∈ box, (F (rootLines P₀) -
    ∑ I ∈ Q.powerset.filter (fun I => I.card < T), g I (rootLines P₀))
  set b := z * ∑ ℓ ∈ LA, (F ℓ - ∑ I ∈ Q.powerset.filter (fun I => I.card < T), g I ℓ)
  set rB := w * ∑ P₀ ∈ box, ∑ I ∈ Q.powerset.filter (fun I => I.card < T), g I (rootLines P₀)
  set aB := z * ∑ ℓ ∈ LA, ∑ I ∈ Q.powerset.filter (fun I => I.card < T), g I ℓ
  set rE := w * ∑ P₀ ∈ box, ∑ I ∈ Q.powersetCard T, h I (rootLines P₀)
  set aE := z * ∑ ℓ ∈ LA, ∑ I ∈ Q.powersetCard T, h I ℓ
  set e := C₀ * pmax ^ (6 * (act.card + T)) * min U V ^ (-(1 / 5 : ℝ))
  have htri : |a + rB - c * vol * (b + aB)| ≤ |a| + |c * vol * b| + |rB - c * vol * aB| := by
    have := abs_add_three a (-(c * vol * b)) (rB - c * vol * aB)
    rw [abs_neg] at this
    convert this using 2
    ring
  have hcv : |c * vol| ≤ 2 * vol := by
    rw [abs_mul, abs_of_nonneg hvol0]
    exact mul_le_mul_of_nonneg_right hc2 hvol0
  have hb : |c * vol * b| ≤ 2 * vol * aE := by
    rw [abs_mul]
    exact mul_le_mul hcv hAgap (abs_nonneg _) (by positivity)
  have hcE : c * vol * aE ≤ 2 * vol * aE :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans hcv) hAE₀
  have h4 : 4 * vol * aE ≤ 4 * vol * dampMass x d act lam ^ T / T.factorial := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hAE (by positivity)
  have hce : ((Q.powerset.filter fun I => I.card < T).card : ℝ) * e +
      (Q.powersetCard T).card * e ≤
        (((bandPrimes x d).card : ℝ) + 1) ^ T * C₀ * pmax ^ (6 * (act.card + T)) *
          min U V ^ (-(1 / 5 : ℝ)) := by
    rw [← add_mul]
    calc _ ≤ (((bandPrimes x d).card : ℝ) + 1) ^ T * e := mul_le_mul_of_nonneg_right hcard herr
      _ = _ := by simp only [e]; ring
  have hrE := abs_le.1 hdE
  linarith [abs_le.1 hRgap, abs_nonneg a]
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset
variable {K: ℕ}
def cubeIndices (n: ℕ): Finset (ℕ × ℕ × ℕ) := range (15 * n) ×ˢ range n ×ˢ range n
def cubeRoots (U V: ℝ) (n: ℕ) (i: ℕ × ℕ × ℕ): Finset (ℕ × ℕ) :=
  boxRoots U V (1 + i.1 / n) (1 + (i.1 + 1) / n) (1 + i.2.1 / n) (1 + (i.2.1 + 1) / n)
    (i.2.2 / n) ((i.2.2 + 1) / n)
def edgeRoots (d: Data K) (Y d₀: ℝ): Finset (ℕ × ℕ) :=
  (positions d Y d₀).filter fun P => 16 * (d₀ * Y * d.Hm) ≤ P.1 ∨ 2 * d.Hn ≤ P.2
theorem floor_mul_natCast_eq_iff {t: ℝ} (ht: 0 ≤ t) {n: ℕ} (hn: 0 < n) {k: ℕ} :
    ⌊t * n⌋₊ = k ↔ (k : ℝ) / n ≤ t ∧ t < (k + 1) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Nat.floor_eq_iff (by positivity), div_le_iff₀ hn', lt_div_iff₀ hn']
theorem floor_div_sub_one_mul_eq_iff {U u: ℝ} (hU: 0 < U) (hu: U ≤ u) {n: ℕ} (hn: 0 < n)
    {k : ℕ} : ⌊(u / U - 1) * n⌋₊ = k ↔ (1 + k / n) * U ≤ u ∧ u < (1 + (k + 1) / n) * U := by
  rw [floor_mul_natCast_eq_iff (sub_nonneg.2 ((one_le_div hU).2 hu)) hn, le_sub_iff_add_le,
    sub_lt_iff_lt_add, le_div_iff₀ hU, div_lt_iff₀ hU, add_comm ((k : ℝ) / n) 1, add_comm (((k : ℝ) + 1) / n) 1]
theorem mem_cubeRoots {U V: ℝ} {n: ℕ} {i: ℕ × ℕ × ℕ} {P: ℕ × ℕ} :
    P ∈ cubeRoots U V n i ↔ Nat.Coprime P.1 P.2 ∧
      ((1 + i.1 / n) * U ≤ P.1 ∧ (P.1 : ℝ) < (1 + (i.1 + 1) / n) * U) ∧
      ((1 + i.2.1 / n) * V ≤ P.2 ∧ (P.2 : ℝ) < (1 + (i.2.1 + 1) / n) * V) ∧
      ((i.2.2 : ℝ) / n ≤ (rootC P.1 P.2 : ℝ) / P.1 ∧
        (rootC P.1 P.2 : ℝ) / P.1 < (i.2.2 + 1) / n) := by
  simp only [cubeRoots, boxRoots, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨h₁, -⟩, h₂, -⟩, hc, h₃, h₄, h₅, h₆⟩
    exact ⟨hc, ⟨Nat.ceil_le.1 h₁, h₃⟩, ⟨Nat.ceil_le.1 h₂, h₄⟩, h₅, h₆⟩
  · rintro ⟨hc, ⟨h₁, h₃⟩, ⟨h₂, h₄⟩, h₅, h₆⟩
    exact ⟨⟨⟨Nat.ceil_le.2 h₁, Nat.le_floor h₃.le⟩, Nat.ceil_le.2 h₂, Nat.le_floor h₄.le⟩,
      hc, h₃, h₄, h₅, h₆⟩
theorem mem_positions_filter_not (d: Data K) {Y d₀: ℝ} {P: ℕ × ℕ} :
    P ∈ (positions d Y d₀).filter (fun P => ¬(16 * (d₀ * Y * d.Hm) ≤ P.1 ∨ 2 * d.Hn ≤ P.2)) ↔
      Nat.Coprime P.1 P.2 ∧ (d₀ * Y * d.Hm ≤ P.1 ∧ (P.1 : ℝ) < 16 * (d₀ * Y * d.Hm)) ∧
        (d.Hn ≤ P.2 ∧ (P.2 : ℝ) < 2 * d.Hn) := by
  simp only [positions, mem_filter, mem_product, mem_Icc, not_or, not_le]
  constructor
  · rintro ⟨⟨⟨⟨h₁, -⟩, h₂, -⟩, hc⟩, h₃, h₄⟩
    exact ⟨hc, ⟨Nat.ceil_le.1 h₁, h₃⟩, Nat.ceil_le.1 h₂, h₄⟩
  · rintro ⟨hc, ⟨h₁, h₃⟩, h₂, h₄⟩
    exact ⟨⟨⟨⟨Nat.ceil_le.2 h₁, Nat.le_floor h₃.le⟩, Nat.ceil_le.2 h₂, Nat.le_floor h₄.le⟩, hc⟩,
      h₃, h₄⟩
theorem sum_positions_eq (d: Data K) {Y d₀: ℝ} (hU: 0 < d₀ * Y * d.Hm) (hV: 0 < d.Hn)
    {n : ℕ} (hn : 1 ≤ n) (f : ℕ × ℕ → ℂ) :
    ∑ P ∈ positions d Y d₀, f P =
      ∑ i ∈ cubeIndices n, ∑ P ∈ cubeRoots (d₀ * Y * d.Hm) d.Hn n i, f P +
        ∑ P ∈ edgeRoots d Y d₀, f P := by
  classical
  have hn₀ : 0 < n := hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsplit : ∑ P ∈ positions d Y d₀, f P =
      ∑ P ∈ (positions d Y d₀).filter
        (fun P => ¬(16 * (d₀ * Y * d.Hm) ≤ P.1 ∨ 2 * d.Hn ≤ P.2)), f P +
        ∑ P ∈ edgeRoots d Y d₀, f P := by
    rw [edgeRoots, add_comm, sum_filter_add_sum_filter_not]
  rw [hsplit]
  congr 1
  set ι : ℕ × ℕ → ℕ × ℕ × ℕ := fun P => (⌊((P.1 : ℝ) / (d₀ * Y * d.Hm) - 1) * n⌋₊,
    ⌊((P.2 : ℝ) / d.Hn - 1) * n⌋₊, ⌊(rootC P.1 P.2 : ℝ) / P.1 * n⌋₊) with hι
  have hιeq : ∀ (P : ℕ × ℕ) (i : ℕ × ℕ × ℕ), d₀ * Y * d.Hm ≤ P.1 → d.Hn ≤ P.2 →
      (ι P = i ↔
        ((1 + i.1 / n) * (d₀ * Y * d.Hm) ≤ P.1 ∧
          (P.1 : ℝ) < (1 + (i.1 + 1) / n) * (d₀ * Y * d.Hm)) ∧
        ((1 + i.2.1 / n) * d.Hn ≤ P.2 ∧ (P.2 : ℝ) < (1 + (i.2.1 + 1) / n) * d.Hn) ∧
        ((i.2.2 : ℝ) / n ≤ (rootC P.1 P.2 : ℝ) / P.1 ∧
          (rootC P.1 P.2 : ℝ) / P.1 < (i.2.2 + 1) / n)) := by
    intro P i hu hv
    obtain ⟨i₁, i₂, i₃⟩ := i
    simp only [hι, Prod.mk.injEq]
    rw [floor_div_sub_one_mul_eq_iff hU hu hn₀, floor_div_sub_one_mul_eq_iff hV hv hn₀,
      floor_mul_natCast_eq_iff (by positivity) hn₀]
  have hmaps : ∀ P ∈ (positions d Y d₀).filter
      (fun P => ¬(16 * (d₀ * Y * d.Hm) ≤ P.1 ∨ 2 * d.Hn ≤ P.2)), ι P ∈ cubeIndices n := by
    intro P hP
    obtain ⟨-, ⟨hu₁, hu₂⟩, hv₁, hv₂⟩ := (mem_positions_filter_not d).1 hP
    have hu₀ : 0 < P.1 := by exact_mod_cast hU.trans_le hu₁
    have h₁ : (P.1 : ℝ) / (d₀ * Y * d.Hm) - 1 < 15 := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hU]
      linarith
    have h₂ : (P.2 : ℝ) / d.Hn - 1 < 1 := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hV]
      linarith
    have h₃ : (rootC P.1 P.2 : ℝ) / P.1 < 1 :=
      (div_lt_one (by exact_mod_cast hu₀)).2 (by exact_mod_cast RootResidue.rootC_lt hu₀ P.2)
    simp only [hι, cubeIndices, mem_product, mem_range]
    refine ⟨(Nat.floor_lt ?_).2 ?_, (Nat.floor_lt ?_).2 ?_, (Nat.floor_lt ?_).2 ?_⟩
    · exact mul_nonneg (sub_nonneg.2 ((one_le_div hU).2 hu₁)) hn'.le
    · push_cast
      exact mul_lt_mul_of_pos_right h₁ hn'
    · exact mul_nonneg (sub_nonneg.2 ((one_le_div hV).2 hv₁)) hn'.le
    · simpa using mul_lt_mul_of_pos_right h₂ hn'
    · positivity
    · simpa using mul_lt_mul_of_pos_right h₃ hn'
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun i hi => sum_congr ?_ fun _ _ => rfl
  simp only [cubeIndices, mem_product, mem_range] at hi
  obtain ⟨hi₁, hi₂, hi₃⟩ := hi
  ext P
  rw [mem_filter, mem_cubeRoots]
  constructor
  · rintro ⟨hP, rfl⟩
    obtain ⟨hc, ⟨hu₁, -⟩, hv₁, -⟩ := (mem_positions_filter_not d).1 hP
    exact ⟨hc, (hιeq P _ hu₁ hv₁).1 rfl⟩
  · rintro ⟨hc, ⟨hu₁, hu₂⟩, ⟨hv₁, hv₂⟩, h₃⟩
    have hb₁ : ((i.1 : ℝ) + 1) / n ≤ 15 := by
      rw [div_le_iff₀ hn']
      exact_mod_cast (show i.1 + 1 ≤ 15 * n by omega)
    have hb₂ : ((i.2.1 : ℝ) + 1) / n ≤ 1 := by
      rw [div_le_iff₀ hn']
      exact_mod_cast (show i.2.1 + 1 ≤ 1 * n by omega)
    have hu : d₀ * Y * d.Hm ≤ P.1 :=
      le_trans (le_mul_of_one_le_left hU.le (le_add_of_nonneg_right (by positivity))) hu₁
    have hv : d.Hn ≤ P.2 :=
      le_trans (le_mul_of_one_le_left hV.le (le_add_of_nonneg_right (by positivity))) hv₁
    refine ⟨(mem_positions_filter_not d).2 ⟨hc, ⟨hu, ?_⟩, hv, ?_⟩,
      (hιeq P i hu hv).2 ⟨⟨hu₁, hu₂⟩, ⟨hv₁, hv₂⟩, h₃⟩⟩
    · calc (P.1 : ℝ) < (1 + (i.1 + 1) / n) * (d₀ * Y * d.Hm) := hu₂
        _ ≤ 16 * (d₀ * Y * d.Hm) := mul_le_mul_of_nonneg_right (by linarith) hU.le
    · calc (P.2 : ℝ) < (1 + (i.2.1 + 1) / n) * d.Hn := hv₂
        _ ≤ 2 * d.Hn := mul_le_mul_of_nonneg_right (by linarith) hV.le
end Erdos408.OneSided
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.

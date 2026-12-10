import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic
open Finset
namespace VaughanDivisors
noncomputable section
open ArithmeticFunction
abbrev AF := ArithmeticFunction ℝ
private def lo (h : ℕ) (f : AF) : AF := ⟨fun d => if d ≤ h then f d else 0, by simp⟩
private def hi (h : ℕ) (f : AF) : AF := f - lo h f
private theorem hi_val (h : ℕ) (f : AF) (d : ℕ) :
    hi h f d = if h < d then f d else 0 := by
  change f d - (if d ≤ h then f d else 0) = _
  by_cases hd : d ≤ h
  · simp [hd,not_lt_of_ge hd]
  · simp [hd,lt_of_not_ge hd]
private theorem conv (f g : AF) (n : ℕ) :
    (f*g) n = ∑ d ∈ n.divisors, f d * g (n/d) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b)]
private theorem lo_conv (h : ℕ) (f g : AF) (n : ℕ) :
    (lo h f*g) n = ∑ d ∈ n.divisors with d ≤ h, f d * g (n/d) := by
  rw [conv, sum_filter]
  apply sum_congr rfl
  intro d _
  by_cases hh : d ≤ h <;> simp [lo,hh]
private theorem hi_conv (h : ℕ) (f g : AF) (n : ℕ) :
    (hi h f*g) n = ∑ d ∈ n.divisors with h < d, f d * g (n/d) := by
  rw [conv, sum_filter]
  apply sum_congr rfl
  intro d _
  by_cases hh : h < d <;> simp [hi_val,hh]
private theorem lo_zeta (h : ℕ) (f : AF) (n : ℕ) :
    (lo h f * (zeta:AF)) n = ∑ d ∈ n.divisors with d ≤ h, f d := by
  rw [coe_mul_zeta_apply,sum_filter]
  rfl
private theorem hi_zeta (h : ℕ) (f : AF) (n : ℕ) :
    (hi h f * (zeta:AF)) n = ∑ d ∈ n.divisors with h < d, f d := by
  rw [coe_mul_zeta_apply,sum_filter]
  simp only [hi_val]
end
end VaughanDivisors
open VaughanDivisors
theorem Conjectures.Goldbach.Vaughan1977IdentityVonMangoldtDecomposition : (letI := Classical.propDecidable;
∀ U V n : ℕ, 1 ≤ U → 1 ≤ V → U < n →
  ArithmeticFunction.vonMangoldt n =
    (Finset.sum ((Nat.divisors n).filter (fun d : ℕ => d ≤ V)) (fun d : ℕ =>
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ))) -
    (Finset.sum ((Nat.divisors n).filter (fun d : ℕ => d ≤ V)) (fun d : ℕ =>
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
        Finset.sum ((Nat.divisors (n / d)).filter (fun m : ℕ => m ≤ U))
          (fun m : ℕ => ArithmeticFunction.vonMangoldt m))) +
    (Finset.sum ((Nat.divisors n).filter (fun m : ℕ => U < m)) (fun m : ℕ =>
      ArithmeticFunction.vonMangoldt m *
        Finset.sum ((Nat.divisors (n / m)).filter (fun d : ℕ => V < d))
          (fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ))))) := by
  intro U V n _ _ hU
  let L := ArithmeticFunction.vonMangoldt
  let M : AF := ArithmeticFunction.moebius
  let Z : AF := ArithmeticFunction.zeta
  have hM : M*Z=1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  have hL : L*Z=ArithmeticFunction.log := ArithmeticFunction.vonMangoldt_mul_zeta
  have hid : L = lo U L + lo V M*ArithmeticFunction.log - lo V M*(lo U L*Z) +
      hi U L*(hi V M*Z) := by
    rw [←hL]
    dsimp only [hi]
    linear_combination (lo U L - L) * hM
  have H := congrArg (fun f : AF => f n) hid
  change L n = (lo U L n + (lo V M * ArithmeticFunction.log) n - (lo V M * (lo U L * Z)) n) + (hi U L * (hi V M * Z)) n at H
  have hb : lo U L n=0 := if_neg (by omega)
  rw [hb,zero_add] at H
  rw [lo_conv V M ArithmeticFunction.log n,lo_conv V M (lo U L * Z) n,
    hi_conv U L (hi V M * Z) n] at H
  simp only [Z,lo_zeta,hi_zeta,L,M,ArithmeticFunction.log_apply,ArithmeticFunction.intCoe_apply] at H
  convert H using 1 <;> congr! <;> first | apply Subsingleton.elim | rfl
import Mathlib

noncomputable section
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius
namespace BG53

def alpha (R : ℕ → Prop) (d : ℕ) : ℝ := if R d then (moebius d : ℝ) else 0

def beta (R : ℕ → Prop) (W n : ℕ) : ℝ :=
  if R n then ∑ d ∈ n.divisors.filter (fun e => W < e), vonMangoldt d else 0

def small (H W : ℕ) (R : ℕ → Prop) (g : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Icc 1 W, if n < H ∧ R n then vonMangoldt n * g n else 0

def one (H W : ℕ) (R : ℕ → Prop) (g : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Icc 1 W, alpha R d *
    ∑ m ∈ Ioc 0 ((H-1)/d), if R m then Real.log (m:ℝ) * g (d*m) else 0

def two (H W : ℕ) (R : ℕ → Prop) (g : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Icc 1 W, ∑ e ∈ Icc 1 W, alpha R d * (if R e then vonMangoldt e else 0) *
    ∑ m ∈ Ioc 0 ((H-1)/(d*e)), if R m then g ((d*e)*m) else 0

def bil (H W : ℕ) (a b g : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Ioc W H, ∑ n ∈ Ioc W H, if m*n < H then a m * b n * g (m*n) else 0

def weighted (H : ℕ) (R : ℕ → Prop) (g : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Ioo 0 H, if R n then vonMangoldt n * g n else 0

end BG53

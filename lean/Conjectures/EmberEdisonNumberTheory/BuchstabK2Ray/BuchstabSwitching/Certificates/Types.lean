import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-
Proof by Zhengwang Luo, Xidan Song and contributors to Buchstab Switching.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitching/Certificates/Types.lean
Directory layout and source formatting adapted for Goldbach Proofs.
-/

namespace BuchstabSwitching

structure SlabCert where
  X_lo : ℕ
  X_hi : ℕ
  z : ℕ
  y : ℕ
  main_num : ℕ
  err_num : ℕ
  net_num : ℕ
  den : ℕ
  deriving Repr, DecidableEq

def SlabCert.main_lb (c : SlabCert) : ℚ := (c.main_num : ℚ) / (c.den : ℚ)

def SlabCert.err_ub (c : SlabCert) : ℚ := (c.err_num : ℚ) / (c.den : ℚ)

def SlabCert.net_lb (c : SlabCert) : ℚ := (c.net_num : ℚ) / (c.den : ℚ)

structure RayCert where
  X_LS : ℕ
  main_num : ℕ
  err_num : ℕ
  net_num : ℕ
  den : ℕ
  deriving Repr, DecidableEq

def RayCert.main_lb (r : RayCert) : ℚ := (r.main_num : ℚ) / (r.den : ℚ)

def RayCert.err_ub (r : RayCert) : ℚ := (r.err_num : ℚ) / (r.den : ℚ)

def RayCert.net_lb (r : RayCert) : ℚ := (r.net_num : ℚ) / (r.den : ℚ)

def SlabCert.valid (c : SlabCert) : Bool :=
  decide (c.X_lo < c.X_hi) &&
  decide (2 ≤ c.z) &&
  decide (c.z ≤ c.y) &&
  decide (c.X_hi ≤ c.y ^ 4) &&
  decide (c.X_hi ≤ c.z * c.y ^ 3) &&
  decide (0 < c.den) &&
  decide (0 < c.net_num) &&
  decide (c.net_num + c.err_num ≤ c.main_num)

def checkSlabChainAux (cur : ℕ) (finish : ℕ) : List SlabCert → Bool
  | [] => decide (cur = finish)
  | c :: cs =>
      decide (c.X_lo = cur) && c.valid && checkSlabChainAux c.X_hi finish cs

def checkSlabChain (start finish : ℕ) (slabs : List SlabCert) : Bool :=
  checkSlabChainAux start finish slabs

def RayCert.valid (r : RayCert) : Bool :=
  decide (4 * 10 ^ 18 ≤ r.X_LS) &&
  decide (0 < r.den) &&
  decide (0 < r.net_num) &&
  decide (r.net_num + r.err_num ≤ r.main_num)

end BuchstabSwitching

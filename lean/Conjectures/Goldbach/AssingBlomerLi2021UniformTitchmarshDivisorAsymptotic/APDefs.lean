import Mathlib

noncomputable section
open Finset
open scoped Classical

namespace TDAP

def L (x : ℕ) : ℝ := (x : ℝ) ^ (0.0000000001 : ℝ)

def Z (x : ℕ) : ℕ := ⌊L x ^ 10000⌋₊

def cop (a : ℤ) (c : ℕ) : ℕ := 2 * c * a.natAbs

def hit (a : ℤ) (q t : ℕ) : ℝ := if (q : ℤ) ∣ (t : ℤ) - a then 1 else 0

def atom (a : ℤ) (q v t : ℕ) : ℝ :=
  if Nat.Coprime t q then (v.totient : ℝ) / q.totient * hit a v t else 0

def proj (z q : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ d ∈ q.divisors.filter (fun d => d ≤ z),
    ∑ v ∈ d.divisors, (ArithmeticFunction.moebius (d / v) : ℝ) * F v

def low (z : ℕ) (a : ℤ) (q t : ℕ) : ℝ := proj z q (fun v => atom a q v t)

def ker (z : ℕ) (a : ℤ) (q t : ℕ) : ℝ := hit a q t - low z a q t

def err (a : ℤ) (q t : ℕ) : ℝ := hit a q t - atom a q 1 t

def mods (a : ℤ) (c b U V : ℕ) : Finset ℕ :=
  (Icc U V).filter (fun q => 1 ≤ q ∧ Nat.Coprime q a.natAbs ∧ q % c = b % c)

def original (a : ℤ) (q y x : ℕ) : ℝ :=
  ∑ t ∈ Ioc y x, ArithmeticFunction.vonMangoldt t * err a q t

structure Basic (x : ℕ) (a : ℤ) (c b : ℕ) : Prop where
  hx : 2 ≤ x
  ha : a ≠ 0
  hab : (a.natAbs : ℝ) ≤ (x : ℝ) * L x ^ 50
  hc : 1 ≤ c
  hcb : (c : ℝ) ≤ L x ^ 50
  hbc : Nat.Coprime b c

def Near (x q : ℕ) : Prop :=
  Real.sqrt x / L x ^ 500 ≤ (q : ℝ) ∧ (q : ℝ) ≤ Real.sqrt x * L x ^ 500

def Wide (x U V : ℕ) : Prop := 1 ≤ U ∧ U ≤ V ∧ Near x U ∧ Near x V

structure Box (x M N : ℕ) : Prop where
  hx : 2 ≤ x
  hm : 1 ≤ M
  hn : 1 ≤ N
  nlo : (x : ℝ) ^ (0.001 : ℝ) ≤ (N : ℝ)
  nhi : (N : ℝ) ≤ (x : ℝ) ^ (0.251 : ℝ)
  lo : (x : ℝ) / L x ^ 5000 ≤ (M : ℝ) * N
  hi : M * N ≤ x

end TDAP

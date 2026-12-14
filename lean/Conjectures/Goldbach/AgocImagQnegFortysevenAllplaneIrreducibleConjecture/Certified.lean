import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Mesh
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Dual
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Slim

open Finset Filter Topology
noncomputable section
namespace Disc47
open NumberField Real
open scoped Classical nonZeroDivisors

namespace Sieve
open Mine41 Residues


variable {f : Idl → ℝ} {k : ℕ} {σ B b c r : ℝ}

lemma Covers.mono_price (h : Dimension f k) (hb : 2 ≤ B)
    (hc : b ≤ c) (hs : Covers f σ r b B) : Covers f σ r c B := by
  intro M hm s hp y t hy ht a m
  exact (hs hm hp hy ht a m).enlarge hy ((h.regular hb M).sub hp) hc

theorem joint_range : Bound g (-1) (792/100) (7/1000) := by
  filter_upwards [dual_valid.cover double_dim (by decide),eventually_ge_atTop (2:ℝ)]
    with B ht hb
  have hs := ht false 692 (by decide)
  rw [show dir false = -1 by rfl,show levelAt 692 = 792/100 by norm_num [levelAt]] at hs
  refine Covers.mono_price double_dim hb ?_ hs
  have hh : (dual false 692 : ℝ) ≤ 70000000 := by exact_mod_cast dual_bound
  unfold cost
  linarith

theorem single_range (f : Idl → ℝ) (h : Dimension f 1) :
    Bound f 1 (393/100) (27/1000) ∧ Bound f 1 (792/100) (4/10000) := by
  constructor
  · filter_upwards [slim_valid.cover h (by decide),eventually_ge_atTop (2:ℝ)]
      with B ht hb
    have hs := ht true 293 (by decide)
    rw [show dir true = 1 by rfl,show levelAt 293 = 393/100 by norm_num [levelAt]] at hs
    refine Covers.mono_price h hb ?_ hs
    have hh : (slim true 293:ℝ) ≤ 270000000 := by exact_mod_cast slim_bound.1
    unfold cost
    linarith
  filter_upwards [slim_valid.cover h (by decide),eventually_ge_atTop (2:ℝ)]
    with B ht hb
  have hs := ht true 692 (by decide)
  rw [show dir true = 1 by rfl,show levelAt 692 = 792/100 by norm_num [levelAt]] at hs
  refine Covers.mono_price h hb ?_ hs
  have hh : (slim true 692:ℝ) ≤ 4000000 := by exact_mod_cast slim_bound.2
  unfold cost
  linarith

end Sieve
end Disc47
end

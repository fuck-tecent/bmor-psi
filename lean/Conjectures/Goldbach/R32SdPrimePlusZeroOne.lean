import Mathlib.Combinatorics.Schnirelmann
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology

theorem Conjectures.Goldbach.R32SdPrimePlusZeroOne : (by
    classical
    exact schnirelmannDensity {n : ℕ | n = 0 ∨ n = 1 ∨ n.Prime} = 0) := by
  classical
  let A : Set ℕ := {n | n = 0 ∨ n = 1 ∨ n.Prime}
  change schnirelmannDensity A = 0
  have count_bound (n : ℕ) :
      (((Finset.Ioc 0 n).filter (fun k => k ∈ A)).card : ℝ) ≤ (n.primeCounting : ℝ) + 1 := by
    have sub : (Finset.Ioc 0 n).filter (fun k => k ∈ A) ⊆ insert 1 (Nat.primesLE n) := by
      intro k hk
      obtain ⟨hI, hA⟩ := Finset.mem_filter.mp hk
      obtain ⟨hkpos, hkn⟩ := Finset.mem_Ioc.mp hI
      change k = 0 ∨ k = 1 ∨ k.Prime at hA
      rcases hA with rfl | rfl | hp
      · omega
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨hkn, hp⟩)
    have hc := (Finset.card_le_card sub).trans (Finset.card_insert_le 1 (Nat.primesLE n))
    rw [Nat.primesLE_card_eq_primeCounting] at hc
    exact_mod_cast hc
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hnat
  have hcheb : ∀ᶠ n : ℕ in atTop, (n.primeCounting : ℝ) ≤
      (Real.log 4 + 1) * n / Real.log n := by
    simpa only [Nat.floor_natCast] using
      hnat.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  have hlimit : Tendsto (fun n : ℕ => (Real.log 4 + 1) / Real.log n + 1 / (n : ℝ))
      atTop (𝓝 0) := by
    simpa only [zero_add] using
      ((tendsto_const_nhds (x := Real.log 4 + 1)).div_atTop hlog).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnat)
  apply le_antisymm (ge_of_tendsto hlimit ?_) schnirelmannDensity_nonneg
  filter_upwards [hcheb, eventually_ge_atTop (2 : ℕ)] with n hc hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hln : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  calc
    schnirelmannDensity A ≤
        (((Finset.Ioc 0 n).filter (fun k => k ∈ A)).card : ℝ) / n :=
      schnirelmannDensity_le_div (by omega)
    _ ≤ ((Real.log 4 + 1) * n / Real.log n + 1) / n :=
      div_le_div_of_nonneg_right ((count_bound n).trans (by linarith)) hnpos.le
    _ = (Real.log 4 + 1) / Real.log n + 1 / (n : ℝ) := by
      field_simp [hnpos.ne', hln.ne'] <;> ring

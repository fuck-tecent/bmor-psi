import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic
import Mathlib.Topology.Order.Compact
import Conjectures.Erdos.P805.LowerBound

/-
Erdős 805. Local cliques and independent sets with natural logarithms.

The lower bound in the accompanying modules is due to József Balogh,
Matija Bucić, Haoran Luo and Abhishek Methuku, Improved bounds for
locally Ramsey graphs, Theorem 1, revised November 23, 2026.
The formalization was developed under the direction of Abhishek Methuku.
Source revision c0e129b37ab3fc891b2fb7b7dda9583b2b2530b9
https://github.com/methuku-git-hub/locally-ramsey-lean
Registered as PALOMAR-2026-11-26-000030, version 1.
Apache License, Version 2.0, see LICENSE or
https://www.apache.org/licenses/LICENSE-2.0

This adaptation uses the lower bound only, regroups its dependencies
and updates them for version 4.36.0. To change the logarithm base,
restrict to the first 2^r vertices for r equal to the floor of log n.
The local order r then agrees with the binary target. The lower test
size eventually exceeds (r+1)^3, hence also the required test size.
-/

open Filter
namespace LocallyRamsey

theorem test_dominates_cube :
    ∀ᶠ r : ℕ in atTop, ((r : ℝ) + 1) ^ 3 ≤ lowerScale r := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop 24 (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1 / 8)
  have hc : Tendsto (fun r : ℕ => (r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hc.eventually hsmall] with r hr h
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hlog : 0 < Real.log (r : ℝ) := Real.log_pos (by linarith)
  have hpow : Real.log (r : ℝ) ^ 24 ≤ 1 / 8 * (r : ℝ) ^ (1 / 2 : ℝ) := by
    change ‖Real.log (r : ℝ) ^ (24 : ℝ)‖ ≤ 1 / 8 * ‖(r : ℝ) ^ (1 / 2 : ℝ)‖ at h
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _),
      show (24 : ℝ) = ((24 : ℕ) : ℝ) by rfl, Real.rpow_natCast] at h
    exact h
  unfold lowerScale
  apply (le_div_iff₀ (pow_pos hlog 24)).2
  calc
    _ ≤ (2 * (r : ℝ)) ^ 3 * (1 / 8 * (r : ℝ) ^ (1 / 2 : ℝ)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : (r : ℝ) + 1 ≤ 2 * r) 3)
        hpow (by positivity) (by positivity)
    _ = (r : ℝ) ^ 3 * (r : ℝ) ^ (1 / 2 : ℝ) := by ring
    _ = (r : ℝ) ^ (7 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (r : ℝ) 3, ← Real.rpow_add hr0]
      norm_num

theorem binary_order_below {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℕ) ^ ⌊Real.log (n : ℝ)⌋₊ ≤ n := by
  let r := ⌊Real.log (n : ℝ)⌋₊
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := Real.log_nonneg hnR
  have h₂ : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hl : Real.log (((2 : ℕ) ^ r : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg r) h₂).trans (Nat.floor_le hlog)
  have h := (Real.log_le_log_iff (by positivity : (0 : ℝ) < ((2 : ℕ) ^ r : ℕ))
    (by linarith : (0 : ℝ) < n)).mp hl
  change (2 : ℕ) ^ r ≤ n
  exact_mod_cast h

theorem target_binary_order (r : ℕ) : target (2 ^ r) = r := by
  simp [target, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]

end LocallyRamsey
open LocallyRamsey

theorem Conjectures.Erdos.P805 : (
letI := Classical.propDecidable;
let LocallyRamsey {n : ℕ} (G : SimpleGraph (Fin n)) (m k : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card = m →
    (∃ C : Finset (Fin n), C ⊆ S ∧ k ≤ C.card ∧ G.IsClique (C : Set (Fin n))) ∧
    (∃ I : Finset (Fin n), I ⊆ S ∧ k ≤ I.card ∧ G.IsIndepSet (I : Set (Fin n)));
∀ᶠ n : ℕ in Filter.atTop, ¬ ∃ G : SimpleGraph (Fin n),
  LocallyRamsey G ⌊Real.log (n : ℝ) ^ 3⌋₊ ⌈Real.log (n : ℝ)⌉₊
) := by
  classical
  obtain ⟨n₀, h₀⟩ := eventually_atTop.mp eventually_no_graph_at_lower_test_size
  have ht : Tendsto (fun n : ℕ => ⌊Real.log (n : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  dsimp only
  filter_upwards [eventually_ge_atTop 1, ht.eventually_ge_atTop n₀,
    ht.eventually test_dominates_cube] with n hn hr hscale
  rintro ⟨G, hG⟩
  let r := ⌊Real.log (n : ℝ)⌋₊
  let m := ⌊Real.log (n : ℝ) ^ 3⌋₊
  have hsmall : m ≤ lowerTestSize r := by
    have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    exact Nat.floor_mono ((pow_le_pow_left₀ hl (Nat.lt_floor_add_one _).le 3).trans hscale)
  have hsize : r ≤ ⌈Real.log (n : ℝ)⌉₊ := Nat.floor_le_ceil _
  have hR : IsLocallyRamsey G m r := by
    intro A hA
    obtain ⟨⟨C, hC, hc, hcl⟩, ⟨I, hI, hi, hind⟩⟩ := hG A hA
    obtain ⟨K,hK,hk⟩ := Finset.exists_subset_card_eq (s := C) (hsize.trans hc)
    obtain ⟨J,hJ,hj⟩ := Finset.exists_subset_card_eq (s := I) (hsize.trans hi)
    refine ⟨⟨K,hK.trans hC,⟨?_,hk⟩⟩, ⟨J,hJ.trans hI,⟨?_,hj⟩⟩⟩
    · intro x hx y hy hxy
      exact hcl (hK hx) (hK hy) hxy
    · intro x hx y hy hxy
      exact ⟨hxy, hind (hJ hx) (hJ hy) hxy⟩
  have hN : 2 ^ r ≤ n := binary_order_below hn
  let e : Fin (2 ^ r) ↪ Fin n := ⟨Fin.castLE hN, Fin.castLE_injective hN⟩
  have hbig : n₀ ≤ 2 ^ r := le_trans hr (show r < 2 ^ r from Nat.lt_two_pow_self).le
  have hfail := h₀ (2 ^ r) hbig (G.comap e)
  rw [target_binary_order] at hfail
  exact hfail ((hR.comap e).mono hsmall)

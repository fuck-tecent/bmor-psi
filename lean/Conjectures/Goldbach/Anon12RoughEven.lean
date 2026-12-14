import Mathlib
import Main
import Conjectures.Goldbach.Ogp12SieveShift
import Conjectures.Goldbach.Ogp12SieveEven

open Filter Finset
open Conjectures.Goldbach.Ogp12SieveEven_aux Conjectures.Goldbach.Ogp12SieveShift_aux

theorem Conjectures.Goldbach.Anon12RoughEven : (by
  classical
  exact
    let F := fun p : ℕ => Nat.Prime p ∧ ∃ l m : ℕ, Nat.Prime l ∧ p = l^2+m^2
    let G := fun X n : ℕ => 0 < n ∧ Squarefree n ∧ n.primeFactorsList.length ≤ 6 ∧ ∀ q ∈ n.primeFactors, X ≤ q^56
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → Even X → ∃ p ≤ X, F p ∧ G X (X-p)) := by
  classical
  apply Filter.eventually_atTop.1
  filter_upwards [seFinal ssVolume ssBV ss_ray, ssBase_pos ssVolume,
    eventually_gt_atTop (1 : ℕ)] with X hcount hbase hx
  intro he
  have h := hcount he
  have hn : (X : ℤ) ≠ 0 := by omega
  have hl : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hx)
  rw [mul_assoc (5.27 * ssS X), ← ssBase] at h
  have hpos : 0 < ((seTarget X).card : ℝ) :=
    lt_of_lt_of_le (div_pos (mul_pos (mul_pos (by norm_num) (ssRatio_lim hn).1) hbase) hl) h
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  unfold seTarget at hp
  obtain ⟨hmem, hprime, hrep, hrest⟩ := Finset.mem_filter.mp hp
  exact ⟨p, (Finset.mem_Icc.mp hmem).2, ⟨hprime, hrep⟩, hrest⟩

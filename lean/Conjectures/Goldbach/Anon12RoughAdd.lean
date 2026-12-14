import Mathlib
import Main
import Conjectures.Goldbach.Ogp12SieveShift

open Filter Finset
open Conjectures.Goldbach.Ogp12SieveShift_aux

theorem Conjectures.Goldbach.Anon12RoughAdd : (by
  classical
  exact
    let F := fun p : ℕ => Nat.Prime p ∧ ∃ l m : ℕ, Nat.Prime l ∧ p = l^2+m^2
    let G := fun X n : ℕ => 0 < n ∧ Squarefree n ∧ n.primeFactorsList.length ≤ 6 ∧ ∀ q ∈ n.primeFactors, X ≤ q^56
    ∀ a : ℕ, 0 < a → Even a → ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∃ p ≤ X, F p ∧ G X (p+a)) := by
  classical
  intro F G a ha he
  have hn : (a : ℤ) ≠ 0 := by omega
  have hev : Even (a : ℤ) := by
    obtain ⟨k, hk⟩ := he
    exact ⟨(k : ℤ), by exact_mod_cast hk⟩
  apply Filter.eventually_atTop.1
  filter_upwards [ssFinal ssVolume ssBV ss_ray a hn hev, ssBase_pos ssVolume,
    eventually_gt_atTop (1 : ℕ)] with X h hbase hx
  have hl : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hx)
  rw [mul_assoc (5.27 * ssS (-(a : ℤ))), ← ssBase] at h
  have hpos : 0 < ((ssTarget (a : ℤ) X).card : ℝ) :=
    lt_of_lt_of_le (div_pos (mul_pos (mul_pos (by norm_num)
      (ssRatio_lim (neg_ne_zero.mpr hn)).1) hbase) hl) h
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  unfold ssTarget at hp
  obtain ⟨hmem, hprime, hrep, hrest⟩ := Finset.mem_filter.mp hp
  rw [show ((p : ℤ) + (a : ℤ)).toNat = p + a by omega] at hrest
  exact ⟨p, (Finset.mem_Icc.mp hmem).2, ⟨hprime, hrep⟩, hrest⟩

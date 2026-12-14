import Mathlib
import Conjectures.NoThreeInLine.DensityGain

open Wavefront.SweepApplication

theorem Conjectures.NoThreeInLine.DensityGainAllLargeN : (by
  classical
  exact
    let valid := fun (n : ℕ) (S : Finset (ℕ × ℕ)) =>
      (∀ z ∈ S, z.1 < n ∧ z.2 < n) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
        ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) ≠
          ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ)))
    ∃ d : ℝ, 0 < d ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ S : Finset (ℕ × ℕ), valid n S ∧ (3 / 2 + d) * (n : ℝ) ≤ (S.card : ℝ)) := by
  classical
  have hlim : Filter.Tendsto normalizedLoss Filter.atTop (nhds 0) := expected_loss_vanishes
  have hsmall : ∀ᶠ k : ℕ in Filter.atTop, normalizedLoss k < (1 / 10000 : ℝ) :=
    hlim.eventually_lt_const (by norm_num)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hsmall
  refine ⟨1 / 20000, by norm_num, ?_⟩
  refine ⟨6 * max K 25001, ?_⟩
  intro n hn
  dsimp only
  set k : ℕ := n / 6 with hk
  have hkge : max K 25001 ≤ k := by
    rw [hk]
    refine (Nat.le_div_iff_mul_le (by norm_num : 0 < 6)).mpr ?_
    rw [Nat.mul_comm]
    exact hn
  have hkK : K ≤ k := le_trans (le_max_left _ _) hkge
  have hk25 : 25001 ≤ k := le_trans (le_max_right _ _) hkge
  have hnk : 6 * k ≤ n := by
    rw [hk, Nat.mul_comm]
    exact Nat.div_mul_le_self n 6
  have hnlt : n < 6 * (k + 1) := by
    have h := Nat.div_add_mod n 6
    have hlt := Nat.mod_lt n (by norm_num : 0 < 6)
    rw [hk]
    omega
  have hd : (3 / 2 + margin) * (6 * (k : ℝ)) < (law k).mean := by
    have hs : (0 : ℝ) < 6 * (k : ℝ) := by positivity
    have hh := (div_lt_iff₀ hs).1 (hK k hkK)
    norm_num [margin, scale] at hh ⊢
    linarith
  obtain ⟨S, hS, hcard⟩ := (law k).witness hd
  refine ⟨S, ?_, ?_⟩
  · obtain ⟨hbound, hcross⟩ := hS
    exact ⟨fun z hz => ⟨(hbound z hz).1.trans_le hnk, (hbound z hz).2.trans_le hnk⟩, hcross⟩
  · have hkR : (25001 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk25
    have hnR : (n : ℝ) ≤ 6 * (k : ℝ) + 5 := by
      have h5 : n ≤ 6 * k + 5 := by omega
      exact_mod_cast h5
    have key : (3 / 2 + 1 / 20000 : ℝ) * (6 * (k : ℝ) + 5) ≤
        (3 / 2 + margin) * (6 * (k : ℝ)) := by
      rw [margin]
      nlinarith
    calc (3 / 2 + 1 / 20000 : ℝ) * (n : ℝ)
        ≤ (3 / 2 + 1 / 20000 : ℝ) * (6 * (k : ℝ) + 5) :=
          mul_le_mul_of_nonneg_left hnR (by norm_num)
      _ ≤ (3 / 2 + margin) * (6 * (k : ℝ)) := key
      _ ≤ (S.card : ℝ) := le_of_lt hcard

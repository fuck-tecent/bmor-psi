import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.H01

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material adapted from Goldbach-Proofs, RedTeamAGeometryProgressionShadow, f1758c5f0dad6ec2f83b2d058f9811c584eaab21.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- HeckeIteration
section
open Conjectures.Goldbach.RedTeamAGeometryProgressionShadow_aux
namespace HeckeFamilies
theorem round_sixteenth {C₂ C₁ : ℝ} {N₁ : ℕ} (hC₂ : 0 < C₂) (hmain : RoundMain C₂)
    (hC₁ : 0 < C₁) (hS : SieveProp C₁ N₁) :
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧ MarkedRound C (1/16) N := by
  classical
  have hc0 : 0 < C₁ ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hC₁ _
  refine ⟨C₂ * (2 + C₁ ^ (1 / 8 : ℝ)),
    max (max 256 N₁) (Nat.ceil (Real.exp (C₁ ^ 2))), by positivity, ?_⟩
  intro n hn X Y hYX hXr vX vY
  have hn256 : 256 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnexp : Real.exp (C₁ ^ 2) ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hnR : (256 : ℝ) ≤ n := by exact_mod_cast hn256
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hlogC : C₁ ^ 2 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    exact hnexp
  have hlog1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    linarith [Real.exp_one_lt_three]
  have hlog0 : 0 < Real.log n := by linarith
  have hlogn : Real.log n ≤ n := (Real.log_le_sub_one_of_pos hn0).trans (by linarith)
  rcases X.eq_empty_or_nonempty with hX0 | hXne
  · subst hX0
    refine ⟨fun _ => 0, fun _ => Or.inl rfl, fun k hk => absurd rfl hk, by simp, ?_⟩
    intro J hJ l h q r _ _ _ _
    simp only [Finset.sum_const_zero, Int.cast_zero, abs_zero]
    exact ⟨⟨by positivity, by positivity⟩, fun _ => ⟨by positivity, by positivity⟩⟩
  have hs1 : (1 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hXne
  have hG0 : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ) := by positivity
  have hP0 : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
      * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) := by positivity
  by_cases hpr : ∀ p ∈ X, Nat.Prime p
  · have hsl : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr hlog0
    have hε0 : 0 < C₁ / Real.sqrt (Real.log n) := by positivity
    have hε1 : C₁ / Real.sqrt (Real.log n) ≤ 1 := by
      rw [div_le_one hsl]
      exact (Real.le_sqrt' hC₁).mpr hlogC
    have hocc : ∀ (q r : ℕ) (S : Finset ℕ), 0 < q → S ⊆ X → (∀ k ∈ S, k % q = r) →
        (n : ℝ) ^ (1 / 8 : ℝ) ≤ (S.card : ℝ) →
        (q : ℝ) * (S.card : ℝ) ≤ 2 * (C₁ / Real.sqrt (Real.log n)) * n := by
      intro q r S hq hSX hres hν
      have h2 : 2 ≤ S.card := by
        have : (2 : ℝ) ≤ (S.card : ℝ) := (round_assembly_two_le n hn256).trans hν
        exact_mod_cast this
      have h := round_assembly_occ_prime hC₁ hS n q r S hnN₁ (by omega) hq (hSX.trans hXr)
        (fun p hp => hpr p (hSX hp)) hres h2 hν
      rw [show 2 * (C₁ / Real.sqrt (Real.log n)) * (n : ℝ)
        = 2 * C₁ * n / Real.sqrt (Real.log n) by ring, le_div_iff₀ hsl]
      exact h
    obtain ⟨ψ, h1, h2, h3, h4⟩ := hmain n X Y _ hn256 hYX hXr hε0 hε1 hocc vX vY
    obtain ⟨hf1, hf2⟩ := round_assembly_final_prime n X.card (Real.log n) C₁ hn1 hs1 hlog1
      hlogn hC₁
    have key_p : ∀ z : ℝ, z ≤ C₂ * ((n : ℝ) ^ (1 / 8 : ℝ)
          + Real.sqrt (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3
            * ((C₁ / Real.sqrt (Real.log n)) ^ (1 / 8 : ℝ)) ^ 2 * (X.card : ℝ) ^ (1 / 8 : ℝ))) →
        z ≤ C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
          * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) := by
      intro z hz
      calc z ≤ C₂ * ((n : ℝ) ^ (1 / 8 : ℝ)
          + Real.sqrt (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3
            * ((C₁ / Real.sqrt (Real.log n)) ^ (1 / 8 : ℝ)) ^ 2
            * (X.card : ℝ) ^ (1 / 8 : ℝ))) := hz
        _ ≤ C₂ * ((1 + C₁ ^ (1 / 8 : ℝ)) * ((n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
            * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ))) :=
          mul_le_mul_of_nonneg_left hf1 hC₂.le
        _ ≤ C₂ * ((2 + C₁ ^ (1 / 8 : ℝ)) * ((n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
            * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hP0) hC₂.le
        _ = C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
            * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) := by ring
    have key_g : ∀ z : ℝ, z ≤ C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ)
          / (Real.log n) ^ (1 / 8 : ℝ) * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) →
        z ≤ C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ)
          * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ) := by
      intro z hz
      calc z ≤ C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ)
          / (Real.log n) ^ (1 / 8 : ℝ) * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) := hz
        _ = C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * ((n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
            * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ)) := by ring
        _ ≤ C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * ((n : ℝ) ^ (1 / 4 : ℝ)
            * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ)) :=
          mul_le_mul_of_nonneg_left hf2 (by positivity)
        _ = C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ)
            * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ) := by ring
    refine ⟨ψ, h1, h2, h3, ?_⟩
    intro J hJ l h q r _ _ hq _
    obtain ⟨hx, hy⟩ := h4 J hJ l h q r hq
    exact ⟨⟨key_g _ (key_p _ hx), key_g _ (key_p _ hy)⟩, fun _ => ⟨key_p _ hx, key_p _ hy⟩⟩
  · have hocc : ∀ (q r : ℕ) (S : Finset ℕ), 0 < q → S ⊆ X → (∀ k ∈ S, k % q = r) →
        (n : ℝ) ^ (1 / 8 : ℝ) ≤ (S.card : ℝ) → (q : ℝ) * (S.card : ℝ) ≤ 2 * 1 * n := by
      intro q r S _ hSX hres hν
      have h2 : 2 ≤ S.card := by
        have : (2 : ℝ) ≤ (S.card : ℝ) := (round_assembly_two_le n hn256).trans hν
        exact_mod_cast this
      have h := round_assembly_occ_gen n q r S (hSX.trans hXr) hres h2
      have h' : (q : ℝ) * (S.card : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h
      linarith
    obtain ⟨ψ, h1, h2, h3, h4⟩ := hmain n X Y 1 hn256 hYX hXr one_pos le_rfl hocc vX vY
    have hf := round_assembly_final_gen n X.card hn1 hs1
    have key_g : ∀ z : ℝ, z ≤ C₂ * ((n : ℝ) ^ (1 / 8 : ℝ)
          + Real.sqrt (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3
            * ((1 : ℝ) ^ (1 / 8 : ℝ)) ^ 2 * (X.card : ℝ) ^ (1 / 8 : ℝ))) →
        z ≤ C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ)
          * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ) := by
      intro z hz
      calc z ≤ C₂ * ((n : ℝ) ^ (1 / 8 : ℝ)
          + Real.sqrt (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3
            * ((1 : ℝ) ^ (1 / 8 : ℝ)) ^ 2 * (X.card : ℝ) ^ (1 / 8 : ℝ))) := hz
        _ ≤ C₂ * (2 * ((n : ℝ) ^ (1 / 4 : ℝ) * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ))) :=
          mul_le_mul_of_nonneg_left hf hC₂.le
        _ = C₂ * (2 * 1) * ((n : ℝ) ^ (1 / 4 : ℝ) * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ)) := by
          ring
        _ ≤ C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * ((n : ℝ) ^ (1 / 4 : ℝ)
            * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) hC₂.le) hG0
        _ = C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ)
            * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ) := by ring
    refine ⟨ψ, h1, h2, h3, ?_⟩
    intro J hJ l h q r _ _ hq _
    obtain ⟨hx, hy⟩ := h4 J hJ l h q r hq
    exact ⟨⟨key_g _ hx, key_g _ hy⟩, fun hp => absurd hp hpr⟩
theorem round_of_main {C₂ C₁ : ℝ} {N₁ : ℕ} (hC₂ : 0 < C₂) (hmain : RoundMain C₂)
    (hC₁ : 0 < C₁) (hS : SieveProp C₁ N₁) :
    ∃ C c : ℝ, ∃ N : ℕ, 0 < C ∧ 0 < c ∧ MarkedRound C c N := by
  obtain ⟨C, N, hC, hR⟩ := round_sixteenth hC₂ hmain hC₁ hS
  exact ⟨C, 1/16, N, hC, by norm_num, hR⟩
theorem iterate_marked {C c : ℝ} {N : ℕ} (hC : 0 < C) (hc : 0 < c) (hR : MarkedRound C c N)
    (n : ℕ) (hn : n ≥ N) (hn1 : 1 ≤ n) (vX vY : ℕ → ℝ) :
    ∀ s : ℕ, ∀ X Y : Finset ℕ, X.card = s → Y ⊆ X → X ⊆ Finset.range (n + 1) →
    ∃ ε : ℕ → ℤ, (∀ k ∈ X, ε k = 1 ∨ ε k = -1) ∧ (∀ k, k ∉ X → ε k = 0) ∧
      ∀ (J : Set ℝ), J.OrdConnected → ∀ l h q r : ℕ, l ≤ h → h ≤ n → 0 < q → r < q →
        (|((∑ k ∈ X ∩ markProg vX J l h q r, ε k : ℤ) : ℝ)|
            ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (1 - (9 / 10 : ℝ) ^ c) * ((X.card : ℝ) / n) ^ c ∧
         |((∑ k ∈ Y ∩ markProg vY J l h q r, ε k : ℤ) : ℝ)|
            ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (1 - (9 / 10 : ℝ) ^ c) * ((X.card : ℝ) / n) ^ c) ∧
        ((∀ p ∈ X, Nat.Prime p) →
          (|((∑ k ∈ X ∩ markProg vX J l h q r, ε k : ℤ) : ℝ)|
              ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) / (1 - (9 / 10 : ℝ) ^ c)
                * ((X.card : ℝ) * Real.log n / n) ^ c ∧
           |((∑ k ∈ Y ∩ markProg vY J l h q r, ε k : ℤ) : ℝ)|
              ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) / (1 - (9 / 10 : ℝ) ^ c)
                * ((X.card : ℝ) * Real.log n / n) ^ c)) := by
  classical
  have hρ1 : (9 / 10 : ℝ) ^ c < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hc
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hA : 0 ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hA' : 0 ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by positivity
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro X Y hs hYX hXr
    obtain ⟨ψ, hψ, hsupp, hcol, hb⟩ := hR n hn X Y hYX hXr vX vY
    by_cases hX0 : X = ∅
    · refine ⟨fun _ => 0, ?_, fun _ _ => rfl, ?_⟩
      · intro k hk; rw [hX0] at hk; simp at hk
      · intro J hJ l h q r _ _ _ _
        have hY0 : Y = ∅ := by rw [hX0] at hYX; exact Finset.subset_empty.mp hYX
        simp only [Finset.sum_const_zero, Int.cast_zero, abs_zero]
        refine ⟨⟨by positivity, by positivity⟩, fun _ => ⟨by positivity, by positivity⟩⟩
    · have hXpos : 0 < X.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hX0)
      set X' := X.filter (fun k => ψ k = 0) with hX'
      set Y' := Y.filter (fun k => ψ k = 0) with hY'
      have hsplit : X'.card + (X.filter (fun k => ψ k ≠ 0)).card = X.card := by
        rw [hX']; exact Finset.card_filter_add_card_filter_not (s := X) (p := fun k => ψ k = 0)
      have hlt : X'.card < s := by omega
      have hY'X' : Y' ⊆ X' := by
        intro k hk
        simp only [hX', hY', Finset.mem_filter] at hk ⊢
        exact ⟨hYX hk.1, hk.2⟩
      have hX'r : X' ⊆ Finset.range (n + 1) := (Finset.filter_subset _ _).trans hXr
      obtain ⟨ε', hε', hε'0, hb'⟩ := ih X'.card hlt X' Y' rfl hY'X' hX'r
      have hcards : (X'.card : ℝ) ≤ 9 / 10 * (X.card : ℝ) := by
        have h1 : (X.card : ℝ) ≤ 10 * ((X.filter (fun k => ψ k ≠ 0)).card : ℝ) := by
          exact_mod_cast hcol
        have h2 : (X'.card : ℝ) + ((X.filter (fun k => ψ k ≠ 0)).card : ℝ) = (X.card : ℝ) := by
          exact_mod_cast hsplit
        linarith
      have hmemX' : ∀ k, k ∈ X' ↔ k ∈ X ∧ ψ k = 0 := fun k => by
        simp only [hX', Finset.mem_filter]
      refine ⟨fun k => ψ k + ε' k, ?_, ?_, ?_⟩
      · intro k hk
        by_cases h0 : ψ k = 0
        · have := hε' k ((hmemX' k).mpr ⟨hk, h0⟩)
          simpa [h0] using this
        · have h1 : ε' k = 0 := hε'0 k (fun h => h0 ((hmemX' k).mp h).2)
          rcases hψ k with h | h | h
          · exact absurd h h0
          · left; simp [h, h1]
          · right; simp [h, h1]
      · intro k hk
        have h1 : ψ k = 0 := by
          by_contra h; exact hk (hsupp k h)
        have h2 : ε' k = 0 := hε'0 k (fun h => hk ((hmemX' k).mp h).1)
        simp [h1, h2]
      · intro J hJ l h q r hlh hhn hq hr
        obtain ⟨⟨hx1, hy1⟩, hp1⟩ := hb J hJ l h q r hlh hhn hq hr
        obtain ⟨⟨hx2, hy2⟩, hp2⟩ := hb' J hJ l h q r hlh hhn hq hr
        have eX : (∑ k ∈ X ∩ markProg vX J l h q r, ε' k) = ∑ k ∈ X' ∩ markProg vX J l h q r, ε' k := by
          symm
          apply Finset.sum_subset
          · intro k hk
            rw [Finset.mem_inter] at hk ⊢
            exact ⟨((hmemX' k).mp hk.1).1, hk.2⟩
          · intro k _ hk
            apply hε'0
            intro h'
            apply hk
            rw [Finset.mem_inter] at *
            exact ⟨h', (by assumption : k ∈ X ∧ k ∈ markProg vX J l h q r).2⟩
        have eY : (∑ k ∈ Y ∩ markProg vY J l h q r, ε' k) = ∑ k ∈ Y' ∩ markProg vY J l h q r, ε' k := by
          symm
          apply Finset.sum_subset
          · intro k hk
            rw [Finset.mem_inter] at hk ⊢
            simp only [hY', Finset.mem_filter] at hk
            exact ⟨hk.1.1, hk.2⟩
          · intro k hk1 hk
            apply hε'0
            intro h'
            apply hk
            rw [Finset.mem_inter] at hk1 ⊢
            simp only [hY', Finset.mem_filter]
            exact ⟨⟨hk1.1, ((hmemX' k).mp h').2⟩, hk1.2⟩
        have sX : ((∑ k ∈ X ∩ markProg vX J l h q r, (ψ k + ε' k) : ℤ) : ℝ)
            = ((∑ k ∈ X ∩ markProg vX J l h q r, ψ k : ℤ) : ℝ) + ((∑ k ∈ X' ∩ markProg vX J l h q r, ε' k : ℤ) : ℝ) := by
          rw [Finset.sum_add_distrib, eX]; push_cast; ring
        have sY : ((∑ k ∈ Y ∩ markProg vY J l h q r, (ψ k + ε' k) : ℤ) : ℝ)
            = ((∑ k ∈ Y ∩ markProg vY J l h q r, ψ k : ℤ) : ℝ) + ((∑ k ∈ Y' ∩ markProg vY J l h q r, ε' k : ℤ) : ℝ) := by
          rw [Finset.sum_add_distrib, eY]; push_cast; ring
        have hT1 : ((X'.card : ℝ) / n) ^ c ≤ (9 / 10 : ℝ) ^ c * ((X.card : ℝ) / n) ^ c := by
          apply pow_step hc (by positivity)
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right hcards hnpos.le
        have hT2 : ((X'.card : ℝ) * Real.log n / n) ^ c
            ≤ (9 / 10 : ℝ) ^ c * ((X.card : ℝ) * Real.log n / n) ^ c := by
          apply pow_step hc (by positivity)
          rw [← mul_div_assoc, ← mul_assoc]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcards hlog0) hnpos.le
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [sX]; exact round_step hρ1 hA hT1 hx1 hx2
        · rw [sY]; exact round_step hρ1 hA hT1 hy1 hy2
        · intro hprime
          have hprime' : ∀ p ∈ X', Nat.Prime p := fun p hp => hprime p ((hmemX' p).mp hp).1
          obtain ⟨hx3, hy3⟩ := hp1 hprime
          obtain ⟨hx4, hy4⟩ := hp2 hprime'
          refine ⟨?_, ?_⟩
          · rw [sX]; exact round_step hρ1 hA' hT2 hx3 hx4
          · rw [sY]; exact round_step hρ1 hA' hT2 hy3 hy4
theorem core_of_marked_round {C c : ℝ} {N N₁ : ℕ} (hC : 0 < C) (hc : 0 < c) (hR : MarkedRound C c N)
    (hCh : ChebProp N₁) : ∃ C' : ℝ, ∃ N' : ℕ, 0 < C' ∧ MarkedCore C' N' := by
  have hρ1 : (9 / 10 : ℝ) ^ c < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hc
  have h1ρ : 0 < 1 - (9 / 10 : ℝ) ^ c := by linarith
  have h4c : 0 < (4 : ℝ) ^ c := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨C / (1 - (9 / 10 : ℝ) ^ c) * (4 : ℝ) ^ c, max (max N N₁) 3, by positivity, ?_⟩
  intro n hn X Y hYX hXr vX vY
  have hnN : n ≥ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN₁ : n ≥ N₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  obtain ⟨ε, hε, _, hb⟩ := iterate_marked hC hc hR n hnN (by omega) vX vY X.card X Y rfl hYX hXr
  refine ⟨ε, hε, ?_⟩
  intro J hJ l h q r hlh hhn hq hr
  obtain ⟨⟨hx1, hy1⟩, hp1⟩ := hb J hJ l h q r hlh hhn hq hr
  have hcardle : (X.card : ℝ) ≤ (n : ℝ) + 1 := by
    have := Finset.card_le_card hXr
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hT : ((X.card : ℝ) / n) ^ c ≤ (4 : ℝ) ^ c := by
    apply Real.rpow_le_rpow (by positivity) _ hc.le
    rw [div_le_iff₀ hnpos]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  have hK : 0 ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (1 - (9 / 10 : ℝ) ^ c) := by positivity
  have e1 : C / (1 - (9 / 10 : ℝ) ^ c) * (4 : ℝ) ^ c * (n : ℝ) ^ (1 / 4 : ℝ)
      = C * (n : ℝ) ^ (1 / 4 : ℝ) / (1 - (9 / 10 : ℝ) ^ c) * (4 : ℝ) ^ c := by ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [e1]; exact hx1.trans (mul_le_mul_of_nonneg_left hT hK)
  · rw [e1]; exact hy1.trans (mul_le_mul_of_nonneg_left hT hK)
  · intro hprime
    obtain ⟨hx2, hy2⟩ := hp1 hprime
    have hch := hCh n hnN₁ X hXr hprime
    have hT' : ((X.card : ℝ) * Real.log n / n) ^ c ≤ (4 : ℝ) ^ c := by
      apply Real.rpow_le_rpow (by positivity) _ hc.le
      rw [div_le_iff₀ hnpos]; exact hch
    have hK' : 0 ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
        / (1 - (9 / 10 : ℝ) ^ c) := by positivity
    have e2 : C / (1 - (9 / 10 : ℝ) ^ c) * (4 : ℝ) ^ c * (n : ℝ) ^ (1 / 4 : ℝ)
          / (Real.log n) ^ (1 / 8 : ℝ)
        = C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) / (1 - (9 / 10 : ℝ) ^ c)
          * (4 : ℝ) ^ c := by ring
    refine ⟨?_, ?_⟩
    · rw [e2]; exact hx2.trans (mul_le_mul_of_nonneg_left hT' hK')
    · rw [e2]; exact hy2.trans (mul_le_mul_of_nonneg_left hT' hK')
end HeckeFamilies
end

-- HeckeUniform
section
namespace HeckeUniform
open HeckeFamilies Conjectures.Goldbach.RedTeamAGeometryProgressionShadow_aux
theorem uniform_threshold : ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, Shadow D N := by
  obtain ⟨C₂, hC₂, hmain⟩ := HeckeEntropy.marked_round_main
  obtain ⟨C₁, N₁, hC₁, hS⟩ := sieve_occupancy
  obtain ⟨C, c, N, hC, hc, hr⟩ := round_of_main hC₂ hmain hC₁ hS
  obtain ⟨Nch, hch⟩ := cheb_card
  obtain ⟨D, N', hD, hcore⟩ := core_of_marked_round hC hc hr hch
  exact shadow_of_marked_core hD hcore
end HeckeUniform
end

-- HeckeGoodRange
section
namespace HeckeGoodRange
open HeckeFamilies HeckeAssembly Conjectures.Goldbach.RedTeamAGeometryProgressionShadow_aux
def UnitRangeConclusion : Prop := by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
    ∀ E : Finset ℕ, E ⊆ Finset.range (n + 1) →
      ∃ U : Finset ℕ, U ⊆ E ∧ (∀ p ∈ U, n - p ∉ U) ∧
        ∀ l u q r : ℕ, l ≤ u → u ≤ n → 0 < q → r < q →
          let A := E ∩ prog l u q r
          let err := |2 * ((U ∩ prog l u q r).card : ℝ) - (A.card : ℝ)|
          err ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) ∧
            ((∀ p ∈ E, Nat.Prime p) →
              err ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) ∧
                ∀ j : ℕ, 0 < j →
                  |∑ p ∈ A.filter (fun p => |coefficient p| ≤ 1),
                    (2 * (if p ∈ U then (1 : ℝ) else 0) - 1) *
                      Real.log p * (coefficient p)^j| ≤
                    C * (n : ℝ) ^ (1 / 4 : ℝ) * (Real.log n) ^ (7 / 8 : ℝ))
def LabelRangeConclusion : Prop := by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
    ∀ E : Finset ℕ, E ⊆ Finset.range (n + 1) →
      ∀ v : ℕ → ℝ, ∃ U : Finset ℕ, U ⊆ E ∧ (∀ p ∈ U, n - p ∉ U) ∧
        ∀ l u q r : ℕ, l ≤ u → u ≤ n → 0 < q → r < q →
          let A := E ∩ prog l u q r
          let err := |2 * ((U ∩ prog l u q r).card : ℝ) - (A.card : ℝ)|
          err ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) ∧
            ((∀ p ∈ E, Nat.Prime p) →
              err ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) ∧
                ∀ j : ℕ, 0 < j →
                  |∑ p ∈ A.filter (fun p => |v p| ≤ 1),
                    (2 * (if p ∈ U then (1 : ℝ) else 0) - 1) *
                      Real.log p * (v p)^j| ≤
                    C * (n : ℝ) ^ (1 / 4 : ℝ) * (Real.log n) ^ (7 / 8 : ℝ))
private theorem signed_count (E U W : Finset ℕ) (hU : U ⊆ E) :
    (∑ p ∈ E ∩ W, (2 * (if p ∈ U then (1 : ℝ) else 0) - 1)) =
      2 * ((U ∩ W).card : ℝ) - ((E ∩ W).card : ℝ) := by
  classical
  have hc : (E ∩ W).filter (fun p => p ∈ U) = U ∩ W := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hU h.1, h.2⟩, h.1⟩⟩
  have hs : (∑ p ∈ E ∩ W, if p ∈ U then (1 : ℝ) else 0) =
      ((U ∩ W).card : ℝ) := by
    calc
      _ = ∑ _p ∈ (E ∩ W).filter (fun p => p ∈ U), (1 : ℝ) := by rw [Finset.sum_filter]
      _ = _ := by simp [hc]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
  simp
theorem label_from_shadow (hshadow : ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, Shadow D N) :
    LabelRangeConclusion := by
  classical
  obtain ⟨D, hD, N, hS⟩ := hshadow
  refine ⟨2 * D, by positivity, max 4 N, le_max_left _ _, ?_⟩
  intro n hn heven E hE label
  obtain ⟨U, hU, hpair, hwin⟩ := hS n ((le_max_right 4 N).trans hn) heven E hE label
  refine ⟨U, hU, hpair, ?_⟩
  intro l u q r hlu hun hq hr
  let G := D * (n : ℝ) ^ (1 / 4 : ℝ)
  let B := G / (Real.log n) ^ (1 / 8 : ℝ)
  let A := E ∩ prog l u q r
  let F := A.filter (fun p => |label p| ≤ 1)
  let s (p : ℕ) := 2 * (if p ∈ U then (1 : ℝ) else 0) - 1
  have hn4 : 4 ≤ n := (le_max_left 4 N).trans hn
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hGn : 0 ≤ G := by dsimp [G]; positivity
  have hBn : 0 ≤ B := div_nonneg hGn (Real.rpow_pos_of_pos hl _).le
  have hw := hwin Set.univ Set.ordConnected_univ l u q r hlu hun hq hr
  simp only [markProg_univ] at hw
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ G := hw.1
      _ ≤ 2 * D * (n : ℝ) ^ (1 / 4 : ℝ) := by dsimp [G] at *; linarith
  intro hprime
  refine ⟨(hw.2 hprime).trans ?_, ?_⟩
  · calc
      B ≤ 2 * B := by linarith
      _ = _ := by dsimp [B, G]; ring
  intro j hj
  have ht (J : Set ℝ) (hJ : J.OrdConnected) (k : ℕ) (hk : k < u) :
      |∑ p ∈ F.filter (fun p => k < p ∧ label p ∈ J), s p| ≤ B := by
    let K := Set.Icc (-1 : ℝ) 1 ∩ J
    have hK : K.OrdConnected := by dsimp [K]; infer_instance
    have hv := (hwin K hK (max l (k + 1)) u q r (max_le hlu (by omega)) hun hq hr).2 hprime
    have he : F.filter (fun p => k < p ∧ label p ∈ J) =
        E ∩ markProg label K (max l (k + 1)) u q r := by
      ext p
      simp only [F, A, Finset.mem_filter, Finset.mem_inter, mem_markProg, prog, Finset.mem_Icc,
        K, Set.mem_inter_iff, Set.mem_Icc, max_le_iff, abs_le, Nat.add_one_le_iff]
      tauto
    rw [he]
    change |∑ p ∈ E ∩ markProg label K (max l (k + 1)) u q r,
      (2 * (if p ∈ U then (1 : ℝ) else 0) - 1)| ≤ B
    rw [signed_count _ _ _ hU]
    exact hv
  have hm := HeckeZero.log_moments_of_window_thresholds F label s u B hBn
    (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp
      (Finset.mem_inter.mp (Finset.mem_filter.mp hp).1).2).1).2)
    (fun _ hp => (Finset.mem_filter.mp hp).2)
    (fun t _ _ k hk => ht (Set.Ici t) Set.ordConnected_Ici k hk)
    (fun t _ _ k hk => ht (Set.Iic (-t)) Set.ordConnected_Iic k hk) j hj
  have hlog : Real.log n / (Real.log n) ^ (1 / 8 : ℝ) = (Real.log n) ^ (7 / 8 : ℝ) := by
    apply (div_eq_iff (Real.rpow_pos_of_pos hl (1 / 8 : ℝ)).ne').mpr
    rw [← Real.rpow_add hl]
    norm_num
  calc
    _ ≤ 2 * (Real.log u * B) := hm
    _ ≤ 2 * (Real.log n * B) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (HeckeZero.log_nat_mono hun) hBn) (by norm_num)
    _ = 2 * D * (n : ℝ) ^ (1 / 4 : ℝ) * (Real.log n / (Real.log n) ^ (1 / 8 : ℝ)) := by
      dsimp [B, G]
      ring
    _ = _ := by rw [hlog]
theorem good_from_shadow (hshadow : ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, Shadow D N) :
    UnitRangeConclusion := by
  obtain ⟨C, hC, N, hN, h⟩ := label_from_shadow hshadow
  exact ⟨C, hC, N, hN, fun n hn he E hE => h n hn he E hE coefficient⟩
theorem good_range_all_positive_moments : UnitRangeConclusion :=
  good_from_shadow HeckeUniform.uniform_threshold
end HeckeGoodRange
end

-- HeckeSparseMoments
section
namespace HeckeSparseMoments
open HeckeAssembly
noncomputable def cutoff (n : ℕ) : ℝ :=
  Real.exp ((Real.log n) ^ (7 / 8 : ℝ) / 32)
noncomputable def degree (n : ℕ) : ℕ := 2 * ⌊(Real.log n) ^ (1 / 8 : ℝ)⌋₊
theorem power_bound (n : ℕ) (hn : 2 ≤ n) (x : ℝ) (hx : |x| ≤ cutoff n)
    (j : ℕ) (hj : j ≤ degree n) : |x ^ j| ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
  let L := Real.log (n : ℝ)
  have hnR : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hL : 0 < L := Real.log_pos hnR
  have hprod : L ^ (1 / 8 : ℝ) * L ^ (7 / 8 : ℝ) = L := by
    rw [← Real.rpow_add hL]
    norm_num
  have hj' : (j : ℝ) ≤ 2 * L ^ (1 / 8 : ℝ) := by
    have hfloor : (j : ℝ) ≤ 2 * (⌊L ^ (1 / 8 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hj
    exact hfloor.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
  rw [abs_pow]
  apply (pow_le_pow_left₀ (abs_nonneg _) hx j).trans
  rw [cutoff, ← Real.exp_nat_mul, Real.rpow_def_of_pos (by linarith : 0 < (n : ℝ)), Real.exp_le_exp]
  change (j : ℝ) * (L ^ (7 / 8 : ℝ) / 32) ≤ L * (1 / 16)
  have h := mul_le_mul_of_nonneg_right hj' (by positivity : 0 ≤ L ^ (7 / 8 : ℝ))
  nlinarith
theorem sparse_moments (n : ℕ) (hn : 2 ≤ n) (A : Finset ℕ)
    (hcard : (A.card : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ))
    (hsupp : ∀ p ∈ A, p ≤ n ∧ |coefficient p| ≤ cutoff n)
    (s : ℕ → ℝ) (hs : ∀ p ∈ A, |s p| ≤ 1) (j : ℕ) (hj : j ≤ degree n) :
    |∑ p ∈ A, s p * Real.log p * (coefficient p) ^ j| ≤ 16 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : Real.log (n : ℝ) ≤ 16 * (n : ℝ) ^ (1 / 16 : ℝ) := by
    rw [Real.rpow_def_of_pos hnR]
    linarith [Real.add_one_le_exp (Real.log (n : ℝ) * (1 / 16))]
  have hprod : (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) *
      (n : ℝ) ^ (1 / 16 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hnR, ← Real.rpow_add hnR]
    norm_num
  calc
    _ ≤ ∑ p ∈ A, |s p * Real.log p * (coefficient p) ^ j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ A, (16 * (n : ℝ) ^ (1 / 16 : ℝ)) * (n : ℝ) ^ (1 / 16 : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hle, hx⟩ := hsupp p hp
      have hlogp : 0 ≤ Real.log (p : ℝ) := by
        rcases Nat.eq_zero_or_pos p with rfl | h
        · simp
        · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
      have hls : |s p| * Real.log p ≤ 16 * (n : ℝ) ^ (1 / 16 : ℝ) :=
        (mul_le_of_le_one_left hlogp (hs p hp)).trans ((HeckeZero.log_nat_mono hle).trans hlog)
      rw [abs_mul, abs_mul, abs_of_nonneg hlogp]
      exact mul_le_mul hls (power_bound n hn _ hx j hj) (abs_nonneg _) (by positivity)
    _ = (A.card : ℝ) * ((16 * (n : ℝ) ^ (1 / 16 : ℝ)) * (n : ℝ) ^ (1 / 16 : ℝ)) := by simp
    _ ≤ (n : ℝ) ^ (1 / 8 : ℝ) * ((16 * (n : ℝ) ^ (1 / 16 : ℝ)) * (n : ℝ) ^ (1 / 16 : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 16 * (n : ℝ) ^ (1 / 4 : ℝ) := by rw [← hprod]; ring
end HeckeSparseMoments
end

-- HeckeStatement
section
namespace HeckeConclusion
def Frozen : Prop := by
  classical
  exact
    let tau : ℕ → ℤ := fun j => ((Polynomial.X : Polynomial ℤ) *
      (∏ k ∈ Finset.Icc 1 j, (1 - (Polynomial.X : Polynomial ℤ)^k)^24)).coeff j
    let prog := fun (l u q r : ℕ) => (Finset.Icc l u).filter (fun p => p % q=r)
    let x := fun p : ℕ => (tau p:ℝ)/(2*(p:ℝ)^(11/2:ℝ))
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      ∀ E : Finset ℕ, E ⊆ Finset.range (n+1) →
        ∃ U : Finset ℕ, U ⊆ E ∧ (∀ p ∈ U, n-p ∉ U) ∧
          ∀ l u q r : ℕ, l ≤ u → u ≤ n → 0 < q → r < q →
            let A := E ∩ prog l u q r
            let err := |2*((U ∩ prog l u q r).card:ℝ)-(A.card:ℝ)|
            err ≤ C*(n:ℝ)^(1/4:ℝ) ∧
              ((∀ p ∈ E, Nat.Prime p) →
                err ≤ C*(n:ℝ)^(1/4:ℝ)/(Real.log n)^(1/8:ℝ) ∧
                  ∀ j : ℕ, j ≤ 2*⌊(Real.log n)^(1/8:ℝ)⌋₊ →
                    |∑ p ∈ A, (2*(if p ∈ U then (1:ℝ) else 0)-1)*Real.log p*(x p)^j|
                      ≤ C*(n:ℝ)^(1/4:ℝ)*(Real.log n)^(7/8:ℝ))
end HeckeConclusion
end

-- HeckeExceptionalMass
section
namespace HeckeExceptionalMass
open HeckeAssembly HeckeSparseMoments Conjectures.Goldbach.RedTeamAGeometryProgressionShadow_aux
noncomputable def exceptPrimes (n : ℕ) (b : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (n + 1)).filter (fun p => p.Prime ∧ b < |coefficient p|)
noncomputable def mass (n : ℕ) (b : ℝ) : ℝ :=
  ∑ p ∈ exceptPrimes n b, Real.log p * |coefficient p| ^ degree n
def MassBudget : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∃ M : ℝ, 0 ≤ M ∧ ∃ N : ℕ, ∀ n ≥ N,
    ∃ b : ℝ, 1 ≤ b ∧ b ^ degree n ≤ K ∧
      mass n b ≤ M * (n : ℝ) ^ (1 / 4 : ℝ) * (Real.log n) ^ (7 / 8 : ℝ)
private theorem log_nonneg_nat (p : ℕ) : 0 ≤ Real.log (p : ℝ) := by
  rcases Nat.eq_zero_or_pos p with rfl | h
  · simp
  · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
theorem of_mass_budget (h : MassBudget) : HeckeConclusion.Frozen := by
  classical
  obtain ⟨K,hK,M,hM,N,hb⟩ := h
  obtain ⟨C,hC,N₀,h₀,hG⟩ := HeckeGoodRange.label_from_shadow HeckeUniform.uniform_threshold
  have hCK : C ≤ C*K := le_mul_of_one_le_right hC.le hK
  have hconst : C ≤ C*K + M := by linarith
  refine ⟨C*K+M, by linarith, max N₀ N, by omega, ?_⟩
  intro n hn heven E hE
  have hn₀ : N₀ ≤ n := by omega
  obtain ⟨b,hb1,hbj,hmass⟩ := hb n (by omega)
  have hb0 : 0 < b := by linarith
  let v (p : ℕ) := coefficient p / b
  obtain ⟨U,hU,hpair,hwin⟩ := hG n hn₀ heven E hE v
  refine ⟨U,hU,hpair,?_⟩
  intro l u q r hlu hun hq hr
  have hw := hwin l u q r hlu hun hq hr
  let G := (n : ℝ) ^ (1 / 4 : ℝ)
  let L := (Real.log n) ^ (7 / 8 : ℝ)
  have hG0 : 0 ≤ G := by dsimp [G]; positivity
  have hL0 : 0 ≤ L := Real.rpow_nonneg (log_nonneg_nat n) _
  have hsize := mul_le_mul_of_nonneg_right hconst hG0
  have hden : 0 ≤ (Real.log n) ^ (1 / 8 : ℝ) := Real.rpow_nonneg (log_nonneg_nat n) _
  refine ⟨hw.1.trans hsize, ?_⟩
  intro hprime
  have hwp := hw.2 hprime
  refine ⟨hwp.1.trans (div_le_div_of_nonneg_right hsize hden), ?_⟩
  intro j hj
  by_cases hj0 : j = 0
  · subst j
    have hz := HeckeZero.zero_from_window_bounds E U n l u q r (C*K+M)
      (by linarith) (h₀.trans hn₀) hU hlu hun (fun k hk =>
        ((hwin k u q r hk hun hq hr).2 hprime).1.trans (div_le_div_of_nonneg_right hsize hden))
    simpa only [HeckeZero.prog, pow_zero, mul_one] using hz
  let A := E ∩ prog l u q r
  let F := A.filter (fun p => |v p| ≤ 1)
  let T := A.filter (fun p => ¬ |v p| ≤ 1)
  let s (p : ℕ) := 2 * (if p ∈ U then (1 : ℝ) else 0) - 1
  let w (p : ℕ) := s p * Real.log p * (coefficient p) ^ j
  have hs (p : ℕ) : |s p| = 1 := by by_cases hp : p ∈ U <;> norm_num [s, hp]
  have split : (∑ p ∈ A, w p) = (∑ p ∈ F, w p) + ∑ p ∈ T, w p :=
    (Finset.sum_filter_add_sum_filter_not A (fun p => |v p| ≤ 1) w).symm
  have hval (p : ℕ) : coefficient p = b * v p := by dsimp [v]; field_simp
  have scale : (∑ p ∈ F, w p) = b ^ j * ∑ p ∈ F, s p * Real.log p * (v p)^j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    dsimp only [w]
    rw [hval p, mul_pow]
    ring
  have hgood : |∑ p ∈ F, w p| ≤ K * (C * G * L) := by
    rw [scale, abs_mul, abs_of_nonneg (pow_nonneg hb0.le _)]
    exact mul_le_mul ((pow_le_pow_right₀ hb1 hj).trans hbj) (hwp.2 j (Nat.pos_of_ne_zero hj0))
      (abs_nonneg _) (by positivity)
  have hbad (p : ℕ) (hp : p ∈ T) : p ∈ exceptPrimes n b := by
    obtain ⟨hpA,hpbad⟩ := Finset.mem_filter.mp hp
    have hpE := (Finset.mem_inter.mp hpA).1
    have hlt : b < |coefficient p| := by
      dsimp [v] at hpbad
      rw [abs_div, abs_of_pos hb0, div_le_one hb0] at hpbad
      exact lt_of_not_ge hpbad
    exact Finset.mem_filter.mpr ⟨hE hpE, hprime p hpE, hlt⟩
  have hsmall : |∑ p ∈ T, w p| ≤ mass n b := by
    calc _ ≤ ∑ p ∈ T, |w p| := Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ p ∈ T, Real.log p * |coefficient p| ^ degree n := by
           apply Finset.sum_le_sum
           intro p hp
           have hgt := (Finset.mem_filter.mp (hbad p hp)).2.2
           simp only [w,abs_mul,abs_pow,hs,one_mul,abs_of_nonneg (log_nonneg_nat p)]
           exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hb1.trans hgt.le) hj) (log_nonneg_nat p)
         _ ≤ mass n b := Finset.sum_le_sum_of_subset_of_nonneg (fun _ => hbad _)
           (fun p _ _ => mul_nonneg (log_nonneg_nat p) (pow_nonneg (abs_nonneg _) _))
  change |∑ p ∈ A, w p| ≤ (C*K+M)*G*L
  rw [split]
  calc _ ≤ |∑ p ∈ F, w p| + |∑ p ∈ T, w p| := abs_add_le _ _
       _ ≤ K*(C*G*L) + M*G*L := add_le_add hgood (hsmall.trans hmass)
       _ = (C*K+M)*G*L := by ring
end HeckeExceptionalMass
end

-- HeckeNearOneRadius
section
namespace HeckeNearOneRadius
open Filter HeckeAssembly HeckeSparseMoments
private theorem prime_uniform {P : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hp : ∀ p ≥ P, p.Prime → |coefficient p| ≤ Real.exp (c / (Real.log p) ^ (1 / 8 : ℝ))) :
    ∃ B : ℝ, ∀ p : ℕ, p.Prime → |coefficient p| ≤ B := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨Q, hQ⟩ := eventually_atTop.1 (hlog.eventually_ge_atTop 1)
  let S : ℝ := ∑ p ∈ Finset.range (max P Q), |coefficient p|
  refine ⟨max S (Real.exp c), fun p hpr => ?_⟩
  by_cases hs : p < max P Q
  · apply le_trans _ (le_max_left _ _)
    exact Finset.single_le_sum (fun i _ => abs_nonneg (coefficient i)) (Finset.mem_range.mpr hs)
  · have hPQ : max P Q ≤ p := Nat.le_of_not_gt hs
    apply le_trans _ (le_max_right _ _)
    apply (hp p (le_trans (le_max_left _ _) hPQ) hpr).trans
    apply Real.exp_le_exp.mpr
    apply div_le_self hc
    exact Real.one_le_rpow (hQ p ((le_max_right _ _).trans hPQ)) (by norm_num)
private theorem compare_logs {n p : ℕ} (hn : 1 ≤ Real.log n) (hp : p.Prime)
    (hnp : (n : ℝ) ^ (1 / 8 : ℝ) < p) :
    (Real.log n) ^ (1 / 8 : ℝ) ≤ 8 * (Real.log p) ^ (1 / 8 : ℝ) := by
  have hnr : 0 < (n : ℝ) := by
    by_contra! h
    have hn0 : n = 0 := by exact_mod_cast (le_antisymm h (Nat.cast_nonneg n))
    norm_num [hn0] at hn
  have hpr : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos hpr
  have hll := Real.log_lt_log (Real.rpow_pos_of_pos hnr _) hnp
  rw [Real.log_rpow hnr] at hll
  calc
    (Real.log n) ^ (1 / 8 : ℝ) ≤ (8 * Real.log p) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    _ = (8 : ℝ) ^ (1 / 8 : ℝ) * (Real.log p) ^ (1 / 8 : ℝ) :=
      Real.mul_rpow (by norm_num) hlp.le
    _ ≤ 8 * (Real.log p) ^ (1 / 8 : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hlp.le _)
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (8 : ℝ))
        (by norm_num : (1 / 8 : ℝ) ≤ 1)
theorem near_one_radius
    (hne : ∃ P : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ p ≥ P, p.Prime →
      |coefficient p| ≤ Real.exp (c / (Real.log p) ^ (1 / 8 : ℝ))) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ b : ℝ, 1 ≤ b ∧ b ^ degree n ≤ K ∧
      ∀ p ≤ n, p.Prime → b < |coefficient p| →
        (p : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) ∧ |coefficient p| ≤ cutoff n := by
  obtain ⟨P, c, hc, hprim⟩ := hne
  obtain ⟨B, hB⟩ := prime_uniform hc hprim
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hseven := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 8)).comp hlog
  have heighth := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlarge : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n ∧
      (P : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) ∧ 32 * B ≤ (Real.log n) ^ (7 / 8 : ℝ) :=
    (hlog.eventually_ge_atTop 1).and
      ((heighth.eventually_ge_atTop (P : ℝ)).and (hseven.eventually_ge_atTop (32 * B)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlarge
  let a := 8 * c + 1
  have ha : 0 ≤ a := by dsimp [a]; linarith
  refine ⟨Real.exp (2 * a), Real.one_le_exp (by positivity), N, fun n hn => ?_⟩
  obtain ⟨hnlog, hnP, hnB⟩ := hN n hn
  let L := (Real.log n) ^ (1 / 8 : ℝ)
  have hL : 0 < L := Real.rpow_pos_of_pos (by linarith) _
  have hdeg : (degree n : ℝ) ≤ 2 * L := by
    have hfloor := Nat.floor_le hL.le
    simp only [degree, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hfloor (by norm_num)
  refine ⟨Real.exp (a / L), Real.one_le_exp (div_nonneg ha hL.le), ?_, ?_⟩
  · rw [← Real.exp_nat_mul, Real.exp_le_exp]
    calc
      (degree n : ℝ) * (a / L) ≤ (2 * L) * (a / L) :=
        mul_le_mul_of_nonneg_right hdeg (div_nonneg ha hL.le)
      _ = 2 * a := by field_simp
  · intro p _ hpr hbad
    constructor
    · by_contra! hnp
      have hpP : P ≤ p := by exact_mod_cast (hnP.trans hnp.le)
      have hp1 : 1 < (p : ℝ) := by exact_mod_cast hpr.one_lt
      have hpL : 0 < (Real.log p) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos (Real.log_pos hp1) _
      apply (not_lt_of_ge ((hprim p hpP hpr).trans (Real.exp_le_exp.mpr ?_))) hbad
      apply (div_le_div_iff₀ hpL hL).mpr
      have hm := mul_le_mul_of_nonneg_left (compare_logs hnlog hpr hnp) hc
      change c * L ≤ (8 * c + 1) * (Real.log p) ^ (1 / 8 : ℝ)
      dsimp only [L]
      nlinarith
    · apply (hB p hpr).trans
      unfold cutoff
      linarith [Real.add_one_le_exp ((Real.log n) ^ (7 / 8 : ℝ) / 32)]
end HeckeNearOneRadius
end

-- HeckeNearOneConclusion
section
namespace HeckeNearOneConclusion
open HeckeAssembly HeckeSparseMoments HeckeExceptionalMass Filter
theorem near_one_mass_budget (hne : ∃ P : ℕ, ∃ c : ℝ, 0 ≤ c ∧
    ∀ p ≥ P, p.Prime → |coefficient p| ≤ Real.exp (c / (Real.log p) ^ (1 / 8 : ℝ))) :
    MassBudget := by
  classical
  obtain ⟨K,hK,N,h⟩ := HeckeNearOneRadius.near_one_radius hne
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨Q,hQ⟩ := eventually_atTop.1 (hlog.eventually_ge_atTop 1)
  refine ⟨K,hK,16,by norm_num,max N (max 2 Q),?_⟩
  intro n hn
  obtain ⟨b,hb,hpow,he⟩ := h n (by omega)
  refine ⟨b,hb,hpow,?_⟩
  let A := exceptPrimes n b
  have hpts (p : ℕ) (hp : p ∈ A) : p.Prime ∧ p ≤ n ∧
      (p : ℝ) ≤ (n : ℝ)^(1/8:ℝ) ∧ |coefficient p| ≤ cutoff n := by
    obtain ⟨hpR,hpr,hbad⟩ := Finset.mem_filter.mp hp
    have hpn := Finset.mem_range_succ_iff.mp hpR
    exact ⟨hpr,hpn,he p hpn hpr hbad⟩
  have hsub : A ⊆ Finset.Icc 1 ⌊(n : ℝ) ^ (1/8:ℝ)⌋₊ := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(hpts p hp).1.one_le, Nat.le_floor (hpts p hp).2.2.1⟩
  have hc : A.card ≤ ⌊(n : ℝ) ^ (1/8:ℝ)⌋₊ := by
    simpa [Nat.card_Icc] using Finset.card_le_card hsub
  have hcR : (A.card : ℝ) ≤ (n : ℝ) ^ (1/8:ℝ) :=
    (show (A.card : ℝ) ≤ (⌊(n : ℝ) ^ (1/8:ℝ)⌋₊ : ℝ) by exact_mod_cast hc).trans
      (Nat.floor_le (by positivity))
  have hm := sparse_moments n (by omega) A hcR (fun p hp =>
    ⟨(hpts p hp).2.1, (hpts p hp).2.2.2⟩) (fun _ => 1) (by simp) (degree n) le_rfl
  have heven : Even (degree n) := even_two_mul _
  have hs : mass n b = ∑ p ∈ A, (1 : ℝ) * Real.log p * (coefficient p)^degree n := by
    unfold mass
    apply Finset.sum_congr rfl
    intro p _
    simp only [one_mul, ← abs_pow, abs_of_nonneg (heven.pow_nonneg (coefficient p))]
  have hlogn := hQ n (by omega)
  have hL : 1 ≤ (Real.log n)^(7/8:ℝ) := Real.one_le_rpow hlogn (by norm_num)
  rw [hs]
  exact (le_abs_self _).trans (hm.trans (le_mul_of_one_le_right (by positivity) hL))
theorem of_near_one (hne : ∃ P : ℕ, ∃ c : ℝ, 0 ≤ c ∧
    ∀ p ≥ P, p.Prime → |coefficient p| ≤ Real.exp (c / (Real.log p) ^ (1 / 8 : ℝ))) :
    HeckeConclusion.Frozen :=
  of_mass_budget (near_one_mass_budget hne)
end HeckeNearOneConclusion
end

-- HeckeArithmeticBridge
section
namespace HeckeArithmetic
noncomputable def tau (n : ℕ) : ℂ :=
  (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n
open Filter Topology Metric
lemma exp_sub_one_le_mul (x B : ℝ) (hx : 0 ≤ x) (hxB : x ≤ B) :
    Real.exp x - 1 ≤ x * Real.exp B := by
  have h := Real.add_one_le_exp (-x)
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h3 : Real.exp x ≤ Real.exp B := Real.exp_le_exp.2 hxB
  have h4 : 0 < Real.exp x := Real.exp_pos x
  nlinarith
lemma norm_prod_pow_sub_one_le (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (q : ℂ) (hq : ‖q‖ = r)
    (N : ℕ) (t : Finset ℕ) :
    ‖(∏ i ∈ t, (1 - q ^ (i + N + 1))) ^ 24 - 1‖ ≤
      Real.exp (24 * (Real.exp (2 * r ^ (N + 1)) - 1)) - 1 := by
  have hsum : ∑ i ∈ t, ‖-q ^ (i + N + 1)‖ ≤ 2 * r ^ (N + 1) := by
    have hs : Summable fun i : ℕ => r ^ (i + N + 1) := by
      have := summable_geometric_of_lt_one hr0 (by linarith : r < 1)
      simpa [pow_add, mul_comm, mul_assoc] using (this.mul_left (r ^ (N + 1)))
    calc ∑ i ∈ t, ‖-q ^ (i + N + 1)‖ = ∑ i ∈ t, r ^ (i + N + 1) := by simp [hq]
      _ ≤ ∑' i, r ^ (i + N + 1) := hs.sum_le_tsum t (fun i _ => by positivity)
      _ = r ^ (N + 1) * (1 - r)⁻¹ := by
          rw [← tsum_geometric_of_lt_one hr0 (by linarith)]
          rw [← tsum_mul_left]; congr 1; ext i; ring
      _ ≤ 2 * r ^ (N + 1) := by
          have : (1 - r)⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          nlinarith [pow_nonneg hr0 (N + 1)]
  have h1 := Finset.norm_prod_one_add_sub_one_le t (fun i => -q ^ (i + N + 1))
  simp only [← sub_eq_add_neg] at h1
  set d := ∏ i ∈ t, (1 - q ^ (i + N + 1)) - 1 with hd
  have hd' : ‖d‖ ≤ Real.exp (2 * r ^ (N + 1)) - 1 :=
    h1.trans (by gcongr)
  have h2 := Finset.norm_prod_one_add_sub_one_le (Finset.range 24) (fun _ => d)
  simp only [Finset.prod_const, Finset.card_range, Finset.sum_const, nsmul_eq_mul] at h2
  have e : ∏ i ∈ t, (1 - q ^ (i + N + 1)) = 1 + d := by rw [hd]; ring
  rw [e]
  refine h2.trans ?_
  have : ((24 : ℕ) : ℝ) * ‖d‖ ≤ 24 * (Real.exp (2 * r ^ (N + 1)) - 1) := by
    push_cast; gcongr
  have := Real.exp_le_exp.2 this
  linarith
lemma multipliable_tail (N : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable fun i : ℕ => 1 - q ^ (i + N + 1) := by
  apply multipliable_one_add_of_summable (f := fun i : ℕ => -q ^ (i + N + 1))
  have := summable_geometric_of_lt_one (norm_nonneg q) hq
  simpa [pow_add, mul_comm, mul_assoc] using (this.mul_left (‖q‖ ^ (N + 1)))
lemma norm_tail_pow_sub_one_le (N : ℕ) (q : ℂ) (hq : ‖q‖ ≤ 1 / 2) :
    ‖(∏' i : ℕ, (1 - q ^ (i + N + 1))) ^ 24 - 1‖ ≤
      Real.exp (24 * (Real.exp (2 * ‖q‖ ^ (N + 1)) - 1)) - 1 := by
  have hm := multipliable_tail N (q := q) (by linarith)
  have hc : Continuous fun x : ℂ => ‖x ^ 24 - 1‖ := by fun_prop
  have ht := (hc.tendsto _).comp hm.hasProd
  refine le_of_tendsto' ht fun t => ?_
  exact norm_prod_pow_sub_one_le ‖q‖ (norm_nonneg _) hq q rfl N t
lemma tail_isBigO (N : ℕ) :
    (fun q : ℂ => (∏' i : ℕ, (1 - q ^ (i + N + 1))) ^ 24 - 1) =O[𝓝 0] fun q => ‖q‖ ^ (N + 1) := by
  refine Asymptotics.IsBigO.of_bound (24 * 2 * Real.exp 2 * Real.exp (48 * Real.exp 2)) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
  have hq' : ‖q‖ ≤ 1 / 2 := by rw [mem_ball_zero_iff] at hq; exact hq.le
  have h0 := norm_tail_pow_sub_one_le N q hq'
  set u := ‖q‖ ^ (N + 1) with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
  have e1 := exp_sub_one_le_mul (2 * u) 2 (by positivity) (by linarith)
  have hy0 : 0 ≤ Real.exp (2 * u) - 1 := by
    have := Real.one_le_exp (by positivity : 0 ≤ 2 * u); linarith
  have e2 := exp_sub_one_le_mul (24 * (Real.exp (2 * u) - 1)) (48 * Real.exp 2) (by positivity)
    (by
      have : Real.exp (2 * u) - 1 ≤ 2 * Real.exp 2 := by
        refine e1.trans ?_
        nlinarith [Real.exp_pos 2]
      linarith)
  have e3 : 24 * (Real.exp (2 * u) - 1) ≤ 24 * (2 * u * Real.exp 2) := by linarith
  have hB := Real.exp_pos (48 * Real.exp 2)
  rw [Real.norm_of_nonneg hu0]
  calc _ ≤ _ := h0
    _ ≤ _ := e2
    _ ≤ 24 * (2 * u * Real.exp 2) * Real.exp (48 * Real.exp 2) := by gcongr
    _ = _ := by ring
open Polynomial in
lemma coeff_eq_zero_of_isBigO (R : ℂ[X]) (M : ℕ)
    (h : (fun q : ℂ => R.eval q) =O[𝓝 0] fun q => ‖q‖ ^ M) : ∀ k < M, R.coeff k = 0 := by
  by_contra hcon
  push Not at hcon
  classical
  let k := Nat.find hcon
  have hk : k < M ∧ R.coeff k ≠ 0 := Nat.find_spec hcon
  have hmin : ∀ j < k, R.coeff j = 0 := fun j hj => by
    have := Nat.find_min hcon hj
    push Not at this
    exact this (hj.trans hk.1)
  obtain ⟨S, hS⟩ := (Polynomial.X_pow_dvd_iff.2 hmin)
  have hS0 : S.coeff 0 = R.coeff k := by
    rw [hS]; simp [coeff_X_pow_mul']
  obtain ⟨C, hC⟩ := h.bound
  have hlim : Tendsto (fun q : ℂ => S.eval q) (𝓝[≠] 0) (𝓝 0) := by
    have hO : (fun q : ℂ => S.eval q) =O[𝓝[≠] 0] fun q => ‖q‖ ^ (M - k) := by
      refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with q hq hq0
      have hq0' : q ≠ 0 := hq0
      have hpos : 0 < ‖q‖ ^ k := pow_pos (norm_pos_iff.2 hq0') k
      have : ‖q‖ ^ k * ‖S.eval q‖ ≤ ‖q‖ ^ k * (C * ‖q‖ ^ (M - k)) := by
        have e : ‖q‖ ^ M = ‖q‖ ^ k * ‖q‖ ^ (M - k) := by rw [← pow_add]; congr 1; omega
        rw [hS] at hq
        simp only [eval_mul, eval_pow, eval_X, norm_mul, norm_pow, norm_norm] at hq
        rw [e] at hq
        linarith
      simpa using le_of_mul_le_mul_left this hpos
    refine hO.trans_tendsto ?_
    have : Tendsto (fun q : ℂ => ‖q‖ ^ (M - k)) (𝓝 0) (𝓝 (‖(0 : ℂ)‖ ^ (M - k))) :=
      (continuous_norm.pow _).tendsto 0
    rw [norm_zero, zero_pow (by omega)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun q : ℂ => S.eval q) (𝓝[≠] 0) (𝓝 (S.eval 0)) :=
    (S.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have := tendsto_nhds_unique hc hlim
  rw [← Polynomial.coeff_zero_eq_eval_zero] at this
  exact hk.2 (hS0 ▸ this)
open Polynomial in
lemma coeff_eq_of_isBigO (f : ℂ → ℂ) (a : ℕ → ℂ)
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) 0) (Q : ℂ[X]) (M : ℕ)
    (h : (fun q : ℂ => f q - Q.eval q) =O[𝓝 0] fun q => ‖q‖ ^ M) :
    ∀ k < M, a k = Q.coeff k := by
  have h1 := hf.isBigO_sub_partialSum_pow M
  simp only [zero_add] at h1
  have hT : ∀ q : ℂ, (FormalMultilinearSeries.ofScalars ℂ a).partialSum M q =
      (∑ k ∈ Finset.range M, C (a k) * X ^ k).eval q := by
    intro q
    simp only [FormalMultilinearSeries.partialSum,
      FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, eval_finsetSum,
      eval_mul, eval_C, eval_pow, eval_X]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have h2 : (fun q : ℂ => (∑ k ∈ Finset.range M, C (a k) * X ^ k - Q).eval q) =O[𝓝 0]
      fun q => ‖q‖ ^ M := by
    have := (h.sub h1)
    refine this.congr_left fun q => ?_
    simp [hT]
  intro k hk
  have := coeff_eq_zero_of_isBigO _ M h2 k hk
  rw [coeff_sub, finsetSum_coeff] at this
  simp only [coeff_C_mul, coeff_X_pow] at this
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp [hk])] at this
  simpa [sub_eq_zero] using this
open Polynomial ModularForm UpperHalfPlane in
theorem tau_eq_coeff_prod_complex (n N : ℕ) (hn : n ≤ N + 1) :
    tau n = ((X * ∏ i ∈ Finset.range N, (1 - X ^ (i + 1)) ^ 24 : ℂ[X]).coeff n) := by
  set f := cuspFunction 1 discriminant with hfdef
  have hdiff : DifferentiableOn ℂ f (ball 0 1) := by
    refine DifferentiableOn.congr ?_ discriminant_cuspFunction_eqOn
    exact differentiableOn_id.mul (differentiableOn_tprod_one_sub_pow_pow 24)
  have han : AnalyticAt ℂ f 0 :=
    hdiff.analyticAt (by simpa using ball_mem_nhds (0 : ℂ) zero_lt_one)
  have hps : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ
      fun m => (qExpansion 1 discriminant).coeff m) 0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  refine coeff_eq_of_isBigO f _ hps _ (N + 2) ?_ n (by omega)
  set P : ℂ → ℂ := fun q => ∏ i ∈ Finset.range N, (1 - q ^ (i + 1)) ^ 24 with hP
  have hPc : Continuous P := by simp only [hP]; fun_prop
  have hb1 : (fun q : ℂ => P q) =O[𝓝 0] fun _ => (1 : ℝ) := by
    simpa using (hPc.tendsto 0).isBigO_one ℝ
  have hid : (fun q : ℂ => q) =O[𝓝 0] fun q : ℂ => ‖q‖ :=
    Asymptotics.isBigO_norm_right.2 (Asymptotics.isBigO_refl _ _)
  have hb2 := hb1.mul ((tail_isBigO N).mul hid)
  have hb3 : (fun q : ℂ => P q * (((∏' i : ℕ, (1 - q ^ (i + N + 1))) ^ 24 - 1) * q))
      =O[𝓝 0] fun q => ‖q‖ ^ (N + 2) := by
    refine hb2.congr_right (fun q => ?_)
    ring
  refine hb3.congr' ?_ ?_
  · filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
    have hq1 : ‖q‖ < 1 := by simpa using hq
    have hm := multipliable_one_sub_pow hq1
    have hmt := multipliable_tail N hq1
    have hm24 : Multipliable fun i : ℕ => (1 - q ^ (i + N + 1)) ^ 24 :=
      (hmt.hasProd.pow 24).multipliable
    have hsplit : (∏ i ∈ Finset.range N, (1 - q ^ (i + 1)) ^ 24) *
        ∏' i : ℕ, (1 - q ^ (i + N + 1)) ^ 24 = ∏' i : ℕ, (1 - q ^ (i + 1)) ^ 24 :=
      Multipliable.prod_mul_tprod_nat_mul' (f := fun i : ℕ => (1 - q ^ (i + 1)) ^ 24) hm24
    have hG : ∏' i : ℕ, (1 - q ^ (i + N + 1)) ^ 24 = (∏' i : ℕ, (1 - q ^ (i + N + 1))) ^ 24 :=
      hmt.tprod_pow 24
    rw [hfdef, discriminant_cuspFunction_eqOn hq]
    simp only [hP, eval_mul, eval_X, eval_prod, eval_pow, eval_sub, eval_one]
    rw [← hsplit]
    rw [hG]
    ring
  · exact Filter.EventuallyEq.rfl
open Polynomial in
theorem tau_eq_coeff_prod (n N : ℕ) (hn : n ≤ N + 1) :
    tau n = (((X * ∏ i ∈ Finset.range N, (1 - X ^ (i + 1)) ^ 24 : ℤ[X]).coeff n : ℤ) : ℂ) := by
  rw [tau_eq_coeff_prod_complex n N hn]
  have := Polynomial.coeff_map (Int.castRingHom ℂ) (p := (X * ∏ i ∈ Finset.range N,
    (1 - X ^ (i + 1)) ^ 24 : ℤ[X])) (n := n)
  simp only [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_prod, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_one, eq_intCast] at this
  simpa using this
theorem frozenTau_eq_discriminant_coeff (n : ℕ) :
    ((HeckeNormalization.frozenTau n : ℤ) : ℂ) =
      (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n := by
  rw [HeckeNormalization.frozenTau_eq_range]
  exact (tau_eq_coeff_prod n n (by omega)).symm
end HeckeArithmetic
end

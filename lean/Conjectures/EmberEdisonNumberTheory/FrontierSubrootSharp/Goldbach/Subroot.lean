import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.Subroot (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset
open scoped Classical

namespace Subroot

theorem addEnergy_le_cast (A : Finset ℕ) :
    Finset.addEnergy A A ≤
      Finset.addEnergy (A.image (Nat.cast : ℕ → ℤ)) (A.image (Nat.cast : ℕ → ℤ)) := by
  unfold Finset.addEnergy
  refine Finset.card_le_card_of_injOn
    (fun x : (ℕ × ℕ) × ℕ × ℕ => (((x.1.1 : ℤ), (x.1.2 : ℤ)), ((x.2.1 : ℤ), (x.2.2 : ℤ)))) ?_ ?_
  · rintro ⟨⟨a₁, a₂⟩, b₁, b₂⟩ hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hx
    refine ⟨⟨⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2⟩,
      Finset.mem_image_of_mem _ h3, Finset.mem_image_of_mem _ h4⟩, ?_⟩
    exact_mod_cast h5
  · rintro ⟨⟨a₁, a₂⟩, b₁, b₂⟩ _ ⟨⟨a₁', a₂'⟩, b₁', b₂'⟩ _ h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    simp only [Prod.mk.injEq]
    exact h

theorem prog_count (S : Finset ℕ) (a d : ℤ) (H : ℕ) (hd : d ≠ 0) :
    ∃ n₀ d' : ℕ, 0 < d' ∧
      ((range H).filter (fun j : ℕ => a + d * (j : ℤ) ∈ S.image (Nat.cast : ℕ → ℤ))).card ≤
        ((range H).filter (fun j : ℕ => n₀ + d' * j ∈ S)).card := by
  rcases ((range H).filter
      (fun j : ℕ => a + d * (j : ℤ) ∈ S.image (Nat.cast : ℕ → ℤ))).eq_empty_or_nonempty with
    hempty | hne
  · exact ⟨0, 1, Nat.one_pos, by rw [hempty, Finset.card_empty]; exact Nat.zero_le _⟩
  · obtain ⟨j₀, hj₀, hmin⟩ :=
      Finset.exists_min_image _ (fun j : ℕ => a + d * (j : ℤ)) hne
    obtain ⟨hj₀H, hj₀mem⟩ := Finset.mem_filter.mp hj₀
    obtain ⟨n₀, hn₀S, hn₀⟩ := Finset.mem_image.mp hj₀mem
    have hj₀H' : j₀ < H := Finset.mem_range.mp hj₀H
    have key : ∀ j ∈ (range H).filter
        (fun j : ℕ => a + d * (j : ℤ) ∈ S.image (Nat.cast : ℕ → ℤ)),
        d * ((j : ℤ) - j₀) = (d.natAbs : ℤ) * ((((j : ℤ) - j₀).natAbs : ℕ) : ℤ) := by
      intro j hj
      have hle : a + d * (j₀ : ℤ) ≤ a + d * (j : ℤ) := hmin j hj
      have hnn : 0 ≤ d * ((j : ℤ) - j₀) := by rw [mul_sub]; linarith
      rw [Int.natCast_natAbs, Int.natCast_natAbs, ← abs_mul, abs_of_nonneg hnn]
    refine ⟨n₀, d.natAbs, Int.natAbs_pos.mpr hd, ?_⟩
    refine Finset.card_le_card_of_injOn (fun j : ℕ => ((j : ℤ) - j₀).natAbs) ?_ ?_
    · intro j hj
      have hj' := Finset.mem_coe.mp hj
      obtain ⟨hjH, hjmem⟩ := Finset.mem_filter.mp hj'
      obtain ⟨m, hmS, hm⟩ := Finset.mem_image.mp hjmem
      have hjH' : j < H := Finset.mem_range.mp hjH
      have hval : ((n₀ + d.natAbs * ((j : ℤ) - j₀).natAbs : ℕ) : ℤ) = (m : ℤ) := by
        rw [Nat.cast_add, Nat.cast_mul, ← key j hj', hn₀, hm]; ring
      have hnat : n₀ + d.natAbs * ((j : ℤ) - j₀).natAbs = m := Nat.cast_injective hval
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩)
      · show ((j : ℤ) - j₀).natAbs < H
        omega
      · show n₀ + d.natAbs * ((j : ℤ) - j₀).natAbs ∈ S
        rw [hnat]; exact hmS
    · intro j hj j' hj' hjj'
      have hjj : ((j : ℤ) - j₀).natAbs = ((j' : ℤ) - j₀).natAbs := hjj'
      have h1 : d * ((j : ℤ) - j₀) = d * ((j' : ℤ) - j₀) := by
        rw [key j (Finset.mem_coe.mp hj), key j' (Finset.mem_coe.mp hj'), hjj]
      have h2 := mul_left_cancel₀ hd h1
      omega

end Subroot
end Goldbach

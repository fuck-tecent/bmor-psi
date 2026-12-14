import Mathlib

/-
Four empty-support cases from the Visio-Vanitas sieve parity toolkit.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/verification/pkg3_typeI_and_obstructions/verify_w20_u4_capacity.py
-/

namespace VisioU4Capacity

open Finset

def sievedClass (H q r : ℕ) : Finset ℕ :=
  (Finset.range H).filter (fun p => p % q = r ∧ p.Prime ∧ Nat.Coprime p q)

abbrev deletedUpper (H p : ℕ) : Prop := 2 * p ≥ H ∧ (H - p).Prime

abbrev deletedBoth (H p : ℕ) : Prop := (H - p).Prime

noncomputable def weightedMass (w : ℕ → ℝ) (s : Finset ℕ) : ℝ := ∑ p ∈ s, w p * Real.log p

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem offset_55_mod_79 :
    ∀ k ∈ Finset.range 29, (55 + 79 * k).Prime → k = 16 ∨ k = 24 ∨ k = 28 := by
  intro k hk hprime
  have hbound := Finset.mem_range.mp hk
  interval_cases k <;> norm_num at hprime <;> norm_num

theorem class_2310_79_55 : sievedClass 2310 79 55 = {1319, 1951, 2267} := by
  ext p
  simp only [sievedClass, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hlt, ⟨hmod, hprime, hcop⟩⟩
    have hdecomp : p = 55 + 79 * (p / 79) := by
      exact (Nat.mod_add_div p 79).symm.trans (by rw [hmod])
    have hk : p / 79 ≤ 28 := by omega
    have hmem : p / 79 ∈ Finset.range 29 := Finset.mem_range.mpr (by omega)
    have hprim : (55 + 79 * (p / 79)).Prime := by
      rw [← hdecomp]
      exact hprime
    rcases offset_55_mod_79 (p / 79) hmem hprim with h1 | h2 | h3
    · have hp : p = 1319 := by
        rw [hdecomp, h1]
      simp [hp]
    · have hp : p = 1951 := by
        rw [hdecomp, h2]
      simp [hp]
    · have hp : p = 2267 := by
        rw [hdecomp, h3]
      simp [hp]
  · intro hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> exact ⟨by decide, by decide, by norm_num, by decide⟩

theorem deleted_2310_79_55 : ∀ p ∈ ({1319, 1951, 2267} : Finset ℕ), deletedUpper 2310 p := by
  intro p hp
  simp at hp
  rcases hp with rfl | rfl | rfl <;> norm_num [deletedUpper, deletedBoth]

theorem support_2310_79_55 :
    (sievedClass 2310 79 55).filter (fun p => ¬ deletedUpper 2310 p) = ∅ := by
  rw [class_2310_79_55]
  apply Finset.eq_empty_of_forall_notMem
  intro p hp
  have hmem : p ∈ ({1319, 1951, 2267} : Finset ℕ) := Finset.mem_filter.mp hp |>.1
  have hnd : ¬ deletedUpper 2310 p := Finset.mem_filter.mp hp |>.2
  exact hnd (deleted_2310_79_55 p hmem)

theorem weights_2310_79_55 :
    ∀ w : ℕ → ℝ, weightedMass w ((sievedClass 2310 79 55).filter
      (fun p => ¬ deletedUpper 2310 p)) = 0 := by
  intro w
  rw [support_2310_79_55]
  simp [weightedMass]

theorem mass_2310_79_55 : 0 < ∑ p ∈ ({1319, 1951, 2267} : Finset ℕ), Real.log p := by
  have hpos : ∀ i ∈ ({1319, 1951, 2267} : Finset ℕ), 0 < Real.log i := by
    intro i hi
    simp at hi
    rcases hi with rfl | rfl | rfl
    · exact Nat.Prime.log_pos (by norm_num : (1319 : ℕ).Prime)
    · exact Nat.Prime.log_pos (by norm_num : (1951 : ℕ).Prime)
    · exact Nat.Prime.log_pos (by norm_num : (2267 : ℕ).Prime)
  exact Finset.sum_pos hpos ⟨1319, by simp⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem offset_1_mod_53 :
    ∀ k ∈ Finset.range 44, (1 + 53 * k).Prime → k = 2 ∨ k = 14 ∨ k = 20 ∨ k = 32 := by
  intro k hk hprime
  have hbound := Finset.mem_range.mp hk
  interval_cases k <;> norm_num at hprime <;> norm_num

theorem class_2310_53_1 : sievedClass 2310 53 1 = {107, 743, 1061, 1697} := by
  ext p
  simp only [sievedClass, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hlt, ⟨hmod, hprime, hcop⟩⟩
    have hdecomp : p = 1 + 53 * (p / 53) := by
      exact (Nat.mod_add_div p 53).symm.trans (by rw [hmod])
    have hk : p / 53 ≤ 43 := by omega
    have hmem : p / 53 ∈ Finset.range 44 := Finset.mem_range.mpr (by omega)
    have hprim : (1 + 53 * (p / 53)).Prime := by
      rw [← hdecomp]
      exact hprime
    rcases offset_1_mod_53 (p / 53) hmem hprim with h1 | h2 | h3 | h4
    · have hp : p = 107 := by
        rw [hdecomp, h1]
      simp [hp]
    · have hp : p = 743 := by
        rw [hdecomp, h2]
      simp [hp]
    · have hp : p = 1061 := by
        rw [hdecomp, h3]
      simp [hp]
    · have hp : p = 1697 := by
        rw [hdecomp, h4]
      simp [hp]
  · intro hp
    simp at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by norm_num, by decide⟩

theorem deleted_2310_53_1 : ∀ p ∈ ({107, 743, 1061, 1697} : Finset ℕ), deletedBoth 2310 p := by
  intro p hp
  simp at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num [deletedUpper, deletedBoth]

theorem support_2310_53_1 :
    (sievedClass 2310 53 1).filter (fun p => ¬ deletedBoth 2310 p) = ∅ := by
  rw [class_2310_53_1]
  apply Finset.eq_empty_of_forall_notMem
  intro p hp
  have hmem : p ∈ ({107, 743, 1061, 1697} : Finset ℕ) := Finset.mem_filter.mp hp |>.1
  have hnd : ¬ deletedBoth 2310 p := Finset.mem_filter.mp hp |>.2
  exact hnd (deleted_2310_53_1 p hmem)

theorem weights_2310_53_1 :
    ∀ w : ℕ → ℝ, weightedMass w ((sievedClass 2310 53 1).filter
      (fun p => ¬ deletedBoth 2310 p)) = 0 := by
  intro w
  rw [support_2310_53_1]
  simp [weightedMass]

theorem mass_2310_53_1 : 0 < ∑ p ∈ ({107, 743, 1061, 1697} : Finset ℕ), Real.log p := by
  have hpos : ∀ i ∈ ({107, 743, 1061, 1697} : Finset ℕ), 0 < Real.log i := by
    intro i hi
    simp at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact Nat.Prime.log_pos (by norm_num : (107 : ℕ).Prime)
    · exact Nat.Prime.log_pos (by norm_num : (743 : ℕ).Prime)
    · exact Nat.Prime.log_pos (by norm_num : (1061 : ℕ).Prime)
    · exact Nat.Prime.log_pos (by norm_num : (1697 : ℕ).Prime)
  exact Finset.sum_pos hpos ⟨107, by simp⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem offset_21_mod_37 :
    ∀ k ∈ Finset.range 62, (21 + 37 * k).Prime → k = 8 ∨ k = 16 ∨ k = 20 ∨ k = 26 ∨ k = 34 ∨ k = 38 ∨ k = 46 ∨ k = 50 := by
  intro k hk hprime
  have hbound := Finset.mem_range.mp hk
  interval_cases k <;> norm_num at hprime <;> norm_num

theorem class_2310_37_21 : sievedClass 2310 37 21 = {317, 613, 761, 983, 1279, 1427, 1723, 1871} := by
  ext p
  simp only [sievedClass, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hlt, ⟨hmod, hprime, hcop⟩⟩
    have hdecomp : p = 21 + 37 * (p / 37) := by
      exact (Nat.mod_add_div p 37).symm.trans (by rw [hmod])
    have hk : p / 37 ≤ 61 := by omega
    have hmem : p / 37 ∈ Finset.range 62 := Finset.mem_range.mpr (by omega)
    have hprim : (21 + 37 * (p / 37)).Prime := by
      rw [← hdecomp]
      exact hprime
    rcases offset_21_mod_37 (p / 37) hmem hprim with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · have hp : p = 317 := by
        rw [hdecomp, h1]
      simp [hp]
    · have hp : p = 613 := by
        rw [hdecomp, h2]
      simp [hp]
    · have hp : p = 761 := by
        rw [hdecomp, h3]
      simp [hp]
    · have hp : p = 983 := by
        rw [hdecomp, h4]
      simp [hp]
    · have hp : p = 1279 := by
        rw [hdecomp, h5]
      simp [hp]
    · have hp : p = 1427 := by
        rw [hdecomp, h6]
      simp [hp]
    · have hp : p = 1723 := by
        rw [hdecomp, h7]
      simp [hp]
    · have hp : p = 1871 := by
        rw [hdecomp, h8]
      simp [hp]
  · intro hp
    simp at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by norm_num, by decide⟩

theorem deleted_2310_37_21 : ∀ p ∈ ({317, 613, 761, 983, 1279, 1427, 1723, 1871} : Finset ℕ), deletedBoth 2310 p := by
  intro p hp
  simp at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [deletedUpper, deletedBoth]

theorem support_2310_37_21 :
    (sievedClass 2310 37 21).filter (fun p => ¬ deletedBoth 2310 p) = ∅ := by
  rw [class_2310_37_21]
  apply Finset.eq_empty_of_forall_notMem
  intro p hp
  have hmem : p ∈ ({317, 613, 761, 983, 1279, 1427, 1723, 1871} : Finset ℕ) := Finset.mem_filter.mp hp |>.1
  have hnd : ¬ deletedBoth 2310 p := Finset.mem_filter.mp hp |>.2
  exact hnd (deleted_2310_37_21 p hmem)

theorem weights_2310_37_21 :
    ∀ w : ℕ → ℝ, weightedMass w ((sievedClass 2310 37 21).filter
      (fun p => ¬ deletedBoth 2310 p)) = 0 := by
  intro w
  rw [support_2310_37_21]
  simp [weightedMass]

theorem mass_2310_37_21 : 0 < ∑ p ∈ ({317, 613, 761, 983, 1279, 1427, 1723, 1871} : Finset ℕ), Real.log p := by
  have hpos : ∀ i ∈ ({317, 613, 761, 983, 1279, 1427, 1723, 1871} : Finset ℕ), 0 < Real.log i := by
    intro i hi
    simp at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.Prime.log_pos (by norm_num : (317 : ℕ).Prime)
    · exact Nat.Prime.log_pos (by norm_num : (613 : ℕ).Prime)
    · exact Nat.Prime.log_pos (by norm_num : (761 : ℕ).Prime)
    · exact Nat.Prime.log_pos (by norm_num : (983 : ℕ).Prime)
    · exact Nat.Prime.log_pos (by norm_num : (1279 : ℕ).Prime)
    · exact Nat.Prime.log_pos (by norm_num : (1427 : ℕ).Prime)
    · exact Nat.Prime.log_pos (by norm_num : (1723 : ℕ).Prime)
    · exact Nat.Prime.log_pos (by norm_num : (1871 : ℕ).Prime)
  exact Finset.sum_pos hpos ⟨317, by simp⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem offset_32_mod_97 :
    ∀ k ∈ Finset.range 42, (32 + 97 * k).Prime → k = 15 ∨ k = 21 := by
  intro k hk hprime
  have hbound := Finset.mem_range.mp hk
  interval_cases k <;> norm_num at hprime <;> norm_num

theorem class_4096_97_32 : sievedClass 4096 97 32 = {1487, 2069} := by
  ext p
  simp only [sievedClass, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hlt, ⟨hmod, hprime, hcop⟩⟩
    have hdecomp : p = 32 + 97 * (p / 97) := by
      exact (Nat.mod_add_div p 97).symm.trans (by rw [hmod])
    have hk : p / 97 ≤ 41 := by omega
    have hmem : p / 97 ∈ Finset.range 42 := Finset.mem_range.mpr (by omega)
    have hprim : (32 + 97 * (p / 97)).Prime := by
      rw [← hdecomp]
      exact hprime
    rcases offset_32_mod_97 (p / 97) hmem hprim with h1 | h2
    · have hp : p = 1487 := by
        rw [hdecomp, h1]
      simp [hp]
    · have hp : p = 2069 := by
        rw [hdecomp, h2]
      simp [hp]
  · intro hp
    simp at hp
    rcases hp with rfl | rfl <;> exact ⟨by decide, by decide, by norm_num, by decide⟩

theorem deleted_4096_97_32 : ∀ p ∈ ({1487, 2069} : Finset ℕ), deletedBoth 4096 p := by
  intro p hp
  simp at hp
  rcases hp with rfl | rfl <;> norm_num [deletedUpper, deletedBoth]

theorem support_4096_97_32 :
    (sievedClass 4096 97 32).filter (fun p => ¬ deletedBoth 4096 p) = ∅ := by
  rw [class_4096_97_32]
  apply Finset.eq_empty_of_forall_notMem
  intro p hp
  have hmem : p ∈ ({1487, 2069} : Finset ℕ) := Finset.mem_filter.mp hp |>.1
  have hnd : ¬ deletedBoth 4096 p := Finset.mem_filter.mp hp |>.2
  exact hnd (deleted_4096_97_32 p hmem)

theorem weights_4096_97_32 :
    ∀ w : ℕ → ℝ, weightedMass w ((sievedClass 4096 97 32).filter
      (fun p => ¬ deletedBoth 4096 p)) = 0 := by
  intro w
  rw [support_4096_97_32]
  simp [weightedMass]

theorem mass_4096_97_32 : 0 < ∑ p ∈ ({1487, 2069} : Finset ℕ), Real.log p := by
  have hpos : ∀ i ∈ ({1487, 2069} : Finset ℕ), 0 < Real.log i := by
    intro i hi
    simp at hi
    rcases hi with rfl | rfl
    · exact Nat.Prime.log_pos (by norm_num : (1487 : ℕ).Prime)
    · exact Nat.Prime.log_pos (by norm_num : (2069 : ℕ).Prime)
  exact Finset.sum_pos hpos ⟨1487, by simp⟩

end VisioU4Capacity

open VisioU4Capacity in
theorem Conjectures.EmberEdisonNumberTheory.VisioU4EmptyResidueObstructions :
    ((Finset.range 2310).filter (fun p => p % 79 = 55 ∧ p.Prime ∧ Nat.Coprime p 79) = ({1319, 1951, 2267} : Finset ℕ)) ∧
    (∀ p ∈ ({1319, 1951, 2267} : Finset ℕ), 2 * p ≥ 2310 ∧ (2310 - p).Prime) ∧
    (((Finset.range 2310).filter (fun p => p % 79 = 55 ∧ p.Prime ∧ Nat.Coprime p 79)).filter (fun p => ¬ (2 * p ≥ 2310 ∧ (2310 - p).Prime)) = ∅) ∧
    (∀ w : ℕ → ℝ, ∑ p ∈ ((Finset.range 2310).filter (fun p => p % 79 = 55 ∧ p.Prime ∧ Nat.Coprime p 79)).filter (fun p => ¬ (2 * p ≥ 2310 ∧ (2310 - p).Prime)), w p * Real.log p = 0) ∧
    (0 < ∑ p ∈ ({1319, 1951, 2267} : Finset ℕ), Real.log p) ∧
    ((Finset.range 2310).filter (fun p => p % 53 = 1 ∧ p.Prime ∧ Nat.Coprime p 53) = ({107, 743, 1061, 1697} : Finset ℕ)) ∧
    (∀ p ∈ ({107, 743, 1061, 1697} : Finset ℕ), (2310 - p).Prime) ∧
    (((Finset.range 2310).filter (fun p => p % 53 = 1 ∧ p.Prime ∧ Nat.Coprime p 53)).filter (fun p => ¬ ((2310 - p).Prime)) = ∅) ∧
    (∀ w : ℕ → ℝ, ∑ p ∈ ((Finset.range 2310).filter (fun p => p % 53 = 1 ∧ p.Prime ∧ Nat.Coprime p 53)).filter (fun p => ¬ ((2310 - p).Prime)), w p * Real.log p = 0) ∧
    (0 < ∑ p ∈ ({107, 743, 1061, 1697} : Finset ℕ), Real.log p) ∧
    ((Finset.range 2310).filter (fun p => p % 37 = 21 ∧ p.Prime ∧ Nat.Coprime p 37) = ({317, 613, 761, 983, 1279, 1427, 1723, 1871} : Finset ℕ)) ∧
    (∀ p ∈ ({317, 613, 761, 983, 1279, 1427, 1723, 1871} : Finset ℕ), (2310 - p).Prime) ∧
    (((Finset.range 2310).filter (fun p => p % 37 = 21 ∧ p.Prime ∧ Nat.Coprime p 37)).filter (fun p => ¬ ((2310 - p).Prime)) = ∅) ∧
    (∀ w : ℕ → ℝ, ∑ p ∈ ((Finset.range 2310).filter (fun p => p % 37 = 21 ∧ p.Prime ∧ Nat.Coprime p 37)).filter (fun p => ¬ ((2310 - p).Prime)), w p * Real.log p = 0) ∧
    (0 < ∑ p ∈ ({317, 613, 761, 983, 1279, 1427, 1723, 1871} : Finset ℕ), Real.log p) ∧
    ((Finset.range 4096).filter (fun p => p % 97 = 32 ∧ p.Prime ∧ Nat.Coprime p 97) = ({1487, 2069} : Finset ℕ)) ∧
    (∀ p ∈ ({1487, 2069} : Finset ℕ), (4096 - p).Prime) ∧
    (((Finset.range 4096).filter (fun p => p % 97 = 32 ∧ p.Prime ∧ Nat.Coprime p 97)).filter (fun p => ¬ ((4096 - p).Prime)) = ∅) ∧
    (∀ w : ℕ → ℝ, ∑ p ∈ ((Finset.range 4096).filter (fun p => p % 97 = 32 ∧ p.Prime ∧ Nat.Coprime p 97)).filter (fun p => ¬ ((4096 - p).Prime)), w p * Real.log p = 0) ∧
    (0 < ∑ p ∈ ({1487, 2069} : Finset ℕ), Real.log p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [sievedClass] using class_2310_79_55
  · simpa only [deletedUpper] using deleted_2310_79_55
  · simpa only [sievedClass, deletedUpper] using support_2310_79_55
  · simpa only [sievedClass, deletedUpper, weightedMass] using weights_2310_79_55
  · exact mass_2310_79_55
  · simpa only [sievedClass] using class_2310_53_1
  · simpa only [deletedBoth] using deleted_2310_53_1
  · simpa only [sievedClass, deletedBoth] using support_2310_53_1
  · simpa only [sievedClass, deletedBoth, weightedMass] using weights_2310_53_1
  · exact mass_2310_53_1
  · simpa only [sievedClass] using class_2310_37_21
  · simpa only [deletedBoth] using deleted_2310_37_21
  · simpa only [sievedClass, deletedBoth] using support_2310_37_21
  · simpa only [sievedClass, deletedBoth, weightedMass] using weights_2310_37_21
  · exact mass_2310_37_21
  · simpa only [sievedClass] using class_4096_97_32
  · simpa only [deletedBoth] using deleted_4096_97_32
  · simpa only [sievedClass, deletedBoth] using support_4096_97_32
  · simpa only [sievedClass, deletedBoth, weightedMass] using weights_4096_97_32
  · exact mass_4096_97_32



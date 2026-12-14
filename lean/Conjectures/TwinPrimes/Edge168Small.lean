import Mathlib

theorem Conjectures.TwinPrimes.Edge168Small : (by
  classical
  exact
    let H : Finset ℕ := {0,6,10,12,16,22,28,30,36,40,48,52,58,66,70,72,78,82,90,96,100,106,112,118,120,126,132,136,138,142,148,150,156,160,162,166,168}
    ∀ p ∈ ({2,3,5,7,11,13,17,19,23,29,31,37} : Finset ℕ), ∃ r < p, ∀ h ∈ H, h % p ≠ r) := by
  intro H p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨1, by norm_num, fun h hh => ?_⟩
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh
    omega
  · refine ⟨2, by norm_num, fun h hh => ?_⟩
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh
    omega
  · refine ⟨4, by norm_num, fun h hh => ?_⟩
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh
    omega
  · refine ⟨4, by norm_num, fun h hh => ?_⟩
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh
    omega
  · refine ⟨9, by norm_num, fun h hh => ?_⟩
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh
    omega
  · refine ⟨11, by norm_num, fun h hh => ?_⟩
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh
    omega
  · refine ⟨8, by norm_num, fun h hh => ?_⟩
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh
    omega
  · refine ⟨7, by norm_num, fun h hh => ?_⟩
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh
    omega
  · refine ⟨15, by norm_num, fun h hh => ?_⟩
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh
    omega
  · refine ⟨18, by norm_num, fun h hh => ?_⟩
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh
    omega
  · refine ⟨15, by norm_num, fun h hh => ?_⟩
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh
    omega
  · refine ⟨5, by norm_num, fun h hh => ?_⟩
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh
    omega

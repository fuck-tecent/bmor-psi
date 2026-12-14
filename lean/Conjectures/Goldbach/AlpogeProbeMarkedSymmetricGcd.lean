import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeMarkedSymmetricGcd : (by
  classical
  exact
    ∀ m h : ℕ, 0 < h → h < m → Nat.Coprime m h →
      Nat.gcd (m-h) (m+h) = if Odd m ∧ Odd h then 2 else 1) := by
  classical
  intro m h hh hlt hcop
  let g := Nat.gcd (m - h) (m + h)
  have hsub : m - h + h = m := Nat.sub_add_cancel (le_of_lt hlt)
  have hadd_sub : (m + h) - (m - h) = 2 * h := by omega
  have hadd_add : (m + h) + (m - h) = 2 * m := by omega
  have hg_dvd_sub : g ∣ m - h := Nat.gcd_dvd_left (m - h) (m + h)
  have hg_dvd_add : g ∣ m + h := Nat.gcd_dvd_right (m - h) (m + h)
  have hg_dvd_2h : g ∣ 2 * h := by
    rw [← hadd_sub]
    exact Nat.dvd_sub hg_dvd_add hg_dvd_sub
  have hg_dvd_2m : g ∣ 2 * m := by
    rw [← hadd_add]
    exact Nat.dvd_add hg_dvd_add hg_dvd_sub
  have hg_dvd_gcd : g ∣ Nat.gcd (2 * m) (2 * h) :=
    Nat.dvd_gcd hg_dvd_2m hg_dvd_2h
  have hgcd2 : Nat.gcd (2 * m) (2 * h) = 2 := by
    rw [Nat.gcd_mul_left]
    simp [hcop]
  have hg_dvd_two : g ∣ 2 := by
    rwa [hgcd2] at hg_dvd_gcd
  have hg_eq : g = 1 ∨ g = 2 := Nat.dvd_prime Nat.prime_two |>.mp hg_dvd_two
  by_cases hboth : Odd m ∧ Odd h
  · simp [hboth]
    rcases hboth with ⟨hm, hhodd⟩
    obtain ⟨a, ha⟩ := hm
    obtain ⟨b, hb⟩ := hhodd
    have h2sub : 2 ∣ m - h := by
      refine ⟨a - b, ?_⟩
      omega
    have h2add : 2 ∣ m + h := by
      refine ⟨a + b + 1, ?_⟩
      omega
    have h2g : 2 ∣ g := Nat.dvd_gcd h2sub h2add
    rcases hg_eq with h1 | h2
    · rw [h1] at h2g
      norm_num at h2g
    · exact h2
  · simp [hboth]
    rcases hg_eq with h1 | h2
    · exact h1
    · exfalso
      have h2g : 2 ∣ g := by rw [h2]
      have h2sub : 2 ∣ m - h := dvd_trans h2g hg_dvd_sub
      have h2add : 2 ∣ m + h := dvd_trans h2g hg_dvd_add
      have h2sub_odd : Odd m → Odd h := by
        intro hm
        obtain ⟨a, ha⟩ := hm
        obtain ⟨k, hk⟩ := h2sub
        refine ⟨a - k, ?_⟩
        omega
      by_cases hm : Odd m
      · have hh' : Odd h := h2sub_odd hm
        exact hboth ⟨hm, hh'⟩
      · have hmeven : Even m := Nat.not_odd_iff_even.mp hm
        have h2m : 2 ∣ m := even_iff_two_dvd.mp hmeven
        obtain ⟨a, ha⟩ := hmeven
        obtain ⟨k, hk⟩ := h2sub
        have h2h : 2 ∣ h := by
          refine ⟨a - k, ?_⟩
          omega
        have h2gcd : 2 ∣ Nat.gcd m h := Nat.dvd_gcd h2m h2h
        have hcopg : Nat.gcd m h = 1 := hcop
        rw [hcopg] at h2gcd
        norm_num at h2gcd

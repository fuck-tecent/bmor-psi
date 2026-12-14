import Conjectures.Goldbach.Green2024SarkozyShiftedPrimesPowerSaving.ShiftedPrime

open scoped Pointwise

theorem Conjectures.Goldbach.Green2024SarkozyShiftedPrimesPowerSaving : (letI := Classical.propDecidable;
∃ (c_gr C_gr : ℝ),
  0 < c_gr ∧ 0 < C_gr ∧
  ∀ (N : ℕ) (A : Finset ℕ),
    2 ≤ N → A ⊆ Finset.Icc 1 N →
    (∀ a ∈ A, ∀ b ∈ A, ∀ p : ℕ, p.Prime → a + (p - 1) ≠ b) →
    (A.card : ℝ) ≤ C_gr * ((N : ℝ) ^ ((1 : ℝ) - c_gr))) := by
  classical
  obtain ⟨c, hc, hc1, hlarge⟩ := GreenPrimeAssembly.shifted_prime
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hlarge
  refine ⟨c, (N₀:ℝ)+1, hc, by positivity, ?_⟩
  intro N A hN hA havoid
  have hbase : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hone : 1 ≤ (N:ℝ)^(1-c) := Real.one_le_rpow hbase (by linarith)
  by_cases h : N₀ ≤ N
  · have hbound : (A.card:ℝ) < (N:ℝ)^(1-c) := by
      by_contra! hd
      let I := A.image (fun a : ℕ => (a:ℤ))
      have hI : I ⊆ Finset.Icc 1 (N:ℤ) := by
        intro x hx
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨ha₁,haN⟩ := Finset.mem_Icc.mp (hA ha)
        exact Finset.mem_Icc.mpr ⟨by exact_mod_cast ha₁, by exact_mod_cast haN⟩
      have hcard : I.card = A.card := Finset.card_image_of_injective _ Nat.cast_injective
      obtain ⟨_, hdI, p, hp, hdp⟩ := hN₀ N h I hI (by rwa [hcard])
      obtain ⟨b,hb,a,ha,rfl⟩ := Finset.mem_sub.mp hdI
      change b ∈ A.image (fun z : ℕ => (z:ℤ)) at hb
      change a ∈ A.image (fun z : ℕ => (z:ℤ)) at ha
      obtain ⟨bn,hbn,hbeq⟩ := Finset.mem_image.mp hb
      obtain ⟨an,han,haeq⟩ := Finset.mem_image.mp ha
      exact havoid an han bn hbn p hp (by have := hp.two_le; omega)
    exact hbound.le.trans (le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) N₀]))
  · have hcard : A.card ≤ N := by simpa using Finset.card_le_card hA
    have hsmall : (A.card:ℝ) ≤ (N₀:ℝ)+1 := by
      have h' : A.card ≤ N₀ := by omega
      exact (Nat.cast_le.mpr h').trans (by linarith)
    exact hsmall.trans (le_mul_of_one_le_right (by positivity) hone)

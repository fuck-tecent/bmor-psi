import Mathlib

theorem Conjectures.Goldbach.AcantDensityS07 : (by
  classical
  exact ∀ (n m : ℕ), ((Finset.Icc 1 n).filter (fun k => m ∣ k)).card = n / m) := by
  intro n m
  have h : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [h]
  exact Nat.Ioc_filter_dvd_card_eq_div n m

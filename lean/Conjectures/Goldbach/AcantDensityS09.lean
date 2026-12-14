import Mathlib

theorem Conjectures.Goldbach.AcantDensityS09 : (by
  classical
  exact ∀ (n m : ℕ), ((Finset.Icc 1 n).filter (fun k => ¬ m ∣ k)).card = n - n / m) := by
  intro n m
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 n) (p := fun k => m ∣ k)
  have hcard : (Finset.Icc 1 n).card = n := by simp
  have hdvd : ((Finset.Icc 1 n).filter (fun k => m ∣ k)).card = n / m := by
    have h : Finset.Icc 1 n = Finset.Ioc 0 n := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [h]
    exact Nat.Ioc_filter_dvd_card_eq_div n m
  omega

import Mathlib

theorem Conjectures.Goldbach.PortCorradiOpenIntervalResidueCount : (by
  classical
  exact
    ∀ (H d r : ℕ), 0 < d → r < d →
      |(((Finset.Ioo 0 H).filter (fun n => n % d = r)).card : ℝ) -
        (H : ℝ) / (d : ℝ)| ≤ 2) := by
  classical
  intro H d r hd hr
  let S := (Finset.range H).filter (fun x => Nat.ModEq d x r)
  have he : (Finset.Ioo 0 H).filter (fun n => Nat.mod n d = r) = S.erase 0 := by
    ext x
    have hm : Nat.ModEq d x r ↔ Nat.mod x d = r := by
      change Nat.mod x d = Nat.mod r d ↔ _
      rw [show Nat.mod r d = r from Nat.mod_eq_of_lt hr]
    simp only [S, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_erase, Finset.mem_range, hm]
    omega
  have h := Nat.count_modEq_card H hd r
  rw [Nat.count_eq_card_filter_range] at h
  change S.card = _ at h
  have he' := Finset.card_erase_eq_ite (s := S) (a := 0)
  have hc : H / d ≤ (S.erase 0).card + 1 ∧ (S.erase 0).card ≤ H / d + 1 := by
    rw [he', h]
    generalize H / d = q
    split_ifs <;> omega
  have h₁ : ((H/d:ℕ):ℝ) ≤ ((S.erase 0).card:ℝ) + 1 := by exact_mod_cast hc.1
  have h₂ : ((S.erase 0).card:ℝ) ≤ ((H/d:ℕ):ℝ) + 1 := by exact_mod_cast hc.2
  have h₃ : ((H/d:ℕ):ℝ) ≤ (H:ℝ) / d := Nat.cast_div_le
  have h₄ : (H:ℝ) / d < ((H/d:ℕ):ℝ) + 1 := by
    rw [div_lt_iff₀ (by positivity : 0 < (d:ℝ))]
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (H/d))
  change |(((Finset.Ioo 0 H).filter (fun n => Nat.mod n d = r)).card : ℝ) -
    (H : ℝ) / (d : ℝ)| ≤ 2
  rw [he, abs_le]
  constructor <;> linarith

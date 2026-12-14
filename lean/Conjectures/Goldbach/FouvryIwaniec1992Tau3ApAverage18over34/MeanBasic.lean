import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.MeanDefs

/-! Representatives of signed classes and the exact average over units. -/

noncomputable section
open Finset
namespace Dwork.Tau.Mean

theorem cast_res {a : ℤ} {q : ℕ} (hq : 0 < q) : (res a q : ℤ) = a % (q : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem res_lt (a : ℤ) {q : ℕ} (hq : 0 < q) : res a q < q := by
  apply Nat.cast_lt (α := ℤ) |>.mp
  rw [cast_res hq]
  exact Int.emod_lt_of_pos _ (by positivity)

theorem res_coprime {a : ℤ} {q : ℕ} (hq : 0 < q) (ha : a.natAbs.Coprime q) :
    (res a q).Coprime q := by
  have h := Int.gcd_emod a (q : ℤ)
  rw [← cast_res hq, Int.gcd_eq_natAbs, Int.gcd_eq_natAbs] at h
  unfold Nat.Coprime at *
  simpa using h.trans (by simpa using ha)

theorem mod_iff {a : ℤ} {q : ℕ} (hq : 0 < q) (n : ℕ) :
    ((n : ℤ) - a) % (q : ℤ) = 0 ↔ n % q = res a q % q := by
  rw [← Int.dvd_iff_emod_eq_zero, ← Int.modEq_iff_dvd, Nat.mod_eq_of_lt (res_lt a hq)]
  change a % (q : ℤ) = (n : ℤ) % (q : ℤ) ↔ _
  rw [← Int.natCast_emod, ← cast_res hq, Nat.cast_inj, eq_comm]

theorem dev_eq_avg {a : ℤ} {q : ℕ} {f : ℕ → ℝ} (hq : 0 < q) :
    dev a q f = (∑ b ∈ (range q).filter (fun b => q.Coprime b),
      (f (res a q) - f b)) / (q.totient : ℝ) := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← Nat.totient_eq_card_coprime, dev]
  field_simp

theorem abs_dev_le {a : ℤ} {q : ℕ} {f : ℕ → ℝ} {B : ℝ} (hq : 0 < q)
    (h : ∀ b : ℕ, b.Coprime q → |f (res a q) - f b| ≤ B) : |dev a q f| ≤ B := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [dev_eq_avg hq, abs_div, abs_of_pos hφ, div_le_iff₀ hφ]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => B) fun b hb =>
    h b (mem_filter.mp hb).2.symm).trans ?_
  rw [sum_const, nsmul_eq_mul, ← Nat.totient_eq_card_coprime, mul_comm]

end Dwork.Tau.Mean

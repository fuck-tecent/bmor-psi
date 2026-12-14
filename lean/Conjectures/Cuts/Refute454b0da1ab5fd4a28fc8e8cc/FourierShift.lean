import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.Fourier
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.Base

/-! Restricting the prime sum to residue classes and averaging its energy. -/
noncomputable section
namespace TFI
open Finset
open scoped BigOperators
variable {J q : ℕ} [NeZero J] [NeZero q]

private theorem std_nat (x : ℕ) : ZMod.stdAddChar (x : ZMod J) =
    Complex.exp (2 * Real.pi * Complex.I * x / J) := by
  simpa using (ZMod.stdAddChar_coe (N := J) (x : ℤ))

theorem char_scale (hd : q ∣ J) (x : ℕ) :
    ZMod.stdAddChar (((J/q:ℕ) : ZMod J) * (x : ZMod J)) =
      ZMod.stdAddChar (x : ZMod q) := by
  rw [← Nat.cast_mul, std_nat, std_nat, Nat.cast_mul]
  have h : ((J/q:ℕ):ℂ) * (q:ℂ) = (J:ℂ) := by exact_mod_cast Nat.div_mul_cancel hd
  congr 1
  rw [div_eq_div_iff (NeZero.ne _) (NeZero.ne _), ← h]
  ring

theorem F_shift (K : ℕ) (hd : q ∣ J) (α : ZMod J) (j : ZMod q) :
    F K q (shift α j) = FT (Fa K α) j := by
  have he (x : ℕ) : ZMod.stdAddChar (shift α j * (x : ZMod J)) =
      ZMod.stdAddChar (α * (x : ZMod J)) * ZMod.stdAddChar (j * (x : ZMod q)) := by
    rw [shift, add_mul, AddChar.map_add_eq_mul, mul_assoc, ← Nat.cast_mul, char_scale hd,
      Nat.cast_mul, ZMod.natCast_zmod_val]
  unfold F FT Fa
  simp only [sum_mul, sum_filter, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq, ite_eq_left (mem_univ _), he, mul_assoc]

omit [NeZero q] in
theorem Fa_zero (K : ℕ) (hq : q.Prime) (α : ZMod J) : Fa K α (0:ZMod q) = 0 := by
  apply sum_eq_zero
  intro x hx
  obtain ⟨hx, he⟩ := mem_filter.mp hx
  obtain ⟨hp, _, hne⟩ := (mem_filter.mp hx).2
  exact (hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp
    ((ZMod.natCast_eq_zero_iff _ _).mp he)).symm).elim

theorem avg_A_le (K : ℕ) (hJ : K^80 < J) :
    (𝔼 α : ZMod J, A (Fa (q:=q) K α)) ≤ (K:ℝ)^80 := by
  have e (a : ZMod q) : (𝔼 α : ZMod J, ‖Fa K α a‖^2) =
      ∑ x ∈ P K q with ((x:ℕ):ZMod q) = a, ‖(wt K x : ℂ)‖^2 :=
    avg_char _ (fun _ hx => lt_of_le_of_lt
      (mem_Icc.mp (mem_filter.mp (mem_filter.mp hx).1).1).2 hJ) (fun x => (wt K x : ℂ))
  unfold A
  rw [Fintype.expect_eq_sum_div_card, sum_comm, Finset.sum_div]
  simp_rw [← Fintype.expect_eq_sum_div_card, e, sum_filter]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]
  calc
    _ ≤ ∑ _ ∈ P K q, (1 : ℝ) := by
      refine sum_le_sum fun x _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, wt, abs_of_pos (Real.exp_pos _)]
      exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by positivity)))
    _ = ((P K q).card : ℝ) := by simp
    _ ≤ _ := by
      have hc : (P K q).card ≤ K^80 := by
        exact (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
      exact_mod_cast hc

end TFI

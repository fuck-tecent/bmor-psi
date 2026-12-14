import Conjectures.Goldbach.Ogp12FactorWeighted.FwPInduct
import Mathlib.Data.Int.Interval

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace PDisp
open Finset
noncomputable section

lemma count_multiples {I : Finset ℤ} {H : ℝ} (hH : 0 ≤ H)
    (hh : ∀ k ∈ I, |(k:ℝ)| ≤ H) {k : ℤ} (hk : k ∈ I)
    {d : ℕ} (hd : 1 ≤ d) :
    ((I.filter (fun l => l ≠ k ∧ d ∣ (l-k).natAbs)).card:ℝ) ≤ 4 * H / d := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  let m := ⌊2 * H / d⌋₊
  let A := I.filter (fun l => l ≠ k ∧ d ∣ (l-k).natAbs)
  let f (l : ℤ) := (l-k) / (d:ℤ)
  have he : ∀ l ∈ A, f l * (d:ℤ) = l-k := fun _ hl =>
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr (mem_filter.mp hl).2.2)
  have hb : A.card ≤ ((Icc (-(m:ℤ)) m).erase 0).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro l hl
      have h₁ : ((f l).natAbs:ℝ) * d ≤ 2 * H := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, ← Int.cast_natCast (R := ℝ) d]
        rw [← abs_of_nonneg (show (0:ℝ) ≤ ((d:ℤ):ℝ) by positivity), ← abs_mul, ← Int.cast_mul, he _ hl,
          Int.cast_sub]
        exact (abs_sub _ _).trans (by linarith [hh l (mem_filter.mp hl).1, hh k hk])
      have h₂ : (f l).natAbs ≤ m := Nat.le_floor ((le_div_iff₀ hd').mpr h₁)
      have h₃ : f l ≠ 0 := by
        intro h₃
        have := he l hl
        rw [h₃,zero_mul] at this
        exact (mem_filter.mp hl).2.1 (sub_eq_zero.mp this.symm)
      exact mem_erase.mpr ⟨h₃,mem_Icc.mpr (by omega)⟩
    · intro i hi j hj e
      have hh' := he i hi
      rw [e,he j hj] at hh'
      omega
  have h₀ : (0:ℤ) ∈ Icc (-(m:ℤ)) m := mem_Icc.mpr (by omega)
  rw [card_erase_of_mem h₀, Int.card_Icc] at hb
  have hcard : A.card ≤ 2*m := by omega
  refine (Nat.cast_le.mpr hcard).trans ?_
  rw [Nat.cast_mul,Nat.cast_two]
  have hm : (m:ℝ) ≤ 2 * H / d := Nat.floor_le (by positivity)
  exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

lemma weight_multiples {I : Finset ℤ} {H K : ℝ} (hH : 0 ≤ H) (hK : 0 < K)
    (p : ℤ → ℂ) (hp : ∀ k ∈ I, ‖p k‖ ≤ 1/K)
    (hh : ∀ k ∈ I, |(k:ℝ)| ≤ H) {k : ℤ} (hk : k ∈ I)
    {d : ℕ} (hd : 1 ≤ d) :
    (∑ l ∈ I with l ≠ k ∧ d ∣ (l-k).natAbs, ‖p l‖) ≤ 4 * (H/K) / d := by
  refine (sum_le_sum (g := fun _ => 1/K) (fun l hl => hp l (mem_filter.mp hl).1)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (count_multiples hH hh hk hd)
    (by positivity : (0:ℝ) ≤ 1/K)).trans_eq (by ring)

end
end PDisp
end Conjectures.Goldbach.Ogp12FactorWeighted_aux

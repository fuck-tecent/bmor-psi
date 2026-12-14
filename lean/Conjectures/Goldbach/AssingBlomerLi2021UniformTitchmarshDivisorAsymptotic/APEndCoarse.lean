import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APNearSum

/-! The original signed sum and the compact part of the range of X. -/
noncomputable section
open Finset Filter ArithmeticFunction
namespace TDAP

theorem original_eq (a : ℤ) (q y x : ℕ) :
    original a q y x =
      (∑ n ∈ (Ioc y x).filter (fun n : ℕ => (q:ℤ) ∣ (n:ℤ) - a), vonMangoldt n) -
        (1 / (q.totient : ℝ)) *
          ∑ n ∈ (Ioc y x).filter (fun n => n.Coprime q), vonMangoldt n := by
  rw [sum_filter, sum_filter, Finset.mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  simp only [err, hit, atom, one_dvd, ite_true, Nat.totient_one,
    Nat.cast_one, mul_one, mul_sub]
  by_cases hp : (q:ℤ) ∣ (n:ℤ) - a <;> by_cases hc : n.Coprime q <;>
    simp [hp, hc, mul_comm]

theorem coarse {x y u v c b : ℕ} {a : ℤ} (hv : v ≤ x) :
    |∑ q ∈ mods a c b u v, original a q y x| ≤ x * ((x:ℝ) * Real.log x) := by
  have hl : 0 ≤ Real.log x := Real.log_natCast_nonneg x
  have bound (p : ℕ → Prop) [DecidablePred p] :
      (∑ n ∈ (Ioc y x).filter p, vonMangoldt n) ≤ (x:ℝ) * Real.log x := by
    calc
      _ ≤ ∑ _n ∈ (Ioc y x).filter p, Real.log x := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hyn,hnx⟩ := mem_Ioc.mp (mem_filter.mp hn).1
        apply vonMangoldt_le_log.trans
        exact Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hnx)
      _ = (((Ioc y x).filter p).card:ℝ) * Real.log x := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_filter_le _ _).trans
        (by rw [Nat.card_Ioc]; omega))) hl
  have hm : mods a c b u v ⊆ Icc 1 x := by
    intro q hq
    exact mem_Icc.mpr ⟨(mem_filter.mp hq).2.1, (mem_Icc.mp (mem_filter.mp hq).1).2.trans hv⟩
  calc
    _ ≤ ∑ q ∈ mods a c b u v, |original a q y x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ mods a c b u v, (x:ℝ) * Real.log x := by
      refine sum_le_sum fun q hq => ?_
      have ht : 1 ≤ (q.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp (hm hq)).1
      have hf : 1 / (q.totient:ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simpa using ht)
      rw [original_eq]
      apply abs_sub_le_iff.mpr
      exact ⟨(sub_le_self _ (by positivity)).trans (bound _),
        (sub_le_self _ (by positivity)).trans
          ((mul_le_of_le_one_left (by positivity) hf).trans (bound _))⟩
    _ = ((mods a c b u v).card : ℝ) * ((x:ℝ) * Real.log x) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((card_le_card hm).trans (by rw [Nat.card_Icc]; omega))) (by positivity)

end TDAP

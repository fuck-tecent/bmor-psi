import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.FouvryIwaniec
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RowCompletion

namespace RivatSargos2001
noncomputable section
open Finset Real
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_norm)

private theorem fi_norm_rows {ι : Type*} (s : Finset ι) (F : ι → ℂ) {T : ℝ}
    (h : ∀ b : ι → ℂ, (∀ i ∈ s, ‖b i‖≤1) → ‖∑ i ∈ s,b i*F i‖≤T) :
    ∑ i ∈ s, ‖F i‖ ≤ T := by
  let b := fun i => (starRingEnd ℂ) (F i)/(‖F i‖:ℂ)
  have hb (i : ι) : ‖b i‖≤1 := by
    dsimp [b]; rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self_le_one _
  have he (i : ι) : b i*F i=(‖F i‖:ℂ) := by
    by_cases hz : F i=0
    · simp [b,hz]
    have hnp := norm_pos_iff.mpr hz
    dsimp [b]
    rw [div_mul_eq_mul_div,eq_comm,eq_div_iff (by exact_mod_cast hnp.ne'),mul_comm ((starRingEnd ℂ) (F i)),
      Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow,pow_two]
  have hh := h b (fun i _ => hb i)
  simpa only [he,← Complex.ofReal_sum,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)] using hh

theorem fi_row_windows (γ : ℝ) (M H N : ℕ) (lo hi : ℕ × ℕ → ℕ) (a : ℕ → ℂ) {T : ℝ}
    (ha : ∀ m ∈ Ioc M (2*M), ‖a m‖≤1) (hT : 0≤T)
    (hfull : ∀ (c : ℕ → ℂ) (b : ℕ × ℕ → ℂ), (∀ m ∈ Ioc M (2*M), ‖c m‖≤1) →
      (∀ j ∈ shiftBlock H N, ‖b j‖≤1) → ‖fiSum γ M H N c b‖≤T) :
    ∑ j ∈ shiftBlock H N, ‖∑ m ∈ (Ioc M (2*M)).filter (fun m => lo j < m ∧ m ≤ hi j),
      a m*eK ((m:ℝ)^γ*((j.1:ℝ)*(j.2:ℝ)^γ))‖ ≤ (2+Real.log (2*M+1))*T := by
  classical
  let F := fun (j : ℕ × ℕ) m => a m*eK ((m:ℝ)^γ*((j.1:ℝ)*(j.2:ℝ)^γ))
  have h := row_interval_completion (shiftBlock H N) (Ioc M (2*M)) (Q:=2*M+1) (by omega)
    (fun m hm => by have := (mem_Ioc.mp hm).2; omega) lo (fun j => min (hi j) (2*M))
    (fun j _ => by omega) F T hT (by
      intro θ
      apply fi_norm_rows
      intro b hb
      have he := hfull (fun m => eK (θ*m)*a m) b
        (fun m hm => by rw [norm_mul,eK_norm,one_mul]; exact ha m hm) hb
      simpa only [fiSum,F,mul_assoc] using he)
  have hs (j : ℕ × ℕ) : (Ioc M (2*M)).filter (fun m => lo j < m ∧ m ≤ min (hi j) (2*M)) =
      (Ioc M (2*M)).filter (fun m => lo j < m ∧ m ≤ hi j) := by
    ext m; simp only [mem_filter,mem_Ioc,le_min_iff]; tauto
  simpa only [hs,F,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using h

/-- Both endpoints of a product interval and bounded coefficients on each
    variable are retained, with absolute values at the original frequencies. -/
theorem fi_product_window (γ : ℝ) (M H N lo hi : ℕ) (a c : ℕ → ℂ) {T : ℝ}
    (ha : ∀ m ∈ Ioc M (2*M), ‖a m‖≤1) (hc : ∀ n ∈ Ioc N (2*N), ‖c n‖≤1) (hT : 0≤T)
    (hfull : ∀ (d : ℕ → ℂ) (b : ℕ × ℕ → ℂ), (∀ m ∈ Ioc M (2*M), ‖d m‖≤1) →
      (∀ j ∈ shiftBlock H N, ‖b j‖≤1) → ‖fiSum γ M H N d b‖≤T) :
    ∑ h ∈ Ico H (2*H), ‖∑ n ∈ Ioc N (2*N), c n*(∑ m ∈ Ioc M (2*M),
      if lo < m*n ∧ m*n ≤ hi then a m*eK ((h:ℝ)*((m:ℝ)*(n:ℝ))^γ) else 0)‖ ≤
      (2+Real.log (2*M+1))*T := by
  classical
  have hh := fi_row_windows γ M H N (fun j => lo/j.2) (fun j => hi/j.2) a ha hT hfull
  rw [shiftBlock,sum_product] at hh
  apply le_trans _ hh
  refine sum_le_sum fun h _ => (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  have hnp : 0<n := by have := (mem_Ioc.mp hn).1; omega
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (hc n hn)).trans_eq
  congr 1
  rw [sum_filter]
  refine sum_congr rfl fun m _ => ?_
  simp only [Nat.div_lt_iff_lt_mul hnp,Nat.le_div_iff_mul_le hnp]
  split_ifs
  · rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    congr 2
    ring
  · rfl

end
end RivatSargos2001

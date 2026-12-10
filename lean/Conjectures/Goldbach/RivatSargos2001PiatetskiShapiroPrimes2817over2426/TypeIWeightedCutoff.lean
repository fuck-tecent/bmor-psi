import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.TypeICutoff

/-! Smooth monotone weights on the short variable with independent hyperbolic cutoffs. -/
namespace RivatSargos2001
open Finset
noncomputable section
open scoped Classical

private theorem monotone_weight_tails (B : Finset ℕ) (Q : ℕ) (hB : ∀ n ∈ B,n < Q)
    (v : ℕ → ℝ) (hv : Monotone v) (h0 : v 0=0) (f : ℕ → ℂ) {Y : ℝ}
    (hy : ∀ j ∈ range Q, ‖∑ n ∈ B.filter (fun n => j<n),f n‖ ≤ Y) :
    ‖∑ n ∈ B,(v n:ℂ)*f n‖ ≤ v Q*Y := by
  let d := fun j => v (j+1)-v j
  have he (n : ℕ) (hn : n ∈ B) : (v n:ℂ)=∑ j ∈ range Q,if j<n then (d j:ℂ) else 0 := by
    have hu : (range Q).filter (fun j => j<n)=range n := by
      ext j
      simp only [mem_filter,mem_range]
      have := hB n hn
      omega
    rw [←sum_filter,hu]
    dsimp only [d]
    push_cast
    rw [sum_range_sub (fun j : ℕ => (v j:ℂ)),h0]
    simp
  have hflip : (∑ n ∈ B,(v n:ℂ)*f n)=∑ j ∈ range Q,(d j:ℂ)*(∑ n ∈ B.filter (fun n => j<n),f n) := by
    rw [sum_congr rfl (fun n hn => congrArg (fun z : ℂ => z*f n) (he n hn))]
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_filter,mul_sum]
    apply sum_congr rfl
    intro n _
    split_ifs <;> simp
  rw [hflip]
  calc
    _ ≤ ∑ j ∈ range Q,‖(d j:ℂ)*(∑ n ∈ B.filter (fun n => j<n),f n)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range Q,d j*Y := by
      apply sum_le_sum
      intro j hj
      have hd : 0 ≤ d j := sub_nonneg.mpr (hv (Nat.le_succ j))
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_left (hy j hj) hd
    _ = _ := by rw [←sum_mul]; dsimp only [d]; rw [sum_range_sub,h0,sub_zero]

private theorem weight_reorder (K A B : Finset ℕ) (e coeff w : ℕ → ℂ) (lo hi : ℕ → ℕ)
    (F : ℕ → ℕ → ℕ → ℂ) :
    (∑ n ∈ B,w n*(∑ h ∈ A,∑ m ∈ K,if lo m<n ∧ n≤hi m then e h*(coeff m*F h m n) else 0)) =
      ∑ h ∈ A,e h*∑ m ∈ K,coeff m*∑ n ∈ B.filter (fun n => lo m<n ∧ n≤hi m),w n*F h m n := by
  simp_rw [mul_sum]
  rw [sum_comm (s := B)]
  apply sum_congr rfl
  intro h _
  rw [sum_comm (s := B)]
  apply sum_congr rfl
  intro m _
  rw [sum_filter]
  apply sum_congr rfl
  intro n _
  split_ifs <;> ring

/-- Simultaneous removal of the row-dependent cutoff and any increasing real
weight starting at zero. In particular the weight log n costs only log Q. -/
theorem rs_weighted_remove_cutoff (K A B : Finset ℕ) (g : ℝ) (e coeff : ℕ → ℂ)
    (lo hi : ℕ → ℕ) {Q : ℕ} (hQ : 1 ≤ Q) (hB : ∀ n ∈ B, n < Q) (hhi : ∀ m ∈ K, hi m < Q)
    (ha : ∀ m ∈ K, ‖coeff m‖ ≤ 1) (v : ℕ → ℝ) (hv : Monotone v) (hzero : v 0=0)
    (T : ℝ) (hT : 0 ≤ T)
    (ht : ∀ ξ : ℝ,∑ m ∈ K,‖∑ h ∈ A,∑ n ∈ B,
      e h*typeIPhase ((h:ℝ)*((m:ℝ)*n)^g+(n:ℝ)*ξ)‖ ≤ T) :
    ‖∑ h ∈ A,e h*∑ m ∈ K,coeff m*∑ n ∈ B.filter (fun n => lo m<n ∧ n≤hi m),
      (v n:ℂ)*typeIPhase ((h:ℝ)*((m:ℝ)*n)^g)‖ ≤ v Q*((2+Real.log (Q:ℝ))*T) := by
  let F := fun (h m n : ℕ) => typeIPhase ((h:ℝ)*((m:ℝ)*n)^g)
  let f := fun n => ∑ h ∈ A,∑ m ∈ K, if lo m<n ∧ n≤hi m then e h*(coeff m*F h m n) else 0
  have hcut (j : ℕ) : (∑ n ∈ B.filter (fun n => j<n),f n) =
      ∑ h ∈ A,e h*∑ m ∈ K,coeff m*∑ n ∈ B.filter (fun n => max (lo m) j<n ∧ n≤hi m),F h m n := by
    have hb := weight_reorder K A (B.filter (fun n => j<n)) e coeff (fun _ => 1) lo hi F
    simp only [one_mul] at hb
    apply hb.trans
    apply sum_congr rfl
    intro h _
    congr 1
    apply sum_congr rfl
    intro m _
    congr 2
    ext n
    simp only [mem_filter,max_lt_iff]
    tauto
  have hy (j : ℕ) (_ : j ∈ range Q) : ‖∑ n ∈ B.filter (fun n => j<n),f n‖ ≤ (2+Real.log (Q:ℝ))*T := by
    rw [hcut]
    exact typeI_remove_cutoff K A B g e coeff (fun m => max (lo m) j) hi hQ hB hhi ha T hT ht
  have hb := monotone_weight_tails B Q hB v hv hzero f hy
  have he := weight_reorder K A B e coeff (fun n => (v n:ℂ)) lo hi F
  rwa [←he]

theorem rs_log_weight_mono : Monotone (fun n : ℕ => Real.log (n:ℝ)) := by
  intro a b hab
  change Real.log (a:ℝ) ≤ Real.log (b:ℝ)
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Nat.cast_zero,Real.log_zero]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hb : (1:ℝ) ≤ b)
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)

end
end RivatSargos2001

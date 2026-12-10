import Conjectures.Goldbach.KcShiftThm115RTupleAverage.TypeII

open Finset KcShiftP71.T2

namespace KcShiftTuple

private theorem sum_blocks {E : Type*} [AddCommMonoid E] (u : ℕ) (f : ℕ → E) (J : ℕ) :
    ∑ d ∈ Ioc u (u*2^J), f d = ∑ i ∈ range J, ∑ d ∈ Ioc (u*2^i) (2*(u*2^i)), f d := by
  induction J with
  | zero => simp [Ioc_self]
  | succ j ih =>
    rw [sum_range_succ, ← ih, show 2*(u*2^j)=u*2^(j+1) by ring]
    exact (sum_Ioc_consecutive _ (Nat.le_mul_of_pos_right _ (by positivity))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

/-- Sum the complex Vaughan blocks with sharp product support. Only one factor
of log x is lost in the double dyadic partition. -/
theorem sum_dyadic_blocks {x T : ℝ} (hx : 1 ≤ x) (hT : 0 ≤ T) {u : ℕ} (hu : 1 ≤ u)
    (f : ℕ → ℕ → ℂ)
    (hsupp : ∀ m n, m ≠ 0 → n ≠ 0 → f m n ≠ 0 →
      4*x^(3/4:ℝ) ≤ ((m*n : ℕ) : ℝ) ∧ ((m*n : ℕ) : ℝ) ≤ x)
    (hbox : ∀ i j : ℕ, let M := u*2^i; let B := u*2^j
      x^(3/4:ℝ) ≤ (M : ℝ)*B → (M : ℝ)*B ≤ x →
      ‖∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc B (2*B), f m n‖ ≤ T*((M : ℝ)*B)) :
    ‖∑ m ∈ Ioc u ⌊x⌋₊, ∑ n ∈ Ioc u ⌊x⌋₊, f m n‖ ≤ T * (2*x*(2*Real.log x+1)) := by
  let J := ⌊x⌋₊
  let A := Ioc u J
  let B := Ioc u (u*2^J)
  have hj : J ≤ u*2^J := (Nat.lt_two_pow_self.le).trans (Nat.le_mul_of_pos_left _ hu)
  have hsub : A ⊆ B := Ioc_subset_Ioc_right hj
  have hext (m n : ℕ) (hm : u < m) (hn : u < n) (he : J < m ∨ J < n) : f m n = 0 := by
    by_contra hf
    have hv := (hsupp m n (by omega) (by omega) hf).2
    have hv' : m*n ≤ J := Nat.le_floor hv
    rcases he with h | h
    · exact h.not_ge ((Nat.le_mul_of_pos_right m (by omega)).trans hv')
    · exact h.not_ge ((Nat.le_mul_of_pos_left n (by omega)).trans hv')
  have hAB : (∑ m ∈ A, ∑ n ∈ A, f m n) = ∑ m ∈ B, ∑ n ∈ B, f m n := by
    calc _ = ∑ m ∈ A, ∑ n ∈ B, f m n := by
           apply sum_congr rfl
           intro m hm
           apply sum_subset hsub
           intro n hn hna
           exact hext m n (mem_Ioc.mp hm).1 (mem_Ioc.mp hn).1 (Or.inr
             (lt_of_not_ge (fun h => hna (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,h⟩))))
         _ = _ := by
           apply sum_subset hsub
           intro m hm hma
           apply sum_eq_zero
           intro n hn
           exact hext m n (mem_Ioc.mp hm).1 (mem_Ioc.mp hn).1 (Or.inl
             (lt_of_not_ge (fun h => hma (mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,h⟩))))
  let block := fun i j : ℕ => ∑ m ∈ Ioc (u*2^i) (2*(u*2^i)), ∑ n ∈ Ioc (u*2^j) (2*(u*2^j)), f m n
  have hid : (∑ m ∈ B, ∑ n ∈ B, f m n) = ∑ i ∈ range J, ∑ j ∈ range J, block i j := by
    unfold B; rw [sum_blocks]
    apply sum_congr rfl
    intro i _
    simp_rw [sum_blocks u (f _) J]
    exact sum_comm
  let M := fun i : ℕ => u*2^i
  let v := fun i j => ((M i : ℕ) : ℝ)*(M j : ℝ)
  have hb (i j) : ‖block i j‖ ≤ T * (if v i j ≤ x then v i j else 0) := by
    by_cases hh : x^(3/4:ℝ) ≤ v i j ∧ v i j ≤ x
    · simpa only [hh.2,↓reduceIte] using hbox i j hh.1 hh.2
    have hz : block i j = 0 := by
      apply sum_eq_zero
      intro m hm
      apply sum_eq_zero
      intro n hn
      by_contra hf
      have hmn := hsupp m n (by have := (mem_Ioc.mp hm).1; omega) (by have := (mem_Ioc.mp hn).1; omega) hf
      have hbound := box_bounds hm hn
      change v i j < ((m*n : ℕ) : ℝ) ∧ _ ≤ 4*v i j at hbound
      exact hh ⟨by linarith [hmn.1,hbound.2],hbound.1.le.trans hmn.2⟩
    rw [hz,norm_zero]; split <;> positivity
  change ‖∑ m ∈ A, ∑ n ∈ A, f m n‖ ≤ _
  rw [hAB,hid]
  calc _ ≤ ∑ i ∈ range J, ∑ j ∈ range J, ‖block i j‖ :=
            (norm_sum_le _ _).trans (sum_le_sum fun i _ => norm_sum_le _ _)
       _ ≤ ∑ i ∈ range J, ∑ j ∈ range J, T*(if v i j ≤ x then v i j else 0) :=
            sum_le_sum fun i _ => sum_le_sum fun j _ => hb i j
       _ ≤ _ := by
            simp only [← mul_sum]
            apply mul_le_mul_of_nonneg_left _ hT
            simpa only [v,M,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
              double_le (u : ℝ) x (by exact_mod_cast hu) hx J

end KcShiftTuple

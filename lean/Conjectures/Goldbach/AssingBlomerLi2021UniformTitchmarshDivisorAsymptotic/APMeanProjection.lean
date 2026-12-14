import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeanAtom

/-! A low projection on either variable multiplies the common divisor
coefficient by the indicator of the retained range. -/
namespace TDAP.Mean
open Finset
noncomputable section

def common (F : ℕ → ℝ) (q w : ℕ) : ℝ :=
  ∑ d ∈ (q.gcd w).divisors, F d

def tail (z : ℕ) (F : ℕ → ℝ) (d : ℕ) : ℝ := if z < d then F d else 0

theorem common_comm (F : ℕ → ℝ) (q w : ℕ) : common F q w = common F w q := by
  rw [common, common, Nat.gcd_comm]

theorem common_eq (F : ℕ → ℝ) (w q : ℕ) (hq : 0 < q) :
    common F q w = ∑ d ∈ q.divisors, if d ∣ w then F d else 0 := by
  rw [common, ← sum_filter]
  have hh : (q.gcd w).divisors = q.divisors.filter (fun d => d ∣ w) := by
    ext d
    rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.1.1,hq.ne'⟩,h.1.2⟩,
      fun h => ⟨⟨h.1.1,h.2⟩,(Nat.gcd_pos_of_pos_left w hq).ne'⟩⟩
  rw [hh]

theorem proj_common (F : ℕ → ℝ) (w z q : ℕ) :
    proj z q (fun v => common F v w) =
      ∑ d ∈ q.divisors.filter (fun d => d ≤ z), if d ∣ w then F d else 0 := by
  have h := (invert (f:=fun d => if d ∣ w then F d else 0)
    (g:=fun v => common F v w)).mp (fun v hv => (common_eq F w v hv).symm)
  unfold proj
  exact sum_congr rfl fun d hd => h d (Nat.pos_of_mem_divisors (mem_filter.mp hd).1)

theorem sub_proj_common (F : ℕ → ℝ) (w z : ℕ) {q : ℕ} (hq : 0 < q) :
    common F q w - proj z q (fun v => common F v w) = common (tail z F) q w := by
  rw [proj_common, common_eq F w q hq, common_eq (tail z F) w q hq,
    sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  unfold tail
  by_cases hd : d ≤ z
  · simp [hd, not_lt.mpr hd]
  · simp [hd, lt_of_not_ge hd]

private theorem proj_linear (z q : ℕ) (F G : ℕ → ℝ) (c : ℝ)
    (h : ∀ v, v ∣ q → F v = c * G v) :
    proj z q F = c * proj z q G := by
  rw [proj, proj, Finset.mul_sum]
  apply sum_congr rfl
  intro d hd
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro v hv
  rw [h v (dvd_trans (Nat.dvd_of_mem_divisors hv)
    (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)), mul_left_comm]

private theorem proj_pair (z q : ℕ) (I : Finset ℕ) (F : ℕ → ℕ → ℝ) (G : ℕ → ℝ) :
    (∑ m ∈ I, proj z q (F m) * G m) = proj z q (fun v => ∑ m ∈ I, F m v * G m) := by
  simp only [proj, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]

theorem ker_left {q : ℕ} {a : ℤ} (hq : 0 < q) (ha : q.Coprime a.natAbs)
    (z n w : ℕ) (I : Finset ℕ) (F G : ℕ → ℝ) (c : ℝ)
    (h : ∀ v, v ∣ q → (∑ m ∈ I, atom a q v (m*n) * G m) = c * common F v w) :
    (∑ m ∈ I, ker z a q (m*n) * G m) = c * common (tail z F) q w := by
  simp only [ker, hit_eq_atom hq ha, low, sub_mul, sum_sub_distrib]
  rw [h q (dvd_refl _), proj_pair z q I (fun m v => atom a q v (m*n)) G,
    proj_linear z q _ _ c h, ← mul_sub, sub_proj_common F w z hq]

end
end TDAP.Mean

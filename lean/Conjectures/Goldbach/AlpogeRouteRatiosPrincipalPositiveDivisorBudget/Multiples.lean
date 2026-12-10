import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

open Finset
namespace PositiveDivisors
noncomputable section

private def quotients (s : Finset ℕ) (r : ℕ) :=
  (s.filter (fun d => r ∣ d)).image (fun d => d/r)

private theorem reindex (s : Finset ℕ) (r : ℕ) (g : ℕ → ℝ) :
    (∑ d ∈ s, if r ∣ d then g d else 0) = ∑ k ∈ quotients s r, g (k*r) := by
  rw [← sum_filter,quotients,sum_image]
  · exact sum_congr rfl fun d hd => congrArg g (Nat.div_mul_cancel (mem_filter.mp hd).2).symm
  · intro x hx y hy he
    change x/r=y/r at he
    simpa only [Nat.div_mul_cancel (mem_filter.mp hx).2,Nat.div_mul_cancel (mem_filter.mp hy).2]
      using congrArg (fun k => k*r) he

theorem prefix_mult (N r : ℕ) (hr : 0 < r) :
    (∑ d ∈ Icc 1 N, if r ∣ d then 1/(d:ℝ) else 0) ≤ (1+Real.log N)/(r:ℝ) := by
  rw [reindex (Icc 1 N) r (fun d => 1/(d:ℝ))]
  let T := quotients (Icc 1 N) r
  have hsub : T ⊆ Icc 1 N := by
    intro k hk
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hk
    obtain ⟨hI,hdiv⟩ := mem_filter.mp hd
    have h := mem_Icc.mp hI
    have he := Nat.div_mul_cancel hdiv
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h.1 hdiv) hr,
      (Nat.div_le_self _ _).trans h.2⟩
  have hhar := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at hhar
  push_cast at hhar
  calc
    _ = (∑ k ∈ T, (k:ℝ)⁻¹)/(r:ℝ) := by
      rw [Finset.sum_div]
      apply sum_congr rfl
      intro k _
      push_cast; ring
    _ ≤ (∑ k ∈ Icc 1 N, (k:ℝ)⁻¹)/(r:ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)) (Nat.cast_nonneg _)
    _ ≤ _ := div_le_div_of_nonneg_right hhar (Nat.cast_nonneg _)

private theorem invsq_sum (T : Finset ℕ) (l : ℕ) (hl : 0 < l) (hT : ∀ k ∈ T, l ≤ k) :
    (∑ k ∈ T, 1/(k:ℝ)^2) ≤ 2/(l:ℝ) := by
  let g := fun k : ℕ => 2/(k:ℝ)-2/((k:ℝ)+1)
  have hk (k : ℕ) (hk : l ≤ k) : 1/(k:ℝ)^2 ≤ g k := by
    have hr : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    dsimp [g]
    have hp : 0 < (k:ℝ) := by linarith
    field_simp
    <;> nlinarith [mul_nonneg (sub_nonneg.mpr hr) hp.le]
  have hsum (n : ℕ) : ∑ j ∈ range n, g (l+j) = 2/(l:ℝ)-2/((l:ℝ)+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih]; dsimp [g]; push_cast; ring
  let n := T.sup id+1
  let V := (range n).image (fun j => l+j)
  have hsub : T ⊆ V := by
    intro k hk'
    refine mem_image.mpr ⟨k-l,mem_range.mpr ?_,by have := hT k hk'; omega⟩
    have h : k ≤ T.sup id := le_sup (f:=id) hk'
    dsimp [n]; omega
  calc
    _ ≤ ∑ k ∈ T, g k := sum_le_sum fun k hk' => hk k (hT k hk')
    _ ≤ ∑ k ∈ V, g k := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro k hk' _
      obtain ⟨j,_,rfl⟩ := mem_image.mp hk'
      exact (by positivity : 0 ≤ 1/((l+j:ℕ):ℝ)^2).trans (hk _ (by omega))
    _ = 2/(l:ℝ)-2/((l:ℝ)+n) := by
      rw [show V=(range n).image (fun j => l+j) from rfl,sum_image]
      · exact hsum n
      · intro x _ y _ h; exact Nat.add_left_cancel h
    _ ≤ _ := sub_le_self _ (by positivity)

theorem tail_mult (s : Finset ℕ) (N r : ℕ) (hN : 0 < N) (hr : 0 < r) (hs : ∀ d ∈ s, N < d) :
    (∑ d ∈ s, if r ∣ d then 1/(d:ℝ)^2 else 0) ≤ (2/(N:ℝ))/(r:ℝ) := by
  rw [reindex s r (fun d => 1/(d:ℝ)^2)]
  let T := quotients s r
  let l := N/r+1
  have hl : 0 < l := Nat.succ_pos _
  have hT : ∀ k ∈ T, l ≤ k := by
    intro k hk
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hk
    obtain ⟨hd',hv⟩ := mem_filter.mp hd
    exact (Nat.div_lt_iff_lt_mul hr).2 ((hs d hd').trans_eq (Nat.div_mul_cancel hv).symm)
  have hNr := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self (N/r))
  have hNr' : (N:ℝ) ≤ (l:ℝ)*r := by exact_mod_cast hNr.le
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  calc
    _ = (∑ k ∈ T, 1/(k:ℝ)^2)/(r:ℝ)^2 := by
      rw [Finset.sum_div]
      apply sum_congr rfl
      intro k _
      push_cast; ring
    _ ≤ (2/(l:ℝ))/(r:ℝ)^2 := div_le_div_of_nonneg_right (invsq_sum T l hl hT) (sq_nonneg _)
    _ ≤ _ := by
      calc
        _ = (2/((l:ℝ)*r))/(r:ℝ) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hN' hNr') hr'.le

end
end PositiveDivisors


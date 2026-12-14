import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Scaling

namespace RadicalSieve.Mesh
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

theorem encode_truth (L : ℕ → Bool) (n : ℕ) :
    ∃ v, ∀ j < n, L j = Nat.testBit v j := by
  induction n generalizing L with
  | zero => exact ⟨0,fun j hj => by omega⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih (fun j => L (j+1))
    refine ⟨Nat.bit (L 0) v,?_⟩
    rintro (_|j) hj
    · simp [Nat.testBit_bit_zero]
    · rw [Nat.testBit_bit_succ]
      exact hv _ (by omega)

variable {w : Fin m → ℝ} {x : Fin m → ℕ}

theorem length_error (hm : m ≤ 22)
    (hx : ∀ i, w i ≤ height (x i) + 1/500000) (A : Finset (Fin m)) :
    mass w A ≤ height (∑ i ∈ A, x i) + 22/500000 := by
  have hc : (A.card:ℝ) ≤ 22 := by
    exact_mod_cast (A.card_le_univ.trans (by simpa using hm : Fintype.card (Fin m) ≤ 22))
  have h := sum_le_sum (s:=A) (f:=w) (fun i _ => hx i)
  rw [sum_add_distrib, sum_const,nsmul_eq_mul] at h
  rw [← height_sum]
  unfold mass
  linarith only [h,hc]

def statuses (w : Fin m → ℝ) (j : ℕ) := decide (mass w (face m j) < border)

theorem aligned (hm : m ≤ 22) (hs : sized w univ) (ha : ¬accessible w univ)
    (hx : ∀ i, w i ≤ height (x i) + 1/500000) (j : ℕ) :
    accepts (branchRow j (statuses w j)) x := by
  by_cases he : mass w (face m j) < border
  · rw [statuses,decide_eq_true he,accepts,(branch_value x j).2,← height_iff]
    change height ((whole-70003)*stepCount) ≤ _
    rw [height_num]
    have h := length_error hm hx (univ \ face m j)
    have h' := mass_sdiff w (subset_univ (face m j))
    unfold border at he
    norm_num [whole]
    linarith [hs.1]
  · rw [statuses,decide_eq_false he,accepts,(branch_value x j).1,← height_iff]
    change height (79998*stepCount) ≤ _
    rw [height_num]
    have h := gap ha (subset_univ _) (le_of_not_gt he)
    unfold topCut at h
    norm_num
    linarith [length_error hm hx (face m j)]

def contribution (x : Fin m → ℕ) (v : ℝ) := v * resolution / ((∏ i, x i:ℕ):ℝ)

theorem legal (hm : m ≤ 22) (hs : sized w univ) (ha : ¬accessible w univ)
    (hx : ∀ i, w i ≤ height (x i) + 1/500000)
    (hp : ∀ i, 0 < x i) :
    admissible x (contribution x (weightLoss w)) 1 0 := by
  refine ⟨statuses w,?_,fun j _ => aligned hm hs ha hx j,?_⟩
  · intro j _
    constructor
    · intro h
      have hh : j = 0 := by
        by_contra hn
        have hj : 0<j := Nat.pos_of_ne_zero hn
        have h' := Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow hn)
        simp [h'] at h
      subst j
      simp [statuses, face_zero,mass,border]
    · simp
  · intro z hz
    have h : weightLoss w ≤ (z:ℝ) := by
      rcases hz with hr|hr
      · exact (weight_rough w).trans (Nat.cast_le.mpr hr)
      have ht (v : ℕ) (hv : ∀ j < 2^m, statuses w j = Nat.testBit v j) :
          (tally m (Nat.testBit v) : ℝ) = weightLoss w :=
        tally_formula fun j hj => by rw [←hv j hj,statuses,decide_eq_true_iff]
      obtain ⟨v,hv⟩ := encode_truth (statuses w) (2^m)
      exact (ht _ hv).symm.le.trans (Nat.cast_le.mpr (hr _ hv))
    have hd : 0 < ((∏ i, x i:ℕ):ℝ) := Nat.cast_pos.mpr (prod_pos fun i _ => hp i)
    rw [contribution, div_mul_cancel₀ _ hd.ne',mul_assoc z, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg resolution)

end
end RadicalSieve.Mesh

import Conjectures.TriangleLogSaving.Am112.AmLocal
namespace PairBudget
open Finset
noncomputable section

def pairLoc (D E : Finset ℕ) (h p i : ℕ) : ℝ :=
  (if p ∈ D then localW p h i else 1) * (if p ∈ E then localW p h i else 1)

theorem pair_period (D E : Finset ℕ) (h p : ℕ) : Period p (pairLoc D E h p) := by
  intro a b he
  rw [pairLoc,pairLoc,local_period p h he]

theorem pair_factor (D E : Finset ℕ) (h i : ℕ) :
    kernel D h i * kernel E h i = ∏ p ∈ D ∪ E, pairLoc D E h p i := by
  have hD : (D ∪ E).filter (· ∈ D) = D := by ext; simp
  have hE : (D ∪ E).filter (· ∈ E) = E := by ext; simp
  simp only [pairLoc,prod_mul_distrib,←prod_filter,hD,hE,kernel]

theorem AllPrime.union {D E : Finset ℕ} (hD : AllPrime D) (hE : AllPrime E) : AllPrime (D ∪ E) :=
  fun p hp => (mem_union.mp hp).elim (hD p) (hE p)

theorem kernel_orth {D E : Finset ℕ} (hD : AllPrime D) (hE : AllPrime E) (hne : D ≠ E) (h : ℕ) :
    ∑ i ∈ range (size (D ∪ E)), kernel D h i * kernel E h i = 0 := by
  simp only [pair_factor]
  rw [prod_crt (hD.union hE) (pairLoc D E h) (fun p _ => pair_period D E h p)]
  by_contra hbad
  apply hne
  ext p
  constructor
  · intro hd
    by_contra he
    apply hbad
    apply prod_eq_zero (mem_union.mpr (Or.inl hd))
    simpa [pairLoc,hd,he] using local_zero (hD p hd) h
  · intro he
    by_contra hd
    apply hbad
    apply prod_eq_zero (mem_union.mpr (Or.inr he))
    simpa [pairLoc,hd,he] using local_zero (hE p he) h

theorem kernel_diag {D : Finset ℕ} (hD : AllPrime D) (h : ℕ) :
    ∑ i ∈ range (size D), kernel D h i * kernel D h i ≤ (size D:ℝ) * diag D h := by
  let f := fun p i => localW p h i * localW p h i
  have hf : ∀ p ∈ D, Period p (f p) := by
    intro p _ a b he
    dsimp [f]
    rw [local_period p h he]
  simp only [kernel,←prod_mul_distrib]
  rw [prod_crt hD f hf]
  rw [size,diag,Nat.cast_prod,←prod_mul_distrib]
  exact prod_le_prod₀
    (fun p _ => sum_nonneg (fun i _ => mul_self_nonneg (localW p h i)))
    (fun p hp => local_second (hD p hp) h)

theorem kernel_mean {D E : Finset ℕ} (hD : AllPrime D) (hE : AllPrime E) (h : ℕ) :
    ∑ i ∈ range (size (D ∪ E)), kernel D h i * kernel E h i ≤
      (size (D ∪ E):ℝ) * (if D = E then diag D h else 0) := by
  by_cases he : D = E
  · subst E
    simpa only [union_idempotent,ite_true] using kernel_diag hD h
  · rw [ite_eq_right he,mul_zero,kernel_orth hD hE he]

theorem kernel_period (D E : Finset ℕ) (h : ℕ) :
    Period (size (D ∪ E)) (fun i => kernel D h i * kernel E h i) := by
  intro a b he
  dsimp only
  rw [pair_factor,pair_factor]
  exact prod_period _ (pairLoc D E h) (fun p _ => pair_period D E h p) he

theorem size_union {D E : Finset ℕ} (hD : AllPrime D) :
    size (D ∪ E) ≤ size D * size E := by
  have hh : 1 ≤ size (D ∩ E) := (hD.mono inter_subset_left).pos
  calc
    _ ≤ size (D ∪ E) * size (D ∩ E) := Nat.le_mul_of_pos_right _ hh
    _ = _ := prod_union_inter

theorem kernel_sum {D E : Finset ℕ} {z : ℕ} (hD : AllPrime D) (hE : AllPrime E)
    (hzD : size D ≤ z) (hzE : size E ≤ z) (h M : ℕ) :
    ∑ i ∈ range M, kernel D h i * kernel E h i ≤
      M * (if D = E then diag D h else 0) + (z:ℝ)^4 := by
  have hm : (size (D ∪ E):ℝ) ≤ (z:ℝ)^2 := by
    rw [sq]
    exact_mod_cast (size_union (E:=E) hD).trans (Nat.mul_le_mul hzD hzE)
  have hb : ∀ i, kernel D h i * kernel E h i ≤ (z:ℝ)^2 := by
    intro i
    have hd : |kernel D h i| ≤ (z:ℝ) := (kernel_abs hD h i).trans (by exact_mod_cast hzD)
    have he : |kernel E h i| ≤ (z:ℝ) := (kernel_abs hE h i).trans (by exact_mod_cast hzE)
    rw [sq]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hd he (abs_nonneg _) (by positivity))
  have ha : 0 ≤ if D = E then diag D h else 0 := by split; exact diag_nonneg D h; exact le_rfl
  apply (period_upper (hD.union hE).pos (kernel_period D E h) ha (by positivity)
    (kernel_mean hD hE h) hb M).trans
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans (by exact le_of_eq (by ring))

end
end PairBudget

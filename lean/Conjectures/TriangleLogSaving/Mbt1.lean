import Mathlib

/- Choose one of the three positions in each block independently.
For lags at least three, products whose first positions belong to
different blocks are orthogonal by averaging the earlier block.
The permutation bound follows from a pointwise affine minorant. -/
namespace TripleLag
open Finset
open scoped Fin.CommRing
noncomputable section

abbrev Board (m : ℕ) := Fin (m+1) → Fin 3
variable {m : ℕ}

def ix (m i : ℕ) : Fin (m+1) := ⟨min m (i/3), by omega⟩
def w (x : Board m) (i : ℕ) : ℝ := if i % 3 = (x (ix m i)).val then 2 else -1
def pair (r i : ℕ) (x : Board m) := w x i * w x (i+r)
def corr (r : ℕ) (x : Board m) := ∑ i ∈ range (3*m-r), pair r i x

lemma blocks (x : Board m) (j : ℕ) :
    ∃ a < 3, ∀ i < 3, w x (3*j+i) = if i = a then 2 else -1 := by
  refine ⟨(x (ix m (3*j))).val, Fin.isLt _, ?_⟩
  intro i hi
  have he : ix m (3*j+i) = ix m (3*j) := by apply Fin.ext; simp only [ix]; omega
  rw [w,he,show (3*j+i) % 3=i by omega]

lemma total (x : Board m) (n : ℕ) : (∑ i ∈ range (3*n), w x i) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a,ha,h⟩ := blocks x n
    rw [Nat.mul_succ,sum_range_add,ih,zero_add]
    simp only [sum_range_succ,sum_range_zero,zero_add]
    rw [h 0 (by decide),h 1 (by decide),h 2 (by decide)]
    interval_cases a <;> norm_num

lemma matching (x : Board m) (σ : Equiv.Perm (Fin (3*m))) :
    (4:ℝ)*m ≤ ∑ i : Fin (3*m), |w x i.val + w x (σ i).val| := by
  have he : (∑ i : Fin (3*m), w x i.val) = 0 := by
    rw [Fin.sum_univ_eq_sum_range,total]
  have hp : (∑ i : Fin (3*m), w x (σ i).val) = 0 :=
    (Equiv.sum_comp σ (fun i => w x i.val)).trans he
  calc
    _ = ∑ i : Fin (3*m), (4 - (w x i.val + w x (σ i).val))/3 := by
      rw [← sum_div,sum_sub_distrib,sum_add_distrib,he,hp,sum_const,nsmul_eq_mul,
        card_univ,Fintype.card_fin]
      push_cast
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      unfold w
      split_ifs <;> norm_num

lemma pair_bd (r i : ℕ) (x : Board m) : |pair r i x| ≤ 4 := by
  unfold pair w
  split_ifs <;> norm_num

def step (m i : ℕ) (z : Fin 3) : Board m := fun a => if a = ix m i then z else 0

lemma center (i : ℕ) (x : Board m) : (∑ z : Fin 3, w (x + step m i z) i) = 0 := by
  let f : Fin 3 → ℝ := fun a => if i % 3 = a.val then 2 else -1
  have he : ∑ z : Fin 3, w (x + step m i z) i = ∑ z, f z := by
    rw [← Equiv.sum_comp (Equiv.addLeft (x (ix m i))) f]
    apply sum_congr rfl
    intro z _
    simp [w,f,step]
  rw [he,Fin.sum_univ_three]
  unfold f
  generalize hk : i % 3=k
  have h : k < 3 := by omega
  interval_cases k <;> norm_num

lemma stay (x : Board m) (i j : ℕ) (h : i/3 < j/3) (hi : i < 3*m) (z : Fin 3) :
    w (x + step m i z) j = w x j := by
  have hn : ix m j ≠ ix m i := by
    intro h'
    have := congrArg Fin.val h'
    simp only [ix] at this
    omega
  simp [w,step,hn]

lemma ortho_lt (r i j : ℕ) (hr : 3 ≤ r) (hi : i < 3*m)
    (h : i/3 < j/3) : ∑ x : Board m, pair r i x * pair r j x = 0 := by
  let f : Board m → ℝ := fun x => pair r i x * pair r j x
  have hz (x : Board m) : ∑ z : Fin 3, f (x + step m i z) = 0 := by
    dsimp only [f,pair]
    simp_rw [stay x i (i+r) (by omega) hi,stay x i j h hi,
      stay x i (j+r) (by omega) hi,← sum_mul,center,zero_mul]
  have hs (z : Fin 3) : ∑ x : Board m, f (x + step m i z) = ∑ x, f x :=
    Equiv.sum_comp (Equiv.addRight (step m i z)) f
  have H : ∑ x : Board m, ∑ z : Fin 3, f (x + step m i z) = 0 :=
    sum_eq_zero fun x _ => hz x
  rw [sum_comm] at H
  simp only [hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at H
  change ∑ x : Board m, f x = 0
  linarith

lemma row (m r i : ℕ) (hr : 3 ≤ r) (hi : i < 3*m-r) :
    (∑ j ∈ range (3*m-r), ∑ x : Board m, pair r i x * pair r j x) ≤
    ∑ _ : Board m, (48:ℝ) := by
  let s := (range (3*m-r)).filter (fun j => j/3 = i/3)
  have hc : s.card ≤ 3 := by
    have hs : s ⊆ Ico (3*(i/3)) (3*(i/3)+3) := by
      intro j hj
      have := (mem_filter.mp hj).2
      rw [mem_Ico]
      omega
    have H := card_le_card hs
    rw [Nat.card_Ico] at H
    omega
  calc
    _ ≤ ∑ j ∈ range (3*m-r), if j/3 = i/3 then (∑ _ : Board m, (16:ℝ)) else 0 := by
      apply sum_le_sum
      intro j hj
      rw [mem_range] at hj
      split_ifs with h
      · apply sum_le_sum
        intro x _
        apply (le_abs_self _).trans
        rw [abs_mul]
        exact (mul_le_mul (pair_bd r i x) (pair_bd r j x) (abs_nonneg _) (by norm_num)).trans
          (by norm_num)
      · rcases lt_or_gt_of_ne h with h'|h'
        · simp_rw [mul_comm (pair r i _) (pair r j _)]
          exact le_of_eq (ortho_lt r j i hr (by omega) h')
        · exact le_of_eq (ortho_lt r i j hr (by omega) h')
    _ = ∑ _ ∈ s, ∑ _ : Board m, (16:ℝ) := (sum_filter _ _).symm
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro x _
      rw [sum_const,nsmul_eq_mul]
      linarith [show (s.card:ℝ) ≤ 3 by exact_mod_cast hc]

lemma variance (m r : ℕ) (hr : 3 ≤ r) :
    (∑ x : Board m, (corr r x)^2) ≤ ∑ _ : Board m, (144:ℝ)*m := by
  unfold corr
  simp_rw [sq,sum_mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ range (3*m-r), ∑ _ : Board m, (48:ℝ) := by
      apply sum_le_sum
      intro i hi
      rw [sum_comm]
      exact row m r i hr (mem_range.mp hi)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro x _
      rw [sum_const,nsmul_eq_mul,card_range]
      have h : ((3*m-r:ℕ):ℝ) ≤ 3*m := by exact_mod_cast Nat.sub_le (3*m) r
      linarith


lemma long (m r : ℕ) (hm : 1 ≤ m) (hr : 3 ≤ r) :
    (∑ x : Board m, |corr r x|) ≤ ∑ _ : Board m, (12:ℝ)*Real.sqrt m := by
  have hp : 0 < (24:ℝ)*Real.sqrt m := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum,mul_sum]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ m by positivity)
  calc
    _ ≤ ∑ x : Board m, ((corr r x)^2 + 144*m) := by
      apply sum_le_sum
      intro x _
      have H := sq_nonneg (|corr r x| - 12*Real.sqrt m)
      rw [sub_sq,sq_abs,mul_pow] at H
      nlinarith only [hs,H]
    _ ≤ ∑ _ : Board m, ((144:ℝ)*m + 144*m) := by
      rw [sum_add_distrib,sum_add_distrib]
      exact add_le_add_left (variance m r hr) _
    _ = _ := by
      apply sum_congr rfl
      intro x _
      nlinarith only [hs]

lemma short (x : Board m) (r : ℕ) : |corr r x| ≤ 12*m := by
  unfold corr
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun i _ => pair_bd r i x)).trans
  rw [sum_const,nsmul_eq_mul,card_range]
  have h : ((3*m-r:ℕ):ℝ) ≤ 3*m := by exact_mod_cast Nat.sub_le (3*m) r
  linarith

lemma choose (m : ℕ) (hm : 1 ≤ m) :
    ∃ x : Board m, (∑ r ∈ range (3*m), |corr r x|) ≤ 72*m*Real.sqrt m := by
  let A := fun r : ℕ => (if r < 3 then 12*(m:ℝ) else 0) + 12*Real.sqrt m
  have havg : (∑ r ∈ range (3*m), A r) ≤ 72*m*Real.sqrt m := by
    have hf : (range (3*m)).filter (fun r => r < 3) = range 3 := by
      ext r; simp only [mem_filter,mem_range]; omega
    unfold A
    rw [sum_add_distrib,← sum_filter,hf,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      card_range,card_range]
    push_cast
    have h : 1 ≤ Real.sqrt m := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
    nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ m)]
  have H : (∑ x : Board m, ∑ r ∈ range (3*m), |corr r x|) ≤
      ∑ _ : Board m, 72*m*Real.sqrt m := by
    apply le_trans _ (sum_le_sum fun _ _ => havg)
    rw [sum_comm,sum_comm (f:=fun (_ : Board m) (r : ℕ) => A r)]
    apply sum_le_sum
    intro r _
    unfold A
    by_cases h : r < 3
    · rw [if_pos h]
      apply sum_le_sum
      intro x _
      exact (short x r).trans (le_add_of_nonneg_right (by positivity))
    · rw [if_neg h,zero_add]
      exact long m r hm (le_of_not_gt h)
  obtain ⟨x,_,hx⟩ := exists_le_of_sum_le univ_nonempty H
  exact ⟨x,hx⟩

end
end TripleLag

open TripleLag Finset in
theorem Conjectures.TriangleLogSaving.Mbt1 : (
open scoped Classical in
let Q := fun (m : ℕ) (w : ℕ → ℝ) =>
  ∑ r ∈ Finset.range m, |∑ i ∈ Finset.range (m-r), w i*w (i+r)|
∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∃ w : ℕ → ℝ,
 (∀ j < m, ∃ r < 3, ∀ i < 3, w (3*j+i) = if i = r then 2 else -1) ∧
 Q (3*m) w ≤ C*m*Real.sqrt m ∧
 ∀ σ : Equiv.Perm (Fin (3*m)), (4:ℝ)*m ≤ ∑ i : Fin (3*m), |w i.val+w (σ i).val|
) := by
  intro Q
  refine ⟨72,by norm_num,?_⟩
  intro m hm
  obtain ⟨x,hx⟩ := TripleLag.choose m hm
  exact ⟨TripleLag.w x, fun j _ => blocks x j, hx, matching x⟩

import Mathlib

namespace Erased
open Finset
noncomputable section
open scoped Classical

variable {m : ℕ} {q : Fin m → ℕ}
abbrev Pt (q : Fin m → ℕ) := (i : Fin m) → Fin (q i)
def E (q : Fin m → ℕ) (f : Pt q → ℝ) := (∑ x, f x)/((∏ i, q i : ℕ):ℝ)
def P (A : Finset (Pt q)) (S : Finset (Fin m)) (x : Pt q) :=
  E q (fun y => if (fun i => if i ∈ S then y i else x i) ∈ A then
    ((∏ i, q i : ℕ):ℝ)/A.card else 0) - 1
def good (A : Finset (Pt q)) :=
  A.Nonempty ∧ (∀ S : Finset (Fin m), S.card=3 → ∀ x, P A S x=0) ∧
    (∀ i, E q (fun x => P A {i} x^2) ≤ 1)
def dist (A : Finset (Pt q)) (i j : Fin m) := E q (fun x => |P A {i,j} x|)/2
def rad (m : ℕ) := Real.sqrt ((m:ℝ)-1)
def score (A : Finset (Pt q)) (i : Fin m) :=
  (∑ j ∈ (univ : Finset (Fin m)).erase i, dist A i j)/((m:ℝ)-1)
def tight (A : Finset (Pt q)) (i : Fin m) :=
  (∀ x, P A {i} x=∑ j ∈ (univ : Finset (Fin m)).erase i, P A {i,j} x) ∧
  (∀ j ∈ (univ : Finset (Fin m)).erase i, ∀ x, |P A {i,j} x|=1/rad m)

def bias (k : ℕ) := ((2*k).choose k:ℝ)/4^k

theorem eu_card (q : Fin m → ℕ) : Fintype.card (Pt q) = ∏ i, q i := by
  simp [Pt, Fintype.card_pi]

theorem eu_pos {A : Finset (Pt q)} (ha : A.Nonempty) :
    0 < ((∏ i, q i : ℕ) : ℝ) := by
  obtain ⟨x, _⟩ := ha
  rw [← eu_card]
  exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty (Pt q) from ⟨x⟩)

theorem eu_const {A : Finset (Pt q)} (ha : A.Nonempty) (c : ℝ) :
    E q (fun _ => c) = c := by
  unfold E
  rw [sum_const, card_univ, eu_card, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ (eu_pos ha).ne']

theorem eu_sub (f g : Pt q → ℝ) :
    E q (fun x => f x - g x) = E q f - E q g := by
  unfold E
  rw [sum_sub_distrib, sub_div]

theorem eu_add (f g : Pt q → ℝ) :
    E q (fun x => f x + g x) = E q f + E q g := by
  unfold E
  rw [sum_add_distrib, add_div]

theorem eu_mul (a : ℝ) (f : Pt q → ℝ) :
    E q (fun x => a * f x) = a * E q f := by
  unfold E
  rw [← mul_sum, mul_div_assoc]

theorem eu_sum (S : Finset (Fin m)) (f : Fin m → Pt q → ℝ) :
    E q (fun x => ∑ j ∈ S, f j x) = ∑ j ∈ S, E q (f j) := by
  unfold E
  rw [Finset.sum_comm, Finset.sum_div]

theorem eu_sq_nonneg (f : Pt q → ℝ) : 0 ≤ E q (fun x => f x ^ 2) :=
  div_nonneg (sum_nonneg fun x _ => sq_nonneg (f x)) (Nat.cast_nonneg _)

theorem eu_sq_zero {A : Finset (Pt q)} (ha : A.Nonempty) (f : Pt q → ℝ)
    (h : E q (fun x => f x ^ 2) = 0) (x : Pt q) : f x = 0 := by
  have hs := (div_eq_zero_iff.mp h).resolve_right (eu_pos ha).ne'
  have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (f y))).mp hs x (mem_univ _)
  simpa using hx

theorem eu_sub_square (f g : Pt q → ℝ) :
    E q (fun x => (f x - g x)^2) =
      E q (fun x => f x ^ 2) - 2 * E q (fun x => g x * f x) + E q (fun x => g x ^ 2) := by
  rw [← eu_mul, ← eu_sub, ← eu_add]
  exact congrArg (E q) (funext fun x => by ring)

def eu_mix (S : Finset (Fin m)) (x y : Pt q) : Pt q :=
  fun i => if i ∈ S then y i else x i

theorem eu_swap_twice (S : Finset (Fin m)) (x y : Pt q) :
    eu_mix S (eu_mix S x y) (eu_mix S y x) = x := by
  funext i
  by_cases hi : i ∈ S <;> simp [eu_mix, hi]

def eu_swap (S : Finset (Fin m)) : Equiv.Perm (Pt q × Pt q) where
  toFun z := (eu_mix S z.1 z.2, eu_mix S z.2 z.1)
  invFun z := (eu_mix S z.1 z.2, eu_mix S z.2 z.1)
  left_inv z := by simp only [eu_swap_twice]
  right_inv z := by simp only [eu_swap_twice]

theorem eu_average {A : Finset (Pt q)} (ha : A.Nonempty) (S : Finset (Fin m)) (f : Pt q → ℝ) :
    E q (fun x => E q (fun y => f (eu_mix S x y))) = E q f := by
  have h : (∑ x, ∑ y, f (eu_mix S x y)) = ∑ x, ∑ _ : Pt q, f x := by
    have he := Equiv.sum_comp (eu_swap (q := q) S) (fun z => f z.1)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
    exact he
  calc
    _ = E q (fun x => E q (fun _ => f x)) := by
      unfold E
      rw [← Finset.sum_div, h, Finset.sum_div]
    _ = _ := by simp only [eu_const ha]

def eu_density (A : Finset (Pt q)) (x : Pt q) :=
  if x ∈ A then ((∏ i, q i : ℕ) : ℝ) / A.card else 0

theorem eu_comp {A : Finset (Pt q)} (ha : A.Nonempty)
    (S T : Finset (Fin m)) (x : Pt q) :
    E q (fun y => P A T (eu_mix S x y)) = P A (S ∪ T) x := by
  change E q (fun y => E q (fun z => eu_density A (eu_mix T (eu_mix S x y) z)) - 1) =
    E q (fun y => eu_density A (eu_mix (S ∪ T) x y)) - 1
  rw [eu_sub, eu_const ha]
  congr 1
  refine Eq.trans ?_ (eu_average ha T (fun y => eu_density A (eu_mix (S ∪ T) x y)))
  refine congrArg (E q) (funext fun y => congrArg (E q) (funext fun z => ?_))
  have h : eu_mix T (eu_mix S x y) z = eu_mix (S ∪ T) x (eu_mix T y z) := by
    funext i
    by_cases hi : i ∈ T <;> simp [eu_mix, hi]
  rw [h]

theorem eu_stable (A : Finset (Pt q)) (S : Finset (Fin m)) (x y : Pt q) :
    P A S (eu_mix S x y) = P A S x := by
  change E q (fun z => eu_density A (eu_mix S (eu_mix S x y) z)) - 1 =
    E q (fun z => eu_density A (eu_mix S x z)) - 1
  congr 1
  refine congrArg (E q) (funext fun z => ?_)
  have h : eu_mix S (eu_mix S x y) z = eu_mix S x z := by
    funext i
    by_cases hi : i ∈ S <;> simp [eu_mix, hi]
  rw [h]

theorem eu_dot {A : Finset (Pt q)} (ha : A.Nonempty) (S T : Finset (Fin m)) :
    E q (fun x => P A S x * P A T x) = E q (fun x => P A S x * P A (S ∪ T) x) := by
  rw [← eu_average ha S (fun x => P A S x * P A T x)]
  refine congrArg (E q) (funext fun x => ?_)
  simp only [eu_stable, eu_mul, eu_comp ha]

theorem eu_pair {A : Finset (Pt q)} (hg : good A) (i j k : Fin m)
    (hj : j ≠ i) (hk : k ≠ i) (hne : k ≠ j) :
    E q (fun x => P A {i,j} x * P A {i,k} x) = 0 := by
  have ht : ({i,j} ∪ {i,k} : Finset (Fin m)) = {i,j,k} := by
    ext a
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  have hc : ({i,j,k} : Finset (Fin m)).card = 3 := by
    simp [hj.symm, hk.symm, hne.symm]
  rw [eu_dot hg.1, ht]
  simp only [hg.2.1 _ hc, mul_zero, eu_const hg.1]

def eu_J (i : Fin m) := (univ : Finset (Fin m)).erase i

def eu_total (A : Finset (Pt q)) (i : Fin m) (x : Pt q) :=
  ∑ j ∈ eu_J i, P A {i,j} x

def eu_energy (A : Finset (Pt q)) (i : Fin m) :=
  ∑ j ∈ eu_J i, E q (fun x => P A {i,j} x ^ 2)

theorem eu_diag {A : Finset (Pt q)} (hg : good A) (i : Fin m) :
    E q (fun x => (eu_total A i x)^2) = eu_energy A i := by
  unfold eu_energy eu_total
  simp only [sq, Finset.sum_mul_sum]
  rw [eu_sum (eu_J i) (fun j x => ∑ k ∈ eu_J i, P A {i,j} x * P A {i,k} x)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [eu_sum (eu_J i) (fun k x => P A {i,j} x * P A {i,k} x)]
  refine Finset.sum_eq_single_of_mem j hj fun k hk hne => ?_
  exact eu_pair hg i j k (mem_erase.mp hj).1 (mem_erase.mp hk).1 hne

theorem eu_mixed {A : Finset (Pt q)} (ha : A.Nonempty) (i : Fin m) :
    E q (fun x => eu_total A i x * P A {i} x) = eu_energy A i := by
  unfold eu_energy eu_total
  simp only [Finset.sum_mul]
  rw [eu_sum (eu_J i) (fun j x => P A {i,j} x * P A {i} x)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hu : ({i,j} ∪ {i} : Finset (Fin m)) = {i,j} :=
    union_eq_left.mpr (singleton_subset_iff.mpr (mem_insert_self _ _))
  rw [eu_dot ha, hu]
  simp only [sq]

def eu_residue (A : Finset (Pt q)) (i : Fin m) :=
  E q (fun x => (P A {i} x - eu_total A i x)^2)

theorem eu_residue_eq {A : Finset (Pt q)} (hg : good A) (i : Fin m) :
    eu_residue A i = E q (fun x => P A {i} x ^ 2) - eu_energy A i := by
  unfold eu_residue
  rw [eu_sub_square, eu_mixed hg.1, eu_diag hg]
  ring

def eu_penalty (A : Finset (Pt q)) (i : Fin m) :=
  ∑ j ∈ eu_J i, E q (fun x => (|P A {i,j} x| - 1 / rad m)^2)

theorem eu_penalty_eq {A : Finset (Pt q)} (ha : A.Nonempty) (i : Fin m) :
    eu_penalty A i = eu_energy A i - 4 * (1 / rad m) * (∑ j ∈ eu_J i, dist A i j) +
      ((eu_J i).card : ℝ) * (1 / rad m)^2 := by
  unfold eu_penalty eu_energy
  have hc : ((eu_J i).card : ℝ) * (1 / rad m)^2 =
      ∑ _j ∈ eu_J i, (1 / rad m)^2 := by rw [sum_const, nsmul_eq_mul]
  rw [hc, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eu_sub_square (fun x => |P A {i,j} x|) (fun _ => 1 / rad m), eu_mul, eu_const ha]
  simp only [sq_abs, dist]
  ring

theorem eu_card_J (hm : 3 ≤ m) (i : Fin m) :
    ((eu_J i).card : ℝ) = (m : ℝ) - 1 := by
  have hm' : 1 ≤ m := by omega
  rw [eu_J, Finset.card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
    Nat.cast_sub hm', Nat.cast_one]

theorem eu_rad (hm : 3 ≤ m) : 0 < rad m ∧ (rad m)^2 = (m : ℝ) - 1 := by
  have h : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h' : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  exact ⟨Real.sqrt_pos_of_pos h', Real.sq_sqrt h'.le⟩

theorem eu_deficit {A : Finset (Pt q)} (hm : 3 ≤ m) (hg : good A) (i : Fin m) :
    2 - 4 * rad m * score A i =
    (1 - E q (fun x => P A {i} x ^ 2)) + eu_residue A i + eu_penalty A i := by
  obtain ⟨hr, hr2⟩ := eu_rad hm
  rw [eu_residue_eq hg, eu_penalty_eq hg.1, eu_card_J hm, score, ← hr2]
  unfold eu_J
  field_simp
  ring

theorem eu_attain {A : Finset (Pt q)} (ha : A.Nonempty) (hm : 3 ≤ m)
    (i : Fin m) (ht : tight A i) : score A i = 1 / (2 * rad m) := by
  have hd (j : Fin m) (hj : j ∈ eu_J i) : dist A i j = 1 / (2 * rad m) := by
    unfold dist
    have hh : (fun x => |P A {i,j} x|) = (fun _ => 1 / rad m) := funext (ht.2 j hj)
    rw [hh, eu_const ha, div_div, mul_comm (rad m)]
  have hm' : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  change (∑ j ∈ eu_J i, dist A i j) / ((m : ℝ) - 1) = _
  rw [Finset.sum_congr rfl hd, sum_const, nsmul_eq_mul, eu_card_J hm, mul_comm,
    mul_div_cancel_right₀ _ (sub_pos.mpr hm').ne']

theorem upper (A : Finset (Pt q)) (hm : 3 ≤ m) (hg : good A) :
    ∀ i, score A i ≤ 1/(2*rad m) ∧ (score A i = 1/(2*rad m) ↔ tight A i) := by
  intro i
  have hr : 0 < 2 * rad m := mul_pos (by norm_num) (eu_rad hm).1
  have hv := hg.2.2 i
  have hd := eu_deficit hm hg i
  have hR : 0 ≤ eu_residue A i := eu_sq_nonneg (fun x => P A {i} x - eu_total A i x)
  have hC : 0 ≤ eu_penalty A i :=
    Finset.sum_nonneg fun j _ => eu_sq_nonneg (fun x => |P A {i,j} x| - 1 / rad m)
  refine ⟨(le_div_iff₀ hr).mpr ?_, ?_, eu_attain hg.1 hm i⟩
  · linarith
  · intro he
    rw [eq_div_iff hr.ne'] at he
    have hzR : eu_residue A i = 0 := by linarith
    have hzC : eu_penalty A i = 0 := by linarith
    constructor
    · intro x
      exact sub_eq_zero.mp (eu_sq_zero hg.1 (fun y => P A {i} y - eu_total A i y) hzR x)
    · intro j hj x
      have hzj := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => eu_sq_nonneg (fun y => |P A {i,k} y| - 1 / rad m))).mp hzC j hj
      exact sub_eq_zero.mp (eu_sq_zero hg.1 (fun y => |P A {i,j} y| - 1 / rad m) hzj x)

end
end Erased

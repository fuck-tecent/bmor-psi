import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring

/- Independent finite expansion for the corrected K08 questions.
   Background: ShueiTsuki/centered.triangle.log.saving, release v1.
   For a related use of the crossing-permutation observation in determinantal
   processes, see J. Theor. Probab. 38 (2025), DOI 10.1007/s10959-025-01421-0.
   We only need the entry and row bounds, not that the matrix is a contraction. -/
namespace Scatter083V2
open Finset Matrix
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α]

theorem twice (σ : Equiv.Perm α) (p : α → ℕ) (a : α) (ha : p (σ a) ≠ p a) :
    ∃ b : α, b ≠ a ∧ p (σ b) ≠ p b := by
  by_contra! hf
  have s := Equiv.sum_comp σ p
  have hr : ∑ b ∈ univ.erase a, p (σ b) = ∑ b ∈ univ.erase a, p b :=
    sum_congr rfl fun b hb => hf b (mem_erase.mp hb).1
  rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ p (mem_univ a), hr] at s
  exact ha (Nat.add_right_cancel s)

theorem det_mono (A : Matrix α α ℂ) (hA : ∀ i j, ‖A i j‖ ≤ 1) :
    ‖A.det‖ ≤ (Nat.factorial (Fintype.card α) : ℝ) := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm α, (1 : ℝ) := by
      apply sum_le_sum
      intro σ _
      rw [norm_units_zsmul, norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hA (σ i) i)
    _ = _ := by simp [Fintype.card_perm]

theorem det_drop (A D : Matrix α α ℂ) (p : α → ℕ)
    (hA : ∀ i j, ‖A i j‖ ≤ 1)
    (same : ∀ i j, p i = p j → A i j = D i j)
    (zero : ∀ i j, p i ≠ p j → D i j = 0)
    (q : ℝ) (hq : 0 ≤ q) (jump : ∀ i j, p i ≠ p j → ‖A i j‖ ^ 2 ≤ q) :
    ‖A.det - D.det‖ ≤ Nat.factorial (Fintype.card α) * q := by
  rw [Matrix.det_apply, Matrix.det_apply, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm α, q := by
      apply sum_le_sum
      intro σ _
      rw [← smul_sub, norm_units_zsmul]
      by_cases hσ : ∀ i, p (σ i) = p i
      · rw [prod_congr rfl (fun i _ => same (σ i) i (hσ i)), sub_self, norm_zero]
        exact hq
      obtain ⟨a, ha⟩ := not_forall.mp hσ
      obtain ⟨b, hba, hb⟩ := twice σ p a ha
      have hd : ∏ i, D (σ i) i = 0 := prod_eq_zero (mem_univ a) (zero _ _ ha)
      rw [hd, sub_zero, norm_prod]
      calc
        _ ≤ ∏ i ∈ ({b,a} : Finset α), ‖A (σ i) i‖ :=
          prod_le_prod_of_subset_of_le_one₀ (subset_univ _) (fun _ _ => norm_nonneg _)
            (fun i _ _ => hA _ i)
        _ ≤ q := by
          rw [prod_pair hba]
          nlinarith only [jump _ _ ha, jump _ _ hb,
            sq_nonneg (‖A (σ b) b‖ - ‖A (σ a) a‖)]
    _ = _ := by simp [Fintype.card_perm]

def sub (K : α → α → ℂ) (S T : Finset α) : Matrix S T ℂ := fun i j => K i.val j.val
def minor (K : α → α → ℂ) (S : Finset α) : ℂ := (sub K S S).det

omit [Fintype α] in
theorem disjoint_minor (K : α → α → ℂ) (S T : Finset α) (d : Disjoint S T)
    (hK : ∀ i j, ‖K i j‖ ≤ 1) (q : ℝ) (hq : 0 ≤ q)
    (cross : ∀ i ∈ S, ∀ j ∈ T, ‖K i j‖ ^ 2 ≤ q ∧ ‖K j i‖ ^ 2 ≤ q) :
    ‖minor K (S ∪ T) - minor K S * minor K T‖ ≤ Nat.factorial (S.card + T.card) * q := by
  let X := sub K S S
  let Y := sub K S T
  let Z := sub K T S
  let W := sub K T T
  let p : S ⊕ T → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
  let e := Equiv.Finset.union S T d
  have mat : Matrix.fromBlocks X Y Z W = Matrix.reindex e.symm e.symm
      (sub K (S ∪ T) (S ∪ T)) := by
    ext i j
    cases i <;> cases j <;> rfl
  have t := det_drop (Matrix.fromBlocks X Y Z W) (Matrix.fromBlocks X 0 0 W) p
    (by intro i j; cases i <;> cases j <;> exact hK _ _)
    (by intro i j; cases i <;> cases j <;> simp [p])
    (by intro i j; cases i <;> cases j <;> simp [p]) q hq (by
      rintro (i|i) (j|j) h
      · exact (h rfl).elim
      · exact (cross i i.2 j j.2).1
      · exact (cross j j.2 i i.2).2
      · exact (h rfl).elim)
  rw [mat, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Fintype.card_sum,
      Fintype.card_coe, Fintype.card_coe] at t
  exact t

end
end Scatter083V2

namespace Scatter083V2
open Finset
noncomputable section
variable {α : Type} [DecidableEq α]

def energy (K : α → α → ℂ) (i j : α) : ℝ :=
  ‖K i j‖ ^ 2 + (if i = j then 1 else 0)

theorem energy_nonneg (K : α → α → ℂ) (i j : α) : 0 ≤ energy K i j := by
  unfold energy
  split <;> positivity

theorem energy_symm (K : α → α → ℂ) (hs : ∀ i j, K i j = star (K j i)) (i j : α) :
    energy K i j = energy K j i := by
  unfold energy
  rw [hs i j, norm_star]
  simp only [eq_comm (a := i) (b := j)]

def charge (K : α → α → ℂ) (i j k l : α) : ℝ :=
  (energy K i k + energy K j k) + (energy K i l + energy K j l)

theorem tariff (K : α → α → ℂ) (i j k l x y : α)
    (hx : x ∈ ({i,j} : Finset α)) (hy : y ∈ ({k,l} : Finset α)) :
    energy K x y ≤ charge K i j k l := by
  simp only [mem_insert, mem_singleton] at hx hy
  unfold charge
  have a := energy_nonneg K i k
  have b := energy_nonneg K j k
  have c := energy_nonneg K i l
  have d := energy_nonneg K j l
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> linarith

theorem short_minor (K : α → α → ℂ) (hk : ∀ i j, ‖K i j‖ ≤ 1) (S : Finset α)
    (n : ℕ) (hn : S.card ≤ n) : ‖minor K S‖ ≤ (Nat.factorial n : ℝ) := by
  refine (det_mono (sub K S S) (fun _ _ => hk _ _)).trans ?_
  rw [Fintype.card_coe]
  exact_mod_cast Nat.factorial_le hn

theorem bound_minor (K : α → α → ℂ) (hs : ∀ i j, K i j = star (K j i))
    (hk : ∀ i j, ‖K i j‖ ≤ 1) (i j k l : α) :
    ‖minor K {i,j,k,l} - minor K {i,j} * minor K {k,l}‖ ≤ 28 * charge K i j k l := by
  let S : Finset α := {i,j}
  let T : Finset α := {k,l}
  have hu : ({i,j,k,l} : Finset α) = S ∪ T := by ext; simp [S, T]; tauto
  have hS : S.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have hT : T.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have hq : 0 ≤ charge K i j k l :=
    (energy_nonneg K i k).trans (tariff K i j k l i k (by simp) (by simp))
  rw [hu]
  by_cases d : Disjoint S T
  · have cross (x : α) (hx : x ∈ S) (y : α) (hy : y ∈ T) :
        ‖K x y‖ ^ 2 ≤ charge K i j k l ∧ ‖K y x‖ ^ 2 ≤ charge K i j k l := by
      have t := tariff K i j k l x y hx hy
      have f : ‖K x y‖ ^ 2 ≤ charge K i j k l := by
        refine le_trans ?_ t
        unfold energy
        split <;> linarith
      rw [hs y x, norm_star]
      exact ⟨f,f⟩
    refine (disjoint_minor K S T d hk _ hq cross).trans (mul_le_mul_of_nonneg_right ?_ hq)
    have nf := Nat.factorial_le (show S.card + T.card ≤ 4 by omega)
    exact_mod_cast nf.trans (show Nat.factorial 4 ≤ 28 by decide)
  · obtain ⟨x, hx, hy⟩ := not_disjoint_iff.mp d
    have high : 1 ≤ charge K i j k l := by
      refine le_trans ?_ (tariff K i j k l x x hx hy)
      simp [energy]
    have a : ‖minor K (S ∪ T)‖ ≤ 24 := by
      simpa [Nat.factorial] using short_minor K hk (S ∪ T) 4 ((card_union_le _ _).trans (by omega))
    have b : ‖minor K S‖ ≤ 2 := by
      simpa [Nat.factorial] using short_minor K hk S 2 hS
    have c : ‖minor K T‖ ≤ 2 := by
      simpa [Nat.factorial] using short_minor K hk T 2 hT
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have bc := mul_le_mul b c (norm_nonneg _) (by norm_num)
    linarith

variable [Fintype α]

omit [DecidableEq α] in
theorem entry (K : α → α → ℂ) (hr : ∀ i, (∑ j, ‖K i j‖ ^ 2) ≤ 1)
    (i j : α) : ‖K i j‖ ≤ 1 := by
  have t : ‖K i j‖ ^ 2 ≤ 1 :=
    (single_le_sum (f := fun x => ‖K i x‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans (hr i)
  nlinarith

theorem energy_total (K : α → α → ℂ) (hr : ∀ i, (∑ j, ‖K i j‖ ^ 2) ≤ 1)
    (i : α) : (∑ j, energy K i j) ≤ 2 := by
  simp only [energy, sum_add_distrib]
  simp only [sum_ite_eq, mem_univ, ite_true]
  linarith only [hr i]

end
end Scatter083V2

namespace Scatter083V2
open Finset
noncomputable section
variable {α : Type} [Fintype α]
def row (A : α → α → ℝ) (i : α) := ∑ j, |A i j|

theorem endpoints (A : α → α → ℝ) (ha : ∀ i j, A i j = A j i) (f : α → ℝ) :
    ∑ i, ∑ j, |A i j| * (f i + f j) = 2 * ∑ i, row A i * f i := by
  have one : ∑ i, ∑ j, |A i j| * f i = ∑ i, row A i * f i := by
    simp only [row, sum_mul]
  have two : ∑ i, ∑ j, |A i j| * f j = ∑ i, row A i * f i := by
    rw [sum_comm, ← one]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [ha i j]
  simp only [mul_add, sum_add_distrib, one, two]
  ring

variable [DecidableEq α]
def spread (K : α → α → ℂ) (R : α → ℝ) (i : α) := ∑ k, R k * energy K i k

theorem charge_estimate (K : α → α → ℂ) (hs : ∀ i j, K i j = star (K j i))
    (hr : ∀ i, (∑ j, ‖K i j‖ ^ 2) ≤ 1) (R : α → ℝ) :
    ∑ i, R i * spread K R i ≤ 2 * ∑ i, R i ^ 2 := by
  have h := fun i k => mul_le_mul_of_nonneg_right
    (show 2 * R i * R k ≤ R i ^ 2 + R k ^ 2 by nlinarith [sq_nonneg (R i - R k)])
    (energy_nonneg K i k)
  have h1 : ∑ i, ∑ k, R i ^ 2 * energy K i k ≤ 2 * ∑ i, R i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (energy_total K hr i) (sq_nonneg _)
  have h2 : ∑ i, ∑ k, R k ^ 2 * energy K i k ≤ 2 * ∑ i, R i ^ 2 := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) h1
    exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by rw [energy_symm K hs i k]
  have h3 : 2 * (∑ i, R i * spread K R i) ≤
      ∑ i, ∑ k, (R i ^ 2 + R k ^ 2) * energy K i k := by
    simp only [spread, mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
    simpa only [mul_assoc] using h i k
  simp only [add_mul, sum_add_distrib] at h3
  linarith only [h1,h2,h3]

theorem weight_charge (K : α → α → ℂ) (A : α → α → ℝ) (ha : ∀ i j, A i j = A j i) :
    (∑ i, ∑ j, ∑ k, ∑ l, |A i j| * |A k l| * charge K i j k l) =
    4 * ∑ i, row A i * spread K (row A) i := by
  have inner (i j : α) :
      (∑ k, ∑ l, |A i j| * |A k l| * charge K i j k l) =
        2 * (|A i j| * (spread K (row A) i + spread K (row A) j)) := by
    simp only [mul_assoc, ← mul_sum]
    rw [show (∑ k, ∑ l, |A k l| * charge K i j k l) =
      2 * ∑ k, row A k * (energy K i k + energy K j k) from
      endpoints A ha (fun k => energy K i k + energy K j k)]
    simp only [spread, mul_add, sum_add_distrib]
    ring
  simp only [inner, ← mul_sum]
  rw [endpoints A ha (spread K (row A))]
  ring

def cost (K : α → α → ℂ) (A : α → α → ℝ) (i j k l : α) : ℝ :=
  |A i j * A k l| * ‖minor K {i,j,k,l} - minor K {i,j} * minor K {k,l}‖

theorem total_cost (K : α → α → ℂ) (hs : ∀ i j, K i j = star (K j i))
    (hr : ∀ i, (∑ j, ‖K i j‖ ^ 2) ≤ 1) (A : α → α → ℝ) (ha : ∀ i j, A i j = A j i) :
    (∑ i, ∑ j, ∑ k, ∑ l, cost K A i j k l) ≤ 224 * ∑ i, row A i ^ 2 := by
  calc
    _ ≤ ∑ i, ∑ j, ∑ k, ∑ l, 28 * (|A i j| * |A k l| * charge K i j k l) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ =>
        sum_le_sum fun l _ => ?_
      unfold cost
      refine (mul_le_mul_of_nonneg_left (bound_minor K hs (entry K hr) i j k l)
          (abs_nonneg _)).trans (le_of_eq ?_)
      rw [abs_mul]
      ring
    _ ≤ _ := by
      simp only [← mul_sum, weight_charge K A ha]
      linarith only [charge_estimate K hs hr (row A)]
end
end Scatter083V2

namespace Scatter083V2
open Finset
noncomputable section

theorem root_step (x : ℝ) (hx : 1 ≤ x) :
    1 / (x * Real.sqrt x) ≤ 6 * (1 / Real.sqrt x - 1 / Real.sqrt (x+1)) := by
  have xp : 0 < x := by linarith
  have hp : 0 < Real.sqrt x := by positivity
  have hq : 0 < Real.sqrt (x+1) := by positivity
  have a := Real.sq_sqrt xp.le
  have b := Real.sq_sqrt (show 0 ≤ x+1 by positivity)
  have gap : (Real.sqrt (x+1) - Real.sqrt x) * (Real.sqrt (x+1) + Real.sqrt x) = 1 := by
    nlinarith only [a,b]
  have prod : Real.sqrt (x+1) * (Real.sqrt (x+1) + Real.sqrt x) ≤ 6*x := by
    nlinarith only [a,b,hx,sq_nonneg (Real.sqrt (x+1) - Real.sqrt x)]
  have key : Real.sqrt (x+1) ≤ 6*x*(Real.sqrt (x+1) - Real.sqrt x) := by
    apply (mul_le_mul_iff_left₀ (show 0 < Real.sqrt (x+1) + Real.sqrt x by positivity)).mp
    rw [mul_assoc (6*x), gap, mul_one]
    exact prod
  field_simp
  linarith only [key]

theorem series (M : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    ∑ j : Fin M, 1 / ((x + (j.val : ℝ)) * Real.sqrt (x + j.val)) ≤
      6 / Real.sqrt x := by
  let g (n : ℕ) := 1 / Real.sqrt (x + n)
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => 1 / ((x + n) * Real.sqrt (x+n)))]
  calc
    _ ≤ ∑ j ∈ range M, 6 * (g j - g (j+1)) := by
      refine sum_le_sum fun j _ => ?_
      simpa only [g, Nat.cast_add, Nat.cast_one, ← add_assoc] using
        root_step (x + j) (by linarith [Nat.cast_nonneg (α := ℝ) j])
    _ ≤ _ := by
      rw [← mul_sum, sum_range_sub']
      have h : 0 ≤ g M := by unfold g; positivity
      have e : g 0 = 1 / Real.sqrt x := by simp [g]
      rw [e]
      simp only [div_eq_mul_inv]
      linarith only [h]

theorem transfer (x L z B : ℝ) (hx : 0 < x) (hL : 0 < L)
    (hz : x / L ≤ z) (hb : 0 ≤ B) :
    B * z ^ (-3/2 : ℝ) ≤ B*L*Real.sqrt L * (1 / (x * Real.sqrt x)) := by
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (div_pos hx hL) hz
    (show (-3/2:ℝ) ≤ 0 by norm_num)) hb).trans (le_of_eq ?_)
  rw [show (-3/2:ℝ) = -(1+1/2:ℝ) by norm_num, Real.rpow_neg (div_pos hx hL).le,
    Real.div_rpow hx.le hL.le, Real.rpow_add hx, Real.rpow_add hL, Real.rpow_one,
    Real.rpow_one, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, inv_div]
  ring

theorem row_bound (M : ℕ) (L B : ℝ) (hL : 0 < L) (hb : 0 ≤ B)
    (A : Fin M → Fin M → ℝ) (y : Fin M → ℝ)
    (hy : ∀ i j, ((i.val : ℝ)+1+j.val)/L ≤ y i + y j)
    (ha : ∀ i j, |A i j| ≤ B * (y i + y j) ^ (-3/2 : ℝ)) (i : Fin M) :
    row A i ≤ 6*B*L*Real.sqrt L / Real.sqrt (i.val+1) := by
  let x : ℝ := i.val+1
  have hx : 1 ≤ x := by simp [x]
  calc
    _ ≤ ∑ j : Fin M, B*L*Real.sqrt L * (1 / ((x+j.val) * Real.sqrt (x+j.val))) := by
      exact sum_le_sum fun j _ => (ha i j).trans
        (transfer _ _ _ B (by unfold x; positivity) hL (hy i j) hb)
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (series M x hx) (by positivity :
        0 ≤ B*L*Real.sqrt L)).trans (le_of_eq ?_)
      unfold x
      ring

theorem diag_bound (M : ℕ) (L B : ℝ) (hL : 0 < L) (hb : 0 ≤ B)
    (A : Fin M → Fin M → ℝ) (y : Fin M → ℝ)
    (hy : ∀ i j, ((i.val : ℝ)+1+j.val)/L ≤ y i + y j)
    (ha : ∀ i j, |A i j| ≤ B * (y i + y j) ^ (-3/2 : ℝ)) :
    (∑ i : Fin M, |A i i|) ≤ 6*B*L*Real.sqrt L := by
  calc
    _ ≤ ∑ i : Fin M, B*L*Real.sqrt L * (1 / ((1+(i.val : ℝ)) * Real.sqrt (1+i.val))) := by
      refine sum_le_sum fun i _ => (ha i i).trans (transfer _ _ _ B (by positivity) hL ?_ hb)
      refine le_trans (div_le_div_of_nonneg_right ?_ hL.le) (hy i i)
      linarith [Nat.cast_nonneg (α := ℝ) i.val]
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (series M 1 le_rfl) (by positivity :
        0 ≤ B*L*Real.sqrt L)).trans (le_of_eq ?_)
      rw [Real.sqrt_one, div_one]
      ring
end
end Scatter083V2

namespace Scatter083V2

theorem grid_size (X : ℝ) (hX : 8 ≤ X) :
    1 ≤ Real.log X ∧
    let first := ⌈10*Real.log X/(2*Real.pi)-1/8⌉₊
    let last := ⌊Real.sqrt X/(2*Real.pi)-1/8⌋₊
    let M := last+1-first
    ((M:ℝ) ≤ X ∧ ∀ i j : Fin M,
      (((i.val:ℝ)+1)+(j.val:ℝ)) / Real.log X ≤
        2*Real.pi*(((first+i.val:ℕ):ℝ)+1/8)/Real.log X +
        2*Real.pi*(((first+j.val:ℕ):ℝ)+1/8)/Real.log X) := by
  have hlog : 1 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans (by linarith : (3:ℝ) ≤ X))
    rwa [Real.log_exp] at h
  refine ⟨hlog, ?_⟩
  let first := ⌈10*Real.log X/(2*Real.pi)-1/8⌉₊
  let last := ⌊Real.sqrt X/(2*Real.pi)-1/8⌋₊
  let M := last+1-first
  change ((M:ℝ) ≤ X ∧ ∀ i j : Fin M, _)
  have hpi : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hlog0 : 0 ≤ Real.log X := by linarith
  constructor
  · have hx0 : 0 ≤ X := by linarith
    have hs : Real.sqrt X ≤ X / 2 := by
      apply (Real.sqrt_le_left (by positivity : 0 ≤ X/2)).mpr
      nlinarith [mul_nonneg hx0 (show 0 ≤ X-4 by linarith)]
    have hlast : (last : ℝ) ≤ Real.sqrt X := by
      by_cases ha : 0 ≤ Real.sqrt X/(2*Real.pi)-1/8
      · have ha' : Real.sqrt X/(2*Real.pi) ≤ Real.sqrt X := by
          apply div_le_self (Real.sqrt_nonneg _) (by linarith)
        exact (Nat.floor_le ha).trans (by linarith)
      · have h0 : last = 0 := Nat.floor_of_nonpos (le_of_not_ge ha)
        rw [h0, Nat.cast_zero]
        exact Real.sqrt_nonneg _
    have hM : (M:ℝ) ≤ (last:ℝ)+1 := by exact_mod_cast Nat.sub_le (last+1) first
    linarith
  · intro i j
    push_cast
    have hi : (0:ℝ) ≤ (i.val:ℝ) := by positivity
    have hj : (0:ℝ) ≤ (j.val:ℝ) := by positivity
    have hf : (0:ℝ) ≤ (first:ℝ) := by positivity
    have h₁ : 0 ≤ (first:ℝ) + (i.val:ℝ) + 1/8 := by positivity
    have h₂ : 0 ≤ (first:ℝ) + (j.val:ℝ) + 1/8 := by positivity
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hlog0
    calc
      _ ≤ 4*((first:ℝ) + (i.val:ℝ) + 1/8) + 4*((first:ℝ) + (j.val:ℝ) + 1/8) := by linarith
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hpi h₁) (mul_le_mul_of_nonneg_right hpi h₂)

end Scatter083V2

namespace Scatter083V2
open Finset
noncomputable section

theorem harmonic_grid (M : ℕ) (X : ℝ) (hm : (M:ℝ) ≤ X) (hL : 1 ≤ Real.log X) :
    (∑ i : Fin M, ((i.val:ℝ)+1)⁻¹) ≤ 2 * Real.log X := by
  by_cases zero : M = 0
  · subst M
    rw [Fintype.sum_empty]
    linarith
  have hm' : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zero
  have h := harmonic_le_one_add_log M
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => ((n:ℝ)+1)⁻¹)]
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  push_cast at h
  linarith only [h,Real.log_le_log hm' hm,hL]

theorem W_bound (M : ℕ) (X B : ℝ) (hm : (M:ℝ) ≤ X) (hL : 1 ≤ Real.log X)
    (hb : 0 ≤ B) (A : Fin M → Fin M → ℝ) (y : Fin M → ℝ)
    (hy : ∀ i j, ((i.val : ℝ)+1+j.val)/Real.log X ≤ y i + y j)
    (ha : ∀ i j, |A i j| ≤ B * (y i + y j) ^ (-3/2 : ℝ)) :
    (∑ i, row A i ^ 2) + (∑ i, |A i i|) ^ 2 ≤ 108 * B ^ 2 * Real.log X ^ 4 := by
  let L := Real.log X
  have hp : 0 < L := by unfold L; linarith
  have hrows : (∑ i, row A i ^ 2) ≤ 72 * B ^ 2 * L ^ 4 := by
    calc
      _ ≤ ∑ i : Fin M, 36 * B ^ 2 * L ^ 3 * ((i.val:ℝ)+1)⁻¹ := by
        apply sum_le_sum
        intro i _
        have hrow := row_bound M L B hp hb A y hy ha i
        have hr : 0 ≤ row A i := sum_nonneg fun _ _ => abs_nonneg _
        refine (pow_le_pow_left₀ hr hrow 2).trans (le_of_eq ?_)
        rw [div_pow, mul_pow, Real.sq_sqrt hp.le, Real.sq_sqrt (by positivity)]
        ring
      _ ≤ _ := by
        rw [← mul_sum]
        refine (mul_le_mul_of_nonneg_left (harmonic_grid M X hm hL) (by positivity :
          0 ≤ 36 * B ^ 2 * L ^ 3)).trans (le_of_eq ?_)
        unfold L
        ring
  have hdiag : (∑ i, |A i i|) ^ 2 ≤ 36 * B ^ 2 * L ^ 4 := by
    have hd := diag_bound M L B hp hb A y hy ha
    refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hd 2).trans ?_
    rw [mul_pow, Real.sq_sqrt hp.le]
    have h34 := pow_le_pow_right₀ hL (show 3 ≤ 4 by decide)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h34
      (show 0 ≤ 36 * B ^ 2 by positivity))
    unfold L
    ring
  exact (add_le_add hrows hdiag).trans (le_of_eq (by unfold L; ring))

end
end Scatter083V2

open Scatter083V2 Finset in
theorem Conjectures.TriangleLogSaving.K083V2 : (∀ B ε : ℝ, 0 ≤ B → 0 < ε → ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
let X := (N:ℝ)/2
let L := Real.log X
let first := ⌈10*L/(2*Real.pi)-1/8⌉₊
let last := ⌊Real.sqrt X/(2*Real.pi)-1/8⌋₊
let M := last+1-first
let γ : Fin M → ℝ := fun i => 2*Real.pi*(((first+i.val:ℕ):ℝ)+1/8)/L
∀ (A : Fin M → Fin M → ℝ) (K : Fin M → Fin M → ℂ),
 (∀ i j, A i j = A j i ∧ |A i j| ≤ B*(γ i+γ j)^(-3/2:ℝ)) →
 (∀ i j, K i j = star (K j i)) →
 (∀ i, (∑ j, ‖K i j‖^2) ≤ 1) →
 let minor : Finset (Fin M) → ℂ := fun S =>
   Matrix.det (fun i j : ↥S => K i.val j.val)
 let term : Fin M → Fin M → Fin M → Fin M → ℂ := fun i j k l =>
   ((A i j * A k l:ℝ):ℂ)*(minor {i,j,k,l}-minor {i,j}*minor {k,l})
 ‖∑ i, ∑ j, ∑ k, ∑ l, if ({i,j,k,l} : Finset (Fin M)).card = 4 then term i j k l else 0‖
   ≤ ε*L^6) := by
  intro B ε hb he
  let U := 224 * 108 * B ^ 2 / ε
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * Real.exp U)
  refine ⟨max 16 m, le_max_left _ _, ?_⟩
  intro N hn X L first last M γ A K hA hs hr minor term
  have hN : (16:ℝ) ≤ N := by exact_mod_cast (le_max_left 16 m).trans hn
  have hmN : (m:ℝ) ≤ N := by exact_mod_cast (le_max_right 16 m).trans hn
  have hX : 8 ≤ X := by unfold X; linarith
  have hU : U ≤ L := by
    have h : Real.exp U ≤ X := by unfold X; linarith only [hm, hmN]
    have hh := Real.log_le_log (Real.exp_pos U) h
    rwa [Real.log_exp] at hh
  have gr := grid_size X hX
  have bound := W_bound M X B gr.2.1 gr.1 hb A γ gr.2.2 (fun i j => (hA i j).2)
  have hc := total_cost K hs hr A (fun i j => (hA i j).1)
  have budget : (∑ i, row A i ^ 2) ≤ 108 * B ^ 2 * L ^ 4 :=
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) bound
  refine le_trans ?_ (le_trans hc ?_)
  · refine (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun j _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun k _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_))))
    split
    · unfold term
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact le_rfl
    · rw [norm_zero]
      exact mul_nonneg (abs_nonneg _) (norm_nonneg _)
  · have hL : 1 ≤ L := gr.1
    have step : U ≤ L ^ 2 := hU.trans (by nlinarith only [hL])
    have main := (div_le_iff₀ he).mp step
    calc
      _ ≤ 224 * (108 * B ^ 2 * L ^ 4) := mul_le_mul_of_nonneg_left budget (by norm_num)
      _ = 224 * 108 * B ^ 2 * L ^ 4 := by ring
      _ ≤ L ^ 2 * ε * L ^ 4 := mul_le_mul_of_nonneg_right main (by positivity)
      _ = _ := by ring

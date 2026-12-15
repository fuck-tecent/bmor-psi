import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C046PrimeTwist

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Bipartition.Coefficients
/-! # Coefficients of a central bracket

All sums are truncated at their indicated degrees. Doubling the degree
retains every coefficient of a bracket of two horizontal coordinates.
-/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Lift.Poly
open PrimeTwist.Spectrum

variable {ι : Type*} [Fintype ι]

def pad {R : Type*} [Zero R] (d : ℕ) (a : ℕ → R) (n : ℕ) : R :=
  if n ≤ d then a n else 0

def collect {R : Type*} [AddCommMonoid R] (d : ℕ) (w : ℕ → ℕ → R) (n : ℕ) :=
  ∑ i ∈ range (d+1), ∑ j ∈ range (d+1), if i+j = n then w i j else 0

theorem eval_pad (d : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    coeffEval (2*d) (pad d a) t = coeffEval d a t := by
  have hs : range (d+1) ⊆ range (2*d+1) := range_mono (by omega)
  unfold coeffEval
  rw [← sum_subset hs (f := fun n => pad d a n * t^n) (by
    intro n _ hn
    simp only [mem_range] at hn
    simp [pad,show ¬ n ≤ d by omega])]
  apply sum_congr rfl
  intro n hn
  simp [pad,Nat.le_of_lt_succ (mem_range.mp hn)]

theorem eval_collect (d : ℕ) (w : ℕ → ℕ → ℝ) (t : ℝ) :
    coeffEval (2*d) (collect d w) t =
      ∑ i ∈ range (d+1), ∑ j ∈ range (d+1), w i j * t^(i+j) := by
  simp only [coeffEval,collect,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have h : i+j ∈ range (2*d+1) := by
    rw [mem_range] at hi hj ⊢
    omega
  simp [ite_mul,h]

theorem eval_form (B : Bracket ι) (d : ℕ) (x y : ℕ → ι → ℝ) (t : ℝ) :
    coeffEval (2*d) (collect d (fun i j => B.apply (x i) (y j))) t =
    B.apply (vectorEval d x t) (vectorEval d y t) := by
  rw [eval_collect,B.flip (vectorEval d x t),B.eval_vector,← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [B.flip (vectorEval d y t),B.eval_vector,neg_mul,neg_neg,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [pow_add]
  ring

theorem eval_sub (d : ℕ) (f g : ℕ → ℝ) (t : ℝ) :
    coeffEval d (fun n => f n - g n) t = coeffEval d f t - coeffEval d g t := by
  simp only [coeffEval,sub_mul,sum_sub_distrib]

theorem eval_scale (d : ℕ) (b : ℝ) (f : ℕ → ℝ) (t : ℝ) :
    coeffEval d (fun n => b * f n) t = b * coeffEval d f t := by
  simp only [coeffEval,mul_sum,mul_assoc]

end Chowla.Lift.Poly
end
end

-- Chowla.Bipartition.Normal
/-! # Removing the integral horizontal transfer

The normalized polynomial is the homogeneous dilation by b followed by
right multiplication by the inverse of the horizontal polynomial R.
-/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Lift.Poly
open PrimeTwist.Spectrum

variable {ι : Type*}

def normalVector (d b : ℕ) (v : ℕ → ι → ℝ) (R : ℕ → ι → ℤ) :
    ℕ → ι → ℝ :=
  fun n i => pad d (fun j => (b:ℝ) * v j i - R j i) n

def normalCenter [Fintype ι] (B : Bracket ι) (d b : ℕ)
    (v : ℕ → ι → ℝ) (z : ℕ → ℝ) (R : ℕ → ι → ℤ) : ℕ → ℝ :=
  fun n => pad d (fun j => (b:ℝ)^2 * z j) n -
    collect d (fun j l => B.apply ((b:ℝ) • v j) (fun i => (R l i : ℝ))) n

theorem normalVector_eval (d b : ℕ) (v : ℕ → ι → ℝ) (R : ℕ → ι → ℤ) (t : ℝ) :
    vectorEval (2*d) (normalVector d b v R) t =
      (b:ℝ) • vectorEval d v t - rightVector d 1 R t := by
  funext i
  simp only [normalVector,vectorEval,rightVector,rightEval,Nat.cast_one,div_one,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [eval_pad,eval_sub,eval_scale]

theorem right_unit_eval (d : ℕ) (R : ℕ → ι → ℤ) (t : ℝ) :
    vectorEval d (fun l i => (R l i : ℝ)) t = rightVector d 1 R t := by
  funext i
  simp only [vectorEval,rightVector,rightEval,Nat.cast_one,div_one]

theorem normalCenter_eval [Fintype ι] (B : Bracket ι) (d b : ℕ)
    (v : ℕ → ι → ℝ) (z : ℕ → ℝ) (R : ℕ → ι → ℤ) (t : ℝ) :
    coeffEval (2*d) (normalCenter B d b v z R) t =
      (b:ℝ)^2 * coeffEval d z t - B.apply ((b:ℝ) • vectorEval d v t)
        (rightVector d 1 R t) := by
  unfold normalCenter
  rw [eval_sub,eval_pad,eval_scale,
    eval_form B d (fun j => (b:ℝ) • v j) (fun l i => (R l i : ℝ))]
  have hx : vectorEval d (fun j => (b:ℝ) • v j) t = (b:ℝ) • vectorEval d v t := by
    funext i
    simp only [vectorEval,Pi.smul_apply,smul_eq_mul]
    rw [eval_scale]
  rw [hx,right_unit_eval]

end Chowla.Lift.Poly
end
end

-- Chowla.Bipartition.Integer
/-! # The integral right factor after normalization -/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Lift.Poly
open PrimeTwist.Spectrum

variable {ι : Type*} {b₀ b : ℕ}

def stretch (p : ℕ) (R : ℕ → ι → ℤ) : ℕ → ι → ℤ :=
  fun j i => (p:ℤ)^j * R j i

theorem stretch_eval (d p : ℕ) (R : ℕ → ι → ℤ) (t : ℝ) :
    rightVector d 1 (stretch p R) t = rightVector d 1 R (p*t) := by
  funext i
  simp only [rightVector,rightEval,coeffEval,stretch,Nat.cast_one,div_one,Int.cast_mul,
    Int.cast_pow,Int.cast_natCast,mul_pow]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem denominator_clear (hb₀ : 0 < b₀) (hd : b₀ ∣ b) :
    ((b / b₀:ℕ):ℝ) = b / (b₀:ℝ) := by
  rw [eq_div_iff (by positivity)]
  exact_mod_cast Nat.div_mul_cancel hd

theorem coefficient_clear (hb₀ : 0 < b₀) (hd : b₀ ∣ b)
    (d : ℕ) (D : ℕ → ℤ) (t : ℝ) :
    rightEval d (fun n => ((b / b₀:ℕ):ℤ)*D n) t =
      (b:ℝ)*(rightEval d D t / b₀) := by
  simp only [rightEval,Int.cast_mul,Int.cast_natCast,denominator_clear hb₀ hd]
  rw [eval_scale]
  ring

def clearHorizontal (b b₀ : ℕ) (c : ℕ → ι → ℤ) : ℕ → ι → ℤ :=
  fun n i => ((b / b₀:ℕ):ℤ) * c n i

theorem horizontal_clear (hb₀ : 0 < b₀) (hd : b₀ ∣ b)
    (d : ℕ) (c : ℕ → ι → ℤ) (t : ℝ) :
    rightVector d 1 (clearHorizontal b b₀ c) t = (b:ℝ) • rightVector d b₀ c t := by
  funext i
  simp only [rightVector,clearHorizontal,Nat.cast_one,div_one,Pi.smul_apply,smul_eq_mul]
  exact coefficient_clear hb₀ hd d (fun j => c j i) t

theorem right_pad (d : ℕ) (a : ℕ → ℤ) (t : ℝ) :
    rightEval (2*d) (pad d a) t = rightEval d a t := by
  have he : (fun n => ((pad d a n:ℤ):ℝ)) = pad d (fun n => (a n:ℝ)) := by
    ext n
    simp [pad]
  rw [rightEval,he,eval_pad]
  rfl

theorem right_sub (d : ℕ) (f g : ℕ → ℤ) (t : ℝ) :
    rightEval d (fun n => f n - g n) t = rightEval d f t - rightEval d g t := by
  simp only [rightEval,Int.cast_sub,eval_sub]

theorem right_add (d : ℕ) (f g : ℕ → ℤ) (t : ℝ) :
    rightEval d (fun n => f n + g n) t = rightEval d f t + rightEval d g t := by
  simp only [rightEval,coeffEval,Int.cast_add,add_mul,sum_add_distrib]

variable [Fintype ι]

def intForm (B : Bracket ι) (d : ℕ) (x y : ℕ → ι → ℤ) : ℕ → ℤ :=
  collect d fun a b => ∑ j, (∑ i, B.M i j * x a i) * y b j

theorem intForm_eval (B : Bracket ι) (d : ℕ) (x y : ℕ → ι → ℤ) (t : ℝ) :
    rightEval (2*d) (intForm B d x y) t =
      B.apply (rightVector d 1 x t) (rightVector d 1 y t) := by
  let u (a : ℕ) (i : ι) := (x a i:ℝ)
  let v (a : ℕ) (i : ι) := (y a i:ℝ)
  have he : (fun n => (intForm B d x y n:ℝ)) =
      collect d (fun a b => B.apply (u a) (v b)) := by
    ext n
    simp [intForm,collect,Bracket.apply,u,v]
  rw [rightEval,he,eval_form]
  unfold u v
  rw [right_unit_eval,right_unit_eval]

def clearedCenter (B : Bracket ι) (d b b₀ p q : ℕ)
    (c : ℕ → ι → ℤ) (D : ℕ → ℤ) (Rx Ry : ℕ → ι → ℤ) : ℕ → ℤ :=
  let a := clearHorizontal b b₀ c
  let x := stretch q Rx
  let y := stretch p Ry
  fun n => pad d (fun j => ((b^2 / b₀:ℕ):ℤ)*D j) n +
    intForm B d y a n - intForm B d y x n - intForm B d a x n

theorem clearedCenter_eval (hb₀ : 0 < b₀) (hd : b₀ ∣ b)
    (B : Bracket ι) (d p q : ℕ) (c : ℕ → ι → ℤ) (D : ℕ → ℤ)
    (Rx Ry : ℕ → ι → ℤ) (t : ℝ) :
    rightEval (2*d) (clearedCenter B d b b₀ p q c D Rx Ry) t =
      (b:ℝ)^2 * (rightEval d D t / b₀) +
      B.apply (rightVector d 1 Ry (p*t)) ((b:ℝ) • rightVector d b₀ c t) -
      B.apply (rightVector d 1 Ry (p*t)) (rightVector d 1 Rx (q*t)) -
      B.apply ((b:ℝ) • rightVector d b₀ c t) (rightVector d 1 Rx (q*t)) := by
  have h₂ : b₀ ∣ b^2 := dvd_pow hd (by decide)
  unfold clearedCenter
  simp only [right_sub,right_add,right_pad,intForm_eval,stretch_eval,horizontal_clear hb₀ hd,
    coefficient_clear hb₀ h₂,Nat.cast_pow]

end Chowla.Lift.Poly
end
end

-- Chowla.Bipartition.Identity
/-! # Group calculation for the horizontal normalization -/

noncomputable section
noncomputable section

namespace Chowla.Lift.Poly
open PrimeTwist.Spectrum

variable {ι : Type*} [Fintype ι]

theorem sub_left (B : Bracket ι) (a b c : ι → ℝ) :
    B.apply (a-b) c = B.apply a c - B.apply b c := by
  simp only [Bracket.apply,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,sub_mul]

theorem sub_right (B : Bracket ι) (a b c : ι → ℝ) :
    B.apply a (b-c) = B.apply a b - B.apply a c := by
  simp only [Bracket.apply,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

/-- The right factor changes by Rx and Ry. The left factor only
undergoes the homogeneous dilation (u,g) ↦ (au,a²g). -/
theorem normalized_central (B : Bracket ι) (a : ℝ)
    {x y u c Rx Ry : ι → ℝ} {z w D g : ℝ}
    (h : x = u+y+c)
    (hz : z-w = D + g + B.apply u y + B.apply (u+y) c) :
    (a^2*z - B.apply (a • x) Rx) - (a^2*w - B.apply (a • y) Ry) =
      (a^2*D + B.apply Ry (a • c) - B.apply Ry Rx - B.apply (a • c) Rx) +
      a^2*g + B.apply (a • u) (a • y - Ry) +
      B.apply (a • u + (a • y - Ry)) (a • c + Ry - Rx) := by
  rw [h]
  simp only [sub_right,sub_left,Bracket.add_right,Bracket.add_left,Bracket.smul_left,
    Bracket.smul_right,Bracket.self] at hz ⊢
  linear_combination a^2 * hz

open Polynomial

variable {B : Bracket ι} {d b₀ b p q : ℕ} {vx vy : ℕ → ι → ℝ} {zx zy : ℕ → ℝ}
    {c : ℕ → ι → ℤ} {D : ℕ → ℤ} {K m r : ℝ}

theorem RawEdge.normalize (e : RawEdge B d b₀ vx vy zx zy p q c D K m r)
    (hb₀ : 0 < b₀) (hb : 0 < b) (hd : b₀ ∣ b) (_hK : 0 ≤ K)
    (Rx Ry : ℕ → ι → ℤ) (C : ι → ℤ)
    (hc : ∀ t : ℝ, (b:ℝ) • rightVector d b₀ c t + rightVector d 1 Ry (p*t) -
      rightVector d 1 Rx (q*t) = fun i => (C i:ℝ)) :
    ∃ D', Nonempty (PolynomialEdge B (2*d)
      (normalVector d b vx Rx) (normalVector d b vy Ry)
      (normalCenter B d b vx zx Rx) (normalCenter B d b vy zy Ry)
      p q C D' ((b:ℝ)^2*K) m r) := by
  refine ⟨clearedCenter B d b b₀ p q c D Rx Ry,
    ⟨fun i => Polynomial.C (b:ℝ) * e.e i, Polynomial.C ((b:ℝ)^2) * e.g,
      ?_,?_,?_,?_,?_,?_⟩⟩
  · intro i
    exact (natDegree_C_mul_le _ _).trans ((e.edeg i).trans (by omega))
  · exact (natDegree_C_mul_le _ _).trans (e.gdeg.trans (by omega))
  · intro t ht i
    rw [eval_mul,eval_C,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (le_self_pow₀ (by exact_mod_cast hb : (1:ℝ) ≤ b)
      (by decide : 2 ≠ 0)) (e.esmall t ht i) (abs_nonneg _) (sq_nonneg _)
  · intro t ht
    rw [eval_mul,eval_C,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (e.gsmall t ht) (sq_nonneg _)
  · intro t
    rw [normalVector_eval,normalVector_eval,e.horizontal,← hc]
    simp only [eval_mul,eval_C,smul_add]
    have hs : (fun i => (b:ℝ) * (e.e i).eval t) =
        (b:ℝ) • (fun i => (e.e i).eval t) := rfl
    rw [hs]
    abel
  · intro t
    rw [normalCenter_eval,normalCenter_eval,normalVector_eval,← hc,
      clearedCenter_eval hb₀ hd]
    simp only [eval_mul,eval_C]
    exact normalized_central B (b:ℝ) (e.horizontal t) (e.central t)

end Chowla.Lift.Poly
end
end

-- Chowla.Bipartition.Cut
/-! # A bipartition keeping directed comparisons -/

noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Bipartition
open Lift

variable {α : Type*} {E : Edges α} {x y : α} {p q : ℕ}

def forward (σ : α → Bool) (E : Edges α) : Edges α :=
  fun x y => if σ x = false ∧ σ y = true then E x y else ∅

theorem mem_forward {σ : α → Bool} :
    (p,q) ∈ forward σ E x y ↔ σ x = false ∧ σ y = true ∧ (p,q) ∈ E x y := by
  unfold forward
  split <;> simp_all

private def toggle (x : α) : Equiv.Perm (α → Bool) where
  toFun f i := if i = x then !(f i) else f i
  invFun f i := if i = x then !(f i) else f i
  left_inv f := by funext i; by_cases h : i=x <;> simp [h]
  right_inv f := by funext i; by_cases h : i=x <;> simp [h]

private theorem toggle_eval (x i : α) (f : α → Bool) :
    toggle x f i = if i = x then !(f i) else f i := rfl

variable [Fintype α]

private theorem average_pair (E : Edges α) (x y : α)
    (hoff : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → x ≠ y) :
    (∑ _σ : α → Bool, ((E x y).card : ℝ)) =
      4 * ∑ σ : α → Bool, ((forward σ E x y).card : ℝ) := by
  by_cases he : x=y
  · have h₀ : E x y = ∅ := eq_empty_iff_forall_notMem.mpr fun ⟨p,q⟩ hp => hoff hp he
    simp [forward,h₀]
  let f (σ : α → Bool) : ℝ := (forward σ E x y).card
  have ht (σ : α → Bool) :
      ((E x y).card:ℝ) =
        f σ + f (toggle x σ) + f (toggle y σ) + f (toggle x (toggle y σ)) := by
    cases hx : σ x <;> cases hy : σ y <;>
      simp [f,forward,toggle_eval,hx,hy,he,Ne.symm he]
  have h₁ := Equiv.sum_comp (toggle x) f
  have h₂ := Equiv.sum_comp (toggle y) f
  have h₃ := Equiv.sum_comp (toggle y) (fun σ => f (toggle x σ))
  change (∑ σ, f (toggle x (toggle y σ))) = ∑ σ, f (toggle x σ) at h₃
  rw [sum_congr rfl (fun σ _ => ht σ),sum_add_distrib,sum_add_distrib,sum_add_distrib]
  change (∑ σ, f σ) + _ + _ + _ = 4 * ∑ σ, f σ
  linarith

theorem exists_forward (E : Edges α) (hoff : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → x ≠ y) :
    ∃ σ : α → Bool, countEdges E univ univ ≤ 4 * countEdges (forward σ E) univ univ := by
  have havg : (∑ _σ : α → Bool, countEdges E univ univ) =
      ∑ σ : α → Bool, 4 * countEdges (forward σ E) univ univ := by
    simp only [countEdges,Nat.cast_sum,mul_sum]
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_sum]
    exact average_pair E x y hoff
  obtain ⟨σ,_,hσ⟩ := exists_le_of_sum_le univ_nonempty havg.le
  exact ⟨σ,hσ⟩

/-- Reverse the comparison and swap the labels on the return edge. -/
def mirror (D : Edges α) : Edges α :=
  fun x y => D x y ∪ (D y x).image Prod.swap

omit [Fintype α] in
theorem mem_mirror : (p,q) ∈ mirror E x y ↔ (p,q) ∈ E x y ∨ (q,p) ∈ E y x := by
  rw [mirror,mem_union]
  constructor
  · rintro (h|h)
    · exact Or.inl h
    obtain ⟨⟨u,v⟩,hu,e⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (v,u) = (p,q) from e)
    exact Or.inr hu
  rintro (h|h)
  · exact Or.inl h
  exact Or.inr (mem_image_of_mem Prod.swap h)

omit [Fintype α] in
theorem mirror_balanced (E : Edges α) : Balanced (mirror E) := by
  intro i j a b h
  exact mem_mirror.mpr (mem_mirror.mp h).symm

omit [Fintype α] in
theorem mirror_le {D : Edges α} (h : D ≤ E) (hb : Balanced E) : mirror D ≤ E := by
  rintro i j ⟨p,q⟩ h'
  rcases mem_mirror.mp h' with he|he
  · exact h _ _ he
  · exact hb (h _ _ he)

theorem doubled (E : Edges α) (σ : α → Bool) :
    countEdges (mirror (forward σ E)) univ univ = 2 * countEdges (forward σ E) univ univ := by
  have h (x y : α) : (mirror (forward σ E) x y).card =
      (forward σ E x y).card + (forward σ E y x).card := by
    have hd : Disjoint (forward σ E x y) ((forward σ E y x).image Prod.swap) := by
      refine disjoint_left.mpr ?_
      rintro ⟨p,q⟩ hf hb
      obtain ⟨⟨u,v⟩,hg,_⟩ := mem_image.mp hb
      have ht := mem_forward.mp hf
      have ht' := mem_forward.mp hg
      simp [ht.1] at ht'
    rw [mirror,card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective]
  simp only [countEdges,h,sum_add_distrib,Nat.cast_add,two_mul]
  rw [sum_comm (f := fun x y => (forward σ E y x).card)]

/-- There is a balanced subgraph made entirely of the retained directed
edges and their inverses. Its total count is at least half the directed
count before cutting. -/
theorem symmetrize {D : Edges α} (hb : Balanced E) (hs : D ≤ E)
    (hoff : ∀ ⦃x y p q⦄, (p,q) ∈ D x y → x ≠ y) :
    ∃ σ : α → Bool, ∃ E' : Edges α, E' ≤ E ∧ Balanced E' ∧
      countEdges D univ univ ≤ 2 * countEdges E' univ univ ∧
      ∀ ⦃x y p q⦄, (p,q) ∈ E' x y →
        (σ x = false ∧ σ y = true ∧ (p,q) ∈ D x y) ∨
        (σ y = false ∧ σ x = true ∧ (q,p) ∈ D y x) := by
  obtain ⟨σ,hσ⟩ := exists_forward D hoff
  have hf : forward σ D ≤ D := by
    rintro x y ⟨p,q⟩ hxy
    exact (mem_forward.mp hxy).2.2
  refine ⟨σ,_,mirror_le (hf.trans hs) hb,mirror_balanced _,?_,?_⟩
  · rw [doubled]
    linarith
  · intro x y p q h
    exact (mem_mirror.mp h).imp mem_forward.mp mem_forward.mp

end Chowla.Bipartition
end
end

-- Chowla.Bipartition.Selection
/-! # Selecting a common rational comparison -/

noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Bipartition
open Lift

variable {α γ : Type*} [Fintype α] {E : Edges α} {C : Finset γ}

/-- An edge can have more than one admissible label. Overlap only
improves the sum of the counts. -/
theorem pigeonhole (E : Edges α) (h : 0 < countEdges E univ univ)
    (R : γ → α → α → ℕ → ℕ → Prop)
    (hr : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → ∃ c ∈ C, R c x y p q) :
    ∃ c ∈ C, ∃ D : Edges α, D ≤ E ∧
      countEdges E univ univ ≤ C.card * countEdges D univ univ ∧
      ∀ ⦃x y p q⦄, (p,q) ∈ D x y → R c x y p q := by
  let G : γ → Edges α :=
    fun c x y => (E x y).filter (fun z => R c x y z.1 z.2)
  have hrow (x y : α) : ((E x y).card:ℝ) ≤ ∑ c ∈ C, ((G c x y).card:ℝ) := by
    have hsub : E x y ⊆ C.biUnion (fun c => G c x y) := by
      rintro ⟨p,q⟩ he
      obtain ⟨c,hc,hp⟩ := hr he
      exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨he,hp⟩⟩
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have hsum : countEdges E univ univ ≤ ∑ c ∈ C, countEdges (G c) univ univ := by
    simp only [countEdges,Nat.cast_sum]
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun x _ => ?_
    rw [sum_comm]
    exact sum_le_sum fun y _ => hrow x y
  have hn : C.Nonempty := by
    by_contra h₀
    rw [not_nonempty_iff_eq_empty.mp h₀,sum_empty] at hsum
    exact h.not_ge hsum
  obtain ⟨c,hc,hm⟩ := C.exists_max_image (fun d => countEdges (G d) univ univ) hn
  refine ⟨c,hc,G c,fun _ _ => filter_subset ..,hsum.trans ?_,
    fun _ _ _ _ hp => (mem_filter.mp hp).2⟩
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hm

/-- First fix the common label, then retain the directed crossing and
its mirror. The second other reverses both endpoint and labels. -/
theorem directed (h : 0 < countEdges E univ univ)
    (hb : Balanced E) (ho : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → x ≠ y)
    (R : γ → α → α → ℕ → ℕ → Prop)
    (hr : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → ∃ c ∈ C, R c x y p q) :
    ∃ c ∈ C, ∃ σ : α → Bool, ∃ F : Edges α, F ≤ E ∧ Balanced F ∧
      countEdges E univ univ ≤ 2*C.card * countEdges F univ univ ∧
      ∀ ⦃x y p q⦄, (p,q) ∈ F x y →
        (σ x = false ∧ σ y = true ∧ R c x y p q) ∨
        (σ y = false ∧ σ x = true ∧ R c y x q p) := by
  obtain ⟨c,hc,D,hD,hd,hp⟩ := pigeonhole E h R hr
  obtain ⟨σ,F,hF,hf,hm,hr⟩ := symmetrize hb hD (fun x y _ _ he => ho (hD x y he))
  refine ⟨c,hc,σ,F,hF,hf,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg C.card)]
  intro x y p q he
  rcases hr he with ⟨ha,hb,hd⟩|⟨ha,hb,hd⟩
  · exact Or.inl ⟨ha,hb,hp hd⟩
  · exact Or.inr ⟨ha,hb,hp hd⟩

end Chowla.Bipartition
end
end

-- Chowla.Bipartition.Inverse
/-! # Reversing comparisons in the two-step quotient -/

noncomputable section
noncomputable section
open Finset Polynomial

namespace Chowla.Lift.Poly
open PrimeTwist.Spectrum

variable {ι : Type*}

theorem eval_neg_integer (d : ℕ) (D : ℕ → ℤ) (t : ℝ) :
    rightEval d (-D) t = -rightEval d D t := by
  simp only [rightEval,coeffEval,Pi.neg_apply,Int.cast_neg,neg_mul,sum_neg_distrib]

theorem eval_neg_vector (d b : ℕ) (c : ℕ → ι → ℤ) (t : ℝ) :
    rightVector d b (-c) t = -rightVector d b c t := by
  funext i
  exact (congrArg (· / (b:ℝ)) (eval_neg_integer d (fun j => c j i) t)).trans
    (neg_div ..)

variable [Fintype ι]

theorem reverse_central (B : Bracket ι)
    {x y u c : ι → ℝ} {z w D g : ℝ} (h : x = u+y+c)
    (hz : z-w = D + g + B.apply u y + B.apply (u+y) c) :
    w-z = -D + -g + B.apply (-u) x + B.apply (-u+x) (-c) := by
  have hn (a b : ι → ℝ) : B.apply (-a) b = -B.apply a b := by
    simp only [Bracket.apply,Pi.neg_apply,mul_neg,neg_mul,sum_neg_distrib]
  have hn' (a b : ι → ℝ) : B.apply a (-b) = -B.apply a b := by
    simp only [Bracket.apply,Pi.neg_apply,mul_neg,sum_neg_distrib]
  rw [h]
  simp only [Bracket.add_right,Bracket.add_left,hn,hn',Bracket.self] at hz ⊢
  linarith

variable {B : Bracket ι} {d b p q : ℕ} {vx vy : ℕ → ι → ℝ} {zx zy : ℕ → ℝ}
    {c : ℕ → ι → ℤ} {D : ℕ → ℤ} {K K' m m' r : ℝ}

def reverseCost (d : ℕ) (K : ℝ) := windowCost d * K * (((d : ℝ) + 1) * 2) ^ d

def RawEdge.weaken (e : RawEdge B d b vx vy zx zy p q c D K m r) (hu : K ≤ K') :
    RawEdge B d b vx vy zx zy p q c D K' m r :=
  ⟨e.e,e.g,e.edeg,e.gdeg,fun t ht i => (e.esmall t ht i).trans hu,
    fun t ht => (e.gsmall t ht).trans hu,e.horizontal,e.central⟩

def RawEdge.inverse (e : RawEdge B d b vx vy zx zy p q c D K m r)
    (hK : 0 ≤ K) (hr : 0 < r) (hmm : |m'-m| ≤ r) (hu : reverseCost d K ≤ K') :
    RawEdge B d b vy vx zy zx q p (-c) (-D) K' m' r := by
  have hs (t : ℝ) (ht : |t-m'| ≤ r) : |t-m| ≤ 2*r :=
    (abs_sub_le t m' m).trans (by linarith)
  refine ⟨fun i => -e.e i,-e.g,fun i => ?_,?_,?_,?_,?_,?_⟩
  · simpa using e.edeg i
  · simpa using e.gdeg
  · intro t ht i
    rw [eval_neg,abs_neg]
    exact (window_extension (e.edeg i) hK hr (fun s hh => e.esmall s hh i)
      (hs t ht) (by norm_num)).trans hu
  · intro t ht
    rw [eval_neg,abs_neg]
    exact (window_extension e.gdeg hK hr e.gsmall (hs t ht) (by norm_num)).trans hu
  · intro t
    have he : (fun i => (-e.e i).eval t) = -(fun i => (e.e i).eval t) := by
      funext i
      simp only [eval_neg,Pi.neg_apply]
    rw [eval_neg_vector,he,e.horizontal]
    abel
  · intro t
    have he : (fun i => (-e.e i).eval t) = -(fun i => (e.e i).eval t) := by
      funext i
      simp only [eval_neg,Pi.neg_apply]
    rw [eval_neg_integer,neg_div,eval_neg,eval_neg_vector,he]
    exact reverse_central B (e.horizontal t) (e.central t)

end Chowla.Lift.Poly
end
end

-- Chowla.Bipartition.Raw
/-! # From directed identifications to one symmetric graph -/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Bipartition
open Lift Lift.Poly PrimeTwist.Spectrum

variable {α γ ι : Type*} {E : Edges α} {x : α → ℝ} {P : Finset ℕ}
  {Y Q h K K' : ℝ} {i l : α} {p q d : ℕ}

/-- Either orientation is allowed to center its smooth estimate at the
first endpoint. An enlargement by a factor two contains both windows. -/
theorem nearby (hs : Positions E x P Y Q) (hh : 0 < h)
    (he : (p,q) ∈ E i l) :
    |h*x i/q - h*x l/p| ≤ h/Q := by
  obtain ⟨hp,hq⟩ := hs.labels he
  have h₁ := hs.qpos
  have h₂ := (hs.band _ hp).1
  have h₃ := (hs.band _ hq).1
  have hp' := h₁.trans_le h₂
  have hq' := h₁.trans_le h₃
  have hloc := hs.loc he
  rw [show h*x i/q - h*x l/p = h * (p*x i - q*x l) / (p*q) by field_simp,
    abs_div,abs_mul,abs_of_pos hh,abs_of_pos (mul_pos hp' hq')]
  rw [div_le_div_iff₀ (by positivity) h₁,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) h₃ h₁.le hp'.le) hh.le

variable [Fintype ι]

/-- Information supplied by one directed edge. The two vertex maps are
evaluated at opposite sides of the cut. -/
def DirectedEdge (B : Bracket ι) (d b : ℕ)
    (v : Bool → α → ℕ → ι → ℝ) (z : Bool → α → ℕ → ℝ) (x : α → ℝ)
    (Q h K : ℝ) (i l : α) (p q : ℕ) : Prop :=
  ∃ c D, Nonempty (RawEdge B d b (v false i) (v true l) (z false i) (z true l)
    p q c D K (h*x i/q) (h/Q))

variable [Fintype α] {C : Finset γ} {B : Bracket ι} {b : γ → ℕ}
  {v : γ → Bool → α → ℕ → ι → ℝ} {z : γ → Bool → α → ℕ → ℝ}

/-- An entire vertex family after the change of coordinates on the
right side of the directed cut. No consistency of the initial color
choices in opposite directions is required. -/
theorem selectRaw (hs : Positions E x P Y Q) (hb : Balanced E)
    (ho : ∀ ⦃i l p q⦄, (p,q) ∈ E i l → i ≠ l)
    (hc : 0 < countEdges E univ univ) (hh : 0 < h) (hK : 0 ≤ K)
    (h₁ : K ≤ K') (h₂ : reverseCost d K ≤ K')
    (he : ∀ ⦃i l p q⦄, (p,q) ∈ E i l → ∃ a ∈ C,
      DirectedEdge B d (b a) (v a) (z a) x Q h K i l p q) :
    ∃ a ∈ C, ∃ σ : α → Bool, ∃ F : Edges α, F ≤ E ∧ Balanced F ∧
      countEdges E univ univ ≤ 2*C.card * countEdges F univ univ ∧
      Raw B d (b a) F x (fun i => v a (σ i) i) (fun i => z a (σ i) i) Q h K' := by
  let R (a : γ) := DirectedEdge B d (b a) (v a) (z a) x Q h K
  obtain ⟨a,ha,σ,F,hF,hb',hn,hr⟩ := directed hc hb ho R he
  refine ⟨a,ha,σ,F,hF,hb',hn,?_⟩
  intro i l p q hw
  rcases hr hw with ⟨hi,hl,c,D,⟨e⟩⟩|⟨hl,hi,c,D,⟨e⟩⟩
  · simp only [hi,hl]
    exact ⟨c,D,⟨e.weaken h₁⟩⟩
  · simp only [hi,hl]
    have hm := nearby hs hh (hF i l hw)
    exact ⟨-c,-D,⟨e.inverse hK (div_pos hh hs.qpos) hm h₂⟩⟩

end Chowla.Bipartition
end
end

-- Chowla.Bipartition.Graph
/-! # Retaining the graph bounds under a common rational identification -/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Bipartition
open Lift Lift.Poly PrimeTwist.Spectrum MarkedGraph

variable {α γ ι : Type*} [Fintype α] {E F : Edges α} {z : α → ℕ}
    {f : α → ℕ → ℂ} {U : Finset ℕ} {X h : ℕ} {Q δ T : ℝ}

theorem retain (g : Graph E z f U X h Q δ) (he : 0 ≤ δ) (ht : 1 ≤ T)
    (hs : F ≤ E) (hbal : Balanced F)
    (hm : countEdges E univ univ ≤ T * countEdges F univ univ) :
    Graph F z f U X h Q (δ/T) := by
  have hp := zero_lt_one.trans_le ht
  refine ⟨g.positions.sub hs,hbal,?_,fun i l _ _ e => g.off (hs i l e),?_⟩
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hp,mul_comm _ T]
    exact g.dense.trans hm
  intro i l p q e
  have hq := g.positions.qpos
  exact (mul_le_mul_of_nonneg_right (div_le_self he ht)
    (show 0 ≤ MarkedGraph.width h Q by unfold MarkedGraph.width; positivity)).trans (g.large (hs i l e))

variable [Fintype ι] {B : Bracket ι} {C : Finset γ} {b : γ → ℕ}
    {H K K' : ℝ} {d : ℕ} {v : γ → Bool → α → ℕ → ι → ℝ}
    {w : γ → Bool → α → ℕ → ℝ}

/-- The graph keeps the original physical overlaps and a symmetric
family of two-step comparisons in the transformed coordinates. -/
theorem selectGraph (g : Graph E z f U X h Q δ) (he : 0 < δ) (hU : 0 < U.card)
    (ht : 1 ≤ T) (ht' : 2*(C.card:ℝ) ≤ T)
    (hh : 0 < H) (hK : 0 ≤ K) (h₁ : K ≤ K') (h₂ : reverseCost d K ≤ K')
    (hedge : ∀ ⦃i l p q⦄, (p,q) ∈ E i l → ∃ a ∈ C,
      DirectedEdge B d (b a) (v a) (w a) (fun i => position h (z i)) Q H K i l p q) :
    ∃ a ∈ C, ∃ σ : α → Bool, ∃ D : Edges α, D ≤ E ∧
      Graph D z f U X h Q (δ/T) ∧
      Raw B d (b a) D (fun i => position h (z i))
        (fun i => v a (σ i) i) (fun i => w a (σ i) i) Q H K' := by
  have hy := g.positions.ypos
  have hc : 0 < countEdges E univ univ := lt_of_lt_of_le (by positivity) g.dense
  obtain ⟨a,ha,σ,D,hs,hb,hc,hr⟩ := selectRaw g.positions g.balanced
    (fun _ _ _ _ e => (g.off e).1) hc hh hK h₁ h₂ hedge
  have hd : 0 ≤ countEdges D univ univ := by unfold countEdges; positivity
  exact ⟨a,ha,σ,D,hs,retain g he.le ht hs hb
    (hc.trans (mul_le_mul_of_nonneg_right ht' hd)),hr⟩

end Chowla.Bipartition
end
end

-- Chowla.Bipartition.Enlarge
/-! # Converting the physical edge center to the graph normalization -/

noncomputable section
noncomputable section

namespace Chowla.Bipartition
open Lift Lift.Poly PrimeTwist.Spectrum MarkedGraph

def dilationCost (d : ℕ) := windowCost d * (((d:ℝ)+1)*100)^d

theorem graph_window (h u q : ℕ) (hh : 0 < h) :
    (100*(h:ℝ))*position h u/q = (u:ℝ)/q := by
  have hp : 0 < 100*(h:ℝ) := by positivity
  rw [position,mul_div_cancel₀ _ hp.ne']

variable {ι : Type*} [Fintype ι] {B : Bracket ι}
    {d b h u p q : ℕ} {vx vy : ℕ → ι → ℝ} {zx zy : ℕ → ℝ}
    {c : ℕ → ι → ℤ} {D : ℕ → ℤ} {K K' Q : ℝ}

def widen (e : RawEdge B d b vx vy zx zy p q c D K ((u:ℝ)/q) (MarkedGraph.width h Q))
    (hh : 0 < h) (hq : 0 < Q) (hK : 0 ≤ K) (hu : dilationCost d * K ≤ K') :
    RawEdge B d b vx vy zx zy p q c D K'
      ((100*(h:ℝ))*position h u/q) ((100*(h:ℝ))/Q) := by
  have hr : 0 < MarkedGraph.width h Q := by unfold MarkedGraph.width; positivity
  have he (t : ℝ) (ht : |t - (100*(h:ℝ))*position h u/q| ≤ (100*(h:ℝ))/Q) :
      |t - (u:ℝ)/q| ≤ 100 * MarkedGraph.width h Q := by
    rw [graph_window h u q hh] at ht
    rwa [MarkedGraph.width,← mul_div_assoc]
  have hcost : windowCost d * K * (((d:ℝ)+1)*100)^d ≤ K' := by
    rw [mul_right_comm]
    exact hu
  refine ⟨e.e,e.g,e.edeg,e.gdeg,?_,?_,e.horizontal,e.central⟩
  · intro t ht i
    exact (window_extension (e.edeg i) hK hr (fun s hs => e.esmall s hs i)
      (he t ht) (by norm_num)).trans hcost
  · intro t ht
    exact (window_extension e.gdeg hK hr e.gsmall
      (he t ht) (by norm_num)).trans hcost

end Chowla.Bipartition
end
end

-- Chowla.PrimeTwist.DegreeTrim
/-!
# Eliminating excess rational coefficients

If the coefficients above a target degree are integral, a bound on
a sufficiently long interval prevents any such coefficient from
being the leading term.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift Polynomial

variable {d N : ℕ} {h c K : ℝ}

theorem trim_degree {p : ℝ[X]} (hd : p.natDegree ≤ N)
    (hc : ∀ i, d < i → i ≤ N → ∃ z : ℤ, p.coeff i = z)
    (hv : ∀ t : ℝ, |t-c| ≤ h → |p.eval t| ≤ K)
    (hr : max 1 (Poly.interpolation N * K) < h) :
    p.natDegree ≤ d := by
  by_contra! hne
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hne
  have hh := (le_max_left _ _).trans_lt hr
  have hh₀ := zero_lt_one.trans hh
  obtain ⟨z, hz⟩ := hc p.natDegree hne hd
  have hz₀ : z ≠ 0 := by
    intro he
    rw [he, Int.cast_zero] at hz
    exact (leadingCoeff_ne_zero.mpr hp) hz
  have hz₁ : (1:ℝ) ≤ |(z:ℝ)| := by
    have hz' : (1:ℤ) ≤ |z| := by simpa using Int.add_one_le_of_lt (abs_pos.mpr hz₀)
    exact_mod_cast hz'
  have hu := Poly.translated_bound hd hh₀ hv hd
  rw [coeff_taylor_natDegree, ← coeff_natDegree, hz] at hu
  apply ((le_max_right _ _).trans_lt hr).not_ge
  have hn : 1 ≤ p.natDegree := by omega
  exact (show h ≤ h ^ p.natDegree by
      simpa only [pow_one] using pow_le_pow_right₀ hh.le hn).trans
    ((le_mul_of_one_le_left (by positivity) hz₁).trans hu)

/-- The same integral approximant truncated at degree d still works,
without change in the accuracy. -/
theorem trim_approximant {v : ℕ → ℝ} {D : ℕ → ℤ} (hd : d ≤ N)
    (hv : ∀ t : ℝ, |t-c| ≤ h → |coeffEval d v t - rightEval N D t| ≤ K)
    (hr : max 1 (Poly.interpolation N * K) < h) :
    ∀ t : ℝ, |t-c| ≤ h → |coeffEval d v t - rightEval d D t| ≤ K := by
  let p := Poly.series d v - Poly.series N (fun j => (D j : ℝ))
  have hp : p.natDegree ≤ N := (natDegree_sub_le _ _).trans
    (max_le ((Poly.series_degree _ _).trans hd) (Poly.series_degree _ _))
  have hc : ∀ i, d < i → i ≤ N → ∃ z : ℤ, p.coeff i = z := by
    intro i hi hi'
    refine ⟨-D i, ?_⟩
    rw [show p = _ from rfl, coeff_sub, Poly.series_coeff_all, ite_eq_right (not_le.mpr hi),
      Poly.series_coeff hi', zero_sub, Int.cast_neg]
  have he : ∀ t : ℝ, |t-c| ≤ h → |p.eval t| ≤ K := by
    simpa only [p, eval_sub, Poly.series_eval, rightEval] using hv
  have hh := trim_degree hp hc he hr
  have ht (t : ℝ) : p.eval t = coeffEval d v t - rightEval d D t := by
    rw [← Poly.eval_of_coeff hh]
    unfold rightEval coeffEval
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i hi => by
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [show p = _ from rfl, coeff_sub, Poly.series_coeff hi', Poly.series_coeff (hi'.trans hd),
        sub_mul]
  intro t htc
  rw [← ht]
  exact he t htc

variable {α : Type*} [Fintype α] {m : α → ℤ} {v : ℕ → α → ℝ}
  {R : ℕ → α → ℤ} {b : ℕ} {A : ℕ → ℤ}

theorem weighted_eval (d : ℕ) (m : α → ℤ) (v : ℕ → α → ℝ) (t : ℝ) :
    coeffEval d (fun j => ∑ i, (m i : ℝ) * v j i) t =
      ∑ i, (m i : ℝ) * vectorEval d v t i := by
  simp only [coeffEval, vectorEval, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem weighted_normal (d b : ℕ) (m : α → ℤ) (v : ℕ → α → ℝ)
    (R : ℕ → α → ℤ) (t : ℝ) :
    (∑ i, (m i : ℝ) * vectorEval (2*d) (Poly.normalVector d b v R) t i) =
      coeffEval d (fun j => ∑ i, (m i : ℝ) * ((b:ℝ)*v j i - R j i)) t := by
  rw [weighted_eval d m (fun j i => (b:ℝ)*v j i - R j i)]
  exact sum_congr rfl fun i _ => by
    simp only [vectorEval, Poly.normalVector, Poly.eval_pad]

theorem weighted_transfer (d b : ℕ) (m : α → ℤ) (v : ℕ → α → ℝ)
    (R : ℕ → α → ℤ) (A : ℕ → ℤ) (t : ℝ) :
    (b:ℝ) * (∑ i, (m i : ℝ) * vectorEval d v t i) -
      rightEval d (fun j => ∑ i, m i * R j i) t - rightEval d A t =
      coeffEval d (fun j => ∑ i, (m i : ℝ) * ((b:ℝ)*v j i - R j i)) t - rightEval d A t := by
  rw [← weighted_eval, ← Poly.eval_scale]
  unfold rightEval
  rw [← Poly.eval_sub]
  congr 2
  funext j
  rw [Int.cast_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [Int.cast_mul]; ring

/-- Undo the dilation and the right horizontal translation, without
enlarging either the accuracy or the degree of the original orbit. -/
theorem undo_normal
    (hv : ∀ t : ℝ, |t-c| ≤ h →
      |(∑ i, (m i : ℝ) * vectorEval (2*d) (Poly.normalVector d b v R) t i) -
        rightEval (2*d) A t| ≤ K)
    (hr : max 1 (Poly.interpolation (2*d) * K) < h) :
    ∃ D : ℕ → ℤ, ∀ t : ℝ, |t-c| ≤ h →
      |(b:ℝ) * (∑ i, (m i : ℝ) * vectorEval d v t i) - rightEval d D t| ≤ K := by
  simp only [weighted_normal] at hv
  have he := trim_approximant (d := d) (by omega) hv hr
  refine ⟨fun j => (∑ i, m i * R j i) + A j, fun t ht => ?_⟩
  have hsum : rightEval d (fun j => (∑ i, m i * R j i) + A j) t =
      rightEval d (fun j => ∑ i, m i * R j i) t + rightEval d A t := by
    simp only [rightEval, coeffEval, Int.cast_add, add_mul, sum_add_distrib]
  rw [hsum, ← sub_sub, weighted_transfer d b m v R A t]
  exact he t ht

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.LocalForm
/-!
# A local integral polynomial obstruction

An excluded vertex gives this conclusion directly. In the complementary
case the simultaneous form produced by the central argument is enough,
with its rational polynomial equal to zero.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift Chowla.Paths Chowla

variable {α ι : Type*} [Fintype α] {X : ι → ℝ} {v : ι → ℕ → α → ℝ}
  {V : Finset ι} {N r b C : ℕ} {D K h d Y T U : ℝ}

def LocalForm (N : ℕ) (h : ℝ) (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (U : ℝ) : Prop :=
  ∃ (i : ι) (m : α → ℤ), m ≠ 0 ∧ (∀ t, |(m t : ℝ)| ≤ U) ∧
    ∃ D : ℕ → ℤ, ∀ s : ℝ, |s - h * X i| ≤ h →
      |(∑ t, (m t : ℝ) * vectorEval N (v i) s t) - rightEval N D s| ≤ U

theorem LocalForm.mono (hv : LocalForm N h X v T) (ht : T ≤ U) : LocalForm N h X v U := by
  obtain ⟨i, m, hm, h₁, A, h₂⟩ := hv
  exact ⟨i, m, hm, fun t => (h₁ t).trans ht, A, fun s hs => (h₂ s hs).trans ht⟩

theorem LocalForm.recover {R : ι → ℕ → α → ℤ}
    (hv : LocalForm (2*N) h X (fun i => Poly.normalVector N b (v i) (R i)) U)
    (hr : max 1 (Poly.interpolation (2*N) * U) < h) :
    ∃ (i : ι) (m : α → ℤ), m ≠ 0 ∧ (∀ t, |(m t : ℝ)| ≤ U) ∧
      ∃ D : ℕ → ℤ, ∀ s : ℝ, |s - h * X i| ≤ h →
        |(b:ℝ) * (∑ t, (m t : ℝ) * vectorEval N (v i) s t) - rightEval N D s| ≤ U := by
  obtain ⟨i, m, hm, h₁, A, h₂⟩ := hv
  exact ⟨i, m, hm, h₁, undo_normal h₂ hr⟩

theorem SmallForm.local {M : ℝ} (hv : SmallForm N h X v V M K)
    (hV : V.Nonempty) (hm : M ≤ U) (hk : K ≤ U) : LocalForm N h X v U := by
  obtain ⟨m, h₀, h₁, h₂⟩ := hv
  obtain ⟨i,hi⟩ := hV
  refine ⟨i,m,h₀,fun t => (h₁ t).trans hm,0,fun s hs => ?_⟩
  have he : rightEval N 0 s = 0 := by simp [rightEval,coeffEval]
  rw [he,sub_zero]
  exact (h₂ i hi s hs).trans hk

theorem local_or_excludes {G : CentralLift.Charts ι α}
    (ha : G.height (G.limit K) ≤ U) (hb : G.accuracy (G.limit K) ≤ U)
    (hn : ¬ LocalForm G.d G.h G.X G.v U) : G.Excludes K := by
  intro i m hm h₁ A h₂
  exact hn ⟨i,m,hm,fun t => (h₁ t).trans ha,A,fun s hs => (h₂ s hs).trans hb⟩

universe u v

theorem local_form_bound (r N b : ℕ) :
    ∃ C : ℕ, ∀ {α : Type u} {ι : Type v} [Fintype α]
      (D K h d Y T : ℝ) (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (V : Finset ι),
      2 ≤ T → 0 ≤ D → D ≤ T → 0 ≤ K → K ≤ T → 0 < d → d ≤ 1 → d⁻¹ ≤ T → 0 < Y →
      geometryConclusion r N b D K h d Y X v V → LocalForm N h X v (T^C) := by
  obtain ⟨C,hC⟩ := polynomial_height r N b
  refine ⟨C, ?_⟩
  intro α ι _ D K h d Y T X v V hT hD₀ hD hK₀ hK hd₀ hd hd' hy hv
  obtain ⟨_,h₁,h₂⟩ := hC D K d T hT hD₀ hD hK₀ hK hd₀ hd hd'
  have hs : 0 < CentralLift.sideSize d := div_pos (side_pos arithmeticConst_pos hd₀) (by norm_num)
  have hV : 0 < (V.card : ℝ) := lt_of_lt_of_le (by positivity) hv.1
  exact SmallForm.local hv.2 (card_pos.mp (Nat.cast_pos.mp hV)) h₁ h₂

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.GeometryThreshold
/-!
# Uniform small powers for the geometric threshold

A single restriction on T gives both the central density budget and
the interpolation radius needed to undo normalization.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift Chowla

variable {n r C b : ℕ} {T Q Y h : ℝ}

def geometryGain (r : ℕ) : ℝ := min densityGap (smallLoss r)

theorem geometryGain_pos (r : ℕ) : 0 < geometryGain r :=
  lt_min (by unfold densityGap; norm_num) (smallLoss_pos r)

theorem geometryGain_le (r : ℕ) : geometryGain r ≤ 1 :=
  (min_le_right _ _).trans (smallLoss_le r)

def geometryCut (r C : ℕ) : ℝ := geometryGain r / C

theorem geometryCut_pos (r : ℕ) (hC : 0 < C) : 0 < geometryCut r C :=
  div_pos (geometryGain_pos r) (Nat.cast_pos.mpr hC)

theorem geometryCut_power (hs : Scale Y Q n) (hC : 0 < C) (ht : 2 ≤ T)
    (hT : T ≤ (n:ℝ) ^ geometryCut r C) :
    T ^ C ≤ (n:ℝ) ^ geometryGain r := by
  have hN := hs.npos
  have hh := pow_le_pow_left₀ (by linarith) hT C
  rwa [← Real.rpow_mul_natCast hN.le, geometryCut,
    div_mul_cancel₀ _ (show (C:ℝ) ≠ 0 by positivity)] at hh

theorem power_inputs (hs : Scale Y Q n) (hC : 0 < C) (hb : 1 ≤ b) (ht : 2 ≤ T)
    (hT : T ^ C ≤ (n:ℝ) ^ geometryGain r) :
    T^C ≤ (n:ℝ)^densityGap ∧ T ≤ Y^smallLoss r ∧ T ≤ Y^b := by
  have hN : 1 ≤ (n:ℝ) := by linarith [hs.n16]
  have hy := hN.trans hs.size
  have h := (le_self_pow₀ (by linarith : 1 ≤ T) hC.ne').trans hT
  have he : T ≤ Y ^ smallLoss r := by
    apply h.trans
    exact (Real.rpow_le_rpow (zero_le_one.trans hN) hs.size (geometryGain_pos r).le).trans
      (Real.rpow_le_rpow_of_exponent_le hy (min_le_right _ _))
  refine ⟨hT.trans (Real.rpow_le_rpow_of_exponent_le hN (min_le_left _ _)), he, ?_⟩
  rw [← Real.rpow_natCast]
  exact he.trans (Real.rpow_le_rpow_of_exponent_le hy
    ((smallLoss_le _).trans (by exact_mod_cast hb)))

theorem output_radius (hs : Scale Y Q n) (N : ℕ) (hi : Poly.interpolation N ≤ Q)
    (hh : Q^20 ≤ h) (hT : T ^ C ≤ (n:ℝ) ^ geometryGain r) :
    max 1 (Poly.interpolation N * T^C) < h := by
  have hN : 1 ≤ (n:ℝ) := by linarith [hs.n16]
  have hQ : 1 ≤ Q := by linarith [hs.q16]
  have hQ₀ := hs.qpos
  have h₁ : Q ≤ h := (le_self_pow₀ hQ (show 20 ≠ 0 by decide)).trans hh
  have h₂ : T^C ≤ 3*Q := hT.trans ((Real.rpow_le_rpow_of_exponent_le hN
    (geometryGain_le r)).trans (by simpa only [Real.rpow_one] using hs.count))
  refine max_lt (by linarith [hs.q16]) ?_
  calc
    _ ≤ Poly.interpolation N * (3*Q) :=
      mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans (Poly.interpolation_ge _))
    _ ≤ Q * (3*Q) := mul_le_mul_of_nonneg_right hi (by positivity)
    _ = 3 * Q^2 := by ring
    _ < Q * Q^2 := mul_lt_mul_of_pos_right (by linarith [hs.q16]) (by positivity)
    _ = Q^3 := by ring
    _ ≤ h := (pow_le_pow_right₀ hQ (by decide : 3 ≤ 20)).trans hh

variable {α ι : Type*} [Fintype α] {E : Edges ι} {X : ι → ℝ}
  {B : Bracket α} {D : ℝ}

def initialCharts (N : ℕ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hB : B.Bounded D) (hh : 0 < h) :
    CentralLift.Charts ι α where
  pos := ⟨N, Q, 1, dyadicPrimes Q, X, 0, hp.hQ, zero_lt_one, hp.primes, hp.band, hp.sep⟩
  h := h
  hpos := hh
  B := B
  D := D
  hB := hB
  v := v
  z := z

omit [Fintype α] in
theorem nonempty_positions [Fintype ι] {P : Finset ℕ}
    (hp : Positions E X P Y Q) (hn : 0 < (P.card:ℝ))
    (hm : Y * (P.card:ℝ)^2 ≤ T * countEdges E univ univ) : Nonempty ι := by
  by_contra! h
  have hy := hp.ypos
  have hu : (univ : Finset ι) = ∅ := by ext x; exact isEmptyElim x
  rw [countEdges,hu,sum_empty,Nat.cast_zero,mul_zero] at hm
  exact (by positivity : 0 < Y * (P.card:ℝ)^2).not_ge hm

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.SceneGeometry
/-!
# Applying the polynomial geometry on terminal scenes

For fixed horizontal dimension and polynomial degree one rate step
pays for the form, its accuracy and the reciprocal density of the
selected vertices. The graph scale is one hundred block lengths.
-/

noncomputable section

open Filter Topology
open scoped Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset

open Chowla.Lift Chowla.Terminal Chowla.Levels Chowla.MarkedGraph Chowla.Ladder
open Real

universe u v

variable {a b B C : ℝ} {j : ℕ}

def SceneGeometry (D : Scene) (r A k : ℕ) : Prop :=
  ∀ {α : Type u} {ι : Type v} [Fintype ι] [Fintype α]
    {E : Edges α} {z : α → ℕ} {f : α → Word} {M : Bracket ι} {b₀ : ℕ}
    {v : α → ℕ → ι → ℝ} {w : α → ℕ → ℝ},
    Fintype.card ι = r →
    Graph E z f D.U D.X D.h D.Q (1 / rate D.x k) →
    0 < b₀ → (b₀:ℝ) ≤ rate D.x k → M.Bounded (rate D.x k) →
    Poly.Raw M A b₀ E (fun i => position D.h (z i)) v w D.Q (100*(D.h:ℝ)) (rate D.x k) →
    ∃ (S : Finset α) (a : ℕ) (m : ι → ℤ), D.Y ≤ rate D.x (k+1) * S.card ∧
      0 < a ∧ (a:ℝ) ≤ rate D.x (k+1) ∧ m ≠ 0 ∧
      (∀ t, |(m t : ℝ)| ≤ rate D.x (k+1)) ∧
      ∀ i ∈ S, ∃ P : ℕ → ℤ, ∀ t : ℝ, |t - z i| ≤ 100*(D.h:ℝ) →
        |(a:ℝ) * (∑ q, (m q : ℝ) * vectorEval A (v i) t q) - rightEval A P t| ≤
          rate D.x (k+1)

theorem eventually_scene_geometry (hb : 1000000 ≤ b)
    (r A k : ℕ) (hk : 1 ≤ k) (hg : Frequent.{u,v} r A) :
    ∀ᶠ D in scenes a b B C j, SceneGeometry.{u,v} D r A k := by
  have hb' : 0 < b := by linarith
  obtain ⟨L,c,_,hc,hg⟩ := hg
  have hlog := logY_power_Q (a := a) (B := B) (C := C) (j := j) 1000000
    (by simpa using hb : ((1000000:ℕ):ℝ) ≤ b)
  filter_upwards [(Y_tendsto hb').eventually hg, hlog, Q_power 3, height_power 2,
    window, (Q_tendsto hb').eventually_ge_atTop 100, rate_card hb' k hc,
    (rate_tendsto hk).eventually_ge_atTop 2, log_rad_tendsto.eventually_ge_atTop (L:ℝ),
    rate_pow_card hb' k 1] with D hg hlog hq hy hw hQ ht ht₂ hL hU
  intro α ι _ _ E z f M b₀ v w hr hgraph hb₀ hbound hM he
  have hh : 100 ≤ (D.h:ℝ) := hQ.trans hw.1.Qh
  have hh₀ : 0 < (D.h:ℝ) := Nat.cast_pos.mpr hw.1.h_pos
  have hh₁ : (D.Q:ℝ)^20 ≤ 100*(D.h:ℝ) := hw.1.long.trans (by linarith)
  have hh₂ : 100*(D.h:ℝ) ≤ D.Y :=
    (mul_le_mul_of_nonneg_right hh hh₀.le).trans (by simpa only [sq] using hy)
  have hmass : D.Y * (D.U.card:ℝ)^2 ≤ rate D.x k * countEdges E univ univ := by
    have hi := hgraph.dense
    rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ (rate_pos ..), mul_comm _ (rate _ _)] at hi
    exact hi
  have hp := hgraph.positions
  have hn : 0 < (D.U.card:ℝ) := (pow_pos (rate_pos ..) _).trans_le hU
  let _ := nonempty_positions hp hn hmass
  rw [D.dyadic] at hp ht hmass
  obtain ⟨S,a,m,hS,ha,ha',_,hm,hm',hE⟩ :=
    hg D.Q hlog hq hr hp hgraph.balanced ht₂ ht hh₁ hh₂ hmass hb₀ hbound hM he
  have hpay := rate_nat_pow hL ((Nat.cast_nonneg _).trans hL) k
  refine ⟨S,a,m,hS.trans (mul_le_mul_of_nonneg_right hpay (Nat.cast_nonneg _)),
    ha,ha'.trans hpay,hm,fun t => (hm' t).trans hpay,?_⟩
  intro i hi
  obtain ⟨P,hP⟩ := hE i hi
  refine ⟨P,fun t ht => (hP t ?_).trans hpay⟩
  rwa [position, mul_div_cancel₀ _ (by positivity)]

theorem eventually_scene_geometries (hb : 1000000 ≤ b)
    (d A k : ℕ) (hk : 1 ≤ k) (hg : ∀ r ≤ d, Frequent.{u,v} r A) :
    ∀ᶠ D in scenes a b B C j, ∀ r ≤ d, SceneGeometry.{u,v} D r A k := by
  induction d with
  | zero =>
    filter_upwards [eventually_scene_geometry hb 0 A k hk (hg _ le_rfl)] with D h
    intro r hr
    rwa [Nat.eq_zero_of_le_zero hr]
  | succ d ih =>
    filter_upwards [ih (fun r hr => hg r (Nat.le_succ_of_le hr)),
      eventually_scene_geometry hb (d+1) A k hk (hg _ le_rfl)] with D h h'
    intro r hr
    rcases Nat.eq_or_lt_of_le hr with rfl | hlt
    · exact h'
    exact h _ (Nat.le_of_lt_succ hlt)

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.NormalizedGeometry
/-!
# The geometric assertion in normalized coordinates

All hypotheses are on the original balanced graph and explicit
polynomial comparisons. The coefficient corrections, successive
lifts and final rational approximants are constructed internally.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift Chowla ErdosGRH

universe u v

theorem eventually_normalized_geometry (hGRH : DirichletLNonvanishingRightOfHalf)
    (r N b : ℕ) (hb : 1 ≤ b) :
    ∃ (C : ℕ) (c : ℝ), 1 ≤ C ∧ 0 < c ∧
    ∀ᶠ Y : ℝ in atTop,
    ∀ {α : Type u} {ι : Type v} [Fintype α] [Fintype ι] [DecidableEq ι]
      (B : Bracket α) (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ)
      (W : α → ℝ) (Q h D K T : ℝ) (E : Edges ι),
      Fintype.card α = r →
      Real.log Y ^ 1000000 ≤ Q → Q^3 ≤ Y → Q^20 ≤ h → h ≤ Y →
      2 ≤ T → T ≤ ((dyadicPrimes Q).card:ℝ)^c →
      1 ≤ K → K ≤ T → B.Bounded D → D ≤ T → (∀ t, |W t| ≤ Y^b) →
      Positions E X (dyadicPrimes Q) Y Q → Balanced E →
      Y * ((dyadicPrimes Q).card:ℝ)^2 ≤ T * countEdges E univ univ →
      (∀ i, HorizontalControl W N (sampleDegree N b) K h Y (X i) (v i)) →
      (∀ ⦃i j p q⦄, (p,q) ∈ E i j → ∃ c A,
        Nonempty (PolynomialEdge B N (v i) (v j) (z i) (z j) p q c A K (h*X i/q) (h/Q))) →
      LocalForm N h X v (T^C) ∧ max 1 (Poly.interpolation N * T^C) < h := by
  obtain ⟨A,hA,ha⟩ := CentralLift.Charts.polynomial_inputs.{v,u} r N
  obtain ⟨L,hL⟩ := local_form_bound.{u,v} r N b
  let C := A * (L+1)
  have hac : A ≤ C := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hc : 1 ≤ C := by omega
  refine ⟨C,geometryCut r C,hc,geometryCut_pos r hc,?_⟩
  filter_upwards [eventually_concrete_geometry.{u,v} hGRH r N b hb,
    eventually_scale hGRH, Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (Poly.interpolation N))] with Y hg hs hi
  intro α ι _ _ _ B X v z W Q h D K T E hr hQ₁ hQ₂ hh hh' ht hT hK hk hB hD hW
    hp hsym hm hv he
  have hs := hs Q hQ₁ hQ₂
  have hh₁ : Q ≤ h := (le_self_pow₀ hp.hQ (show 20 ≠ 0 by decide)).trans hh
  have h₀ := hp.qpos.trans_le hh₁
  let G := initialCharts N v z hp hB h₀
  let _ := nonempty_positions hp hs.npos hm
  have htc := geometryCut_power hs hc ht hT
  obtain ⟨h₁,h₂,h₃⟩ := power_inputs hs hc hb ht htc
  have ht₁ : 1 ≤ T := by linarith
  have hta : T ≤ T^A := le_self_pow₀ ht₁ (by omega)
  have hAc := pow_le_pow_right₀ ht₁ hac
  have hK₀ := zero_le_one.trans hK
  specialize ha G E K T Y hr rfl ht hK₀ hk hD hs (hAc.trans h₁) hh hp hm
  obtain ⟨hd,hd',hj,hl,hm',hlong,hload,hheight,hacc⟩ := ha
  have hG : G.Input K E := he
  refine ⟨?_,output_radius hs N (hi.trans hs.log_q) hh htc⟩
  by_contra hn
  have hex := local_or_excludes (hheight.trans hAc) (hacc.trans hAc) hn
  obtain ⟨V,hV⟩ := hg G W _ K E hr rfl rfl rfl hQ₁ hQ₂ hd hd' hj hl hp hsym hm'
    hh₁ hh' hK (hk.trans h₂) (hD.trans h₃) hW hG hlong hload hex hv
  have hform := hL D K h _ Y (T^A) X v V (ht.trans hta) hB.nonneg (hD.trans hta) hK₀
    (hk.trans hta) hd hd' (inv_inv _).le hp.ypos hV
  apply hn
  apply hform.mono
  rw [← pow_mul]
  exact pow_le_pow_right₀ ht₁ (Nat.mul_le_mul_left A (Nat.le_succ _))

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.SupportedGeometry
/-!
# Recovering the unnormalized form on a prescribed vertex set

The ambient graph may contain arbitrary other vertices. Only comparisons
and chart bounds on the specified subset enter the argument.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift Chowla ErdosGRH

variable {ι : Type*} {E : Edges ι} {P : Finset ℕ} {Y Q : ℝ} {X : ι → ℝ}

def supportedEdges (E : Edges ι) (S : Finset ι) : Edges (↥S) :=
  fun i j => E i j

theorem supported_mass (E : Edges ι) (S : Finset ι) :
    countEdges (supportedEdges E S) univ univ = countEdges E S S := by
  unfold countEdges supportedEdges
  rw [sum_coe_sort S (fun i => ∑ j : ↥S, (E i j).card)]
  congr 1
  exact sum_congr rfl fun i _ => sum_coe_sort S (fun j => (E i j).card)

theorem supported_positions (hp : Positions E X P Y Q) (S : Finset ι) :
    Positions (supportedEdges E S) (fun i => X i) P Y Q :=
  ⟨hp.hY, hp.hQ, fun i => hp.scale i, fun i j hij =>
    hp.sep i j (fun h => hij (Subtype.ext h)), hp.primes, hp.band,
    fun {_ _ _ _} he => hp.labels he, fun {_ _ _ _} he => hp.loc he⟩

theorem supported_balanced (hb : Balanced E) (S : Finset ι) :
    Balanced (supportedEdges E S) := fun {_ _ _ _} he => hb he

universe u v

theorem eventually_supported_geometry (hGRH : DirichletLNonvanishingRightOfHalf)
    (r d b : ℕ) (hb : 1 ≤ b) :
    ∃ (C : ℕ) (c : ℝ), 1 ≤ C ∧ 0 < c ∧
    ∀ᶠ Y : ℝ in atTop,
    ∀ {α : Type u} {ι : Type v} [Fintype α]
      (B : Bracket α) (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ)
      (a : ℕ) (R : ι → ℕ → α → ℤ) (W : α → ℝ) (Q h D K T : ℝ)
      (E : Edges ι) (S : Finset ι),
      Fintype.card α = r →
      Real.log Y ^ 1000000 ≤ Q → Q^3 ≤ Y → Q^20 ≤ h → h ≤ Y →
      2 ≤ T → T ≤ ((dyadicPrimes Q).card:ℝ)^c →
      1 ≤ K → K ≤ T → B.Bounded D → D ≤ T → (∀ t, |W t| ≤ Y^b) →
      Positions E X (dyadicPrimes Q) Y Q → Balanced E →
      Y * ((dyadicPrimes Q).card:ℝ)^2 ≤ T * countEdges E S S →
      (∀ i ∈ S, HorizontalControl W (2*d) (sampleDegree (2*d) b) K h Y (X i)
        (Poly.normalVector d a (v i) (R i))) →
      (∀ ⦃i j p q⦄, i ∈ S → j ∈ S → (p,q) ∈ E i j → ∃ c A,
        Nonempty (PolynomialEdge B (2*d) (Poly.normalVector d a (v i) (R i))
          (Poly.normalVector d a (v j) (R j)) (z i) (z j) p q c A K (h*X i/q) (h/Q))) →
      ∃ i ∈ S, ∃ m : α → ℤ, m ≠ 0 ∧ (∀ t, |(m t : ℝ)| ≤ T^C) ∧
        ∃ D : ℕ → ℤ, ∀ s : ℝ, |s - h * X i| ≤ h →
          |(a:ℝ) * (∑ t, (m t : ℝ) * vectorEval d (v i) s t) - rightEval d D s| ≤ T^C := by
  obtain ⟨C,c,hC,hc,h⟩ := eventually_normalized_geometry.{u,v} hGRH r (2*d) b hb
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [h] with Y hg
  intro α ι _ B X v z a R W Q h D K T E S hr hQ₁ hQ₂ hh hh' ht hT hK hk hB hD hW
    hp hsym hm hv he
  rw [← supported_mass] at hm
  let v' := fun i : ↥S => Poly.normalVector d a (v i) (R i)
  obtain ⟨hf,hs⟩ := hg B (fun i : ↥S => X i) v' (fun i => z i) W Q h D K T
    (supportedEdges E S) hr hQ₁ hQ₂ hh hh' ht hT hK hk hB hD hW (supported_positions hp S)
    (supported_balanced hsym S) hm (fun i => hv _ i.property)
    (fun {i j _ _} h => he i.property j.property h)
  obtain ⟨i,m,hm⟩ := LocalForm.recover (v := fun i : ↥S => v i)
    (R := fun i => R i) (b := a) hf hs
  exact ⟨i,i.property,m,hm⟩

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.Lift.Normalization
/-! # Uniform dilation on the surviving prescribed edges -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Filter Chowla.PrimeTwist Chowla.PrimeTwist.Spectrum

variable {ι α : Type*} [Fintype ι]

/-- Output after applying the scalar theorem successively to every coordinate.
The entire graph and all coordinate changes are fixed before subsequent deletions. -/
def Normalized (B : Bracket ι) (d A b₀ : ℕ) (E : Edges α) (x : α → ℝ)
    (v : α → ℕ → ι → ℝ) (z : α → ℕ → ℝ) (Y Q h K : ℝ) : Prop :=
  ∃ (S : Finset α) (b : ℕ) (R : α → ℕ → ι → ℤ) (W : ι → ℝ),
    0 < b ∧ (b:ℝ) ≤ K ∧ b₀ ∣ b ∧
    Y * ((dyadicPrimes Q).card:ℝ)^2 ≤ K * countEdges E S S ∧
    (∀ i, |W i| ≤ Y^(d+3)) ∧
    (∀ i ∈ S, HorizontalControl W (2*d) A K h Y (x i) (normalVector d b (v i) (R i))) ∧
    ∀ ⦃i j p q⦄, i ∈ S → j ∈ S → (p,q) ∈ E i j →
      ∃ (c : ι → ℤ) (D : ℕ → ℤ), Nonempty (PolynomialEdge B (2*d)
        (normalVector d b (v i) (R i)) (normalVector d b (v j) (R j))
        (normalCenter B d b (v i) (z i) (R i)) (normalCenter B d b (v j) (z j) (R j))
        p q c D K (h*x i/q) (h/Q))

/-- The power loss depends only on the degree, dimension and requested chart radius. -/
def Normalization.{u,v} (r d A : ℕ) : Prop :=
  ∃ (C : ℕ) (c : ℝ), 0 < C ∧ 0 < c ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q^3 ≤ Y →
      ∀ {α : Type u} {ι : Type v} [Fintype ι] [Fintype α] [DecidableEq α] [Nonempty α]
        {B : Bracket ι} {b₀ : ℕ} {E : Edges α} {x : α → ℝ}
        {v : α → ℕ → ι → ℝ} {z : α → ℕ → ℝ} {h T : ℝ},
        Fintype.card ι = r → Positions E x (dyadicPrimes Q) Y Q → Balanced E →
        2 ≤ T → T ≤ ((dyadicPrimes Q).card:ℝ)^c → Q^20 ≤ h →
        Y * ((dyadicPrimes Q).card:ℝ)^2 ≤ T * countEdges E univ univ →
        0 < b₀ → (b₀:ℝ) ≤ T → Raw B d b₀ E x v z Q h T →
        Normalized B d A b₀ E x v z Y Q h (T^C)

end Poly
end
end Chowla.Lift
end

-- Chowla.PrimeTwist.Frequent
/-!
# From normalized comparisons to many raw horizontal obstructions

Normalize once. Every remaining dense induced graph then has a local
obstruction with the very same clearing multiplier. Delete all vertices
carrying one of these obstructions, and count the possible integral forms.
-/

noncomputable section
open Filter Finset Chowla.Lift Chowla.Lift.Poly ErdosGRH
namespace Chowla.PrimeTwist.Spectrum

universe u v

theorem eventually_frequent (hGRH : DirichletLNonvanishingRightOfHalf) (r d : ℕ)
    (hn : Normalization.{u,v} r d (sampleDegree (2*d) (d+3))) :
    Frequent.{u,v} r d := by
  obtain ⟨A,a,hA,ha,hn⟩ := hn
  obtain ⟨C,c,_,hc,hg⟩ :=
    eventually_supported_geometry.{v,u} hGRH r d (d+3) (by omega)
  let L := 4 + 2*C + (2*C+3)*r
  have hL : 0 < L := by unfold L; omega
  have hal : 0 < ((A*2 : ℕ):ℝ) := by positivity
  refine ⟨A*L,min a (c / ((A*2 : ℕ):ℝ)),Nat.mul_pos hA hL,
    lt_min ha (div_pos hc hal),?_⟩
  filter_upwards [hn,hg,eventually_scale hGRH] with Y hn hg hscale
  intro Q hQ₁ hQ₂ α ι _ _ _ _ B b₀ E x v z h T hr hp hb ht hT hh hh' hm hb₀ hb₁ hB he
  have hN : 1 ≤ ((dyadicPrimes Q).card:ℝ) := by linarith [(hscale Q hQ₁ hQ₂).n16]
  have hT' := hT.trans (Real.rpow_le_rpow_of_exponent_le hN (min_le_left _ _))
  obtain ⟨S,b,R,W,hb',hbk,hdiv,hsize,hW,hv,he'⟩ :=
    hn Q hQ₁ hQ₂ hr hp hb ht hT' hh hm hb₀ hb₁ he
  let K := T^A
  have ht₁ : 1 ≤ T := by linarith
  have htk : T ≤ K := le_self_pow₀ ht₁ hA.ne'
  have hk := ht.trans htk
  have hk₁ := ht₁.trans htk
  have hk₂ : K ≤ K^2 := le_self_pow₀ hk₁ (by norm_num)
  have hk' : K^2 ≤ ((dyadicPrimes Q).card:ℝ)^c := by
    have hT'' := hT.trans (Real.rpow_le_rpow_of_exponent_le hN (min_le_right _ _))
    have ht₂ := pow_le_pow_left₀ (zero_le_one.trans ht₁) hT'' (A*2)
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hN),div_mul_cancel₀ _ hal.ne',
      pow_mul] at ht₂
    exact ht₂
  let H := fun (i : α) (m : ι → ℤ) => ∃ D : ℕ → ℤ, ∀ s : ℝ, |s - h*x i| ≤ h →
    |(b:ℝ) * (∑ t, (m t:ℝ) * vectorEval d (v i) s t) - rightEval d D s| ≤ K^(2*C)
  have hs : ∀ U ⊆ S, Y * ((dyadicPrimes Q).card:ℝ)^2 ≤ K^2 * countEdges E U U →
      ∃ i ∈ U, ∃ m : ι → ℤ, m ≠ 0 ∧ (∀ t, |(m t:ℝ)| ≤ K^(2*C)) ∧ H i m := by
    intro U hU hu
    have hw := hg B x v (fun i => normalCenter B d b (v i) (z i) (R i)) b R W Q h T K (K^2)
      E U hr hQ₁ hQ₂ hh hh' (hk.trans hk₂) hk' hk₁ hk₂ hB (htk.trans hk₂) hW hp hb hu
      (fun i hi => hv i (hU hi)) (fun {_ _ _ _} hi hj h => he' (hU hi) (hU hj) h)
    simpa only [H,pow_mul] using hw
  obtain ⟨U,m,_,hu,hm₀,hmt,hmH⟩ :=
    common_of_supported hp.labelling hb hk hsize (2*C) H hs
  have hmass : K^(3+(2*C+3)*Fintype.card ι) ≤ T^(A*L) := by
    rw [hr,pow_mul T A L]
    exact pow_le_pow_right₀ hk₁ (by unfold L; omega)
  have hheight : K^(2*C) ≤ T^(A*L) := by
    rw [pow_mul T A L]
    exact pow_le_pow_right₀ hk₁ (by unfold L; omega)
  have hcost : K ≤ T^(A*L) := by
    rw [pow_mul T A L]
    exact le_self_pow₀ hk₁ hL.ne'
  refine ⟨U,b,m,hu.trans (mul_le_mul_of_nonneg_right hmass (Nat.cast_nonneg _)),
    hb',hbk.trans hcost,hdiv,hm₀,fun t => (hmt t).trans hheight,?_⟩
  intro i hi
  obtain ⟨D,hD⟩ := hmH i hi
  exact ⟨D,fun s hs => (hD s hs).trans hheight⟩

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.Lift.UniformPoly
/-! # Polynomial logarithmic lifting with uniformity over all changing data -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

section

open Filter Chowla.PrimeTwist ErdosGRH
universe u

/-- One application in terms of the cost bound M. -/
theorem eventually_top (hGRH : DirichletLNonvanishingRightOfHalf)
    (k : ℕ) (hk : 0 < k) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ,
      Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y → ∀ δ : ℝ,
      ((dyadicPrimes Q).card:ℝ)^(-densityGap) ≤ δ → δ ≤ 1 →
      Top.{u} Y Q δ (A/δ^1024) k := by
  obtain ⟨A,hA,hs⟩ := scalar.{u} hGRH k hk
  refine ⟨A,hA,?_⟩
  filter_upwards [hs] with Y hy
  intro Q hq hu δ hd hd' α inst dec ne E x φ H hp he hH hc hφ
  have hh := hy Q hq hu hp he hH hd hd' hc hφ
  unfold Scalar at hh
  rwa [one_div (A/δ^1024),inv_div]

/-- A uniform induction result, including a polynomial allowance on the
input height. -/
def Uniform (k : ℕ) : Prop :=
  ∃ (A : ℝ) (n : ℕ) (a : ℝ), 1 ≤ A ∧ 0 < a ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      ∀ δ : ℝ, ((dyadicPrimes Q).card:ℝ)^(-a) ≤ δ → δ ≤ 1 →
      Works.{u} k Y Q δ (A/δ^n)

theorem uniform_zero (hGRH : DirichletLNonvanishingRightOfHalf) : Uniform.{u} 0 := by
  obtain ⟨A,hA,hs⟩ := eventually_top.{u} hGRH 1 (by decide)
  refine ⟨A,1024,densityGap,hA,by unfold densityGap; positivity,?_⟩
  filter_upwards [hs,eventually_scale hGRH] with Y hy hc
  intro Q hq hu δ hd hd'
  have hδ := density_pos (hc _ hq hu).npos hd
  exact @work_zero.{u} Y Q δ (A/δ^1024) (@hy Q hq hu δ hd hd')
    (one_le_loss hA hδ hd' 1024)

def totalCost (k : ℕ) (A B : ℝ) (n : ℕ) :=
  2 * expense (k+1) * A^2 * (B * (2*A)^n)

def totalPower (n : ℕ) := 1024 * (2+n)

theorem total_cost_eq {A B δ : ℝ} (k n : ℕ) :
    accumulated k (A/δ^1024) (B / (1/(2*(A/δ^1024)))^n) =
      totalCost k A B n / δ^(totalPower n) := by
  unfold accumulated price totalCost totalPower
  rw [one_div, inv_pow, div_inv_eq_mul,← mul_div_assoc, div_pow, div_pow,
    pow_mul, pow_add, div_mul_eq_div_div]
  ring

theorem total_cost_ge {A B : ℝ} (k n : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    1 ≤ totalCost k A B n := by
  have he := (by norm_num : (1:ℝ) ≤ 10).trans (expense_lb (k+1)).1
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) he) (one_le_pow₀ hA))
    (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (by linarith)))

theorem uniform_step (hGRH : DirichletLNonvanishingRightOfHalf)
    {k : ℕ} (ih : Uniform.{u} k) : Uniform.{u} (k+1) := by
  obtain ⟨B,n,a,hB,ha,hrec⟩ := ih
  obtain ⟨A,hA,hnext⟩ := eventually_top.{u} hGRH (k+1) (Nat.succ_pos _)
  let b := min densityGap (a/((1024:ℕ)+1:ℝ))
  have hgap := next_margin ha 1024
  refine ⟨totalCost k A B n,totalPower n,b,total_cost_ge k n hA hB,hgap.1,?_⟩
  have hA' := zero_lt_one.trans_le hA
  have hshrink := eventually_shrink hgap.2 (by positivity : (0:ℝ) < 2*A)
  filter_upwards [hrec,hnext,eventually_scale hGRH,eventually_counts hGRH hshrink]
    with Y hr ht hs hl
  intro Q hq hu δ hd hd'
  have hy := hs _ hq hu
  have hδ := density_pos hy.npos hd
  have h1 := gap_mono (by linarith [hy.n16]) (show b ≤ densityGap from min_le_left _ _) hd
  let M := A/δ^1024
  have hM : 1 ≤ M := one_le_loss hA hδ hd' _
  have hbnd (r : ℝ) (hr : 1 ≤ r) : 0 < 1/(2*r) ∧ 1/(2*r) ≤ 1 := by
    have htwo : 1 ≤ 2*r := by linarith only [hr]
    have hpos := zero_lt_one.trans_le htwo
    exact ⟨one_div_pos.mpr hpos, (div_le_iff₀ hpos).mpr (by simpa only [one_mul] using htwo)⟩
  have h2 : ((dyadicPrimes Q).card:ℝ)^(-a) ≤ 1/(2*M) := by
    apply (hl Q hq hu δ hδ hd).trans
    unfold M
    exact le_of_eq (by field_simp)
  have finish (r : ℝ) (hr₁ : 1 ≤ r) (htop : Top.{u} Y Q δ r (k+1))
      (hr₂ : ((dyadicPrimes Q).card:ℝ)^(-a) ≤ 1/(2*r)) :
      Works.{u} (k+1) Y Q δ (accumulated k r (B / (1/(2*r))^n)) := by
    obtain ⟨hrp,hrle⟩ := hbnd r hr₁
    exact @work_step.{u} Y Q δ r (B / (1/(2*r))^n) k (by linarith only [hy.y16])
      htop hr₁ (one_le_loss hB hrp hrle n) (@hr Q hq hu _ hr₂ hrle)
  rw [← total_cost_eq]
  exact @finish M hM (@ht Q hq hu δ h1 hd') h2

theorem uniform (hGRH : DirichletLNonvanishingRightOfHalf) (k : ℕ) : Uniform.{u} k := by
  induction k with
  | zero => exact uniform_zero hGRH
  | succ k ih => exact uniform_step hGRH ih

end

section

open Filter Chowla.PrimeTwist ErdosGRH
universe u

def UniformResult (k D : ℕ) : Prop :=
  ∃ (A : ℝ) (n : ℕ) (a : ℝ), 1 ≤ A ∧ 0 < a ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      let P := dyadicPrimes Q
      ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
        {E : Edges α} {x : α → ℝ} {f : α → ℝ[X]} {h δ E₀ : ℝ} {b₀ : ℕ},
        Positions E x P Y Q → Balanced E → 1 ≤ E₀ → Q^5 * E₀ ≤ h →
        (P.card : ℝ)^(-a) ≤ δ → δ ≤ 1 →
        δ * (Fintype.card α : ℝ) * (P.card : ℝ)^2 ≤ countEdges E univ univ →
        0 < b₀ → (b₀:ℝ) ≤ 1/δ^D → (∀ i, (f i).natDegree ≤ k) →
        Compatible E x f k b₀ Q h E₀ →
        Result E x f P k Y h E₀ (A/δ^n)

theorem uniform_result (hGRH : DirichletLNonvanishingRightOfHalf) (k D : ℕ) :
    UniformResult.{u} k D := by
  obtain ⟨A,n,a,hA,ha,h⟩ := uniform.{u} hGRH k
  let b := min a (1/((n:ℝ)+1))
  have hA0 := zero_lt_one.trans_le hA
  have hb : 0 < b := lt_min ha (by positivity)
  have hb' : b*(n:ℝ) < 1 := by
    have h1 : b ≤ 1/((n:ℝ)+1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hcost := eventually_afford hb' hA0
  refine ⟨A,n+D,b,hA,hb,?_⟩
  filter_upwards [h,eventually_scale hGRH,eventually_counts hGRH hcost]
    with Y hY hs hQ
  intro Q hlo hup P α inst dec ne E x f h δ E₀ b₀ hp hsym hE hh hd hd' he hb₀ hb' hf hc
  have hsc := hs Q hlo hup
  have hq := hp.qpos
  have hδ := density_pos hsc.npos hd
  have hl := zero_lt_one.trans_le hE
  have hd1 := gap_mono (by linarith [hsc.n16]) (show b ≤ a from min_le_left _ _) hd
  have hm : A/δ^n ≤ Q := hQ Q hlo hup δ Q hδ hq hsc.count hd
  have ht : Q^4 * (A/δ^n * E₀) ≤ h := by
    calc
      _ ≤ Q^4 * (Q*E₀) := by gcongr
      _ = Q^5 * E₀ := by ring
      _ ≤ h := hh
  have hr := hY Q hlo hup δ hd1 hd' hp hsym he hE ht
    (clear_degree hf b₀) (clear_input hc)
  have hM := zero_lt_one.trans_le (one_le_loss hA hδ hd' n)
  apply (clear_output hb₀ hp.ypos hl hM hr).mono hp.ypos hl (by positivity)
  exact (mul_le_mul_of_nonneg_left hb' hM.le).trans (le_of_eq (by
    rw [div_mul_div_comm,mul_one,pow_add]))

end

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Lipschitz
/-! # Polynomial logarithmic lifting on the prescribed graph -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Filter Chowla.PrimeTwist ErdosGRH
universe u

def SmoothConclusion {α : Type*} (E : Edges α) (x : α → ℝ) (f : α → ℝ[X])
    (P : Finset ℕ) (k : ℕ) (Y h L M : ℝ) : Prop :=
  ∃ (S : Finset α) (b : ℕ) (T : ℝ), Y * (P.card:ℝ)^2 / M ≤ countEdges E S S ∧
    0 < b ∧ (b:ℝ) ≤ M ∧ |T| ≤ M * L * Y^(k+1) ∧
    ∀ a ∈ S, Smooth (f a) k b (h*x a) h Y T (M*L)

/-- The polynomial lifting theorem. All choices, including the common
denominator and the surviving vertices, are independent of the enlargement
and derivative order. -/
theorem polynomial (hGRH : DirichletLNonvanishingRightOfHalf) (k D : ℕ) :
    ∃ (A : ℝ) (n : ℕ) (a : ℝ), 1 ≤ A ∧ 0 < a ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      let P := dyadicPrimes Q
      ∀ {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α]
        {E : Edges α} {x : α → ℝ} {f : α → ℝ[X]} {h δ E₀ : ℝ} {b₀ : ℕ},
        Positions E x P Y Q → Balanced E → 1 ≤ E₀ → Q^5 * E₀ ≤ h →
        (P.card : ℝ)^(-a) ≤ δ → δ ≤ 1 →
        δ * (Fintype.card α : ℝ) * (P.card : ℝ)^2 ≤ countEdges E univ univ →
        0 < b₀ → (b₀:ℝ) ≤ 1/δ^D → (∀ i, (f i).natDegree ≤ k) →
        Compatible E x f k b₀ Q h E₀ →
        SmoothConclusion E x f P k Y h E₀ (A/δ^n) := by
  obtain ⟨A,n,a,hA,ha,ht⟩ := uniform_result.{u} hGRH k D
  refine ⟨A,n,a,hA,ha,?_⟩
  filter_upwards [ht,eventually_scale hGRH] with Y hY hs
  intro Q hq hu P α inst dec ne E x f h δ E₀ b₀ hp hsym hE hh hd hd' he hb hb' hf hc
  have hQ := hp.qpos
  have hδ := density_pos (hs Q hq hu).npos hd
  have h0 := zero_lt_one.trans_le hA
  have h1 := zero_lt_one.trans_le hE
  have h2 : 0 < h := lt_of_lt_of_le (by positivity) hh
  obtain ⟨S,b,T,hc',hpos,hle,hT,hg⟩ := hY Q hq hu hp hsym hE hh hd hd' he hb hb' hf hc
  exact ⟨S,b,T,hc',hpos,hle,hT,fun i hi => (hg i hi).toSmooth (hf i) h2 hp.ypos
    (hp.scale i).1 (by positivity) hT⟩

/-- Lipschitz form used for passage to an abelian phase on integer rows. -/
theorem lipschitz (hGRH : DirichletLNonvanishingRightOfHalf) (k D : ℕ) :
    LipschitzTheorem.{u} k D := by
  obtain ⟨A,n,a,hA,ha,ht⟩ := polynomial.{u} hGRH k D
  have hF : 1 ≤ lipFactor k := le_max_left _ _
  refine ⟨lipFactor k * A,n,a,one_le_mul_of_one_le_of_one_le hF hA,ha,?_⟩
  filter_upwards [ht,eventually_scale hGRH] with Y hY hs
  intro Q hq hu P α inst dec ne E x f h δ E₀ b₀ hp hsym hE hh hd hd' he hb hb' hf hc
  have hQ := hp.qpos
  have hδ := density_pos (hs Q hq hu).npos hd
  have h0 := zero_lt_one.trans_le hA
  have h1 := zero_lt_one.trans_le hE
  have h2 : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hy := hp.ypos
  obtain ⟨S,b,T,hc',hpos,hle,hT,hg⟩ := hY Q hq hu hp hsym hE hh hd hd' he hb hb' hf hc
  have hle' : A/δ^n ≤ lipFactor k * A/δ^n :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left h0.le hF) (by positivity)
  refine ⟨S,b,T,(div_le_div_of_nonneg_left (by positivity) (by positivity) hle').trans hc',
    hpos,hle.trans hle',hT.trans ?_,?_⟩
  · gcongr
  intro i hi
  rw [mul_div_assoc,mul_assoc]
  exact (hg i hi).toLocal h2 (by linarith [(hs Q hq hu).y16]) (hp.scale i).1 (by positivity)

end Poly
end
end Chowla.Lift
end

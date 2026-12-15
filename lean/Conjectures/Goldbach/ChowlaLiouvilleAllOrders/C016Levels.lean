import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C015Entropy

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Levels.Blocks
/-! # Aligned wave costs and lowering across different block sizes

A dilation by p maps a block of length h into at most m+1 blocks of
length H whenever p h ≤ m H. The estimate applies to either band of the
earlier ladder, without any divisibility condition on the two lengths.
-/

noncomputable section
noncomputable section

namespace Chowla.Levels

/-- Negative weighted sum of prime restrictions for any collection of weights. -/
def lowerAverage (P : Finset ℕ) (w : ℕ → ℝ) (a : Word) : Word :=
  ∑ p ∈ P, (w p) • (-(dilate p a))

theorem lowerAverage_apply (P : Finset ℕ) (w : ℕ → ℝ) (a : Word) (n : ℕ) :
    lowerAverage P w a n = -(∑ p ∈ P, w p • a (p*n)) := by
  simp [lowerAverage, Finset.sum_apply, dilate, Finset.sum_neg_distrib]

theorem lowerAverage_band (P : Finset ℕ) (a : Word) :
    lowerAverage P (Band.weight P) a = Band.U P a := by
  funext n
  rw [lowerAverage_apply, Band.U_eq]

namespace Waves

/-- A word has cost K on aligned H-blocks when each block, cut out
separately, is a K-scaled convex-hull word. -/
structure Aligned (W : Waves) (H : ℕ) (K : ℝ) (a : Word) : Prop where
  nonneg : 0 ≤ K
  at_zero : a 0 = 0
  read (i : ℕ) : W.Scaled K (cut (i*H) ((i+1)*H) a)

namespace Aligned

variable {W : Waves} {H h : ℕ} {K L : ℝ} {a b : Word}

theorem zero (W : Waves) (H : ℕ) : W.Aligned H 0 0 where
  nonneg := le_rfl
  at_zero := rfl
  read i := (Scaled.zero W 0).restrict (i*H) ((i+1)*H)

theorem mono (ha : W.Aligned H K a) (hkl : K ≤ L) : W.Aligned H L a where
  nonneg := ha.nonneg.trans hkl
  at_zero := ha.at_zero
  read i := (ha.read i).mono ha.nonneg hkl

theorem neg (ha : W.Aligned H K a) : W.Aligned H K (-a) where
  nonneg := ha.nonneg
  at_zero := by simp [ha.at_zero]
  read i := by rw [cut_neg]; exact (ha.read i).neg

theorem scale (ha : W.Aligned H K a) {t : ℝ} (ht : 0 ≤ t) : W.Aligned H (t*K) (t • a) where
  nonneg := mul_nonneg ht ha.nonneg
  at_zero := by simp [ha.at_zero]
  read i := by rw [cut_smul]; exact (ha.read i).scale t

theorem add (ha : W.Aligned H K a) (hb : W.Aligned H L b) : W.Aligned H (K+L) (a+b) where
  nonneg := add_nonneg ha.nonneg hb.nonneg
  at_zero := by simp [ha.at_zero,hb.at_zero]
  read i := by
    rw [cut_add]
    exact (ha.read i).add (hb.read i) ha.nonneg hb.nonneg

theorem sub (ha : W.Aligned H K a) (hb : W.Aligned H L b) : W.Aligned H (K+L) (a-b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem sum {ι : Type*} (s : Finset ι) {w : ι → ℝ} {v : ι → Word}
    (hv : ∀ i ∈ s, W.Aligned H (w i) (v i)) :
    W.Aligned H (∑ i ∈ s, w i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero W H
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hv i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hv j (Finset.mem_insert_of_mem hj))

/-- Pointwise control uses the unique aligned block at a positive integer. -/
theorem bound (ha : W.Aligned H K a) (hH : 0 < H) (n : ℕ) : ‖a n‖ ≤ K := by
  cases n with
  | zero => simpa [ha.at_zero] using ha.nonneg
  | succ n =>
    have hl : n / H * H < n+1 := Nat.lt_succ_of_le (Nat.div_mul_le_self n H)
    have hu : n+1 ≤ (n/H+1)*H := by
      rw [Nat.add_mul, one_mul]
      exact Nat.lt_div_mul_add hH
    simpa only [cut, ite_eq_left (And.intro hl hu)] using
      (ha.read (n/H)).bound ha.nonneg (n+1)

/-- Read several consecutive upper blocks as one word of the summed cost. -/
theorem cover (ha : W.Aligned H K a) (i m : ℕ) :
    W.Scaled ((m:ℝ)*K) (cut (i*H) ((i+m)*H) a) := by
  induction m with
  | zero =>
    have hz : cut (i*H) (i*H) a = 0 := by
      funext n
      simp [cut]
    rw [Nat.add_zero, hz]
    exact Scaled.zero _ _
  | succ m ih =>
    have h₁ := Nat.mul_le_mul_right H (Nat.le_add_right i m)
    have h₂ := Nat.mul_le_mul_right H (Nat.le_succ (i+m))
    rw [← Nat.add_assoc, cut_split h₁ h₂, Nat.cast_succ, add_mul, one_mul]
    exact ih.add (ha.read (i+m)) (mul_nonneg (by positivity) ha.nonneg) ha.nonneg

/-- A single dilation. Neither block length has to divide the other. -/
theorem dilation (ha : W.Aligned H K a) (hH : 0 < H) {p m : ℕ}
    (hp : 0 < p) (hsize : p*h ≤ m*H) :
    W.Aligned h (((m+1 : ℕ):ℝ)*K) (dilate p a) := by
  refine ⟨mul_nonneg (by positivity) ha.nonneg, ?_, ?_⟩
  · simp [dilate, ha.at_zero]
  intro i
  let j := p * (i*h) / H
  have hl : j*H ≤ p * (i*h) := Nat.div_mul_le_self _ _
  have hu : p * (i*h) < j*H + H := Nat.lt_div_mul_add hH
  have he : cut (i*h) ((i+1)*h) (dilate p a) =
      cut (i*h) ((i+1)*h) (dilate p (cut (j*H) ((j+(m+1))*H) a)) := by
    funext n
    by_cases hn : i*h < n ∧ n ≤ (i+1)*h
    · have hlo : j*H < p*n := lt_of_le_of_lt hl (Nat.mul_lt_mul_of_pos_left hn.1 hp)
      have hhi : p*n ≤ (j+(m+1))*H := by
        have h₁ := Nat.mul_le_mul_left p hn.2
        rw [Nat.add_mul i 1, one_mul, Nat.mul_add] at h₁
        rw [Nat.add_mul, Nat.add_mul, one_mul]
        omega
      simp only [cut, dilate, ite_eq_left hn, ite_eq_left (And.intro hlo hhi)]
    · simp only [cut, ite_eq_right hn]
  rw [he]
  exact ((ha.cover j (m+1)).dilate_mem hp).restrict _ _

/-- The bound for all convex averages of dilations in the ladder. -/
theorem lower (ha : W.Aligned H K a) (hH : 0 < H) {P : Finset ℕ} {m : ℕ}
    {w : ℕ → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) (hm : ∑ p ∈ P, w p = 1)
    (hp : ∀ p ∈ P, 0 < p ∧ p*h ≤ m*H) :
    W.Aligned h (((m+1 : ℕ):ℝ)*K) (lowerAverage P w a) := by
  have hsum : ∑ p ∈ P, w p * (((m+1 : ℕ):ℝ)*K) = (((m+1 : ℕ):ℝ)*K) := by
    rw [← Finset.sum_mul, hm, one_mul]
  have hb (p : ℕ) (hmem : p ∈ P) :
      W.Aligned h (w p * (((m+1 : ℕ):ℝ)*K)) (w p • (-(dilate p a))) :=
    (ha.dilation hH (hp p hmem).1 (hp p hmem).2).neg.scale (hw p hmem)
  exact hsum ▸ sum P hb

theorem lower_three (ha : W.Aligned H K a) (hH : 0 < H) {P : Finset ℕ}
    {w : ℕ → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) (hm : ∑ p ∈ P, w p = 1)
    (hp : ∀ p ∈ P, 0 < p ∧ p*h ≤ 2*H) :
    W.Aligned h (3*K) (lowerAverage P w a) := by
  simpa using ha.lower hH hw hm hp

theorem lower_two (ha : W.Aligned H K a) (hH : 0 < H) {P : Finset ℕ}
    {w : ℕ → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) (hm : ∑ p ∈ P, w p = 1)
    (hp : ∀ p ∈ P, 0 < p ∧ p*h ≤ H) :
    W.Aligned h (2*K) (lowerAverage P w a) := by
  have hp' : ∀ p ∈ P, 0 < p ∧ p*h ≤ 1*H := by simpa using hp
  simpa using ha.lower hH hw hm hp'

end Aligned

/-- Cost at level zero has no block restriction. Level j+1 uses length H B^j. -/
def levelCost (W : Waves) (H B : ℕ) : Harmonic.Cost
  | 0, k, _ => 0 ≤ k
  | j+1, k, a => W.Aligned (H * B ^ j) k a

theorem levelCost_rules (W : Waves) {H B : ℕ} (hH : 0 < H) (hB : 0 < B) {P : Finset ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty) (hband : ∀ p ∈ P, p ≤ 2*B) :
    Harmonic.CostRules (W.levelCost H B) P where
  mono := by
    intro j k k' a ha hk
    cases j with
    | zero => exact le_trans ha hk
    | succ j => exact Aligned.mono ha hk
  scale := by
    intro j k t a ha ht
    cases j with
    | zero => exact mul_nonneg ht ha
    | succ j => exact Aligned.scale ha ht
  sub := by
    intro j k l a b ha hb
    cases j with
    | zero => exact add_nonneg ha hb
    | succ j => exact Aligned.sub ha hb
  lower := by
    intro j k a ha
    cases j with
    | zero =>
      have hk : 0 ≤ k := Aligned.nonneg ha
      exact mul_nonneg (by norm_num) hk
    | succ j =>
      rw [← lowerAverage_band]
      have hc (p : ℕ) (hmem : p ∈ P) :
          0 < p ∧ p*(H * B ^ j) ≤ 2 * (H * B ^ (j+1)) := by
        refine ⟨(hp p hmem).pos, ?_⟩
        apply le_trans (Nat.mul_le_mul_right (H * B ^ j) (hband p hmem))
        rw [pow_succ]
        exact le_of_eq (by ring)
      exact Aligned.lower_three ha (by positivity) (fun p _ => Band.weight_nonneg P p)
        (Band.sum_weight hp hP) hc
  unit := by
    intro a ha
    have hu : W.Aligned H 1 a := by simpa only [levelCost, pow_zero, mul_one] using ha
    exact hu.bound hH

end Waves
end Chowla.Levels
end
end

-- Chowla.Levels.Abel
/-! # Finite summation by parts and estimates on an individual block -/

noncomputable section
noncomputable section

open scoped ComplexConjugate

namespace Chowla.Levels

def corr (f a : Word) (s : Finset ℕ) : ℂ :=
  ∑ n ∈ s, f n * conj (a n)

theorem corr_add (f a b : Word) (s : Finset ℕ) :
    corr f (a+b) s = corr f a s + corr f b s := by
  simp [corr, mul_add, Finset.sum_add_distrib]

theorem corr_smul (f a : Word) (s : Finset ℕ) (t : ℝ) :
    corr f (t • a) s = t • corr f a s := by
  simp only [corr, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem continuous_corr (f : Word) (s : Finset ℕ) :
    Continuous (fun a : Word => corr f a s) := by
  unfold corr
  apply continuous_finsetSum
  intro n _
  fun_prop

theorem Waves.Scaled.corr_le {W : Waves} {a : Word} {k M : ℝ} (ha : W.Scaled k a)
    (hk : 0 ≤ k) {f : Word} {s : Finset ℕ}
    (h : ∀ x ∈ W.atoms, ‖corr f x s‖ ≤ M) :
    ‖corr f a s‖ ≤ k*M := by
  let C := {x : Word | ‖corr f x s‖ ≤ M}
  have hs : W.atoms ⊆ C := fun x hx => h x hx
  have hc : IsClosed C := isClosed_le (continuous_corr f s).norm continuous_const
  have hv : Convex ℝ C := by
    intro x hx y hy u v hu hv huv
    change ‖corr f x s‖ ≤ M at hx
    change ‖corr f y s‖ ≤ M at hy
    change ‖corr f (u • x + v • y) s‖ ≤ M
    rw [corr_add, corr_smul, corr_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
    linarith [mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy hv,
      congrArg (fun t : ℝ => t * M) huv]
  obtain ⟨x,hx,rfl⟩ := ha
  have hh : ‖corr f x s‖ ≤ M := closedConvexHull_min hs hv hc hx
  rw [corr_smul, norm_smul, Real.norm_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left hh hk

namespace Harmonic

private theorem sum_Ioc_succ (f : Word) {l r : ℕ} (hle : l ≤ r) :
    ∑ n ∈ Finset.Ioc l (r+1), f n = ∑ n ∈ Finset.Ioc l r, f n + f (r+1) := by
  have hs : Finset.Ioc l (r+1) = insert (r+1) (Finset.Ioc l r) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  rw [hs, Finset.sum_insert (by simp), add_comm]

/-- A decreasing nonnegative weight costs only its initial value in a
uniform estimate for all initial segment sums. -/
theorem summation_by_parts {f : Word} {l r : ℕ} {M : ℝ} {w : ℕ → ℝ}
    (hl : l ≤ r) (hw : ∀ n, l < n → 0 ≤ w n ∧ w (n+1) ≤ w n)
    (h : ∀ j, l ≤ j → j ≤ r → ‖∑ n ∈ Finset.Ioc l j, f n‖ ≤ M) :
    ‖∑ n ∈ Finset.Ioc l r, w n • f n‖ ≤ w (l+1) * M := by
  let S (j : ℕ) := ∑ n ∈ Finset.Ioc l j, f n
  let T (j : ℕ) := ∑ n ∈ Finset.Ioc l j, w n • f n
  have hd (j : ℕ) (hle : l ≤ j) (hje : j ≤ r) :
      ‖T j - w (j+1) • S j‖ ≤ (w (l+1) - w (j+1)) * M := by
    induction j, hle using Nat.le_induction with
    | base => simp [S,T]
    | succ j hle ih =>
      have h₁ : S (j+1) = S j + f (j+1) := sum_Ioc_succ f hle
      have h₂ : T (j+1) = T j + w (j+1) • f (j+1) :=
        sum_Ioc_succ (fun n => w n • f n) hle
      have h₄ := h (j+1) (by omega) hje
      have he : T (j+1) - w (j+1+1) • S (j+1) =
          (T j - w (j+1) • S j) + (w (j+1) - w (j+1+1)) • S (j+1) := by
        rw [h₁,h₂,sub_smul,smul_add,smul_add]
        abel
      rw [he]
      have hp := sub_nonneg.mpr (hw (j+1) (by omega)).2
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hp]
      have hi := ih (by omega)
      have hv : ‖S (j+1)‖ ≤ M := h₄
      linarith [mul_le_mul_of_nonneg_left hv hp]
  change ‖T r‖ ≤ _
  have hb : ‖S r‖ ≤ M := h r hl le_rfl
  have hp := (hw (r+1) (by omega)).1
  have ht := norm_add_le (T r - w (r+1) • S r) (w (r+1) • S r)
  rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg hp] at ht
  linarith [hd r hl le_rfl, mul_le_mul_of_nonneg_left hb hp]

theorem harmonic_sum_le {f : Word} {l r : ℕ} {M : ℝ}
    (hl : l ≤ r) (h : ∀ j, l ≤ j → j ≤ r → ‖∑ n ∈ Finset.Ioc l j, f n‖ ≤ M) :
    ‖∑ n ∈ Finset.Ioc l r, f n / (n:ℂ)‖ ≤ (↑(l+1):ℝ)⁻¹ * M := by
  have hw (n : ℕ) (hn : l < n) : 0 ≤ (n:ℝ)⁻¹ ∧ (↑(n+1):ℝ)⁻¹ ≤ (n:ℝ)⁻¹ := by
    have hpos : 0 < n := by omega
    refine ⟨by positivity, ?_⟩
    have hle : (n:ℝ) ≤ (↑(n+1):ℝ) := by exact_mod_cast Nat.le_succ n
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < (n:ℝ)) hle
  simpa only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv,
    mul_comm] using summation_by_parts (w := fun n => (n:ℝ)⁻¹) hl hw h

end Harmonic
end Chowla.Levels
end
end

-- Chowla.Levels.Sliding
/-! # Sliding sums give harmonic bounds for aligned tests

For an active aligned block use all starts in the preceding block.
These sets of starts are disjoint. The whole tested block lies in every
one of the corresponding sliding intervals of length 3H.
-/

noncomputable section
noncomputable section
open scoped ComplexConjugate

namespace Chowla.Levels.Harmonic

/-- The integer points of a half-open real interval. -/
def points (x y : ℝ) : Finset ℕ := Finset.Ico ⌈x⌉₊ ⌈y⌉₊

theorem mem_points {x y : ℝ} {n : ℕ} :
    n ∈ points x y ↔ x ≤ (n:ℝ) ∧ (n:ℝ) < y := by
  simp [points, Nat.ceil_le, Nat.lt_ceil]

namespace Sliding

/-- An envelope on unweighted sums against individual waves. -/
def Envelope (W : Waves) (f : Word) (u h : ℕ) (M : ℝ) : Prop :=
  ∀ x ∈ W.atoms, ∀ l r : ℕ, u ≤ l+1 → r < u+h →
    ‖corr f x (Finset.Ioc l r)‖ ≤ M

/-- A uniform sliding estimate on the dyadic intervals meeting the support.
The common nonnegative envelope M may be the local supremum. -/
def Estimate (W : Waves) (f : Word) (Y : ℝ) (h : ℕ) (ε : ℝ) : Prop :=
  ∃ M : ℕ → ℝ, (∀ u, 0 ≤ M u) ∧
    (∀ u ∈ points (Y/16) (8*Y), Envelope W f u h (M u)) ∧
    ∀ X : ℝ, Y/16 ≤ X → X ≤ 4*Y →
      ∑ u ∈ points X (2*X), M u ≤ X * h * ε

theorem dyadic {M : ℕ → ℝ} {x ε : ℝ} (hx : 0 ≤ x) (he : 0 ≤ ε) (m : ℕ)
    (h : ∀ t : ℝ, x ≤ t → 2*t ≤ 2^m*x → ∑ u ∈ points t (2*t), M u ≤ t*ε) :
    ∑ u ∈ points x (2^m*x), M u ≤ 2^m*x*ε := by
  induction m with
  | zero => simp [points,mul_nonneg hx he]
  | succ m ih =>
    have h₁ : x ≤ 2^m*x := le_mul_of_one_le_left hx (one_le_pow₀ (by norm_num))
    have h₂ : 2^(m+1)*x = 2*(2^m*x) := by ring
    have h₃ : 2^m*x ≤ 2^(m+1)*x := by rw [h₂]; linarith
    have hb := ih fun t ht ht' => h t ht (ht'.trans h₃)
    have hc := h (2^m*x) h₁ h₂.ge
    have hu : points x (2^(m+1)*x) =
        points x (2^m*x) ∪ points (2^m*x) (2*(2^m*x)) := by
      ext n
      rw [h₂, Finset.mem_union, mem_points, mem_points, mem_points]
      constructor
      · intro hn
        by_cases hlt : (n:ℝ) < 2^m*x
        · exact Or.inl ⟨hn.1,hlt⟩
        · exact Or.inr ⟨le_of_not_gt hlt,hn.2⟩
      · rintro (hn | hn)
        · exact ⟨hn.1,hn.2.trans_le (h₃.trans_eq h₂)⟩
        · exact ⟨h₁.trans hn.1,hn.2⟩
    have hd : Disjoint (points x (2^m*x)) (points (2^m*x) (2*(2^m*x))) := by
      exact Finset.disjoint_left.mpr fun _ h₄ h₅ =>
        (mem_points.mp h₄).2.not_ge (mem_points.mp h₅).1
    rw [hu, Finset.sum_union hd, h₂]
    linarith

/-- Seven dyadic intervals cover [Y/16,8Y). -/
theorem cover {M : ℕ → ℝ} {Y ε : ℝ} {h : ℕ} (hY : 0 < Y) (he : 0 ≤ ε)
    (hdy : ∀ X : ℝ, Y/16 ≤ X → X ≤ 4*Y →
      ∑ u ∈ points X (2*X), M u ≤ X * h * ε) :
    ∑ u ∈ points (Y/16) (8*Y), M u ≤ 8*Y*h*ε := by
  have h₁ : (2:ℝ)^7 * (Y/16) = 8*Y := by ring
  rw [← h₁, mul_assoc]
  apply dyadic (by positivity) (by positivity)
  intro t ht ht'
  rw [h₁] at ht'
  rw [← mul_assoc]
  exact hdy t ht (by linarith)

/-- The i-th aligned block, numbered from zero. -/
def cell (H i : ℕ) : Finset ℕ := Finset.Ioc (i*H) ((i+1)*H)

theorem cell_card (H i : ℕ) : (cell H i).card = H := by
  simp [cell, Nat.add_mul]

theorem cell_disjoint (H : ℕ) {i j : ℕ} (h : i ≠ j) :
    Disjoint (cell H i) (cell H j) := by
  apply Finset.disjoint_left.mpr
  intro n hi hj
  obtain ⟨hi,hi'⟩ := Finset.mem_Ioc.mp hi
  obtain ⟨hj,hj'⟩ := Finset.mem_Ioc.mp hj
  rcases lt_or_gt_of_ne h with h|h
  · exact hj.not_ge (hi'.trans (Nat.mul_le_mul_right H h))
  · exact hi.not_ge (hj'.trans (Nat.mul_le_mul_right H h))

theorem cells (H : ℕ) (s : Finset ℕ) (k : ℕ) :
    Set.PairwiseDisjoint (↑s) (fun i => cell H (i+k)) := by
  intro i _ j _ hij
  exact cell_disjoint H (by omega)

theorem previous {n H : ℕ} (hH : 0 < H) (hn : H < n) :
    n ∈ cell H ((n-1)/H - 1 + 1) := by
  have hdiv : 1 ≤ (n-1)/H := (Nat.le_div_iff_mul_le hH).mpr (by omega)
  rw [Nat.sub_add_cancel hdiv, cell, Finset.mem_Ioc, Nat.add_mul, one_mul]
  constructor
  · have := Nat.div_mul_le_self (n-1) H
    omega
  · have : n-1 < (n-1)/H*H + H := Nat.lt_div_mul_add hH
    omega

theorem inside {n u H i : ℕ} {Y : ℝ} (hY : 32*(H:ℝ) ≤ Y)
    (hn : n ∈ cell H (i+1)) (hn' : Y ≤ (n:ℝ)*8 ∧ (n:ℝ) ≤ Y*8)
    (hu : u ∈ cell H i) : u ∈ points (Y/16) (8*Y) := by
  obtain ⟨hn,hn''⟩ := Finset.mem_Ioc.mp hn
  obtain ⟨hu,hu'⟩ := Finset.mem_Ioc.mp hu
  have h₁ : u < n := hu'.trans_lt hn
  have h₂ : n < u + 2 * H := by
    simp only [Nat.add_mul, one_mul] at hn''
    omega
  have h₃ : (u:ℝ) < n := by exact_mod_cast h₁
  have h₄ : (n:ℝ) < u + 2 * (H:ℝ) := by exact_mod_cast h₂
  rw [mem_points]
  constructor <;> linarith [hn'.1, hn'.2]

theorem on_cell {W : Waves} {f a : Word} {H i u : ℕ} {k M : ℝ}
    (ha : W.Aligned H k a) (hu : u ∈ cell H i)
    (hb : Envelope W f u (3*H) M) :
    ‖∑ n ∈ cell H (i+1), f n * conj (a n) / (n:ℂ)‖ ≤
      (↑((i+1)*H+1):ℝ)⁻¹ * (k * M) := by
  change ‖∑ n ∈ Finset.Ioc ((i+1)*H) ((i+1+1)*H), (f n * conj (a n)) / (n:ℂ)‖ ≤ _
  apply harmonic_sum_le (f := fun n => f n * conj (a n)) (Nat.mul_le_mul_right _ (Nat.le_succ _))
  intro j _ hj'
  change j ≤ (i+1+1)*H at hj'
  obtain ⟨hu,hu'⟩ := Finset.mem_Ioc.mp hu
  have hi : j < u+3*H := by
    simp only [Nat.add_mul, one_mul] at hj'
    omega
  have he : ∑ n ∈ Finset.Ioc ((i+1)*H) j, f n * conj (a n) =
      corr f (cut ((i+1)*H) ((i+1+1)*H) a) (Finset.Ioc ((i+1)*H) j) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hn
    simp only [cut, ite_eq_left (And.intro hl (hr.trans hj'))]
  rw [he]
  exact (ha.read (i+1)).corr_le ha.nonneg fun x hx => hb x hx _ _ (by omega) hi

/-- The averaged bound does not require comparing any individual sliding
maximum with a pointwise envelope on unrelated intervals. -/
theorem Estimate.aligned {W : Waves} {f a : Word} {H : ℕ} {Y ε r k : ℝ}
    (h : Estimate W f Y (3*H) ε) (hH : 0 < H) (hY : 32*(H:ℝ) ≤ Y) (he : 0 ≤ ε)
    (ha : W.Aligned H k a) (hr : r ≤ 3) (hs : InWindow Y r a) :
    ‖ip f a‖ ≤ 384*k*ε := by
  classical
  obtain ⟨M,hm,hb,hdy⟩ := h
  have hy : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have hwin (n : ℕ) (hn : a n ≠ 0) : Y ≤ (n:ℝ)*8 ∧ (n:ℝ) ≤ Y*8 := by
    have ht := hs.mono hy hr n hn
    norm_num at ht
    exact ht
  have hlt (n : ℕ) (hn : a n ≠ 0) : H < n := by
    have h₁ : (H:ℝ) < n := by
      have hp : 0 < (H:ℝ) := by positivity
      linarith [(hwin n hn).1]
    exact_mod_cast h₁
  let T := (show (Function.support a).Finite from hs.finite).toFinset
  have ht (n : ℕ) : n ∈ T ↔ a n ≠ 0 := by simp [T]
  let s := T.image fun n => (n-1)/H - 1
  have hins {i u : ℕ} (hi : i ∈ s) (hu : u ∈ cell H i) :
      u ∈ points (Y/16) (8*Y) := by
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hi
    have hn' := (ht n).mp hn
    exact inside hY (previous hH (hlt n hn')) (hwin n hn') hu
  let b (i : ℕ) := ∑ n ∈ cell H (i+1), f n * conj (a n) / (n:ℂ)
  have hip : ip f a = ∑ i ∈ s, b i := by
    unfold b
    rw [← Finset.sum_biUnion (cells H s 1)]
    refine tsum_eq_sum fun n hn => ?_
    have hz : a n = 0 := by
      by_contra hne
      exact hn (Finset.mem_biUnion.mpr ⟨(n-1)/H - 1,
        Finset.mem_image_of_mem _ ((ht n).mpr hne), previous hH (hlt n hne)⟩)
    simp [hz]
  have hcell (i : ℕ) (hi : i ∈ s) :
      (H:ℝ) * ‖b i‖ ≤ ∑ u ∈ cell H i, (Y/16)⁻¹ * k * M u := by
    have heq : (H:ℝ) * ‖b i‖ = ∑ _ ∈ cell H i, ‖b i‖ := by
      rw [Finset.sum_const, cell_card, nsmul_eq_mul]
    rw [heq]
    refine Finset.sum_le_sum fun u hu => ?_
    have hs' := hins hi hu
    have hlow := (mem_points.mp hs').1
    have hup : (u:ℝ) ≤ (↑((i+1)*H+1):ℝ) := by
      exact_mod_cast (Finset.mem_Ioc.mp hu).2.trans (Nat.le_succ _)
    have hinv : (↑((i+1)*H+1):ℝ)⁻¹ ≤ (Y/16)⁻¹ := by
      simpa only [one_div] using
        one_div_le_one_div_of_le (by positivity : 0 < Y/16) (hlow.trans hup)
    rw [mul_assoc]
    exact (on_cell ha hu (hb u hs')).trans
      (mul_le_mul_of_nonneg_right hinv (mul_nonneg ha.nonneg (hm u)))
  have hsub : s.biUnion (cell H) ⊆ points (Y/16) (8*Y) := by
    intro u hu
    obtain ⟨i,hi,hu⟩ := Finset.mem_biUnion.mp hu
    exact hins hi hu
  have hpair : Set.PairwiseDisjoint (↑s) (cell H) := cells H s 0
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (H:ℝ))
  have hk := ha.nonneg
  calc
    _ ≤ (H:ℝ) * ∑ i ∈ s, ‖b i‖ := by
      rw [hip]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ∑ i ∈ s, ∑ u ∈ cell H i, (Y/16)⁻¹ * k * M u := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hcell
    _ = (Y/16)⁻¹ * k * ∑ u ∈ s.biUnion (cell H), M u := by
      rw [← Finset.sum_biUnion hpair, Finset.mul_sum]
    _ ≤ (Y/16)⁻¹ * k * (8*Y*(↑(3*H):ℝ)*ε) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hm u)).trans
        (cover hy he hdy)
    _ = _ := by
      push_cast
      field_simp
      ring

end Sliding
end Chowla.Levels.Harmonic
end
end

-- Chowla.Levels.Best
/-! # The support-restricted supremum used at the last block length -/

noncomputable section
noncomputable section

open scoped ComplexConjugate

namespace Chowla.Levels

variable {W : Waves} {f a : Word} {H : ℕ} {k : ℝ}

/-- Intersecting a test with a subinterval is free on every block. -/
theorem Waves.Aligned.cut_mem (h : W.Aligned H k a) (l r : ℕ) :
    W.Aligned H k (cut l r a) where
  nonneg := h.nonneg
  at_zero := by simp [cut]
  read i := by
    have he : cut (i*H) ((i+1)*H) (cut l r a) =
        cut l r (cut (i*H) ((i+1)*H) a) := by
      funext n
      simp only [cut]
      split_ifs <;> rfl
    rw [he]
    exact (h.read i).restrict l r

/-- Restriction to any other block length h ≤ mH multiplies cost by
at most m+1, including when an old endpoint lies inside a new block. -/
theorem Waves.Aligned.realign (ha : W.Aligned H k a) (hH : 0 < H) {h m : ℕ}
    (hsize : h ≤ m*H) :
    W.Aligned h (((m+1:ℕ):ℝ)*k) a := by
  have hd : dilate 1 a = a := by funext n; simp [dilate]
  simpa only [hd] using
    ha.dilation hH (by norm_num : 0 < 1) (show 1*h ≤ m*H by simpa using hsize)

namespace Harmonic

/-- Real correlations attained by aligned tests of cost one. -/
def values (W : Waves) (f : Word) (Z : ℝ) (H : ℕ) (r : ℝ) : Set ℝ :=
  {x | ∃ a : Word, InWindow Z r a ∧ W.Aligned H 1 a ∧ (ip f a).re = x}

/-- The quantity b_f(Z,H,r). -/
def best (W : Waves) (f : Word) (Z : ℝ) (H : ℕ) (r : ℝ) : ℝ :=
  sSup (values W f Z H r)

variable {Z r v : ℝ}

theorem values_zero : (0:ℝ) ∈ values W f Z H r := by
  refine ⟨0, fun n hn => (hn rfl).elim,
    (Waves.Aligned.zero W H).mono zero_le_one, ?_⟩
  simp [ip]

theorem values_bdd (hH : 0 < H) : BddAbove (values W f Z H r) := by
  let S := Finset.Iic ⌈Z * (2:ℝ)^r⌉₊
  refine ⟨∑ n ∈ S, ‖f n‖ / (n:ℝ), ?_⟩
  rintro x ⟨b,hb,hc,rfl⟩
  have he : ip f b = ∑ n ∈ S, f n * conj (b n) / (n:ℂ) := by
    refine tsum_eq_sum fun n hn => ?_
    have hz : b n = 0 := by
      by_contra hne
      apply hn
      apply Finset.mem_Iic.mpr
      exact_mod_cast ((hb n hne).2.trans (Nat.le_ceil _))
    simp [hz]
  exact (Complex.re_le_norm _).trans <| he ▸ by
    refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun n _ => ?_
    rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg _) (hc.bound hH n)) (by positivity)

theorem best_le (h : ∀ a : Word, InWindow Z r a → W.Aligned H 1 a → (ip f a).re ≤ v) :
    best W f Z H r ≤ v := by
  apply csSup_le ⟨0,values_zero⟩
  rintro x ⟨a,ha,hk,rfl⟩
  exact h a ha hk

theorem exists_gt_of_lt_best (h : v < best W f Z H r) :
    ∃ a : Word, InWindow Z r a ∧ W.Aligned H 1 a ∧ v < (ip f a).re := by
  by_contra! hn
  exact h.not_ge (best_le hn)

theorem ip_le_best (hH : 0 < H) (ha : InWindow Z r a) (hc : W.Aligned H 1 a) :
    (ip f a).re ≤ best W f Z H r :=
  le_csSup (values_bdd hH) ⟨a,ha,hc,rfl⟩

theorem best_nonneg (hH : 0 < H) : 0 ≤ best W f Z H r :=
  le_csSup (values_bdd hH) values_zero

theorem ip_real_smul (f a : Word) (t : ℝ) : ip f (t • a) = t • ip f a := by
  unfold ip
  rw [Complex.real_smul, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

theorem ip_le_cost_mul_best (hH : 0 < H) (ha : InWindow Z r a)
    (hc : W.Aligned H k a) : (ip f a).re ≤ k * best W f Z H r := by
  rcases hc.nonneg.eq_or_lt with h|h
  · have hz : a = 0 := by
      funext n
      exact norm_le_zero_iff.mp ((hc.bound hH n).trans_eq h.symm)
    simp [hz,← h,ip]
  · have hk := hc.scale (inv_nonneg.mpr h.le)
    rw [inv_mul_cancel₀ h.ne'] at hk
    have hi := ip_le_best (f := f) hH (ha.scale k⁻¹) hk
    rw [ip_real_smul, Complex.smul_re, smul_eq_mul] at hi
    exact (inv_mul_le_iff₀ h).mp hi

theorem abs_re_ip_le_cost_mul_best (hH : 0 < H) (ha : InWindow Z r a)
    (hc : W.Aligned H k a) : |(ip f a).re| ≤ k * best W f Z H r := by
  have hn : InWindow Z r (-a) := by simpa using ha.scale (-1)
  have hi := ip_le_cost_mul_best (f := f) hH hn hc.neg
  have he : ip f (-a) = -ip f a := by simpa using ip_real_smul f a (-1)
  rw [he,Complex.neg_re] at hi
  exact abs_le.mpr ⟨neg_le.mp hi, ip_le_cost_mul_best hH ha hc⟩

end Harmonic
end Chowla.Levels
end
end

-- Chowla.Levels.Cross
/-! # Crossing the two bands through the common upper length

The ordered-prime recurrence holds for the entire complex pairing.
The underlying substitution also identifies the two doubly marked
pairings in the preceding ladder, with different lower lengths.
-/

noncomputable section
noncomputable section
open Function
open scoped ComplexConjugate

namespace Chowla.Levels.Harmonic
open Band

/-- The operator adjoint to lowering in harmonic weights. -/
def transport (P : Finset ℕ) (f : Word) (n : ℕ) : ℂ :=
  ∑ p ∈ P, if p ∣ n then -(mass P:ℂ)⁻¹ * f (n/p) else 0

private theorem transport_term (P : Finset ℕ) {p : ℕ} (hp : 0 < p) (f a : Word) :
    (∑' n : ℕ, (if p ∣ n then -(mass P:ℂ)⁻¹ * f (n/p) else 0) *
      conj (a n) / (n:ℂ)) =
      ∑' n : ℕ, f n * conj ((-weight P p) • a (p*n)) / (n:ℂ) := by
  let g (n : ℕ) := (if p ∣ n then -(mass P:ℂ)⁻¹ * f (n/p) else 0) *
    conj (a n) / (n:ℂ)
  have hinj : Injective (fun m : ℕ => p*m) := fun _ _ e => Nat.mul_left_cancel hp e
  have hs : support g ⊆ Set.range (fun m : ℕ => p*m) := by
    intro n hn
    by_cases hd : p ∣ n
    · obtain ⟨m,rfl⟩ := hd
      exact ⟨m,rfl⟩
    · exact (hn (by simp [g,hd])).elim
  rw [← hinj.tsum_eq hs]
  refine tsum_congr fun n => ?_
  simp only [g,dvd_mul_right,↓reduceIte,Nat.mul_div_cancel_left n hp,Nat.cast_mul,
    Complex.real_smul,map_mul,Complex.conj_ofReal,weight,div_eq_mul_inv,mul_inv_rev]
  push_cast
  ring

theorem ip_summable (f : Word) {a : Word} (ha : HasFiniteSupport a) :
    Summable fun n : ℕ => f n * conj (a n) / (n:ℂ) := by
  apply summable_of_hasFiniteSupport
  refine Set.Finite.subset ha fun n hn => ?_
  intro hz
  exact hn (by simp [hz])

variable {P Q : Finset ℕ} {a f : Word}

theorem ip_transport (hp : ∀ p ∈ P, Nat.Prime p) (ha : HasFiniteSupport a) :
    ip (transport P f) a = ip f (U P a) := by
  let g (p n : ℕ) := if p ∣ n then -(mass P:ℂ)⁻¹ * f (n/p) else 0
  have hl (p : ℕ) (_ : p ∈ P) :
      Summable fun n : ℕ => g p n * conj (a n) / (n:ℂ) := ip_summable (g p) ha
  have hr (p : ℕ) (hmem : p ∈ P) :
      Summable fun n : ℕ => f n * conj ((-weight P p) • a (p*n)) / (n:ℂ) := by
    have hinj : Injective (fun n : ℕ => p*n) := fun _ _ e => Nat.mul_left_cancel (hp p hmem).pos e
    have hfin : HasFiniteSupport fun n : ℕ => (-weight P p) • a (p*n) :=
      HasFiniteSupport.smul_right (fun _ => -weight P p) (ha.fun_comp_of_injective hinj)
    exact ip_summable f hfin
  calc
    _ = ∑' n : ℕ, ∑ p ∈ P, g p n * conj (a n) / (n:ℂ) := by
      refine tsum_congr fun n => ?_
      simp only [g,transport,Finset.sum_mul,Finset.sum_div]
    _ = ∑ p ∈ P, ∑' n : ℕ, g p n * conj (a n) / (n:ℂ) :=
      Summable.tsum_finsetSum hl
    _ = ∑ p ∈ P, ∑' n : ℕ, f n * conj ((-weight P p) • a (p*n)) / (n:ℂ) :=
      Finset.sum_congr rfl fun p hm => transport_term P (hp p hm).pos f a
    _ = ∑' n : ℕ, ∑ p ∈ P, f n * conj ((-weight P p) • a (p*n)) / (n:ℂ) :=
      (Summable.tsum_finsetSum hr).symm
    _ = _ := by
      refine tsum_congr fun n => ?_
      simp only [U,map_sum,Finset.mul_sum,Finset.sum_div]

/-- Full complex version of the exact ordered-prime recurrence. -/
theorem ip_recurrence (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hd : Disjoint P Q) (j : ℕ) (ha : HasFiniteSupport a) :
    ip (fun n => (F P (mark Q) (j+1) n : ℂ)) a =
      ip (fun n => (F P (mark Q) j n : ℂ)) (U P a) := by
  rw [← ip_transport hp ha]
  congr 1
  funext n
  rw [F_succ hp (fun _ hm => mark_mul hp hq hd hm), Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split <;> simp

/-- A single mark can be moved onto any sign-changing sequence. -/
theorem ip_mark (hp : ∀ p ∈ P, Nat.Prime p) (ha : HasFiniteSupport a)
    (hf : ∀ p ∈ P, ∀ n, f (p*n) = -f n) :
    ip (fun n => f n * (mark P n : ℂ)) a = ip f (U P a) := by
  rw [← ip_transport hp ha]
  congr 1
  funext n
  simp only [mark,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_sum,
    Finset.mul_sum,transport]
  refine Finset.sum_congr rfl fun p hm => ?_
  by_cases hd : p ∣ n
  · rw [ite_eq_left hd,ite_eq_left hd]
    obtain ⟨m,rfl⟩ := hd
    rw [hf p hm,Nat.mul_div_cancel_left m (hp p hm).pos]
    push_cast
    ring
  · simp [hd]

/-- Different lower levels have the same doubly marked pairing. -/
theorem ip_two_marks (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hd : Disjoint P Q) (ha : HasFiniteSupport a)
    (hf : ∀ p ∈ P, ∀ n, f (p*n) = -f n) (hf' : ∀ q ∈ Q, ∀ n, f (q*n) = -f n) :
    ip (fun n => f n * (mark Q n:ℂ)) (U P a) =
      ip (fun n => f n * (mark P n:ℂ)) (U Q a) := by
  have h₁ : ∀ p ∈ P, ∀ n, f (p*n) * (mark Q (p*n):ℂ) = -(f n * mark Q n) := by
    intro p hm n
    rw [mark_mul hp hq hd hm n, hf p hm, neg_mul]
  have h₂ : ∀ p ∈ Q, ∀ n, f (p*n) * (mark P (p*n):ℂ) = -(f n * mark P n) := by
    intro p hm n
    rw [mark_mul hq hp hd.symm hm n, hf' p hm, neg_mul]
  rw [← ip_mark hp ha h₁, ← ip_mark hq ha h₂]
  congr 1
  funext n
  ring

theorem ip_mark_diff (P : Finset ℕ) (ha : HasFiniteSupport a) :
    ip (fun n => f n * ((mark P n:ℂ)-1)) a =
      ip (fun n => f n * (mark P n:ℂ)) a - ip f a := by
  unfold ip
  rw [← (ip_summable (fun n => f n * (mark P n:ℂ)) ha).tsum_sub (ip_summable f ha)]
  refine tsum_congr fun n => ?_
  ring

/-- Geometric data for one step, allowing two different lower lengths
with the same upper length. -/
structure Edge (P : Finset ℕ) (X Y : ℝ) (h N : ℕ) (ξ : ℝ) : Prop where
  prime : ∀ p ∈ P, Nat.Prime p
  nonempty : P.Nonempty
  center_pos : 0 < X
  upper_pos : 0 < N
  width : 0 ≤ ξ
  size : ∀ p ∈ P, p*h ≤ 2*N
  range : ∀ p ∈ P, Y ≤ (p:ℝ) * X ∧ (p:ℝ) * X ≤ Y * (2:ℝ)^ξ

variable {W : Waves} {X X' Y ξ k r ε : ℝ} {h h' N : ℕ}

theorem Edge.of_band {B : ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (hne : P.Nonempty)
    (hx : 0 < X) (hh : 0 < h) (hB : 0 < B) (hY : Y = (B:ℝ)*X) (hN : N = B*h)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1)
    (hb : ∀ p ∈ P, (B:ℝ) ≤ p ∧ (p:ℝ) ≤ (B:ℝ) * (2:ℝ)^ξ) :
    Edge P X Y h N ξ where
  prime := hp
  nonempty := hne
  center_pos := hx
  upper_pos := by rw [hN]; positivity
  width := hξ
  size := by
    intro p hm
    have he : (2:ℝ)^ξ ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hξ'
    have hle := (hb p hm).2.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
    rw [mul_comm] at hle
    have hsize : p ≤ 2*B := by exact_mod_cast hle
    rw [hN,← mul_assoc]
    exact Nat.mul_le_mul_right h hsize
  range := by
    intro p hm
    rw [hY]
    exact ⟨mul_le_mul_of_nonneg_right (hb p hm).1 hx.le,
      (mul_le_mul_of_nonneg_right (hb p hm).2 hx.le).trans_eq (by ring)⟩

theorem Edge.lower (H : Edge P X Y h N ξ)
    (hs : InWindow Y r a) (ha : W.Aligned N k a) :
    InWindow X (r+ξ) (U P a) ∧ W.Aligned h (3*k) (U P a) := by
  refine ⟨hs.lower H.prime H.range H.center_pos H.width, ?_⟩
  rw [← lowerAverage_band]
  exact ha.lower_three H.upper_pos (fun _ _ => weight_nonneg _ _)
    (sum_weight H.prime H.nonempty) (fun p hm => ⟨(H.prime p hm).pos,H.size p hm⟩)

/-- A single mark-removal hypothesis on the specified lower level. -/
def Removes (W : Waves) (f : Word) (P : Finset ℕ) (X : ℝ) (h : ℕ) (ε : ℝ) : Prop :=
  ∀ {a : Word} {k : ℝ}, 1 ≤ k → InWindow X 4 a → W.Aligned h k a →
    ‖ip (fun n => f n * ((mark P n:ℂ) - 1)) a‖ ≤ k * ε

/-- The matching estimate from the two cross-removals. The main terms
agree exactly. Each error costs at most three times the upper cost. -/
theorem matching (H : Edge P X Y h N ξ) (H' : Edge Q X' Y h' N ξ)
    (hd : Disjoint P Q) (hf : ∀ p ∈ P, ∀ n, f (p*n) = -f n)
    (hf' : ∀ q ∈ Q, ∀ n, f (q*n) = -f n)
    (h₁ : Removes W f Q X h ε) (h₂ : Removes W f P X' h' ε)
    (hr : r+ξ ≤ 4) (hk : 1 ≤ k) (hs : InWindow Y r a) (ha : W.Aligned N k a) :
    ‖ip f (U P a) - ip f (U Q a)‖ ≤ 6*k*ε := by
  obtain ⟨hu,hc⟩ := H.lower hs ha
  obtain ⟨hu',hc'⟩ := H'.lower hs ha
  have hb := h₁ (by linarith : 1 ≤ 3*k) (hu.mono H.center_pos hr) hc
  have hb' := h₂ (by linarith : 1 ≤ 3*k) (hu'.mono H'.center_pos hr) hc'
  rw [ip_mark_diff Q hu.finite,ip_two_marks H.prime H'.prime hd hs.finite hf hf',
    norm_sub_rev] at hb
  rw [ip_mark_diff P hu'.finite] at hb'
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hb hb').trans_eq (by ring))

end Chowla.Levels.Harmonic
end
end

-- Chowla.Levels.Bands
/-! # Averaging and selecting disjoint prime bands in §A.17

The same exact identity handles selection in the first prime range and
the upper bound on averaging over the second range.
-/

noncomputable section
noncomputable section
open Function
open scoped ComplexConjugate

namespace Chowla.Levels.Harmonic
open Band

variable {ι : Type*}

/-- A decomposition with positive reciprocal mass in each band. -/
structure Partition (A : Finset ℕ) (s : Finset ι) (P : ι → Finset ℕ) : Prop where
  nonempty : s.Nonempty
  disjoint : Set.PairwiseDisjoint (↑s) P
  cover : s.biUnion P = A
  positive : ∀ i ∈ s, 0 < mass (P i)

/-- Harmonic pairing after inserting one normalized prime-divisor mark. -/
def marked (P : Finset ℕ) (f : ℕ → ℝ) (a : ℕ → ℂ) : ℂ :=
  ip (fun n => ((f n * mark P n : ℝ) : ℂ)) a

namespace Partition

variable {A : Finset ℕ} {s : Finset ι} {P : ι → Finset ℕ}
variable (H : Partition A s P)
include H

theorem mass_eq : mass A = ∑ i ∈ s, mass (P i) := by
  unfold mass
  rw [← H.cover, Finset.sum_biUnion H.disjoint]

theorem mass_positive : 0 < mass A := by
  rw [H.mass_eq]
  exact Finset.sum_pos H.positive H.nonempty

theorem mark_eq (n : ℕ) :
    mass A * mark A n = ∑ i ∈ s, mass (P i) * mark (P i) n := by
  unfold mark
  rw [← mul_assoc, mul_inv_cancel₀ H.mass_positive.ne', one_mul, ← H.cover,
    Finset.sum_biUnion H.disjoint]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← mul_assoc, mul_inv_cancel₀ (H.positive i hi).ne', one_mul]

theorem marked_eq (f : ℕ → ℝ) {a : ℕ → ℂ} (ha : HasFiniteSupport a) :
    (mass A:ℂ) * marked A f a = ∑ i ∈ s, (mass (P i):ℂ) * marked (P i) f a := by
  classical
  let S := (show (support a).Finite from ha).toFinset
  have hs (n : ℕ) (hn : n ∉ S) : a n = 0 := by simpa [S] using hn
  have hf (R : Finset ℕ) : marked R f a =
      ∑ n ∈ S, ((f n * mark R n : ℝ) : ℂ) * conj (a n) / (n:ℂ) :=
    tsum_eq_sum fun n hn => by simp [hs n hn]
  simp_rw [hf, Finset.mul_sum]
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun n _ => ?_
  have he := congrArg Complex.ofReal (H.mark_eq n)
  simp only [Complex.ofReal_mul, Complex.ofReal_sum] at he
  calc
    _ = (f n:ℂ) * ((mass A : ℂ) * mark A n) * conj (a n) / (n:ℂ) := by push_cast; ring
    _ = _ := by
      rw [he, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring

/-- Selection of a single band whenever the merged real pairing is large. -/
theorem select (f : ℕ → ℝ) {a : ℕ → ℂ} (ha : HasFiniteSupport a) {u : ℝ}
    (hu : u ≤ (marked A f a).re) : ∃ i ∈ s, u ≤ (marked (P i) f a).re := by
  by_contra! hn
  have he := congrArg Complex.re (H.marked_eq f ha)
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at he
  have hb : mass A * u ≤ ∑ i ∈ s, mass (P i) * (marked (P i) f a).re :=
    (mul_le_mul_of_nonneg_left hu H.mass_positive.le).trans_eq he
  rw [H.mass_eq, Finset.sum_mul] at hb
  exact (not_lt_of_ge hb) (Finset.sum_lt_sum_of_nonempty H.nonempty
    fun i hi => mul_lt_mul_of_pos_left (hn i hi) (H.positive i hi))

/-- An upper bound uniform over the bands passes to their merged pairing. -/
theorem merge (f : ℕ → ℝ) {a : ℕ → ℂ} (ha : HasFiniteSupport a) {u : ℝ}
    (hu : ∀ i ∈ s, ‖marked (P i) f a‖ ≤ u) : ‖marked A f a‖ ≤ u := by
  apply le_of_mul_le_mul_left _ H.mass_positive
  calc
    _ = ‖(mass A:ℂ) * marked A f a‖ := by
      rw [norm_mul, Complex.norm_of_nonneg H.mass_positive.le]
    _ ≤ ∑ i ∈ s, ‖(mass (P i):ℂ) * marked (P i) f a‖ := by
      rw [H.marked_eq f ha]
      exact norm_sum_le _ _
    _ ≤ ∑ i ∈ s, mass (P i) * u := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_mul, Complex.norm_of_nonneg (H.positive i hi).le]
      exact mul_le_mul_of_nonneg_left (hu i hi) (H.positive i hi).le
    _ = _ := by rw [H.mass_eq, Finset.sum_mul]

omit H in
private theorem marked_F (Q P : Finset ℕ) (j : ℕ) (a : ℕ → ℂ) :
    marked Q (fun n => L n * ν P j n) a =
      ip (fun n => (F P (mark Q) j n : ℂ)) a := by
  unfold marked F
  congr 1
  funext n
  push_cast
  ring

/-- The averaging step at the terminal level with the repeated first-band mark. -/
theorem merge_terminal (Q : Finset ℕ) (J : ℕ) {a : ℕ → ℂ}
    (ha : HasFiniteSupport a) {u : ℝ}
    (hu : ∀ i ∈ s, ‖ip (fun n => (F Q (mark (P i)) J n : ℂ)) a‖ ≤ u) :
    ‖ip (fun n => (F Q (mark A) J n : ℂ)) a‖ ≤ u := by
  rw [← marked_F]
  apply H.merge _ ha
  intro i hi
  rw [marked_F]
  exact hu i hi

/-- Contradict the initial merged-band pairing before any band is selected.
The costs on upper blocks and the lower edges can vary with the band. -/
theorem initial {Q : Finset ℕ} {cost : ι → Cost} {B : ι → ℝ} {J : ℕ} {Z δ z R C : ℝ}
    (hcost : ∀ i ∈ s, CostRules (cost i) (P i))
    (hrange : ∀ i ∈ s, Ranges (P i) Q Z (B i) δ)
    (hlocal : ∀ i ∈ s, LocalEstimates (cost i) (P i) Q J Z (B i) δ z R C)
    (hJ : 2 ≤ J) (hδ : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / δ)
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R) (hC : C ≤ 1 / δ)
    {d : ℕ → ℂ} (hd : InWindow Z 2 d) (hk : ∀ i ∈ s, cost i 1 1 d) :
    (ip (fun n => ((L n * mark A n * mark Q n : ℝ) : ℂ)) d).re < δ / 2 := by
  by_contra! hv
  have hsel : δ / 2 ≤ (marked A (fun n => L n * mark Q n) d).re := by
    convert hv using 3
    unfold marked
    congr 1
    funext n
    push_cast
    ring
  obtain ⟨i,hi,hb⟩ := H.select _ hd.finite hsel
  exact (not_lt_of_ge hb)
    ((hlocal i hi).initial_re (hcost i hi) (hrange i hi) hJ hδ hz hR hC hd (hk i hi))

end Partition
end Chowla.Levels.Harmonic
end
end

-- Chowla.Levels.Final
/-! # Applying the finite walk to aligned blocks

This file packages §§A.17–18 at the natural block lengths. The only
analytic hypotheses of Partition.last_length are the raising estimate
and a sliding estimate for each pair of single bands. Tests are words
in the closed convex hull of a fixed family of atoms on each block.
-/

noncomputable section
noncomputable section

namespace Chowla.Levels.Harmonic
open Band

/-- The §A.5 estimate with lower block length H B^j and support centered
at Z B^j. The index j here starts at zero, so the walk level is j+1. -/
def Raising (W : Waves) (P : Finset ℕ) (J H B : ℕ) (Z δ z : ℝ) : Prop :=
  ∀ (j : ℕ), j+1 < J → ∀ {r k : ℝ} {a : Word},
    1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) →
    InWindow (Z * (B:ℝ)^j) r a → W.Aligned (H * B^j) k a →
    ∃ c : Word, InWindow (Z * (B:ℝ)^(j+1)) (r + 2 * δ^10) c ∧
      W.Aligned (H * B^(j+1)) (2*k) c ∧
      |size c ^ 2 - size (U P a) ^ 2| +
      ‖ip a (U P c) - ((size (U P a) ^ 2 : ℝ) : ℂ)‖ +
      max 0 (size (U P c) ^ 2 - size (U P a) ^ 2) ≤ Real.exp (-z / 2)

/-- A single-band §A.16 bound after passing to aligned tests and harmonic
weights. The integer J counts all first-band primes, with repetitions. -/
def Terminal (W : Waves) (P Q : Finset ℕ) (J H B : ℕ) (Z z R C : ℝ) : Prop :=
  ∀ {r k : ℝ} {a : Word}, 1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) →
    InWindow (Z * (B:ℝ)^(J-1)) r a → W.Aligned (H * B^(J-1)) k a →
    ‖ip (fun n => (F P (mark Q) J n : ℂ)) a‖ ≤ C * Real.exp (-Real.sqrt R)

variable {ι κ : Type*} {A Q : Finset ℕ} {s : Finset ι} {t : Finset κ}
variable {P : ι → Finset ℕ} {Qs : κ → Finset ℕ}
variable {W : Waves} {J H : ℕ} {Z δ z R C : ℝ}

theorem Partition.localEstimates (hQ : Partition Q t Qs)
    {D : Finset ℕ} {B : ℕ} (hB : 0 < B) (hJ : 2 ≤ J)
    (hraise : Raising W D J H B Z δ z)
    (hend : ∀ l ∈ t, Terminal W D (Qs l) J H B Z z R C) :
    LocalEstimates (W.levelCost H B) D Q J Z B δ z R C where
  raise := by
    intro j r k a hj hj' hr hr' hk hk' ha hka
    cases j with
    | zero => omega
    | succ j =>
      have hb : 0 < (B:ℝ) := by exact_mod_cast hB
      rw [center_succ hb] at ha
      rw [center_succ hb]
      exact hraise j hj' hr hr' hk hk' ha hka
  terminal := by
    intro r k a hr hr' hk hk' ha hka _
    have hb : 0 < (B:ℝ) := by exact_mod_cast hB
    have hsub : J-1+1 = J := Nat.sub_add_cancel (by omega)
    have hc : center Z B J = Z * (B:ℝ)^(J-1) := by
      conv_lhs => rw [← hsub]
      rw [center_succ hb]
    have hc' : W.Aligned (H * B^(J-1)) k a := by
      rw [← hsub] at hka
      exact hka
    rw [hc] at ha
    exact hQ.merge_terminal D J ha.finite fun l hl => hend l hl hr hr' hk hk' ha hc'

theorem Partition.band_subset (h : Partition A s P) {i : ι} (hi : i ∈ s) : P i ⊆ A := by
  rw [← h.cover]
  exact fun p hp => Finset.mem_biUnion.mpr ⟨i,hi,hp⟩

theorem Partition.band_nonempty (h : Partition A s P) {i : ι} (hi : i ∈ s) :
    (P i).Nonempty := by
  have hm := h.positive i hi
  by_contra he
  simp [Finset.not_nonempty_iff_eq_empty.mp he, mass] at hm

/-- The marked test at the last length cannot have a large real pairing.
The two partitions may be unequal in cardinality, mass, and index type. -/
theorem Partition.initial_aligned (hfirst : Partition A s P) (hsecond : Partition Q t Qs)
    {B : ι → ℕ} (hH : 0 < H) (hZ : 0 < Z)
    (hA : ∀ p ∈ A, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hdis : Disjoint A Q) (hmass : 2 ≤ mass Q)
    (hB : ∀ i ∈ s, 0 < B i)
    (hband : ∀ i ∈ s, ∀ p ∈ P i, (B i:ℝ) ≤ p ∧ (p:ℝ) ≤ (B i:ℝ) * (2:ℝ)^(δ^10))
    (hraise : ∀ i ∈ s, Raising W (P i) J H (B i) Z δ z)
    (hend : ∀ i ∈ s, ∀ l ∈ t, Terminal W (P i) (Qs l) J H (B i) Z z R C)
    (hJ : 2 ≤ J) (hδ : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / δ)
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R) (hC : C ≤ 1 / δ)
    {d : Word} (hd : InWindow Z 2 d) (hk : W.Aligned H 1 d) :
    (ip (fun n => ((L n * mark A n * mark Q n : ℝ) : ℂ)) d).re < δ / 2 := by
  have hlarge : Large J (1/δ) := ⟨hJ,hδ⟩
  have hpos : 0 < δ := by
    simpa only [schedule, one_div, inv_inv] using hlarge.regular.delta_pos
  have hsmall : δ ≤ 1 / 200 := by
    simpa only [schedule, one_div, inv_inv] using hlarge.regular.delta_small
  have he : (2:ℝ) ^ (δ^10) ≤ 2 := by
    have hpow : δ^10 ≤ 1 := pow_le_one₀ hpos.le (by linarith)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hpow
  have hp (i : ι) (hi : i ∈ s) (p : ℕ) (hp : p ∈ P i) : Nat.Prime p :=
    hA p (hfirst.band_subset hi hp)
  refine hfirst.initial (Q := Q) (cost := fun i => W.levelCost H (B i))
    (B := fun i => (B i:ℝ)) ?_ ?_
    (fun i hi => hsecond.localEstimates (hB i hi) hJ (hraise i hi) (hend i hi))
    hJ hδ hz hR hC hd ?_
  · intro i hi
    refine W.levelCost_rules hH (hB i hi) (hp i hi) (hfirst.band_nonempty hi) ?_
    intro p hmem
    have hupper := (hband i hi p hmem).2.trans
      (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
    rw [mul_comm] at hupper
    exact_mod_cast hupper
  · intro i hi
    exact ⟨hp i hi,hQ,Disjoint.mono_left (hfirst.band_subset hi) hdis,hmass,
      hZ,by exact_mod_cast hB i hi,hband i hi⟩
  · intro i hi
    simpa only [Waves.levelCost, pow_zero, mul_one] using hk

/-- Convert the sliding estimate on individual waves into the terminal
bound for every admissible aligned test, including the full cost loss. -/
theorem terminal_of_sliding {D E : Finset ℕ} {B : ℕ} {ε : ℝ}
    (hH : 0 < H) (hB : 0 < B)
    (hY : 32*(↑(H*B^(J-1)):ℝ) ≤ Z * (B:ℝ)^(J-1))
    (he : 0 ≤ ε) (hε : 384 * Real.exp (Real.sqrt z) * ε ≤ C * Real.exp (-Real.sqrt R))
    (hs : Sliding.Estimate W (fun n => (F D (mark E) J n : ℂ))
      (Z * (B:ℝ)^(J-1)) (3*(H*B^(J-1))) ε) :
    Terminal W D E J H B Z z R C := by
  intro r k a _ hr _ hk ha hka
  exact (hs.aligned (by positivity) hY he hka hr ha).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) he).trans hε)

/-- A uniform power saving in the first band absorbs the exponential
cost and gives the required high-level decay. -/
theorem terminal_of_power {D E : Finset ℕ} {B : ℕ} {η : ℝ}
    (hH : 0 < H) (hB : 0 < B) (hZ : 32*(H:ℝ) ≤ Z) (hC : 0 ≤ C)
    (hR : z ≤ R) (hp : 2*Real.sqrt R ≤ η * Real.log (B:ℝ))
    (hs : Sliding.Estimate W (fun n => (F D (mark E) J n : ℂ))
      (Z * (B:ℝ)^(J-1)) (3*(H*B^(J-1))) (C * (B:ℝ)^(-η))) :
    Terminal W D E J H B Z z R (384*C) := by
  have hb : 0 < (B:ℝ) := by exact_mod_cast hB
  refine @terminal_of_sliding W J H Z z R (384*C) D E B (C * (B:ℝ)^(-η))
    hH hB ?_ (by positivity) ?_ hs
  · push_cast
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hZ (by positivity)
  · have he : Real.sqrt z + Real.log (B:ℝ) * -η ≤ -Real.sqrt R := by
      linarith [Real.sqrt_le_sqrt hR]
    rw [Real.rpow_def_of_pos hb]
    calc
      _ = 384 * C * Real.exp (Real.sqrt z + Real.log (B:ℝ) * -η) := by
        rw [Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)

/-- Finite contradiction at the last length. The hypotheses on the
marked sequence are sliding bounds for single waves on dyadic ranges.
There are no convex-hull, truncated-summation or terminal-bound assumptions. -/
theorem Partition.last_length (hfirst : Partition A s P) (hsecond : Partition Q t Qs)
    {B : ι → ℕ} {η : ℝ} (hH : 0 < H) (hZ : 32*(H:ℝ) ≤ Z)
    (hA : ∀ p ∈ A, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hdis : Disjoint A Q) (hmass : 2 ≤ mass Q)
    (hB : ∀ i ∈ s, 0 < B i)
    (hband : ∀ i ∈ s, ∀ p ∈ P i, (B i:ℝ) ≤ p ∧ (p:ℝ) ≤ (B i:ℝ) * (2:ℝ)^(δ^10))
    (hraise : ∀ i ∈ s, Raising W (P i) J H (B i) Z δ z)
    (hslide : ∀ i ∈ s, ∀ l ∈ t, Sliding.Estimate W
      (fun n => (F (P i) (mark (Qs l)) J n : ℂ))
      (Z * (B i:ℝ)^(J-1)) (3*(H*B i^(J-1))) (C * (B i:ℝ)^(-η)))
    (hJ : 2 ≤ J) (hδ : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / δ)
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R)
    (hC : 0 ≤ C) (hc : 384*C ≤ 1 / δ)
    (hp : ∀ i ∈ s, 2*Real.sqrt R ≤ η * Real.log (B i:ℝ)) :
    best W (fun n => ((L n * mark A n * mark Q n : ℝ) : ℂ)) Z H 2 < δ := by
  have hy : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  have hlarge : Large J (1/δ) := ⟨hJ,hδ⟩
  have hpos : 0 < δ := by
    simpa only [schedule, one_div, inv_inv] using hlarge.regular.delta_pos
  refine lt_of_le_of_lt (best_le ?_) (show δ/2 < δ by linarith)
  intro d hd hk
  exact (hfirst.initial_aligned hsecond hH hy hA hQ hdis hmass hB hband hraise
    (fun i hi l hl => terminal_of_power hH (hB i hi) hZ hC hR (hp i hi) (hslide i hi l hl))
    hJ hδ hz hR hc hd hk).le

end Chowla.Levels.Harmonic
end
end

-- Chowla.Raising.Inputs
/-! # Wave inputs for a single raising step

The wave set can be given on all integer arguments. Restricting to the
naturals supplies the class used by `Levels.Waves`. The two quantitative
inputs are a finite net for individual waves and approximation of averages
of prime progressions by words of the same cost.
-/

noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Raise

open Levels Entropy.Row

/-- An integer-indexed family, allowing interval restrictions and positive
affine reparametrization, including translations of either sign. -/
structure IntegerWaves where
  atoms : Set (ℤ → ℂ)
  zero : (0 : ℤ → ℂ) ∈ atoms
  neg {a : ℤ → ℂ} : a ∈ atoms → -a ∈ atoms
  restrict {a : ℤ → ℂ} (l u : ℤ) : a ∈ atoms →
    (fun n => if l < n ∧ n ≤ u then a n else 0) ∈ atoms
  affine {a : ℤ → ℂ} (u : ℤ) (p : ℕ) : 0 < p → a ∈ atoms →
    (fun n => a (u + p * n)) ∈ atoms
  bound {a : ℤ → ℂ} : a ∈ atoms → ∀ n, ‖a n‖ ≤ 1

/-- Restrict the integer-indexed family to the coordinate set of the walk. -/
def IntegerWaves.toWaves (W : IntegerWaves) : Waves where
  atoms := {a | ∃ b ∈ W.atoms, a = fun n : ℕ => b n}
  zero := ⟨0, W.zero, rfl⟩
  neg := by
    rintro a ⟨b,hb,rfl⟩
    exact ⟨-b, W.neg hb, rfl⟩
  restrict := by
    rintro a l u ⟨b,hb,rfl⟩
    refine ⟨_, W.restrict l u hb, ?_⟩
    funext n
    simp [cut]
  dilate_mem := by
    rintro a p hp ⟨b,hb,rfl⟩
    refine ⟨_, W.affine 0 p hp hb, ?_⟩
    funext n
    simp [dilate]
  bound := by
    rintro a ⟨b,hb,rfl⟩ n
    exact W.bound hb _

/-- Read a word starting from a specified absolute coordinate. -/
def read (u : ℕ) (a : Word) : Word := fun n => a (u + n)

/-- Place the zero-indexed local word on the aligned interval `(u,u+h]`. -/
def plant (u h : ℕ) (a : Word) : Word :=
  fun n => if u < n ∧ n ≤ u + h then a (n-u-1) else 0

/-- The two coordinate changes used when moving to and from local blocks. -/
structure Relative (W : Waves) : Prop where
  read_mem {a : Word} (u : ℕ) : a ∈ W.atoms → read u a ∈ W.atoms
  plant_mem {a : Word} (u h : ℕ) : a ∈ W.atoms → plant u h a ∈ W.atoms

lemma IntegerWaves.relative (W : IntegerWaves) : Relative W.toWaves where
  read_mem := by
    rintro a u ⟨b,hb,rfl⟩
    refine ⟨_, W.affine u 1 (by decide) hb, ?_⟩
    funext n
    simp [read]
  plant_mem := by
    rintro a u h ⟨b,hb,rfl⟩
    refine ⟨_, W.restrict u (u+h) (W.affine (-(u:ℤ)-1) 1 (by decide) hb), ?_⟩
    funext n
    simp only [plant, Nat.cast_one, one_mul]
    split
    · rename_i hi
      rw [ite_eq_left (by omega : (u:ℤ) < n ∧ (n:ℤ) ≤ (u:ℤ) + h)]
      congr 1
      omega
    · rw [ite_eq_right (by omega : ¬ ((u:ℤ) < n ∧ (n:ℤ) ≤ (u:ℤ) + h))]

/-- A common dictionary for individual waves on a zero-based `h`-block. -/
def AtomNet (W : Waves) (h : ℕ) (η L : ℝ) : Prop :=
  ∃ D : Finset Word, D.Nonempty ∧ Real.log D.card ≤ L ∧
    (∀ d ∈ D, d ∈ W.atoms) ∧
    ∀ a ∈ W.atoms, ∃ d ∈ D, ∀ t < h, ‖d t - a t‖ ≤ η

/-- Common dictionary for the whole hull at a given cost. This will be
deduced from the net of individual waves. -/
def HullNet (W : Waves) (h : ℕ) (K η L : ℝ) : Prop :=
  ∃ D : Finset Word, D.Nonempty ∧ Real.log D.card ≤ L ∧
    (∀ d ∈ D, W.Scaled K d) ∧
    ∀ a : Word, W.Scaled K a → ∃ d ∈ D, ∀ t < h, ‖d t - a t‖ ≤ η

/-- The restriction to each residue progression has cost at most `K`,
independently of all other progressions. -/
def LocalRows (W : Waves) (P : Finset ℕ) (N : ℕ) (K : ℝ)
    (v : ∀ _p : P, Fin N → ℂ) : Prop :=
  ∀ (p : P) (b : Fin p.val), ∃ a : Word, W.Scaled K a ∧
    ∀ n : Fin N, n.val % p.val = b.val → v p n = a (n.val / p.val)

/-- The weighted prime-row approximation input of Part D, with normalized
L² error at most `K * η` after scaling. -/
def Approximation (W : Waves) (P : Finset ℕ) (N : ℕ) (η : ℝ) : Prop :=
  ∀ {K : ℝ}, 0 < K → ∀ (v : ∀ _p : P, Fin N → ℂ), LocalRows W P N K v →
    ∃ c : Word, W.Scaled K c ∧
      energy (fun n : Fin N => c n.val - cav (fun p : P => Band.weight P p.val)
        (fun p => v p n)) ≤ (K * η)^2

end Chowla.Raise
end
end

-- Chowla.Raising.Hull
/-! # Shifting and averaging scaled wave words -/

noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Raise

open Levels Entropy.Row

variable {W : Waves} {K : ℝ} {a : Word}

lemma Relative.read_scaled (h : Relative W) (u : ℕ) (ha : W.Scaled K a) :
    W.Scaled K (read u a) := by
  obtain ⟨x,hx,rfl⟩ := ha
  exact ⟨read u x, Waves.hull_map (read u) (continuous_pi fun n => continuous_apply (u+n))
    (by intros; rfl) (fun _ => h.read_mem u) hx, rfl⟩

lemma Relative.plant_scaled (h : Relative W) (u n : ℕ) (ha : W.Scaled K a) :
    W.Scaled K (plant u n a) := by
  obtain ⟨x,hx,rfl⟩ := ha
  have hc : Continuous (plant u n) := by
    refine continuous_pi fun j => ?_
    by_cases hj : u < j ∧ j ≤ u + n
    · simpa only [plant, ite_eq_left hj] using
        (continuous_apply (j-u-1) : Continuous fun v : Word => v (j-u-1))
    · simp only [plant, ite_eq_right hj]
      exact continuous_const
  have hl : ∀ (s t : ℝ) (a b : Word),
      plant u n (s • a + t • b) = s • plant u n a + t • plant u n b := by
    intro s t a b
    funext j
    by_cases hj : u < j ∧ j ≤ u+n <;> simp [plant, hj]
  refine ⟨plant u n x, Waves.hull_map _ hc hl (fun _ => h.plant_mem u n) hx, ?_⟩
  funext j
  by_cases hj : u < j ∧ j ≤ u+n <;> simp [plant, hj]

lemma scaled_sum {I : Type*} (s : Finset I) {k : I → ℝ} {f : I → Word}
    (hk : ∀ i ∈ s, 0 ≤ k i) (hf : ∀ i ∈ s, W.Scaled (k i) (f i)) :
    W.Scaled (∑ i ∈ s, k i) (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using Waves.Scaled.zero W 0
  | @insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj]
    have hk' : ∀ i ∈ s, 0 ≤ k i := fun i hi => hk i (mem_insert_of_mem hi)
    exact (hf j (mem_insert_self ..)).add
      (ih hk' (fun i hi => hf i (mem_insert_of_mem hi))) (hk j (mem_insert_self ..))
      (sum_nonneg hk')

lemma scaled_average {I : Type*} [Fintype I] {w : I → ℝ} {f : I → Word}
    (hK : 0 ≤ K) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i ≤ 1)
    (hf : ∀ i, W.Scaled K (f i)) :
    W.Scaled K (fun n => cav w (fun i => f i n)) := by
  have hs : W.Scaled (∑ i, w i * K) (∑ i, w i • f i) :=
    scaled_sum univ (fun i _ => mul_nonneg (hw i) hK) (fun i _ => (hf i).scale (w i))
  rw [← sum_mul] at hs
  have he : (fun n => cav w (fun i => f i n)) = ∑ i, w i • f i := by
    funext n
    simp only [cav, Finset.sum_apply, Pi.smul_apply, Complex.real_smul]
  rw [he]
  exact hs.mono (mul_nonneg (sum_nonneg fun i _ => hw i) hK)
    (mul_le_of_le_one_left hK hw1)

/-- Every interval of length `h` beginning at a positive coordinate can be
read from at most two aligned lower blocks. -/
lemma Relative.segment (h : Relative W) {m l : ℕ} (hm : 0 < m) (hl : 0 < l)
    (ha : W.Aligned l K a) :
    ∃ v : Word, W.Scaled (2*K) v ∧ ∀ t < l, v t = -a (m+t) := by
  let j := (m-1) / l
  have h₁ : j*l ≤ m-1 := Nat.div_mul_le_self _ _
  have h₂ : m-1 < j*l+l := Nat.lt_div_mul_add hl
  let b := cut (j*l) ((j+2)*l) a
  have hb : W.Scaled (2*K) b := by simpa only [Nat.cast_ofNat] using ha.cover j 2
  refine ⟨read m (-b), h.read_scaled _ hb.neg, ?_⟩
  intro t ht
  have hij : j*l < m+t ∧ m+t ≤ (j+2)*l := by rw [add_mul]; omega
  simp [read, b, cut, hij]

end Chowla.Raise
end
end

-- Chowla.Raising.Stage
/-! # The two adjacent block lengths of a raising step -/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Raise
open Levels Levels.Band Levels.Harmonic Entropy.Row

/-- Data for one raising step. The lower center and block length are
`X,h`, and the upper ones are `B*X,B*h`. -/
structure Stage where
  P : Finset ℕ
  B : ℕ
  h : ℕ
  X : ℝ
  ξ : ℝ

namespace Stage

variable (S : Stage)

def N := S.B * S.h
def Y := (S.B : ℝ) * S.X
def Q := Erase.modulus S.P
def span := S.Q * S.N
def drift := 32 * (S.span : ℝ) / S.Y
def w (p : S.P) : ℝ := weight S.P p.val

/-- A full residue period of aligned blocks fits into the permitted
enlargement of the harmonic window. -/
structure Valid : Prop where
  prime : ∀ p ∈ S.P, Nat.Prime p
  nonempty : S.P.Nonempty
  base : 0 < S.B
  length : 0 < S.h
  center : 0 < S.X
  width : 0 ≤ S.ξ
  narrow : S.ξ ≤ 1
  lower : ∀ p ∈ S.P, S.B ≤ p
  upper : ∀ p ∈ S.P, (p:ℝ) ≤ S.B * (2:ℝ) ^ S.ξ
  coprime : ∀ p ∈ S.P, Nat.Coprime p S.N
  small : S.drift ≤ (2:ℝ) ^ S.ξ - 1

variable {S}

namespace Valid

lemma Ypos (h : S.Valid) : 0 < S.Y := mul_pos (Nat.cast_pos.mpr h.base) h.center

lemma Npos (h : S.Valid) : 0 < S.N := Nat.mul_pos h.base h.length

lemma Qpos (h : S.Valid) : 0 < S.Q := Erase.modulus_pos h.prime

lemma spanpos (h : S.Valid) : 0 < S.span := Nat.mul_pos h.Qpos h.Npos

lemma width_one (h : S.Valid) : 1 ≤ (2:ℝ)^S.ξ := Real.one_le_rpow (by norm_num) h.width

lemma width_two (h : S.Valid) : (2:ℝ)^S.ξ ≤ 2 := by
  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h.narrow

lemma drift_pos (h : S.Valid) : 0 < S.drift := by
  have := h.Ypos
  have := h.spanpos
  unfold drift
  positivity

lemma drift_le (h : S.Valid) : S.drift ≤ 1 := by linarith [h.small, h.width_two]

lemma span_le (h : S.Valid) : 32 * (S.span : ℝ) ≤ S.Y := (div_le_one h.Ypos).mp h.drift_le

lemma prime_le (h : S.Valid) {p : ℕ} (hp : p ∈ S.P) : p ≤ 2 * S.B := by
  have ht := (h.upper p hp).trans (mul_le_mul_of_nonneg_left h.width_two (Nat.cast_nonneg _))
  rw [mul_comm] at ht
  exact_mod_cast ht

lemma geo (h : S.Valid) : Geometry S.N S.B (fun p : S.P => p.val) where
  hN := h.Npos
  hPN := Nat.le_mul_of_pos_right _ h.length
  hq := fun p => (h.prime _ p.property).pos
  hqP := fun p => h.prime_le p.property
  hcop := fun i j hij => (Nat.coprime_primes (h.prime _ i.property) (h.prime _ j.property)).mpr
    (fun e => hij (Subtype.ext e))

lemma edge (h : S.Valid) : Edge S.P S.X S.Y S.h S.N S.ξ :=
  Edge.of_band h.prime h.nonempty h.center h.length h.base rfl rfl h.width h.narrow
    (fun p hp => ⟨by exact_mod_cast h.lower p hp, h.upper p hp⟩)

lemma weight_sum (h : S.Valid) : ∑ p : S.P, S.w p = 1 := by
  rw [show (∑ p : S.P, S.w p) = ∑ p ∈ S.P, weight S.P p from
    sum_coe_sort S.P (weight S.P)]
  exact sum_weight h.prime h.nonempty

lemma weight_max (h : S.Valid) (p : S.P) : S.w p ≤ 2 / Fintype.card S.P := by
  have hp : (0:ℝ) < p.val := Nat.cast_pos.mpr (h.prime _ p.property).pos
  have hm := mass_pos h.prime h.nonempty
  have hc : (0 : ℝ) < Fintype.card S.P := by
    rw [Fintype.card_coe]
    exact_mod_cast card_pos.mpr h.nonempty
  rw [w, weight, div_le_div_iff₀ (mul_pos hp hm) hc, one_mul, Fintype.card_coe]
  calc
    _ = ∑ q ∈ S.P, (1:ℝ) := by simp
    _ ≤ ∑ q ∈ S.P, 2 * (p.val:ℝ) * (1 / (q:ℝ)) := by
      refine sum_le_sum fun q hq => ?_
      rw [← mul_div_assoc, mul_one, one_le_div (Nat.cast_pos.mpr (h.prime q hq).pos)]
      exact_mod_cast (h.prime_le hq).trans (Nat.mul_le_mul_left 2 (h.lower _ p.property))
    _ = _ := by rw [← mul_sum, mul_assoc, mass]

end Valid

lemma w_nonneg (S : Stage) (p : S.P) : 0 ≤ S.w p := weight_nonneg _ _

end Stage
end Chowla.Raise
end
end

-- Chowla.Raising.Frame
/-! # Complete periods inside a harmonic window

The sampled cells have length `N` times the product of the primes.
We keep complete cells intersecting the support window. The grid error
fits in the spare width and the reciprocal weight is frozen across each
cell. No summation by parts over residue classes is then needed.
-/

noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Raise.Stage
open Levels Entropy Entropy.Row

variable (S : Stage) (r : ℝ)

def radius := (2:ℝ)^(r+S.ξ)

def cells : Finset ℕ :=
  (Iic ⌈S.Y * S.radius r⌉₊).filter fun i =>
    (i:ℝ) * S.span ≤ S.Y * S.radius r ∧ S.Y ≤ ((i:ℝ) * S.span + S.span) * S.radius r

def total : ℝ := ∑ i ∈ S.cells r, 1 / (i:ℝ)

abbrev Sample := (S.cells r) × Fin S.Q

/-- Sample a cell with reciprocal weights, then a block uniformly within it. -/
def prob (x : S.Sample r) : ℝ := (1 / x.1.val : ℝ) / S.total r * uniformLaw (Fin S.Q) x.2

/-- Valid window and stage for one lower test. -/
structure Frame : Prop extends S.Valid where
  lo : 1 ≤ r
  hi : r ≤ 3

variable {S r}

namespace Frame

lemma rad_one (f : S.Frame r) : 1 ≤ S.radius r :=
  Real.one_le_rpow (by norm_num) (by linarith [f.lo, f.width])

lemma rad_max (f : S.Frame r) : S.radius r ≤ 16 := by
  have e : r + S.ξ ≤ 4 := by linarith [f.hi, f.narrow]
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) e).trans (by norm_num)

lemma mem (f : S.Frame r) (i : ℕ) :
    i ∈ S.cells r ↔
      (i:ℝ) * S.span ≤ S.Y * S.radius r ∧ S.Y ≤ ((i:ℝ) * S.span + S.span) * S.radius r := by
  rw [cells, mem_filter, mem_Iic]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have h₁ : (1 : ℝ) ≤ S.span := by exact_mod_cast f.spanpos
  have h₂ := (le_mul_of_one_le_right (Nat.cast_nonneg i) h₁).trans (h.1.trans (Nat.le_ceil _))
  exact_mod_cast h₂

lemma cells_nonempty (f : S.Frame r) : (S.cells r).Nonempty := by
  have hp : (0:ℝ) < S.span := Nat.cast_pos.mpr f.spanpos
  have h₁ := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg f.Ypos.le hp.le))
  have h₂ := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (S.Y / S.span))
  rw [add_mul, one_mul] at h₂
  exact ⟨_, (f.mem _).mpr ⟨h₁.trans (le_mul_of_one_le_right f.Ypos.le f.rad_one),
    h₂.le.trans (le_mul_of_one_le_right (by positivity) f.rad_one)⟩⟩

lemma cell_bounds (f : S.Frame r) {i : ℕ} (hi : i ∈ S.cells r) :
    S.Y ≤ 32 * ((i:ℝ) * S.span) ∧ (i:ℝ) * S.span ≤ 16 * S.Y := by
  obtain ⟨hl,hu⟩ := (f.mem i).mp hi
  have h₁ := mul_le_mul_of_nonneg_left f.rad_max
    (show 0 ≤ (i:ℝ) * S.span + S.span by positivity)
  have h₂ := mul_le_mul_of_nonneg_left f.rad_max f.Ypos.le
  constructor <;> linarith [f.span_le]

lemma cell_pos (f : S.Frame r) {i : ℕ} (hi : i ∈ S.cells r) : 0 < i := by
  have h := (f.cell_bounds hi).1
  by_contra! h₀
  have hz : i = 0 := by omega
  rw [hz, Nat.cast_zero, zero_mul, mul_zero] at h
  exact f.Ypos.not_ge h

lemma window (f : S.Frame r) : Window (S.cells r) 512 := by
  refine ⟨fun _ hi => f.cell_pos hi, ?_⟩
  intro i hi j hj
  have h : (i:ℝ) ≤ 512 * (j:ℝ) := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr f.spanpos : (0:ℝ) < S.span)
    linarith [(f.cell_bounds hi).2, (f.cell_bounds hj).1]
  exact_mod_cast h

lemma total_le (f : S.Frame r) : S.total r ≤ 512 := by
  simpa only [total, Nat.cast_ofNat] using f.window.harmonic

lemma total_pos (f : S.Frame r) : 0 < S.total r :=
  sum_pos (fun _ hi => one_div_pos.mpr (Nat.cast_pos.mpr (f.cell_pos hi))) f.cells_nonempty

lemma prob_nonneg (f : S.Frame r) (x : S.Sample r) : 0 ≤ S.prob r x :=
  mul_nonneg (div_nonneg (by positivity) f.total_pos.le) (uniformLaw_nonneg _)

lemma prob_sum (f : S.Frame r) : (∑ x, S.prob r x) = 1 := by
  let : Nonempty (Fin S.Q) := ⟨⟨0,f.Qpos⟩⟩
  rw [Fintype.sum_prod_type]
  simp only [prob, ← mul_sum, sum_uniformLaw, mul_one]
  rw [← sum_div, sum_coe_sort (S.cells r) (fun i => 1 / (i:ℝ))]
  exact div_self f.total_pos.ne'

lemma span_relative (f : S.Frame r) {i : ℕ} (hi : i ∈ S.cells r) :
    (S.span : ℝ) ≤ S.drift * ((i:ℝ) * S.span) := by
  rw [drift, div_mul_eq_mul_div, le_div_iff₀ f.Ypos]
  refine (mul_le_mul_of_nonneg_left (f.cell_bounds hi).1 (Nat.cast_nonneg _)).trans_eq ?_
  ring

lemma enlarged (f : S.Frame r) {i n : ℕ} (hi : i ∈ S.cells r)
    (hl : i * S.span ≤ n) (hu : n ≤ i * S.span + S.span) :
    S.Y ≤ (n:ℝ) * 2^(r+2*S.ξ) ∧ (n:ℝ) ≤ S.Y * 2^(r+2*S.ξ) := by
  have h₁ : (i:ℝ) * S.span ≤ n := by exact_mod_cast hl
  have h₂ : (n:ℝ) ≤ (i:ℝ) * S.span + S.span := by exact_mod_cast hu
  have h₃ := (f.span_relative hi).trans
    (mul_le_mul_of_nonneg_right f.small (by positivity))
  have h₄ : (i:ℝ)*S.span + S.span ≤ (i:ℝ)*S.span * 2^S.ξ := by linarith
  have hr : (2:ℝ)^(r+2*S.ξ) = S.radius r * 2^S.ξ := by
    rw [show r + 2*S.ξ = r + S.ξ + S.ξ by ring, Real.rpow_add (by norm_num)]
    rfl
  rw [hr]
  have hrad : 0 ≤ S.radius r := zero_le_one.trans f.rad_one
  obtain ⟨h₅,h₆⟩ := (f.mem i).mp hi
  constructor
  · calc
      _ ≤ ((i:ℝ)*S.span * 2^S.ξ) * S.radius r := h₆.trans (mul_le_mul_of_nonneg_right h₄ hrad)
      _ = (i:ℝ)*S.span * (S.radius r * 2^S.ξ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (by positivity)
  · exact (h₂.trans h₄).trans ((mul_le_mul_of_nonneg_right h₅
      (by positivity : (0:ℝ) ≤ 2^S.ξ)).trans_eq (mul_assoc ..))

end Frame
end Chowla.Raise.Stage
end
end

-- Chowla.Raising.Empirical
/-! # Finite approximation of a convex hull by empirical averages

We use a deterministic choice of successive atoms. At each step a weighted
linear functional on the closed hull can be minimized up to the net mesh
by a single member of the net. Summing exponentials of the signed real
and imaginary coordinate discrepancies gives the uniform error bound.
-/

noncomputable section
noncomputable section
open Finset
open Real (exp log)
open scoped Classical

namespace Chowla.Raise.Empirical

open Levels

abbrev Axis (h : ℕ) := Fin h × Bool × Bool

variable {h : ℕ} {W : Waves} {a : Word} {D : Finset Word} {η t : ℝ}

/-- Both signs of both real coordinates at every point of a block. -/
def axis (j : Axis h) : Word →L[ℝ] ℝ :=
  let π : Word →L[ℝ] ℂ := ContinuousLinearMap.proj j.1.val
  let g := if j.2.1 then Complex.reCLM.comp π else Complex.imCLM.comp π
  if j.2.2 then g else -g

lemma axis_bound (j : Axis h) (v : Word) : |axis j v| ≤ ‖v j.1.val‖ := by
  rcases j with ⟨i,b,c⟩
  cases b <;> cases c <;> simp [axis, Complex.abs_re_le_norm, Complex.abs_im_le_norm]

lemma norm_le_of_axes {v : Word} {M : ℝ} (hb : ∀ j : Axis h, axis j v ≤ M) (i : Fin h) :
    ‖v i.val‖ ≤ 2 * M := by
  have hr : |(v i.val).re| ≤ M :=
    abs_le.mpr ⟨neg_le.mp (hb (i,true,false)), hb (i,true,true)⟩
  have hi : |(v i.val).im| ≤ M :=
    abs_le.mpr ⟨neg_le.mp (hb (i,false,false)), hb (i,false,true)⟩
  exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add hr hi).trans_eq (two_mul M).symm)

/-- Approximate minimization of a linear functional over the closed hull. -/
lemma choose_atom (hD : D.Nonempty)
    (hnet : ∀ v ∈ W.atoms, ∃ d ∈ D, ∀ i < h, ‖d i - v i‖ ≤ η)
    (ha : a ∈ W.hull) (w : Axis h → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∃ d ∈ D, (∑ j, w j * axis j (d-a)) ≤ η * ∑ j, w j := by
  let L : Word → ℝ := fun v => ∑ j, w j * axis j v
  obtain ⟨d,hd,hmin⟩ := exists_min_image D L hD
  have hsub : W.atoms ⊆ {v | L d - η * ∑ j, w j ≤ L v} := by
    intro v hv
    obtain ⟨u,hu,hh⟩ := hnet v hv
    have h : L u - L v ≤ η * ∑ j, w j := by
      unfold L
      rw [← sum_sub_distrib, mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← mul_sub, ← map_sub, mul_comm η]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        ((axis_bound j _).trans (hh _ j.1.isLt))) (hw j)
    exact sub_le_iff_le_add.mpr ((hmin u hu).trans (by linarith))
  have hc : Continuous L :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (axis j).continuous
  have hv : Convex ℝ {v | L d - η * ∑ j, w j ≤ L v} := by
    intro x hx y hy b c hb hc hbc
    change L d - _ ≤ L x at hx
    change L d - _ ≤ L y at hy
    change L d - _ ≤ L (b • x + c • y)
    have he : L (b • x + c • y) = b * L x + c * L y := by
      simp only [L, map_add, map_smul, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
      congr 1 <;> exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [he]
    have h₁ := add_le_add (mul_le_mul_of_nonneg_left hx hb) (mul_le_mul_of_nonneg_left hy hc)
    rwa [← add_mul, hbc, one_mul] at h₁
  have hl : L d - η * ∑ j, w j ≤ L a :=
    closedConvexHull_min hsub hv (isClosed_le continuous_const hc) ha
  refine ⟨d, hd, ?_⟩
  simp only [map_sub, mul_sub, sum_sub_distrib]
  exact sub_le_comm.mp hl

/-- Sum of the exponentials of all signed errors. -/
def potential (h : ℕ) (t : ℝ) (v : Word) : ℝ := ∑ j : Axis h, exp (t * axis j v)

lemma step (hD : D.Nonempty) (hmem : ∀ d ∈ D, d ∈ W.atoms)
    (hnet : ∀ v ∈ W.atoms, ∃ d ∈ D, ∀ i < h, ‖d i - v i‖ ≤ η)
    (ha : a ∈ W.hull) (ht : 0 ≤ t) (ht' : t ≤ 1/3) (v : Word) :
    ∃ d ∈ D, potential h t (v + (d-a)) ≤ potential h t v * exp (t*η + 9*t^2) := by
  let w := fun j : Axis h => exp (t * axis j v)
  have hw (j : Axis h) : 0 ≤ w j := (Real.exp_pos _).le
  obtain ⟨d,hd,hlin⟩ := choose_atom hD hnet ha w hw
  have hab (j : Axis h) : |axis j (d-a)| ≤ 3 := by
    refine (axis_bound j _).trans ?_
    rw [Pi.sub_apply]
    refine (norm_sub_le _ _).trans ?_
    linarith [W.bound (hmem d hd) j.1.val, Waves.hull_bound ha j.1.val]
  refine ⟨d, hd, ?_⟩
  calc
    _ ≤ ∑ j, w j * (1 + t * axis j (d-a) + 9*t^2) := by
      refine sum_le_sum fun j _ => ?_
      rw [map_add, mul_add, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Erase.exp_le_quadratic
        (by rwa [abs_of_nonneg ht] : |t| ≤ 1/3) (hab j)) (hw j)
    _ = (∑ j, w j) * (1 + 9*t^2) + t * ∑ j, w j * axis j (d-a) := by
      rw [sum_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    _ ≤ (∑ j, w j) * ((t*η + 9*t^2) + 1) := by
      linarith [mul_le_mul_of_nonneg_left hlin ht]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sum_nonneg fun j _ => hw j)

lemma empirical (hD : D.Nonempty) (hmem : ∀ d ∈ D, d ∈ W.atoms)
    (hnet : ∀ v ∈ W.atoms, ∃ d ∈ D, ∀ i < h, ‖d i - v i‖ ≤ η)
    (ha : a ∈ W.hull) (ht : 0 ≤ t) (ht' : t ≤ 1/3) (n : ℕ) :
    ∃ f : Fin n → D, potential h t (∑ i, ((f i).val - a)) ≤
      (4 * (h : ℝ)) * exp (n * (t*η + 9*t^2)) := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp [potential, Axis]
    linarith
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨d,hd,hstep⟩ := step hD hmem hnet ha ht ht' (∑ i, ((f i).val - a))
    refine ⟨Fin.cons (α := fun _ => D) ⟨d,hd⟩ f, ?_⟩
    rw [Fin.sum_univ_succ, add_comm]
    refine hstep.trans ((mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le).trans_eq ?_)
    rw [mul_assoc, ← Real.exp_add, Nat.cast_succ, add_mul, one_mul]

end Chowla.Raise.Empirical
end
end

-- Chowla.Raising.Grid
/-! # Coordinates of the complete cells and placement of aligned words -/

noncomputable section
noncomputable section
open Finset Function

namespace Chowla.Raise.Stage
open Levels Levels.Harmonic

variable (S : Stage) {r : ℝ}

def block (x : S.Sample r) : ℕ := x.1.val * S.Q + x.2.val

def start (x : S.Sample r) : ℕ := S.block x * S.N + 1

def point (x : S.Sample r) (v : Fin S.N) : ℕ := S.start x + v.val

def coord (z : S.Sample r × Fin S.N) : ℕ := S.point z.1 z.2

def Covered (r : ℝ) (a : Word) : Prop :=
  ∀ n, a n ≠ 0 → ∃ z : S.Sample r × Fin S.N, S.coord z = n

/-- Place the sample's local words on their aligned blocks, zero elsewhere. -/
def assemble (u : S.Sample r → Word) : Word :=
  Function.extend S.coord (fun z : S.Sample r × Fin S.N => u z.1 z.2.val) 0

variable {S}

private lemma digits {i j u v d : ℕ} (hu : u < d) (hv : v < d)
    (he : i*d+u = j*d+v) : i = j ∧ u = v := by
  have h : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega
    · exact h
    · have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega
  subst j
  exact ⟨rfl, Nat.add_left_cancel he⟩

lemma block_injective (S : Stage) (r : ℝ) :
    Function.Injective (fun x : S.Sample r => S.block x) := by
  intro x y he
  obtain ⟨h₁,h₂⟩ := digits (i := x.1.val) (j := y.1.val) x.2.isLt y.2.isLt he
  exact Prod.ext (Subtype.ext h₁) (Fin.ext h₂)

lemma coord_injective (S : Stage) (r : ℝ) :
    Function.Injective (fun z : S.Sample r × Fin S.N => S.coord z) := by
  intro x y he
  change S.block x.1 * S.N + 1 + x.2.val = S.block y.1 * S.N + 1 + y.2.val at he
  obtain ⟨h₁,h₂⟩ := digits (i := S.block x.1) (j := S.block y.1) x.2.isLt y.2.isLt (by omega)
  exact Prod.ext (S.block_injective r h₁) (Fin.ext h₂)

lemma point_bounds (S : Stage) (x : S.Sample r) (v : Fin S.N) :
    S.block x * S.N < S.point x v ∧ S.point x v ≤ S.block x * S.N + S.N := by
  unfold point start
  omega

private lemma cell_interval {i d N u v : ℕ} (hu : u < d) (hv : v < N) :
    i*(d*N) < (i*d+u)*N+1+v ∧ (i*d+u)*N+1+v ≤ i*(d*N)+d*N := by
  have h := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hu)
  rw [Nat.succ_mul] at h
  rw [← Nat.mul_assoc, Nat.add_mul]
  omega

lemma cell_interval_point (S : Stage) (x : S.Sample r) (v : Fin S.N) :
    x.1.val * S.span < S.point x v ∧ S.point x v ≤ x.1.val * S.span + S.span :=
  cell_interval x.2.isLt v.isLt

lemma assemble_point (u : S.Sample r → Word) (x : S.Sample r) (v : Fin S.N) :
    S.assemble u (S.point x v) = u x v.val :=
  (S.coord_injective r).extend_apply (fun z => u z.1 z.2.val) 0 (x,v)

lemma assemble_covered (u : S.Sample r → Word) : S.Covered r (S.assemble u) := by
  intro n hn
  by_contra h
  exact hn (Function.extend_apply' (f := S.coord) (fun z : S.Sample r × Fin S.N =>
    u z.1 z.2.val) 0 n h)

namespace Frame

lemma covers (f : S.Frame r) {n : ℕ} (hn : 0 < n)
    (hl : S.Y ≤ (n:ℝ) * S.radius r) (hu : (n:ℝ) ≤ S.Y * S.radius r) :
    ∃ z : S.Sample r × Fin S.N, S.coord z = n := by
  let k := (n-1) / S.N
  let v : Fin S.N := ⟨(n-1) % S.N, Nat.mod_lt _ f.Npos⟩
  let i := k / S.Q
  let u : Fin S.Q := ⟨k % S.Q, Nat.mod_lt _ f.Qpos⟩
  have he : (i*S.Q + u.val)*S.N + 1 + v.val = n := by
    have h₁ : i*S.Q + u.val = k := Nat.div_add_mod' _ _
    rw [h₁]
    have h₂ : k*S.N + v.val = n-1 := Nat.div_add_mod' _ _
    omega
  have hr := cell_interval (i := i) u.isLt v.isLt
  rw [he] at hr
  have h₁ : (i:ℝ) * S.span ≤ n := by exact_mod_cast hr.1.le
  have h₂ : (n:ℝ) ≤ (i:ℝ)*S.span + S.span := by exact_mod_cast hr.2
  have hi : i ∈ S.cells r := (f.mem i).mpr ⟨h₁.trans hu, hl.trans
    (mul_le_mul_of_nonneg_right h₂ (zero_le_one.trans f.rad_one))⟩
  exact ⟨((⟨i,hi⟩,u),v),he⟩

lemma covers_window (f : S.Frame r) {a : Word} (ha : InWindow S.Y (r+S.ξ) a) :
    S.Covered r a := by
  intro n hn
  obtain ⟨hl,hu⟩ := ha n hn
  have hn' : 0 < n := by
    by_contra! hz
    rw [show n = 0 by omega, Nat.cast_zero, zero_mul] at hl
    exact f.Ypos.not_ge hl
  exact f.covers hn' hl hu

lemma assemble_window (f : S.Frame r) (u : S.Sample r → Word) :
    InWindow S.Y (r+2*S.ξ) (S.assemble u) := by
  intro n hn
  obtain ⟨z,rfl⟩ := assemble_covered u n hn
  obtain ⟨hl,hu⟩ := S.cell_interval_point z.1 z.2
  exact f.enlarged z.1.1.property hl.le hu

end Frame

lemma assemble_aligned {W : Waves} {K : ℝ} {u : S.Sample r → Word}
    (hW : Relative W) (hK : 0 ≤ K) (hu : ∀ x, W.Scaled K (u x)) :
    W.Aligned S.N K (S.assemble u) := by
  refine ⟨hK, ?_, ?_⟩
  · by_contra hn
    obtain ⟨z,hz⟩ := assemble_covered u 0 hn
    have h := (S.point_bounds z.1 z.2).1
    change S.point z.1 z.2 = 0 at hz
    omega
  intro i
  rw [Nat.add_mul, one_mul]
  by_cases hi : ∃ x : S.Sample r, S.block x = i
  · obtain ⟨x,rfl⟩ := hi
    have he : cut (S.block x * S.N) (S.block x * S.N + S.N) (S.assemble u) =
        plant (S.block x * S.N) S.N (u x) := by
      funext n
      by_cases hn : S.block x * S.N < n ∧ n ≤ S.block x * S.N + S.N
      · let v : Fin S.N := ⟨n - S.block x * S.N - 1, by omega⟩
        have hv : S.point x v = n := by unfold point start; dsimp [v]; omega
        simp only [cut, plant, ite_eq_left hn]
        have he := assemble_point u x v
        rw [hv] at he
        exact he
      simp [cut, plant, hn]
    rw [he]
    exact hW.plant_scaled _ _ (hu x)
  · have he : cut (i*S.N) (i*S.N + S.N) (S.assemble u) = 0 := by
      funext n
      by_cases hn : i*S.N < n ∧ n ≤ i*S.N + S.N
      · simp only [cut, ite_eq_left hn, Pi.zero_apply]
        by_contra h
        obtain ⟨z,hz⟩ := assemble_covered u n h
        change S.block z.1 * S.N + 1 + z.2.val = n at hz
        exact hi ⟨z.1, (digits (i := S.block z.1) (j := i) (v := n - i*S.N - 1)
          z.2.isLt (by omega) (by omega)).1⟩
      simp [cut, hn]
    rw [he]
    exact Waves.Scaled.zero W K

end Chowla.Raise.Stage
end
end

import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C013Erase

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Combine.Basic
/-! # Input to the combination of prime rows -/

noncomputable section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Combine

open Law

/-- Mean prime mark with one prime omitted, retaining the full denominator. -/
def otherMark (P p z : ℕ) : ℝ :=
  𝔼 q ∈ primes P, if q = p then 0 else Erase.mark q z

/-- The error after fitting a row at each prime, including the cost of its
intersections with the other prime rows. -/
def before {σ : Type*} (u : Cut) (T P H : ℕ) (W : ℕ → ℝ)
    (Z : ℕ → ℕ → σ) (A : σ → ℕ → Fin (P*H) → ℝ) (Y : Obs) : ℝ :=
  1 / (T*P : ℝ) * I u (T*P*32) (fun X n =>
    𝔼 p ∈ primes P, 𝔼 v : Fin (P*H),
      Erase.mark p (n+v.val) * W (n+v.val) * (1 + otherMark P p (n+v.val)) *
        (A (Z X n) p v - Y X (n+v.val))^2)

end Chowla.Combine
end
end

-- Chowla.Combine.Exposure
/-! # Exposing the prime residues in increasing order

A step may read every earlier prime residue. A shift by a multiple of
the earlier primes which is one modulo the new prime resamples the new
residue and leaves every earlier step unchanged. An exponential moment
then pays for choosing a record after all the residues have been read.
-/

noncomputable section
open Finset
open scoped BigOperators
open Real (exp log)
noncomputable section
namespace Chowla.Combine
open Law

variable {S : Finset ℕ} {t : ℝ} {σ : Type*}

/-- A centered test of the next prime after the smaller residues are fixed. -/
structure Steps (S : Finset ℕ) (F : ℕ → ℕ → ℝ) : Prop where
  bounded : ∀ p ∈ S, ∀ n, |F p n| ≤ 3
  stable : ∀ p ∈ S, ∀ r, (∀ q ∈ S, q ≤ p → q ∣ r) → ∀ n, F p (n+r) = F p n
  center : ∀ p ∈ S, ∀ r, (∀ q ∈ S, q < p → q ∣ r) → r ≡ 1 [MOD p] →
    ∀ n, ∑ j ∈ range p, F p (n+j*r) = 0

theorem I_average_shift {α : Type*} (u : Cut) (b : ℕ) {g : Obs}
    (hg : Bdd g) (s : Finset α) (hs : s.Nonempty) (v : α → ℕ) :
    I u b (fun X n => 𝔼 i ∈ s, g X (n + v i)) = I u b g := by
  rw [I_expect u b s (fun i X n => g X (n + v i)) (fun i _ => hg.comp (· + v i))]
  simp only [I_shift u b hg, expect_const hs]

theorem bdd_exp {f : Obs} (hf : Bdd f) : Bdd fun X n => exp (f X n) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨exp a, fun X n => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (ha X n))⟩

variable {F : ℕ → ℕ → ℝ}

theorem Steps.exp_bdd (h : Steps S F) (A : Finset ℕ) (ha : A ⊆ S) (t : ℝ) :
    Bdd (fun _ n => exp (t * ∑ p ∈ A, F p n)) :=
  bdd_exp ((bdd_const t).mul (bdd_sum A (fun p _ n => F p n) fun p hp =>
    ⟨3, fun _ => h.bounded p (ha hp)⟩))

/-- A maximal prime can be integrated out directly in the ordinary law. -/
theorem Steps.exp_bound (h : Steps S F) (hp : ∀ p ∈ S, Nat.Prime p)
    (ht : |t| ≤ 1 / 3) (u : Cut) (b : ℕ) (A : Finset ℕ) (ha : A ⊆ S) :
    I u b (fun _ n => exp (t * ∑ p ∈ A, F p n)) ≤
      b * exp (A.card * (9 * t^2)) := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert p A hlt ih =>
    have hp' := ha (mem_insert_self p A)
    have hA : A ⊆ S := subset_trans (subset_insert ..) ha
    have hn : p ∉ A := fun h => (hlt _ h).false
    let R := S.filter (· < p)
    have hc : Nat.Coprime p (Erase.modulus R) := by
      apply Nat.Coprime.prod_right
      intro q hq
      obtain ⟨hq, hqp⟩ := mem_filter.mp hq
      exact (Nat.coprime_primes (hp p hp') (hp q hq)).mpr hqp.ne'
    obtain ⟨r, hr, hr'⟩ := Nat.chineseRemainder hc 1 0
    have hd (q : ℕ) (hq : q ∈ S) (hqp : q < p) : q ∣ r :=
      dvd_trans (Erase.dvd_modulus (S := R) (mem_filter.mpr ⟨hq,hqp⟩))
        (Nat.modEq_zero_iff_dvd.mp hr')
    let f : Obs := fun _ n => exp (t * ∑ q ∈ insert p A, F q n)
    let g : Obs := fun _ n => exp (t * ∑ q ∈ A, F q n)
    have hf : Bdd f := h.exp_bdd _ ha t
    have hg : Bdd g := h.exp_bdd _ hA t
    have hh : (range p).Nonempty := nonempty_range_iff.mpr (hp p hp').ne_zero
    have hb := bdd_expect (range p) (fun j X n => f X (n+j*r)) fun j _ => hf.comp (· + j*r)
    change I u b f ≤ _
    rw [← I_average_shift u b hf (range p) hh (· * r)]
    calc
      _ ≤ I u b (fun X n => exp (9*t^2) * g X n) := by
        apply I_mono u b hb ((bdd_const _).mul hg)
        intro X n
        have he (j : ℕ) :
            f X (n+j*r) = exp (t * F p (n+j*r)) * g X n := by
          dsimp only [f, g]
          rw [sum_insert hn, mul_add, Real.exp_add]
          have hsum : (∑ q ∈ A, F q (n+j*r)) = ∑ q ∈ A, F q n := by
            refine sum_congr rfl fun q hq => h.stable q (hA hq) _ ?_ n
            exact fun z hz hle => dvd_mul_of_dvd_right (hd z hz (hle.trans_lt (hlt q hq))) j
          rw [hsum]
        simp only [he, ← expect_mul]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        rw [expect_eq_sum_div_card, card_range, div_le_iff₀
          (Nat.cast_pos.mpr (hp p hp').pos : 0 < (p : ℝ)), mul_comm]
        exact Erase.sum_exp_centered ht (h.center p hp' r hd hr n)
          (fun j _ => h.bounded p hp' _)
      _ = exp (9*t^2) * I u b g := I_const_mul _ _ _ hg
      _ ≤ exp (9*t^2) * (b * exp (A.card * (9*t^2))) :=
        mul_le_mul_of_nonneg_left (ih hA) (Real.exp_pos _).le
      _ = _ := by
        rw [card_insert_of_notMem hn, Nat.cast_succ, add_mul, one_mul, Real.exp_add]
        ring

private theorem I_le_of_exp_le (u : Cut) (b : ℕ) {f : Obs} (hf : Bdd f) {a : ℝ}
    (h : I u b (fun X n => exp (f X n)) ≤ b * exp a) :
    I u b f ≤ b * a := by
  have hlin := I_mono u b ((hf.sub (bdd_const a)).add (bdd_const 1))
    ((bdd_exp hf).mul (bdd_const (exp (-a)))) (fun X n => by
      rw [← Real.exp_add, ← sub_eq_add_neg]
      exact Real.add_one_le_exp _)
  rw [I_add _ _ (hf.sub (bdd_const a)) (bdd_const 1), I_sub _ _ hf (bdd_const a),
    I_const, I_const, I_mul_const _ _ (bdd_exp hf)] at hlin
  have h' := hlin.trans (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h'
  linarith only [h']

/-- Cost for selecting among D records when there are M prime rows. -/
def price (M D : ℕ) (t : ℝ) : ℝ := 9*t + log D / M / t

theorem I_adapted [Fintype σ] (u : Cut) (b : ℕ) (hS : S.Nonempty)
    (hp : ∀ p ∈ S, Nat.Prime p) (Z : ℕ → ℕ → σ) (G : σ → ℕ → ℕ → ℝ)
    (hG : ∀ d, Steps S (G d)) (ht : 0 < t) (ht' : t ≤ 1/3) :
    I u b (fun X n => 𝔼 p ∈ S, G (Z X n) p n) ≤
      b * price S.card (Fintype.card σ) t := by
  let F (d : σ) : Obs := fun _ n => exp (t * ∑ p ∈ S, G d p n)
  let g : Obs := fun X n => ∑ p ∈ S, G (Z X n) p n
  have hF : ∀ d ∈ univ, Bdd (F d) := fun d _ => (hG d).exp_bdd S (subset_refl _) t
  have hg : Bdd g := bdd_sum S (fun p X n => G (Z X n) p n)
    (fun p h => ⟨3, fun X n => (hG _).bounded p h n⟩)
  have ht'' : |t| ≤ 1/3 := by rwa [abs_of_pos ht]
  let : Nonempty σ := ⟨Z 0 0⟩
  have hσ : 0 < (Fintype.card σ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hM : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hS)
  have he : I u b (fun X n => exp (t*g X n)) ≤
      b * exp (log (Fintype.card σ) + S.card * (9*t^2)) := by
    refine (I_mono u b (bdd_exp ((bdd_const t).mul hg)) (bdd_sum univ F hF)
      (fun X n => single_le_sum (f := fun d => F d X n)
        (fun d _ => (Real.exp_pos _).le) (mem_univ (Z X n)))).trans ?_
    rw [I_sum _ _ _ _ hF]
    refine (sum_le_card_nsmul univ (fun d => I u b (F d))
      (b * exp (S.card * (9*t^2))) (fun d _ => (hG d).exp_bound hp ht'' u b S (subset_refl _))).trans ?_
    rw [card_univ, nsmul_eq_mul, Real.exp_add, Real.exp_log hσ]
    exact le_of_eq (by ring)
  have hav := I_le_of_exp_le u b ((bdd_const t).mul hg) he
  rw [I_const_mul _ _ _ hg] at hav
  simp only [expect_eq_sum_div_card, div_eq_mul_inv, price]
  rw [I_mul_const _ _ hg]
  field_simp
  linarith only [hav]

end Chowla.Combine
end
end

-- Chowla.Combine.Algebra
/-! # A triangular expansion of prime-row disagreement

For every unordered pair, expose the smaller prime first. The discrepancy
between one and two marks is then a sum of centered marks with coefficients
using earlier primes alone. This form avoids any bound on the maximum
number of prime marks at one site.
-/

noncomputable section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Combine
open Law Erase

variable {P : ℕ} {w y : ℝ} {a : ℕ → ℝ}

/-- The row mean at a fixed site of a hypothetical record. -/
def center (P : ℕ) (a : ℕ → ℝ) : ℝ := 𝔼 p ∈ primes P, a p

theorem center_bound (hs : (primes P).Nonempty)
    (ha : ∀ p ∈ primes P, |a p| ≤ 1) : |center P a| ≤ 1 :=
  (abs_expect_le _ _).trans (expect_le hs ha)

theorem otherMark_nonneg (P p z : ℕ) : 0 ≤ otherMark P p z := by
  refine expect_nonneg fun q _ => ?_
  split
  · exact le_rfl
  exact mark_nonneg q z

/-- The row-specific error, with its intersection term. -/
def oldError (P z : ℕ) (w : ℝ) (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  𝔼 p ∈ primes P, mark p z * w * (1 + otherMark P p z) * (a p - y)^2

/-- The same error after replacing all the rows by the common mean. -/
def newError (P z : ℕ) (w : ℝ) (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  𝔼 p ∈ primes P, mark p z * w * (center P a - y)^2

/-- The coefficient multiplying the centered prime mark. -/
def coefficient (P p z : ℕ) (w : ℝ) (a : ℕ → ℝ) : ℝ :=
  𝔼 q ∈ primes P,
    (if q < p then 1 - 2 * mark q z else -1) * (w * (a p - a q)^2)

private theorem triangular (P z : ℕ) (w : ℝ) (a : ℕ → ℝ) :
    (𝔼 p ∈ primes P, 𝔼 q ∈ primes P, mark p z * w * (a p - a q)^2) =
      (𝔼 p ∈ primes P, 𝔼 q ∈ primes P, mark p z * mark q z * w * (a p - a q)^2) +
      𝔼 p ∈ primes P, (mark p z - 1) * coefficient P p z w a := by
  let D (p q : ℕ) := mark p z * w * (a p - a q)^2 -
    mark p z * mark q z * w * (a p - a q)^2 -
    (mark p z - 1) * ((if q < p then 1 - 2 * mark q z else -1) * (w * (a p - a q)^2))
  have h (p q : ℕ) : D p q = -D q p := by
    unfold D
    rcases lt_trichotomy p q with h|h|h
    · rw [ite_eq_right h.not_gt, ite_eq_left h]
      ring
    · subst q
      simp
    · rw [ite_eq_left h, ite_eq_right h.not_gt]
      ring
  have hz : (𝔼 p ∈ primes P, 𝔼 q ∈ primes P, D p q) =
      -(𝔼 p ∈ primes P, 𝔼 q ∈ primes P, D p q) := by
    conv_lhs => rw [expect_comm]
    rw [← expect_neg_distrib]
    refine expect_congr rfl fun q _ => ?_
    rw [← expect_neg_distrib]
    exact expect_congr rfl fun p _ => h p q
  have hz' := eq_zero_of_neg_eq hz.symm
  unfold coefficient
  simp only [mul_expect]
  simp only [D, expect_sub_distrib] at hz'
  linarith only [hz']

theorem sq_triangle (x z y : ℝ) : (x - z)^2 ≤ 2 * (x - y)^2 + 2 * (z - y)^2 := by
  linarith only [sq_nonneg (x+z-2*y)]

private theorem joint_le (P z : ℕ) (hw : 0 ≤ w) (a : ℕ → ℝ) (y : ℝ) :
    (𝔼 p ∈ primes P, 𝔼 q ∈ primes P, mark p z * mark q z * w * (a p - a q)^2) ≤
      4 * 𝔼 p ∈ primes P, mark p z * w * otherMark P p z * (a p - y)^2 := by
  let D (p q : ℕ) := mark p z * w * (if q = p then 0 else mark q z) * (a p - y)^2
  have he : (𝔼 p ∈ primes P, 𝔼 q ∈ primes P, D p q) =
      𝔼 p ∈ primes P, mark p z * w * otherMark P p z * (a p - y)^2 := by
    simp only [D, otherMark, mul_expect, expect_mul]
  have h (p q : ℕ) : mark p z * mark q z * w * (a p - a q)^2 ≤
      2 * D p q + 2 * D q p := by
    by_cases hpq : q = p
    · subst q
      simp [D]
    unfold D
    rw [ite_eq_right hpq, ite_eq_right (Ne.symm hpq)]
    have hm := mul_le_mul_of_nonneg_left (sq_triangle (a p) (a q) y)
      (mul_nonneg (mul_nonneg (mark_nonneg p z) (mark_nonneg q z)) hw)
    linarith only [hm]
  refine (expect_le_expect fun p _ => expect_le_expect fun q _ => h p q).trans ?_
  simp only [expect_add_distrib, ← mul_expect]
  linarith only [expect_comm (primes P) (primes P) D, he]

private theorem mean_dist_le (hs : (primes P).Nonempty) (a : ℕ → ℝ) (x : ℝ) :
    (x - center P a)^2 ≤ 𝔼 q ∈ primes P, (x - a q)^2 := by
  have h := expect_mul_sq_le_sq_mul_sq (primes P) (fun _ => (1 : ℝ)) (fun q => x - a q)
  simpa only [one_mul, one_pow, expect_sub_distrib, expect_const hs, center] using h

/-- The only uncontrolled term is the sum of centered conditional tests. -/
theorem point_le (hs : (primes P).Nonempty) (z : ℕ) (hw : 0 ≤ w)
    (a : ℕ → ℝ) (y : ℝ) :
    newError P z w a y ≤ 8 * oldError P z w a y +
      2 * 𝔼 p ∈ primes P, (mark p z - 1) * coefficient P p z w a := by
  have h (p : ℕ) : mark p z * w * (center P a - y)^2 ≤
      2 * (𝔼 q ∈ primes P, mark p z * w * (a p - a q)^2) +
        2 * (mark p z * w * (a p - y)^2) := by
    rw [← mul_expect, mul_left_comm (2 : ℝ) (mark p z * w),
      mul_left_comm (2 : ℝ) (mark p z * w), ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mark_nonneg _ _) hw)
    have hm := mean_dist_le hs a (a p)
    have hd := sq_triangle (center P a) y (a p)
    rw [sub_sq_comm (center P a), sub_sq_comm y] at hd
    linarith only [hm, hd]
  unfold newError
  refine (expect_le_expect fun p _ => h p).trans ?_
  rw [expect_add_distrib, ← mul_expect, ← mul_expect, triangular]
  have hn : 0 ≤ 𝔼 p ∈ primes P, mark p z * w * (a p - y)^2 :=
    expect_nonneg fun p _ => mul_nonneg (mul_nonneg (mark_nonneg _ _) hw) (sq_nonneg _)
  unfold oldError
  simp only [mul_add, mul_one, add_mul, expect_add_distrib]
  linarith only [hn, joint_le P z hw a y]

end Chowla.Combine
end
end

-- Chowla.Combine.Score
/-! # Centered prime marks tested against earlier prime residues -/

noncomputable section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Combine
open Law Erase

variable {P H p : ℕ} {K t : ℝ} {σ : Type*}

theorem mark_of_modEq {x y p : ℕ} (h : x ≡ y [MOD p]) : mark p x = mark p y := by
  have he : p ∣ x ↔ p ∣ y := by
    rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
    exact ⟨h.symm.trans, h.trans⟩
  simp only [mark, he]

theorem mark_add_dvd {p r : ℕ} (h : p ∣ r) (x : ℕ) : mark p (x+r) = mark p x := by
  apply mark_of_modEq
  simpa using (Nat.modEq_zero_iff_dvd.mpr h).add_left x

private theorem mark_block_sum_le (hp : p ∈ primes P) (n H : ℕ) :
    ∑ v ∈ range (P*H), mark p (n+v) ≤ 2 * ((P*H : ℕ) : ℝ) := by
  obtain ⟨⟨hlo,hhi⟩, hp'⟩ := mem_primes.mp hp
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Nat.mul_succ, sum_range_add, Nat.cast_add]
    have h : (∑ i ∈ range P, mark p (n+(P*H+i))) ≤ (p : ℝ) := by
      simp only [← Nat.add_assoc]
      rw [← sum_mark_comm hp'.pos (n+P*H)]
      exact sum_le_sum_of_subset_of_nonneg (range_mono hlo) fun i _ _ => mark_nonneg _ _
    linarith only [ih, h, show (p : ℝ) ≤ 2 * P by exact_mod_cast hhi.le]

theorem mark_block_le (hP : 0 < P) (hH : 0 < H) (hp : p ∈ primes P) (n : ℕ) :
    (𝔼 v : Fin (P*H), mark p (n+v.val)) ≤ 2 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos hP hH) : (0:ℝ) < (P*H:ℕ))]
  rw [Fin.sum_univ_eq_sum_range (fun v => mark p (n+v)) (P*H)]
  exact mark_block_sum_le hp n H

/-- One record specifies a test at each point in a row. The test for p may
read the prime marks for q strictly below p. -/
abbrev Test (P H : ℕ) := ℕ → Fin (P*H) → ℕ → ℝ

structure Earlier (P H : ℕ) (K : ℝ) (T : Test P H) : Prop where
  abs_le : ∀ p ∈ primes P, ∀ v z, |T p v z| ≤ K
  shift : ∀ p ∈ primes P, ∀ r, (∀ q ∈ primes P, q < p → q ∣ r) →
    ∀ v z, T p v (z+r) = T p v z

def score (P H : ℕ) (T : Test P H) (p n : ℕ) : ℝ :=
  𝔼 v : Fin (P*H), (mark p (n+v.val) - 1) * T p v (n+v.val)

variable {T : Test P H}

theorem Earlier.score_bound (h : Earlier P H K T) (hP : 0 < P) (hH : 0 < H)
    (hK : 0 < K) (hp : p ∈ primes P) (n : ℕ) : |score P H T p n| ≤ 3*K := by
  let : NeZero (P*H) := ⟨(Nat.mul_pos hP hH).ne'⟩
  refine (abs_expect_le _ _).trans ?_
  calc
    _ ≤ 𝔼 v : Fin (P*H), (mark p (n+v.val) + 1) * K := by
      refine expect_le_expect fun v _ => ?_
      rw [abs_mul]
      apply mul_le_mul _ (h.abs_le p hp v _) (abs_nonneg _) (add_nonneg (mark_nonneg _ _) zero_le_one)
      simpa only [abs_one, abs_of_nonneg (mark_nonneg _ _)] using abs_sub (mark p (n+v.val)) 1
    _ ≤ _ := by
      rw [← expect_mul, expect_add_distrib, expect_const univ_nonempty]
      exact mul_le_mul_of_nonneg_right (by linarith only [mark_block_le hP hH hp n]) hK.le

theorem Earlier.steps (h : Earlier P H K T) (hP : 0 < P) (hH : 0 < H) (hK : 0 < K) :
    Steps (primes P) (fun p n => score P H T p n / K) := by
  constructor
  · intro p hp n
    rw [abs_div, abs_of_pos hK, div_le_iff₀ hK]
    exact h.score_bound hP hH hK hp n
  · intro p hp r hr n
    unfold score
    congr 1
    refine expect_congr rfl fun v _ => ?_
    rw [Nat.add_right_comm n r, mark_add_dvd (hr p hp le_rfl),
      h.shift p hp r (fun q hq hlt => hr q hq hlt.le)]
  · intro p hp r hr hr' n
    have e (j : ℕ) : score P H T p (n+j*r) =
        𝔼 v : Fin (P*H), (mark p (n+v.val+j) - 1) * T p v (n+v.val) := by
      refine expect_congr rfl fun v _ => ?_
      rw [Nat.add_right_comm n (j*r), h.shift p hp (j*r)
        (fun q hq hlt => dvd_mul_of_dvd_right (hr q hq hlt) j)]
      have hj : j*r ≡ j [MOD p] := by simpa only [mul_one] using hr'.mul_left j
      rw [mark_of_modEq (hj.add_left (n+v.val))]
    simp only [e, ← sum_div, Fintype.expect_eq_sum_div_card]
    rw [sum_comm]
    simp only [← sum_mul, sum_sub_distrib, sum_mark_comm (mem_primes.mp hp).2.pos,
      sum_const, card_range, nsmul_eq_mul, mul_one, sub_self, zero_mul, mul_zero, zero_div]

theorem bdd_scores {T : σ → Test P H} (h : ∀ d, Earlier P H K (T d))
    (hP : 0 < P) (hH : 0 < H) (hK : 0 < K) (Z : ℕ → ℕ → σ) :
    Bdd (fun X n => 𝔼 p ∈ primes P, score P H (T (Z X n)) p n) :=
  bdd_expect _ (fun p X n => score P H (T (Z X n)) p n)
    (fun _ hp => ⟨3*K, fun X n => (h (Z X n)).score_bound hP hH hK hp n⟩)

theorem I_scores [Fintype σ] (u : Cut) (b : ℕ) {T : σ → Test P H}
    (h : ∀ d, Earlier P H K (T d)) (hP : 0 < P) (hH : 0 < H)
    (hs : (primes P).Nonempty) (hK : 0 < K) (Z : ℕ → ℕ → σ)
    (ht : 0 < t) (ht' : t ≤ 1/3) :
    I u b (fun X n => 𝔼 p ∈ primes P, score P H (T (Z X n)) p n) ≤
      b * (K * Combine.price (primes P).card (Fintype.card σ) t) := by
  have he := I_adapted u b hs (fun p hp => (mem_primes.mp hp).2) Z
    (fun d p n => score P H (T d) p n / K) (fun d => (h d).steps hP hH hK) ht ht'
  simp only [div_eq_mul_inv, ← expect_mul] at he
  rw [I_mul_const _ _ (bdd_scores h hP hH hK Z), ← div_eq_mul_inv, div_le_iff₀ hK] at he
  exact he.trans_eq (by ring)

end Chowla.Combine
end
end

-- Chowla.Combine.Moments
/-! # The cost of clipping the tests

At each position the scores use earlier prime marks. Their negative tails
are dominated by the square of one plus the full prime mark mean.
-/

noncomputable section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Combine
open Law Erase

variable {P p q d : ℕ} {B K : ℝ}

theorem I_mark (u : Cut) (b : ℕ) (hd : 0 < d) :
    I u b (fun _ n => mark d n) = b := by
  have he (n : ℕ) : mark d n = (d : ℝ) * (if d ∣ n then 1 else 0) := by simp [mark]
  simp only [he]
  rw [I_const_mul u b _ (Swap.bdd_dvd d), Swap.I_dvd u b hd, mul_left_comm,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), mul_one]

private theorem I_mark_pair (u : Cut) (b : ℕ) (hp : p ∈ primes P) (hq : q ∈ primes P) :
    I u b (fun _ n => mark p n * mark q n) ≤
      b * (1 + if p = q then 2 * (P : ℝ) else 0) := by
  obtain ⟨⟨_,hmax⟩,hp'⟩ := mem_primes.mp hp
  have hq' := (mem_primes.mp hq).2
  by_cases h : p = q
  · subst q
    have he (n : ℕ) : mark p n * mark p n = (p : ℝ) * mark p n := by
      unfold mark
      split <;> simp
    have hb : Bdd (fun _ n => mark p n) := bdd_mark p 0
    simp only [he, ↓reduceIte]
    rw [I_const_mul u b _ hb, I_mark u b hp'.pos, mul_comm (p : ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((show (p : ℝ) ≤ 2*P by exact_mod_cast hmax.le).trans
        (le_add_of_nonneg_left zero_le_one)) (Nat.cast_nonneg _)
  · have hc := (Nat.coprime_primes hp' hq').mpr h
    have he (n : ℕ) : mark p n * mark q n = mark (p*q) n := by
      have he' : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
        ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
          fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      by_cases h₁ : p ∣ n <;> by_cases h₂ : q ∣ n <;> simp [mark, he', h₁, h₂]
    simp only [he, I_mark u b (Nat.mul_pos hp'.pos hq'.pos), ite_eq_right h, add_zero, mul_one]
    exact le_rfl

/-- The full mean has only the diagonal contribution beyond the square
of its mean. -/
theorem I_markMean_sq (u : Cut) (b : ℕ) (hs : (primes P).Nonempty) :
    I u b (fun X n => (markMean P X n)^2) ≤
      b * (1 + 2 * (P : ℝ) / (primes P).card) := by
  let F (p q : ℕ) : Obs := fun _ n => mark p n * mark q n
  have hF (p q : ℕ) : Bdd (F p q) := (bdd_mark p 0).mul (bdd_mark q 0)
  simp only [markMean, sq]
  simp only [expect_mul]
  simp only [mul_expect]
  rw [I_expect u b (primes P) (fun p X n => 𝔼 q ∈ primes P, F p q X n)
    (fun p _ => bdd_expect _ _ (fun q _ => hF p q))]
  apply expect_le hs
  intro p hp
  rw [I_expect u b (primes P) (F p) (fun q _ => hF p q)]
  calc
    _ ≤ 𝔼 q ∈ primes P, b * (1 + if p = q then 2 * (P : ℝ) else 0) :=
      expect_le_expect fun q hq => I_mark_pair u b hp hq
    _ = _ := by
      rw [← mul_expect, expect_add_distrib, expect_const hs, expect_eq_sum_div_card,
        sum_ite_eq, ite_eq_left hp]

def tail (P : ℕ) (B K : ℝ) (z : ℕ) : ℝ :=
  (64 * B^2 / K) * (1 + markMean P 0 z)^2

def tailCost (P : ℕ) (B K : ℝ) : ℝ :=
  (64 * B^2 / K) * (4 + 4 * P / (primes P).card)

theorem bdd_tail (P : ℕ) (B K : ℝ) : Bdd (fun _ n => tail P B K n) :=
  (bdd_const _).mul ((bdd_const 1).add (reads_markMean P).bdd).sq

theorem I_tail (u : Cut) (b : ℕ) (B : ℝ) (hK : 0 < K) (hs : (primes P).Nonempty) :
    I u b (fun _ n => tail P B K n) ≤ b * tailCost P B K := by
  have hM := (reads_markMean P).bdd
  have h := I_mono u b ((bdd_const 1).add hM).sq
    ((bdd_const 2).add ((bdd_const 2).mul hM.sq)) (fun X n => by
      linarith only [sq_nonneg (1 - markMean P X n)])
  rw [I_add _ _ (bdd_const 2) ((bdd_const 2).mul hM.sq), I_const, I_const_mul _ _ _ hM.sq] at h
  change I u b (fun X n => (64 * B^2 / K) * (1 + markMean P X n)^2) ≤ _
  unfold tailCost
  rw [I_const_mul u b _ ((bdd_const 1).add hM).sq, mul_left_comm (b : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h' := I_markMean_sq u b hs
  simp only [div_eq_mul_inv] at h' ⊢
  linarith only [h, h']

end Chowla.Combine
end
end

-- Chowla.Combine.Blocks
/-! # Aligned block assembly with all sliding windows controlled

A possible alignment is specified by the slot of the origin in its word.
For a fixed alignment any sliding window uses at most two words and one
initial slot. Averaging the loss over the alignments is exactly averaging
over the slots of the original word. No condition on the sample selector
is imposed.
-/

noncomputable section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Combine
open Law

variable {σ : Type*} {N : ℕ} [NeZero N]

def slot (r : Fin N) (n : ℕ) : Fin N := r + Fin.ofNat N n

private theorem slot_add (r : Fin N) (n : ℕ) (i : Fin N) :
    slot r (n+i.val) = slot r n + i := by
  unfold slot
  rw [add_assoc]
  congr 1
  apply Fin.ext
  rw [Fin.val_add]
  exact (Nat.mod_add_mod n N i.val).symm

/-- At positions before the first complete block the initial anchor is
clamped to zero. This keeps the dictionary bound valid at every n. -/
def aligned (Z : ℕ → ℕ → σ) (F : σ → Fin N → ℝ) (r : Fin N) : Obs :=
  fun X n => F (Z X (n - (slot r n).val)) (slot r n)

private def joinWords (F : σ → Fin N → ℝ) (d : Fin N × σ × σ) (i : Fin N) : ℝ :=
  F (if N ≤ d.1.val + i.val then d.2.2 else d.2.1) (d.1 + i)

/-- All the words produced by all alignments share a single dictionary. -/
theorem aligned_slides [Fintype σ] (Z : ℕ → ℕ → σ) (F : σ → Fin N → ℝ) :
    ∃ D : Finset (Fin N → ℝ), D.card ≤ N * (Fintype.card σ)^2 ∧
      ∀ r : Fin N, Slides N (aligned Z F r) D := by
  classical
  refine ⟨univ.image (joinWords F), card_image_le.trans ?_, ?_⟩
  · simp [sq]
  intro r X n
  let a := slot r n
  refine mem_image.mpr ⟨(a, Z X (n-a.val), Z X (n+N-a.val)), mem_univ _, ?_⟩
  funext i
  unfold aligned joinWords
  rw [slot_add]
  change F (if N ≤ a.val + i.val then Z X (n+N-a.val) else Z X (n-a.val)) (a+i) =
    F (Z X (n+i.val-(a+i).val)) (a+i)
  rw [Fin.val_add_eq_ite]
  split <;> congr 2 <;> omega

theorem assemble [Fintype σ] (u : Cut) (b : ℕ) {V Y : Obs}
    (hV : Bdd V) (hY : Bdd Y) (Z : ℕ → ℕ → σ)
    (F : σ → Fin N → ℝ) (hF : ∀ d i, |F d i| ≤ 1) :
    ∃ (C : Obs) (D : Finset (Fin N → ℝ)),
      UnitBound C ∧ Slides N C D ∧ D.card ≤ N * (Fintype.card σ)^2 ∧
      I u b (fun X n => V X n * (C X n - Y X n)^2) ≤
        I u b (fun X n => 𝔼 i : Fin N,
          V X (n+i.val) * (F (Z X n) i - Y X (n+i.val))^2) := by
  let G (i : Fin N) : Obs :=
    fun X n => V X n * (F (Z X (n-i.val)) i - Y X n)^2
  let E (r : Fin N) : Obs := fun X n => V X n * (aligned Z F r X n - Y X n)^2
  have hC (r : Fin N) : UnitBound (aligned Z F r) := fun _ _ => hF _ _
  have hE (r : Fin N) : Bdd (E r) := hV.mul (((hC r).bdd.sub hY).sq)
  have hG (i : Fin N) : Bdd (G i) := by
    have hf : UnitBound (fun X n => F (Z X (n-i.val)) i) := fun _ _ => hF _ _
    exact hV.mul (hf.bdd.sub hY).sq
  have he : (𝔼 r, I u b (E r)) = I u b (fun X n => 𝔼 i : Fin N,
      V X (n+i.val) * (F (Z X n) i - Y X (n+i.val))^2) := by
    calc
      _ = I u b (fun X n => 𝔼 r, E r X n) := (I_expect _ _ _ E (fun _ _ => hE _)).symm
      _ = I u b (fun X n => 𝔼 i, G i X n) := by
        apply I_congr
        intro X n _ _
        exact Fintype.expect_equiv (Equiv.addRight (Fin.ofNat N n)) _ _ fun _ => rfl
      _ = 𝔼 i, I u b (G i) := I_expect _ _ _ G fun _ _ => hG _
      _ = 𝔼 i : Fin N, I u b (fun X n => G i X (n+i.val)) :=
        expect_congr rfl fun i _ => (I_shift u b (hG i) i.val).symm
      _ = I u b (fun X n => 𝔼 i : Fin N, G i X (n+i.val)) :=
        (I_expect _ _ _ (fun i X n => G i X (n+i.val))
          (fun i _ => (hG i).comp (· + i.val))).symm
      _ = _ := by simp only [G, Nat.add_sub_cancel]
  obtain ⟨r, _, hr⟩ := exists_le_of_expect_le univ_nonempty he.le
  obtain ⟨D, hD, hslide⟩ := aligned_slides Z F
  exact ⟨_, D, hC r, hslide r, hD, hr⟩

end Chowla.Combine
end
end

-- Chowla.Combine.Clip
/-! # Clipping only the unfavorable side

An unexpectedly large negative coefficient is harmful only when its
prime is absent. Replacing it by the clipping threshold therefore costs
at most the lost coefficient, without an additional prime mark.
-/

noncomputable section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Combine
open Law Erase

variable {P H p : ℕ} {w B K : ℝ} {a : ℕ → ℝ}

theorem coefficient_bound (hs : (primes P).Nonempty) (hw : 0 ≤ w) (hw' : w ≤ B)
    (ha : ∀ p ∈ primes P, |a p| ≤ 1) (hp : p ∈ primes P) (z : ℕ) :
    -(8 * B * (1 + markMean P 0 z)) ≤ coefficient P p z w a ∧
      coefficient P p z w a ≤ 4*B := by
  have hB := hw.trans hw'
  have h (q : ℕ) (hq : q ∈ primes P) :
      0 ≤ w * (a p - a q)^2 ∧ w * (a p - a q)^2 ≤ 4 * B := by
    have hb : |a p - a q| ≤ 2 :=
      (abs_sub _ _).trans (by linarith only [ha p hp, ha q hq])
    have hb' : (a p - a q)^2 ≤ 4 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans (by norm_num)
    rw [mul_comm (4:ℝ)]
    exact ⟨mul_nonneg hw (sq_nonneg _), mul_le_mul hw' hb' (sq_nonneg _) hB⟩
  constructor
  · calc
      _ = 𝔼 q ∈ primes P, -(8*B*(1 + mark q z)) := by
        rw [expect_neg_distrib, ← mul_expect, expect_add_distrib, expect_const hs]
        rfl
      _ ≤ _ := by
        refine expect_le_expect fun q hq => ?_
        have hq' := mark_nonneg q z
        have hlo : -(1 + 2 * mark q z) ≤
            (if q < p then 1 - 2 * mark q z else -1) := by split <;> linarith
        obtain ⟨h₀,h₁⟩ := h q hq
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hlo h₀)
        rw [neg_mul, neg_le_neg_iff]
        refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
        linarith only [hB]
  · refine expect_le hs fun q hq => ?_
    obtain ⟨h₀,h₁⟩ := h q hq
    refine (mul_le_of_le_one_left h₀ ?_).trans h₁
    have := mark_nonneg q z
    split <;> linarith

/-- If x is clipped upwards to −K, the one-sided loss after multiplying
by m−1 is at most A²/K whenever m is nonnegative and x is at least −A. -/
private theorem clip_cost {x A m : ℝ} (hx : -A ≤ x) (hm : 0 ≤ m) (hK : 0 < K) :
    (m-1) * x ≤ (m-1) * max (-K) x + A^2/K := by
  rcases le_total (-K) x with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_right (by positivity)
  rw [max_eq_left h]
  have ha : K ≤ A := by linarith
  have he : A ≤ A^2 / K := (le_div_iff₀ hK).mpr (by
    rw [sq]
    exact mul_le_mul_of_nonneg_left ha (hK.le.trans ha))
  linarith only [mul_le_mul_of_nonneg_left h hm, hx, he, hK]

/-- The bounded test used in the exposure estimate. -/
def clipped (P H : ℕ) (K : ℝ) (W : Fin (P*H) → ℝ) (A : ℕ → Fin (P*H) → ℝ) : Test P H :=
  fun p v z => max (-K) (coefficient P p z (W v) (fun q => A q v))

variable {W : Fin (P*H) → ℝ} {A : ℕ → Fin (P*H) → ℝ}

theorem clipped_earlier (hs : (primes P).Nonempty) (hW : ∀ v, 0 ≤ W v ∧ W v ≤ B)
    (hA : ∀ p ∈ primes P, ∀ v, |A p v| ≤ 1) (hK : 0 < K) (hBK : 4*B ≤ K) :
    Earlier P H K (clipped P H K W A) := by
  constructor
  · intro p hp v z
    have hh := coefficient_bound (a := fun q => A q v) hs (hW v).1 (hW v).2
      (fun q hq => hA q hq v) hp z
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (hh.2.trans hBK)⟩
  · intro p hp r hr v z
    unfold clipped coefficient
    congr 1
    refine expect_congr rfl fun q hq => ?_
    by_cases h : q < p
    · rw [mark_add_dvd (hr q hq h)]
    rw [ite_eq_right h, ite_eq_right h]

theorem point_clipped (hs : (primes P).Nonempty) (hW : ∀ v, 0 ≤ W v ∧ W v ≤ B)
    (hA : ∀ p ∈ primes P, ∀ v, |A p v| ≤ 1) (hK : 0 < K)
    (v : Fin (P*H)) (z : ℕ) (y : ℝ) :
    newError P z (W v) (fun p => A p v) y ≤
      8 * oldError P z (W v) (fun p => A p v) y +
      2 * ((𝔼 p ∈ primes P, (mark p z - 1) * clipped P H K W A p v z) + tail P B K z) := by
  refine (point_le hs z (hW v).1 _ _).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  rw [← expect_const hs (tail P B K z), ← expect_add_distrib]
  refine expect_le_expect fun p hp => ?_
  have hh := coefficient_bound (a := fun q => A q v) hs (hW v).1 (hW v).2
    (fun q hq => hA q hq v) hp z
  refine (clip_cost hh.1 (mark_nonneg p z) hK).trans_eq ?_
  unfold clipped tail
  ring

end Chowla.Combine
end
end

-- Chowla.Combine.Upper
/-! # Combining the fitted rows into one upper-scale word -/

noncomputable section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Combine
open Law Erase

variable {σ : Type*} {P H : ℕ} {B K t : ℝ} {Y : Obs}
  {W : ℕ → ℝ} {Z : ℕ → ℕ → σ} {A : σ → ℕ → Fin (P*H) → ℝ}

/-- Contents available in a record. The decoder may prescribe arbitrary
bounded outputs on records which do not actually occur. -/
structure Decodes (P H : ℕ) (B : ℝ) (W : ℕ → ℝ) (Z : ℕ → ℕ → σ)
    (A : σ → ℕ → Fin (P*H) → ℝ) : Prop where
  bound : ∀ d, ∀ p ∈ primes P, ∀ v, |A d p v| ≤ 1
  weights : ∃ V : σ → Fin (P*H) → ℝ, (∀ d v, 0 ≤ V d v ∧ V d v ≤ B) ∧
    ∀ X n v, V (Z X n) v = W (n+v.val)

theorem Decodes.weight_le (h : Decodes P H B W Z A) (hP : 0 < P) (hH : 0 < H) (n : ℕ) :
    0 ≤ W n ∧ W n ≤ B := by
  obtain ⟨V,hV,he⟩ := h.weights
  simpa only [he, Nat.add_zero] using hV (Z 0 n) ⟨0, Nat.mul_pos hP hH⟩

theorem Decodes.weight_bdd (h : Decodes P H B W Z A) (hP : 0 < P) (hH : 0 < H) :
    Bdd (fun _ n => W n) :=
  ⟨B, fun _ n => (abs_of_nonneg (h.weight_le hP hH n).1).le.trans (h.weight_le hP hH n).2⟩

def rowLoss (P H : ℕ) (W : ℕ → ℝ) (Z : ℕ → ℕ → σ) (A : σ → ℕ → Fin (P*H) → ℝ)
    (Y : Obs) : Obs := fun X n =>
  𝔼 p ∈ primes P, 𝔼 v : Fin (P*H),
    mark p (n+v.val) * W (n+v.val) * (1 + otherMark P p (n+v.val)) *
      (A (Z X n) p v - Y X (n+v.val))^2

theorem bdd_otherMark (P p : ℕ) : Bdd (fun _ n => otherMark P p n) := by
  apply bdd_expect (primes P) (fun q _ n => if q = p then 0 else mark q n)
  intro q _
  by_cases h : q = p
  · simp only [ite_eq_left h]
    exact bdd_const _
  simp only [ite_eq_right h]
  exact bdd_mark q 0

theorem Decodes.bdd_rowLoss (h : Decodes P H B W Z A) (hP : 0 < P) (hH : 0 < H)
    (hY : Bdd Y) : Bdd (rowLoss P H W Z A Y) := by
  apply bdd_expect (primes P) (fun p X n => 𝔼 v : Fin (P*H),
    mark p (n+v.val) * W (n+v.val) * (1 + otherMark P p (n+v.val)) *
      (A (Z X n) p v - Y X (n+v.val))^2)
  intro p hp
  apply bdd_expect univ (fun (v : Fin (P*H)) X n =>
    mark p (n+v.val) * W (n+v.val) * (1 + otherMark P p (n+v.val)) *
      (A (Z X n) p v - Y X (n+v.val))^2)
  intro v _
  have ha : UnitBound (fun X n => A (Z X n) p v) := fun _ _ => h.bound _ p hp v
  exact (((bdd_mark p v.val).mul ((h.weight_bdd hP hH).comp (· + v.val))).mul
    ((bdd_const 1).add ((bdd_otherMark P p).comp (· + v.val)))).mul
      (ha.bdd.sub (hY.comp (· + v.val))).sq

def combined (P H : ℕ) (A : σ → ℕ → Fin (P*H) → ℝ) (d : σ) (v : Fin (P*H)) : ℝ :=
  -center P (fun p => A d p v)

theorem Decodes.combined_bound (h : Decodes P H B W Z A) (hs : (primes P).Nonempty)
    (d : σ) (v : Fin (P*H)) : |combined P H A d v| ≤ 1 :=
  (abs_neg _).le.trans (center_bound hs fun p hp => h.bound d p hp v)

def combinedLoss (P H : ℕ) (W : ℕ → ℝ) (Z : ℕ → ℕ → σ)
    (A : σ → ℕ → Fin (P*H) → ℝ) (Y : Obs) : Obs := fun X n =>
  𝔼 v : Fin (P*H), markMean P X (n+v.val) * W (n+v.val) *
    (combined P H A (Z X n) v - (-Y X (n+v.val)))^2

theorem Decodes.bdd_combinedLoss (h : Decodes P H B W Z A) (hP : 0 < P) (hH : 0 < H)
    (hs : (primes P).Nonempty) (hY : Bdd Y) : Bdd (combinedLoss P H W Z A Y) := by
  have hn : Bdd (fun X n => -Y X n) := by simpa using (bdd_const (-1)).mul hY
  apply bdd_expect univ (fun (v : Fin (P*H)) X n => markMean P X (n+v.val) * W (n+v.val) *
    (combined P H A (Z X n) v - (-Y X (n+v.val)))^2)
  intro v _
  have hc : UnitBound (fun X n => combined P H A (Z X n) v) :=
    fun _ _ => h.combined_bound hs _ v
  exact (((reads_markMean P).bdd.mul (h.weight_bdd hP hH)).comp (· + v.val)).mul
    (hc.bdd.sub (hn.comp (· + v.val))).sq

def penalty (P D : ℕ) (B K t : ℝ) : ℝ :=
  K * Combine.price (primes P).card D t + tailCost P B K

/-- The cutoff selector can be arbitrary, even a function of all prime residues. -/
theorem Decodes.combined_le [Fintype σ] (h : Decodes P H B W Z A)
    (hP : 0 < P) (hH : 0 < H) (hs : (primes P).Nonempty) (hY : Bdd Y)
    (hK : 0 < K) (hBK : 4*B ≤ K) (ht : 0 < t) (ht' : t ≤ 1/3) (u : Cut) (b : ℕ) :
    I u b (combinedLoss P H W Z A Y) ≤ 8 * I u b (rowLoss P H W Z A Y) +
      2 * b * penalty P (Fintype.card σ) B K t := by
  let : NeZero (P*H) := ⟨(Nat.mul_pos hP hH).ne'⟩
  obtain ⟨V,hV,hW⟩ := h.weights
  let F (d : σ) := clipped P H K (V d) (A d)
  have he (d : σ) : Earlier P H K (F d) := clipped_earlier hs (hV d) (h.bound d) hK hBK
  let S : Obs := fun X n => 𝔼 p ∈ primes P, score P H (F (Z X n)) p n
  let U : Obs := fun _ n => 𝔼 v : Fin (P*H), tail P B K (n+v.val)
  have hS : Bdd S := bdd_scores he hP hH hK Z
  have hU : Bdd U := bdd_expect univ (fun (v : Fin (P*H)) _ n => tail P B K (n+v.val))
    (fun v _ => (bdd_tail P B K).comp (· + v.val))
  have hR := h.bdd_rowLoss hP hH hY
  have hpt (X n : ℕ) : combinedLoss P H W Z A Y X n ≤
      8 * rowLoss P H W Z A Y X n + 2 * (S X n + U X n) := by
    have hav := expect_le_expect (s := univ) (fun (v : Fin (P*H)) _ =>
      point_clipped hs (hV (Z X n)) (h.bound (Z X n)) hK v (n+v.val) (Y X (n+v.val)))
    simp only [newError, oldError, hW, expect_add_distrib, ← mul_expect] at hav
    unfold combinedLoss combined rowLoss S U score F
    simp only [neg_sub_neg, sub_sq_comm (Y X _), markMean, expect_mul]
    rw [expect_comm (primes P) univ, expect_comm (primes P) univ]
    exact hav
  refine (I_mono u b (h.bdd_combinedLoss hP hH hs hY)
    (((bdd_const 8).mul hR).add ((bdd_const 2).mul (hS.add hU))) hpt).trans ?_
  rw [I_add _ _ ((bdd_const 8).mul hR) ((bdd_const 2).mul (hS.add hU)),
    I_const_mul _ _ _ hR, I_const_mul _ _ _ (hS.add hU), I_add _ _ hS hU]
  have h₁ : I u b S ≤ b * (K * Combine.price (primes P).card (Fintype.card σ) t) :=
    I_scores u b he hP hH hs hK Z ht ht'
  have h₂ : I u b U ≤ b * tailCost P B K := by
    unfold U
    rw [I_average_shift u b (bdd_tail P B K) univ univ_nonempty (fun i : Fin (P*H) => i.val)]
    exact I_tail u b B hK hs
  unfold penalty
  linarith only [h₁, h₂]

/-- A common upper prediction, with the sign already reversed for use
on the quotient grid. Its dictionary controls every sliding window. -/
theorem Decodes.upper [Fintype σ] (h : Decodes P H B W Z A)
    (hP : 0 < P) (hH : 0 < H) (hs : (primes P).Nonempty) (hY : Bdd Y)
    (hK : 0 < K) (hBK : 4*B ≤ K) (ht : 0 < t) (ht' : t ≤ 1/3) (u : Cut) (b : ℕ) :
    ∃ (C : Obs) (D : Finset (Fin (P*H) → ℝ)),
      UnitBound C ∧ Slides (P*H) C D ∧ D.card ≤ P*H * (Fintype.card σ)^2 ∧
      I u b (fun X n => markMean P X n * W n * (C X n + Y X n)^2) ≤
        8 * I u b (rowLoss P H W Z A Y) + 2 * b * penalty P (Fintype.card σ) B K t := by
  let : NeZero (P*H) := ⟨(Nat.mul_pos hP hH).ne'⟩
  have hn : Bdd (fun X n => -Y X n) := by simpa using (bdd_const (-1)).mul hY
  obtain ⟨C,D,hC,hD,hsize,herr⟩ := assemble u b
    ((reads_markMean P).bdd.mul (h.weight_bdd hP hH)) hn Z
    (combined P H A) (h.combined_bound hs)
  refine ⟨C,D,hC,hD,hsize,?_⟩
  have hu := h.combined_le hP hH hs hY hK hBK ht ht' u b
  exact (by simpa only [sub_neg_eq_add] using herr.trans hu)

end Chowla.Combine
end
end

-- Chowla.Combine.Transfer
/-! # Returning a common prediction to the quotient grid

On a multiple of p, the common upper prediction has been given the sign
opposite to the fitted upper word. The negative sign of a prime therefore
restores the original prediction at the lower scale.
-/

noncomputable section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Combine
open Law Erase

variable {σ : Type*} {P H p T F : ℕ} {B K t τ θ : ℝ} {Y C : Obs}
  {W : ℕ → ℝ} {Z : ℕ → ℕ → σ} {A : σ → ℕ → Fin (P*H) → ℝ} {u : Cut}

def lowCost (u : Cut) (T P : ℕ) (W : ℕ → ℝ) (Y C : Obs) : ℝ :=
  (𝔼 p ∈ primes P, I u (16*T) (fun X n => W n * |Y X n - C X (p*n)|)) / (T : ℝ)

private theorem mass_pull (u : Cut) (hp : p ∈ primes P)
    (hW : Bdd (fun _ n => W n)) (hw : ∀ n, 0 ≤ W n) (hwp : ∀ n, W (p*n) = W n)
    (hY : Bdd Y) (hC : Bdd C) (T : ℕ) :
    P * I u (16*T) (fun X n => W n * (C X (p*n) + Y X (p*n))^2) ≤
      I u (T*P*32) (fun X n => mark p n * W n * (C X n + Y X n)^2) := by
  obtain ⟨⟨hl,hu⟩, hp'⟩ := mem_primes.mp hp
  have hB := hW.mul ((hC.add hY).sq.comp (p * ·))
  have htime : p*(16*T) ≤ T*P*32 := by
    linarith only [Nat.mul_le_mul_right T hu.le]
  have hm : Bdd (fun _ n => mark p n) := bdd_mark p 0
  refine le_trans ?_ (I_prefix u htime ((hm.mul hW).mul (hC.add hY).sq) fun X n =>
    mul_nonneg (mul_nonneg (mark_nonneg _ _) (hw _)) (sq_nonneg _))
  simp only [mark, ite_mul, zero_mul]
  rw [I_dilate u (16*T) (fun X n => (p : ℝ) * W n * (C X n + Y X n)^2) hp'.pos]
  simp only [hwp, mul_assoc]
  rw [I_const_mul u (16*T) _ hB]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl)
    (I_nonneg u (16*T) hB fun X n => mul_nonneg (hw n) (sq_nonneg _))

private theorem young (x y z τ : ℝ) :
    τ * |x-y| ≤ τ^2 + (y+z)^2 + (z+x)^2 := by
  have h := sq_nonneg (2*τ - |x-y|)
  have he := sq_abs (x-y)
  linarith only [h, he, sq_nonneg (x+y+2*z), sq_nonneg (y+z), sq_nonneg (z+x)]

private theorem low_cost_prime (hP : 0 < P) (hp : p ∈ primes P)
    (hY : Fit u F Y (t^2)) (hF : T*P*32 ≤ F) (hC : UnitBound C)
    (hW : Bdd (fun _ n => W n)) (hw : ∀ n, 0 ≤ W n ∧ W n ≤ B)
    (hwp : ∀ n, W (p*n) = W n)
    (hm : I u (16*T) (fun _ n => W n) ≤ (16*T : ℝ)) (τ : ℝ) :
    τ * I u (16*T) (fun X n => W n * |Y X n - C X (p*n)|) ≤
      τ^2 * (16*T : ℝ) + I u (T*P*32) (fun X n =>
        mark p n * W n * (C X n + Y X n)^2) / P + B * (4*t^2) := by
  have hB := (hw 0).1.trans (hw 0).2
  have hp' := (mem_primes.mp hp).2
  have htime : p*(16*T) ≤ F := by
    apply le_trans _ hF
    linarith only [Nat.mul_le_mul_right T (mem_primes.mp hp).1.2.le]
  have hcov : I u (16*T) (fun X n => (Y X (p*n) + Y X n)^2) ≤ 4*t^2 := by
    simpa only [sqerr, L_prime hp', neg_one_mul, sub_neg_eq_add]
      using hY.covariance hp'.pos htime
  have h₁ := hW.mul (hY.bound.bdd.sub (hC.bdd.comp (p * ·))).abs
  have h₂ := (bdd_const (τ^2)).mul hW
  have h₃ := hW.mul ((hC.bdd.add hY.bound.bdd).sq.comp (p * ·))
  have h₄ := ((hY.bound.bdd.comp (p * ·)).add hY.bound.bdd).sq
  have h₅ := (bdd_const B).mul h₄
  have hpt := I_mono u (16*T) ((bdd_const τ).mul h₁) ((h₂.add h₃).add h₅) (by
    intro X n
    linarith only [mul_le_mul_of_nonneg_left (young (Y X n) (C X (p*n)) (Y X (p*n)) τ) (hw n).1,
      mul_le_mul_of_nonneg_right (hw n).2 (sq_nonneg (Y X (p*n) + Y X n))])
  rw [I_const_mul _ _ _ h₁, I_add _ _ (h₂.add h₃) h₅, I_add _ _ h₂ h₃,
    I_const_mul _ _ _ hW, I_const_mul _ _ _ h₄] at hpt
  have hmass := mass_pull u hp hW (fun n => (hw n).1) hwp hY.bound.bdd hC.bdd T
  rw [mul_comm (P : ℝ), ← le_div_iff₀ (Nat.cast_pos.mpr hP : (0:ℝ) < P)] at hmass
  exact hpt.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hm (sq_nonneg _)) hmass)
    (mul_le_mul_of_nonneg_left hcov hB))

/-- The bound is linear in the upper squared error, which can then be
averaged over all the initial segment data before fixing a tolerance. -/
theorem low_cost_le (hP : 0 < P) (hT : 0 < T) (hs : (primes P).Nonempty)
    (hY : Fit u F Y (t^2)) (hF : T*P*32 ≤ F) (hC : UnitBound C)
    (hW : Bdd (fun _ n => W n)) (hw : ∀ n, 0 ≤ W n ∧ W n ≤ B)
    (hwp : ∀ p ∈ primes P, ∀ n, W (p*n) = W n)
    (hm : I u (16*T) (fun _ n => W n) ≤ (16*T : ℝ)) (τ : ℝ) :
    τ * lowCost u T P W Y C ≤ 16*τ^2 + (1 / (T*P : ℝ)) *
      I u (T*P*32) (fun X n => markMean P X n * W n * (C X n + Y X n)^2) + 4*B*t^2 := by
  have h := expect_le_expect (s := primes P) (fun _ hp =>
    low_cost_prime hP hp hY hF hC hW hw (hwp _ hp) hm τ)
  simp only [expect_add_distrib, expect_const hs, ← mul_expect, ← expect_div] at h
  have hZ (p : ℕ) : Bdd (fun X n => mark p n * W n * (C X n + Y X n)^2) :=
    ((bdd_mark p 0).mul hW).mul (hC.bdd.add hY.bound.bdd).sq
  rw [← I_expect u (T*P*32) (primes P)
    (fun p X n => mark p n * W n * (C X n + Y X n)^2) (fun p _ => hZ p)] at h
  have hB := (hw 0).1.trans (hw 0).2
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  unfold lowCost
  simp only [markMean, expect_mul]
  rw [← mul_div_assoc]
  refine (div_le_div_of_nonneg_right h (Nat.cast_nonneg T)).trans ?_
  rw [add_div]
  apply add_le_add
  · exact le_of_eq (by field_simp)
  · exact (div_le_self (by positivity) hT').trans_eq (by ring)

/-- Combination at one fixed initial segment. The sign is chosen so that C on the
prime multiples predicts Y on the lower scale. -/
theorem Decodes.lower [Fintype σ] (h : Decodes P H B W Z A)
    (hP : 0 < P) (hH : 0 < H) (hT : 0 < T) (hs : (primes P).Nonempty)
    (hY : Fit u F Y (t^2)) (hF : T*P*32 ≤ F)
    (hwp : ∀ p ∈ primes P, ∀ n, W (p*n) = W n)
    (hm : I u (16*T) (fun _ n => W n) ≤ (16*T : ℝ))
    (hK : 0 < K) (hBK : 4*B ≤ K) (hθ : 0 < θ) (hθ' : θ ≤ 1/3) (τ : ℝ) :
    ∃ (C : Obs) (D : Finset (Fin (P*H) → ℝ)),
      UnitBound C ∧ Slides (P*H) C D ∧ D.card ≤ P*H * (Fintype.card σ)^2 ∧
      τ * lowCost u T P W Y C ≤ 16*τ^2 + 8 * before u T P H W Z A Y +
        64 * penalty P (Fintype.card σ) B K θ + 4*B*t^2 := by
  obtain ⟨C,D,hC,hD,hcard,hcost⟩ := h.upper hP hH hs hY.bound.bdd hK hBK hθ hθ' u (T*P*32)
  refine ⟨C,D,hC,hD,hcard,?_⟩
  refine (low_cost_le hP hT hs hY hF hC (h.weight_bdd hP hH)
    (h.weight_le hP hH) hwp hm τ).trans ?_
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcost
    (show 0 ≤ 1 / (T*P : ℝ) by positivity))) le_rfl).trans_eq ?_
  change _ = 16*τ^2 + 8 * (1 / (T*P : ℝ) * I u (T*P*32) (rowLoss P H W Z A Y)) +
    64 * penalty P (Fintype.card σ) B K θ + 4*B*t^2
  push_cast
  field_simp
  ring

end Chowla.Combine
end
end

-- Chowla.Join.CRT
/-! # Differences of uniform multiples in a cyclic group

For coprime steps the representatives need not form subgroups. Place
each pair in a slot indexed by its difference and a quotient, allowing
one extra slot for the change from a wrapped to an ordinary difference.
Centering the test bounds the error by the number of empty slots.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace Chowla.Join

/-- Residues whose canonical representatives are divisible by the step. -/
def multiples (L p : ℕ) [NeZero L] : Finset (ZMod L) :=
  univ.filter fun x => p ∣ x.val

@[simp] theorem mem_multiples {L p : ℕ} [NeZero L] {x : ZMod L} :
    x ∈ multiples L p ↔ p ∣ x.val := by
  simp [multiples]

theorem multiples_nonempty (L p : ℕ) [NeZero L] : (multiples L p).Nonempty :=
  ⟨0, by simp⟩

variable {L P p q : ℕ} [NeZero L]

/-- Rounding the representative down to a multiple and retaining the
remainder gives this lower bound even if the step does not divide L. -/
theorem le_card_multiples_mul (L : ℕ) [NeZero L] (hp : 0 < p) :
    L ≤ (multiples L p).card * p := by
  let f : ZMod L → ZMod L × ℕ := fun x => (↑(p * (x.val / p)), x.val % p)
  have hval (x : ZMod L) : (f x).1.val = p * (x.val / p) :=
    ZMod.val_natCast_of_lt ((Nat.mul_div_le x.val p).trans_lt x.val_lt)
  have hmap : Set.MapsTo f (↑(univ : Finset (ZMod L))) (↑(multiples L p ×ˢ range p)) := by
    intro x _
    exact mem_product.mpr ⟨mem_multiples.mpr ((hval x).symm ▸ dvd_mul_right p _),
      mem_range.mpr (Nat.mod_lt x.val hp)⟩
  have hinj : Set.InjOn f (↑(univ : Finset (ZMod L))) := by
    intro x _ y _ hxy
    have hrecon (z : ZMod L) : (f z).2 + (f z).1.val = z.val := by
      rw [hval]
      exact Nat.mod_add_div _ _
    exact ZMod.val_injective L ((hrecon x).symm.trans (by rw [hxy, hrecon]))
  simpa only [card_univ, ZMod.card, card_product, card_range] using
    card_le_card_of_injOn f hmap hinj

/-- On a fixed difference the representative of the second coordinate has
one possible jump. Increment the quotient at this jump. -/
private def slot (p q : ℕ) (z : ZMod L × ZMod L) : ℕ × ZMod L :=
  (z.1.val / (p * q) + (if z.2.val ≤ z.1.val then 1 else 0), z.1 - z.2)

private theorem slot_inj_ordered (hpq : p.Coprime q) {x y z w : ZMod L}
    (hx : p ∣ x.val) (hy : q ∣ y.val) (hz : p ∣ z.val) (hw : q ∣ w.val)
    (hxz : x.val ≤ z.val) (he : slot p q (x,y) = slot p q (z,w)) :
    (x,y) = (z,w) := by
  change (x.val / (p*q) + (if y.val ≤ x.val then 1 else 0), x - y) =
    (z.val / (p*q) + (if w.val ≤ z.val then 1 else 0), z - w) at he
  obtain ⟨hk, hd⟩ := Prod.mk.inj he
  have hh : x.val / (p*q) = z.val / (p*q) ∧ z.val - x.val = w.val - y.val := by
    by_cases hxy : y.val ≤ x.val
    · by_cases hzw : w.val ≤ z.val
      · rw [ite_eq_left hxy, ite_eq_left hzw] at hk
        have h := congrArg ZMod.val hd
        rw [ZMod.val_sub hxy, ZMod.val_sub hzw] at h
        omega
      · have hyw : y.val ≤ w.val := by omega
        have h := congrArg ZMod.val (sub_eq_sub_iff_sub_eq_sub.mp hd.symm)
        rw [ZMod.val_sub hxz, ZMod.val_sub hyw] at h
        omega
    · by_cases hzw : w.val ≤ z.val
      · rw [ite_eq_right hxy, ite_eq_left hzw] at hk
        have h := Nat.div_le_div_right (c := p*q) hxz
        omega
      · rw [ite_eq_right hxy, ite_eq_right hzw] at hk
        have h := congrArg ZMod.val (show y - x = w - z by
          rw [← neg_sub, hd, neg_sub])
        rw [ZMod.val_sub (not_le.mp hxy).le, ZMod.val_sub (not_le.mp hzw).le] at h
        omega
  have hmod : x.val % (p*q) = z.val % (p*q) :=
    (Nat.modEq_iff_dvd' hxz).mpr
      (hpq.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub hz hx) (hh.2.symm ▸ Nat.dvd_sub hw hy))
  have h : x = z := ZMod.val_injective L (by
    calc
      x.val = x.val % (p*q) + p*q * (x.val / (p*q)) := (Nat.mod_add_div _ _).symm
      _ = z.val := by rw [hmod, hh.1, Nat.mod_add_div])
  subst z
  exact Prod.ext rfl (sub_right_inj.mp hd)

private theorem slot_inj (L : ℕ) [NeZero L] (hpq : p.Coprime q) :
    Set.InjOn (slot (L := L) p q) ↑((multiples L p ×ˢ multiples L q) : Finset _) := by
  rintro ⟨x,y⟩ hxy ⟨z,w⟩ hzw he
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  obtain ⟨hz,hw⟩ := mem_product.mp hzw
  simp only [mem_multiples] at hx hy hz hw
  rcases le_total x.val z.val with h | h
  · exact slot_inj_ordered hpq hx hy hz hw h he
  · exact (slot_inj_ordered hpq hz hw hx hy h he.symm).symm

/-- A centered bounded function on a rectangle sums to zero. An injective
sample of the rectangle thus has discrepancy controlled by its complement. -/
private theorem expect_slot_bound {α β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]
    (S : Finset α) (f : α → ℕ × β) (k : ℕ) (hi : Set.InjOn f (↑S))
    (hf : ∀ z ∈ S, (f z).1 < k) (B : β → ℂ) (hB : ∀ t, ‖B t‖ ≤ 1) :
    (S.card : ℝ) * ‖(𝔼 z ∈ S, B (f z).2) - 𝔼 t, B t‖ ≤
      ((k * Fintype.card β - S.card : ℕ) : ℝ) * 2 := by
  let T := range k ×ˢ (univ : Finset β)
  have hsub : S.image f ⊆ T := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    exact mem_product.mpr ⟨mem_range.mpr (hf z hz), mem_univ _⟩
  let m : ℂ := 𝔼 t, B t
  let g : ℕ × β → ℂ := fun z => m - B z.2
  have hm : ‖m‖ ≤ 1 := (RCLike.norm_expect_le (K := ℂ)).trans
    (expect_le univ_nonempty (fun t _ => hB t))
  have hzero : ∑ z ∈ T, g z = 0 := by
    unfold T
    rw [sum_product]
    apply sum_eq_zero
    intro i _
    simp only [g, m, sum_sub_distrib, sum_const, card_smul_expect, sub_self]
  have hsum : ∑ z ∈ T \ S.image f, g z =
      (S.card : ℂ) * ((𝔼 z ∈ S, B (f z).2) - m) := by
    rw [sum_sdiff_eq_sub hsub, hzero, sum_image hi, zero_sub]
    simp only [g, sum_sub_distrib, sum_const, nsmul_eq_mul, neg_sub, mul_sub, card_mul_expect]
  have hg (z : ℕ × β) : ‖g z‖ ≤ 2 :=
    (norm_sub_le m (B z.2)).trans ((add_le_add hm (hB z.2)).trans_eq one_add_one_eq_two)
  have h := norm_sum_le_of_le (T \ S.image f) (n := fun _ => 2) (fun z _ => hg z)
  rw [hsum, norm_mul, Complex.norm_natCast, sum_const, nsmul_eq_mul,
    card_sdiff_of_subset hsub, card_image_of_injOn hi] at h
  simpa only [T, card_product, card_range, card_univ] using h

/-- The product of the two progression cardinalities is at least L²/(pq). -/
private theorem pair_count_lower (L : ℕ) [NeZero L] (hp : 0 < p) (hq : 0 < q) :
    L * L ≤ (multiples L p ×ˢ multiples L q).card * (p * q) := by
  rw [card_product, mul_mul_mul_comm]
  exact Nat.mul_le_mul (le_card_multiples_mul L hp) (le_card_multiples_mul L hq)

/-- The first two samples have total discrepancy at most 4L before
normalization. This does not require any coprimality with the group order. -/
theorem crt_sum_bound (hp : 0 < p) (hq : 0 < q) (hpq : p.Coprime q)
    (B : ZMod L → ℂ) (hB : ∀ x, ‖B x‖ ≤ 1) :
    ((multiples L p ×ˢ multiples L q).card : ℝ) *
      ‖(𝔼 x ∈ multiples L p, 𝔼 y ∈ multiples L q, B (x - y)) - 𝔼 u, B u‖ ≤
        4 * (L : ℝ) := by
  let S := multiples L p ×ˢ multiples L q
  let k := L / (p*q) + 2
  have hslot (z : ZMod L × ZMod L) (_ : z ∈ S) : (slot p q z).1 < k := by
    have h := Nat.div_le_div_right (c := p*q) z.1.val_lt.le
    simp only [slot, k]
    split <;> omega
  have hcard : L / (p*q) * L ≤ S.card := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp hq)
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans (pair_count_lower L hp hq)
  have hmiss : (k * L - S.card) * 2 ≤ 4 * L := by
    unfold k
    rw [Nat.add_mul]
    omega
  have h := expect_slot_bound S (slot p q) k (slot_inj L hpq) hslot B hB
  rw [ZMod.card] at h
  rw [← expect_product' (multiples L p) (multiples L q) (fun x y => B (x - y))]
  exact h.trans (by exact_mod_cast hmiss)

/-- Uniform difference estimate for two coprime steps in the same dyadic
band, tested against any one-bounded complex function. -/
theorem crt_mean_sub (hP : 0 < P) (hL : 4 * P ≤ L)
    (hp : P ≤ p) (hp' : p < 2 * P) (hq : P ≤ q) (hq' : q < 2 * P)
    (hpq : p.Coprime q) (B : ZMod L → ℂ) (hB : ∀ x, ‖B x‖ ≤ 1) :
    ‖(𝔼 x ∈ multiples L p, 𝔼 y ∈ multiples L q, B (x - y)) - 𝔼 u, B u‖ ≤
      32 * (P : ℝ)^2 / L := by
  let S := multiples L p ×ˢ multiples L q
  have hpos : 0 < S.card :=
    card_pos.mpr ((multiples_nonempty L p).product (multiples_nonempty L q))
  have hsize : 4 * L * L ≤ S.card * (32 * P^2) := by
    calc
      4 * L * L = 4 * (L * L) := mul_assoc _ _ _
      _ ≤ 4 * (S.card * (p * q)) :=
        Nat.mul_le_mul_left _ (pair_count_lower L (hP.trans_le hp) (hP.trans_le hq))
      _ ≤ 4 * (S.card * (2 * P * (2 * P))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp'.le hq'.le))
      _ = S.card * (16 * P^2) := by ring
      _ ≤ S.card * (32 * P^2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide : 16 ≤ 32))
  have hL' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hpos
  apply (le_div_iff₀ hL').mpr
  apply le_of_mul_le_mul_left _ hs
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right
    (crt_sum_bound (hP.trans_le hp) (hP.trans_le hq) hpq B hB) hL'.le).trans
      (by exact_mod_cast hsize)

end Chowla.Join
end

-- Chowla.Join.Measure
/-! # Small differences of two uniform multiples

In the central window, a difference that changes by a period when lifted
to the integers must connect two endpoints. We count those pairs before
normalizing, so no divisibility of the period is needed.
-/

noncomputable section

noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Join

/-- Distribution of the cyclic difference between two uniform multiples. -/
def mu (L p : ℕ) [NeZero L] (x : ZMod L) : ℝ :=
  𝔼 a ∈ multiples L p, 𝔼 b ∈ multiples L p, if b - a = x then (1 : ℝ) else 0

/-- Main term on signed differences that are ordinary multiples. -/
def ideal (L p : ℕ) [NeZero L] (x : ZMod L) : ℝ :=
  if (p : ℤ) ∣ x.valMinAbs then (p : ℝ) / L else 0

theorem mu_expect (L p : ℕ) [NeZero L] (F : ZMod L → ℝ) :
    (𝔼 a ∈ multiples L p, 𝔼 b ∈ multiples L p, F (b - a)) =
      ∑ x : ZMod L, mu L p x * F x := by
  simp only [mu, expect_mul, ite_mul, one_mul, zero_mul]
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro a _
  rw [← expect_sum_comm]
  simp

/-- A set of distinct multiples in an interval of length d has at most
one more element than the integer part of d / p. -/
private theorem count_residue {α : Type*} (S : Finset α) (f : α → ℤ) {p d : ℕ} {c : ℤ}
    (hf : ∀ z ∈ S, (p : ℤ) ∣ f z) (hinj : Function.Injective f)
    (h : ∀ z ∈ S, c ≤ f z ∧ f z < c + d) :
    S.card * p ≤ d + p := by
  let g := fun z => (f z - c).toNat
  have hg (z : α) (hz : z ∈ S) : (g z : ℤ) = f z - c :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (h z hz).1)
  have hmap : Set.MapsTo (fun z => g z / p) (↑S) (↑(range (d / p + 1))) := by
    intro z hz
    have hz' := (h z hz).2
    have hg' := hg z hz
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (show g z ≤ d by omega)))
  have hi : Set.InjOn (fun z => g z / p) (↑S) := by
    intro x hx y hy hxy
    change g x / p = g y / p at hxy
    have hmod : g x % p = g y % p := by
      apply Nat.modEq_iff_dvd.mpr
      rw [hg x hx, hg y hy, sub_sub_sub_cancel_right]
      exact dvd_sub (hf y hy) (hf x hx)
    have he : g x = g y := by
      calc
        g x = g x % p + p * (g x / p) := (Nat.mod_add_div _ _).symm
        _ = g y := by rw [hmod, hxy, Nat.mod_add_div]
    have he' := congrArg (fun n : ℕ => (n : ℤ)) he
    change (g x : ℤ) = g y at he'
    rw [hg x hx, hg y hy] at he'
    exact hinj (sub_left_inj.mp he')
  have hc := card_le_card_of_injOn _ hmap hi
  rw [card_range] at hc
  apply (Nat.mul_le_mul_right p hc).trans
  rw [Nat.add_mul, one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

private def window (L N : ℕ) [NeZero L] : Finset (ZMod L) :=
  univ.filter fun x => |x.valMinAbs| < (N : ℤ)

private def aligned (L p N : ℕ) [NeZero L] : Finset (ZMod L) :=
  (window L N).filter fun x => (p : ℤ) ∣ x.valMinAbs

private def ends (L p N : ℕ) [NeZero L] : Finset (ZMod L) :=
  (multiples L p).filter fun x => x.val < N ∨ L ≤ x.val + N

variable {L p N : ℕ} [NeZero L]

private theorem count_vals (S : Finset (ZMod L)) (hS : S ⊆ multiples L p)
    {d : ℕ} {c : ℤ} (h : ∀ z ∈ S, c ≤ z.val ∧ (z.val : ℤ) < c + d) :
    S.card * p ≤ d + p := by
  refine count_residue S (fun z => (z.val : ℤ)) ?_ ?_ h
  · intro z hz
    exact_mod_cast mem_multiples.mp (hS hz)
  · intro x y hxy
    change (x.val : ℤ) = y.val at hxy
    exact ZMod.val_injective L (by exact_mod_cast hxy)

private theorem count_all (L p : ℕ) [NeZero L] : (multiples L p).card * p ≤ L + p := by
  refine count_vals (c := 0) _ (Subset.refl _) ?_
  intro z _
  have := z.val_lt
  omega

private theorem count_aligned (L : ℕ) [NeZero L] (hpn : p ≤ N) :
    (aligned L p N).card * p ≤ 3 * N := by
  have hi : (aligned L p N).card * p ≤ 2*N + p := by
    refine count_residue (c := -(N : ℤ)) _ ZMod.valMinAbs
      (fun _ hz => (mem_filter.mp hz).2) ZMod.injective_valMinAbs ?_
    intro z hz
    have hx : |z.valMinAbs| < (N : ℤ) := (mem_filter.mp (mem_filter.mp hz).1).2
    obtain ⟨_,_⟩ := abs_lt.mp hx
    omega
  omega

private theorem count_ends (L : ℕ) [NeZero L] (hpn : p ≤ N) :
    (ends L p N).card * p ≤ 4 * N := by
  let A := (multiples L p).filter fun x => x.val < N
  let B := (multiples L p).filter fun x => L ≤ x.val + N
  have ha : A.card * p ≤ N + p := by
    refine count_vals (c := 0) _ (filter_subset _ _) ?_
    intro z hz
    have hz' : z.val < N := (mem_filter.mp hz).2
    omega
  have hb : B.card * p ≤ N + p := by
    refine count_vals (c := (L : ℤ) - N) _ (filter_subset _ _) ?_
    intro z hz
    have hz' : L ≤ z.val + N := (mem_filter.mp hz).2
    have := z.val_lt
    omega
  have he : ends L p N = A ∪ B := by
    ext x
    simp only [ends, A, B, mem_filter, mem_union, and_or_left]
  rw [he]
  apply (Nat.mul_le_mul_right p (card_union_le A B)).trans
  rw [Nat.add_mul]
  omega

/-- Ordered pairs in a set with a fixed difference. -/
private def hits (S : Finset (ZMod L)) (x : ZMod L) : ℝ :=
  ((S.filter fun a => x + a ∈ S).card : ℝ)

omit [NeZero L] in
private theorem hits_eq (S : Finset (ZMod L)) (x : ZMod L) :
    hits S x = ∑ a ∈ S, ∑ b ∈ S, if b - a = x then (1 : ℝ) else 0 := by
  simp [hits, sub_eq_iff_eq_add]

private theorem mul_mu (L p : ℕ) [NeZero L] (x : ZMod L) :
    ((multiples L p).card : ℝ)^2 * mu L p x = hits (multiples L p) x := by
  rw [mu, ← expect_product' (multiples L p) (multiples L p)
    (fun a b => if b - a = x then (1 : ℝ) else 0), sq, ← Nat.cast_mul,
    ← card_product, card_mul_expect, sum_product, hits_eq]

private theorem sum_hits_le (S D : Finset (ZMod L)) :
    (∑ x ∈ D, hits S x) ≤ (S.card : ℝ)^2 := by
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ D)
    (f := hits S) (fun x _ _ => by unfold hits; positivity)).trans
  simp only [hits_eq]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (ZMod L))) (t := S)]
  simp [sq]

private theorem wrap {x : ZMod L} (hx : |x.valMinAbs| < (N : ℤ)) (a : ZMod L) :
    ((x + a).val : ℤ) - a.val = x.valMinAbs ∨
      ((a.val < N ∨ L ≤ a.val + N) ∧ ((x + a).val < N ∨ L ≤ (x + a).val + N)) := by
  have hw := x.val_eq_ite_valMinAbs
  have ha := a.val_lt
  have hv := x.val_lt
  obtain ⟨hd1,hd2⟩ := abs_lt.mp hx
  by_cases hc : x.val + a.val < L
  · have h := ZMod.val_add_of_lt hc
    split at hw <;> omega
  · have h := ZMod.val_add_val_of_le (not_lt.mp hc)
    split at hw <;> omega

private theorem hits_lower {x : ZMod L} (hx : |x.valMinAbs| < (N : ℤ))
    (hp : (p : ℤ) ∣ x.valMinAbs) :
    ((multiples L p).card : ℝ) ≤ hits (multiples L p) x + (ends L p N).card := by
  let Q := multiples L p
  let A := ends L p N
  have hA : A ⊆ Q := filter_subset _ _
  have hs : Q \ A ⊆ Q.filter fun a => x + a ∈ Q := by
    intro a ha
    obtain ⟨ha,ha'⟩ := mem_sdiff.mp ha
    refine mem_filter.mpr ⟨ha, mem_multiples.mpr ?_⟩
    have hd : (p : ℤ) ∣ a.val := by exact_mod_cast mem_multiples.mp ha
    rcases wrap hx a with h | h
    · have he : ((x + a).val : ℤ) = x.valMinAbs + a.val := sub_eq_iff_eq_add.mp h
      have h' : (p : ℤ) ∣ (x + a).val := he.symm ▸ dvd_add hp hd
      exact_mod_cast h'
    · exact (ha' (mem_filter.mpr ⟨ha,h.1⟩)).elim
  have h := card_le_card hs
  rw [card_sdiff_of_subset hA] at h
  unfold hits
  exact_mod_cast Nat.sub_le_iff_le_add.mp h

private theorem hits_unaligned {x : ZMod L} (hx : |x.valMinAbs| < (N : ℤ))
    (hp : ¬ (p : ℤ) ∣ x.valMinAbs) :
    hits (multiples L p) x ≤ hits (ends L p N) x := by
  unfold hits
  apply Nat.cast_le.mpr
  apply card_le_card
  intro a ha
  obtain ⟨ha,hb⟩ := mem_filter.mp ha
  rcases wrap hx a with h | h
  · have hd : (p : ℤ) ∣ a.val := by exact_mod_cast mem_multiples.mp ha
    have he : (p : ℤ) ∣ (x + a).val := by exact_mod_cast mem_multiples.mp hb
    exact (hp (h ▸ dvd_sub he hd)).elim
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha,h.1⟩, mem_filter.mpr ⟨hb,h.2⟩⟩

private theorem scaled_ideal (hp : 0 < p) (hpl : p ≤ L) :
    ((multiples L p).card : ℝ) ≤ ((multiples L p).card : ℝ)^2 * ((p : ℝ)/L) ∧
    ((multiples L p).card : ℝ)^2 * ((p : ℝ)/L) ≤ ((multiples L p).card : ℝ) + 2 := by
  let M := ((multiples L p).card : ℝ)
  have hm : 0 ≤ M := by unfold M; positivity
  have hl : (0 : ℝ) < L := by exact_mod_cast hp.trans_le hpl
  have hlo : (L : ℝ) ≤ M*p := by unfold M; exact_mod_cast le_card_multiples_mul L hp
  have hhi : M*p ≤ (L : ℝ)+p := by unfold M; exact_mod_cast count_all L p
  have hp' : (p : ℝ) ≤ L := by exact_mod_cast hpl
  change M ≤ M^2 * ((p : ℝ)/L) ∧ M^2 * ((p : ℝ)/L) ≤ M + 2
  rw [← mul_div_assoc, le_div_iff₀ hl, div_le_iff₀ hl]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hlo hm]
  · linarith only [mul_le_mul_of_nonneg_left hhi hm, hhi, hp']

private theorem scaled_error (hp : 0 < p) (hpl : p ≤ L)
    {x : ZMod L} (hx : |x.valMinAbs| < (N : ℤ)) :
    ((multiples L p).card : ℝ)^2 * |mu L p x - ideal L p x| ≤
      (if (p : ℤ) ∣ x.valMinAbs then ((ends L p N).card : ℝ) + 2 else 0) +
      hits (ends L p N) x := by
  have habs (a b : ℝ) : a^2 * |b| = |a^2 * b| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
  rw [habs, mul_sub, mul_mu, ideal]
  split
  next hd =>
    have h := hits_lower hx hd
    have hu : hits (multiples L p) x ≤ ((multiples L p).card : ℝ) :=
      Nat.cast_le.mpr (card_filter_le _ _)
    obtain ⟨hl,hr⟩ := scaled_ideal hp hpl
    have h₀ : 0 ≤ hits (ends L p N) x := by unfold hits; positivity
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hu.trans hl))]
    linarith only [h,hr,h₀]
  next hd =>
    rw [mul_zero, sub_zero, zero_add, abs_of_nonneg (by unfold hits; positivity)]
    exact hits_unaligned hx hd

private theorem sum_scaled_error (hp : 0 < p) (hpl : p ≤ L) (N : ℕ) :
    ((multiples L p).card : ℝ)^2 * (∑ x ∈ window L N, |mu L p x - ideal L p x|) ≤
      ((aligned L p N).card : ℝ) * (((ends L p N).card : ℝ) + 2) +
      ((ends L p N).card : ℝ)^2 := by
  rw [mul_sum]
  apply (sum_le_sum (fun x hx => scaled_error hp hpl
    (show |x.valMinAbs| < (N : ℤ) from (mem_filter.mp hx).2))).trans
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  exact add_le_add le_rfl (sum_hits_le _ _)

/-- The integer main term on the short window has mass at most 3N/L. -/
theorem ideal_mass (hp : 0 < p) (hpn : p ≤ N) (hl : 10*N ≤ L) :
    (∑ x : ZMod L with |x.valMinAbs| < (N : ℤ), ideal L p x) ≤ 3 * ((N : ℝ)/L) := by
  have hl' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  change (∑ x ∈ window L N, ideal L p x) ≤ _
  unfold ideal
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast count_aligned L hpn) hl'.le

/-- The total error on small differences is quadratic in the relative length
of the window, including the contribution from pairs crossing the period. -/
theorem mu_distance (hp : 0 < p) (hpn : p ≤ N) (hl : 10*N ≤ L) :
    (∑ x : ZMod L with |x.valMinAbs| < (N : ℤ), |mu L p x - ideal L p x|) ≤
      100 * ((N : ℝ)/L)^2 := by
  let A := ((ends L p N).card : ℝ)
  let I := ((aligned L p N).card : ℝ)
  let M := ((multiples L p).card : ℝ)
  let S := ∑ x ∈ window L N, |mu L p x - ideal L p x|
  have hA : A*p ≤ 4*(N : ℝ) := by unfold A; exact_mod_cast count_ends L hpn
  have hI : I*p ≤ 3*(N : ℝ) := by unfold I; exact_mod_cast count_aligned L hpn
  have hM : (L : ℝ) ≤ M*p := by unfold M; exact_mod_cast le_card_multiples_mul L hp
  have hS : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  have hA' : 0 ≤ A := by unfold A; positivity
  have hpn' : (p : ℝ) ≤ N := by exact_mod_cast hpn
  have hL : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have ha : (A+2)*p ≤ 6*(N : ℝ) := by linarith only [hA, hpn']
  change S ≤ _
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hL 2)]
  calc
    S * (L : ℝ)^2 ≤ S * (M*p)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hM _) hS
    _ = (M^2 * S) * p^2 := by ring
    _ ≤ (I*(A+2) + A^2) * p^2 :=
      mul_le_mul_of_nonneg_right (sum_scaled_error hp (by omega : p ≤ L) N) (by positivity)
    _ = (I*p) * ((A+2)*p) + (A*p)^2 := by ring
    _ ≤ (3*(N : ℝ)) * (6*(N : ℝ)) + (4*(N : ℝ))^2 :=
      (add_le_add) (mul_le_mul hI ha (by positivity) (by positivity))
        (pow_le_pow_left₀ (by positivity) hA _)
    _ ≤ 100 * (N : ℝ)^2 := by linarith only [sq_nonneg (N : ℝ)]

end Chowla.Join
end
end

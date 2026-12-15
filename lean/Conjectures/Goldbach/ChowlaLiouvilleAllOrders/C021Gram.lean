import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C016Levels

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Gram.Core
/-! # A weighted Gram bound with simultaneous selection

Only the finite Cauchy inequality for linear combinations is required.
This applies to harmonic sums and to weighted laws, including degenerate
pairings. A failed uniform estimate supplies a single violating vector.
-/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate

namespace Chowla.Gram

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {U δ F ε : ℝ}

private lemma weighted_sq (hw : ∀ i ∈ s, 0 ≤ w i) (e : ι → ℝ) :
    (∑ i ∈ s, w i * e i)^2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * e i ^ 2) := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul s hw
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) ?_
  intro i _
  exact le_of_eq (by ring)

private lemma quadratic_bound {G : ι → ι → ℂ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ)
    (hd : ∀ i ∈ s, w i * ‖G i i‖ ≤ U)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖G i j‖ ≤ δ)
    (e : ι → ℝ) (c : ι → ℂ) (hc : ∀ i ∈ s, ‖c i‖ = w i * e i) :
    ‖∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * G i j‖ ≤
      (U + δ * ∑ i ∈ s, w i) * ∑ i ∈ s, w i * e i ^ 2 := by
  classical
  have hterm (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      ‖c i * conj (c j) * G i j‖ ≤
        (if i = j then U * (w i * e i^2) else 0) + δ * (‖c i‖ * ‖c j‖) := by
    rw [norm_mul, norm_mul, Complex.norm_conj]
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl]
      apply le_trans _ (le_add_of_nonneg_right (by positivity))
      rw [hc i hi]
      calc
        _ = w i * ‖G i i‖ * (w i * e i ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hd i hi)
          (mul_nonneg (hw i hi) (sq_nonneg _))
    · rw [ite_eq_right he, zero_add, mul_comm δ]
      exact mul_le_mul_of_nonneg_left (ho i hi j hj he) (by positivity)
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ((if i = j then U * (w i * e i^2) else 0) +
        δ * (‖c i‖ * ‖c j‖)) :=
      (norm_sum_le _ _).trans <| sum_le_sum fun i hi =>
        (norm_sum_le _ _).trans <| sum_le_sum (hterm i hi)
    _ = U * (∑ i ∈ s, w i * e i ^ 2) + δ * (∑ i ∈ s, w i * e i)^2 := by
      simp only [sum_add_distrib]
      congr 1
      · rw [mul_sum]
        exact sum_congr rfl fun i hi => by simp [hi]
      · rw [← sum_congr rfl hc, sq, sum_mul_sum]
        simp only [mul_sum]
    _ ≤ _ := by
      rw [add_mul, mul_assoc δ]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (weighted_sq hw e) hδ)

/-- The weighted Bessel estimate. Diagonal entries may grow like the
reciprocal of the corresponding individual weight. -/
theorem bessel {g : ι → ℂ} {G : ι → ι → ℂ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ) (hF : 0 ≤ F) (hU : 0 ≤ U)
    (hd : ∀ i ∈ s, w i * ‖G i i‖ ≤ U)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖G i j‖ ≤ δ)
    (hs : ∀ c : ι → ℂ, ‖∑ i ∈ s, c i * g i‖ ^ 2 ≤
      F * ‖∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * G i j‖) :
    (∑ i ∈ s, w i * ‖g i‖ ^ 2) ≤ F * (U + δ * ∑ i ∈ s, w i) := by
  let c : ι → ℂ := fun i => w i * conj (g i)
  have hnorm (i) (hi : i ∈ s) : ‖c i‖ = w i * ‖g i‖ := by
    unfold c
    rw [norm_mul, Complex.norm_conj, Complex.norm_of_nonneg (hw i hi)]
  let A := ∑ i ∈ s, w i * ‖g i‖^2
  have ha : 0 ≤ A := sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hsum : ∑ i ∈ s, c i * g i = (A:ℂ) := by
    unfold A
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold c
    rw [mul_assoc, mul_comm (conj _), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  have hq := quadratic_bound hw hδ hd ho (fun i => ‖g i‖) c hnorm
  have hb := (hs c).trans (mul_le_mul_of_nonneg_left hq hF)
  rw [hsum, Complex.norm_of_nonneg ha, ← mul_assoc F] at hb
  rcases ha.eq_or_lt with hz|hz
  · rw [show (∑ i ∈ s, w i * ‖g i‖^2) = 0 from hz.symm]
    exact mul_nonneg hF (add_nonneg hU (mul_nonneg hδ (sum_nonneg hw)))
  · rw [sq A] at hb
    exact le_of_mul_le_mul_right hb hz

/-- A witness to a small exceptional set, usable without assuming suprema
are attained. -/
def Control (s : Finset ι) (w : ι → ℝ) (ε B : ℝ) (Good : ι → Prop) : Prop :=
  ∃ e : ι → ℝ, (∀ i ∈ s, ¬Good i → ε ≤ e i) ∧ (∑ i ∈ s, w i * e i^2) ≤ B

/-- Select one index where four uniform statements hold simultaneously. -/
theorem select_four {P Q R T : ι → Prop} {B : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hε : 0 ≤ ε)
    (hP : Control s w ε B P) (hQ : Control s w ε B Q)
    (hR : Control s w ε B R) (hT : Control s w ε B T)
    (h : 4 * B < (∑ i ∈ s, w i) * ε^2) :
    ∃ i ∈ s, P i ∧ Q i ∧ R i ∧ T i := by
  obtain ⟨p,hp,hp'⟩ := hP
  obtain ⟨q,hq,hq'⟩ := hQ
  obtain ⟨r,hr,hr'⟩ := hR
  obtain ⟨t,ht,ht'⟩ := hT
  by_contra hn
  have he (i) (hi : i ∈ s) :
      ε^2 ≤ p i^2 + q i^2 + r i^2 + t i^2 := by
    have a : ¬(P i ∧ Q i ∧ R i ∧ T i) := fun hh => hn ⟨i,hi,hh⟩
    rw [not_and_or, not_and_or, not_and_or] at a
    rcases a with h|h|h|h
    · linarith only [pow_le_pow_left₀ hε (hp i hi h) 2, sq_nonneg (q i),
        sq_nonneg (r i), sq_nonneg (t i)]
    · linarith only [pow_le_pow_left₀ hε (hq i hi h) 2, sq_nonneg (p i),
        sq_nonneg (r i), sq_nonneg (t i)]
    · linarith only [pow_le_pow_left₀ hε (hr i hi h) 2, sq_nonneg (q i),
        sq_nonneg (p i), sq_nonneg (t i)]
    · linarith only [pow_le_pow_left₀ hε (ht i hi h) 2, sq_nonneg (q i),
        sq_nonneg (r i), sq_nonneg (p i)]
  have hb := sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (he i hi) (hw i hi))
  simp only [mul_add, sum_add_distrib, ← sum_mul] at hb
  linarith only [hb,hp',hq',hr',ht',h]

end Chowla.Gram
end
end

-- Chowla.Gram.Pairing
/-! # Application of the Gram bound with finite arbitrary positive weights -/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate

namespace Chowla.Gram

variable {α ι : Type*} {S : Finset α} {μ : α → ℝ}

/-- A finite sesquilinear pairing, linear in the first variable. -/
def pair (S : Finset α) (μ : α → ℝ) (a b : α → ℂ) : ℂ :=
  ∑ n ∈ S, (μ n : ℂ) * a n * conj (b n)

lemma pair_symm (S : Finset α) (μ : α → ℝ) (a b : α → ℂ) :
    pair S μ a b = conj (pair S μ b a) := by
  simp only [pair, map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  exact sum_congr rfl fun n _ => by ring

lemma norm_pair_self (hμ : ∀ n ∈ S, 0 ≤ μ n) (a : α → ℂ) :
    ‖pair S μ a a‖ = ∑ n ∈ S, μ n * ‖a n‖^2 := by
  have he : pair S μ a a = ((∑ n ∈ S, μ n * ‖a n‖^2 : ℝ) : ℂ) := by
    rw [pair, Complex.ofReal_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  rw [he, Complex.norm_of_nonneg (sum_nonneg fun n hn => mul_nonneg (hμ n hn) (sq_nonneg _))]

lemma pair_sq (hμ : ∀ n ∈ S, 0 ≤ μ n) (a b : α → ℂ) :
    ‖pair S μ a b‖^2 ≤ ‖pair S μ b b‖ * ‖pair S μ a a‖ := by
  rw [norm_pair_self hμ, norm_pair_self hμ, pair]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (fun n hn => mul_nonneg (hμ n hn) (sq_nonneg _))
    (fun n hn => mul_nonneg (hμ n hn) (sq_nonneg _)) ?_
  intro n hn
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg (hμ n hn)]
  exact le_of_eq (by ring)

private lemma pair_sum (s : Finset ι) (c : ι → ℂ) (a : ι → α → ℂ) (b : α → ℂ) :
    pair S μ (fun n => ∑ i ∈ s, c i * a i n) b =
      ∑ i ∈ s, c i * pair S μ (a i) b := by
  simp only [pair, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {s : Finset ι} {w : ι → ℝ} {U δ F ε : ℝ}

/-- Synthesis for finite weights, valid even if some weights vanish. -/
theorem pair_bessel (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ)
    (hF : 0 ≤ F) (hU : 0 ≤ U) (hμ : ∀ n ∈ S, 0 ≤ μ n)
    {f : α → ℂ} {a : ι → α → ℂ}
    (hf : (∑ n ∈ S, μ n * ‖f n‖^2) ≤ F)
    (hd : ∀ i ∈ s, w i * ‖pair S μ (a i) (a i)‖ ≤ U)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖pair S μ (a i) (a j)‖ ≤ δ) :
    (∑ i ∈ s, w i * ‖pair S μ f (a i)‖ ^ 2) ≤ F * (U + δ * ∑ i ∈ s, w i) := by
  have he (i : ι) : ‖pair S μ f (a i)‖ = ‖pair S μ (a i) f‖ := by
    rw [pair_symm, Complex.norm_conj]
  simp_rw [he]
  refine bessel (G := fun i j => pair S μ (a i) (a j)) hw hδ hF hU hd ho ?_
  intro c
  let v := fun n => ∑ i ∈ s, c i * a i n
  have hexp : pair S μ v v = ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * pair S μ (a i) (a j) := by
    rw [show pair S μ v v = _ from pair_sum s c a v]
    refine sum_congr rfl fun i _ => ?_
    rw [pair_symm, show pair S μ v (a i) = _ from pair_sum s c a (a i), map_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, ← pair_symm, mul_assoc]
  rw [← pair_sum, ← hexp]
  refine (pair_sq hμ v f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rwa [norm_pair_self hμ]

/-- A normalized test class can vary with the index. -/
theorem control_of_pair {Good : ι → Prop} {Valid : ι → (α → ℂ) → Prop}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ)
    (hF : 0 ≤ F) (hU : 0 ≤ U) (hμ : ∀ n ∈ S, 0 ≤ μ n)
    {f : α → ℂ}
    (hf : (∑ n ∈ S, μ n * ‖f n‖^2) ≤ F)
    (hd : ∀ i ∈ s, ∀ a, Valid i a → w i * ‖pair S μ a a‖ ≤ U)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a b, Valid i a → Valid j b → ‖pair S μ a b‖ ≤ δ)
    (hwit : ∀ i ∈ s, ∃ a, Valid i a ∧ (¬Good i → ε ≤ ‖pair S μ f a‖)) :
    Control s w ε (F * (U + δ * ∑ i ∈ s, w i)) Good := by
  classical
  have hall (i : ι) : ∃ a, i ∈ s → Valid i a ∧ (¬Good i → ε ≤ ‖pair S μ f a‖) := by
    by_cases h : i ∈ s
    · obtain ⟨a,ha⟩ := hwit i h
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun hi => (h hi).elim⟩
  choose a ha using hall
  exact ⟨fun i => ‖pair S μ f (a i)‖, fun i hi => (ha i hi).2,
    pair_bessel hw hδ hF hU hμ hf (fun i hi => hd i hi _ (ha i hi).1)
      (fun i hi j hj h => ho i hi j hj h _ _ (ha i hi).1 (ha j hj).1)⟩

end Chowla.Gram
end
end

-- Chowla.Gram.Harmonic
/-! # Four simultaneous removals on harmonic windows

Use one weight function dominated by the reciprocal masses for both
families. Uniform norm bounds on all finite windows avoid any assumptions
about summability outside the lower levels.
-/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate

namespace Chowla.Gram
open Levels Levels.Band Levels.Harmonic

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {P Q : ι → Finset ℕ}
  {W : Waves} {f a b : Word} {X Y ε δ : ℝ} {h k : ℕ}

structure Bands (s : Finset ι) (P : ι → Finset ℕ) (w : ι → ℝ) : Prop where
  prime : ∀ i ∈ s, ∀ p ∈ P i, Nat.Prime p
  nonempty : ∀ i ∈ s, (P i).Nonempty
  small : ∀ i ∈ s, mass (P i) ≤ 1
  disjoint : Set.PairwiseDisjoint (↑s) P
  weight : ∀ i ∈ s, w i ≤ mass (P i)

/-- The real centered mark. -/
def gap (R : Finset ℕ) (n : ℕ) : ℝ := mark R n - 1

def timesGap (R : Finset ℕ) (a : Word) : Word := fun n => a n * gap R n

/-- Off-diagonal harmonic estimate for products of two tests. -/
def OffDiagonal (W : Waves) (X : ℝ) (h : ℕ) (R T : Finset ℕ) (δ : ℝ) : Prop :=
  ∀ a b : Word, InWindow X 4 a → InWindow X 4 b →
    W.Aligned h 1 a → W.Aligned h 1 b →
    ‖ip (fun n => ((gap R n * gap T n : ℝ) : ℂ))
      (fun n => b n * conj (a n))‖ ≤ δ

/-- A complete common window for all the tests. -/
def window (X : ℝ) : Finset ℕ :=
  (Iic ⌈X*16⌉₊).filter (fun n => X ≤ (n:ℝ)*16 ∧ (n:ℝ) ≤ X*16)

lemma mem_window {n : ℕ} : n ∈ window X ↔ X ≤ (n:ℝ)*16 ∧ (n:ℝ) ≤ X*16 := by
  rw [window, mem_filter]
  exact ⟨And.right, fun h => ⟨mem_Iic.mpr (by exact_mod_cast h.2.trans (Nat.le_ceil _)), h⟩⟩

lemma window_bound (hx : 0 < X) : Window (window X) 256 where
  positive := by
    intro n hn
    have hl := (mem_window.mp hn).1
    by_contra! h
    have : n = 0 := Nat.eq_zero_of_le_zero h
    simp [this] at hl
    exact hx.not_ge hl
  ratio := by
    intro n hn m hm
    have hr : (n:ℝ) ≤ 256*m := by linarith [(mem_window.mp hn).2,(mem_window.mp hm).1]
    exact_mod_cast hr

lemma on_window (ha : InWindow X 4 a) (n : ℕ) (hn : n ∉ window X) : a n = 0 := by
  by_contra h
  apply hn
  rw [mem_window]
  have hh := ha n h
  norm_num at hh
  exact hh

lemma mark_nonneg (R : Finset ℕ) (n : ℕ) : 0 ≤ mark R n := by
  have hm : 0 ≤ mass R := sum_nonneg fun p _ => by positivity
  exact mul_nonneg (inv_nonneg.mpr hm) (sum_nonneg fun p _ => by split <;> norm_num)

/-- The diagonal estimate costs at most three times the elementary
multiplicative diameter bound. -/
lemma gap_square {S R : Finset ℕ} (hS : Window S 256) (hp : ∀ p ∈ R, Nat.Prime p)
    (hr : R.Nonempty) (hb : mass R ≤ 1) :
    mass R * (∑ n ∈ S, gap R n ^ 2 / (n:ℝ)) ≤ 768 := by
  have hm := mass_pos hp hr
  have hu := hS.second_moment hp
  have hh := hS.harmonic
  norm_num at hu hh
  simp only [← one_div] at hh
  calc
    _ ≤ mass R * ∑ n ∈ S, (mark R n ^ 2 / (n:ℝ) + 1 / (n:ℝ)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => ?_) hm.le
      rw [← add_div]
      exact div_le_div_of_nonneg_right
        (by unfold gap; linarith only [mark_nonneg R n]) (Nat.cast_nonneg _)
    _ ≤ mass R * ((mass R)⁻¹ ^ 2 * (256 * mass R * mass R + 256 * mass R) + 256) := by
      rw [sum_add_distrib]
      rw [inv_pow]
      exact mul_le_mul_of_nonneg_left (add_le_add hu hh) hm.le
    _ = 512 * mass R + 256 := by field_simp; ring
    _ ≤ 768 := by linarith

def harmonicWeight (n : ℕ) : ℝ := (n:ℝ)⁻¹

lemma harmonic_nonneg (n : ℕ) : 0 ≤ harmonicWeight n := inv_nonneg.mpr (Nat.cast_nonneg _)

lemma pair_timesGap (R : Finset ℕ) (ha : InWindow X 4 a) :
    pair (window X) harmonicWeight f (timesGap R a) =
      ip (fun n => f n * ((mark R n:ℂ)-1)) a := by
  rw [ip, tsum_eq_sum (s := window X) (fun n hn => by simp [on_window ha n hn])]
  refine sum_congr rfl fun n _ => ?_
  simp only [timesGap,gap,harmonicWeight,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_sub, Complex.ofReal_one, map_mul,map_sub,map_one,Complex.conj_ofReal]
  ring

lemma pair_two_gaps (R T : Finset ℕ) (ha : InWindow X 4 a) :
    pair (window X) harmonicWeight (timesGap R a) (timesGap T b) =
      ip (fun n => ((gap R n * gap T n : ℝ) : ℂ)) (fun n => b n * conj (a n)) := by
  rw [ip, tsum_eq_sum (s := window X) (fun n hn => by simp [on_window ha n hn])]
  refine sum_congr rfl fun n _ => ?_
  simp only [timesGap,harmonicWeight,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_mul,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

lemma diagonal {R : Finset ℕ} {v : ℝ} (hx : 0 < X) (hh : 0 < h)
    (hp : ∀ p ∈ R, Nat.Prime p) (hr : R.Nonempty) (hb : mass R ≤ 1)
    (hv : v ≤ mass R) (ha : W.Aligned h 1 a) :
    v * ‖pair (window X) harmonicWeight (timesGap R a) (timesGap R a)‖ ≤ 768 := by
  apply le_trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  rw [norm_pair_self (fun n _ => harmonic_nonneg n)]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (mass_pos hp hr).le)
    (gap_square (window_bound hx) hp hr hb)
  intro n _
  rw [harmonicWeight, ← div_eq_inv_mul, timesGap, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (ha.bound hh n)))
    (Nat.cast_nonneg _)

def Valid (W : Waves) (R : Finset ℕ) (X : ℝ) (h : ℕ) (v : Word) : Prop :=
  ∃ a, InWindow X 4 a ∧ W.Aligned h 1 a ∧ v = timesGap R a

lemma witness (W : Waves) (R : Finset ℕ) (X ε : ℝ) (h : ℕ) (f : Word) :
    ∃ v, Valid W R X h v ∧
      (¬Removes W f R X h ε → ε ≤ ‖pair (window X) harmonicWeight f v‖) := by
  by_cases hr : Removes W f R X h ε
  · exact ⟨timesGap R 0, ⟨0, fun n hn => (hn rfl).elim,
      (Waves.Aligned.zero W h).mono zero_le_one,rfl⟩, fun h => (h hr).elim⟩
  · unfold Removes at hr
    push Not at hr
    obtain ⟨a,k,hk,hw,ha,hfail⟩ := hr
    have hk' : 0 < k := zero_lt_one.trans_le hk
    have hs := ha.scale (inv_nonneg.mpr hk'.le)
    rw [inv_mul_cancel₀ hk'.ne'] at hs
    refine ⟨timesGap R (k⁻¹ • a), ⟨_,hw.scale _,hs,rfl⟩, fun _ => ?_⟩
    rw [pair_timesGap R (hw.scale _), ip_real_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hk'.le), le_inv_mul_iff₀ hk']
    exact hfail.le

/-- Control the exceptional bands for one level and one family. -/
theorem harmonic_control (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ) (hx : 0 < X) (hh : 0 < h)
    (hf : ∀ S, Window S 256 → ∑ n ∈ S, ‖f n‖^2/(n:ℝ) ≤ 100)
    (hp : Bands s P w)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W X h (P i) (P j) δ) :
    Control s w ε (100 * (768 + δ * ∑ i ∈ s, w i)) (fun i => Removes W f (P i) X h ε) := by
  refine control_of_pair (Valid := fun i => Valid W (P i) X h)
    (f := f) (S := window X) hw hδ (by norm_num) (by norm_num)
    (fun n _ => harmonic_nonneg n) ?_ ?_ ?_ (fun i _ => witness W (P i) X ε h f)
  · simpa only [harmonicWeight, ← div_eq_inv_mul] using hf _ (window_bound hx)
  · rintro i hi _ ⟨a,_,ha,rfl⟩
    exact diagonal hx hh (hp.prime i hi) (hp.nonempty i hi) (hp.small i hi) (hp.weight i hi) ha
  · rintro i hi j hj hne _ _ ⟨a,wa,ha,rfl⟩ ⟨b,wb,hb,rfl⟩
    rw [pair_two_gaps _ _ wa]
    exact ho i hi j hj hne a b wa wb ha hb

/-- Four estimates with a single index. No comparison factor between
the two masses is needed after taking a common lower weight. -/
theorem four_of_offdiag (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ) (he : 0 ≤ ε)
    (hx : 0 < X) (hh : 0 < h) (hy : 0 < Y) (hk : 0 < k)
    (hf : ∀ S, Window S 256 → ∑ n ∈ S, ‖f n‖^2/(n:ℝ) ≤ 100)
    (hp : Bands s P w) (hq : Bands s Q w)
    (opx : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W X h (P i) (P j) δ)
    (oqx : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W X h (Q i) (Q j) δ)
    (opy : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W Y k (P i) (P j) δ)
    (oqy : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W Y k (Q i) (Q j) δ)
    (hb : 4 * (100 * (768 + δ * ∑ i ∈ s, w i)) < (∑ i ∈ s, w i) * ε^2) :
    ∃ i ∈ s, Removes W f (P i) X h ε ∧ Removes W f (Q i) X h ε ∧
      Removes W f (P i) Y k ε ∧ Removes W f (Q i) Y k ε :=
  select_four hw he (harmonic_control hw hδ hx hh hf hp opx)
    (harmonic_control hw hδ hx hh hf hq oqx)
    (harmonic_control hw hδ hy hk hf hp opy) (harmonic_control hw hδ hy hk hf hq oqy) hb

end Chowla.Gram
end
end

-- Chowla.Gram.Product
/-! # Products of aligned tests

Pass to the closed convex hull twice. No enlargement of a dictionary
to one for arbitrary convex combinations is required.
-/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate

namespace Chowla.Gram
open Levels Levels.Harmonic

variable {W V : Waves} {a b : Word} {H : ℕ}

/-- The ordering agrees with the off-diagonal pairing. -/
def product (a b : Word) : Word := fun n => b n * conj (a n)

lemma product_cut (a b : Word) (l r : ℕ) :
    cut l r (product a b) = product (cut l r a) (cut l r b) := by
  funext n
  simp only [cut,product]
  split <;> simp

/-- Atom set generated by two independent choices of wave. -/
def products (W : Waves) : Waves where
  atoms := {x | ∃ a ∈ W.atoms, ∃ b ∈ W.atoms, x = product a b}
  zero := ⟨0,W.zero,0,W.zero, by funext n; simp [product]⟩
  neg := by
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact ⟨a,ha,-b,W.neg hb, by funext n; simp [product]⟩
  restrict := by
    rintro _ l r ⟨a,ha,b,hb,rfl⟩
    exact ⟨cut l r a,W.restrict _ _ ha,cut l r b,W.restrict _ _ hb,product_cut ..⟩
  dilate_mem := by
    rintro _ p hp ⟨a,ha,b,hb,rfl⟩
    exact ⟨dilate p a,W.dilate_mem hp ha,dilate p b,W.dilate_mem hp hb,rfl⟩
  bound := by
    rintro _ ⟨a,ha,b,hb,rfl⟩ n
    rw [product,norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (W.bound hb n)).trans (W.bound ha n)

private lemma hull_lift (T : Word → Word) (hc : Continuous T)
    (hlin : ∀ (s t : ℝ) (x y : Word), T (s • x + t • y) = s • T x + t • T y)
    (hm : ∀ x ∈ W.atoms, T x ∈ V.hull) (ha : a ∈ W.hull) :
    T a ∈ V.hull := by
  have hs : W.atoms ⊆ T ⁻¹' V.hull := fun x hx => hm x hx
  have hv : Convex ℝ (T ⁻¹' V.hull) := by
    intro x hx y hy s t h₁ h₂ h₃
    change T _ ∈ V.hull
    rw [hlin]
    exact convex_closedConvexHull hx hy h₁ h₂ h₃
  exact closedConvexHull_min hs hv (isClosed_closedConvexHull.preimage hc) ha

lemma product_hull (ha : a ∈ W.hull) (hb : b ∈ W.hull) :
    product a b ∈ (products W).hull := by
  refine hull_lift (fun x => product x b) ?_ ?_ ?_ ha
  · apply continuous_pi
    intro n
    unfold product
    fun_prop
  · intro s t x y
    funext n
    simp only [product, Pi.add_apply, Pi.smul_apply, Complex.real_smul, map_add,
      map_mul,Complex.conj_ofReal]
    ring
  intro x hx
  refine hull_lift (product x) ?_ ?_ ?_ hb
  · apply continuous_pi
    intro n
    unfold product
    fun_prop
  · intro s t y z
    funext n
    simp only [product, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    ring
  exact fun y hy => Waves.mem_hull ⟨x,hx,y,hy,rfl⟩

lemma product_aligned (ha : W.Aligned H 1 a) (hb : W.Aligned H 1 b) :
    (products W).Aligned H 1 (product a b) where
  nonneg := zero_le_one
  at_zero := by simp [product,hb.at_zero]
  read := by
    intro i
    obtain ⟨x,hx,he⟩ := ha.read i
    obtain ⟨y,hy,hf⟩ := hb.read i
    rw [product_cut,he,hf,one_smul,one_smul]
    exact ⟨_,product_hull hx hy,(one_smul ℝ _).symm⟩

lemma product_window {X r : ℝ} (ha : InWindow X r a) (b : Word) :
    InWindow X r (product a b) := by
  intro n hn
  apply ha n
  intro hz
  exact hn (by simp [product,hz])

/-- A dictionary of approximants in relative coordinates for all starts.
A point outside the block never enters the hypotheses. -/
structure Net (W : Waves) (H : ℕ) (D : Finset Word) (ρ : ℝ) : Prop where
  nonempty : D.Nonempty
  nonneg : 0 ≤ ρ
  bound : ∀ d ∈ D, ∀ v ∈ range H, ‖d v‖ ≤ 1
  approx : ∀ z : ℕ, ∀ a ∈ W.atoms, ∃ d ∈ D, ∀ v ∈ range H, ‖a (z+v) - d v‖ ≤ ρ

/-- Pairwise products lose at most a factor two in mesh and square
the number of words. -/
theorem Net.products {D : Finset Word} {ρ : ℝ} (hn : Net W H D ρ) :
    ∃ E : Finset Word, E.card ≤ D.card^2 ∧ Net (Gram.products W) H E (2*ρ) := by
  classical
  let E := (D ×ˢ D).image (fun x => product x.1 x.2)
  refine ⟨E, card_image_le.trans (by rw [card_product,sq]), ?_⟩
  refine ⟨(hn.nonempty.product hn.nonempty).image _,by have := hn.nonneg; positivity,?_,?_⟩
  · intro d hd v hv
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hd
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    simp only [product, norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hn.bound b hb v hv)).trans (hn.bound a ha v hv)
  · rintro z _ ⟨a,ha,b,hb,rfl⟩
    obtain ⟨x,hx,ex⟩ := hn.approx z a ha
    obtain ⟨y,hy,ey⟩ := hn.approx z b hb
    refine ⟨product x y, mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩,?_⟩
    intro v hv
    have he : product a b (z+v) - product x y v =
        (b (z+v)-y v)*conj (a (z+v)) + y v * conj (a (z+v)-x v) := by
      rw [product,product,map_sub]
      ring
    rw [he,two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (W.bound ha _)).trans (ey v hv)
    · rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hn.bound y hy v hv)).trans (ex v hv)

end Chowla.Gram
end
end

-- Chowla.Gram.Period
/-! # Arithmetic of a complete period

Separate an arbitrary second period from a prime band, so that all
other residues can be held fixed while applying a maximal inequality.
-/

noncomputable section
noncomputable section
open Finset Function

namespace Chowla.Gram
open Erase

variable {p q : ℕ} {f g : ℕ → ℝ}

lemma pm_nonneg (hf : ∀ i, 0 ≤ f i) : 0 ≤ periodMean q f :=
  div_nonneg (sum_nonneg fun i _ => hf i) (Nat.cast_nonneg _)

lemma pm_mono (h : ∀ i, f i ≤ g i) : periodMean q f ≤ periodMean q g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

lemma pm_add (q : ℕ) (f g : ℕ → ℝ) :
    periodMean q (fun i => f i + g i) = periodMean q f + periodMean q g := by
  simp only [periodMean,sum_add_distrib,add_div]

lemma pm_mul (q : ℕ) (x : ℝ) (f : ℕ → ℝ) :
    periodMean q (fun i => x * f i) = x * periodMean q f := by
  simp only [periodMean,← mul_sum,mul_div_assoc]

lemma pm_mul' (q : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    periodMean q (fun i => f i * x) = periodMean q f * x := by
  simp only [periodMean,← sum_mul,div_mul_eq_mul_div]

lemma pm_const (hq : 0 < q) (x : ℝ) : periodMean q (fun _ => x) = x := by
  rw [periodMean,sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀]
  positivity

lemma pm_sum {ι : Type*} (q : ℕ) (s : Finset ι) (F : ι → ℕ → ℝ) :
    periodMean q (fun z => ∑ i ∈ s, F i z) = ∑ i ∈ s, periodMean q (F i) := by
  unfold periodMean
  rw [sum_comm,sum_div]

lemma pm_shift (hf : Periodic f q) (v : ℕ) :
    periodMean q (fun z => f (z+v)) = periodMean q f := by
  induction v with
  | zero => rfl
  | succ v ih =>
    have hper : Periodic (fun z => f (z+v)) q := by
      intro n
      dsimp only
      rw [Nat.add_right_comm, hf]
    have he := period_sum_shift hper
    change ∑ z ∈ range q, f (z+1+v) = ∑ z ∈ range q, f (z+v) at he
    simp only [Nat.add_assoc, Nat.add_comm 1 v] at he
    rw [← ih,periodMean,periodMean,he]

lemma pm_multiple (hq : 0 < q) (hpq : p ∣ q) (hf : Periodic f p) :
    periodMean q f = periodMean p f := by
  obtain ⟨k,rfl⟩ := hpq
  have hk : 0 < k := Nat.pos_of_mul_pos_left hq
  have hh (l : ℕ) : ∑ z ∈ range (p*l), f z = l * ∑ z ∈ range p, f z := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.mul_succ, Nat.add_comm, sum_range_add]
      have h (i : ℕ) : f (p+i) = f i := by rw [Nat.add_comm,hf]
      simp_rw [h]
      rw [ih,Nat.cast_succ]
      ring
  rw [periodMean,periodMean,hh,Nat.cast_mul,mul_comm (p:ℝ),mul_div_mul_left]
  positivity

lemma range_bound (hq : 0 < q) (hf : Periodic f q) (hn : ∀ i, 0 ≤ f i) (H : ℕ) :
    ∑ z ∈ range H, f z ≤ ((H:ℝ) + q) * periodMean q f := by
  induction H using Nat.strong_induction_on with
  | ind H ih =>
    have he : (q:ℝ) * periodMean q f = ∑ z ∈ range q, f z := by
      rw [periodMean,mul_div_cancel₀ _ (by positivity)]
    by_cases hh : H ≤ q
    · apply le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hh) (fun i _ _ => hn i))
      rw [← he]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) (pm_nonneg hn)
    · have ht := ih (H-q) (by omega)
      have hadd : H = q+(H-q) := by omega
      conv_lhs => rw [hadd, sum_range_add]
      have h (i : ℕ) : f (q+i) = f i := by rw [Nat.add_comm,hf]
      simp_rw [h]
      rw [Nat.cast_sub (by omega : q ≤ H)] at ht
      linarith only [ht,he]

/-- The product law, including events depending jointly on the two residues. -/
lemma pm_split (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) (F : ℕ → ℕ → ℝ)
    (hp' : ∀ y, Periodic (fun x => F x y) p) (hq' : ∀ x, Periodic (F x) q) :
    periodMean (p*q) (fun z => F z z) =
      periodMean q (fun y => periodMean p (fun x => F x y)) := by
  let r : Fin (p*q) → Fin q × Fin p := fun z =>
    (⟨z.val % q, Nat.mod_lt _ hq⟩, ⟨z.val % p, Nat.mod_lt _ hp⟩)
  have hr : Bijective r := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [Nat.mul_comm]⟩
    intro a b h
    have he : a.val ≡ b.val [MOD p*q] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨congrArg (fun x : Fin q × Fin p => x.2.val) h,
          congrArg (fun x : Fin q × Fin p => x.1.val) h⟩
    exact Fin.ext (he.eq_of_lt_of_lt a.isLt b.isLt)
  have he : ∑ z ∈ range (p*q), F z z = ∑ y ∈ range q, ∑ x ∈ range p, F x y := by
    rw [← Fin.sum_univ_eq_sum_range (fun z => F z z)]
    calc
      _ = ∑ w : Fin q × Fin p, F w.2.val w.1.val := by
        refine Fintype.sum_bijective _ hr _ _ (fun z => ?_)
        change F z.val z.val = F (z.val % p) (z.val % q)
        exact ((hp' z.val).map_mod_nat z.val).symm.trans
          ((hq' (z.val % p)).map_mod_nat z.val).symm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        rw [← Fin.sum_univ_eq_sum_range (fun y => ∑ x ∈ range p, F x y)]
        exact sum_congr rfl fun y _ => Fin.sum_univ_eq_sum_range (fun x => F x y.val) p
  rw [periodMean,he,Nat.cast_mul]
  simp only [periodMean, ← sum_div]
  field_simp

lemma pm_independent (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hf : Periodic f p) (hg : Periodic g q) :
    periodMean (p*q) (fun z => f z * g z) = periodMean p f * periodMean q g := by
  rw [pm_split hp hq hc (fun x y => f x * g y)
    (fun y x => congrArg (fun t => t*g y) (hf x))
    (fun x y => congrArg (fun t => f x*t) (hg y))]
  simp only [pm_mul', pm_mul]

lemma coprime_moduli {P Q : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hd : Disjoint P Q) :
    (modulus P).Coprime (modulus Q) := by
  refine Nat.Coprime.prod_left fun p h => Nat.Coprime.prod_right fun q h' => ?_
  exact (Nat.coprime_primes (hp p h) (hq q h')).mpr
    (fun he => disjoint_left.mp hd h (he.symm ▸ h'))

end Chowla.Gram
end
end

-- Chowla.Gram.Moments
/-! # Complete-period mean and variance of a prime-divisor mark -/

noncomputable section
noncomputable section
open Finset Function

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos dvd_modulus)
open Levels.Band

variable {p q : ℕ} {P : Finset ℕ}

/-- An unnormalized indicator for use in the reciprocal-mass convention. -/
def hit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

lemma hit_nonneg (p n : ℕ) : 0 ≤ hit p n := by unfold hit; split <;> norm_num

lemma hit_periodic (p : ℕ) : Periodic (hit p) p := by
  intro n
  simp [hit]

lemma pm_hit (hp : 0 < p) : periodMean p (hit p) = 1 / (p:ℝ) := by
  rw [periodMean,sum_eq_single_of_mem 0 (mem_range.mpr hp)]
  · simp [hit]
  · intro n hn hne
    exact ite_eq_right (fun h => (mem_range.mp hn).not_ge (Nat.le_of_dvd
      (Nat.pos_of_ne_zero hne) h))

private lemma pm_hit_mul (hp : ∀ p ∈ P, Nat.Prime p) (h : p ∈ P) (k : q ∈ P) :
    periodMean (modulus P) (fun z => hit p z * hit q z) ≤
      (1 / (p:ℝ)) * (1 / (q:ℝ)) + (if p = q then 1 / (p:ℝ) else 0) := by
  have hpos := (hp p h).pos
  by_cases he : p = q
  · subst q
    have heq : (fun z => hit p z * hit p z) = hit p := by
      funext z
      simp only [hit]
      split <;> simp
    rw [heq,pm_multiple (modulus_pos hp) (dvd_modulus h) (hit_periodic p),pm_hit hpos,
      ite_eq_left rfl]
    exact le_add_of_nonneg_left (by positivity)
  · have hc := (Nat.coprime_primes (hp p h) (hp q k)).mpr he
    have hd := hc.mul_dvd_of_dvd_of_dvd (dvd_modulus h) (dvd_modulus k)
    have hh : Periodic (fun z => hit p z * hit q z) (p*q) := by
      intro z
      simp only [hit, ← Nat.dvd_add_iff_left (dvd_mul_right p q),
        ← Nat.dvd_add_iff_left (dvd_mul_left q p)]
    have hq := (hp q k).pos
    rw [pm_multiple (modulus_pos hp) hd hh, pm_independent hpos hq hc
      (hit_periodic p) (hit_periodic q), pm_hit hpos, pm_hit hq, ite_eq_right he, add_zero]

lemma mark_periodic (P : Finset ℕ) : Periodic (mark P) (modulus P) := by
  intro z
  simp only [mark]
  congr 1
  exact sum_congr rfl fun p hp => by simp [← Nat.dvd_add_iff_left (dvd_modulus hp)]

lemma gap_periodic (P : Finset ℕ) : Periodic (gap P) (modulus P) := by
  intro z
  simp only [gap,mark_periodic P z]

lemma pm_mark (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty) :
    periodMean (modulus P) (mark P) = 1 := by
  change periodMean (modulus P) (fun z => (mass P)⁻¹ * ∑ p ∈ P, hit p z) = _
  rw [pm_mul,pm_sum]
  have hh : (∑ p ∈ P, periodMean (modulus P) (hit p)) = mass P :=
    sum_congr rfl fun p h => (pm_multiple (modulus_pos hp) (dvd_modulus h)
      (hit_periodic p)).trans (pm_hit (hp p h).pos)
  rw [hh,inv_mul_cancel₀ (mass_pos hp hs).ne']

lemma pm_mark_sq (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty) :
    periodMean (modulus P) (fun z => mark P z ^ 2) ≤ 1 + 1 / mass P := by
  have hm := mass_pos hp hs
  have hx (z : ℕ) : mark P z ^ 2 =
      (mass P)⁻¹ ^ 2 * ∑ p ∈ P, ∑ q ∈ P, hit p z * hit q z := by
    change ((mass P)⁻¹ * ∑ p ∈ P, hit p z) ^ 2 = _
    rw [mul_pow,sq (∑ p ∈ P, _), sum_mul_sum]
  simp_rw [hx]
  rw [pm_mul, pm_sum (modulus P) P (fun p z => ∑ q ∈ P, hit p z * hit q z)]
  calc
    _ ≤ (mass P)⁻¹ ^ 2 * ∑ p ∈ P, ∑ q ∈ P, ((1 / (p:ℝ)) * (1 / (q:ℝ)) +
        (if p = q then 1 / (p:ℝ) else 0)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun p h => ?_) (sq_nonneg _)
      rw [pm_sum (modulus P) P (fun q z => hit p z * hit q z)]
      exact sum_le_sum fun q k => pm_hit_mul hp h k
    _ = (mass P)⁻¹ ^ 2 * (mass P * mass P + mass P) := by
      simp only [mass, sum_add_distrib, sum_mul_sum]
      congr 2
      exact sum_congr rfl fun p h => by simp [h]
    _ = _ := by field_simp

lemma pm_gap_abs (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty) :
    periodMean (modulus P) (fun z => |gap P z|) ≤ 2 := by
  have h (z : ℕ) : |gap P z| ≤ mark P z + 1 := by
    rw [gap]
    simpa only [abs_of_nonneg (mark_nonneg P z),abs_one] using abs_sub (mark P z) 1
  refine (pm_mono h).trans ?_
  rw [pm_add _ (mark P) (fun _ => 1), pm_mark hp hs, pm_const (modulus_pos hp)]
  norm_num

lemma pm_gap_sq (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty) :
    periodMean (modulus P) (fun z => gap P z ^ 2) ≤ 1 / mass P := by
  have he (z : ℕ) : gap P z ^ 2 = mark P z^2 + ((-2)*mark P z + 1) := by
    unfold gap
    ring
  simp_rw [he]
  rw [pm_add, pm_add, pm_mul, pm_const (modulus_pos hp), pm_mark hp hs]
  linarith only [pm_mark_sq hp hs]

end Chowla.Gram
end
end

-- Chowla.Gram.Exponential
/-! # A maximal inequality with individual first moments

The first moments are used together with a common bound to control
quadratic terms. This remains effective when a single prime usually
does not put a point in the block at all.
-/

noncomputable section
noncomputable section
open Finset
open Real (exp log)

namespace Chowla.Gram
open Erase

variable {S : Finset ℕ} {t A : ℝ} {b : ℕ → ℝ}

private lemma exp_le (ht : |t| * A ≤ 1) {x : ℝ} (hx : |x| ≤ A) :
    exp (t*x) ≤ 1 + t*x + t^2*A*|x| := by
  have htx : |t*x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans ht
  have hh := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le htx)).2
  have hs : |t*x|^2 ≤ t^2*A*|x| := by
    rw [abs_mul,mul_pow,sq_abs, mul_assoc (t^2)]
    exact mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)) (sq_nonneg t)
  rw [sq_abs] at hs
  linarith only [hh,hs]

private lemma exp_single {p : ℕ} {f : ℕ → ℝ} {B : ℝ} (ht : |t| * A ≤ 1) (ha : 0 ≤ A)
    (h0 : ∑ r ∈ range p, f r = 0) (hb : ∀ r ∈ range p, |f r| ≤ A)
    (hm : ∑ r ∈ range p, |f r| ≤ p*B) :
    ∑ r ∈ range p, exp (t*f r) ≤ p * exp (t^2*A*B) := by
  calc
    _ ≤ ∑ r ∈ range p, (1 + t*f r + t^2*A*|f r|) :=
      sum_le_sum fun r hr => exp_le ht (hb r hr)
    _ ≤ p * (t^2*A*B + 1) := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, h0]
      simp only [sum_const, card_range, nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ t^2*A by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Nat.cast_nonneg _)

private lemma exp_real (hp : ∀ p ∈ S, Nat.Prime p) (ha : 0 ≤ A) (ht : |t| * A ≤ 1)
    (f : ℕ → ℕ → ℝ)
    (hr : ∀ p ∈ S, ∀ z, f p (z % p) = f p z)
    (h0 : ∀ p ∈ S, ∑ r ∈ range p, f p r = 0)
    (hb : ∀ p ∈ S, ∀ z, |f p z| ≤ A)
    (hm : ∀ p ∈ S, ∑ z ∈ range p, |f p z| ≤ p*b p) :
    (∑ z ∈ range (modulus S), exp (t * ∑ p ∈ S, f p z)) ≤
      (modulus S : ℝ) * exp (t^2*A*∑ p ∈ S, b p) := by
  calc
    _ = ∑ z ∈ range (modulus S), ∏ p ∈ S, exp (t * f p (z % p)) := by
      refine sum_congr rfl fun z _ => ?_
      rw [mul_sum, Real.exp_sum]
      exact prod_congr rfl fun p h => by rw [hr p h z]
    _ = ∏ p ∈ S, ∑ r ∈ range p, exp (t * f p r) :=
      sum_prod_residues hp (fun p r => exp (t * f p r))
    _ ≤ ∏ p ∈ S, (p : ℝ) * exp (t^2*A*b p) :=
      prod_le_prod₀ (fun p _ => sum_nonneg fun r _ => (Real.exp_pos _).le)
        (fun p h => exp_single ht ha (h0 p h) (fun r _ => hb p h r) (hm p h))
    _ = _ := by
      rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, modulus, Nat.cast_prod]

private lemma exp_two (hp : ∀ p ∈ S, Nat.Prime p) (ha : 0 ≤ A) (ht : |t| * A ≤ 1)
    (f : ℕ → ℕ → ℝ)
    (hr : ∀ p ∈ S, ∀ z, f p (z % p) = f p z)
    (h0 : ∀ p ∈ S, ∑ r ∈ range p, f p r = 0)
    (hb : ∀ p ∈ S, ∀ z, |f p z| ≤ A)
    (hm : ∀ p ∈ S, ∑ z ∈ range p, |f p z| ≤ p*b p) :
    (∑ z ∈ range (modulus S), twoSided t (∑ p ∈ S, f p z)) ≤
      2 * (modulus S : ℝ) * exp (t^2*A*∑ p ∈ S, b p) := by
  unfold twoSided
  rw [sum_add_distrib]
  have hn := exp_real hp ha (show |-t| * A ≤ 1 by rwa [abs_neg]) f hr h0 hb hm
  rw [neg_sq] at hn
  linarith only [hn, exp_real hp ha ht f hr h0 hb hm]

private lemma exp_norm (hp : ∀ p ∈ S, Nat.Prime p) (ha : 0 ≤ A)
    (ht : 0 ≤ t) (ht' : t*A ≤ 1)
    (f : ℕ → ℕ → ℂ)
    (hr : ∀ p ∈ S, ∀ z, f p (z % p) = f p z)
    (h0 : ∀ p ∈ S, ∑ r ∈ range p, f p r = 0)
    (hb : ∀ p ∈ S, ∀ z, ‖f p z‖ ≤ A)
    (hm : ∀ p ∈ S, ∑ z ∈ range p, ‖f p z‖ ≤ p*b p) :
    (∑ z ∈ range (modulus S), exp (t/2 * ‖∑ p ∈ S, f p z‖)) ≤
      4 * (modulus S : ℝ) * exp (t^2*A*∑ p ∈ S, b p) := by
  have hta : |t| * A ≤ 1 := by rwa [abs_of_nonneg ht]
  have hre := exp_two hp ha hta (fun p z => (f p z).re)
    (fun p h z => congrArg Complex.re (hr p h z))
    (fun p h => by rw [← Complex.re_sum, h0 p h, Complex.zero_re])
    (fun p h z => (Complex.abs_re_le_norm _).trans (hb p h z))
    (fun p h => (sum_le_sum fun z _ => Complex.abs_re_le_norm (f p z)).trans (hm p h))
  have him := exp_two hp ha hta (fun p z => (f p z).im)
    (fun p h z => congrArg Complex.im (hr p h z))
    (fun p h => by rw [← Complex.im_sum, h0 p h, Complex.zero_im])
    (fun p h z => (Complex.abs_im_le_norm _).trans (hb p h z))
    (fun p h => (sum_le_sum fun z _ => Complex.abs_im_le_norm (f p z)).trans (hm p h))
  refine le_trans (sum_le_sum fun z _ => exp_half_norm_le ht (∑ p ∈ S, f p z)) ?_
  simp only [sum_add_distrib, Complex.re_sum, Complex.im_sum]
  linarith only [hre, him]

variable {D : Type*} [Fintype D] [Nonempty D]

/-- A logarithmic maximal bound for complete periods of centered prime sums.
Here A is a pointwise bound for each prime, b p its mean absolute bound. -/
theorem maximal (hp : ∀ p ∈ S, Nat.Prime p) (ha : 0 ≤ A)
    (ht : 0 < t) (ht' : t*A ≤ 1)
    (f : D → ℕ → ℕ → ℂ)
    (hr : ∀ d p, p ∈ S → ∀ z, f d p (z % p) = f d p z)
    (h0 : ∀ d p, p ∈ S → ∑ r ∈ range p, f d p r = 0)
    (hb : ∀ d p, p ∈ S → ∀ z, ‖f d p z‖ ≤ A)
    (hm : ∀ d p, p ∈ S → ∑ z ∈ range p, ‖f d p z‖ ≤ p*b p) :
    (∑ z ∈ range (modulus S), maximum (fun d => ∑ p ∈ S, f d p z)) / (modulus S : ℝ) ≤
      2*log (4*(Fintype.card D:ℝ))/t + 2*t*A*∑ p ∈ S, b p := by
  let X (z : ℕ) (d : D) := ∑ p ∈ S, f d p z
  have hD : 0 < (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos
  have hE : (∑ z ∈ range (modulus S), exp (t/2 * maximum (X z))) ≤
      (modulus S : ℝ) * exp (log (4 * Fintype.card D) + t^2*A*∑ p ∈ S, b p) := by
    refine le_trans (sum_le_sum (fun z _ => exp_maximum_le (t/2) (X z))) ?_
    rw [sum_comm]
    refine le_trans (sum_le_sum (fun d _ =>
      exp_norm hp ha ht.le ht' (f d) (hr d) (h0 d) (hb d) (hm d))) ?_
    rw [sum_const, card_univ, nsmul_eq_mul, Real.exp_add, Real.exp_log (by positivity)]
    exact le_of_eq (by ring)
  have h := sum_le_of_exp_sum_le hE
  rw [← mul_sum] at h
  have hq : 0 < (modulus S : ℝ) := by exact_mod_cast modulus_pos hp
  change (∑ z ∈ range (modulus S), maximum (X z)) / (modulus S : ℝ) ≤ _
  field_simp
  linarith only [h]

end Chowla.Gram
end
end

-- Chowla.Gram.Rows
/-! # Prime rows in blocks of arbitrary length

A prime much larger than the block gives a sparse row, while a prime
smaller than the block gives a row of bounded mass. The same estimate
covers both using the first moment and a pointwise bound.
-/

noncomputable section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos maximum row row_mod row_sum)
open Levels Levels.Band

variable {H p : ℕ} {P : Finset ℕ} {T α t : ℝ} {a : Word}

private lemma mark_total (hp : 0 < p) (H z : ℕ) :
    ∑ v ∈ range H, Erase.mark p (z+v) ≤ (H:ℝ)+p := by
  have hf : Periodic (fun i => Erase.mark p (z+i)) p := by
    intro i
    simp [Erase.mark, ← Nat.add_assoc]
  have hb := range_bound hp hf (fun i => Erase.mark_nonneg p _) H
  rwa [periodMean,Erase.sum_mark_comm hp,div_self (by positivity : (p:ℝ) ≠ 0),mul_one] at hb

private lemma row_majorant (hh : 0 < H) (ha : ∀ v ∈ range H, ‖a v‖ ≤ T) (p z : ℕ) :
    ‖row H p a z‖ * (H:ℝ) ≤ ∑ v ∈ range H, (Erase.mark p (z+v)+1)*T := by
  rw [row,norm_div,Complex.norm_natCast,div_mul_cancel₀ _ (by positivity)]
  refine (norm_sum_le _ _).trans <| sum_le_sum fun v hv => ?_
  rw [norm_mul]
  apply mul_le_mul _ (ha v hv) (norm_nonneg _) (by have := Erase.mark_nonneg p (z+v); positivity)
  refine (norm_sub_le _ _).trans_eq ?_
  rw [Complex.norm_of_nonneg (Erase.mark_nonneg p _),norm_one]

lemma row_uniform (hh : 0 < H) (hp : 0 < p) (ht : 0 ≤ T)
    (ha : ∀ v ∈ range H, ‖a v‖ ≤ T) (z : ℕ) :
    ‖row H p a z‖ ≤ (2 + (p:ℝ)/H)*T := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (H:ℝ))
  apply (row_majorant hh ha p z).trans
  rw [← sum_mul, sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  have hle := mul_le_mul_of_nonneg_right
    (add_le_add_left (mark_total hp H z) (H:ℝ)) ht
  apply hle.trans
  exact le_of_eq (by field_simp; ring)

lemma row_first (hh : 0 < H) (hp : 0 < p) (ha : ∀ v ∈ range H, ‖a v‖ ≤ T) :
    ∑ z ∈ range p, ‖row H p a z‖ ≤ (p:ℝ)*(2*T) := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (H:ℝ))
  rw [sum_mul]
  apply (sum_le_sum fun z _ => row_majorant hh ha p z).trans
  rw [sum_comm]
  simp only [← sum_mul, sum_add_distrib, Erase.sum_mark hp, sum_const, card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma gap_expansion (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty) (n : ℕ) :
    (gap P n : ℂ) =
      ∑ p ∈ P, (weight P p:ℂ) * ((Erase.mark p n:ℂ)-1) := by
  have he (p : ℕ) (h : p ∈ P) :
      weight P p * Erase.mark p n = (mass P)⁻¹ * hit p n := by
    have hpos := (hp p h).pos
    simp only [weight, Erase.mark, hit]
    split
    · field_simp
    · simp
  have hr : (gap P n : ℝ) = ∑ p ∈ P, weight P p * (Erase.mark p n - 1) := by
    simp only [mul_sub,mul_one,sum_sub_distrib,sum_weight hp hs,gap]
    rw [sum_congr rfl he,← mul_sum]
    rfl
  exact_mod_cast hr

/-- An upper bound for the cost of changing one residue after averaging
over H positions. -/
def RowSize (P : Finset ℕ) (H : ℕ) (α : ℝ) : Prop :=
  ∀ p ∈ P, weight P p * (2 + (p:ℝ) / H) ≤ α

lemma rowSize_of_reciprocals (hp : ∀ p ∈ P, Nat.Prime p)
    (ha : ∀ p ∈ P, (2/(p:ℝ) + 1/(H:ℝ)) / mass P ≤ α) :
    RowSize P H α := by
  intro p h
  have hh := (hp p h).pos
  apply le_trans _ (ha p h)
  unfold weight
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul,mul_add]
  have he : (mass P)⁻¹ * (p:ℝ)⁻¹ * ((p:ℝ) * (H:ℝ)⁻¹) = (mass P)⁻¹ * (H:ℝ)⁻¹ := by
    rw [mul_assoc, ← mul_assoc (p:ℝ)⁻¹, inv_mul_cancel₀ (by positivity), one_mul]
  rw [he]
  exact le_of_eq (by ring)

variable {D : Type*} [Fintype D] [Nonempty D]

/-- Price for a dictionary of cardinality d and a clipped coefficient of size T. -/
def rowPrice (d : ℕ) (α T t : ℝ) := 2*Real.log (4*(d:ℝ))/t + 4*t*α*T^2

/-- Maximal unnormalized sum over a whole sliding block. -/
theorem gap_max (hh : 0 < H) (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hα : 0 ≤ α) (hsize : RowSize P H α) (hT : 0 ≤ T)
    (ht : 0 < t) (ht' : t*(α*T) ≤ 1)
    (A : D → Word) (ha : ∀ d, ∀ v ∈ range H, ‖A d v‖ ≤ T) :
    periodMean (modulus P) (fun z =>
      maximum (fun d => ∑ v ∈ range H, (gap P (z+v):ℂ) * A d v)) ≤
      H * rowPrice (Fintype.card D) α T t := by
  let F (d : D) (p z : ℕ) := (weight P p:ℂ) * row H p (A d) z
  have hf (d p z) : ‖F d p z‖ = weight P p * ‖row H p (A d) z‖ := by
    unfold F
    rw [norm_mul,Complex.norm_of_nonneg (weight_nonneg _ _)]
  have hb (d : D) (p : ℕ) (h : p ∈ P) (z : ℕ) : ‖F d p z‖ ≤ α*T := by
    rw [hf]
    refine (mul_le_mul_of_nonneg_left (row_uniform hh (hp p h).pos hT (ha d) z)
      (weight_nonneg _ _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hsize p h) hT
  have hm (d : D) (p : ℕ) (h : p ∈ P) :
      ∑ z ∈ range p, ‖F d p z‖ ≤ (p:ℝ) * (weight P p * (2*T)) := by
    simp only [hf, ← mul_sum]
    rw [mul_left_comm (p:ℝ)]
    exact mul_le_mul_of_nonneg_left (row_first hh (hp p h).pos (ha d)) (weight_nonneg _ _)
  have hx := maximal (b := fun p => weight P p * (2*T)) hp (mul_nonneg hα hT) ht ht' F
    (fun d p _ z => by simp only [F,row_mod])
    (fun d p h => by simp only [F, ← mul_sum, row_sum H (hp p h).pos, mul_zero]) hb hm
  rw [← sum_mul,sum_weight hp hs,one_mul] at hx
  have he (z : ℕ) (d : D) : ∑ p ∈ P, F d p z =
      (∑ v ∈ range H, (gap P (z+v):ℂ) * A d v) / (H:ℂ) := by
    simp only [F,row, gap_expansion hp hs, mul_div_assoc', mul_sum, ← sum_div]
    rw [sum_comm]
    simp only [sum_mul,mul_assoc]
  simp_rw [he, Erase.maximum_div_nat] at hx
  rw [← sum_div, div_right_comm] at hx
  rw [periodMean,rowPrice,mul_comm (H:ℝ)]
  apply (div_le_iff₀ (by positivity : 0 < (H:ℝ))).mp
  exact hx.trans_eq (by ring)

end Chowla.Gram
end
end

-- Chowla.Gram.Envelope
/-! # A deterministic sliding envelope for two independent periods

For each fixed value of the second period, truncate its coefficients at
T. The lost mass is controlled by the second moment rather than the
largest occupancy of a cell.
-/

noncomputable section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos maximum maximum_nonneg norm_le_maximum)
open Levels Levels.Harmonic

variable {H q : ℕ} {P : Finset ℕ} {T ρ : ℝ} {W : Waves} {D : Finset Word}

/-- Truncated real coefficient. -/
def trim (T x : ℝ) := if |x| ≤ T then x else 0

lemma abs_trim (h : 0 ≤ T) (x : ℝ) : |trim T x| ≤ T := by
  unfold trim
  split
  · assumption
  · rwa [abs_zero]

lemma trim_error (ht : 0 < T) (x : ℝ) : |x-trim T x| ≤ x^2/T := by
  unfold trim
  split
  · rw [sub_self,abs_zero]
    positivity
  · rename_i h
    rw [sub_zero, le_div_iff₀ ht, ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (abs_nonneg _)

def defect (ρ T x : ℝ) : ℝ := ρ * |x| + x^2/T

lemma defect_nonneg (hρ : 0 ≤ ρ) (ht : 0 ≤ T) (x : ℝ) : 0 ≤ defect ρ T x := by
  unfold defect
  positivity

lemma discrepancy_term {a d : ℂ} (hd : ‖d‖ ≤ 1) (had : ‖a-d‖ ≤ ρ)
    (ht : 0 < T) (g x : ℝ) :
    ‖((g*x:ℝ):ℂ) * conj a - (g:ℂ) * ((trim T x:ℂ) * conj d)‖ ≤ |g| * defect ρ T x := by
  have he : ((g*x:ℝ):ℂ) * conj a - (g:ℂ) * ((trim T x:ℂ) * conj d) =
      (g:ℂ) * (conj (a-d) * x + ((x-trim T x:ℝ):ℂ) * conj d) := by
    rw [map_sub,Complex.ofReal_mul,Complex.ofReal_sub]
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
  · rw [norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right had (abs_nonneg _)
  · rw [norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hd).trans (trim_error ht _)

lemma corr_range (f a : Word) {z l r H : ℕ} (hl : z ≤ l+1) (hr : r < z+H) :
    corr f a (Ioc l r) = ∑ v ∈ range H, f (z+v) * conj (cut l r a (z+v)) := by
  have hh : Ioc l r ⊆ Ico z (z+H) := by
    intro n hn
    rw [mem_Ioc] at hn
    rw [mem_Ico]
    omega
  calc
    _ = ∑ n ∈ Ioc l r, f n * conj (cut l r a n) :=
      sum_congr rfl fun n hn => by rw [cut,ite_eq_left (mem_Ioc.mp hn)]
    _ = ∑ n ∈ Ico z (z+H), f n * conj (cut l r a n) := by
      exact sum_subset hh fun n _ hn => by simp [cut,show ¬(l < n ∧ n ≤ r) from
        fun hh => hn (mem_Ioc.mpr hh)]
    _ = _ := by rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

variable [Nonempty D]

/-- The maximum is taken after both periods are revealed. -/
def main (P : Finset ℕ) (H : ℕ) (D : Finset Word) [Nonempty D]
    (T : ℝ) (b : ℕ → ℝ) (x y : ℕ) : ℝ :=
  maximum (fun d : D => ∑ v ∈ range H, (gap P (x+v):ℂ) *
    ((trim T (b (y+v)):ℂ) * conj (d.val v)))

def error (P : Finset ℕ) (H : ℕ) (ρ T : ℝ) (b : ℕ → ℝ) (z : ℕ) : ℝ :=
  ∑ v ∈ range H, |gap P (z+v)| * defect ρ T (b (z+v))

def envelope (P : Finset ℕ) (H : ℕ) (D : Finset Word) [Nonempty D]
    (ρ T : ℝ) (b : ℕ → ℝ) (z : ℕ) :=
  main P H D T b z z + error P H ρ T b z

lemma envelope_nonneg (P : Finset ℕ) (H : ℕ) (D : Finset Word) [Nonempty D]
    (hρ : 0 ≤ ρ) (ht : 0 ≤ T) (b : ℕ → ℝ) (z : ℕ) :
    0 ≤ envelope P H D ρ T b z :=
  (add_nonneg) (maximum_nonneg _) <| sum_nonneg fun _ _ =>
    mul_nonneg (abs_nonneg _) (defect_nonneg hρ ht _)

/-- A pointwise inequality for every atom, including arbitrary cutoffs. -/
theorem envelope_bound (hn : Net W H D ρ) (ht : 0 < T)
    (P : Finset ℕ) (b : ℕ → ℝ) (z : ℕ) :
    Sliding.Envelope W (fun n => ((gap P n * b n : ℝ):ℂ)) z H (envelope P H D ρ T b z) := by
  intro a ha l r hl hr
  obtain ⟨d,hd,hclose⟩ := hn.approx z _ (W.restrict l r ha)
  rw [corr_range _ _ hl hr]
  let A (v : ℕ) := ((gap P (z+v)*b (z+v):ℝ):ℂ) * conj (cut l r a (z+v))
  let B (v : ℕ) := (gap P (z+v):ℂ) * ((trim T (b (z+v)):ℂ) * conj (d v))
  have h₁ : ‖∑ v ∈ range H, B v‖ ≤ main P H D T b z z :=
    norm_le_maximum (fun w : D => ∑ v ∈ range H, (gap P (z+v):ℂ) *
      ((trim T (b (z+v)):ℂ) * conj (w.val v))) (⟨d,hd⟩ : D)
  have h₂ : ‖∑ v ∈ range H, (A v - B v)‖ ≤ error P H ρ T b z :=
    (norm_sum_le _ _).trans <| sum_le_sum fun v hv =>
      discrepancy_term (hn.bound d hd v hv) (hclose v hv) ht _ _
  change ‖∑ v ∈ range H, A v‖ ≤ _
  have he : (∑ v ∈ range H, A v) =
      (∑ v ∈ range H, B v) + ∑ v ∈ range H, (A v - B v) := by
    rw [sum_sub_distrib,add_sub_cancel]
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

lemma main_periodic_left (P : Finset ℕ) (H : ℕ) (D : Finset Word) [Nonempty D]
    (T : ℝ) (b : ℕ → ℝ) (y : ℕ) :
    Periodic (fun x => main P H D T b x y) (modulus P) := by
  intro n
  simp only [main,Nat.add_right_comm n (modulus P),gap_periodic P _]

lemma main_periodic_right (P : Finset ℕ) (H : ℕ) (D : Finset Word) [Nonempty D]
    (T : ℝ) {b : ℕ → ℝ} (hb : Periodic b q) (x : ℕ) :
    Periodic (main P H D T b x) q := by
  intro n
  simp only [main,Nat.add_right_comm n q,hb _]

lemma envelope_periodic (P : Finset ℕ) (H : ℕ) (D : Finset Word) [Nonempty D]
    (ρ T : ℝ) {b : ℕ → ℝ} (hb : Periodic b q) :
    Periodic (envelope P H D ρ T b) (modulus P*q) := by
  have h₁ : Periodic (gap P) (modulus P*q) := by
    simpa only [nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] using (gap_periodic P).nsmul q
  have h₂ : Periodic b (modulus P*q) := by
    simpa only [nsmul_eq_mul,Nat.cast_id] using hb.nsmul (modulus P)
  intro n
  simp only [envelope, main, error, Nat.add_right_comm n (modulus P*q), h₁ _,h₂ _]

end Chowla.Gram
end
end

-- Chowla.Gram.Mean
/-! # Averaging over the two independent periods after clipping -/

noncomputable section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos)
open Levels Levels.Band Levels.Harmonic

variable {H q : ℕ} {P Q : Finset ℕ} {T ρ α t B C : ℝ}
  {W : Waves} {D : Finset Word} {b : ℕ → ℝ}

lemma pm_defect (hρ : 0 ≤ ρ) (ht : 0 ≤ T)
    (hl : periodMean q (fun y => |b y|) ≤ B)
    (hu : periodMean q (fun y => (b y)^2) ≤ C) :
    periodMean q (fun y => defect ρ T (b y)) ≤ ρ*B + C/T := by
  unfold defect
  rw [pm_add,pm_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left hl hρ) ?_
  conv_lhs => simp only [div_eq_mul_inv]
  rw [pm_mul',← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hu ht

lemma pm_error (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hq : 0 < q) (hc : (modulus P).Coprime q) (hb : Periodic b q)
    (hρ : 0 ≤ ρ) (ht : 0 ≤ T)
    (hl : periodMean q (fun y => |b y|) ≤ B)
    (hu : periodMean q (fun y => (b y)^2) ≤ C) (H : ℕ) :
    periodMean (modulus P*q) (error P H ρ T b) ≤ H * (2 * (ρ*B + C/T)) := by
  let f := fun z => |gap P z|
  let g := fun z => defect ρ T (b z)
  have hf : Periodic f (modulus P) := fun z => congrArg abs (gap_periodic P z)
  have hg : Periodic g q := fun z => congrArg (defect ρ T) (hb z)
  have hp' : Periodic (fun z => f z * g z) (modulus P*q) := by
    have hh : Periodic f (modulus P*q) := by
      simpa only [nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] using hf.nsmul q
    have hh' : Periodic g (modulus P*q) := by
      simpa only [nsmul_eq_mul,Nat.cast_id] using hg.nsmul (modulus P)
    exact fun z => congrArg₂ (· * ·) (hh z) (hh' z)
  change periodMean _ (fun z => ∑ v ∈ range H, f (z+v) * g (z+v)) ≤ _
  rw [pm_sum _ _ (fun v z => f (z+v) * g (z+v))]
  have he (v : ℕ) : periodMean (modulus P*q) (fun z => f (z+v) * g (z+v)) =
      periodMean (modulus P) f * periodMean q g :=
    (pm_shift hp' v).trans (pm_independent (modulus_pos hp) hq hc hf hg)
  simp_rw [he]
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (pm_gap_abs hp hs) (pm_defect hρ ht hl hu)
      (pm_nonneg fun _ => defect_nonneg hρ ht _) (by norm_num)) (Nat.cast_nonneg _)

/-- Error in units of the block length. The last two parameters bound
the first absolute moment and the second moment of the other factor. -/
def blockPrice (d : ℕ) (α ρ T t B C : ℝ) :=
  rowPrice d α T t + 2 * (ρ*B+C/T)

lemma pm_main [Nonempty D] (hn : Net W H D ρ) (hh : 0 < H)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hq : 0 < q) (hc : (modulus P).Coprime q) (hb : Periodic b q)
    (hα : 0 ≤ α) (hsize : RowSize P H α) (hT : 0 ≤ T)
    (ht : 0 < t) (ht' : t*(α*T) ≤ 1) :
    periodMean (modulus P*q) (fun z => main P H D T b z z) ≤
      H * rowPrice D.card α T t := by
  rw [pm_split (modulus_pos hp) hq hc (main P H D T b)
    (main_periodic_left P H D T b) (main_periodic_right P H D T hb)]
  apply le_trans _ (pm_const hq ((H:ℝ) * rowPrice D.card α T t)).le
  refine pm_mono fun y => ?_
  have ha (d : D) (v : ℕ) (hv : v ∈ range H) :
      ‖(trim T (b (y+v)) : ℂ) * conj (d.val v)‖ ≤ T := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_conj]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hn.bound d.val d.property v hv)).trans
      (abs_trim hT _)
  simpa only [Fintype.card_coe,main] using gap_max hh hp hs hα hsize hT ht ht'
    (fun (d : D) v => (trim T (b (y+v)) : ℂ) * conj (d.val v)) ha

lemma pm_envelope [Nonempty D] (hn : Net W H D ρ) (hh : 0 < H)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hq : 0 < q) (hc : (modulus P).Coprime q) (hb : Periodic b q)
    (hα : 0 ≤ α) (hsize : RowSize P H α) (hT : 0 ≤ T)
    (ht : 0 < t) (ht' : t*(α*T) ≤ 1)
    (hl : periodMean q (fun y => |b y|) ≤ B)
    (hu : periodMean q (fun y => (b y)^2) ≤ C) :
    periodMean (modulus P*q) (envelope P H D ρ T b) ≤
      H * blockPrice D.card α ρ T t B C := by
  unfold envelope
  rw [pm_add,blockPrice,mul_add]
  exact add_le_add (pm_main hn hh hp hs hq hc hb hα hsize hT ht ht')
    (pm_error hp hs hq hc hb hn.nonneg hT hl hu H)

/-- Supply a nonnegative periodic sliding envelope on all starts.
This form also allows weighted averages over auxiliary residues. -/
def HasEnvelope (W : Waves) (H : ℕ) (f : Word) (q : ℕ) (u : ℝ) : Prop :=
  ∃ M : ℕ → ℝ, (∀ z, 0 ≤ M z) ∧ Periodic M q ∧ (∀ z, Sliding.Envelope W f z H (M z)) ∧
    periodMean q M ≤ H*u

theorem independent_envelope (hn : Net W H D ρ) (hh : 0 < H)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hq : 0 < q) (hc : (modulus P).Coprime q) (hb : Periodic b q)
    (hα : 0 ≤ α) (hsize : RowSize P H α) (hT : 0 < T)
    (ht : 0 < t) (ht' : t*(α*T) ≤ 1)
    (hl : periodMean q (fun y => |b y|) ≤ B)
    (hu : periodMean q (fun y => (b y)^2) ≤ C) :
    HasEnvelope W H (fun n => ((gap P n * b n : ℝ):ℂ)) (modulus P*q)
      (blockPrice D.card α ρ T t B C) := by
  let _ : Nonempty D := hn.nonempty.to_subtype
  exact ⟨envelope P H D ρ T b, envelope_nonneg P H D hn.nonneg hT.le b,
    envelope_periodic P H D ρ T hb, envelope_bound hn hT P b,
    pm_envelope hn hh hp hs hq hc hb hα hsize hT.le ht ht' hl hu⟩

/-- A pair of disjoint prime bands, as used on the two lower levels. -/
theorem two_envelope (hn : Net W H D ρ) (hh : 0 < H)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hs' : Q.Nonempty) (hd : Disjoint P Q)
    (hα : 0 ≤ α) (hsize : RowSize P H α) (hT : 0 < T)
    (ht : 0 < t) (ht' : t*(α*T) ≤ 1) :
    HasEnvelope W H (fun n => ((gap P n * gap Q n : ℝ):ℂ)) (modulus P*modulus Q)
      (blockPrice D.card α ρ T t 2 (1 / mass Q)) :=
  independent_envelope hn hh hp hs (modulus_pos hq) (coprime_moduli hp hq hd)
    (gap_periodic Q) hα hsize hT ht ht' (pm_gap_abs hq hs') (pm_gap_sq hq hs')

end Chowla.Gram
end
end

-- Chowla.Gram.Sliding
/-! # Transfer from a complete period to a harmonic window

Count all sliding starts, avoiding a coprimality condition between the
block length and the period. The two subwindows have centers X/2 and
2X and radius three.
-/

noncomputable section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos)
open Levels Levels.Band Levels.Harmonic

variable {H q : ℕ} {W : Waves} {f a : Word} {X u : ℝ}

lemma HasEnvelope.mono {v : ℝ} (he : HasEnvelope W H f q u) (h : u ≤ v) :
    HasEnvelope W H f q v := by
  obtain ⟨M,hm,hp,hb,hv⟩ := he
  exact ⟨M,hm,hp,hb,hv.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))⟩

lemma HasEnvelope.nonneg (he : HasEnvelope W H f q u) (hh : 0 < H) : 0 ≤ u := by
  obtain ⟨M,hm,_,_,hv⟩ := he
  exact nonneg_of_mul_nonneg_right ((pm_nonneg hm).trans hv) (by positivity : 0 < (H:ℝ))

lemma HasEnvelope.use_sliding (he : HasEnvelope W H f q u) (hh : 0 < H) (hq : 0 < q)
    (hX : (q:ℝ) ≤ X/16) : Sliding.Estimate W f X H (4*u) := by
  have hu := he.nonneg hh
  obtain ⟨M,hm,hp,hb,hv⟩ := he
  refine ⟨M,hm,fun z _ => hb z,?_⟩
  intro x hx _
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hx' : 0 ≤ x := by linarith
  have hsub : points x (2*x) ⊆ range ⌈2*x⌉₊ :=
    fun n hn => mem_range.mpr ((mem_Ico.mp hn).2)
  calc
    _ ≤ ∑ z ∈ range ⌈2*x⌉₊, M z :=
      sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hm z)
    _ ≤ (↑⌈2*x⌉₊ + (q:ℝ)) * periodMean q M := range_bound hq hp hm _
    _ ≤ 4*x * ((H:ℝ) * u) := by
      have ht := Nat.ceil_lt_add_one (show 0 ≤ 2*x by positivity)
      exact mul_le_mul (by linarith) hv (pm_nonneg hm) (by positivity)
    _ = _ := by ring

private lemma split_at_center (hx : 0 < X) (ha : InWindow X 4 a) (hz : a 0 = 0) :
    ∃ l r : ℕ, a = cut 0 l a + cut l r a ∧
      InWindow (X/2) 3 (cut 0 l a) ∧ InWindow (2*X) 3 (cut l r a) := by
  let l := ⌊X⌋₊
  let r := ⌈X*16⌉₊
  have hxl : (l:ℝ) ≤ X := Nat.floor_le hx.le
  have hxr : X*16 ≤ (r:ℝ) := Nat.le_ceil _
  have hle : l ≤ r := by exact_mod_cast (show (l:ℝ) ≤ r by linarith)
  have hw (n : ℕ) (hn : a n ≠ 0) : X ≤ (n:ℝ)*16 ∧ (n:ℝ) ≤ X*16 := by
    have h := ha n hn
    norm_num at h
    exact h
  refine ⟨l,r,?_,?_,?_⟩
  · rw [← cut_split (Nat.zero_le _) hle]
    funext n
    by_cases hn : a n = 0
    · simp [cut,hn]
    have hp : 0 < n := Nat.pos_of_ne_zero (fun h => hn (h.symm ▸ hz))
    have hu : n ≤ r := by exact_mod_cast (hw n hn).2.trans hxr
    rw [cut,ite_eq_left ⟨hp,hu⟩]
  · intro n hn
    have h : (0 < n ∧ n ≤ l) ∧ a n ≠ 0 := by
      by_cases h : 0 < n ∧ n ≤ l
      · exact ⟨h,by simpa only [cut,ite_eq_left h] using hn⟩
      · simp [cut,h] at hn
    have hn' : (n:ℝ) ≤ l := by exact_mod_cast h.1.2
    norm_num
    constructor <;> linarith [(hw n h.2).1]
  · intro n hn
    have h : (l < n ∧ n ≤ r) ∧ a n ≠ 0 := by
      by_cases h : l < n ∧ n ≤ r
      · exact ⟨h,by simpa only [cut,ite_eq_left h] using hn⟩
      · simp [cut,h] at hn
    have hn' : X < (n:ℝ) := Nat.lt_of_floor_lt h.1.1
    norm_num
    constructor <;> linarith [(hw n h.2).2]

/-- Explicit loss for harmonic mass over the two subwindows. -/
theorem HasEnvelope.aligned (he : HasEnvelope W (3*H) f q u) (hh : 0 < H) (hq : 0 < q)
    (hqX : (q:ℝ) ≤ X/32) (hX : 64*(H:ℝ) ≤ X)
    (ha : InWindow X 4 a) (hc : W.Aligned H 1 a) :
    ‖ip f a‖ ≤ 3072*u := by
  have hu := he.nonneg (by positivity)
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hX
  obtain ⟨l,r,heq,h₁,h₂⟩ := split_at_center hx ha hc.at_zero
  have hu₁ := (he.use_sliding (by positivity) hq (X := X/2) (by linarith)).aligned
    hh (by linarith) (by positivity) (hc.cut_mem 0 l) le_rfl h₁
  have hu₂ := (he.use_sliding (by positivity) hq (X := 2*X) (by linarith)).aligned
    hh (by linarith) (by positivity) (hc.cut_mem l r) le_rfl h₂
  have heq' : ip f a = ip f (cut 0 l a) + ip f (cut l r a) := by
    rw [ip, ip, ip, ← (ip_summable f h₁.finite).tsum_add (ip_summable f h₂.finite)]
    refine tsum_congr fun n => ?_
    conv_lhs => rw [heq,Pi.add_apply,map_add,mul_add,add_div]
  rw [heq']
  exact (norm_add_le _ _).trans (by linarith only [hu₁,hu₂])

end Chowla.Gram
end
end

-- Chowla.Gram.Scale
/-! # Explicit polynomial room for a pair of bands

One scale R bounds the reciprocal masses, the entropy of the dictionary
and the target saving. Both large and small prime regimes are allowed.
-/

noncomputable section
noncomputable section
open Finset Function

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos)
open Levels Levels.Band Levels.Harmonic

variable {H q : ℕ} {P Q : Finset ℕ} {R ρ C : ℝ} {W : Waves} {d : ℕ}
  {D : Finset Word} {b : ℕ → ℝ}

lemma scale_price (hr : 1 ≤ R) (hd : Real.log (4 * (d:ℝ)) ≤ R)
    (hρ : ρ ≤ 2/R) (hc : C ≤ R) :
    blockPrice d (1/R^8) ρ (R^2) (R^2) 2 C ≤ 16/R := by
  have h : 0 < R := zero_lt_one.trans_le hr
  unfold blockPrice rowPrice
  calc
    _ ≤ 2*R/R^2 + 4*R^2*(1/R^8)*(R^2)^2 + 2*(2/R*2 + R/R^2) := by gcongr
    _ = 12/R + 4/R^2 := by field_simp; ring
    _ ≤ 16/R := by
      field_simp
      linarith

lemma scale_row (hr : 1 ≤ R) (hp : ∀ p ∈ P, Nat.Prime p)
    (hm : (mass P)⁻¹ ≤ R) (hl : ∀ p ∈ P, 2/(p:ℝ)+1/(H:ℝ) ≤ 1/R^9) :
    RowSize P H (1/R^8) := by
  have h : 0 < R := zero_lt_one.trans_le hr
  apply rowSize_of_reciprocals hp
  intro p hmem
  rw [div_eq_mul_inv _ (mass P)]
  have hn : 0 ≤ mass P := sum_nonneg fun _ _ => by positivity
  refine (mul_le_mul (hl p hmem) hm (inv_nonneg.mpr hn) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

lemma scale_large (hr : 1 ≤ R) (hH : 3*R^9 ≤ H) (hp : ∀ p ∈ P, H ≤ p) :
    ∀ p ∈ P, 2/(p:ℝ) + 1/((3*H:ℕ):ℝ) ≤ 1/R^9 := by
  have h : 0 < R := zero_lt_one.trans_le hr
  have hh : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) hH
  intro p hmem
  have hh' : (H:ℝ) ≤ p := by exact_mod_cast hp p hmem
  have h₁ : 2/(p:ℝ) ≤ 2/(H:ℝ) := div_le_div_of_nonneg_left (by norm_num) hh hh'
  have h₂ : 1/((3*H:ℕ):ℝ) ≤ 1/(H:ℝ) := by
    exact one_div_le_one_div_of_le hh (by push_cast; linarith)
  apply (add_le_add h₁ h₂).trans
  rw [← add_div, div_le_div_iff₀ hh (by positivity)]
  linarith

/-- Existence of a bounded dictionary at the required scale. -/
def SmallNet (W : Waves) (H : ℕ) (R : ℝ) : Prop :=
  ∃ D : Finset Word, ∃ ρ, Net W H D ρ ∧ ρ ≤ 1/R ∧ Real.log (4 * (D.card:ℝ)^2) ≤ R

lemma SmallNet.products (hn : SmallNet W H R) :
    ∃ D : Finset Word, ∃ ρ, Net (Gram.products W) H D ρ ∧ ρ ≤ 2/R ∧
      Real.log (4 * (D.card:ℝ)) ≤ R := by
  obtain ⟨D,ρ,h,hρ,hcard⟩ := hn
  obtain ⟨E,he,hn'⟩ := h.products
  refine ⟨E,2*ρ,hn',?_,?_⟩
  · rw [show 2/R = 2*(1/R) by ring]
    exact mul_le_mul_of_nonneg_left hρ (by norm_num)
  · have hpos : 0 < E.card := card_pos.mpr hn'.nonempty
    exact (Real.log_le_log (by positivity : (0:ℝ) < 4*E.card)
      (mul_le_mul_of_nonneg_left (show (E.card:ℝ) ≤ (D.card:ℝ)^2 by exact_mod_cast he)
        (by norm_num))).trans hcard

theorem scale_envelope (hn : Net W H D ρ) (hh : 0 < H)
    (hr : 1 ≤ R) (hρ : ρ ≤ 2/R) (hcard : Real.log (4 * (D.card:ℝ)) ≤ R)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hm : (mass P)⁻¹ ≤ R) (hl : ∀ p ∈ P, 2/(p:ℝ)+1/(H:ℝ) ≤ 1/R^9)
    (hq : 0 < q) (hc : (modulus P).Coprime q) (hb : Periodic b q)
    (hb₁ : periodMean q (fun y => |b y|) ≤ 2)
    (hb₂ : periodMean q (fun y => (b y)^2) ≤ R) :
    HasEnvelope W H (fun n => ((gap P n * b n : ℝ):ℂ)) (modulus P*q) (16/R) := by
  have h : 0 < R := zero_lt_one.trans_le hr
  have ht : R^2 * (1/R^8 * R^2) ≤ 1 := by
    rw [show R^2 * (1/R^8 * R^2) = 1/R^4 by field_simp]
    exact div_le_self zero_le_one (one_le_pow₀ hr)
  exact (independent_envelope hn hh hp hs hq hc hb (by positivity) (scale_row hr hp hm hl)
    (by positivity) (by positivity) ht hb₁ hb₂).mono (scale_price hr hcard hρ le_rfl)

theorem scale_two (hn : SmallNet W H R) (hh : 0 < H) (hr : 1 ≤ R)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hm : (mass P)⁻¹ ≤ R) (hl : ∀ p ∈ P, 2/(p:ℝ)+1/(H:ℝ) ≤ 1/R^9)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hs' : Q.Nonempty)
    (hm' : (mass Q)⁻¹ ≤ R) (hd : Disjoint P Q) :
    HasEnvelope (products W) H (fun n => ((gap P n * gap Q n : ℝ):ℂ))
      (modulus P*modulus Q) (16/R) := by
  obtain ⟨_,_,hn',hρ,hcard⟩ := hn.products
  apply scale_envelope hn' hh hr hρ hcard hp hs hm hl (modulus_pos hq)
    (coprime_moduli hp hq hd) (gap_periodic Q) (pm_gap_abs hq hs')
  exact (pm_gap_sq hq hs').trans (by rwa [one_div])

/-- The harmonic off-diagonal entry, with only size and dictionary inputs. -/
theorem off_diagonal {X : ℝ} (hn : SmallNet W (3*H) R) (hh : 0 < H) (hr : 1 ≤ R)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hm : (mass P)⁻¹ ≤ R) (hl : ∀ p ∈ P, 2/(p:ℝ)+1/((3*H:ℕ):ℝ) ≤ 1/R^9)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hs' : Q.Nonempty)
    (hm' : (mass Q)⁻¹ ≤ R) (hd : Disjoint P Q)
    (hqX : ((modulus P*modulus Q:ℕ):ℝ) ≤ X/32) (hX : 64*(H:ℝ) ≤ X) :
    OffDiagonal W X H P Q (49152/R) := by
  intro a b ha _ h₁ h₂
  have hx := scale_two hn (by positivity) hr hp hs hm hl hq hs' hm' hd
  have hb := hx.aligned hh (Nat.mul_pos (modulus_pos hp) (modulus_pos hq))
    hqX hX (product_window ha b) (product_aligned h₁ h₂)
  exact hb.trans_eq (by ring)

end Chowla.Gram
end
end

-- Chowla.Gram.Four
/-! # Two-band removal on the harmonic ladder

For the large-prime regime the hypotheses only involve net sizes, the
reciprocal masses, the periods and lower bounds on the block length and
the primes. No correlation hypotheses on the arithmetic function enter.
-/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Gram
open Erase (modulus)
open Levels Levels.Band Levels.Harmonic

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {P Q : ι → Finset ℕ}
  {W : Waves} {f : Word} {X Y ε R : ℝ} {h k : ℕ}

/-- Common prime and period bounds for the two levels. -/
structure Large (s : Finset ι) (P : ι → Finset ℕ)
    (X Y : ℝ) (h k : ℕ) (R : ℝ) : Prop where
  reciprocal : ∀ i ∈ s, (mass (P i))⁻¹ ≤ R
  period : ∀ i ∈ s, (modulus (P i):ℝ)^2 ≤ min X Y / 32
  lower : ∀ i ∈ s, ∀ p ∈ P i, max h k ≤ p

/-- Geometric conditions and the two covering-number estimates. -/
structure Windows (W : Waves) (X Y : ℝ) (h k : ℕ) (R : ℝ) : Prop where
  scale : 1 ≤ R
  length : 3*R^9 ≤ min (h:ℝ) k
  center : 64*(h:ℝ) ≤ X
  center' : 64*(k:ℝ) ≤ Y
  net : SmallNet W (3*h) R
  net' : SmallNet W (3*k) R

lemma pair_size {a b c : ℝ} (ha : a^2 ≤ c) (hb : b^2 ≤ c) : a*b ≤ c := by
  linarith only [ha,hb,sq_nonneg (a-b)]

private lemma large_off (hp : Bands s P w) (hl : Large s P X Y h k R)
    {H : ℕ} {Z : ℝ} (hh : 0 < H) (hr : 1 ≤ R) (hH : 3*R^9 ≤ H)
    (hH' : H ≤ max h k) (hz : 64*(H:ℝ) ≤ Z) (hz' : min X Y ≤ Z)
    (hn : SmallNet W (3*H) R) :
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W Z H (P i) (P j) (49152/R) := by
  intro i hi j hj hne
  refine off_diagonal hn hh hr (hp.prime i hi) (hp.nonempty i hi) (hl.reciprocal i hi)
    (scale_large hr hH fun p hm => hH'.trans (hl.lower i hi p hm))
    (hp.prime j hj) (hp.nonempty j hj) (hl.reciprocal j hj) (hp.disjoint hi hj hne) ?_ hz
  rw [Nat.cast_mul]
  exact (pair_size (hl.period i hi) (hl.period j hj)).trans
    (div_le_div_of_nonneg_right hz' (by norm_num))

/-- The simultaneous removal theorem, with explicit constants. -/
theorem four (hw : ∀ i ∈ s, 0 ≤ w i) (he : 0 ≤ ε)
    (hf : ∀ S, Window S 256 → ∑ n ∈ S, ‖f n‖^2/(n:ℝ) ≤ 100)
    (hp : Bands s P w) (hq : Bands s Q w) (hc : Windows W X Y h k R)
    (hl : Large s P X Y h k R) (hl' : Large s Q X Y h k R)
    (hb : 4 * (100 * (768 + 49152/R * ∑ i ∈ s, w i)) < (∑ i ∈ s, w i) * ε^2) :
    ∃ i ∈ s, Removes W f (P i) X h ε ∧ Removes W f (Q i) X h ε ∧
      Removes W f (P i) Y k ε ∧ Removes W f (Q i) Y k ε := by
  have hr := hc.scale
  have hr' : 0 < R := zero_lt_one.trans_le hr
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hc.length
  have hh : 0 < h := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ)<3*R^9) h₁)
  have hk : 0 < k := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ)<3*R^9) h₂)
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hc.center
  have hy : 0 < Y := lt_of_lt_of_le (by positivity) hc.center'
  exact four_of_offdiag hw (by positivity) he hx hh hy hk hf hp hq
    (large_off hp hl hh hr h₁ (le_max_left ..) hc.center (min_le_left ..) hc.net)
    (large_off hq hl' hh hr h₁ (le_max_left ..) hc.center (min_le_left ..) hc.net)
    (large_off hp hl hk hr h₂ (le_max_right ..) hc.center' (min_le_right ..) hc.net')
    (large_off hq hl' hk hr h₂ (le_max_right ..) hc.center' (min_le_right ..) hc.net')
    hb

end Chowla.Gram
end
end

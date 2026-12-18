import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

open Finset
namespace TriangleR092

private lemma count_sum {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ℝ) = ∑ i : ι, if p i then (1 : ℝ) else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

-- A length-n half-open interval is a union of n unit intervals.
private lemma blocks {M : ℕ} (γ : Fin M → ℝ) (B : ℝ)
    (h : ∀ u : ℝ, ((Finset.univ.filter (fun a => u ≤ γ a ∧ γ a < u+1)).card : ℝ) ≤ B)
    (u : ℝ) (n : ℕ) :
    (∑ a : Fin M, if u ≤ γ a ∧ γ a < u + (n : ℝ) then (1 : ℝ) else 0) ≤ n * B := by
  induction n with
  | zero =>
    have hn (a : Fin M) : ¬ (u ≤ γ a ∧ γ a < u) := fun h => h.2.not_ge h.1
    simp [hn]
  | succ n ih =>
    have hu := h (u + n)
    rw [count_sum] at hu
    rw [Nat.cast_succ, add_mul, one_mul]
    refine le_trans ?_ (add_le_add ih hu)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : u ≤ γ a ∧ γ a < u + ((n : ℝ) + 1)
    · rw [ite_eq_left ha]
      rcases lt_or_ge (γ a) (u + (n : ℝ)) with hlt | hge
      · rw [ite_eq_left ⟨ha.1, hlt⟩, ite_eq_right (fun h' => hlt.not_ge h'.1), add_zero]
      · rw [ite_eq_right (fun h' => hge.not_gt h'.2), ite_eq_left ⟨hge, by linarith [ha.2]⟩, zero_add]
    · rw [ite_eq_right ha]
      split_ifs <;> norm_num

private noncomputable def w (x : ℝ) : ℝ :=
  if |x| ≤ 1 then (Real.cos (Real.pi * x / 2)) ^ 2 else 0

-- Clipping the radius at 1 preserves the weight because cos (π/2) vanishes.
private lemma clip (x : ℝ) :
    w x = Real.cos (Real.pi * min |x| 1 / 2) ^ 2 := by
  unfold w
  split
  next h =>
    rw [min_eq_left h, ← Real.cos_abs (Real.pi * x / 2), abs_div, abs_mul,
      abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  next h => rw [min_eq_right (not_le.mp h).le, mul_one, Real.cos_pi_div_two]; norm_num

private lemma w_abs (x : ℝ) : |w x| ≤ 1 := by
  rw [clip, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)


private lemma full {M : ℕ} (z : Fin M → ℂ) :
    (∑ a, z a) ^ 2 = ∑ p : Fin M × Fin M, z p.1 * z p.2 := by
  rw [sq, Fintype.sum_prod_type, sum_mul]
  exact sum_congr rfl fun _ _ => mul_sum _ _ _

private lemma restricted {M : ℕ} {B : ℝ} (z : Fin M → ℂ) (s : Finset (Fin M × Fin M))
    (h : ∑ a, ‖z a‖ ≤ B) : ‖∑ p ∈ s, z p.1 * z p.2‖ ≤ B ^ 2 := by
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => norm_nonneg _)).trans ?_
  simp only [norm_mul, Fintype.sum_prod_type, ← mul_sum, ← sum_mul, sq]
  exact mul_self_le_mul_self (sum_nonneg fun _ _ => norm_nonneg _) h

private lemma interior {M : ℕ} {B : ℝ} (z : Fin M → ℂ) (P : Fin M × Fin M → Prop)
    [DecidablePred P] (h : ∑ a, ‖z a‖ ≤ B) (hz : ∀ a, ‖z a‖ ≤ 1)
    (good : ∀ a b, a ≠ b → z a ≠ 0 → z b ≠ 0 → P (a,b)) :
    ‖(∑ a, z a) ^ 2 - ∑ p ∈ univ.filter P, z p.1 * z p.2‖ ≤ B := by
  rw [full, sum_filter, ← sum_sub_distrib, Fintype.sum_prod_type]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ => ?_).trans h)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ b : Fin M, if b = a then ‖z a‖ else 0 := by
      refine sum_le_sum fun b _ => ?_
      dsimp only
      by_cases hp : P (a,b)
      · rw [ite_eq_left hp, sub_self, norm_zero]
        split <;> positivity
      rw [ite_eq_right hp, sub_zero, norm_mul]
      by_cases hb : b = a
      · rw [ite_eq_left hb]; exact mul_le_of_le_one_right (norm_nonneg _) (hz _)
      rw [ite_eq_right hb]
      by_cases ha : z a = 0
      · simp [ha]
      have hb0 : z b = 0 := Classical.byContradiction fun he => hp (good a b (Ne.symm hb) ha he)
      simp [hb0]
    _ = _ := by simp

private lemma extend (K : ℕ) (A : ℤ → ℂ) :
    (∑ j : Fin K, A (j.val : ℤ)) =
      ∑ j ∈ Icc (-2 : ℤ) ((K : ℤ) + 2), if 0 ≤ j ∧ j < (K : ℤ) then A j else 0 := by
  rw [← sum_filter]
  refine sum_bij (fun i _ => (i.val : ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    simp only [mem_filter, mem_Icc]
    omega
  · intro i _ j _ hij
    exact Fin.ext (by omega)
  · intro j hj
    simp only [mem_filter, mem_Icc] at hj
    exact ⟨⟨j.toNat, by omega⟩, mem_univ _, by dsimp; omega⟩

private lemma estimate {M K : ℕ} (z : ℤ → Fin M → ℂ) (P : Fin M × Fin M → Prop)
    [DecidablePred P] (B : ℝ) (hb : 0 ≤ B) (hk : 1 ≤ K)
    (h : ∀ j, ∑ a, ‖z j a‖ ≤ B) (hz : ∀ j a, ‖z j a‖ ≤ 1)
    (hg : ∀ j : ℤ, 1 ≤ j → j ≤ (K : ℤ) - 2 →
      ∀ a b, a ≠ b → z j a ≠ 0 → z j b ≠ 0 → P (a,b)) :
    ‖(∑ j : Fin K, (∑ a, z (j.val : ℤ) a) ^ 2) -
      ∑ j ∈ Icc (-2 : ℤ) ((K : ℤ) + 2), ∑ p ∈ univ.filter P, z j p.1 * z j p.2‖
      ≤ 6 * K * B + 7 * (2 * B ^ 2) := by
  let J := Icc (-2 : ℤ) ((K : ℤ) + 2)
  let E := Icc (-2 : ℤ) 0 ∪ Icc ((K : ℤ) - 1) ((K : ℤ) + 2)
  have hc : (J.card : ℝ) ≤ 6 * K := by
    have : J.card ≤ 6 * K := by unfold J; rw [Int.card_Icc]; omega
    exact_mod_cast this
  have he : ((J ∩ E).card : ℝ) ≤ 7 := by
    have : (J ∩ E).card ≤ 7 := by
      refine (card_le_card (show J ∩ E ⊆ E from inter_subset_right)).trans ?_
      unfold E
      refine (card_union_le _ _).trans ?_
      rw [Int.card_Icc, Int.card_Icc]
      omega
    exact_mod_cast this
  rw [extend K (fun j => (∑ a, z j a) ^ 2), ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ J, (B + if j ∈ E then 2 * B ^ 2 else 0) := by
      refine sum_le_sum fun j hj => ?_
      by_cases hE : j ∈ E
      · rw [ite_eq_left hE]
        refine (norm_sub_le _ _).trans ?_
        have ht : ‖if 0 ≤ j ∧ j < (K : ℤ) then (∑ a, z j a) ^ 2 else 0‖ ≤ B ^ 2 := by
          split
          · rw [full]; exact restricted _ _ (h j)
          · rw [norm_zero]; positivity
        linarith [restricted (z j) (univ.filter P) (h j)]
      · rw [ite_eq_right hE, add_zero]
        simp only [E, mem_union, mem_Icc] at hE hj
        rw [ite_eq_left (show 0 ≤ j ∧ j < (K : ℤ) by omega)]
        exact interior _ _ (h j) (hz j) (hg j (by omega) (by omega))
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_mem, sum_const, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hc hb)
        (mul_le_mul_of_nonneg_right he (by positivity))

end TriangleR092
open TriangleR092

theorem Conjectures.TriangleLogSaving.R092 : (∀ (C1 : ℝ), 0 < C1 →
  ∃ C2 : ℝ, 0 < C2 ∧
    ∀ (T L : ℝ) (M : ℕ) (γ : Fin M → ℝ),
      10 ≤ T →
      let K : ℕ := ⌊Real.sqrt T⌋₊
      let g : ℝ → ℝ := fun t => if |t| ≤ 1 then (Real.cos (Real.pi * t / 2)) ^ 2 else 0
      (∀ a : Fin M, T - 2 ≤ γ a ∧ γ a ≤ T + (K : ℝ) + 2) →
      (∀ t : ℝ, ((Finset.univ.filter (fun a : Fin M => t ≤ γ a ∧ γ a < t + 1)).card : ℝ) ≤ C1 * Real.log T) →
      let QT : ℂ := ∑ j : Fin K,
        (∑ a : Fin M, ((g (γ a - (T + (j.1 : ℝ) + 1 / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((L * γ a : ℝ) : ℂ))) ^ 2
      let wZ : ℝ → ℝ → ℝ := fun x y =>
        ∑ j ∈ Finset.Icc (-2 : ℤ) ((K : ℤ) + 2),
          g (x - (T + (j : ℝ) + 1 / 2)) * g (y - (T + (j : ℝ) + 1 / 2))
      let Qoff : ℂ := ∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M =>
          p.1 ≠ p.2 ∧ T ≤ γ p.1 ∧ γ p.1 ≤ T + (K : ℝ) ∧ T ≤ γ p.2 ∧ γ p.2 ≤ T + (K : ℝ)),
        ((wZ (γ p.1) (γ p.2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((L * (γ p.1 + γ p.2) : ℝ) : ℂ))
      ‖QT - Qoff‖ ≤ C2 * ((Real.log T) ^ 2 + (K : ℝ) * Real.log T)) := by
  intro C1 hC
  refine ⟨24 * C1 + 224 * C1 ^ 2, by positivity, ?_⟩
  intro T L M γ hT K g _hr h QT wZ Qoff
  have hk : 1 ≤ K := by
    apply Nat.le_floor
    apply Real.le_sqrt_of_sq_le
    norm_num
    linarith
  have hl : 0 < Real.log T := Real.log_pos (by linarith)
  let c (j : ℤ) := T + (j : ℝ) + 1 / 2
  let z (j : ℤ) (a : Fin M) := (w (γ a - c j) : ℂ) *
    Complex.exp (Complex.I * ((L * γ a : ℝ) : ℂ))
  let P (p : Fin M × Fin M) := p.1 ≠ p.2 ∧ T ≤ γ p.1 ∧ γ p.1 ≤ T + (K : ℝ) ∧
    T ≤ γ p.2 ∧ γ p.2 ≤ T + (K : ℝ)
  have hz (j : ℤ) (a : Fin M) : ‖z j a‖ ≤ 1 := by
    simp only [z, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    exact w_abs _
  have supp (j : ℤ) (a : Fin M) (ha : z j a ≠ 0) : |γ a - c j| ≤ 1 := by
    by_contra hn
    apply ha
    simp [z, w, hn]
  have bound (j : ℤ) : ∑ a, ‖z j a‖ ≤ 4 * (C1 * Real.log T) := by
    have hm := blocks γ _ h (c j - 2) 4
    norm_num only [Nat.cast_ofNat] at hm
    refine (sum_le_sum fun a _ => ?_).trans hm
    by_cases ha : z j a = 0
    · rw [ha, norm_zero]; split <;> norm_num
    obtain ⟨h₁,h₂⟩ := abs_le.mp (supp j a ha)
    rw [ite_eq_left (show c j - 2 ≤ γ a ∧ γ a < c j - 2 + 4 from ⟨by linarith, by linarith⟩)]
    exact hz _ _
  have hi (j : ℤ) (hj : 1 ≤ j) (hj' : j ≤ (K : ℤ) - 2) (a : Fin M) (ha : z j a ≠ 0) :
      T ≤ γ a ∧ γ a ≤ T + (K : ℝ) := by
    have h₁ : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have h₂ : (j : ℝ) ≤ (K : ℝ) - 2 := by exact_mod_cast hj'
    have hm := abs_le.mp (supp j a ha)
    dsimp [c] at hm
    constructor <;> linarith [hm.1, hm.2]
  have hq : QT = ∑ j : Fin K, (∑ a, z (j.val : ℤ) a) ^ 2 := by
    simp only [QT, z, c, g, w, Int.cast_natCast]
  have hq' : Qoff = ∑ j ∈ Icc (-2 : ℤ) ((K : ℤ) + 2),
      ∑ p ∈ univ.filter P, z j p.1 * z j p.2 := by
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    dsimp only [wZ]
    rw [Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    simp only [z, w, g, c, Complex.ofReal_mul, mul_add, Complex.ofReal_add, Complex.exp_add]
    ring
  rw [hq, hq']
  refine (estimate z P (4 * (C1 * Real.log T)) (by positivity) hk bound hz ?_).trans ?_
  · intro j hj hj' a b hab ha hb
    exact ⟨hab, (hi j hj hj' a ha).1, (hi j hj hj' a ha).2, hi j hj hj' b hb⟩
  · linarith [show 0 ≤ C1 * Real.log T ^ 2 by positivity,
      show 0 ≤ C1 ^ 2 * (K : ℝ) * Real.log T by positivity]

import Conjectures.Erdos.P1110.Paths
import Conjectures.Erdos.P1110.Scales
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Adapted for the Goldbach research desk from Erdos 1110 by Ben Cresswell, copyright 2026.
-- Licensed under the Apache License, Version 2.0. Upstream revision 4c889214cbaad7d085bdf2564ce9f07e040a1dc6.
-- The generating set and representability predicate are adapted from Formal Conjectures.
-- Copyright 2026 The Formal Conjectures Authors, also under the Apache License, Version 2.0.
-- The adaptation reorganizes source modules, omits optional material and uses the desk's module naming.

section RunBinomial

namespace Erdos1110.Runs
noncomputable section

def atom (l e : ℕ) : ℝ := (l.choose e : ℝ) / 2 ^ l

def gain (l : ℕ) : ℝ := Real.exp (Real.log (1 + (l : ℝ)) / 2)

theorem gain_pos (l : ℕ) : 0 < gain l := Real.exp_pos _
theorem atom_nonneg (l e : ℕ) : 0 ≤ atom l e := by unfold atom; positivity

@[simp] theorem gain_sq (l : ℕ) : gain l ^ 2 = 1 + (l : ℝ) := by
  rw [gain, sq, ← Real.exp_add, add_halves, Real.exp_log (by positivity)]

private theorem atom_rec (n : ℕ) :
    (2 * n + 2 : ℝ) * atom (2 * (n + 1)) (n + 1) =
      (2 * n + 1 : ℝ) * atom (2 * n) n := by
  have h : ((n : ℝ) + 1) * ((2 * (n+1)).choose (n+1) : ℝ) =
      2 * (2 * n + 1) * ((2*n).choose n : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold atom
  rw [Nat.mul_add, Nat.mul_one, pow_add]
  field_simp
  rw [Nat.mul_add, Nat.mul_one] at h
  exact h

private theorem even_bounds (n : ℕ) :
    (2 * n + 1 : ℝ) * atom (2 * n) n ^ 2 ≤ 1 ∧
    1 ≤ (4 * n + 1 : ℝ) * atom (2 * n) n ^ 2 := by
  induction n with
  | zero => norm_num [atom]
  | succ n ih =>
    have r := congrArg (fun t : ℝ => t ^ 2) (atom_rec n)
    simp only [mul_pow] at r
    push_cast
    constructor
    · apply le_of_mul_le_mul_left _ (show 0 < (2 * (n : ℝ) + 2) ^ 2 by positivity)
      rw [mul_left_comm, r]
      have h := mul_le_mul_of_nonneg_left ih.1
        (show 0 ≤ (2 * (n : ℝ) + 2) ^ 2 by positivity)
      nlinarith [mul_nonneg (show 0 ≤ (2 * n + 1 : ℝ) by positivity)
        (sq_nonneg (atom (2*n) n))]
    · apply le_of_mul_le_mul_left _ (show 0 < (2 * (n : ℝ) + 2) ^ 2 by positivity)
      rw [mul_left_comm _ (4 * _ + 1), r]
      have h := mul_le_mul_of_nonneg_left ih.2
        (show 0 ≤ (2 * (n : ℝ) + 2) ^ 2 by positivity)
      nlinarith [sq_nonneg (atom (2*n) n)]

private theorem atom_le_even (l e : ℕ) :
    atom l e ≤ atom (2 * (l / 2)) (l / 2) := by
  let n := l / 2
  change atom l e ≤ atom (2*n) n
  have h : l = 2*n ∨ l = 2*n+1 := by unfold n; omega
  rcases h with h|h
  · rw [h]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_le_centralBinom e n)
      (by positivity)
  · have hb : (2*n+1).choose e ≤ 2 * (2*n).choose n := by
      cases e with
      | zero =>
        simpa only [Nat.choose_zero_right] using (Nat.choose_le_centralBinom 0 n).trans
          (show (2*n).choose n ≤ 2 * (2*n).choose n by omega)
      | succ e =>
        rw [Nat.choose_succ_succ, two_mul ((2*n).choose n)]
        exact Nat.add_le_add (Nat.choose_le_centralBinom e n)
          (Nat.choose_le_centralBinom (e+1) n)
    rw [h, atom, atom, pow_succ]
    have hb' : ((2*n+1).choose e : ℝ) ≤ 2 * ((2*n).choose n : ℝ) := by exact_mod_cast hb
    field_simp
    linarith

theorem gain_mul_atom_le (l e : ℕ) : gain l * atom l e ≤ 2 := by
  let n := l / 2
  refine (mul_le_mul_of_nonneg_left (atom_le_even l e) (gain_pos l).le).trans ?_
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow, gain_sq]
  have hl : (1 + l : ℝ) ≤ 2 * (2 * n + 1) := by
    exact_mod_cast (by unfold n; omega : 1 + l ≤ 2 * (2 * n + 1))
  exact (mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans (by
    rw [mul_assoc]
    nlinarith [(even_bounds n).1])

theorem one_le_conditioning (n : ℕ) : 1 ≤ 2 * gain (2 * n) * atom (2 * n) n := by
  have hp := gain_pos (2 * n)
  have ha := atom_nonneg (2 * n) n
  apply le_of_sq_le_sq _ (by positivity)
  rw [one_pow, mul_pow, mul_pow, gain_sq]
  push_cast
  exact (even_bounds n).2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem half_atom_pos (n : ℕ) : 0 < atom (2*n) n := by
  unfold atom
  exact div_pos (by exact_mod_cast Nat.centralBinom_pos n) (by positivity)

theorem inverse_half_atom_le (n : ℕ) : (atom (2*n) n)⁻¹ ≤ 2 * gain (2*n) := by
  rw [← one_div, div_le_iff₀ (half_atom_pos n)]
  exact one_le_conditioning n

end
end Erdos1110.Runs

end RunBinomial

section RunBasic

namespace Erdos1110.Runs
open Finset
noncomputable section

def scale (j : ℕ) : ℝ := j * Real.log 2

theorem scale_nonneg (j : ℕ) : 0 ≤ scale j :=
  mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))

@[simp] theorem exp_scale (j : ℕ) : Real.exp (scale j) = 2^j := by
  rw [scale, Real.exp_nat_mul, Real.exp_log (by norm_num)]

theorem sum_bands {Ω : Type*} (s : Finset Ω) (j : Ω → ℕ) (w : Ω → ℝ)
    {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ)
    (level : ∀ k : ℕ, (∑ x ∈ s with j x = k, w x) ≤ C * Real.exp (-ρ * scale k)) :
    (∑ x ∈ s, w x) ≤ C / (1 - Real.exp (-ρ * Real.log 2)) := by
  classical
  let t := Real.exp (-ρ * Real.log 2)
  have hp : 0 < t := Real.exp_pos _
  have ht : 0 < 1 - t := by
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hρ) (Real.log_pos (by norm_num))
  let N := (∑ x ∈ s, j x) + 1
  have hN : ∀ x ∈ s, j x ∈ range N :=
    fun x hx => mem_range.mpr (Nat.lt_succ_of_le (single_le_sum (f := j)
      (fun _ _ => Nat.zero_le _) hx))
  calc
    _ = ∑ k ∈ range N, ∑ x ∈ s with j x = k, w x :=
      (sum_fiberwise_of_maps_to hN w).symm
    _ ≤ ∑ k ∈ range N, C * t ^ k := by
      refine sum_le_sum fun k _ => (level k).trans_eq ?_
      unfold t scale
      rw [← Real.exp_nat_mul]
      congr 2
      ring
    _ = C * ∑ k ∈ range N, t ^ k := (mul_sum ..).symm
    _ ≤ C / (1 - t) := by
      rw [le_div_iff₀ ht, mul_assoc, geom_sum_mul_neg]
      exact mul_le_of_le_one_right hC (sub_le_self _ (pow_nonneg hp.le _))

end
end Erdos1110.Runs

namespace Erdos1110.Runs

open Finset Inverse
noncomputable section

variable {n : ℕ} (u : RunLayout n)

def start (i : ℕ) := i + ∑ j ∈ range i, u.len j

def stop (i : ℕ) := if i < u.count then u.pos i + 1 else u.pos i

theorem start_add (i : ℕ) : start u i + u.len i = u.pos i := by
  rw [start, RunLayout.pos, sum_range_succ]
  exact Nat.add_assoc ..

theorem start_le (i : ℕ) : start u i ≤ u.pos i :=
  (Nat.le_add_right _ _).trans_eq (start_add u i)

theorem pos_le_stop (i : ℕ) : u.pos i ≤ stop u i := by
  unfold stop
  split <;> omega

theorem stop_le {i : ℕ} (hi : i ≤ u.count) : stop u i ≤ n := by
  unfold stop
  split
  next h => exact (u.pos_strictMono h).trans_eq u.last
  next h => rw [show i = u.count by omega, u.last]

theorem start_next {i : ℕ} (hi : i < u.count) : start u (i+1) = stop u i := by
  rw [stop, ite_eq_left hi, start, RunLayout.pos]
  omega

theorem prod_blocks (f : ℕ → ℝ) :
    (∏ i ∈ range (u.count+1), ∏ j ∈ Ico (start u i) (stop u i), f j) =
      ∏ j ∈ range n, f j := by
  have h : ∀ i ≤ u.count, (∏ k ∈ range i, ∏ j ∈ Ico (start u k) (stop u k), f j) =
      ∏ j ∈ range (start u i), f j := by
    intro i
    induction i with
    | zero => intro _; simp [start]
    | succ i ih =>
      intro hi
      rw [prod_range_succ, ih (Nat.le_of_lt hi), start_next u hi]
      exact prod_range_mul_prod_Ico f ((start_le u i).trans (pos_le_stop u i))
  rw [prod_range_succ, h _ le_rfl, prod_range_mul_prod_Ico _ ((start_le u u.count).trans
    (pos_le_stop u u.count)), stop, ite_eq_right (lt_irrefl _), u.last]

def raw (m : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∏ j ∈ Ico (start u i) (stop u i), m j / 2

theorem raw_nonneg {m : ℕ → ℝ} (h : ∀ j < n, 0 ≤ m j)
    (i : ℕ) (hi : i ≤ u.count) : 0 ≤ raw u m i :=
  prod_nonneg fun j hj => div_nonneg (h j ((mem_Ico.mp hj).2.trans_le (stop_le u hi)))
    (by norm_num)

theorem raw_le {m : ℕ → ℝ} (h : ∀ j < n, 0 ≤ m j ∧ m j ≤ 1)
    (i : ℕ) (hi : i ≤ u.count) {T : ℝ} (hT : 0 ≤ T)
    (hcost : 1 ≤ T ∨ ∃ j ∈ Ico (start u i) (stop u i), m j ≤ T) :
    raw u m i ≤ T / 2 ^ u.len i := by
  let s := Ico (start u i) (stop u i)
  have hw : ∀ j ∈ s, 0 ≤ m j ∧ m j ≤ 1 :=
    fun j hj => h j ((mem_Ico.mp hj).2.trans_le (stop_le u hi))
  have ha : (∏ j ∈ s, m j) ≤ T := by
    rcases hcost with hcost|⟨j,hj,hjT⟩
    · exact (prod_le_one₀ (fun k hk => (hw k hk).1) (fun k hk => (hw k hk).2)).trans hcost
    rw [← mul_prod_erase s m hj]
    refine le_trans (mul_le_of_le_one_right (hw j hj).1 ?_) hjT
    exact prod_le_one₀ (fun k hk => (hw k (mem_erase.mp hk).2).1)
      (fun k hk => (hw k (mem_erase.mp hk).2).2)
  have hc : u.len i ≤ s.card := by
    rw [show s = Ico (start u i) (stop u i) by rfl, Nat.card_Ico]
    have := pos_le_stop u i
    have := start_add u i
    omega
  unfold raw
  rw [prod_div_distrib, prod_const]
  refine (div_le_div_of_nonneg_right ha (by positivity)).trans ?_
  exact div_le_div_of_nonneg_left hT (by positivity) (pow_le_pow_right₀ (by norm_num) hc)

theorem raw_condition (v : RunLayout (2*n)) (m : ℕ → ℝ) :
    ((2*n).choose n : ℝ)⁻¹ * (∏ j ∈ range (2*n), m j) =
      (atom (2*n) n)⁻¹ * ∏ i ∈ range (v.count+1), raw v m i := by
  rw [show (∏ i ∈ range (v.count+1), raw v m i) =
      ∏ j ∈ range (2*n), m j / 2 from prod_blocks v (fun j => m j / 2)]
  rw [prod_div_distrib, prod_const, card_range, atom, inv_div]
  have hn : 0 < ((2*n).choose n : ℝ) := by exact_mod_cast Nat.centralBinom_pos n
  field_simp

def bits (t : Finset ℕ) (a b : ℕ) := (Ico a b).filter (· ∈ t)

def ones (t : Finset ℕ) (a b : ℕ) := (bits t a b).card

theorem ones_eq (t : Finset ℕ) (a b : ℕ) :
    ones t a b = ∑ j ∈ Ico a b, if j ∈ t then 1 else 0 := by
  rw [← sum_filter]
  simp [ones, bits]

theorem ones_add (t : Finset ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ones t a b + ones t b c = ones t a c := by
  simp only [ones_eq]
  exact sum_Ico_consecutive _ hab hbc

theorem ones_le (t : Finset ℕ) (a b : ℕ) : ones t a b ≤ b-a :=
  (card_le_card (filter_subset _ _)).trans_eq (Nat.card_Ico _ _)

theorem ones_half {t : Finset ℕ} (ht : t ∈ (range n).powersetCard (n/2)) :
    ones t 0 n = n/2 := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  have he : bits t 0 n = t := by
    ext i
    rw [bits, Nat.Ico_zero_eq_range, mem_filter]
    exact ⟨And.right, fun hi => ⟨hs hi, hi⟩⟩
  rw [ones, he, hc]

theorem ones_total {t : Finset ℕ} (ht : t ∈ (range n).powersetCard (n/2))
    {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    ones t 0 a + ones t a b + ones t b n = n/2 := by
  rw [ones_add t (Nat.zero_le _) hab, ones_add t (Nat.zero_le _) hbn, ones_half ht]

theorem branch_count {Ω Υ : Type*} [Fintype Υ] (W : Finset Ω)
    (t : Ω → Finset ℕ) (tag : Ω → Υ) (a l e : ℕ)
    (count : ∀ x ∈ W, ones (t x) a (a+l) = e)
    (sep : ∀ x ∈ W, ∀ y ∈ W, bits (t x) a (a+l) = bits (t y) a (a+l) →
       tag x = tag y → x = y) :
    W.card ≤ Fintype.card Υ * l.choose e := by
  classical
  let code := fun x => (tag x, bits (t x) a (a+l))
  have hinj : Set.InjOn code ↑W := fun x hx y hy h =>
    sep x hx y hy (congrArg Prod.snd h) (congrArg Prod.fst h)
  have hs : W.image code ⊆ univ ×ˢ (Ico a (a+l)).powersetCard e := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_univ _, mem_powersetCard.mpr ⟨filter_subset _ _, count x hx⟩⟩
  have hc := card_le_card hs
  rw [card_image_of_injOn hinj, card_product, card_univ, card_powersetCard,
    Nat.card_Ico, Nat.add_sub_cancel_left] at hc
  exact hc

end
end Erdos1110.Runs

end RunBasic

section RunArithmetic

namespace Erdos1110.Inverse

open Finset
noncomputable section

structure Trace (P T Q : ℝ) (R D : ℕ) where
  z : ℕ → ℝ
  a : ℕ → ℤ
  E : ℕ → ℕ
  zero : E 0 = 0
  mono : Monotone E
  bound : ∀ i ≤ R, E i ≤ i
  state_bound : ∀ i ≤ R, |z i| ≤ (D : ℝ)+1
  step : ∀ i < R, P * T^(E (i+1) - E i) * z i - Q * z (i+1) = a i

open Runs
variable {p q : ℕ}

def height (h t : ℕ) (x : ℕ × ℕ) := h*x.1 + t*x.2

def value (p q h t : ℕ) (z : ℝ) (x : ℕ × ℕ) : ℝ :=
  (p : ℝ)^height h t x / (q : ℝ)^x.1 * ((q : ℝ) * z)

theorem ratio (hq : 0 < q) {a b i k : ℕ} (ha : b ≤ a) (hi : k ≤ i) (v : ℝ) :
    (p : ℝ)^a / (q : ℝ)^i * v =
      ((p : ℝ)^(a-b) / (q : ℝ)^(i-k)) * ((p : ℝ)^b / (q : ℝ)^k * v) := by
  have h₁ : (p : ℝ)^a = (p : ℝ)^b * (p : ℝ)^(a-b) := by
    rw [← pow_add, Nat.add_sub_of_le ha]
  have h₂ : (q : ℝ)^i = (q : ℝ)^k * (q : ℝ)^(i-k) := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  rw [h₁,h₂]
  field_simp

theorem ratio_rev (hq : 0 < q) {a b i k : ℕ} (ha : a ≤ b) (hi : k ≤ i) (v : ℝ) :
    (p : ℝ)^b / (q : ℝ)^k * v =
      ((p : ℝ)^(b-a) * (q : ℝ)^(i-k)) * ((p : ℝ)^a / (q : ℝ)^i * v) := by
  have h₁ : (p : ℝ)^b = (p : ℝ)^a * (p : ℝ)^(b-a) := by
    rw [← pow_add, Nat.add_sub_of_le ha]
  have h₂ : (q : ℝ)^i = (q : ℝ)^k * (q : ℝ)^(i-k) := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  rw [h₁,h₂]
  field_simp

end
end Erdos1110.Inverse

namespace Erdos1110.Inverse

open Finset Runs
noncomputable section

variable {p h t m B U D R s L : ℕ} {τ : ℝ} {T : Finset ℕ}
variable {w : GridWing} {x : ZMod m × ZMod B}

def HasBits (w : GridWing) (p h t : ℕ) (T : Finset ℕ) : Prop :=
  ∀ i < w.n, w.P i = p^(h + if i ∈ T then t else 0)

theorem ones_step (T : Finset ℕ) (s i : ℕ) :
    ones T s (s+(i+1)) = ones T s (s+i) + if s+i ∈ T then 1 else 0 := by
  rw [← Nat.add_assoc s i, ← ones_add T (Nat.le_add_right s i) (Nat.le_succ _)]
  simp only [ones_eq, Nat.Ico_succ_singleton, sum_singleton]

theorem HasBits.succ {i : ℕ} (hh : HasBits w p h t T) (hi : s+i < w.n) (z : ℝ) :
    value p w.Q h t z (i+1,ones T s (s+(i+1))) =
      (w.P (s+i) : ℝ) * value p w.Q h t z (i,ones T s (s+i)) / w.Q := by
  have hv : height h t (i+1,ones T s (s+(i+1))) =
      height h t (i,ones T s (s+i)) + (h + if s+i ∈ T then t else 0) := by
    unfold height
    rw [ones_step]
    by_cases he : s+i ∈ T <;> simp [he, mul_add] <;> omega
  have hq := w.posQ
  unfold value
  rw [hv, pow_add, hh _ hi, Nat.cast_pow]
  simp only [pow_succ]
  field_simp

namespace GridPath

variable (g : GridPath w m B x)

def suffix (hh : HasBits w p h t T)
    (hs : s+R ≤ w.n) : Trace ((p : ℝ)^h) ((p : ℝ)^t) w.Q R D where
  z := fun i => g.z (s+i)
  a := fun i => g.corr (s+i)
  E := fun i => ones T s (s+i)
  zero := by simp [ones_eq]
  mono := by
    intro i j hij
    have ht := ones_add T (Nat.le_add_right s i) (Nat.add_le_add_left hij s)
    exact Nat.le.intro ht
  bound := by
    intro i _
    exact (ones_le T _ _).trans (by omega)
  state_bound i hi := (g.small _ (by omega)).le.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  step := by
    intro i hi
    have hst := g.step (s+i) (by omega)
    rw [hh _ (by omega), Nat.cast_pow, pow_add] at hst
    rw [ones_step, Nat.add_sub_cancel_left, ← pow_mul, ← Nat.add_assoc]
    by_cases he : s+i ∈ T <;> simpa [he] using hst

variable [NeZero m]

theorem corr_zero (hP : ∀ i < w.n, w.P i ≤ U)
    (hτ : ((U : ℝ) + w.Q) * τ < 1) {i : ℕ} (hi : i < w.n)
    (h₁ : |g.z i| ≤ τ) (h₂ : |g.z (i+1)| ≤ τ) : g.corr i = 0 := by
  have he := GridWing.zero_of_good (NeZero.pos m) hi (g.phase _ hi.le)
    (g.phase _ hi) h₁ h₂ (hP i hi) hτ
  have h := g.step i hi
  rw [he, sub_self] at h
  exact_mod_cast h.symm

theorem value_eq (hh : HasBits w p h t T) (hP : ∀ i < w.n, w.P i ≤ U)
    (hτ : ((U : ℝ) + w.Q) * τ < 1) (hL : 0 < L) (hs : s+L ≤ w.n)
    (hg : ∀ i, s ≤ i → i < s+L → |g.z i| ≤ τ) :
    value p w.Q h t (g.z s) (L,ones T s (s+L)) =
      (w.Q : ℝ) * g.z (s+L) + g.corr (s+L-1) := by
  have hq : (w.Q : ℝ) ≠ 0 := by exact_mod_cast w.posQ.ne'
  have he (i : ℕ) (hi : i < L) : value p w.Q h t (g.z s) (i,ones T s (s+i)) =
      (w.Q : ℝ) * g.z (s+i) := by
    induction i with
    | zero => simp [value, height, ones_eq]
    | succ i ih =>
      have h₀ := g.corr_zero hP hτ (i := s+i) (by omega)
        (hg _ (by omega) (by omega)) (hg _ (by omega) (by omega))
      have hstep := g.step (s+i) (by omega)
      rw [h₀, Int.cast_zero] at hstep
      rw [hh.succ (s := s) (i := i) (by omega), ih (by omega), ← Nat.add_assoc, mul_left_comm,
        mul_div_cancel_left₀ _ hq]
      exact sub_eq_zero.mp hstep
  cases L with
  | zero => omega
  | succ i =>
    rw [hh.succ (s := s) (i := i) (by omega), he i (Nat.lt_succ_self _), ← Nat.add_assoc,
      Nat.add_sub_cancel, mul_left_comm, mul_div_cancel_left₀ _ hq]
    linarith only [g.step (s+i) (by omega)]

end GridPath
end
end Erdos1110.Inverse

namespace Erdos1110.Inverse

open Runs
noncomputable section

variable {p q h t D a r R s j k : ℕ} {x y : ℝ}

def QuietValue (p q h t D a r : ℕ) (x : ℝ) : Prop :=
  ∃ tr : Trace ((p : ℝ)^h) ((p : ℝ)^t) q (2^(r+a)) D, ∃ b : ℤ,
    |b| ≤ D ∧ x = (q : ℝ) * tr.z 0 + b ∧
    ∀ i, 2^(r-a) ≤ i → i+1 < 2^(r+a) → tr.a i = 0

def bound (q D : ℕ) : ℕ := q*(D+1)+D

namespace Trace

variable (u : Trace ((p : ℝ)^h) ((p : ℝ)^t) q R D)

theorem clear_prefix (i : ℕ) (hi : i ≤ R) :
    ∃ b : ℤ, (p : ℝ)^(h*i+t*u.E i) * u.z 0 = (q : ℝ)^i * u.z i + b := by
  induction i with
  | zero => exact ⟨0,by simp [u.zero]⟩
  | succ i ih =>
    obtain ⟨b,hb⟩ := ih (by omega)
    let d := u.E (i+1)-u.E i
    refine ⟨(p : ℤ)^(h+t*d)*b + (q : ℤ)^i * u.a i, ?_⟩
    have hd : h*(i+1)+t*u.E (i+1) = h+t*d + (h*i+t*u.E i) := by
      have he : u.E (i+1) = u.E i+d := (Nat.add_sub_of_le (u.mono (Nat.le_succ _))).symm
      rw [he]
      ring
    push_cast
    rw [hd, pow_add _ (h+t*d), mul_assoc, hb, ← u.step i hi, pow_succ,
      pow_add _ h, pow_mul _ t]
    unfold d
    ring

theorem silent_bound (hp : 1 < p) (hs : s < R)
    (hz : ∀ i, s ≤ i → i+1 < R → u.a i = 0) :
    |u.z s| ≤ ((D : ℝ)+1) * ((q : ℝ)/(p : ℝ)^h)^(R-1-s) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hpos : (0 : ℝ) < (p : ℝ)^h := pow_pos (zero_lt_one.trans hp') _
  have hh (i : ℕ) (hi : i ≤ R-1) (hsi : s ≤ i) :
      |u.z i| ≤ ((D : ℝ)+1) * ((q : ℝ)/(p : ℝ)^h)^(R-1-i) := by
    induction hi using Nat.decreasingInduction with
    | self => simpa using u.state_bound (R-1) (Nat.sub_le _ _)
    | of_succ i hi ih =>
      have h₁ := u.step i (by omega)
      rw [hz i hsi (by omega), Int.cast_zero] at h₁
      have h₂ := congrArg abs (sub_eq_zero.mp h₁)
      rw [abs_mul _ (u.z i), abs_mul _ (u.z (i+1)), abs_of_nonneg (show (0:ℝ) ≤ (p : ℝ)^h * ((p : ℝ)^t)^
        (u.E (i+1)-u.E i) by positivity), Nat.abs_cast] at h₂
      apply le_of_mul_le_mul_left _ hpos
      calc
        _ ≤ ((p : ℝ)^h * ((p : ℝ)^t)^(u.E (i+1)-u.E i)) * |u.z i| :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hpos.le
            (one_le_pow₀ (one_le_pow₀ hp'.le))) (abs_nonneg _)
        _ = (q : ℝ) * |u.z (i+1)| := h₂
        _ ≤ (q : ℝ) * (((D : ℝ)+1) * ((q : ℝ)/(p : ℝ)^h)^(R-1-(i+1))) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (Nat.cast_nonneg _)
        _ = _ := by
          rw [show R-1-i = R-1-(i+1)+1 by omega, pow_succ]
          field_simp
  exact hh s (by omega) le_rfl

theorem approximate (hp : 1 < p) (hs : s < R)
    (hz : ∀ i, s ≤ i → i+1 < R → u.a i = 0) :
    ∃ b : ℤ, |(p : ℝ)^((h+t)*s) * u.z 0 - b| ≤
      (p : ℝ)^((h+t)*s) * ((D : ℝ)+1) * ((q : ℝ)/(p : ℝ)^h)^(R-1) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨b,hb⟩ := u.clear_prefix s hs.le
  let d := t*(s-u.E s)
  have he : (h+t)*s = d+(h*s+t*u.E s) := by
    have hl : s-u.E s+u.E s = s := Nat.sub_add_cancel (u.bound s hs.le)
    have hm := congrArg (t * ·) hl
    unfold d
    nlinarith only [hm]
  refine ⟨(p:ℤ)^d*b, ?_⟩
  push_cast
  rw [he, pow_add _ d, mul_assoc, hb, mul_add, add_sub_cancel_right, abs_mul,
    abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (p:ℝ)^d),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (q:ℝ)^s)]
  have hm : (p:ℝ)^(h*s) ≤ (p:ℝ)^(h*s+t*u.E s) :=
    pow_le_pow_right₀ hp'.le (Nat.le_add_right _ _)
  calc
    _ ≤ (p:ℝ)^d * ((q:ℝ)^s * (((D:ℝ)+1) * ((q:ℝ)/(p:ℝ)^h)^(R-1-s))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (u.silent_bound hp hs hz) (by positivity)) (by positivity)
    _ = (p:ℝ)^d * (p:ℝ)^(h*s) * ((D:ℝ)+1) * ((q:ℝ)/(p:ℝ)^h)^(R-1) := by
      have hv : ((q:ℝ)/(p:ℝ)^h)^(R-1) =
          ((q:ℝ)/(p:ℝ)^h)^(R-1-s)*((q:ℝ)/(p:ℝ)^h)^s :=
        by rw [← pow_add,Nat.sub_add_cancel (by omega)]
      rw [hv,div_pow _ _ s, ← pow_mul]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity))
      (by positivity)

end Trace

theorem QuietValue.approximate (hp : 1 < p) (ha : 0 < a)
    (hv : QuietValue p q h t D a r x) :
    |x| ≤ (bound q D : ℝ) ∧
    ∃ b : ℤ, |(p : ℝ)^((h+t)*2^(r-a)) * x - b| ≤
      (p : ℝ)^((h+t)*2^(r-a)) * (bound q D : ℝ) * ((q : ℝ)/(p : ℝ)^h)^(2^(r+a)-1) := by
  obtain ⟨u,b,hb,rfl,hz⟩ := hv
  have hs : 2^(r-a) < (2:ℕ)^(r+a) := pow_lt_pow_right₀ (by decide) (by omega)
  obtain ⟨c,hc⟩ := u.approximate hp hs hz
  constructor
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul,Nat.abs_cast,bound]
    push_cast
    exact add_le_add (mul_le_mul_of_nonneg_left (u.state_bound 0 (Nat.zero_le _))
      (Nat.cast_nonneg _)) (by exact_mod_cast hb)
  · let N := (h+t)*2^(r-a)
    refine ⟨q*c+(p:ℤ)^N*b, ?_⟩
    push_cast
    have he : (p:ℝ)^N * ((q:ℝ)*u.z 0+b) - (q*(c:ℝ)+(p:ℝ)^N*b) =
        q*((p:ℝ)^N*u.z 0-c) := by ring
    rw [he, abs_mul, Nat.abs_cast]
    refine (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans ?_
    unfold bound
    push_cast
    rw [show (q:ℝ)*((p:ℝ)^N*((D:ℝ)+1)*((q:ℝ)/(p:ℝ)^h)^(2^(r+a)-1)) =
      (p:ℝ)^N*((q:ℝ)*((D:ℝ)+1))*((q:ℝ)/(p:ℝ)^h)^(2^(r+a)-1) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by positivity)) (by positivity)

namespace Local

variable {B C : ℝ} {Q P : ℕ} {c d : ℤ}

structure Near (B C x : ℝ) (c : ℤ) : Prop where
  low : 1 ≤ B * |x|
  high : |x| ≤ B
  close : B^20 * |C*x-c| ≤ 1

theorem Near.small (hB : 2 ≤ B) (hC : 1 ≤ C) (hCB : C ≤ B)
    (hx : Near B C x c) : 0 < |(c:ℝ)| ∧ |(c:ℝ)| ≤ B^3 := by
  have hb : 1 ≤ B := by linarith
  have hc : 0 ≤ C := by linarith
  have hb' : 0 ≤ B := by linarith
  constructor
  · apply abs_pos.mpr
    intro he
    have h := hx.close
    rw [he,sub_zero,abs_mul,abs_of_nonneg hc] at h
    have h' : B ≤ B^20 * (C*|x|) := by
      calc
        _ ≤ B * (B * |x|) := le_mul_of_one_le_right hb' hx.low
        _ = B^2 * |x| := by rw [sq,mul_assoc]
        _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hb (by decide : 2 ≤ 20))
          (le_mul_of_one_le_left (abs_nonneg _) hC) (abs_nonneg _) (by positivity)
    linarith only [hB,h,h']
  · have hu : |C*x-c| ≤ 1 :=
      (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hb)).trans hx.close
    calc
      _ = |C*x-(C*x-c)| := by rw [sub_sub_cancel]
      _ ≤ |C*x| + |C*x-c| := abs_sub _ _
      _ ≤ B^2 + 1 := by
        rw [abs_mul,abs_of_nonneg hc,sq]
        exact add_le_add (mul_le_mul hCB hx.high (abs_nonneg _) hb') hu
      _ ≤ B^2 + B^2 := add_le_add le_rfl (one_le_pow₀ hb)
      _ = B^2 * 2 := by ring
      _ ≤ B^2 * B := mul_le_mul_of_nonneg_left hB (sq_nonneg _)
      _ = B^3 := (pow_succ _ _).symm

theorem large_ratio (hB : 2 ≤ B) (hQ : B^8 ≤ (Q:ℝ))
    (hP : 1 ≤ P) (hx : Near B C x c) (hy : Near B C y d)
    (he : x = (P:ℝ)*Q*y) : False := by
  have hb : 1 < B := by linarith
  have hb' : 0 ≤ B := by linarith
  have hh := hx.high
  rw [he,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ P*(Q:ℝ))] at hh
  have h := calc
    B^8 ≤ (Q:ℝ) := hQ
    _ ≤ (P:ℝ) * Q := le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hP)
    _ ≤ ((P:ℝ) * Q)*(B*|y|) := le_mul_of_one_le_right (by positivity) hy.low
    _ = B*((P:ℝ)*Q*|y|) := by ring
    _ ≤ B^2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hh hb'
  exact (pow_lt_pow_right₀ hb (by decide : 2 < 8)).not_ge h

theorem exact_relation (hB : 2 ≤ B) (hQ : (Q:ℝ) ≤ B^16)
    (hx : Near B C x c) (hy : Near B C y d)
    (he : (Q:ℝ)*y = (P:ℝ)*x) : (P:ℤ)*c = (Q:ℤ)*d := by
  have hb : 1 ≤ B := by linarith
  have hb' : 0 ≤ B := by linarith
  have hP : (P:ℝ) ≤ B^18 := by
    calc
      _ ≤ (P:ℝ) * (B * |x|) := le_mul_of_one_le_right (Nat.cast_nonneg _) hx.low
      _ = B * |(P:ℝ)*x| := by rw [abs_mul,Nat.abs_cast]; ring
      _ = B * ((Q:ℝ)*|y|) := by rw [← he,abs_mul,Nat.abs_cast]
      _ ≤ B * (B^16 * B) := mul_le_mul_of_nonneg_left
        (mul_le_mul hQ hy.high (abs_nonneg _) (by positivity)) hb'
      _ = _ := by ring
  have h₁ : B^2 * (P:ℝ) ≤ B^20 :=
    (mul_le_mul_of_nonneg_left hP (sq_nonneg B)).trans_eq (by ring)
  have h₂ : B^2 * (Q:ℝ) ≤ B^20 :=
    (mul_le_mul_of_nonneg_left (hQ.trans (pow_le_pow_right₀ hb (by decide : 16 ≤ 18)))
      (sq_nonneg B)).trans_eq (by ring)
  have hd : (P:ℝ)*c - (Q:ℝ)*d = (Q:ℝ)*(C*y-d) - (P:ℝ)*(C*x-c) := by
    linarith only [congrArg (C * ·) he]
  have ht : B^2 * |(P:ℝ)*c - (Q:ℝ)*d| ≤ 2 := by
    rw [hd]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg _)).trans ?_
    rw [mul_add,abs_mul,abs_mul (P:ℝ),Nat.abs_cast,Nat.abs_cast,← mul_assoc,
      ← mul_assoc (B^2) (P:ℝ)]
    exact (add_le_add
      ((mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)).trans hy.close)
      ((mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)).trans hx.close)).trans_eq (by norm_num)
  by_contra hn
  have h' : 1 ≤ |(P:ℝ)*c - (Q:ℝ)*d| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hn)
  nlinarith only [hB, (le_mul_of_one_le_right (sq_nonneg _) h').trans ht]

theorem impossible (hB : 2 ≤ B) (hC : 1 ≤ C) (hCB : C ≤ B)
    (hQ : B^8 ≤ (Q:ℝ)) (hQ' : (Q:ℝ) ≤ B^16) (hc : Nat.Coprime P Q)
    (hx : Near B C x c) (hy : Near B C y d)
    (he : (Q:ℝ)*y = (P:ℝ)*x) : False := by
  have heq := exact_relation hB hQ' hx hy he
  have heq' : P*c.natAbs = Q*d.natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs heq
  have hd : Q ∣ c.natAbs := hc.symm.dvd_of_dvd_mul_left ⟨_,heq'⟩
  obtain ⟨h₁,h₂⟩ := hx.small hB hC hCB
  have hne : c ≠ 0 := by intro h; rw [h,Int.cast_zero,abs_zero] at h₁; exact lt_irrefl _ h₁
  have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd
  have hh' : (Q:ℝ) ≤ |(c:ℝ)| := by
    rw [← Int.cast_natCast Q, ← Int.cast_abs]
    exact Int.cast_le.mpr (by simpa using (Int.ofNat_le.mpr hh))
  exact (pow_lt_pow_right₀ (by linarith : 1 < B) (by decide : 3 < 8)).not_ge
    (hQ.trans (hh'.trans h₂))

end Local

private theorem choose_a (t : ℕ) (hq : 1 < q) (hex : q < p^h) :
    ∃ a : ℕ, 3 ≤ a ∧ p^(h+t) ≤ q^(2^(a-3)) ∧
      ((q : ℝ)/(p : ℝ)^h)^(2^a) ≤ ((q : ℝ)^32)⁻¹ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hd : (q : ℝ) / (p : ℝ)^h < 1 :=
    (div_lt_one (hq'.trans (by exact_mod_cast hex))).mpr (by exact_mod_cast hex)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ((q : ℝ)^32)⁻¹) hd
  let a := 3 + p^(h+t) + n
  refine ⟨a,by unfold a; omega,?_,?_⟩
  · have hu : p^(h+t) ≤ a-3 := by unfold a; omega
    have hv := Nat.lt_two_pow_self (n := a-3)
    have hw := Nat.lt_two_pow_self (n := 2^(a-3))
    exact (hu.trans (hv.le.trans hw.le)).trans (Nat.pow_le_pow_left hq _)
  · exact (pow_le_pow_of_le_one (by positivity) hd.le
      (show n ≤ 2^a from (show n ≤ a by unfold a; omega).trans (Nat.lt_two_pow_self (n := a)).le)).trans hn.le

private theorem tiny_gap (hk : 0 < k) (hr : 12*k + 12 + j/k ≤ r) : 3*j ≤ 2^(r-3) := by
  have hjk : 0 ≤ j/k := Nat.zero_le _
  have hj := (Nat.div_lt_iff_lt_mul hk).mp (show j/k < r+1 by omega)
  rw [mul_comm] at hj
  have hm : 6*(k*(r+1)) ≤ (r-3)*(r-3-1) := by
    calc
      _ ≤ 6*(k*(2*(r-3))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = (r-3)*(12*k) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hh := Nat.choose_lt_two_pow (r-3) 2 (by omega)
  rw [Nat.choose_two_right] at hh
  omega

def radius (q r : ℕ) : ℝ := (q : ℝ)^(2^(r-3))

theorem radius_two (hq : 1 < q) (r : ℕ) : 2 ≤ radius q r := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  refine hq'.trans ?_
  unfold radius
  simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ q)
    (show 1 ≤ (2:ℕ)^(r-3) from one_le_pow₀ (by decide))

private theorem radius_gap (hq : 1 < q) (hr : 3 ≤ r)
    {l : ℕ} (hl : 2^r ≤ l) (hu : l < 2^(r+1)) :
    radius q r ^ 8 ≤ ((q^l : ℕ):ℝ) ∧ ((q^l : ℕ):ℝ) ≤ radius q r ^ 16 := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq.le
  unfold radius
  rw [Nat.cast_pow, ← pow_mul, ← pow_mul]
  have he : (2:ℕ)^(r-3)*8 = 2^r := by
    rw [show (8:ℕ) = 2^3 by decide, ← pow_add,Nat.sub_add_cancel hr]
  have he' : (2:ℕ)^(r-3)*16 = 2^(r+1) := by
    rw [show (16:ℕ) = 8*2 by decide, ← mul_assoc, he,pow_succ]
  rw [he,he']
  exact ⟨pow_le_pow_right₀ hq' hl,pow_le_pow_right₀ hq' hu.le⟩

def common (p h t a r : ℕ) : ℝ := (p : ℝ)^((h+t)*2^(r-a))

private theorem common_le (ha : 3 ≤ a) (hr : a ≤ r) (hc : p^(h+t) ≤ q^(2^(a-3))) :
    common p h t a r ≤ radius q r := by
  have he : (2:ℕ)^(a-3) * 2^(r-a) = 2^(r-3) := by
    rw [← pow_add, show a-3 + (r-a) = r-3 by omega]
  unfold common radius
  rw [pow_mul,← he,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hc) _

private theorem decay_le (hq : 1 < q) (hex : q < p^h)
    (he : ((q : ℝ)/(p : ℝ)^h)^(2^a) ≤ ((q : ℝ)^32)⁻¹)
    (hr : 3 ≤ r) :
    ((q:ℝ)/(p:ℝ)^h)^(2^(r+a)-1) ≤ (radius q r ^ 32)⁻¹ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hd : (q : ℝ) / (p : ℝ)^h < 1 :=
    (div_lt_one (hq'.trans (by exact_mod_cast hex))).mpr (by exact_mod_cast hex)
  have hl : (2:ℕ)^a * 2^(r-3) ≤ 2^(r+a)-1 := by
    rw [← pow_add]
    exact Nat.le_sub_one_of_lt (pow_lt_pow_right₀ (by decide) (by omega))
  refine (pow_le_pow_of_le_one (by positivity) hd.le hl).trans ?_
  rw [pow_mul]
  refine (pow_le_pow_left₀ (by positivity) he _).trans_eq ?_
  rw [inv_pow, radius, ← pow_mul, ← pow_mul, mul_comm 32]

private theorem near (hp : 1 < p) (hq : 1 < q)
    (ha : 3 ≤ a) (_hr : a ≤ r) (hc : common p h t a r ≤ radius q r)
    (he : ((q:ℝ)/(p:ℝ)^h)^(2^(r+a)-1) ≤ (radius q r ^ 32)⁻¹)
    (hb : bound q D ≤ r-3) (hj : 3*j ≤ 2^(r-3))
    (hx : Real.exp (-3 * scale j) ≤ |x|) (hv : QuietValue p q h t D a r x) :
    ∃ c : ℤ, Local.Near (radius q r) (common p h t a r) x c := by
  obtain ⟨hu,c,he'⟩ := hv.approximate hp (by omega)
  have hB := radius_two hq r
  have hB' : 1 ≤ radius q r := by linarith
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.le
  have ha' : 0 ≤ common p h t a r := by unfold common; positivity
  have hd : (bound q D : ℝ) ≤ radius q r := by
    have hi := Nat.lt_two_pow_self (n := r-3)
    have hs := Nat.lt_two_pow_self (n := 2^(r-3))
    unfold radius
    exact_mod_cast (hb.trans (hi.le.trans hs.le)).trans (Nat.pow_le_pow_left hq _)
  refine ⟨c,?_,hu.trans hd,?_⟩
  · have h₃ : Real.exp (3*scale j) ≤ radius q r := by
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.exp_nat_mul, exp_scale, ← pow_mul,
        mul_comm j 3, radius]
      exact_mod_cast ((Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) hj).trans
        (Nat.pow_le_pow_left hq _))
    rw [neg_mul,Real.exp_neg] at hx
    exact le_trans (le_of_eq (mul_inv_cancel₀ (Real.exp_pos _).ne').symm)
      (mul_le_mul h₃ hx (by positivity) (by linarith))
  · let B := radius q r
    have hpos : 0 < B := by unfold B; linarith
    calc
      _ ≤ B^20 * (common p h t a r * (bound q D : ℝ) * ((q:ℝ)/(p:ℝ)^h)^(2^(r+a)-1)) :=
        mul_le_mul_of_nonneg_left he' (by positivity)
      _ ≤ B^20 * (B * B * (B^32)⁻¹) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (mul_le_mul hc hd (Nat.cast_nonneg _) hpos.le) he
          (by positivity) (by positivity)
      _ = B^22 / B^32 := by rw [div_eq_mul_inv]; ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr
        (pow_le_pow_right₀ hB' (by decide : 22 ≤ 32))

theorem quiet_exclusion (D : ℕ) (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (hex : q < p^h) :
    ∃ a : ℕ, ∀ k : ℕ, 0 < k → ∃ n₀ : ℕ, ∀ j r : ℕ, n₀ + j/k ≤ r →
      ∀ L M e f : ℕ, L < M → 2^r ≤ M-L → M-L < 2^(r+1) →
      ∀ z : ℝ,
        let x := value p q h t z (L,e)
        let y := value p q h t z (M,f)
        Real.exp (-3 * scale j) ≤ |x| → Real.exp (-3 * scale j) ≤ |y| →
        QuietValue p q h t D a r x → QuietValue p q h t D a r y → False := by
  obtain ⟨a,ha,h₁,h₂⟩ := choose_a t hq hex
  refine ⟨a,?_⟩
  intro k hk
  refine ⟨a+bound q D+3+(12*k+12),?_⟩
  intro j r hr L M e f hLM hl hu z x y hx hy hq₁ hq₂
  have hjk : 0 ≤ j/k := Nat.zero_le _
  have h₃ := common_le ha (r := r) (by omega) h₁
  have h₄ := decay_le hq hex h₂ (r := r) (by omega)
  have h₅ := tiny_gap hk (j := j) (r := r) (by omega)
  obtain ⟨c,hc₁⟩ := near hp hq ha (by omega) h₃ h₄ (by omega) h₅ hx hq₁
  obtain ⟨d,hc₂⟩ := near hp hq ha (by omega) h₃ h₄ (by omega) h₅ hy hq₂
  have hB := radius_two hq r
  have hC : 1 ≤ common p h t a r :=
    one_le_pow₀ (show (1:ℝ) ≤ p by exact_mod_cast hp.le)
  obtain ⟨hgap,hgap'⟩ := radius_gap hq (by omega) hl hu
  have hq' : 0 < q := by omega
  rcases le_total (height h t (L,e)) (height h t (M,f)) with hs | hs
  · let i := height h t (M,f)-height h t (L,e)
    have he : y = ((p:ℝ)^i/(q:ℝ)^(M-L))*x := ratio hq' hs hLM.le _
    have he' : ((q^(M-L) : ℕ):ℝ)*y = ((p^i:ℕ):ℝ)*x := by
      rw [he, Nat.cast_pow, Nat.cast_pow]
      field_simp
    exact Local.impossible hB hC h₃ hgap hgap' (hc.pow i (M-L)) hc₁ hc₂ he'
  · let i := height h t (L,e)-height h t (M,f)
    have he : x = ((p:ℝ)^i*(q:ℝ)^(M-L))*y := ratio_rev hq' hs hLM.le _
    exact Local.large_ratio hB hgap (P := p^i) (one_le_pow₀ hp.le) hc₁ hc₂
      (by rw [Nat.cast_pow,Nat.cast_pow]; exact he)

end
end Erdos1110.Inverse

end RunArithmetic

section RunWeights

namespace Erdos1110.Runs
open Finset Inverse LongWait.Direct
noncomputable section
open scoped Classical

variable {n i j b : ℕ} (u : RunLayout n)

def level (i : ℕ) := LongWait.scale u.pos n i

theorem run_path (u : RunLayout n) : LongWait.Path u.pos u.count n where
  lt _ _ h _ := u.pos_strictMono h
  bound _ h := (u.pos_strictMono h).trans_eq u.last

theorem run_gap (u : RunLayout n) (i : ℕ) : LongWait.gap u.pos i = 1 + u.len i := by
  cases i with
  | zero => simp [LongWait.gap, RunLayout.pos, add_comm]
  | succ i =>
    rw [LongWait.gap_succ]
    unfold RunLayout.pos
    rw [sum_range_succ _ (i+1)]
    omega

theorem level_logs (i : ℕ) :
    scale (level u i) ≤ Real.log (1 + (u.len i : ℝ)) ∧
    scale (level u i) ≤ Real.log (1 + ((n-u.len i : ℕ) : ℝ)) := by
  have h : 2^level u i ≤ 1 + min (u.len i) (n-u.len i) := by
    by_cases hz : LongWait.near u.pos n i = 0
    · simp [level, LongWait.scale, hz]
    have hp : 2^level u i ≤ LongWait.near u.pos n i := Nat.pow_log_le_self _ hz
    rw [LongWait.near, run_gap] at hp
    have := start_add u i
    omega
  rw [scale, ← Real.log_pow]
  constructor
  · exact Real.log_le_log (by positivity) (by exact_mod_cast
      (show 2^level u i ≤ 1 + u.len i by omega))
  · exact Real.log_le_log (by positivity) (by exact_mod_cast
      (show 2^level u i ≤ 1 + (n-u.len i) by omega))

theorem log_lengths : (∑ i ∈ range (u.count + 1), Real.log (1 + (u.len i : ℝ))) =
    u.gaps + Real.log (1 + (u.len u.omitIdx : ℝ)) := by
  have hi : u.omitIdx ∈ range (u.count + 1) := mem_range.mpr (Nat.lt_succ_of_le u.omit_le)
  unfold RunLayout.gaps
  rw [← sum_erase_add _ _ hi, ← sum_erase_add _ (fun i => Real.log (1 + (u.short i : ℝ))) hi]
  have hzero : Real.log (1 + (u.short u.omitIdx : ℝ)) = 0 := by simp [RunLayout.short]
  rw [hzero, add_zero]
  exact congrArg (· + Real.log (1 + (u.len u.omitIdx : ℝ)))
    (sum_congr rfl fun i hi => by rw [RunLayout.short, ite_eq_right (mem_erase.mp hi).1])

theorem log_length_bound (longest : ∀ i ≤ u.count, u.len i ≤ u.len u.omitIdx) :
    Real.log (1 + (n : ℝ)) ≤
      Real.log (1 + (u.count : ℝ)) + Real.log (1 + (u.len u.omitIdx : ℝ)) := by
  have hs : (∑ i ∈ range (u.count+1), u.len i) ≤ (u.count + 1) * u.len u.omitIdx := by
    calc
      _ ≤ ∑ _i ∈ range (u.count+1), u.len u.omitIdx :=
        sum_le_sum fun i hi => longest i (Nat.le_of_lt_succ (mem_range.mp hi))
      _ = _ := by rw [sum_const, card_range, smul_eq_mul]
  have ht := u.total
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  have he : 1 + n ≤ (1 + u.count) * (1 + u.len u.omitIdx) := by
    rw [mul_add, mul_one, Nat.add_comm 1 u.count]
    omega
  exact_mod_cast he

theorem log_scale_bound :
    (∑ i ∈ range (u.count + 1), scale (level u i)) ≤
      2 * u.gaps + Real.log (1 + (u.count : ℝ)) := by
  have hi : u.omitIdx ∈ range (u.count + 1) := mem_range.mpr (Nat.lt_succ_of_le u.omit_le)
  have he : (∑ i ∈ (range (u.count+1)).erase u.omitIdx, scale (level u i)) ≤
      u.gaps := by
    refine (sum_le_sum fun i _ => (level_logs u i).1).trans ?_
    have hh := log_lengths u
    rw [← sum_erase_add _ _ hi] at hh
    exact (add_right_cancel hh).le
  have ha : ∀ i ∈ range (u.count+1), (1 + (u.short i : ℝ)) ≤ Real.exp u.gaps := by
    intro i h
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    exact single_le_sum (f := fun i => Real.log (1 + (u.short i : ℝ)))
      (fun j _ => Real.log_nonneg (by simp)) h
  have hb : (1 + ((n-u.len u.omitIdx : ℕ) : ℝ)) ≤
      (1 + (u.count : ℝ)) * Real.exp u.gaps := by
    have ht : n - u.len u.omitIdx = u.count + ∑ i ∈ range (u.count+1), u.short i := by
      have := u.total_short
      omega
    have hx := sum_le_sum ha
    rw [sum_add_distrib, sum_const, sum_const, card_range, nsmul_eq_mul,
      nsmul_eq_mul] at hx
    rw [ht]
    push_cast at hx ⊢
    linarith
  have hc : scale (level u u.omitIdx) ≤
      Real.log (1 + (u.count : ℝ)) + u.gaps := by
    refine (level_logs u u.omitIdx).2.trans ((Real.log_le_log (by positivity) hb).trans_eq ?_)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
  rw [← sum_erase_add _ _ hi]
  linarith

structure Rates where
  a : ℕ
  k : ℕ
  R : ℕ
  low : ℕ
  n₀ : ℕ
  g : ℝ
  δ : ℝ
  hk : 8 ≤ k
  hR : 0 < R
  hr : R ≤ n₀
  hlow : 4*k*low ≤ n₀
  hg : 0 ≤ g
  hd : 0 < δ
  hd1 : δ ≤ 1
  digits : 4 * Real.exp (-g) ≤ δ
  ready : ∀ m ≥ n₀, LongWait.Ready k m
  small : rate g δ k * 1 + g * (R:ℝ)⁻¹ * ((2*(a:ℝ)+2)*(8*k*1+2)) ≤ Real.log 2 / 20

theorem choose_rates (a : ℕ) {P : ℕ → ℕ → Prop}
    (available : ∀ k : ℕ, 0 < k → ∃ d, P k d) :
    ∃ F : Rates, F.a = a ∧ P (4*F.k) F.low := by
  have he : 0 < Real.log 2 / 20 := by positivity
  obtain ⟨b,k,R,g,hb,hk,hR,hg,hd,hcost⟩ := parameters he 1 a
  obtain ⟨m, hm⟩ := LongWait.suitable_eventually hk
  obtain ⟨l,hl⟩ := available (4*k) (by omega)
  let n₀ := max m (max R (4*k*l))
  have ready (v : ℕ) (hv : n₀ ≤ v) : LongWait.Ready k v :=
    hm v ((le_max_left ..).trans hv)
  exact ⟨⟨a,k,R,l,n₀,g,(b:ℝ)⁻¹,hk,hR,by unfold n₀; omega,
    by unfold n₀; omega,hg,by positivity,inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ b by omega)),hd,ready,hcost⟩,rfl,hl⟩

namespace Rates
variable (F : Rates)

def fee (u : RunLayout n) (i : ℕ) :=
  if i < u.count then charge u.pos n u.count F.k F.R F.a F.n₀ 0 F.g F.δ i else 0

def loss := 2 + overhead 0 F.g F.δ F.n₀ F.a F.R

theorem fee_nonneg (i : ℕ) : 0 ≤ F.fee u i := by
  have hg := F.hg
  have hd := F.hd
  unfold fee LongWait.Direct.charge overhead rate
  split <;> positivity

theorem payment (longest : ∀ i ≤ u.count, u.len i ≤ u.len u.omitIdx) :
    gain n * Real.exp (2/5 * u.gaps - F.loss * u.count) ≤
      ∏ i ∈ range (u.count+1), gain (u.len i) * Real.exp (-F.fee u i) := by
  let N := u.count + ∑ i ∈ range u.count, level u i
  have hN : (N:ℝ) = u.count + ∑ i ∈ range u.count, (level u i : ℝ) := by
    simp [N]
  have hs : (∑ i ∈ range u.count, (LongWait.scale u.pos n i : ℝ)) ≤ 1 * N := by
    rw [one_mul, hN]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hc := charge_sum (run_path u) F.hk F.hR F.hg F.hd.le F.hr F.ready F.small
    (Nat.le_add_right _ _) hs 0 (range u.count) Subset.rfl
  have hf : (∑ i ∈ range (u.count+1), F.fee u i) ≤
      Real.log 2 / 20 * N + overhead 0 F.g F.δ F.n₀ F.a F.R * u.count := by
    rw [sum_range_succ, show F.fee u u.count = 0 by simp [fee], add_zero]
    rw [card_range] at hc
    refine le_trans (le_of_eq ?_) hc
    exact sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
  have hv : Real.log 2 * N ≤ 2*u.gaps + 2*(u.count:ℝ) := by
    have hh := log_scale_bound u
    rw [sum_range_succ] at hh
    have ha : Real.log (1+(u.count:ℝ)) ≤ u.count := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1+(u.count:ℝ) by positivity)]
    have hb := mul_le_mul_of_nonneg_right
      (show Real.log 2 ≤ 1 by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
      (Nat.cast_nonneg u.count : (0:ℝ) ≤ u.count)
    rw [hN, mul_comm, add_mul, sum_mul]
    rw [mul_comm] at hb
    have h0 := scale_nonneg (level u u.count)
    unfold scale at hh h0
    linarith only [hh,hb,ha,h0]
  have hlen := log_length_bound u longest
  have hb : Real.log (1+(u.count:ℝ)) ≤ u.count := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+(u.count:ℝ) by positivity)]
  unfold gain loss
  simp_rw [← Real.exp_add]
  rw [← Real.exp_sum, Real.exp_le_exp, sum_add_distrib, sum_neg_distrib]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, log_lengths]
  linarith only [hf, hv, hlen, hb, Nat.cast_nonneg (α := ℝ) u.count]

def Quiet (u : RunLayout n) (i a r : ℕ) : Prop :=
  u.pos i + 2^(r+a) ≤ n ∧ ¬ Hit u.pos u.count i a r

def Excluded (x y : RunLayout n) (i j : ℕ) : Prop :=
  x.len i < y.len i → ∀ r, 2^r ≤ y.len i - x.len i → y.len i - x.len i < 2^(r+1) →
    F.low + j/(4*F.k) ≤ r → Quiet x i F.a r → Quiet y i F.a r → False

theorem separate {x y : RunLayout n} (hx : i < x.count) (hy : i < y.count)
    (lx : level x i = j) (ly : level y i = j) (hs : start x i = start y i)
    (side : LongWait.Side x.pos n i ↔ LongWait.Side y.pos n i)
    (excl : F.Excluded x y i j) (lt : x.len i < y.len i)
    (eq : ∀ r < j+1,
      digit (marked x.pos x.count i F.k F.R F.a F.n₀ j (n-x.pos i)) (n-x.pos i) r =
      digit (marked y.pos y.count i F.k F.R F.a F.n₀ j (n-y.pos i)) (n-y.pos i) r) :
    False := by
  let D := y.len i - x.len i
  let r := Nat.log 2 D
  have px := (run_path x).bound hx
  have py := (run_path y).bound hy
  have ax := start_add x i
  have ay := start_add y i
  have diff : n-x.pos i-(n-y.pos i) = D := by unfold D; omega
  have spread : D < 2^(j+1) := by
    have h₁ := LongWait.near_lt_pow x.pos n i
    have h₂ := LongWait.near_lt_pow y.pos n i
    unfold level at lx ly
    rw [lx, LongWait.near, run_gap] at h₁
    rw [ly, LongWait.near, run_gap] at h₂
    rw [LongWait.Side, LongWait.Side, run_gap, run_gap] at side
    unfold D
    omega
  have hD : D ≠ 0 := (Nat.sub_pos_of_lt lt).ne'
  have lo : 2^r ≤ D := Nat.pow_log_le_self 2 hD
  have hi : D < 2^(r+1) := Nat.lt_pow_succ_log_self Nat.one_lt_two _
  have hr : r < j+1 := (Nat.log_lt_iff_lt_pow Nat.one_lt_two hD).mpr spread
  obtain ⟨m₁,m₂⟩ := both_unmarked (lo.trans_eq diff.symm) (diff.trans_lt hi) (eq r hr)
  obtain ⟨mid,_,no⟩ := unmarked_quiet (Nat.le_of_lt_succ hr) m₁
  have no' := (unmarked_quiet (Nat.le_of_lt_succ hr) m₂).2.2
  have ready : F.n₀ ≤ j := le_of_not_gt fun h =>
    m₁ (mem_filter.mpr ⟨mem_range.mpr hr, Or.inl h⟩)
  have hlow : F.low ≤ j/(4*F.k) := by
    rw [Nat.le_div_iff_mul_le (by have := F.hk; omega), mul_comm]
    exact F.hlow.trans ready
  have hmin := mid.1
  simp only [LongWait.slice] at hmin
  have hp : 2^(r+F.a) ≤ (2:ℕ)^j :=
    Nat.pow_le_pow_right (by decide) ((Nat.le_add_right _ _).trans mid.2)
  have fit (v : RunLayout n) (h : i < v.count) (l : level v i = j) :
      v.pos i + 2^(r+F.a) ≤ n := by
    have hw := (run_path v).scale_le h
    unfold level at l
    rw [l, LongWait.near] at hw
    have := hp.trans (hw.trans (min_le_right ..))
    have := (run_path v).bound h
    omega
  exact excl lt r lo hi (by omega) ⟨fit x hx lx,no⟩ ⟨fit y hy ly,no'⟩

private theorem mod_inj {s t m : ℕ} (h : s % (m+1) = t % (m+1))
    (h₁ : t ≤ s+m) (h₂ : s ≤ t+m) : s = t := by
  rcases lt_trichotomy s t with lt|he|gt
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) ((Nat.modEq_iff_dvd' lt.le).mp h)
    omega
  · exact he
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) ((Nat.modEq_iff_dvd' gt.le).mp h.symm)
    omega

def cost (U : ℕ) : ℝ := 2*((U:ℝ)+1+6/F.δ)

theorem cost_nonneg (U : ℕ) : 0 ≤ F.cost U := by
  have hd := F.hd
  unfold cost
  positivity

private theorem label_cost (U j : ℕ) :
    (Fintype.card (Bool × Fin (U+3*j+1)) : ℝ) * Real.exp (-F.δ * j) ≤
      F.cost U * Real.exp (-(F.δ/2) * scale j) := by
  let d := F.δ/2 * j
  have hd := F.hd
  have h₁ : 1 ≤ Real.exp d := Real.one_le_exp (by unfold d; positivity)
  have h₂ : (6/F.δ)*d = 3*j := by unfold d; field_simp; ring
  have h₃ : (Fintype.card (Bool × Fin (U+3*j+1)) : ℝ) ≤ F.cost U * Real.exp d := by
    simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,cost]
    push_cast
    linarith only [h₂, mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ U+1 by positivity),
      mul_le_mul_of_nonneg_left (show d ≤ Real.exp d by linarith [Real.add_one_le_exp d])
        (show 0 ≤ 6/F.δ by positivity)]
  refine (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (F.cost_nonneg U)
  apply Real.exp_le_exp.mpr
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  unfold scale d
  linarith only [mul_le_mul_of_nonneg_left hlog (show 0 ≤ F.δ*j by positivity)]

theorem regular_sum {Ω : Type*} (V : Finset Ω) (v : Ω → RunLayout n) (e : Ω → ℕ)
    (U : ℕ) (hi : i < b) (hc : ∀ x ∈ V, (v x).count = b)
    (hj : ∀ x ∈ V, level (v x) i = j)
    (start_eq : ∀ x ∈ V, ∀ y ∈ V, start (v x) i = start (v y) i)
    (inj : ∀ x ∈ V, ∀ y ∈ V, (v x).len i = (v y).len i → e x = e y → x = y)
    (spread : ∀ x ∈ V, ∀ y ∈ V, (v x).len i = (v y).len i → e y ≤ e x + U + 3*j)
    (excl : ∀ x ∈ V, ∀ y ∈ V, F.Excluded (v x) (v y) i j) :
    ∑ x ∈ V, Real.exp (-(F.fee (v x) i)) ≤
      F.cost U * Real.exp (-(F.δ/2) * scale j) := by
  let p := fun x => (v x).pos
  let c := fun x (_ : ℕ) => (decide (LongWait.Side (p x) n i),
    (⟨e x % (U+3*j+1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (U+3*j+1)))
  let code := record p c b i F.k F.R F.a F.n₀ j n
  have lt (x : Ω) (hx : x ∈ V) : i < (v x).count := hi.trans_eq (hc x hx).symm
  have cmp (x : Ω) (hx : x ∈ V) (y : Ω) (hy : y ∈ V) (he : code x = code y)
      (hxy : (v x).len i < (v y).len i) : False := by
    have side := congrArg (fun z => z.1.1) he
    change decide (LongWait.Side (p x) n i) = decide (LongWait.Side (p y) n i) at side
    apply F.separate (lt x hx) (lt y hy) (hj x hx) (hj y hy) (start_eq x hx y hy)
      (decide_eq_decide.mp side) (excl x hx y hy) hxy
    intro r hr
    rw [hc x hx, hc y hy]
    exact congrFun (congrArg Prod.snd he) ⟨r,hr⟩
  have hinj : Set.InjOn code ↑V := by
    intro x hx y hy he
    have hl := le_antisymm (le_of_not_gt (cmp y hy x hx he.symm))
      (le_of_not_gt (cmp x hx y hy he))
    have hm : e x % (U+3*j+1) = e y % (U+3*j+1) := congrArg (fun z => z.1.2.val) he
    exact inj x hx y hy hl (mod_inj hm (by have := spread x hx y hy hl; omega)
      (by have := spread y hy x hx hl.symm; omega))
  have hrec := record_sum F.digits n hinj
  let d := Real.exp (-F.δ*j - F.δ*(j+1:ℕ))
  refine le_trans ?_ (F.label_cost U j)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hrec (show 0 ≤ d from
    (Real.exp_pos _).le)).trans_eq ?_)
  · rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    unfold fee
    rw [ite_eq_left (lt x hx),hc x hx]
    unfold LongWait.Direct.charge overhead rate d
    have hxj := hj x hx
    unfold level at hxj
    rw [hxj, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left
      (marked_rate (p x) b i F.R F.a F.n₀ j (n-p x i) F.hk) F.hg
    unfold p at *
    rw [Nat.cast_succ]
    linarith
  · unfold d
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring

end Rates
end
end Erdos1110.Runs

end RunWeights

section RunSchedule

namespace Erdos1110.Runs
open Finset Inverse Extraction
noncomputable section

structure History (n g : ℕ) where
  layout : RunLayout (2*n)
  root : Fin g
  tall : Finset ℕ
  z : ℕ → ℝ
  corr : ℕ → ℤ
  mask : ℕ → ℝ

namespace History

variable {n g p q h t D : ℕ} {E : ℝ} (x y : History n g)

def mult (p h t i : ℕ) : ℝ :=
  (p : ℝ)^h * ((p : ℝ)^t) ^ (if i ∈ x.tall then (1:ℕ) else 0)

def entry (i : ℕ) := start x.layout i
def finish (i : ℕ) := stop x.layout i
def exitTime (i : ℕ) := x.layout.pos i
def bitset (i : ℕ) := bits x.tall (x.entry i) (x.exitTime i)
def pair (i : ℕ) := (x.layout.len i, (x.bitset i).card)

theorem entry_add (i : ℕ) : x.entry i + x.layout.len i = x.exitTime i :=
  start_add x.layout i

theorem limits {i : ℕ} (hi : i ≤ x.layout.count) :
    x.entry i ≤ x.exitTime i ∧ x.exitTime i ≤ x.finish i ∧ x.finish i ≤ 2*n :=
  ⟨start_le x.layout i, pos_le_stop x.layout i, stop_le x.layout hi⟩

theorem finish_eq (i : ℕ) :
    x.finish i = if i < x.layout.count then x.exitTime i + 1 else x.exitTime i := rfl

def cut (k : ℕ) := (k, bits x.tall 0 k, x.z k)
def symbol (i : ℕ) := (x.cut (x.finish i), x.root)

def tags (D i : ℕ) :=
  (x.root, decide (x.exitTime i ∈ x.tall), letter D (x.corr (x.exitTime i - 1)),
    letter D (x.corr (x.exitTime i)))

structure Motion (p q h t D : ℕ) : Prop where
  half : x.tall ∈ (range (2*n)).powersetCard n
  corr : ∀ i < 2*n, |x.corr i| ≤ D
  step : ∀ i < 2*n, x.mult p h t i * x.z i - (q : ℝ) * x.z (i+1) = x.corr i
  zero : ∀ i ≤ x.layout.count, ∀ k, x.entry i ≤ k → k + 1 < x.exitTime i →
    x.corr k = 0

variable {x y}

theorem cut_info {a b : ℕ} (h : x.cut a = y.cut b) :
    a = b ∧ bits x.tall 0 a = bits y.tall 0 b ∧ x.z a = y.z b := by
  simpa only [cut, Prod.mk.injEq] using h

theorem cut_start (hz : x.z 0 = y.z 0) {i : ℕ}
    (hx : i ≤ x.layout.count) (hy : i ≤ y.layout.count)
    (prior : ∀ k < i, x.symbol k = y.symbol k) :
    x.cut (x.entry i) = y.cut (y.entry i) := by
  cases i with
  | zero => simp [cut, entry, start, bits, hz]
  | succ i =>
    rw [entry, entry, start_next _ hx, start_next _ hy]
    exact congrArg Prod.fst (prior i (Nat.lt_succ_self _))

theorem cut_end (hx : x.Motion p q h t D) (hy : y.Motion p q h t D)
    {b : ℕ} (hu : x.layout.count = b) (hv : y.layout.count = b)
    (he : x.symbol b = y.symbol b) :
    x.tall = y.tall ∧ x.z (2*n) = y.z (2*n) ∧ x.root = y.root := by
  have hc := cut_info (show x.cut (x.finish b) = y.cut (y.finish b) from congrArg Prod.fst he)
  have h1 : x.finish b = 2*n := by rw [finish_eq, ← hu, ite_eq_right (lt_irrefl _), exitTime, x.layout.last]
  have h2 : y.finish b = 2*n := by rw [finish_eq, ← hv, ite_eq_right (lt_irrefl _), exitTime, y.layout.last]
  rw [h1,h2] at hc
  have hbits {z : History n g} (hz : z.Motion p q h t D) :
      bits z.tall 0 (2*n) = z.tall := by
    ext i
    rw [bits, Nat.Ico_zero_eq_range, mem_filter]
    exact ⟨And.right, fun hi => ⟨(mem_powersetCard.mp hz.half).1 hi, hi⟩⟩
  rw [hbits hx, hbits hy] at hc
  exact ⟨hc.2.1, hc.2.2, congrArg Prod.snd he⟩

theorem bit_congr {A B : Finset ℕ} {a b k : ℕ} (he : bits A a b = bits B a b)
    (ha : a ≤ k) (hb : k < b) : k ∈ A ↔ k ∈ B := by
  have h := Finset.ext_iff.mp he k
  simpa only [bits, mem_filter, mem_Ico, ha, hb, and_self, true_and] using h

theorem Motion.same {a b : ℕ} (hx : x.Motion p q h t D) (hy : y.Motion p q h t D)
    (hq : 0 < q) (hab : a ≤ b) (hb : b ≤ 2*n)
    (hz : x.z a = y.z a)
    (hbits : ∀ k, a ≤ k → k < b → (k ∈ x.tall ↔ k ∈ y.tall))
    (hc : ∀ k, a ≤ k → k < b → x.corr k = y.corr k) :
    x.z b = y.z b := by
  induction b, hab using Nat.le_induction with
  | base => exact hz
  | succ b hab ih =>
    have he := ih (Nat.le_of_lt hb) (fun k hk hk' => hbits k hk (Nat.lt_succ_of_lt hk'))
      (fun k hk hk' => hc k hk (Nat.lt_succ_of_lt hk'))
    have hm : x.mult p h t b = y.mult p h t b := by
      simp only [mult, hbits b hab (Nat.lt_succ_self _)]
    have hs := hx.step b hb
    rw [he, hm, hc b hab (Nat.lt_succ_self _)] at hs
    apply mul_left_cancel₀ (show (q : ℝ) ≠ 0 from by positivity)
    linarith only [hs, hy.step b hb]

theorem Motion.symbol
    (hx : x.Motion p q h t D) (hy : y.Motion p q h t D)
    (hq : 0 < q) {i : ℕ} (hi : i ≤ x.layout.count)
    (hb : x.layout.count = y.layout.count)
    (hentry : x.cut (x.entry i) = y.cut (y.entry i))
    (hlen : x.layout.len i = y.layout.len i)
    (hbits : x.bitset i = y.bitset i)
    (htag : x.tags D i = y.tags D i) :
    x.symbol i = y.symbol i := by
  have hyi := hi.trans_eq hb
  obtain ⟨ha, hprefix, hz⟩ := cut_info hentry
  have hp : x.exitTime i = y.exitTime i := by
    rw [← entry_add, ← entry_add, ha, hlen]
  have hs : x.finish i = y.finish i := by rw [x.finish_eq, y.finish_eq, hb, hp]
  simp only [tags, Prod.mk.injEq, decide_eq_decide] at htag
  obtain ⟨hr, hb', hc, hd⟩ := htag
  rw [← ha] at hprefix hz
  unfold bitset at hbits
  rw [← ha, ← hp] at hbits
  rw [← hp] at hb' hc hd
  have hstop : x.finish i ≤ x.exitTime i + 1 := by rw [finish_eq]; split <;> omega
  obtain ⟨h₁, h₂, h₃⟩ := x.limits hi
  have hbit (k : ℕ) (hk : k < x.finish i) : k ∈ x.tall ↔ k ∈ y.tall := by
    by_cases hka : k < x.entry i
    · exact bit_congr hprefix (Nat.zero_le _) hka
    by_cases hkp : k < x.exitTime i
    · exact bit_congr hbits (le_of_not_gt hka) hkp
    rw [show k = x.exitTime i by omega]
    exact hb'
  have hc' (k : ℕ) (ha' : x.entry i ≤ k) (hk : k < x.finish i) : x.corr k = y.corr k := by
    by_cases h0 : k + 1 < x.exitTime i
    · exact (hx.zero i hi k ha' h0).trans (hy.zero i hyi k (ha ▸ ha') (hp ▸ h0)).symm
    apply eq_of_letter (hx.corr _ (hk.trans_le h₃)) (hy.corr _ (hk.trans_le h₃))
    rcases (show k = x.exitTime i - 1 ∨ k = x.exitTime i by omega) with rfl | rfl
    · exact hc
    · exact hd
  have hstate := hx.same hy hq (h₁.trans h₂) h₃ hz (fun k _ hk => hbit k hk) hc'
  have hall : bits x.tall 0 (x.finish i) = bits y.tall 0 (x.finish i) := by
    ext k
    rw [bits, bits, mem_filter, mem_filter]
    by_cases hk : k < x.finish i
    · rw [hbit k hk]
    simp [hk]
  simp only [History.symbol, cut, ← hs, hall, hstate, hr]

variable (x)

def index (i : ℕ) := level x.layout i

def exitValue (p h t i : ℕ) :=
  x.mult p h t (x.exitTime i - 1) * x.z (x.exitTime i - 1)

structure Masks (p h t : ℕ) (E : ℝ) : Prop where
  unit : ∀ k < 2*n, 0 ≤ x.mask k ∧ x.mask k ≤ 1
  jump : ∀ i < x.layout.count, 0 < x.layout.len i →
    x.mask (x.exitTime i - 1) ≤ E * |x.exitValue p h t i|

def Regular (p h t i : ℕ) : Prop :=
  0 < x.index i ∧ Real.exp (-3 * scale (x.index i)) ≤ |x.exitValue p h t i|

def adjusted (F : Rates) (i : ℕ) :=
  raw x.layout x.mask i * (gain (x.layout.len i) * Real.exp (-(F.fee x.layout i)))

open scoped Classical in
def discount (p h t : ℕ) (F : Rates) (A : ℝ) (i : ℕ) : ℝ :=
  if x.Regular p h t i then Real.exp (-(F.fee x.layout i))
  else A * Real.exp (-3 * scale (x.index i))

variable {x} {i : ℕ}

theorem interior (hi : i ≤ x.layout.count) (hj : 0 < x.index i) :
    i < x.layout.count ∧ 0 < x.layout.len i := by
  rcases lt_or_eq_of_le hi with h|he
  · have hs : 2^x.index i ≤ LongWait.near x.layout.pos (2*n) i :=
      (run_path x.layout).scale_le h
    rw [LongWait.near,run_gap] at hs
    have hp : 2 ≤ 2^x.index i := by simpa using (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj)
    omega
  · simp [index,level,LongWait.scale,LongWait.near,he,x.layout.last] at hj

theorem Masks.nonneg (hm : x.Masks p h t E) (F : Rates) (hi : i ≤ x.layout.count) :
    0 ≤ x.adjusted F i :=
  mul_nonneg (raw_nonneg _ (fun k hk => (hm.unit k hk).1) _ hi)
    (mul_nonneg (gain_pos _).le (Real.exp_pos _).le)

theorem Masks.discount_bound (hm : x.Masks p h t E) (F : Rates)
    (hi : i ≤ x.layout.count) {A : ℝ} (hA : 1 ≤ A) (hE : E ≤ A) :
    ((x.layout.len i).choose (x.pair i).2 : ℝ) * x.adjusted F i ≤
      2 * x.discount p h t F A i := by
  classical
  let L := x.layout.len i
  let e := (x.pair i).2
  let d := x.discount p h t F A i
  have hd : 0 ≤ d := by unfold d discount; split <;> positivity
  have hc : raw x.layout x.mask i * Real.exp (-(F.fee x.layout i)) ≤ d / 2^L := by
    unfold d discount
    split
    next =>
      have h := raw_le x.layout hm.unit i hi (show (0:ℝ) ≤ 1 by norm_num) (Or.inl le_rfl)
      exact (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq
        (by rw [div_mul_eq_mul_div,one_mul])
    next hr =>
      apply le_trans (mul_le_of_le_one_right (raw_nonneg _ (fun k hk => (hm.unit k hk).1) _ hi)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (F.fee_nonneg x.layout i))))
      apply raw_le x.layout hm.unit i hi (by positivity)
      rcases (Nat.eq_zero_or_pos (x.index i)) with hz|hj
      · exact Or.inl (by simpa [hz,scale] using hA)
      obtain ⟨ht,hl⟩ := interior hi hj
      have hv := (lt_of_not_ge fun h => hr ⟨hj,h⟩)
      have hh : x.entry i ≤ x.exitTime i - 1 ∧ x.exitTime i - 1 < x.finish i := by
        have := x.entry_add i
        have := (x.limits hi).2.1
        omega
      exact Or.inr ⟨_,mem_Ico.mpr hh,(hm.jump i ht hl).trans
        (mul_le_mul hE hv.le (abs_nonneg _) (zero_le_one.trans hA))⟩
  calc
    _ = ((L.choose e:ℝ) * gain L) *
        (raw x.layout x.mask i * Real.exp (-(F.fee x.layout i))) := by
      unfold adjusted L e
      ring
    _ ≤ ((L.choose e:ℝ) * gain L) * (d / 2^L) :=
      mul_le_mul_of_nonneg_left hc (mul_nonneg (Nat.cast_nonneg _) (gain_pos L).le)
    _ = gain L * atom L e * d := by unfold atom; ring
    _ ≤ 2*d := mul_le_mul_of_nonneg_right (gain_mul_atom_le L e) hd

end History

structure Ensemble (Ω : Type*) (n g p q h t D : ℕ) (E : ℝ) where
  get : Ω → History n g
  motion : ∀ x, (get x).Motion p q h t D
  masks : ∀ x, (get x).Masks p h t E
  longest : ∀ x, ∀ i ≤ (get x).layout.count,
    (get x).layout.len i ≤ (get x).layout.len (get x).layout.omitIdx
  initial : ∀ x y, (get x).z 0 = (get y).z 0
  injective : ∀ x y, (get x).tall = (get y).tall →
    (get x).z (2*n) = (get y).z (2*n) → (get x).root = (get y).root → x = y

namespace Ensemble

variable {Ω : Type*} {n g p q h t D : ℕ} {E A : ℝ}
variable (P : Ensemble Ω n g p q h t D E)

def Scores (f : Ω → PathScore) : Prop :=
  ∀ x, (f x).bad = (P.get x).layout.count ∧ (f x).gaps = (P.get x).layout.gaps ∧
    (f x).weight = ((2*n).choose n : ℝ)⁻¹ * ∏ j ∈ range (2*n), (P.get x).mask j

def Admissible (F : Rates) (U : ℕ) : Prop :=
  ∀ x y i, i ≤ (P.get x).layout.count → i ≤ (P.get y).layout.count →
    (P.get x).cut ((P.get x).entry i) = (P.get y).cut ((P.get y).entry i) →
    (P.get x).index i = (P.get y).index i →
    (P.get x).Regular p h t i → (P.get y).Regular p h t i →
    F.Excluded (P.get x).layout (P.get y).layout i ((P.get x).index i) ∧
    ((P.get x).layout.len i = (P.get y).layout.len i →
      ((P.get y).pair i).2 ≤ ((P.get x).pair i).2 + U + 3*(P.get x).index i)

variable {P} {F : Rates} {U : ℕ}

structure Prefix (P : Ensemble Ω n g p q h t D E) (V : Finset Ω) (i b : ℕ) : Prop where
  count : ∀ x ∈ V, (P.get x).layout.count = b
  bound : i ≤ b
  same : ∀ x ∈ V, ∀ y ∈ V,
    (P.get x).cut ((P.get x).entry i) = (P.get y).cut ((P.get y).entry i)
  sep : ∀ x ∈ V, ∀ y ∈ V, (P.get x).symbol i = (P.get y).symbol i → x = y

variable {V : Finset Ω} {b i : ℕ}

theorem Prefix.le (pre : P.Prefix V i b) {x} (hx : x ∈ V) :
    i ≤ (P.get x).layout.count := pre.bound.trans_eq (pre.count x hx).symm

theorem Prefix.branches (pre : P.Prefix V i b) (hq : 0 < q)
    (z : ℕ × ℕ) :
    ((V.filter (fun x => (P.get x).pair i = z)).card : ℝ) ≤
      Fintype.card (Fin g × Bool × Letter D × Letter D) * (z.1.choose z.2 : ℝ) := by
  let W := V.filter (fun x => (P.get x).pair i = z)
  have hc : W.card ≤ Fintype.card (Fin g × Bool × Letter D × Letter D) * z.1.choose z.2 := by
    rcases V.eq_empty_or_nonempty with hv|⟨r,hr⟩
    · simp [W, hv]
    let a := (P.get r).entry i
    have info {x : Ω} (hx : x ∈ W) :
        x ∈ V ∧ (P.get x).layout.len i = z.1 ∧
        (P.get x).bitset i = bits (P.get x).tall a (a+z.1) ∧
        ((P.get x).bitset i).card = z.2 := by
      obtain ⟨hxV, hxz⟩ := mem_filter.mp hx
      have ha : (P.get x).entry i = a := (History.cut_info (pre.same x hxV r hr)).1
      have hl : (P.get x).layout.len i = z.1 := congrArg Prod.fst hxz
      exact ⟨hxV,hl,by rw [History.bitset, ← History.entry_add, ha, hl],congrArg Prod.snd hxz⟩
    apply branch_count W (fun x => (P.get x).tall) (fun x => (P.get x).tags D i) a
    · intro x hx
      obtain ⟨_,_,he,hz⟩ := info hx
      exact (congrArg card he.symm).trans hz
    · intro x hx y hy he ht
      obtain ⟨hx',hlx,hbx,_⟩ := info hx
      obtain ⟨hy',hly,hby,_⟩ := info hy
      apply pre.sep x hx' y hy'
      exact (P.motion x).symbol (P.motion y) hq (pre.le hx')
        ((pre.count x hx').trans (pre.count y hy').symm) (pre.same x hx' y hy')
        (hlx.trans hly.symm) (hbx.trans (he.trans hby.symm)) ht
  exact_mod_cast hc

open scoped Classical

private theorem representatives {Α : Type*} [DecidableEq Α]
    (V : Finset Ω) (z : Ω → Α) (w : Ω → ℝ) (cap : Α → ℝ)
    (hw : ∀ x ∈ V, 0 ≤ w x) (hcap : ∀ a, ((V.filter fun x => z x = a).card : ℝ) ≤ cap a) :
    ∃ X ⊆ V, Set.InjOn z ↑X ∧ (∑ x ∈ V, w x) ≤ ∑ x ∈ X, cap (z x) * w x := by
  rcases V.eq_empty_or_nonempty with rfl|hv
  · exact ⟨∅,Subset.rfl,by simp,by simp⟩
  let : Nonempty Ω := ⟨hv.choose⟩
  let S := V.image z
  have h (a : Α) (ha : a ∈ S) : ∃ x ∈ V, z x = a ∧ ∀ y ∈ V, z y = a → w y ≤ w x := by
    obtain ⟨r,hr,he⟩ := mem_image.mp ha
    obtain ⟨x,hx,hmax⟩ := exists_max_image (V.filter fun x => z x = a) w
      ⟨r,mem_filter.mpr ⟨hr,he⟩⟩
    exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,
      fun y hy hzy => hmax _ (mem_filter.mpr ⟨hy,hzy⟩)⟩
  choose! f hf hz hm using h
  refine ⟨S.image f,image_subset_iff.mpr hf,?_,?_⟩
  · intro x hx y hy he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [hz a ha,hz b hb] at he
    rw [he]
  have hinj : Set.InjOn f ↑S := fun x hx y hy he =>
    (hz x hx).symm.trans ((congrArg z he).trans (hz y hy))
  rw [sum_image hinj, ← sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem z hx) w]
  refine sum_le_sum fun a ha => ?_
  rw [hz a ha]
  refine (sum_le_sum fun x hx => hm a ha x (mem_filter.mp hx).1 (mem_filter.mp hx).2).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hcap a) (hw _ (hf a ha))

theorem Prefix.pair_card {X : Finset Ω} {j : ℕ} (pre : P.Prefix V i b) (sub : X ⊆ V)
    (hj : ∀ x ∈ V, (P.get x).index i = j)
    (hinj : Set.InjOn (fun x => (P.get x).pair i) ↑X) :
    (X.card:ℝ) ≤ 8 * Real.exp (2 * scale j) := by
  rcases V.eq_empty_or_nonempty with rfl|⟨y,hy⟩
  · rw [subset_empty.mp sub,card_empty,Nat.cast_zero]; positivity
  let s := (P.get y).entry i
  let e := ones (P.get y).tall 0 s
  let m := 2^(j+1)
  let box := range m ×ˢ range m
  let flip := fun z : ℕ × ℕ => (2*n-s-z.1, n-e-z.2)
  have sub' : X.image (fun x => (P.get x).pair i) ⊆ box ∪ box.image flip := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    let u := P.get x
    obtain ⟨ha,hB,_⟩ := History.cut_info (pre.same x (sub hx) y hy)
    have he : ones u.tall 0 (u.entry i) = e := congrArg card hB
    have ht : u.tall ∈ (range (2*n)).powersetCard (2*n/2) := by
      rw [show 2*n/2 = n by omega]
      exact (P.motion x).half
    obtain ⟨h₁,h₂,h₃⟩ := u.limits (pre.le (sub hx))
    have hsum := ones_total ht h₁ (h₂.trans h₃)
    rw [he] at hsum
    have hstart : s + u.layout.len i = u.exitTime i :=
      (congrArg (· + u.layout.len i) ha.symm).trans (u.entry_add i)
    have hh := LongWait.near_lt_pow u.layout.pos (2*n) i
    rw [show LongWait.scale u.layout.pos (2*n) i = j from hj _ (sub hx),
      LongWait.near, run_gap] at hh
    let k := ones u.tall (u.entry i) (u.exitTime i)
    change (u.layout.len i,k) ∈ box ∪ box.image flip
    change e + k + _ = _ at hsum
    change min (1+u.layout.len i) (2*n-u.exitTime i) < m at hh
    have hk : k ≤ u.exitTime i-u.entry i := ones_le ..
    have hl := ones_le u.tall (u.exitTime i) (2*n)
    have := u.entry_add i
    apply mem_union.mpr
    rcases min_lt_iff.mp hh with h|h
    · exact Or.inl (mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩)
    · exact Or.inr (mem_image.mpr ⟨(2*n-u.exitTime i,n-e-k),
        mem_product.mpr ⟨mem_range.mpr h,mem_range.mpr (by omega)⟩,
        Prod.ext (show 2*n-s-(2*n-u.exitTime i) = _ by omega)
          (show n-e-(n-e-k) = _ by omega)⟩)
  have hcard : X.card ≤ m*m + m*m := by
    have := (card_le_card sub').trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_image_le (s := box) (f := flip)) _))
    rw [card_image_of_injOn hinj] at this
    simpa [box] using this
  have ht : (X.card : ℝ) ≤ (m : ℝ) * m + m * m := by exact_mod_cast hcard
  refine ht.trans_eq ?_
  rw [two_mul, Real.exp_add, exp_scale]
  unfold m
  push_cast
  rw [pow_succ]
  ring

theorem Prefix.discounts (pre : P.Prefix V i b) (adm : P.Admissible F U)
    {j : ℕ} (hj : ∀ x ∈ V, (P.get x).index i = j)
    {X : Finset Ω} (sub : X ⊆ V) (hinj : Set.InjOn (fun x => (P.get x).pair i) ↑X)
    (hA : 0 ≤ A) :
    ∑ x ∈ X, (P.get x).discount p h t F A i ≤
      (F.cost U + 8*A) * Real.exp (-(F.δ/2)*scale j) := by
  let test := fun x => (P.get x).Regular p h t i
  rw [← sum_filter_add_sum_filter_not X test,add_mul]
  apply add_le_add
  · let Y := X.filter test
    rcases Y.eq_empty_or_nonempty with hY|⟨x,hx⟩
    · unfold Y at hY
      rw [hY,sum_empty]
      exact mul_nonneg (F.cost_nonneg _) (Real.exp_pos _).le
    have incl : Y ⊆ V := (filter_subset _ _).trans sub
    have ok (x : Ω) (hx : x ∈ Y) : (P.get x).Regular p h t i := (mem_filter.mp hx).2
    have hl : i < b := (History.interior (pre.le (incl hx)) (ok _ hx).1).1.trans_eq
      (pre.count _ (incl hx))
    have comb (x : Ω) (hx : x ∈ Y) (y : Ω) (hy : y ∈ Y) :=
      adm x y i (pre.le (incl hx)) (pre.le (incl hy)) (pre.same _ (incl hx) _ (incl hy))
        ((hj _ (incl hx)).trans (hj _ (incl hy)).symm) (ok _ hx) (ok _ hy)
    refine le_trans (le_of_eq ?_) (F.regular_sum Y (fun x => (P.get x).layout)
      (fun x => ((P.get x).pair i).2) U hl (fun x hx => pre.count _ (incl hx))
        (fun x hx => hj _ (incl hx)) ?_ ?_ ?_ ?_)
    · exact sum_congr rfl fun x hx => ite_eq_left (ok x hx)
    · exact fun x hx y hy => (History.cut_info (pre.same _ (incl hx) _ (incl hy))).1
    · exact fun x hx y hy hL he =>
        hinj (mem_filter.mp hx).1 (mem_filter.mp hy).1 (Prod.ext hL he)
    · intro x hx y hy hL
      rw [← hj _ (incl hx)]
      exact (comb _ hx _ hy).2 hL
    · intro x hx y hy
      rw [← hj _ (incl hx)]
      exact (comb _ hx _ hy).1
  · let Y := X.filter fun x => ¬ test x
    have hY : Y ⊆ X := filter_subset _ _
    have hc := pre.pair_card (hY.trans sub) hj (hinj.mono (by exact_mod_cast hY))
    calc
      _ = ∑ _x ∈ Y, A * Real.exp (-3*scale j) := by
        refine sum_congr rfl fun x hx => ?_
        rw [History.discount, ite_eq_right (mem_filter.mp hx).2, hj x (sub (hY hx))]
      _ = (Y.card:ℝ) * (A*Real.exp (-3*scale j)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (8 * Real.exp (2 * scale j)) * (A*Real.exp (-3*scale j)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 8*A*Real.exp (-1 * scale j) := by
        rw [mul_mul_mul_comm, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [F.hd1])
          (scale_nonneg j))

def blockCost (g D U : ℕ) (F : Rates) (A : ℝ) : ℝ :=
  Fintype.card (Fin g × Bool × Letter D × Letter D) * (2 * (F.cost U + 8*A)) /
    (1 - Real.exp (-(F.δ/2)*Real.log 2))

theorem Prefix.block (pre : P.Prefix V i b) (adm : P.Admissible F U)
    (hq : 0 < q) (hA : 1 ≤ A) (hE : E ≤ A) :
    (∑ x ∈ V, (P.get x).adjusted F i) ≤ blockCost g D U F A := by
  let M : ℝ := Fintype.card (Fin g × Bool × Letter D × Letter D)
  let w := fun x => (P.get x).adjusted F i
  have hδ := F.hd
  have hU := F.cost_nonneg U
  have hM : 0 ≤ M := Nat.cast_nonneg _
  apply sum_bands V (fun x => (P.get x).index i) w
    (C := M * (2 * (F.cost U + 8*A))) (ρ := F.δ/2) (by positivity) (by positivity)
  intro j
  let Y := V.filter fun x => (P.get x).index i = j
  have sub : Y ⊆ V := filter_subset _ _
  have pre' : P.Prefix Y i b :=
    ⟨fun x hx => pre.count _ (sub hx), pre.bound,
      fun x hx y hy => pre.same _ (sub hx) _ (sub hy),
      fun x hx y hy => pre.sep _ (sub hx) _ (sub hy)⟩
  obtain ⟨X,hX,hinj,hw⟩ := representatives Y (fun x => (P.get x).pair i) w
    (fun z => M * (z.1.choose z.2 : ℝ))
    (fun x hx => (P.masks x).nonneg F (pre'.le hx)) (pre'.branches hq)
  have hd := pre'.discounts adm (j := j) (fun _ hx => (mem_filter.mp hx).2) hX hinj
    (zero_le_one.trans hA)
  refine hw.trans ?_
  calc
    _ ≤ ∑ x ∈ X, M * (2 * (P.get x).discount p h t F A i) := by
      refine sum_le_sum fun x hx => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((P.masks x).discount_bound F (pre'.le (hX hx)) hA hE) hM
    _ = M * (2 * ∑ x ∈ X, (P.get x).discount p h t F A i) := by rw [mul_sum, mul_sum]
    _ ≤ _ := by
      rw [mul_assoc M (2 * _), mul_assoc 2]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by norm_num)) hM

end Ensemble
end
end Erdos1110.Runs

end RunSchedule

section RunSums

namespace Erdos1110.Runs.Ensemble
open Finset Inverse Extraction
noncomputable section

variable {Ω : Type*} {n g p q h t D U : ℕ} {E A : ℝ}
  {P : Ensemble Ω n g p q h t D E} {score : Ω → PathScore} {F : Rates}

theorem tilt (hf : P.Scores score) (F : Rates) (c : ℝ) (x : Ω) :
    (score x).tilt (2/5) c ≤ 2 * Real.exp ((F.loss - c) * (P.get x).layout.count) *
      ∏ i ∈ range ((P.get x).layout.count+1), (P.get x).adjusted F i := by
  let u := (P.get x).layout
  let v := ∏ i ∈ range (u.count+1), raw u (P.get x).mask i
  have hv : 0 ≤ v := prod_nonneg fun i hi =>
    raw_nonneg u (fun j hj => ((P.masks x).unit j hj).1) i (Nat.le_of_lt_succ (mem_range.mp hi))
  obtain ⟨hb,hg,hw⟩ := hf x
  have ha : (score x).weight ≤ 2 * gain (2*n) * v :=
    (hw.trans (raw_condition u (P.get x).mask)).le.trans
      (mul_le_mul_of_nonneg_right (inverse_half_atom_le n) hv)
  have hpay := F.payment u (P.longest x)
  rw [PathScore.tilt,hb,hg]
  simp only [History.adjusted,prod_mul_distrib]
  refine (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans ?_
  calc
    _ = 2 * Real.exp ((F.loss-c) * u.count) *
          (v * (gain (2*n) * Real.exp (2/5 * u.gaps - F.loss * u.count))) := by
      rw [show 2/5 * (P.get x).layout.gaps - c * (P.get x).layout.count =
        (F.loss-c) * u.count + (2/5 * u.gaps - F.loss * u.count) by unfold u; ring, Real.exp_add]
      ring
    _ ≤ _ := by
      rw [prod_mul_distrib] at hpay
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpay hv) (by positivity)

variable [Fintype Ω]

def sector (P : Ensemble Ω n g p q h t D E) (b : ℕ) :=
  univ.filter fun x => (P.get x).layout.count = b

theorem tree_sum (adm : P.Admissible F U)
    (hq : 0 < q) (hA : 1 ≤ A) (hE : E ≤ A) (b : ℕ) :
    (∑ x ∈ P.sector b, ∏ i ∈ range (b+1), (P.get x).adjusted F i) ≤
      Real.exp (blockCost g D U F A * ((b:ℝ)+1)) := by
  let W := P.sector b
  let word := fun x => (P.get x).symbol
  let w := fun x => (P.get x).adjusted F
  let B := blockCost g D U F A
  have hB : B ≤ Real.exp B := by linarith [Real.add_one_le_exp B]
  have count (x : Ω) (hx : x ∈ W) : (P.get x).layout.count = b := (mem_filter.mp hx).2
  have hw : ∀ x ∈ W, ∀ i < b+1, 0 ≤ w x i :=
    fun x hx _ hi => (P.masks x).nonneg F ((Nat.le_of_lt_succ hi).trans_eq (count _ hx).symm)
  have whole : Separated word 0 (b+1) W := by
    intro x hx y hy he
    obtain ⟨ht,hz,hr⟩ := History.cut_end (P.motion x) (P.motion y) (count _ hx) (count _ hy)
      (he b (mem_Ico.mpr ⟨Nat.zero_le _,Nat.lt_succ_self _⟩))
    exact P.injective x y ht hz hr
  have hpart : ∀ i ≤ b+1, partition W word w i ≤ Real.exp (B*i) := by
    intro i
    induction i with
    | zero => intro _; simpa using partition_zero_le W word w
    | succ i ih =>
      intro hi
      have hib := Nat.succ_le_succ_iff.mp hi
      have hadd : partition W word w (i+1) ≤ partition W word w i * Real.exp B := by
        apply partition_mul_bound (fun x hx j hj => hw x hx j (hj.trans_le hi))
          (Nat.le_succ _) (Real.exp_pos B).le
        intro V hV same sep
        have hc : ∀ x ∈ V, (P.get x).layout.count = b := fun x hx => count _ (hV hx)
        have pre : P.Prefix V i b := by
          refine ⟨hc,hib,?_,?_⟩
          · intro x hx y hy
            exact History.cut_start (P.initial x y) (hib.trans_eq (hc _ hx).symm)
              (hib.trans_eq (hc _ hy).symm) (fun k hk =>
                same x hx y hy k (mem_Ico.mpr ⟨Nat.zero_le _,hk⟩))
          · intro x hx y hy he
            apply sep x hx y hy
            simpa [Agrees, word] using he
        simp only [Nat.Ico_succ_singleton,prod_singleton]
        exact (pre.block adm hq hA hE).trans hB
      refine hadd.trans ((mul_le_mul_of_nonneg_right (ih (Nat.le_succ_of_le hib))
        (Real.exp_pos B).le).trans_eq ?_)
      rw [Nat.cast_succ, mul_add, mul_one, Real.exp_add]
  simpa only [Nat.cast_succ] using
    (le_partition (W := W) Subset.rfl whole w).trans (hpart (b+1) le_rfl)

theorem sum_tilt (hf : P.Scores score) (adm : P.Admissible F U)
    (hq : 0 < q) (hA : 1 ≤ A) (hE : E ≤ A) :
    (∑ x, (score x).tilt (2/5) (F.loss + blockCost g D U F A + Real.log 2)) ≤
      4 * Real.exp (blockCost g D U F A) := by
  let B := blockCost g D U F A
  let c := F.loss + B + Real.log 2
  refine (sum_bands univ (fun x => (P.get x).layout.count) (fun x => (score x).tilt (2/5) c)
    (C := 2 * Real.exp B) (ρ := 1) (by positivity) (by norm_num) ?_).trans_eq ?_
  · intro b
    let v := fun x => ∏ i ∈ range (b+1), (P.get x).adjusted F i
    calc
      _ ≤ ∑ x ∈ P.sector b, 2 * Real.exp ((F.loss-c)*b) * v x := by
        refine sum_le_sum fun x hx => ?_
        simpa only [(mem_filter.mp hx).2, v] using tilt hf F c x
      _ = 2 * Real.exp ((F.loss-c)*b) * ∑ x ∈ P.sector b, v x := (mul_sum ..).symm
      _ ≤ 2 * Real.exp ((F.loss-c)*b) * Real.exp (B * ((b:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left (tree_sum adm hq hA hE b) (by positivity)
      _ = _ := by
        rw [mul_assoc, mul_assoc 2, ← Real.exp_add, ← Real.exp_add]
        unfold c scale
        congr 2
        ring
  · rw [neg_one_mul, Real.exp_neg, Real.exp_log (by norm_num)]
    unfold B
    ring

end
end Erdos1110.Runs.Ensemble

end RunSums

section MaskFlip

namespace Erdos1110.GridLaw
open Finset Mask
noncomputable section

variable {P : GridLaw ℕ} {a b L : ℕ}

def move (P : GridLaw ℕ) {a b : ℕ} (ha : a ∈ P.outcomes) (hb : b ∈ P.outcomes) :
    GridLaw ℕ where
  outcomes := P.outcomes
  wt d := P.wt d + (if d = a then P.wt b else 0) - (if d = b then P.wt b else 0)
  nonneg d hd := by
    have h₁ := P.nonneg d hd
    have h₂ := P.nonneg b hb
    split_ifs with h h' h''
    · subst d
      simpa [h'.symm] using h₂
    · linarith
    · subst d
      linarith
    · linarith
  mass := by
    rw [sum_sub_distrib, sum_add_distrib, P.mass]
    simp [ha,hb]

theorem move_cap {T : ℝ} (ha : a ∈ P.outcomes) (hb : b ∈ P.outcomes)
    (h : ∀ d ∈ P.outcomes, P.wt d ≤ T) :
    ∀ d ∈ (P.move ha hb).outcomes, (P.move ha hb).wt d ≤ 2*T := by
  intro d hd
  have h₁ := h d hd
  have h₂ := h b hb
  have h₃ := P.nonneg b hb
  simp only [move]
  split_ifs <;> linarith

theorem move_sum (ha : a ∈ P.outcomes) (hb : b ∈ P.outcomes) (f : ℕ → ℂ) :
    (∑ d ∈ (P.move ha hb).outcomes, ((P.move ha hb).wt d : ℂ) * f d) =
      (∑ d ∈ P.outcomes, (P.wt d : ℂ) * f d) + P.wt b * (f a - f b) := by
  simp only [move, Complex.ofReal_sub, Complex.ofReal_add, apply_ite Complex.ofReal,
    Complex.ofReal_zero, sub_mul, add_mul, ite_mul, zero_mul, sum_sub_distrib, sum_add_distrib]
  simp [ha,hb,mul_sub,add_sub_assoc]

theorem move_mask (ha : a ∈ P.outcomes) (hb : b ∈ P.outcomes) (x : ℝ) :
    (P.move ha hb).mask x = P.mask x + P.wt b * (phase (a*x) - phase (b*x)) :=
  move_sum ha hb (fun d => phase (d*x))

structure Switch (P : GridLaw ℕ) (L : ℕ) where
  d : ℕ
  left : d ∈ P.outcomes
  right : d + L ∈ P.outcomes
  eq : P.wt (d + L) = P.wt d

theorem switch_of_menu {A Q : ℕ} {D : Finset ℕ} (hD : D.Nonempty)
    (pair : Menu.ExactPair A Q D) : Nonempty (Switch (uniform D hD) (A*Q)) := by
  obtain ⟨d,hd,hd'⟩ := pair
  exact ⟨⟨d,hd,hd',rfl⟩⟩

namespace Switch

variable (F : Switch P L)

def altered (bit : Bool) : GridLaw ℕ :=
  if bit then P.move F.left F.right else P.move F.right F.left

@[simp] theorem altered_outcomes (bit : Bool) : (F.altered bit).outcomes = P.outcomes := by
  cases bit <;> rfl

theorem altered_cap {T : ℝ} (h : ∀ d ∈ P.outcomes, P.wt d ≤ T)
    (bit : Bool) (d : ℕ) (hd : d ∈ P.outcomes) :
    (F.altered bit).wt d ≤ 2*T := by
  cases bit
  · exact move_cap F.right F.left h _ hd
  · exact move_cap F.left F.right h _ hd

def star (x : ℝ) : ℝ :=
  (‖(F.altered false).mask x‖^2 + ‖(F.altered true).mask x‖^2) / 2

theorem star_nonneg (x : ℝ) : 0 ≤ F.star x := by unfold star; positivity

theorem star_le_one (x : ℝ) : F.star x ≤ 1 := by
  have aux (bit : Bool) :=
    pow_le_one₀ (norm_nonneg _) ((F.altered bit).mask_norm_le x) (n := 2)
  unfold star
  linarith only [aux false, aux true]

private theorem midpoint (z w : ℂ) :
    (‖z + w‖^2 + ‖z - w‖^2)/2 - ‖z‖^2 = ‖w‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im]
  ring

theorem variance (x : ℝ) :
    F.star x - ‖P.mask x‖ ^ 2 = P.wt F.d ^ 2 * ‖phase (L * x) - 1‖ ^ 2 := by
  let z := P.mask x
  let w := (P.wt F.d : ℂ) * (phase ((F.d + L : ℕ) * x) - phase (F.d * x))
  have h₀ : (F.altered false).mask x = z + w := move_mask F.right F.left x
  have h₁ : (F.altered true).mask x = z - w := by
    change (P.move F.left F.right).mask x = z - w
    rw [move_mask, F.eq, ← neg_sub (phase ((F.d + L : ℕ) * x)),mul_neg,← sub_eq_add_neg]
  rw [star,h₀,h₁,midpoint]
  unfold w
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (P.nonneg _ F.left), mul_pow,
    phase_sub_norm, Nat.cast_add, add_mul, add_sub_cancel_left]

theorem compare {x d : ℝ} (hd : d ≤ ‖phase (L * x) - 1‖^2) :
    ‖P.mask x‖^2 ≤ Real.exp (-(P.wt F.d ^ 2 * d)) * F.star x := by
  have h := mul_le_mul_of_nonneg_left hd (sq_nonneg (P.wt F.d))
  rw [← F.variance] at h
  have ge : 0 ≤ F.star x - ‖P.mask x‖^2 := by rw [F.variance]; positivity
  calc
    _ ≤ (1 - (F.star x - ‖P.mask x‖^2)) * F.star x := by
      linarith only [mul_le_of_le_one_right ge (F.star_le_one x)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (F.star_nonneg _)
      linarith only [h, Real.add_one_le_exp (-(P.wt F.d ^ 2 * d))]

theorem compare_centered {x z : ℝ} (hz : |z| ≤ 1/2)
    (hx : ∃ k : ℤ, L * x = z + k) :
    ‖P.mask x‖^2 ≤ Real.exp (-(P.wt F.d ^ 2 * (16 * z ^ 2))) * F.star x := by
  apply F.compare
  rw [phase_congr hx]
  exact phase_sq_ge hz

end Switch
end
end Erdos1110.GridLaw

end MaskFlip

section MaskEnergy

namespace Erdos1110
open Finset Mask
open scoped ComplexConjugate
noncomputable section

namespace Mask

theorem phase_sq_away {x z τ : ℝ} (hτ : 0 ≤ τ)
    (hz : τ ≤ |z|) (hs : |z| ≤ 1-τ) (hx : ∃ k : ℤ, x = z + k) :
    16 * τ ^ 2 ≤ ‖phase x - 1‖ ^ 2 := by
  rw [phase_congr hx]
  have h : ∃ w : ℝ, τ ≤ |w| ∧ |w| ≤ 1/2 ∧ phase z = phase w := by
    by_cases hc : |z| ≤ 1/2
    · exact ⟨z,hz,hc,rfl⟩
    obtain ⟨hl,hu⟩ := abs_le.mp hs
    rcases le_total 0 z with hp | hn
    · rw [abs_of_nonneg hp] at hc
      refine ⟨z-1, ?_, abs_le.mpr ⟨by linarith,by linarith⟩, phase_congr ⟨1,by simp⟩⟩
      linarith only [hu, neg_le_abs (z-1)]
    · rw [abs_of_nonpos hn] at hc
      refine ⟨z+1, ?_, abs_le.mpr ⟨by linarith,by linarith⟩, phase_congr ⟨-1,by simp⟩⟩
      linarith only [hl, le_abs_self (z+1)]
  obtain ⟨w,hw,hw',he⟩ := h
  rw [he]
  refine le_trans ?_ (phase_sq_ge hw')
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hτ hw 2).trans_eq (sq_abs _)) (by norm_num)

end Mask

namespace GridLaw

theorem mask_variance (P : GridLaw ℕ) (x : ℝ) :
    (∑ d ∈ P.outcomes, P.wt d * ‖phase (d*x) - P.mask x‖^2) = 1 - ‖P.mask x‖^2 := by
  let z := P.mask x
  have hv : ∑ d ∈ P.outcomes, P.wt d * (phase (d*x) * conj z).re = ‖z‖^2 := by
    simp_rw [← Complex.re_ofReal_mul, ← Complex.re_sum, ← mul_assoc, ← sum_mul]
    change (z * conj z).re = ‖z‖^2
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hx (d : ℕ) : P.wt d * ‖phase (d*x) - z‖^2 =
      P.wt d * (1 + ‖z‖^2) - 2 * (P.wt d * (phase (d*x) * conj z).re) := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, norm_phase,
      Complex.normSq_eq_norm_sq]
    ring
  calc
    _ = ∑ d ∈ P.outcomes, (P.wt d * (1 + ‖z‖^2) -
        2 * (P.wt d * (phase (d*x) * conj z).re)) := sum_congr rfl fun d _ => hx d
    _ = 1 - ‖z‖^2 := by
      rw [sum_sub_distrib, ← sum_mul, ← mul_sum, P.mass, hv]
      ring

namespace Switch

variable {P : GridLaw ℕ} {L : ℕ} (F : Switch P L)

private theorem pair_le (z a b : ℂ) :
    ‖b-a‖^2 ≤ 2 * (‖a-z‖^2 + ‖b-z‖^2) := by
  have ht : ‖b-a‖ ≤ ‖a-z‖ + ‖b-z‖ := by
    rw [norm_sub_rev, ← sub_sub_sub_cancel_right a b z]
    exact norm_sub_le _ _
  have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
  nlinarith only [hs,sq_nonneg (‖a-z‖ - ‖b-z‖)]

theorem variance_pair (hL : 0 < L) (x : ℝ) :
    P.wt F.d * ‖phase (L*x) - 1‖^2 ≤ 2 * (1 - ‖P.mask x‖^2) := by
  let a := F.d
  let b := F.d + L
  have hne : a ≠ b := by unfold a b; omega
  have hab : ({a,b} : Finset ℕ) ⊆ P.outcomes := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨F.left,F.right⟩
  have hsub : (∑ d ∈ ({a,b} : Finset ℕ), P.wt d * ‖phase (d*x) - P.mask x‖^2) ≤
      1 - ‖P.mask x‖^2 := by
    rw [← mask_variance]
    exact sum_le_sum_of_subset_of_nonneg hab (fun d hd _ =>
      mul_nonneg (P.nonneg d hd) (sq_nonneg _))
  rw [sum_insert (by simp [hne]),sum_singleton,show P.wt b = P.wt a from F.eq,← mul_add] at hsub
  have hg : ‖phase ((b:ℝ)*x) - phase ((a:ℝ)*x)‖ = ‖phase (L*x) - 1‖ := by
    unfold a b
    rw [phase_sub_norm, Nat.cast_add, add_mul, add_sub_cancel_left]
  have h := pair_le (P.mask x) (phase (a*x)) (phase (b*x))
  rw [hg] at h
  change P.wt a * _ ≤ _
  linarith only [hsub, mul_le_mul_of_nonneg_left h (P.nonneg a F.left)]

theorem star_gap (hL : 0 < L) (ht : P.wt F.d ≤ 1/4) (x : ℝ) :
    P.wt F.d ^ 2 * ‖phase (L*x)-1‖^2 ≤ 1 - F.star x := by
  have ht' : 4 * P.wt F.d ^ 2 ≤ P.wt F.d := by
    nlinarith only [mul_le_mul_of_nonneg_left ht (P.nonneg _ F.left)]
  linarith only [F.variance_pair hL x, F.variance x,
    mul_le_mul_of_nonneg_right ht' (sq_nonneg ‖phase (L*x)-1‖)]

theorem star_away (hL : 0 < L) (ht : P.wt F.d ≤ 1/4) {x z τ : ℝ} (hτ : 0 ≤ τ)
    (hz : τ ≤ |z|) (hs : |z| ≤ 1-τ) (hx : ∃ k : ℤ, L*x = z + k) :
    F.star x ≤ Real.exp (-(P.wt F.d ^ 2 * (16 * τ ^ 2))) := by
  have hh := (mul_le_mul_of_nonneg_left (phase_sq_away hτ hz hs hx)
    (sq_nonneg (P.wt F.d))).trans (F.star_gap hL ht x)
  linarith only [hh,Real.add_one_le_exp (-(P.wt F.d ^ 2 * (16 * τ ^ 2)))]

theorem compare_away {x z τ : ℝ} (hτ : 0 ≤ τ)
    (hz : τ ≤ |z|) (hs : |z| ≤ 1-τ) (hx : ∃ k : ℤ, L*x = z + k) :
    ‖P.mask x‖^2 ≤ Real.exp (-(P.wt F.d ^ 2 * (16 * τ ^ 2))) * F.star x :=
  F.compare (phase_sq_away hτ hz hs hx)

end Switch
end GridLaw
end
end Erdos1110

end MaskEnergy

section MaskBalance

namespace Erdos1110.GridLaw

open Finset ZMod Mask
open scoped Real
noncomputable section

variable {P : GridLaw ℕ} {a b Q A M : ℕ}

theorem move_law (ha : a ∈ P.outcomes) (hb : b ∈ P.outcomes) (hab : a ≡ b [MOD M]) :
    (P.move ha hb).law M id = P.law M id := by
  funext z
  let f (d : ℕ) : ℂ := if (d : ZMod M) = z then 1 else 0
  have h := move_sum ha hb f
  have he : (a : ZMod M) = (b : ZMod M) := (natCast_eq_natCast_iff _ _ _).mpr hab
  have hf : f a = f b := by simp only [f, he]
  rw [hf,sub_self,mul_zero,add_zero] at h
  simpa only [law, Complex.ofReal_sum, id_eq, f, mul_ite, mul_one, mul_zero,
    apply_ite Complex.ofReal, Complex.ofReal_zero] using h

theorem Switch.altered_law (F : Switch P M) (bit : Bool) :
    (F.altered bit).law M id = P.law M id := by
  cases bit
  · exact move_law F.right F.left Nat.add_modEq_right
  · exact move_law F.left F.right Nat.add_modEq_right.symm

theorem Switch.altered_balanced (F : Switch P (A*Q)) (h : P.Balanced A Q) (bit : Bool) :
    (F.altered bit).Balanced A Q := by
  intro z
  rw [F.altered_law, h z]

theorem Switch.altered_balanced_one (F : Switch P Q) (h : P.Balanced 1 Q) (bit : Bool) :
    (F.altered bit).Balanced 1 Q := by
  have h' : (F.altered bit).law (1*Q) id = P.law (1*Q) id := by
    rw [one_mul]
    exact F.altered_law bit
  intro z
  rw [h',h z]

variable [NeZero Q]

theorem Balanced.zero_label (h : P.Balanced 1 Q) (k : ZMod Q) (hk : k ≠ 0) :
    dft (P.law Q id) k = 0 := by
  let : NeZero (1 * Q) := ⟨by simpa using NeZero.ne Q⟩
  apply h.dft_zero
  · simp
  · simpa using hk

omit [NeZero Q] in
theorem Balanced.noncentral (h : P.Balanced 1 Q) {D : ℕ} (hD : ∀ d ∈ P.outcomes, d ≤ D)
    (k : ℕ) (hk : 0 < k) (hk' : k < Q) (z : ℝ) :
    ‖P.mask ((z + k)/(Q:ℝ))‖ ≤ 2*π*D*|z| := by
  let : NeZero Q := ⟨(hk.trans hk').ne'⟩
  have hn : (k : ZMod Q) ≠ 0 := by
    intro he
    have hh := congrArg ZMod.val he
    rw [val_natCast_of_lt hk', val_zero] at hh
    omega
  have ht := P.mask_lipschitz hD ((z + k)/(Q:ℝ)) (k/(Q:ℝ))
  have hz : P.mask ((k:ℝ) / Q) = 0 := (P.mask_mod k).trans (h.zero_label _ hn)
  rw [hz, sub_zero, add_div, add_sub_cancel_right, abs_div,
    abs_of_nonneg (Nat.cast_nonneg Q : (0:ℝ) ≤ Q)] at ht
  rw [add_div]
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact div_le_self (abs_nonneg _) (by exact_mod_cast (show 1 ≤ Q by omega))

def packet (P : GridLaw ℕ) (Q : ℕ) (z : ℝ) (a : ZMod Q) : ℂ :=
  ∑ d ∈ P.outcomes, if (d : ZMod Q) = a then (P.wt d : ℂ) * phase (d * (z/Q)) else 0

omit [NeZero Q] in
theorem packet_le (P : GridLaw ℕ) (z : ℝ) (a : ZMod Q) :
    ‖P.packet Q z a‖ ≤ ‖P.law Q id a‖ := by
  rw [packet, law, Complex.norm_real, Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (le_abs_self _))
  intro d hd
  by_cases h : (d : ZMod Q) = a
  · simp [h,Complex.norm_real,Real.norm_of_nonneg (P.nonneg _ hd)]
  · simp [h]

theorem dft_packet (P : GridLaw ℕ) (z : ℝ) (k : ZMod Q) :
    dft (P.packet Q z) k = P.mask ((z+k.val)/(Q:ℝ)) := by
  simp only [dft_apply, packet, smul_eq_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [sum_eq_single_of_mem (d : ZMod Q) (mem_univ _)]
  · rw [ite_eq_left rfl,add_div,mul_add,phase_add,phase_zmod,natCast_zmod_val]
    ring
  · intro a _ ha
    rw [ite_eq_right ha.symm,mul_zero]

theorem root_sum_eq (P : GridLaw ℕ) (z : ℝ) :
    (∑ k : ZMod Q, ‖P.mask ((z + k.val)/(Q:ℝ))‖ ^ 2) =
      (Q:ℝ) * ∑ a, ‖P.packet Q z a‖ ^ 2 := by
  simpa only [dft_packet] using fourierEnergy (P.packet Q z)

theorem Balanced.root_sum (h : P.Balanced 1 Q) (z : ℝ) :
    (∑ k : ZMod Q, ‖P.mask ((z + k.val)/(Q:ℝ))‖ ^ 2) ≤ 1 := by
  have hzero : dft (P.law Q id) 0 = 1 := by
    simp [dft_apply, P.law_mass]
  rw [root_sum_eq]
  calc
    _ ≤ (Q:ℝ) * ∑ a, ‖P.law Q id a‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (P.packet_le _ _) 2
    _ = ∑ k, ‖dft (P.law Q id) k‖ ^ 2 := (fourierEnergy _).symm
    _ = 1 := by
      rw [sum_eq_single_of_mem 0 (mem_univ _)]
      · simp [hzero]
      · intro a _ ha
        simp [h.zero_label _ ha]

theorem Switch.root_sum (F : Switch P Q) (h : P.Balanced 1 Q) (z : ℝ) :
    (∑ k : ZMod Q, F.star ((z + k.val)/(Q:ℝ))) ≤ 1 := by
  unfold star
  rw [← sum_div, sum_add_distrib]
  linarith only [(F.altered_balanced_one h false).root_sum z,
    (F.altered_balanced_one h true).root_sum z]

end
end Erdos1110.GridLaw

end MaskBalance

section MaskJump

namespace Erdos1110
open Finset
open scoped Real
noncomputable section

namespace Mask

theorem inverse_label {Q : ℕ} {x z : ℝ} (hQ : 0 < Q)
    (hx : ∃ a : ℤ, Q*x = z + a) :
    ∃ (k : ℕ) (b : ℤ), k < Q ∧ x = (z+k)/(Q:ℝ) + b := by
  obtain ⟨a,ha⟩ := hx
  let k := a % (Q : ℤ)
  let b := a / (Q : ℤ)
  have hp : 0 < (Q : ℤ) := by exact_mod_cast hQ
  have hk : 0 ≤ k := Int.emod_nonneg _ hp.ne'
  have hk' : k < (Q : ℤ) := Int.emod_lt_of_pos _ hp
  have he : (k : ℝ) + (Q : ℝ) * b = (a : ℝ) := by
    exact_mod_cast (show k + (Q : ℤ) * b = a from Int.emod_add_mul_ediv _ _)
  refine ⟨k.toNat,b,by omega,?_⟩
  rw [← Int.cast_natCast k.toNat, Int.toNat_of_nonneg hk]
  field_simp
  linarith only [ha,he]

theorem away_central {A Q R : ℕ} {x z y ε : ℝ} (hA : 0 < A) (hQ : 0 < Q)
    (hx : ∃ a : ℤ, ((A*Q:ℕ):ℝ)*x = z + a) (hy : ∃ a : ℤ, R*(A*x) = y + a)
    (hs : |y| ≤ 1-ε) (hj : (R:ℝ)*z ≠ (Q:ℝ)*y)
    (ht : (R:ℝ) * |z| < ε) :
    ∃ (k : ℕ) (b : ℤ), ¬Q ∣ k ∧ x = (z+k)/((A*Q:ℕ):ℝ) + b := by
  obtain ⟨k,b,_,he⟩ := inverse_label (Nat.mul_pos hA hQ) hx
  refine ⟨k,b,?_,he⟩
  rintro ⟨l,rfl⟩
  obtain ⟨a,ha⟩ := hy
  have he' : (A:ℝ)*x = z/Q + (l + A*(b:ℝ)) := by
    rw [he,Nat.cast_mul,Nat.cast_mul]
    field_simp
    ring
  let d := a - (R:ℤ)*(l + A*b)
  have hd : (R:ℝ) * z / Q - y = d := by
    unfold d
    push_cast
    rw [he'] at ha
    rw [mul_div_assoc]
    linarith only [ha]
  have hne : d ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero] at hd
    apply hj
    rw [mul_comm (Q:ℝ), ← div_eq_iff (by positivity : (Q:ℝ) ≠ 0)]
    exact sub_eq_zero.mp hd
  have hu : |(d:ℝ)| < 1 := by
    rw [← hd]
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_div,abs_mul,Nat.abs_cast,Nat.abs_cast]
    have hl : (1:ℝ) ≤ Q := by exact_mod_cast hQ
    linarith only [hs,ht,div_le_self (by positivity : (0:ℝ) ≤ R * |z|) hl]
  exact (not_le.mpr hu) (by exact_mod_cast Int.one_le_abs hne)

end Mask

namespace GridLaw
open Mask ZMod

variable {P : GridLaw ℕ} {A Q R D : ℕ} {x z y ε : ℝ}

theorem Balanced.jump (h : P.Balanced A Q) (hD : ∀ d ∈ P.outcomes, d ≤ D)
    (hA : 0 < A) (hQ : 0 < Q)
    (hx : ∃ a : ℤ, ((A*Q:ℕ):ℝ)*x = z + a) (hy : ∃ a : ℤ, R*(A*x) = y + a)
    (hs : |y| ≤ 1-ε) (hj : (R:ℝ)*z ≠ (Q:ℝ)*y)
    (ht : (R:ℝ) * |z| < ε) :
    ‖P.mask x‖ ≤ 2*π*D*|z| := by
  obtain ⟨k,b,hk,he⟩ := away_central hA hQ hx hy hs hj ht
  let : NeZero (A*Q) := ⟨(Nat.mul_pos hA hQ).ne'⟩
  have hz : P.mask ((k:ℝ)/((A*Q:ℕ):ℝ)) = 0 := by
    rw [P.mask_mod]
    apply h.dft_zero
    · simp
    · rw [Ne, ← Nat.cast_mul, natCast_eq_zero_iff]
      exact fun hd => hk (Nat.dvd_of_mul_dvd_mul_left hA hd)
  rw [he,P.mask_period]
  have hl := P.mask_lipschitz hD ((z+k)/((A*Q:ℕ):ℝ)) ((k:ℝ)/((A*Q:ℕ):ℝ))
  rw [hz,sub_zero,add_div,add_sub_cancel_right,abs_div,Nat.abs_cast] at hl
  rw [add_div]
  refine hl.trans (mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) ?_) (by positivity))
  exact_mod_cast Nat.mul_pos hA hQ

namespace Switch

variable (F : Switch P (A*Q))

theorem star_jump (h : P.Balanced A Q) (hD : ∀ d ∈ P.outcomes, d ≤ D)
    (hA : 0 < A) (hQ : 0 < Q)
    (hx : ∃ a : ℤ, ((A*Q:ℕ):ℝ)*x = z + a) (hy : ∃ a : ℤ, R*(A*x) = y + a)
    (hs : |y| ≤ 1-ε) (hj : (R:ℝ)*z ≠ (Q:ℝ)*y)
    (ht : (R:ℝ) * |z| < ε) :
    F.star x ≤ (2*π*D*|z|)^2 := by
  have aux (b : Bool) : ‖(F.altered b).mask x‖^2 ≤ (2*π*D*|z|)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (F.altered_balanced h b).jump
      (by rw [F.altered_outcomes]; exact hD) hA hQ hx hy hs hj ht
  unfold star
  linarith only [aux false,aux true]

theorem star_jump_loss (h : P.Balanced A Q) (hD : ∀ d ∈ P.outcomes, d ≤ D)
    (hA : 0 < A) (hQ : 0 < Q) (hw : P.wt F.d ≤ 1/4)
    (hx : ∃ a : ℤ, ((A*Q:ℕ):ℝ)*x = z + a) (hy : ∃ a : ℤ, R*(A*x) = y + a)
    (hs : |y| ≤ 1-ε) (hj : (R:ℝ)*z ≠ (Q:ℝ)*y)
    {τ r : ℝ} (hτ : 0 ≤ τ) (hz : |z| ≤ 1-τ)
    (ht : (R:ℝ)*τ < ε) (hd : 2*π*D*τ ≤ 1/2)
    (hr : r ≤ P.wt F.d ^ 2 * (16*τ ^ 2)) (hr' : r ≤ 1/2) :
    F.star x ≤ Real.exp (-r) := by
  rcases le_total τ |z| with ha | ha
  · exact (F.star_away (Nat.mul_pos hA hQ) hw hτ ha hz hx).trans
      (Real.exp_le_exp.mpr (neg_le_neg hr))
  have hl := (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg R)).trans_lt ht
  refine (F.star_jump h hD hA hQ hx hy hs hj hl).trans ?_
  have hb : 2*π*D*|z| ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left ha (by positivity)).trans hd
  refine (pow_le_pow_left₀ (by positivity) hb 2).trans ?_
  linarith only [hr',Real.add_one_le_exp (-r)]

end Switch
end GridLaw
end
end Erdos1110

end MaskJump

section AlphabetDefs

namespace Erdos1110.GridAlphabet

open Finset PathScore

variable {p q : ℕ} (G : GridAlphabet p q)

def Fits (S n m : ℕ) : Prop :=
  p ^ (G.pairHeight * n) < m * G.B n ∧ m * G.B n ≤ S * p ^ (G.pairHeight * n)

namespace Settings

variable {G} {H : GridAlphabet q p} [NeZero p] [NeZero q]

def FibreBound (μ : Settings G) : Prop :=
  ∃ c C : ℝ, ∃ L : ℕ, ∀ n m : ℕ, ∀ [NeZero m], L ≤ n →
    ∀ j : ZMod m, allRoots (μ.scores (n := n)) (2/5) c j ≤ C

def InverseBound (μ : Settings G) : Prop :=
  ∀ S : ℕ, 0 < S → ∃ c C : ℝ, ∃ L : ℕ,
    ∀ n m : ℕ, ∀ [NeZero m], L ≤ n → L < m → G.Fits S n m →
      (∑ j : ZMod m, allRoots (μ.scores (n := n)) (-(11/10)) c j) ≤ C

def ProfileBound (μ : Settings G) (ν : Settings H) : Prop :=
  ∀ S : ℕ, 0 < S → ∃ A D ρ : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ 0 < ρ ∧
    ∀ t : ℝ, 0 < t → ∃ E : ℝ, 0 ≤ E ∧ ∃ L : ℕ,
    ∀ i j m : ℕ, ∀ [NeZero m], L ≤ i → L ≤ j → L < m → G.Fits S i m → H.Fits S j m →
      Nonempty (ProfileBounds (μ.scores (n := i) (m := m)) (ν.scores (n := j) (m := m))
        A E D ρ t)

end Settings
end Erdos1110.GridAlphabet

end AlphabetDefs

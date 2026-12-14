import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi

open Finset

private def toggle {P : Finset ℕ} (i : P) : (P → Bool) ≃ (P → Bool) where
  toFun x j := if j = i then !(x j) else x j
  invFun x j := if j = i then !(x j) else x j
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]

private theorem toggle_mean {P : Finset ℕ} (i : P) (u : (P → Bool) → ℝ)
    (hu : ∀ x y : P → Bool, (∀ j, j ≠ i → x j = y j) → u x = u y)
    (v : (P → Bool) → ℝ) (c : ℝ)
    (hv : ∀ x, v x + v (toggle i x) = 2*c) :
    (∑ x, v x * u x) = c * ∑ x, u x := by
  have ha := (toggle i).sum_comp (fun x => v x * u x)
  have hh : (∑ x, v x * u x) + (∑ x, v (toggle i x) * u (toggle i x)) =
      2 * (c * ∑ x, u x) := by
    rw [← sum_add_distrib, mul_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have he : u x = u (toggle i x) := hu _ _ (fun j hj => by simp [toggle, hj])
    rw [← he, ← add_mul, hv, mul_assoc]
  linarith only [hh, ha]

private theorem four_changes (T : Finset ℕ) (g : ℕ → ℝ) (a b c d : ℕ) (L : ℝ)
    (hb : ∀ m ∈ T, |g m| ≤ 4*L^2)
    (hz : ∀ m ∈ T, m ≠ a → m ≠ b → m ≠ c → m ≠ d → g m = 0) :
    |∑ m ∈ T, g m| ≤ 16*L^2 := by
  let D : Finset ℕ := {a,b,c,d}
  have hc : D.card ≤ 4 := by
    have h1 := card_insert_le a ({b,c,d} : Finset ℕ)
    have h2 := card_insert_le b ({c,d} : Finset ℕ)
    have h3 := card_insert_le c ({d} : Finset ℕ)
    rw [card_singleton] at h3
    unfold D
    omega
  have hl : ((T ∩ D).card : ℝ) ≤ 4 := by
    exact_mod_cast (card_le_card (show T ∩ D ⊆ D from inter_subset_right)).trans hc
  have he : ∑ m ∈ T ∩ D, g m = ∑ m ∈ T, g m := by
    refine sum_subset inter_subset_left fun m hm hn => ?_
    have h : m ∉ D := fun h => hn (mem_inter.mpr ⟨hm,h⟩)
    simp only [D, mem_insert, mem_singleton, not_or] at h
    exact hz m hm h.1 h.2.1 h.2.2.1 h.2.2.2
  rw [← he]
  calc
    _ ≤ ∑ m ∈ T ∩ D, |g m| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ T ∩ D, 4*L^2 := sum_le_sum fun m hm => hb m (mem_inter.mp hm).1
    _ = ((T ∩ D).card : ℝ) * (4*L^2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 4 * (4*L^2) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by ring

theorem Conjectures.Goldbach.FixedEvenPairedReweightingOffCentreDiscrepancy : (by
  classical
  exact ∀ (N : ℕ) (P : Finset ℕ) (L : ℝ) (w : ℕ → ℝ),
    0 ≤ L → (∀ m, 0 ≤ w m ∧ w m ≤ L) →
    (∀ p ∈ P, 0 < p ∧ 2*p < N ∧ N ≤ 3*p ∧ 3*p ≤ 2*N) →
    let W := fun (x : P → Bool) (m : ℕ) =>
      if h : m ∈ P then (if x ⟨m,h⟩ then 2*w m else 0)
      else if h' : N-m ∈ P ∧ m < N then
        (if x ⟨N-m,h'.1⟩ then 0 else 2*w m)
      else w m
    (∀ (x : P → Bool) (p : ℕ), p ∈ P → W x p * W x (N-p) = 0) ∧
    (∀ M R : ℕ, 4 ≤ M → M ≠ N →
      let T := (Finset.Ico 1 M).filter (fun m =>
        M ≤ 3*m ∧ 3*m ≤ 2*M ∧ m ≤ R ∧ m.Coprime M)
      let F := fun (x : P → Bool) => ∑ m ∈ T, W x m * W x (M-m)
      (∑ x : P → Bool, F x) = (2 : ℝ)^P.card*(∑ m ∈ T, w m*w (M-m)) ∧
      (∀ (i : P) (x y : P → Bool), (∀ j : P, j ≠ i → x j = y j) →
        |F x-F y| ≤ 16*L^2))) := by
  classical
  intro N P L w hL hw hp W
  have loc (i : P) (x y : P → Bool) (hxy : ∀ j, j ≠ i → x j = y j)
      (m : ℕ) (h : m ≠ i.val) (h' : m ≠ N-i.val) : W x m = W y m := by
    unfold W
    split
    · rename_i hm
      rw [hxy ⟨m,hm⟩ (by exact fun e => h (congrArg Subtype.val e))]
    · split
      · rename_i hm
        have hn : (⟨N-m,hm.1⟩ : P) ≠ i := by
          intro e
          have t : N-m = i.val := congrArg Subtype.val e
          omega
        rw [hxy _ hn]
      · rfl
  have avg (m : ℕ) (u : (P → Bool) → ℝ)
      (hu : ∀ i : P, m = i.val ∨ m = N-i.val →
        ∀ x y : P → Bool, (∀ j, j ≠ i → x j = y j) → u x = u y) :
      ∑ x, W x m * u x = w m * ∑ x, u x := by
    by_cases h : m ∈ P
    · refine toggle_mean ⟨m,h⟩ u (hu _ (.inl rfl)) (fun x => W x m) (w m) ?_
      intro x
      cases hx : x ⟨m,h⟩ <;> simp [W, h, toggle, hx]
    by_cases h' : N-m ∈ P ∧ m < N
    · refine toggle_mean ⟨N-m,h'.1⟩ u (hu _ (.inr (by change m = N-(N-m); omega))) (fun x => W x m) (w m) ?_
      intro x
      cases hx : x ⟨N-m,h'.1⟩ <;> simp [W, h, h', toggle, hx]
    simp [W,h,h', mul_sum]
  constructor
  · intro x p h
    obtain ⟨h1,h2,_⟩ := hp p h
    have hn : N-p ∉ P := by
      intro ht
      have := (hp _ ht).2.1
      omega
    have hd : N-(N-p) = p := by omega
    have hlt : N-p < N := by omega
    cases hx : x ⟨p,h⟩ <;> simp [W,h,hn,hd,hlt,hx]
  intro M R hM hN T F
  constructor
  · unfold F
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have hm' := mem_filter.mp hm
    have ht := mem_Ico.mp hm'.1
    have hne : m ≠ M-m := by
      intro he
      have : m = 1 := hm'.2.2.2.2.eq_one_of_dvd ⟨2,by omega⟩
      omega
    have hu : (∑ x, W x (M-m)) = w (M-m) * 2^P.card := by
      have z := avg (M-m) (fun _ => 1) (by intros; rfl)
      simpa [Fintype.card_fun] using z
    rw [avg m (fun x => W x (M-m)), hu]
    · ring
    · intro i hi x y hxy
      have := (hp i i.property).2.1
      apply loc i x y hxy <;> omega
  · intro i x y hxy
    have hW (u : P → Bool) (m : ℕ) : 0 ≤ W u m ∧ W u m ≤ 2*L := by
      obtain ⟨ha,hb⟩ := hw m
      unfold W
      split_ifs <;> constructor <;> linarith
    have prod (u : P → Bool) (m : ℕ) :
        0 ≤ W u m * W u (M-m) ∧ W u m * W u (M-m) ≤ 4*L^2 := by
      have a := hW u m
      have b := hW u (M-m)
      exact ⟨mul_nonneg a.1 b.1, (mul_le_mul a.2 b.2 b.1 (by positivity)).trans_eq (by ring)⟩
    unfold F
    rw [← sum_sub_distrib]
    apply four_changes _ _ i.val (N-i.val) (M-i.val) (M-(N-i.val))
    · intro m _
      rw [abs_le]
      constructor <;> linarith only [(prod x m).1,(prod x m).2,(prod y m).1,(prod y m).2]
    · intro m hm ha hb hc hd
      have := (mem_Ico.mp (mem_filter.mp hm).1).2
      rw [loc i x y hxy m ha hb, loc i x y hxy (M-m) (by omega) (by omega), sub_self]

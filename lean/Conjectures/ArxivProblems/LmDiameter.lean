import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Data.List.Infix
import Mathlib.Data.List.TakeDrop

/-
Problem: the sharp diameter question for linearly growing multiplicity,
Gupta and O'Bryant, arXiv:2605.14229, Problem 7.
Independent construction. Alternate the ends of each interval [b,M].
Reverse each odd-length row and append M+1, then finish by two constant
runs. The two-gap sums are monotone separately on each parity. This
bounds the number of even windows at a given level by a flat-run argument,
and odd windows by at most two per initial or terminal pair level.
-/

namespace LM16
open Finset

def step (g : ℕ → ℕ) (i : ℕ) : ℕ := g i + g (i+1)

structure Snake (H L N : ℕ) (g : ℕ → ℕ) : Prop where
  large : 8 ≤ H
  size : N = L + H - 1
  small : 2 * N ≤ H * H
  pos : ∀ i, 0 < g i
  upper : ∀ i, g i ≤ H
  pre : ∀ i, i ≤ L+1 → g i < H
  tail : ∀ i, L ≤ i → g i = if i < L + (H+1)/2 then H-1 else H
  low : ∀ i, H ≤ step g i
  core : ∀ i, i < L → step g i + 3 ≤ 2*H
  rise : ∀ i, step g i ≤ step g (i+2)
  sep : ∀ i j, i < L → j < L → step g i = step g j → i % 2 = j % 2
  cap : ∀ s, H ≤ s → s+3 ≤ 2*H →
    ((range L).filter (fun i => step g i = s)).card + s + 2 ≤ 2*H
  half : 2 * ((range L).filter (fun i => step g i = H)).card + 2 ≤ H
  gap : ∀ d, 0 < d → ((range N).filter (fun i => g i = d)).card < d
  high : 2 * ((range N).filter (fun i => g i = H)).card + 2 ≤ H

def mark (g : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range i, g j

def target (n : ℕ) : ℕ :=
  (((List.range n).flatMap (fun i => List.replicate (i+1) (i+2))).take (n-1)).sum
end LM16

namespace LM16
open Finset

variable {H L N : ℕ} {g : ℕ → ℕ}

def win (g : ℕ → ℕ) (i l : ℕ) := mark g (i+l) - mark g i

theorem mark_succ (g : ℕ → ℕ) (i : ℕ) : mark g (i+1) = mark g i + g i :=
  sum_range_succ g i

theorem mark_mono (g : ℕ → ℕ) : Monotone (mark g) :=
  monotone_nat_of_le_succ fun i => by rw [mark_succ]; omega

theorem Snake.strict (h : Snake H L N g) : StrictMono (mark g) :=
  strictMono_nat_of_lt_succ fun i => by rw [mark_succ]; exact Nat.lt_add_of_pos_right (h.pos i)

theorem win_eq (g : ℕ → ℕ) (i l : ℕ) :
    mark g (i+l) = mark g i + win g i l := by
  have := mark_mono g (show i ≤ i+l by omega)
  unfold win
  omega

theorem win_succ (g : ℕ → ℕ) (i l : ℕ) : win g i (l+1) = win g i l + g (i+l) := by
  have a := win_eq g i (l+1)
  rw [← add_assoc, mark_succ, win_eq] at a
  omega

theorem win_cons (g : ℕ → ℕ) (i l : ℕ) : win g i (l+1) = g i + win g (i+1) l := by
  have a := win_eq g i (l+1)
  rw [show i+(l+1)=i+1+l by omega, win_eq g (i+1) l, mark_succ] at a
  omega

theorem win_zero (g : ℕ → ℕ) (i : ℕ) : win g i 0 = 0 := by simp [win]

theorem win_one (g : ℕ → ℕ) (i : ℕ) : win g i 1 = g i := by
  rw [show 1=0+1 by decide, win_succ, win_zero, zero_add, add_zero]

theorem win_two (g : ℕ → ℕ) (i l : ℕ) : win g i (l+2) = win g i l + step g (i+l) := by
  rw [win_succ, win_succ, ← add_assoc i l 1, add_assoc]
  rfl

theorem slide (g : ℕ → ℕ) (i l : ℕ) :
    step g i + win g (i+2) l = win g i l + step g (i+l) := by
  rw [← win_two, win_cons, win_cons, ← add_assoc]
  rfl

theorem win_le (g : ℕ → ℕ) (i l a : ℕ)
    (hf : ∀ j, i ≤ j → j < i+l → g j ≤ a) : win g i l ≤ l*a := by
  induction l with
  | zero => rw [win_zero, zero_mul]
  | succ l ih =>
    rw [win_succ, Nat.succ_mul]
    exact Nat.add_le_add (ih fun j hj hj' => hf j hj (by omega)) (hf _ (by omega) (by omega))

theorem win_ge (g : ℕ → ℕ) (i l a : ℕ)
    (hf : ∀ j, i ≤ j → j < i+l → a ≤ g j) : l*a ≤ win g i l := by
  induction l with
  | zero => rw [win_zero, zero_mul]
  | succ l ih =>
    rw [win_succ, Nat.succ_mul]
    exact Nat.add_le_add (ih fun j hj hj' => hf j hj (by omega)) (hf _ (by omega) (by omega))

theorem along {f : ℕ → ℕ} {i j : ℕ} (ij : i ≤ j) (same : i % 2 = j % 2)
    (hf : ∀ a, i ≤ a → a < j → i % 2 = a % 2 → f a ≤ f (a+2)) : f i ≤ f j := by
  obtain ⟨t, rfl⟩ : ∃ t, j=i+2*t := ⟨(j-i)/2, by omega⟩
  clear ij same
  induction t with
  | zero => simp
  | succ t ih =>
    have h := ih (fun a ha ha' he => hf a ha (by omega) he)
    rw [show i+2*(t+1)=i+2*t+2 by omega]
    exact h.trans (hf _ (by omega) (by omega) (by omega))

theorem along_gt {f : ℕ → ℕ} {i j : ℕ} (ij : i < j) (same : i % 2 = j % 2)
    (hf : ∀ a, i ≤ a → a < j → i % 2 = a % 2 → f a < f (a+2)) : f i < f j :=
  (hf i le_rfl ij rfl).trans_le <|
    along (f := f) (by omega) (by omega) fun a ha ha' he => (hf a (by omega) ha' (by omega)).le

theorem along_lt {f : ℕ → ℕ} {i j : ℕ} (ij : i < j) (same : i % 2 = j % 2)
    (hf : ∀ a, i ≤ a → a < j → i % 2 = a % 2 → f (a+2) < f a) : f j < f i := by
  have h : ∀ a, i ≤ a → a < j → i % 2 = a % 2 → (a+2)+f (a+2) ≤ a + 1 + f a := by
    intro a ha hb he
    have := hf a ha hb he
    omega
  by_contra! H
  have h' := along (f := fun a => 2*f i + j - (a + 2*f a)) ij.le same
    (by
      intro a ha hb he
      have := h a ha hb he
      omega)
  omega

theorem Snake.step_mono (h : Snake H L N g) {i j : ℕ}
    (ij : i ≤ j) (same : i % 2 = j % 2) : step g i ≤ step g j :=
  along (f := step g) ij same fun a _ _ _ => h.rise a

theorem Snake.step_tail (h : Snake H L N g) (i : ℕ) (hi : L ≤ i) : 2*H ≤ step g i + 2 := by
  unfold step
  rw [h.tail i hi, h.tail (i+1) (by omega)]
  split_ifs <;> omega

theorem Snake.step_parity (h : Snake H L N g) {i j : ℕ}
    (hi : i < L) (e : step g i = step g j) : i % 2 = j % 2 := by
  by_cases hj : j < L
  · exact h.sep i j hi hj e
  have := h.step_tail j (by omega)
  have := h.core i hi
  omega

theorem Snake.win_pairs (h : Snake H L N g) (i k : ℕ) :
    k * step g i ≤ win g i (2*k) := by
  induction k with
  | zero => simp [win_zero]
  | succ k ih =>
    rw [Nat.succ_mul k, Nat.mul_succ 2 k, win_two]
    exact Nat.add_le_add ih (h.step_mono (by omega) (by omega))

theorem Snake.win_last (h : Snake H L N g) (i k j : ℕ)
    (same : i % 2 = j % 2) (bound : i+2*k ≤ j+2) :
    win g i (2*k) ≤ k*step g j := by
  induction k with
  | zero => simp [win_zero]
  | succ k ih =>
    rw [Nat.succ_mul k, Nat.mul_succ 2 k, win_two]
    exact Nat.add_le_add (ih (by omega)) (h.step_mono (by omega) (by omega))

theorem Snake.even_mono (h : Snake H L N g) (k : ℕ) {i j : ℕ}
    (ij : i ≤ j) (same : i % 2 = j % 2) : win g i (2*k) ≤ win g j (2*k) := by
  apply along (f := fun a => win g a (2*k)) ij same
  intro a _ _ _
  have := slide g a (2*k)
  have := h.step_mono (show a ≤ a+2*k by omega) (by omega)
  omega

end LM16

namespace LM16
open Finset

variable {H L N : ℕ} {g : ℕ → ℕ}

def coreW (g : ℕ → ℕ) (L d l : ℕ) := (range L).filter fun i => win g i l = d
def ev (g : ℕ → ℕ) (L d k : ℕ) := (coreW g L d (2*k)).card
def od (g : ℕ → ℕ) (L d k : ℕ) := (coreW g L d (2*k+1)).card
def block (g : ℕ → ℕ) (L d k : ℕ) := ev g L d k + od g L d k

theorem coreW_mem (g : ℕ → ℕ) (L d l i : ℕ) :
    i ∈ coreW g L d l ↔ i < L ∧ win g i l = d := by simp [coreW]

theorem cap_two (S : Finset ℕ) (P : ℕ → Prop)
    (h : ∀ i ∈ S, ∀ j ∈ S, i < j → P i ∧ ¬ P j) : S.card ≤ 2 := by
  classical
  have h1 : (S.filter P).card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    obtain ⟨ii,pi⟩ := mem_filter.mp hi
    obtain ⟨jj,pj⟩ := mem_filter.mp hj
    rcases lt_trichotomy i j with e|e|e
    · exact ((h i ii j jj e).2 pj).elim
    · exact e
    · exact ((h j jj i ii e).2 pi).elim
  have h2 : (S.filter (fun i => ¬ P i)).card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    obtain ⟨ii,pi⟩ := mem_filter.mp hi
    obtain ⟨jj,pj⟩ := mem_filter.mp hj
    rcases lt_trichotomy i j with e|e|e
    · exact (pi (h i ii j jj e).1).elim
    · exact e
    · exact (pj (h j jj i ii e).1).elim
  rw [← card_filter_add_card_filter_not P]
  exact Nat.add_le_add h1 h2

theorem count_levels (S : Finset ℕ) (f : ℕ → ℕ) (a b : ℕ)
    (hmem : ∀ i ∈ S, a ≤ f i ∧ f i ≤ b)
    (hf : ∀ t, (S.filter (fun i => f i = t)).card ≤ 2) :
    S.card ≤ 2 * (b+1-a) := by
  have e : S.filter (fun i => f i ∈ Icc a b) = S := filter_true_of_mem fun i hi =>
    mem_Icc.mpr (hmem i hi)
  have hh := sum_le_sum (s := Icc a b) fun t _ => hf t
  rw [sum_card_fiberwise_eq_card_filter, e, sum_const, nsmul_eq_mul, Nat.card_Icc, mul_comm] at hh
  exact hh

theorem Snake.odd_heads (h : Snake H L N g) (d k s : ℕ) :
    ((coreW g L d (2*k+1)).filter (fun i => step g i = s)).card ≤ 2 := by
  apply cap_two _ (fun i => step g (i+(2*k+1)) < s)
  intro i hi j hj lt
  simp only [mem_filter, coreW_mem] at hi hj
  obtain ⟨⟨il,wi⟩,pi⟩ := hi
  obtain ⟨⟨jl,wj⟩,pj⟩ := hj
  have eq := h.sep i j il jl (pi.trans pj.symm)
  have mid (a : ℕ) (ha : i ≤ a) (hb : a < j) (he : i % 2 = a % 2) : step g a = s := by
    have := h.step_mono ha he
    have := h.step_mono hb.le (by omega)
    omega
  have ne : step g (i+(2*k+1)) ≠ s := by
    intro hs
    have := h.step_parity il (pi.trans hs.symm)
    omega
  constructor
  · by_contra! h'
    have xx := along_gt (f := fun a => win g a (2*k+1)) lt eq (by
      intro a ha hb he
      have := mid a ha hb he
      have := slide g a (2*k+1)
      have := h.step_mono (show i+(2*k+1) ≤ a+(2*k+1) by omega) (by omega)
      omega)
    omega
  · intro h'
    have xx := along_lt (f := fun a => win g a (2*k+1)) lt eq (by
      intro a ha hb he
      have := mid a ha hb he
      have := slide g a (2*k+1)
      have := h.step_mono (show a+(2*k+1) ≤ j+(2*k+1) by omega) (by omega)
      omega)
    omega

theorem Snake.odd_ends (h : Snake H L N g) (d k s : ℕ) (hk : 0 < k) :
    (((coreW g L d (2*k+1)).filter (fun i => i+2*k-1 < L)).filter
      (fun i => step g (i+2*k-1) = s)).card ≤ 2 := by
  apply cap_two _ (fun i => step g i < s)
  intro i hi j hj lt
  simp only [mem_filter, coreW_mem] at hi hj
  obtain ⟨⟨⟨il,wi⟩,ei⟩,pi⟩ := hi
  obtain ⟨⟨⟨_,wj⟩,ej⟩,pj⟩ := hj
  have same := h.sep _ _ ei ej (pi.trans pj.symm)
  have eq : i % 2 = j % 2 := by omega
  have mid (a : ℕ) (ha : i ≤ a) (hb : a < j) (he : i % 2 = a % 2) :
      step g (a+(2*k+1)) = s := by
    have := h.step_mono (show i+2*k-1 ≤ a+(2*k+1) by omega) (by omega)
    have := h.step_mono (show a+(2*k+1) ≤ j+2*k-1 by omega) (by omega)
    omega
  have ne : step g i ≠ s := by
    intro hs
    have := h.step_parity il (hs.trans pi.symm)
    omega
  constructor
  · by_contra! h'
    have xx := along_lt (f := fun a => win g a (2*k+1)) lt eq (by
      intro a ha hb he
      have := mid a ha hb he
      have := slide g a (2*k+1)
      have := h.step_mono ha he
      omega)
    omega
  · intro h'
    have xx := along_gt (f := fun a => win g a (2*k+1)) lt eq (by
      intro a ha hb he
      have := mid a ha hb he
      have := slide g a (2*k+1)
      have := h.step_mono hb.le (by omega)
      omega)
    omega

end LM16

namespace LM16

theorem cost (H k d E O : ℕ) (hH : 8 ≤ H) (_hp : 1 ≤ k)
    (_hmax : 2*k ≤ H) (hd : k*H ≤ d) (ht : d < 2*k*H)
    (he : E ≤ 2 ∨ ∃ s, H ≤ s ∧ s+3 ≤ 2*H ∧ d = k*s ∧ E+s+1 ≤ 2*H)
    (ho : O ≤ 2*(H-2)) (hu : (k+1)*O ≤ 2*(d-k*H+k))
    (hz : k*H=d → 2*E+2 ≤ H ∧ O=0) :
    E+O ≤ 2*H ∧ (2 ≤ k → 2*(E+O) ≤ 2*H+(d-k*H)) := by
  by_cases hzero : k*H = d
  · obtain ⟨hE,hO⟩ := hz hzero
    exact ⟨by omega, fun _ => by omega⟩
  rcases he with hE | ⟨s,hs,hup,hsd,hE⟩
  · refine ⟨by omega, fun hk => ?_⟩
    by_cases hO : O ≤ 2
    · omega
    have hf : (k+1)*(O-2) + 2*(k+1) = (k+1)*O := by
      rw [mul_comm 2, ← Nat.mul_add, Nat.sub_add_cancel (by omega : 2 ≤ O)]
    have hb : (k+1)*(O-2) + 2 ≤ 2*(d-k*H) := by omega
    by_cases hk2 : k = 2
    · have hU : d - k*H < 2*H := by rw [hk2] at ht ⊢; omega
      have hh : 3*(O-2)+2 ≤ 2*(d-k*H) := by simpa only [hk2] using hb
      omega
    · have hm := Nat.mul_le_mul_right (O-2) (show 4 ≤ k+1 by omega)
      omega
  · let t := s-H
    have hst : H+t=s := by dsimp [t]; omega
    have hu_eq : d-k*H = k*t := by
      rw [hsd, ← hst, Nat.mul_add, Nat.add_sub_cancel_left]
    have hO : O ≤ 2*t+1 := by
      by_contra! hbad
      have hmul := Nat.mul_le_mul_left (k+1) (show 2*(t+1) ≤ O by omega)
      have hExpand : (k+1)*(2*(t+1))=2*(k*t+k)+2*(t+1) := by ring
      rw [hExpand] at hmul
      rw [hu_eq] at hu
      omega
    refine ⟨by omega, fun hk => ?_⟩
    have hm := Nat.mul_le_mul_right t hk
    omega


end LM16

namespace LM16
open Finset
open scoped BigOperators

private theorem sum_Icc_drop_last (B : ℕ → ℕ) (l r : ℕ) (hr : 1 ≤ r) (hl : l ≤ r) :
    (∑ k ∈ Icc l r, B k) = (∑ k ∈ Icc l (r-1), B k) + B r := by
  have h : l ≤ r-1+1 := by omega
  simpa only [Nat.sub_add_cancel hr] using (Finset.sum_Icc_succ_top h B)

private theorem sum_Icc_drop_first (B : ℕ → ℕ) (l r : ℕ) (hl : l ≤ r) :
    (∑ k ∈ Icc l r, B k) = B l + ∑ k ∈ Icc (l+1) r, B k := by
  classical
  have he : insert l (Icc (l+1) r) = Icc l r := Finset.insert_Icc_succ_left_eq_Icc hl
  rw [← he, Finset.sum_insert]
  simp

private theorem uniform_interval (H a l u : ℕ) (B : ℕ → ℕ)
    (hlo : a < 2*l) (hhi : u ≤ a)
    (hc : ∀ k : ℕ, 2*k > a → k ≤ a → B k ≤ 2*H) :
    (∑ k ∈ Icc l u, B k) ≤ (u+1-l)*(2*H) := by
  calc
    _ ≤ ∑ _ ∈ Icc l u, 2*H := Finset.sum_le_sum (fun k hk => by
      obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hk
      exact hc k (by omega) (by omega))
    _ = _ := by rw [Finset.sum_const, Nat.card_Icc, Nat.nsmul_eq_mul]

theorem grand (H a d T : ℕ) (B : ℕ → ℕ) (_hH : 8 ≤ H) (ha : 3 ≤ a)
    (hlo : a * H ≤ d) (_hhi : d < (a+1)*H) (ht : 2*T < H)
    (hc : ∀ k : ℕ, 2*k > a → k ≤ a →
      B k ≤ 2*H ∧ (2 ≤ k → 2*B k ≤ 2*H+(d-k*H)))
    (hx : ∀ r : ℕ, 2*r=a → B r ≤ H) :
    T + (∑ k ∈ Icc (max 1 ((a+1)/2)) a, B k) < d := by
  have hr1 : 1 ≤ (a+1)/2 := by omega
  rw [max_eq_right hr1]
  let r := (a+1)/2
  change T + (∑ k ∈ Icc r a, B k) < d
  have htop (k : ℕ) (h₁ : a < 2*k) (h₂ : k ≤ a) : B k ≤ 2*H := (hc k h₁ h₂).1
  have hsplit : (∑ k ∈ Icc r a, B k) =
      (∑ k ∈ Icc r (a-2), B k) + B (a-1) + B a := by
    rw [sum_Icc_drop_last B r a (by omega) (by omega),
        sum_Icc_drop_last B r (a-1) (by omega) (by omega),
        show a-1-1=a-2 by omega]
  have hlow : (∑ k ∈ Icc r (a-2), B k) ≤ (a-3)*H := by
    by_cases hev : a = 2*r
    · rw [sum_Icc_drop_first B r (a-2) (by omega)]
      have h := uniform_interval H a (r+1) (a-2) B (by omega) (by omega) htop
      have he : (a-2+1-(r+1))*(2*H) = (a-4)*H := by
        have hh : (a-2+1-(r+1))*2 = a-4 := by omega
        rw [← Nat.mul_assoc, hh]
      rw [he] at h
      calc
        _ ≤ H + (a-4)*H := Nat.add_le_add (hx r hev.symm) h
        _ = (1+(a-4))*H := by ring
        _ = _ := by rw [show 1+(a-4)=a-3 by omega]
    · have h := uniform_interval H a r (a-2) B (by omega) (by omega) htop
      have he : (a-2+1-r)*(2*H) = (a-3)*H := by
        have hh : (a-2+1-r)*2 = a-3 := by omega
        rw [← Nat.mul_assoc, hh]
      exact h.trans_eq he
  let v := d-a*H
  have hB := (hc a (by omega) (by omega)).2 (by omega)
  have hB' := (hc (a-1) (by omega) (by omega)).2 (by omega)
  have hde : d-(a-1)*H = H+v := by
    have hmul : (a-1)*H + H = a*H := by
      calc
        _ = ((a-1)+1)*H := by ring
        _ = _ := by rw [Nat.sub_add_cancel (show 1≤a by omega)]
    dsimp [v]
    omega
  rw [hde] at hB'
  have hb : T+B (a-1)+B a < 3*H+v := by omega
  have he : (a-3)*H + 3*H = a*H := by
    rw [← Nat.add_mul, Nat.sub_add_cancel ha]
  have hev : a*H+v=d := Nat.add_sub_of_le hlo
  rw [hsplit]
  omega


end LM16

namespace LM16
open Finset

variable {H L N : ℕ} {g : ℕ → ℕ}

theorem Snake.flat_even (h : Snake H L N g) (k d i j : ℕ) (hp : 0 < k)
    (lt : i < j) (same : i % 2 = j % 2)
    (wi : win g i (2*k) = d) (wj : win g j (2*k) = d) :
    d = k * step g i ∧ d = k * step g j := by
  have flat (a : ℕ) (lo : i ≤ a) (hi : a ≤ j) (eq : i % 2 = a % 2) :
      win g a (2*k) = d := by
    have := h.even_mono k lo eq
    have := h.even_mono k hi (by omega)
    omega
  constructor
  · have eq : step g (i+2*k) = step g i := by
      have := slide g i (2*k)
      have := flat (i+2) (by omega) (by omega) (by omega)
      omega
    have ub := h.win_last i k (i+2*k) (by omega) (by omega)
    rw [eq] at ub
    have lb := h.win_pairs i k
    omega
  · have eq : step g (j-2+2*k) = step g (j-2) := by
      have e := slide g (j-2) (2*k)
      rw [Nat.sub_add_cancel (show 2 ≤ j by omega)] at e
      have := flat (j-2) (by omega) (by omega) (by omega)
      omega
    have eq' : step g (j-2+2*k) = step g j := by
      have := h.step_mono (show j-2 ≤ j by omega) (by omega)
      have := h.step_mono (show j ≤ j-2+2*k by omega) (by omega)
      omega
    have ub := h.win_last j k (j-2+2*k) (by omega) (by omega)
    rw [eq'] at ub
    have lb := h.win_pairs j k
    omega

theorem Snake.ev_dichotomy (h : Snake H L N g) (k d : ℕ) (hp : 0 < k) :
    ev g L d k ≤ 2 ∨
      ∃ s, H ≤ s ∧ s+3 ≤ 2*H ∧ d = k*s ∧ ev g L d k + s + 1 ≤ 2*H := by
  let S := coreW g L d (2*k)
  have key (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) (eq : i % 2 = j % 2) :
      d = k * step g i := by
    obtain ⟨_,wi⟩ := (coreW_mem _ _ _ _ _).mp hi
    obtain ⟨_,wj⟩ := (coreW_mem _ _ _ _ _).mp hj
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact (h.flat_even k d i j hp lt eq wi wj).1
    · exact (h.flat_even k d j i hp gt eq.symm wj wi).2
  by_cases small : S.card ≤ 2
  · exact Or.inl small
  obtain ⟨a,ha,b,hb,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := S) (t := range 2) (f := fun i => i % 2)
    (by rw [card_range]; omega) (fun i _ => mem_range.mpr (Nat.mod_lt _ (by decide)))
  let s := step g a
  have he : d = k*s := key a b ha hb ne eq
  have hc : s+3 ≤ 2*H := h.core a ((coreW_mem _ _ _ _ _).mp ha).1
  have hs : H ≤ s := h.low _
  have bad (i : ℕ) (hi : i ∈ S) (hi' : step g i ≠ s) (j : ℕ) (hj : j ∈ S)
      (ne' : i ≠ j) : i % 2 ≠ j % 2 := by
    intro hh
    exact hi' (Nat.eq_of_mul_eq_mul_left hp ((key i j hi hj ne' hh).symm.trans he))
  have ex : (S.filter fun i => ¬ step g i = s).card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    obtain ⟨ii,pi⟩ := mem_filter.mp hi
    obtain ⟨jj,pj⟩ := mem_filter.mp hj
    by_contra ne'
    have ia := bad i ii pi a ha (by intro e; subst i; exact pi rfl)
    have ja := bad j jj pj a ha (by intro e; subst j; exact pj rfl)
    exact bad i ii pi j jj ne' (by omega)
  have good : (S.filter fun i => step g i = s).card ≤
      ((range L).filter fun i => step g i = s).card := by
    refine card_le_card fun i hi => ?_
    obtain ⟨ii,pi⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(mem_filter.mp ii).1,pi⟩
  refine Or.inr ⟨s,hs,hc,he,?_⟩
  have := h.cap s hs hc
  change S.card + s + 1 ≤ 2*H
  rw [← card_filter_add_card_filter_not (fun i => step g i = s)]
  omega

theorem Snake.ev_top (h : Snake H L N g) (k d : ℕ) (hp : 0 < k)
    (hd : 2*k*H ≤ d) : ev g L d k = 0 := by
  rw [ev, card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨il,wi⟩ := (coreW_mem _ _ _ _ _).mp hi
  have ht := h.pre i (by omega)
  rw [show 2*k=2*k-1+1 by omega, win_cons] at wi
  have hw := win_le g (i+1) (2*k-1) H (fun j _ _ => h.upper j)
  have he := Nat.succ_mul (2*k-1) H
  rw [Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ 2*k by omega)] at he
  omega

theorem Snake.ev_bottom (h : Snake H L N g) (k d : ℕ) (hp : 0 < k)
    (hd : k*H = d) : 2 * ev g L d k + 2 ≤ H := by
  have he : ev g L d k ≤ ((range L).filter fun i => step g i = H).card := by
    refine card_le_card fun i hi => ?_
    obtain ⟨il,wi⟩ := (coreW_mem _ _ _ _ _).mp hi
    have lb := h.win_pairs i k
    have ub := Nat.le_of_mul_le_mul_left (show k * step g i ≤ k * H by omega) hp
    exact mem_filter.mpr ⟨mem_range.mpr il,le_antisymm ub (h.low i)⟩
  have := h.half
  omega


theorem Snake.od_levels (h : Snake H L N g) (k d : ℕ) :
    od g L d k ≤ 2 * (H-2) := by
  have := h.large
  apply le_trans (count_levels (coreW g L d (2*k+1)) (step g) H (2*H-3) ?_ (h.odd_heads d k))
  · omega
  intro i hi
  have := h.core i ((coreW_mem _ _ _ _ _).mp hi).1
  exact ⟨h.low _,by omega⟩

theorem Snake.od_min (h : Snake H L N g) (k d i : ℕ)
    (hi : i ∈ coreW g L d (2*k+1)) :
    (k+1)*step g i + 1 ≤ d+H := by
  obtain ⟨il,wi⟩ := (coreW_mem _ _ _ _ _).mp hi
  have he : step g i + 1 ≤ H + g (i+2*k) := by
    by_cases lo : i+2*k < L
    · have hs := h.step_mono (show i ≤ i+2*k by omega) (by omega)
      have hu := h.pre (i+2*k+1) (by omega)
      change step g i ≤ g (i+2*k) + g (i+2*k+1) at hs
      omega
    · have hc := h.core i il
      rw [h.tail _ (by omega)]
      split <;> omega
  have hb := h.win_pairs i k
  rw [win_succ] at wi
  rw [Nat.succ_mul]
  omega

theorem Snake.od_weight (h : Snake H L N g) (k d : ℕ) :
    (k+1)*od g L d k ≤ 2*(d-k*H+k) := by
  let m := (d+H-1)/(k+1)
  have c : od g L d k ≤ 2*(m+1-H) := by
    refine count_levels _ (step g) H m ?_ (h.odd_heads d k)
    intro i hi
    have hs := h.od_min k d i hi
    exact ⟨h.low _, (Nat.le_div_iff_mul_le (by omega : 0 < k+1)).mpr (by rw [mul_comm]; omega)⟩
  by_cases hm : m < H
  · rw [show od g L d k = 0 by omega, mul_zero]; omega
  have hh := h.large
  have ha := Nat.mul_div_le (d+H-1) (k+1)
  change (k+1)*m ≤ d+H-1 at ha
  have hb := Nat.mul_le_mul_left (k+1) c
  rw [← mul_assoc (k+1) 2, mul_comm (k+1) 2, mul_assoc 2 (k+1), Nat.mul_sub (k+1), mul_add (k+1) m, mul_one, Nat.succ_mul k H] at hb
  omega

theorem Snake.od_bottom (h : Snake H L N g) (k d : ℕ) (hd : k*H = d) :
    od g L d k = 0 := by
  rw [od, card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro i hi
  have hs := h.od_min k d i hi
  have := Nat.mul_le_mul_left (k+1) (h.low i)
  rw [Nat.succ_mul k H] at this
  omega

theorem Snake.triples (h : Snake H L N g) (d : ℕ) :
    od g L d 1 ≤ 3*H-d-1 := by
  have hc := h.large
  have hh : od g L d 1 ≤ 2*((d+H-1)/2+1-(d+1-H)) := by
    refine count_levels _ (step g) (d+1-H) ((d+H-1)/2) ?_ (h.odd_heads d 1)
    intro i hi
    have hs := h.od_min 1 d i hi
    obtain ⟨il,wi⟩ := (coreW_mem _ _ _ _ _).mp hi
    have ht := h.pre (i+2) (by omega)
    rw [show 2*1+1=2+1 by decide, win_succ, show 2=0+2 by decide, win_two, win_zero, zero_add, add_zero, zero_add] at wi
    omega
  omega

theorem Snake.long_odd (h : Snake H L N g) (k d : ℕ) (hk : 2 ≤ k)
    (hh : 4*k ≤ H) (hd : 2*k*H ≤ d) : od g L d k ≤ H := by
  let S := coreW g L d (2*k+1)
  let p : ℕ → Prop := fun i => i+2*k-1 < L
  let m := (H-1)/k
  have head : (S.filter p).card ≤ 2*(m+1-3) := by
    refine count_levels _ (fun i => 2*H-step g (i+2*k-1)) 3 m ?_ ?_
    · intro i hi
      obtain ⟨ii,en⟩ := mem_filter.mp hi
      obtain ⟨il,wi⟩ := (coreW_mem _ _ _ _ _).mp ii
      have hs := h.core _ en
      have hu := h.pre i (by omega)
      have hl := h.win_last (i+1) k (i+2*k-1) (by omega) (by omega)
      rw [win_cons] at wi
      refine ⟨by omega, (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr ?_⟩
      rw [mul_comm _ k, Nat.mul_sub, ← mul_assoc, mul_comm k 2]
      omega
    · intro t
      apply le_trans _ (h.odd_ends d k (2*H-t) (by omega))
      refine card_le_card fun i hi => ?_
      obtain ⟨ii,eq⟩ := mem_filter.mp hi
      have hs := h.core _ (mem_filter.mp ii).2
      exact mem_filter.mpr ⟨ii, by omega⟩
  have rest : (S.filter (fun i => ¬p i)).card ≤ 2*k-1 := by
    apply le_trans (b := (Ico (L+1-2*k) L).card)
    · refine card_le_card fun i hi => ?_
      obtain ⟨ii,ne⟩ := mem_filter.mp hi
      have il := ((coreW_mem _ _ _ _ _).mp ii).1
      unfold p at ne
      exact mem_Ico.mpr ⟨by omega, il⟩
    · rw [Nat.card_Ico]; omega
  change S.card ≤ H
  rw [← card_filter_add_card_filter_not p]
  by_cases hm : m < 3
  · omega
  have mul : k*m ≤ H-1 := Nat.mul_div_le _ _
  have aux : 2*m + 2*k ≤ H+4 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
    have pos : 0 ≤ ((k:ℤ)-2) * (H-2*(k:ℤ)) := mul_nonneg (by omega) (by omega)
    have ml : k*m ≤ H := by omega
    zify at ml ⊢
    nlinarith
  omega


open scoped Classical

noncomputable def tailW (g : ℕ → ℕ) (L N d : ℕ) : Finset ℕ :=
  (Ico L N).filter fun i => ∃ l ∈ range (N+1), 2 ≤ l ∧ i+l ≤ N ∧ win g i l = d

theorem tailW_mem (g : ℕ → ℕ) (L N d i : ℕ) :
    i ∈ tailW g L N d ↔ L ≤ i ∧ ∃ l, 2 ≤ l ∧ i+l ≤ N ∧ win g i l = d := by
  simp only [tailW,mem_filter,mem_Ico,mem_range]
  constructor
  · rintro ⟨⟨il,_⟩,l,_,hl,hs,hw⟩
    exact ⟨il,l,hl,hs,hw⟩
  · rintro ⟨il,l,hl,hs,hw⟩
    exact ⟨⟨il,by omega⟩,l,by omega,hl,hs,hw⟩

theorem Snake.tail_exact (h : Snake H L N g) (i l : ℕ) (hi : L ≤ i) :
    win g i l + min l (L + (H+1)/2 - i) = l*H := by
  induction l with
  | zero => simp [win_zero]
  | succ l ih =>
    have := h.large
    rw [win_succ, h.tail _ (by omega), Nat.succ_mul]
    split <;> omega

theorem tail_separate {H l m : ℕ} (hl : l < m) (hm : m < H) : l*H + m < m*H := by
  have := Nat.mul_le_mul_right H (show l+1 ≤ m by omega)
  rw [Nat.succ_mul] at this
  omega

theorem Snake.tail_cost (h : Snake H L N g) (d : ℕ) :
    2 * (tailW g L N d).card < H := by
  have hl := h.large
  have hs := h.size
  by_cases hn : (tailW g L N d).Nonempty
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨xl,l,ll,lx,wx⟩ := (tailW_mem _ _ _ _ _).mp hx
    have xt := h.tail_exact x l xl
    let C := L + (H+1)/2
    have key (i : ℕ) (hi : i ∈ tailW g L N d) :
        L ≤ i ∧ i+l ≤ N ∧ d + min l (C-i) = l*H := by
      obtain ⟨il,m,ml,mi,wi⟩ := (tailW_mem _ _ _ _ _).mp hi
      have it := h.tail_exact i m il
      have eq : l = m := by
        rcases lt_trichotomy l m with lt|eq|gt
        · have := tail_separate lt (show m < H by omega)
          omega
        · exact eq
        · have := tail_separate gt (show l < H by omega)
          omega
      subst m
      exact ⟨il,mi,by rw [←wi];exact it⟩
    by_cases lo : d + l = l*H
    · have ub : (tailW g L N d).card ≤ (Ico L (C-1)).card := by
        refine card_le_card fun i hi => ?_
        have := key i hi
        exact mem_Ico.mpr (by omega)
      rw [Nat.card_Ico] at ub
      unfold C at ub
      omega
    by_cases up : d = l*H
    · have ub : (tailW g L N d).card ≤ (Ico C (N-1)).card := by
        refine card_le_card fun i hi => ?_
        have := key i hi
        exact mem_Ico.mpr (by omega)
      rw [Nat.card_Ico] at ub
      unfold C at ub
      omega
    have ub : (tailW g L N d).card ≤ 1 := by
      rw [card_le_one]
      intro i hi j hj
      have := key i hi
      have := key j hj
      omega
    omega
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]; omega

theorem Snake.no_tail (h : Snake H L N g) (d : ℕ)
    (hd : d+2 < 2*H ∨ 2*H < d ∧ d+3 < 3*H) : (tailW g L N d).card = 0 := by
  rw [card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨il,l,ll,_,wi⟩ := (tailW_mem _ _ _ _ _).mp hi
  have hl := h.large
  have ht := h.tail_exact i l il
  have lo := win_ge g i l (H-1) fun j hj _ => by rw [h.tail _ (by omega)]; split <;> omega
  by_cases eq : l = 2
  · subst l
    omega
  have := Nat.mul_le_mul_right (H-1) (show 3 ≤ l by omega)
  omega


noncomputable def starts (g : ℕ → ℕ) (N d : ℕ) : Finset ℕ :=
  (range N).filter fun i => ∃ l ∈ range (N+1), 0 < l ∧ i+l ≤ N ∧ win g i l = d

theorem start_mem (g : ℕ → ℕ) (N d i : ℕ) :
    i ∈ starts g N d ↔ ∃ l, 0 < l ∧ i+l ≤ N ∧ win g i l = d := by
  simp only [starts, mem_filter, mem_range]
  constructor
  · rintro ⟨_,l,_,hl,hs,hw⟩
    exact ⟨l,hl,hs,hw⟩
  · rintro ⟨l,hl,hs,hw⟩
    exact ⟨by omega,l,by omega,hl,hs,hw⟩

theorem win_pair (g : ℕ → ℕ) (i : ℕ) : win g i 2 = step g i := by
  rw [show 2=0+2 by decide, win_two, win_zero, zero_add, add_zero]

theorem Snake.strict_win (h : Snake H L N g) (i : ℕ) : StrictMono (win g i) := by
  apply strictMono_nat_of_lt_succ
  intro l
  rw [win_succ]
  exact Nat.lt_add_of_pos_right (h.pos _)

theorem Snake.short (h : Snake H L N g) (d : ℕ) (hp : 0 < d) (hs : d ≤ H) :
    (starts g N d).card < d := by
  have key (i : ℕ) (hi : i ∈ starts g N d) :
      i ∈ (range N).filter (fun i => g i = d) ∨
      d = H ∧ i ∈ (range L).filter (fun i => step g i = H) := by
    obtain ⟨l,hl,hn,hw⟩ := (start_mem _ _ _ _).mp hi
    by_cases one : l = 1
    · subst l
      rw [win_one] at hw
      exact Or.inl <| mem_filter.mpr ⟨mem_range.mpr (by omega), hw⟩
    have he := (h.strict_win i).monotone (show 2 ≤ l by omega)
    rw [win_pair] at he
    have := h.low i
    have il : i < L := by
      by_contra! hl'
      have := h.step_tail i hl'
      have := h.large
      omega
    exact Or.inr ⟨by omega, mem_filter.mpr ⟨mem_range.mpr il, by omega⟩⟩
  by_cases hd : d = H
  · subst d
    have sub : starts g N H ⊆
        ((range N).filter fun i => g i = H) ∪ ((range L).filter fun i => step g i = H) :=
      fun i hi => mem_union.mpr ((key i hi).imp_right And.right)
    have c := (card_le_card sub).trans (card_union_le _ _)
    have := h.half
    have := h.high
    omega
  · exact lt_of_le_of_lt (card_le_card (fun i hi => (key i hi).resolve_right fun e => hd e.1))
      (h.gap d hp)

def band (a : ℕ) := Icc (max 1 ((a+1)/2)) a

def coreB (g : ℕ → ℕ) (L d k : ℕ) :=
  coreW g L d (2*k) ∪ coreW g L d (2*k+1)

theorem Snake.core_index (h : Snake H L N g) (a d i l : ℕ) (il : i < L)
    (lo : a*H ≤ d) (hi : d < (a+1)*H) (hl : 2 ≤ l) (wi : win g i l = d) :
    ∃ k ∈ band a, i ∈ coreB g L d k := by
  let k := l/2
  have lt := (h.strict_win i).monotone (show 2*k ≤ l by omega)
  have lb := (Nat.mul_le_mul_left k (h.low i)).trans ((h.win_pairs i k).trans lt)
  have ka : k ≤ a := by
    by_contra! ne
    have := Nat.mul_le_mul_right H (show a+1 ≤ k by omega)
    omega
  have up := (h.strict_win i).monotone (show l ≤ 2*k+1 by omega)
  rw [win_cons] at up
  have ub := win_le g (i+1) (2*k) H (fun j _ _ => h.upper j)
  have si := h.pre i (by omega)
  have ak : a ≤ 2*k := by
    by_contra! ne
    have h' := Nat.mul_le_mul_right H (show 2*k+1 ≤ a by omega)
    rw [Nat.succ_mul] at h'
    omega
  refine ⟨k,mem_Icc.mpr ⟨by omega,ka⟩,mem_union.mpr ?_⟩
  simp only [coreW_mem]
  by_cases e : l = 2*k
  · exact Or.inl ⟨il,by rw [←e]; exact wi⟩
  · exact Or.inr ⟨il,by rw [←show l = 2*k+1 by omega]; exact wi⟩

theorem Snake.collect (h : Snake H L N g) (a d : ℕ) (hd : H < d)
    (lo : a*H ≤ d) (hi : d < (a+1)*H) :
    (starts g N d).card ≤ (tailW g L N d).card + ∑ k ∈ band a, block g L d k := by
  have sub : starts g N d ⊆ tailW g L N d ∪ (band a).biUnion (coreB g L d) := by
    intro i iin
    obtain ⟨l,hl,hn,hw⟩ := (start_mem _ _ _ _).mp iin
    have ll : 2 ≤ l := by
      by_contra! ne
      rw [show l = 1 by omega,win_one] at hw
      have := h.upper i
      omega
    rw [mem_union]
    by_cases il : i < L
    · exact Or.inr <| mem_biUnion.mpr (h.core_index a d i l il lo hi ll hw)
    · exact Or.inl <| (tailW_mem _ _ _ _ _).mpr ⟨by omega,l,ll,hn,hw⟩
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add le_rfl
  apply card_biUnion_le.trans
  exact sum_le_sum (fun k _ => card_union_le _ _)


theorem Snake.unit_cost (h : Snake H L N g) (k d : ℕ) (hp : 0 < k)
    (lo : k*H ≤ d) (hi : d < 2*k*H) (hn : d ≤ N) :
    block g L d k ≤ 2*H ∧ (2 ≤ k → 2 * block g L d k ≤ 2*H+(d-k*H)) := by
  have hH := h.large
  have hm : 2*k ≤ H := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < H by omega)
    rw [mul_assoc]
    have := h.small
    omega
  exact cost H k d _ _ hH hp hm lo hi (h.ev_dichotomy k d hp) (h.od_levels k d)
    (h.od_weight k d) (fun eq => ⟨h.ev_bottom k d hp eq,h.od_bottom k d eq⟩)

theorem Snake.one_case (h : Snake H L N g) (d : ℕ) (hd : H < d) (hi : d < 2*H) :
    (tailW g L N d).card + (∑ k ∈ band 1, block g L d k) < d := by
  have hb : band 1 = {1} := by decide
  rw [hb,sum_singleton,block]
  have hw := h.od_weight 1 d
  rw [one_mul] at hw
  have eq : ev g L d 1 = ((range L).filter (fun i => step g i = d)).card := by
    simp only [ev,coreW,mul_one,win_pair]
  rw [eq]
  have hH := h.large
  by_cases hh : d+2 < 2*H
  · have := h.cap d hd.le (by omega)
    have := h.no_tail d (Or.inl hh)
    omega
  have hz : ((range L).filter (fun i => step g i = d)).card = 0 := by
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro i hi'
    obtain ⟨il,eq'⟩ := mem_filter.mp hi'
    have := h.core i (mem_range.mp il)
    omega
  have := h.tail_cost d
  omega

theorem Snake.two_case (h : Snake H L N g) (d : ℕ) (lo : 2*H ≤ d)
    (hi : d < 3*H) (hn : d ≤ N) :
    (tailW g L N d).card + (∑ k ∈ band 2, block g L d k) < d := by
  have hb : band 2 = {1,2} := by decide
  rw [hb,sum_insert (by decide),sum_singleton,block,h.ev_top 1 d (by decide) (by omega)]
  have hH := h.large
  have := h.triples d
  have := h.tail_cost d
  by_cases he : 2*H = d
  · rw [block,h.od_bottom 2 d he]
    have := h.ev_bottom 2 d (by decide) he
    omega
  have := (h.unit_cost 2 d (by decide) lo (by omega) hn).2 le_rfl
  by_cases hh : d+3 < 3*H
  · have := h.no_tail d (Or.inr ⟨by omega,hh⟩)
    omega
  omega

theorem Snake.total (h : Snake H L N g) (d : ℕ) (hd : 0 < d) : (starts g N d).card < d := by
  by_cases hn : N < d
  · have sub : starts g N d ⊆ range N := by
      intro i hi
      obtain ⟨l,hl,hil,_⟩ := (start_mem _ _ _ _).mp hi
      exact mem_range.mpr (by omega)
    exact lt_of_le_of_lt ((card_le_card sub).trans (card_range N).le) hn
  by_cases hs : d ≤ H
  · exact h.short d hd hs
  have hH := h.large
  let a := d/H
  have lo : a*H ≤ d := Nat.div_mul_le_self _ _
  have hi : d < (a+1)*H := (Nat.div_lt_iff_lt_mul (by omega : 0 < H)).mp (by omega)
  have ha : 1 ≤ a := (Nat.le_div_iff_mul_le (by omega : 0 < H)).mpr (by omega)
  apply lt_of_le_of_lt (h.collect a d (by omega) lo hi)
  rcases eq_or_lt_of_le ha with he|hl
  · rw [←he] at hi ⊢
    exact h.one_case d (by omega) hi
  rcases eq_or_lt_of_le (show 2 ≤ a by omega) with he|hl'
  · rw [←he] at lo hi ⊢
    exact h.two_case d lo hi (by omega)
  apply grand H a d _ (block g L d) hH hl' lo hi (h.tail_cost d)
  · intro k hk ka
    exact h.unit_cost k d (by omega) ((Nat.mul_le_mul_right H ka).trans lo)
      (lt_of_lt_of_le hi (Nat.mul_le_mul_right H (by omega))) (by omega)
  · intro r hr
    have rt : 2*r*H ≤ d := by rw [hr]; exact lo
    have rh : 4*r ≤ H := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < H by omega)
      rw [show 4*r=2*(2*r) by omega, mul_assoc]
      have := h.small
      omega
    rw [block,h.ev_top r d (by omega) rt,zero_add]
    exact h.long_odd r d (by omega) rh rt

theorem Snake.finish (h : Snake H L N g) (n : ℕ) (hn : 1 ≤ n) (bound : n-1 ≤ N)
    (total : mark g (n-1) = target n) :
    ∃ A : Finset ℕ, 0 ∈ A ∧ A.card = n ∧
      (∀ d ∈ Icc 1 (A.sup id), (A.filter (fun x => x+d ∈ A)).card ≤ d-1) ∧
      A.sup id = target n := by
  let A := (range n).image (mark g)
  refine ⟨A, mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp [mark]⟩,
    (card_image_of_injective _ h.strict.injective).trans (card_range n), ?_, ?_⟩
  · intro d hd
    have dp := (mem_Icc.mp hd).1
    have sub : (A.filter fun x => x+d ∈ A) ⊆ (starts g N d).image (mark g) := by
      intro x hx
      obtain ⟨xi,xj⟩ := mem_filter.mp hx
      obtain ⟨i,ii,rfl⟩ := mem_image.mp xi
      obtain ⟨j,jj,eq⟩ := mem_image.mp xj
      have jn := mem_range.mp jj
      have ij : i < j := h.strict.lt_iff_lt.mp (by omega)
      refine mem_image.mpr ⟨i,(start_mem _ _ _ _).mpr ⟨j-i,by omega,by omega,?_⟩,rfl⟩
      rw [win, Nat.add_sub_of_le ij.le, eq, Nat.add_sub_cancel_left]
    have := (card_le_card sub).trans card_image_le
    have := h.total d dp
    omega
  · rw [←total]
    apply le_antisymm
    · refine Finset.sup_le_iff.mpr fun x hx => ?_
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have := mem_range.mp hi
      exact h.strict.monotone (by omega)
    · exact le_sup (f := id) (mem_image.mpr ⟨n-1,mem_range.mpr (by omega),rfl⟩)

end LM16

namespace LM16
open Finset

def u (M b : ℕ) := (M+2-b)/2

def row (M b x : ℕ) := if (M+2-b) % 2 = 1 then
  (if x % 2 = 0 then b+x/2 else M-x/2)
  else (if x % 2 = 0 then b+u M b-1-x/2 else M+2-u M b+x/2)

end LM16

namespace LM16
open Finset

def base (M : ℕ) := M*(M-1)/2 + M/2

def off (M b : ℕ) := base M - base (M+2-b)

theorem base_succ (t : ℕ) : base (t+1) = base t + 2*((t+1)/2) := by
  cases t with
  | zero => decide
  | succ t =>
    unfold base
    rw [Nat.add_sub_cancel, Nat.succ_sub_one]
    have eq : (t+1+1)*(t+1) = (t+1)*t + 2*(t+1) := by ring
    rw [eq]
    omega

theorem base_mono : Monotone base := monotone_nat_of_le_succ fun t => by rw [base_succ]; omega

theorem off_mono (M : ℕ) : Monotone (off M) := by
  intro b c bc
  exact Nat.sub_le_sub_left (base_mono (Nat.sub_le_sub_left bc (M+2))) (base M)

theorem off_two (M : ℕ) : off M 2 = 0 := by simp [off]

theorem off_end (M : ℕ) : off M (M+1) = base M := by
  rw [off, show M+2-(M+1)=1 by omega]
  have : base 1 = 0 := by decide
  rw [this,Nat.sub_zero]

theorem off_succ (M b : ℕ) (lo : 2 ≤ b) (hi : b ≤ M+1) :
    off M (b+1) = off M b + 2*u M b := by
  have key := base_succ (M+2-(b+1))
  rw [show M+2-(b+1)+1=M+2-b by omega] at key
  have hle := base_mono (show M+2-b ≤ M by omega)
  unfold off u
  omega

theorem off_even (M b : ℕ) (lo : 2 ≤ b) (hi : b ≤ M+1) : off M b % 2 = 0 := by
  induction b, lo using Nat.le_induction with
  | base => simp [off_two]
  | succ b hb ih => rw [off_succ M b hb (by omega)]; specialize ih (by omega); omega

theorem find_row_aux (M b i : ℕ) (lo : 2 ≤ b) (hi : b ≤ M+1) (il : i < off M b) :
    ∃ a, 2 ≤ a ∧ a < b ∧ off M a ≤ i ∧ i < off M (a+1) := by
  induction b, lo using Nat.le_induction with
  | base => rw [off_two] at il; omega
  | succ b hb ih =>
    by_cases h : i < off M b
    · obtain ⟨a,ha,ab,ai,ia⟩ := ih (by omega) h
      exact ⟨a,ha,by omega,ai,ia⟩
    exact ⟨b,hb,by omega,by omega,il⟩

theorem find_row (M i : ℕ) (hm : 6 ≤ M) (hi : i < base M) :
    ∃ b, 2 ≤ b ∧ b ≤ M ∧ off M b ≤ i ∧ i < off M (b+1) := by
  obtain ⟨b,hb,ub,bi,ib⟩ :=
    find_row_aux M (M+1) i (by omega) le_rfl (by rw [off_end]; exact hi)
  exact ⟨b,hb,by omega,bi,ib⟩

noncomputable def gaps (M i : ℕ) : ℕ := by
  classical
  exact if h : ∃ b, 2 ≤ b ∧ b ≤ M ∧ off M b ≤ i ∧ i < off M (b+1) then
    row M h.choose (i - off M h.choose)
  else if i < (base M - 1) + (M + 3)/2 then M+1 else M+2

theorem gaps_row (M b i : ℕ) (lb : 2 ≤ b) (ub : b ≤ M)
    (bi : off M b ≤ i) (ib : i < off M (b+1)) :
    gaps M i = row M b (i - off M b) := by
  let p : ℕ → Prop := fun a => 2 ≤ a ∧ a ≤ M ∧ off M a ≤ i ∧ i < off M (a+1)
  have he : ∃ a, p a := ⟨b, lb,ub,bi,ib⟩
  have same : he.choose = b := by
    obtain ⟨_,_,il,iu⟩ := he.choose_spec
    rcases lt_trichotomy he.choose b with lt|eq|gt
    · have := off_mono M (show he.choose+1 ≤ b by omega)
      omega
    · exact eq
    · have := off_mono M (show b+1 ≤ he.choose by omega)
      omega
  rw [gaps,dite_eq_left he,same]

theorem gaps_after (M i : ℕ) (hi : base M ≤ i) :
    gaps M i = if i < (base M - 1) + (M + 3)/2 then M+1 else M+2 := by
  rw [gaps,dite_eq_right]
  rintro ⟨b,_,ub,_,ib⟩
  have hh := off_mono M (show b+1 ≤ M+1 by omega)
  rw [off_end] at hh
  omega

theorem gaps_tail (M i : ℕ) (hm : 6 ≤ M) (hi : base M - 1 ≤ i) :
    gaps M i = if i < (base M - 1) + (M + 3)/2 then M+1 else M+2 := by
  by_cases ht : base M ≤ i
  · exact gaps_after M i ht
  have hu : u M M = 1 := by unfold u; omega
  have he := off_succ M M (by omega) (by omega)
  rw [off_end,hu] at he
  rw [gaps_row M M i (by omega) le_rfl (by omega) (by rw [off_end];omega),row,hu]
  split_ifs <;> omega

theorem gaps_bounds (M i : ℕ) (hm : 6 ≤ M) :
    0 < gaps M i ∧ gaps M i ≤ M+2 ∧ (i ≤ base M → gaps M i < M+2) := by
  by_cases h : i < base M
  · obtain ⟨b,lb,ub,bi,ib⟩ := find_row M i hm h
    rw [gaps_row M b i lb ub bi ib]
    rw [off_succ M b lb (by omega)] at ib
    unfold row u at *
    split_ifs <;> omega
  rw [gaps_after _ _ (by omega)]
  split <;> omega

end LM16

namespace LM16
open Finset

theorem row_inside (M b x : ℕ) (lb : 2 ≤ b) (ub : b ≤ M) (xx : x+1 < 2*u M b) :
    M+b ≤ row M b x + row M b (x+1) ∧
    row M b x + row M b (x+1) ≤ M+b+1 ∧
    (row M b x + row M b (x+1) + x) % 2 = 1 := by
  unfold row u at *
  split_ifs <;> omega

theorem row_cross (M b x : ℕ) (lb : 2 ≤ b) (ub : b+1 ≤ M) (xx : x+1 = 2*u M b) :
    M+(b+1) ≤ row M b x + row M (b+1) 0 ∧
    row M b x + row M (b+1) 0 ≤ M+(b+1)+1 ∧
    (row M b x + row M (b+1) 0 + x) % 2 = 1 := by
  unfold row u at *
  split_ifs <;> omega

theorem frame (M i : ℕ) (hm : 6 ≤ M) (hi : i < base M - 1) :
    ∃ b, 2 ≤ b ∧ b ≤ M ∧ off M b ≤ 2*((i+1)/2) ∧ 2*((i+1)/2) < off M (b+1) ∧
      M+b ≤ step (gaps M) i ∧ step (gaps M) i ≤ M+b+1 ∧ (step (gaps M) i + i) % 2 = 1 := by
  obtain ⟨b,lb,ub,bi,ib⟩ := find_row M i hm (by omega)
  have he := off_even M b lb (by omega)
  have ho := off_succ M b lb (by omega)
  rw [step,gaps_row M b i lb ub bi ib]
  by_cases within : i+1 < off M (b+1)
  · rw [gaps_row M b (i+1) lb ub (by omega) within,
        show i+1-off M b = (i-off M b)+1 by omega]
    obtain ⟨lb',ub',par⟩ := row_inside M b (i-off M b) lb ub (by omega)
    exact ⟨b,lb,ub,by omega,by omega,lb',ub',by omega⟩
  have bn : b+1 ≤ M := by
    by_contra! bad
    have := off_end M
    rw [show b = M by omega] at within
    omega
  have nb := off_succ M (b+1) (by omega) (by omega)
  have nu : 0 < u M (b+1) := by unfold u;omega
  rw [gaps_row M (b+1) (i+1) (by omega) bn (by omega) (by omega),
    show i+1-off M (b+1) = 0 by omega]
  obtain ⟨lb',ub',par⟩ := row_cross M b (i-off M b) lb bn (by omega)
  exact ⟨b+1,by omega,bn,by omega,by omega,lb',ub',by omega⟩

theorem frame_sep (M i j : ℕ) (hm : 6 ≤ M) (hi : i < base M - 1) (hj : j < base M - 1)
    (eq : step (gaps M) i = step (gaps M) j) : i % 2 = j % 2 := by
  obtain ⟨_,_,_,_,_,_,_,pi⟩ := frame M i hm hi
  obtain ⟨_,_,_,_,_,_,_,pj⟩ := frame M j hm hj
  omega

theorem frame_tail (M i : ℕ) (hm : 6 ≤ M) (hi : base M-1 ≤ i) :
    2*M+2 ≤ step (gaps M) i ∧ step (gaps M) i ≤ step (gaps M) (i+2) := by
  rw [step,step,gaps_tail M i hm hi,gaps_tail M (i+1) hm (by omega),
    gaps_tail M (i+2) hm (by omega),gaps_tail M (i+2+1) hm (by omega)]
  split_ifs <;> omega

theorem frame_rise (M i : ℕ) (hm : 6 ≤ M) : step (gaps M) i ≤ step (gaps M) (i+2) := by
  by_cases hi : i < base M-1
  · obtain ⟨b,_,ub,bi,_,_,up,par⟩ := frame M i hm hi
    by_cases hj : i+2 < base M-1
    · obtain ⟨c,_,_,_,jc,lo,_,par'⟩ := frame M (i+2) hm hj
      have bc : b ≤ c := by
        by_contra! h
        have := off_mono M (show c+1 ≤ b by omega)
        omega
      omega
    have := (frame_tail M (i+2) hm (by omega)).1
    omega
  · exact (frame_tail M i hm (by omega)).2

end LM16

namespace LM16
open Finset

theorem frame_count (M s t w : ℕ) (hm : 6 ≤ M)
    (hw : ∀ b : ℕ, 2 ≤ b → b ≤ M → M+b ≤ s → s ≤ M+b+1 → t ≤ b ∧ b+1 ≤ w) :
    ((range (base M - 1)).filter (fun i => step (gaps M) i = s)).card ≤
      off M w/2 - off M t/2 := by
  conv_rhs => rw [← Nat.card_Ico]
  apply card_le_card_of_injOn (fun i => (i+1)/2)
  · intro i hi
    obtain ⟨il,he⟩ := mem_filter.mp hi
    obtain ⟨b,lb,ub,bi,ib,lo,up,_⟩ := frame M i hm (mem_range.mp il)
    obtain ⟨tb,bw⟩ := hw b lb ub (by omega) (by omega)
    have := off_mono M tb
    have := off_mono M bw
    have := off_even M (b+1) (by omega) (by omega)
    change (i+1)/2 ∈ Ico (off M t/2) (off M w/2)
    exact mem_Ico.mpr (by omega)
  · intro i hi j hj eq
    obtain ⟨il,ei⟩ := mem_filter.mp hi
    obtain ⟨jl,ej⟩ := mem_filter.mp hj
    have := frame_sep M i j hm (mem_range.mp il) (mem_range.mp jl) (ei.trans ej.symm)
    change (i+1)/2 = (j+1)/2 at eq
    omega

theorem frame_half (M : ℕ) (hm : 6 ≤ M) :
    2 * ((range (base M - 1)).filter (fun i => step (gaps M) i = M+2)).card + 2 ≤ M+2 := by
  have hc := frame_count M (M+2) 2 3 hm (by intros;omega)
  have hs := off_succ M 2 le_rfl (by omega)
  unfold u at hs
  rw [off_two] at hc hs
  rw [Nat.add_sub_cancel] at hs
  change off M 3 = 0+2*(M/2) at hs
  omega

theorem frame_cap (M s : ℕ) (hm : 6 ≤ M) (lo : M+2 ≤ s) (hi : s+3 ≤ 2*(M+2)) :
    ((range (base M - 1)).filter (fun i => step (gaps M) i = s)).card + s + 2 ≤ 2*(M+2) := by
  rcases eq_or_lt_of_le lo with eq | lt
  · subst s
    have := frame_half M hm
    omega
  let b := s-M-1
  have hc := frame_count M s b (b+1+1) hm (by intros;omega)
  have h1 := off_succ M b (by omega) (by omega)
  have h2 := off_succ M (b+1) (by omega) (by omega)
  unfold u at h1 h2
  omega

theorem assemble (M : ℕ) (hm : 6 ≤ M)
    (hg : ∀ d, 0 < d → ((range (base M + M)).filter (fun i => gaps M i = d)).card < d)
    (hh : 2 * ((range (base M + M)).filter (fun i => gaps M i = M+2)).card + 2 ≤ M+2) :
    Snake (M+2) (base M - 1) (base M + M) (gaps M) := by
  have bl : 18 ≤ base M := base_mono hm
  refine {
    large := by omega
    size := by omega
    small := ?_
    pos := fun i => (gaps_bounds M i hm).1
    upper := fun i => (gaps_bounds M i hm).2.1
    pre := fun i hi => (gaps_bounds M i hm).2.2 (by omega)
    tail := ?_
    low := ?_
    core := ?_
    rise := fun i => frame_rise M i hm
    sep := fun i j => frame_sep M i j hm
    cap := fun s => frame_cap M s hm
    half := frame_half M hm
    gap := hg
    high := hh }
  · have h0 := Nat.mul_le_mul_left M (Nat.sub_le M 1)
    rw [show (M+2)*(M+2) = M*M+4*M+4 by ring,base]
    omega
  · intro i hi
    rw [gaps_tail M i hm hi]
    split_ifs <;> omega
  · intro i
    by_cases hi : i < base M-1
    · obtain ⟨_,_,_,_,_,lo,_,_⟩ := frame M i hm hi
      omega
    have := (frame_tail M i hm (by omega)).1
    omega
  · intro i hi
    obtain ⟨_,_,_,_,_,_,up,_⟩ := frame M i hm hi
    omega

end LM16

namespace LM16
open Finset
open scoped BigOperators

private theorem pair_range_sum (v : ℕ) (F : ℕ → ℕ) :
    (∑ x ∈ range (2*v), F x) = ∑ j ∈ range v, (F (2*j) + F (2*j+1)) := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [show 2*(v+1)=2*v+1+1 by omega, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    omega

private theorem joins_shifted (v b : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ range v, f (b+j)) + (∑ j ∈ range v, f (b+v+j)) =
      ∑ x ∈ Ico b (b+2*v), f x := by
  have h₁ : (∑ x ∈ Ico b (b+v), f x) = ∑ j ∈ range v, f (b+j) := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have h₂ : (∑ x ∈ Ico (b+v) (b+2*v), f x) = ∑ j ∈ range v, f (b+v+j) := by
    rw [sum_Ico_eq_sum_range, show b+2*v-(b+v)=v by omega]
  rw [← h₁, ← h₂, sum_Ico_consecutive _ (by omega) (by omega)]

theorem row_sum (M b : ℕ) (lb : 2 ≤ b) (ub : b ≤ M) (f : ℕ → ℕ) :
    (∑ x ∈ range (2*u M b), f (row M b x)) =
    (∑ d ∈ Icc b M, f d) + (if (M+2-b) % 2=1 then 0 else f (M+1)) := by
  let v := u M b
  have hv : v = (M+2-b)/2 := rfl
  change (∑ x ∈ range (2*v), f (row M b x)) = _
  rw [pair_range_sum, Finset.sum_add_distrib]
  have Par (j : ℕ) : (2*j) % 2=0 ∧ (2*j)/2=j ∧ (2*j+1) % 2≠0 ∧ (2*j+1)/2=j := by omega
  by_cases h : (M+2-b) % 2=1
  · rw [ite_eq_left h, add_zero]
    have hlen : b+2*v=M+1 := by omega
    have h₁ : (∑ j ∈ range v, f (row M b (2*j))) =
        ∑ j ∈ range v, f (b+j) := by
      apply sum_congr rfl
      intro j hj
      simp only [row, ite_eq_left h, ite_eq_left (Par j).1, (Par j).2.1]
    have h₂ : (∑ j ∈ range v, f (row M b (2*j+1))) =
        ∑ j ∈ range v, f (b+v+j) := by
      rw [← sum_range_reflect (fun j => f (b+v+j)) v]
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      simp only [row, ite_eq_left h, ite_eq_right (Par j).2.2.1, (Par j).2.2.2]
      congr 1
      omega
    rw [h₁, h₂, joins_shifted, hlen, Ico_add_one_right_eq_Icc]
  · rw [ite_eq_right h]
    have hlen : b+2*v=M+2 := by omega
    have h₁ : (∑ j ∈ range v, f (row M b (2*j))) =
        ∑ j ∈ range v, f (b+j) := by
      rw [← sum_range_reflect (fun j => f (b+j)) v]
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      simp only [row, ite_eq_right h, ite_eq_left (Par j).1, (Par j).2.1]
      change f (b+v-1-j) = _
      congr 1
      omega
    have h₂ : (∑ j ∈ range v, f (row M b (2*j+1))) =
        ∑ j ∈ range v, f (b+v+j) := by
      apply sum_congr rfl
      intro j hj
      simp only [row, ite_eq_right h, ite_eq_right (Par j).2.2.1, (Par j).2.2.2]
      change f (M+2-v+j) = _
      congr 1
      omega
    rw [h₁, h₂, joins_shifted, hlen, show M+2=(M+1)+1 by omega,
      sum_Ico_succ_top (show b≤M+1 by omega), Ico_add_one_right_eq_Icc]

private theorem bridge_forward (M C : ℕ) (hm : 1 ≤ M) :
    (∑ d ∈ Icc 2 M, (if d % 2=1 then 0 else C)) = (M/2)*C := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases hm' : 1 ≤ m
    · rw [sum_Icc_succ_top (show 2≤m+1 by omega), ih hm']
      by_cases he : (m+1) % 2=1
      · rw [ite_eq_left he, add_zero, show (m+1)/2=m/2 by omega]
      · rw [ite_eq_right he, show (m+1)/2=m/2+1 by omega, Nat.add_mul, one_mul]
    · have he : m=0 := by omega
      subst m
      simp

private theorem bridge_reverse (M C : ℕ) (hm : 1 ≤ M) :
    (∑ b ∈ Icc 2 M, (if (M+2-b) % 2=1 then 0 else C)) = (M/2)*C := by
  rw [← bridge_forward M C hm]
  refine Finset.sum_bij (fun b _ => M+2-b) ?_ ?_ ?_ ?_
  · intro b hb
    rw [mem_Icc] at hb ⊢
    omega
  · intro b₁ hb₁ b₂ hb₂ h
    rw [mem_Icc] at hb₁ hb₂
    omega
  · intro d hd
    rw [mem_Icc] at hd
    refine ⟨M+2-d, mem_Icc.mpr (by omega), by omega⟩
  · intro b hb
    rfl

private theorem nested_interval (M : ℕ) (f : ℕ → ℕ) :
    (∑ b ∈ Icc 2 M, ∑ d ∈ Icc b M, f d) =
      ∑ d ∈ Icc 2 M, (d-1)*f d := by
  classical
  have he (b : ℕ) (hb : b ∈ Icc 2 M) :
      Icc b M = (Icc 2 M).filter (fun d => b≤d) := by
    ext d
    rw [mem_filter, mem_Icc, mem_Icc]
    rw [mem_Icc] at hb
    omega
  calc
    _ = ∑ b ∈ Icc 2 M, ∑ d ∈ Icc 2 M, if b≤d then f d else 0 := by
      refine sum_congr rfl fun b hb => ?_
      rw [he b hb, sum_filter]
    _ = ∑ d ∈ Icc 2 M, ∑ b ∈ Icc 2 M, if b≤d then f d else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_filter]
      have hi : (Icc 2 M).filter (fun b => b≤d)=Icc 2 d := by
        ext b
        rw [mem_filter, mem_Icc, mem_Icc]
        rw [mem_Icc] at hd
        omega
      rw [hi, sum_const, Nat.nsmul_eq_mul, Nat.card_Icc, show d+1-2=d-1 by omega]

theorem triangle (M : ℕ) (hm : 6 ≤ M) (f : ℕ → ℕ) :
    (∑ b ∈ Icc 2 M, ∑ x ∈ range (2*u M b), f (row M b x)) =
    (∑ d ∈ Icc 2 M, (d-1)*f d) + (M/2)*f (M+1) := by
  calc
    _ = ∑ b ∈ Icc 2 M, ((∑ d ∈ Icc b M, f d) +
        (if (M+2-b) % 2=1 then 0 else f (M+1))) := by
      refine sum_congr rfl fun b hb => ?_
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hb
      exact row_sum M b h₁ h₂ f
    _ = _ := by rw [sum_add_distrib, nested_interval, bridge_reverse _ _ (by omega)]



end LM16

namespace LM16
open scoped BigOperators

private def sortedBlocks (m : ℕ) : List ℕ :=
  (List.range m).flatMap (fun i => List.replicate (i+1) (i+2))

private theorem blocks_succ (m : ℕ) :
    sortedBlocks (m+1) = sortedBlocks m ++ List.replicate (m+1) (m+2) := by
  simp [sortedBlocks, List.range_succ]

private theorem blocks_length_sum (m : ℕ) :
    (sortedBlocks m).length = ∑ i ∈ Finset.range m, (i+1) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [blocks_succ, List.length_append, List.length_replicate, ih,
                     Finset.sum_range_succ]

private theorem triangular_eq_sum {M : ℕ} (hm : 1 ≤ M) :
    M*(M-1)/2 = ∑ i ∈ Finset.range (M-1), (i+1) := by
  rw [← Finset.sum_range_id]
  have he : M = (M-1)+1 := by omega
  conv_lhs => rw [he]
  rw [Finset.sum_range_succ']
  simp

private theorem blocks_sum_shifted (m : ℕ) :
    (sortedBlocks m).sum = ∑ d ∈ Finset.Icc 2 (m+1), (d-1)*d := by
  induction m with
  | zero => simp [sortedBlocks]
  | succ m ih =>
    rw [blocks_succ, List.sum_append, List.sum_replicate_nat, ih,
        Finset.sum_Icc_succ_top (a := 2) (b := m+1) (by omega)]
    simp

theorem gap_prefix (n M : ℕ) (hm : 6 ≤ M)
    (h₁ : M*(M-1)/2 + M/2 ≤ n-1)
    (h₂ : n-1 ≤ M*(M-1)/2 + M/2 + M) :
    target n = (∑ d ∈ Finset.Icc 2 M, (d-1)*d) +
      (M+1)*min M (n-1-M*(M-1)/2) + (M+2)*(n-1-M*(M-1)/2-M) := by
  let T := M*(M-1)/2
  have hM : M ≤ T := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    exact Nat.mul_le_mul_left _ (by omega)
  have hn : M+1 ≤ n := by omega
  have hL : (sortedBlocks (M-1)).length = T := by
    rw [blocks_length_sum, ← triangular_eq_sum (by omega)]
  have hb : sortedBlocks (M+1) = sortedBlocks (M-1) ++
      List.replicate M (M+1) ++ List.replicate (M+1) (M+2) := by
    rw [blocks_succ]
    conv_lhs => lhs; rw [show M=(M-1)+1 by omega, blocks_succ]
    rw [show M-1+1=M by omega, show M-1+2=M+1 by omega]
  have hl : n-1 ≤ (sortedBlocks (M+1)).length := by
    rw [hb]
    simp only [List.length_append, List.length_replicate, hL]
    omega
  have hp := List.take_prefix (M+1) (List.range n)
  rw [List.take_range, min_eq_left hn] at hp
  obtain ⟨tail, ht⟩ := hp.flatMap (fun i => List.replicate (i+1) (i+2))
  change (sortedBlocks (M+1)) ++ tail = sortedBlocks n at ht
  change ((sortedBlocks n).take (n-1)).sum = _
  rw [← ht, List.take_append_of_le_length hl, hb, List.append_assoc, List.take_append,
    List.take_of_length_le (by rw [hL]; omega), hL, List.take_append,
    List.take_replicate, List.take_replicate, List.length_replicate]
  rw [List.sum_append, List.sum_append, List.sum_replicate_nat, List.sum_replicate_nat,
    blocks_sum_shifted, show M-1+1=M by omega, min_comm (n-1-T) M]
  have hh : min (n-1-T-M) (M+1) = n-1-T-M := by
    apply min_eq_left
    omega
  rw [hh, Nat.mul_comm (min M (n-1-T)), Nat.mul_comm (n-1-T-M)]
  simp only [T, Nat.add_assoc]

def rowLength (M : ℕ) : ℕ := (∑ i ∈ Finset.range (M-1), (i+1)) + M/2

theorem rowLength_succ_bounds {M : ℕ} (hM : 1 ≤ M) :
    rowLength M + M ≤ rowLength (M+1) ∧ rowLength (M+1) ≤ rowLength M + M + 1 := by
  unfold rowLength
  have he : M + 1 - 1 = (M - 1) + 1 := by omega
  rw [he, Finset.sum_range_succ]
  omega

theorem rowLength_cover (k : ℕ) (hk : 18 ≤ k) :
    ∃ M : ℕ, 6 ≤ M ∧ rowLength M ≤ k ∧ k ≤ rowLength M + M := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h0 : k < 18
    · have he : k+1 = 18 := by omega
      refine ⟨6, by decide, ?_, ?_⟩ <;> rw [he] <;> decide
    · obtain ⟨M,hM,hlo,hhi⟩ := ih (by omega)
      by_cases hf : k+1 ≤ rowLength M + M
      · exact ⟨M,hM,by omega,hf⟩
      · have hb := rowLength_succ_bounds (M := M) (by omega)
        exact ⟨M+1, by omega, by omega, by omega⟩

theorem select_H (n : ℕ) (hn : 19 ≤ n) :
    ∃ M : ℕ, 6 ≤ M ∧ M*(M-1)/2 + M/2 ≤ n-1 ∧
       n-1 ≤ M*(M-1)/2 + M/2 + M := by
  obtain ⟨M,hM,ha,hb⟩ := rowLength_cover (n-1) (by omega)
  have he : rowLength M = M*(M-1)/2 + M/2 := by
    unfold rowLength
    rw [triangular_eq_sum (show 1 ≤ M by omega)]
  exact ⟨M,hM,he ▸ ha,he ▸ hb⟩



end LM16

namespace LM16
open Finset
open scoped BigOperators

private theorem sum_gaps_to_off (M b : ℕ) (lb : 2 ≤ b) (ub : b ≤ M+1) (f : ℕ → ℕ) :
    (∑ i ∈ range (off M b), f (gaps M i)) =
      ∑ a ∈ Ico 2 b, ∑ j ∈ range (2*u M a), f (row M a j) := by
  induction b, lb using Nat.le_induction with
  | base => simp [off_two]
  | succ b hb ih =>
    rw [off_succ M b hb (by omega), sum_range_add, ih (by omega),
      sum_Ico_succ_top hb]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hJ := mem_range.mp hj
    rw [gaps_row M b (off M b+j) hb (by omega) (by omega)
      (by rw [off_succ M b hb (by omega)]; omega), Nat.add_sub_cancel_left]

private theorem sum_gaps_base (M : ℕ) (hm : 6 ≤ M) (f : ℕ → ℕ) :
    (∑ i ∈ range (base M), f (gaps M i)) =
      (∑ d ∈ Icc 2 M, (d-1)*f d) + (M/2)*f (M+1) := by
  have h := sum_gaps_to_off M (M+1) (by omega) le_rfl f
  rw [off_end, Ico_add_one_right_eq_Icc] at h
  exact h.trans (triangle M hm f)

private theorem sum_gaps_tail (M r : ℕ) (hm : 6 ≤ M) (f : ℕ → ℕ) :
    (∑ j ∈ range r, f (gaps M (base M+j))) =
      min r ((M+1)/2)*f (M+1) + (r-(M+1)/2)*f (M+2) := by
  let w := (M+1)/2
  let z := min r w
  have hz : z ≤ r := min_le_left _ _
  have hbase : 1 ≤ base M := by
    unfold base
    omega
  have hg (j : ℕ) : gaps M (base M+j) = if j<w then M+1 else M+2 := by
    rw [gaps_after (M := M) (base M+j) (by omega)]
    have he : base M-1+(M+3)/2=base M+w := by dsimp [w]; omega
    rw [he]
    simp
  have hr : z+(r-z)=r := Nat.add_sub_of_le hz
  conv_lhs => rw [← hr, sum_range_add]
  have h₁ : (∑ j ∈ range z, f (gaps M (base M+j))) = z*f (M+1) := by
    trans (range z).card * f (M+1)
    · apply sum_const_nat
      intro j hj
      have hj' := mem_range.mp hj
      rw [hg, ite_eq_left (show j<w from lt_of_lt_of_le hj' (min_le_right _ _))]
    · rw [card_range]
  have h₂ : (∑ j ∈ range (r-z), f (gaps M (base M+(z+j)))) = (r-z)*f (M+2) := by
    trans (range (r-z)).card * f (M+2)
    · apply sum_const_nat
      intro j hj
      have hj' := mem_range.mp hj
      rw [hg, ite_eq_right]
      dsimp [z]
      omega
    · rw [card_range]
  rw [h₁, h₂]
  change z*f (M+1)+(r-z)*f (M+2)=z*f (M+1)+(r-w)*f (M+2)
  have he : r-z=r-w := by dsimp [z]; omega
  rw [he]

private theorem sum_gaps_full (M : ℕ) (hm : 6 ≤ M) (f : ℕ → ℕ) :
    (∑ i ∈ range (base M+M), f (gaps M i)) =
      (∑ d ∈ Icc 2 M, (d-1)*f d) + M*f (M+1) + (M/2)*f (M+2) := by
  rw [sum_range_add, sum_gaps_base M hm, sum_gaps_tail M M hm,
      min_eq_right (show (M+1)/2 ≤ M by omega),
      show M-(M+1)/2=M/2 by omega]
  let S := ∑ d ∈ Icc 2 M, (d-1)*f d
  change (S+(M/2)*f (M+1)) + (((M+1)/2)*f (M+1)+(M/2)*f (M+2)) =
    S+M*f (M+1)+(M/2)*f (M+2)
  calc
    _ = S+(M/2+(M+1)/2)*f (M+1)+(M/2)*f (M+2) := by ring
    _ = _ := by rw [show M/2+(M+1)/2=M by omega]

private theorem gaps_card_eq (M d : ℕ) (hm : 6 ≤ M) :
    ((range (base M+M)).filter (fun i => gaps M i=d)).card =
      (if d ∈ Icc 2 M then d-1 else 0) +
        (if M+1=d then M else 0) +
          (if M+2=d then M/2 else 0) := by
  classical
  let f (k : ℕ) := if k=d then 1 else 0
  have h := sum_gaps_full M hm f
  change (∑ i ∈ range (base M+M), if gaps M i=d then 1 else 0) = _ at h
  rw [← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_one] at h
  simpa only [f, mul_ite, mul_one, mul_zero, sum_ite_eq'] using h

theorem gaps_gap (M d : ℕ) (hm : 6 ≤ M) (hd : 0 < d) :
    ((range (base M+M)).filter (fun i => gaps M i=d)).card < d := by
  rw [gaps_card_eq M d hm]
  simp only [mem_Icc]
  split_ifs <;> omega

theorem gaps_high (M : ℕ) (hm : 6 ≤ M) :
    2*((range (base M+M)).filter (fun i => gaps M i=M+2)).card+2 ≤ M+2 := by
  rw [gaps_card_eq M (M+2) hm]
  simp only [mem_Icc]
  split_ifs <;> omega

theorem gaps_mark (n M : ℕ) (hm : 6 ≤ M) (lo : base M ≤ n-1) (hi : n-1 ≤ base M+M) :
    mark (gaps M) (n-1) = target n := by
  let r := n-1-base M
  let x := n-1-M*(M-1)/2
  have hr : base M+r=n-1 := Nat.add_sub_of_le lo
  have hp := LM16.gap_prefix n M hm lo hi
  have h₁ := sum_gaps_base M hm id
  have h₂ := sum_gaps_tail M r hm id
  simp only [id_eq] at h₁ h₂
  unfold mark
  rw [← hr, sum_range_add, h₁, h₂, hp]
  have hX : M/2 ≤ x := by
    unfold base at lo
    dsimp [x]
    omega
  have hR : r=x-M/2 := by dsimp [r,x,base]; omega
  have hsplit : M/2+min r ((M+1)/2)=min M x := by
    by_cases hrw : r ≤ (M+1)/2
    · rw [min_eq_left hrw, min_eq_right (show x≤M by omega)]
      omega
    · rw [min_eq_right (show (M+1)/2≤r by omega), min_eq_left (show M≤x by omega)]
      omega
  have hend : r-(M+1)/2=x-M := by dsimp [r,x,base]; omega
  rw [hend]
  let S := ∑ d ∈ Icc 2 M, (d-1)*d
  change (S+(M/2)*(M+1)) + (min r ((M+1)/2)*(M+1)+(x-M)*(M+2)) =
    S+(M+1)*min M x+(M+2)*(x-M)
  calc
    _ = S+(M+1)*(M/2+min r ((M+1)/2))+(M+2)*(x-M) := by ring
    _ = _ := by rw [hsplit]




end LM16

namespace LM16

theorem small_rulers (n : ℕ) (hn : 1 ≤ n) (hs : n < 19) :
    ∃ A : Finset ℕ, 0 ∈ A ∧ A.card = n ∧
      (∀ d ∈ Finset.Icc 1 (A.sup id), (A.filter (fun x => x+d ∈ A)).card ≤ d-1) ∧
      A.sup id = (((List.range n).flatMap (fun i => List.replicate (i+1) (i+2))).take (n-1)).sum := by
  interval_cases n
  · refine ⟨{0}, ?_⟩
    decide +kernel
  · refine ⟨{0, 2}, ?_⟩
    decide +kernel
  · refine ⟨{0, 2, 5}, ?_⟩
    decide +kernel
  · refine ⟨{0, 2, 5, 8}, ?_⟩
    decide +kernel
  · refine ⟨{0, 2, 5, 8, 12}, ?_⟩
    decide +kernel
  · refine ⟨{0, 2, 5, 8, 12, 16}, ?_⟩
    decide +kernel
  · refine ⟨{0, 2, 5, 8, 12, 16, 20}, ?_⟩
    decide +kernel
  · refine ⟨{0, 2, 5, 8, 12, 16, 20, 25}, ?_⟩
    decide +kernel
  · refine ⟨{0, 2, 5, 8, 12, 16, 20, 25, 30}, ?_⟩
    decide +kernel
  · refine ⟨{0, 2, 5, 8, 12, 16, 20, 25, 30, 35}, ?_⟩
    decide +kernel
  · refine ⟨{0, 4, 8, 13, 16, 21, 23, 28, 33, 36, 40}, ?_⟩
    decide +kernel
  · refine ⟨{0, 2, 8, 12, 17, 21, 24, 29, 34, 38, 43, 46}, ?_⟩
    decide +kernel
  · refine ⟨{0, 5, 9, 14, 18, 20, 25, 31, 36, 39, 45, 49, 52}, ?_⟩
    decide +kernel
  · refine ⟨{0, 5, 7, 12, 18, 21, 27, 31, 36, 41, 47, 51, 55, 58}, ?_⟩
    decide +kernel
  · refine ⟨{0, 6, 10, 16, 21, 25, 31, 34, 38, 43, 48, 54, 57, 62, 64}, ?_⟩
    decide +kernel
  · refine ⟨{0, 3, 9, 14, 19, 25, 27, 32, 38, 42, 47, 53, 57, 60, 66, 70}, ?_⟩
    decide +kernel
  · refine ⟨{0, 6, 13, 19, 22, 27, 32, 35, 39, 45, 51, 55, 60, 66, 70, 75, 77}, ?_⟩
    decide +kernel
  · refine ⟨{0, 4, 8, 14, 19, 26, 30, 36, 39, 44, 46, 52, 57, 60, 66, 71, 78, 84}, ?_⟩
    decide +kernel


end LM16

theorem Conjectures.ArxivProblems.LmDiameter : (by
  classical
  exact
    ∀ n : ℕ, 1 ≤ n → ∃ A : Finset ℕ, 0 ∈ A ∧ A.card=n ∧ (∀ d ∈ Finset.Icc 1 (A.sup id), (A.filter (fun x => x+d ∈ A)).card ≤ d-1) ∧ A.sup id = (((List.range n).flatMap (fun i => List.replicate (i+1) (i+2))).take (n-1)).sum) := by
  intro n hn
  by_cases small : n < 19
  · exact LM16.small_rulers n hn small
  obtain ⟨M,hm,lo,hi⟩ := LM16.select_H n (by omega)
  have hs := LM16.assemble M hm (fun d => LM16.gaps_gap M d hm) (LM16.gaps_high M hm)
  exact hs.finish n hn hi (LM16.gaps_mark n M hm lo hi)

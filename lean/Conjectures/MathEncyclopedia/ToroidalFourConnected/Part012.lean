import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part003
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part004
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_DiscPairing
namespace GNW

namespace Pairing

variable {n : ℕ} (P : Pairing n)

 
def succ (i : Fin n) : Fin n := finRotate n i

 
def pred (i : Fin n) : Fin n := (finRotate n).symm i

lemma π_injective : Function.Injective P.π := fun i j h => by
  rw [← P.invol i, ← P.invol j, h]

 

lemma val_finRotate (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  rcases n with _ | n
  · exact i.elim0
  · rw [coe_finRotate]
    split_ifs with h
    · subst h; simp
    · have h1 : i.val ≠ n := fun e => h (Fin.ext (by simpa using e))
      have h2 := i.isLt
      rw [Nat.mod_eq_of_lt (by omega)]

lemma val_succ (i : Fin n) : (succ i).val = (i.val + 1) % n := val_finRotate i

lemma mod_succ_cases (x m : ℕ) (h : x < m) :
    ((x + 1) % m = x + 1 ∧ x + 1 < m) ∨ ((x + 1) % m = 0 ∧ x + 1 = m) := by
  by_cases h' : x + 1 < m
  · exact Or.inl ⟨Nat.mod_eq_of_lt h', h'⟩
  · have e : x + 1 = m := by omega
    exact Or.inr ⟨by rw [e, Nat.mod_self], e⟩

lemma val_succ_cases (i : Fin n) :
    ((succ i).val = i.val + 1 ∧ i.val + 1 < n) ∨ ((succ i).val = 0 ∧ i.val + 1 = n) := by
  rw [val_succ]; exact mod_succ_cases _ _ i.isLt

lemma succ_pred (i : Fin n) : succ (pred i) = i := Equiv.apply_symm_apply _ _

lemma val_pred_cases (i : Fin n) :
    ((pred i).val + 1 = i.val) ∨ ((pred i).val + 1 = n ∧ i.val = 0) := by
  have := val_succ_cases (pred i)
  rw [succ_pred] at this
  omega

lemma succ_mk {x : ℕ} (h : x + 1 < n) : succ (⟨x, by omega⟩ : Fin n) = ⟨x + 1, h⟩ := by
  apply Fin.ext
  have h' := val_succ_cases (⟨x, by omega⟩ : Fin n)
  dsimp only at h' ⊢
  omega

lemma pred_mk {x : ℕ} (h0 : 0 < x) (h : x < n) : pred (⟨x, h⟩ : Fin n) = ⟨x - 1, by omega⟩ := by
  apply Fin.ext
  have h' := val_pred_cases (⟨x, h⟩ : Fin n)
  dsimp only at h' ⊢
  omega

lemma pred_zero (h : 0 < n) : pred (⟨0, h⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
  apply Fin.ext
  have h' := val_pred_cases (⟨0, h⟩ : Fin n)
  dsimp only at h' ⊢
  omega

lemma val_rot (m : ℕ) (x : Fin n) : ((finRotate n ^ m) x).val = (x.val + m) % n := by
  induction m with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, val_finRotate, ih, Nat.mod_add_mod, Nat.add_assoc]

lemma rot_val_cases (k x : Fin n) :
    (((finRotate n ^ (k : ℕ)) x).val = x.val + k.val ∧ x.val + k.val < n) ∨
    (((finRotate n ^ (k : ℕ)) x).val + n = x.val + k.val ∧ n ≤ x.val + k.val) := by
  rw [val_rot]
  have := x.isLt
  have := k.isLt
  by_cases h : x.val + k.val < n
  · exact Or.inl ⟨Nat.mod_eq_of_lt h, h⟩
  · right
    have e : (x.val + k.val) % n = x.val + k.val - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

lemma rot_comm (m : ℕ) (x : Fin n) :
    (finRotate n ^ m) (finRotate n x) = finRotate n ((finRotate n ^ m) x) := by
  rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']

lemma rot_comm_symm (m : ℕ) (x : Fin n) :
    (finRotate n ^ m) ((finRotate n).symm x) = (finRotate n).symm ((finRotate n ^ m) x) := by
  rw [Equiv.eq_symm_apply, ← rot_comm, Equiv.apply_symm_apply]

 
lemma mem_leaves_iff (i : Fin n) : i ∈ P.leaves ↔ P.π i = i ∨ P.π i = succ i := by
  have e : P.π i = succ i ↔ (P.π i).val = (i.val + 1) % n := by rw [Fin.ext_iff, val_succ]
  rw [e]
  simp [leaves]

 
def PairPeel (i : Fin n) : Prop := P.π i = succ i ∧ P.π (pred i) = succ (succ i)

 
def SelfPeel (i : Fin n) : Prop := P.π i = i ∧ P.π (pred i) = succ i

 
def Peelable (i : Fin n) : Prop := P.PairPeel i ∨ P.SelfPeel i

 
def AllShort : Prop := ∀ i, P.π i = i ∨ P.π i = succ i ∨ succ (P.π i) = i

 
def rotate (k : Fin n) : Pairing n where
  π i := (finRotate n ^ (k : ℕ)).symm (P.π ((finRotate n ^ (k : ℕ)) i))
  invol i := by simp [P.invol]

lemma rotate_π (k i : Fin n) :
    (P.rotate k).π i = (finRotate n ^ (k : ℕ)).symm (P.π ((finRotate n ^ (k : ℕ)) i)) := rfl

lemma rotate_π_eq_iff (k i j : Fin n) :
    (P.rotate k).π i = j ↔ P.π ((finRotate n ^ (k : ℕ)) i) = (finRotate n ^ (k : ℕ)) j := by
  rw [rotate_π, Equiv.symm_apply_eq]

lemma rotate_noncrossing (k : Fin n) (h : P.NonCrossing) : (P.rotate k).NonCrossing := by
  intro a b hab hb hc
  have eA : P.π ((finRotate n ^ (k : ℕ)) a) = (finRotate n ^ (k : ℕ)) ((P.rotate k).π a) :=
    (P.rotate_π_eq_iff k a _).1 rfl
  have eB : P.π ((finRotate n ^ (k : ℕ)) b) = (finRotate n ^ (k : ℕ)) ((P.rotate k).π b) :=
    (P.rotate_π_eq_iff k b _).1 rfl
  have eC : P.π ((finRotate n ^ (k : ℕ)) ((P.rotate k).π a)) = (finRotate n ^ (k : ℕ)) a := by
    rw [← eA, P.invol]
  have eD : P.π ((finRotate n ^ (k : ℕ)) ((P.rotate k).π b)) = (finRotate n ^ (k : ℕ)) b := by
    rw [← eB, P.invol]
  rw [Fin.lt_def] at hab hb hc
  have hA := rot_val_cases k a
  have hB := rot_val_cases k b
  have hC := rot_val_cases k ((P.rotate k).π a)
  have hD := rot_val_cases k ((P.rotate k).π b)
  have key :
      (((finRotate n ^ (k : ℕ)) a).val < ((finRotate n ^ (k : ℕ)) b).val ∧ ((finRotate n ^ (k : ℕ)) b).val < ((finRotate n ^ (k : ℕ)) ((P.rotate k).π a)).val ∧
        ((finRotate n ^ (k : ℕ)) ((P.rotate k).π a)).val < ((finRotate n ^ (k : ℕ)) ((P.rotate k).π b)).val) ∨
      (((finRotate n ^ (k : ℕ)) ((P.rotate k).π b)).val < ((finRotate n ^ (k : ℕ)) a).val ∧ ((finRotate n ^ (k : ℕ)) a).val < ((finRotate n ^ (k : ℕ)) b).val ∧
        ((finRotate n ^ (k : ℕ)) b).val < ((finRotate n ^ (k : ℕ)) ((P.rotate k).π a)).val) ∨
      (((finRotate n ^ (k : ℕ)) ((P.rotate k).π a)).val < ((finRotate n ^ (k : ℕ)) ((P.rotate k).π b)).val ∧
        ((finRotate n ^ (k : ℕ)) ((P.rotate k).π b)).val < ((finRotate n ^ (k : ℕ)) a).val ∧ ((finRotate n ^ (k : ℕ)) a).val < ((finRotate n ^ (k : ℕ)) b).val) ∨
      (((finRotate n ^ (k : ℕ)) b).val < ((finRotate n ^ (k : ℕ)) ((P.rotate k).π a)).val ∧
        ((finRotate n ^ (k : ℕ)) ((P.rotate k).π a)).val < ((finRotate n ^ (k : ℕ)) ((P.rotate k).π b)).val ∧
        ((finRotate n ^ (k : ℕ)) ((P.rotate k).π b)).val < ((finRotate n ^ (k : ℕ)) a).val) := by
    omega
  rcases key with ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩
  · exact h ((finRotate n ^ (k : ℕ)) a) ((finRotate n ^ (k : ℕ)) b) x1 (by rw [Fin.lt_def, eA]; exact x2)
      (by rw [Fin.lt_def, eA, eB]; exact x3)
  · exact h ((finRotate n ^ (k : ℕ)) ((P.rotate k).π b)) ((finRotate n ^ (k : ℕ)) a) x1 (by rw [Fin.lt_def, eD]; exact x2)
      (by rw [Fin.lt_def, eD, eA]; exact x3)
  · exact h ((finRotate n ^ (k : ℕ)) ((P.rotate k).π a)) ((finRotate n ^ (k : ℕ)) ((P.rotate k).π b)) x1
      (by rw [Fin.lt_def, eC]; exact x2) (by rw [Fin.lt_def, eC, eD]; exact x3)
  · exact h ((finRotate n ^ (k : ℕ)) b) ((finRotate n ^ (k : ℕ)) ((P.rotate k).π a)) x1 (by rw [Fin.lt_def, eB]; exact x2)
      (by rw [Fin.lt_def, eB, eC]; exact x3)

lemma mem_rotate_leaves (k i : Fin n) :
    i ∈ (P.rotate k).leaves ↔ (finRotate n ^ (k : ℕ)) i ∈ P.leaves := by
  simp only [mem_leaves_iff, succ, rotate_π_eq_iff, rot_comm]

lemma rotate_leaves_card (k : Fin n) : (P.rotate k).leaves.card = P.leaves.card := by
  refine Finset.card_nbij' (fun i => (finRotate n ^ (k : ℕ)) i)
    (fun j => (finRotate n ^ (k : ℕ)).symm j) ?_ ?_ ?_ ?_
  · intro i hi
    exact (P.mem_rotate_leaves k i).1 hi
  · intro j hj
    have : (finRotate n ^ (k : ℕ)) ((finRotate n ^ (k : ℕ)).symm j) ∈ P.leaves := by
      rw [Equiv.apply_symm_apply]; exact hj
    exact (P.mem_rotate_leaves k _).2 this
  · intro i _
    simp
  · intro j _
    simp

lemma rotate_pairPeel (k i : Fin n) :
    (P.rotate k).PairPeel i ↔ P.PairPeel ((finRotate n ^ (k : ℕ)) i) := by
  simp only [PairPeel, succ, pred, rotate_π_eq_iff, rot_comm, rot_comm_symm]

lemma rotate_selfPeel (k i : Fin n) :
    (P.rotate k).SelfPeel i ↔ P.SelfPeel ((finRotate n ^ (k : ℕ)) i) := by
  simp only [SelfPeel, succ, pred, rotate_π_eq_iff, rot_comm, rot_comm_symm]

 



 
def v (x : ℕ) : ℕ := if h : x < n then (P.π ⟨x, h⟩).val else x

lemma v_mk {x : ℕ} (h : x < n) : P.v x = (P.π ⟨x, h⟩).val := by simp [v, h]

lemma v_fin (i : Fin n) : P.v i.val = (P.π i).val := P.v_mk i.isLt

lemma v_of_ge {x : ℕ} (h : n ≤ x) : P.v x = x := by simp [v, show ¬ x < n by omega]

lemma v_lt {x : ℕ} (h : x < n) : P.v x < n := by
  rw [P.v_mk h]; exact (P.π _).isLt

lemma v_v (x : ℕ) : P.v (P.v x) = x := by
  by_cases h : x < n
  · rw [P.v_mk h, P.v_fin, P.invol]
  · have e : P.v x = x := P.v_of_ge (by omega)
    rw [e, e]

lemma π_mk_eq_iff {x y : ℕ} (hx : x < n) (hy : y < n) :
    P.π ⟨x, hx⟩ = ⟨y, hy⟩ ↔ P.v x = y := by
  rw [P.v_mk hx, Fin.ext_iff]

lemma nc_v (hnc : P.NonCrossing) {a b : ℕ} (h1 : a < b) (h2 : b < P.v a) (h3 : P.v a < P.v b)
    (h4 : P.v b < n) : False := by
  have hb : b < n := by
    by_contra hb
    rw [P.v_of_ge (by omega)] at h4
    omega
  have ha : a < n := by omega
  have e1 := P.v_mk ha
  have e2 := P.v_mk hb
  exact hnc ⟨a, ha⟩ ⟨b, hb⟩ (show a < b from h1) (show b < (P.π ⟨a, ha⟩).val by omega)
    (show (P.π ⟨a, ha⟩).val < (P.π ⟨b, hb⟩).val by omega)

 
def Closed (l r : ℕ) : Prop := ∀ x, l ≤ x → x < r → l ≤ P.v x ∧ P.v x < r

 
def LinLeaf (l r x : ℕ) : Prop := l ≤ x ∧ x < r ∧ (P.v x = x ∨ P.v x = x + 1)

 
lemma inner_closed (hnc : P.NonCrossing) {l : ℕ} (_hl : l < P.v l) (hn : P.v l < n) :
    P.Closed (l + 1) (P.v l) := by
  intro x hx1 hx2
  have hvx : P.v x < n := P.v_lt (by omega)
  have hvvx := P.v_v x
  have hvvl := P.v_v l
  refine ⟨?_, ?_⟩
  · by_contra h
    rcases Nat.lt_or_ge (P.v x) l with h' | h'
    · exact P.nc_v hnc (a := P.v x) (b := l) h' (by rw [hvvx]; omega) (by rw [hvvx]; omega) hn
    · have e : P.v x = l := by omega
      have := congrArg P.v e
      rw [hvvx] at this
      omega
  · by_contra h
    rcases Nat.lt_or_ge (P.v l) (P.v x) with h' | h'
    · exact P.nc_v hnc (a := l) (b := x) (by omega) hx2 h' hvx
    · have e : P.v x = P.v l := by omega
      have := congrArg P.v e
      rw [hvvx, hvvl] at this
      omega

 
lemma rest_closed (hnc : P.NonCrossing) {l r : ℕ} (hcl : P.Closed l r) (hlr : l < r)
    (hr : r ≤ n) : P.Closed (P.v l + 1) r := by
  intro x hx1 hx2
  obtain ⟨hl1, hl2⟩ := hcl l le_rfl hlr
  obtain ⟨h1, h2⟩ := hcl x (by omega) hx2
  refine ⟨?_, h2⟩
  by_contra h
  have hvvx := P.v_v x
  have hvvl := P.v_v l
  rcases (show P.v x = l ∨ P.v x = P.v l ∨ (l < P.v x ∧ P.v x < P.v l) by omega) with
    e | e | ⟨e1, e2⟩
  · have := congrArg P.v e
    rw [hvvx] at this
    omega
  · have := congrArg P.v e
    rw [hvvx, hvvl] at this
    omega
  · have := P.inner_closed hnc (l := l) (by omega) (by omega) (P.v x) (by omega) e2
    rw [hvvx] at this
    omega

 
lemma exists_leaf (hnc : P.NonCrossing) :
    ∀ d l r, r - l = d → P.Closed l r → l < r → r ≤ n → ∃ x, P.LinLeaf l r x := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro l r hd hcl hlr hr
    obtain ⟨h1, h2⟩ := hcl l le_rfl hlr
    by_cases hp : P.v l ≤ l + 1
    · exact ⟨l, le_rfl, hlr, by omega⟩
    · obtain ⟨x, hx1, hx2, hx3⟩ := ih (P.v l - (l + 1)) (by omega) (l + 1) (P.v l) rfl
        (P.inner_closed hnc (by omega) (by omega)) (by omega) (by omega)
      exact ⟨x, by omega, by omega, hx3⟩

 

lemma peel_or_two (hnc : P.NonCrossing) :
    ∀ d l r, r - l = d → P.Closed l r → l < r → r ≤ n →
      (∃ x y, x ≠ y ∧ P.LinLeaf l r x ∧ P.LinLeaf l r y) ∨
      (r = l + 1 ∧ P.v l = l) ∨ (r = l + 2 ∧ P.v l = l + 1) ∨
      (∃ i, l < i ∧ ((P.v i = i ∧ P.v (i - 1) = i + 1 ∧ i + 1 < r) ∨
        (P.v i = i + 1 ∧ P.v (i - 1) = i + 2 ∧ i + 2 < r))) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro l r hd hcl hlr hr
    obtain ⟨h1, h2⟩ := hcl l le_rfl hlr
    by_cases hsplit : P.v l + 1 < r
    · left
      obtain ⟨x, hx1, hx2, hx3⟩ : ∃ x, l ≤ x ∧ x < P.v l + 1 ∧ (P.v x = x ∨ P.v x = x + 1) := by
        by_cases hp : P.v l ≤ l + 1
        · exact ⟨l, le_rfl, by omega, by omega⟩
        · obtain ⟨x, hx1, hx2, hx3⟩ := P.exists_leaf hnc _ (l + 1) (P.v l) rfl
            (P.inner_closed hnc (by omega) (by omega)) (by omega) (by omega)
          exact ⟨x, by omega, by omega, hx3⟩
      obtain ⟨y, hy1, hy2, hy3⟩ := P.exists_leaf hnc _ (P.v l + 1) r rfl
        (P.rest_closed hnc hcl hlr hr) hsplit hr
      exact ⟨x, y, by omega, ⟨hx1, by omega, hx3⟩, ⟨by omega, hy2, hy3⟩⟩
    · by_cases h0 : P.v l = l
      · right; left; exact ⟨by omega, h0⟩
      by_cases h1' : P.v l = l + 1
      · right; right; left; exact ⟨by omega, h1'⟩
      have hin := P.inner_closed hnc (l := l) (by omega) (by omega)
      rcases ih (P.v l - (l + 1)) (by omega) (l + 1) (P.v l) rfl hin (by omega) (by omega) with
        ⟨x, y, hxy, hx, hy⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨i, hi1, hi2⟩
      · left
        exact ⟨x, y, hxy, ⟨by have := hx.1; omega, by have := hx.2.1; omega, hx.2.2⟩,
          ⟨by have := hy.1; omega, by have := hy.2.1; omega, hy.2.2⟩⟩
      · right; right; right
        refine ⟨l + 1, by omega, Or.inl ⟨e2, ?_, by omega⟩⟩
        rw [Nat.add_sub_cancel]; omega
      · right; right; right
        refine ⟨l + 1, by omega, Or.inr ⟨e2, ?_, by omega⟩⟩
        rw [Nat.add_sub_cancel]; omega
      · right; right; right
        refine ⟨i, by omega, ?_⟩
        rcases hi2 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
        · exact Or.inl ⟨a1, a2, by omega⟩
        · exact Or.inr ⟨a1, a2, by omega⟩

lemma peel_self_lin {i : ℕ} (h0 : 0 < i) (h1 : i + 1 < n) (hv : P.v i = i)
    (hv' : P.v (i - 1) = i + 1) : P.Peelable ⟨i, by omega⟩ := by
  right
  refine ⟨(P.π_mk_eq_iff _ _).2 hv, ?_⟩
  rw [pred_mk h0, succ_mk h1, P.π_mk_eq_iff]
  exact hv'

lemma peel_pair_lin {i : ℕ} (h0 : 0 < i) (h2 : i + 2 < n) (hv : P.v i = i + 1)
    (hv' : P.v (i - 1) = i + 2) : P.Peelable ⟨i, by omega⟩ := by
  left
  refine ⟨?_, ?_⟩
  · rw [succ_mk (x := i) (by omega), P.π_mk_eq_iff]; exact hv
  · rw [pred_mk h0, succ_mk (x := i) (by omega), succ_mk (x := i + 1) (by omega), P.π_mk_eq_iff]
    exact hv'

lemma peel_self_zero (h1 : 1 < n) (hv : P.v 0 = 0) (hv' : P.v (n - 1) = 1) :
    P.Peelable ⟨0, by omega⟩ := by
  right
  refine ⟨(P.π_mk_eq_iff _ _).2 hv, ?_⟩
  rw [pred_zero, succ_mk (x := 0) (by omega), P.π_mk_eq_iff]
  exact hv'

lemma peel_pair_zero (h2 : 2 < n) (hv : P.v 0 = 1) (hv' : P.v (n - 1) = 2) :
    P.Peelable ⟨0, by omega⟩ := by
  left
  refine ⟨?_, ?_⟩
  · rw [succ_mk (x := 0) (by omega), P.π_mk_eq_iff]; exact hv
  · rw [pred_zero, succ_mk (x := 0) (by omega), succ_mk (x := 0 + 1) (by omega), P.π_mk_eq_iff]
    exact hv'

lemma mem_leaves_of_v {x : ℕ} (hx : x < n) (h : P.v x = x ∨ P.v x = x + 1) :
    (⟨x, hx⟩ : Fin n) ∈ P.leaves := by
  simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [P.v_mk hx] at h
  rcases h with h | h
  · left; exact Fin.ext h
  · right
    have : x + 1 < n := by have := (P.π ⟨x, hx⟩).isLt; omega
    rw [Nat.mod_eq_of_lt this]; exact h

 
lemma core_contra (hnc : P.NonCrossing) (hl : P.leaves.card ≤ 3) (hp : ∀ i, ¬ P.Peelable i)
    {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a + 3 ≤ n) (hva : P.v a = n - 1) : False := by
  have hvn : P.v (n - 1) = a := by rw [← hva, P.v_v]
  have hin : P.Closed (a + 1) (n - 1) := by
    have := P.inner_closed hnc (l := a) (by omega) (by omega)
    rwa [hva] at this
  have hout : P.Closed 0 a := by
    intro x _ hx
    refine ⟨Nat.zero_le _, ?_⟩
    by_contra h
    have hvvx := P.v_v x
    have hvx : P.v x < n := P.v_lt (by omega)
    rcases (show P.v x = a ∨ P.v x = n - 1 ∨ (a < P.v x ∧ P.v x < n - 1) by omega) with
      e | e | ⟨e1, e2⟩
    · have := congrArg P.v e
      rw [hvvx, hva] at this
      omega
    · have := congrArg P.v e
      rw [hvvx, hvn] at this
      omega
    · have := hin (P.v x) (by omega) e2
      rw [hvvx] at this
      omega
  have hI : ∃ x y, x ≠ y ∧ P.LinLeaf (a + 1) (n - 1) x ∧ P.LinLeaf (a + 1) (n - 1) y := by
    rcases P.peel_or_two hnc _ (a + 1) (n - 1) rfl hin (by omega) (by omega) with
      h | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨i, hi, h | h⟩
    · exact h
    · exact absurd (P.peel_self_lin (i := a + 1) (by omega) (by omega) e2
        (by rw [Nat.add_sub_cancel]; omega)) (hp _)
    · exact absurd (P.peel_pair_lin (i := a + 1) (by omega) (by omega) e2
        (by rw [Nat.add_sub_cancel]; omega)) (hp _)
    · exact absurd (P.peel_self_lin (by omega) (by omega) h.1 h.2.1) (hp _)
    · exact absurd (P.peel_pair_lin (by omega) (by omega) h.1 h.2.1) (hp _)
  have hO : ∃ x y, x ≠ y ∧ P.LinLeaf 0 a x ∧ P.LinLeaf 0 a y := by
    rcases P.peel_or_two hnc _ 0 a rfl hout (by omega) (by omega) with
      h | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨i, hi, h | h⟩
    · exact h
    · exact absurd (P.peel_self_zero (by omega) e2 (by omega)) (hp _)
    · exact absurd (P.peel_pair_zero (by omega) e2 (by omega)) (hp _)
    · exact absurd (P.peel_self_lin (by omega) (by omega) h.1 h.2.1) (hp _)
    · exact absurd (P.peel_pair_lin (by omega) (by omega) h.1 h.2.1) (hp _)
  obtain ⟨x1, y1, hxy1, ⟨hx1a, hx1b, hx1c⟩, ⟨hy1a, hy1b, hy1c⟩⟩ := hI
  obtain ⟨x2, y2, hxy2, ⟨hx2a, hx2b, hx2c⟩, ⟨hy2a, hy2b, hy2c⟩⟩ := hO
  have hS : ({⟨x1, by omega⟩, ⟨y1, by omega⟩, ⟨x2, by omega⟩, ⟨y2, by omega⟩} : Finset (Fin n)) ⊆
      P.leaves := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact P.mem_leaves_of_v _ hx1c
    · exact P.mem_leaves_of_v _ hy1c
    · exact P.mem_leaves_of_v _ hx2c
    · exact P.mem_leaves_of_v _ hy2c
  have hcard := Finset.card_le_card hS
  rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
    Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
    Finset.card_pair (by simp [Fin.ext_iff]; omega)] at hcard
  omega

 
theorem allShort_of_not_peelable (hnc : P.NonCrossing) (hl : P.leaves.card ≤ 3)
    (hp : ∀ i, ¬ P.Peelable i) : P.AllShort := by
  intro i0
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have hj := (P.π i0).isLt
  have hi := i0.isLt
  obtain ⟨k, hk⟩ : ∃ k : Fin n, ((P.π i0).val + 1 = n ∧ k.val = 0) ∨
      ((P.π i0).val + 1 < n ∧ k.val = (P.π i0).val + 1) := by
    by_cases h : (P.π i0).val + 1 = n
    · exact ⟨⟨0, by omega⟩, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨⟨(P.π i0).val + 1, by omega⟩, Or.inr ⟨by omega, rfl⟩⟩
  have hgl : (finRotate n ^ (k : ℕ)) ⟨n - 1, by omega⟩ = P.π i0 := by
    apply Fin.ext
    have := rot_val_cases k ⟨n - 1, by omega⟩
    dsimp only at this
    omega
  set a' := (finRotate n ^ (k : ℕ)).symm i0 with ha'
  have hga : (finRotate n ^ (k : ℕ)) a' = i0 := by rw [ha', Equiv.apply_symm_apply]
  have hQ : (P.rotate k).π a' = ⟨n - 1, by omega⟩ := by
    rw [rotate_π_eq_iff, hga, hgl]
  have hA := rot_val_cases k a'
  rw [hga] at hA
  have hsi := val_succ_cases i0
  have hsj := val_succ_cases (P.π i0)
  have ha'n := a'.isLt
  have hne1 : a'.val + 1 ≠ n := by
    intro e
    apply h1
    apply Fin.ext
    have := rot_val_cases k ⟨n - 1, by omega⟩
    dsimp only at this
    rw [hgl] at this
    omega
  have hne2 : a'.val + 2 ≠ n := by
    intro e
    apply h2
    apply Fin.ext
    have := rot_val_cases k ⟨n - 1, by omega⟩
    dsimp only at this
    rw [hgl] at this
    omega
  have hne3 : a'.val ≠ 0 := by
    intro e
    apply h3
    apply Fin.ext
    omega
  refine (P.rotate k).core_contra (a := a'.val) (P.rotate_noncrossing k hnc)
    (by rw [rotate_leaves_card]; exact hl) ?_ (by omega) (by omega) ?_
  · intro i hpi
    apply hp ((finRotate n ^ (k : ℕ)) i)
    rcases hpi with hpi | hpi
    · exact Or.inl ((P.rotate_pairPeel k i).1 hpi)
    · exact Or.inr ((P.rotate_selfPeel k i).1 hpi)
  · rw [(P.rotate k).v_fin, hQ]

 
lemma allShort_leaves (hs : P.AllShort) (i : Fin n) :
    (∃ j ∈ P.leaves, i = j ∨ i = succ j) := by
  rcases hs i with h | h | h
  · exact ⟨i, (P.mem_leaves_iff i).2 (Or.inl h), Or.inl rfl⟩
  · exact ⟨i, (P.mem_leaves_iff i).2 (Or.inr h), Or.inl rfl⟩
  · refine ⟨P.π i, (P.mem_leaves_iff _).2 (Or.inr ?_), Or.inr h.symm⟩
    rw [P.invol]; exact h.symm

end Pairing

 
def Pairing.dropPair {m : ℕ} (P : Pairing (m + 2))
    (h : P.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩) : Pairing m where
  π i := ⟨(P.π ⟨i, by omega⟩ : ℕ), by
    have h' : P.π ⟨m + 1, by omega⟩ = ⟨m, by omega⟩ := by rw [← h, P.invol]
    have hi := i.isLt
    have hlt := (P.π ⟨i, by omega⟩).isLt
    have hne1 : (P.π ⟨i, by omega⟩ : ℕ) ≠ m := by
      intro e
      have e2 : P.π ⟨i, by omega⟩ = ⟨m, by omega⟩ := Fin.ext e
      have := congrArg P.π e2
      rw [P.invol, h, Fin.ext_iff] at this
      dsimp only at this
      omega
    have hne2 : (P.π ⟨i, by omega⟩ : ℕ) ≠ m + 1 := by
      intro e
      have e2 : P.π ⟨i, by omega⟩ = ⟨m + 1, by omega⟩ := Fin.ext e
      have := congrArg P.π e2
      rw [P.invol, h', Fin.ext_iff] at this
      dsimp only at this
      omega
    omega⟩
  invol i := by
    apply Fin.ext
    show (P.π ⟨(P.π ⟨i, _⟩ : ℕ), _⟩ : ℕ) = i
    rw [Fin.eta, P.invol]

 
def Pairing.dropSelf {m : ℕ} (P : Pairing (m + 1))
    (h : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩) : Pairing m where
  π i := ⟨(P.π ⟨i, by omega⟩ : ℕ), by
    have hi := i.isLt
    have hlt := (P.π ⟨i, by omega⟩).isLt
    have hne1 : (P.π ⟨i, by omega⟩ : ℕ) ≠ m := by
      intro e
      have e2 : P.π ⟨i, by omega⟩ = ⟨m, by omega⟩ := Fin.ext e
      have := congrArg P.π e2
      rw [P.invol, h, Fin.ext_iff] at this
      dsimp only at this
      omega
    omega⟩
  invol i := by
    apply Fin.ext
    show (P.π ⟨(P.π ⟨i, _⟩ : ℕ), _⟩ : ℕ) = i
    rw [Fin.eta, P.invol]

namespace Pairing

lemma dropPair_π {m : ℕ} (P : Pairing (m + 2)) (h : P.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩)
    (i : Fin m) : ((P.dropPair h).π i : ℕ) = (P.π ⟨i, by omega⟩ : ℕ) := rfl

lemma dropSelf_π {m : ℕ} (P : Pairing (m + 1)) (h : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩)
    (i : Fin m) : ((P.dropSelf h).π i : ℕ) = (P.π ⟨i, by omega⟩ : ℕ) := rfl

lemma dropPair_noncrossing {m : ℕ} (P : Pairing (m + 2)) (h : P.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩)
    (hnc : P.NonCrossing) : (P.dropPair h).NonCrossing := by
  intro i j h1 h2 h3
  exact hnc ⟨i, by omega⟩ ⟨j, by omega⟩ h1 h2 h3

lemma dropSelf_noncrossing {m : ℕ} (P : Pairing (m + 1)) (h : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩)
    (hnc : P.NonCrossing) : (P.dropSelf h).NonCrossing := by
  intro i j h1 h2 h3
  exact hnc ⟨i, by omega⟩ ⟨j, by omega⟩ h1 h2 h3

 
lemma dropPair_leaves {m : ℕ} (hm : 2 ≤ m) (P : Pairing (m + 2))
    (h : P.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩) (h' : P.π ⟨m - 1, by omega⟩ = ⟨0, by omega⟩) :
    (P.dropPair h).leaves.card ≤ P.leaves.card ∧ (⟨m - 1, by omega⟩ : Fin m) ∈ (P.dropPair h).leaves := by
  have hv' : (P.π ⟨m - 1, by omega⟩ : ℕ) = 0 := by rw [h']
  have hvm : (P.π ⟨m, by omega⟩ : ℕ) = m + 1 := by rw [h]
  refine ⟨?_, ?_⟩
  · refine Finset.card_le_card_of_injOn
      (fun i : Fin m => if (i : ℕ) = m - 1 then (⟨m, by omega⟩ : Fin (m + 2)) else ⟨i, by omega⟩)
      ?_ ?_
    · intro i hi
      have hi' : i ∈ (P.dropPair h).leaves := hi
      show _ ∈ P.leaves
      simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] at hi' ⊢
      rw [dropPair_π] at hi'
      have hc1 := mod_succ_cases (i : ℕ) m i.isLt
      split_ifs with hi1
      · right
        dsimp only
        rw [hvm, Nat.mod_eq_of_lt (by omega)]
      · dsimp only
        have hc2 := mod_succ_cases (i : ℕ) (m + 2) (by omega)
        omega
    · intro i _ j _ hij
      simp only at hij
      apply Fin.ext
      split_ifs at hij with hi1 hj1 hj1 <;> rw [Fin.ext_iff] at hij <;> dsimp only at hij <;> omega
  · simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    right
    rw [dropPair_π]
    dsimp only
    rw [hv', show m - 1 + 1 = m by omega, Nat.mod_self]

 
lemma dropSelf_leaves {m : ℕ} (hm : 1 ≤ m) (P : Pairing (m + 1))
    (h : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩) (h' : P.π ⟨m - 1, by omega⟩ = ⟨0, by omega⟩) :
    (P.dropSelf h).leaves.card ≤ P.leaves.card ∧ (⟨m - 1, by omega⟩ : Fin m) ∈ (P.dropSelf h).leaves := by
  have hv' : (P.π ⟨m - 1, by omega⟩ : ℕ) = 0 := by rw [h']
  refine ⟨?_, ?_⟩
  · refine Finset.card_le_card_of_injOn
      (fun i : Fin m => if (i : ℕ) = m - 1 then (⟨m, by omega⟩ : Fin (m + 1)) else ⟨i, by omega⟩)
      ?_ ?_
    · intro i hi
      have hi' : i ∈ (P.dropSelf h).leaves := hi
      show _ ∈ P.leaves
      simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] at hi' ⊢
      rw [dropSelf_π] at hi'
      have hc1 := mod_succ_cases (i : ℕ) m i.isLt
      split_ifs with hi1
      · left
        rw [h]
      · dsimp only
        have hc2 := mod_succ_cases (i : ℕ) (m + 1) (by omega)
        omega
    · intro i _ j _ hij
      simp only at hij
      apply Fin.ext
      split_ifs at hij with hi1 hj1 hj1 <;> rw [Fin.ext_iff] at hij <;> dsimp only at hij <;> omega
  · simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    right
    rw [dropSelf_π]
    dsimp only
    rw [hv', show m - 1 + 1 = m by omega, Nat.mod_self]

 
lemma dropPair_mem_leaves {m : ℕ} (P : Pairing (m + 2))
    (h : P.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩) (i : Fin m) (hi : (i : ℕ) + 1 < m)
    (hl : (⟨i, by omega⟩ : Fin (m + 2)) ∈ P.leaves) : i ∈ (P.dropPair h).leaves := by
  simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] at hl ⊢
  rw [dropPair_π]
  rw [Nat.mod_eq_of_lt (by omega)] at hl
  rw [Nat.mod_eq_of_lt (by omega)]
  exact hl

lemma dropSelf_mem_leaves {m : ℕ} (P : Pairing (m + 1))
    (h : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩) (i : Fin m) (hi : (i : ℕ) + 1 < m)
    (hl : (⟨i, by omega⟩ : Fin (m + 1)) ∈ P.leaves) : i ∈ (P.dropSelf h).leaves := by
  simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] at hl ⊢
  rw [dropSelf_π]
  rw [Nat.mod_eq_of_lt (by omega)] at hl
  rw [Nat.mod_eq_of_lt (by omega)]
  exact hl

end Pairing

end GNW
end Source_DiscPairing

section Source_DiscBridgeSpans
open Classical

namespace GNW

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)

 
theorem spansFC_sameComp_unsel {F : Finset D} {v w : M.Vertex} (hv : v ≠ K.ω)
    (hs : ¬ K.Sel F v) (h : K.SameComp F v w) : w ≠ K.ω ∧ ¬ K.Sel F w := by
  induction h with
  | refl => exact ⟨hv, hs⟩
  | tail _ hst _ =>
    obtain ⟨d, hd, _, hhead, _, hc⟩ := hst
    exact ⟨hhead ▸ hd.2, hc⟩

 
theorem spansFC_reach_closed {α : Type*} {H : SimpleGraph α} (Q : α → Prop)
    (hQ : ∀ x y, H.Adj x y → Q x → Q y) {a b : α} (h : H.Reachable a b) (ha : Q a) : Q b := by
  obtain ⟨q⟩ := h
  revert ha
  induction q with
  | nil => exact id
  | cons hadj _ ih => exact fun ha => ih (hQ _ _ hadj ha)

 
theorem spans_of_fourConn_core {V0 : Type*} [Fintype V0] [DecidableEq V0] (G : SimpleGraph V0)
    (hG : G.IsKVertexConnected 4) (P : Pairing K.n) (F : Finset D) (hF : K.IsLinkage P F)
    (hT : K.IsTutte F) (p : M.Vertex → V0)
    (hcopy : ∀ v, v ≠ K.ω → ¬ K.Sel F v →
      (∀ w, w ≠ K.ω → p w = p v → w = v) ∧
      ∀ u, G.Adj (p v) u → ∃ d, M.vert d = v ∧ K.IsDiscDart d ∧ p (M.head d) = u)
    (hbig : ∀ v, v ≠ K.ω → ¬ K.Sel F v →
      4 ≤ ((Finset.univ : Finset V0).filter fun u => ∀ w, K.SameComp F v w → p w ≠ u).card) :
    K.Spans F := by
  intro v hvω
  by_contra hsel
  set Z : Set V0 := {u | ∃ w, K.SameComp F v w ∧ p w = u} with hZ
  set N : Set V0 := {u | u ∉ Z ∧ ∃ z ∈ Z, G.Adj z u} with hN
  have hNsub : N ⊆ p '' (K.attach F v) := by
    rintro u ⟨huZ, z, ⟨w, hw, rfl⟩, hadj⟩
    obtain ⟨hwω, hws⟩ := spansFC_sameComp_unsel K hvω hsel hw
    obtain ⟨d, hdv, hdd, hdu⟩ := (hcopy w hwω hws).2 u hadj
    by_cases hh : K.Sel F (M.head d)
    · exact ⟨M.head d, ⟨hh, w, d, hw, hdd, hdv, rfl⟩, hdu⟩
    · exfalso
      apply huZ
      exact ⟨M.head d, Relation.ReflTransGen.tail hw ⟨d, hdd, hdv, rfl, hws, hh⟩, hdu⟩
  have hNcard : N.encard ≤ 3 := by
    calc N.encard ≤ (p '' K.attach F v).encard := Set.encard_le_encard hNsub
      _ ≤ (K.attach F v).encard := Set.encard_image_le p _
      _ = ((K.attach F v).ncard : ℕ∞) := (Set.toFinite _).cast_ncard_eq.symm
      _ ≤ 3 := by exact_mod_cast hT v hvω hsel
  have h34 : (3 : ℕ∞) < ((4 : ℕ) : ℕ∞) := by
    exact_mod_cast (show (3 : ℕ) < 4 by norm_num)
  have hconn := hG.2 N (lt_of_le_of_lt hNcard h34)
  obtain ⟨u0, hu0Z, hu0N⟩ : ∃ u0, u0 ∉ Z ∧ u0 ∉ N := by
    by_contra hcon
    push_neg at hcon
    have h2 := hbig v hvω hsel
    set T := (Finset.univ : Finset V0).filter fun u => ∀ w, K.SameComp F v w → p w ≠ u with hTdef
    have hTsub : (↑T : Set V0) ⊆ N := by
      intro u hu
      apply hcon
      rintro ⟨w, hw, rfl⟩
      exact (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2 w hw rfl
    have h1 : (T.card : ℕ∞) ≤ 3 := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      exact (Set.encard_le_encard hTsub).trans hNcard
    have h3 : T.card ≤ 3 := by exact_mod_cast h1
    omega
  have hpvN : p v ∉ N := fun h => h.1 ⟨v, Relation.ReflTransGen.refl, rfl⟩
  have hreach := hconn.preconnected (⟨p v, hpvN⟩ : ↥Nᶜ) ⟨u0, hu0N⟩
  refine hu0Z (spansFC_reach_closed (H := G.induce Nᶜ) (fun x => x.1 ∈ Z) ?_ hreach
    ⟨v, Relation.ReflTransGen.refl, rfl⟩)
  intro x y hxy hx
  by_contra hy
  exact y.2 ⟨hy, x.1, hx, hxy⟩

end Disc

end GNW
end Source_DiscBridgeSpans

section Source_TorusSixLevelPath
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)

 

structure IsDPath (L : Finset D) (x y : M.Vertex) (m : ℕ) (e : ℕ → D) : Prop where
  pos : 0 < m
  mem : ∀ t < m, e t ∈ L
  start : M.vert (e 0) = x
  chain : ∀ t, t + 1 < m → M.head (e t) = M.vert (e (t + 1))
  stop : M.head (e (m - 1)) = y
  inj : ∀ s < m, ∀ t < m, M.vert (e s) = M.vert (e t) → s = t
  ne_y : ∀ t < m, M.vert (e t) ≠ y

variable {M}

 
private lemma dpath_trunc {L : Finset D} {x y : M.Vertex} {m : ℕ} {e : ℕ → D}
    (h : M.IsDPath L x y m e) {s : ℕ} (hs0 : 0 < s) (hs : s < m) :
    M.IsDPath L x (M.vert (e s)) s e where
  pos := hs0
  mem t ht := h.mem t (ht.trans hs)
  start := h.start
  chain t ht := h.chain t (ht.trans hs)
  stop := by
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simpa using h.chain s' hs
  inj a ha b hb hab := h.inj a (ha.trans hs) b (hb.trans hs) hab
  ne_y t ht heq := by
    have := h.inj t (ht.trans hs) s hs heq
    omega

 
private lemma dpath_snoc {L : Finset D} {x : M.Vertex} {m : ℕ} {e : ℕ → D} {d : D}
    (h : M.IsDPath L x (M.vert d) m e) (hd : d ∈ L) (hwv : M.head d ≠ M.vert d)
    (hw : ∀ t < m, M.vert (e t) ≠ M.head d) :
    M.IsDPath L x (M.head d) (m + 1) (fun t => if t < m then e t else d) where
  pos := Nat.succ_pos m
  mem t ht := by
    show (if t < m then e t else d) ∈ L
    split_ifs with h1
    · exact h.mem t h1
    · exact hd
  start := by
    show M.vert (if 0 < m then e 0 else d) = x
    rw [if_pos h.pos]; exact h.start
  chain t ht := by
    show M.head (if t < m then e t else d) = M.vert (if t + 1 < m then e (t + 1) else d)
    have htm : t < m := by omega
    rw [if_pos htm]
    by_cases h1 : t + 1 < m
    · rw [if_pos h1]; exact h.chain t h1
    · rw [if_neg h1]
      have h2 := h.stop
      rwa [show m - 1 = t by omega] at h2
  stop := by
    show M.head (if m + 1 - 1 < m then e (m + 1 - 1) else d) = M.head d
    rw [if_neg (by omega)]
  inj a ha b hb hab := by
    change M.vert (if a < m then e a else d) = M.vert (if b < m then e b else d) at hab
    by_cases h1 : a < m <;> by_cases h2 : b < m
    · rw [if_pos h1, if_pos h2] at hab; exact h.inj a h1 b h2 hab
    · rw [if_pos h1, if_neg h2] at hab; exact absurd hab (h.ne_y a h1)
    · rw [if_neg h1, if_pos h2] at hab; exact absurd hab.symm (h.ne_y b h2)
    · omega
  ne_y t ht := by
    show M.vert (if t < m then e t else d) ≠ M.head d
    split_ifs with h1
    · exact hw t h1
    · exact fun h' => hwv h'.symm

 
private lemma dpath_of_reach {L : Finset D} {x w : M.Vertex} (hw : M.FReach L x w) :
    w = x ∨ ∃ m e, M.IsDPath L x w m e := by
  induction hw with
  | refl => exact Or.inl rfl
  | tail _ hst ih =>
    obtain ⟨d, hd, rfl, rfl⟩ := hst
    by_cases hwx : M.head d = x
    · exact Or.inl hwx
    right
    rcases ih with hvx | ⟨m, e, hp⟩
    · exact ⟨1, fun _ => d,
        { pos := Nat.one_pos
          mem := fun _ _ => hd
          start := hvx
          chain := fun t ht => absurd ht (by omega)
          stop := rfl
          inj := fun s hs t ht _ => by omega
          ne_y := fun t _ heq => hwx (heq.symm.trans hvx) }⟩
    · by_cases hwv : M.head d = M.vert d
      · exact ⟨m, e, by rw [hwv]; exact hp⟩
      by_cases hex : ∃ s < m, M.vert (e s) = M.head d
      · obtain ⟨s, hs, hse⟩ := hex
        have hs0 : 0 < s := by
          rcases Nat.eq_zero_or_pos s with rfl | h0
          · exact absurd (hse.symm.trans hp.start) hwx
          · exact h0
        exact ⟨s, e, by rw [← hse]; exact dpath_trunc hp hs0 hs⟩
      · push_neg at hex
        exact ⟨m + 1, _, dpath_snoc hp hd hwv hex⟩

 
theorem exists_dpath {L : Finset D} {x y : M.Vertex} (hxy : x ≠ y)
    (hflow : ∀ v, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow L d =
      (if v = x then 1 else 0) - (if v = y then 1 else 0)) :
    ∃ m e, M.IsDPath L x y m e := by
  classical
  have hreach : M.FReach L x y := by
    by_contra hy
    have hxP : M.FReach L x x := Relation.ReflTransGen.refl
    have key : ∀ v, (if M.FReach L x v then
        ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow L d else 0) =
        (if v = x then 1 else 0) := by
      intro v
      rw [hflow v]
      by_cases hvx : v = x
      · subst hvx; simp [hxP, hxy]
      · by_cases hvy : v = y
        · subst hvy; simp [hy, hvx]
        · simp [hvx, hvy]
    have hS : ∑ v : M.Vertex, (if M.FReach L x v then
        ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow L d else 0) = 1 := by
      rw [Finset.sum_congr rfl (fun v _ => key v)]; simp
    have hS' : ∑ v : M.Vertex, (if M.FReach L x v then
        ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow L d else 0) =
        ∑ d, (if M.FReach L x (M.vert d) then M.flow L d else 0) := by
      rw [← Finset.sum_fiberwise Finset.univ M.vert
        (fun d => if M.FReach L x (M.vert d) then M.flow L d else 0)]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs with hv
      · refine Finset.sum_congr rfl fun d hd => ?_
        rw [(Finset.mem_filter.1 hd).2, if_pos hv]
      · symm; refine Finset.sum_eq_zero fun d hd => ?_
        rw [(Finset.mem_filter.1 hd).2, if_neg hv]
    have hle : ∑ d, (if M.FReach L x (M.vert d) then M.flow L d else 0) ≤ 0 := by
      have e1 : ∀ d, (if M.FReach L x (M.vert d) then M.flow L d else 0) =
          (if d ∈ L ∧ M.FReach L x (M.vert d) then (1 : ℤ) else 0) -
          (if M.α d ∈ L ∧ M.FReach L x (M.head (M.α d)) then 1 else 0) := by
        intro d
        have hh : M.head (M.α d) = M.vert d := by simp [CMap.head]
        rw [hh]
        by_cases h1 : d ∈ L <;> by_cases h2 : M.α d ∈ L <;>
          by_cases h3 : M.FReach L x (M.vert d) <;> simp [CMap.flow, h1, h2, h3]
      rw [Finset.sum_congr rfl (fun d _ => e1 d), Finset.sum_sub_distrib,
        Equiv.sum_comp M.α (fun d => if d ∈ L ∧ M.FReach L x (M.head d) then (1 : ℤ) else 0),
        sub_nonpos]
      refine Finset.sum_le_sum fun d _ => ?_
      by_cases h1 : d ∈ L ∧ M.FReach L x (M.vert d)
      · rw [if_pos h1, if_pos ⟨h1.1, h1.2.tail ⟨d, h1.1, rfl, rfl⟩⟩]
      · rw [if_neg h1]; split_ifs <;> norm_num
    rw [hS'] at hS
    linarith
  rcases dpath_of_reach hreach with h | h
  · exact absurd h.symm hxy
  · exact h

namespace IsDPath

variable {L : Finset D} {x y : M.Vertex} {m : ℕ} {e : ℕ → D}

 
lemma head_eq (h : M.IsDPath L x y m e) {t : ℕ} (ht : t < m) :
    M.head (e t) = if t + 1 < m then M.vert (e (t + 1)) else y := by
  split_ifs with h1
  · exact h.chain t h1
  · have : t = m - 1 := by omega
    rw [this]; exact h.stop

 
lemma e_inj (h : M.IsDPath L x y m e) {s t : ℕ} (hs : s < m) (ht : t < m) (hst : e s = e t) :
    s = t :=
  h.inj s hs t ht (by rw [hst])

 
lemma head_inj (h : M.IsDPath L x y m e) {s t : ℕ} (hs : s < m) (ht : t < m)
    (hst : M.head (e s) = M.head (e t)) : s = t := by
  rw [h.head_eq hs, h.head_eq ht] at hst
  by_cases h1 : s + 1 < m <;> by_cases h2 : t + 1 < m
  · rw [if_pos h1, if_pos h2] at hst
    have := h.inj _ h1 _ h2 hst
    omega
  · rw [if_pos h1, if_neg h2] at hst; exact absurd hst (h.ne_y _ h1)
  · rw [if_neg h1, if_pos h2] at hst; exact absurd hst.symm (h.ne_y _ h2)
  · omega

 
lemma head_ne_x (h : M.IsDPath L x y m e) {t : ℕ} (ht : t < m) : M.head (e t) ≠ x := by
  intro hx
  rw [h.head_eq ht] at hx
  split_ifs at hx with h1
  · have := h.inj _ h1 0 h.pos (hx.trans h.start.symm)
    omega
  · exact h.ne_y 0 h.pos (h.start.trans hx.symm)

 
lemma vert_eq_x_iff (h : M.IsDPath L x y m e) {t : ℕ} (ht : t < m) : M.vert (e t) = x ↔ t = 0 := by
  constructor
  · intro hx; exact h.inj t ht 0 h.pos (hx.trans h.start.symm)
  · rintro rfl; exact h.start

 
lemma head_eq_y_iff (h : M.IsDPath L x y m e) {t : ℕ} (ht : t < m) : M.head (e t) = y ↔ t + 1 = m := by
  rw [h.head_eq ht]
  split_ifs with h1
  · exact ⟨fun hy => absurd hy (h.ne_y _ h1), fun h2 => by omega⟩
  · exact ⟨fun _ => by omega, fun _ => rfl⟩

end IsDPath

end GNW.CMap
end Source_TorusSixLevelPath

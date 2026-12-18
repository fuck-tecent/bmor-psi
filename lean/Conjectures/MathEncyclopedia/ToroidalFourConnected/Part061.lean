import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part009
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part059
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part060
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusCylDiscSeq
open Equiv Function Fin.NatCast


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylArc

 

lemma val_natCast_le {m a : ℕ} (ha : a ≤ m) : ((a : Fin (m + 1)) : ℕ) = a :=
  Fin.val_cast_of_lt (by omega)

lemma fin_natCast_inj {m a b : ℕ} (ha : a ≤ m) (hb : b ≤ m)
    (h : (a : Fin (m + 1)) = (b : Fin (m + 1))) : a = b := by
  have h' := congrArg Fin.val h
  rwa [val_natCast_le ha, val_natCast_le hb] at h'

lemma fin_natCast_eq_last_iff {m a : ℕ} (ha : a ≤ m) : (a : Fin (m + 1)) = Fin.last m ↔ a = m := by
  rw [Fin.ext_iff, val_natCast_le ha, Fin.val_last]

lemma fin_natCast_eq_zero_iff {m a : ℕ} (ha : a ≤ m) : (a : Fin (m + 1)) = 0 ↔ a = 0 := by
  rw [Fin.ext_iff, val_natCast_le ha, Fin.val_zero]

variable (CA : CylArc S)

 

lemma arith : CA.N = 2 * (CA.m + 1) + CA.lenL + CA.lenR ∧ CA.lenL + CA.eS = n + 1 ∧
    CA.lenR + CA.eE = n + 1 ∧ CA.eS ≤ 1 ∧ CA.eE ≤ 1 ∧ CA.Kk = CA.lenL + (CA.m + 1 - CA.eE) := by
  have h1 := CA.eS_le
  have h2 := CA.eE_le
  refine ⟨rfl, ?_, ?_, h1, h2, rfl⟩
  · unfold lenL; omega
  · unfold lenR; omega

theorem N_eq : CA.N = 2 * CA.Kk + CA.eE + CA.eS := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  omega

 

lemma w_outC_nat {s : ℕ} (hs : s ≤ CA.m) : CA.w s = CA.arc.outC (s : Fin (CA.m + 1)) := by
  unfold w; rw [ite_eq_left hs]

lemma w_outC_fin {s : ℕ} {k : Fin (CA.m + 1)} (hk : s = k.val) : CA.w s = CA.arc.outC k := by
  have := k.isLt
  have hs : s ≤ CA.m := by omega
  rw [CA.w_outC_nat hs]
  congr 1
  apply Fin.ext
  rw [val_natCast_le hs]
  exact hk

lemma w_holeR {s t : ℕ} (h1 : CA.m < s) (h2 : s ≤ CA.m + CA.lenR)
    (ht : CA.m + CA.lenR - s + CA.eE = t) : CA.w s = S.holeC (!CA.oL) CA.pR t := by
  have c1 : ¬ s ≤ CA.m := by omega
  unfold w; rw [ite_eq_right c1, ite_eq_left h2, ht]

lemma w_inC_nat {s k : ℕ} (h1 : CA.m + CA.lenR < s) (h2 : s ≤ 2 * CA.m + 1 + CA.lenR)
    (hk : 2 * CA.m + 1 + CA.lenR - s = k) : CA.w s = CA.arc.inC (k : Fin (CA.m + 1)) := by
  have c1 : ¬ s ≤ CA.m := by omega
  have c2 : ¬ s ≤ CA.m + CA.lenR := by omega
  unfold w; rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left h2, hk]

lemma w_inC_fin {s : ℕ} {k : Fin (CA.m + 1)} (h1 : CA.m + CA.lenR < s)
    (h2 : s ≤ 2 * CA.m + 1 + CA.lenR) (hk : 2 * CA.m + 1 + CA.lenR - s = k.val) :
    CA.w s = CA.arc.inC k := by
  have := k.isLt
  have hk' : k.val ≤ CA.m := by omega
  rw [CA.w_inC_nat h1 h2 hk]
  congr 1
  apply Fin.ext
  rw [val_natCast_le hk']

lemma w_holeL {s t : ℕ} (h1 : 2 * CA.m + 1 + CA.lenR < s) (ht : CA.N - 1 - s + CA.eS = t) :
    CA.w s = S.holeC CA.oL CA.pL t := by
  have c1 : ¬ s ≤ CA.m := by omega
  have c2 : ¬ s ≤ CA.m + CA.lenR := by omega
  have c3 : ¬ s ≤ 2 * CA.m + 1 + CA.lenR := by omega
  unfold w; rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ht]

lemma w_cases (s : ℕ) :
    (s ≤ CA.m ∧ CA.w s = CA.arc.outC (s : Fin (CA.m + 1))) ∨
    (CA.m < s ∧ s ≤ CA.m + CA.lenR ∧
      CA.w s = S.holeC (!CA.oL) CA.pR (CA.m + CA.lenR - s + CA.eE)) ∨
    (CA.m + CA.lenR < s ∧ s ≤ 2 * CA.m + 1 + CA.lenR ∧
      CA.w s = CA.arc.inC ((2 * CA.m + 1 + CA.lenR - s : ℕ) : Fin (CA.m + 1))) ∨
    (2 * CA.m + 1 + CA.lenR < s ∧ CA.w s = S.holeC CA.oL CA.pL (CA.N - 1 - s + CA.eS)) := by
  by_cases h1 : s ≤ CA.m
  · exact Or.inl ⟨h1, CA.w_outC_nat h1⟩
  by_cases h2 : s ≤ CA.m + CA.lenR
  · exact Or.inr (Or.inl ⟨by omega, h2, CA.w_holeR (by omega) h2 rfl⟩)
  by_cases h3 : s ≤ 2 * CA.m + 1 + CA.lenR
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, h3, CA.w_inC_nat (by omega) h3 rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, CA.w_holeL (by omega) rfl⟩))

 

lemma holeC_isCut (o : Bool) (p : Fin (n + 1)) (t : ℕ) : CA.IsCutC (S.holeC o p t) := by
  cases o
  · rw [VFCurve.holeC_false]; exact Or.inl ⟨_, Or.inl rfl⟩
  · rw [VFCurve.holeC_true]; exact Or.inl ⟨_, Or.inr rfl⟩

theorem w_isCut (hS : S.IsSimple) {s : ℕ} (hs : s < CA.N) : CA.IsCutC (CA.w s) := by
  rcases CA.w_cases s with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, e⟩ <;> rw [e]
  · exact Or.inr ⟨_, Or.inr rfl⟩
  · exact CA.holeC_isCut _ _ _
  · exact Or.inr ⟨_, Or.inl rfl⟩
  · exact CA.holeC_isCut _ _ _

lemma outC_ne_holeR (hS : S.IsSimple) {k : Fin (CA.m + 1)} {t : ℕ} (h1 : CA.eE ≤ t) (h2 : t ≤ n) :
    CA.arc.outC k ≠ S.holeC (!CA.oL) CA.pR t :=
  fun h => CA.holeC_R_not_arc hS h1 h2 ⟨k, Or.inr h.symm⟩

lemma inC_ne_holeR (hS : S.IsSimple) {k : Fin (CA.m + 1)} {t : ℕ} (h1 : CA.eE ≤ t) (h2 : t ≤ n) :
    CA.arc.inC k ≠ S.holeC (!CA.oL) CA.pR t :=
  fun h => CA.holeC_R_not_arc hS h1 h2 ⟨k, Or.inl h.symm⟩

lemma outC_ne_holeL (hS : S.IsSimple) {k : Fin (CA.m + 1)} {t : ℕ} (h1 : CA.eS ≤ t) (h2 : t ≤ n) :
    CA.arc.outC k ≠ S.holeC CA.oL CA.pL t :=
  fun h => CA.holeC_L_not_arc hS h1 h2 ⟨k, Or.inr h.symm⟩

lemma inC_ne_holeL (hS : S.IsSimple) {k : Fin (CA.m + 1)} {t : ℕ} (h1 : CA.eS ≤ t) (h2 : t ≤ n) :
    CA.arc.inC k ≠ S.holeC CA.oL CA.pL t :=
  fun h => CA.holeC_L_not_arc hS h1 h2 ⟨k, Or.inl h.symm⟩

theorem w_inj (hS : S.IsSimple) {s s' : ℕ} (hs : s < CA.N) (hs' : s' < CA.N)
    (h : CA.w s = CA.w s') : s = s' := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  have hne : (!CA.oL) ≠ CA.oL := by cases CA.oL <;> decide
  rcases CA.w_cases s with ⟨a1, e1⟩ | ⟨a1, b1, e1⟩ | ⟨a1, b1, e1⟩ | ⟨a1, e1⟩ <;>
  rcases CA.w_cases s' with ⟨a2, e2⟩ | ⟨a2, b2, e2⟩ | ⟨a2, b2, e2⟩ | ⟨a2, e2⟩ <;>
  rw [e1, e2] at h
  
  · exact fin_natCast_inj a1 a2 (VFArc.outC_injective CA.simple h)
  · exact absurd h (CA.outC_ne_holeR hS (by omega) (by omega))
  · exact absurd h.symm (VFArc.inC_ne_outC CA.simple _ _)
  · exact absurd h (CA.outC_ne_holeL hS (by omega) (by omega))
  
  · exact absurd h.symm (CA.outC_ne_holeR hS (by omega) (by omega))
  · have := VFCurve.holeC_inj hS (by omega) (by omega) h
    omega
  · exact absurd h.symm (CA.inC_ne_holeR hS (by omega) (by omega))
  · exact absurd h (VFCurve.holeC_ne hS hne _ _ _ _)
  
  · exact absurd h (VFArc.inC_ne_outC CA.simple _ _)
  · exact absurd h (CA.inC_ne_holeR hS (by omega) (by omega))
  · have := fin_natCast_inj (by omega) (by omega) (VFArc.inC_injective CA.simple h)
    omega
  · exact absurd h (CA.inC_ne_holeL hS (by omega) (by omega))
  
  · exact absurd h.symm (CA.outC_ne_holeL hS (by omega) (by omega))
  · exact absurd h.symm (VFCurve.holeC_ne hS hne _ _ _ _)
  · exact absurd h.symm (CA.inC_ne_holeL hS (by omega) (by omega))
  · have := VFCurve.holeC_inj hS (by omega) (by omega) h
    omega

 

lemma exists_w_arc {x : D} (hx : CA.IsArcC x) : ∃ s < CA.N, CA.w s = x := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  obtain ⟨k, hk | hk⟩ := hx
  · have := k.isLt
    exact ⟨2 * CA.m + 1 + CA.lenR - k.val, by omega,
      (CA.w_inC_fin (s := 2 * CA.m + 1 + CA.lenR - k.val) (k := k) (by omega) (by omega)
        (by omega)).trans hk.symm⟩
  · have := k.isLt
    exact ⟨k.val, by omega, (CA.w_outC_fin (s := k.val) (k := k) rfl).trans hk.symm⟩

lemma exists_w_L (hS : S.IsSimple) {t : ℕ} (ht : t ≤ n) :
    ∃ s < CA.N, CA.w s = S.holeC CA.oL CA.pL t := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  by_cases hte : CA.eS ≤ t
  · exact ⟨CA.N - 1 + CA.eS - t, by omega,
      CA.w_holeL (s := CA.N - 1 + CA.eS - t) (t := t) (by omega) (by omega)⟩
  · have heS1 : CA.eS = 1 := by omega
    have ht0 : t = 0 := by omega
    subst ht0
    rw [← CA.inC_zero_eq_holeC hS heS1]
    exact CA.exists_w_arc ⟨0, Or.inl rfl⟩

lemma exists_w_R (hS : S.IsSimple) {t : ℕ} (ht : t ≤ n) :
    ∃ s < CA.N, CA.w s = S.holeC (!CA.oL) CA.pR t := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  by_cases hte : CA.eE ≤ t
  · exact ⟨CA.m + CA.lenR + CA.eE - t, by omega,
      CA.w_holeR (s := CA.m + CA.lenR + CA.eE - t) (t := t) (by omega) (by omega) (by omega)⟩
  · have heE1 : CA.eE = 1 := by omega
    have ht0 : t = 0 := by omega
    subst ht0
    rw [← CA.outC_last_eq_holeC hS heE1]
    exact CA.exists_w_arc ⟨Fin.last CA.m, Or.inr rfl⟩

theorem exists_w (hS : S.IsSimple) {x : D} (hx : CA.IsCutC x) : ∃ s < CA.N, CA.w s = x := by
  rcases hx with ⟨i, hi | hi⟩ | hx
  · subst hi
    cases hoL : CA.oL
    · obtain ⟨t, ht, he⟩ := VFCurve.exists_holeC (S := S) false CA.pL i
      obtain ⟨s, hs, hw⟩ := CA.exists_w_L hS ht
      rw [hoL] at hw
      exact ⟨s, hs, hw.trans (he.trans (ite_eq_right (by decide)))⟩
    · obtain ⟨t, ht, he⟩ := VFCurve.exists_holeC (S := S) false CA.pR i
      obtain ⟨s, hs, hw⟩ := CA.exists_w_R hS ht
      rw [hoL, Bool.not_true] at hw
      exact ⟨s, hs, hw.trans (he.trans (ite_eq_right (by decide)))⟩
  · subst hi
    cases hoL : CA.oL
    · obtain ⟨t, ht, he⟩ := VFCurve.exists_holeC (S := S) true CA.pR i
      obtain ⟨s, hs, hw⟩ := CA.exists_w_R hS ht
      rw [hoL, Bool.not_false] at hw
      exact ⟨s, hs, hw.trans (he.trans (ite_eq_left rfl))⟩
    · obtain ⟨t, ht, he⟩ := VFCurve.exists_holeC (S := S) true CA.pL i
      obtain ⟨s, hs, hw⟩ := CA.exists_w_L hS ht
      rw [hoL] at hw
      exact ⟨s, hs, hw.trans (he.trans (ite_eq_left rfl))⟩
  · exact CA.exists_w_arc hx

 

theorem next_w (hS : S.IsSimple) {s : ℕ} (hs : s + 1 < CA.N) : CA.Next (CA.w (s + 1)) (CA.w s) := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  by_cases c1 : s + 1 ≤ CA.m
  · rw [CA.w_outC_nat c1, CA.w_outC_nat (s := s) (by omega)]
    exact CA.next_outC hS s (by omega)
  by_cases c2 : s = CA.m
  · rw [CA.w_outC_fin (s := s) (k := Fin.last CA.m) (by rw [Fin.val_last]; exact c2)]
    by_cases hR0 : CA.lenR = 0
    · rw [CA.w_inC_fin (s := s + 1) (k := Fin.last CA.m) (by omega) (by omega)
        (by rw [Fin.val_last]; omega)]
      exact CA.next_R_empty hS hR0
    · rw [CA.w_holeR (s := s + 1) (t := n) (by omega) (by omega) (by omega)]
      exact CA.next_R_last hS (by omega)
  by_cases c3 : s + 1 ≤ CA.m + CA.lenR
  · rw [CA.w_holeR (s := s + 1) (t := CA.m + CA.lenR - s - 1 + CA.eE) (by omega) c3 (by omega),
      CA.w_holeR (s := s) (t := CA.m + CA.lenR - s - 1 + CA.eE + 1) (by omega) (by omega)
        (by omega)]
    exact CA.next_R_step hS (by omega) (by omega)
  by_cases c4 : s = CA.m + CA.lenR
  · rw [CA.w_inC_fin (s := s + 1) (k := Fin.last CA.m) (by omega) (by omega)
        (by rw [Fin.val_last]; omega),
      CA.w_holeR (s := s) (t := CA.eE) (by omega) (by omega) (by omega)]
    exact CA.next_R_first hS (by omega)
  by_cases c5 : s + 1 ≤ 2 * CA.m + 1 + CA.lenR
  · rw [CA.w_inC_nat (s := s + 1) (k := 2 * CA.m + CA.lenR - s) (by omega) c5 (by omega),
      CA.w_inC_nat (s := s) (k := 2 * CA.m + CA.lenR - s + 1) (by omega) (by omega) (by omega)]
    exact CA.next_inC hS _ (by omega)
  by_cases c6 : s = 2 * CA.m + 1 + CA.lenR
  · rw [CA.w_holeL (s := s + 1) (t := n) (by omega) (by omega),
      CA.w_inC_fin (s := s) (k := 0) (by omega) (by omega) (by rw [Fin.val_zero]; omega)]
    exact CA.next_L_last hS (by omega)
  · rw [CA.w_holeL (s := s + 1) (t := CA.N - 2 - s + CA.eS) (by omega) (by omega),
      CA.w_holeL (s := s) (t := CA.N - 2 - s + CA.eS + 1) (by omega) (by omega)]
    exact CA.next_L_step hS (by omega) (by omega)

theorem next_w_wrap (hS : S.IsSimple) : CA.Next (CA.w 0) (CA.w (CA.N - 1)) := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  rw [CA.w_outC_fin (s := 0) (k := 0) (by rw [Fin.val_zero])]
  by_cases hL0 : CA.lenL = 0
  · rw [CA.w_inC_fin (s := CA.N - 1) (k := 0) (by omega) (by omega) (by rw [Fin.val_zero]; omega)]
    exact CA.next_L_empty hS hL0
  · rw [CA.w_holeL (s := CA.N - 1) (t := CA.eS) (by omega) (by omega)]
    exact CA.next_L_first hS (by omega)

 

lemma r0_true (h : CA.oL = true) : CA.r0 = CA.N - CA.lenL := by
  unfold r0; simp [h]

lemma r0_false (h : CA.oL = false) : CA.r0 = CA.eS := by
  unfold r0; simp [h]

lemma pos_true_lt (h : CA.oL = true) {j : ℕ} (hj : j < CA.lenL) :
    (CA.r0 + j) % CA.N = CA.N - CA.lenL + j := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  rw [CA.r0_true h]
  exact Nat.mod_eq_of_lt (by omega)

lemma pos_true_ge (h : CA.oL = true) {j : ℕ} (hj1 : CA.lenL ≤ j) (hj2 : j < CA.N) :
    (CA.r0 + j) % CA.N = j - CA.lenL := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  have e : CA.r0 + j = (j - CA.lenL) + CA.N := by rw [CA.r0_true h]; omega
  rw [e, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

lemma pos_false_lt (h : CA.oL = false) {j : ℕ} (hj : CA.eS + j < CA.N) :
    (CA.r0 + j) % CA.N = CA.eS + j := by
  rw [CA.r0_false h]
  exact Nat.mod_eq_of_lt hj

lemma pos_false_last (h : CA.oL = false) (heS1 : CA.eS = 1) : (CA.r0 + (CA.N - 1)) % CA.N = 0 := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  have e : CA.r0 + (CA.N - 1) = CA.N := by rw [CA.r0_false h]; omega
  rw [e, Nat.mod_self]

lemma holeL_high (hS : S.IsSimple) (hoL : CA.oL = true) {t : ℕ} (h1 : CA.eS ≤ t) (h2 : t ≤ n) :
    CA.HighPart (S.holeC CA.oL CA.pL t) := by
  have hna := CA.holeC_L_not_arc hS h1 h2
  rw [hoL, VFCurve.holeC_true] at hna ⊢
  exact CA.highPart_outC_S hS _ hna

lemma holeL_low (hS : S.IsSimple) (hoL : CA.oL = false) {t : ℕ} (h1 : CA.eS ≤ t) (h2 : t ≤ n) :
    CA.LowPart (S.holeC CA.oL CA.pL t) := by
  have hna := CA.holeC_L_not_arc hS h1 h2
  rw [hoL, VFCurve.holeC_false] at hna ⊢
  exact CA.lowPart_inC_S hS _ hna

lemma holeR_high (hS : S.IsSimple) (hoL : CA.oL = false) {t : ℕ} (h1 : CA.eE ≤ t) (h2 : t ≤ n) :
    CA.HighPart (S.holeC (!CA.oL) CA.pR t) := by
  have hna := CA.holeC_R_not_arc hS h1 h2
  rw [hoL, Bool.not_false, VFCurve.holeC_true] at hna ⊢
  exact CA.highPart_outC_S hS _ hna

lemma holeR_low (hS : S.IsSimple) (hoL : CA.oL = true) {t : ℕ} (h1 : CA.eE ≤ t) (h2 : t ≤ n) :
    CA.LowPart (S.holeC (!CA.oL) CA.pR t) := by
  have hna := CA.holeC_R_not_arc hS h1 h2
  rw [hoL, Bool.not_true, VFCurve.holeC_false] at hna ⊢
  exact CA.lowPart_inC_S hS _ hna

lemma not_UI (hS : S.IsSimple) {k : Fin (CA.m + 1)} (h0 : CA.eS = 1 → CA.oL = false → k ≠ 0)
    (h1 : CA.eE = 1 → CA.oL = true → k ≠ Fin.last CA.m) : ¬ CA.UI k := by
  intro hU
  rcases CA.UI_cases hS hU with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact h0 b c a
  · exact h1 b c a

lemma not_UO (hS : S.IsSimple) {k : Fin (CA.m + 1)} (h0 : CA.eS = 1 → CA.oL = true → k ≠ 0)
    (h1 : CA.eE = 1 → CA.oL = false → k ≠ Fin.last CA.m) : ¬ CA.UO k := by
  intro hU
  rcases CA.UO_cases hS hU with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact h0 b c a
  · exact h1 b c a

theorem ee_high (hS : S.IsSimple) {j : ℕ} (hj : j < CA.Kk) : CA.HighPart (CA.ee j) := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  unfold ee
  cases hoL : CA.oL
  · rw [CA.pos_false_lt hoL (j := j) (by omega)]
    by_cases h1 : CA.eS + j ≤ CA.m
    · rw [CA.w_outC_nat h1]
      refine CA.highPart_outC hS _ (CA.not_UI hS (fun h _ => ?_) (fun _ h' => ?_))
      · rw [Ne, fin_natCast_eq_zero_iff h1]; omega
      · exact absurd (hoL.symm.trans h') (by decide)
    · rw [CA.w_holeR (s := CA.eS + j) (by omega) (by omega) rfl]
      exact CA.holeR_high hS hoL (by omega) (by omega)
  · by_cases h1 : j < CA.lenL
    · rw [CA.pos_true_lt hoL h1, CA.w_holeL (s := CA.N - CA.lenL + j) (by omega) rfl]
      exact CA.holeL_high hS hoL (by omega) (by omega)
    · have h2 : j - CA.lenL ≤ CA.m := by omega
      rw [CA.pos_true_ge hoL (by omega) (by omega), CA.w_outC_nat h2]
      refine CA.highPart_outC hS _ (CA.not_UI hS (fun _ h' => ?_) (fun h _ => ?_))
      · exact absurd (hoL.symm.trans h') (by decide)
      · rw [Ne, fin_natCast_eq_last_iff h2]; omega

theorem ee_mixed1 (hS : S.IsSimple) {j : ℕ} (h1 : CA.Kk ≤ j) (h2 : j < CA.Kk + CA.eE) :
    CA.MixedPart (CA.ee j) := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  have heE1 : CA.eE = 1 := by omega
  unfold ee
  cases hoL : CA.oL
  · rw [CA.pos_false_lt hoL (j := j) (by omega),
      CA.w_inC_fin (s := CA.eS + j) (k := Fin.last CA.m) (by omega) (by omega)
        (by rw [Fin.val_last]; omega)]
    exact CA.mixedPart_inC hS _ (CA.UO_last hS heE1 hoL)
  · rw [CA.pos_true_ge hoL (by omega) (by omega),
      CA.w_outC_fin (s := j - CA.lenL) (k := Fin.last CA.m) (by rw [Fin.val_last]; omega)]
    exact CA.mixedPart_outC hS _ (CA.UI_last hS heE1 hoL)

theorem ee_low (hS : S.IsSimple) {j : ℕ} (h1 : CA.Kk + CA.eE ≤ j) (h2 : j < 2 * CA.Kk + CA.eE) :
    CA.LowPart (CA.ee j) := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  unfold ee
  cases hoL : CA.oL
  · rw [CA.pos_false_lt hoL (j := j) (by omega)]
    by_cases h3 : CA.eS + j ≤ 2 * CA.m + 1 + CA.lenR
    · have h4 : 2 * CA.m + 1 + CA.lenR - (CA.eS + j) ≤ CA.m := by omega
      rw [CA.w_inC_nat (s := CA.eS + j) (by omega) h3 rfl]
      refine CA.lowPart_inC hS _ (CA.not_UO hS (fun _ h' => ?_) (fun h _ => ?_))
      · exact absurd (hoL.symm.trans h') (by decide)
      · rw [Ne, fin_natCast_eq_last_iff h4]; omega
    · rw [CA.w_holeL (s := CA.eS + j) (by omega) rfl]
      exact CA.holeL_low hS hoL (by omega) (by omega)
  · rw [CA.pos_true_ge hoL (by omega) (by omega)]
    by_cases h3 : j - CA.lenL ≤ CA.m + CA.lenR
    · rw [CA.w_holeR (s := j - CA.lenL) (by omega) h3 rfl]
      exact CA.holeR_low hS hoL (by omega) (by omega)
    · have h4 : 2 * CA.m + 1 + CA.lenR - (j - CA.lenL) ≤ CA.m := by omega
      rw [CA.w_inC_nat (s := j - CA.lenL) (by omega) (by omega) rfl]
      refine CA.lowPart_inC hS _ (CA.not_UO hS (fun h _ => ?_) (fun _ h' => ?_))
      · rw [Ne, fin_natCast_eq_zero_iff h4]; omega
      · exact absurd (hoL.symm.trans h') (by decide)

theorem ee_mixed2 (hS : S.IsSimple) {j : ℕ} (h1 : 2 * CA.Kk + CA.eE ≤ j) (h2 : j < CA.N) :
    CA.MixedPart (CA.ee j) := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  have heS1 : CA.eS = 1 := by omega
  obtain rfl : j = CA.N - 1 := by omega
  unfold ee
  cases hoL : CA.oL
  · rw [CA.pos_false_last hoL heS1, CA.w_outC_fin (s := 0) (k := 0) (by rw [Fin.val_zero])]
    exact CA.mixedPart_outC hS _ (CA.UI_zero hS heS1 hoL)
  · rw [CA.pos_true_ge hoL (by omega) (by omega),
      CA.w_inC_fin (s := CA.N - 1 - CA.lenL) (k := 0) (by omega) (by omega)
        (by rw [Fin.val_zero]; omega)]
    exact CA.mixedPart_inC hS _ (CA.UO_zero hS heS1 hoL)

end CylArc

end GNW.CMap
end Source_TorusCylDiscSeq

section Source_TorusSixLevelFlow
open Equiv Function


namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

 

 
lemma six_ediv_step {N : ℤ} (hN : 0 < N) (x y : ℤ) (hxy : x = y + 1) :
    x / N - y / N = if N ∣ x then 1 else 0 := by
  subst hxy
  have h1 := Int.emod_add_mul_ediv y N
  have h2 := Int.emod_nonneg y hN.ne'
  have h3 := Int.emod_lt_of_pos y hN
  generalize y % N = s at h1 h2 h3
  generalize y / N = q at h1 h2 h3 ⊢
  subst h1
  by_cases hs : s + 1 = N
  · have e : (s + N * q + 1) / N = q + 1 ∧ (s + N * q + 1) % N = 0 :=
      (Int.ediv_emod_unique hN).2 ⟨by linear_combination -hs, le_refl _, hN⟩
    rw [ite_eq_left (Int.dvd_iff_emod_eq_zero.2 e.2), e.1]
    ring
  · have e : (s + N * q + 1) / N = q ∧ (s + N * q + 1) % N = s + 1 :=
      (Int.ediv_emod_unique hN).2 ⟨by ring, by omega, by omega⟩
    rw [ite_eq_right (by rw [Int.dvd_iff_emod_eq_zero, e.2]; omega), e.1]
    ring

 
lemma six_flow_arith {N : ℤ} (hN : 0 < N) {A B r : ℤ} (h : |B - A| ≤ 1) :
    ((if A = B + 1 ∧ N ∣ A - r then 1 else 0) - (if B = A + 1 ∧ N ∣ B - r then 1 else 0) : ℤ) =
      (A - r) / N - (B - r) / N := by
  rw [abs_le] at h
  rcases (by omega : A = B ∨ A = B + 1 ∨ B = A + 1) with e | e | e
  · have i1 : (if A = B + 1 ∧ N ∣ A - r then (1 : ℤ) else 0) = 0 :=
      ite_eq_right (fun h' => absurd h'.1 (by omega))
    have i2 : (if B = A + 1 ∧ N ∣ B - r then (1 : ℤ) else 0) = 0 :=
      ite_eq_right (fun h' => absurd h'.1 (by omega))
    rw [i1, i2, e]
    ring
  · have i1 : (if A = B + 1 ∧ N ∣ A - r then (1 : ℤ) else 0) = if N ∣ A - r then 1 else 0 :=
      if_congr ⟨fun h' => h'.2, fun h' => ⟨e, h'⟩⟩ rfl rfl
    have i2 : (if B = A + 1 ∧ N ∣ B - r then (1 : ℤ) else 0) = 0 :=
      ite_eq_right (fun h' => absurd h'.1 (by omega))
    rw [i1, i2, six_ediv_step hN (A - r) (B - r) (by omega)]
    ring
  · have i1 : (if A = B + 1 ∧ N ∣ A - r then (1 : ℤ) else 0) = 0 :=
      ite_eq_right (fun h' => absurd h'.1 (by omega))
    have i2 : (if B = A + 1 ∧ N ∣ B - r then (1 : ℤ) else 0) = if N ∣ B - r then 1 else 0 :=
      if_congr ⟨fun h' => h'.2, fun h' => ⟨e, h'⟩⟩ rfl rfl
    rw [i1, i2, ← six_ediv_step hN (B - r) (A - r) (by omega)]
    ring

lemma six_sIdx_eq_iff (n : ℕ) (x y : ℤ) : sIdx n x = sIdx n y ↔ ((n : ℤ) + 1) ∣ x - y := by
  rw [Fin.ext_iff, ← Nat.cast_inj (R := ℤ), sIdx_val, sIdx_val,
    Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]

lemma six_sIdx_natCast (n : ℕ) (i : Fin (n + 1)) : sIdx n ((i : ℕ) : ℤ) = i := by
  apply Fin.ext
  have h1 := sIdx_val n ((i : ℕ) : ℤ)
  have h2 : ((i : ℕ) : ℤ) % ((n : ℤ) + 1) = ((i : ℕ) : ℤ) :=
    Int.emod_eq_of_lt (by omega) (by have := i.isLt; omega)
  rw [h2] at h1
  exact_mod_cast h1

namespace SixData

variable (E : SixData τ)

 
abbrev sv (k : ℤ) : M.Vertex := E.S.vertex (sIdx E.n k)

lemma sv_eq_iff (x y : ℤ) : E.sv x = E.sv y ↔ ((E.n : ℤ) + 1) ∣ x - y := by
  rw [← six_sIdx_eq_iff]
  exact E.hS.1.eq_iff

 
lemma sv_ne (r : ℤ) : E.sv r ≠ E.sv (r - 1) := by
  rw [Ne, sv_eq_iff, show r - (r - 1) = 1 by ring]
  intro h
  have := Int.le_of_dvd one_pos h
  have := E.N_two
  omega

lemma Lay_congr {r r' : ℤ} (h : ((E.n : ℤ) + 1) ∣ r - r') : E.Lay r = E.Lay r' := by
  classical
  ext d
  unfold Lay
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine exists_congr fun z => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h1
    have := dvd_add h1 h
    rwa [show E.ht (τ.sface E.S (τ.cover.α (d, z))) - r + (r - r') =
      E.ht (τ.sface E.S (τ.cover.α (d, z))) - r' by ring] at this
  · intro h1
    have := dvd_sub h1 h
    rwa [show E.ht (τ.sface E.S (τ.cover.α (d, z))) - r' - (r - r') =
      E.ht (τ.sface E.S (τ.cover.α (d, z))) - r by ring] at this

 
lemma sector_lift (hτ : τ.IsGood) {k : ℤ} {d : D} (hd : d ∈ E.S.sector (sIdx E.n k)) :
    τ.InStripD E.S (d, τ.sPos E.S k) ∧
      ∀ X, τ.SAt E.S X (d, τ.sPos E.S k) → E.ht X = k - 1 ∨ E.ht X = k := by
  have h0 := inStripD_outC (τ := τ) E.hS k
  have hsv : SameSV E.S (E.S.outC (sIdx E.n k), τ.sPos E.S k) (d, τ.sPos E.S k) :=
    ⟨rfl, (CMap.vert_eq_iff _ _ _).1 ((VFCurve.cut_vert_eq_outC_iff E.hS _ d).2 hd).symm⟩
  have hp : τ.InStripD E.S (d, τ.sPos E.S k) := h0.cylReach (cylReach_of_sameSV hsv)
  refine ⟨hp, fun X hX => ?_⟩
  have h1 := E.ht_near hτ hp hsv.symm hX (Or.inr rfl : τ.SAt E.S (τ.lGap E.S k) _)
  have hq : SameSV E.S (d, τ.sPos E.S k) (M.σ (E.S.inC (sIdx E.n k)), τ.sPos E.S k) := by
    refine ⟨rfl, hsv.2.symm.trans ?_⟩
    rw [← VFCurve.cut_σ_outC E.hS]
    exact (Perm.SameCycle.refl _ _).apply_right
  have e := sface_σ_inC (τ := τ) E.hS (k - 1)
  rw [sub_add_cancel] at e
  have h2 := E.ht_near hτ hp hq hX (Or.inl e.symm)
  rw [E.ht_lGap hτ] at h1 h2
  rw [abs_le] at h1 h2
  omega

 
lemma R_lift (hτ : τ.IsGood) {k : ℤ} {d : D} (hv : M.vert d = E.sv k)
    (hd : d ∉ E.S.sector (sIdx E.n k)) :
    τ.InStripD E.S (d, τ.sPos E.S k + E.a) ∧
      ∀ X, τ.SAt E.S X (d, τ.sPos E.S k + E.a) → E.ht X = k ∨ E.ht X = k + 1 := by
  have h0 := E.inStripD_inC hτ k
  have hsv : SameSV E.S (E.S.inC (sIdx E.n k), τ.sPos E.S k + E.a) (d, τ.sPos E.S k + E.a) :=
    ⟨rfl, (CMap.vert_eq_iff _ _ _).1 ((VFCurve.cut_vert_eq_inC_iff E.hS _ d).2 ⟨hv, hd⟩).symm⟩
  have hp : τ.InStripD E.S (d, τ.sPos E.S k + E.a) := h0.cylReach (cylReach_of_sameSV hsv)
  refine ⟨hp, fun X hX => ?_⟩
  have hq : SameSV E.S (d, τ.sPos E.S k + E.a) (M.σ (E.S.outC (sIdx E.n k)), τ.sPos E.S k + E.a) := by
    refine ⟨rfl, hsv.2.symm.trans ?_⟩
    rw [← VFCurve.cut_σ_inC E.hS]
    exact (Perm.SameCycle.refl _ _).apply_right
  have h1 := E.ht_near hτ hp hq hX (Or.inl rfl : τ.SAt E.S (τ.rGap E.S E.a k) _)
  have e := sface_α_inC (τ := τ) E.hS E.a (k - 1)
  rw [sub_add_cancel] at e
  have h2 := E.ht_near hτ hp hsv.symm hX (Or.inr e.symm)
  rw [E.ht_rGap hτ] at h1 h2
  rw [abs_le] at h1 h2
  omega

 

lemma lift_of_mem {d : D} {r : ℤ} (hd : d ∈ E.Lay r) : ∃ z, τ.InStripD E.S (d, z) := by
  classical
  unfold Lay at hd
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
  obtain ⟨z, hz, -⟩ := hd
  exact ⟨z, hz⟩

lemma lift_of_mem_or {d : D} {r : ℤ} (hd : d ∈ E.Lay r ∨ M.α d ∈ E.Lay r) :
    ∃ z, τ.InStripD E.S (d, z) := by
  rcases hd with hd | hd
  · exact E.lift_of_mem hd
  · obtain ⟨z, hz⟩ := E.lift_of_mem hd
    have := hz.α
    simp only [cover_α_apply, CMap.α_α'] at this
    exact ⟨_, this⟩

 
lemma lay_pair (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d : D} {z : ℤ × ℤ}
    (hp : τ.InStripD E.S (d, z)) {r : ℤ} (hd : d ∈ E.Lay r ∨ M.α d ∈ E.Lay r) :
    ∃ t, ((E.n : ℤ) + 1) ∣ t - r ∧
      ((E.ht (τ.sface E.S (τ.cover.α (d, z))) = t ∧ E.ht (τ.sface E.S (d, z)) = t - 1) ∨
        (E.ht (τ.sface E.S (τ.cover.α (d, z))) = t - 1 ∧ E.ht (τ.sface E.S (d, z)) = t)) := by
  rcases hd with hd | hd
  · obtain ⟨h1, h2⟩ := (E.mem_Lay_iff hτ hZ hp r).1 hd
    exact ⟨_, h2, Or.inl ⟨rfl, by omega⟩⟩
  · obtain ⟨h1, h2⟩ := (E.α_mem_Lay_iff hτ hZ hp r).1 hd
    exact ⟨_, h2, Or.inr ⟨by omega, rfl⟩⟩

 
theorem lay_level (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d d' : D}
    (h : E.S.cut.vert d = E.S.cut.vert d') {r r' : ℤ}
    (hd : d ∈ E.Lay r ∨ M.α d ∈ E.Lay r) (hd' : d' ∈ E.Lay r' ∨ M.α d' ∈ E.Lay r') :
    ((E.n : ℤ) + 1) ∣ r - r' := by
  obtain ⟨z, hp⟩ := E.lift_of_mem_or hd
  have hsv : SameSV E.S (d, z) (d', z) := ⟨rfl, (CMap.vert_eq_iff _ _ _).1 h⟩
  have hp' : τ.InStripD E.S (d', z) := hp.cylReach (cylReach_of_sameSV hsv)
  obtain ⟨t, ht1, ht2⟩ := E.lay_pair hτ hZ hp hd
  obtain ⟨t', ht1', ht2'⟩ := E.lay_pair hτ hZ hp' hd'
  have a1 := E.ht_near hτ hp hsv (Or.inl rfl : τ.SAt E.S (τ.sface E.S (d, z)) _)
    (Or.inl rfl : τ.SAt E.S (τ.sface E.S (d', z)) _)
  have a2 := E.ht_near hτ hp hsv (Or.inl rfl : τ.SAt E.S (τ.sface E.S (d, z)) _)
    (Or.inr rfl : τ.SAt E.S (τ.sface E.S (τ.cover.α (d', z))) _)
  have a3 := E.ht_near hτ hp hsv (Or.inr rfl : τ.SAt E.S (τ.sface E.S (τ.cover.α (d, z))) _)
    (Or.inl rfl : τ.SAt E.S (τ.sface E.S (d', z)) _)
  have a4 := E.ht_near hτ hp hsv (Or.inr rfl : τ.SAt E.S (τ.sface E.S (τ.cover.α (d, z))) _)
    (Or.inr rfl : τ.SAt E.S (τ.sface E.S (τ.cover.α (d', z))) _)
  rw [abs_le] at a1 a2 a3 a4
  have htt : t = t' := by omega
  subst htt
  have := dvd_sub ht1' ht1
  rwa [show t - r' - (t - r) = r - r' by ring] at this

 
theorem lay_sector (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {k : ℤ} {d : D}
    (hd : d ∈ E.S.sector (sIdx E.n k)) {r : ℤ} (h : d ∈ E.Lay r ∨ M.α d ∈ E.Lay r) :
    ((E.n : ℤ) + 1) ∣ r - k := by
  obtain ⟨hp, hX⟩ := E.sector_lift hτ hd
  obtain ⟨t, ht1, ht2⟩ := E.lay_pair hτ hZ hp h
  have b1 := hX _ (Or.inl rfl)
  have b2 := hX _ (Or.inr rfl)
  have htk : t = k := by omega
  subst htk
  exact dvd_sub_comm.1 ht1

 
theorem lay_R (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {k : ℤ} {d : D} (hv : M.vert d = E.sv k)
    (hd : d ∉ E.S.sector (sIdx E.n k)) {r : ℤ} (h : d ∈ E.Lay r ∨ M.α d ∈ E.Lay r) :
    ((E.n : ℤ) + 1) ∣ r - (k + 1) := by
  obtain ⟨hp, hX⟩ := E.R_lift hτ hv hd
  obtain ⟨t, ht1, ht2⟩ := E.lay_pair hτ hZ hp h
  have b1 := hX _ (Or.inl rfl)
  have b2 := hX _ (Or.inr rfl)
  have htk : t = k + 1 := by omega
  subst htk
  exact dvd_sub_comm.1 ht1

 
theorem α_not_mem_Lay (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d : D} {r r' : ℤ}
    (hd : d ∈ E.Lay r) : M.α d ∉ E.Lay r' := by
  intro h'
  obtain ⟨z, hp⟩ := E.lift_of_mem hd
  have h1 := ((E.mem_Lay_iff hτ hZ hp r).1 hd).1
  have h2 := ((E.α_mem_Lay_iff hτ hZ hp r').1 h').1
  omega

 

 
lemma flow_Lay_eq (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d : D} {z : ℤ × ℤ}
    (hp : τ.InStripD E.S (d, z)) (r : ℤ) :
    M.flow (E.Lay r) d = (E.ht (τ.sface E.S (τ.cover.α (d, z))) - r) / ((E.n : ℤ) + 1) -
      (E.ht (τ.sface E.S (d, z)) - r) / ((E.n : ℤ) + 1) := by
  have hN : (0 : ℤ) < (E.n : ℤ) + 1 := by have := E.N_two; omega
  have hn := E.ht_near hτ hp ⟨rfl, Perm.SameCycle.refl _ _⟩
    (Or.inl rfl : τ.SAt E.S (τ.sface E.S (d, z)) _)
    (Or.inr rfl : τ.SAt E.S (τ.sface E.S (τ.cover.α (d, z))) _)
  unfold CMap.flow
  simp only [E.mem_Lay_iff hτ hZ hp r, E.α_mem_Lay_iff hτ hZ hp r]
  exact six_flow_arith hN hn

 
lemma vert_cut_σ (d : D) : M.vert (E.S.cut.σ d) = M.vert d :=
  VFCurve.vert_eq_of_cut_vert_eq (E.S.cut.vert_σ d)

 
lemma sface_cover_α (d : D) (z : ℤ × ℤ) :
    τ.sface E.S (τ.cover.α (d, z)) = (τ.cover.face (M.σ d, z), E.S.cut.face (E.S.cut.σ d)) := by
  refine Prod.ext ?_ ?_
  · show τ.cover.face (τ.cover.α (d, z)) = τ.cover.face (M.σ d, z)
    rw [← τ.cover.face_φ (τ.cover.α (d, z)), CMap.φ_apply, τ.cover.α_α']
    rfl
  · show E.S.cut.face (M.α d) = E.S.cut.face (E.S.cut.σ d)
    rw [← E.S.cut.face_φ (M.α d), CMap.φ_apply, VFCurve.cut_α, M.α_α']

 
lemma sum_tele (v : M.Vertex) (z : D → ℤ × ℤ)
    (hzσ : ∀ d, M.vert d = v → z (E.S.cut.σ d) = z d) (G : τ.SFace E.S → ℤ) :
    ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
        (G (τ.sface E.S (τ.cover.α (d, z d))) - G (τ.sface E.S (d, z d))) =
      ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
        (G (τ.sface E.S (τ.cover.α (d, z d))) - G (τ.sface E.S (E.S.cut.σ d, z d))) := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1
  symm
  refine Finset.sum_equiv E.S.cut.σ (fun d => ?_) (fun d hd => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, E.vert_cut_σ]
  · rw [hzσ d (Finset.mem_filter.1 hd).2]

 
theorem flow_Lay_sum (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) (r : ℤ) (v : M.Vertex) :
    ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow (E.Lay r) d =
      (if v = E.sv r then 1 else 0) - (if v = E.sv (r - 1) then 1 else 0) := by
  classical
  have hN : (0 : ℤ) < (E.n : ℤ) + 1 := by have := E.N_two; omega
  have tele : ∀ z : D → ℤ × ℤ, (∀ d, M.vert d = v → τ.InStripD E.S (d, z d)) →
      (∀ d, M.vert d = v → z (E.S.cut.σ d) = z d) →
      ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow (E.Lay r) d =
        ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
          ((E.ht (τ.sface E.S (τ.cover.α (d, z d))) - r) / ((E.n : ℤ) + 1) -
            (E.ht (τ.sface E.S (E.S.cut.σ d, z d)) - r) / ((E.n : ℤ) + 1)) := by
    intro z hz hzσ
    rw [Finset.sum_congr rfl (fun d hd =>
      E.flow_Lay_eq hτ hZ (hz d (Finset.mem_filter.1 hd).2) r)]
    exact E.sum_tele v z hzσ (fun X => (E.ht X - r) / ((E.n : ℤ) + 1))
  have hzero : ∀ c (w : ℤ × ℤ), E.S.cut.σ c = M.σ c →
      τ.sface E.S (τ.cover.α (c, w)) = τ.sface E.S (E.S.cut.σ c, w) := by
    intro c w h
    rw [E.sface_cover_α]
    show _ = (τ.cover.face (E.S.cut.σ c, w), E.S.cut.face (E.S.cut.σ c))
    rw [h]
  by_cases hv : ∃ i, v = E.S.vertex i
  · obtain ⟨i, rfl⟩ := hv
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, sIdx E.n k = i := ⟨_, six_sIdx_natCast E.n i⟩
    set i := sIdx E.n k with hi
    let z : D → ℤ × ℤ := fun d => if d ∈ E.S.sector i then τ.sPos E.S k else τ.sPos E.S k + E.a
    have hz : ∀ d, M.vert d = E.S.vertex i → τ.InStripD E.S (d, z d) := by
      intro d hd
      by_cases hs : d ∈ E.S.sector i
      · simp only [z, ite_eq_left hs]
        exact (E.sector_lift hτ hs).1
      · simp only [z, ite_eq_right hs]
        exact (E.R_lift hτ hd hs).1
    have hzσ : ∀ d, M.vert d = E.S.vertex i → z (E.S.cut.σ d) = z d := by
      intro d _
      by_cases hs : d ∈ E.S.sector i
      · simp only [z, ite_eq_left hs, ite_eq_left (VFCurve.cut_σ_mem_sector E.hS hs)]
      · have hs' : E.S.cut.σ d ∉ E.S.sector i := by
          intro h
          apply hs
          rw [← VFCurve.cut_vert_eq_outC_iff E.hS] at h ⊢
          rw [← h, E.S.cut.vert_σ]
        simp only [z, ite_eq_right hs, ite_eq_right hs']
    have hσc : ∀ c, M.vert c = E.S.vertex i → c ≠ E.S.outC i → c ≠ E.S.inC i →
        E.S.cut.σ c = M.σ c := by
      intro c hc h1 h2
      refine VFCurve.cut_σ_of_ne (fun j => ⟨fun h => ?_, fun h => ?_⟩)
      · have hj : j = i :=
          E.hS.1 ((VFCurve.vert_inC E.S j).symm.trans ((congrArg M.vert h).symm.trans hc))
        subst hj
        exact h2 h
      · have hj : j = i :=
          E.hS.1 ((VFCurve.vert_outC E.S j).symm.trans ((congrArg M.vert h).symm.trans hc))
        subst hj
        exact h1 h
    rw [tele z hz hzσ, Finset.sum_eq_add (E.S.outC i) (E.S.inC i) (E.S.ne i).symm ?_ ?_ ?_]
    · have zo : z (E.S.outC i) = τ.sPos E.S k := ite_eq_left (VFCurve.outC_mem_sector i)
      have zi : z (E.S.inC i) = τ.sPos E.S k + E.a := ite_eq_right (VFCurve.inC_not_mem_sector i)
      rw [zo, zi, VFCurve.cut_σ_outC E.hS, VFCurve.cut_σ_inC E.hS]
      have e1 : τ.sface E.S (τ.cover.α (E.S.outC i, τ.sPos E.S k)) = τ.lGap E.S k := rfl
      have e2 : τ.sface E.S (M.σ (E.S.inC i), τ.sPos E.S k) = τ.lGap E.S (k - 1) := by
        have := sface_σ_inC (τ := τ) E.hS (k - 1)
        rwa [sub_add_cancel] at this
      have e3 : τ.sface E.S (τ.cover.α (E.S.inC i, τ.sPos E.S k + E.a)) =
          τ.rGap E.S E.a (k - 1) := by
        have := sface_α_inC (τ := τ) E.hS E.a (k - 1)
        rwa [sub_add_cancel] at this
      have e4 : τ.sface E.S (M.σ (E.S.outC i), τ.sPos E.S k + E.a) = τ.rGap E.S E.a k := rfl
      rw [e1, e2, e3, e4, E.ht_lGap hτ, E.ht_lGap hτ, E.ht_rGap hτ, E.ht_rGap hτ, sub_add_cancel]
      have c1 : (k - r) / ((E.n : ℤ) + 1) - (k - 1 - r) / ((E.n : ℤ) + 1) =
          if E.S.vertex i = E.sv r then 1 else 0 := by
        rw [six_ediv_step hN (k - r) (k - 1 - r) (by ring)]
        exact if_congr (E.sv_eq_iff k r).symm rfl rfl
      have c2 : (k + 1 - r) / ((E.n : ℤ) + 1) - (k - r) / ((E.n : ℤ) + 1) =
          if E.S.vertex i = E.sv (r - 1) then 1 else 0 := by
        rw [six_ediv_step hN (k + 1 - r) (k - r) (by ring)]
        refine if_congr ?_ rfl rfl
        rw [E.sv_eq_iff, show k - (r - 1) = k + 1 - r by ring]
      rw [← c1, ← c2]
      ring
    · intro c hc hne
      have hcv := (Finset.mem_filter.1 hc).2
      rw [hzero c (z c) (hσc c hcv hne.1 hne.2), sub_self]
    · intro h
      exact (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, VFCurve.vert_outC E.S i⟩)).elim
    · intro h
      exact (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, VFCurve.vert_inC E.S i⟩)).elim
  · push Not at hv
    rw [ite_eq_right (hv _), ite_eq_right (hv _), sub_self]
    have hσc : ∀ c, M.vert c = v → E.S.cut.σ c = M.σ c := by
      intro c hc
      refine VFCurve.cut_σ_of_ne (fun j => ⟨fun h => hv j ?_, fun h => hv j ?_⟩)
      · rw [← hc, h]; rfl
      · rw [← hc, h]; exact VFCurve.vert_outC E.S j
    by_cases hex : ∃ d0 z0, M.vert d0 = v ∧ τ.InStripD E.S (d0, z0)
    · obtain ⟨d0, z0, hd0, hp0⟩ := hex
      have hz : ∀ d, M.vert d = v → τ.InStripD E.S (d, z0) := by
        intro d hd
        have hc : E.S.cut.vert d0 = E.S.cut.vert d :=
          (VFCurve.cut_vert_eq_iff_of_not (fun i h => hv i (hd0.symm.trans h)) d).2
            (hd0.trans hd.symm)
        exact hp0.cylReach (cylReach_of_sameSV ⟨rfl, (CMap.vert_eq_iff _ _ _).1 hc⟩)
      rw [tele (fun _ => z0) hz (fun _ _ => rfl)]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [hzero d z0 (hσc d (Finset.mem_filter.1 hd).2), sub_self]
    · push Not at hex
      refine Finset.sum_eq_zero fun d hd => ?_
      have hdv := (Finset.mem_filter.1 hd).2
      have h1 : d ∉ E.Lay r := fun h => by
        obtain ⟨z, hz⟩ := E.lift_of_mem h
        exact hex d z hdv hz
      have h2 : M.α d ∉ E.Lay r := fun h => by
        obtain ⟨z, hz⟩ := E.lift_of_mem_or (Or.inr h)
        exact hex d z hdv hz
      simp [CMap.flow, h1, h2]

end SixData

end GNW.CMap.TorusCoords
end Source_TorusSixLevelFlow

section Source_TorusFiveRowsCore
open Equiv Function


namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

 

section Setup

variable {τ : M.TorusCoords}

private lemma fr_det_zsmul (t : ℤ) (x y : ℤ × ℤ) : det (t • x) y = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private lemma fr_det_list_sum (l : List (ℤ × ℤ)) (Y : ℤ × ℤ) :
    det l.sum Y = (l.map fun x => det x Y).sum := by
  induction l with
  | nil => simp [det_zero_left]
  | cons x l ih => simp [det_add_left, ih]

 
private lemma fr_cover_face_eq (τ : M.TorusCoords) {G : D → ℤ × ℤ}
    (hG : ∀ d, G (M.φ d) = G d + τ.ω d) {e e' : D} {w w' : ℤ × ℤ} (hf : M.face e = M.face e')
    (hw : w - G e = w' - G e') : τ.cover.face (e, w) = τ.cover.face (e', w') := by
  rw [M.face_eq_iff] at hf
  obtain ⟨k, hk⟩ := hf.exists_nat_pow_eq
  have key : ∀ j : ℕ, (τ.cover.φ ^ j) (e, w) = ((M.φ ^ j) e, w + (G ((M.φ ^ j) e) - G e)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Perm.mul_apply, ih, cover_φ_apply, pow_succ', Perm.mul_apply, hG]
      refine Prod.ext rfl ?_
      simp only
      abel
  apply (τ.cover.face_eq_iff _ _).2
  refine ⟨k, ?_⟩
  rw [zpow_natCast, key, hk]
  refine Prod.ext rfl ?_
  have : w' = w - G e + G e' := by rw [← sub_add_cancel w' (G e'), ← hw]
  simp only [this]
  abel

 
theorem cls_eq_card_smul {A : Finset D} (hA : M.IsFamily A) {a : ℤ × ℤ}
    (hcA : ∀ C ∈ M.famCycles A, τ.cls C = a) :
    τ.cls A = ((M.famCycles A).card : ℤ) • a := by
  rw [cls_eq_sum_famCycles hA, Finset.sum_congr rfl hcA, Finset.sum_const, natCast_zsmul]

lemma fr_hpY {A : Finset D} (hA : M.IsFamily A) {a Γ : ℤ × ℤ}
    (hcA : ∀ C ∈ M.famCycles A, τ.cls C = a) (hN : 0 < det (τ.cls A) Γ) : 0 < det a Γ := by
  rw [cls_eq_card_smul hA hcA, fr_det_zsmul] at hN
  exact pos_of_mul_pos_right hN (Int.natCast_nonneg _)

 
theorem exists_potential_of_max {A : Finset D} (hA : M.IsFamily A) {Γ : ℤ × ℤ}
    (hmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ ≤ det (τ.cls A) Γ) :
    ∃ P : M.Node → ℤ, ∀ x : M.Arc, M.IsArc A x → P x.src ≤ P x.tgt + det (M.arcCls τ.ω x) Γ := by
  refine exists_arcPotential (fun x => det (M.arcCls τ.ω x) Γ) fun W hW => ?_
  have hfam := hW.rewire_isFamily hA
  have hc : τ.cls (M.rewire A W) = τ.cls A - M.walkCls τ.ω W := hW.rewire_sum τ.ω τ.ω_α hA
  have hle := hmax _ hfam
  rw [hc, tdet_sub_left] at hle
  have : det (M.walkCls τ.ω W) Γ = (W.map fun x => det (M.arcCls τ.ω x) Γ).sum := by
    unfold walkCls
    rw [fr_det_list_sum, List.map_map]
    rfl
  linarith

 
noncomputable def frG (τ : M.TorusCoords) : D → ℤ × ℤ := Classical.choose τ.exists_facePotential

lemma frG_spec (τ : M.TorusCoords) (d : D) : frG τ (M.φ d) = frG τ d + τ.ω d :=
  Classical.choose_spec τ.exists_facePotential d

 
noncomputable def frH (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) : τ.cover.Face → ℤ :=
  Classical.choose (exists_height hτ A hA.balanced)

lemma frH_σ (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) (p : D × ℤ × ℤ) :
    frH hτ hA (τ.cover.cornerFace (M.σ p.1, p.2)) =
      frH hτ hA (τ.cover.cornerFace p) + M.flow A (M.σ p.1) :=
  (Classical.choose_spec (exists_height hτ A hA.balanced)).1 p

lemma frH_shift (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) (F : τ.cover.Face)
    (w : ℤ × ℤ) : frH hτ hA (τ.shiftFace w F) = frH hτ hA F + det (τ.cls A) w :=
  (Classical.choose_spec (exists_height hτ A hA.balanced)).2 F w

 
noncomputable def rowSetup (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {a Γ : ℤ × ℤ}
    (ha : Lattice.Primitive a) (hcA : ∀ C ∈ M.famCycles A, τ.cls C = a)
    (hN : 0 < det (τ.cls A) Γ)
    (hmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ ≤ det (τ.cls A) Γ) :
    τ.TightSetup where
  A := A
  hA := hA
  Y := Γ
  p := a
  hp := ha
  hpY := fr_hpY hA hcA hN
  hcyc := fun d hd => hcA _ (Finset.mem_image_of_mem _ hd)
  hN := hN
  G := frG τ
  hG := frG_spec τ
  P := Classical.choose (exists_potential_of_max hA hmax)
  hP := Classical.choose_spec (exists_potential_of_max hA hmax)
  H := fun q => frH hτ hA (τ.cover.cornerFace q)
  H_σ := fun d z => frH_σ hτ hA (d, z)
  H_face := fun d z d' z' hf hw => by
    show frH hτ hA (τ.cover.face (M.σ d, z)) = frH hτ hA (τ.cover.face (M.σ d', z'))
    rw [fr_cover_face_eq τ (frG_spec τ) hf hw]
  H_shift := fun d z w => by
    show frH hτ hA (τ.cover.face (M.σ d, z + w)) = frH hτ hA (τ.cover.face (M.σ d, z)) + _
    rw [← frH_shift]
    rfl
  hsurj := hτ.2.1 Γ (by rintro rfl; rw [det_zero_right] at hN; exact lt_irrefl 0 hN)

 

theorem kℓ_le_N {k ℓ : ℕ} {a b Γ T XA XB : ℤ × ℤ} (hXA : XA = (k : ℤ) • a)
    (hXB : XB = (ℓ : ℤ) • b) (hd : XA - XB = Γ) (hTΓ : det T Γ = 1)
    (hSB : det XB Γ = det XA Γ) (hN : 0 < det XA Γ) : (k : ℤ) * ℓ ≤ det XA Γ := by
  have hXB' : XB = XA - Γ := by rw [← hd]; abel
  obtain ⟨x, hx⟩ : (k : ℤ) ∣ det XA T := ⟨det a T, by rw [hXA, fr_det_zsmul]⟩
  obtain ⟨y, hy⟩ : (ℓ : ℤ) ∣ det XA T + 1 := ⟨det b T, by
    have h1 : det XB T = det XA T + 1 := by
      rw [hXB', tdet_sub_left]
      have : det Γ T = -det T Γ := by simp only [det]; ring
      rw [this, hTΓ]; ring
    rw [← h1, hXB, fr_det_zsmul]⟩
  have hcop : IsCoprime (k : ℤ) ℓ := ⟨-x, y, by linear_combination hx - hy⟩
  have h1 : (k : ℤ) ∣ det XA Γ := ⟨det a Γ, by rw [hXA, fr_det_zsmul]⟩
  have h2 : (ℓ : ℤ) ∣ det XA Γ := ⟨det b Γ, by rw [← hSB, hXB, fr_det_zsmul]⟩
  exact Int.le_of_dvd hN (hcop.mul_dvd h1 h2)

end Setup

 

namespace TightSetup

variable {τ : M.TorusCoords} (St : τ.TightSetup)

 
abbrev Gap : Type _ := {q : D × ℤ × ℤ // q.1 ∈ St.A}

 
def gAdd (g : St.Gap) (w : ℤ × ℤ) : St.Gap := ⟨(g.1.1, g.1.2 + w), g.2⟩

 
noncomputable def gNext : Perm St.Gap where
  toFun g := ⟨(M.rowNext St.A g.1.1, g.1.2 + τ.ω g.1.1), St.hA.rowNext_mem g.2⟩
  invFun g := ⟨(M.rowPrev St.A g.1.1, g.1.2 - τ.ω (M.rowPrev St.A g.1.1)), St.hA.rowPrev_mem g.2⟩
  left_inv g := by
    obtain ⟨⟨o, z⟩, ho⟩ := g
    refine Subtype.ext (Prod.ext (St.hA.rowPrev_rowNext ho) ?_)
    show z + τ.ω o - τ.ω (M.rowPrev St.A (M.rowNext St.A o)) = z
    rw [St.hA.rowPrev_rowNext ho, add_sub_cancel_right]
  right_inv g := by
    obtain ⟨⟨o, z⟩, ho⟩ := g
    refine Subtype.ext (Prod.ext (St.hA.rowNext_rowPrev ho) ?_)
    show z - τ.ω (M.rowPrev St.A o) + τ.ω (M.rowPrev St.A o) = z
    exact sub_add_cancel _ _

 
def gRow (g : St.Gap) : ℤ := St.lev g.1.1 g.1.2

 
def gArc (g h : St.Gap) : Prop :=
  ∃ x : M.Arc, M.IsArc St.A x ∧ x.src = Sum.inl g.1.1 ∧ x.tgt = Sum.inl h.1.1 ∧
    h.1.2 = g.1.2 + M.arcCls τ.ω x

@[simp] lemma gAdd_val (g : St.Gap) (w : ℤ × ℤ) : (St.gAdd g w).1 = (g.1.1, g.1.2 + w) := rfl

@[simp] lemma gNext_val (g : St.Gap) :
    (St.gNext g).1 = (M.rowNext St.A g.1.1, g.1.2 + τ.ω g.1.1) := rfl

lemma gAdd_zero (g : St.Gap) : St.gAdd g 0 = g := Subtype.ext (Prod.ext rfl (add_zero _))

lemma gAdd_add (g : St.Gap) (v w : ℤ × ℤ) : St.gAdd (St.gAdd g v) w = St.gAdd g (v + w) :=
  Subtype.ext (Prod.ext rfl (add_assoc _ _ _))

lemma gAdd_inj (g : St.Gap) (v w : ℤ × ℤ) (h : St.gAdd g v = St.gAdd g w) : v = w := add_left_cancel (congrArg (fun x : St.Gap => x.1.2) h)

lemma gRow_add (g : St.Gap) (w : ℤ × ℤ) :
    St.gRow (St.gAdd g w) = St.gRow g + det (τ.cls St.A) w :=
  St.lev_shift _ _ _

lemma gRow_next (g : St.Gap) : St.gRow (St.gNext g) = St.gRow g :=
  St.lev_rowNext g.2 g.1.2

lemma gNext_add (g : St.Gap) (w : ℤ × ℤ) : St.gNext (St.gAdd g w) = St.gAdd (St.gNext g) w :=
  Subtype.ext (Prod.ext rfl (add_right_comm _ _ _))

 

lemma gNext_pow_val (n : ℕ) (g : St.Gap) : ((St.gNext ^ n) g).1 = St.rowsPf_nx^[n] g.1 := by
  induction n with
  | zero => rw [pow_zero, Perm.one_apply]; rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, Function.iterate_succ_apply', ← ih]
    rfl

lemma gNext_zpow_sub (m n : ℕ) (x : St.Gap) :
    (St.gNext ^ ((m : ℤ) - n)) ((St.gNext ^ n) x) = (St.gNext ^ m) x := by
  rw [zpow_sub, Perm.mul_apply, zpow_natCast, zpow_natCast, Perm.inv_def, Equiv.symm_apply_apply]

 
theorem gSame_row (g h : St.Gap) (hr : St.gRow g = St.gRow h) :
    ∃ k : ℤ, (St.gNext ^ k) g = h := by
  obtain ⟨⟨o₁, z₁⟩, h₁⟩ := g
  obtain ⟨⟨o₂, z₂⟩, h₂⟩ := h
  have hl : St.lev o₁ z₁ = St.lev o₂ z₂ := hr
  obtain ⟨j, hj⟩ := St.rowsPf_same_orb h₁ h₂ hl
  have hiter : St.rowsPf_nx^[j] (o₁, z₁) = (o₂, z₁ + St.rowsPf_S o₁ j) := by
    rw [St.rowsPf_nx_iter, hj]
  have hlev : St.lev o₂ (z₁ + St.rowsPf_S o₁ j) = St.lev o₁ z₁ := by
    have h := St.rowsPf_lev_iter (q := (o₁, z₁)) h₁ j
    rw [hiter] at h
    exact h
  have hw : det St.p (z₂ - (z₁ + St.rowsPf_S o₁ j)) = 0 := by
    have h := St.lev_shift o₂ (z₁ + St.rowsPf_S o₁ j) (z₂ - (z₁ + St.rowsPf_S o₁ j))
    rw [add_sub_cancel, rowsPf_det_cls, hlev, hl] at h
    have hk := St.rowsPf_k_pos
    have h0 : (St.rowsPf_k : ℤ) * det St.p (z₂ - (z₁ + St.rowsPf_S o₁ j)) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h' | h'
    · omega
    · exact h'
  obtain ⟨s, hs⟩ := Lattice.eq_smul_of_det_eq_zero St.hp (V := z₂ - (z₁ + St.rowsPf_S o₁ j)) (by
    simp only [det] at hw
    simp only [Lattice.det]
    linarith)
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, s = a - b :=
    ⟨s.toNat, (-s).toNat, (Int.toNat_sub_toNat_neg s).symm⟩
  let g₀ : St.Gap := ⟨(o₁, z₁ - (b : ℤ) • St.p), h₁⟩
  have e1 : (St.gNext ^ (b * minimalPeriod (M.rowNext St.A) o₁)) g₀ = ⟨(o₁, z₁), h₁⟩ := by
    apply Subtype.ext
    rw [gNext_pow_val]
    show St.rowsPf_nx^[b * minimalPeriod (M.rowNext St.A) o₁] (o₁, z₁ - (b : ℤ) • St.p) = (o₁, z₁)
    rw [St.rowsPf_nx_period_mul h₁, sub_add_cancel]
  have e2 : (St.gNext ^ (j + a * minimalPeriod (M.rowNext St.A) o₁)) g₀ = ⟨(o₂, z₂), h₂⟩ := by
    apply Subtype.ext
    rw [gNext_pow_val]
    show St.rowsPf_nx^[j + a * minimalPeriod (M.rowNext St.A) o₁] (o₁, z₁ - (b : ℤ) • St.p) =
      (o₂, z₂)
    rw [Function.iterate_add_apply, St.rowsPf_nx_period_mul h₁, St.rowsPf_nx_iter]
    simp only
    rw [hj]
    congr 1
    have hz : z₂ = (z₂ - (z₁ + St.rowsPf_S o₁ j)) + (z₁ + St.rowsPf_S o₁ j) := by abel
    rw [hz, hs, hab, sub_smul]
    abel
  refine ⟨((j + a * minimalPeriod (M.rowNext St.A) o₁ : ℕ) : ℤ) -
    ((b * minimalPeriod (M.rowNext St.A) o₁ : ℕ) : ℤ), ?_⟩
  rw [← e1, St.gNext_zpow_sub, e2]

 
theorem gNext_pow_ne (g : St.Gap) (k : ℤ) (hk : k ≠ 0) : (St.gNext ^ k) g ≠ g := by
  have hnat : ∀ n : ℕ, 0 < n → (St.gNext ^ n) g ≠ g := by
    intro n hn h
    obtain ⟨⟨o, z⟩, ho⟩ := g
    have hfix : IsPeriodicPt St.rowsPf_nx n (o, z) := by
      have := congrArg Subtype.val h
      rw [gNext_pow_val] at this
      exact this
    have h2 : St.rowsPf_nx^[n * minimalPeriod (M.rowNext St.A) o] (o, z) = (o, z) :=
      hfix.mul_const _
    rw [St.rowsPf_nx_period_mul ho] at h2
    have h3 : (n : ℤ) • St.p = 0 := add_left_cancel ((congrArg Prod.snd h2).trans (add_zero z).symm)
    have h4 := Lattice.eq_zero_of_smul_eq_zero St.hp.ne_zero h3
    omega
  rcases lt_or_gt_of_ne hk with hk | hk
  · intro h
    apply hnat k.natAbs (by omega)
    have e : ((k.natAbs : ℕ) : ℤ) = -k := by omega
    calc (St.gNext ^ k.natAbs) g = (St.gNext ^ ((k.natAbs : ℕ) : ℤ)) g := by rw [zpow_natCast]
      _ = (St.gNext ^ (-k)) g := by rw [e]
      _ = (St.gNext ^ (-k)) ((St.gNext ^ k) g) := by rw [h]
      _ = g := by rw [zpow_neg, Perm.inv_def, Equiv.symm_apply_apply]
  · have e : k = ((k.natAbs : ℕ) : ℤ) := by omega
    rw [e, zpow_natCast]
    exact hnat _ (by omega)

 

 
lemma H_bound {o : D} (ho : o ∈ St.A) {c : D} (hc : M.vert c = M.vert o) (z : ℤ × ℤ) :
    St.lev o z ≤ St.H (c, z) ∧ St.H (c, z) ≤ St.lev o z + 1 := by
  obtain ⟨m, L, -, -, -, -, -, hcov, hH⟩ := St.vertex_struct ho
  obtain ⟨j, hj, rfl⟩ := hcov c hc
  rw [hH j hj z]
  split_ifs <;> omega

 
theorem gArc_next (g : St.Gap) : St.gArc g (St.gNext g) := by
  obtain ⟨⟨o, z⟩, ho⟩ := g
  refine ⟨⟨M.vIn St.A (M.head o), none, M.vOut St.A (M.head o)⟩, Or.inl ⟨_, rfl⟩, ?_, ?_, ?_⟩
  · exact St.hA.vIn_head ho
  · show M.vOut St.A (M.head o) = Sum.inl (M.rowNext St.A o)
    rw [← St.hA.vert_rowNext ho]
    exact St.hA.vOut_vert (St.hA.rowNext_mem ho)
  · show z + τ.ω o = z + M.arcCls τ.ω ⟨M.vIn St.A (M.head o), none, M.vOut St.A (M.head o)⟩
    simp only [arcCls, St.hA.vIn_head ho, nodeVolt, labVolt, add_zero]

 
theorem gArc_row {g h : St.Gap} (hgh : St.gArc g h) :
    St.gRow h ≤ St.gRow g + 1 ∧ St.gRow g ≤ St.gRow h + 1 := by
  obtain ⟨⟨d1, z⟩, hd1'⟩ := g
  obtain ⟨⟨d2, z2⟩, hd2'⟩ := h
  have hd1 : d1 ∈ St.A := hd1'
  have hd2 : d2 ∈ St.A := hd2'
  obtain ⟨x, hx, hsrc, htgt, hpos⟩ := hgh
  show St.lev d2 z2 ≤ St.lev d1 z + 1 ∧ St.lev d1 z ≤ St.lev d2 z2 + 1
  have hsrc' : x.src = Sum.inl d1 := hsrc
  have htgt' : x.tgt = Sum.inl d2 := htgt
  have hpos' : z2 = z + M.arcCls τ.ω x := hpos
  clear hsrc htgt hpos
  rcases hx with ⟨v, rfl⟩ | ⟨e, rfl⟩
  · dsimp only at hsrc' htgt' hpos'
    obtain ⟨-, h1⟩ := vIn_spec hsrc'
    obtain ⟨-, h2⟩ := vOut_spec htgt'
    have he : d2 = M.rowNext St.A d1 := St.hA.eq_rowNext hd1 hd2 (h2.trans h1.symm)
    subst he
    have hz : z2 = z + τ.ω d1 := by
      rw [hpos']
      simp only [arcCls, hsrc', nodeVolt, labVolt, add_zero]
    subst hz
    have := St.lev_rowNext hd1 z
    omega
  · dsimp only at hsrc' htgt' hpos'
    obtain ⟨-, h1⟩ := vIn_spec hsrc'
    obtain ⟨-, h2⟩ := vOut_spec htgt'
    have ho1 := St.hA.rowNext_mem hd1
    have hvo1 : M.vert (M.rowNext St.A d1) = M.vert e := (St.hA.vert_rowNext hd1).trans h1
    have hz : z2 = z + τ.ω d1 + τ.ω e := by
      rw [hpos']
      simp only [arcCls, hsrc', nodeVolt, labVolt, add_assoc]
    subst hz
    have hr1 := St.lev_rowNext hd1 z
    have hc1 : M.vert (M.σ.symm e) = M.vert (M.rowNext St.A d1) := by
      rw [hvo1, ← M.vert_σ (M.σ.symm e), Equiv.apply_symm_apply]
    have hc2 : M.vert (M.α e) = M.vert d2 := h2.symm
    have B1 := St.H_bound ho1 hc1 (z + τ.ω d1)
    have B2 := St.H_bound hd2 hc2 (z + τ.ω d1 + τ.ω e)
    have heq : St.H (M.σ.symm e, z + τ.ω d1) = St.H (M.α e, z + τ.ω d1 + τ.ω e) := by
      apply St.H_face
      · rw [Equiv.apply_symm_apply, M.face_eq_iff]
        exact ⟨1, by rw [zpow_one]; rfl⟩
      · rw [Equiv.apply_symm_apply]
        have e' : St.G (M.σ (M.α e)) = St.G e + τ.ω e := St.hG e
        rw [e']
        abel
    omega

theorem gArc_add (g h : St.Gap) (w : ℤ × ℤ) (hgh : St.gArc g h) :
    St.gArc (St.gAdd g w) (St.gAdd h w) := by
  obtain ⟨x, hx, hs, ht, hp⟩ := hgh
  refine ⟨x, hx, hs, ht, ?_⟩
  show h.1.2 + w = g.1.2 + w + M.arcCls τ.ω x
  rw [hp, add_right_comm]

 

lemma isArc_src (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v) {x : M.Arc}
    (hx : M.IsArc St.A x) : ∃ d ∈ St.A, x.src = Sum.inl d := by
  have : ∃ v, x.src = M.vIn St.A v := by
    rcases hx with ⟨v, rfl⟩ | ⟨e, rfl⟩
    · exact ⟨v, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := this
  obtain ⟨d, hd, rfl⟩ := hspan v
  exact ⟨_, St.hA.rowPrev_mem hd, hv.trans (St.hA.vIn_vert hd)⟩

lemma isArc_tgt (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v) {x : M.Arc}
    (hx : M.IsArc St.A x) : ∃ d ∈ St.A, x.tgt = Sum.inl d := by
  have : ∃ v, x.tgt = M.vOut St.A v := by
    rcases hx with ⟨v, rfl⟩ | ⟨e, rfl⟩
    · exact ⟨v, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := this
  obtain ⟨d, hd, rfl⟩ := hspan v
  exact ⟨d, hd, hv.trans (St.hA.vOut_vert hd)⟩

 
theorem reach_walk {g h : St.Gap} (hr : Relation.ReflTransGen St.gArc g h) :
    ∃ W : List M.Arc, (∀ x ∈ W, M.IsArc St.A x) ∧
      (Sum.inl g.1.1 :: W.map Arc.tgt) = W.map Arc.src ++ [Sum.inl h.1.1] ∧
      h.1.2 = g.1.2 + M.walkCls τ.ω W := by
  induction hr with
  | refl => exact ⟨[], fun x hx => by simp at hx, rfl, by simp [walkCls]⟩
  | tail _ hbc ih =>
    obtain ⟨W, hW, hch, hpos⟩ := ih
    obtain ⟨x, hx, hsrc, htgt, hp⟩ := hbc
    refine ⟨W ++ [x], fun y hy => ?_, ?_, ?_⟩
    · rcases List.mem_append.1 hy with hy | hy
      · exact hW y hy
      · rw [List.mem_singleton.1 hy]; exact hx
    · rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton,
        ← List.cons_append, hch, hsrc, htgt]
    · rw [hp, hpos, walkCls_append, add_assoc]
      simp [walkCls]

 
theorem walk_reach (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v) :
    ∀ (W : List M.Arc) (g : St.Gap) (y : M.Node), (∀ x ∈ W, M.IsArc St.A x) →
      (Sum.inl g.1.1 :: W.map Arc.tgt) = W.map Arc.src ++ [y] →
      ∃ h : St.Gap, Sum.inl h.1.1 = y ∧ h.1.2 = g.1.2 + M.walkCls τ.ω W ∧
        Relation.ReflTransGen St.gArc g h
  | [], g, y, _, hch => ⟨g, by simpa using hch, by simp [walkCls], .refl⟩
  | x :: W, g, y, hW, hch => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at hch
    obtain ⟨h1, h2⟩ := hch
    obtain ⟨d, hd, hdt⟩ := St.isArc_tgt hspan (hW x (by simp))
    obtain ⟨h, hy, hpos, hr⟩ := walk_reach hspan W ⟨(d, g.1.2 + M.arcCls τ.ω x), hd⟩ y
      (fun x' hx' => hW x' (List.mem_cons_of_mem _ hx'))
      (by show Sum.inl d :: _ = _; rw [← hdt]; exact h2)
    refine ⟨h, hy, ?_, Relation.ReflTransGen.head ⟨x, hW x (by simp), h1.symm, hdt, rfl⟩ hr⟩
    rw [hpos]
    simp only [walkCls, List.map_cons, List.sum_cons]
    abel

private lemma fr_rotate_one (x : M.Arc) (W : List M.Arc) : (x :: W).rotate 1 = W ++ [x] :=
  (List.rotate_cons_succ W x 0).trans (List.rotate_zero _)

 
theorem gSeven (hseven : ∀ W : List M.Arc, M.IsClosedWalk St.A W →
      0 ≤ det (M.walkCls τ.ω W) St.Y ∧
        (det (M.walkCls τ.ω W) St.Y = 0 → ∃ j : ℕ, M.walkCls τ.ω W = (j : ℤ) • St.Y))
    (g : St.Gap) (w : ℤ × ℤ) (hr : Relation.ReflTransGen St.gArc g (St.gAdd g w)) :
    0 ≤ det w St.Y ∧ (det w St.Y = 0 → ∃ j : ℕ, w = (j : ℤ) • St.Y) := by
  obtain ⟨W, hW, hch, hpos⟩ := St.reach_walk hr
  have hw : w = M.walkCls τ.ω W := add_left_cancel hpos
  subst hw
  cases W with
  | nil => exact ⟨by simp [walkCls, det_zero_left], fun _ => ⟨0, by simp [walkCls]⟩⟩
  | cons x W =>
    refine hseven _ ⟨List.cons_ne_nil _ _, hW, ?_⟩
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at hch
    obtain ⟨h1, h2⟩ := hch
    rw [fr_rotate_one, List.map_append, List.map_singleton, List.map_cons, ← h1]
    exact h2

 
theorem gCyc (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v)
    (hcyc : ∃ W : List M.Arc, M.IsClosedWalk St.A W ∧ M.walkCls τ.ω W = St.Y) :
    ∃ g : St.Gap, Relation.ReflTransGen St.gArc g (St.gAdd g St.Y) := by
  obtain ⟨W, hW, hcls⟩ := hcyc
  obtain ⟨x, W', rfl⟩ := List.exists_cons_of_ne_nil hW.ne_nil
  obtain ⟨d, hd, hsrc⟩ := St.isArc_src hspan (hW.arc x (by simp))
  have hchain : (x :: W').map Arc.tgt = W'.map Arc.src ++ [x.src] := by
    have := hW.chain
    rw [fr_rotate_one, List.map_append, List.map_singleton] at this
    exact this
  have hch : (Sum.inl d :: (x :: W').map Arc.tgt) = (x :: W').map Arc.src ++ [x.src] := by
    rw [hchain, List.map_cons, List.cons_append, hsrc]
  obtain ⟨h, hy, hpos, hr⟩ := St.walk_reach hspan (x :: W') ⟨(d, 0), hd⟩ x.src hW.arc hch
  refine ⟨⟨(d, 0), hd⟩, ?_⟩
  have e : h = St.gAdd ⟨(d, 0), hd⟩ St.Y := by
    apply Subtype.ext
    apply Prod.ext
    · rw [hsrc] at hy
      exact Sum.inl.inj hy
    · show h.1.2 = 0 + St.Y
      rw [hpos, hcls]
  rw [← e]
  exact hr

 

 

noncomputable def coverRowGraph (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v)
    (T : ℤ × ℤ) (hTΓ : det T St.Y = 1) (k ℓ : ℕ) (hk2 : 2 ≤ k) (hℓ2 : 2 ≤ ℓ)
    (hσk : (k : ℤ) ≤ det (τ.cls St.A) T)
    (hβ : (k : ℤ) + ℓ - 1 ≤ det (τ.cls St.A) St.Y - det (τ.cls St.A) T)
    (hNkℓ : (k : ℤ) * ℓ ≤ det (τ.cls St.A) St.Y)
    (hseven : ∀ W : List M.Arc, M.IsClosedWalk St.A W →
      0 ≤ det (M.walkCls τ.ω W) St.Y ∧
        (det (M.walkCls τ.ω W) St.Y = 0 → ∃ j : ℕ, M.walkCls τ.ω W = (j : ℤ) • St.Y))
    (hcyc : ∃ W : List M.Arc, M.IsClosedWalk St.A W ∧ M.walkCls τ.ω W = St.Y) :
    GNW.Five.RowGraph where
  X := St.Gap
  add := St.gAdd
  action_zero := St.gAdd_zero
  action_add := St.gAdd_add
  action_inj := St.gAdd_inj
  row := St.gRow
  Acls := τ.cls St.A
  row_add := St.gRow_add
  next := St.gNext
  row_next := St.gRow_next
  next_add := St.gNext_add
  same_row := St.gSame_row
  next_pow_ne := St.gNext_pow_ne
  arc := St.gArc
  arc_next := St.gArc_next
  arc_row := fun _ _ h => St.gArc_row h
  arc_add := St.gArc_add
  Γ := St.Y
  T := T
  hTΓ := hTΓ
  k := k
  ℓ := ℓ
  hk2 := hk2
  hℓ2 := hℓ2
  hσk := hσk
  hβ := hβ
  hNkℓ := hNkℓ
  seven := St.gSeven hseven
  cycΓ := St.gCyc hspan hcyc

end TightSetup

end GNW.CMap.TorusCoords
end Source_TorusFiveRowsCore

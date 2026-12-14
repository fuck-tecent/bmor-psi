import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.ChenRay.Rosser.PackedSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseSnapshotLookup.ChenRay.Rosser.Split

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source ChenRay.Rosser.PackedDom (e7e6b581bb47c9380d0874cc5c07ac896dbdb2d2).
Adapted for Goldbach Proofs.
-/

namespace ChenRay.Rosser.Packed

open Finset

lemma stepsDet_nonneg (j : ℕ) : ∀ (gs : List ℝ), (∀ g ∈ gs, 0 ≤ g ∧ g < 1) →
    ∀ T : Tab, (∀ ε k, 0 ≤ T ε k) → ∀ ε k, 0 ≤ stepsDet j gs T ε k
  | [], _, T, hT => hT
  | g :: gs, hg, T, hT => by
    have h := hg g (by simp)
    exact step_nonneg (det_valid h.1 h.2.le) (by simpa using h.2)
      (stepsDet_nonneg j gs (fun x hx => hg x (by simp [hx])) T hT)

lemma lt_passCount_iff' (j N : ℕ) (ε : Bool) (k r : ℕ) :
    r < passCount j N ε k ↔ r < N ∧ thr j ε r ≤ k := by
  rw [← mem_range, ← filter_thr_eq, mem_filter, mem_range]

lemma eq_of_lt_iff {a b : ℕ} (h : ∀ r, r < a ↔ r < b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd ((h a).2 hab) (lt_irrefl a)
  · exact hab
  · exact absurd ((h b).1 hab) (lt_irrefl b)

lemma GSE_extend (j N N' : ℕ) (E : ℕ → ℝ) (P : ℝ) (T : Tab) (ε : Bool) (k : ℕ)
    (hE0 : ∀ r, N ≤ r → E r = 0) (hNN : N ≤ N') :
    GSE j N' E P T ε k = GSE j N E P T ε k := by
  unfold GSE
  set c := passCount j N ε k
  set c' := passCount j N' ε k
  have key : c = min c' N := by
    apply eq_of_lt_iff; intro r
    rw [lt_min_iff, lt_passCount_iff', lt_passCount_iff']
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h2⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
  by_cases hc : c' ≤ N
  · rw [show c = c' by rw [key]; exact min_eq_left hc]
  · have hcN : c = N := by rw [key]; exact min_eq_right (by omega)
    rw [hcN, hE0 N le_rfl, hE0 c' (by omega), ← sum_range_add_sum_Ico _ (show N ≤ c' by omega)]
    rw [sum_eq_zero (s := Ico N c') (fun r hr => by rw [hE0 r (mem_Ico.1 hr).1, zero_mul]), add_zero]

def singleOk (s : ℕ) (d : StepData) : Bool :=
  decide (d.N = 2) && decide (d.E.length ≤ 3) && decide (d.E.getD 0 0 = 2 ^ s) &&
  decide (d.E.getD 2 0 = 0) && decide (1 ≤ d.j) && decide (0 < d.IP)

theorem dom_single (n s : ℕ) (d : StepData) (hd : singleOk s d = true) (g : ℝ) (hg0 : 0 ≤ g)
    (hg1 : g < 1) (hgE : g ≤ (Eg d 1 : ℝ) / 2 ^ s) (hgP : (2 : ℝ) ^ s / d.IP ≤ 1 - g) :
    Dom n s d (stepsDet d.j [g]) := by
  simp only [singleOk, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨⟨⟨⟨hN, hlen⟩, hE0⟩, hE2⟩, hj⟩, hIP⟩ := hd
  have hgs : ∀ x ∈ [g], 0 ≤ x ∧ x < 1 := by simp [hg0, hg1]
  have hEz : ∀ r, 2 ≤ r → (Eg d r : ℝ) / 2 ^ s = 0 := by
    intro r hr
    rcases Nat.lt_or_ge r 3 with h | h
    · have : r = 2 := by omega
      subst this; unfold Eg; rw [hE2]; simp
    · unfold Eg; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp
  refine ⟨stepsDet_nonneg d.j [g] hgs, ?_⟩
  intro T hT ε k _
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  rw [← GSE_extend d.j d.N (k + 2) _ _ T ε k (fun r hr => hEz r (by omega)) (by omega)]
  apply stepsDet_le_GSE d.j (k + 2) [g] _ _ T hgs
  · intro r _
    refine (esym_single g r).trans ?_
    rcases r with _ | _ | r
    · rw [show (Eg d 0 : ℝ) = 2 ^ s by unfold Eg; rw [hE0]; push_cast; rfl, div_self hs.ne']
      simp
    · simpa using hgE
    · simp only [show r + 1 + 1 ≠ 0 by omega, show r + 1 + 1 ≠ 1 by omega, ↓reduceIte]
      rw [hEz (r + 1 + 1) (by omega)]
  · exact div_pos hs (by exact_mod_cast hIP)
  · simpa [prodc] using hgP
  · exact hT
  · rcases Bool.eq_false_or_eq_true (pass d.j ε (k + 2) k) with h | h
    · exfalso
      rw [pass_iff] at h
      have := mul_le_thr d.j ε (k + 2) (by omega)
      have : k + 2 ≤ (k + 2) * d.j := Nat.le_mul_of_pos_right _ hj
      omega
    · exact h

def cellOk (n s : ℕ) (d : StepData) (mn md rn rd : ℕ) : Bool :=
  decide (0 < md) && decide (0 < rn) && decide (0 < d.IP) && decide (2 ^ s * rn ≤ d.IP * rd) &&
  (List.range (d.N + 1)).all (fun r => decide (2 ^ s * mn ^ r ≤ d.E.getD r 0 * r.factorial * md ^ r)) &&
  decide (n ≤ thr d.j true d.N) && decide (n ≤ thr d.j false d.N)

theorem dom_cell (n s : ℕ) (d : StepData) (mn md rn rd : ℕ) (hd : cellOk n s d mn md rn rd = true)
    (gs : List ℝ) (hg : ∀ g ∈ gs, 0 ≤ g ∧ g < 1) (hm : lsum gs ≤ (mn : ℝ) / md)
    (hP : (rd : ℝ) / rn ≤ prodc gs) : Dom n s d (stepsDet d.j gs) := by
  simp only [cellOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hd
  obtain ⟨⟨⟨⟨⟨⟨hmd, hrn⟩, hIP⟩, hPd⟩, hEd⟩, hT1⟩, hT2⟩ := hd
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  have hmd' : (0 : ℝ) < md := by exact_mod_cast hmd
  have hrn' : (0 : ℝ) < rn := by exact_mod_cast hrn
  have hIP' : (0 : ℝ) < d.IP := by exact_mod_cast hIP
  have hg0 : ∀ g ∈ gs, 0 ≤ g := fun g h => (hg g h).1
  refine ⟨stepsDet_nonneg d.j gs hg, ?_⟩
  intro T hT ε k hk
  apply stepsDet_le_GSE d.j d.N gs _ _ T hg
  · intro r hr
    refine (esym_le hg0 r).trans ?_
    have hl : 0 ≤ lsum gs := lsum_nonneg hg0
    have h1 : lsum gs ^ r / r.factorial ≤ ((mn : ℝ) / md) ^ r / r.factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hl hm r) (by positivity)
    refine h1.trans ?_
    have h2 := hEd r (by omega)
    have h2' : (2 : ℝ) ^ s * (mn : ℝ) ^ r ≤ (Eg d r : ℝ) * r.factorial * (md : ℝ) ^ r := by
      exact_mod_cast h2
    have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
    rw [div_pow, div_div, div_le_div_iff₀ (by positivity) hs]
    nlinarith [pow_pos hmd' r]
  · exact div_pos hs hIP'
  · refine le_trans ?_ hP
    rw [div_le_div_iff₀ hIP' hrn']
    have h : ((2 ^ s * rn : ℕ) : ℝ) ≤ ((d.IP * rd : ℕ) : ℝ) := by exact_mod_cast hPd
    push_cast at h; linarith
  · exact hT
  · rcases Bool.eq_false_or_eq_true (pass d.j ε d.N k) with h | h
    · exfalso
      rw [pass_iff] at h
      cases ε <;> omega
    · exact h

end ChenRay.Rosser.Packed

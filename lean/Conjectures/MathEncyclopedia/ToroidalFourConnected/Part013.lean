import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part000
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part002
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part004
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part005
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusFiveDiscWPair
namespace GNW.FiveW

 
lemma ws_rev {n : ℕ} (Q : Pairing n) (hnc : Q.NonCrossing) {i i' : Fin n} (hii : i < i')
    (h1 : i' < Q.π i) : Q.π i' < Q.π i := by
  rcases lt_trichotomy (Q.π i') (Q.π i) with h | h | h
  · exact h
  · exfalso
    have := congrArg Q.π h
    rw [Q.invol, Q.invol] at this
    exact absurd this (ne_of_gt hii)
  · exact absurd h (fun h' => hnc i i' hii h1 h')

 
lemma ws_dec_eq (f : ℕ → ℕ) (l w h : ℕ)
    (hdec : ∀ i i', l ≤ i → i < i' → i' < l + h → f i' < f i)
    (hrange : ∀ i, l ≤ i → i < l + h → w ≤ f i ∧ f i < w + h) :
    ∀ i, l ≤ i → i < l + h → f i = l + w + h - 1 - i := by
  have hup : ∀ d, d < h → f (l + d) + d ≤ w + h - 1 := by
    intro d hd
    induction d with
    | zero => have := (hrange l le_rfl (by omega)).2; simp only [Nat.add_zero]; omega
    | succ d ih =>
      have h1 := ih (by omega)
      have h2 := hdec (l + d) (l + (d + 1)) (by omega) (by omega) (by omega)
      omega
  have hlo : ∀ d, d < h → w + d ≤ f (l + h - 1 - d) := by
    intro d hd
    induction d with
    | zero => have := (hrange (l + h - 1 - 0) (by omega) (by omega)).1; omega
    | succ d ih =>
      have h1 := ih (by omega)
      have h2 := hdec (l + h - 1 - (d + 1)) (l + h - 1 - d) (by omega) (by omega) (by omega)
      omega
  intro i hi1 hi2
  have a := hup (i - l) (by omega)
  have b := hlo (l + h - 1 - i) (by omega)
  rw [show l + (i - l) = i by omega] at a
  rw [show l + h - 1 - (l + h - 1 - i) = i by omega] at b
  omega

 
theorem ws_pair_eq {n : ℕ} (Q : Pairing n) (hnc : Q.NonCrossing) (l w h : ℕ) (hlw : l + h ≤ w)
    (hlo : ∀ i : Fin n, l ≤ i.val → i.val < l + h → w ≤ (Q.π i).val ∧ (Q.π i).val < w + h)
    (hhi : ∀ i : Fin n, w ≤ i.val → i.val < w + h → l ≤ (Q.π i).val ∧ (Q.π i).val < l + h) :
    ∀ i : Fin n, ((l ≤ i.val ∧ i.val < l + h) ∨ (w ≤ i.val ∧ i.val < w + h)) →
      (Q.π i).val = l + w + h - 1 - i.val := by
  let f : ℕ → ℕ := fun i => if hi : i < n then (Q.π ⟨i, hi⟩).val else 0
  have hfv : ∀ i : Fin n, f i.val = (Q.π i).val := fun i => by simp [f, i.isLt]
  have hlow : ∀ i : Fin n, l ≤ i.val → i.val < l + h → (Q.π i).val = l + w + h - 1 - i.val := by
    intro i hi1 hi2
    have key := ws_dec_eq f l w h
      (fun a a' ha haa ha' => by
        have han : a' < n := by
          obtain ⟨h1', h2⟩ := hlo i hi1 hi2; have := (Q.π i).isLt; omega
        have hb := hlo ⟨a, by omega⟩ ha (by simp; omega)
        rw [hfv ⟨a, by omega⟩, hfv ⟨a', han⟩]
        exact ws_rev Q hnc (i := ⟨a, by omega⟩) (i' := ⟨a', han⟩) (by simp [Fin.lt_def]; omega)
          (by simp [Fin.lt_def]; omega))
      (fun a ha ha' => by
        have han : a < n := by
          obtain ⟨h1', h2⟩ := hlo i hi1 hi2; have := (Q.π i).isLt; omega
        rw [hfv ⟨a, han⟩]
        exact hlo ⟨a, han⟩ ha ha') i.val hi1 hi2
    rw [← hfv i]; exact key
  intro i hi
  rcases hi with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩
  · exact hlow i hi1 hi2
  · have h1 := hhi i hi1 hi2
    have h2 := hlow (Q.π i) h1.1 h1.2
    rw [Q.invol] at h2
    omega

 

theorem ws_pair_gen {N : ℕ} (Q : Pairing N) (hnc : Q.NonCrossing) (h : ℕ) (σ τ : ℕ → ℕ)
    (hσ : ∀ k k', k < k' → k' < h → σ k < σ k') (hτ : ∀ k k', k < k' → k' < h → τ k < τ k')
    (hστ : ∀ k k', k < h → k' < h → σ k < τ k') (hσN : ∀ k, k < h → σ k < N)
    (hmap : ∀ k (hk : k < h), ∃ k', k' < h ∧ (Q.π ⟨σ k, hσN k hk⟩).val = τ k') :
    ∀ k (hk : k < h), (Q.π ⟨σ k, hσN k hk⟩).val = τ (h - 1 - k) := by
  choose! g hg using hmap
  
  have hτr : ∀ k k', k < h → k' < h → τ k < τ k' → k < k' := by
    intro k k' hk hk' hlt
    by_contra hc
    rcases Nat.lt_or_ge k' k with h1 | h1
    · exact absurd (hτ k' k h1 hk) (by omega)
    · have : k = k' := by omega
      subst this; omega
  have hdec : ∀ i i', 0 ≤ i → i < i' → i' < 0 + h → g i' < g i := by
    intro i i' _ hii hi'
    have hi : i < h := by omega
    have h1 := (hg i hi).2
    have h2 := (hg i' (by omega)).2
    have hrev := ws_rev Q hnc (i := ⟨σ i, hσN i hi⟩) (i' := ⟨σ i', hσN i' (by omega)⟩)
      (by simp [Fin.lt_def]; exact hσ i i' hii (by omega))
      (by simp [Fin.lt_def]; rw [h1]; exact hστ i' (g i) (by omega) (hg i hi).1)
    simp only [Fin.lt_def] at hrev
    rw [h1, h2] at hrev
    exact hτr _ _ (hg i' (by omega)).1 (hg i hi).1 hrev
  have key := ws_dec_eq g 0 0 h hdec (fun i _ hi => ⟨Nat.zero_le _, by simpa using (hg i (by omega)).1⟩)
  intro k hk
  rw [(hg k hk).2, key k (Nat.zero_le _) (by omega)]
  congr 1
  omega

end GNW.FiveW
end Source_TorusFiveDiscWPair

section Source_TorusSixLeavesAux
open Equiv Function Fin.NatCast

namespace GNW.CMap

 
theorem layout_sign_class (nK m p nR : ℕ) (s : ℕ → ℤ) (hpm : p < m)
    (hi_up : ∀ t : ℕ, t ≤ p → s t = 1)
    (hi_down : ∀ t : ℕ, p < t → t ≤ m → s t = -1)
    (sR : ∀ t : ℕ, m < t → t ≤ m + nR → s t = -1)
    (lo_last : s (m + 1 + nR) = 1 ∨ s (m + 1 + nR) = 0)
    (lo_up : ∀ t : ℕ, 0 < t → t < m - p → s (m + 1 + nR + t) = 1)
    (lo_down : ∀ t : ℕ, m - p ≤ t → t < m → s (m + 1 + nR + t) = -1)
    (lo_first : s (2 * m + 1 + nR) = -1 ∨ s (2 * m + 1 + nR) = 0)
    (sL : ∀ t : ℕ, 2 * m + 1 + nR < t → t < nK → s t = 1) (t : ℕ) (ht : t < nK) :
    (s t = 1 ∧ (t ≤ p ∨ (m + 1 + nR ≤ t ∧ t ≤ 2 * m + nR - p) ∨ 2 * m + 1 + nR < t)) ∨
    (s t = -1 ∧ ((p < t ∧ t ≤ m + nR) ∨ (2 * m + nR - p < t ∧ t ≤ 2 * m + 1 + nR))) ∨
    (s t = 0 ∧ (t = m + 1 + nR ∨ t = 2 * m + 1 + nR)) := by
  by_cases h1 : t ≤ p
  · exact Or.inl ⟨hi_up t h1, Or.inl h1⟩
  by_cases h2 : t ≤ m
  · exact Or.inr (Or.inl ⟨hi_down t (by omega) h2, Or.inl ⟨by omega, by omega⟩⟩)
  by_cases h3 : t ≤ m + nR
  · exact Or.inr (Or.inl ⟨sR t (by omega) h3, Or.inl ⟨by omega, h3⟩⟩)
  by_cases h4 : t = m + 1 + nR
  · subst h4
    rcases lo_last with h | h
    · exact Or.inl ⟨h, Or.inr (Or.inl ⟨le_refl _, by omega⟩)⟩
    · exact Or.inr (Or.inr ⟨h, Or.inl rfl⟩)
  by_cases h5 : t < 2 * m + 1 + nR
  · obtain ⟨u, rfl⟩ : ∃ u, t = m + 1 + nR + u := ⟨t - (m + 1 + nR), by omega⟩
    by_cases h6 : u < m - p
    · exact Or.inl ⟨lo_up u (by omega) h6, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
    · exact Or.inr (Or.inl ⟨lo_down u (by omega) (by omega), Or.inr ⟨by omega, by omega⟩⟩)
  by_cases h7 : t = 2 * m + 1 + nR
  · subst h7
    rcases lo_first with h | h
    · exact Or.inr (Or.inl ⟨h, Or.inr ⟨by omega, le_refl _⟩⟩)
    · exact Or.inr (Or.inr ⟨h, Or.inr rfl⟩)
  · exact Or.inl ⟨sL t (by omega) ht, Or.inr (Or.inr (by omega))⟩

 
theorem layout_sign_change (nK m p nR : ℕ) (s : ℕ → ℤ) (hpm : p < m)
    (hsize : 2 * m + 2 + nR ≤ nK)
    (hi_up : ∀ t : ℕ, t ≤ p → s t = 1)
    (hi_down : ∀ t : ℕ, p < t → t ≤ m → s t = -1)
    (sR : ∀ t : ℕ, m < t → t ≤ m + nR → s t = -1)
    (lo_last : s (m + 1 + nR) = 1 ∨ s (m + 1 + nR) = 0)
    (lo_up : ∀ t : ℕ, 0 < t → t < m - p → s (m + 1 + nR + t) = 1)
    (lo_down : ∀ t : ℕ, m - p ≤ t → t < m → s (m + 1 + nR + t) = -1)
    (lo_first : s (2 * m + 1 + nR) = -1 ∨ s (2 * m + 1 + nR) = 0)
    (sL : ∀ t : ℕ, 2 * m + 1 + nR < t → t < nK → s t = 1) (b : ℕ) (hb : b < nK)
    (_h0 : s b ≠ 0) (hsum : s b + s ((b + 1) % nK) = 0) :
    b = p ∨ b = m + nR ∨ b = m + 1 + nR + (m - p - 1) ∨ b = 2 * m + 1 + nR := by
  have hb' : (b + 1) % nK < nK := Nat.mod_lt _ (by omega)
  have hc := layout_sign_class nK m p nR s hpm hi_up hi_down sR lo_last lo_up lo_down lo_first
    sL b hb
  have hc' := layout_sign_class nK m p nR s hpm hi_up hi_down sR lo_last lo_up lo_down lo_first
    sL _ hb'
  have hmod : (b + 1) % nK = b + 1 ∨ ((b + 1) % nK = 0 ∧ b + 1 = nK) := by
    rcases Nat.lt_or_ge (b + 1) nK with h | h
    · exact Or.inl (Nat.mod_eq_of_lt h)
    · have h' : b + 1 = nK := by omega
      exact Or.inr ⟨by rw [h', Nat.mod_self], h'⟩
  generalize (b + 1) % nK = b' at hc' hmod hsum
  rcases hc with ⟨h1, r1⟩ | ⟨h1, r1⟩ | ⟨h1, r1⟩ <;>
    rcases hc' with ⟨h2, r2⟩ | ⟨h2, r2⟩ | ⟨h2, r2⟩ <;> omega

 
theorem card_le_three_of_cover {α : Type*} [DecidableEq α] (L : Finset α) (A B C : α → Prop)
    (hcov : ∀ i ∈ L, A i ∨ B i ∨ C i)
    (hA : ∀ i ∈ L, ∀ j ∈ L, A i → A j → i = j)
    (hB : ∀ i ∈ L, ∀ j ∈ L, B i → B j → i = j)
    (hC : ∀ i ∈ L, ∀ j ∈ L, C i → C j → i = j) : L.card ≤ 3 := by
  classical
  have h1 : (L.filter A).card ≤ 1 := Finset.card_le_one.2 fun i hi j hj =>
    hA i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hi).2
      (Finset.mem_filter.1 hj).2
  have h2 : (L.filter B).card ≤ 1 := Finset.card_le_one.2 fun i hi j hj =>
    hB i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hi).2
      (Finset.mem_filter.1 hj).2
  have h3 : (L.filter C).card ≤ 1 := Finset.card_le_one.2 fun i hi j hj =>
    hC i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hi).2
      (Finset.mem_filter.1 hj).2
  have hsub : L ⊆ L.filter A ∪ L.filter B ∪ L.filter C := by
    intro i hi
    rcases hcov i hi with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hi, h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hi, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hi, h⟩)
  have h4 := Finset.card_le_card hsub
  have h5 := Finset.card_union_le (L.filter A ∪ L.filter B) (L.filter C)
  have h6 := Finset.card_union_le (L.filter A) (L.filter B)
  omega

 

theorem leaves_le_three_core {nK : ℕ} (P : Pairing nK) (sgn : Fin nK → ℤ)
    (hfix : ∀ j, P.π j = j ↔ sgn j = 0) (hopp : ∀ j, P.π j ≠ j → sgn j + sgn (P.π j) = 0)
    (e idx : ℕ → Fin nK) (m p nR : ℕ) (hpm : p < m) (hsize : 2 * m + 2 + nR ≤ nK)
    (he_inj : ∀ a b, a < nK → b < nK → e a = e b → a = b)
    (he_surj : ∀ i, ∃ q, q < nK ∧ e q = i)
    (hleaf : ∀ i, P.π i ≠ i → (P.π i).val = (i.val + 1) % nK →
      ∃ b, b < nK ∧ i = idx b ∧ P.π (e b) = e ((b + 1) % nK))
    (hi_up : ∀ t : ℕ, t ≤ p → sgn (e t) = 1)
    (hi_down : ∀ t : ℕ, p < t → t ≤ m → sgn (e t) = -1)
    (sR : ∀ t : ℕ, m < t → t ≤ m + nR → sgn (e t) = -1)
    (lo_last : sgn (e (m + 1 + nR)) = 1 ∨ sgn (e (m + 1 + nR)) = 0)
    (lo_up : ∀ t : ℕ, 0 < t → t < m - p → sgn (e (m + 1 + nR + t)) = 1)
    (lo_down : ∀ t : ℕ, m - p ≤ t → t < m → sgn (e (m + 1 + nR + t)) = -1)
    (lo_first : sgn (e (2 * m + 1 + nR)) = -1 ∨ sgn (e (2 * m + 1 + nR)) = 0)
    (sL : ∀ t : ℕ, 2 * m + 1 + nR < t → t < nK → sgn (e t) = 1)
    (hpeak : ¬ (P.π (e p) = e (p + 1) ∧
      P.π (e (m + 1 + nR + (m - p - 1))) = e (m + 1 + nR + (m - p)))) :
    P.leaves.card ≤ 3 := by
  classical
  have hcls : ∀ t, t < nK →
      (sgn (e t) = 1 ∧ (t ≤ p ∨ (m + 1 + nR ≤ t ∧ t ≤ 2 * m + nR - p) ∨ 2 * m + 1 + nR < t)) ∨
      (sgn (e t) = -1 ∧ ((p < t ∧ t ≤ m + nR) ∨ (2 * m + nR - p < t ∧ t ≤ 2 * m + 1 + nR))) ∨
      (sgn (e t) = 0 ∧ (t = m + 1 + nR ∨ t = 2 * m + 1 + nR)) :=
    layout_sign_class nK m p nR (fun t => sgn (e t)) hpm hi_up hi_down sR lo_last lo_up lo_down
      lo_first sL
  have hchg : ∀ b, b < nK → sgn (e b) ≠ 0 → sgn (e b) + sgn (e ((b + 1) % nK)) = 0 →
      b = p ∨ b = m + nR ∨ b = m + 1 + nR + (m - p - 1) ∨ b = 2 * m + 1 + nR :=
    layout_sign_change nK m p nR (fun t => sgn (e t)) hpm hsize hi_up hi_down sR lo_last lo_up
      lo_down lo_first sL
  have hsucc : ∀ b, b < nK → (b + 1) % nK ≠ b := by
    intro b hb h
    rcases Nat.lt_or_ge (b + 1) nK with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at h
      omega
    · rw [show b + 1 = nK by omega, Nat.mod_self] at h
      omega
  refine card_le_three_of_cover P.leaves
    (fun i => (i = idx p ∧ P.π (e p) = e (p + 1)) ∨
      (i = idx (m + 1 + nR + (m - p - 1)) ∧
        P.π (e (m + 1 + nR + (m - p - 1))) = e (m + 1 + nR + (m - p))))
    (fun i => (P.π i = i ∧ i = e (m + 1 + nR)) ∨
      (i = idx (m + nR) ∧ P.π (e (m + nR)) = e (m + 1 + nR)))
    (fun i => (P.π i = i ∧ i = e (2 * m + 1 + nR)) ∨
      (i = idx (2 * m + 1 + nR) ∧
        P.π (e (2 * m + 1 + nR)) = e ((2 * m + 1 + nR + 1) % nK)))
    ?_ ?_ ?_ ?_
  · intro i hi
    have hi' : P.π i = i ∨ (P.π i).val = (i.val + 1) % nK := by
      simpa [Pairing.leaves] using hi
    by_cases hfx : P.π i = i
    · obtain ⟨q, hq, rfl⟩ := he_surj i
      have h0 : sgn (e q) = 0 := (hfix _).1 hfx
      rcases hcls q hq with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, r⟩
      · omega
      · omega
      · rcases r with rfl | rfl
        · exact Or.inr (Or.inl (Or.inl ⟨hfx, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hfx, rfl⟩))
    · have hl := hi'.resolve_left hfx
      obtain ⟨b, hb, rfl, hπb⟩ := hleaf i hfx hl
      have hne : P.π (e b) ≠ e b := by
        rw [hπb]
        intro h
        exact hsucc b hb (he_inj _ _ (Nat.mod_lt _ (by omega)) hb h)
      have h0 : sgn (e b) ≠ 0 := fun h => hne ((hfix _).2 h)
      have hsum : sgn (e b) + sgn (e ((b + 1) % nK)) = 0 := by
        rw [← hπb]
        exact hopp _ hne
      rcases hchg b hb h0 hsum with h | h | h | h
      · rw [h, Nat.mod_eq_of_lt (show p + 1 < nK by omega)] at hπb
        exact Or.inl (Or.inl ⟨by rw [h], hπb⟩)
      · rw [h, Nat.mod_eq_of_lt (show m + nR + 1 < nK by omega),
          show m + nR + 1 = m + 1 + nR by omega] at hπb
        exact Or.inr (Or.inl (Or.inr ⟨by rw [h], hπb⟩))
      · rw [h, Nat.mod_eq_of_lt (show m + 1 + nR + (m - p - 1) + 1 < nK by omega),
          show m + 1 + nR + (m - p - 1) + 1 = m + 1 + nR + (m - p) by omega] at hπb
        exact Or.inl (Or.inr ⟨by rw [h], hπb⟩)
      · rw [h] at hπb
        exact Or.inr (Or.inr (Or.inr ⟨by rw [h], hπb⟩))
  · intro i _ j _ hi hj
    rcases hi with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases hj with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · rfl
    · exact absurd ⟨h1, h2⟩ hpeak
    · exact absurd ⟨h2, h1⟩ hpeak
    · rfl
  · intro i _ j _ hi hj
    have key : ∀ k, P.π k = k → k = e (m + 1 + nR) →
        P.π (e (m + nR)) = e (m + 1 + nR) → False := by
      intro k hfx hk hπ
      subst hk
      have h := congrArg P.π hπ
      rw [P.invol, hfx] at h
      have := he_inj _ _ (by omega) (by omega) h
      omega
    rcases hi with ⟨hf1, rfl⟩ | ⟨rfl, h1⟩ <;> rcases hj with ⟨hf2, rfl⟩ | ⟨rfl, h2⟩
    · rfl
    · exact (key _ hf1 rfl h2).elim
    · exact (key _ hf2 rfl h1).elim
    · rfl
  · intro i _ j _ hi hj
    have key : ∀ k, P.π k = k → k = e (2 * m + 1 + nR) →
        P.π (e (2 * m + 1 + nR)) = e ((2 * m + 1 + nR + 1) % nK) → False := by
      intro k hfx hk hπ
      subst hk
      rw [hfx] at hπ
      exact hsucc _ (by omega) (he_inj _ _ (by omega) (Nat.mod_lt _ (by omega)) hπ).symm
    rcases hi with ⟨hf1, rfl⟩ | ⟨rfl, h1⟩ <;> rcases hj with ⟨hf2, rfl⟩ | ⟨rfl, h2⟩
    · rfl
    · exact (key _ hf1 rfl h2).elim
    · exact (key _ hf2 rfl h1).elim
    · rfl

 

theorem layout_mod {nK : ℕ} [NeZero nK] (j₀ dir : Fin nK) (t : ℕ) :
    j₀ + ((t % nK : ℕ) : Fin nK) * dir = j₀ + (t : Fin nK) * dir := by
  rw [show ((t % nK : ℕ) : Fin nK) = (t : Fin nK) from Fin.ext (by simp)]

theorem layout_succ {nK : ℕ} [NeZero nK] (j₀ dir : Fin nK) (t : ℕ) :
    j₀ + ((t + 1 : ℕ) : Fin nK) * dir = j₀ + (t : Fin nK) * dir + dir := by
  push_cast
  open Fin.CommRing in ring

theorem layout_inj {nK : ℕ} [NeZero nK] (j₀ dir : Fin nK) (hdir : dir = 1 ∨ dir = -1)
    (a b : ℕ) (ha : a < nK) (hb : b < nK)
    (h : j₀ + (a : Fin nK) * dir = j₀ + (b : Fin nK) * dir) : a = b := by
  have hdd : dir * dir = 1 := by
    rcases hdir with rfl | rfl <;> simp
  have h2 : (a : Fin nK) * dir = (b : Fin nK) * dir := add_left_cancel h
  have h1 : (a : Fin nK) = (b : Fin nK) := by
    calc (a : Fin nK) = (a : Fin nK) * dir * dir := by rw [mul_assoc, hdd, mul_one]
      _ = (b : Fin nK) * dir * dir := by rw [h2]
      _ = (b : Fin nK) := by rw [mul_assoc, hdd, mul_one]
  have h3 := congrArg Fin.val h1
  simp only [Fin.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h3
  exact h3

theorem layout_surj {nK : ℕ} [NeZero nK] (j₀ dir : Fin nK) (hdir : dir = 1 ∨ dir = -1)
    (i : Fin nK) : ∃ q, q < nK ∧ j₀ + (q : Fin nK) * dir = i := by
  have hdd : dir * dir = 1 := by
    rcases hdir with rfl | rfl <;> simp
  refine ⟨((i - j₀) * dir).val, Fin.isLt _, ?_⟩
  rw [Fin.cast_val_eq_self, mul_assoc, hdd, mul_one]
  abel

theorem layout_leaf {nK : ℕ} [NeZero nK] (P : Pairing nK) (j₀ dir : Fin nK)
    (hdir : dir = 1 ∨ dir = -1) (i : Fin nK) (hl : (P.π i).val = (i.val + 1) % nK) :
    ∃ b, b < nK ∧ i = (if dir = 1 then j₀ + (b : Fin nK) * dir
        else j₀ + (((b + 1) % nK : ℕ) : Fin nK) * dir) ∧
      P.π (j₀ + (b : Fin nK) * dir) = j₀ + (((b + 1) % nK : ℕ) : Fin nK) * dir := by
  have hπ : P.π i = i + 1 := by
    apply Fin.ext
    rw [hl, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  obtain ⟨q, hq, hqi⟩ := layout_surj j₀ dir hdir i
  by_cases hd : dir = 1
  · refine ⟨q, hq, by rw [ite_eq_left hd, hqi], ?_⟩
    rw [hqi, hπ, layout_mod, layout_succ, hqi, hd]
  · have hd' : dir = -1 := hdir.resolve_left hd
    have hn : 0 < nK := Nat.pos_of_ne_zero (NeZero.ne nK)
    have hback : j₀ + ((q + nK - 1 : ℕ) : Fin nK) * dir + dir = i := by
      rw [← layout_succ, show q + nK - 1 + 1 = q + nK by omega, ← layout_mod,
        Nat.add_mod_right, layout_mod, hqi]
    have hb1 : j₀ + (((q + nK - 1) % nK : ℕ) : Fin nK) * dir = i + 1 := by
      rw [layout_mod, ← hback, hd']
      abel
    have hb2 : j₀ + ((((q + nK - 1) % nK + 1) % nK : ℕ) : Fin nK) * dir = i := by
      rw [layout_mod, layout_succ, layout_mod, hback]
    refine ⟨(q + nK - 1) % nK, Nat.mod_lt _ hn, ?_, ?_⟩
    · rw [ite_eq_right hd, hb2]
    · rw [hb1, hb2, ← hπ, P.invol]

end GNW.CMap
end Source_TorusSixLeavesAux

section Source_PlanarFromMap
open Classical

namespace GNW

namespace PGraph

section ofRotation

variable {V : Type*} {H : SimpleGraph V} (ρ : H.RotationSystem)

 
noncomputable def rotOf (v u : V) : V :=
  if h : H.Adj v u then (ρ.σ ⟨(v, u), h⟩).snd else u

lemma rotOf_eq {v u : V} (h : H.Adj v u) : rotOf ρ v u = (ρ.σ ⟨(v, u), h⟩).snd := dif_pos h

lemma rotOf_adj {v u : V} (h : H.Adj v u) : H.Adj v (rotOf ρ v u) := by
  rw [rotOf_eq ρ h]
  have := (ρ.σ ⟨(v, u), h⟩).adj
  rwa [ρ.fst_σ] at this

 
lemma σ_toProd (d : H.Dart) : (ρ.σ d).toProd = (d.fst, rotOf ρ d.fst d.snd) := by
  ext
  · exact ρ.fst_σ d
  · rw [rotOf_eq ρ d.adj]

lemma fst_σ_pow (d : H.Dart) (n : ℕ) : ((ρ.σ ^ n) d).fst = d.fst := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ρ.fst_σ, ih]

lemma rotOf_iterate {v u : V} (h : H.Adj v u) (n : ℕ) :
    (rotOf ρ v)^[n] u = ((ρ.σ ^ n) ⟨(v, u), h⟩).snd := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', Equiv.Perm.mul_apply]
    have h1 := congrArg Prod.snd (σ_toProd ρ ((ρ.σ ^ n) ⟨(v, u), h⟩))
    simp only at h1
    rw [h1, fst_σ_pow]

 
theorem jordan_of_sphere [Fintype V] (hs : ρ.toCMap.IsSphere) (E : V → V → Prop)
    (hEs : ∀ {u v}, E u v → E v u) (hEa : ∀ {u v}, E u v → H.Adj u v)
    (hEv : ∀ v, Even ((Finset.univ : Finset V).filter (fun u => E v u)).card) :
    ∃ s : V → V → Bool, (∀ {u v}, H.Adj u v → s v (rotOf ρ v u) = s u v) ∧
      (∀ {u v}, H.Adj u v → (s u v ≠ s v u ↔ E u v)) := by
  let Ed : Finset H.Dart := Finset.univ.filter (fun d => E d.fst d.snd)
  have hmem : ∀ d, d ∈ Ed ↔ E d.fst d.snd := by
    intro d; simp [Ed]
  have hE : ∀ d ∈ Ed, ρ.toCMap.α d ∈ Ed := by
    intro d hd
    rw [hmem] at hd ⊢
    simpa using hEs hd
  have hev : ∀ x, Even (Ed.filter fun d => ρ.toCMap.vert d = x).card := by
    intro x
    obtain ⟨d0, rfl⟩ := ρ.toCMap.vert_surjective x
    have hcard : (Ed.filter fun d => ρ.toCMap.vert d = ρ.toCMap.vert d0).card =
        ((Finset.univ : Finset V).filter (fun u => E d0.fst u)).card := by
      apply Finset.card_bij (fun d _ => d.snd)
      · intro d hd
        rw [Finset.mem_filter, hmem, ρ.vert_eq_vert_iff] at hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hd.2]; exact hd.1
      · intro d hd e he hde
        rw [Finset.mem_filter, ρ.vert_eq_vert_iff] at hd he
        apply SimpleGraph.Dart.ext
        exact Prod.ext (hd.2.trans he.2.symm) hde
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨⟨(d0.fst, u), hEa hu⟩, ?_, rfl⟩
        rw [Finset.mem_filter, hmem, ρ.vert_eq_vert_iff]
        exact ⟨hu, rfl⟩
    rw [hcard]; exact hEv d0.fst
  obtain ⟨s, hface, hside⟩ := ρ.toCMap.even_side hs Ed hE hev
  refine ⟨fun u v => if h : H.Adj u v then decide (s ⟨(u, v), h⟩) else false, ?_, ?_⟩
  · intro u v h
    have h' := rotOf_adj ρ h.symm
    dsimp only
    rw [dif_pos h', dif_pos h]
    have hφ : ρ.toCMap.φ ⟨(u, v), h⟩ = ⟨(v, rotOf ρ v u), h'⟩ := by
      apply SimpleGraph.Dart.ext
      rw [CMap.φ_apply, SimpleGraph.RotationSystem.toCMap_α_apply, SimpleGraph.RotationSystem.toCMap_σ,
        σ_toProd]
      rfl
    rw [← hφ]
    exact decide_eq_decide.2 (hface _)
  · intro u v h
    dsimp only
    rw [dif_pos h, dif_pos h.symm]
    have hα : ρ.toCMap.α ⟨(u, v), h⟩ = ⟨(v, u), h.symm⟩ := rfl
    have key := hside ⟨(u, v), h⟩
    rw [hmem, hα] at key
    change E u v ↔ _ at key
    rw [key]
    by_cases h1 : s ⟨(u, v), h⟩ <;> by_cases h2 : s ⟨(v, u), h.symm⟩ <;> simp [h1, h2]

variable [Fintype V]

 
noncomputable def ofRotation (hc : H.Connected) (he : ρ.euler = 2) : PGraph V where
  verts := Finset.univ
  adj := H.Adj
  adj_symm h := h.symm
  adj_irrefl _ := H.irrefl
  adj_mem _ := Finset.mem_univ _
  rot := rotOf ρ
  rot_adj h := rotOf_adj ρ h
  rot_inj := by
    intro v u w hu hw h
    rw [rotOf_eq ρ hu, rotOf_eq ρ hw] at h
    have h1 : ρ.σ ⟨(v, u), hu⟩ = ρ.σ ⟨(v, w), hw⟩ := by
      apply SimpleGraph.Dart.ext
      refine Prod.ext ?_ h
      exact (ρ.fst_σ ⟨(v, u), hu⟩).trans (ρ.fst_σ ⟨(v, w), hw⟩).symm
    exact congrArg (fun d : H.Dart => d.toProd.2) (ρ.σ.injective h1)
  rot_orbit := by
    intro v u w hu hw
    obtain ⟨n, hn⟩ := (ρ.sameCycle ⟨(v, u), hu⟩ ⟨(v, w), hw⟩ rfl).exists_nat_pow_eq
    exact ⟨n, by rw [rotOf_iterate ρ hu, hn]⟩
  jordan := by
    intro E hEs hEa hEv
    by_cases hV : 2 ≤ Nat.card V
    · have hs : ρ.toCMap.IsSphere :=
        ⟨ρ.toCMap_connected_of_connected hc,
          (ρ.euler_eq_toCMap_euler_of_connected hc hV) ▸ he⟩
      exact jordan_of_sphere ρ hs E hEs hEa hEv
    · refine ⟨fun _ _ => false, fun _ => rfl, fun {u v} h => ?_⟩
      exfalso
      have : Nontrivial V := ⟨⟨u, v, H.ne_of_adj h⟩⟩
      have := Finite.one_lt_card_iff_nontrivial.2 this
      omega

@[simp] lemma ofRotation_verts (hc : H.Connected) (he : ρ.euler = 2) :
    (ofRotation ρ hc he).verts = Finset.univ := rfl

@[simp] lemma ofRotation_adj (hc : H.Connected) (he : ρ.euler = 2) :
    (ofRotation ρ hc he).adj = H.Adj := rfl

@[simp] lemma ofRotation_rot (hc : H.Connected) (he : ρ.euler = 2) :
    (ofRotation ρ hc he).rot = rotOf ρ := rfl

end ofRotation

end PGraph

 
theorem pgraph_of_planar {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hp : G.IsPlanar) :
    ∃ P : PGraph V, P.verts = Finset.univ ∧ ∀ u v, P.adj u v ↔ G.Adj u v := by
  obtain ⟨H, hGH, hc, ρ, he⟩ := hp
  let P := PGraph.ofRotation ρ hc he
  let D : P.SubData :=
    { W := Finset.univ
      K := G.Adj
      K_symm := fun h => h.symm
      K_adj := fun h => hGH h
      K_mem := fun _ => Finset.mem_univ _
      W_sub := fun _ _ => Finset.mem_univ _ }
  exact ⟨P.restrict D, rfl, fun _ _ => Iff.rfl⟩

end GNW
end Source_PlanarFromMap

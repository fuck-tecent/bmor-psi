import Mathlib

open Finset
namespace PairTriple

def coeff (E R D : Finset ℕ) : ℝ :=
  if D.card = 1 then (if E = ∅ then (3 : ℝ) else 2)
  else if D.card = 2 ∧ (E = ∅ ∨ (D ∩ E).card = 1) then -1
  else if E ≠ ∅ ∧ D = R then -1
  else 0

theorem singleton_ps (a : ℕ) (g : Finset ℕ → ℝ) :
  ∑ D ∈ ({a} : Finset ℕ).powerset, g D = g ∅ + g {a} := by
  simpa using sum_powerset_insert (s := (∅ : Finset ℕ)) (a := a) (by simp) g

set_option maxHeartbeats 3000000 in
theorem five0 (a b c d e : ℕ) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (f : Finset ℕ → ℝ) :
    (∑ S ∈ ({a,b,c,d,e} : Finset ℕ).powerset,
      if (S.card ≤ 1 ∨ (S.card = 2 ∧ S ≠ ∅) ∨
        ((∅ : Finset ℕ) ≠ ∅ ∧ S = {c,d,e})) then f S else 0) +
    (∑ D ∈ ({a,b,c,d,e} : Finset ℕ).powerset,
      coeff ∅ {c,d,e} D * (∑ S ∈ D.powerset, f S)) =
        6 * f ∅ := by
  simp [coeff, sum_powerset_insert, singleton_ps, hab,hac,had,hae,hbc,hbd,hbe,hcd,hce,hde]
  ring

set_option maxHeartbeats 3000000 in
theorem five1 (a b c d e : ℕ) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (f : Finset ℕ → ℝ) :
    (∑ S ∈ ({a,b,c,d,e} : Finset ℕ).powerset,
      if (S.card ≤ 1 ∨ (S.card = 2 ∧ S ≠ {a,b}) ∨
        (({a,b} : Finset ℕ) ≠ ∅ ∧ S = {c,d,e})) then f S else 0) +
    (∑ D ∈ ({a,b,c,d,e} : Finset ℕ).powerset,
      coeff {a,b} {c,d,e} D * (∑ S ∈ D.powerset, f S)) =
        4 * f ∅ := by
  have eq2 (D : Finset ℕ) : D = {a,b} ↔ D.card = 2 ∧ a ∈ D ∧ b ∈ D := by
    constructor
    · rintro rfl
      simp [hab]
    · rintro ⟨h,h₁,h₂⟩
      exact (eq_of_subset_of_card_le (show ({a,b} : Finset ℕ) ⊆ D by simp [insert_subset_iff,h₁,h₂])
        (by simp [h,hab])).symm
  have eq3 (D : Finset ℕ) : D = {c,d,e} ↔ D.card = 3 ∧ c ∈ D ∧ d ∈ D ∧ e ∈ D := by
    constructor
    · rintro rfl
      simp [hcd,hce,hde]
    · rintro ⟨h,h₁,h₂,h₃⟩
      exact (eq_of_subset_of_card_le (show ({c,d,e} : Finset ℕ) ⊆ D by simp [insert_subset_iff,h₁,h₂,h₃])
        (by simp [h,hcd,hce,hde])).symm
  simp [coeff, sum_powerset_insert, singleton_ps, hab,hac,had,hae,hbc,hbd,hbe,hcd,hce,hde,
    Ne.symm hab, Ne.symm hac, Ne.symm had, Ne.symm hae, Ne.symm hbc,
    Ne.symm hbd, Ne.symm hbe, Ne.symm hcd, Ne.symm hce, Ne.symm hde, Ne, eq2, eq3, insert_inter]
  ring

end PairTriple

open PairTriple

theorem Conjectures.Goldbach.FixedEvenOneHeavyPairTripleCompensation : (by
  classical
  exact ∀ (A E : Finset ℕ) (t : ℕ → ℝ) (b h : ℝ),
    A.card = 5 → E ⊆ A → (E = ∅ ∨ E.card = 2) →
    (∀ i ∈ A, 0 ≤ t i) → 0 ≤ b → b ≤ h →
    let T := fun D : Finset ℕ => ∑ i ∈ D, t i
    b+h < T A → (∀ D ∈ A.powersetCard 2, D ≠ E → T D ≤ b) →
    (E ≠ ∅ → T (A \ E) ≤ b) →
    let c := fun D : Finset ℕ =>
      if D.card = 1 then (if E = ∅ then (3 : ℝ) else 2)
      else if D.card = 2 ∧ (E = ∅ ∨ (D ∩ E).card = 1) then -1
      else if E ≠ ∅ ∧ D = A \ E then -1
      else 0
    (∀ D ∈ A.powerset,
      (T D ≤ h ↔ (D.card ≤ 1 ∨ (D.card = 2 ∧ D ≠ E) ∨ (E ≠ ∅ ∧ D = A \ E))) ∧
      (c D ≠ 0 → T D ≤ b)) ∧
    (∀ f : Finset ℕ → ℝ,
      (∑ S ∈ A.powerset.filter (fun S => T S ≤ h), f S) +
        (∑ D ∈ A.powerset, c D * (∑ S ∈ D.powerset, f S)) =
          (if E = ∅ then (6 : ℝ) else 4) * f ∅)) := by

  intro A E t b h hA hEA hE ht hb hbh T hT h2 h3 c
  have hc : E.card ≤ 2 := by rcases hE with rfl | hE <;> simp [*]
  have hsmall (D : Finset ℕ) (hd : D ⊆ A)
      (hs : D.card ≤ 1 ∨ (D.card = 2 ∧ D ≠ E) ∨ (E ≠ ∅ ∧ D = A \ E)) : T D ≤ b := by
    rcases hs with h | ⟨h,ne⟩ | ⟨ne,rfl⟩
    · by_cases hz : D = ∅
      · simpa [hz,T] using hb
      have hu : (A \ E).card = 5 - E.card := by rw [card_sdiff_of_subset hEA, hA]
      obtain ⟨x,hx,hxd⟩ := not_subset.mp (show ¬ A \ E ⊆ D by
        intro hs
        have := card_le_card hs
        omega)
      have he : insert x D ≠ E := by
        intro he
        exact (mem_sdiff.mp hx).2 (he ▸ mem_insert_self x D)
      have hp : insert x D ⊆ A := insert_subset (mem_sdiff.mp hx).1 hd
      have hn := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
      have hq := h2 _ (mem_powersetCard.mpr ⟨hp,by rw [card_insert_of_notMem hxd]; omega⟩) he
      change ∑ i ∈ insert x D, t i ≤ b at hq
      rw [sum_insert hxd] at hq
      dsimp [T]
      exact le_trans (le_add_of_nonneg_left (ht x (mem_sdiff.mp hx).1)) hq
    · exact h2 D (mem_powersetCard.mpr ⟨hd,h⟩) ne
    · exact h3 ne
  have classif (D : Finset ℕ) (hd : D ⊆ A) :
      T D ≤ h ↔ (D.card ≤ 1 ∨ (D.card = 2 ∧ D ≠ E) ∨ (E ≠ ∅ ∧ D = A \ E)) := by
    refine ⟨fun hle => ?_,fun hs => (hsmall D hd hs).trans hbh⟩
    by_contra bad
    have hk : (A \ D).card = 5 - D.card := by rw [card_sdiff_of_subset hd,hA]
    have hu : D.card ≥ 2 := by by_contra! H; exact bad (.inl (by omega))
    have hrest : T (A \ D) ≤ b := by
      apply hsmall _ sdiff_subset
      by_cases hD : D.card = 2
      · have he : D = E := by by_contra H; exact bad (.inr (.inl ⟨hD,H⟩))
        subst D
        exact .inr (.inr ⟨by intro H; simp [H] at hD,rfl⟩)
      by_cases hk2 : (A \ D).card = 2
      · refine .inr (.inl ⟨hk2, fun he => ?_⟩)
        refine bad (.inr (.inr ⟨?_,?_⟩))
        · rw [← he]
          intro H
          simp [H] at hk2
        · rw [← he, Finset.sdiff_sdiff_eq_self hd]
      exact .inl (by omega)
    have ha : T (A \ D) + T D = T A := sum_sdiff hd
    linarith
  constructor
  · intro D hD
    have hd := mem_powerset.mp hD
    refine ⟨classif D hd, fun hn => hsmall D hd ?_⟩
    dsimp [c] at hn
    split at hn
    · exact .inl (by omega)
    · split at hn
      · rename_i hp
        refine .inr (.inl ⟨hp.1, fun he => ?_⟩)
        subst D
        rcases hp.2 with H | H <;> simp_all
      · split at hn
        · exact .inr (.inr (by assumption))
        · contradiction
  · intro f
    rw [sum_filter]
    have heq := sum_congr (s₁ := A.powerset) (s₂ := A.powerset) (f := fun S => if T S ≤ h then f S else 0)
      (g := fun S => if S.card ≤ 1 ∨ (S.card = 2 ∧ S ≠ E) ∨ (E ≠ ∅ ∧ S = A \ E) then f S else 0)
      rfl (fun S hS => if_congr (classif S (mem_powerset.mp hS)) rfl rfl)
    rw [heq]
    change _ + (∑ D ∈ A.powerset, coeff E (A \ E) D * (∑ S ∈ D.powerset, f S)) = _
    obtain ⟨Q,hQ,hq,ee⟩ : ∃ Q ⊆ A, Q.card = 2 ∧ (E = ∅ ∨ E = Q) := by
      rcases hE with H|H
      · obtain ⟨Q,hq,hc⟩ := le_card_iff_exists_subset_card.mp (show 2 ≤ A.card by omega)
        exact ⟨Q,hq,hc,.inl H⟩
      · exact ⟨E,hEA,H,.inr rfl⟩
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hq
    have hd := disjoint_sdiff (s := ({i,j} : Finset ℕ)) (t := A)
    obtain ⟨k,l,m,hkl,hkm,hlm,hr⟩ := card_eq_three.mp
      (show (A \ {i,j}).card = 3 by rw [card_sdiff_of_subset hQ,hA]; simp [hij])
    have ha := union_sdiff_of_subset hQ
    rw [hr] at ha hd
    simp only [insert_union, singleton_union] at ha
    have h₁ : i ≠ k ∧ i ≠ l ∧ i ≠ m ∧ j ≠ k ∧ j ≠ l ∧ j ≠ m := by
      simp at hd
      tauto
    obtain ⟨hik,hil,him,hjk,hjl,hjm⟩ := h₁
    rcases ee with rfl|rfl
    · rw [← ha]
      simpa [coeff] using five0 i j k l m hij hik hil him hjk hjl hjm hkl hkm hlm f
    · rw [hr,← ha]
      simpa using five1 i j k l m hij hik hil him hjk hjl hjm hkl hkm hlm f

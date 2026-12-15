import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

namespace TuranFourThreeElimAux
open Finset
open scoped Classical

private theorem eq3 (x : ℕ) : 6 * x.choose 3 = x * (x - 1) * (x - 2) := by
  calc
    6 * x.choose 3 = 2 * (x.choose (2 + 1) * (2 + 1)) := by ring
    _ = (x.choose (1 + 1) * (1 + 1)) * (x - 2) := by
      rw [Nat.choose_succ_right_eq x 2]
      ring
    _ = _ := by rw [Nat.choose_succ_right_eq x 1, Nat.choose_one_right]

private theorem arith_even (k : ℕ) : (2 * k).choose 3 = 2 * k.choose 3 + k ^ 2 * (k - 1) := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6)
  rw [eq3, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 6 2, Nat.mul_assoc 2 6, eq3]
  cases k with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ m =>
      rw [show 2 * (m + 1 + 1) - 1 = 2 * m + 3 by omega,
          show 2 * (m + 1 + 1) - 2 = 2 * m + 2 by omega,
          show m + 1 + 1 - 1 = m + 1 by omega,
          show m + 1 + 1 - 2 = m by omega]
      ring

private theorem four_three_decomp {α : Type*} [DecidableEq α]
    (Q : Finset α) (C : Finset (Finset α))
    (hQ : Q.card = 4) (h3 : (Q.powersetCard 3 ∩ C).card = 3) :
    ∃ a b c d : α,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      ({a, b, c} : Finset α) ∈ C ∧
      ({a, b, d} : Finset α) ∈ C ∧
      ({a, c, d} : Finset α) ∈ C ∧
      ({b, c, d} : Finset α) ∉ C := by
  have hPcard : (Q.powersetCard 3).card = 4 := by
    rw [card_powersetCard, hQ]
    decide
  have hsdiff_card : (Q.powersetCard 3 \ C).card = 1 := by
    have h := card_sdiff_add_card_inter (Q.powersetCard 3) C
    omega
  obtain ⟨e0, he0eq⟩ := card_eq_one.mp hsdiff_card
  have he0mem : e0 ∈ Q.powersetCard 3 \ C := by rw [he0eq]; exact mem_singleton_self _
  have he0P : e0 ∈ Q.powersetCard 3 := (mem_sdiff.mp he0mem).1
  have he0notC : e0 ∉ C := (mem_sdiff.mp he0mem).2
  have he0sub : e0 ⊆ Q := (mem_powersetCard.mp he0P).1
  have he0card : e0.card = 3 := (mem_powersetCard.mp he0P).2
  have hother : ∀ e ∈ Q.powersetCard 3, e ≠ e0 → e ∈ C := by
    intro e he hne
    by_contra hnotC
    have hm : e ∈ Q.powersetCard 3 \ C := mem_sdiff.mpr ⟨he, hnotC⟩
    rw [he0eq, mem_singleton] at hm
    exact hne hm
  have hQdiff : (Q \ e0).card = 1 := by
    have h := card_sdiff_add_card_eq_card he0sub
    omega
  obtain ⟨a, haeq⟩ := card_eq_one.mp hQdiff
  have hamem : a ∈ Q \ e0 := by rw [haeq]; exact mem_singleton_self _
  have haQ : a ∈ Q := (mem_sdiff.mp hamem).1
  have hanot : a ∉ e0 := (mem_sdiff.mp hamem).2
  obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := card_eq_three.mp he0card
  have hab : a ≠ b := fun h => hanot (by simp [h])
  have hac : a ≠ c := fun h => hanot (by simp [h])
  have had : a ≠ d := fun h => hanot (by simp [h])
  have hbQ : b ∈ Q := he0sub (by simp)
  have hcQ : c ∈ Q := he0sub (by simp)
  have hdQ : d ∈ Q := he0sub (by simp)
  have mk_in : ∀ x y : α, x ∈ Q → y ∈ Q → a ≠ x → a ≠ y → x ≠ y → ({a, x, y} : Finset α) ∈ C := by
    intro x y hxQ hyQ hax hay hxy
    apply hother {a, x, y}
    · refine mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption
      · exact card_eq_three.mpr ⟨a, x, y, hax, hay, hxy, rfl⟩
    · intro heq
      have : a ∈ ({b, c, d} : Finset α) := by rw [← heq]; simp
      exact hanot this
  exact ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd,
    mk_in b c hbQ hcQ hab hac hbc,
    mk_in b d hbQ hdQ hab had hbd,
    mk_in c d hcQ hdQ hac had hcd,
    he0notC⟩

private theorem mono_four_three_free (N : ℕ) (G : Fin N → Fin N → Prop)
    (hsymm : ∀ x y, G x y → G y x)
    (Q : Finset (Fin N)) (hQ : Q ∈ (Finset.univ : Finset (Fin N)).powersetCard 4) :
    (Q.powersetCard 3 ∩ ((Finset.univ : Finset (Fin N)).powersetCard 3).filter (fun e =>
      (∀ u ∈ e, ∀ v ∈ e, u ≠ v → G u v) ∨ (∀ u ∈ e, ∀ v ∈ e, u ≠ v → ¬ G u v))).card ≠ 3 := by
  intro h3
  let Mono : Finset (Finset (Fin N)) :=
    ((Finset.univ : Finset (Fin N)).powersetCard 3).filter (fun e =>
      (∀ u ∈ e, ∀ v ∈ e, u ≠ v → G u v) ∨ (∀ u ∈ e, ∀ v ∈ e, u ≠ v → ¬ G u v))
  have hmem : ∀ x y z : Fin N, x ≠ y → x ≠ z → y ≠ z →
      (({x, y, z} : Finset (Fin N)) ∈ Mono ↔
        (G x y ∧ G x z ∧ G y z) ∨ (¬ G x y ∧ ¬ G x z ∧ ¬ G y z)) := by
    intro x y z hxy hxz hyz
    have hcard : ({x, y, z} : Finset (Fin N)).card = 3 :=
      card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    simp only [Mono, mem_filter, mem_powersetCard, subset_univ, true_and, hcard]
    constructor
    · rintro (hpos | hneg)
      · left
        exact ⟨hpos x (by simp) y (by simp) hxy,
               hpos x (by simp) z (by simp) hxz,
               hpos y (by simp) z (by simp) hyz⟩
      · right
        exact ⟨hneg x (by simp) y (by simp) hxy,
               hneg x (by simp) z (by simp) hxz,
               hneg y (by simp) z (by simp) hyz⟩
    · rintro (⟨h1, h2, h3'⟩ | ⟨h1, h2, h3'⟩)
      · left
        intro u hu v hv huv
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact absurd rfl huv
        · exact h1
        · exact h2
        · exact hsymm _ _ h1
        · exact absurd rfl huv
        · exact h3'
        · exact hsymm _ _ h2
        · exact hsymm _ _ h3'
        · exact absurd rfl huv
      · right
        intro u hu v hv huv
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact absurd rfl huv
        · exact h1
        · exact h2
        · exact fun h => h1 (hsymm _ _ h)
        · exact absurd rfl huv
        · exact h3'
        · exact fun h => h2 (hsymm _ _ h)
        · exact fun h => h3' (hsymm _ _ h)
        · exact absurd rfl huv
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2, h3m, h4⟩ :=
    four_three_decomp Q Mono (mem_powersetCard.mp hQ).2 h3
  have m1 := (hmem a b c hab hac hbc).mp h1
  have m2 := (hmem a b d hab had hbd).mp h2
  have m3 := (hmem a c d hac had hcd).mp h3m
  have m4 : (G b c ∧ G b d ∧ G c d) ∨ (¬ G b c ∧ ¬ G b d ∧ ¬ G c d) := by tauto
  exact h4 ((hmem b c d hbc hbd hcd).mpr m4)

end TuranFourThreeElimAux

theorem Conjectures.TuranHypergraphs.FourThreeFreeConditionalEliminator : (by
  classical
  let FourThreeFreeEven : Prop :=
    ∀ (n : ℕ) (C : Finset (Finset (Fin (2 * n)))),
      C ⊆ (Finset.univ : Finset (Fin (2 * n))).powersetCard 3 →
      (∀ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard 5, ∃ e ∈ C, e ⊆ S) →
      (∀ Q ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard 4, (Q.powersetCard 3 ∩ C).card ≠ 3) →
      2 * n.choose 3 ≤ C.card
  let RightGoal : Prop :=
    ∀ (n : ℕ) (F : Finset (Finset (Fin (2 * n)))),
      (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin (2 * n)), S.card = 5 → ¬ S.powersetCard 3 ⊆ F) →
      F.card ≤ n ^ 2 * (n - 1)
  exact (RightGoal → FourThreeFreeEven) ∧
    (FourThreeFreeEven → ∀ (n : ℕ) (F : Finset (Finset (Fin (2 * n)))),
      (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin (2 * n)), S.card = 5 → ¬ S.powersetCard 3 ⊆ F) →
      n ^ 2 * (n - 1) < F.card →
      (∃ Q ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard 4, (Q.powersetCard 3 ∩ F).card = 1) ∧
      (∀ G : Fin (2 * n) → Fin (2 * n) → Prop, (∀ x, ¬ G x x) → (∀ x y, G x y → G y x) →
        ((Finset.univ : Finset (Fin (2 * n))).powersetCard 3 \ F) ≠
          ((Finset.univ : Finset (Fin (2 * n))).powersetCard 3).filter (fun e =>
            (∀ u ∈ e, ∀ v ∈ e, u ≠ v → G u v) ∨ (∀ u ∈ e, ∀ v ∈ e, u ≠ v → ¬ G u v))))) := by
  classical
  have hAllCard : ∀ n : ℕ,
      ((Finset.univ : Finset (Fin (2 * n))).powersetCard 3).card =
        2 * n.choose 3 + n ^ 2 * (n - 1) := by
    intro n
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact TuranFourThreeElimAux.arith_even n
  constructor
  · intro hRight n C hCsub hCcov _
    let All := (Finset.univ : Finset (Fin (2 * n))).powersetCard 3
    have hF3 : ∀ e ∈ All \ C, e.card = 3 := by
      intro e he
      exact (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2
    have hFfree : ∀ S : Finset (Fin (2 * n)), S.card = 5 → ¬ S.powersetCard 3 ⊆ All \ C := by
      intro S hS hsub
      obtain ⟨e, heC, heS⟩ := hCcov S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩)
      have he3 : e.card = 3 := (Finset.mem_powersetCard.mp (hCsub heC)).2
      have heIn : e ∈ All \ C := hsub (Finset.mem_powersetCard.mpr ⟨heS, he3⟩)
      exact (Finset.mem_sdiff.mp heIn).2 heC
    have hFle := hRight n (All \ C) hF3 hFfree
    have hsum : (All \ C).card + C.card = All.card := Finset.card_sdiff_add_card_eq_card hCsub
    have hall : All.card = 2 * n.choose 3 + n ^ 2 * (n - 1) := hAllCard n
    omega
  · intro h43 n F hF3 hFfree hFgt
    let All := (Finset.univ : Finset (Fin (2 * n))).powersetCard 3
    have hFsub : F ⊆ All := by
      intro e he
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hF3 e he⟩
    let C := All \ F
    have hCsub : C ⊆ All := Finset.sdiff_subset
    have hCcov : ∀ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard 5, ∃ e ∈ C, e ⊆ S := by
      intro S hS
      obtain ⟨e, heS, henotF⟩ := Finset.not_subset.mp (hFfree S (Finset.mem_powersetCard.mp hS).2)
      obtain ⟨heSsub, he3⟩ := Finset.mem_powersetCard.mp heS
      exact ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, he3⟩, henotF⟩, heSsub⟩
    have hClt : C.card < 2 * n.choose 3 := by
      have hsum : C.card + F.card = All.card := Finset.card_sdiff_add_card_eq_card hFsub
      have hall : All.card = 2 * n.choose 3 + n ^ 2 * (n - 1) := hAllCard n
      omega
    have hexQ : ∃ Q ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard 4, (Q.powersetCard 3 ∩ C).card = 3 := by
      by_contra hno
      push Not at hno
      have hge := h43 n C hCsub hCcov hno
      omega
    obtain ⟨Q, hQ, hQ3⟩ := hexQ
    have hQsubAll : Q.powersetCard 3 ⊆ All := by
      intro e he
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp he).2⟩
    have hQinter : Q.powersetCard 3 ∩ C = Q.powersetCard 3 \ F := by
      ext e
      simp only [C, Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, hQsubAll h1, h3⟩⟩
    have hQF1 : (Q.powersetCard 3 ∩ F).card = 1 := by
      have hPcard : (Q.powersetCard 3).card = 4 := by
        rw [Finset.card_powersetCard, (Finset.mem_powersetCard.mp hQ).2]
        decide
      have hsum := Finset.card_sdiff_add_card_inter (Q.powersetCard 3) F
      rw [← hQinter] at hsum
      omega
    refine ⟨⟨Q, hQ, hQF1⟩, ?_⟩
    intro G _ hsymm heq
    have hmono := TuranFourThreeElimAux.mono_four_three_free (2 * n) G hsymm Q hQ
    exact hmono (heq ▸ hQ3)

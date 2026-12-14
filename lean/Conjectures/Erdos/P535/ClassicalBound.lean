import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Ring

/-!
The classical Erdős–Rado argument guarantees that the set defining the
least threshold is nonempty, even for an infinite ambient type.
-/

namespace GcdSunflower.Threshold
open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] {r n : ℕ} {F : Finset (Finset V)}

def flower (r : ℕ) (F : Finset (Finset V)) : Prop :=
  ∃ B ⊆ F, B.card = r ∧ ∃ core : Finset V, ∀ S ∈ B, ∀ T ∈ B, S ≠ T → S ∩ T = core

private def star (F : Finset (Finset V)) (a : V) := F.filter (fun S => a ∈ S)
private def link (F : Finset (Finset V)) (a : V) :=
  (star F a).image (fun S => S.erase a)

private theorem link_card (a : V) : (link F a).card = (star F a).card := by
  apply card_image_of_injOn
  intro S hS T hT h
  have hs := (mem_filter.mp (show S ∈ star F a from hS)).2
  have ht := (mem_filter.mp (show T ∈ star F a from hT)).2
  exact (insert_erase hs).symm.trans ((congrArg (insert a) h).trans (insert_erase ht))

private theorem link_uniform (hu : ∀ S ∈ F, S.card = n+1) (a : V) :
    ∀ T ∈ link F a, T.card = n := by
  intro T hT
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
  obtain ⟨hs, ha⟩ := mem_filter.mp hS
  rw [card_erase_of_mem ha, hu S hs, Nat.add_sub_cancel]

private theorem flower_of_link {a : V} (h : flower r (link F a)) : flower r F := by
  obtain ⟨B, hB, hcard, K, hK⟩ := h
  have clean : ∀ T ∈ B, a ∉ T ∧ insert a T ∈ F := by
    intro T hT
    obtain ⟨S, hS, rfl⟩ := mem_image.mp (hB hT)
    obtain ⟨hs, ha⟩ := mem_filter.mp hS
    exact ⟨notMem_erase _ _, by rwa [insert_erase ha]⟩
  refine ⟨B.image (insert a), ?_, ?_, insert a K, ?_⟩
  · intro S hS
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hS
    exact (clean T hT).2
  · rw [← hcard]
    apply card_image_of_injOn
    intro S hS T hT heq
    have h' := congrArg (fun X : Finset V => X.erase a) heq
    simpa only [erase_insert (clean S hS).1, erase_insert (clean T hT).1] using h'
  · intro S hS T hT hne
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hS
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hT
    rw [← insert_inter_distrib, hK s hs t ht (fun hst => hne (congrArg _ hst))]

/-- A largest disjoint subfamily gives a small set meeting every member. -/
private theorem transversal (hu : ∀ S ∈ F, S.card = n+1) (hfree : ¬ flower r F) :
    ∃ U : Finset V, U.card ≤ (r-1)*(n+1) ∧ F ⊆ U.biUnion (star F) := by
  let pack (P : Finset (Finset V)) :=
    ∀ s ∈ P, ∀ t ∈ P, s ≠ t → Disjoint s t
  let choices := F.powerset.filter pack
  have h0 : (∅ : Finset (Finset V)) ∈ choices := by simp [choices, pack]
  obtain ⟨P, hP, best⟩ := exists_max_image choices Finset.card ⟨∅, h0⟩
  obtain ⟨hpow, hpack⟩ := mem_filter.mp hP
  have hPF := mem_powerset.mp hpow
  have hsize : P.card < r := by
    by_contra! h
    obtain ⟨B, hB, hb⟩ := exists_subset_card_eq h
    exact hfree ⟨B, hB.trans hPF, hb, ∅, fun s hs t ht hst =>
      disjoint_iff_inter_eq_empty.mp (hpack s (hB hs) t (hB ht) hst)⟩
  refine ⟨P.biUnion id, ?_, ?_⟩
  · calc
      _ ≤ ∑ s ∈ P, s.card := card_biUnion_le
      _ = P.card * (n+1) := sum_const_nat (fun s hs => hu s (hPF hs))
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · intro S hS
    by_contra hmiss
    have hdis : ∀ T ∈ P, Disjoint S T := by
      intro T hT
      refine disjoint_left.mpr (fun a ha hat => hmiss ?_)
      exact mem_biUnion.mpr ⟨a, mem_biUnion.mpr ⟨T, hT, hat⟩, mem_filter.mpr ⟨hS, ha⟩⟩
    have hnot : S ∉ P := by
      intro hin
      obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by rw [hu S hS]; omega)
      exact disjoint_left.mp (hdis S hin) ha ha
    have more : insert S P ∈ choices := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hS hPF), ?_⟩
      intro s hs t ht hne
      rcases mem_insert.mp hs with rfl | hsp
      · rcases mem_insert.mp ht with rfl | htp
        · exact (hne rfl).elim
        · exact hdis t htp
      · rcases mem_insert.mp ht with rfl | htp
        · exact (hdis s hsp).symm
        · exact hpack s hsp t htp hne
    have hle := best _ more
    rw [card_insert_of_notMem hnot] at hle
    exact Nat.not_succ_le_self _ hle

theorem factorial_bound (hu : ∀ S ∈ F, S.card = n) (hfree : ¬ flower r F) :
    F.card ≤ n.factorial * (r-1)^n := by
  induction n generalizing F with
  | zero =>
    simp only [Nat.factorial_zero, pow_zero, mul_one]
    exact card_le_one.mpr (fun a ha b hb =>
      (card_eq_zero.mp (hu a ha)).trans (card_eq_zero.mp (hu b hb)).symm)
  | succ n ih =>
    obtain ⟨U, small, hit⟩ := transversal hu hfree
    have hstar (a : V) : (star F a).card ≤ n.factorial * (r-1)^n := by
      rw [← link_card]
      exact ih (link_uniform hu a) (fun h => hfree (flower_of_link h))
    calc
      F.card ≤ (U.biUnion (star F)).card := card_le_card hit
      _ ≤ ∑ a ∈ U, (star F a).card := card_biUnion_le
      _ ≤ ∑ _a ∈ U, n.factorial * (r-1)^n := sum_le_sum (fun a _ => hstar a)
      _ = U.card * (n.factorial * (r-1)^n) := sum_const_nat (fun _ _ => rfl)
      _ ≤ (r-1)*(n+1)*(n.factorial * (r-1)^n) := Nat.mul_le_mul_right _ small
      _ = (n+1).factorial * (r-1)^(n+1) := by rw [Nat.factorial_succ, pow_succ]; ring

def valid (n r : ℕ) : Set ℕ := {m : ℕ | ∀ (W : Type) (A : Finset (Finset W)),
    (∀ S ∈ A, S.card = n) → m ≤ A.card → flower r A}

theorem threshold_exists (n r : ℕ) :
    n.factorial * (r-1)^n + 1 ∈ valid n r := by
  intro W A hA hlarge
  by_contra hf
  have hle := factorial_bound hA hf
  omega

theorem minimum_works (n r : ℕ) : sInf (valid n r) ∈ valid n r :=
  Nat.sInf_mem ⟨_, threshold_exists n r⟩

end GcdSunflower.Threshold

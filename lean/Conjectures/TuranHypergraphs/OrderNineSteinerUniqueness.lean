import Conjectures.TuranHypergraphs.FiveCliqueOrderSevenExact
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

open Finset
open scoped BigOperators Classical
namespace TuranSteiner

def restrict {α : Type*} [DecidableEq α] (C : Finset (Finset α)) (s : Finset α) :=
  C.filter fun e => e ⊆ s

private theorem subset_erase_iff' {α : Type*} [DecidableEq α] (u s : Finset α) (v : α) :
    u ⊆ s.erase v ↔ u ⊆ s ∧ v ∉ u := by
  constructor
  · intro h
    exact ⟨fun _ hx => mem_of_mem_erase (h hx), fun hv => notMem_erase v s (h hv)⟩
  · intro h x hx
    exact mem_erase.mpr ⟨fun e => h.2 (e ▸ hx), h.1 hx⟩

theorem restrict_erase {α : Type*} [DecidableEq α] (C : Finset (Finset α)) (s : Finset α) (v : α) :
    restrict C (s.erase v) = (restrict C s).filter fun e => v ∉ e := by
  classical
  ext e
  simp [restrict, subset_erase_iff', and_assoc]

theorem swap_card {α β : Type*} (s : Finset α) (t : Finset β)
    (r : α → β → Prop) [DecidableRel r] :
    (∑ a ∈ s, (t.filter fun b => r a b).card) =
      ∑ b ∈ t, (s.filter fun a => r a b).card := by
  classical
  simp_rw [card_filter]
  exact sum_comm

theorem transport_bound {α : Type*} [LinearOrder α] (C : Finset (Finset α))
    (s : Finset α) {k L : ℕ} (hs : s.card = k)
    (hC : ∀ e ∈ C, e.card = 3)
    (hcov : ∀ Q : Finset α, Q.card = 5 → ∃ e ∈ C, e ⊆ Q)
    (hK : ∀ F : Finset (Finset (Fin k)),
      F ⊆ (univ : Finset (Fin k)).powersetCard 3 →
      (∀ Q ∈ (univ : Finset (Fin k)).powersetCard 5, ∃ e ∈ F, e ⊆ Q) →
      L ≤ F.card) :
    L ≤ (restrict C s).card := by
  classical
  let f : Fin k ↪ α := (s.orderEmbOfFin hs).toEmbedding
  have hf (i : Fin k) : f i ∈ s := s.orderEmbOfFin_mem hs i
  let F : Finset (Finset (Fin k)) :=
    ((univ : Finset (Fin k)).powersetCard 3).filter fun e => e.map f ∈ C
  have hFs : F ⊆ (univ : Finset (Fin k)).powersetCard 3 := filter_subset _ _
  have hFcov (Q : Finset (Fin k)) (hQ : Q ∈ (univ : Finset (Fin k)).powersetCard 5) :
      ∃ e ∈ F, e ⊆ Q := by
    have hQ5 : (Q.map f).card = 5 := by rw [card_map, (mem_powersetCard.mp hQ).2]
    obtain ⟨e,he,heQ⟩ := hcov (Q.map f) hQ5
    let T := Q.filter fun i => f i ∈ e
    have hT : T.map f = e := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
        exact (mem_filter.mp hi).2
      · intro hx
        obtain ⟨i,hi,rfl⟩ := mem_map.mp (heQ hx)
        exact mem_map.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,rfl⟩
    have ht3 : T.card = 3 := by rw [← card_map (f := f), hT, hC e he]
    refine ⟨T,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ht3⟩, hT ▸ he⟩,filter_subset _ _⟩
  refine (hK F hFs hFcov).trans (card_le_card_of_injOn (Finset.map f) ?_ ?_)
  · intro e he
    refine mem_filter.mpr ⟨(mem_filter.mp he).2,?_⟩
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    exact hf i
  · intro x _ y _ he
    exact map_injective f he

theorem lower_eight {α : Type*} [LinearOrder α] (C : Finset (Finset α))
    (s : Finset α) (hs : s.card = 8)
    (hC : ∀ e ∈ C, e.card = 3)
    (hcov : ∀ Q : Finset α, Q.card = 5 → ∃ e ∈ C, e ⊆ Q)
    (h7 : ∀ F : Finset (Finset (Fin 7)),
      F ⊆ (univ : Finset (Fin 7)).powersetCard 3 →
      (∀ Q ∈ (univ : Finset (Fin 7)).powersetCard 5, ∃ e ∈ F, e ⊆ Q) →
      5 ≤ F.card) :
    8 ≤ (restrict C s).card := by
  classical
  let F := restrict C s
  have h (v : α) (hv : v ∈ s) : 5 ≤ (F.filter fun e => v ∉ e).card := by
    rw [← restrict_erase]
    exact transport_bound C (s.erase v) (by rw [card_erase_of_mem hv,hs]) hC hcov h7
  have hsum : (∑ v ∈ s, (F.filter fun e => v ∉ e).card) = F.card * 5 := by
    rw [swap_card s F (fun v e => v ∉ e)]
    calc
      _ = ∑ _e ∈ F, 5 := by
        refine sum_congr rfl fun e he => ?_
        have he' := mem_filter.mp he
        have hident : s.filter (fun v => v ∉ e) = sdiff s e := by ext v; simp
        rw [hident, card_sdiff_of_subset he'.2, hs, hC e he'.1]
      _ = _ := by simp
  have hle : 8*5 ≤ ∑ v ∈ s, (F.filter fun e => v ∉ e).card := by
    simpa [hs] using (sum_le_sum h)
  rw [hsum] at hle
  exact Nat.le_of_mul_le_mul_right hle (by decide)

end TuranSteiner


open Finset TuranSteiner
open scoped BigOperators Classical
namespace TuranSteiner

private theorem restrict_univ {α : Type*} [DecidableEq α] [Fintype α] (C : Finset (Finset α)) :
    restrict C univ = C := by simp [restrict]

private theorem card_partition_pair {α : Type*} [DecidableEq α]
    (C : Finset (Finset α)) (u v : α) :
    (C.filter fun e => u ∈ e).card + (C.filter fun e => v ∈ e).card +
      (C.filter fun e => u ∉ e ∧ v ∉ e).card =
      C.card + (C.filter fun e => u ∈ e ∧ v ∈ e).card := by
  classical
  simp only [card_filter]
  rw [card_eq_sum_ones C]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases hu : u ∈ e <;> by_cases hv : v ∈ e <;> simp [hu,hv]

theorem orderNine (C : Finset (Finset (Fin 9))) (hC : ∀ e ∈ C, e.card = 3)
    (hcover : ∀ S : Finset (Fin 9), S.card = 5 → ∃ e ∈ C, e ⊆ S)
    (hcard : C.card = 12) :
    (∀ v : Fin 9, (C.filter fun e => v ∈ e).card = 4) ∧
    (∀ u v : Fin 9, u ≠ v → (C.filter fun e => u ∈ e ∧ v ∈ e).card = 1) := by
  classical
  let d (v : Fin 9) := (C.filter fun e => v ∈ e).card
  let code (u v : Fin 9) := (C.filter fun e => u ∈ e ∧ v ∈ e).card
  have h7 := Conjectures.TuranHypergraphs.FiveCliqueOrderSevenExact.2.2
  have hCap (v : Fin 9) : d v ≤ 4 := by
    have h8 : 8 ≤ (restrict C (univ.erase v)).card :=
      lower_eight C _ (by simp) hC hcover h7
    rw [restrict_erase, restrict_univ] at h8
    have hsplit := card_filter_add_card_filter_not (s := C) (fun e => v ∈ e)
    change d v + (C.filter fun e => v ∉ e).card = C.card at hsplit
    omega
  have htotal : (∑ v : Fin 9, d v) = 36 := by
    dsimp only [d]
    rw [swap_card univ C (fun v e => v ∈ e)]
    calc
      _ = ∑ _e ∈ C, 3 := by
        refine sum_congr rfl fun e he => ?_
        have hid : ((univ : Finset (Fin 9)).filter fun v => v ∈ e) = e := by ext v; simp
        rw [hid,hC e he]
      _ = 36 := by simp [hcard]
  have hDeg (v : Fin 9) : d v = 4 := by
    apply le_antisymm (hCap v)
    by_contra! hlt
    have hp :
        (∑ x : Fin 9, d x) < ∑ _x : Fin 9, (4 : ℕ) :=
      sum_lt_sum (fun x _ => hCap x) ⟨v,mem_univ _,hlt⟩
    simp [htotal] at hp
  have hMin (u v : Fin 9) (huv : u ≠ v) : 1 ≤ code u v := by
    let S := ((univ : Finset (Fin 9)).erase u).erase v
    have hS : S.card = 7 := by
      change (((univ : Finset (Fin 9)).erase u).erase v).card = 7
      rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm,mem_univ v⟩)]
      simp
    have hlow := transport_bound C S hS hC hcover h7
    have hid : restrict C S = C.filter (fun e => u ∉ e ∧ v ∉ e) := by
      simp only [S, restrict_erase, restrict_univ, filter_filter]
    rw [hid] at hlow
    have hp := card_partition_pair C u v
    change d u + d v + (C.filter fun e => u ∉ e ∧ v ∉ e).card = C.card + code u v at hp
    rw [hDeg u,hDeg v,hcard] at hp
    omega
  have hMax (u v : Fin 9) (huv : u ≠ v) : code u v ≤ 1 := by
    let S := (univ : Finset (Fin 9)).erase u
    let F := C.filter (fun e => u ∈ e)
    have hF : F.card = 4 := hDeg u
    have hcode (x : Fin 9) : code u x = (F.filter (fun e => x ∈ e)).card := by
      simp only [code,F,filter_filter]
    have hsum : (∑ x ∈ S, code u x) = 8 := by
      simp_rw [hcode]
      rw [swap_card S F (fun v e => v ∈ e)]
      calc
        _ = ∑ _e ∈ F, 2 := by
          refine sum_congr rfl fun e he => ?_
          have he' := mem_filter.mp he
          have hid : S.filter (fun x => x ∈ e) = e.erase u := by
            ext x
            simp [S,and_comm]
          rw [hid,card_erase_of_mem he'.2,hC e he'.1]
        _ = 8 := by simp [hF]
    by_contra! hlt
    have hl (x : Fin 9) (hx : x ∈ S) : (1 : ℕ) ≤ code u x :=
      hMin u x (ne_of_mem_erase hx).symm
    have hp : (∑ _x ∈ S, (1 : ℕ)) < ∑ x ∈ S, code u x :=
      sum_lt_sum hl ⟨v,mem_erase.mpr ⟨huv.symm,mem_univ _⟩,hlt⟩
    simp [S,hsum] at hp
  exact ⟨hDeg, fun u v huv => le_antisymm (hMax u v huv) (hMin u v huv)⟩

end TuranSteiner

theorem Conjectures.TuranHypergraphs.OrderNineSteinerUniqueness : by
  classical
  exact ∀ C : Finset (Finset (Fin 9)),
    C ⊆ (Finset.univ : Finset (Fin 9)).powersetCard 3 →
    (∀ S ∈ (Finset.univ : Finset (Fin 9)).powersetCard 5, ∃ e ∈ C, e ⊆ S) →
    C.card = 12 →
    (∀ v : Fin 9, (C.filter (fun e => v ∈ e)).card = 4) ∧
    (∀ u v : Fin 9, u ≠ v → (C.filter (fun e => u ∈ e ∧ v ∈ e)).card = 1) := by
  classical
  intro C hC hcov hcard
  exact orderNine C (fun e he => (mem_powersetCard.mp (hC he)).2)
    (fun S hS => hcov S (mem_powersetCard.mpr ⟨subset_univ _,hS⟩)) hcard

import Mathlib

noncomputable section
namespace T428
open Finset
abbrev V := Finset (Fin 7)
def inside (C : Finset V) (s : V) := C.filter (fun e => e ⊆ s)
def E (C : Finset V) (s : V) := (inside C s).card
def Covers (C : Finset V) := ∀ s : V, s.card = 4 → ∃ e ∈ C, e ⊆ s

variable {C : Finset V}

lemma erase_count (C : Finset V) (s : V) (x : Fin 7) :
    E C (s.erase x) = ∑ e ∈ inside C s, if x ∉ e then 1 else 0 := by
  rw [sum_boole]
  simp only [Nat.cast_id, E, inside, filter_filter, subset_erase]

lemma total (hc : ∀ e ∈ C, e.card = 3) (s : V) :
    (∑ x ∈ s, E C (s.erase x)) = (s.card - 3) * E C s := by
  simp_rw [erase_count]
  rw [sum_comm]
  calc
    _ = ∑ _e ∈ inside C s, (s.card - 3) := by
      refine sum_congr rfl fun e he => ?_
      obtain ⟨heC, hs⟩ := mem_filter.mp he
      rw [sum_boole, Nat.cast_id]
      have eq : s.filter (fun x => x ∉ e) = s \ e := by ext; simp
      rw [eq, card_sdiff_of_subset hs, hc e heC]
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]; rfl

lemma lift_count (hc : ∀ e ∈ C, e.card = 3) {s : V} {k : ℕ}
    (h : ∀ x ∈ s, k ≤ E C (s.erase x)) : s.card * k ≤ (s.card - 3) * E C s := by
  rw [← total hc]
  simpa only [sum_const, smul_eq_mul] using sum_le_sum h

lemma five (hc : ∀ e ∈ C, e.card = 3) (hv : Covers C) (s : V) (hs : s.card = 5) :
    3 ≤ E C s := by
  have h := lift_count hc (s := s) (k := 1) fun x hx => by
    obtain ⟨e, heC, he⟩ := hv (s.erase x) (by rw [card_erase_of_mem hx, hs])
    exact card_pos.mpr ⟨e, mem_filter.mpr ⟨heC, he⟩⟩
  rw [hs] at h
  omega

lemma six (hc : ∀ e ∈ C, e.card = 3) (hv : Covers C) (s : V) (hs : s.card = 6) :
    6 ≤ E C s := by
  have h := lift_count hc (s := s) (k := 3) fun x hx =>
    five hc hv _ (by rw [card_erase_of_mem hx, hs])
  rw [hs] at h
  omega

lemma link (hc : ∀ e ∈ C, e.card = 3) (hv : Covers C) (s : V) (hs : s.card = 6)
    (x : Fin 7) (hx : x ∈ s) : 10 + 2 * E C (s.erase x) ≤ 3 * E C s := by
  let U := s.erase x
  have hu : U.card = 5 := by unfold U; rw [card_erase_of_mem hx, hs]
  let A := U.powersetCard 3
  have ha : A.card = 10 := by unfold A; rw [card_powersetCard, hu]; decide
  let B := inside C s
  let W := fun (T e : V) => if e.erase x ⊆ T then (1 : ℕ) else 0
  have hhit : ∀ T ∈ A, 1 ≤ ∑ e ∈ B, W T e := by
    intro T hT
    obtain ⟨htu, ht⟩ := mem_powersetCard.mp hT
    have hxt : x ∉ T := fun h => notMem_erase x s (htu h)
    obtain ⟨e, heC, he⟩ := hv (insert x T) (by rw [card_insert_of_notMem hxt, ht])
    have hes : e ⊆ s := he.trans (insert_subset hx (htu.trans (erase_subset _ _)))
    have heT : e.erase x ⊆ T := by
      intro i hi
      exact (mem_insert.mp (he (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
    have hem : e ∈ B := mem_filter.mpr ⟨heC, hes⟩
    have h1 := single_le_sum (f := W T) (fun _ _ => Nat.zero_le _) hem
    rwa [show W T e = 1 from if_pos heT] at h1
  have h10 := sum_le_sum hhit
  rw [sum_const, smul_eq_mul, mul_one, ha, sum_comm] at h10
  rw [erase_count]
  refine (Nat.add_le_add_right h10 _).trans ?_
  rw [mul_sum, ← sum_add_distrib]
  calc
    _ = ∑ _e ∈ B, 3 := by
      refine sum_congr rfl fun e he => ?_
      obtain ⟨heC, heS⟩ := mem_filter.mp he
      have he3 := hc e heC
      have her : e.erase x ⊆ U := erase_subset_erase x heS
      have hle : (e.erase x).card ≤ 3 := (card_le_card (erase_subset x e)).trans he3.le
      unfold W A
      rw [sum_boole, Nat.cast_id, card_filter_powersetCard_subset _ _ _ her hle, hu]
      by_cases h : x ∈ e
      · rw [card_erase_of_mem h, he3, if_neg (not_not.mpr h)]
        decide
      · rw [erase_eq_of_notMem h, he3, if_pos h]
        decide
    _ ≤ _ := by rw [sum_const, smul_eq_mul, mul_comm]; exact le_rfl

lemma pair_le (hc : ∀ e ∈ C, e.card = 3) (hv : Covers C) (s : V) (hs : s.card = 6)
    (x : Fin 7) (hx : x ∈ s) : E C (s.erase x) + 9 ≤ 2 * E C s := by
  have hlink := link hc hv s hs x hx
  have hsum := total hc s
  rw [hs] at hsum
  have hle : ∀ y ∈ s.erase x, 3 ≤ E C (s.erase y) := by
    intro y hy
    exact five hc hv _ (by rw [card_erase_of_mem (mem_erase.mp hy).2, hs])
  have hl := sum_le_sum hle
  rw [sum_const, smul_eq_mul, card_erase_of_mem hx, hs] at hl
  have he := sum_erase_add s (fun y => E C (s.erase y)) hx
  omega

lemma seven (hc : ∀ e ∈ C, e.card = 3) (hv : Covers C) (s : V) (hs : s.card = 7) :
    12 ≤ E C s := by
  by_contra! h
  have hsum := total hc s
  rw [hs] at hsum
  have hall : ∀ x ∈ s, E C (s.erase x) = 6 := by
    intro x hx
    have hx6 : (s.erase x).card = 6 := by rw [card_erase_of_mem hx, hs]
    have hlo := six hc hv _ hx6
    have hle : ∀ y ∈ s.erase x, E C ((s.erase x).erase y) + 9 ≤ 2 * E C (s.erase y) := by
      intro y hy
      obtain ⟨hne, hys⟩ := mem_erase.mp hy
      rw [erase_right_comm]
      exact pair_le hc hv _ (by rw [card_erase_of_mem hys, hs]) x
        (mem_erase.mpr ⟨hne.symm, hx⟩)
    have hh := sum_le_sum hle
    rw [sum_add_distrib, sum_const, smul_eq_mul, total hc, hx6, ← mul_sum] at hh
    have he := sum_erase_add s (fun y => E C (s.erase y)) hx
    omega
  have he := sum_congr (s₁ := s) rfl hall
  rw [sum_const, smul_eq_mul, hs] at he
  omega

lemma bound : (
by
  classical
  exact ∀ F : Finset (Finset (Fin 7)),
    (∀ e ∈ F, e.card = 3) →
    (∀ S : Finset (Fin 7), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) →
    F.card ≤ 23
) := by
  classical
  intro F hF hnot
  let A := (univ : V).powersetCard 3
  let C := A \ F
  have hc : ∀ e ∈ C, e.card = 3 := fun e he =>
    (mem_powersetCard.mp (mem_sdiff.mp he).1).2
  have hv : Covers C := by
    intro s hs
    obtain ⟨e, he, hn⟩ := not_subset.mp (hnot s hs)
    obtain ⟨hes, he3⟩ := mem_powersetCard.mp he
    exact ⟨e, mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ e, he3⟩, hn⟩, hes⟩
  have h := seven hc hv univ (by simp)
  have hsub : F ⊆ A := fun e he => mem_powersetCard.mpr ⟨subset_univ e, hF e he⟩
  have he : E C univ = C.card := by simp [E, inside]
  have ha : A.card = 35 := by unfold A; rw [card_powersetCard, card_univ, Fintype.card_fin]; decide
  rw [he, show C.card = A.card - F.card from card_sdiff_of_subset hsub, ha] at h
  omega

end T428
end

theorem Conjectures.TuranHypergraphs.TetrahedronOrderSevenExact : (
by
  classical
  exact ∀ F : Finset (Finset (Fin 7)),
    (∀ e ∈ F, e.card = 3) →
    (∀ S : Finset (Fin 7), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) →
    F.card ≤ 23
) := by
  classical
  exact T428.bound

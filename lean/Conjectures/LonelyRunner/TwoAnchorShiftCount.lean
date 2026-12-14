import Mathlib
import Conjectures.LonelyRunner.TwoAnchorShiftCount.Core
import Conjectures.LonelyRunner.TwoAnchorShiftCount.Data0
import Conjectures.LonelyRunner.TwoAnchorShiftCount.Data1
import Conjectures.LonelyRunner.TwoAnchorShiftCount.Data2
import Conjectures.LonelyRunner.TwoAnchorShiftCount.Data3

namespace Conjectures.LonelyRunner.TwoAnchorShiftCountAux

def QPosAll : List QPosCert := QPosChunk0 ++ QPosChunk1 ++ QPosChunk2 ++ QPosChunk3 ++ QPosChunk4 ++ QPosChunk5 ++ QPosChunk6 ++ QPosChunk7 ++ QPosChunk8 ++ QPosChunk9 ++ QPosChunk10 ++ QPosChunk11 ++ QPosChunk12 ++ QPosChunk13 ++ QPosChunk14 ++ QPosChunk15 ++ QPosChunk16 ++ QPosChunk17

theorem QPosAll_ok : QPosAll.all checkQPosCert = true := by
  simp only [QPosAll, List.all_append, QPosChunk0_ok, QPosChunk1_ok, QPosChunk2_ok, QPosChunk3_ok, QPosChunk4_ok, QPosChunk5_ok, QPosChunk6_ok, QPosChunk7_ok, QPosChunk8_ok, QPosChunk9_ok, QPosChunk10_ok, QPosChunk11_ok, QPosChunk12_ok, QPosChunk13_ok, QPosChunk14_ok, QPosChunk15_ok, QPosChunk16_ok, QPosChunk17_ok, Bool.and_self]


set_option maxRecDepth 200000 in
theorem qPosData_ok :
    qPosData.all (fun p => checkGapBlockP p.1 41 3 p.2.1 p.2.2) = true := by decide

set_option maxRecDepth 200000 in
theorem qNegData_ok :
    qNegData.all (fun p => decide (p.2 < 401) && decide (countInter1 p.1 p.2 < 3)) = true := by
  decide

set_option maxRecDepth 200000 in
theorem QNegData_ok :
    QNegData.all (fun p =>
      decide (p.2.1 < 401) && decide (p.2.2 < 401) &&
      decide (countInter12Nat p.2.1 + 9 * countUnionInter p.1 p.2.1 p.2.2 ≤ 50)) = true := by
  decide

lemma card_icc_200_filter_list (L : List ℕ) :
    ((Finset.Icc 1 200).filter (fun t : ℕ => t ∈ L)).card =
      ((List.range 200).filter (fun i => decide (i + 1 ∈ L))).length := by
  have hset : (Finset.Icc 1 200).filter (fun t : ℕ => t ∈ L) =
      (((List.range 200).filter (fun i => decide (i + 1 ∈ L))).toFinset).image (· + 1) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, List.mem_toFinset,
      List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, hL⟩
      exact ⟨t - 1, ⟨by omega, by rwa [Nat.sub_add_cancel h1]⟩, by omega⟩
    · rintro ⟨i, ⟨hi, hL⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, hL⟩
  rw [hset, Finset.card_image_of_injective _ (fun _ _ h => by omega),
    List.toFinset_card_of_nodup ((List.nodup_range).filter _)]

lemma forall_icc_200_of_range (L₁ L₂ : List ℕ)
    (h : (List.range 200).all (fun i => decide (i + 1 ∈ L₁) || decide (i + 1 ∈ L₂)) = true) :
    ∀ t ∈ Finset.Icc 1 200, t ∈ L₁ ∨ t ∈ L₂ := by
  intro t ht
  simp only [Finset.mem_Icc] at ht
  have hi := List.all_eq_true.mp h (t - 1) (by simp; omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq, show t - 1 + 1 = t by omega] at hi
  exact hi

set_option maxRecDepth 20000 in
theorem q_ids_card :
    ((List.range 200).filter (fun i => decide (i + 1 ∈ qPosIds))).length = 123 := by decide

set_option maxRecDepth 20000 in
theorem q_ids_cov :
    (List.range 200).all (fun i => decide (i + 1 ∈ qPosIds) || decide (i + 1 ∈ qNegIds)) = true := by
  decide

set_option maxRecDepth 20000 in
theorem Q_ids_card :
    ((List.range 200).filter (fun i => decide (i + 1 ∈ QPosIds))).length = 79 := by decide

set_option maxRecDepth 20000 in
theorem Q_ids_cov :
    (List.range 200).all (fun i => decide (i + 1 ∈ QPosIds) || decide (i + 1 ∈ QNegIds)) = true := by
  decide

theorem q_count :
    ((Finset.Icc 1 200).filter (fun t : ℕ => 3 ≤ q (t : F))).card = 123 := by
  have hS : qPosData.map Prod.fst = qPosIds := rfl
  have hN : qNegData.map Prod.fst = qNegIds := rfl
  have hcard : ((Finset.Icc 1 200).filter (fun t : ℕ => t ∈ qPosIds)).card = 123 := by
    rw [card_icc_200_filter_list, q_ids_card]
  have hcov : ∀ t ∈ Finset.Icc 1 200, t ∈ qPosIds ∨ t ∈ qNegIds :=
    forall_icc_200_of_range qPosIds qNegIds q_ids_cov
  have hpos : ∀ t ∈ qPosIds, 3 ≤ q (t : F) := by
    intro t ht
    rw [← hS, List.mem_map] at ht
    obtain ⟨p, hp, rfl⟩ := ht
    have hchk := List.all_eq_true.mp qPosData_ok p hp
    simpa only [q, arc_one_zero_eq_block] using checkGapBlock_sound hchk
  have hneg : ∀ t ∈ qNegIds, ¬ (3 ≤ q (t : F)) := by
    intro t ht
    rw [← hN, List.mem_map] at ht
    obtain ⟨p, hp, rfl⟩ := ht
    have hchk := List.all_eq_true.mp qNegData_ok p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact Nat.not_le_of_gt (q_lt_3_of_witness p.1 p.2 hchk.1 hchk.2)
  rw [← hcard]
  exact congrArg Finset.card (Finset.filter_congr fun t ht => by
    constructor
    · intro h3
      rcases hcov t ht with hS' | hN'
      · exact hS'
      · exact absurd h3 (hneg t hN')
    · exact hpos t)

theorem Q_count :
    ((Finset.Icc 1 200).filter (fun t : ℕ => 50 < Q (t : F))).card = 79 := by
  have hS : QPosAll.map QPosCert.t = QPosIds := rfl
  have hN : QNegData.map Prod.fst = QNegIds := rfl
  have hcard : ((Finset.Icc 1 200).filter (fun t : ℕ => t ∈ QPosIds)).card = 79 := by
    rw [card_icc_200_filter_list, Q_ids_card]
  have hcov : ∀ t ∈ Finset.Icc 1 200, t ∈ QPosIds ∨ t ∈ QNegIds :=
    forall_icc_200_of_range QPosIds QNegIds Q_ids_cov
  have hpos : ∀ t ∈ QPosIds, 50 < Q (t : F) := by
    intro t ht
    rw [← hS, List.mem_map] at ht
    obtain ⟨c, hc, rfl⟩ := ht
    exact Q_gt_50_of_cert c (List.all_eq_true.mp QPosAll_ok c hc)
  have hneg : ∀ t ∈ QNegIds, ¬ (50 < Q (t : F)) := by
    intro t ht
    rw [← hN, List.mem_map] at ht
    obtain ⟨p, hp, rfl⟩ := ht
    have hchk := List.all_eq_true.mp QNegData_ok p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact Nat.not_lt_of_ge (Q_le_50_of_witness p.1 p.2.1 p.2.2 hchk.1.1 hchk.1.2 hchk.2)
  rw [← hcard]
  exact congrArg Finset.card (Finset.filter_congr fun t ht => by
    constructor
    · intro h50
      rcases hcov t ht with hS' | hN'
      · exact hS'
      · exact absurd h50 (hneg t hN')
    · exact hpos t)

end Conjectures.LonelyRunner.TwoAnchorShiftCountAux

theorem Conjectures.LonelyRunner.TwoAnchorShiftCount : (by
  classical
  exact
    let arc : ZMod 401 → ZMod 401 → Finset (ZMod 401) := fun a s =>
      Finset.univ.filter (fun x : ZMod 401 => (a * (x - s)).val < 41)
    let lo : (ZMod 401 → ℕ) → ℕ := fun f =>
      (Finset.univ : Finset (ZMod 401)).inf' ⟨0, Finset.mem_univ 0⟩ f
    let q : ZMod 401 → ℕ := fun a => lo (fun h => ((arc 1 0) ∩ (arc a h)).card)
    let Q : ZMod 401 → ℕ := fun a =>
      lo (fun s => ((arc 1 0) ∩ (arc 2 s)).card +
        9 * lo (fun h => (((arc 1 0) ∪ (arc 2 s)) ∩ (arc a h)).card))
    let ρ : ℝ → ℝ := fun y => min (Int.fract y) (1 - Int.fract y)
    let D : Finset ℕ := Finset.Icc 1 200
    ((D.filter (fun t : ℕ => 50 < Q (t : ZMod 401))).card = 79) ∧
    ((D.filter (fun t : ℕ => 3 ≤ q (t : ZMod 401))).card = 123) ∧
    (∀ a : ZMod 401, a ≠ 0 →
      (∀ α : ℝ, ∃ s : ZMod 401, ∀ x : ZMod 401,
        (ρ ((((a * x).val : ℕ) : ℝ) / 401 + α) ≤ 1 / 20 → x ∈ arc a s)) ∧
      (∀ s : ZMod 401, ∃ α : ℝ, ∀ x : ZMod 401,
        (ρ ((((a * x).val : ℕ) : ℝ) / 401 + α) ≤ 1 / 20 ↔ x ∈ arc a s))) ∧
    (∀ v : Fin 9 → ZMod 401, (∀ i, v i ≠ 0) →
      (50 < 2 * (∑ i, q (v i)) → ∀ s : ZMod 401, ∀ h : Fin 9 → ZMod 401,
        ∃ x : ZMod 401, x ∉ arc 1 0 ∧ x ∉ arc 1 s ∧ ∀ i, x ∉ arc (v i) (h i)) ∧
      (450 < (∑ i, Q (v i)) → ∀ s : ZMod 401, ∀ h : Fin 9 → ZMod 401,
        ∃ x : ZMod 401, x ∉ arc 1 0 ∧ x ∉ arc 2 s ∧ ∀ i, x ∉ arc (v i) (h i)))) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Conjectures.LonelyRunner.TwoAnchorShiftCountAux.Q_count]
    exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
  · rw [← Conjectures.LonelyRunner.TwoAnchorShiftCountAux.q_count]
    exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
  · exact Conjectures.LonelyRunner.TwoAnchorShiftCountAux.part3
  · intro v hv
    refine ⟨fun hgt s h => ?_, fun hgt s h => ?_⟩
    · by_contra hno
      push Not at hno
      have hcov : ∀ x : ZMod 401,
          x ∈ Conjectures.LonelyRunner.TwoAnchorShiftCountAux.arc 1 0 ∨
          x ∈ Conjectures.LonelyRunner.TwoAnchorShiftCountAux.arc 1 s ∨
          ∃ i, x ∈ Conjectures.LonelyRunner.TwoAnchorShiftCountAux.arc (v i) (h i) := by
        intro x
        by_cases h1 : x ∈ Conjectures.LonelyRunner.TwoAnchorShiftCountAux.arc 1 0
        · exact Or.inl h1
        · by_cases h2 : x ∈ Conjectures.LonelyRunner.TwoAnchorShiftCountAux.arc 1 s
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (hno x h1 h2))
      have hle := Conjectures.LonelyRunner.TwoAnchorShiftCountAux.cover_bound_q v hv s h hcov
      exact Nat.not_lt_of_ge hle hgt
    · by_contra hno
      push Not at hno
      have hcov : ∀ x : ZMod 401,
          x ∈ Conjectures.LonelyRunner.TwoAnchorShiftCountAux.arc 1 0 ∨
          x ∈ Conjectures.LonelyRunner.TwoAnchorShiftCountAux.arc 2 s ∨
          ∃ i, x ∈ Conjectures.LonelyRunner.TwoAnchorShiftCountAux.arc (v i) (h i) := by
        intro x
        by_cases h1 : x ∈ Conjectures.LonelyRunner.TwoAnchorShiftCountAux.arc 1 0
        · exact Or.inl h1
        · by_cases h2 : x ∈ Conjectures.LonelyRunner.TwoAnchorShiftCountAux.arc 2 s
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (hno x h1 h2))
      have hle := Conjectures.LonelyRunner.TwoAnchorShiftCountAux.cover_bound_Q v hv s h hcov
      exact Nat.not_lt_of_ge hle hgt

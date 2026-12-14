import Conjectures.EmberEdisonNumberTheory.FrontierDs4StepVariance.Goldbach.DoubleSieveVarianceAtoms
import Conjectures.EmberEdisonNumberTheory.FrontierDs4StepVariance.Goldbach.DoubleSieve4VarianceCont
import Conjectures.EmberEdisonNumberTheory.FrontierDs4StepVariance.Goldbach.DoubleSieve4VarianceBasic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve4VarianceAtoms5 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.Ds4V

open Finset
open DsM1 (tupleSet tupList mem_tupleSet card_tupleSet_le)
open scoped Classical

noncomputable section

def inPiece (X k : ℕ) (t : ℝ) : Prop := cut X k ≤ t ∧ t < cut X (k + 1)

def inBox5 (X : ℕ) (κ t : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  inPiece X κ.1 t.1 ∧ inPiece X κ.2.1 t.2.1 ∧ inPiece X κ.2.2.1 t.2.2.1 ∧
    inPiece X κ.2.2.2.1 t.2.2.2.1 ∧ inPiece X κ.2.2.2.2 t.2.2.2.2

def cnt5 (X : ℕ) (κ : ℕ × ℕ × ℕ × ℕ × ℕ) (n : ℕ) : ℕ := ((tupleSet n).filter (inBox5 X κ)).card

theorem inPiece_nat {X : ℕ} (hX : 3 ≤ X) (k p : ℕ) :
    inPiece X k (p : ℝ) ↔ (sr2Z X ds4Theta ≤ p ∧ p < X ∧ lab X (p : ℝ) = k) := by
  obtain ⟨hZ, hZx, hx⟩ := zR_facts hX
  unfold inPiece
  rw [label_spec hx (by linarith) hZx]
  unfold zR x
  rw [Nat.cast_le, Nat.cast_lt]

theorem lab_nat_lt {X : ℕ} (hX : 3 ≤ X) {p : ℕ} (hp : 1 ≤ p) (hpX : p < X) :
    lab X (p : ℝ) < 1282 := by
  obtain ⟨-, -, hx⟩ := zR_facts hX
  refine lab_lt_1282 hx (by exact_mod_cast hp) ?_
  unfold x
  exact_mod_cast hpX

theorem ds4Ord5_eq (τ : DSTable) (X n : ℕ) :
    ds4Ord5 τ X n = ∑ t ∈ tupleSet n,
      (if sr2Z X ds4Theta ≤ min t.1 (min t.2.1 (min t.2.2.1 (min t.2.2.2.1 t.2.2.2.2))) then
        ds4Psi τ X 5 [(t.1 : ℝ), (t.2.1 : ℝ), (t.2.2.1 : ℝ), (t.2.2.2.1 : ℝ), (t.2.2.2.2 : ℝ)]
       else 0) := by
  unfold ds4Ord5 tupleSet
  rw [sum_filter]
  simp only [sum_product, ite_and]

theorem term_eq5 (τ : DSTable) {X : ℕ} (hX : 3 ≤ X) {p₁ p₂ p₃ p₄ p₅ : ℕ}
    (h1 : 1 ≤ p₁ ∧ p₁ < X) (h2 : 1 ≤ p₂ ∧ p₂ < X) (h3 : 1 ≤ p₃ ∧ p₃ < X)
    (h4 : 1 ≤ p₄ ∧ p₄ < X) (h5 : 1 ≤ p₅ ∧ p₅ < X) :
    (if sr2Z X ds4Theta ≤ min p₁ (min p₂ (min p₃ (min p₄ p₅))) then
        ds4Psi τ X 5 [(p₁ : ℝ), (p₂ : ℝ), (p₃ : ℝ), (p₄ : ℝ), (p₅ : ℝ)] else 0) =
      ∑ κ ∈ K5, PsiK5 τ κ * (if inBox5 X κ (p₁, p₂, p₃, p₄, p₅) then 1 else 0) := by
  by_cases hmin : sr2Z X ds4Theta ≤ min p₁ (min p₂ (min p₃ (min p₄ p₅)))
  · rw [if_pos hmin]
    simp only [le_min_iff] at hmin
    obtain ⟨z1, z2, z3, z4, z5⟩ := hmin
    have hbox : ∀ κ : ℕ × ℕ × ℕ × ℕ × ℕ, inBox5 X κ (p₁, p₂, p₃, p₄, p₅) ↔
        κ = (lab X p₁, lab X p₂, lab X p₃, lab X p₄, lab X p₅) := by
      rintro ⟨k₁, k₂, k₃, k₄, k₅⟩
      simp only [inBox5, inPiece_nat hX, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨-, -, a⟩, ⟨-, -, b⟩, ⟨-, -, c⟩, ⟨-, -, d⟩, ⟨-, -, e⟩⟩
        exact ⟨a.symm, b.symm, c.symm, d.symm, e.symm⟩
      · rintro ⟨a, b, c, d, e⟩
        exact ⟨⟨z1, h1.2, a.symm⟩, ⟨z2, h2.2, b.symm⟩, ⟨z3, h3.2, c.symm⟩, ⟨z4, h4.2, d.symm⟩,
          ⟨z5, h5.2, e.symm⟩⟩
    rw [Finset.sum_eq_single (lab X p₁, lab X p₂, lab X p₃, lab X p₄, lab X p₅)]
    · rw [if_pos ((hbox _).mpr rfl), mul_one, ds4Psi_eq5]
      rfl
    · intro κ _ hne
      rw [if_neg (fun h => hne ((hbox κ).mp h)), mul_zero]
    · intro hnot
      exfalso
      apply hnot
      simp only [K5, Finset.mem_product, Finset.mem_range]
      exact ⟨lab_nat_lt hX h1.1 h1.2, lab_nat_lt hX h2.1 h2.2, lab_nat_lt hX h3.1 h3.2,
        lab_nat_lt hX h4.1 h4.2, lab_nat_lt hX h5.1 h5.2⟩
  · rw [if_neg hmin]
    symm
    apply Finset.sum_eq_zero
    intro κ _
    rw [if_neg, mul_zero]
    intro hb
    apply hmin
    simp only [le_min_iff]
    obtain ⟨a, b, c, d, e⟩ := hb
    exact ⟨((inPiece_nat hX _ _).mp a).1, ((inPiece_nat hX _ _).mp b).1,
      ((inPiece_nat hX _ _).mp c).1, ((inPiece_nat hX _ _).mp d).1,
      ((inPiece_nat hX _ _).mp e).1⟩

theorem cnt5_cast (X : ℕ) (κ : ℕ × ℕ × ℕ × ℕ × ℕ) (n : ℕ) :
    (cnt5 X κ n : ℝ) = ∑ t ∈ tupleSet n, if inBox5 X κ t then (1 : ℝ) else 0 := by
  unfold cnt5
  rw [Finset.card_filter]
  push_cast
  rfl

theorem ds4Ord5_eq_sum (τ : DSTable) {X : ℕ} (hX : 3 ≤ X) {n : ℕ} (hn : n ≤ 4 * X) :
    ds4Ord5 τ X n = ∑ κ ∈ K5, PsiK5 τ κ * (cnt5 X κ n : ℝ) := by
  rw [ds4Ord5_eq]
  simp_rw [cnt5_cast, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨⟨a1, -, a2⟩, ⟨b1, -, b2⟩, ⟨c1, -, c2⟩, ⟨d1, -, d2⟩, ⟨e1, -, e2⟩⟩ :=
    DsV.tuple_bounds ht hn (by omega)
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := t
  exact term_eq5 τ hX ⟨a1.one_le, a2⟩ ⟨b1.one_le, b2⟩ ⟨c1.one_le, c2⟩ ⟨d1.one_le, d2⟩
    ⟨e1.one_le, e2⟩

def loC5 (X : ℕ) (κ : ℕ × ℕ × ℕ × ℕ × ℕ) : Fin 5 → ℝ :=
  ![(⌈cut X κ.1⌉₊ : ℝ) - 1, (⌈cut X κ.2.1⌉₊ : ℝ) - 1, (⌈cut X κ.2.2.1⌉₊ : ℝ) - 1,
    (⌈cut X κ.2.2.2.1⌉₊ : ℝ) - 1, (⌈cut X κ.2.2.2.2⌉₊ : ℝ) - 1]

def hiC5 (X : ℕ) (κ : ℕ × ℕ × ℕ × ℕ × ℕ) : Fin 5 → ℝ :=
  ![(⌈cut X (κ.1 + 1)⌉₊ : ℝ) - 1, (⌈cut X (κ.2.1 + 1)⌉₊ : ℝ) - 1,
    (⌈cut X (κ.2.2.1 + 1)⌉₊ : ℝ) - 1, (⌈cut X (κ.2.2.2.1 + 1)⌉₊ : ℝ) - 1,
    (⌈cut X (κ.2.2.2.2 + 1)⌉₊ : ℝ) - 1]

theorem cnt5_mul_chi {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (κ : ℕ × ℕ × ℕ × ℕ × ℕ)
    (n : ℕ) :
    ((cnt5 X κ n : ℕ) : ℂ) * χ (n : ZMod q) = dsBoxCount χ (loC5 X κ) (hiC5 X κ) n := by
  rw [DsV.boxCount_eq_sum]
  unfold cnt5
  rw [Finset.card_filter]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h : inBox5 X κ t ↔
      (∀ i : Fin 5, loC5 X κ i < DsV.tvec t i ∧ DsV.tvec t i ≤ hiC5 X κ i) := by
    rw [DsV.forall_fin5]
    unfold inBox5 inPiece
    rw [DsV.piece_nat, DsV.piece_nat, DsV.piece_nat, DsV.piece_nat, DsV.piece_nat]
    rfl
  by_cases hb : inBox5 X κ t
  · rw [if_pos hb, if_pos (h.mp hb), one_mul]
  · rw [if_neg hb, if_neg (fun h' => hb (h.mpr h')), zero_mul]

def inBoxOc5 (X : ℕ) (κ t : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  (cut X κ.1 < t.1 ∧ (t.1 : ℝ) ≤ cut X (κ.1 + 1)) ∧
  (cut X κ.2.1 < t.2.1 ∧ (t.2.1 : ℝ) ≤ cut X (κ.2.1 + 1)) ∧
  (cut X κ.2.2.1 < t.2.2.1 ∧ (t.2.2.1 : ℝ) ≤ cut X (κ.2.2.1 + 1)) ∧
  (cut X κ.2.2.2.1 < t.2.2.2.1 ∧ (t.2.2.2.1 : ℝ) ≤ cut X (κ.2.2.2.1 + 1)) ∧
  (cut X κ.2.2.2.2 < t.2.2.2.2 ∧ (t.2.2.2.2 : ℝ) ≤ cut X (κ.2.2.2.2 + 1))

theorem boxCount_loK5 {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (κ : ℕ × ℕ × ℕ × ℕ × ℕ)
    (n : ℕ) :
    dsBoxCount χ (loK5 X κ) (hiK5 X κ) n =
      ∑ t ∈ tupleSet n, if inBoxOc5 X κ t then χ (n : ZMod q) else 0 := by
  rw [DsV.boxCount_eq_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h : (∀ i : Fin 5, loK5 X κ i < DsV.tvec t i ∧ DsV.tvec t i ≤ hiK5 X κ i) ↔
      inBoxOc5 X κ t := by
    rw [DsV.forall_fin5]
    rfl
  by_cases hb : inBoxOc5 X κ t
  · rw [if_pos hb, if_pos (h.mpr hb)]
  · rw [if_neg hb, if_neg (fun h' => hb (h.mp h'))]

def endpt5 (X : ℕ) (κ : ℕ × ℕ × ℕ × ℕ × ℕ) : Fin 10 → ℕ :=
  ![⌊cut X κ.1⌋₊, ⌊cut X (κ.1 + 1)⌋₊, ⌊cut X κ.2.1⌋₊, ⌊cut X (κ.2.1 + 1)⌋₊,
    ⌊cut X κ.2.2.1⌋₊, ⌊cut X (κ.2.2.1 + 1)⌋₊, ⌊cut X κ.2.2.2.1⌋₊, ⌊cut X (κ.2.2.2.1 + 1)⌋₊,
    ⌊cut X κ.2.2.2.2⌋₊, ⌊cut X (κ.2.2.2.2 + 1)⌋₊]

def bad5 (X : ℕ) (κ : ℕ × ℕ × ℕ × ℕ × ℕ) (n : ℕ) : Prop := ∃ j : Fin 10, endpt5 X κ j ∣ n

theorem boxes_agree5 {X n : ℕ} {κ t : ℕ × ℕ × ℕ × ℕ × ℕ} (hbad : ¬ bad5 X κ n)
    (h1 : t.1 ∣ n) (h2 : t.2.1 ∣ n) (h3 : t.2.2.1 ∣ n) (h4 : t.2.2.2.1 ∣ n)
    (h5 : t.2.2.2.2 ∣ n) : inBoxOc5 X κ t ↔ inBox5 X κ t := by
  have hne : ∀ j : Fin 10, ∀ p : ℕ, p ∣ n → endpt5 X κ j ≠ p := by
    intro j p hp he
    exact hbad ⟨j, he ▸ hp⟩
  unfold inBoxOc5 inBox5 inPiece
  rw [DsV.coord_iff (hne 0 _ h1) (hne 1 _ h1), DsV.coord_iff (hne 2 _ h2) (hne 3 _ h2),
    DsV.coord_iff (hne 4 _ h3) (hne 5 _ h3), DsV.coord_iff (hne 6 _ h4) (hne 7 _ h4),
    DsV.coord_iff (hne 8 _ h5) (hne 9 _ h5)]

theorem boxCount_sub_le5 {q : ℕ} (χ : DirichletCharacter ℂ q) {X : ℕ} (κ : ℕ × ℕ × ℕ × ℕ × ℕ)
    (n : ℕ) :
    ‖dsBoxCount χ (loK5 X κ) (hiK5 X κ) n - ((cnt5 X κ n : ℕ) : ℂ) * χ (n : ZMod q)‖ ≤
      120 * (if bad5 X κ n then 1 else 0) := by
  have hcnt : ((cnt5 X κ n : ℕ) : ℂ) * χ (n : ZMod q) =
      ∑ t ∈ tupleSet n, if inBox5 X κ t then χ (n : ZMod q) else 0 := by
    unfold cnt5
    rw [Finset.card_filter]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp
  rw [boxCount_loK5, hcnt, ← Finset.sum_sub_distrib]
  by_cases hb : bad5 X κ n
  · rw [if_pos hb, mul_one]
    calc ‖∑ t ∈ tupleSet n, ((if inBoxOc5 X κ t then χ (n : ZMod q) else 0) -
          (if inBox5 X κ t then χ (n : ZMod q) else 0))‖
        ≤ ∑ t ∈ tupleSet n, ‖(if inBoxOc5 X κ t then χ (n : ZMod q) else 0) -
          (if inBox5 X κ t then χ (n : ZMod q) else 0)‖ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ tupleSet n, (1 : ℝ) :=
          Finset.sum_le_sum fun t _ =>
            DsV.norm_ite_sub_ite_le (DirichletCharacter.norm_le_one χ _)
      _ = ((tupleSet n).card : ℝ) := by simp
      _ ≤ 120 := by exact_mod_cast card_tupleSet_le n
  · rw [if_neg hb, mul_zero]
    apply le_of_eq
    rw [norm_eq_zero]
    apply Finset.sum_eq_zero
    intro t ht
    obtain ⟨hmem, -⟩ := mem_tupleSet.mp ht
    have hd : ∀ p ∈ tupList t, p ∣ n := fun p hp => Nat.dvd_of_mem_primeFactors (hmem p hp)
    have hagree := boxes_agree5 hb (hd t.1 (by simp [tupList])) (hd t.2.1 (by simp [tupList]))
      (hd t.2.2.1 (by simp [tupList])) (hd t.2.2.2.1 (by simp [tupList]))
      (hd t.2.2.2.2 (by simp [tupList]))
    by_cases h : inBox5 X κ t
    · rw [if_pos h, if_pos (hagree.mpr h), sub_self]
    · rw [if_neg h, if_neg (fun h' => h (hagree.mp h')), sub_self]

theorem endpt5_ge {X : ℕ} (κ : ℕ × ℕ × ℕ × ℕ × ℕ) (j : Fin 10) :
    sr2Z X ds4Theta ≤ endpt5 X κ j := by
  have h : ∀ k : ℕ, sr2Z X ds4Theta ≤ ⌊cut X k⌋₊ := fun k => Nat.le_floor (zR_le_cut X k)
  fin_cases j <;> exact h _

theorem dvd_window_le {X : ℕ} (hX : 3 ≤ X) {e : ℕ} (he : sr2Z X ds4Theta ≤ e) (u m : ℕ) :
    (∑ n ∈ Ioc u (u + m), if e ∣ n then (1 : ℝ) else 0) ≤ (m : ℝ) / zR X + 1 := by
  obtain ⟨hZ, -, -⟩ := zR_facts hX
  have hZ0 : 0 < zR X := by linarith
  have hZn : 0 < sr2Z X ds4Theta := by
    have : (0 : ℝ) < (sr2Z X ds4Theta : ℝ) := hZ0
    exact_mod_cast this
  have hpos : 0 < e := lt_of_lt_of_le hZn he
  have hc := DsV.card_dvd_window u m e hpos
  rw [Finset.card_filter] at hc
  push_cast at hc
  refine hc.trans ?_
  have hger : zR X ≤ (e : ℝ) := by
    unfold zR
    exact_mod_cast he
  have : (m : ℝ) / (e : ℝ) ≤ (m : ℝ) / zR X :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg m) hZ0 hger
  linarith

theorem bad_window5 {q : ℕ} (χ : DirichletCharacter ℂ q) {X : ℕ} (hX : 3 ≤ X)
    (κ : ℕ × ℕ × ℕ × ℕ × ℕ) (u m : ℕ) :
    ‖∑ n ∈ Ioc u (u + m),
        (dsBoxCount χ (loK5 X κ) (hiK5 X κ) n - ((cnt5 X κ n : ℕ) : ℂ) * χ (n : ZMod q))‖ ≤
      1200 * ((m : ℝ) / zR X + 1) := by
  have hbad : ∀ n : ℕ, (if bad5 X κ n then (1 : ℝ) else 0) ≤
      ∑ j : Fin 10, if endpt5 X κ j ∣ n then (1 : ℝ) else 0 := by
    intro n
    by_cases hb : bad5 X κ n
    · obtain ⟨j, hj⟩ := hb
      rw [if_pos ⟨j, hj⟩]
      calc (1 : ℝ) = if endpt5 X κ j ∣ n then (1 : ℝ) else 0 := by rw [if_pos hj]
        _ ≤ _ := Finset.single_le_sum
            (f := fun j : Fin 10 => if endpt5 X κ j ∣ n then (1 : ℝ) else 0)
            (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
    · rw [if_neg hb]
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  calc ‖∑ n ∈ Ioc u (u + m),
        (dsBoxCount χ (loK5 X κ) (hiK5 X κ) n - ((cnt5 X κ n : ℕ) : ℂ) * χ (n : ZMod q))‖
      ≤ ∑ n ∈ Ioc u (u + m),
        ‖dsBoxCount χ (loK5 X κ) (hiK5 X κ) n - ((cnt5 X κ n : ℕ) : ℂ) * χ (n : ZMod q)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Ioc u (u + m), 120 * (if bad5 X κ n then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun n _ => boxCount_sub_le5 χ κ n
    _ ≤ ∑ n ∈ Ioc u (u + m), 120 * ∑ j : Fin 10, if endpt5 X κ j ∣ n then (1 : ℝ) else 0 :=
        Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hbad n) (by norm_num)
    _ = 120 * ∑ j : Fin 10, ∑ n ∈ Ioc u (u + m), if endpt5 X κ j ∣ n then (1 : ℝ) else 0 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 120 * ∑ _j : Fin 10, ((m : ℝ) / zR X + 1) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => dvd_window_le hX (endpt5_ge κ j) u m) (by norm_num)
    _ = 1200 * ((m : ℝ) / zR X + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

theorem cut_ok {X : ℕ} (hX : 3 ≤ X) (k : ℕ) :
    ((sr2Z X ds4Theta : ℝ) ≤ cut X k + 1 ∧ cut X k ≤ cut X (k + 1) ∧ cut X (k + 1) ≤ x X) ∧
      2 ≤ cut X k := by
  obtain ⟨hZ, hZx, hx⟩ := zR_facts hX
  have h1 : zR X ≤ cut X k := zR_le_cut X k
  refine ⟨⟨?_, cut_mono hx.le (Nat.le_succ k), cut_le_x hZx _⟩, by linarith⟩
  unfold zR at h1
  linarith

theorem ceil_ok {X : ℕ} (hX : 3 ≤ X) (k : ℕ) :
    (sr2Z X ds4Theta : ℝ) ≤ ((⌈cut X k⌉₊ : ℝ) - 1) + 1 ∧
      (⌈cut X k⌉₊ : ℝ) - 1 ≤ (⌈cut X (k + 1)⌉₊ : ℝ) - 1 ∧
      (⌈cut X (k + 1)⌉₊ : ℝ) - 1 ≤ x X := by
  obtain ⟨hZ, hZx, hx⟩ := zR_facts hX
  have h1 : zR X ≤ cut X k := zR_le_cut X k
  have h2 : cut X k ≤ (⌈cut X k⌉₊ : ℝ) := Nat.le_ceil _
  have h3 : (⌈cut X k⌉₊ : ℝ) ≤ (⌈cut X (k + 1)⌉₊ : ℝ) := by
    exact_mod_cast Nat.ceil_mono (cut_mono hx.le (Nat.le_succ k))
  have h4 : (⌈cut X (k + 1)⌉₊ : ℝ) ≤ x X := by
    have : ⌈cut X (k + 1)⌉₊ ≤ X := Nat.ceil_le.mpr (by simpa [x] using cut_le_x hZx (k + 1))
    unfold x
    exact_mod_cast this
  unfold zR at h1
  refine ⟨by linarith, by linarith, by linarith⟩

theorem loK5_ok {X : ℕ} (hX : 3 ≤ X) (κ : ℕ × ℕ × ℕ × ℕ × ℕ) (i : Fin 5) :
    ((sr2Z X ds4Theta : ℝ) ≤ loK5 X κ i + 1 ∧ loK5 X κ i ≤ hiK5 X κ i ∧ hiK5 X κ i ≤ x X) ∧
      2 ≤ loK5 X κ i := by
  fin_cases i <;> exact cut_ok hX _

theorem loC5_ok {X : ℕ} (hX : 3 ≤ X) (κ : ℕ × ℕ × ℕ × ℕ × ℕ) (i : Fin 5) :
    (sr2Z X ds4Theta : ℝ) ≤ loC5 X κ i + 1 ∧ loC5 X κ i ≤ hiC5 X κ i ∧ hiC5 X κ i ≤ x X := by
  fin_cases i <;> exact ceil_ok hX _

theorem PsiK5_nonneg (τ : DSTable) (κ : ℕ × ℕ × ℕ × ℕ × ℕ) : 0 ≤ PsiK5 τ κ :=
  Psi5_nonneg τ _ _ _ _ _

theorem PsiK5_le {τ : DSTable} (hτ : ds4TableOK τ) (κ : ℕ × ℕ × ℕ × ℕ × ℕ) : PsiK5 τ κ ≤ 1436 :=
  Psi5_le hτ _ _ _ _ _

theorem card_K5 : K5.card = 1282 ^ 5 := by
  simp [K5, Finset.card_product]

end

end Goldbach.Ds4V

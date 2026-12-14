import Mathlib
import Conjectures.Erdos.P1083.Part090

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackD.TerminalNonlinear
noncomputable section
namespace DistinctDistances
namespace TrackD
open scoped BigOperators
open scoped Classical
noncomputable section
def CardLe {α : Type*} (S : Set α) (r : ℝ) : Prop := S.Finite ∧ (S.ncard : ℝ) ≤ r
def groupedWeight {α ι β : Type*} (Pc : Finset α) (I : Finset ι) (n : ι → ℝ)
    (grp : α → ι → Option β) : ℝ :=
  ∑ p ∈ Pc, ∑ i ∈ I.filter (fun i => (grp p i).isSome), n i
private noncomputable def d4GroupMass {α ι β : Type*} (I : Finset ι) (n : ι → ℝ)
    (grp : α → ι → Option β) (p : α) (γ : β) : ℝ :=
  ∑ i ∈ I, if grp p i = some γ then n i else 0
private theorem groupedWeight_eq_sigma {α ι β : Type*} (Pc : Finset α) (I : Finset ι)
    (n : ι → ℝ) (grp : α → ι → Option β) (Γ : α → Finset β)
    (hΓ : ∀ p ∈ Pc, ∀ i ∈ I, ∀ γ, grp p i = some γ → γ ∈ Γ p) :
    groupedWeight Pc I n grp =
      ∑ z ∈ Pc.sigma Γ, d4GroupMass I n grp z.1 z.2 := by
  classical
  unfold groupedWeight
  simp only [Finset.sum_filter]
  rw [Finset.sum_sigma]
  simp only [d4GroupMass]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hnone : grp p i = none
  · simp [hnone]
  · obtain ⟨γ, hγ⟩ : ∃ γ, grp p i = some γ := by
      cases h : grp p i with
      | none => exact False.elim (hnone h)
      | some γ => exact ⟨γ, rfl⟩
    have hγmem := hΓ p hp i hi γ hγ
    rw [if_pos (by simp [hγ])]
    rw [Finset.sum_eq_single γ]
    · simp [hγ]
    · intro γ' hγ' hne
      simp [hγ, Ne.symm hne]
    · intro hnot
      exact False.elim (hnot hγmem)
private theorem d4GroupMass_sq_le_offdiag {α ι β : Type*} (I : Finset ι)
    (n : ι → ℝ) (grp : α → ι → Option β) (p : α) (γ : β)
    (M C₁ : ℝ) (e : α → β → ℝ) (hM : 0 ≤ M) (hC₁ : 0 < C₁)
    (he : 1 ≤ e p γ)
    (hn : ∀ i ∈ I, 0 ≤ n i)
    (hmass : ∀ i ∈ I, grp p i = some γ → n i ≤ C₁ * M * e p γ)
    (hlarge : 2 * C₁ * M * e p γ < d4GroupMass I n grp p γ) :
    (d4GroupMass I n grp p γ) ^ 2 ≤
      2 * ∑ i ∈ I, ∑ j ∈ I,
        (if i ≠ j ∧ grp p i = some γ ∧ grp p j = some γ then n i * n j else 0) := by
  classical
  let a := C₁ * M * e p γ
  let w := d4GroupMass I n grp p γ
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hw : 0 ≤ w := by
    dsimp [w, d4GroupMass]
    exact Finset.sum_nonneg fun i hi => by
      split_ifs
      · exact hn i hi
      · exact le_rfl
  have hdiag :
      ∑ i ∈ I, (if grp p i = some γ then n i ^ 2 else 0) ≤ a * w := by
    calc
      ∑ i ∈ I, (if grp p i = some γ then n i ^ 2 else 0) ≤
          ∑ i ∈ I, (if grp p i = some γ then a * n i else 0) := by
        apply Finset.sum_le_sum
        intro i hi
        split_ifs with hg
        · have hn' := hn i hi
          have hm' := hmass i hi hg
          change n i ≤ a at hm'
          nlinarith
        · rfl
      _ = a * w := by
        simp [w, a, d4GroupMass, Finset.mul_sum, mul_ite]
  have hexpand : w ^ 2 =
      (∑ i ∈ I, (if grp p i = some γ then n i ^ 2 else 0)) +
        (∑ i ∈ I, ∑ j ∈ I,
          (if i ≠ j ∧ grp p i = some γ ∧ grp p j = some γ then n i * n j else 0)) := by
    let s := I ×ˢ I
    let f : ι × ι → ℝ := fun ij =>
      (if grp p ij.1 = some γ then n ij.1 else 0) *
        (if grp p ij.2 = some γ then n ij.2 else 0)
    have hprod : w ^ 2 = ∑ ij ∈ s, f ij := by
      simp only [w, d4GroupMass, sq, s, f]
      rw [Finset.sum_mul_sum]
      simpa [f, s] using
        (Finset.sum_product' I I
          (fun i j => (if grp p i = some γ then n i else 0) *
            (if grp p j = some γ then n j else 0))).symm
    rw [hprod]
    rw [← Finset.sum_filter_add_sum_filter_not s (fun ij => ij.1 = ij.2) f]
    have hdiag' :
        ∑ ij ∈ s.filter (fun ij => ij.1 = ij.2), f ij =
          ∑ i ∈ I, (if grp p i = some γ then n i ^ 2 else 0) := by
      rw [Finset.sum_filter]
      change ∑ ij ∈ I ×ˢ I, (if ij.1 = ij.2 then f ij else 0) = _
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro i hi
      simp [f, pow_two, hi]
      intro hnot hgrp
      exact False.elim (hnot hgrp)
    have hoff' :
        ∑ ij ∈ s.filter (fun ij => ¬ ij.1 = ij.2), f ij =
          ∑ i ∈ I, ∑ j ∈ I,
            (if i ≠ j ∧ grp p i = some γ ∧ grp p j = some γ then n i * n j else 0) := by
      rw [Finset.sum_filter]
      change ∑ ij ∈ I ×ˢ I, (if ¬ ij.1 = ij.2 then f ij else 0) = _
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hij : i = j
      · simp [hij, f]
      · by_cases hgi : grp p i = some γ <;> by_cases hgj : grp p j = some γ <;>
          simp [hij, f, hgi, hgj, and_comm]
    rw [hdiag', hoff']
  have hlarge' : 2 * a < w := by dsimp [a, w]; nlinarith [hlarge]
  have hfinal : w ^ 2 ≤ 2 *
      ∑ i ∈ I, ∑ j ∈ I,
        (if i ≠ j ∧ grp p i = some γ ∧ grp p j = some γ then n i * n j else 0) := by
    rw [hexpand]
    have hgap : 0 ≤ (w - 2 * a) * w := mul_nonneg (by linarith) hw
    nlinarith
  simpa [w] using hfinal
theorem terminal_d4_core {α ι β : Type*} (Pc : Finset α) (I : Finset ι) (n : ι → ℝ)
    (grp : α → ι → Option β) (e : α → β → ℝ) (N M E C₁ C₂ : ℝ)
    (hM : 0 ≤ M) (hE0 : 0 ≤ E)
    (hPc : (Pc.card : ℝ) ≤ N) (hn : ∀ i ∈ I, 0 ≤ n i) (hsum : ∑ i ∈ I, n i ≤ N)
    (he : ∀ p ∈ Pc, ∀ γ, 1 ≤ e p γ)
    (Γ : α → Finset β) (hΓ : ∀ p ∈ Pc, ∀ i ∈ I, ∀ γ, grp p i = some γ → γ ∈ Γ p)
    (hE : ∀ p ∈ Pc, ∑ γ ∈ Γ p, e p γ ≤ E)
    (hC₁ : 0 < C₁) (hmass : ∀ p ∈ Pc, ∀ i ∈ I, ∀ γ, grp p i = some γ → n i ≤ C₁ * M * e p γ)
    (hC₂ : 0 ≤ C₂)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∑ p ∈ Pc, ∑ γ ∈ Γ p, (if grp p i = some γ ∧ grp p j = some γ then (e p γ)⁻¹ else 0)
        ≤ C₂) :
    groupedWeight Pc I n grp ≤
      2 * C₁ * M * N * E + Real.sqrt (2 * C₂ * E) * N ^ ((3 : ℝ) / 2) := by
  classical
  let G := Pc.sigma Γ
  let w := d4GroupMass I n grp
  let off := fun p γ =>
    ∑ i ∈ I, ∑ j ∈ I,
      (if i ≠ j ∧ grp p i = some γ ∧ grp p j = some γ then n i * n j else 0)
  let small := G.filter (fun z => w z.1 z.2 ≤ 2 * C₁ * M * e z.1 z.2)
  let large := G.filter (fun z => 2 * C₁ * M * e z.1 z.2 < w z.1 z.2)
  have hN0 : 0 ≤ N := by
    have hc : 0 ≤ (Pc.card : ℝ) := Nat.cast_nonneg _
    linarith
  have hfactor0 : 0 ≤ 2 * C₁ * M := by positivity
  have hsumN0 : 0 ≤ ∑ i ∈ I, n i := Finset.sum_nonneg fun i hi => hn i hi
  have htotal : groupedWeight Pc I n grp = ∑ z ∈ G, w z.1 z.2 := by
    simpa [G, w] using groupedWeight_eq_sigma Pc I n grp Γ hΓ
  have hmassE : ∑ z ∈ G, e z.1 z.2 ≤ N * E := by
    rw [Finset.sum_sigma]
    calc
      ∑ p ∈ Pc, ∑ γ ∈ Γ p, e p γ ≤ ∑ p ∈ Pc, E :=
        Finset.sum_le_sum fun p hp => hE p hp
      _ = (Pc.card : ℝ) * E := by simp
      _ ≤ N * E := mul_le_mul_of_nonneg_right hPc hE0
  have hw0 : ∀ z ∈ G, 0 ≤ w z.1 z.2 := by
    intro z hz
    dsimp [w, d4GroupMass]
    exact Finset.sum_nonneg fun i hi => by
      split_ifs
      · exact hn i hi
      · exact le_rfl
  have hoff0 : ∀ z ∈ G, 0 ≤ off z.1 z.2 := by
    intro z hz
    dsimp [off]
    exact Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => by
      split_ifs with h
      · exact mul_nonneg (hn i hi) (hn j hj)
      · positivity
  have hsplit : ∑ z ∈ G, w z.1 z.2 =
      (∑ z ∈ small, w z.1 z.2) + (∑ z ∈ large, w z.1 z.2) := by
    rw [← Finset.sum_filter_add_sum_filter_not G
      (fun z => w z.1 z.2 ≤ 2 * C₁ * M * e z.1 z.2) (fun z => w z.1 z.2)]
    simp [small, large, not_le]
  have hsmall : ∑ z ∈ small, w z.1 z.2 ≤ 2 * C₁ * M * N * E := by
    calc
      ∑ z ∈ small, w z.1 z.2 ≤ ∑ z ∈ small, 2 * C₁ * M * e z.1 z.2 :=
        Finset.sum_le_sum fun z hz => (Finset.mem_filter.mp hz).2
      _ ≤ ∑ z ∈ G, 2 * C₁ * M * e z.1 z.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by
          intro z hz _
          exact mul_nonneg hfactor0
            (le_trans (by norm_num) (he z.1 (Finset.mem_sigma.mp hz).1 z.2)))
      _ = (2 * C₁ * M) * ∑ z ∈ G, e z.1 z.2 := by
        rw [Finset.mul_sum]
      _ ≤ (2 * C₁ * M) * (N * E) := mul_le_mul_of_nonneg_left hmassE hfactor0
      _ = 2 * C₁ * M * N * E := by ring
  have hpairG : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∑ z ∈ G,
        (if grp z.1 i = some z.2 ∧ grp z.1 j = some z.2 then (e z.1 z.2)⁻¹ else 0) ≤ C₂ := by
    intro i hi j hj hij
    simpa [G, Finset.sum_sigma] using hpair i hi j hj hij
  have henergy : ∑ z ∈ G, off z.1 z.2 / e z.1 z.2 ≤ C₂ * (∑ i ∈ I, n i) ^ 2 := by
    calc
      ∑ z ∈ G, off z.1 z.2 / e z.1 z.2 =
          ∑ z ∈ G, ∑ i ∈ I, ∑ j ∈ I,
            n i * n j * (if i ≠ j ∧ grp z.1 i = some z.2 ∧ grp z.1 j = some z.2
              then (e z.1 z.2)⁻¹ else 0) := by
        apply Finset.sum_congr rfl
        intro z hz
        dsimp [off]
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hcond : i ≠ j ∧ grp z.1 i = some z.2 ∧ grp z.1 j = some z.2
        · simp [hcond, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
        · simp [hcond]
      _ = ∑ i ∈ I, ∑ j ∈ I, ∑ z ∈ G,
            n i * n j * (if i ≠ j ∧ grp z.1 i = some z.2 ∧ grp z.1 j = some z.2
              then (e z.1 z.2)⁻¹ else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        exact Finset.sum_comm
      _ ≤ ∑ i ∈ I, ∑ j ∈ I, n i * n j * C₂ := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        by_cases hij : i = j
        · have hnonneg : 0 ≤ n i * n i * C₂ := by
            have hnn : 0 ≤ n i * n i := by
              simpa [pow_two] using sq_nonneg (n i)
            exact mul_nonneg hnn hC₂
          simpa [hij] using hnonneg
        · have hcoef :
              ∑ z ∈ G,
                (if grp z.1 i = some z.2 ∧ grp z.1 j = some z.2
                  then (e z.1 z.2)⁻¹ else 0) ≤ C₂ := by
              simpa using hpairG i hi j hj hij
          have hnij : 0 ≤ n i * n j := mul_nonneg (hn i hi) (hn j hj)
          calc
            ∑ z ∈ G, n i * n j *
                (if i ≠ j ∧ grp z.1 i = some z.2 ∧ grp z.1 j = some z.2
                  then (e z.1 z.2)⁻¹ else 0) =
                n i * n j * ∑ z ∈ G,
                  (if grp z.1 i = some z.2 ∧ grp z.1 j = some z.2
                    then (e z.1 z.2)⁻¹ else 0) := by
              simp [hij, Finset.mul_sum]
            _ ≤ n i * n j * C₂ := mul_le_mul_of_nonneg_left hcoef hnij
      _ = C₂ * (∑ i ∈ I, n i) ^ 2 := by
        calc
          ∑ i ∈ I, ∑ j ∈ I, n i * n j * C₂ =
              C₂ * (∑ i ∈ I, ∑ j ∈ I, n i * n j) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            ring
          _ = C₂ * (∑ i ∈ I, n i) ^ 2 := by
            rw [← Finset.sum_mul_sum]
            ring
  have henergyN : ∑ z ∈ G, off z.1 z.2 / e z.1 z.2 ≤ C₂ * N ^ 2 := by
    have hsumle : (∑ i ∈ I, n i) ^ 2 ≤ N ^ 2 := by
      have hgap := mul_nonneg (sub_nonneg.mpr (by linarith : ∑ i ∈ I, n i ≤ N))
        (add_nonneg hN0 hsumN0)
      nlinarith
    exact le_trans henergy (mul_le_mul_of_nonneg_left hsumle hC₂)
  have hlargeSq : ∑ z ∈ large, w z.1 z.2 ^ 2 / e z.1 z.2 ≤ 2 * C₂ * N ^ 2 := by
    calc
      ∑ z ∈ large, w z.1 z.2 ^ 2 / e z.1 z.2 ≤
          ∑ z ∈ large, 2 * (off z.1 z.2 / e z.1 z.2) := by
        apply Finset.sum_le_sum
        intro z hz
        have hzG : z ∈ G := (Finset.mem_filter.mp hz).1
        have hsq := d4GroupMass_sq_le_offdiag I n grp z.1 z.2 M C₁ e hM hC₁
          (he z.1 (Finset.mem_sigma.mp hzG).1 z.2)
          hn (fun i hi hgi => hmass z.1 (Finset.mem_sigma.mp hzG).1 i hi z.2 hgi)
          (Finset.mem_filter.mp hz).2
        have hepos : 0 < e z.1 z.2 := lt_of_lt_of_le zero_lt_one
          (he z.1 (Finset.mem_sigma.mp hzG).1 z.2)
        calc
          w z.1 z.2 ^ 2 / e z.1 z.2 ≤ (2 * off z.1 z.2) / e z.1 z.2 :=
            div_le_div_of_nonneg_right hsq hepos.le
          _ = 2 * (off z.1 z.2 / e z.1 z.2) := by ring
      _ ≤ 2 * ∑ z ∈ G, off z.1 z.2 / e z.1 z.2 := by
        have hsub : (∑ z ∈ large, off z.1 z.2 / e z.1 z.2) ≤
            ∑ z ∈ G, off z.1 z.2 / e z.1 z.2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.filter_subset _ _
          · intro z hz _
            exact div_nonneg (hoff0 z hz)
              (lt_of_lt_of_le zero_lt_one (he z.1 (Finset.mem_sigma.mp hz).1 z.2)).le
        calc
          ∑ z ∈ large, 2 * (off z.1 z.2 / e z.1 z.2) =
              2 * ∑ z ∈ large, off z.1 z.2 / e z.1 z.2 := by rw [Finset.mul_sum]
          _ ≤ 2 * ∑ z ∈ G, off z.1 z.2 / e z.1 z.2 :=
            mul_le_mul_of_nonneg_left hsub (by norm_num)
      _ ≤ 2 * C₂ * N ^ 2 := by nlinarith [henergyN]
  have hlargeSum : ∑ z ∈ large, w z.1 z.2 ≤
      Real.sqrt (2 * C₂ * E) * N ^ ((3 : ℝ) / 2) := by
    by_cases hlargeEmpty : large = ∅
    · simp [hlargeEmpty]
      positivity
    · have hlargeNe : large.Nonempty := Finset.nonempty_iff_ne_empty.mpr hlargeEmpty
      have hsumElarge : 0 < ∑ z ∈ large, e z.1 z.2 := by
        apply Finset.sum_pos
        · intro z hz
          exact lt_of_lt_of_le zero_lt_one (he z.1 (Finset.mem_sigma.mp
            ((Finset.mem_filter.mp hz).1)).1 z.2)
        · exact hlargeNe
      have hsumElarge_le : ∑ z ∈ large, e z.1 z.2 ≤ N * E :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun z hz _ => le_trans (by norm_num)
            (he z.1 (Finset.mem_sigma.mp hz).1 z.2))) hmassE
      have hTitu := Finset.sq_sum_div_le_sum_sq_div large (fun z => w z.1 z.2)
        (fun z hz => lt_of_lt_of_le zero_lt_one (he z.1 (Finset.mem_sigma.mp
          ((Finset.mem_filter.mp hz).1)).1 z.2))
      have hsq : (∑ z ∈ large, w z.1 z.2) ^ 2 ≤
          (∑ z ∈ large, w z.1 z.2 ^ 2 / e z.1 z.2) * (∑ z ∈ large, e z.1 z.2) :=
        (div_le_iff₀ hsumElarge).mp hTitu
      have hsq' : (∑ z ∈ large, w z.1 z.2) ^ 2 ≤ 2 * C₂ * E * N ^ 3 := by
        calc
          _ ≤ (∑ z ∈ large, w z.1 z.2 ^ 2 / e z.1 z.2) *
                (∑ z ∈ large, e z.1 z.2) := hsq
          _ ≤ (2 * C₂ * N ^ 2) * (N * E) := mul_le_mul hlargeSq hsumElarge_le
              (Finset.sum_nonneg fun z hz => le_trans (by norm_num) (he z.1
                (Finset.mem_sigma.mp (Finset.mem_filter.mp hz).1).1 z.2))
              (by positivity)
          _ = 2 * C₂ * E * N ^ 3 := by ring
      have hrootSq :
          (Real.sqrt (2 * C₂ * E) * N ^ ((3 : ℝ) / 2)) ^ 2 = 2 * C₂ * E * N ^ 3 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hC₂) hE0)]
        have hpow : (N ^ ((3 : ℝ) / 2)) ^ 2 = N ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
          norm_num
        rw [hpow]
      have hL0 : 0 ≤ ∑ z ∈ large, w z.1 z.2 :=
        Finset.sum_nonneg fun z hz => hw0 z (Finset.mem_filter.mp hz).1
      have hR0 : 0 ≤ Real.sqrt (2 * C₂ * E) * N ^ ((3 : ℝ) / 2) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hN0 _)
      nlinarith [hsq', hrootSq]
  rw [htotal, hsplit]
  linarith [hsmall, hlargeSum]
def TripleValid {α ι β : Type*} [DecidableEq ι] (grp : α → ι → Option β) (t : α → ι → ℕ)
    (p : α) (i j k : ι) : Prop :=
  (grp p i).isSome ∧ grp p i = grp p j ∧ grp p i = grp p k ∧
    ∀ a ∈ ({i, j, k} : Finset ι),
      ((if i = a then 1 else 0) + (if j = a then 1 else 0) + (if k = a then 1 else 0) : ℕ) ≤ t p a
private theorem repeatedLow_of_not_tripleValid {α ι β : Type*} [DecidableEq ι]
    (I : Finset ι) (grp : α → ι → Option β) (t : α → ι → ℕ) (p : α)
    (i j k : ι) (γ : β) (hgi : grp p i = some γ) (hgj : grp p j = some γ)
    (hgk : grp p k = some γ) (ht : ∀ a ∈ I, 1 ≤ t p a)
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (hbad : ¬ TripleValid grp t p i j k) :
    (i = j ∧ t p i ≤ 2) ∨ (j = k ∧ t p j ≤ 2) ∨ (i = k ∧ t p i ≤ 2) := by
  classical
  have hnotCounts : ¬ ∀ a ∈ ({i, j, k} : Finset ι),
      ((if i = a then 1 else 0) + (if j = a then 1 else 0) +
        (if k = a then 1 else 0) : ℕ) ≤ t p a := by
    intro hc
    apply hbad
    exact ⟨by simp [hgi], by simp [hgi, hgj], by simp [hgi, hgk], hc⟩
  push_neg at hnotCounts
  obtain ⟨a, ha, hcount⟩ := hnotCounts
  have ha' : a = i ∨ a = j ∨ a = k := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using ha
  have haI : a ∈ I := by
    rcases ha' with hai | haj | hak
    · simpa [hai] using hi
    · simpa [haj] using hj
    · simpa [hak] using hk
  let c := ((if i = a then 1 else 0) + (if j = a then 1 else 0) +
    (if k = a then 1 else 0) : ℕ)
  have hcle : c ≤ 3 := by
    dsimp [c]
    by_cases hia : i = a <;> by_cases hja : j = a <;> by_cases hka : k = a <;>
      simp_all
  change t p a < c at hcount
  have hta : t p a < c := hcount
  have htpos := ht a haI
  have hta2 : t p a ≤ 2 := by omega
  have hcge : 2 ≤ c := by omega
  by_cases hia : i = a
  · subst a
    have hti : t p i ≤ 2 := by simpa using hta2
    by_cases hji : j = i
    · exact Or.inl ⟨hji.symm, hti⟩
    · by_cases hki : k = i
      · exact Or.inr (Or.inr ⟨hki.symm, hti⟩)
      · simp [c, hji, hki] at hcge
  · by_cases hja : j = a
    · subst a
      have htj : t p j ≤ 2 := by simpa using hta2
      by_cases hkj : k = j
      · exact Or.inr (Or.inl ⟨hkj.symm, htj⟩)
      · simp [c, hia, hkj] at hcge
    · by_cases hka : k = a <;> simp [c, hia, hja, hka] at hcge
private noncomputable def d3ValidGroupMass {α ι β : Type*} [DecidableEq ι]
    (I : Finset ι) (n : ι → ℝ) (grp : α → ι → Option β) (t : α → ι → ℕ)
    (p : α) (γ : β) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I,
    (if grp p i = some γ ∧ TripleValid grp t p i j k then n i * n j * n k else 0)
private theorem finset_sum_cube {ι : Type*} (I : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ I, f i) ^ 3 = ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, f i * f j * f k := by
  have htwo : (∑ i ∈ I, f i) ^ 2 = ∑ i ∈ I, ∑ j ∈ I, f i * f j := by
    rw [pow_two, Finset.sum_mul_sum]
  calc
    (∑ i ∈ I, f i) ^ 3 = (∑ i ∈ I, f i) ^ 2 * (∑ k ∈ I, f k) := by ring
    _ = (∑ i ∈ I, ∑ j ∈ I, f i * f j) * (∑ k ∈ I, f k) := by rw [htwo]
    _ = ∑ i ∈ I, ∑ k ∈ I, (∑ j ∈ I, f i * f j) * f k := by
      exact Finset.sum_mul_sum I I (fun i => ∑ j ∈ I, f i * f j) f
    _ = ∑ i ∈ I, ∑ k ∈ I, ∑ j ∈ I, (f i * f j) * f k := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_mul]
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, f i * f j * f k := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
private theorem d3GroupMass_cube_lower {α ι β : Type*} [DecidableEq ι]
    (I : Finset ι) (n : ι → ℝ) (grp : α → ι → Option β) (t : α → ι → ℕ)
    (p : α) (γ : β) (M C₁ : ℝ) (e : α → β → ℝ)
    (hM : 0 ≤ M) (hC₁ : 0 < C₁) (he : 1 ≤ e p γ)
    (hn : ∀ i ∈ I, 0 ≤ n i) (ht : ∀ i ∈ I, 1 ≤ t p i)
    (hmass : ∀ i ∈ I, grp p i = some γ → n i ≤ C₁ * M * t p i * e p γ)
    (hlarge : 12 * C₁ * M * e p γ < d4GroupMass I n grp p γ) :
    (d4GroupMass I n grp p γ) ^ 3 ≤
      2 * d3ValidGroupMass I n grp t p γ := by
  classical
  let w := d4GroupMass I n grp p γ
  let a := C₁ * M * e p γ
  let b := fun i => if grp p i = some γ then n i else 0
  let v := fun i j k =>
    if grp p i = some γ ∧ TripleValid grp t p i j k then n i * n j * n k else 0
  let r₁ := fun i j k =>
    if i = j ∧ grp p i = some γ ∧ grp p k = some γ ∧ t p i ≤ 2 then
      n i * n j * n k else 0
  let r₂ := fun i j k =>
    if j = k ∧ grp p i = some γ ∧ grp p j = some γ ∧ t p j ≤ 2 then
      n i * n j * n k else 0
  let r₃ := fun i j k =>
    if i = k ∧ grp p i = some γ ∧ grp p j = some γ ∧ t p i ≤ 2 then
      n i * n j * n k else 0
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hw : 0 ≤ w := by
    dsimp [w, d4GroupMass]
    exact Finset.sum_nonneg fun i hi => by
      split_ifs
      · exact hn i hi
      · exact le_rfl
  have hsmallCap : ∀ i ∈ I, grp p i = some γ → t p i ≤ 2 → n i ≤ 2 * a := by
    intro i hi hgi hti
    have hmass' := hmass i hi hgi
    have htR : (t p i : ℝ) ≤ 2 := by exact_mod_cast hti
    have hscaled : a * (t p i : ℝ) ≤ a * 2 := mul_le_mul_of_nonneg_left htR ha
    have hmass'' : n i ≤ a * (t p i : ℝ) := by
      dsimp [a]
      nlinarith [hmass']
    calc
      n i ≤ a * (t p i : ℝ) := hmass''
      _ ≤ a * 2 := hscaled
      _ = 2 * a := by ring
  have hpoint : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I,
      b i * b j * b k ≤ v i j k + r₁ i j k + r₂ i j k + r₃ i j k := by
    intro i hi j hj k hk
    have hni := hn i hi
    have hnj := hn j hj
    have hnk := hn k hk
    by_cases hgi : grp p i = some γ
    · by_cases hgj : grp p j = some γ
      · by_cases hgk : grp p k = some γ
        · by_cases hv : TripleValid grp t p i j k
          · have hr₁ : 0 ≤ r₁ i j k := by dsimp [r₁]; split_ifs <;> positivity
            have hr₂ : 0 ≤ r₂ i j k := by dsimp [r₂]; split_ifs <;> positivity
            have hr₃ : 0 ≤ r₃ i j k := by dsimp [r₃]; split_ifs <;> positivity
            simp [b, v, hgi, hgj, hgk, hv]
            nlinarith
          · obtain hlow | hlow | hlow := repeatedLow_of_not_tripleValid
              I grp t p i j k γ hgi hgj hgk ht hi hj hk hv
            · have hniBound := hsmallCap i hi hgi hlow.2
              have hprod0 : 0 ≤ n i * n k := mul_nonneg hni hnk
              have hprodBound : n i * n i * n k ≤ 2 * a * (n i * n k) := by
                have hmul := mul_nonneg (sub_nonneg.mpr hniBound) hprod0
                nlinarith
              have hr₂ : 0 ≤ r₂ i j k := by dsimp [r₂]; split_ifs <;> positivity
              have hr₃ : 0 ≤ r₃ i j k := by dsimp [r₃]; split_ifs <;> positivity
              have htLow : t p i ≤ 2 := hlow.2
              have hji : j = i := hlow.1.symm
              subst j
              simp [b, v, r₁, hgi, hgj, hgk, hv, htLow]
              nlinarith
            · have hnjBound := hsmallCap j hj hgj hlow.2
              have hprod0 : 0 ≤ n i * n j := mul_nonneg hni hnj
              have hprodBound : n i * n j * n j ≤ 2 * a * (n i * n j) := by
                have hmul := mul_nonneg (sub_nonneg.mpr hnjBound) hprod0
                nlinarith
              have hr₁ : 0 ≤ r₁ i j k := by dsimp [r₁]; split_ifs <;> positivity
              have hr₃ : 0 ≤ r₃ i j k := by dsimp [r₃]; split_ifs <;> positivity
              have htLow : t p j ≤ 2 := hlow.2
              have hkj : k = j := hlow.1.symm
              subst k
              simp [b, v, r₂, hgi, hgj, hgk, hv, htLow]
              nlinarith
            · have hniBound := hsmallCap i hi hgi hlow.2
              have hprod0 : 0 ≤ n i * n j := mul_nonneg hni hnj
              have hprodBound : n i * n i * n j ≤ 2 * a * (n i * n j) := by
                have hmul := mul_nonneg (sub_nonneg.mpr hniBound) hprod0
                nlinarith
              have hr₁ : 0 ≤ r₁ i j k := by dsimp [r₁]; split_ifs <;> positivity
              have hr₂ : 0 ≤ r₂ i j k := by dsimp [r₂]; split_ifs <;> positivity
              have htLow : t p i ≤ 2 := hlow.2
              have hki : k = i := hlow.1.symm
              subst k
              simp [b, v, r₃, hgi, hgj, hgk, hv, htLow]
              nlinarith
        · simp [b, v, hgi, hgj, hgk]
          positivity
      · simp [b, v, hgi, hgj]
        positivity
    · simp [b, v, hgi]
      positivity
  have hall : w ^ 3 = ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, b i * b j * b k := by
    have h2 : w ^ 2 = ∑ i ∈ I, ∑ j ∈ I, b i * b j := by
      dsimp [w, d4GroupMass, b]
      rw [pow_two, Finset.sum_mul_sum]
    calc
      w ^ 3 = w ^ 2 * w := by ring
      _ = (∑ i ∈ I, ∑ j ∈ I, b i * b j) * (∑ k ∈ I, b k) := by
        rw [h2]
        rfl
      _ = ∑ i ∈ I, ∑ k ∈ I, (∑ j ∈ I, b i * b j) * b k := by
        rw [Finset.sum_mul_sum]
      _ = ∑ i ∈ I, ∑ k ∈ I, ∑ j ∈ I, (b i * b j) * b k := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.sum_mul]
      _ = ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, b i * b j * b k := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm]
  let bad₁ : ℝ := ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, r₁ i j k
  let bad₂ : ℝ := ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, r₂ i j k
  let bad₃ : ℝ := ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, r₃ i j k
  have hConst : ∑ i ∈ I, ∑ j ∈ I, 2 * a * b i * b j = 2 * a * w ^ 2 := by
    calc
      ∑ i ∈ I, ∑ j ∈ I, 2 * a * b i * b j =
          2 * a * ∑ i ∈ I, ∑ j ∈ I, b i * b j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = 2 * a * (∑ i ∈ I, b i) ^ 2 := by
        rw [← Finset.sum_mul_sum]
        ring
      _ = 2 * a * w ^ 2 := by simp [w, d4GroupMass, b]
  have hsumAll : w ^ 3 ≤ d3ValidGroupMass I n grp t p γ + bad₁ + bad₂ + bad₃ := by
    rw [hall]
    calc
      ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, b i * b j * b k ≤
          ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, (v i j k + r₁ i j k + r₂ i j k + r₃ i j k) := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        apply Finset.sum_le_sum
        intro k hk
        exact hpoint i hi j hj k hk
      _ = d3ValidGroupMass I n grp t p γ + bad₁ + bad₂ + bad₃ := by
        simp [d3ValidGroupMass, bad₁, bad₂, bad₃, v, Finset.sum_add_distrib]
  have hR₁point : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I,
      r₁ i j k ≤ (if i = j then 2 * a * b j * b k else 0) := by
    intro i hi j hj k hk
    by_cases hcond : i = j ∧ grp p i = some γ ∧ grp p k = some γ ∧ t p i ≤ 2
    · rcases hcond with ⟨hij, hgi, hgk, hti⟩
      have hbound := hsmallCap i hi hgi hti
      have hgj : grp p j = some γ := by simpa [hij] using hgi
      have htj : t p j ≤ 2 := by simpa [hij] using hti
      have hprod0 : 0 ≤ n i * n k := mul_nonneg (hn i hi) (hn k hk)
      have hprodBound : n i * n i * n k ≤ 2 * a * (n i * n k) := by
        have hmul := mul_nonneg (sub_nonneg.mpr hbound) hprod0
        nlinarith
      simpa [r₁, b, hgi, hgj, hgk, hij, htj, mul_assoc, mul_left_comm, mul_comm] using hprodBound
    · by_cases hij : i = j
      · have hnot : ¬ (grp p j = some γ ∧ grp p k = some γ ∧ t p j ≤ 2) := by
          simpa [hij] using hcond
        have hbj : 0 ≤ b j := by
          dsimp [b]
          split_ifs with h
          · exact hn j hj
          · exact le_rfl
        have hbk : 0 ≤ b k := by
          dsimp [b]
          split_ifs with h
          · exact hn k hk
          · exact le_rfl
        have hnonneg : 0 ≤ 2 * a * b j * b k :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hbj) hbk
        have hzero : r₁ i j k = 0 := by
          dsimp [r₁]
          simp [hij, hnot]
        rw [hzero]
        simpa [hij] using hnonneg
      · simp [r₁, b, hcond, hij]
  have hR₁ : bad₁ ≤ 2 * a * w ^ 2 := by
    calc
      bad₁ ≤ ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I,
          (if i = j then 2 * a * b j * b k else 0) := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        apply Finset.sum_le_sum
        intro k hk
        exact hR₁point i hi j hj k hk
      _ = ∑ j ∈ I, ∑ k ∈ I, 2 * a * b j * b k := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k hk
        simp [hj]
      _ = 2 * a * w ^ 2 := hConst
  have hR₂point : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I,
      r₂ i j k ≤ (if j = k then 2 * a * b i * b k else 0) := by
    intro i hi j hj k hk
    by_cases hcond : j = k ∧ grp p i = some γ ∧ grp p j = some γ ∧ t p j ≤ 2
    · rcases hcond with ⟨hjk, hgi, hgj, htj⟩
      have hgk : grp p k = some γ := by simpa [hjk] using hgj
      have htk : t p k ≤ 2 := by simpa [hjk] using htj
      have hbound := hsmallCap k hk hgk htk
      have hprod0 : 0 ≤ n i * n k := mul_nonneg (hn i hi) (hn k hk)
      have hprodBound : n i * n k * n k ≤ 2 * a * (n i * n k) := by
        have hmul := mul_nonneg (sub_nonneg.mpr hbound) hprod0
        nlinarith
      simpa [r₂, b, hgi, hgj, hgk, hjk, htk, mul_assoc, mul_left_comm, mul_comm] using hprodBound
    · by_cases hjk : j = k
      · have hnot : ¬ (grp p i = some γ ∧ grp p j = some γ ∧ t p j ≤ 2) := by
          simpa [hjk] using hcond
        have hbi : 0 ≤ b i := by
          dsimp [b]
          split_ifs with h
          · exact hn i hi
          · exact le_rfl
        have hbk : 0 ≤ b k := by
          dsimp [b]
          split_ifs with h
          · exact hn k hk
          · exact le_rfl
        have hnonneg : 0 ≤ 2 * a * b i * b k :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hbi) hbk
        have hnotCond : ¬ (grp p i = some γ ∧ grp p k = some γ ∧ t p k ≤ 2) := by
          intro h
          apply hcond
          refine ⟨hjk, h.1, ?_, ?_⟩
          · simpa [hjk] using h.2.1
          · simpa [hjk] using h.2.2
        have hzero : r₂ i j k = 0 := by
          dsimp [r₂]
          simp [hjk, hnotCond]
        rw [hzero]
        simpa [hjk] using hnonneg
      · simp [r₂, b, hcond, hjk]
  have hR₂ : bad₂ ≤ 2 * a * w ^ 2 := by
    calc
      bad₂ ≤ ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I,
          (if j = k then 2 * a * b i * b k else 0) := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        apply Finset.sum_le_sum
        intro k hk
        exact hR₂point i hi j hj k hk
      _ = ∑ i ∈ I, ∑ j ∈ I, 2 * a * b i * b j := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        simp [hj]
      _ = 2 * a * w ^ 2 := hConst
  have hR₃point : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I,
      r₃ i j k ≤ (if i = k then 2 * a * b i * b j else 0) := by
    intro i hi j hj k hk
    by_cases hcond : i = k ∧ grp p i = some γ ∧ grp p j = some γ ∧ t p i ≤ 2
    · rcases hcond with ⟨hik, hgi, hgj, hti⟩
      have hgk : grp p k = some γ := by simpa [hik] using hgi
      have hbound := hsmallCap i hi hgi hti
      have hprod0 : 0 ≤ n i * n j := mul_nonneg (hn i hi) (hn j hj)
      have hprodBound : n i * n i * n j ≤ 2 * a * (n i * n j) := by
        have hmul := mul_nonneg (sub_nonneg.mpr hbound) hprod0
        nlinarith
      have htk : t p k ≤ 2 := by simpa [hik] using hti
      simpa [r₃, b, hgi, hgj, hgk, hik, hti, htk, mul_assoc, mul_left_comm, mul_comm]
        using hprodBound
    · by_cases hik : i = k
      · have hnot : ¬ (grp p i = some γ ∧ grp p j = some γ ∧ t p i ≤ 2) := by
          simpa [hik] using hcond
        have hbi : 0 ≤ b i := by
          dsimp [b]
          split_ifs with h
          · exact hn i hi
          · exact le_rfl
        have hbj : 0 ≤ b j := by
          dsimp [b]
          split_ifs with h
          · exact hn j hj
          · exact le_rfl
        have hnonneg : 0 ≤ 2 * a * b i * b j :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hbi) hbj
        have hnotCond : ¬ (grp p k = some γ ∧ grp p j = some γ ∧ t p k ≤ 2) := by
          intro h
          apply hcond
          refine ⟨hik, ?_, h.2.1, ?_⟩
          · simpa [hik] using h.1
          · simpa [hik] using h.2.2
        have hzero : r₃ i j k = 0 := by
          dsimp [r₃]
          simp [hik, hnotCond]
        rw [hzero]
        simpa [hik] using hnonneg
      · simp [r₃, b, hcond, hik]
  have hR₃ : bad₃ ≤ 2 * a * w ^ 2 := by
    calc
      bad₃ ≤ ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I,
          (if i = k then 2 * a * b i * b j else 0) := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        apply Finset.sum_le_sum
        intro k hk
        exact hR₃point i hi j hj k hk
      _ = ∑ i ∈ I, ∑ j ∈ I, 2 * a * b i * b j := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        simp [hi]
      _ = 2 * a * w ^ 2 := hConst
  have hmain : w ^ 3 ≤ d3ValidGroupMass I n grp t p γ + 6 * a * w ^ 2 := by
    calc
      w ^ 3 ≤ d3ValidGroupMass I n grp t p γ + bad₁ + bad₂ + bad₃ := hsumAll
      _ ≤ d3ValidGroupMass I n grp t p γ + 6 * a * w ^ 2 := by nlinarith [hR₁, hR₂, hR₃]
  have hlarge' : 12 * a < w := by dsimp [a, w]; linarith
  have hwpos : 0 < w := by nlinarith [ha, hlarge']
  have hAbsorb : 6 * a * w ^ 2 ≤ w ^ 3 / 2 := by
    have hgap : 0 ≤ (w - 12 * a) * w ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg w)
    nlinarith
  have : w ^ 3 ≤ d3ValidGroupMass I n grp t p γ + w ^ 3 / 2 := by
    calc
      w ^ 3 ≤ d3ValidGroupMass I n grp t p γ + 6 * a * w ^ 2 := hmain
      _ ≤ d3ValidGroupMass I n grp t p γ + w ^ 3 / 2 := by nlinarith [hAbsorb]
  nlinarith
theorem terminal_d3_core {α ι β : Type*} [DecidableEq ι] (Pc : Finset α) (I : Finset ι)
    (n : ι → ℝ) (grp : α → ι → Option β) (e : α → β → ℝ) (t : α → ι → ℕ) (N M E C₁ C₂ : ℝ)
    (hM : 0 ≤ M) (hE0 : 0 ≤ E)
    (hPc : (Pc.card : ℝ) ≤ N) (hn : ∀ i ∈ I, 0 ≤ n i) (hsum : ∑ i ∈ I, n i ≤ N)
    (he : ∀ p ∈ Pc, ∀ γ, 1 ≤ e p γ)
    (Γ : α → Finset β) (hΓ : ∀ p ∈ Pc, ∀ i ∈ I, ∀ γ, grp p i = some γ → γ ∈ Γ p)
    (hE : ∀ p ∈ Pc, ∑ γ ∈ Γ p, e p γ ≤ E)
    (ht : ∀ p ∈ Pc, ∀ i ∈ I, 1 ≤ t p i)
    (hC₁ : 0 < C₁)
    (hmass : ∀ p ∈ Pc, ∀ i ∈ I, ∀ γ, grp p i = some γ → n i ≤ C₁ * M * t p i * e p γ)
    (hC₂ : 0 ≤ C₂)
    (htriple : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I,
      ∑ p ∈ Pc, ∑ γ ∈ Γ p,
        (if grp p i = some γ ∧ TripleValid grp t p i j k then (e p γ)⁻¹ ^ 2 else 0) ≤ C₂) :
    groupedWeight Pc I n grp ≤
      12 * C₁ * M * N * E + (2 * C₂) ^ ((1 : ℝ) / 3) * N ^ ((5 : ℝ) / 3) * E ^ ((2 : ℝ) / 3) := by
  classical
  let G := Pc.sigma Γ
  let w := d4GroupMass I n grp
  let threshold := 12 * C₁ * M
  let small := G.filter (fun z => w z.1 z.2 ≤ threshold * e z.1 z.2)
  let large := G.filter (fun z => threshold * e z.1 z.2 < w z.1 z.2)
  have hN0 : 0 ≤ N := by
    have hc : 0 ≤ (Pc.card : ℝ) := Nat.cast_nonneg _
    linarith
  have hfactor0 : 0 ≤ threshold := by dsimp [threshold]; positivity
  have hsumN0 : 0 ≤ ∑ i ∈ I, n i := Finset.sum_nonneg fun i hi => hn i hi
  have htotal : groupedWeight Pc I n grp = ∑ z ∈ G, w z.1 z.2 := by
    simpa [G, w] using groupedWeight_eq_sigma Pc I n grp Γ hΓ
  have hmassE : ∑ z ∈ G, e z.1 z.2 ≤ N * E := by
    rw [Finset.sum_sigma]
    calc
      ∑ p ∈ Pc, ∑ γ ∈ Γ p, e p γ ≤ ∑ p ∈ Pc, E :=
        Finset.sum_le_sum fun p hp => hE p hp
      _ = (Pc.card : ℝ) * E := by simp
      _ ≤ N * E := mul_le_mul_of_nonneg_right hPc hE0
  have hw0 : ∀ z ∈ G, 0 ≤ w z.1 z.2 := by
    intro z hz
    dsimp [w, d4GroupMass]
    exact Finset.sum_nonneg fun i hi => by
      split_ifs
      · exact hn i hi
      · exact le_rfl
  have hsplit : ∑ z ∈ G, w z.1 z.2 =
      (∑ z ∈ small, w z.1 z.2) + (∑ z ∈ large, w z.1 z.2) := by
    rw [← Finset.sum_filter_add_sum_filter_not G
      (fun z => w z.1 z.2 ≤ threshold * e z.1 z.2) (fun z => w z.1 z.2)]
    simp [small, large, threshold, not_le]
  have hsmall : ∑ z ∈ small, w z.1 z.2 ≤ 12 * C₁ * M * N * E := by
    calc
      ∑ z ∈ small, w z.1 z.2 ≤ ∑ z ∈ small, threshold * e z.1 z.2 :=
        Finset.sum_le_sum fun z hz => (Finset.mem_filter.mp hz).2
      _ ≤ ∑ z ∈ G, threshold * e z.1 z.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by
          intro z hz _
          exact mul_nonneg hfactor0
            (le_trans (by norm_num) (he z.1 (Finset.mem_sigma.mp hz).1 z.2)))
      _ = threshold * ∑ z ∈ G, e z.1 z.2 := by rw [Finset.mul_sum]
      _ ≤ threshold * (N * E) := mul_le_mul_of_nonneg_left hmassE hfactor0
      _ = 12 * C₁ * M * N * E := by dsimp [threshold]; ring
  have htripleG : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I,
      ∑ z ∈ G,
        (if grp z.1 i = some z.2 ∧ TripleValid grp t z.1 i j k
          then (e z.1 z.2)⁻¹ ^ 2 else 0) ≤ C₂ := by
    intro i hi j hj k hk
    simpa [G, Finset.sum_sigma] using htriple i hi j hj k hk
  have hCubeScale :
      ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, n i * n j * n k * C₂ =
        C₂ * (∑ i ∈ I, n i) ^ 3 := by
    calc
      ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, n i * n j * n k * C₂ =
          C₂ * ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, n i * n j * n k := by
        simp_rw [← Finset.sum_mul]
        ring
      _ = C₂ * (∑ i ∈ I, n i) ^ 3 := by
        rw [finset_sum_cube]
  have henergy :
      ∑ z ∈ G, d3ValidGroupMass I n grp t z.1 z.2 / (e z.1 z.2) ^ 2 ≤
        C₂ * (∑ i ∈ I, n i) ^ 3 := by
    calc
      ∑ z ∈ G, d3ValidGroupMass I n grp t z.1 z.2 / (e z.1 z.2) ^ 2 =
          ∑ z ∈ G, ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I,
            n i * n j * n k *
              (if grp z.1 i = some z.2 ∧ TripleValid grp t z.1 i j k
                then (e z.1 z.2)⁻¹ ^ 2 else 0) := by
        apply Finset.sum_congr rfl
        intro z hz
        dsimp [d3ValidGroupMass]
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k hk
        by_cases hc : grp z.1 i = some z.2 ∧ TripleValid grp t z.1 i j k
        · simp [hc, div_eq_mul_inv, inv_pow, pow_two, mul_assoc, mul_left_comm, mul_comm]
        · simp [hc]
      _ = ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I,
            n i * n j * n k * ∑ z ∈ G,
              (if grp z.1 i = some z.2 ∧ TripleValid grp t z.1 i j k
                then (e z.1 z.2)⁻¹ ^ 2 else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k hk
        rw [← Finset.mul_sum]
      _ ≤ ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, n i * n j * n k * C₂ := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        apply Finset.sum_le_sum
        intro k hk
        have hc := htripleG i hi j hj k hk
        have hnprod : 0 ≤ n i * n j * n k :=
          mul_nonneg (mul_nonneg (hn i hi) (hn j hj)) (hn k hk)
        exact mul_le_mul_of_nonneg_left hc hnprod
      _ = C₂ * (∑ i ∈ I, n i) ^ 3 := hCubeScale
  have henergyN :
      ∑ z ∈ G, d3ValidGroupMass I n grp t z.1 z.2 / (e z.1 z.2) ^ 2 ≤ C₂ * N ^ 3 := by
    have hsumCube : (∑ i ∈ I, n i) ^ 3 ≤ N ^ 3 := pow_le_pow_left₀ hsumN0 hsum 3
    exact le_trans henergy (mul_le_mul_of_nonneg_left hsumCube hC₂)
  have hV0 : ∀ z ∈ G, 0 ≤ d3ValidGroupMass I n grp t z.1 z.2 := by
    intro z hz
    dsimp [d3ValidGroupMass]
    exact Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      Finset.sum_nonneg fun k hk => by
        split_ifs with hc
        · exact mul_nonneg (mul_nonneg (hn i hi) (hn j hj)) (hn k hk)
        · exact le_rfl
  have hlargeEnergy :
      ∑ z ∈ large, w z.1 z.2 ^ 3 / (e z.1 z.2) ^ 2 ≤ 2 * C₂ * N ^ 3 := by
    calc
      ∑ z ∈ large, w z.1 z.2 ^ 3 / (e z.1 z.2) ^ 2 ≤
          ∑ z ∈ large, 2 * (d3ValidGroupMass I n grp t z.1 z.2 / (e z.1 z.2) ^ 2) := by
        apply Finset.sum_le_sum
        intro z hz
        have hzG : z ∈ G := (Finset.mem_filter.mp hz).1
        have hp : z.1 ∈ Pc := (Finset.mem_sigma.mp hzG).1
        have hez : 1 ≤ e z.1 z.2 := he z.1 hp z.2
        have hcub := d3GroupMass_cube_lower I n grp t z.1 z.2 M C₁ e hM hC₁ hez
          hn (ht z.1 hp) (fun i hi hgi => hmass z.1 hp i hi z.2 hgi)
          (Finset.mem_filter.mp hz).2
        calc
          w z.1 z.2 ^ 3 / (e z.1 z.2) ^ 2 ≤
              (2 * d3ValidGroupMass I n grp t z.1 z.2) / (e z.1 z.2) ^ 2 :=
            div_le_div_of_nonneg_right hcub (sq_nonneg (e z.1 z.2))
          _ = 2 * (d3ValidGroupMass I n grp t z.1 z.2 / (e z.1 z.2) ^ 2) := by ring
      _ ≤ 2 * ∑ z ∈ G, d3ValidGroupMass I n grp t z.1 z.2 / (e z.1 z.2) ^ 2 := by
        have hsub :
            (∑ z ∈ large, d3ValidGroupMass I n grp t z.1 z.2 / (e z.1 z.2) ^ 2) ≤
              ∑ z ∈ G, d3ValidGroupMass I n grp t z.1 z.2 / (e z.1 z.2) ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.filter_subset _ _
          · intro z hz _
            exact div_nonneg (hV0 z hz) (sq_nonneg (e z.1 z.2))
        calc
          ∑ z ∈ large, 2 * (d3ValidGroupMass I n grp t z.1 z.2 / (e z.1 z.2) ^ 2) =
              2 * ∑ z ∈ large, d3ValidGroupMass I n grp t z.1 z.2 / (e z.1 z.2) ^ 2 := by
            rw [Finset.mul_sum]
          _ ≤ 2 * ∑ z ∈ G, d3ValidGroupMass I n grp t z.1 z.2 / (e z.1 z.2) ^ 2 :=
            mul_le_mul_of_nonneg_left hsub (by norm_num)
      _ ≤ 2 * C₂ * N ^ 3 := by nlinarith [henergyN]
  have hsumElarge : ∑ z ∈ large, e z.1 z.2 ≤ N * E :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun z hz _ => le_trans (by norm_num) (he z.1 (Finset.mem_sigma.mp hz).1 z.2))) hmassE
  let ew : (Σ p : α, β) → ℝ := fun z => if z ∈ G then e z.1 z.2 else 0
  let fw : (Σ p : α, β) → ℝ := fun z =>
    if z ∈ G then w z.1 z.2 / e z.1 z.2 else 0
  have hew0 : ∀ z, 0 ≤ ew z := by
    intro z
    dsimp [ew]
    split_ifs with hz
    · exact le_trans (by norm_num) (he z.1 (Finset.mem_sigma.mp hz).1 z.2)
    · exact le_rfl
  have hfw0 : ∀ z, 0 ≤ fw z := by
    intro z
    dsimp [fw]
    split_ifs with hz
    · have hwz : 0 ≤ w z.1 z.2 := by
        dsimp [w, d4GroupMass]
        exact Finset.sum_nonneg fun i hi => by
          split_ifs
          · exact hn i hi
          · exact le_rfl
      have hepos : 0 < e z.1 z.2 := lt_of_lt_of_le zero_lt_one
        (he z.1 (Finset.mem_sigma.mp hz).1 z.2)
      exact div_nonneg hwz hepos.le
    · exact le_rfl
  have hleft : ∑ z ∈ large, ew z * fw z = ∑ z ∈ large, w z.1 z.2 := by
    apply Finset.sum_congr rfl
    intro z hz
    have hzG : z ∈ G := (Finset.mem_filter.mp hz).1
    have hepos : 0 < e z.1 z.2 := lt_of_lt_of_le zero_lt_one
      (he z.1 (Finset.mem_sigma.mp hzG).1 z.2)
    simp [ew, fw, hzG]
    field_simp [ne_of_gt hepos]
  have hright :
      ∑ z ∈ large, ew z * (fw z) ^ 3 =
        ∑ z ∈ large, w z.1 z.2 ^ 3 / (e z.1 z.2) ^ 2 := by
    apply Finset.sum_congr rfl
    intro z hz
    have hzG : z ∈ G := (Finset.mem_filter.mp hz).1
    have hepos : 0 < e z.1 z.2 := lt_of_lt_of_le zero_lt_one
      (he z.1 (Finset.mem_sigma.mp hzG).1 z.2)
    simp [ew, fw, hzG]
    field_simp [ne_of_gt hepos]
  have hholder : ∑ z ∈ large, w z.1 z.2 ≤
      (∑ z ∈ large, ew z) ^ ((2 : ℝ) / 3) *
        (∑ z ∈ large, w z.1 z.2 ^ 3 / (e z.1 z.2) ^ 2) ^ ((1 : ℝ) / 3) := by
    have hh := Real.inner_le_weight_mul_Lp_of_nonneg large (p := 3) (by norm_num)
      ew fw hew0 hfw0
    have hh' : ∑ z ∈ large, ew z * fw z ≤
        (∑ z ∈ large, ew z) ^ ((2 : ℝ) / 3) *
          (∑ z ∈ large, ew z * fw z ^ 3) ^ ((1 : ℝ) / 3) := by
      have hh' := hh
      norm_num at hh'
      simpa using hh'
    rw [← hleft]
    simpa [hright] using hh'
  have hsumEW : ∑ z ∈ large, ew z ≤ N * E := by
    calc
      ∑ z ∈ large, ew z = ∑ z ∈ large, e z.1 z.2 := by
        apply Finset.sum_congr rfl
        intro z hz
        simp [ew, (Finset.mem_filter.mp hz).1]
      _ ≤ N * E := hsumElarge
  have hlargeHolder : ∑ z ∈ large, w z.1 z.2 ≤
      (N * E) ^ ((2 : ℝ) / 3) * (2 * C₂ * N ^ 3) ^ ((1 : ℝ) / 3) := by
    calc
      ∑ z ∈ large, w z.1 z.2 ≤
          (∑ z ∈ large, ew z) ^ ((2 : ℝ) / 3) *
            (∑ z ∈ large, w z.1 z.2 ^ 3 / (e z.1 z.2) ^ 2) ^ ((1 : ℝ) / 3) := hholder
      _ ≤ (N * E) ^ ((2 : ℝ) / 3) * (2 * C₂ * N ^ 3) ^ ((1 : ℝ) / 3) := by
        have hlargeEnergy0 : 0 ≤ ∑ z ∈ large, w z.1 z.2 ^ 3 / (e z.1 z.2) ^ 2 :=
          Finset.sum_nonneg fun z hz => div_nonneg
            (mul_nonneg (sq_nonneg (w z.1 z.2)) (hw0 z (Finset.mem_filter.mp hz).1))
            (sq_nonneg (e z.1 z.2))
        apply mul_le_mul
        · exact Real.rpow_le_rpow (Finset.sum_nonneg fun z hz => hew0 z) hsumEW (by norm_num)
        · exact Real.rpow_le_rpow hlargeEnergy0 hlargeEnergy (by norm_num)
        · exact Real.rpow_nonneg hlargeEnergy0 _
        · exact Real.rpow_nonneg (mul_nonneg hN0 hE0) _
  have hpower :
      (N * E) ^ ((2 : ℝ) / 3) * (2 * C₂ * N ^ 3) ^ ((1 : ℝ) / 3) =
        (2 * C₂) ^ ((1 : ℝ) / 3) * N ^ ((5 : ℝ) / 3) * E ^ ((2 : ℝ) / 3) := by
    by_cases hNz : N = 0
    · simp [hNz, Real.zero_rpow]
    · have hNpos : 0 < N := lt_of_le_of_ne hN0 (Ne.symm hNz)
      have hNcube : (N ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = N := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
        norm_num
      have hNpow : N ^ ((2 : ℝ) / 3) * N = N ^ ((5 : ℝ) / 3) := by
        calc
          N ^ ((2 : ℝ) / 3) * N = N ^ ((2 : ℝ) / 3) * N ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = N ^ ((2 : ℝ) / 3 + 1) := by rw [← Real.rpow_add hNpos]
          _ = N ^ ((5 : ℝ) / 3) := by congr 1 <;> norm_num
      calc
        (N * E) ^ ((2 : ℝ) / 3) * (2 * C₂ * N ^ 3) ^ ((1 : ℝ) / 3) =
            (N ^ ((2 : ℝ) / 3) * E ^ ((2 : ℝ) / 3)) *
              ((2 * C₂) ^ ((1 : ℝ) / 3) * N) := by
          rw [Real.mul_rpow hN0 hE0]
          rw [show 2 * C₂ * N ^ 3 = (2 * C₂) * (N ^ (3 : ℕ)) by ring]
          rw [Real.mul_rpow (mul_nonneg (by norm_num) hC₂) (by positivity), hNcube]
        _ = (2 * C₂) ^ ((1 : ℝ) / 3) * N ^ ((5 : ℝ) / 3) * E ^ ((2 : ℝ) / 3) := by
          calc
            (N ^ ((2 : ℝ) / 3) * E ^ ((2 : ℝ) / 3)) *
                ((2 * C₂) ^ ((1 : ℝ) / 3) * N) =
                (2 * C₂) ^ ((1 : ℝ) / 3) *
                  (N ^ ((2 : ℝ) / 3) * N) * E ^ ((2 : ℝ) / 3) := by ring
            _ = _ := by
              rw [hNpow]
  have hlargeSum : ∑ z ∈ large, w z.1 z.2 ≤
      (2 * C₂) ^ ((1 : ℝ) / 3) * N ^ ((5 : ℝ) / 3) * E ^ ((2 : ℝ) / 3) := by
    rw [← hpower]
    exact hlargeHolder
  rw [htotal, hsplit]
  linarith [hsmall, hlargeSum]
variable {d : ℕ}
theorem terminal_perspective :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y Y' : AffineVariety d) (Pl Pl' : AffineSubspace ℂ (Point d)),
      IsCurve Y → IsCurve Y' → ¬ IsLine Y → ¬ IsLine Y' → Y ≠ Y' →
      Module.finrank ℂ Pl.direction = 2 → Module.finrank ℂ Pl'.direction = 2 →
      Y.points ⊆ Pl → Y'.points ⊆ Pl' →
        CardLe {p : Point d | p ∉ Pl ∧ p ∉ Pl' ∧ radialImage p Y = radialImage p Y'}
          (C * (Y.degree : ℝ)) := by
  refine ⟨1, by norm_num, ?_⟩
  intro Y Y' Pl Pl' hY hY' hline hline' hYY' hPl hPl' hYP hYP'
  simpa only [CardLe, perspectiveCenters, one_mul] using
    perspective_centers_degree_bound Y Y' Pl Pl' hY hY' hline hline'
      hYY' hPl hPl' hYP hYP'
theorem terminal_highmult :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : AffineVariety d, IsCurve Y → ¬ IsLine Y →
      CardLe {p : Point d | Y.degree / 2 < Y.multiplicity p} C := by
  exact Bridges.curve_highmult_bound d
theorem GeoD3.radialMapDegree_eq (p : Point 3) (Y : AffineVariety 3) (hY : IsCurve Y)
    (himage : (radialImage p Y).dimension = 1) : radialMapDegree p Y = TrackA.radialMapDegree p Y := by
  have hA := TrackA.dep_radial_degree_exists Y hY.1 1 (by norm_num) hY.2 p himage
  have hex : ∃ r, GenericallyFiniteRadialDegree p Y r := ⟨_, hA⟩
  have hD : GenericallyFiniteRadialDegree p Y (radialMapDegree p Y) := by
    unfold radialMapDegree
    rw [dif_pos hex]
    exact Nat.find_spec hex
  exact GeoD3.radial_degree_unique p Y hY _ _ hD hA
theorem GeoD3.curve_valid_of_group_valid
    (Cf : Pt 3 → ProjectiveFamily.Family 3) (p : Pt 3)
    (hC : IsDirectionalFamily (Cf p)) (Y₁ Y₂ Y₃ : AffineVariety 3)
    (hY₁ : IsCurve Y₁) (hY₂ : IsCurve Y₂) (hY₃ : IsCurve Y₃)
    (hnl₁ : ¬ IsLine Y₁) (hnl₂ : ¬ IsLine Y₂) (hnl₃ : ¬ IsLine Y₃)
    (hv : TripleValid (GeoD3.group Cf) GeoD3.mapDegree p Y₁ Y₂ Y₃) :
    CurveTripleValid (toC p) Y₁ Y₂ Y₃ := by
  obtain ⟨γ, hg₁⟩ : ∃ γ, GeoD3.group Cf p Y₁ = some γ := by
    cases h : GeoD3.group Cf p Y₁ with
    | none => have hn := hv.1; simp [h] at hn
    | some γ => exact ⟨γ, rfl⟩
  have hg₂ : GeoD3.group Cf p Y₂ = some γ := hv.2.1.symm.trans hg₁
  have hg₃ : GeoD3.group Cf p Y₃ = some γ := hv.2.2.1.symm.trans hg₁
  have h₁ := (GeoD3.group_eq_some Cf p Y₁ γ).mp hg₁
  have h₂ := (GeoD3.group_eq_some Cf p Y₂ γ).mp hg₂
  have h₃ := (GeoD3.group_eq_some Cf p Y₃ γ).mp hg₃
  have himage := (GeoRadial.radial_member p Y₁ hY₁ hnl₁ (Cf p) hC h₁.1).2
  have hprops : ∀ Y ∈ ({Y₁, Y₂, Y₃} : Finset (AffineVariety 3)),
      IsCurve Y ∧ ¬ IsLine Y ∧ GeoD3.group Cf p Y = some γ := by
    intro Y hY
    have hmem : Y = Y₁ ∨ Y = Y₂ ∨ Y = Y₃ := by simpa using hY
    rcases hmem with rfl | rfl | rfl
    · exact ⟨hY₁, hnl₁, hg₁⟩
    · exact ⟨hY₂, hnl₂, hg₂⟩
    · exact ⟨hY₃, hnl₃, hg₃⟩
  refine ⟨h₁.2.2.2.trans h₂.2.2.2.symm, h₁.2.2.2.trans h₃.2.2.2.symm,
    himage, h₁.2.1, ?_, ?_⟩
  · intro Y hY
    exact ((GeoD3.group_eq_some Cf p Y γ).mp (hprops Y hY).2.2).2.2.1
  · intro Y hY
    have h := hv.2.2.2 Y hY
    rw [GeoD3.group_mapDegree_eq Cf p Y (hprops Y hY).1 (hprops Y hY).2.1 hC γ
      (hprops Y hY).2.2] at h
    rw [GeoD3.radialMapDegree_eq (toC p) Y (hprops Y hY).1
      (GeoRadial.radial_member p Y (hprops Y hY).1 (hprops Y hY).2.1 (Cf p) hC
        ((GeoD3.group_eq_some Cf p Y γ).mp (hprops Y hY).2.2).1).2]
    exact h
theorem terminal_triple :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y₁ Y₂ Y₃ : AffineVariety 3),
      IsCurve Y₁ → IsCurve Y₂ → IsCurve Y₃ → ¬ IsLine Y₁ → ¬ IsLine Y₂ → ¬ IsLine Y₃ →
      ∀ Pc : Finset (Point 3), (∀ p ∈ Pc, CurveTripleValid p Y₁ Y₂ Y₃) →
        ∑ p ∈ Pc, (((radialImage p Y₁).degree : ℝ))⁻¹ ^ 2 ≤ C := by
  exact TripleGeneric.terminal_triple_of_fiber_multiplicity
    TriplePencil.smooth_radial_fiber_multiplicity_bound
def terminalPairsSel (P : Finset (Pt d)) (Cf : Pt d → ProjectiveFamily.Family d)
    (𝒴 : Finset (AffineVariety d)) (S : AffineVariety d → Finset (Pt d))
    (sel : AffineVariety d → Prop) : Finset (Pt d × Pt d) :=
  (P ×ˢ P).filter (fun pq => pq.1 ≠ pq.2 ∧
    ∃ Y ∈ 𝒴, sel Y ∧ pq.2 ∈ S Y ∧ ProjectsInto (Cf pq.1) pq.1 Y)
theorem geo_terminal_d4 (d : ℕ) (hd : 4 ≤ d) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∀ ε > 0, ∃ η > 0, ∃ N₀ : ℕ, ∀ P : Finset (Pt d), N₀ ≤ P.card →
      cfgM P ≤ η * cfgA P → RealFlatCap P c₀ →
      ∀ Cf : Pt d → ProjectiveFamily.Family d,
        (∀ p ∈ P, IsDirectionalFamily (Cf p) ∧
          (ProjectiveFamily.degree (Cf p) : ℝ) ≤ η * cfgN P / cfgA P) →
      ∀ (𝒴 : Finset (AffineVariety d)) (S : AffineVariety d → Finset (Pt d)),
        Assignment P 𝒴 S → (∀ Y ∈ 𝒴, IsCurve Y) →
        ((terminalPairsSel P Cf 𝒴 S (fun Y => ¬ IsLine Y)).card : ℝ) ≤ ε * cfgN P ^ 2 := by
  obtain ⟨C₁, hC₁, hsample⟩ := poly_separators_curve d
  obtain ⟨C₂, hC₂, hperspective⟩ := terminal_perspective (d := d)
  intro ε hε
  obtain ⟨η, hη, ha, hb⟩ := GeoD4.small_constants C₁ C₂ ε hC₁ hC₂ hε
  obtain ⟨N₀, hN₀⟩ := GeoD4.tail_threshold d hd c₀ ε hc₀ hε
  refine ⟨η, hη, max N₀ 1, ?_⟩
  intro P hP hM hcap Cf hCf 𝒴 S hS hcurves
  have hP1 : 1 ≤ P.card := (le_max_right _ _).trans hP
  obtain ⟨hN1, hA1, hM0⟩ := GeoD4.scales P hP1
  let I := GeoD4.planarCurves 𝒴
  let n : AffineVariety d → ℝ := fun Y => (S Y).card
  let grp := GeoD4.exteriorGroup Cf
  let e : Pt d → ProjectiveVariety d → ℝ := fun _ γ => GeoD4.groupDegree γ
  let E := η * cfgN P / cfgA P
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  have hI : I ⊆ 𝒴 := Finset.filter_subset _ _
  have hprops : ∀ Y ∈ I, Y ∈ 𝒴 ∧ ¬ IsLine Y ∧
      Module.finrank ℂ (complexSpan Y).direction = 2 := by
    intro Y hY
    exact Finset.mem_filter.mp hY
  have hsum : ∑ Y ∈ I, n Y ≤ cfgN P :=
    GeoCounting.assignment_sum_le P 𝒴 S hS I hI
  have hn : ∀ Y ∈ I, 0 ≤ n Y := fun Y _ => Nat.cast_nonneg _
  have he : ∀ p ∈ P, ∀ γ, 1 ≤ e p γ := fun _ _ _ => le_max_left _ _
  have hΓ : ∀ p ∈ P, ∀ Y ∈ I, ∀ γ, grp p Y = some γ → γ ∈ Cf p := by
    intro p hp Y hY γ hgrp
    exact GeoD4.group_mem Cf p Y (hcurves Y (hI hY)) (hprops Y hY).2.1
      (hCf p hp).1 γ hgrp
  have hE : ∀ p ∈ P, ∑ γ ∈ Cf p, e p γ ≤ E := by
    intro p hp
    change (∑ γ ∈ Cf p, GeoD4.groupDegree γ) ≤ E
    rw [GeoD4.degree_sum (Cf p) (hCf p hp).1]
    exact (hCf p hp).2
  have hmass : ∀ p ∈ P, ∀ Y ∈ I, ∀ γ, grp p Y = some γ → n Y ≤ C₁ * cfgM P * e p γ := by
    intro p hp Y hY γ hgrp
    have hYC := hcurves Y (hI hY)
    exact GeoD4.group_mass_le P 𝒴 S hS Cf p (hCf p hp).1 Y (hI hY) hYC
      (hprops Y hY).2.1 γ hgrp C₁ (hsample P Y hYC)
  have hpair : ∀ Y ∈ I, ∀ Y' ∈ I, Y ≠ Y' →
      (∑ p ∈ P, ∑ γ ∈ Cf p,
        if grp p Y = some γ ∧ grp p Y' = some γ then (e p γ)⁻¹ else 0) ≤ C₂ := by
    intro Y hY Y' hY' hne
    have hYC := hcurves Y (hI hY)
    have hY'C := hcurves Y' (hI hY')
    obtain ⟨hfin, hcard⟩ := hperspective Y Y' (complexSpan Y) (complexSpan Y')
      hYC hY'C (hprops Y hY).2.1 (hprops Y' hY').2.1 hne
      (hprops Y hY).2.2 (hprops Y' hY').2.2 (subset_affineSpan ℂ _) (subset_affineSpan ℂ _)
    exact GeoD4.pair_sum_le P Cf (fun p hp => (hCf p hp).1) Y Y' hYC
      (hprops Y hY).2.1 C₂ hfin hcard
  have hcore := terminal_d4_core P I n grp e (cfgN P) (cfgM P) E C₁ C₂
    hM0 hE0 (by unfold cfgN; exact le_rfl) hn hsum he Cf hΓ hE hC₁ hmass hC₂.le hpair
  have hcover := GeoD4.nonlinear_pair_bound d hd P c₀ hcap Cf
    (fun p hp => (hCf p hp).1) 𝒴 S hS hcurves
  have hcount : ((terminalPairsSel P Cf 𝒴 S (fun Y => ¬ IsLine Y)).card : ℝ) ≤
      cfgN P ^ 2 * cfgB P ^ (-c₀) + groupedWeight P I n grp := by
    simpa only [terminalPairsSel, groupedWeight, I, n, grp] using hcover
  have htail := hN₀ P ((le_max_left _ _).trans hP)
  calc
    _ ≤ _ := hcount
    _ ≤ cfgN P ^ 2 * cfgB P ^ (-c₀) +
        (2 * C₁ * cfgM P * cfgN P * E + Real.sqrt (2 * C₂ * E) * cfgN P ^ ((3 : ℝ) / 2)) :=
      (add_le_add) le_rfl hcore
    _ = cfgN P ^ 2 * cfgB P ^ (-c₀) + 2 * C₁ * cfgM P * cfgN P * E +
        Real.sqrt (2 * C₂ * E) * cfgN P ^ ((3 : ℝ) / 2) := by ring
    _ ≤ _ := GeoD4.core_rhs (cfgN P) (cfgA P) (cfgM P) η C₁ C₂ (cfgB P ^ (-c₀)) ε
      hN1 hA1 hM0 hM hη.le hC₁.le hC₂.le ha hb htail
theorem geo_terminal_d3 (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∀ ε > 0, ∃ η > 0, ∃ N₀ : ℕ, ∀ P : Finset (Pt 3), N₀ ≤ P.card →
      cfgM P ≤ η * cfgA P → RealFlatCap P c₀ →
      ∀ Cf : Pt 3 → ProjectiveFamily.Family 3,
        (∀ p ∈ P, IsDirectionalFamily (Cf p) ∧
          (ProjectiveFamily.degree (Cf p) : ℝ) ≤ η * cfgN P / cfgA P) →
      ∀ (𝒴 : Finset (AffineVariety 3)) (S : AffineVariety 3 → Finset (Pt 3)),
        Assignment P 𝒴 S → (∀ Y ∈ 𝒴, IsCurve Y) →
        ((terminalPairsSel P Cf 𝒴 S (fun Y => ¬ IsLine Y)).card : ℝ) ≤ ε * cfgN P ^ 2 := by
  obtain ⟨C, hC, hsample⟩ := poly_separators_curve 3
  obtain ⟨C₂, hC₂, htriple⟩ := terminal_triple
  obtain ⟨H, hH, hhigh⟩ := terminal_highmult (d := 3)
  intro ε hε
  obtain ⟨η, hη, hη1, ha⟩ := GeoD3.small_constant (2*C) ε (by positivity) hε
  let K := (2*C₂)^((1:ℝ)/3)
  obtain ⟨N₀, hN₀⟩ := GeoD3.tail_threshold c₀ ε H K hc₀ hε
  refine ⟨η, hη, max N₀ 1, ?_⟩
  intro P hP hM hcap Cf hCf 𝒴 S hS hcurves
  have hP1 : 1 ≤ P.card := (le_max_right _ _).trans hP
  obtain ⟨hN1, hA1, hM0⟩ := GeoD4.scales P hP1
  let I := GeoD3.nonlinearCurves 𝒴
  let n : AffineVariety 3 → ℝ := fun Y => (S Y).card
  let grp := GeoD3.group Cf
  let e : Pt 3 → ProjectiveVariety 3 → ℝ := fun _ γ => GeoD4.groupDegree γ
  let t := GeoD3.mapDegree
  let E := η*cfgN P/cfgA P
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  have hI : I ⊆ 𝒴 := Finset.filter_subset _ _
  have hnl : ∀ Y ∈ I, ¬ IsLine Y := fun Y hY => (Finset.mem_filter.mp hY).2
  have hsum : ∑ Y ∈ I, n Y ≤ cfgN P :=
    GeoCounting.assignment_sum_le P 𝒴 S hS I hI
  have hn : ∀ Y ∈ I, 0 ≤ n Y := fun Y _ => Nat.cast_nonneg _
  have he : ∀ p ∈ P, ∀ γ, 1 ≤ e p γ := fun _ _ _ => le_max_left _ _
  have ht : ∀ p ∈ P, ∀ Y ∈ I, 1 ≤ t p Y := fun _ _ _ _ => le_max_left _ _
  have hΓ : ∀ p ∈ P, ∀ Y ∈ I, ∀ γ, grp p Y = some γ → γ ∈ Cf p := by
    intro p hp Y hY γ hg
    exact GeoD3.group_mem Cf p Y (hcurves Y (hI hY)) (hnl Y hY) (hCf p hp).1 γ hg
  have hE : ∀ p ∈ P, ∑ γ ∈ Cf p, e p γ ≤ E := by
    intro p hp
    change (∑ γ ∈ Cf p, GeoD4.groupDegree γ) ≤ E
    rw [GeoD4.degree_sum (Cf p) (hCf p hp).1]
    exact (hCf p hp).2
  have hmass : ∀ p ∈ P, ∀ Y ∈ I, ∀ γ, grp p Y = some γ →
      n Y ≤ (2*C)*cfgM P*t p Y*e p γ := by
    intro p hp Y hY γ hg
    exact GeoD3.group_mass_le P 𝒴 S hS Cf p (hCf p hp).1 Y (hI hY)
      (hcurves Y (hI hY)) (hnl Y hY) γ hg C hC.le (hsample P Y (hcurves Y (hI hY)))
  have htriples : ∀ Y₁ ∈ I, ∀ Y₂ ∈ I, ∀ Y₃ ∈ I,
      (∑ p ∈ P, ∑ γ ∈ Cf p,
        if grp p Y₁ = some γ ∧ TripleValid grp t p Y₁ Y₂ Y₃ then (e p γ)⁻¹ ^ 2 else 0) ≤ C₂ := by
    intro Y₁ hY₁ Y₂ hY₂ Y₃ hY₃
    let Q := fun p => TripleValid grp t p Y₁ Y₂ Y₃
    let Pc := (P.filter Q).image toC
    have hvalid : ∀ z ∈ Pc, CurveTripleValid z Y₁ Y₂ Y₃ := by
      intro z hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hpP, hpQ⟩ := Finset.mem_filter.mp hp
      exact GeoD3.curve_valid_of_group_valid Cf p (hCf p hpP).1 Y₁ Y₂ Y₃
        (hcurves Y₁ (hI hY₁)) (hcurves Y₂ (hI hY₂)) (hcurves Y₃ (hI hY₃))
        (hnl Y₁ hY₁) (hnl Y₂ hY₂) (hnl Y₃ hY₃) hpQ
    have hbound := htriple Y₁ Y₂ Y₃ (hcurves Y₁ (hI hY₁)) (hcurves Y₂ (hI hY₂))
      (hcurves Y₃ (hI hY₃)) (hnl Y₁ hY₁) (hnl Y₂ hY₂) (hnl Y₃ hY₃) Pc hvalid
    exact GeoD3.group_sum_le P Cf (fun p hp => (hCf p hp).1) Y₁
      (hcurves Y₁ (hI hY₁)) (hnl Y₁ hY₁) Q C₂ hbound
  have hcore := terminal_d3_core P I n grp e t (cfgN P) (cfgM P) E (2*C) C₂
    hM0 hE0 (by unfold cfgN; exact le_rfl) hn hsum he Cf hΓ hE ht
    (by positivity) hmass hC₂.le htriples
  have hcover := GeoD3.nonlinear_pair_bound P c₀ hcap Cf
    (fun p hp => (hCf p hp).1) 𝒴 S hS hcurves H hH.le
    (fun Y hY hnl => hhigh Y (hcurves Y hY) hnl)
  have hcount : ((terminalPairsSel P Cf 𝒴 S (fun Y => ¬ IsLine Y)).card : ℝ) ≤
      H*cfgN P + cfgN P^2*cfgB P^(-c₀) + groupedWeight P I n grp := by
    simpa only [terminalPairsSel, groupedWeight, I, n, grp] using hcover
  have htail := hN₀ P ((le_max_left _ _).trans hP)
  have hA : cfgA P = (cfgN P)^((2:ℝ)/3) := by norm_num [cfgA, cfgN]
  calc
    _ ≤ _ := hcount
    _ ≤ H*cfgN P + cfgN P^2*cfgB P^(-c₀) +
      (12*(2*C)*cfgM P*cfgN P*E + (2*C₂)^((1:ℝ)/3)*cfgN P^((5:ℝ)/3)*E^((2:ℝ)/3)) :=
      (add_le_add) le_rfl hcore
    _ = H*cfgN P + cfgN P^2*cfgB P^(-c₀) +
      12*(2*C)*cfgM P*cfgN P*(η*cfgN P/(cfgN P)^((2:ℝ)/3)) +
      K*cfgN P^((5:ℝ)/3)*(η*cfgN P/(cfgN P)^((2:ℝ)/3))^((2:ℝ)/3) := by
      dsimp only [E, K]; rw [hA]; ring
    _ ≤ _ := GeoD3.core_rhs (cfgN P) (cfgM P) η (2*C) K H (cfgB P^(-c₀)) ε
      hN1 hM0 (by rwa [← hA]) hη.le hη1 (by positivity) (by dsimp [K]; positivity) ha htail
end
end TrackD
end DistinctDistances
end

-- DistinctDistances.TrackD.GeoTerminal
noncomputable section
namespace DistinctDistances.TrackD.GeoTerminal
open Filter
open scoped Topology BigOperators Classical
noncomputable section
theorem log_decay (a : ℝ) (ha : 0 < a) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (-a) * (1 + Real.log N) ^ 2)
      atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ => 1 / x ^ a) atTop (𝓝 0) := by
    apply (tendsto_rpow_neg_atTop ha).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.rpow_neg hx, one_div]
  have h1 := (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => Real.log x ^ 2 / x ^ a) atTop (𝓝 0) := by
    simpa only [Real.rpow_two] using
      (isLittleO_log_rpow_rpow_atTop (2 : ℝ) ha).tendsto_div_nhds_zero
  have ht : Tendsto
      (fun x : ℝ => 1 / x ^ a + 2 * (Real.log x / x ^ a) + Real.log x ^ 2 / x ^ a)
      atTop (𝓝 0) := by
    simpa using (h0.add (h1.const_mul 2)).add h2
  have hr : Tendsto (fun x : ℝ => x ^ (-a) * (1 + Real.log x) ^ 2)
      atTop (𝓝 0) := ht.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.rpow_neg hx]
    ring)
  exact hr.comp tendsto_natCast_atTop_atTop
theorem cfg_bounds {d : ℕ} (hd : 3 ≤ d) (P : Finset (Pt d))
    (hN : 1 ≤ P.card) :
    0 < cfgA P ∧ cfgA P ≤ cfgN P ∧ 0 ≤ cfgM P ∧ 0 < cfgN P := by
  have hN1 : (1 : ℝ) ≤ P.card := by exact_mod_cast hN
  have hNp : (0 : ℝ) < P.card := by linarith
  have hdp : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have he : (2 : ℝ) / d ≤ 1 := (div_le_one hdp).mpr (by exact_mod_cast (by omega : 2 ≤ d))
  refine ⟨Real.rpow_pos_of_pos hNp _, ?_, ?_, hNp⟩
  · change (P.card : ℝ) ^ ((2 : ℝ) / d) ≤ (P.card : ℝ)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 he
  · unfold cfgM
    positivity
theorem plane_cap {d : ℕ} (hd : 3 ≤ d) (P : Finset (Pt d)) (c₀ : ℝ)
    (hcap : RealFlatCap P c₀) (H : AffineSubspace ℝ (Pt d)) (hH : IsRealPlane H) :
    (occ P H : ℝ) ≤ cfgN P * cfgB P ^ (-c₀) := by
  apply hcap H
  intro htop
  have hdim := hH
  change Module.finrank ℝ H.direction = 2 at hdim
  rw [htop, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace,
    Fintype.card_fin] at hdim
  omega
theorem cap_factor {d : ℕ} (P : Finset (Pt d)) (c₀ : ℝ) :
    cfgB P ^ (-c₀) = (P.card : ℝ) ^ (-(c₀ / d)) := by
  unfold cfgB
  rw [← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  ring
theorem line_rhs (N A M η C t ε : ℝ) (hN : 0 ≤ N) (hA : 0 < A)
    (hAN : A ≤ N) (hM0 : 0 ≤ M) (hM : M ≤ η * A)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hC : 0 < C)
    (hsmall : η * (1 + 2 * C) ≤ ε / 2) (ht : t ≤ ε / (2 * C)) :
    A * (η * N / A) * N +
        C * (M * N + N ^ 2 * t + N ^ 2 * M ^ 2 / A ^ 2) ≤ ε * N ^ 2 := by
  have hMη : M ≤ η * N := hM.trans (mul_le_mul_of_nonneg_left hAN hη0)
  have hMN : M * N ≤ η * N ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hMη hN]
  have hratio : M / A ≤ η := (div_le_iff₀ hA).mpr hM
  have hratio0 : 0 ≤ M / A := div_nonneg hM0 hA.le
  have hratio2 : (M / A) ^ 2 ≤ η := by nlinarith
  have hsquare : N ^ 2 * M ^ 2 / A ^ 2 ≤ η * N ^ 2 := by
    calc
      _ = N ^ 2 * (M / A) ^ 2 := by ring
      _ ≤ N ^ 2 * η := mul_le_mul_of_nonneg_left hratio2 (sq_nonneg _)
      _ = _ := mul_comm _ _
  have htail : N ^ 2 * t ≤ N ^ 2 * (ε / (2 * C)) :=
    mul_le_mul_of_nonneg_left ht (sq_nonneg _)
  have hmain : A * (η * N / A) * N = η * N ^ 2 := by
    field_simp
  have hcoeff : η * (1 + 2 * C) + C * (ε / (2 * C)) ≤ ε := by
    have heq : C * (ε / (2 * C)) = ε / 2 := by
      field_simp
    rw [heq]
    linarith
  calc
    _ ≤ η * N ^ 2 + C *
        (η * N ^ 2 + N ^ 2 * (ε / (2 * C)) + η * N ^ 2) := by
      rw [hmain]
      gcongr
    _ = (η * (1 + 2 * C) + C * (ε / (2 * C))) * N ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
theorem lines_small (d : ℕ) (hd : 3 ≤ d) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∀ ε > 0, ∃ η > 0, ∃ N₀ : ℕ, ∀ P : Finset (Pt d), N₀ ≤ P.card →
      cfgM P ≤ η * cfgA P → RealFlatCap P c₀ →
      ∀ Cf : Pt d → ProjectiveFamily.Family d,
        (∀ p ∈ P, IsDirectionalFamily (Cf p) ∧
          (ProjectiveFamily.degree (Cf p) : ℝ) ≤ η * cfgN P / cfgA P) →
      ∀ (𝒴 : Finset (AffineVariety d)) (S : AffineVariety d → Finset (Pt d)),
        Assignment P 𝒴 S → (∀ Y ∈ 𝒴, IsLine Y → IsRealFlat Y) →
        ((terminalPairsSel P Cf 𝒴 S IsLine).card : ℝ) ≤ ε * cfgN P ^ 2 := by
  obtain ⟨K, C, hK, hC, hlines⟩ := geo_terminal_lines d hd
  intro ε hε
  let η := min (1 / (K + 1)) (min 1 (ε / (2 * (1 + 2 * C))))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηK : η ≤ 1 / (K + 1) := min_le_left _ _
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hηε : η ≤ ε / (2 * (1 + 2 * C)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hKη : K * η ≤ 1 := by
    have h := (le_div_iff₀ (by linarith : 0 < K + 1)).mp hηK
    nlinarith
  have hsmall : η * (1 + 2 * C) ≤ ε / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (1 + 2 * C))).mp hηε
    linarith
  have hdp : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdec := log_decay (c₀ / d) (div_pos hc₀ hdp)
  have hδ : (0 : ℝ) < ε / (2 * C) := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hdec.eventually (Iio_mem_nhds hδ))
  refine ⟨η, hη, max N₀ 1, ?_⟩
  intro P hP hM hcap Cf hCf 𝒴 S hS hreal
  have hPN₀ : N₀ ≤ P.card := (le_max_left _ _).trans hP
  have hP1 : 1 ≤ P.card := (le_max_right _ _).trans hP
  obtain ⟨hA, hAN, hM0, hN⟩ := cfg_bounds hd P hP1
  have hKM : K * cfgM P ≤ cfgA P := by
    calc
      _ ≤ K * (η * cfgA P) := mul_le_mul_of_nonneg_left hM hK.le
      _ = (K * η) * cfgA P := by ring
      _ ≤ 1 * cfgA P := mul_le_mul_of_nonneg_right hKη hA.le
      _ = _ := one_mul _
  have hE : 0 ≤ η * cfgN P / cfgA P := by positivity
  have hcount := hlines P (cfgA P) (η * cfgN P / cfgA P)
    (cfgN P * cfgB P ^ (-c₀)) hA hKM hE
    (fun H hH => plane_cap hd P c₀ hcap H hH) Cf hCf 𝒴 S hS hreal
  have ht : cfgB P ^ (-c₀) * (1 + Real.log (cfgN P)) ^ 2 ≤ ε / (2 * C) := by
    rw [cap_factor]
    exact (hN₀ P.card hPN₀).le
  have hrhs := line_rhs (cfgN P) (cfgA P) (cfgM P) η C
    (cfgB P ^ (-c₀) * (1 + Real.log (cfgN P)) ^ 2) ε
    hN.le hA hAN hM0 hM hη.le hη1 hC hsmall ht
  change ((terminalPairsSel P Cf 𝒴 S IsLine).card : ℝ) ≤ _ at hcount
  calc
    _ ≤ _ := hcount
    _ = cfgA P * (η * cfgN P / cfgA P) * cfgN P +
        C * (cfgM P * cfgN P +
          cfgN P ^ 2 * (cfgB P ^ (-c₀) * (1 + Real.log (cfgN P)) ^ 2) +
          cfgN P ^ 2 * cfgM P ^ 2 / cfgA P ^ 2) := by ring
    _ ≤ _ := hrhs
theorem selected_union {d : ℕ} (P : Finset (Pt d))
    (Cf : Pt d → ProjectiveFamily.Family d) (𝒴 : Finset (AffineVariety d))
    (S : AffineVariety d → Finset (Pt d)) :
    terminalPairsSel P Cf 𝒴 S (fun _ => True) =
      terminalPairsSel P Cf 𝒴 S IsLine ∪
        terminalPairsSel P Cf 𝒴 S (fun Y => ¬ IsLine Y) := by
  ext pq
  simp only [terminalPairsSel, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hp, hne, Y, hY, _, hq, hproj⟩
    by_cases hline : IsLine Y
    · exact Or.inl ⟨hp, hne, Y, hY, hline, hq, hproj⟩
    · exact Or.inr ⟨hp, hne, Y, hY, hline, hq, hproj⟩
  · rintro (⟨hp, hne, Y, hY, _, hq, hproj⟩ | ⟨hp, hne, Y, hY, _, hq, hproj⟩)
    · exact ⟨hp, hne, Y, hY, trivial, hq, hproj⟩
    · exact ⟨hp, hne, Y, hY, trivial, hq, hproj⟩
theorem nonlinear_small (d : ℕ) (hd : 3 ≤ d) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∀ ε > 0, ∃ η > 0, ∃ N₀ : ℕ, ∀ P : Finset (Pt d), N₀ ≤ P.card →
      cfgM P ≤ η * cfgA P → RealFlatCap P c₀ →
      ∀ Cf : Pt d → ProjectiveFamily.Family d,
        (∀ p ∈ P, IsDirectionalFamily (Cf p) ∧
          (ProjectiveFamily.degree (Cf p) : ℝ) ≤ η * cfgN P / cfgA P) →
      ∀ (𝒴 : Finset (AffineVariety d)) (S : AffineVariety d → Finset (Pt d)),
        Assignment P 𝒴 S → (∀ Y ∈ 𝒴, IsCurve Y) →
        ((terminalPairsSel P Cf 𝒴 S (fun Y => ¬ IsLine Y)).card : ℝ) ≤ ε * cfgN P ^ 2 := by
  by_cases h3 : d = 3
  · subst d
    exact geo_terminal_d3 c₀ hc₀
  · exact geo_terminal_d4 d (by omega) c₀ hc₀
end
end DistinctDistances.TrackD.GeoTerminal
end

-- DistinctDistances.TrackD.Terminal
noncomputable section
namespace DistinctDistances
namespace TrackD
open scoped BigOperators
open scoped Classical
noncomputable section
def terminalPairs {d : ℕ} (P : Finset (Pt d)) (Cf : Pt d → ProjectiveFamily.Family d)
    (𝒴 : Finset (AffineVariety d)) (S : AffineVariety d → Finset (Pt d)) :
    Finset (Pt d × Pt d) :=
  terminalPairsSel P Cf 𝒴 S (fun _ => True)
theorem geo_terminal (d : ℕ) (hd : 3 ≤ d) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∀ ε > 0, ∃ η > 0, ∃ N₀ : ℕ, ∀ P : Finset (Pt d), N₀ ≤ P.card →
      cfgM P ≤ η * cfgA P → RealFlatCap P c₀ →
      ∀ Cf : Pt d → ProjectiveFamily.Family d,
        (∀ p ∈ P, IsDirectionalFamily (Cf p) ∧
          (ProjectiveFamily.degree (Cf p) : ℝ) ≤ η * cfgN P / cfgA P) →
      ∀ (𝒴 : Finset (AffineVariety d)) (S : AffineVariety d → Finset (Pt d)),
        Assignment P 𝒴 S → (∀ Y ∈ 𝒴, IsCurve Y) → (∀ Y ∈ 𝒴, IsLine Y → IsRealFlat Y) →
        ((terminalPairs P Cf 𝒴 S).card : ℝ) ≤ ε * cfgN P ^ 2 := by
  intro ε hε
  have hhalf : 0 < ε / 2 := by linarith
  obtain ⟨ηL, hηL, NL, hL⟩ := GeoTerminal.lines_small d hd c₀ hc₀ (ε / 2) hhalf
  obtain ⟨ηN, hηN, NN, hN⟩ := GeoTerminal.nonlinear_small d hd c₀ hc₀ (ε / 2) hhalf
  refine ⟨min ηL ηN, lt_min hηL hηN, max (max NL NN) 1, ?_⟩
  intro P hP hM hcap Cf hCf 𝒴 S hS hcurves hreal
  have hNL : NL ≤ P.card := (le_max_left NL NN).trans ((le_max_left _ _).trans hP)
  have hNN : NN ≤ P.card := (le_max_right NL NN).trans ((le_max_left _ _).trans hP)
  have hP1 : 1 ≤ P.card := (le_max_right _ _).trans hP
  obtain ⟨hA, _, _, hNP⟩ := GeoTerminal.cfg_bounds hd P hP1
  have hCf_mono (δ : ℝ) (hδ : min ηL ηN ≤ δ) :
      ∀ p ∈ P, IsDirectionalFamily (Cf p) ∧
        (ProjectiveFamily.degree (Cf p) : ℝ) ≤ δ * cfgN P / cfgA P := by
    intro p hp
    refine ⟨(hCf p hp).1, (hCf p hp).2.trans ?_⟩
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hδ hNP.le) hA.le
  have hlines := hL P hNL
    (hM.trans (mul_le_mul_of_nonneg_right (min_le_left ηL ηN) hA.le))
    hcap Cf (hCf_mono ηL (min_le_left _ _)) 𝒴 S hS hreal
  have hnonlinear := hN P hNN
    (hM.trans (mul_le_mul_of_nonneg_right (min_le_right ηL ηN) hA.le))
    hcap Cf (hCf_mono ηN (min_le_right _ _)) 𝒴 S hS hcurves
  have hcard : ((terminalPairs P Cf 𝒴 S).card : ℝ) ≤
      (terminalPairsSel P Cf 𝒴 S IsLine).card +
        (terminalPairsSel P Cf 𝒴 S (fun Y => ¬ IsLine Y)).card := by
    unfold terminalPairs
    rw [GeoTerminal.selected_union]
    exact_mod_cast Finset.card_union_le
      (terminalPairsSel P Cf 𝒴 S IsLine)
      (terminalPairsSel P Cf 𝒴 S (fun Y => ¬ IsLine Y))
  calc
    _ ≤ _ := hcard
    _ ≤ (ε / 2) * cfgN P ^ 2 + (ε / 2) * cfgN P ^ 2 :=
      (add_le_add) hlines hnonlinear
    _ = _ := by ring
end
end TrackD
end DistinctDistances
end

-- DistinctDistances.TrackD.Profiles.Defs
noncomputable section
namespace DistinctDistances
namespace TrackD
open scoped BigOperators
open scoped Classical
noncomputable section
variable {d : ℕ}
def testDeg (B s b : ℝ) : ℝ := B * Real.exp (b * s)
structure CutPath (d : ℕ) where
  cut : Fin d → Poly d
  time : Fin d → ℝ
namespace CutPath
def system (π : CutPath d) (j : ℕ) : Ideal (Poly d) :=
  Ideal.span {f | ∃ i : Fin d, i.val < j ∧ π.cut i = f}
def IsCarrier (π : CutPath d) (j : ℕ) (Z : AffineVariety d) : Prop :=
  Z.IsComponentOf (π.system j)
def localCarriers (π : CutPath d) (j : ℕ) (x : Point d) : Set (AffineVariety d) :=
  {Z | π.IsCarrier j Z ∧ x ∈ Z}
def ProperAt (π : CutPath d) (x : Point d) : Prop :=
  ∀ i : Fin d, ∀ Z ∈ π.localCarriers i.val x, π.cut i ∉ Z.ideal
def captured (π : CutPath d) (j : ℕ) (S : Finset (Pt d)) (g : Poly d) : Finset (Pt d) :=
  S.filter (fun x => MvPolynomial.eval (toC x) g = 0 ∧
    ∀ Z ∈ π.localCarriers j (toC x), g ∉ Z.ideal)
end CutPath
def OnPlateau (t : Fin d → ℝ) (j : ℕ) (ξ b : ℝ) : Prop :=
  ∀ i : Fin d, (i.val < j → t i + ξ ≤ b) ∧ (j ≤ i.val → b + ξ ≤ t i)
def cutScale (B s : ℝ) (t : Fin d → ℝ) (i : Fin d) : ℝ := testDeg B s (t i)
def eScale (B s : ℝ) (t : Fin d → ℝ) (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j), cutScale B s t i
def tailScale (B s : ℝ) (t : Fin d → ℝ) (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ i.val), cutScale B s t i
def sigma (B s : ℝ) (t : Fin d → ℝ) (b : ℝ) : ℝ :=
  ∏ i, min (testDeg B s b) (cutScale B s t i)
structure Piece (d : ℕ) where
  pts : Finset (Pt d)
  width : ℝ
  path : CutPath d
structure PieceGood (P : Finset (Pt d)) (θ ξ K : ℝ) (X : Piece d) : Prop where
  subset : X.pts ⊆ P
  width_dyadic : ∃ a : ℕ, X.width = Real.log (cfgB P) / 2 ^ a
  size : cfgN P * Real.exp (-θ * X.width) ≤ X.pts.card
  mono : Monotone X.path.time
  time_range : ∀ i, -1 ≤ X.path.time i ∧ X.path.time i ≤ 1 + θ
  imbalance : ∃ i, 1 / 2 - θ ≤ |X.path.time i|
  vanish : ∀ x ∈ X.pts, ∀ i, MvPolynomial.eval (toC x) (X.path.cut i) = 0
  proper : ∀ x ∈ X.pts, X.path.ProperAt (toC x)
  degree : ∀ i, ((X.path.cut i).totalDegree : ℝ) ≤
    testDeg (cfgB P) X.width (X.path.time i + θ)
  noCapture : ∀ j : ℕ, j < d → ∀ b : ℝ, OnPlateau X.path.time j ξ b →
    1 ≤ testDeg (cfgB P) X.width b →
    ∀ g : Poly d, (g.totalDegree : ℝ) ≤ K * testDeg (cfgB P) X.width b →
      ((X.path.captured j X.pts g).card : ℝ) ≤ θ * X.pts.card
def CoreIsolated (core : Finset (Pt d)) (L : ℕ) : Prop :=
  ∃ F : Set (Poly d), (∀ f ∈ F, f.totalDegree ≤ L) ∧
    ∀ x ∈ core, pointIdeal (toC x) ∈ (Ideal.span F).minimalPrimes
structure Partition (d : ℕ) where
  core : Finset (Pt d)
  coreDeg : ℕ
  pieces : Finset (Piece d)
structure Partition.Good (Q : Partition d) (P : Finset (Pt d)) (δ θ ξ K s₀ : ℝ) : Prop where
  core_subset : Q.core ⊆ P
  core_isolated : CoreIsolated Q.core Q.coreDeg
  core_degree : δ * cfgN P / cfgA P * (Q.coreDeg : ℝ) ^ 2 ≤ θ * cfgN P
  pieces_good : ∀ X ∈ Q.pieces, PieceGood P θ ξ K X ∧ s₀ ≤ X.width
  pieces_disjoint : (Q.pieces : Set (Piece d)).PairwiseDisjoint Piece.pts
  core_disjoint : ∀ X ∈ Q.pieces, Disjoint Q.core X.pts
  discard : cfgN P - Q.core.card - ∑ X ∈ Q.pieces, (X.pts.card : ℝ) ≤ θ * cfgN P
structure PoolGood (P : Finset (Pt d)) (θ ξ K ρ : ℝ) (pl : Finset (Piece d)) (s : ℝ)
    (t : Fin d → ℝ) : Prop where
  pieces : ∀ X ∈ pl, PieceGood P θ ξ K X
  width : ∀ X ∈ pl, X.width = s
  close : ∀ X ∈ pl, ∀ i, |X.path.time i - t i| ≤ ρ
  count : (pl.card : ℝ) ≤ Real.exp (θ * s)
  disjoint : (pl : Set (Piece d)).PairwiseDisjoint Piece.pts
def poolPts (pl : Finset (Piece d)) : Finset (Pt d) := pl.biUnion Piece.pts
def PoolCarrier (pl : Finset (Piece d)) (j : ℕ) (Z : AffineVariety d) : Prop :=
  ∃ X ∈ pl, X.path.IsCarrier j Z ∧ ∃ x ∈ X.pts, toC x ∈ Z
def jacKer (F : Finset (Poly d)) (y : Point d) : Submodule ℂ (Point d) :=
  ⨅ f ∈ F, LinearMap.ker (differential f y)
end
end TrackD
end DistinctDistances
end

-- DistinctDistances.TrackD.Profiles.PartitionGreedy
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
theorem partition_greedy_batches {α : Type*} (S : Finset α)
    (admissible : Finset α → Prop) (m : ℝ) (hm : 0 < m)
    (hsize : ∀ T, admissible T → m ≤ (T.card : ℝ)) :
    ∃ batches : Finset (Finset α),
      (∀ T ∈ batches, T ⊆ S ∧ admissible T) ∧
      (batches : Set (Finset α)).PairwiseDisjoint id ∧
      (∀ T, T ⊆ S \ batches.biUnion id → ¬ admissible T) ∧
      m * batches.card ≤ S.card := by
  classical
  have main : ∀ n : ℕ, ∀ S : Finset α, S.card = n →
      ∃ batches : Finset (Finset α),
        (∀ T ∈ batches, T ⊆ S ∧ admissible T) ∧
        (batches : Set (Finset α)).PairwiseDisjoint id ∧
        (∀ T, T ⊆ S \ batches.biUnion id → ¬ admissible T) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro S hn
        by_cases hex : ∃ T, T ⊆ S ∧ admissible T
        · obtain ⟨T, hTS, hT⟩ := hex
          have hTne : T.Nonempty := by
            by_contra h
            have hzero := Finset.not_nonempty_iff_eq_empty.mp h
            have hmass := hsize T hT
            simp only [hzero, Finset.card_empty, Nat.cast_zero] at hmass
            linarith
          have hsmall : (S \ T).card < n := by
            rw [← hn, Finset.card_sdiff_of_subset hTS]
            have hpos := Finset.card_pos.mpr hTne
            have hle := Finset.card_le_card hTS
            omega
          obtain ⟨bs, hbs, hdisj, hsat⟩ := ih _ hsmall (S \ T) rfl
          refine ⟨insert T bs, ?_, ?_, ?_⟩
          · intro U hU
            rcases Finset.mem_insert.mp hU with rfl | hU
            · exact ⟨hTS, hT⟩
            · exact ⟨(hbs U hU).1.trans Finset.sdiff_subset, (hbs U hU).2⟩
          · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
            refine ⟨hdisj, ?_⟩
            intro U hU hne
            apply Finset.disjoint_left.mpr
            intro x hxT hxU
            exact (Finset.mem_sdiff.mp ((hbs U hU).1 hxU)).2 hxT
          · intro U hU
            apply hsat U
            intro x hx
            have hxS := (Finset.mem_sdiff.mp (hU hx)).1
            have hxout := (Finset.mem_sdiff.mp (hU hx)).2
            have hxT : x ∉ T := by
              intro h
              exact hxout (Finset.mem_biUnion.mpr ⟨T, Finset.mem_insert_self _ _, h⟩)
            have hxbs : x ∉ bs.biUnion id := by
              intro h
              obtain ⟨V, hV, hxV⟩ := Finset.mem_biUnion.mp h
              exact hxout (Finset.mem_biUnion.mpr ⟨V, Finset.mem_insert_of_mem hV, hxV⟩)
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxS, hxT⟩, hxbs⟩
        · refine ⟨∅, by simp, by simp, ?_⟩
          intro T hTS hT
          exact hex ⟨T, by simpa using hTS, hT⟩
  obtain ⟨bs, hbs, hdisj, hsat⟩ := main S.card S rfl
  refine ⟨bs, hbs, hdisj, hsat, ?_⟩
  calc
    m * bs.card = ∑ T ∈ bs, m := by simp [mul_comm]
    _ ≤ ∑ T ∈ bs, (T.card : ℝ) :=
      Finset.sum_le_sum (fun T hT => hsize T (hbs T hT).2)
    _ = ((bs.biUnion id).card : ℝ) := by
      norm_cast
      exact (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := by
      exact_mod_cast Finset.card_le_card (Finset.biUnion_subset.mpr (fun T hT => (hbs T hT).1))
theorem partition_greedy_captures {d : ℕ} (π : CutPath d) (j D : ℕ)
    (S : Finset (Pt d)) (m : ℝ) (hm : 0 < m) :
    ∃ batches : Finset (Finset (Pt d)),
      (∀ T ∈ batches, T ⊆ S ∧ m ≤ (T.card : ℝ) ∧
        ∃ g : Poly d, g.totalDegree ≤ D ∧ T ⊆ π.captured j S g) ∧
      (batches : Set (Finset (Pt d))).PairwiseDisjoint id ∧
      (∀ g : Poly d, g.totalDegree ≤ D →
        ((π.captured j (S \ batches.biUnion id) g).card : ℝ) < m) ∧
      m * batches.card ≤ S.card := by
  classical
  let admissible : Finset (Pt d) → Prop := fun T =>
    m ≤ (T.card : ℝ) ∧ ∃ g : Poly d, g.totalDegree ≤ D ∧ T ⊆ π.captured j S g
  obtain ⟨bs, hbs, hdisj, hsat, hcount⟩ :=
    partition_greedy_batches S admissible m hm (fun T hT => hT.1)
  refine ⟨bs, (fun T hT => ⟨(hbs T hT).1, (hbs T hT).2⟩), hdisj, ?_, hcount⟩
  intro g hg
  let R := S \ bs.biUnion id
  by_contra hn
  have hcard : m ≤ ((π.captured j R g).card : ℝ) := le_of_not_gt hn
  have hsub : π.captured j R g ⊆ π.captured j S g := by
    intro x hx
    obtain ⟨hxR, hxg⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.sdiff_subset hxR, hxg⟩
  exact hsat (π.captured j R g) (by
    intro x hx
    simpa [R] using (Finset.mem_filter.mp hx).1) ⟨hcard, g, hg, hsub⟩
theorem partition_capture_subset {d : ℕ} (π : CutPath d) (j : ℕ)
    (S T : Finset (Pt d)) (hTS : T ⊆ S) (g : Poly d) :
    π.captured j T g ⊆ π.captured j S g := by
  classical
  intro x hx
  obtain ⟨hxT, hxg⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hTS hxT, hxg⟩
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionPrefixes
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem partition_prefix_system_eq (π π' : CutPath d) (j : ℕ)
    (hcuts : ∀ i : Fin d, i.val < j → π.cut i = π'.cut i) :
    π.system j = π'.system j := by
  unfold CutPath.system
  congr 1
  ext f
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, (hcuts i hi).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, hcuts i hi⟩
theorem partition_prefix_carriers_eq (π π' : CutPath d) (j : ℕ)
    (hcuts : ∀ i : Fin d, i.val < j → π.cut i = π'.cut i) (x : Point d) :
    π.localCarriers j x = π'.localCarriers j x := by
  unfold CutPath.localCarriers CutPath.IsCarrier
  rw [partition_prefix_system_eq π π' j hcuts]
theorem partition_prefix_captured_eq (π π' : CutPath d) (j : ℕ)
    (hcuts : ∀ i : Fin d, i.val < j → π.cut i = π'.cut i)
    (S : Finset (Pt d)) (g : Poly d) :
    π.captured j S g = π'.captured j S g := by
  classical
  unfold CutPath.captured
  congr 1
  funext x
  rw [partition_prefix_carriers_eq π π' j hcuts]
theorem partition_extend_prefix (π : CutPath d) (j : ℕ) (hj : j < d)
    (S T : Finset (Pt d)) (g : Poly d) (b : ℝ)
    (hcap : T ⊆ π.captured j S g)
    (hvan : ∀ x ∈ S, ∀ i : Fin d, i.val < j →
      MvPolynomial.eval (toC x) (π.cut i) = 0)
    (hproper : ∀ x ∈ S, ∀ i : Fin d, i.val < j →
      ∀ Z ∈ π.localCarriers i.val (toC x), π.cut i ∉ Z.ideal)
    (hmono : ∀ i k : Fin d, i.val < j → k.val < j → i ≤ k → π.time i ≤ π.time k)
    (hfinal : ∀ i : Fin d, i.val < j → π.time i ≤ b) :
    ∃ π' : CutPath d,
      (∀ i : Fin d, i.val < j → π'.cut i = π.cut i ∧ π'.time i = π.time i) ∧
      π'.cut ⟨j, hj⟩ = g ∧ π'.time ⟨j, hj⟩ = b ∧
      (∀ x ∈ T, ∀ i : Fin d, i.val < j + 1 →
        MvPolynomial.eval (toC x) (π'.cut i) = 0) ∧
      (∀ x ∈ T, ∀ i : Fin d, i.val < j + 1 →
        ∀ Z ∈ π'.localCarriers i.val (toC x), π'.cut i ∉ Z.ideal) ∧
      (∀ i k : Fin d, i.val < j + 1 → k.val < j + 1 → i ≤ k →
        π'.time i ≤ π'.time k) ∧
      ∀ i : Fin d, i.val < j + 1 → π'.time i ≤ b := by
  classical
  let index : Fin d := ⟨j, hj⟩
  let π' : CutPath d := ⟨Function.update π.cut index g, Function.update π.time index b⟩
  have hprefix : ∀ i : Fin d, i.val < j → π'.cut i = π.cut i ∧ π'.time i = π.time i := by
    intro i hi
    have hne : i ≠ index := by intro h; have := congrArg Fin.val h; dsimp [index] at this; omega
    simp [π', hne]
  have hcut : π'.cut index = g := by simp [π']
  have htime : π'.time index = b := by simp [π']
  have hsys : ∀ k ≤ j, ∀ x : Point d, π'.localCarriers k x = π.localCarriers k x := by
    intro k hk x
    exact partition_prefix_carriers_eq π' π k (fun i hi => (hprefix i (by omega)).1) x
  have hpoint : ∀ x ∈ T, x ∈ S ∧ MvPolynomial.eval (toC x) g = 0 ∧
      ∀ Z ∈ π.localCarriers j (toC x), g ∉ Z.ideal := by
    intro x hx
    exact Finset.mem_filter.mp (hcap hx)
  refine ⟨π', hprefix, hcut, htime, ?_, ?_, ?_, ?_⟩
  · intro x hx i hi
    by_cases hij : i.val < j
    · rw [(hprefix i hij).1]
      exact hvan x (hpoint x hx).1 i hij
    · have hieq : i = index := Fin.ext (by dsimp [index]; omega)
      rw [hieq, hcut]
      exact (hpoint x hx).2.1
  · intro x hx i hi Z hZ
    by_cases hij : i.val < j
    · rw [(hprefix i hij).1]
      exact hproper x (hpoint x hx).1 i hij Z ((hsys i.val (by omega) (toC x)) ▸ hZ)
    · have hieq : i = index := Fin.ext (by dsimp [index]; omega)
      rw [hieq, hcut]
      have hZj : Z ∈ π.localCarriers j (toC x) := by
        rw [hieq] at hZ
        exact (hsys j le_rfl (toC x)) ▸ hZ
      exact (hpoint x hx).2.2 Z hZj
  · intro i k hi hk hik
    by_cases hkj : k.val < j
    · have hij : i.val < j := by change i.val ≤ k.val at hik; omega
      rw [(hprefix i hij).2, (hprefix k hkj).2]
      exact hmono i k hij hkj hik
    · have hkeq : k = index := Fin.ext (by dsimp [index]; omega)
      rw [hkeq, htime]
      by_cases hij : i.val < j
      · rw [(hprefix i hij).2]
        exact hfinal i hij
      · have hieq : i = index := Fin.ext (by dsimp [index]; omega)
        rw [hieq, htime]
  · intro i hi
    by_cases hij : i.val < j
    · rw [(hprefix i hij).2]
      exact hfinal i hij
    · have hieq : i = index := Fin.ext (by dsimp [index]; omega)
      rw [hieq, htime]
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionThresholds
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
theorem partition_fragmentation_bound (m n c a r : ℝ)
    (hsize : m * Real.exp (-a / 2 - r) ≤ n)
    (hcapture : c ≤ m * Real.exp (-a)) :
    c ≤ n * Real.exp (-a / 2 + r) := by
  have h := mul_le_mul_of_nonneg_right hsize (Real.exp_nonneg (-a / 2 + r))
  have heq : m * Real.exp (-a / 2 - r) * Real.exp (-a / 2 + r) =
      m * Real.exp (-a) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq] at h
  exact hcapture.trans h
theorem partition_fragmentation_uniform (m n c a r u : ℝ) (hn : 0 ≤ n)
    (hu : u ≤ a) (hr : r ≤ a / 9)
    (hsize : m * Real.exp (-a / 2 - r) ≤ n)
    (hcapture : c ≤ m * Real.exp (-a)) :
    c ≤ n * Real.exp (-7 * u / 18) := by
  calc
    c ≤ n * Real.exp (-a / 2 + r) :=
      partition_fragmentation_bound m n c a r hsize hcapture
    _ ≤ n * Real.exp (-7 * u / 18) := by
      apply mul_le_mul_of_nonneg_left _ hn
      apply Real.exp_le_exp.mpr
      linarith
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionTreeGeometry
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d G : ℕ}
structure PartitionGridLeaf (grid : Fin G → ℝ) (L : Fin G → ℕ) (r : Fin G)
    (π : CutPath d) (j : ℕ) (S : Finset (Pt d)) (s : ℝ) (X : Piece d) : Prop where
  subset : X.pts ⊆ S
  nonempty : X.pts.Nonempty
  width : X.width = s
  prefix_eq : ∀ i : Fin d, i.val < j → X.path.cut i = π.cut i ∧ X.path.time i = π.time i
  newcuts : ∀ i : Fin d, j ≤ i.val → ∃ k : Fin G,
    r ≤ k ∧ (X.path.cut i).totalDegree ≤ L k ∧ X.path.time i = grid k
  mono : Monotone X.path.time
  vanish : ∀ x ∈ X.pts, ∀ i, MvPolynomial.eval (toC x) (X.path.cut i) = 0
  proper : ∀ x ∈ X.pts, X.path.ProperAt (toC x)
theorem PartitionGridLeaf.compose (grid : Fin G → ℝ) (L : Fin G → ℕ)
    (r r' : Fin G) (π π' : CutPath d) (j j' : ℕ) (S S' : Finset (Pt d)) (s : ℝ)
    (X : Piece d) (hX : PartitionGridLeaf grid L r' π' j' S' s X)
    (hsubset : S' ⊆ S) (hindex : j ≤ j') (hr : r ≤ r')
    (hprefix : ∀ i : Fin d, i.val < j → π'.cut i = π.cut i ∧ π'.time i = π.time i)
    (hnew : ∀ i : Fin d, j ≤ i.val → i.val < j' →
      ∃ k : Fin G, r ≤ k ∧ (π'.cut i).totalDegree ≤ L k ∧ π'.time i = grid k) :
    PartitionGridLeaf grid L r π j S s X := by
  refine ⟨hX.subset.trans hsubset, hX.nonempty, hX.width, ?_, ?_,
    hX.mono, hX.vanish, hX.proper⟩
  · intro i hi
    obtain ⟨hc, ht⟩ := hX.prefix_eq i (by omega)
    exact ⟨hc.trans (hprefix i hi).1, ht.trans (hprefix i hi).2⟩
  · intro i hi
    by_cases hij : i.val < j'
    · obtain ⟨k, hrk, hdeg, htime⟩ := hnew i hi hij
      obtain ⟨hc, ht⟩ := hX.prefix_eq i hij
      exact ⟨k, hrk, hc ▸ hdeg, ht.trans htime⟩
    · obtain ⟨k, hrk, hdeg, htime⟩ := hX.newcuts i (by omega)
      exact ⟨k, hr.trans hrk, hdeg, htime⟩
theorem PartitionGridLeaf.skipped_index_eq (grid : Fin G → ℝ) (L : Fin G → ℕ)
    (hgrid : StrictMono grid) (r r' : Fin G) (hrr' : r < r')
    (π : CutPath d) (j : ℕ) (R : Finset (Pt d)) (s : ℝ) (X : Piece d)
    (hX : PartitionGridLeaf grid L r' π j R s X)
    (hprefix : ∀ i : Fin d, i.val < j → π.time i ≤ grid r)
    (ℓ : ℕ) (hℓ : ℓ < d)
    (hplateau : ∀ i : Fin d, (i.val < ℓ → X.path.time i ≤ grid r) ∧
      (ℓ ≤ i.val → grid r < X.path.time i)) : ℓ = j := by
  have hnotbefore : ¬ ℓ < j := by
    intro h
    let i : Fin d := ⟨ℓ, hℓ⟩
    have hpi := (hX.prefix_eq i (by dsimp [i]; omega)).2
    have hupper := hprefix i (by dsimp [i]; omega)
    have hlower := (hplateau i).2 (by dsimp [i]; omega)
    rw [hpi] at hlower
    linarith
  have hnotafter : ¬ j < ℓ := by
    intro h
    let i : Fin d := ⟨j, by omega⟩
    obtain ⟨k, hrk, hdeg, htime⟩ := hX.newcuts i (by dsimp [i]; omega)
    have hupper := (hplateau i).1 (by dsimp [i]; omega)
    have hlower : grid r < grid k := hgrid (hrr'.trans_le hrk)
    rw [htime] at hupper
    linarith
  omega
theorem PartitionGridLeaf.residual_capture_bound (grid : Fin G → ℝ) (L : Fin G → ℕ)
    (hgrid : StrictMono grid) (r r' : Fin G) (hrr' : r < r')
    (π : CutPath d) (j : ℕ) (R : Finset (Pt d)) (s : ℝ) (X : Piece d)
    (hX : PartitionGridLeaf grid L r' π j R s X)
    (hprefix : ∀ i : Fin d, i.val < j → π.time i ≤ grid r)
    (m a tail u : ℝ) (hu : u ≤ a) (htail : tail ≤ a / 9)
    (hsize : m * Real.exp (-a / 2 - tail) ≤ X.pts.card)
    (hsaturated : ∀ g : Poly d, g.totalDegree ≤ L r →
      ((π.captured j R g).card : ℝ) ≤ m * Real.exp (-a)) :
    ∀ ℓ < d,
      (∀ i : Fin d, (i.val < ℓ → X.path.time i ≤ grid r) ∧
        (ℓ ≤ i.val → grid r < X.path.time i)) →
      ∀ g : Poly d, g.totalDegree ≤ L r →
        ((X.path.captured ℓ X.pts g).card : ℝ) ≤
          Real.exp (-7 * u / 18) * X.pts.card := by
  intro ℓ hℓ hplateau g hg
  have heq := hX.skipped_index_eq grid L hgrid r r' hrr' π j R s X hprefix ℓ hℓ hplateau
  subst ℓ
  have hcap : ((X.path.captured j X.pts g).card : ℝ) ≤ m * Real.exp (-a) := by
    rw [partition_prefix_captured_eq X.path π j (fun i hi => (hX.prefix_eq i hi).1)]
    have hsub := partition_capture_subset π j R X.pts hX.subset g
    exact (show ((π.captured j X.pts g).card : ℝ) ≤ (π.captured j R g).card by
      exact_mod_cast Finset.card_le_card hsub).trans (hsaturated g hg)
  simpa only [mul_comm (Real.exp _)] using partition_fragmentation_uniform
    m (X.pts.card : ℝ) ((X.path.captured j X.pts g).card : ℝ) a tail u
    (by positivity) hu htail hsize hcap
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionEventBudgets
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {K : ℕ}
def partitionEventTail (a : Fin K → ℝ) (q : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin K => q ≤ i.val), a i
theorem partition_event_tail_nonneg (a : Fin K → ℝ) (ha : ∀ i, 0 ≤ a i) (q : ℕ) :
    0 ≤ partitionEventTail a q :=
  Finset.sum_nonneg (fun i hi => ha i)
theorem partition_event_tail_antitone (a : Fin K → ℝ) (ha : ∀ i, 0 ≤ a i)
    (q r : ℕ) (hqr : q ≤ r) : partitionEventTail a r ≤ partitionEventTail a q := by
  unfold partitionEventTail
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨hi, hr⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi, hqr.trans hr⟩
  · intro i hi hnot
    exact ha i
theorem partition_event_tail_succ (a : Fin K → ℝ) (q : ℕ) (hq : q < K) :
    partitionEventTail a q = a ⟨q, hq⟩ + partitionEventTail a (q + 1) := by
  classical
  have hset : Finset.univ.filter (fun i : Fin K => q ≤ i.val) =
      insert ⟨q, hq⟩ (Finset.univ.filter (fun i : Fin K => q + 1 ≤ i.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, Fin.val_mk]
    omega
  have hnot : (⟨q, hq⟩ : Fin K) ∉ Finset.univ.filter (fun i : Fin K => q + 1 ≤ i.val) := by
    simp
  unfold partitionEventTail
  rw [hset, Finset.sum_insert hnot]
theorem partition_event_child_mass (a : Fin K → ℝ) (q : ℕ) (hq : q < K)
    (m n : ℝ) (hchild : m * Real.exp (-a ⟨q, hq⟩) ≤ n) :
    m * Real.exp (-partitionEventTail a q) ≤
      n * Real.exp (-partitionEventTail a (q + 1)) := by
  have h := mul_le_mul_of_nonneg_right hchild (Real.exp_nonneg (-partitionEventTail a (q + 1)))
  rw [partition_event_tail_succ a q hq]
  convert h using 1
  rw [neg_add, Real.exp_add]
  ring
theorem partition_event_residual_mass (a : Fin K → ℝ) (ha : ∀ i, 0 ≤ a i)
    (q r : ℕ) (hq : q < K) (hr : q + 1 ≤ r)
    (m n leaf : ℝ) (hn : 0 ≤ n)
    (hresidual : m * Real.exp (-a ⟨q, hq⟩ / 2) ≤ n)
    (hleaf : n * Real.exp (-partitionEventTail a r) ≤ leaf) :
    m * Real.exp (-a ⟨q, hq⟩ / 2 - partitionEventTail a (q + 1)) ≤ leaf := by
  calc
    _ = (m * Real.exp (-a ⟨q, hq⟩ / 2)) *
        Real.exp (-partitionEventTail a (q + 1)) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    _ ≤ n * Real.exp (-partitionEventTail a (q + 1)) :=
      mul_le_mul_of_nonneg_right hresidual (Real.exp_nonneg _)
    _ ≤ n * Real.exp (-partitionEventTail a r) := by
      apply mul_le_mul_of_nonneg_left _ hn
      exact Real.exp_le_exp.mpr (neg_le_neg (partition_event_tail_antitone a ha (q + 1) r hr))
    _ ≤ leaf := hleaf
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionIsolation
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
theorem partition_union_isolation {d : ℕ} {ι : Type*} [Fintype ι]
    (E : ι → Set (Poly d)) (L : ι → ℕ)
    (hdegree : ∀ i, ∀ f ∈ E i, f.totalDegree ≤ L i) :
    ∃ F : Set (Poly d),
      (∀ f ∈ F, f.totalDegree ≤ ∑ i, L i) ∧
      MvPolynomial.zeroLocus ℂ (Ideal.span F) =
        ⋃ i, MvPolynomial.zeroLocus ℂ (Ideal.span (E i)) := by
  classical
  let F : Set (Poly d) :=
    Set.range (fun p : ∀ i, {f : Poly d // f ∈ E i} => ∏ i, (p i).val)
  refine ⟨F, ?_, ?_⟩
  · rintro f ⟨p, rfl⟩
    calc
      _ ≤ ∑ i, ((p i).val).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ i, L i := Finset.sum_le_sum (fun i hi => hdegree i _ (p i).property)
  · ext x
    rw [MvPolynomial.zeroLocus_span]
    constructor
    · intro hx
      by_contra hn
      have hw : ∀ i, ∃ f ∈ E i, MvPolynomial.eval x f ≠ 0 := by
        intro i
        have hxi : x ∉ MvPolynomial.zeroLocus ℂ (Ideal.span (E i)) := by
          intro h
          exact hn (Set.mem_iUnion.mpr ⟨i, h⟩)
        rw [MvPolynomial.zeroLocus_span] at hxi
        change ¬ (∀ f ∈ E i, MvPolynomial.eval x f = 0) at hxi
        push Not at hxi
        exact hxi
      choose p hp hpx using hw
      let choices : ∀ i, {f : Poly d // f ∈ E i} := fun i => ⟨p i, hp i⟩
      have hprod := hx (∏ i, p i) (show (∏ i, p i) ∈ F from ⟨choices, rfl⟩)
      have hnonzero : MvPolynomial.eval x (∏ i, p i) ≠ 0 := by
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.mpr (fun i hi => hpx i)
      exact hnonzero hprod
    · intro hx f hf
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨p, rfl⟩ := hf
      rw [MvPolynomial.zeroLocus_span] at hi
      have hzero : MvPolynomial.eval x (p i).val = 0 := hi _ (p i).property
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
theorem partition_generic_finishing_cut {d : ℕ} (E : Set (Poly d)) (L : ℕ)
    (hdegree : ∀ f ∈ E, f.totalDegree ≤ L)
    (carriers : Finset (AffineVariety d))
    (hwitness : ∀ Z ∈ carriers, ∃ f ∈ E, f ∉ Z.ideal) :
    ∃ g : Poly d, g.totalDegree ≤ L ∧ g ∈ Submodule.span ℂ E ∧
      (∀ Z ∈ carriers, g ∉ Z.ideal) ∧
      ∀ x : Point d, (∀ f ∈ E, MvPolynomial.eval x f = 0) →
        MvPolynomial.eval x g = 0 := by
  classical
  let U := Submodule.span ℂ E
  let V : carriers → Submodule ℂ U := fun Z =>
    (Z.val.ideal.restrictScalars ℂ).comap U.subtype
  have hV : ∀ Z, V Z ≠ ⊤ := by
    intro Z heq
    obtain ⟨f, hf, hfZ⟩ := hwitness Z.val Z.property
    let fU : U := ⟨f, Submodule.subset_span hf⟩
    have h : fU ∈ V Z := heq.symm ▸ Submodule.mem_top
    exact hfZ h
  obtain ⟨g, hg⟩ := Submodule.exists_forall_notMem_of_forall_ne_top V hV
  refine ⟨g.val, ?_, g.property, (fun Z hZ => hg ⟨Z, hZ⟩), ?_⟩
  · have hU : U ≤ OAI.QuarticPowerFree.totalSpace L := by
      apply Submodule.span_le.mpr
      intro f hf
      exact OAI.QuarticPowerFree.mem_totalSpace.mpr (hdegree f hf)
    exact OAI.QuarticPowerFree.mem_totalSpace.mp (hU g.property)
  · intro x hx
    have hU : U ≤ (MvPolynomial.aeval x).toLinearMap.ker := by
      apply Submodule.span_le.mpr
      intro f hf
      exact hx f hf
    exact hU g.property
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PartitionPackages
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
private theorem partition_vanishingIdeal_toC_finset (S : Finset (Pt d)) :
    MvPolynomial.vanishingIdeal ℂ (toC '' (S : Set (Pt d))) =
      Finset.inf S (fun x => pointIdeal (toC x)) := by
  classical
  ext f
  simp [pointIdeal, Finset.inf_eq_iInf, MvPolynomial.mem_vanishingIdeal_iff]
private theorem partition_pointIdeal_injective :
    Function.Injective (pointIdeal (n := d)) := by
  classical
  intro x y h
  funext i
  have hx : MvPolynomial.X i - MvPolynomial.C (x i) ∈ pointIdeal x := by
    rw [pointIdeal, MvPolynomial.mem_vanishingIdeal_iff]
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    simp
  have hy : MvPolynomial.X i - MvPolynomial.C (x i) ∈ pointIdeal y := by
    rw [← h]
    exact hx
  have hy' : MvPolynomial.X i - MvPolynomial.C (x i) ∈
      MvPolynomial.vanishingIdeal ℂ {y} := by
    simpa [pointIdeal] using hy
  have heval := MvPolynomial.mem_vanishingIdeal_iff.mp hy' y (by simp)
  have hcoord : y i - x i = 0 := by simpa using heval
  exact (sub_eq_zero.mp hcoord).symm
theorem partition_exact_isolation_core (S : Finset (Pt d)) (E : Set (Poly d))
    (L : ℕ) (hdegree : ∀ f ∈ E, f.totalDegree ≤ L)
    (hisolate : MvPolynomial.zeroLocus ℂ (Ideal.span E) = toC '' (S : Set (Pt d))) :
    CoreIsolated S L := by
  classical
  let J : Ideal (Poly d) := Ideal.span E
  have hrad : J.radical = Finset.inf S (fun y => pointIdeal (toC y)) := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) J, hisolate]
    exact partition_vanishingIdeal_toC_finset S
  refine ⟨E, hdegree, ?_⟩
  intro x hx
  have hJx : J ≤ pointIdeal (toC x) := by
    calc
      J ≤ J.radical := Ideal.le_radical
      _ = Finset.inf S (fun y => pointIdeal (toC y)) := hrad
      _ ≤ pointIdeal (toC x) := Finset.inf_le hx
  have hminimal : pointIdeal (toC x) ∈ J.minimalPrimes := by
    change Minimal (fun Q : Ideal (Poly d) => Q.IsPrime ∧ J ≤ Q) (pointIdeal (toC x))
    refine ⟨⟨(pointIdeal_isMaximal (toC x)).isPrime, hJx⟩, ?_⟩
    intro Q hQ hQx
    have hradQ : J.radical ≤ Q := by
      calc
        J.radical ≤ Q.radical := Ideal.radical_mono hQ.2
        _ = Q := hQ.1.isRadical.radical
    have hinf : Finset.inf S (fun y => pointIdeal (toC y)) ≤ Q := by
      rw [← hrad]
      exact hradQ
    obtain ⟨y, hyS, hpyQ⟩ := hQ.1.inf_le'.mp hinf
    have hpyx : pointIdeal (toC y) = pointIdeal (toC x) :=
      (pointIdeal_isMaximal (toC y)).eq_of_le
        (pointIdeal_isMaximal (toC x)).ne_top (hpyQ.trans hQx)
    have hCyCx : toC y = toC x := partition_pointIdeal_injective hpyx
    have hyx : y = x := by
      ext i
      exact Complex.ofReal_injective (congrFun hCyCx i)
    subst y
    exact hpyQ
  simpa [J] using hminimal
private theorem partition_pointIdeal_dimension (x : Point d) :
    OAI.QuarticPowerFree.affineDimension (pointIdeal x) = 0 := by
  let I : Ideal (Poly d) := pointIdeal x
  let ev : Poly d →ₐ[ℂ] ℂ := MvPolynomial.aeval x
  have hI : I = RingHom.ker ev.toRingHom := by
    ext f
    change f ∈ MvPolynomial.vanishingIdeal ℂ ({x} : Set (Point d)) ↔
      f ∈ RingHom.ker ev.toRingHom
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, RingHom.mem_ker]
    rfl
  have hev : Function.Surjective ev := by
    intro c
    exact ⟨MvPolynomial.C c, by simp [ev]⟩
  let e : (Poly d ⧸ I) ≃ₐ[ℂ] ℂ := by
    rw [hI]
    exact Ideal.quotientKerAlgEquivOfSurjective hev
  have htrdeg : Algebra.trdeg ℂ (Poly d ⧸ I) = 0 := by
    letI : Algebra.IsAlgebraic ℂ (Poly d ⧸ I) := e.symm.isAlgebraic
    exact trdeg_eq_zero_iff.mpr ‹Algebra.IsAlgebraic ℂ (Poly d ⧸ I)›
  have hdim := OAI.QuarticPowerFree.hilbert_natDegree_eq_trdeg I
    (OAI.QuarticPowerFree.coordinateHilbert I)
    (OAI.QuarticPowerFree.coordinateHilbert_eventually I)
  have hnat : (OAI.QuarticPowerFree.coordinateHilbert I).natDegree = 0 := by
    exact_mod_cast hdim.trans htrdeg
  change OAI.QuarticPowerFree.affineDimension I = 0
  exact hnat
private theorem partitionPackages_system_succ (π : CutPath d) (k : ℕ) (hk : k < d) :
    π.system (k + 1) = π.system k ⊔ Ideal.span {π.cut ⟨k, hk⟩} := by
  classical
  let p := π.cut ⟨k, hk⟩
  have hset :
      {f | ∃ i : Fin d, i.val < k + 1 ∧ π.cut i = f} =
        {f | ∃ i : Fin d, i.val < k ∧ π.cut i = f} ∪ {p} := by
    ext f
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hik, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hi | hi
      · exact Or.inl ⟨i, hi, rfl⟩
      · right
        have hidx : i = ⟨k, hk⟩ := Fin.ext hi
        simpa [p, hidx]
    · rintro (⟨i, hik, rfl⟩ | rfl)
      · exact ⟨i, Nat.lt_succ_of_lt hik, rfl⟩
      · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, rfl⟩
  change Ideal.span {f | ∃ i : Fin d, i.val < k + 1 ∧ π.cut i = f} = _
  rw [hset, Ideal.span_union]
  rfl
theorem partition_isolation_carrier_witness (S : Finset (Pt d)) (E : Set (Poly d))
    (hisolate : MvPolynomial.zeroLocus ℂ (Ideal.span E) = toC '' (S : Set (Pt d)))
    (Z : AffineVariety d) (hZ : Z.IsIrreducible) (hdim : 0 < Z.dimension) :
    ∃ f ∈ E, f ∉ Z.ideal := by
  classical
  by_contra hbad
  push Not at hbad
  have hJZ : Ideal.span E ≤ Z.ideal := Ideal.span_le.mpr hbad
  have hpoints : Z.points ⊆ toC '' (S : Set (Pt d)) := by
    intro y hy
    change y ∈ MvPolynomial.zeroLocus ℂ Z.ideal at hy
    have hyJ : y ∈ MvPolynomial.zeroLocus ℂ (Ideal.span E) :=
      MvPolynomial.zeroLocus_anti_mono hJZ hy
    rw [hisolate] at hyJ
    exact hyJ
  have hinf : Finset.inf S (fun x => pointIdeal (toC x)) ≤ Z.ideal := by
    calc
      Finset.inf S (fun x => pointIdeal (toC x)) =
          MvPolynomial.vanishingIdeal ℂ (toC '' (S : Set (Pt d))) :=
        (partition_vanishingIdeal_toC_finset S).symm
      _ ≤ MvPolynomial.vanishingIdeal ℂ Z.points :=
        MvPolynomial.vanishingIdeal_anti_mono hpoints
      _ = Z.ideal := AffineVariety.vanishingIdeal_points Z
  obtain ⟨x, hxS, hxZ⟩ := hZ.inf_le'.mp hinf
  have hxMax : (pointIdeal (toC x)).IsMaximal := pointIdeal_isMaximal _
  have hZeq : Z.ideal = pointIdeal (toC x) :=
    hxMax.eq_of_le hZ.ne_top hxZ |>.symm
  have hZdim : Z.dimension = 0 := by
    change OAI.QuarticPowerFree.affineDimension Z.ideal = 0
    rw [hZeq]
    exact partition_pointIdeal_dimension (toC x)
  omega
theorem partition_prefix_pure (π : CutPath d) (j : ℕ) (hj : j ≤ d) (x : Point d)
    (hvan : ∀ i : Fin d, i.val < j → MvPolynomial.eval x (π.cut i) = 0)
    (hproper : ∀ i : Fin d, i.val < j →
      ∀ Z ∈ π.localCarriers i.val x, π.cut i ∉ Z.ideal) :
    ∀ Z ∈ π.localCarriers j x, Z.IsIrreducible ∧ Z.dimension = d - j := by
  classical
  have hmain : ∀ k, k ≤ j → ∀ Z ∈ π.localCarriers k x,
      Z.IsIrreducible ∧ Z.dimension = d - k := by
    intro k
    induction k with
    | zero =>
        intro hk Z hZ
        have hsys : π.system 0 = ⊥ := by simp [CutPath.system]
        have hZmin : Z.ideal ∈ (π.system 0).minimalPrimes := hZ.1
        rw [hsys] at hZmin
        have hZeq : Z.ideal = ⊥ := by
          rw [Ideal.minimalPrimes_eq_subsingleton_self] at hZmin
          simpa using hZmin
        refine ⟨?_, ?_⟩
        · change Z.ideal.IsPrime
          rw [hZeq]
          infer_instance
        · change OAI.QuarticPowerFree.affineDimension Z.ideal = d
          rw [hZeq]
          have hwhole := DistinctDistances.Bridges.affine_whole_dimension d
          change OAI.QuarticPowerFree.affineDimension
            ((⊥ : Ideal (Poly d)).radical) = d at hwhole
          rw [Ideal.radical_bot_of_isReduced] at hwhole
          exact hwhole
    | succ k ih =>
        intro hk Z hZ
        have hkd : k < d := by omega
        let i : Fin d := ⟨k, hkd⟩
        have hZmin : Z.ideal ∈ (π.system (k + 1)).minimalPrimes := hZ.1
        letI : Z.ideal.IsPrime := hZmin.isPrime
        have hprev : π.system k ≤ Z.ideal := by
          calc
            π.system k ≤ π.system k ⊔ Ideal.span {π.cut i} := le_sup_left
            _ = π.system (k + 1) := (partitionPackages_system_succ π k hkd).symm
            _ ≤ Z.ideal := hZmin.le
        obtain ⟨Q, hQ, hQZ⟩ := Ideal.exists_minimalPrimes_le hprev
        let Y : AffineVariety d := ⟨Q, hQ.isPrime.isRadical⟩
        have hxZ : x ∈ Z := hZ.2
        have hxY : x ∈ Y := by
          change x ∈ MvPolynomial.zeroLocus ℂ Q
          apply MvPolynomial.zeroLocus_anti_mono hQZ
          exact hxZ
        have hYlocal : Y ∈ π.localCarriers k x := by
          constructor
          · change Q ∈ (π.system k).minimalPrimes
            exact hQ
          · exact hxY
        have hdimY : Y.dimension = d - k := ih (by omega) Y hYlocal |>.2
        have hproperCut : π.cut i ∉ Q := by
          exact hproper i (by dsimp [i]; omega) Y hYlocal
        have hZcut : Z.ideal ∈
            (Q ⊔ Ideal.span {π.cut i}).minimalPrimes := by
          change Minimal (fun J : Ideal (Poly d) =>
            J.IsPrime ∧ Q ⊔ Ideal.span {π.cut i} ≤ J) Z.ideal
          refine ⟨⟨hZmin.isPrime, ?_⟩, ?_⟩
          · apply sup_le hQZ
            apply Ideal.span_le.mpr
            intro f hf
            have hfeq : f = π.cut i := by
              simpa only [Set.mem_singleton_iff] using hf
            have hcutmem : π.cut i ∈ π.system (k + 1) := by
              rw [partitionPackages_system_succ π k hkd]
              exact Ideal.mem_sup_right (Ideal.subset_span rfl)
            rw [hfeq]
            exact hZmin.le hcutmem
          · intro J hJ hJZ
            have hsystemJ : π.system (k + 1) ≤ J := by
              rw [partitionPackages_system_succ π k hkd]
              exact sup_le (hQ.le.trans (le_sup_left.trans hJ.2))
                (Ideal.span_le.mpr (by
                  intro f hf
                  have hfeq : f = π.cut i := by
                    simpa only [Set.mem_singleton_iff] using hf
                  rw [hfeq]
                  exact hJ.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))))
            exact hZmin.2 ⟨hJ.1, hsystemJ⟩ hJZ
        letI : Q.IsPrime := hQ.isPrime
        have hdimcut := OAI.QuarticPowerFree.proper_cut_component_dimension
          Q Z.ideal (π.cut i) hproperCut hZcut (by
            have hdimY' : OAI.QuarticPowerFree.affineDimension Q =
                (d - (k + 1)) + 1 := by
              change Y.dimension = (d - (k + 1)) + 1
              rw [hdimY]
              omega
            exact hdimY')
        refine ⟨hZmin.isPrime, ?_⟩
        change OAI.QuarticPowerFree.affineDimension Z.ideal = d - (k + 1)
        exact hdimcut
  intro Z hZ
  exact hmain j le_rfl Z hZ
private theorem partitionPackages_prefix_system_eq (π π' : CutPath d) (j : ℕ)
    (hcuts : ∀ i : Fin d, i.val < j → π.cut i = π'.cut i) :
    π.system j = π'.system j := by
  unfold CutPath.system
  congr 1
  ext f
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, (hcuts i hi).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, hcuts i hi⟩
private theorem partitionPackages_prefix_carriers_eq (π π' : CutPath d) (j : ℕ)
    (hcuts : ∀ i : Fin d, i.val < j → π.cut i = π'.cut i) (x : Point d) :
    π.localCarriers j x = π'.localCarriers j x := by
  unfold CutPath.localCarriers CutPath.IsCarrier
  rw [partitionPackages_prefix_system_eq π π' j hcuts]
private theorem partitionPackages_extend_prefix (π : CutPath d) (j : ℕ) (hj : j < d)
    (S T : Finset (Pt d)) (g : Poly d) (b : ℝ)
    (hcap : T ⊆ π.captured j S g)
    (hvan : ∀ x ∈ S, ∀ i : Fin d, i.val < j →
      MvPolynomial.eval (toC x) (π.cut i) = 0)
    (hproper : ∀ x ∈ S, ∀ i : Fin d, i.val < j →
      ∀ Z ∈ π.localCarriers i.val (toC x), π.cut i ∉ Z.ideal)
    (hmono : ∀ i k : Fin d, i.val < j → k.val < j → i ≤ k → π.time i ≤ π.time k)
    (hfinal : ∀ i : Fin d, i.val < j → π.time i ≤ b) :
    ∃ π' : CutPath d,
      (∀ i : Fin d, i.val < j → π'.cut i = π.cut i ∧ π'.time i = π.time i) ∧
      π'.cut ⟨j, hj⟩ = g ∧ π'.time ⟨j, hj⟩ = b ∧
      (∀ x ∈ T, ∀ i : Fin d, i.val < j + 1 →
        MvPolynomial.eval (toC x) (π'.cut i) = 0) ∧
      (∀ x ∈ T, ∀ i : Fin d, i.val < j + 1 →
        ∀ Z ∈ π'.localCarriers i.val (toC x), π'.cut i ∉ Z.ideal) ∧
      (∀ i k : Fin d, i.val < j + 1 → k.val < j + 1 → i ≤ k →
        π'.time i ≤ π'.time k) ∧
      ∀ i : Fin d, i.val < j + 1 → π'.time i ≤ b := by
  classical
  let index : Fin d := ⟨j, hj⟩
  let π' : CutPath d := ⟨Function.update π.cut index g, Function.update π.time index b⟩
  have hprefix : ∀ i : Fin d, i.val < j → π'.cut i = π.cut i ∧ π'.time i = π.time i := by
    intro i hi
    have hne : i ≠ index := by
      intro h
      have := congrArg Fin.val h
      dsimp [index] at this
      omega
    simp [π', hne]
  have hcut : π'.cut index = g := by simp [π']
  have htime : π'.time index = b := by simp [π']
  have hsys : ∀ k ≤ j, ∀ x : Point d, π'.localCarriers k x = π.localCarriers k x := by
    intro k hk x
    exact partitionPackages_prefix_carriers_eq π' π k
      (fun i hi => (hprefix i (by omega)).1) x
  have hpoint : ∀ x ∈ T, x ∈ S ∧ MvPolynomial.eval (toC x) g = 0 ∧
      ∀ Z ∈ π.localCarriers j (toC x), g ∉ Z.ideal := by
    intro x hx
    exact Finset.mem_filter.mp (hcap hx)
  refine ⟨π', hprefix, hcut, htime, ?_, ?_, ?_, ?_⟩
  · intro x hx i hi
    by_cases hij : i.val < j
    · rw [(hprefix i hij).1]
      exact hvan x (hpoint x hx).1 i hij
    · have hieq : i = index := Fin.ext (by dsimp [index]; omega)
      rw [hieq, hcut]
      exact (hpoint x hx).2.1
  · intro x hx i hi Z hZ
    by_cases hij : i.val < j
    · rw [(hprefix i hij).1]
      exact hproper x (hpoint x hx).1 i hij Z ((hsys i.val (by omega) (toC x)) ▸ hZ)
    · have hieq : i = index := Fin.ext (by dsimp [index]; omega)
      rw [hieq, hcut]
      have hZj : Z ∈ π.localCarriers j (toC x) := by
        rw [hieq] at hZ
        exact (hsys j le_rfl (toC x)) ▸ hZ
      exact (hpoint x hx).2.2 Z hZj
  · intro i k hi hk hik
    by_cases hkj : k.val < j
    · have hij : i.val < j := by change i.val ≤ k.val at hik; omega
      rw [(hprefix i hij).2, (hprefix k hkj).2]
      exact hmono i k hij hkj hik
    · have hkeq : k = index := Fin.ext (by dsimp [index]; omega)
      rw [hkeq, htime]
      by_cases hij : i.val < j
      · rw [(hprefix i hij).2]
        exact hfinal i hij
      · have hieq : i = index := Fin.ext (by dsimp [index]; omega)
        rw [hieq, htime]
  · intro i hi
    by_cases hij : i.val < j
    · rw [(hprefix i hij).2]
      exact hfinal i hij
    · have hieq : i = index := Fin.ext (by dsimp [index]; omega)
      rw [hieq, htime]
theorem partition_finish_prefix (S S₀ : Finset (Pt d)) (hsubset : S ⊆ S₀)
    (E : Set (Poly d)) (L : ℕ)
    (hdegree : ∀ f ∈ E, f.totalDegree ≤ L)
    (hisolate : MvPolynomial.zeroLocus ℂ (Ideal.span E) = toC '' (S₀ : Set (Pt d)))
    (π : CutPath d) (j : ℕ) (hj : j ≤ d) (b : ℝ)
    (hvan : ∀ x ∈ S, ∀ i : Fin d, i.val < j →
      MvPolynomial.eval (toC x) (π.cut i) = 0)
    (hproper : ∀ x ∈ S, ∀ i : Fin d, i.val < j →
      ∀ Z ∈ π.localCarriers i.val (toC x), π.cut i ∉ Z.ideal)
    (hmono : ∀ i k : Fin d, i.val < j → k.val < j → i ≤ k → π.time i ≤ π.time k)
    (hfinal : ∀ i : Fin d, i.val < j → π.time i ≤ b) :
    ∃ π' : CutPath d,
      (∀ i : Fin d, i.val < j → π'.cut i = π.cut i ∧ π'.time i = π.time i) ∧
      (∀ i : Fin d, j ≤ i.val → (π'.cut i).totalDegree ≤ L ∧ π'.time i = b) ∧
      Monotone π'.time ∧
    (∀ x ∈ S, ∀ i, MvPolynomial.eval (toC x) (π'.cut i) = 0) ∧
      ∀ x ∈ S, π'.ProperAt (toC x) := by
  classical
  have hEvan : ∀ x ∈ S, ∀ f ∈ E, MvPolynomial.eval (toC x) f = 0 := by
    intro x hx f hf
    have hxS₀ : x ∈ S₀ := hsubset hx
    have hxzero : toC x ∈ MvPolynomial.zeroLocus ℂ (Ideal.span E) := by
      rw [hisolate]
      exact ⟨x, hxS₀, rfl⟩
    rw [MvPolynomial.zeroLocus_span] at hxzero
    exact hxzero f hf
  have hbuild : ∀ n, ∀ k, d - k = n → j ≤ k → k ≤ d →
      ∀ ρ : CutPath d,
        (∀ i : Fin d, i.val < j →
          ρ.cut i = π.cut i ∧ ρ.time i = π.time i) →
        (∀ i : Fin d, j ≤ i.val → i.val < k →
          (ρ.cut i).totalDegree ≤ L ∧ ρ.time i = b) →
        (∀ x ∈ S, ∀ i : Fin d, i.val < k →
          MvPolynomial.eval (toC x) (ρ.cut i) = 0) →
        (∀ x ∈ S, ∀ i : Fin d, i.val < k →
          ∀ Z ∈ ρ.localCarriers i.val (toC x), ρ.cut i ∉ Z.ideal) →
        (∀ i l : Fin d, i.val < k → l.val < k → i ≤ l →
          ρ.time i ≤ ρ.time l) →
        (∀ i : Fin d, i.val < k → ρ.time i ≤ b) →
        ∃ ρ' : CutPath d,
          (∀ i : Fin d, i.val < j →
            ρ'.cut i = π.cut i ∧ ρ'.time i = π.time i) ∧
          (∀ i : Fin d, j ≤ i.val →
            (ρ'.cut i).totalDegree ≤ L ∧ ρ'.time i = b) ∧
          Monotone ρ'.time ∧
          (∀ x ∈ S, ∀ i, MvPolynomial.eval (toC x) (ρ'.cut i) = 0) ∧
          ∀ x ∈ S, ρ'.ProperAt (toC x) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro k hrem hjk hkd ρ hprefix hfilled hvan hproper hmono htime
      by_cases hk : k = d
      · subst k
        refine ⟨ρ, hprefix, ?_, ?_, ?_, ?_⟩
        · intro i hi
          exact hfilled i hi i.isLt
        · intro i l hil
          exact hmono i l i.isLt l.isLt hil
        · intro x hx i
          exact hvan x hx i i.isLt
        · intro x hx
          intro i Z hZ
          exact hproper x hx i i.isLt Z hZ
      · have hklt : k < d := by omega
        let i : Fin d := ⟨k, hklt⟩
        have hpure : ∀ x ∈ S, ∀ Z ∈ ρ.localCarriers k (toC x),
            Z.IsIrreducible ∧ Z.dimension = d - k := by
          intro x hx
          exact partition_prefix_pure ρ k (by omega) (toC x)
            (hvan x hx) (hproper x hx)
        let carriers : Finset (AffineVariety d) := by
          let I : Ideal (Poly d) := ρ.system k
          letI : Fintype {Q : Ideal (Poly d) // Q ∈ I.minimalPrimes} :=
            (Ideal.finite_minimalPrimes_of_isNoetherianRing (Poly d) I).fintype
          exact (Finset.univ.image
              (fun Q : {Q : Ideal (Poly d) // Q ∈ I.minimalPrimes} =>
                (⟨Q.1, Q.2.isPrime.isRadical⟩ : AffineVariety d))).filter
            (fun Z => ∃ x ∈ S, Z ∈ ρ.localCarriers k (toC x))
        have hcarriers : ∀ Z ∈ carriers,
            ∃ f ∈ E, f ∉ Z.ideal := by
          intro Z hZ
          have hZ' : ∃ x ∈ S, Z ∈ ρ.localCarriers k (toC x) := by
            simpa [carriers] using (Finset.mem_filter.mp hZ).2
          obtain ⟨x, hx, hZx⟩ := hZ'
          have hp := hpure x hx Z hZx
          have hdim : 0 < Z.dimension := by
            rw [hp.2]
            omega
          exact partition_isolation_carrier_witness S₀ E hisolate Z hp.1 hdim
        obtain ⟨g, hgdegree, hgspan, hgproper, hgvan⟩ :=
          partition_generic_finishing_cut E L hdegree carriers hcarriers
        have hcap : S ⊆ ρ.captured k S g := by
          intro x hx
          apply Finset.mem_filter.mpr
          refine ⟨hx, hgvan (toC x) (fun f hf => hEvan x hx f hf), ?_⟩
          intro Z hZ
          apply hgproper
          have hZmin : Z.ideal ∈ (ρ.system k).minimalPrimes := hZ.1
          let I : Ideal (Poly d) := ρ.system k
          letI : Fintype {Q : Ideal (Poly d) // Q ∈ I.minimalPrimes} :=
            (Ideal.finite_minimalPrimes_of_isNoetherianRing (Poly d) I).fintype
          apply Finset.mem_filter.mpr
          refine ⟨?_, ⟨x, hx, hZ⟩⟩
          apply Finset.mem_image.mpr
          refine ⟨⟨Z.ideal, ?_⟩, Finset.mem_univ _, ?_⟩
          · simpa [I] using hZmin
          · apply AffineVariety.ext
            rfl
        obtain ⟨ρ', hstepPrefix, hcut, hcutTime, hstepVan, hstepProper,
          hstepMono, hstepTime⟩ :=
          partitionPackages_extend_prefix ρ k hklt S S g b hcap hvan hproper hmono htime
        have hprefix' : ∀ q : Fin d, q.val < j →
            ρ'.cut q = π.cut q ∧ ρ'.time q = π.time q := by
          intro q hq
          have hqk : q.val < k := by omega
          obtain ⟨hcutq, htimeq⟩ := hstepPrefix q hqk
          obtain ⟨hcutOrig, htimeOrig⟩ := hprefix q hq
          exact ⟨hcutq.trans hcutOrig, htimeq.trans htimeOrig⟩
        have hfilled' : ∀ q : Fin d, j ≤ q.val → q.val < k + 1 →
            (ρ'.cut q).totalDegree ≤ L ∧ ρ'.time q = b := by
          intro q hqj hq
          by_cases hqk : q.val < k
          · rw [(hstepPrefix q hqk).1, (hstepPrefix q hqk).2]
            exact hfilled q hqj hqk
          · have hqi : q = i := Fin.ext (by dsimp [i]; omega)
            subst q
            rw [hcut, hcutTime]
            exact ⟨hgdegree, rfl⟩
        have hsmall : d - (k + 1) < n := by omega
        exact ih (d - (k + 1)) hsmall (k + 1) rfl (by omega) (by omega)
          ρ' hprefix' hfilled' hstepVan hstepProper hstepMono hstepTime
  obtain ⟨π', hprefix', hfilled', hmono', hvan', hproper'⟩ :=
    hbuild (d - j) j rfl le_rfl hj π
      (by intro i hi; exact ⟨rfl, rfl⟩)
      (by intro i hij hi; omega)
      hvan hproper hmono hfinal
  exact ⟨π', hprefix', hfilled', hmono', hvan', hproper'⟩
theorem partition_threshold_hierarchy (K : ℕ) (u : ℝ) (hu : 0 < u) :
    ∃ a : Fin K → ℝ,
      (∀ i, u ≤ a i) ∧
      (∀ i, (∑ k ∈ Finset.univ.filter (fun k : Fin K => i < k), a k) ≤ a i / 9) ∧
      (∑ i, a i) ≤ u * (10 : ℝ) ^ K := by
  classical
  let a : Fin K → ℝ := fun i => u * (10 : ℝ) ^ i.rev.val
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i
    have hp : (1 : ℝ) ≤ (10 : ℝ) ^ i.rev.val := one_le_pow₀ (by norm_num)
    exact le_mul_of_one_le_right hu.le hp
  · intro i
    let n := i.rev.val
    have hsum :
        (∑ k ∈ Finset.univ.filter (fun k : Fin K => i < k),
            (10 : ℝ) ^ k.rev.val) =
          ∑ r ∈ Finset.range n, (10 : ℝ) ^ r := by
      refine Finset.sum_bij (fun k _ => k.rev.val) ?_ ?_ ?_ ?_
      · intro k hk
        have hik : i < k := (Finset.mem_filter.mp hk).2
        exact Finset.mem_range.mpr (Fin.rev_strictAnti hik)
      · intro k₁ hk₁ k₂ hk₂ h
        have hrev : k₁.rev = k₂.rev := Fin.ext h
        exact Fin.rev_injective hrev
      · intro r hr
        have hrK : r < K := (Finset.mem_range.mp hr).trans i.rev.isLt
        let rFin : Fin K := ⟨r, hrK⟩
        let k : Fin K := Fin.rev rFin
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · apply Fin.lt_rev_iff.mpr
          exact Fin.lt_def.mpr (Finset.mem_range.mp hr)
        · simp [k, rFin]
      · intro k hk
        rfl
    have hgeom :
        (∑ r ∈ Finset.range n, (10 : ℝ) ^ r) = ((10 : ℝ) ^ n - 1) / 9 := by
      rw [geom_sum_eq (by norm_num : (10 : ℝ) ≠ 1)]
      norm_num
    have hpow : (0 : ℝ) < (10 : ℝ) ^ n := pow_pos (by norm_num) n
    have hgeom_le :
        (∑ r ∈ Finset.range n, (10 : ℝ) ^ r) ≤ (10 : ℝ) ^ n / 9 := by
      rw [hgeom]
      nlinarith
    calc
      (∑ k ∈ Finset.univ.filter (fun k : Fin K => i < k), a k) =
          u * ∑ r ∈ Finset.range n, (10 : ℝ) ^ r := by
        simp only [a]
        rw [← Finset.mul_sum, hsum]
      _ ≤ u * ((10 : ℝ) ^ n / 9) := mul_le_mul_of_nonneg_left hgeom_le hu.le
      _ = a i / 9 := by simp [a, n]; ring
  · have hrev :
        (∑ i : Fin K, (10 : ℝ) ^ i.rev.val) =
          ∑ i : Fin K, (10 : ℝ) ^ i.val := by
      exact Fintype.sum_bijective (fun i : Fin K => i.rev) Fin.rev_bijective _ _
        (fun i => rfl)
    have hrange :
        (∑ i : Fin K, (10 : ℝ) ^ i.val) =
          ∑ r ∈ Finset.range K, (10 : ℝ) ^ r :=
      Fin.sum_univ_eq_sum_range (fun r => (10 : ℝ) ^ r) K
    have hgeom :
        (∑ r ∈ Finset.range K, (10 : ℝ) ^ r) = ((10 : ℝ) ^ K - 1) / 9 := by
      rw [geom_sum_eq (by norm_num : (10 : ℝ) ≠ 1)]
      norm_num
    have hfrac : ((10 : ℝ) ^ K - 1) / 9 ≤ (10 : ℝ) ^ K := by
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 10 by norm_num) K]
    calc
      (∑ i, a i) = u * ∑ i : Fin K, (10 : ℝ) ^ i.rev.val := by
        simp only [a]
        rw [← Finset.mul_sum]
      _ = u * ∑ r ∈ Finset.range K, (10 : ℝ) ^ r := by rw [hrev, hrange]
      _ = u * (((10 : ℝ) ^ K - 1) / 9) := by rw [hgeom]
      _ ≤ u * (10 : ℝ) ^ K := mul_le_mul_of_nonneg_left hfrac hu.le
end
end DistinctDistances.TrackD
end

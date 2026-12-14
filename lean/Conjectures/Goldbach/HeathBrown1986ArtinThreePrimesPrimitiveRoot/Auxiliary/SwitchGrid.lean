import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SwitchOrder

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/SwitchGrid.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Rectangular decomposition of the switched sieve

Each prime factor lies in exactly one interval bounded by consecutive
powers of 1.0001. Keep every box whose top corner is in the slightly
enlarged region. This covers the whole original region because the
cube of the spacing ratio is less than 1.001.
-/

noncomputable section
namespace HBFixedSieve

def switchRatio : ℝ := 10001 / 10000

theorem switchRatio_gt_one : 1 < switchRatio := by norm_num [switchRatio]

private theorem switchRatio_pos : 0 < switchRatio := zero_lt_one.trans switchRatio_gt_one

def switchSteps (H : ℕ) : ℕ := ⌈Real.log H / Real.log switchRatio⌉₊

def switchLeft (H i : ℕ) : ℕ :=
  max ⌈(H : ℝ) ^ ((1 : ℝ) / 4)⌉₊ (⌊switchRatio ^ i⌋₊ + 1)

def switchRight (i : ℕ) : ℕ := ⌊switchRatio ^ (i + 1)⌋₊

theorem le_switchLeft (H i : ℕ) :
    (H : ℝ) ^ ((1 : ℝ) / 4) ≤ switchLeft H i :=
  Nat.ceil_le.mp (le_max_left _ _)

private theorem switch_bin {H n : ℕ} (hn : 1 < n) (hH : n ≤ H)
    (hrough : (H : ℝ) ^ ((1 : ℝ) / 4) ≤ n) :
    ∃ i ∈ Finset.range (switchSteps H), n ∈ Finset.Icc (switchLeft H i) (switchRight i) := by
  have h1 : (1 : ℝ) < n := by exact_mod_cast hn
  have h2 : (n : ℝ) ≤ H := by exact_mod_cast hH
  have h3 : (n : ℝ) ≤ switchRatio ^ switchSteps H := by
    apply h2.trans
    apply (Real.log_le_log_iff (zero_lt_one.trans (h1.trans_le h2))
      (pow_pos switchRatio_pos _)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ (Real.log_pos switchRatio_gt_one)).mp (Nat.le_ceil _)
  generalize switchSteps H = k at h3 ⊢
  induction k with
  | zero => simp only [pow_zero] at h3; exact (h1.not_ge h3).elim
  | succ k ih =>
    rcases le_or_gt (n : ℝ) (switchRatio ^ k) with h|h
    · obtain ⟨i, hi, hi'⟩ := ih h
      exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)), hi'⟩
    · exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), Finset.mem_Icc.mpr
        ⟨max_le (Nat.ceil_le.mpr hrough)
          ((Nat.floor_lt (pow_pos switchRatio_pos k).le).mpr h), Nat.le_floor h3⟩⟩

private theorem switch_bin_lt {H i n : ℕ} (h : n ∈ Finset.Icc (switchLeft H i) (switchRight i)) :
    switchRatio ^ i < (n : ℝ) :=
  (Nat.floor_lt (pow_pos switchRatio_pos i).le).mp
    ((le_max_right _ _).trans (Finset.mem_Icc.mp h).1)

private theorem switch_bin_width {H i n : ℕ}
    (h : n ∈ Finset.Icc (switchLeft H i) (switchRight i)) :
    (switchRight i : ℝ) ≤ switchRatio * n := by
  refine (Nat.floor_le (pow_pos switchRatio_pos (i + 1)).le).trans ?_
  rw [pow_succ', mul_le_mul_iff_right₀ switchRatio_pos]
  exact (switch_bin_lt h).le

private theorem switch_bin_unique {H i j n : ℕ}
    (hi : n ∈ Finset.Icc (switchLeft H i) (switchRight i))
    (hj : n ∈ Finset.Icc (switchLeft H j) (switchRight j)) : i = j := by
  have h {a b : ℕ} (ha : n ∈ Finset.Icc (switchLeft H a) (switchRight a))
      (hb : n ∈ Finset.Icc (switchLeft H b) (switchRight b)) : b ≤ a := by
    by_contra! hlt
    have hle : (n : ℝ) ≤ switchRatio ^ (a + 1) :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp ha).2).trans
        (Nat.floor_le (pow_pos switchRatio_pos _).le)
    exact (switch_bin_lt hb).not_ge (hle.trans (pow_le_pow_right₀ switchRatio_gt_one.le hlt))
  exact le_antisymm (h hj hi) (h hi hj)

def switchGrid (H : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let r := Finset.range (switchSteps H)
  (r ×ˢ (r ×ˢ r)).filter fun i =>
    ((switchRight i.1 * switchRight i.2.1 * switchRight i.2.2 : ℕ) : ℝ) ≤
      (1001 / 1000 : ℝ) * H / 4

def switchCell (H : ℕ) (i : ℕ × ℕ × ℕ) : Finset (ℕ × ℕ × ℕ) :=
  switchBox (switchLeft H i.1) (switchRight i.1) (switchLeft H i.2.1) (switchRight i.2.1)
    (switchLeft H i.2.2) (switchRight i.2.2)

theorem switchGrid_card (H : ℕ) : ((switchGrid H).card : ℝ) ≤ (switchSteps H : ℝ) ^ 3 := by
  unfold switchGrid
  refine (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans ?_
  rw [Finset.card_product, Finset.card_product, Finset.card_range, Nat.cast_mul, Nat.cast_mul]
  exact le_of_eq (by ring)

private theorem switchGrid_top {H : ℕ} {i : ℕ × ℕ × ℕ} (hi : i ∈ switchGrid H) :
    ((switchRight i.1 * switchRight i.2.1 * switchRight i.2.2 : ℕ) : ℝ) ≤
      (1001 / 1000 : ℝ) * H / 4 :=
  (Finset.mem_filter.mp hi).2

theorem switchGrid_prod {H : ℕ} {i : ℕ × ℕ × ℕ} (hi : i ∈ switchGrid H) :
    switchRight i.1 * switchRight i.2.1 * switchRight i.2.2 ≤ 2 * H := by
  exact_mod_cast (switchGrid_top hi).trans (show (1001 / 1000 : ℝ) * H / 4 ≤ 2 * H by
    linarith [Nat.cast_nonneg (α := ℝ) H])

private theorem switchCell_subset {H : ℕ} {i : ℕ × ℕ × ℕ} (hi : i ∈ switchGrid H) :
    switchCell H i ⊆ tripleSet H := by
  rintro ⟨a,b,c⟩ h
  simp only [switchCell, switchBox, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at h
  obtain ⟨⟨⟨ha,ha'⟩, hpa⟩, ⟨⟨hb,hb'⟩, hpb⟩, ⟨hc,hc'⟩, hpc⟩ := h
  refine mem_tripleSet.mpr ⟨hpa, hpb, hpc, (le_switchLeft _ _).trans (Nat.cast_le.mpr ha),
    (le_switchLeft _ _).trans (Nat.cast_le.mpr hb), (le_switchLeft _ _).trans (Nat.cast_le.mpr hc),
    (Nat.cast_le.mpr (Nat.mul_le_mul (Nat.mul_le_mul ha' hb') hc')).trans (switchGrid_top hi)⟩

private theorem switchCell_disjoint (H : ℕ) :
    (↑(switchGrid H) : Set (ℕ × ℕ × ℕ)).PairwiseDisjoint (switchCell H) := by
  rintro ⟨i,j,k⟩ _ ⟨x,y,z⟩ _ hne
  apply Finset.disjoint_left.mpr
  rintro ⟨a,b,c⟩ h h'
  simp only [switchCell, switchBox, Finset.mem_product, Finset.mem_filter] at h h'
  exact hne (Prod.ext (switch_bin_unique h.1.1 h'.1.1)
    (Prod.ext (switch_bin_unique h.2.1.1 h'.2.1.1) (switch_bin_unique h.2.2.1 h'.2.2.1)))

theorem switchCell_sum (H : ℕ) :
    ∑ i ∈ switchGrid H, ((switchCell H i).card : ℝ) ≤ ((tripleSet H).card : ℝ) := by
  rw [← Nat.cast_sum, ← Finset.card_biUnion (switchCell_disjoint H)]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro t ht
  obtain ⟨i, hi, ht⟩ := Finset.mem_biUnion.mp ht
  exact switchCell_subset hi ht

def switchSifted (H : ℕ) (S : Finset (ℕ × ℕ × ℕ)) : Finset (ℕ × ℕ × ℕ) :=
  (S.filter fun t => switchProd t % 30 = 13).filter fun t =>
    (4 * switchProd t + 1).Prime ∧ (H : ℝ) ^ ((1 : ℝ) / 4) ≤ ((4 * switchProd t + 1 : ℕ) : ℝ)

private theorem switchGrid_mem {H i j k a b c : ℕ}
    (hi : i ∈ Finset.range (switchSteps H)) (hj : j ∈ Finset.range (switchSteps H))
    (hk : k ∈ Finset.range (switchSteps H)) (ha : a ∈ Finset.Icc (switchLeft H i) (switchRight i))
    (hb : b ∈ Finset.Icc (switchLeft H j) (switchRight j))
    (hc : c ∈ Finset.Icc (switchLeft H k) (switchRight k)) (hle : 4 * (a * b * c) ≤ H) :
    (i, j, k) ∈ switchGrid H := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, Finset.mem_product.mpr ⟨hj,hk⟩⟩, ?_⟩
  change ((switchRight i * switchRight j * switchRight k : ℕ) : ℝ) ≤ _
  have hsize : (a : ℝ) * b * c ≤ (H : ℝ) / 4 := by
    rw [le_div_iff₀' (by norm_num : (0 : ℝ) < 4)]
    exact_mod_cast hle
  have hr : 0 < switchRatio := switchRatio_pos
  rw [Nat.cast_mul, Nat.cast_mul]
  calc
    _ ≤ (switchRatio * a) * (switchRatio * b) * (switchRatio * c) := by
      gcongr
      · exact switch_bin_width ha
      · exact switch_bin_width hb
      · exact switch_bin_width hc
    _ = switchRatio ^ 3 * ((a : ℝ) * b * c) := by ring
    _ ≤ 1001 / 1000 * ((H : ℝ) / 4) := by
      gcongr
      norm_num [switchRatio]
    _ = _ := by ring

private theorem switchedTriples_covered (H : ℕ) :
    switchedTriples H ⊆ (switchGrid H).biUnion (fun i => switchSifted H (switchCell H i)) := by
  rintro ⟨a,b,c⟩ h
  obtain ⟨ht, hmod, hp, hlt⟩ := Finset.mem_filter.mp h
  have hH := (Finset.mem_filter.mp ht).1
  simp only [Finset.mem_product, Finset.mem_Icc] at hH
  obtain ⟨ha,hb,hc,ha',hb',hc',_⟩ := mem_tripleSet.mp ht
  obtain ⟨i,hi,hi'⟩ := switch_bin ha.one_lt hH.1.2 ha'
  obtain ⟨j,hj,hj'⟩ := switch_bin hb.one_lt hH.2.1.2 hb'
  obtain ⟨k,hk,hk'⟩ := switch_bin hc.one_lt hH.2.2.2 hc'
  change 4 * (a * b * c) + 1 < H at hlt
  refine Finset.mem_biUnion.mpr ⟨(i,j,k), switchGrid_mem hi hj hk hi' hj' hk' (by omega),
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hmod⟩, hp, ha'.trans (Nat.cast_le.mpr ?_)⟩⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hi',ha⟩, Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hj',hb⟩, Finset.mem_filter.mpr ⟨hk',hc⟩⟩⟩
  · change a ≤ 4 * (a * b * c) + 1
    have hle : a ≤ a * b * c :=
      (Nat.le_mul_of_pos_right a hb.pos).trans (Nat.le_mul_of_pos_right _ hc.pos)
    omega

theorem switchedTriples_le_sum (H : ℕ) :
    ((switchedTriples H).card : ℝ) ≤
      ∑ i ∈ switchGrid H, ((switchSifted H (switchCell H i)).card : ℝ) := by
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr ((Finset.card_le_card (switchedTriples_covered H)).trans
    Finset.card_biUnion_le)

end HBFixedSieve

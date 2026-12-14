import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.BasicSetup
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.CongruenceDensity
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.TypeIEstimate
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.BoxSmoothSequence
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.BoxRoughTypeI
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughPairsEquidistribution

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

section PiecewisePartition

/-- Left endpoint (exclusive) of the j-th subinterval partitioning `[boxP1 X, boxP2 X]` into `H` pieces. -/
noncomputable def subLeft (X H j : ℕ) : ℕ :=
  (boxP1 X - 1) + j * (boxP2 X - (boxP1 X - 1)) / H

/-- Right endpoint (inclusive) of the j-th subinterval partitioning `[boxP1 X, boxP2 X]` into `H` pieces. -/
noncomputable def subRight (X H j : ℕ) : ℕ :=
  (boxP1 X - 1) + (j + 1) * (boxP2 X - (boxP1 X - 1)) / H

/-- Primes in the j-th subinterval `(subLeft X H j, subRight X H j]`. -/
noncomputable def subPrimes (X H j : ℕ) : Finset ℕ := by
  letI := Classical.propDecidable
  exact (Finset.Icc (subLeft X H j + 1) (subRight X H j)).filter Nat.Prime

/-- `z0`-rough integers in the j-th subinterval `(subLeft X H j, subRight X H j]`. -/
noncomputable def subRoughs (X z₀ H j : ℕ) : Finset ℕ :=
  roughInterval (subLeft X H j) (subRight X H j) z₀

lemma subLeft_le_subRight (X H j : ℕ) : subLeft X H j ≤ subRight X H j := by
  unfold subLeft subRight
  apply Nat.add_le_add_left
  apply Nat.div_le_div_right
  exact Nat.mul_le_mul_right _ (Nat.le_succ j)

lemma subRight_eq_subLeft_succ (X H j : ℕ) : subRight X H j = subLeft X H (j + 1) := rfl

lemma subLeft_mono {X H j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : subLeft X H j₁ ≤ subLeft X H j₂ := by
  unfold subLeft
  apply Nat.add_le_add_left
  apply Nat.div_le_div_right
  exact Nat.mul_le_mul_right _ h

lemma subLeft_zero (X H : ℕ) : subLeft X H 0 = boxP1 X - 1 := by
  simp [subLeft]

lemma subRight_last {X H : ℕ} (hX : 100000 ≤ X) (hH : 1 ≤ H) :
    subRight X H (H - 1) = boxP2 X := by
  have hpar := box_params_ge hX
  unfold subRight
  have h1 : H - 1 + 1 = H := by omega
  rw [h1, Nat.mul_div_cancel_left _ (by omega : 0 < H)]
  omega

lemma subRight_le_boxP2 {X H j : ℕ} (hX : 100000 ≤ X) (hH : 1 ≤ H) (hj : j < H) :
    subRight X H j ≤ boxP2 X := by
  have h1 : subRight X H j ≤ subRight X H (H - 1) := by
    unfold subRight
    apply Nat.add_le_add_left
    apply Nat.div_le_div_right
    exact Nat.mul_le_mul_right _ (by omega)
  exact h1.trans (subRight_last hX hH).le

lemma boxP1_le_subLeft_add_one {X H j : ℕ} (hX : 100000 ≤ X) :
    boxP1 X ≤ subLeft X H j + 1 := by
  have hP1 := (box_params_ge hX).1
  unfold subLeft
  have h0 : 0 ≤ j * (boxP2 X - (boxP1 X - 1)) / H := Nat.zero_le _
  omega

lemma subRight_sub_subLeft_le {X H j : ℕ} (hH : 1 ≤ H) :
    subRight X H j - subLeft X H j ≤ (boxP2 X - (boxP1 X - 1)) / H + 1 := by
  unfold subLeft subRight
  set L := boxP2 X - (boxP1 X - 1)
  have h1 : (j + 1) * L = j * L + L := by ring
  have h2 : (j * L + L) / H ≤ j * L / H + L / H + 1 := by
    have ha := Nat.div_add_mod (j * L) H
    have hb := Nat.div_add_mod L H
    have hma := Nat.mod_lt (j * L) (by omega : 0 < H)
    have hmb := Nat.mod_lt L (by omega : 0 < H)
    have hlt : j * L + L < (j * L / H + L / H + 2) * H := by
      have : (j * L / H + L / H + 2) * H = H * (j * L / H) + H * (L / H) + 2 * H := by ring
      omega
    have hdiv : (j * L + L) / H < j * L / H + L / H + 2 :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < H)).mpr hlt
    omega
  have h0 : j * L / H ≤ (j * L + L) / H := Nat.div_le_div_right (Nat.le_add_right _ _)
  rw [h1, Nat.add_sub_add_left]
  omega

lemma subInterval_biUnion_eq {X H : ℕ} (hX : 100000 ≤ X) (hH : 1 ≤ H) :
    (Finset.range H).biUnion (fun j => Finset.Icc (subLeft X H j + 1) (subRight X H j)) =
      Finset.Icc (boxP1 X) (boxP2 X) := by
  have hpar := box_params_ge hX
  ext b
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨j, hj, hb1, hb2⟩
    exact ⟨le_trans (boxP1_le_subLeft_add_one hX) hb1,
      hb2.trans (subRight_le_boxP2 hX hH hj)⟩
  · rintro ⟨hb1, hb2⟩
    -- Find largest j < H with subLeft X H j < b
    have hex : ∃ j < H, subLeft X H j < b := ⟨0, by omega, by rw [subLeft_zero]; omega⟩
    let S := (Finset.range H).filter (fun j => subLeft X H j < b)
    have hS : S.Nonempty := by
      rcases hex with ⟨j, hj, hlt⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hlt⟩⟩
    let j := S.max' hS
    have hj_mem : j ∈ S := Finset.max'_mem S hS
    have hj_lt : j < H := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
    have hj_left : subLeft X H j < b := (Finset.mem_filter.mp hj_mem).2
    refine ⟨j, hj_lt, by omega, ?_⟩
    by_cases hlast : j + 1 = H
    · have : j = H - 1 := by omega
      rw [this, subRight_last hX hH]; exact hb2
    · have hj1_lt : j + 1 < H := by omega
      by_contra hgt
      have hmem1 : j + 1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hj1_lt, by rw [← subRight_eq_subLeft_succ]; omega⟩
      have hle := Finset.le_max' S (j + 1) hmem1
      omega

lemma subInterval_pairwiseDisjoint (X H : ℕ) :
    Set.PairwiseDisjoint ((Finset.range H) : Set ℕ)
      (fun j => Finset.Icc (subLeft X H j + 1) (subRight X H j)) := by
  intro j₁ _ j₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro b hb1 hb2
  simp only [Finset.mem_Icc] at hb1 hb2
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : subRight X H j₁ ≤ subLeft X H j₂ := by
      rw [subRight_eq_subLeft_succ]; exact subLeft_mono (by omega)
    omega
  · have h1 : subRight X H j₂ ≤ subLeft X H j₁ := by
      rw [subRight_eq_subLeft_succ]; exact subLeft_mono (by omega)
    omega

lemma subPrimes_subset_subRoughs {X z₀ H j : ℕ} (hX : 100000 ≤ X) (hz : z₀ ≤ boxP1 X) :
    subPrimes X H j ⊆ subRoughs X z₀ H j := by
  intro p hp
  unfold subPrimes at hp
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp
  rw [subRoughs, mem_roughInterval_iff]
  refine ⟨hp.1.1, hp.1.2, fun q hq hqz hqp => ?_⟩
  have hp_ge : boxP1 X ≤ p := le_trans (boxP1_le_subLeft_add_one hX) hp.1.1
  rcases (Nat.prime_dvd_prime_iff_eq hq hp.2).mp hqp with rfl
  omega

lemma subPrimes_pairwiseDisjoint (X H : ℕ) :
    Set.PairwiseDisjoint ((Finset.range H) : Set ℕ) (subPrimes X H) := by
  intro j₁ hj₁ j₂ hj₂ hne
  exact (subInterval_pairwiseDisjoint X H hj₁ hj₂ hne).mono
    (fun p hp => by unfold subPrimes at hp; simp only [Finset.mem_filter] at hp; exact hp.1)
    (fun p hp => by unfold subPrimes at hp; simp only [Finset.mem_filter] at hp; exact hp.1)

lemma subRoughs_pairwiseDisjoint (X z₀ H : ℕ) :
    Set.PairwiseDisjoint ((Finset.range H) : Set ℕ) (subRoughs X z₀ H) := by
  intro j₁ hj₁ j₂ hj₂ hne
  exact (subInterval_pairwiseDisjoint X H hj₁ hj₂ hne).mono
    (by unfold subRoughs roughInterval; exact Finset.filter_subset _ _)
    (by unfold subRoughs roughInterval; exact Finset.filter_subset _ _)

lemma biUnion_subPrimes_eq {X H : ℕ} (hX : 100000 ≤ X) (hH : 1 ≤ H) :
    (Finset.range H).biUnion (subPrimes X H) = boxPrimes X := by
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_boxPrimes_iff]
  have hI := congrArg (fun S => p ∈ S) (subInterval_biUnion_eq hX hH)
  simp only [Finset.mem_biUnion, Finset.mem_range] at hI
  constructor
  · rintro ⟨j, hj, hp⟩
    unfold subPrimes at hp
    simp only [Finset.mem_filter] at hp
    exact ⟨hI.mp ⟨j, hj, hp.1⟩, hp.2⟩
  · rintro ⟨hpI, hpp⟩
    rcases hI.mpr hpI with ⟨j, hj, hpj⟩
    refine ⟨j, hj, ?_⟩
    unfold subPrimes
    simp only [Finset.mem_filter]
    exact ⟨hpj, hpp⟩

lemma biUnion_subRoughs_eq {X z₀ H : ℕ} (hX : 100000 ≤ X) (hH : 1 ≤ H) :
    (Finset.range H).biUnion (subRoughs X z₀ H) = boxRoughs X z₀ := by
  ext b
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_boxRoughs_iff]
  have hI := congrArg (fun S => b ∈ S) (subInterval_biUnion_eq hX hH)
  simp only [Finset.mem_biUnion, Finset.mem_range] at hI
  constructor
  · rintro ⟨j, hj, hb⟩
    rw [subRoughs, mem_roughInterval_iff] at hb
    exact ⟨hI.mp ⟨j, hj, Finset.mem_Icc.mpr ⟨hb.1, hb.2.1⟩⟩, hb.2.2⟩
  · rintro ⟨hbI, hbr⟩
    rcases hI.mpr hbI with ⟨j, hj, hbj⟩
    have hbj' := Finset.mem_Icc.mp hbj
    exact ⟨j, hj, by rw [subRoughs, mem_roughInterval_iff]; exact ⟨hbj'.1, hbj'.2, hbr⟩⟩

lemma sum_card_subPrimes_eq {X H : ℕ} (hX : 100000 ≤ X) (hH : 1 ≤ H) :
    ∑ j ∈ Finset.range H, (subPrimes X H j).card = (boxPrimes X).card := by
  rw [← Finset.card_biUnion (subPrimes_pairwiseDisjoint X H), biUnion_subPrimes_eq hX hH]

lemma sum_card_subRoughs_eq {X z₀ H : ℕ} (hX : 100000 ≤ X) (hH : 1 ≤ H) :
    ∑ j ∈ Finset.range H, (subRoughs X z₀ H j).card = (boxRoughs X z₀).card := by
  rw [← Finset.card_biUnion (subRoughs_pairwiseDisjoint X z₀ H), biUnion_subRoughs_eq hX hH]

end PiecewisePartition

section PiecewiseRoughSequence

/-- Normalization weight `|subPrimes j| / |subRoughs j|` on the j-th subinterval. -/
noncomputable def piecewiseWeight (X z₀ H j : ℕ) : ℝ :=
  if (subRoughs X z₀ H j).card = 0 then 0
  else ((subPrimes X H j).card : ℝ) / ((subRoughs X z₀ H j).card : ℝ)

lemma piecewiseWeight_nonneg (X z₀ H j : ℕ) : 0 ≤ piecewiseWeight X z₀ H j := by
  unfold piecewiseWeight
  split_ifs
  · exact le_rfl
  · positivity

lemma piecewiseWeight_le_one {X z₀ H j : ℕ} (hX : 100000 ≤ X) (hz : z₀ ≤ boxP1 X) :
    piecewiseWeight X z₀ H j ≤ 1 := by
  unfold piecewiseWeight
  split_ifs with h0
  · norm_num
  · have hsub := subPrimes_subset_subRoughs (H := H) (j := j) hX hz
    have hle : ((subPrimes X H j).card : ℝ) ≤ ((subRoughs X z₀ H j).card : ℝ) :=
      by exact_mod_cast Finset.card_le_card hsub
    have hpos : (0 : ℝ) < ((subRoughs X z₀ H j).card : ℝ) :=
      by exact_mod_cast (Nat.pos_of_ne_zero h0)
    exact (div_le_one hpos).mpr hle

lemma piecewiseWeight_mul_subRoughs_card {X z₀ H j : ℕ} (hX : 100000 ≤ X) (hz : z₀ ≤ boxP1 X) :
    piecewiseWeight X z₀ H j * ((subRoughs X z₀ H j).card : ℝ) = ((subPrimes X H j).card : ℝ) := by
  unfold piecewiseWeight
  split_ifs with h0
  · have hsub := subPrimes_subset_subRoughs (H := H) (j := j) hX hz
    have hle : (subPrimes X H j).card ≤ (subRoughs X z₀ H j).card := Finset.card_le_card hsub
    have hp0 : (subPrimes X H j).card = 0 := by omega
    simp [hp0]
  · have hne : ((subRoughs X z₀ H j).card : ℝ) ≠ 0 := by exact_mod_cast h0
    exact div_mul_cancel₀ _ hne

/-- Count of box pairs `(k, b)` with `b in subRoughs X z₀ H j` and `(2k)^2 + b^4 = n`. -/
noncomputable def boxRoughCountOn (X z₀ H j n : ℕ) : ℕ :=
  ((Finset.Icc 1 (boxK X) ×ˢ subRoughs X z₀ H j).filter
    (fun kb => (2 * kb.1) ^ 2 + kb.2 ^ 4 = n)).card

/-- Piecewise-normalized `z0`-rough sequence matching `boxPrimes` density on every subinterval. -/
noncomputable def boxRoughSeqPiecewise (X z₀ H n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range H, piecewiseWeight X z₀ H j * (boxRoughCountOn X z₀ H j n : ℝ)

lemma boxRoughSeqPiecewise_nonneg (X z₀ H n : ℕ) : 0 ≤ boxRoughSeqPiecewise X z₀ H n := by
  unfold boxRoughSeqPiecewise
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (piecewiseWeight_nonneg X z₀ H j) (Nat.cast_nonneg _))

lemma boxRoughCountOn_eq_zero_of_even {X z₀ H j n : ℕ} (hz₀ : 3 ≤ z₀) (hn : 2 ∣ n) :
    boxRoughCountOn X z₀ H j n = 0 := by
  unfold boxRoughCountOn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro kb hkb heq
  have hb := (Finset.mem_product.mp hkb).2
  have hb' := mem_roughInterval_iff.mp hb
  have h2not : ¬ 2 ∣ kb.2 := hb'.2.2 2 Nat.prime_two (by omega)
  have h2sq : 2 ∣ (2 * kb.1) ^ 2 := ⟨2 * kb.1 ^ 2, by ring⟩
  have h2b4 : 2 ∣ kb.2 ^ 4 := by
    have : 2 ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 := heq ▸ hn
    exact (Nat.dvd_add_right h2sq).mp this
  exact h2not (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2b4)

lemma boxRoughSeqPiecewise_eq_zero_of_even {X z₀ H n : ℕ} (hz₀ : 3 ≤ z₀) (hn : 2 ∣ n) :
    boxRoughSeqPiecewise X z₀ H n = 0 := by
  unfold boxRoughSeqPiecewise
  apply Finset.sum_eq_zero; intro j _
  rw [boxRoughCountOn_eq_zero_of_even hz₀ hn]; simp

lemma sum_boxRoughCountOn_dvd_eq {X z₀ H j d : ℕ} (hX : 100000 ≤ X) (hH : 1 ≤ H) (hj : j < H) :
    (∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCountOn X z₀ H j n) =
      ∑ b ∈ subRoughs X z₀ H j, countEvenCong (b ^ 2) d (boxK X) := by
  have hlhs : (∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCountOn X z₀ H j n) =
      ((Finset.Icc 1 (boxK X) ×ˢ subRoughs X z₀ H j).filter
        (fun kb => d ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4)).card := by
    unfold boxRoughCountOn
    rw [← Finset.card_biUnion]
    · congr 1
      ext kb
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · rintro ⟨n, ⟨⟨_, _⟩, hdn⟩, ⟨hkb, heq⟩⟩
        exact ⟨hkb, heq ▸ hdn⟩
      · rintro ⟨⟨⟨hk1, hkK⟩, hb⟩, hdn⟩
        have hb' := mem_roughInterval_iff.mp hb
        have hb_le : kb.2 ≤ boxP2 X := hb'.2.1.trans (subRight_le_boxP2 hX hH hj)
        have hsum_le : (2 * kb.1) ^ 2 + kb.2 ^ 4 ≤ X := box_sum_le hkK hb_le
        have h2k_sq : 4 ≤ (2 * kb.1) ^ 2 := by nlinarith
        have hsum_ge2 : 2 ≤ (2 * kb.1) ^ 2 + kb.2 ^ 4 := by omega
        exact ⟨(2 * kb.1) ^ 2 + kb.2 ^ 4, ⟨⟨hsum_ge2, hsum_le⟩, hdn⟩, ⟨⟨⟨hk1, hkK⟩, hb⟩, rfl⟩⟩
    · intro n₁ _ n₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro kb h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hlhs]
  have hrhs : ((Finset.Icc 1 (boxK X) ×ˢ subRoughs X z₀ H j).filter
        (fun kb => d ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4)).card =
      ((subRoughs X z₀ H j).sigma (fun b =>
        (Finset.Icc 1 (boxK X)).filter (fun k => d ∣ (2 * k) ^ 2 + b ^ 4))).card := by
    apply Finset.card_bij (fun kb _ => (⟨kb.2, kb.1⟩ : Σ _ : ℕ, ℕ))
    · intro kb hkb
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at hkb ⊢
      exact ⟨hkb.1.2, hkb.1.1, hkb.2⟩
    · intro a _ b _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Prod.ext h.2 h.1
    · intro s hs
      rcases s with ⟨b, k⟩
      simp only [Finset.mem_sigma, Finset.mem_filter] at hs
      refine ⟨(k, b), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hs.2.1, hs.1⟩, hs.2.2⟩
  rw [hrhs, Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro b _
  unfold countEvenCong
  congr 1
  ext k
  simp only [Finset.mem_filter]
  have hpow : (b ^ 2) ^ 2 = b ^ 4 := by ring
  rw [hpow]

/-- Helper 1: swap `d` and `g` in the non-coprime double sum and bound the `b`-fiber by `boxP2 X / g`. -/
private lemma boxRough_typeI_tail_swap {X z₀ D : ℕ} (hX : 100000 ≤ X) :
    (∑ d ∈ oddSqfModuli D,
      ∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g ∧ g ∣ d),
        ∑ _b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b),
          (((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ) +
            (rho (d / g) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))) ≤
      ∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g),
        ((boxP2 X : ℝ) / (g : ℝ)) *
          ∑ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d),
            (((boxK X : ℝ) / (g : ℝ)) * ((rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ)) +
              (rho (d / g) : ℝ) + ((boxK X : ℝ) * (rho g : ℝ) / (g : ℝ)) *
                ((rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ))) := by
  have hcard_b : ∀ g : ℕ, 1 ≤ g →
      (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) ≤ (boxP2 X : ℝ) / (g : ℝ) := by
    intro g hg
    have hsub : (boxRoughs X z₀).filter (fun b => g ∣ b) ⊆
        (Finset.Icc 1 (boxP2 X / g)).image (fun m => g * m) := by
      intro b hb
      simp only [Finset.mem_filter] at hb
      have hbr := mem_boxRoughs_iff.mp hb.1
      have hbi := Finset.mem_Icc.mp hbr.1
      rcases hb.2 with ⟨m, rfl⟩
      have hm_pos : 1 ≤ m := by
        have hP1 := (box_params_ge hX).1
        by_contra hm0
        have : m = 0 := by omega
        subst this; simp at hbi; omega
      have hm_le : m ≤ boxP2 X / g := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, rfl⟩
    have hc : ((boxRoughs X z₀).filter (fun b => g ∣ b)).card ≤ boxP2 X / g := by
      calc ((boxRoughs X z₀).filter (fun b => g ∣ b)).card
          ≤ ((Finset.Icc 1 (boxP2 X / g)).image (fun m => g * m)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (boxP2 X / g)).card := Finset.card_image_le
        _ = boxP2 X / g := by simp [Nat.card_Icc]
    have h1 : (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) ≤ ((boxP2 X / g : ℕ) : ℝ) :=
      by exact_mod_cast hc
    have h2 : ((boxP2 X / g : ℕ) : ℝ) ≤ (boxP2 X : ℝ) / (g : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < g))]
      exact_mod_cast Nat.div_mul_le_self (boxP2 X) g
    exact h1.trans h2
  have hmem_odd_gen : ∀ M x, x ∈ oddSqfModuli M ↔ x ∈ Finset.Icc 1 M ∧ Odd x ∧ Squarefree x := by
    intro M x; unfold oddSqfModuli; simp only [Finset.mem_filter]
  have h1 : ∀ d ∈ oddSqfModuli D,
      (∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g ∧ g ∣ d),
        ∑ _b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b),
          (((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ) +
            (rho (d / g) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))) =
      ∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g),
        if g ∣ d then (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) *
          (((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ) +
            (rho (d / g) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) else 0 := by
    intro d _
    have hfilt : (oddSqfModuli D).filter (fun g => z₀ ≤ g ∧ g ∣ d) =
        ((oddSqfModuli D).filter (fun g => z₀ ≤ g)).filter (fun g => g ∣ d) := by
      ext g; simp only [Finset.mem_filter]; tauto
    rw [hfilt, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro g _
    by_cases hgd : g ∣ d
    · rw [ite_eq_left_iff.mpr (fun h => absurd hgd h), ite_eq_left_iff.mpr (fun h => absurd hgd h),
        Finset.sum_const, nsmul_eq_mul]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hgd), ite_eq_right_iff.mpr (fun h => absurd h hgd)]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_le_sum; intro g hg
  have hg' := Finset.mem_filter.mp hg
  have hg_pos : 1 ≤ g := by
    have h1 := (Finset.mem_Icc.mp ((hmem_odd_gen D g).mp hg'.1).1).1; omega
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  calc (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) *
          ∑ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d),
            (((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ) +
              (rho (d / g) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))
      ≤ ((boxP2 X : ℝ) / (g : ℝ)) *
          ∑ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d),
            (((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ) +
              (rho (d / g) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) :=
        mul_le_mul_of_nonneg_right (hcard_b g hg_pos) (Finset.sum_nonneg (fun _ _ => by positivity))
    _ ≤ ((boxP2 X : ℝ) / (g : ℝ)) *
          ∑ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d),
            (((boxK X : ℝ) / (g : ℝ)) * ((rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ)) +
              (rho (d / g) : ℝ) + ((boxK X : ℝ) * (rho g : ℝ) / (g : ℝ)) *
                ((rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum; intro d hd
        have hd' := Finset.mem_filter.mp hd
        have hd_odd := ((hmem_odd_gen D d).mp hd'.1).2
        have hd_pos : 0 < d := by have := (Finset.mem_Icc.mp ((hmem_odd_gen D d).mp hd'.1).1).1; omega
        have hcop_g : Nat.Coprime g (d / g) := by
          have hmul : g * (d / g) = d := Nat.mul_div_cancel' hd'.2
          exact (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hd_odd.2)).1
        have hrho_mul : rho d = rho g * rho (d / g) := by
          have hmul : g * (d / g) = d := Nat.mul_div_cancel' hd'.2
          conv_lhs => rw [← hmul]
          exact rho_mul_of_coprime hcop_g
        have hK_le : ((boxK X / g : ℕ) : ℝ) ≤ (boxK X : ℝ) / (g : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < g))]
          exact_mod_cast Nat.div_mul_le_self (boxK X) g
        have hd_cast : (d : ℝ) = (g : ℝ) * ((d / g : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hd'.2).symm
        have ht1 : ((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ) ≤
            ((boxK X : ℝ) / (g : ℝ)) * ((rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ)) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right hK_le (by positivity)
        have ht3 : (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ) =
            ((boxK X : ℝ) * (rho g : ℝ) / (g : ℝ)) *
              ((rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ)) := by
          rw [hrho_mul, Nat.cast_mul, hd_cast]
          have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
          have hdg_ne : ((d / g : ℕ) : ℝ) ≠ 0 := by
            have := Nat.div_pos (Nat.le_of_dvd hd_pos hd'.2) (by omega : 0 < g)
            exact_mod_cast (by omega : d / g ≠ 0)
          field_simp
        linarith

/-- Helper 2: bound the inner sum over `d ∈ oddSqfModuli D` with `g ∣ d`. -/
private lemma boxRough_typeI_tail_inner {X z₀ D g : ℕ} (hD : 1 ≤ D)
    (hg : g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g)) :
    ∑ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d),
      (((boxK X : ℝ) / (g : ℝ)) * ((rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ)) +
        (rho (d / g) : ℝ) + ((boxK X : ℝ) * (rho g : ℝ) / (g : ℝ)) *
          ((rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ))) ≤
    ((boxK X : ℝ) / (g : ℝ) + (boxK X : ℝ) * (rho g : ℝ) / (g : ℝ)) *
        (Real.log (D : ℝ) + 1) ^ 2 +
      ((D : ℝ) / (g : ℝ)) * (Real.log (D : ℝ) + 1) := by
  have hlogD_nn : 0 ≤ Real.log (D : ℝ) + 1 := by
    have : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD); linarith
  have hmem_odd_gen : ∀ M x, x ∈ oddSqfModuli M ↔ x ∈ Finset.Icc 1 M ∧ Odd x ∧ Squarefree x := by
    intro M x; unfold oddSqfModuli; simp only [Finset.mem_filter]
  have hg' := Finset.mem_filter.mp hg
  have hg_pos : 1 ≤ g := by
    have := (Finset.mem_Icc.mp ((hmem_odd_gen D g).mp hg'.1).1).1; omega
  by_cases hDg : D / g = 0
  · have hempty : (oddSqfModuli D).filter (fun d => g ∣ d) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro d hd
      have hd' := Finset.mem_filter.mp hd
      have hd_icc := Finset.mem_Icc.mp ((hmem_odd_gen D d).mp hd'.1).1
      have hle : g ≤ d := Nat.le_of_dvd (by omega) hd'.2
      have : 1 ≤ D / g := Nat.div_pos (hle.trans hd_icc.2) (by omega)
      omega
    rw [hempty, Finset.sum_empty]; positivity
  · have hDg1 : 1 ≤ D / g := Nat.pos_of_ne_zero hDg
    have hmap_m : ∀ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d),
        d / g ∈ oddSqfModuli (D / g) := by
      intro d hd
      have hd' := Finset.mem_filter.mp hd
      have hd_f := (hmem_odd_gen D d).mp hd'.1
      have hd_icc := Finset.mem_Icc.mp hd_f.1
      exact (hmem_odd_gen (D / g) (d / g)).mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd'.2) (by omega),
          Nat.div_le_div_right hd_icc.2⟩, hd_f.2.1.of_dvd_nat (Nat.div_dvd_of_dvd hd'.2),
          hd_f.2.2.squarefree_of_dvd (Nat.div_dvd_of_dvd hd'.2)⟩
    have hinj_m : Set.InjOn (fun d : ℕ => d / g)
        (((oddSqfModuli D).filter (fun d => g ∣ d)) : Set ℕ) := by
      intro d₁ h₁ d₂ h₂ heq
      dsimp only at heq
      have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp h₁).2
      have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp h₂).2
      rw [← h1, ← h2, heq]
    have hle_img : ∑ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d),
          (((boxK X : ℝ) / (g : ℝ)) * ((rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ)) +
            (rho (d / g) : ℝ) + ((boxK X : ℝ) * (rho g : ℝ) / (g : ℝ)) *
              ((rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ))) ≤
        ∑ m ∈ oddSqfModuli (D / g),
          (((boxK X : ℝ) / (g : ℝ)) * ((rho m : ℝ) / (m : ℝ)) +
            (rho m : ℝ) + ((boxK X : ℝ) * (rho g : ℝ) / (g : ℝ)) * ((rho m : ℝ) / (m : ℝ))) := by
      rw [← Finset.sum_image (f := fun m : ℕ =>
        ((boxK X : ℝ) / (g : ℝ)) * ((rho m : ℝ) / (m : ℝ)) +
          (rho m : ℝ) + ((boxK X : ℝ) * (rho g : ℝ) / (g : ℝ)) * ((rho m : ℝ) / (m : ℝ))) hinj_m]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun m hm => by rcases Finset.mem_image.mp hm with ⟨d, hd, rfl⟩; exact hmap_m d hd)
        (fun _ _ _ => by positivity)
    refine hle_img.trans ?_
    have hrew_m : ∑ m ∈ oddSqfModuli (D / g),
          (((boxK X : ℝ) / (g : ℝ)) * ((rho m : ℝ) / (m : ℝ)) +
            (rho m : ℝ) + ((boxK X : ℝ) * (rho g : ℝ) / (g : ℝ)) * ((rho m : ℝ) / (m : ℝ))) =
        ((boxK X : ℝ) / (g : ℝ) + (boxK X : ℝ) * (rho g : ℝ) / (g : ℝ)) *
          (∑ m ∈ oddSqfModuli (D / g), (rho m : ℝ) / (m : ℝ)) +
          ∑ m ∈ oddSqfModuli (D / g), (rho m : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro m _; ring
    rw [hrew_m]
    have hlog_le : Real.log ((D / g : ℕ) : ℝ) + 1 ≤ Real.log (D : ℝ) + 1 := by
      have h1 : ((D / g : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.div_le_self D g
      have h2 : (0 : ℝ) < ((D / g : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < D / g)
      linarith [Real.log_le_log h2 h1]
    have hlog_nn : 0 ≤ Real.log ((D / g : ℕ) : ℝ) + 1 := by
      have : 0 ≤ Real.log ((D / g : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hDg1)
      linarith
    have hsum1 : ∑ m ∈ oddSqfModuli (D / g), (rho m : ℝ) / (m : ℝ) ≤ (Real.log (D : ℝ) + 1) ^ 2 :=
      (sum_rho_div_oddSqf_le hDg1).trans (pow_le_pow_left₀ hlog_nn hlog_le 2)
    have hDg_le : ((D / g : ℕ) : ℝ) ≤ (D : ℝ) / (g : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < g))]
      exact_mod_cast Nat.div_mul_le_self D g
    have hsum2 : ∑ m ∈ oddSqfModuli (D / g), (rho m : ℝ) ≤
        ((D : ℝ) / (g : ℝ)) * (Real.log (D : ℝ) + 1) :=
      (sum_rho_oddSqf_le hDg1).trans (mul_le_mul hDg_le hlog_le hlog_nn (by positivity))
    exact add_le_add (mul_le_mul_of_nonneg_left hsum1 (by positivity)) hsum2

/-- Helper 3: combine Helpers 1 and 2 with tail sums over `g >= z₀`. -/
private lemma boxRough_typeI_tail_double_sum_bound {X z₀ D : ℕ}
    (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hD : 1 ≤ D) :
    (∑ d ∈ oddSqfModuli D,
      ∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g ∧ g ∣ d),
        ∑ _b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b),
          (((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ) +
            (rho (d / g) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))) ≤
      (4 * (boxP2 X : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) +
        132 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 *
          (Real.log (z₀ : ℝ) + 3)) / (z₀ : ℝ) := by
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
  have hlogD_nn : 0 ≤ Real.log (D : ℝ) + 1 := by
    have : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD); linarith
  have hlogz_nn : 0 ≤ Real.log (z₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z₀))
  have hmem_odd_gen : ∀ M x, x ∈ oddSqfModuli M ↔ x ∈ Finset.Icc 1 M ∧ Odd x ∧ Squarefree x := by
    intro M x; unfold oddSqfModuli; simp only [Finset.mem_filter]
  refine (boxRough_typeI_tail_swap (z₀ := z₀) (D := D) hX).trans ?_
  have hstep_g : (∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g),
        ((boxP2 X : ℝ) / (g : ℝ)) *
          ∑ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d),
            (((boxK X : ℝ) / (g : ℝ)) * ((rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ)) +
              (rho (d / g) : ℝ) + ((boxK X : ℝ) * (rho g : ℝ) / (g : ℝ)) *
                ((rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ)))) ≤
      (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 *
          (∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g), (1 : ℝ) / ((g : ℝ) ^ 2)) +
        (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 *
          (∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g), (rho g : ℝ) / ((g : ℝ) ^ 2)) +
        (boxP2 X : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) *
          (∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g), (1 : ℝ) / ((g : ℝ) ^ 2)) := by
    have h1 : ∀ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g),
        ((boxP2 X : ℝ) / (g : ℝ)) *
          ∑ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d),
            (((boxK X : ℝ) / (g : ℝ)) * ((rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ)) +
              (rho (d / g) : ℝ) + ((boxK X : ℝ) * (rho g : ℝ) / (g : ℝ)) *
                ((rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ))) ≤
        (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 * ((1 : ℝ) / ((g : ℝ) ^ 2)) +
          (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 * ((rho g : ℝ) / ((g : ℝ) ^ 2)) +
          (boxP2 X : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) * ((1 : ℝ) / ((g : ℝ) ^ 2)) := by
      intro g hg
      have hle := mul_le_mul_of_nonneg_left (boxRough_typeI_tail_inner (X := X) hD hg)
        (by positivity : 0 ≤ (boxP2 X : ℝ) / (g : ℝ))
      have hg_ne : (g : ℝ) ≠ 0 := by
        have := (Finset.mem_filter.mp hg).2; exact_mod_cast (by omega : g ≠ 0)
      have heq : ((boxP2 X : ℝ) / (g : ℝ)) *
            (((boxK X : ℝ) / (g : ℝ) + (boxK X : ℝ) * (rho g : ℝ) / (g : ℝ)) *
                (Real.log (D : ℝ) + 1) ^ 2 +
              ((D : ℝ) / (g : ℝ)) * (Real.log (D : ℝ) + 1)) =
          (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 * ((1 : ℝ) / ((g : ℝ) ^ 2)) +
            (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 * ((rho g : ℝ) / ((g : ℝ) ^ 2)) +
            (boxP2 X : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) * ((1 : ℝ) / ((g : ℝ) ^ 2)) := by
        field_simp
      linarith
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum h1
  refine hstep_g.trans ?_
  have htail1 : ∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g), (1 : ℝ) / ((g : ℝ) ^ 2) ≤
      4 / (z₀ : ℝ) := by
    have hsub : (oddSqfModuli D).filter (fun g => z₀ ≤ g) ⊆ Finset.Icc z₀ D := by
      intro g hg
      have hg' := Finset.mem_filter.mp hg
      exact Finset.mem_Icc.mpr ⟨hg'.2, (Finset.mem_Icc.mp ((hmem_odd_gen D g).mp hg'.1).1).2⟩
    have h2 : ∑ g ∈ Finset.Icc z₀ D, (1 : ℝ) / ((g : ℝ) ^ 2) ≤ 2 / (z₀ : ℝ) :=
      sum_inv_sq_tail_le (by omega)
    have hle24 : 2 / (z₀ : ℝ) ≤ 4 / (z₀ : ℝ) := by
      apply div_le_div_of_nonneg_right (by norm_num) hz₀_pos.le
    exact ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans h2).trans hle24
  have htail2 : ∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g), (rho g : ℝ) / ((g : ℝ) ^ 2) ≤
      128 * (Real.log (z₀ : ℝ) + 3) / (z₀ : ℝ) := by
    have h64 : ∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g), (rho g : ℝ) / ((g : ℝ) ^ 2) ≤
        64 * (Real.log (z₀ : ℝ) + 3) / (z₀ : ℝ) :=
      sum_rho_div_sq_tail_le (by omega)
    have hle : 64 * (Real.log (z₀ : ℝ) + 3) / (z₀ : ℝ) ≤
        128 * (Real.log (z₀ : ℝ) + 3) / (z₀ : ℝ) := by
      apply div_le_div_of_nonneg_right _ hz₀_pos.le
      linarith
    exact h64.trans hle
  have ht1_le := mul_le_mul_of_nonneg_left htail1
    (by positivity : 0 ≤ (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2)
  have ht2_le := mul_le_mul_of_nonneg_left htail2
    (by positivity : 0 ≤ (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2)
  have ht3_le := mul_le_mul_of_nonneg_left htail1
    (by positivity : 0 ≤ (boxP2 X : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1))
  have h4_le : 4 / (z₀ : ℝ) ≤ 4 * (Real.log (z₀ : ℝ) + 3) / (z₀ : ℝ) := by
    apply div_le_div_of_nonneg_right _ hz₀_pos.le
    linarith
  have ht1_le' : (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 *
      (∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g), (1 : ℝ) / ((g : ℝ) ^ 2)) ≤
      (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 *
        (4 * (Real.log (z₀ : ℝ) + 3) / (z₀ : ℝ)) :=
    ht1_le.trans (mul_le_mul_of_nonneg_left h4_le (by positivity))
  have hcomb : (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 *
        (4 * (Real.log (z₀ : ℝ) + 3) / (z₀ : ℝ)) +
      (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 *
        (128 * (Real.log (z₀ : ℝ) + 3) / (z₀ : ℝ)) +
      (boxP2 X : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) * (4 / (z₀ : ℝ)) =
      (4 * (boxP2 X : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) +
        132 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 *
          (Real.log (z₀ : ℝ) + 3)) / (z₀ : ℝ) := by
    field_simp; ring
  linarith

/-- Type I error bound for `boxRoughSeqPiecewise X z₀ H` against the exact same main term
    `boxMainTerm X * (rho d / d)` as `boxPrimeCount X`. -/
theorem boxRoughSeqPiecewise_typeI_error_sum_bound {X z₀ H D : ℕ}
    (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hz_le : z₀ ≤ boxP1 X) (hH : 1 ≤ H) (hD : 1 ≤ D) :
    (∑ d ∈ oddSqfModuli D,
      |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughSeqPiecewise X z₀ H n) -
        ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X|) ≤
      (D : ℝ) * (Real.log (D : ℝ) + 1) * ((boxRoughs X z₀).card : ℝ) +
        (4 * (boxP2 X : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) +
          132 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 *
            (Real.log (z₀ : ℝ) + 3)) / (z₀ : ℝ) := by
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
  have hlogD_nn : 0 ≤ Real.log (D : ℝ) + 1 := by
    have : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD); linarith
  have hlogz_nn : 0 ≤ Real.log (z₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z₀))
  -- Step 1: Per-modulus bound reduces to the unweighted sum over b in boxRoughs X z0
  have hper_d : ∀ d ∈ oddSqfModuli D,
      |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughSeqPiecewise X z₀ H n) -
        ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X| ≤
      (rho d : ℝ) * ((boxRoughs X z₀).card : ℝ) +
        ∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g ∧ g ∣ d),
          ∑ b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b),
            (((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ) +
              (rho (d / g) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) := by
    intro d hd
    have hmem_odd : ∀ x, x ∈ oddSqfModuli D ↔ x ∈ Finset.Icc 1 D ∧ Odd x ∧ Squarefree x := by
      intro x; unfold oddSqfModuli; simp only [Finset.mem_filter]
    have hd' := (hmem_odd d).mp hd
    have hdIcc := Finset.mem_Icc.mp hd'.1
    have hd_pos : 0 < d := by omega
    have hsum_lhs : (∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughSeqPiecewise X z₀ H n) =
        ∑ j ∈ Finset.range H, piecewiseWeight X z₀ H j *
          ∑ b ∈ subRoughs X z₀ H j, (countEvenCong (b ^ 2) d (boxK X) : ℝ) := by
      unfold boxRoughSeqPiecewise
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j hj
      rw [← Finset.mul_sum, ← Nat.cast_sum,
        sum_boxRoughCountOn_dvd_eq hX hH (Finset.mem_range.mp hj), Nat.cast_sum]
    have hmain : ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X =
        ∑ j ∈ Finset.range H, piecewiseWeight X z₀ H j *
          ∑ _b ∈ subRoughs X z₀ H j, ((boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) := by
      have h1 : ∀ j ∈ Finset.range H,
          piecewiseWeight X z₀ H j *
            (∑ _b ∈ subRoughs X z₀ H j, ((boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))) =
          ((subPrimes X H j).card : ℝ) * ((boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) := by
        intro j _
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, piecewiseWeight_mul_subRoughs_card hX hz_le]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Nat.cast_sum, sum_card_subPrimes_eq hX hH]
      unfold boxMainTerm; ring
    rw [hsum_lhs, hmain, ← Finset.sum_sub_distrib]
    have htri : |∑ j ∈ Finset.range H,
          (piecewiseWeight X z₀ H j * ∑ b ∈ subRoughs X z₀ H j, (countEvenCong (b ^ 2) d (boxK X) : ℝ) -
            piecewiseWeight X z₀ H j * ∑ _b ∈ subRoughs X z₀ H j, ((boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)))| ≤
        ∑ b ∈ boxRoughs X z₀, |(countEvenCong (b ^ 2) d (boxK X) : ℝ) -
          (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)| := by
      have hrew : ∀ j ∈ Finset.range H,
          piecewiseWeight X z₀ H j * ∑ b ∈ subRoughs X z₀ H j, (countEvenCong (b ^ 2) d (boxK X) : ℝ) -
            piecewiseWeight X z₀ H j * ∑ _b ∈ subRoughs X z₀ H j, ((boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) =
          piecewiseWeight X z₀ H j * ∑ b ∈ subRoughs X z₀ H j,
            ((countEvenCong (b ^ 2) d (boxK X) : ℝ) - (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) := by
        intro j _; rw [← mul_sub, ← Finset.sum_sub_distrib]
      rw [Finset.sum_congr rfl hrew]
      calc |∑ j ∈ Finset.range H, piecewiseWeight X z₀ H j * ∑ b ∈ subRoughs X z₀ H j,
              ((countEvenCong (b ^ 2) d (boxK X) : ℝ) - (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))|
          ≤ ∑ j ∈ Finset.range H, |piecewiseWeight X z₀ H j * ∑ b ∈ subRoughs X z₀ H j,
              ((countEvenCong (b ^ 2) d (boxK X) : ℝ) - (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range H, ∑ b ∈ subRoughs X z₀ H j,
              |(countEvenCong (b ^ 2) d (boxK X) : ℝ) - (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)| := by
            apply Finset.sum_le_sum; intro j _
            rw [abs_mul, abs_of_nonneg (piecewiseWeight_nonneg X z₀ H j)]
            calc piecewiseWeight X z₀ H j * |∑ b ∈ subRoughs X z₀ H j,
                    ((countEvenCong (b ^ 2) d (boxK X) : ℝ) - (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))|
                ≤ 1 * |∑ b ∈ subRoughs X z₀ H j,
                    ((countEvenCong (b ^ 2) d (boxK X) : ℝ) - (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))| :=
                  mul_le_mul_of_nonneg_right (piecewiseWeight_le_one hX hz_le) (abs_nonneg _)
              _ = |∑ b ∈ subRoughs X z₀ H j,
                    ((countEvenCong (b ^ 2) d (boxK X) : ℝ) - (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))| :=
                  one_mul _
              _ ≤ ∑ b ∈ subRoughs X z₀ H j,
                    |(countEvenCong (b ^ 2) d (boxK X) : ℝ) - (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)| :=
                  Finset.abs_sum_le_sum_abs _ _
        _ = ∑ b ∈ boxRoughs X z₀, |(countEvenCong (b ^ 2) d (boxK X) : ℝ) -
              (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)| := by
            rw [← Finset.sum_biUnion (subRoughs_pairwiseDisjoint X z₀ H), biUnion_subRoughs_eq hX hH]
    refine htri.trans ?_
    have hsplit : ∑ b ∈ boxRoughs X z₀, |(countEvenCong (b ^ 2) d (boxK X) : ℝ) -
          (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)| ≤
        ∑ b ∈ boxRoughs X z₀, ((rho d : ℝ) +
          if Nat.Coprime b d then 0
          else (((boxK X / Nat.gcd b d : ℕ) : ℝ) * (rho (d / Nat.gcd b d) : ℝ) /
              ((d / Nat.gcd b d : ℕ) : ℝ) +
            (rho (d / Nat.gcd b d) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))) := by
      apply Finset.sum_le_sum; intro b _
      by_cases hcop : Nat.Coprime b d
      · rw [if_pos hcop, add_zero]
        have hcop2 : Nat.Coprime (b ^ 2) d := hcop.pow_left 2
        exact abs_countEvenCong_sub_main_le (c := b ^ 2) (M := boxK X) hd_pos hd'.2.1 hcop2
      · rw [if_neg hcop]
        have hbd := countEvenCong_sq_bound_of_gcd (b := b) (d := d) (M := boxK X) hd_pos hd'.2.1 hd'.2.2
        have hnn1 : 0 ≤ (countEvenCong (b ^ 2) d (boxK X) : ℝ) := Nat.cast_nonneg _
        have hnn2 : 0 ≤ (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ) := by positivity
        have habs : |(countEvenCong (b ^ 2) d (boxK X) : ℝ) - (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)| ≤
            (countEvenCong (b ^ 2) d (boxK X) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ) := by
          rw [abs_le]; constructor <;> linarith
        have hr_nn : (0 : ℝ) ≤ (rho d : ℝ) := Nat.cast_nonneg _
        linarith
    refine hsplit.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
    apply add_le_add le_rfl
    -- Group non-coprime b by g = gcd b d >= z0
    have hmap : ∀ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d),
        Nat.gcd b d ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g ∧ g ∣ d) := by
      intro b hb
      have hb' := Finset.mem_filter.mp hb
      have hbr := mem_boxRoughs_iff.mp hb'.1
      set g := Nat.gcd b d
      have hgd : g ∣ d := Nat.gcd_dvd_right b d
      have hgb : g ∣ b := Nat.gcd_dvd_left b d
      have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hgd hd_pos
      have hg_le : g ≤ D := (Nat.le_of_dvd hd_pos hgd).trans hdIcc.2
      have hg_odd : Odd g := hd'.2.1.of_dvd_nat hgd
      have hg_sqf : Squarefree g := hd'.2.2.squarefree_of_dvd hgd
      have hg_ne1 : g ≠ 1 := hb'.2
      have hg_ge_z0 : z₀ ≤ g := by
        have hp := Nat.exists_prime_and_dvd hg_ne1
        rcases hp with ⟨p, hp_prime, hpg⟩
        by_contra hlt
        have hp_lt : p < z₀ := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hpg) (by omega)
        exact hbr.2 p hp_prime hp_lt (dvd_trans hpg hgb)
      exact Finset.mem_filter.mpr ⟨(hmem_odd g).mpr ⟨Finset.mem_Icc.mpr ⟨hg_pos, hg_le⟩, hg_odd, hg_sqf⟩,
        hg_ge_z0, hgd⟩
    have hite_eq : (∑ b ∈ boxRoughs X z₀,
          if Nat.Coprime b d then (0 : ℝ)
          else (((boxK X / Nat.gcd b d : ℕ) : ℝ) * (rho (d / Nat.gcd b d) : ℝ) /
              ((d / Nat.gcd b d : ℕ) : ℝ) +
            (rho (d / Nat.gcd b d) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))) =
        ∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d),
          (((boxK X / Nat.gcd b d : ℕ) : ℝ) * (rho (d / Nat.gcd b d) : ℝ) /
              ((d / Nat.gcd b d : ℕ) : ℝ) +
            (rho (d / Nat.gcd b d) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro b _
      by_cases hc : Nat.Coprime b d <;> simp [hc]
    rw [hite_eq, ← Finset.sum_fiberwise_of_maps_to hmap]
    apply Finset.sum_le_sum; intro g _
    have hsub : ((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d)).filter (fun b => Nat.gcd b d = g) ⊆
        (boxRoughs X z₀).filter (fun b => g ∣ b) := by
      intro b hb
      simp only [Finset.mem_filter] at hb ⊢
      exact ⟨hb.1.1, hb.2 ▸ Nat.gcd_dvd_left b d⟩
    calc ∑ b ∈ ((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d)).filter (fun b => Nat.gcd b d = g),
            (((boxK X / Nat.gcd b d : ℕ) : ℝ) * (rho (d / Nat.gcd b d) : ℝ) /
                ((d / Nat.gcd b d : ℕ) : ℝ) +
              (rho (d / Nat.gcd b d) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))
        = ∑ b ∈ ((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d)).filter (fun b => Nat.gcd b d = g),
            (((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ) +
              (rho (d / g) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) := by
          apply Finset.sum_congr rfl; intro b hb
          rw [(Finset.mem_filter.mp hb).2]
      _ ≤ ∑ b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b),
            (((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ) +
              (rho (d / g) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hsum_all := Finset.sum_le_sum hper_d
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum_all
  refine hsum_all.trans ?_
  exact add_le_add
    (mul_le_mul_of_nonneg_right (sum_rho_oddSqf_le hD) (Nat.cast_nonneg _))
    (boxRough_typeI_tail_double_sum_bound hX hz₀ hD)

end PiecewiseRoughSequence

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

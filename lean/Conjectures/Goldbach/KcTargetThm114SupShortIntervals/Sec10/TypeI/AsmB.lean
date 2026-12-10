import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs

/-! Block (c), assembly lemmas, part B (owner KTc): the structure of the multipliers of a
family with separated scales: `a = ∏ g i` with `g i ∈ P i`; consequences for `|A|`, `max a`
and `∑ 1/a`. -/

namespace KcSec10.TypeI

open Finset
open Classical

variable {N k : ℕ} {lam : ℕ → ℝ}

theorem markSet_disjoint (hsep : ∀ i j : Fin k, i < j → 2 * lam ((i : ℕ) + 1) ≤ lam ((j : ℕ) + 1))
    {i j : Fin k} (hij : i ≠ j) :
    Disjoint (KcThm26.markSet N k lam i) (KcThm26.markSet N k lam j) := by
  rw [Finset.disjoint_left]
  intro ℓ h1 h2
  unfold KcThm26.markSet at h1 h2
  obtain ⟨_, _, _, a1, b1⟩ := mem_filter.mp h1
  obtain ⟨_, _, _, a2, b2⟩ := mem_filter.mp h2
  rcases lt_or_gt_of_ne hij with h | h
  · have := Real.exp_le_exp.mpr (hsep i j h); linarith
  · have := Real.exp_le_exp.mpr (hsep j i h); linarith

theorem aset_struct (hsep : ∀ i j : Fin k, i < j → 2 * lam ((i : ℕ) + 1) ≤ lam ((j : ℕ) + 1))
    {a : ℕ} (ha : a ∈ KcThm114.Aset N k lam) :
    ∃ g : Fin k → ℕ, (∀ i, g i ∈ KcThm26.markSet N k lam i) ∧ a = ∏ i, g i := by
  unfold KcThm114.Aset at ha
  obtain ⟨_, hsq, hcard, hone⟩ := mem_filter.mp ha
  have hex : ∀ i : Fin k, ∃ x, a.primeFactors.filter (fun ℓ => ℓ ∈ KcThm26.markSet N k lam i) = {x} :=
    fun i => Finset.card_eq_one.mp (hone i)
  choose g hg using hex
  have hmem : ∀ i, g i ∈ a.primeFactors ∧ g i ∈ KcThm26.markSet N k lam i := by
    intro i
    have : g i ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ KcThm26.markSet N k lam i) := by
      rw [hg i]; exact mem_singleton_self _
    exact mem_filter.mp this
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    exact Finset.disjoint_left.mp (markSet_disjoint hsep hne) (hmem i).2 (hij ▸ (hmem j).2)
  have himg : univ.image g = a.primeFactors := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro p hp
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp
      exact (hmem i).1
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hcard]
  refine ⟨g, fun i => (hmem i).2, ?_⟩
  rw [← Nat.prod_primeFactors_of_squarefree hsq, ← himg, prod_image (fun i _ j _ h => hinj h)]

theorem aset_subset_image (hsep : ∀ i j : Fin k, i < j → 2 * lam ((i : ℕ) + 1) ≤ lam ((j : ℕ) + 1)) :
    KcThm114.Aset N k lam ⊆
      (Fintype.piFinset (KcThm26.markSet N k lam)).image (fun g => ∏ i, g i) := by
  intro a ha
  obtain ⟨g, hg, rfl⟩ := aset_struct hsep ha
  exact mem_image.mpr ⟨g, Fintype.mem_piFinset.mpr hg, rfl⟩

theorem card_aset_le (hsep : ∀ i j : Fin k, i < j → 2 * lam ((i : ℕ) + 1) ≤ lam ((j : ℕ) + 1)) :
    (KcThm114.Aset N k lam).card ≤ ∏ i, (KcThm26.markSet N k lam i).card := by
  refine (card_le_card (aset_subset_image hsep)).trans (card_image_le.trans ?_)
  rw [Fintype.card_piFinset]

theorem sum_inv_aset_le (hsep : ∀ i j : Fin k, i < j → 2 * lam ((i : ℕ) + 1) ≤ lam ((j : ℕ) + 1)) :
    ∑ a ∈ KcThm114.Aset N k lam, (1 : ℝ) / (a : ℝ) ≤
      ∏ i, ∑ ℓ ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (ℓ : ℝ) := by
  calc ∑ a ∈ KcThm114.Aset N k lam, (1 : ℝ) / (a : ℝ)
      ≤ ∑ a ∈ (Fintype.piFinset (KcThm26.markSet N k lam)).image (fun g : Fin k → ℕ => ∏ i, g i),
          (1 : ℝ) / ((a : ℕ) : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (aset_subset_image hsep) (fun _ _ _ => by positivity)
    _ ≤ ∑ g ∈ Fintype.piFinset (KcThm26.markSet N k lam), (1 : ℝ) / ((∏ i, g i : ℕ) : ℝ) :=
        sum_image_le_of_nonneg (g := fun g : Fin k → ℕ => ∏ i, g i)
          (f := fun a : ℕ => (1 : ℝ) / (a : ℝ)) (fun _ _ => by positivity)
    _ = ∏ i, ∑ ℓ ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (ℓ : ℝ) := by
        rw [prod_univ_sum]
        refine sum_congr rfl fun g _ => ?_
        push_cast
        rw [one_div, ← prod_inv_distrib]
        simp only [one_div]

theorem aset_le (hsep : ∀ i j : Fin k, i < j → 2 * lam ((i : ℕ) + 1) ≤ lam ((j : ℕ) + 1))
    {a : ℕ} (ha : a ∈ KcThm114.Aset N k lam) :
    (a : ℝ) ≤ ∏ i : Fin k, Real.exp (2 * lam ((i : ℕ) + 1)) := by
  obtain ⟨g, hg, rfl⟩ := aset_struct hsep ha
  push_cast
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  have := hg i
  unfold KcThm26.markSet at this
  exact (mem_filter.mp this).2.2.2.2

/-- The mark sets lie below `exp (2 λ_{i+1})`. -/
theorem markSet_subset (i : Fin k) :
    KcThm26.markSet N k lam i ⊆ Icc 1 ⌊Real.exp (2 * lam ((i : ℕ) + 1))⌋₊ := by
  intro ℓ hℓ
  unfold KcThm26.markSet at hℓ
  obtain ⟨hI, _, _, _, hb⟩ := mem_filter.mp hℓ
  exact mem_Icc.mpr ⟨(mem_Icc.mp hI).1, Nat.le_floor hb⟩

theorem sum_inv_markSet_le (i : Fin k) (hl : 0 ≤ lam ((i : ℕ) + 1)) :
    ∑ ℓ ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (ℓ : ℝ) ≤ 1 + 2 * lam ((i : ℕ) + 1) := by
  set M := ⌊Real.exp (2 * lam ((i : ℕ) + 1))⌋₊
  calc ∑ ℓ ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (ℓ : ℝ)
      ≤ ∑ ℓ ∈ Icc 1 M, (1 : ℝ) / (ℓ : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (markSet_subset i) (fun _ _ _ => by positivity)
    _ = (harmonic M : ℝ) := by
        rw [harmonic_eq_sum_Icc]; push_cast; simp only [one_div]
    _ ≤ 1 + Real.log (M : ℝ) := harmonic_le_one_add_log M
    _ ≤ 1 + 2 * lam ((i : ℕ) + 1) := by
        rcases Nat.eq_zero_or_pos M with h0 | hpos
        · rw [h0]; simp; linarith
        · have : Real.log (M : ℝ) ≤ Real.log (Real.exp (2 * lam ((i : ℕ) + 1))) :=
            Real.log_le_log (by exact_mod_cast hpos) (Nat.floor_le (by positivity))
          rw [Real.log_exp] at this; linarith

theorem card_markSet_le (i : Fin k) :
    ((KcThm26.markSet N k lam i).card : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) := by
  have := card_le_card (markSet_subset (N := N) (lam := lam) i)
  rw [Nat.card_Icc] at this
  calc ((KcThm26.markSet N k lam i).card : ℝ) ≤ ((⌊Real.exp (2 * lam ((i : ℕ) + 1))⌋₊ + 1 - 1 : ℕ) : ℝ) := by
        exact_mod_cast this
    _ ≤ Real.exp (2 * lam ((i : ℕ) + 1)) := by
        rw [Nat.add_sub_cancel]; exact Nat.floor_le (by positivity)

end KcSec10.TypeI

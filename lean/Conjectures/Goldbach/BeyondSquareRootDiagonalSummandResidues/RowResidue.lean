import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.Core

/-!
Pointwise discrepancy bound for counting an arithmetic progression residue class
inside a finite integer interval.
-/

namespace GBDiag
noncomputable section
open Finset GreenTao

private theorem ico_add_split (L : ℤ) (m n : ℕ) :
    Ico L (L + ((m + n : ℕ) : ℤ)) =
      Ico L (L + (m : ℤ)) ∪ Ico (L + (m : ℤ)) (L + (m : ℤ) + (n : ℤ)) := by
  ext x
  simp only [mem_Ico, mem_union, Nat.cast_add]
  omega

private theorem ico_add_disjoint (L : ℤ) (m n : ℕ) :
    Disjoint (Ico L (L + (m : ℤ))) (Ico (L + (m : ℤ)) (L + (m : ℤ) + (n : ℤ))) := by
  rw [disjoint_left]
  intro x hx₁ hx₂
  simp only [mem_Ico] at hx₁ hx₂
  omega

private theorem card_filter_modEq_period {r : ℕ} (hr : 0 < r) (L a : ℤ) :
    ((Ico L (L + (r : ℤ))).filter fun x => x ≡ a [ZMOD r]).card = 1 := by
  have hrZ : (0 : ℤ) < (r : ℤ) := Nat.cast_pos.mpr hr
  let x₀ : ℤ := L + (a - L) % (r : ℤ)
  have h0 : 0 ≤ (a - L) % (r : ℤ) := Int.emod_nonneg (a - L) hrZ.ne'
  have hlt : (a - L) % (r : ℤ) < (r : ℤ) := Int.emod_lt_of_pos (a - L) hrZ
  have hx₀L : L ≤ x₀ := by dsimp only [x₀]; linarith
  have hx₀U : x₀ < L + (r : ℤ) := by dsimp only [x₀]; linarith
  have hx₀_mod : x₀ ≡ a [ZMOD r] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨(a - L) / (r : ℤ), ?_⟩
    have hdiv := Int.mul_ediv_add_emod (a - L) (r : ℤ)
    dsimp only [x₀]
    linarith
  suffices hset : ((Ico L (L + (r : ℤ))).filter fun x => x ≡ a [ZMOD r]) = {x₀} by
    rw [hset, card_singleton]
  ext x
  simp only [mem_filter, mem_Ico, mem_singleton]
  constructor
  · rintro ⟨⟨hxL, hxU⟩, hmod⟩
    have hdvd : (r : ℤ) ∣ x - x₀ := Int.modEq_iff_dvd.mp (hx₀_mod.trans hmod.symm)
    rcases hdvd with ⟨t, ht⟩
    have ht_gt : -1 < t := by nlinarith
    have ht_lt : t < 1 := by nlinarith
    have ht0 : t = 0 := by omega
    have hdiff : x - x₀ = 0 := by rw [ht, ht0, mul_zero]
    linarith
  · rintro rfl
    exact ⟨⟨hx₀L, hx₀U⟩, hx₀_mod⟩

private theorem card_filter_modEq_le_one {r k : ℕ} (hr : 0 < r) (hk : k ≤ r) (L a : ℤ) :
    ((Ico L (L + (k : ℤ))).filter fun x => x ≡ a [ZMOD r]).card ≤ 1 := by
  have hkr : (k : ℤ) ≤ (r : ℤ) := Nat.cast_le.mpr hk
  calc
    ((Ico L (L + (k : ℤ))).filter fun x => x ≡ a [ZMOD r]).card
      ≤ ((Ico L (L + (r : ℤ))).filter fun x => x ≡ a [ZMOD r]).card := by
        refine card_le_card fun x hx => ?_
        simp only [mem_filter, mem_Ico] at hx ⊢
        exact ⟨⟨hx.1.1, by linarith⟩, hx.2⟩
    _ = 1 := card_filter_modEq_period hr L a

private theorem card_filter_modEq_mul {r : ℕ} (hr : 0 < r) (q : ℕ) (L a : ℤ) :
    ((Ico L (L + ((q * r : ℕ) : ℤ))).filter fun x => x ≡ a [ZMOD r]).card = q := by
  induction q with
  | zero =>
    simp
  | succ q ih =>
    have hmul : (q + 1) * r = q * r + r := Nat.succ_mul q r
    rw [hmul, ico_add_split L (q * r) r, filter_union,
      card_union_of_disjoint
        ((ico_add_disjoint L (q * r) r).mono (filter_subset _ _) (filter_subset _ _)),
      ih, card_filter_modEq_period hr (L + ((q * r : ℕ) : ℤ)) a]

private theorem card_ico_add_nat (L : ℤ) (n : ℕ) :
    (Ico L (L + (n : ℤ))).card = n := by
  simp [Int.card_Ico]

private theorem icc_eq_ico_toNat (L U : ℤ) :
    Icc L U = Ico L (L + ((U + 1 - L).toNat : ℤ)) := by
  by_cases h : L ≤ U
  · have hnn : 0 ≤ U + 1 - L := by omega
    rw [Int.toNat_of_nonneg hnn]
    ext x
    simp only [mem_Icc, mem_Ico]
    omega
  · have hnp : U + 1 - L ≤ 0 := by omega
    rw [Int.toNat_of_nonpos hnp]
    ext x
    simp only [Nat.cast_zero, add_zero, mem_Icc, mem_Ico]
    omega

theorem row_residue {r : ℕ} (hr : 0 < r) (L U a : ℤ) :
    |(r : ℝ) * (((Icc L U).filter fun x => x ≡ a [ZMOD r]).card : ℝ) -
      ((Icc L U).card : ℝ)| ≤ r := by
  let n : ℕ := (U + 1 - L).toNat
  rw [icc_eq_ico_toNat L U]
  change |(r : ℝ) * (((Ico L (L + (n : ℤ))).filter fun x => x ≡ a [ZMOD r]).card : ℝ) -
      ((Ico L (L + (n : ℤ))).card : ℝ)| ≤ (r : ℝ)
  rw [card_ico_add_nat L n]
  let q : ℕ := n / r
  let k : ℕ := n % r
  have hnk : q * r + k = n := Nat.div_add_mod' n r
  have hk_le : k ≤ r := (Nat.mod_lt n hr).le
  have hsplit :
      ((Ico L (L + (n : ℤ))).filter fun x => x ≡ a [ZMOD r]).card =
        q + ((Ico (L + ((q * r : ℕ) : ℤ)) (L + ((q * r : ℕ) : ℤ) + (k : ℤ))).filter
          fun x => x ≡ a [ZMOD r]).card := by
    rw [← hnk, ico_add_split L (q * r) k, filter_union,
      card_union_of_disjoint
        ((ico_add_disjoint L (q * r) k).mono (filter_subset _ _) (filter_subset _ _)),
      card_filter_modEq_mul hr q L a]
  set c : ℕ :=
    ((Ico (L + ((q * r : ℕ) : ℤ)) (L + ((q * r : ℕ) : ℤ) + (k : ℤ))).filter
      fun x => x ≡ a [ZMOD r]).card
  have hc_le : c ≤ 1 := card_filter_modEq_le_one hr hk_le (L + ((q * r : ℕ) : ℤ)) a
  rw [hsplit, ← hnk]
  have hrR : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc_le
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hkR : (k : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hk_le
  have hrc0 : (0 : ℝ) ≤ (r : ℝ) * (c : ℝ) := mul_nonneg hrR hc0
  have hrc1 : (r : ℝ) * (c : ℝ) ≤ (r : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hc1 hrR
  push_cast
  rw [abs_le]
  constructor <;> linarith

end
end GBDiag

import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SwitchCount
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SwitchDefs
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.TripleDef

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/SwitchOrder.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Ordering the factors in the switched sieve

Distinct prime factors give six different points of the rectangular
sieve. Products with a repeated factor cost at most H to the power 7/8,
by bounding the repeated and the remaining factor separately.
-/

noncomputable section
namespace HBFixedSieve

def switchedTriples (H : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (tripleSet H).filter fun t =>
    switchProd t % 30 = 13 ∧ (4 * switchProd t + 1).Prime ∧ 4 * switchProd t + 1 < H

private def switchRepeated (H : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 ⌊(H : ℝ) ^ ((3 : ℝ) / 8)⌋₊) ×ˢ
    (Finset.Icc 1 ⌊(H : ℝ) ^ ((1 : ℝ) / 2)⌋₊)).image
      (fun t => 4 * (t.1 * t.1 * t.2) + 1)

private theorem repeated_card {H : ℕ} (hH : 0 < H) :
    ((switchRepeated H).card : ℝ) ≤ (H : ℝ) ^ ((7 : ℝ) / 8) := by
  unfold switchRepeated
  refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
  rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel,
    Nat.cast_mul, show (7 : ℝ) / 8 = 3 / 8 + 1 / 2 by norm_num,
    Real.rpow_add (Nat.cast_pos.mpr hH)]
  exact mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
    (Nat.cast_nonneg _) (by positivity)

private theorem mem_repeated {H a b : ℕ} (hH : 0 < H) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ha' : (H : ℝ) ^ ((1 : ℝ) / 4) ≤ a) (hb' : (H : ℝ) ^ ((1 : ℝ) / 4) ≤ b)
    (hle : a * a * b ≤ H) : 4 * (a * a * b) + 1 ∈ switchRepeated H := by
  have hp : (0 : ℝ) < H := by exact_mod_cast hH
  have h : (a : ℝ) ^ 2 * b ≤ H := by rw [sq]; exact_mod_cast hle
  have ha2 : (a : ℝ) ^ 2 ≤ ((H : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp ((1 : ℝ) / 4))
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp,
      show (3 : ℝ) / 8 * ↑(2 : ℕ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left hb' (sq_nonneg _)).trans h
  have hA : (a : ℝ) ≤ (H : ℝ) ^ ((3 : ℝ) / 8) :=
    le_of_sq_le_sq ha2 (by positivity)
  have hB : (b : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 2) := by
    apply le_of_mul_le_mul_left _ (pow_pos (Real.rpow_pos_of_pos hp ((1 : ℝ) / 4)) 2)
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp,
      show (1 : ℝ) / 4 * ↑(2 : ℕ) + 1 / 2 = 1 by norm_num, Real.rpow_one,
      Real.rpow_mul_natCast hp.le]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha' 2)
      (Nat.cast_nonneg _)).trans h
  exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨ha, Nat.le_floor hA⟩, Finset.mem_Icc.mpr ⟨hb, Nat.le_floor hB⟩⟩, rfl⟩

private theorem six_orders {H p : ℕ} (hH : 0 < H)
    (hp : p ∈ switchSet H \ switchRepeated H) :
    6 ≤ ((switchedTriples H).filter (fun t => 4 * switchProd t + 1 = p)).card := by
  classical
  obtain ⟨hset, hrep⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hpH, hp, hmod, a, b, c, ha, hb, hc, ha', hb', hc', he⟩ :=
    Finset.mem_filter.mp hset
  have hpH' := Finset.mem_range.mp hpH
  have hprod : 4 * (a * b * c) + 1 = p := by omega
  have h13 : (a * b * c) % 30 = 13 := by omega
  have hab : a ≠ b := by
    rintro rfl
    exact hrep (hprod ▸ mem_repeated hH ha.one_le hc.one_le ha' hc' (by omega))
  have hac : a ≠ c := by
    rintro rfl
    rw [mul_right_comm a b a] at hprod
    exact hrep (hprod ▸ mem_repeated hH ha.one_le hb.one_le ha' hb' (by omega))
  have hbc : b ≠ c := by
    rintro rfl
    rw [show a * b * b = b * b * a by ring] at hprod
    exact hrep (hprod ▸ mem_repeated hH hb.one_le ha.one_le hb' ha' (by omega))
  let T : Finset (ℕ × ℕ × ℕ) :=
    {(a,b,c), (a,c,b), (b,a,c), (b,c,a), (c,a,b), (c,b,a)}
  have hT : T.card = 6 := by
    simp [T, Finset.card_insert_of_notMem, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  have hsize : ((a * b * c : ℕ) : ℝ) ≤ 1001 / 1000 * (H : ℝ) / 4 := by
    have hx : 4 * ((a * b * c : ℕ) : ℝ) ≤ (H : ℝ) :=
      by exact_mod_cast (show 4 * (a * b * c) ≤ H by omega)
    linarith [Nat.cast_nonneg (α := ℝ) H]
  have hs {x y z : ℕ} (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
      (hx' : (H : ℝ) ^ ((1 : ℝ) / 4) ≤ x) (hy' : (H : ℝ) ^ ((1 : ℝ) / 4) ≤ y)
      (hz' : (H : ℝ) ^ ((1 : ℝ) / 4) ≤ z) (heq : x * y * z = a * b * c) :
      (x, y, z) ∈ (switchedTriples H).filter (fun t => 4 * switchProd t + 1 = p) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_tripleSet.mpr
      ⟨hx, hy, hz, hx', hy', hz', ?_⟩, ?_⟩, ?_⟩
    · rw [heq]
      exact hsize
    · change x * y * z % 30 = 13 ∧ (4 * (x * y * z) + 1).Prime ∧ 4 * (x * y * z) + 1 < H
      rw [heq, hprod]
      exact ⟨h13, hp, hpH'⟩
    · change 4 * (x * y * z) + 1 = p
      rw [heq, hprod]
  rw [← hT]
  apply Finset.card_le_card
  intro t ht
  simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact hs ha hb hc ha' hb' hc' rfl
  · exact hs ha hc hb ha' hc' hb' (by ring)
  · exact hs hb ha hc hb' ha' hc' (by ring)
  · exact hs hb hc ha hb' hc' ha' (by ring)
  · exact hs hc ha hb hc' ha' hb' (by ring)
  · exact hs hc hb ha hc' hb' ha' (by ring)

theorem switchSet_le_ordered {H : ℕ} (hH : 0 < H) :
    ((switchSet H).card : ℝ) ≤ ((switchedTriples H).card : ℝ) / 6 +
      (H : ℝ) ^ ((7 : ℝ) / 8) := by
  let S := switchSet H \ switchRepeated H
  have h6 : S.card * 6 ≤ (switchedTriples H).card := by
    calc
      _ = ∑ _p ∈ S, (6 : ℕ) := by simp
      _ ≤ ∑ p ∈ S, ((switchedTriples H).filter (fun t => 4 * switchProd t + 1 = p)).card :=
        Finset.sum_le_sum (fun _ hp => six_orders hH hp)
      _ ≤ _ := by
        rw [Finset.sum_card_fiberwise_eq_card_filter]
        exact Finset.card_filter_le _ _
  have h1 : ((switchSet H).card : ℝ) ≤ (S.card : ℝ) + ((switchRepeated H).card : ℝ) :=
    by exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := switchSet H) (t := switchRepeated H))
  exact h1.trans (add_le_add ((le_div_iff₀ (by norm_num : (0 : ℝ) < 6)).mpr
    (by exact_mod_cast h6)) (repeated_card hH))

end HBFixedSieve

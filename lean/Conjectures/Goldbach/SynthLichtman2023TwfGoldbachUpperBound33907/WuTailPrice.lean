import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuTailAffine

/- SPDX-License-Identifier: Apache-2.0
   Integer witnesses for the three lines. The two free output variables
   are measured in units 1/D and 1/1000 respectively. -/

namespace WuChen.Tail

def CellOK (D p q B G H d : ℕ) : Prop :=
  d ≤ D ∧ d ^ 2 * 100000000 ≤ H * B * D ^ 2 ∧
    q * (D - d) ^ 2 ≤ p * (G + D) * D

instance (D p q B G H d : ℕ) : Decidable (CellOK D p q B G H d) := by
  unfold CellOK
  infer_instance

theorem CellOK.certified {D p q B G H d : ℕ} (hD : 0 < D) (hq : 0 < q)
    (hc : CellOK D p q B G H d) :
    Certified ((p : ℝ) / q) ((B : ℝ) / 100000) ((G : ℝ) / D) ((H : ℝ) / 1000) := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hle : (d : ℝ) ≤ D := by exact_mod_cast hc.1
  have h₁ : (d : ℝ) ^ 2 * 100000000 ≤ H * (B : ℝ) * D ^ 2 := by
    exact_mod_cast hc.2.1
  have h₂ : (q : ℝ) * ((D : ℝ) - d) ^ 2 ≤ (p : ℝ) * (G + (D : ℝ)) * D := by
    rw [← Nat.cast_sub hc.1]
    exact_mod_cast hc.2.2
  refine ⟨(d : ℝ) / D, by positivity, ?_, ?_⟩
  · field_simp
    nlinarith only [h₁]
  · rw [max_eq_right (sub_nonneg.mpr ((div_le_one hd).mpr hle))]
    field_simp
    nlinarith only [h₂]

structure PriceOK (m i D G H a b c : ℕ) : Prop where
  cap : CellOK D 9473 10000 33 G H a
  shift : CellOK D (3 * (m + 2 * i)) (4 * (m + i)) 54 G H b
  last : CellOK D (6 * i) (m + i) 215 G H c

instance (m i D G H a b c : ℕ) : Decidable (PriceOK m i D G H a b c) :=
  decidable_of_iff (CellOK D 9473 10000 33 G H a ∧
    CellOK D (3 * (m + 2 * i)) (4 * (m + i)) 54 G H b ∧
    CellOK D (6 * i) (m + i) 215 G H c)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.cap, h.shift, h.last⟩⟩

theorem PriceOK.price {m i D G H a b c : ℕ} (hm : 0 < m) (hi : 0 < i) (hD : 0 < D)
    (hc : PriceOK m i D G H a b c) :
    Price (2 + (i : ℝ) / m) ((G : ℝ) / D) ((H : ℝ) / 1000) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hi' : 0 < (i : ℝ) := by exact_mod_cast hi
  have hmi : 0 < (m : ℝ) + i := by positivity
  have he : 2 + (i : ℝ) / m - 1 = ((m : ℝ) + i) / m := by field_simp; ring
  refine ⟨by linarith [div_pos hi' hm'], by positivity, by positivity, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using hc.cap.certified hD (by norm_num)
  · have hh := hc.shift.certified hD (by positivity)
    push_cast at hh
    convert hh using 1
    unfold shiftSlope
    rw [he]
    field_simp
    ring
  · have hh := hc.last.certified hD (by positivity)
    push_cast at hh
    convert hh using 1
    unfold finalSlope
    rw [he]
    field_simp
    ring

end WuChen.Tail

import Mathlib

namespace KCSevenMinor

private theorem affine_projection_card {S : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℤ} {A : ℕ}
    (h : ∀ v ∈ S, |f v| ≤ (A : ℤ)) (hinj : Set.InjOn f (S : Set (ℤ × ℤ))) :
    S.card ≤ 2 * A + 1 := by
  rw [← Finset.card_image_of_injOn hinj]
  calc
    _ ≤ (Finset.Icc (-(A : ℤ)) (A : ℤ)).card := by
      apply Finset.card_le_card
      intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_Icc.mpr (abs_le.mp (h v hv))
    _ = _ := by rw [Int.card_Icc]; omega

/-- An affine determinant equation in a box has at most one solution per coordinate
when its other coordinate has a nonzero coefficient. -/
theorem card_box_det_eq (S : Finset (ℤ × ℤ)) (A B : ℕ) {m n C : ℤ}
    (hnonzero : m ≠ 0 ∨ n ≠ 0)
    (hS : ∀ z ∈ S, |z.1| ≤ (A : ℤ) ∧ |z.2| ≤ (B : ℤ) ∧ m * z.2 - n * z.1 = C) :
    S.card ≤ 2 * max A B + 1 := by
  by_cases hm : m = 0
  · have hn := hnonzero.resolve_left (not_not_intro hm)
    have hcard : S.card ≤ 2 * B + 1 := by
      apply affine_projection_card (fun z hz => (hS z hz).2.1)
      intro v hv w hw h
      have hv' := (hS v hv).2.2
      have hw' := (hS w hw).2.2
      have hmuleq : n * v.1 = n * w.1 := by linear_combination -hv' + hw' + (v.2 - w.2) * hm
      exact Prod.ext (mul_left_cancel₀ hn hmuleq) h
    exact hcard.trans (by omega : 2 * B + 1 ≤ 2 * max A B + 1)
  · have hcard : S.card ≤ 2 * A + 1 := by
      apply affine_projection_card (fun z hz => (hS z hz).1)
      intro v hv w hw h
      have hv' := (hS v hv).2.2
      have hw' := (hS w hw).2.2
      have hmuleq : m * v.2 = m * w.2 := by linear_combination hv' - hw' + n * h
      exact Prod.ext h (mul_left_cancel₀ hm hmuleq)
    exact hcard.trans (by omega : 2 * A + 1 ≤ 2 * max A B + 1)

private theorem quotient_index_range {z : ℤ} {A M : ℕ} (hM : 0 < M)
    (hz : |z| ≤ (A : ℤ)) :
    ((z + (A : ℤ)) / (M : ℤ)).toNat ∈ Finset.range (2 * A / M + 1) := by
  have hb := (abs_le.mp hz).2
  have hcast : 0 < (M : ℤ) := by exact_mod_cast hM
  have hupper : z + (A : ℤ) ≤ (↑(2 * A) : ℤ) := by omega
  have h := Int.ediv_le_ediv hcast hupper
  rw [← Int.natCast_ediv] at h
  have hN := Int.toNat_le_toNat h
  rw [Int.toNat_natCast] at hN
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le hN)

private theorem quotient_index_inj {x y : ℤ} {A M : ℕ} (hx : |x| ≤ (A : ℤ))
    (hy : |y| ≤ (A : ℤ)) (hmod : x % (M : ℤ) = y % (M : ℤ))
    (hq : ((x + (A : ℤ)) / (M : ℤ)).toNat = ((y + (A : ℤ)) / (M : ℤ)).toNat) :
    x = y := by
  have hx0 := (abs_le.mp hx).1
  have hy0 := (abs_le.mp hy).1
  have hq' := congrArg (fun n : ℕ => (n : ℤ)) hq
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by positivity)),
    Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by positivity))] at hq'
  have hmod' : (x + (A : ℤ)) % (M : ℤ) = (y + (A : ℤ)) % (M : ℤ) := by
    rw [Int.add_emod x, Int.add_emod y, hmod]
  have heqX := Int.emod_add_ediv_mul (x + (A : ℤ)) (M : ℤ)
  have heqY := Int.emod_add_ediv_mul (y + (A : ℤ)) (M : ℤ)
  rw [hmod', hq', heqY] at heqX
  omega

/-- Count points in a single residue class in a box with integer half-widths. -/
theorem card_box_single_residue (S : Finset (ℤ × ℤ)) (A B M : ℕ) (hM : 0 < M)
    (r s : ℤ) (hS : ∀ v ∈ S, |v.1| ≤ (A : ℤ) ∧ |v.2| ≤ (B : ℤ) ∧
      v.1 % (M : ℤ) = r ∧ v.2 % (M : ℤ) = s) :
    S.card ≤ (2 * A / M + 1) * (2 * B / M + 1) := by
  let index (v : ℤ × ℤ) :=
    (((v.1 + (A : ℤ)) / (M : ℤ)).toNat, ((v.2 + (B : ℤ)) / (M : ℤ)).toNat)
  have hinj : Set.InjOn index (S : Set (ℤ × ℤ)) := by
    intro v hv w hw h
    obtain ⟨hvA, hvB, hvr, hvs⟩ := hS v hv
    obtain ⟨hwA, hwB, hwr, hws⟩ := hS w hw
    exact Prod.ext
      (quotient_index_inj hvA hwA (hvr.trans hwr.symm) (congrArg Prod.fst h))
      (quotient_index_inj hvB hwB (hvs.trans hws.symm) (congrArg Prod.snd h))
  rw [← Finset.card_image_of_injOn hinj]
  calc
    _ ≤ (Finset.range (2 * A / M + 1) ×ˢ Finset.range (2 * B / M + 1)).card := by
      apply Finset.card_le_card
      intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_product.mpr
        ⟨quotient_index_range hM (hS v hv).1, quotient_index_range hM (hS v hv).2.1⟩
    _ = _ := by rw [Finset.card_product, Finset.card_range, Finset.card_range]

/-- The box contribution to the partially returning row in Appendix C.8. -/
theorem card_box_return_weight (S : Finset (ℤ × ℤ)) (A B Z : ℕ) (hZ : 0 < Z)
    (r s : ℤ) (hS : ∀ v ∈ S, |v.1| ≤ (A : ℤ) ∧ |v.2| ≤ (B : ℤ) ∧
      v.1 % (Z : ℤ) = r ∧ v.2 % (Z : ℤ) = s)
    {Y K E : ℝ} (hY : 0 < Y) (hK : 0 ≤ K)
    (hA : (A : ℝ) ≤ K * Y ^ (4 / 5 : ℝ)) (hB : (B : ℝ) ≤ K * Y ^ (4 / 5 : ℝ))
    (hAB : (A : ℝ) * (B : ℝ) ≤ K * Y)
    (h1Z : 1 / (Z : ℝ) ≤ E) (hZY : (Z : ℝ) / Y ≤ 4 * E) :
    (S.card : ℝ) * ((Z : ℝ) / Y) ≤ 4 * (K + 1) * (E + Y ^ (-1 / 5 : ℝ)) := by
  let z : ℝ := Z
  have hz : 0 < z := by
    dsimp only [z]
    exact_mod_cast hZ
  have hcount : (S.card : ℝ) ≤ (2 * (A : ℝ) / z + 1) * (2 * (B : ℝ) / z + 1) := by
    have hcount₀ := card_box_single_residue S A B Z hZ r s hS
    have hcount₁ :
        (S.card : ℝ) ≤ ((2 * A / Z : ℕ) + 1 : ℝ) * ((2 * B / Z : ℕ) + 1 : ℝ) := by
      exact_mod_cast hcount₀
    refine hcount₁.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · have hd := (Nat.cast_div_le (α := ℝ) (m := 2 * A) (n := Z))
      push_cast at hd
      exact add_le_add hd le_rfl
    · have hd := (Nat.cast_div_le (α := ℝ) (m := 2 * B) (n := Z))
      push_cast at hd
      exact add_le_add hd le_rfl
  have hE : 0 ≤ E := (one_div_pos.mpr hz).le.trans h1Z
  have hAB' : (A : ℝ) * (B : ℝ) / Y ≤ K := (div_le_iff₀ hY).mpr hAB
  have hY' : Y ^ (4 / 5 : ℝ) / Y = Y ^ (-1 / 5 : ℝ) := by
    rw [← Real.rpow_sub_one hY.ne']
    congr 1
    ring
  calc
    _ ≤ (2 * (A : ℝ) / z + 1) * (2 * (B : ℝ) / z + 1) * (z / Y) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = 4 * ((A : ℝ) * (B : ℝ) / Y) * (1 / z) + (2 * (A : ℝ) + 2 * (B : ℝ)) / Y +
        z / Y := by field_simp; ring
    _ ≤ 4 * K * E + (4 * K * Y ^ (4 / 5 : ℝ)) / Y + 4 * E := by
      apply add_le_add _ hZY
      apply add_le_add
      · gcongr
      · apply div_le_div_of_nonneg_right _ hY.le
        linarith
    _ ≤ _ := by
      rw [mul_div_assoc, hY']
      nlinarith [Real.rpow_nonneg hY.le (-1 / 5 : ℝ)]

end KCSevenMinor

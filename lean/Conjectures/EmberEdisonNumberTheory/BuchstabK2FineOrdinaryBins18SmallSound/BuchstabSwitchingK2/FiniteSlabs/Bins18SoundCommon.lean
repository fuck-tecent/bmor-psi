import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinCore.BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieve

/-! Rounding inequalities and prime sets for high-precision bins. -/

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Sound

open scoped BigOperators
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

lemma le_ceilDivNat_real (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDivNat a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  have hnat : a ≤ ceilDivNat a b * b := by
    unfold ceilDivNat
    have hdm := Nat.div_add_mod (a + b - 1) b
    have hlt := Nat.mod_lt (a + b - 1) hb
    lia
  exact_mod_cast hnat
lemma nat_div_real_le (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma int_ediv_real_le (a b : ℤ) (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [le_div_iff₀ hbR]
  have h1 : (a / b) * b ≤ a := by
    have hdm := Int.mul_ediv_add_emod a b
    have hnn := Int.emod_nonneg a (ne_of_gt hb)
    lia
  exact_mod_cast h1
lemma bin_eps16_eq {stepInv stride j : ℕ} (hs : 0 < stepInv)
    (hprod : stepInv * stride = 16) (hj : j * stride ≤ 304) :
    oddPrimesInBin (binLo stepInv j) (binHi stepInv j) =
      oddPrimesIoc (eps16 ((j - 1) * stride)) (eps16 (j * stride)) := by
  have hsR : (stepInv : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hpR : (stepInv : ℝ) * (stride : ℝ) = 16 := by exact_mod_cast hprod
  have hstR : (stride : ℝ) ≠ 0 := by intro h; rw [h, mul_zero] at hpR; norm_num at hpR
  have hj_sub : (j - 1) * stride ≤ 304 :=
    (Nat.mul_le_mul_right stride (Nat.sub_le j 1)).trans hj
  have hA : Nat.floor (Real.exp (binLo stepInv j)) = eps16 ((j - 1) * stride) := by
    rw [eps16_eq_floor_exp hj_sub]
    congr 2
    unfold binLo
    rw [Nat.cast_mul, ← hpR]
    field_simp [hsR, hstR]
  have hB : Nat.floor (Real.exp (binHi stepInv j)) = eps16 (j * stride) := by
    rw [eps16_eq_floor_exp hj]
    congr 2
    unfold binHi
    rw [Nat.cast_mul, ← hpR]
    field_simp [hsR, hstR]
  unfold oddPrimesInBin
  rw [hA, hB]

lemma oddPrimesIoc_eq_image_idx {A B : ℕ} (hA : 1 ≤ A) :
    oddPrimesIoc A B = (oddPrimesIdx ((A + 1) / 2) ((B + 1) / 2)).image (fun i => 2 * i + 1) := by
  ext p
  simp only [oddPrimesIoc, oddPrimesIdx, Finset.mem_filter, Finset.mem_Ioc,
    Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hpA, hpB⟩, hp, hp2⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · lia
      · exact h
    refine ⟨p / 2, ⟨⟨by lia, by lia⟩, by rwa [show 2 * (p / 2) + 1 = p by lia]⟩, by lia⟩
  · rintro ⟨i, ⟨⟨h1, h2⟩, hp⟩, rfl⟩
    exact ⟨⟨by lia, by lia⟩, hp, by lia⟩
lemma oddPrimesIdx_union_disj {L0 L1 L2 : ℕ} (h1 : L0 ≤ L1) (h2 : L1 ≤ L2) :
    oddPrimesIdx L0 L2 = oddPrimesIdx L0 L1 ∪ oddPrimesIdx L1 L2 ∧
      Disjoint (oddPrimesIdx L0 L1) (oddPrimesIdx L1 L2) := by
  constructor
  · ext i
    simp only [oddPrimesIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨ha, hb⟩, hp⟩
      by_cases hlt : i < L1
      · exact Or.inl ⟨⟨ha, hlt⟩, hp⟩
      · exact Or.inr ⟨⟨by lia, hb⟩, hp⟩
    · rintro (⟨⟨ha, hb⟩, hp⟩ | ⟨⟨ha, hb⟩, hp⟩)
      · exact ⟨⟨ha, lt_of_lt_of_le hb h2⟩, hp⟩
      · exact ⟨⟨h1.trans ha, hb⟩, hp⟩
  · rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [oddPrimesIdx, Finset.mem_filter, Finset.mem_Ico] at hi1 hi2
    lia

lemma eps16_ge_one {j : ℕ} (hj : j ≤ 304) : 1 ≤ eps16 j := by
  rw [eps16_eq_floor_exp hj]
  exact Nat.le_floor (Real.one_le_exp (by positivity))

lemma eps16_mono_le {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 304) : eps16 a ≤ eps16 b := by
  rw [eps16_eq_floor_exp (hab.trans hb), eps16_eq_floor_exp hb]
  exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hab) (by norm_num)))

end BuchstabSwitchingK2.FiniteSlabs.Bins18Sound

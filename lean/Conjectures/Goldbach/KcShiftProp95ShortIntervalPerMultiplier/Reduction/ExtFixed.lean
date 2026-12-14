import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Reduction.ExtCore
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Bad.SCell
namespace KcShift95.Reduction
open scoped BigOperators
open Classical MeasureTheory KcThm26.BadB.Sh
noncomputable section

def extBad (ε : ℝ) (pos : Bool) (P : ℝ → Prop) (r : ℝ) : Prop :=
  ∃ s : ℝ, (if pos then 0 ≤ s ∧ s ≤ ε else -ε ≤ s ∧ s ≤ 0) ∧ ¬ P (-r+s)

lemma badIntervals_extBad (G : ℕ) (ε : ℝ) (pos : Bool) (P : ℝ → Prop) :
    badIntervals G (extBad ε pos P) ⊆ extGrid G ε pos P := by
  intro i hi
  obtain ⟨hi, r, hr0, hr1, _, _, s, hs, hp⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi, r, s, hr0, hr1, hs, hp⟩

lemma extBad_card (G : ℕ) (hG : 1 ≤ G) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hεG : ε ≤ 16/(G : ℝ)) (pos : Bool) (P : ℝ → Prop)
    (hper : ∀ r : ℝ, ∀ m : ℤ, P (r+m) ↔ P r) (μ : ℝ)
    (hmeas : volume.real (Set.Icc (0 : ℝ) 1 ∩ {r | ¬ P r}) ≤ μ)
    (Z : Finset ℝ) (hZ01 : ∀ z ∈ Z, 0 ≤ z ∧ z < 1)
    (hsw : ∀ r r' : ℝ, r ≤ r' → (∀ z ∈ Z, ∀ m : ℤ, ¬ (r ≤ z+m ∧ z+m ≤ r')) →
      (P r ↔ P r')) :
    ((badIntervals G (extBad ε pos P)).card : ℝ) ≤
      (G : ℝ)*min 1 μ + 54*(Z.card : ℝ) := by
  have hμ : volume.real (Set.Icc (0 : ℝ) 1 ∩ {r | ¬ P r}) ≤ min 1 μ := by
    refine le_min ?_ hmeas
    have hf : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by simp
    have hm := measureReal_mono (μ := volume)
      (Set.inter_subset_left (s := Set.Icc (0 : ℝ) 1) (t := {r | ¬ P r})) hf
    simpa [Real.volume_real_Icc] using hm
  exact (Nat.cast_le.mpr (Finset.card_le_card (badIntervals_extBad G ε pos P))).trans
    (extGrid_card_le G hG ε hε0 hε1 hεG pos P hper (min 1 μ) hμ Z hZ01 hsw)

lemma actual_extBad (N A B x y r ε : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hx : A ≤ x) (hy : B ≤ y) (hε : |N|/(A*B) ≤ ε)
    (P : ℝ → Prop) (hper : ∀ r : ℝ, ∀ m : ℤ, P (r+m) ↔ P r)
    (hp : ¬ P (Int.fract (-r+N/(x*y)))) : extBad ε (decide (0 ≤ N)) P r := by
  refine ⟨N/(x*y), actual_shift_small N A B x y ε hA hB hx hy hε, ?_⟩
  intro h
  apply hp
  have he : Int.fract (-r+N/(x*y))+(⌊-r+N/(x*y)⌋ : ℤ) = -r+N/(x*y) := by
    rw [Int.fract]; ring
  exact (hper _ _).mp (he ▸ h)

/-- Fixed physical shift fits inside one grid step once the scale is large. -/
lemma grid_resolution {H δ c₀ N A B : ℝ} (hH : 1 ≤ H) (hδ : 0 ≤ δ)
    (hc : c₀/6 ≤ δ) (hN : 2*|N| ≤ H^δ) (hA : H^δ ≤ A) (hB : H^δ ≤ B) :
    let G := ⌈H^(c₀/6)⌉₊
    1 ≤ G ∧ |N|/(A*B) ≤ 1/(G : ℝ) ∧ |N|/(A*B) ≤ 1 ∧
      |N|/(A*B) ≤ 16/(G : ℝ) := by
  let G := ⌈H^(c₀/6)⌉₊
  have hH0 : 0 < H := by linarith
  have hX1 : 1 ≤ H^δ := Real.one_le_rpow hH hδ
  have hX0 : 0 < H^δ := by linarith
  have hpow : 0 < H^(c₀/6) := Real.rpow_pos_of_pos hH0 _
  have hG1 : 1 ≤ G := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpow).ne'
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG1
  have hGhi : (G : ℝ) ≤ 2*H^δ := by
    have h1 := (Nat.ceil_lt_add_one hpow.le).le
    have h2 := Real.rpow_le_rpow_of_exponent_le hH hc
    dsimp only [G]; linarith
  have hAB0 : 0 < A*B := mul_pos (hX0.trans_le hA) (hX0.trans_le hB)
  have hAB : (H^δ)^2 ≤ A*B := by
    have := mul_le_mul hA hB hX0.le (hX0.trans_le hA).le
    simpa [pow_two] using this
  have hNG : |N| *(G : ℝ) ≤ A*B := by
    calc |N| *(G : ℝ) ≤ |N| *(2*H^δ) := mul_le_mul_of_nonneg_left hGhi (abs_nonneg N)
      _ ≤ (H^δ)^2 := by nlinarith
      _ ≤ A*B := hAB
  have hbound : |N|/(A*B) ≤ 1/(G : ℝ) := by
    rw [div_le_div_iff₀ hAB0 hGr]
    simpa using hNG
  have hG1r : (1 : ℝ) ≤ G := by exact_mod_cast hG1
  exact ⟨hG1, hbound, hbound.trans (by simpa using one_div_le_one_div_of_le zero_lt_one hG1r),
    hbound.trans (div_le_div_of_nonneg_right (by norm_num) hGr.le)⟩

lemma cellProp_shrink {X δ c₀ c₁ C_F : ℝ} {N : ℤ} (hX : 1 ≤ X) (hC : 0 ≤ C_F)
    (hc : c₁ ≤ c₀) (hcell : CellProp X N δ c₀ C_F) : CellProp X N δ c₁ C_F := by
  intro D Y M N₀ c a G i j₁ j₀ hD hY hM hN₀ hNM hcs has hca hcN haN hS hline hG hi
  have hS' := hS.trans (Real.rpow_le_rpow_of_exponent_le hX hc)
  refine (hcell D Y M N₀ c a G i j₁ j₀ hD hY hM hN₀ hNM hcs has hca hcN haN hS' hline hG hi).trans ?_
  have he := Real.rpow_le_rpow_of_exponent_le hX (neg_le_neg hc)
  have e1 := mul_le_mul_of_nonneg_left he (mul_nonneg hC (by positivity : 0 ≤ ((c*a : ℕ) : ℝ)^5))
  exact mul_le_mul_of_nonneg_left (add_le_add_right e1 _) (by positivity)

theorem cell_small_exponent {δ : ℝ} (hδ : 0 < δ) (N : ℤ) (hN : N ≠ 0) :
    ∃ c₀ C_F : ℝ, 0 < c₀ ∧ c₀ ≤ δ ∧ 0 < C_F ∧ ∃ H₀ : ℕ,
      ∀ H : ℕ, H₀ ≤ H → CellProp (H : ℝ) N δ c₀ C_F := by
  obtain ⟨c, CF, hc, hCF, X₀, hcell⟩ := cellProp_of_fiber
    KcShiftTII.C1.fiberEquiShift hδ N hN
  refine ⟨min c δ, CF, lt_min hc hδ, min_le_right _ _, hCF, max 1 ⌈X₀⌉₊, ?_⟩
  intro H hH
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast (le_max_left 1 ⌈X₀⌉₊).trans hH
  have hXH : X₀ ≤ (H : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 ⌈X₀⌉₊).trans hH)
  exact cellProp_shrink hH1 hCF.le (min_le_left _ _) (hcell H hXH)
end
end KcShift95.Reduction

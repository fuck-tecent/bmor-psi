import Conjectures.Goldbach.Ogp12ErdosDistinct.Annuli

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset Filter MeasureTheory
noncomputable section

def diskIndices (V : ℝ) := Icc 1 ⌊V⌋₊ ×ˢ (range (⌊V⌋₊ + 1) ×ˢ range (⌊V⌋₊ + 1))

def diskInterval (D : ℝ) (u a : ℕ) : Set ℝ := Set.Icc (a / (u : ℝ) - D) (a / (u : ℝ) + D)

def diskBox (D : ℝ) (i : ℕ × ℕ × ℕ) := diskInterval D i.1 i.2.1 ×ˢ diskInterval D i.1 i.2.2

def diskCover (V D : ℝ) := ⋃ i ∈ diskIndices V, diskBox D i

lemma diskCover_finite (V D : ℝ) : volume (diskCover V D) < ⊤ := by
  apply measure_biUnion_lt_top (diskIndices V).finite_toSet
  intro i _
  exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top

lemma diskCover_measurable (V D : ℝ) : MeasurableSet (diskCover V D) := by
  apply MeasurableSet.biUnion (diskIndices V).countable_toSet
  exact fun _ _ => measurableSet_Icc.prod measurableSet_Icc

lemma diskCover_volume {V D : ℝ} (hv : 1 ≤ V) (hd : 0 ≤ D) :
    volume.real (diskCover V D) ≤ 16 * V ^ 3 * D ^ 2 := by
  have hv' : 0 ≤ V := by linarith
  have hcard : ((diskIndices V).card : ℝ) ≤ V * ((2 * V) * (2 * V)) := by
    simp only [diskIndices, card_product, Nat.card_Icc, Nat.add_sub_cancel, card_range, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    have hl := Nat.floor_le hv'
    gcongr <;> linarith
  have hi (u a : ℕ) : volume.real (diskInterval D u a) = 2 * D := by
    rw [diskInterval, Real.volume_real_Icc, max_eq_left (by linarith)]; ring
  refine (measureReal_biUnion_finset_le (μ := volume) (diskIndices V) (diskBox D)).trans ?_
  have hb (i : ℕ × ℕ × ℕ) : volume.real (diskBox D i) = (2 * D) * (2 * D) := by
    rw [diskBox, Measure.volume_eq_prod, measureReal_prod_prod, hi, hi]
  simp_rw [hb]
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 2 * D * (2 * D))).trans_eq (by ring)

lemma diskInterval_lift {u : ℕ} (hu : 0 < u) {t D : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {a : ℤ} (ha : |t - a / (u : ℝ)| ≤ D) : ∃ b : ℕ, b ≤ u ∧ t ∈ diskInterval D u b := by
  obtain ⟨ht₀, ht₁⟩ := ht
  have hu' : 0 < (u : ℝ) := Nat.cast_pos.mpr hu
  have hd := (abs_nonneg _).trans ha
  rw [abs_le] at ha
  by_cases h₀ : a < 0
  · have hneg := div_nonpos_of_nonpos_of_nonneg (show (a : ℝ) ≤ 0 by exact_mod_cast h₀.le) hu'.le
    refine ⟨0, Nat.zero_le _, ?_⟩
    simp only [diskInterval, Set.mem_Icc, Nat.cast_zero, zero_div]; constructor <;> linarith
  by_cases h₁ : (u : ℤ) < a
  · have hpos := (one_le_div hu').mpr (show (u : ℝ) ≤ a by exact_mod_cast h₁.le)
    refine ⟨u, le_rfl, ?_⟩
    rw [diskInterval, Set.mem_Icc, div_self hu'.ne']; constructor <;> linarith
  refine ⟨a.toNat, by omega, ?_⟩
  have he : (a.toNat : ℝ) = a := by exact_mod_cast Int.toNat_of_nonneg (le_of_not_gt h₀)
  rw [diskInterval, Set.mem_Icc, he]; constructor <;> linarith

lemma mem_diskCover {V D : ℝ} {t : ℝ × ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    {u : ℕ} (hu : 0 < u) (hu' : (u : ℝ) ≤ V) {a b : ℤ}
    (hx : |t.1 - a / (u : ℝ)| ≤ D) (hy : |t.2 - b / (u : ℝ)| ≤ D) : t ∈ diskCover V D := by
  obtain ⟨a', ha, hx'⟩ := diskInterval_lift hu ht.1 hx
  obtain ⟨b', hb, hy'⟩ := diskInterval_lift hu ht.2 hy
  have hf := Nat.le_floor hu'
  exact Set.mem_iUnion₂.mpr ⟨(u, a', b'), mem_product.mpr ⟨mem_Icc.mpr ⟨hu, hf⟩, mem_product.mpr
    ⟨mem_range.mpr (by dsimp; omega), mem_range.mpr (by dsimp; omega)⟩⟩, hx', hy'⟩

lemma diskCover_bound {V D M : ℝ} {f : ℤ × ℤ → ℂ} (hs : diskSaving V D M f)
    {t : ℝ × ℝ} (ht : t ∈ diskCover V D) : ‖fourier f t.1 t.2‖ ≤ M := by
  obtain ⟨⟨u, a, b⟩, hi, ht⟩ := Set.mem_iUnion₂.mp ht
  obtain ⟨hu, hu'⟩ := mem_Icc.mp (mem_product.mp hi).1
  change 1 ≤ u at hu
  change u ≤ ⌊V⌋₊ at hu'
  have hv : 0 ≤ V := by
    by_contra! h; rw [Nat.floor_of_nonpos h.le] at hu'; omega
  have h := hs u hu ((Nat.cast_le.mpr hu').trans (Nat.floor_le hv)) a b
    (t.1 - a / (u : ℝ)) (t.2 - b / (u : ℝ))
  simp only [Int.cast_natCast, add_sub_cancel] at h
  change t.1 ∈ diskInterval D u a ∧ t.2 ∈ diskInterval D u b at ht
  simp only [diskInterval, Set.mem_Icc] at ht
  apply h <;> rw [abs_le] <;> constructor <;> linarith

theorem disk_integral_bound {V D M : ℝ} (hv : 1 ≤ V) (hd : 0 ≤ D)
    {f : ℤ × ℤ → ℂ} (hs : diskSaving V D M f) {S : Set (ℝ × ℝ)} (hS : S ⊆ diskCover V D) :
    (∫ t in S, ‖fourier f t.1 t.2‖ ^ 2) ≤ M ^ 2 * (16 * V ^ 3 * D ^ 2) := by
  have hf := diskCover_finite V D
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const ((measure_mono hS).trans_lt hf) ?_).trans
    (mul_le_mul_of_nonneg_left ((measureReal_mono hS hf.ne).trans (diskCover_volume hv hd)) (sq_nonneg M))
  intro t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (diskCover_bound hs (hS ht)) 2

theorem small_disk_integral (E J : ℕ) : ∀ᶠ Y : ℝ in atTop,
    ∀ oddOnly : Bool, ∀ lower upper : ℕ, (upper : ℝ) ≤ Y → ∀ S : Set (ℝ × ℝ),
    S ⊆ diskCover (Real.log Y ^ E) (Real.log Y ^ E / Real.sqrt Y) →
    (∫ t in S, ‖fourier (mobiusBand oddOnly lower upper) t.1 t.2‖ ^ 2) ≤ Y / Real.log Y ^ J := by
  let k := J + 5 * E + 1
  filter_upwards [eventually_gt_atTop 1, log_large 16, band_saving E k] with Y hy hl he
  intro oddOnly lower upper hu S hS
  have hy' : 0 < Y := by linarith
  have hl' : 1 ≤ Real.log Y := by linarith
  have hl'' := Real.log_pos hy
  have hm : Y / Real.log Y ^ k ≤ Y := div_le_self hy'.le (one_le_pow₀ hl')
  refine (disk_integral_bound (one_le_pow₀ hl') (by positivity) (he oddOnly lower upper hu) hS).trans ?_
  rw [sq (Y / _), div_pow, Real.sq_sqrt hy'.le]
  calc
    _ ≤ Y * (Y / Real.log Y ^ k) * (16 * (Real.log Y ^ E) ^ 3 * ((Real.log Y ^ E) ^ 2 / Y)) := by gcongr
    _ = 16 / Real.log Y * (Y / Real.log Y ^ J) := by
      rw [show Real.log Y ^ k = Real.log Y ^ J * (Real.log Y ^ E) ^ 5 * Real.log Y by
        rw [← pow_mul, mul_comm E, ← pow_add, ← pow_succ]]
      field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one hl'').mpr hl)

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi

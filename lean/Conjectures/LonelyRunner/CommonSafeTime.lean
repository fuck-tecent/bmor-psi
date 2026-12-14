import Mathlib

open MeasureTheory Set

private noncomputable def rho (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

private lemma rho_le_abs_sub_int (x : ℝ) (k : ℤ) : rho x ≤ |x - (k : ℝ)| := by
  dsimp only [rho]
  have h0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have h1 : Int.fract x < 1 := Int.fract_lt_one x
  have hEq : x - (k : ℝ) = ((⌊x⌋ - k : ℤ) : ℝ) + Int.fract x := by
    rw [Int.fract]
    push_cast
    ring
  rw [hEq]
  set d : ℤ := ⌊x⌋ - k
  by_cases hd0 : d = 0
  · rw [hd0, Int.cast_zero, zero_add, abs_of_nonneg h0]
    exact min_le_left _ _
  · by_cases hdm1 : d = -1
    · rw [hdm1, Int.cast_neg, Int.cast_one]
      have hneg : (-1 : ℝ) + Int.fract x ≤ 0 := by linarith
      rw [abs_of_nonpos hneg]
      have : -((-1 : ℝ) + Int.fract x) = 1 - Int.fract x := by ring
      rw [this]
      exact min_le_right _ _
    · have hcase : 1 ≤ d ∨ d ≤ -2 := by omega
      rcases hcase with hge | hle
      · have hgeR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hge
        have hpos : 0 ≤ (d : ℝ) + Int.fract x := by linarith
        rw [abs_of_nonneg hpos]
        exact le_trans (min_le_left _ _) (by linarith)
      · have hleR : (d : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hle
        have hneg : (d : ℝ) + Int.fract x ≤ 0 := by linarith
        rw [abs_of_nonpos hneg]
        exact le_trans (min_le_right _ _) (by linarith)

private lemma exists_int_rho_eq (x : ℝ) : ∃ k : ℤ, rho x = |x - (k : ℝ)| := by
  dsimp only [rho]
  have h0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have h1 : Int.fract x < 1 := Int.fract_lt_one x
  rcases le_total (Int.fract x) (1 - Int.fract x) with hle | hge
  · refine ⟨⌊x⌋, ?_⟩
    rw [min_eq_left hle, Int.fract, abs_of_nonneg (by rw [← Int.fract]; exact h0)]
  · refine ⟨⌊x⌋ + 1, ?_⟩
    rw [min_eq_right hge]
    have hEq : x - ((⌊x⌋ + 1 : ℤ) : ℝ) = -(1 - Int.fract x) := by
      rw [Int.fract]
      push_cast
      ring
    rw [hEq, abs_neg, abs_of_nonneg (by linarith)]

private lemma rho_add_le (x y : ℝ) : rho (x + y) ≤ rho x + rho y := by
  obtain ⟨kx, hkx⟩ := exists_int_rho_eq x
  obtain ⟨ky, hky⟩ := exists_int_rho_eq y
  calc
    rho (x + y) ≤ |(x + y) - ((kx + ky : ℤ) : ℝ)| := rho_le_abs_sub_int (x + y) (kx + ky)
    _ = |(x - (kx : ℝ)) + (y - (ky : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (kx : ℝ)| + |y - (ky : ℝ)| := abs_add_le _ _
    _ = rho x + rho y := by rw [hkx, hky]

private lemma rho_continuous : Continuous rho := by
  have hlip : LipschitzWith 1 rho := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_le]
    have h1 : rho x - rho y ≤ |x - y| := by
      have ha : rho x ≤ rho y + rho (x - y) := by
        simpa [add_sub_cancel] using rho_add_le y (x - y)
      have hb : rho (x - y) ≤ |x - y| := by
        simpa using rho_le_abs_sub_int (x - y) 0
      linarith
    have h2 : rho y - rho x ≤ |x - y| := by
      have ha : rho y ≤ rho x + rho (y - x) := by
        simpa [add_sub_cancel] using rho_add_le x (y - x)
      have hb : rho (y - x) ≤ |y - x| := by
        simpa using rho_le_abs_sub_int (y - x) 0
      rw [abs_sub_comm] at hb
      linarith
    exact ⟨by linarith, h1⟩
  exact hlip.continuous

private lemma rho_add_int (x : ℝ) (k : ℤ) : rho (x + (k : ℝ)) = rho x := by
  dsimp only [rho]
  rw [Int.fract_add_intCast]

private lemma volume_Icc_unit_inter_rho_lt (c δ : ℝ) (hδ0 : 0 < δ) :
    volume (Icc c (c + 1) ∩ {u : ℝ | rho u < δ}) ≤ ENNReal.ofReal (2 * δ) := by
  set F : Set ℝ := {u : ℝ | rho u < δ}
  have hF_shift : ∀ (m : ℤ), (fun x : ℝ => x + (m : ℝ)) ⁻¹' F = F := by
    intro m
    ext x
    simp only [mem_preimage, mem_ofPred_eq, F, rho_add_int]
  have hIcc_eq_Ico : volume (Icc c (c + 1) ∩ F) = volume (Ico c (c + 1) ∩ F) := by
    have hsub : Icc c (c + 1) ∩ F ⊆ (Ico c (c + 1) ∩ F) ∪ {c + 1} := by
      intro x ⟨⟨hx1, hx2⟩, hxF⟩
      rcases lt_or_eq_of_le hx2 with hlt | rfl
      · exact Or.inl ⟨⟨hx1, hlt⟩, hxF⟩
      · exact Or.inr rfl
    refine le_antisymm ?_ (measure_mono (inter_subset_inter_left F Ico_subset_Icc_self))
    calc
      volume (Icc c (c + 1) ∩ F)
          ≤ volume ((Ico c (c + 1) ∩ F) ∪ {c + 1}) := measure_mono hsub
      _ ≤ volume (Ico c (c + 1) ∩ F) + volume ({c + 1} : Set ℝ) := measure_union_le _ _
      _ = volume (Ico c (c + 1) ∩ F) := by simp
  rw [hIcc_eq_Ico]
  set m : ℤ := ⌊c⌋
  set f : ℝ := Int.fract c
  have hf0 : 0 ≤ f := Int.fract_nonneg c
  have hf1 : f < 1 := Int.fract_lt_one c
  have hc_eq : c = (m : ℝ) + f := by dsimp only [m, f]; rw [Int.fract]; ring
  have hsplit : Ico c (c + 1) ∩ F ⊆
      (Ico ((m : ℝ) + f) ((m : ℝ) + 1) ∩ F) ∪ (Ico ((m : ℝ) + 1) ((m : ℝ) + 1 + f) ∩ F) := by
    intro x ⟨⟨hx1, hx2⟩, hxF⟩
    rw [hc_eq] at hx1 hx2
    by_cases hx : x < (m : ℝ) + 1
    · exact Or.inl ⟨⟨hx1, hx⟩, hxF⟩
    · push Not at hx
      exact Or.inr ⟨⟨hx, by linarith⟩, hxF⟩
  have hvol1 : volume (Ico ((m : ℝ) + f) ((m : ℝ) + 1) ∩ F) = volume (Ico f 1 ∩ F) := by
    have hpre : (fun x : ℝ => x + (m : ℝ)) ⁻¹' (Ico ((m : ℝ) + f) ((m : ℝ) + 1) ∩ F) =
        Ico f 1 ∩ F := by
      rw [preimage_inter, hF_shift m]
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Ico]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
    rw [← hpre, measure_preimage_add_right]
  have hvol2 : volume (Ico ((m : ℝ) + 1) ((m : ℝ) + 1 + f) ∩ F) = volume (Ico 0 f ∩ F) := by
    have hpre : (fun x : ℝ => x + ((m + 1 : ℤ) : ℝ)) ⁻¹'
        (Ico ((m : ℝ) + 1) ((m : ℝ) + 1 + f) ∩ F) = Ico 0 f ∩ F := by
      rw [preimage_inter, hF_shift (m + 1)]
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Ico, Int.cast_add, Int.cast_one]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
    rw [← hpre, measure_preimage_add_right]
  have hdisj : Disjoint (Ico 0 f ∩ F) (Ico f 1 ∩ F) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.1.2, hx2.1.1]
  have hmeasF : MeasurableSet F := isOpen_Iio.preimage rho_continuous |>.measurableSet
  have hunion_eq : (Ico 0 f ∩ F) ∪ (Ico f 1 ∩ F) = Ico 0 1 ∩ F := by
    ext x
    simp only [mem_union, mem_inter_iff, mem_Ico]
    constructor
    · rintro (⟨⟨h1, h2⟩, hF⟩ | ⟨⟨h1, h2⟩, hF⟩)
      · exact ⟨⟨h1, by linarith⟩, hF⟩
      · exact ⟨⟨by linarith, h2⟩, hF⟩
    · rintro ⟨⟨h1, h2⟩, hF⟩
      by_cases hx : x < f
      · exact Or.inl ⟨⟨h1, hx⟩, hF⟩
      · push Not at hx
        exact Or.inr ⟨⟨hx, h2⟩, hF⟩
  have h01_sub : Ico 0 1 ∩ F ⊆ Ioo 0 δ ∪ Ioo (1 - δ) 1 ∪ {0} := by
    intro x ⟨⟨hx0, hx1⟩, hxF⟩
    have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx0, hx1⟩
    have hrho : rho x = min x (1 - x) := by dsimp only [rho]; rw [hfr]
    rw [mem_ofPred_eq, hrho, min_lt_iff] at hxF
    rcases hxF with hlt | hlt
    · rcases eq_or_lt_of_le hx0 with rfl | hxpos
      · exact Or.inr rfl
      · exact Or.inl (Or.inl ⟨hxpos, hlt⟩)
    · exact Or.inl (Or.inr ⟨by linarith, hx1⟩)
  calc
    volume (Ico c (c + 1) ∩ F)
        ≤ volume ((Ico ((m : ℝ) + f) ((m : ℝ) + 1) ∩ F) ∪
            (Ico ((m : ℝ) + 1) ((m : ℝ) + 1 + f) ∩ F)) := measure_mono hsplit
    _ ≤ volume (Ico ((m : ℝ) + f) ((m : ℝ) + 1) ∩ F) +
          volume (Ico ((m : ℝ) + 1) ((m : ℝ) + 1 + f) ∩ F) := measure_union_le _ _
    _ = volume (Ico 0 f ∩ F) + volume (Ico f 1 ∩ F) := by rw [hvol1, hvol2, add_comm]
    _ = volume ((Ico 0 f ∩ F) ∪ (Ico f 1 ∩ F)) :=
      (measure_union hdisj (measurableSet_Ico.inter hmeasF)).symm
    _ = volume (Ico 0 1 ∩ F) := by rw [hunion_eq]
    _ ≤ volume (Ioo 0 δ ∪ Ioo (1 - δ) 1 ∪ {0}) := measure_mono h01_sub
    _ ≤ volume (Ioo 0 δ ∪ Ioo (1 - δ) 1) + volume ({0} : Set ℝ) := measure_union_le _ _
    _ ≤ volume (Ioo 0 δ) + volume (Ioo (1 - δ) 1) + 0 := by
      simp only [Real.volume_singleton, add_zero]
      exact measure_union_le _ _
    _ = ENNReal.ofReal (2 * δ) := by
      rw [add_zero, Real.volume_Ioo, Real.volume_Ioo]
      rw [sub_zero, show 1 - (1 - δ) = δ by ring, ← ENNReal.ofReal_add (le_of_lt hδ0) (le_of_lt hδ0)]
      congr 1
      ring

private lemma volume_Icc_inter_rho_lt (u₀ y δ : ℝ) (hy : 0 < y) (hδ0 : 0 < δ) :
    volume (Icc u₀ (u₀ + y) ∩ {u : ℝ | rho u < δ}) ≤
      ENNReal.ofReal ((2 * δ) * (⌊y⌋ : ℤ) + min (Int.fract y) (2 * δ)) := by
  set F : Set ℝ := {u : ℝ | rho u < δ}
  set k : ℕ := ⌊y⌋₊
  set r : ℝ := Int.fract y
  have hk_eq : (⌊y⌋ : ℤ) = (k : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast Nat.floor_le (le_of_lt hy),
      by exact_mod_cast Nat.lt_floor_add_one y⟩
  have hy_eq : y = (k : ℝ) + r := by
    dsimp only [r]
    rw [Int.fract, hk_eq]
    push_cast
    ring
  have hr0 : 0 ≤ r := Int.fract_nonneg y
  have hr1 : r < 1 := Int.fract_lt_one y
  have hcover : Icc u₀ (u₀ + y) ∩ F ⊆
      (⋃ n ∈ Finset.range k, (Icc (u₀ + (n : ℝ)) (u₀ + (n : ℝ) + 1) ∩ F)) ∪
        (Icc (u₀ + (k : ℝ)) (u₀ + (k : ℝ) + r) ∩ F) := by
    intro x ⟨⟨hx1, hx2⟩, hxF⟩
    by_cases hxk : x < u₀ + (k : ℝ)
    · left
      rw [mem_iUnion₂]
      let n : ℕ := ⌊x - u₀⌋₊
      have hx0 : 0 ≤ x - u₀ := by linarith
      have hn_lt : n < k := by
        dsimp only [n]
        have : (⌊x - u₀⌋₊ : ℝ) ≤ x - u₀ := Nat.floor_le hx0
        have : (⌊x - u₀⌋₊ : ℝ) < (k : ℝ) := by linarith
        exact_mod_cast this
      refine ⟨n, Finset.mem_range.mpr hn_lt, ⟨?_, ?_⟩, hxF⟩
      · have := Nat.floor_le hx0
        dsimp only [n] at this ⊢
        linarith
      · have := Nat.lt_floor_add_one (x - u₀)
        dsimp only [n] at this ⊢
        linarith
    · right
      push Not at hxk
      rw [hy_eq] at hx2
      exact ⟨⟨hxk, by linarith⟩, hxF⟩
  have hrem : volume (Icc (u₀ + (k : ℝ)) (u₀ + (k : ℝ) + r) ∩ F) ≤
      ENNReal.ofReal (min r (2 * δ)) := by
    rcases le_total r (2 * δ) with hle | hge
    · rw [min_eq_left hle]
      calc
        volume (Icc (u₀ + (k : ℝ)) (u₀ + (k : ℝ) + r) ∩ F)
            ≤ volume (Icc (u₀ + (k : ℝ)) (u₀ + (k : ℝ) + r)) := measure_mono inter_subset_left
        _ = ENNReal.ofReal r := by rw [Real.volume_Icc]; congr 1; ring
    · rw [min_eq_right hge]
      calc
        volume (Icc (u₀ + (k : ℝ)) (u₀ + (k : ℝ) + r) ∩ F)
            ≤ volume (Icc (u₀ + (k : ℝ)) (u₀ + (k : ℝ) + 1) ∩ F) := by
              refine measure_mono (inter_subset_inter_left F (Icc_subset_Icc_right (by linarith)))
        _ ≤ ENNReal.ofReal (2 * δ) := volume_Icc_unit_inter_rho_lt (u₀ + (k : ℝ)) δ hδ0
  have hmain : volume (⋃ n ∈ Finset.range k, (Icc (u₀ + (n : ℝ)) (u₀ + (n : ℝ) + 1) ∩ F)) ≤
      ENNReal.ofReal ((2 * δ) * (k : ℝ)) := by
    calc
      volume (⋃ n ∈ Finset.range k, (Icc (u₀ + (n : ℝ)) (u₀ + (n : ℝ) + 1) ∩ F))
          ≤ ∑ n ∈ Finset.range k, volume (Icc (u₀ + (n : ℝ)) (u₀ + (n : ℝ) + 1) ∩ F) :=
        measure_biUnion_finset_le _ _
      _ ≤ ∑ _n ∈ Finset.range k, ENNReal.ofReal (2 * δ) :=
        Finset.sum_le_sum (fun n _ => volume_Icc_unit_inter_rho_lt _ δ hδ0)
      _ = (k : ENNReal) * ENNReal.ofReal (2 * δ) := by simp
      _ = ENNReal.ofReal ((2 * δ) * (k : ℝ)) := by
        rw [mul_comm, ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (by linarith)]
  calc
    volume (Icc u₀ (u₀ + y) ∩ F)
        ≤ volume ((⋃ n ∈ Finset.range k, (Icc (u₀ + (n : ℝ)) (u₀ + (n : ℝ) + 1) ∩ F)) ∪
            (Icc (u₀ + (k : ℝ)) (u₀ + (k : ℝ) + r) ∩ F)) := measure_mono hcover
    _ ≤ volume (⋃ n ∈ Finset.range k, (Icc (u₀ + (n : ℝ)) (u₀ + (n : ℝ) + 1) ∩ F)) +
          volume (Icc (u₀ + (k : ℝ)) (u₀ + (k : ℝ) + r) ∩ F) := measure_union_le _ _
    _ ≤ ENNReal.ofReal ((2 * δ) * (k : ℝ)) + ENNReal.ofReal (min r (2 * δ)) := by
      gcongr
    _ = ENNReal.ofReal ((2 * δ) * (⌊y⌋ : ℤ) + min (Int.fract y) (2 * δ)) := by
      rw [← ENNReal.ofReal_add (by positivity) (le_min hr0 (by linarith)), hk_eq]
      push_cast
      rfl

private lemma volume_bad_runner_le (s L w a δ : ℝ) (hL : 0 < L) (hw : 0 < w) (hδ0 : 0 < δ) :
    volume (Icc s (s + L) ∩ {t : ℝ | rho (w * t + a) < δ}) ≤
      ENNReal.ofReal (((2 * δ) * (⌊w * L⌋ : ℤ) + min (Int.fract (w * L)) (2 * δ)) / w) := by
  set S : Set ℝ := Icc (w * s + a) (w * s + a + w * L) ∩ {u : ℝ | rho u < δ}
  have hpre_eq : Icc s (s + L) ∩ {t : ℝ | rho (w * t + a) < δ} =
      (fun t : ℝ => w * t) ⁻¹' ((fun x : ℝ => x + a) ⁻¹' S) := by
    ext t
    simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq, mem_preimage, S]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by nlinarith, by nlinarith⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by nlinarith, by nlinarith⟩, h3⟩
  rw [hpre_eq, Real.volume_preimage_mul_left (ne_of_gt hw), measure_preimage_add_right]
  rw [abs_of_pos (inv_pos.mpr hw)]
  have hS := volume_Icc_inter_rho_lt (w * s + a) (w * L) δ (mul_pos hw hL) hδ0
  have hnn : 0 ≤ (2 * δ) * (⌊w * L⌋ : ℤ) + min (Int.fract (w * L)) (2 * δ) := by
    have hfl : (0 : ℝ) ≤ (⌊w * L⌋ : ℤ) := by
      exact_mod_cast Int.floor_nonneg.mpr (le_of_lt (mul_pos hw hL))
    have hmin : 0 ≤ min (Int.fract (w * L)) (2 * δ) :=
      le_min (Int.fract_nonneg _) (by linarith)
    nlinarith
  calc
    ENNReal.ofReal w⁻¹ * volume S
        ≤ ENNReal.ofReal w⁻¹ *
            ENNReal.ofReal ((2 * δ) * (⌊w * L⌋ : ℤ) + min (Int.fract (w * L)) (2 * δ)) :=
      by gcongr
    _ = ENNReal.ofReal (((2 * δ) * (⌊w * L⌋ : ℤ) + min (Int.fract (w * L)) (2 * δ)) / w) := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hw)), div_eq_inv_mul]

theorem Conjectures.LonelyRunner.CommonSafeTime : (by
  classical
  exact ∀ (N m : ℕ), 2 ≤ m → 2 * m < N →
    ∀ (s L : ℝ) (v : Fin (N - 1 - m) → ℝ) (w a : Fin m → ℝ),
    0 ≤ s → 0 < L → (∀ i, 0 < v i) → (∀ j, 0 < w j) →
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    let β : ℝ := 2 / (N : ℝ)
    let U : ℝ → ℝ := fun y => β * (⌊y⌋ : ℤ) + min (Int.fract y) β
    (∀ t ∈ Set.Icc s (s + L), ∀ i, 1 / (N : ℝ) ≤ ρ (v i * t)) →
    (∑ j, U (w j * L) / w j) ≤ L →
    ∃ t ∈ Set.Icc s (s + L), 0 < t ∧
      (∀ i, 1 / (N : ℝ) ≤ ρ (v i * t)) ∧
      (∀ j, 1 / (N : ℝ) ≤ ρ (w j * t + a j))) := by
  classical
  intro N m hm h2mN s L v w a hs hL _hv hw ρ β U hvsafe hbudget
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hδpos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have hβeq : β = 2 * (1 / (N : ℝ)) := by dsimp only [β]; ring
  have hβpos : 0 < β := by dsimp only [β]; positivity
  -- Every point in [s, s+L] is strictly positive because v has at least one runner
  have ht_pos : ∀ t ∈ Icc s (s + L), 0 < t := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans hs ht.1
    rcases eq_or_lt_of_le ht0 with rfl | hpos
    · exfalso
      let i0 : Fin (N - 1 - m) := ⟨0, by omega⟩
      have h0 := hvsafe 0 ht i0
      have hzero : ρ (v i0 * 0) = 0 := by simp [ρ]
      linarith
    · exact hpos
  -- Suppose for contradiction that no t ∈ [s, s+L] is safe for all w_j
  by_contra hnone
  push Not at hnone
  have hcov_all : ∀ t ∈ Icc s (s + L), ∃ j : Fin m, rho (w j * t + a j) < 1 / (N : ℝ) := by
    intro t ht
    exact hnone t ht (ht_pos t ht) (hvsafe t ht)
  let O : Fin m → Set ℝ := fun j => {t : ℝ | rho (w j * t + a j) < 1 / (N : ℝ)}
  let E : Fin m → Set ℝ := fun j => Icc s (s + L) ∩ O j
  have hOpen : ∀ j, IsOpen (O j) := by
    intro j
    have hcont : Continuous (fun t : ℝ => rho (w j * t + a j)) :=
      rho_continuous.comp ((continuous_const.mul continuous_id).add continuous_const)
    exact isOpen_Iio.preimage hcont
  have hMeas : ∀ j, MeasurableSet (E j) := fun j =>
    measurableSet_Icc.inter (hOpen j).measurableSet
  have hvolE_le : ∀ j, volume (E j) ≤ ENNReal.ofReal (U (w j * L) / w j) := by
    intro j
    have hb := volume_bad_runner_le s L (w j) (a j) (1 / (N : ℝ)) hL (hw j) hδpos
    simpa only [U, hβeq] using hb
  have hU_pos : ∀ j, 0 < U (w j * L) / w j := by
    intro j
    refine div_pos ?_ (hw j)
    dsimp only [U]
    have hypos : 0 < w j * L := mul_pos (hw j) hL
    by_cases hy1 : 1 ≤ w j * L
    · have hfl : (1 : ℝ) ≤ (⌊w j * L⌋ : ℤ) := by
        exact_mod_cast Int.le_floor.mpr (by exact_mod_cast hy1)
      have hmin : 0 ≤ min (Int.fract (w j * L)) β := le_min (Int.fract_nonneg _) (le_of_lt hβpos)
      nlinarith
    · push Not at hy1
      have hfl : ⌊w j * L⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨le_of_lt hypos, hy1⟩
      have hfr : Int.fract (w j * L) = w j * L := Int.fract_eq_self.mpr ⟨le_of_lt hypos, hy1⟩
      rw [hfl, hfr]
      simp only [Int.cast_zero, mul_zero, zero_add]
      exact lt_min hypos hβpos
  have hU_lt_L : ∀ j, U (w j * L) / w j < L := by
    intro j
    have hex_other : ∃ j' : Fin m, j' ≠ j := by
      by_cases hj : j.val = 0
      · refine ⟨⟨1, by omega⟩, ?_⟩
        intro heq
        have : (1 : ℕ) = j.val := congr_arg Fin.val heq
        omega
      · refine ⟨⟨0, by omega⟩, ?_⟩
        intro heq
        have : (0 : ℕ) = j.val := congr_arg Fin.val heq
        omega
    obtain ⟨j', hj'⟩ := hex_other
    have hsum_ge : U (w j * L) / w j + U (w j' * L) / w j' ≤ ∑ k : Fin m, U (w k * L) / w k := by
      have hsub : ({j, j'} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun k _ _ => le_of_lt (hU_pos k))
      rw [Finset.sum_pair hj'.symm] at hle
      exact hle
    linarith [hU_pos j']
  -- Step 1: Any two distinct E j1, E j2 must be disjoint
  have hdisj : ∀ j1 j2 : Fin m, j1 ≠ j2 → Disjoint (E j1) (E j2) := by
    intro j1 j2 hne
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne_inter
    obtain ⟨t0, ht0_1, ht0_2⟩ := Set.nonempty_iff_ne_empty.mpr hne_inter
    have hO_inter : IsOpen (O j1 ∩ O j2) := (hOpen j1).inter (hOpen j2)
    have ht0_O : t0 ∈ O j1 ∩ O j2 := ⟨ht0_1.2, ht0_2.2⟩
    obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hO_inter t0 ht0_O
    have hinter_pos : 0 < volume (E j1 ∩ E j2) := by
      have ht0_Icc : t0 ∈ Icc s (s + L) := ht0_1.1
      by_cases hlt : t0 < s + L
      · set δ0 := min (s + L - t0) (ε / 2)
        have hδ0_pos : 0 < δ0 := lt_min (by linarith) (by linarith)
        have hsub : Icc t0 (t0 + δ0) ⊆ E j1 ∩ E j2 := by
          intro x ⟨hx1, hx2⟩
          have hxIcc : x ∈ Icc s (s + L) :=
            ⟨le_trans ht0_Icc.1 hx1, by have : δ0 ≤ s + L - t0 := min_le_left _ _; linarith⟩
          have hxball : x ∈ Metric.ball t0 ε := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
            have : δ0 ≤ ε / 2 := min_le_right _ _
            linarith
          have hxO := hball hxball
          exact ⟨⟨hxIcc, hxO.1⟩, ⟨hxIcc, hxO.2⟩⟩
        calc
          (0 : ENNReal) < ENNReal.ofReal δ0 := ENNReal.ofReal_pos.mpr hδ0_pos
          _ = volume (Icc t0 (t0 + δ0)) := by rw [Real.volume_Icc]; congr 1; ring
          _ ≤ volume (E j1 ∩ E j2) := measure_mono hsub
      · push Not at hlt
        have ht0_eq : t0 = s + L := le_antisymm ht0_Icc.2 hlt
        set δ0 := min L (ε / 2)
        have hδ0_pos : 0 < δ0 := lt_min hL (by linarith)
        have hsub : Icc (t0 - δ0) t0 ⊆ E j1 ∩ E j2 := by
          intro x ⟨hx1, hx2⟩
          have hxIcc : x ∈ Icc s (s + L) :=
            ⟨by have : δ0 ≤ L := min_le_left _ _; linarith, by linarith⟩
          have hxball : x ∈ Metric.ball t0 ε := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]
            have : δ0 ≤ ε / 2 := min_le_right _ _
            linarith
          have hxO := hball hxball
          exact ⟨⟨hxIcc, hxO.1⟩, ⟨hxIcc, hxO.2⟩⟩
        calc
          (0 : ENNReal) < ENNReal.ofReal δ0 := ENNReal.ofReal_pos.mpr hδ0_pos
          _ = volume (Icc (t0 - δ0) t0) := by rw [Real.volume_Icc]; congr 1; ring
          _ ≤ volume (E j1 ∩ E j2) := measure_mono hsub
    have hfin_Icc : volume (Icc s (s + L)) < ⊤ := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    have hfin_union : volume (E j1 ∪ E j2) ≠ ⊤ :=
      ne_top_of_le_ne_top (ne_of_lt hfin_Icc)
        (measure_mono (union_subset inter_subset_left inter_subset_left))
    have hstrict_pair : volume (E j1 ∪ E j2) < volume (E j1) + volume (E j2) := by
      have heq := measure_union_add_inter (μ := volume) (E j1) (hMeas j2)
      rw [← heq]
      exact ENNReal.lt_add_right hfin_union (ne_of_gt hinter_pos)
    let rest : Finset (Fin m) := Finset.univ.erase j1 |>.erase j2
    have hcov_split : Icc s (s + L) ⊆ (E j1 ∪ E j2) ∪ ⋃ j ∈ rest, E j := by
      intro t ht
      obtain ⟨j, hj⟩ := hcov_all t ht
      by_cases h1 : j = j1
      · exact Or.inl (Or.inl ⟨ht, h1 ▸ hj⟩)
      · by_cases h2 : j = j2
        · exact Or.inl (Or.inr ⟨ht, h2 ▸ hj⟩)
        · right
          rw [mem_iUnion₂]
          exact ⟨j, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ j⟩⟩,
            ⟨ht, hj⟩⟩
    have hsum_rest_ne_top : (∑ j ∈ rest, volume (E j)) ≠ ⊤ := by
      rw [ENNReal.sum_ne_top]
      intro j _
      exact ne_top_of_le_ne_top (ne_of_lt hfin_Icc) (measure_mono inter_subset_left)
    have hsum_total : volume (E j1) + volume (E j2) + ∑ j ∈ rest, volume (E j) =
        ∑ j : Fin m, volume (E j) := by
      have hj2_mem : j2 ∈ Finset.univ.erase j1 :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j2⟩
      have h1 := Finset.add_sum_erase (Finset.univ.erase j1) (fun j => volume (E j)) hj2_mem
      have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin m)) (fun j => volume (E j))
        (Finset.mem_univ j1)
      dsimp only [rest]
      rw [add_assoc, h1, h2]
    have hsum_U_eq : (∑ j : Fin m, ENNReal.ofReal (U (w j * L) / w j)) =
        ENNReal.ofReal (∑ j : Fin m, U (w j * L) / w j) :=
      (ENNReal.ofReal_sum_of_nonneg (fun j _ => le_of_lt (hU_pos j))).symm
    have hcontrad : ENNReal.ofReal L < ENNReal.ofReal L :=
      calc
        ENNReal.ofReal L = volume (Icc s (s + L)) := by rw [Real.volume_Icc]; congr 1; ring
        _ ≤ volume ((E j1 ∪ E j2) ∪ ⋃ j ∈ rest, E j) := measure_mono hcov_split
        _ ≤ volume (E j1 ∪ E j2) + volume (⋃ j ∈ rest, E j) := measure_union_le _ _
        _ ≤ volume (E j1 ∪ E j2) + ∑ j ∈ rest, volume (E j) := by
          have := measure_biUnion_finset_le (μ := volume) rest E
          gcongr
        _ < (volume (E j1) + volume (E j2)) + ∑ j ∈ rest, volume (E j) :=
          ENNReal.add_lt_add_right hsum_rest_ne_top hstrict_pair
        _ = ∑ j : Fin m, volume (E j) := hsum_total
        _ ≤ ∑ j : Fin m, ENNReal.ofReal (U (w j * L) / w j) :=
          Finset.sum_le_sum (fun j _ => hvolE_le j)
        _ = ENNReal.ofReal (∑ j : Fin m, U (w j * L) / w j) := hsum_U_eq
        _ ≤ ENNReal.ofReal L := ENNReal.ofReal_le_ofReal hbudget
    exact lt_irrefl _ hcontrad
  -- Step 2: Connectedness of [s, s+L] gives contradiction since no single E j0 covers [s, s+L]
  obtain ⟨j0, hj0⟩ := hcov_all s ⟨le_refl s, by linarith⟩
  let U1 : Set ℝ := O j0
  let U2 : Set ℝ := ⋃ j ∈ (Finset.univ.erase j0), O j
  have hU1_open : IsOpen U1 := hOpen j0
  have hU2_open : IsOpen U2 := isOpen_biUnion (fun j _ => hOpen j)
  have hU12_cov : Icc s (s + L) ⊆ U1 ∪ U2 := by
    intro t ht
    obtain ⟨j, hj⟩ := hcov_all t ht
    by_cases hjj0 : j = j0
    · subst hjj0
      exact Or.inl hj
    · right
      rw [mem_iUnion₂]
      exact ⟨j, Finset.mem_erase.mpr ⟨hjj0, Finset.mem_univ j⟩, hj⟩
  have hne1 : (Icc s (s + L) ∩ U1).Nonempty := ⟨s, ⟨le_refl s, by linarith⟩, hj0⟩
  have hne2 : (Icc s (s + L) ∩ U2).Nonempty := by
    have hnotcov : ¬ (Icc s (s + L) ⊆ E j0) := by
      intro hsub
      have hle : ENNReal.ofReal L ≤ ENNReal.ofReal (U (w j0 * L) / w j0) :=
        calc
          ENNReal.ofReal L = volume (Icc s (s + L)) := by rw [Real.volume_Icc]; congr 1; ring
          _ ≤ volume (E j0) := measure_mono hsub
          _ ≤ ENNReal.ofReal (U (w j0 * L) / w j0) := hvolE_le j0
      have hleR : L ≤ U (w j0 * L) / w j0 :=
        (ENNReal.ofReal_le_ofReal_iff (le_of_lt (hU_pos j0))).mp hle
      linarith [hU_lt_L j0]
    rw [Set.not_subset] at hnotcov
    obtain ⟨t1, ht1_Icc, ht1_notE⟩ := hnotcov
    obtain ⟨j1, hj1⟩ := hcov_all t1 ht1_Icc
    have hj1_ne : j1 ≠ j0 := by
      intro heq
      exact ht1_notE ⟨ht1_Icc, heq ▸ hj1⟩
    refine ⟨t1, ht1_Icc, ?_⟩
    rw [mem_iUnion₂]
    exact ⟨j1, Finset.mem_erase.mpr ⟨hj1_ne, Finset.mem_univ j1⟩, hj1⟩
  have hinter_nonempty := isPreconnected_Icc U1 U2 hU1_open hU2_open hU12_cov hne1 hne2
  obtain ⟨tstar, htstar_Icc, htstar_U1, htstar_U2⟩ := hinter_nonempty
  rw [mem_iUnion₂] at htstar_U2
  obtain ⟨j1, hj1_mem, htstar_O1⟩ := htstar_U2
  have hj1_ne : j1 ≠ j0 := (Finset.mem_erase.mp hj1_mem).1
  exact Set.disjoint_left.mp (hdisj j0 j1 hj1_ne.symm) ⟨htstar_Icc, htstar_U1⟩ ⟨htstar_Icc, htstar_O1⟩

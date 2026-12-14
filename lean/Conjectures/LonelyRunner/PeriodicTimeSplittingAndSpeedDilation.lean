import Mathlib

open MeasureTheory

namespace PeriodicTimeSplittingAux

private lemma mem_periodic_add_int {E : Set ℝ} (hE : ∀ t : ℝ, t + 1 ∈ E ↔ t ∈ E) :
    ∀ (k : ℤ) (t : ℝ), t + (k : ℝ) ∈ E ↔ t ∈ E := by
  intro k
  induction k using Int.induction_on with
  | zero =>
    intro t
    simp
  | succ n ih =>
    intro t
    have h1 : t + (((n : ℤ) + 1 : ℤ) : ℝ) = (t + ((n : ℤ) : ℝ)) + 1 := by push_cast; ring
    rw [h1, hE, ih]
  | pred n ih =>
    intro t
    have h1 : t + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = t + ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [← hE, h1, ih]

private lemma measure_eq_of_symmDiff_finite {A B F : Set ℝ} (hF : F.Finite)
    (hAB : A \ B ⊆ F) (hBA : B \ A ⊆ F) : volume A = volume B := by
  have h0 : volume F = 0 := hF.measure_zero volume
  apply le_antisymm
  · calc volume A ≤ volume (B ∪ F) := measure_mono fun x hx => by
          by_cases h : x ∈ B
          · exact Or.inl h
          · exact Or.inr (hAB ⟨hx, h⟩)
      _ ≤ volume B + volume F := measure_union_le B F
      _ = volume B := by rw [h0, add_zero]
  · calc volume B ≤ volume (A ∪ F) := measure_mono fun x hx => by
          by_cases h : x ∈ A
          · exact Or.inl h
          · exact Or.inr (hBA ⟨hx, h⟩)
      _ ≤ volume A + volume F := measure_union_le A F
      _ = volume A := by rw [h0, add_zero]

private lemma volume_Ioo_inter_eq_Ico {E : Set ℝ} :
    volume (Set.Ioo (0 : ℝ) 1 ∩ E) = volume (Set.Ico (0 : ℝ) 1 ∩ E) := by
  apply measure_eq_of_symmDiff_finite (F := {(0 : ℝ)}) (Set.finite_singleton 0)
  · intro x hx
    exfalso
    exact hx.2 ⟨⟨hx.1.1.1.le, hx.1.1.2⟩, hx.1.2⟩
  · intro x hx
    rcases lt_or_eq_of_le hx.1.1.1 with hlt | heq
    · exfalso
      exact hx.2 ⟨⟨hlt, hx.1.1.2⟩, hx.1.2⟩
    · exact Set.mem_singleton_iff.mpr heq.symm

private lemma volume_Ico_periodic {E : Set ℝ} (hEm : MeasurableSet E)
    (hEp : ∀ t : ℝ, t + 1 ∈ E ↔ t ∈ E) (z : ℝ) :
    volume (Set.Ico z (z + 1) ∩ E) = volume (Set.Ico (0 : ℝ) 1 ∩ E) := by
  let k : ℤ := ⌊z⌋
  have hk1 : (k : ℝ) ≤ z := Int.floor_le z
  have hk2 : z < (k : ℝ) + 1 := Int.lt_floor_add_one z
  have hsplit1 : Set.Ico z (z + 1) ∩ E =
      (Set.Ico z ((k : ℝ) + 1) ∩ E) ∪ (Set.Ico ((k : ℝ) + 1) (z + 1) ∩ E) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hE⟩
      by_cases hx : x < (k : ℝ) + 1
      · exact Or.inl ⟨⟨h1, hx⟩, hE⟩
      · exact Or.inr ⟨⟨not_lt.mp hx, h2⟩, hE⟩
    · rintro (⟨⟨h1, h2⟩, hE⟩ | ⟨⟨h1, h2⟩, hE⟩)
      · exact ⟨⟨h1, by linarith⟩, hE⟩
      · exact ⟨⟨by linarith, h2⟩, hE⟩
  have hdisj1 : Disjoint (Set.Ico z ((k : ℝ) + 1) ∩ E) (Set.Ico ((k : ℝ) + 1) (z + 1) ∩ E) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    linarith [h1.1.2, h2.1.1]
  have hsplit2 : Set.Ico (0 : ℝ) 1 ∩ E =
      (Set.Ico (z - (k : ℝ)) 1 ∩ E) ∪ (Set.Ico (0 : ℝ) (z - (k : ℝ)) ∩ E) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hE⟩
      by_cases hx : x < z - (k : ℝ)
      · exact Or.inr ⟨⟨h1, hx⟩, hE⟩
      · exact Or.inl ⟨⟨not_lt.mp hx, h2⟩, hE⟩
    · rintro (⟨⟨h1, h2⟩, hE⟩ | ⟨⟨h1, h2⟩, hE⟩)
      · exact ⟨⟨by linarith, h2⟩, hE⟩
      · exact ⟨⟨h1, by linarith⟩, hE⟩
  have hdisj2 : Disjoint (Set.Ico (z - (k : ℝ)) 1 ∩ E) (Set.Ico (0 : ℝ) (z - (k : ℝ)) ∩ E) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    linarith [h1.1.1, h2.1.2]
  have hA : volume (Set.Ico z ((k : ℝ) + 1) ∩ E) = volume (Set.Ico (z - (k : ℝ)) 1 ∩ E) := by
    have hpre : Set.Ico (z - (k : ℝ)) 1 ∩ E =
        (fun x : ℝ => x + (k : ℝ)) ⁻¹' (Set.Ico z ((k : ℝ) + 1) ∩ E) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico, mem_periodic_add_int hEp k]
      constructor
      · rintro ⟨⟨h1, h2⟩, hE⟩
        exact ⟨⟨by linarith, by linarith⟩, hE⟩
      · rintro ⟨⟨h1, h2⟩, hE⟩
        exact ⟨⟨by linarith, by linarith⟩, hE⟩
    rw [hpre, measure_preimage_add_right]
  have hB : volume (Set.Ico ((k : ℝ) + 1) (z + 1) ∩ E) = volume (Set.Ico (0 : ℝ) (z - (k : ℝ)) ∩ E) := by
    have hpre : Set.Ico (0 : ℝ) (z - (k : ℝ)) ∩ E =
        (fun x : ℝ => x + ((k + 1 : ℤ) : ℝ)) ⁻¹' (Set.Ico ((k : ℝ) + 1) (z + 1) ∩ E) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico, mem_periodic_add_int hEp (k + 1)]
      push_cast
      constructor
      · rintro ⟨⟨h1, h2⟩, hE⟩
        exact ⟨⟨by linarith, by linarith⟩, hE⟩
      · rintro ⟨⟨h1, h2⟩, hE⟩
        exact ⟨⟨by linarith, by linarith⟩, hE⟩
    rw [hpre, measure_preimage_add_right]
  rw [hsplit1, measure_union hdisj1 (measurableSet_Ico.inter hEm), hA, hB,
      hsplit2, measure_union hdisj2 (measurableSet_Ico.inter hEm)]

private lemma periodic_time_splitting (d : ℕ) (hd : 0 < d) (E : Set ℝ)
    (hEm : MeasurableSet E) (hEp : ∀ t : ℝ, t + 1 ∈ E ↔ t ∈ E) (z : ℝ) :
    volume.real (Set.Ioo (0 : ℝ) 1 ∩ E) =
      (∑ j ∈ Finset.range d, volume.real {t ∈ Set.Ico z (z + 1) | (t + (j : ℝ)) / (d : ℝ) ∈ E}) / (d : ℝ) := by
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd'
  let S : ℕ → Set ℝ := fun j => Set.Ico ((z + (j : ℝ)) / (d : ℝ)) ((z + (j : ℝ) + 1) / (d : ℝ)) ∩ E
  have hstep : ∀ j : ℕ,
      volume {t ∈ Set.Ico z (z + 1) | (t + (j : ℝ)) / (d : ℝ) ∈ E} =
        ENNReal.ofReal (d : ℝ) * volume (S j) := by
    intro j
    have hpre : {t ∈ Set.Ico z (z + 1) | (t + (j : ℝ)) / (d : ℝ) ∈ E} =
        (fun t : ℝ => t + (j : ℝ)) ⁻¹' ((fun u : ℝ => ((d : ℝ)⁻¹) * u) ⁻¹' S j) := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_preimage, S, Set.mem_inter_iff, Set.mem_Ico]
      rw [inv_mul_eq_div]
      constructor
      · rintro ⟨⟨h1, h2⟩, hE⟩
        refine ⟨⟨?_, ?_⟩, hE⟩
        · exact div_le_div_of_nonneg_right (by linarith) hd'.le
        · exact div_lt_div_of_pos_right (by linarith) hd'
      · rintro ⟨⟨h1, h2⟩, hE⟩
        refine ⟨⟨?_, ?_⟩, hE⟩
        · have := (div_le_div_iff_of_pos_right hd').mp h1
          linarith
        · have := (div_lt_div_iff_of_pos_right hd').mp h2
          linarith
    rw [hpre, measure_preimage_add_right, Real.volume_preimage_mul_left (inv_ne_zero hd_ne)]
    rw [inv_inv, abs_of_pos hd']
  have hS_fin : ∀ j : ℕ, volume (S j) ≠ ⊤ := by
    intro j
    apply ne_of_lt
    calc volume (S j) ≤ volume (Set.Ico ((z + (j : ℝ)) / (d : ℝ)) ((z + (j : ℝ) + 1) / (d : ℝ))) :=
          measure_mono Set.inter_subset_left
      _ = ENNReal.ofReal (((z + (j : ℝ) + 1) / (d : ℝ)) - ((z + (j : ℝ)) / (d : ℝ))) :=
          Real.volume_Ico
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range d) : Set ℕ) S := by
    intro i hi j hj hij
    change Disjoint (S i) (S j)
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hij1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      have : (z + (i : ℝ) + 1) / (d : ℝ) ≤ (z + (j : ℝ)) / (d : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hd'.le
      linarith [hxi.1.2, hxj.1.1]
    · have hij1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
      have : (z + (j : ℝ) + 1) / (d : ℝ) ≤ (z + (i : ℝ)) / (d : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hd'.le
      linarith [hxj.1.2, hxi.1.1]
  have hunion : (⋃ j ∈ Finset.range d, S j) = Set.Ico (z / (d : ℝ)) (z / (d : ℝ) + 1) ∩ E := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_range, S, Set.mem_inter_iff, Set.mem_Ico]
    constructor
    · rintro ⟨j, hj, ⟨h1, h2⟩, hE⟩
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hj1 : (j : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hj
      refine ⟨⟨?_, ?_⟩, hE⟩
      · exact le_trans (div_le_div_of_nonneg_right (by linarith) hd'.le) h1
      · have h3 : (z + (j : ℝ) + 1) / (d : ℝ) ≤ z / (d : ℝ) + 1 := by
          rw [div_add_one hd_ne]
          exact div_le_div_of_nonneg_right (by linarith) hd'.le
        exact lt_of_lt_of_le h2 h3
    · rintro ⟨⟨h1, h2⟩, hE⟩
      have hdx1 : z ≤ (d : ℝ) * x := by
        have := (div_le_iff₀ hd').mp h1; linarith
      have hdx2 : (d : ℝ) * x < z + (d : ℝ) := by
        have h2' : x < (z + (d : ℝ)) / (d : ℝ) := by
          rwa [div_add_one hd_ne] at h2
        have := (lt_div_iff₀ hd').mp h2'; linarith
      let n : ℤ := ⌊(d : ℝ) * x - z⌋
      have hn0 : (0 : ℤ) ≤ n := Int.floor_nonneg.mpr (by linarith)
      have hn_lt : n < (d : ℤ) := by
        have hlt : (n : ℝ) < (d : ℝ) := lt_of_le_of_lt (Int.floor_le _) (by linarith)
        exact_mod_cast hlt
      let j : ℕ := n.toNat
      have hj_eq : (j : ℤ) = n := Int.toNat_of_nonneg hn0
      have hj_cast : (j : ℝ) = (n : ℝ) := by exact_mod_cast hj_eq
      have hj_lt : j < d := by
        have : (j : ℤ) < (d : ℤ) := by rw [hj_eq]; exact hn_lt
        exact_mod_cast this
      refine ⟨j, hj_lt, ⟨?_, ?_⟩, hE⟩
      · rw [div_le_iff₀ hd', hj_cast]
        have := Int.floor_le ((d : ℝ) * x - z)
        linarith
      · rw [lt_div_iff₀ hd', hj_cast]
        have := Int.lt_floor_add_one ((d : ℝ) * x - z)
        linarith
  have hsum_enn :
      (∑ j ∈ Finset.range d, volume (S j)) = volume (Set.Ioo (0 : ℝ) 1 ∩ E) := by
    rw [← measure_biUnion_finset hdisj (fun j _ => measurableSet_Ico.inter hEm),
        hunion, volume_Ico_periodic hEm hEp (z / (d : ℝ)), ← volume_Ioo_inter_eq_Ico]
  have hsum_real :
      (∑ j ∈ Finset.range d, volume.real {t ∈ Set.Ico z (z + 1) | (t + (j : ℝ)) / (d : ℝ) ∈ E}) =
        (d : ℝ) * volume.real (Set.Ioo (0 : ℝ) 1 ∩ E) := by
    have h1 : ∀ j ∈ Finset.range d,
        volume.real {t ∈ Set.Ico z (z + 1) | (t + (j : ℝ)) / (d : ℝ) ∈ E} =
          (d : ℝ) * volume.real (S j) := by
      intro j _
      rw [measureReal_def, hstep j, ENNReal.toReal_mul, ENNReal.toReal_ofReal hd'.le, ← measureReal_def]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    congr 1
    rw [measureReal_def, ← hsum_enn, ENNReal.toReal_sum (fun j _ => hS_fin j)]
    rfl
  rw [hsum_real, mul_div_cancel_left₀ _ hd_ne]

private def badSet (v : ℕ) : Set ℝ :=
  {t ∈ Set.Ioo (0 : ℝ) 1 |
    min (Int.fract ((v : ℝ) * t)) (1 - Int.fract ((v : ℝ) * t)) ≤ 1 / 20}

private def halfPred (v : ℕ) (t : ℝ) : Prop :=
  Int.fract ((v : ℝ) * t + 1 / 20) < 1 / 10

private lemma measurableSet_halfPred (v : ℕ) : MeasurableSet {t : ℝ | halfPred v t} := by
  have hm : Measurable (fun t : ℝ => Int.fract ((v : ℝ) * t + 1 / 20)) :=
    measurable_fract.comp ((measurable_const.mul measurable_id).add measurable_const)
  exact measurableSet_lt hm measurable_const

private lemma periodic_halfPred (v : ℕ) (t : ℝ) :
    halfPred v (t + 1) ↔ halfPred v t := by
  unfold halfPred
  have h : (v : ℝ) * (t + 1) + 1 / 20 = ((v : ℝ) * t + 1 / 20) + ((v : ℤ) : ℝ) := by
    push_cast; ring
  have hfr : Int.fract ((v : ℝ) * (t + 1) + 1 / 20) = Int.fract ((v : ℝ) * t + 1 / 20) := by
    rw [h, Int.fract_add_intCast]
  rw [hfr]

private lemma periodic_dilate {E : Set ℝ} (hEm : MeasurableSet E)
    (hEp : ∀ t : ℝ, t + 1 ∈ E ↔ t ∈ E) (d : ℕ) (hd : 0 < d) :
    volume.real (Set.Ioo (0 : ℝ) 1 ∩ {t : ℝ | (d : ℝ) * t ∈ E}) =
      volume.real (Set.Ioo (0 : ℝ) 1 ∩ E) := by
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd'
  have hEd_m : MeasurableSet {t : ℝ | (d : ℝ) * t ∈ E} :=
    hEm.preimage (measurable_const.mul measurable_id)
  have hEd_p : ∀ t : ℝ, t + 1 ∈ {t : ℝ | (d : ℝ) * t ∈ E} ↔ t ∈ {t : ℝ | (d : ℝ) * t ∈ E} := by
    intro t
    simp only [Set.mem_setOf_eq]
    have h : (d : ℝ) * (t + 1) = (d : ℝ) * t + (d : ℤ) := by push_cast; ring
    rw [h, mem_periodic_add_int hEp d]
  rw [periodic_time_splitting d hd _ hEd_m hEd_p 0]
  have hterm : ∀ j ∈ Finset.range d,
      volume.real {t ∈ Set.Ico (0 : ℝ) (0 + 1) | (t + (j : ℝ)) / (d : ℝ) ∈ {t : ℝ | (d : ℝ) * t ∈ E}} =
        volume.real (Set.Ioo (0 : ℝ) 1 ∩ E) := by
    intro j _
    have hset : {t ∈ Set.Ico (0 : ℝ) (0 + 1) | (t + (j : ℝ)) / (d : ℝ) ∈ {t : ℝ | (d : ℝ) * t ∈ E}} =
        Set.Ico (0 : ℝ) 1 ∩ E := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, zero_add]
      rw [mul_div_cancel₀ _ hd_ne]
      have h : t + (j : ℝ) = t + ((j : ℤ) : ℝ) := by norm_cast
      rw [h, mem_periodic_add_int hEp j]
    rw [hset, measureReal_def, ← volume_Ioo_inter_eq_Ico, ← measureReal_def]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hd_ne]

private lemma bad_iff_half_except (v : ℕ) (t : ℝ)
    (h1 : Int.fract ((v : ℝ) * t) ≠ 1 / 20)
    (h2 : Int.fract ((v : ℝ) * t) ≠ 19 / 20) :
    min (Int.fract ((v : ℝ) * t)) (1 - Int.fract ((v : ℝ) * t)) ≤ 1 / 20 ↔ halfPred v t := by
  unfold halfPred
  set x : ℝ := (v : ℝ) * t
  set f : ℝ := Int.fract x
  have hf0 : 0 ≤ f := Int.fract_nonneg x
  have hf1 : f < 1 := Int.fract_lt_one x
  have hx : x = (⌊x⌋ : ℝ) + f := by
    have : f = x - ⌊x⌋ := rfl
    linarith
  have hxf : Int.fract (x + 1 / 20) = Int.fract (f + 1 / 20) := by
    have : x + 1 / 20 = (f + 1 / 20) + (⌊x⌋ : ℝ) := by linarith
    rw [this, Int.fract_add_intCast]
  rw [hxf]
  by_cases hlt : f < 19 / 20
  · have hfl : ⌊f + 1 / 20⌋ = 0 := by
      rw [Int.floor_eq_iff]; norm_num; exact ⟨by linarith, by linarith⟩
    have hfr : Int.fract (f + 1 / 20) = f + 1 / 20 := by
      unfold Int.fract; rw [hfl]; norm_num
    rw [hfr]
    constructor
    · intro h
      rcases le_or_gt f (1 - f) with hle | hgt
      · rw [min_eq_left hle] at h
        have hlt2 : f < 1 / 20 := lt_of_le_of_ne h h1
        linarith
      · rw [min_eq_right hgt.le] at h
        linarith
    · intro h
      exact min_le_of_left_le (by linarith)
  · have hge : 19 / 20 < f := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h2)
    have hfl : ⌊f + 1 / 20⌋ = 1 := by
      rw [Int.floor_eq_iff]; norm_num; exact ⟨by linarith, by linarith⟩
    have hfr : Int.fract (f + 1 / 20) = f - 19 / 20 := by
      unfold Int.fract; rw [hfl]; norm_num; ring
    rw [hfr]
    constructor
    · intro _; linarith
    · intro _; exact min_le_of_right_le (by linarith)

private lemma bad_symmDiff_half_finite (v : ℕ) (hv : 0 < v) :
    ∃ F : Set ℝ, F.Finite ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ F → (t ∈ badSet v ↔ halfPred v t) := by
  have hv' : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  let F : Set ℝ :=
    (fun k : ℕ => ((k : ℝ) + 1 / 20) / (v : ℝ)) '' (↑(Finset.range (v + 1)) : Set ℕ) ∪
    (fun k : ℕ => ((k : ℝ) + 19 / 20) / (v : ℝ)) '' (↑(Finset.range (v + 1)) : Set ℕ)
  refine ⟨F, (Finset.finite_toSet _).image _ |>.union ((Finset.finite_toSet _).image _), ?_⟩
  intro t ht htF
  have h1 : Int.fract ((v : ℝ) * t) ≠ 1 / 20 := by
    intro heq
    apply htF
    left
    have hvt0 : 0 ≤ (v : ℝ) * t := mul_nonneg hv'.le ht.1.le
    have hvt1 : (v : ℝ) * t < (v : ℝ) := by nlinarith [ht.2]
    have hfl0 : 0 ≤ ⌊(v : ℝ) * t⌋ := Int.floor_nonneg.mpr hvt0
    have hfl1 : ⌊(v : ℝ) * t⌋ < (v : ℤ) := by
      have : (⌊(v : ℝ) * t⌋ : ℝ) < (v : ℝ) := lt_of_le_of_lt (Int.floor_le _) hvt1
      exact_mod_cast this
    let k : ℕ := ⌊(v : ℝ) * t⌋.toNat
    have hk_eq : (k : ℤ) = ⌊(v : ℝ) * t⌋ := Int.toNat_of_nonneg hfl0
    have hk_cast : (k : ℝ) = (⌊(v : ℝ) * t⌋ : ℝ) := by exact_mod_cast hk_eq
    have hk_lt : k < v + 1 := by
      have : (k : ℤ) < (v : ℤ) := by rw [hk_eq]; exact hfl1
      omega
    refine ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
    have hfr : (v : ℝ) * t - (⌊(v : ℝ) * t⌋ : ℝ) = 1 / 20 := heq
    dsimp only
    rw [div_eq_iff (ne_of_gt hv')]
    linarith
  have h2 : Int.fract ((v : ℝ) * t) ≠ 19 / 20 := by
    intro heq
    apply htF
    right
    have hvt0 : 0 ≤ (v : ℝ) * t := mul_nonneg hv'.le ht.1.le
    have hvt1 : (v : ℝ) * t < (v : ℝ) := by nlinarith [ht.2]
    have hfl0 : 0 ≤ ⌊(v : ℝ) * t⌋ := Int.floor_nonneg.mpr hvt0
    have hfl1 : ⌊(v : ℝ) * t⌋ < (v : ℤ) := by
      have : (⌊(v : ℝ) * t⌋ : ℝ) < (v : ℝ) := lt_of_le_of_lt (Int.floor_le _) hvt1
      exact_mod_cast this
    let k : ℕ := ⌊(v : ℝ) * t⌋.toNat
    have hk_eq : (k : ℤ) = ⌊(v : ℝ) * t⌋ := Int.toNat_of_nonneg hfl0
    have hk_cast : (k : ℝ) = (⌊(v : ℝ) * t⌋ : ℝ) := by exact_mod_cast hk_eq
    have hk_lt : k < v + 1 := by
      have : (k : ℤ) < (v : ℤ) := by rw [hk_eq]; exact hfl1
      omega
    refine ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
    have hfr : (v : ℝ) * t - (⌊(v : ℝ) * t⌋ : ℝ) = 19 / 20 := heq
    dsimp only
    rw [div_eq_iff (ne_of_gt hv')]
    linarith
  simp only [badSet, Set.mem_setOf_eq, ht, true_and]
  exact bad_iff_half_except v t h1 h2

private lemma half_one_vol :
    volume.real (Set.Ioo (0 : ℝ) 1 ∩ {t : ℝ | halfPred 1 t}) = 1 / 10 := by
  have hm := measurableSet_halfPred 1
  have hp := periodic_halfPred 1
  rw [measureReal_def, volume_Ioo_inter_eq_Ico, ← volume_Ico_periodic hm hp (-1 / 20 : ℝ)]
  have hset : Set.Ico (-1 / 20 : ℝ) (-1 / 20 + 1) ∩ {t : ℝ | halfPred 1 t} =
      Set.Ico (-1 / 20 : ℝ) (1 / 20) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_setOf_eq, halfPred, Nat.cast_one, one_mul]
    constructor
    · rintro ⟨⟨h1, h2⟩, hfr⟩
      have hfl : ⌊t + 1 / 20⌋ = 0 := by
        rw [Int.floor_eq_iff]; norm_num; exact ⟨by linarith, by linarith⟩
      unfold Int.fract at hfr
      rw [hfl] at hfr
      norm_num at hfr
      exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, by linarith⟩, ?_⟩
      have hfl : ⌊t + 1 / 20⌋ = 0 := by
        rw [Int.floor_eq_iff]; norm_num; exact ⟨by linarith, by linarith⟩
      unfold Int.fract
      rw [hfl]
      norm_num
      linarith
  rw [hset, Real.volume_Ico, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private lemma bad_vol_eq (v : ℕ) (hv : 0 < v) : volume.real (badSet v) = 1 / 10 := by
  rcases bad_symmDiff_half_finite v hv with ⟨F, hF, hiff⟩
  have heq : volume (badSet v) = volume (Set.Ioo (0 : ℝ) 1 ∩ {t : ℝ | halfPred v t}) := by
    apply measure_eq_of_symmDiff_finite hF
    · intro t ⟨ht1, ht2⟩
      by_contra htF
      exact ht2 ⟨ht1.1, (hiff t ht1.1 htF).mp ht1⟩
    · intro t ⟨ht1, ht2⟩
      by_contra htF
      exact ht2 ((hiff t ht1.1 htF).mpr ht1.2)
  rw [measureReal_def, heq, ← measureReal_def]
  have hdil : {t : ℝ | halfPred v t} = {t : ℝ | (v : ℝ) * t ∈ {u : ℝ | halfPred 1 u}} := by
    ext t
    simp [halfPred]
  rw [hdil, periodic_dilate (measurableSet_halfPred 1) (periodic_halfPred 1) v hv, half_one_vol]

end PeriodicTimeSplittingAux

theorem Conjectures.LonelyRunner.PeriodicTimeSplittingAndSpeedDilation : (by
  classical
  exact
    let bad : ℕ → Set ℝ := fun v => {t ∈ Set.Ioo (0 : ℝ) 1 |
      min (Int.fract ((v : ℝ) * t)) (1 - Int.fract ((v : ℝ) * t)) ≤ 1 / 20}
    let vol : Set ℝ → ℝ := fun s => MeasureTheory.volume.real s
    let half : ℕ → ℝ → Prop := fun v t => Int.fract ((v : ℝ)*t + 1/20) < 1/10
    let allBad : Finset ℕ → Set ℝ := fun T => {t ∈ Set.Ioo (0 : ℝ) 1 | ∀ v ∈ T, t ∈ bad v}
    let someBad : Finset ℕ → Set ℝ := fun T => {t : ℝ | ∃ v ∈ T, t ∈ bad v}
    (∀ (d : ℕ), 0 < d → ∀ (E : Set ℝ), MeasurableSet E → (∀ t : ℝ, t+1 ∈ E ↔ t ∈ E) →
      ∀ z : ℝ, vol (Set.Ioo 0 1 ∩ E) =
        (∑ j ∈ Finset.range d, vol {t ∈ Set.Ico z (z+1) | (t+j)/(d : ℝ) ∈ E}) / (d : ℝ)) ∧
    (∀ v : ℕ, 0 < v → vol (bad v) = 1/10) ∧
    ∀ (T : Finset ℕ), (∀ v ∈ T, 0 < v) → ∀ d : ℕ, 0 < d →
      vol (allBad T) = vol {t ∈ Set.Ioo (0 : ℝ) 1 | ∀ v ∈ T, half v t} ∧
      vol (someBad T) = vol {t ∈ Set.Ioo (0 : ℝ) 1 | ∃ v ∈ T, half v t} ∧
      vol (allBad (T.image (fun v => d*v))) = vol (allBad T) ∧
      vol (someBad (T.image (fun v => d*v))) = vol (someBad T)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro d hd E hEm hEp z
    exact PeriodicTimeSplittingAux.periodic_time_splitting d hd E hEm hEp z
  · intro v hv
    exact PeriodicTimeSplittingAux.bad_vol_eq v hv
  · intro T hTpos d hd
    have hbad_half : ∀ (S : Finset ℕ), (∀ v ∈ S, 0 < v) →
        ∃ F : Set ℝ, F.Finite ∧
          ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ F →
            ∀ v ∈ S, (t ∈ PeriodicTimeSplittingAux.badSet v ↔ PeriodicTimeSplittingAux.halfPred v t) := by
      intro S hS
      choose f hfF hfiff using fun v (hv : v ∈ S) =>
        PeriodicTimeSplittingAux.bad_symmDiff_half_finite v (hS v hv)
      refine ⟨⋃ v ∈ S, ⋃ (hv : v ∈ S), f v hv, ?_, ?_⟩
      · exact (Finset.finite_toSet S).biUnion fun v _ =>
          Set.finite_iUnion fun hv => hfF v hv
      · intro t ht htF v hv
        apply hfiff v hv t ht
        intro hmem
        apply htF
        exact Set.mem_iUnion₂.mpr ⟨v, hv, Set.mem_iUnion.mpr ⟨hv, hmem⟩⟩
    have hall_eq : ∀ (S : Finset ℕ), (∀ v ∈ S, 0 < v) →
        volume.real {t ∈ Set.Ioo (0 : ℝ) 1 | ∀ v ∈ S, t ∈ PeriodicTimeSplittingAux.badSet v} =
          volume.real {t ∈ Set.Ioo (0 : ℝ) 1 | ∀ v ∈ S, PeriodicTimeSplittingAux.halfPred v t} := by
      intro S hS
      rcases hbad_half S hS with ⟨F, hF, hiff⟩
      rw [measureReal_def, measureReal_def]
      congr 1
      apply PeriodicTimeSplittingAux.measure_eq_of_symmDiff_finite hF
      · intro t ⟨ht1, ht2⟩
        by_contra htF
        apply ht2
        exact ⟨ht1.1, fun v hv => (hiff t ht1.1 htF v hv).mp (ht1.2 v hv)⟩
      · intro t ⟨ht1, ht2⟩
        by_contra htF
        apply ht2
        exact ⟨ht1.1, fun v hv => (hiff t ht1.1 htF v hv).mpr (ht1.2 v hv)⟩
    have hsome_eq : ∀ (S : Finset ℕ), (∀ v ∈ S, 0 < v) →
        volume.real {t : ℝ | ∃ v ∈ S, t ∈ PeriodicTimeSplittingAux.badSet v} =
          volume.real {t ∈ Set.Ioo (0 : ℝ) 1 | ∃ v ∈ S, PeriodicTimeSplittingAux.halfPred v t} := by
      intro S hS
      rcases hbad_half S hS with ⟨F, hF, hiff⟩
      rw [measureReal_def, measureReal_def]
      congr 1
      apply PeriodicTimeSplittingAux.measure_eq_of_symmDiff_finite hF
      · intro t ⟨ht1, ht2⟩
        rcases ht1 with ⟨v, hv, htv⟩
        by_contra htF
        apply ht2
        exact ⟨htv.1, v, hv, (hiff t htv.1 htF v hv).mp htv⟩
      · intro t ⟨ht1, ht2⟩
        rcases ht1 with ⟨ht01, v, hv, htv⟩
        by_contra htF
        apply ht2
        exact ⟨v, hv, (hiff t ht01 htF v hv).mpr htv⟩
    have hTd_pos : ∀ v ∈ T.image (fun v => d * v), 0 < v := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      exact Nat.mul_pos hd (hTpos u hu)
    refine ⟨hall_eq T hTpos, hsome_eq T hTpos, ?_, ?_⟩
    · change volume.real {t ∈ Set.Ioo (0 : ℝ) 1 | ∀ v ∈ T.image (fun v => d * v), t ∈ PeriodicTimeSplittingAux.badSet v} =
        volume.real {t ∈ Set.Ioo (0 : ℝ) 1 | ∀ v ∈ T, t ∈ PeriodicTimeSplittingAux.badSet v}
      rw [hall_eq _ hTd_pos, hall_eq T hTpos]
      let E : Set ℝ := {t : ℝ | ∀ v ∈ T, PeriodicTimeSplittingAux.halfPred v t}
      have hEm : MeasurableSet E := by
        have h1 : E = ⋂ v ∈ T, {t : ℝ | PeriodicTimeSplittingAux.halfPred v t} := by
          ext t; simp [E]
        rw [h1]
        exact Finset.measurableSet_biInter T fun v _ => PeriodicTimeSplittingAux.measurableSet_halfPred v
      have hEp : ∀ t : ℝ, t + 1 ∈ E ↔ t ∈ E := by
        intro t
        simp only [E, Set.mem_setOf_eq]
        constructor
        · intro h v hv; exact (PeriodicTimeSplittingAux.periodic_halfPred v t).mp (h v hv)
        · intro h v hv; exact (PeriodicTimeSplittingAux.periodic_halfPred v t).mpr (h v hv)
      have h1 : {t ∈ Set.Ioo (0 : ℝ) 1 | ∀ v ∈ T.image (fun v => d * v), PeriodicTimeSplittingAux.halfPred v t} =
          Set.Ioo (0 : ℝ) 1 ∩ {t : ℝ | (d : ℝ) * t ∈ E} := by
        ext t
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Finset.mem_image, E,
          PeriodicTimeSplittingAux.halfPred]
        constructor
        · rintro ⟨ht, h⟩
          refine ⟨ht, fun v hv => ?_⟩
          have hdv := h (d * v) ⟨v, hv, rfl⟩
          have hmul : ((d * v : ℕ) : ℝ) * t = (v : ℝ) * ((d : ℝ) * t) := by push_cast; ring
          rwa [hmul] at hdv
        · rintro ⟨ht, h⟩
          refine ⟨ht, ?_⟩
          rintro _ ⟨v, hv, rfl⟩
          have hmul : ((d * v : ℕ) : ℝ) * t = (v : ℝ) * ((d : ℝ) * t) := by push_cast; ring
          rw [hmul]
          exact h v hv
      have h2 : {t ∈ Set.Ioo (0 : ℝ) 1 | ∀ v ∈ T, PeriodicTimeSplittingAux.halfPred v t} =
          Set.Ioo (0 : ℝ) 1 ∩ E := rfl
      rw [h1, h2]
      exact PeriodicTimeSplittingAux.periodic_dilate hEm hEp d hd
    · change volume.real {t : ℝ | ∃ v ∈ T.image (fun v => d * v), t ∈ PeriodicTimeSplittingAux.badSet v} =
        volume.real {t : ℝ | ∃ v ∈ T, t ∈ PeriodicTimeSplittingAux.badSet v}
      rw [hsome_eq _ hTd_pos, hsome_eq T hTpos]
      let E : Set ℝ := {t : ℝ | ∃ v ∈ T, PeriodicTimeSplittingAux.halfPred v t}
      have hEm : MeasurableSet E := by
        have h1 : E = ⋃ v ∈ T, {t : ℝ | PeriodicTimeSplittingAux.halfPred v t} := by
          ext t; simp [E]
        rw [h1]
        exact Finset.measurableSet_biUnion T fun v _ => PeriodicTimeSplittingAux.measurableSet_halfPred v
      have hEp : ∀ t : ℝ, t + 1 ∈ E ↔ t ∈ E := by
        intro t
        simp only [E, Set.mem_setOf_eq]
        constructor
        · rintro ⟨v, hv, h⟩; exact ⟨v, hv, (PeriodicTimeSplittingAux.periodic_halfPred v t).mp h⟩
        · rintro ⟨v, hv, h⟩; exact ⟨v, hv, (PeriodicTimeSplittingAux.periodic_halfPred v t).mpr h⟩
      have h1 : {t ∈ Set.Ioo (0 : ℝ) 1 | ∃ v ∈ T.image (fun v => d * v), PeriodicTimeSplittingAux.halfPred v t} =
          Set.Ioo (0 : ℝ) 1 ∩ {t : ℝ | (d : ℝ) * t ∈ E} := by
        ext t
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Finset.mem_image, E,
          PeriodicTimeSplittingAux.halfPred]
        constructor
        · rintro ⟨ht, _, ⟨v, hv, rfl⟩, h⟩
          refine ⟨ht, v, hv, ?_⟩
          have hmul : ((d * v : ℕ) : ℝ) * t = (v : ℝ) * ((d : ℝ) * t) := by push_cast; ring
          rwa [hmul] at h
        · rintro ⟨ht, v, hv, h⟩
          refine ⟨ht, d * v, ⟨v, hv, rfl⟩, ?_⟩
          have hmul : ((d * v : ℕ) : ℝ) * t = (v : ℝ) * ((d : ℝ) * t) := by push_cast; ring
          rwa [hmul]
      have h2 : {t ∈ Set.Ioo (0 : ℝ) 1 | ∃ v ∈ T, PeriodicTimeSplittingAux.halfPred v t} =
          Set.Ioo (0 : ℝ) 1 ∩ E := rfl
      rw [h1, h2]
      exact PeriodicTimeSplittingAux.periodic_dilate hEm hEp d hd

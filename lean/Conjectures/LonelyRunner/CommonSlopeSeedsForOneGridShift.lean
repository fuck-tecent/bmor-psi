import Mathlib
import Conjectures.LonelyRunner.CoreForbiddenOverlap
import Conjectures.LonelyRunner.PrimitiveSpeedStrongGapCount

noncomputable section

namespace CommonSlopeSeedsProof

open Finset MeasureTheory Set

private def rho (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

private lemma rho_add_int (x : ℝ) (n : ℤ) : rho (x + n) = rho x := by
  simp only [rho, Int.fract_add_intCast]

private lemma rho_neg (x : ℝ) : rho (-x) = rho x := by
  unfold rho
  by_cases h : Int.fract x = 0
  · have hneg : Int.fract (-x) = 0 := by
      have hfloor : x = (⌊x⌋ : ℝ) := by
        have := Int.fract_eq_zero_iff.mp h
        linarith [Int.fract_add_floor x]
      rw [hfloor, ← Int.cast_neg, Int.fract_intCast]
    rw [h, hneg]
  · rw [Int.fract_neg h]
    have h1 : 1 - (1 - Int.fract x) = Int.fract x := by ring
    rw [h1, min_comm]

private lemma rho_le_abs_sub_int (x : ℝ) (m : ℤ) : rho x ≤ |x - (m : ℝ)| := by
  have hfl : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hlt : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  by_cases hm : m ≤ ⌊x⌋
  · have hmR : (m : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast hm
    have h1 : rho x ≤ Int.fract x := min_le_left _ _
    have h2 : Int.fract x = x - (⌊x⌋ : ℝ) := rfl
    have h3 : x - (⌊x⌋ : ℝ) ≤ x - (m : ℝ) := by linarith
    have h4 : x - (m : ℝ) ≤ |x - (m : ℝ)| := le_abs_self _
    linarith
  · have hm1 : ⌊x⌋ + 1 ≤ m := by omega
    have hm1R : (⌊x⌋ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm1
    have h1 : rho x ≤ 1 - Int.fract x := min_le_right _ _
    have h2 : 1 - Int.fract x = (⌊x⌋ : ℝ) + 1 - x := by rw [Int.fract]; ring
    have h3 : (⌊x⌋ : ℝ) + 1 - x ≤ (m : ℝ) - x := by linarith
    have h4 : (m : ℝ) - x ≤ |x - (m : ℝ)| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith

private lemma rho_sub_le (x y : ℝ) : rho x - rho y ≤ |x - y| := by
  have hfl : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
  have hlt : y < (⌊y⌋ : ℝ) + 1 := Int.lt_floor_add_one y
  rcases min_cases (Int.fract y) (1 - Int.fract y) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · have h1 := rho_le_abs_sub_int x ⌊y⌋
    have h2 : |x - (⌊y⌋ : ℝ)| ≤ |x - y| + |y - (⌊y⌋ : ℝ)| := abs_sub_le x y (⌊y⌋ : ℝ)
    have h3 : |y - (⌊y⌋ : ℝ)| = Int.fract y := by
      rw [Int.fract, abs_of_nonneg (by linarith)]
    change rho y = Int.fract y at hmin
    linarith
  · have h1 := rho_le_abs_sub_int x (⌊y⌋ + 1)
    have h2 : |x - ((⌊y⌋ + 1 : ℤ) : ℝ)| ≤ |x - y| + |y - ((⌊y⌋ + 1 : ℤ) : ℝ)| :=
      abs_sub_le x y ((⌊y⌋ + 1 : ℤ) : ℝ)
    have h3 : |y - ((⌊y⌋ + 1 : ℤ) : ℝ)| = 1 - Int.fract y := by
      push_cast
      rw [abs_sub_comm, Int.fract, abs_of_nonneg (by linarith)]
      ring
    change rho y = 1 - Int.fract y at hmin
    linarith

private lemma continuous_rho : Continuous rho := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have h1 := rho_sub_le y x
  have h2 := rho_sub_le x y
  rw [abs_sub_comm] at h2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma measurable_rho : Measurable rho := continuous_rho.measurable

private lemma measurableSet_bad_single (v : ℕ) :
    MeasurableSet {t ∈ Set.Ioo (0 : ℝ) 1 | rho ((v : ℝ) * t) ≤ 1 / 20} := by
  have hrew : {t ∈ Set.Ioo (0 : ℝ) 1 | rho ((v : ℝ) * t) ≤ 1 / 20} =
      Set.Ioo (0 : ℝ) 1 ∩ (fun t : ℝ => rho ((v : ℝ) * t)) ⁻¹' Set.Iic ((1 : ℝ) / 20) := rfl
  rw [hrew]
  exact measurableSet_Ioo.inter
    (measurableSet_Iic.preimage (measurable_rho.comp (measurable_const.mul measurable_id)))

private lemma good_volume_from_bad (T : Finset ℕ) :
    let bad := {t : ℝ | ∃ v ∈ T, t ∈ Set.Ioo (0 : ℝ) 1 ∧ rho ((v : ℝ) * t) ≤ 1 / 20}
    let good := {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ v ∈ T, 1 / 20 < rho ((v : ℝ) * t)}
    volume.real good = 1 - volume.real bad := by
  dsimp only
  let bad := {t : ℝ | ∃ v ∈ T, t ∈ Set.Ioo (0 : ℝ) 1 ∧ rho ((v : ℝ) * t) ≤ 1 / 20}
  let good := {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ v ∈ T, 1 / 20 < rho ((v : ℝ) * t)}
  have hbad_meas : MeasurableSet bad := by
    have heq : bad = ⋃ v ∈ T, {t ∈ Set.Ioo (0 : ℝ) 1 | rho ((v : ℝ) * t) ≤ 1 / 20} := by
      ext t
      simp only [bad, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun ⟨v, hv, h1, h2⟩ => ⟨v, hv, h1, h2⟩, fun ⟨v, hv, h1, h2⟩ => ⟨v, hv, h1, h2⟩⟩
    rw [heq]
    exact Finset.measurableSet_biUnion T fun v _ => measurableSet_bad_single v
  have hdisj : Disjoint bad good := by
    rw [Set.disjoint_left]
    rintro t ⟨v, hvT, _, hle⟩ ⟨_, hgt⟩
    linarith [hgt v hvT]
  have hunion : bad ∪ good = Set.Ioo (0 : ℝ) 1 := by
    ext t
    simp only [Set.mem_union, bad, good, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨_, _, ht, _⟩ | ⟨ht, _⟩) <;> exact ht
    · intro ht
      by_cases h : ∀ v ∈ T, 1 / 20 < rho ((v : ℝ) * t)
      · exact Or.inr ⟨ht, h⟩
      · push Not at h
        obtain ⟨v, hvT, hle⟩ := h
        exact Or.inl ⟨v, hvT, ht, hle⟩
  have hbad_fin : volume bad ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (show bad ⊆ Set.Ioo (0 : ℝ) 1 from fun t ht => by
      have : t ∈ bad ∪ good := Or.inl ht
      rwa [hunion] at this)) (by simp : volume (Set.Ioo (0 : ℝ) 1) < ⊤)).ne
  have hgood_fin : volume good ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (show good ⊆ Set.Ioo (0 : ℝ) 1 from fun t ht => by
      have : t ∈ bad ∪ good := Or.inr ht
      rwa [hunion] at this)) (by simp : volume (Set.Ioo (0 : ℝ) 1) < ⊤)).ne
  have hadd : volume (bad ∪ good) = volume bad + volume good :=
    measure_union hdisj (by
      have heq : good = Set.Ioo (0 : ℝ) 1 \ bad := by
        rw [← hunion, Set.union_sdiff_left, Disjoint.sdiff_eq_left hdisj.symm]
      rw [heq]
      exact measurableSet_Ioo.diff hbad_meas)
  rw [hunion] at hadd
  have hreal : volume.real (Set.Ioo (0 : ℝ) 1) = volume.real bad + volume.real good := by
    unfold Measure.real
    rw [hadd, ENNReal.toReal_add hbad_fin hgood_fin]
  have hvol1 : volume.real (Set.Ioo (0 : ℝ) 1) = 1 := by
    simp [Measure.real, Real.volume_Ioo]
  linarith

/-! ### Long open interval inside `good` covered by `starts` -/

private lemma exists_long_good_interval (d : Fin 11 → ℕ) (hd_pos : ∀ i, 0 < d i)
    {starts : Set ℝ}
    (hstarts_def : starts = {x | x ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ (∀ i, 1 / 20 < rho ((d i : ℝ) * x)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ Set.Ioo x (x + ε), ∀ i, 1 / 20 < rho ((d i : ℝ) * y)})
    (hfin : starts.Finite)
    (hvol : (264 : ℝ) / 9500 ≤
      volume.real {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ i, 1 / 20 < rho ((d i : ℝ) * x)}) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b ≤ 1 ∧
      (∀ x ∈ Set.Ioo a b, ∀ i, 1 / 20 < rho ((d i : ℝ) * x)) ∧
      (264 : ℝ) / 9500 ≤ (starts.ncard : ℝ) * (b - a) := by
  classical
  let good : ℝ → Prop := fun x => ∀ i : Fin 11, 1 / 20 < rho ((d i : ℝ) * x)
  let G : Set ℝ := {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ good x}
  have hgood_open : IsOpen {x : ℝ | good x} := by
    have heq : {x : ℝ | good x} = ⋂ i : Fin 11, (fun x : ℝ => rho ((d i : ℝ) * x)) ⁻¹' Set.Ioi ((1 : ℝ) / 20) := by
      ext x; simp [good]
    rw [heq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_Ioi.preimage (continuous_rho.comp (continuous_const.mul continuous_id))
  have hnot_good_zero : ¬ good 0 := by
    intro h
    have h0 := h 0
    simp [rho] at h0
    linarith
  have hnot_good_near_zero : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / (20 * (d 0 : ℝ)) → ¬ good t := by
    intro t ht0 htle h
    have h0 := h 0
    have hd0 : (0 : ℝ) < (d 0 : ℝ) := by exact_mod_cast hd_pos 0
    have hdt0 : 0 ≤ (d 0 : ℝ) * t := mul_nonneg hd0.le ht0
    have hdt1 : (d 0 : ℝ) * t ≤ 1 / 20 := by
      have := mul_le_mul_of_nonneg_left htle hd0.le
      have hmul : (d 0 : ℝ) * (1 / (20 * (d 0 : ℝ))) = 1 / 20 := by field_simp [hd0.ne']
      linarith
    have hfl : ⌊(d 0 : ℝ) * t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hdt0, by linarith⟩
    have hfr : Int.fract ((d 0 : ℝ) * t) = (d 0 : ℝ) * t := by rw [Int.fract, hfl]; simp
    have hrho : rho ((d 0 : ℝ) * t) ≤ (d 0 : ℝ) * t :=
      (min_le_left _ _).trans_eq hfr
    linarith
  let F : Finset ℝ := hfin.toFinset
  let nextBad : ℝ → ℝ := fun s => sInf {t : ℝ | s < t ∧ (t = 1 ∨ ¬ good t)}
  have hnext_bdd : ∀ s : ℝ, BddBelow {t : ℝ | s < t ∧ (t = 1 ∨ ¬ good t)} := fun s =>
    ⟨s, fun _ ht => ht.1.le⟩
  have hnext_ne : ∀ s ∈ F, {t : ℝ | s < t ∧ (t = 1 ∨ ¬ good t)}.Nonempty := fun s hs => by
    have hs' : s ∈ starts := hfin.mem_toFinset.mp hs
    rw [hstarts_def] at hs'
    exact ⟨1, hs'.1.2, Or.inl rfl⟩
  have hnext_le1 : ∀ s ∈ F, nextBad s ≤ 1 := fun s hs => by
    have hs' : s ∈ starts := hfin.mem_toFinset.mp hs
    rw [hstarts_def] at hs'
    exact csInf_le (hnext_bdd s) ⟨hs'.1.2, Or.inl rfl⟩
  have hIoo_sub_good : ∀ s ∈ F, ∀ y ∈ Set.Ioo s (nextBad s), good y := by
    intro s hs y hy
    by_contra hng
    have hle : nextBad s ≤ y := csInf_le (hnext_bdd s) ⟨hy.1, Or.inr hng⟩
    linarith [hy.2]
  have hG_sub_union : G ⊆ ⋃ s ∈ F, Set.Ioo s (nextBad s) := by
    intro x hx
    rcases hx with ⟨hxIoo, hxgood⟩
    let B := {t : ℝ | t < x ∧ ¬ good t}
    have hB_ne : B.Nonempty := ⟨0, hxIoo.1, hnot_good_zero⟩
    have hB_bdd : BddAbove B := ⟨x, fun _ ht => ht.1.le⟩
    let sx : ℝ := sSup B
    have hsx_pos : 0 < sx := by
      have hd0 : (0 : ℝ) < (d 0 : ℝ) := by exact_mod_cast hd_pos 0
      let t0 : ℝ := min (x / 2) (1 / (40 * (d 0 : ℝ)))
      have ht0_pos : 0 < t0 := lt_min (by linarith [hxIoo.1]) (by positivity)
      have ht0_lt : t0 < x := lt_of_le_of_lt (min_le_left _ _) (by linarith [hxIoo.1])
      have ht0_le : t0 ≤ 1 / (20 * (d 0 : ℝ)) := by
        have h1 : t0 ≤ 1 / (40 * (d 0 : ℝ)) := min_le_right _ _
        have h2 : 1 / (40 * (d 0 : ℝ)) ≤ 1 / (20 * (d 0 : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      have ht0_B : t0 ∈ B := ⟨ht0_lt, hnot_good_near_zero t0 ht0_pos.le ht0_le⟩
      exact lt_of_lt_of_le ht0_pos (le_csSup hB_bdd ht0_B)
    obtain ⟨δ, hδ_pos, hδ_good⟩ := Metric.isOpen_iff.mp hgood_open x hxgood
    have hsx_lt_x : sx < x := by
      have hle : sx ≤ x - δ := csSup_le hB_ne fun t ht => by
        by_contra hgt
        push Not at hgt
        have hdist : dist t x < δ := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith, by linarith [ht.1]⟩
        exact ht.2 (hδ_good hdist)
      linarith
    have hnot_good_sx : ¬ good sx := by
      intro hgsx
      obtain ⟨δ1, hδ1_pos, hδ1_good⟩ := Metric.isOpen_iff.mp hgood_open sx hgsx
      have hle : sx ≤ sx - δ1 := csSup_le hB_ne fun t ht => by
        have ht_le_sx : t ≤ sx := le_csSup hB_bdd ht
        by_contra hgt
        push Not at hgt
        have hdist : dist t sx < δ1 := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith, by linarith⟩
        exact ht.2 (hδ1_good hdist)
      linarith
    have hall_good_between : ∀ y ∈ Set.Ioo sx x, good y := by
      intro y hy
      by_contra hng
      have hle : y ≤ sx := le_csSup hB_bdd ⟨hy.2, hng⟩
      linarith [hy.1]
    have hsx_starts : sx ∈ starts := by
      rw [hstarts_def]
      refine ⟨⟨hsx_pos, hsx_lt_x.trans hxIoo.2⟩, hnot_good_sx, x - sx, by linarith, fun y hy => ?_⟩
      exact hall_good_between y ⟨hy.1, by linarith [hy.2]⟩
    have hsx_F : sx ∈ F := hfin.mem_toFinset.mpr hsx_starts
    have hx_lt_next : x < nextBad sx := by
      let δ2 : ℝ := min δ ((1 - x) / 2)
      have hδ2_pos : 0 < δ2 := lt_min hδ_pos (by linarith [hxIoo.2])
      have hle : x + δ2 ≤ nextBad sx := le_csInf (hnext_ne sx hsx_F) fun t ht => by
        by_contra hlt
        push Not at hlt
        have ht_lt1 : t < 1 := by
          have : δ2 ≤ (1 - x) / 2 := min_le_right _ _
          linarith [hxIoo.2]
        have hng : ¬ good t := by
          rcases ht.2 with rfl | hng
          · linarith
          · exact hng
        by_cases htx : t < x
        · exact hng (hall_good_between t ⟨ht.1, htx⟩)
        · have hdist : dist t x < δ := by
            rw [Real.dist_eq, abs_lt]
            have : δ2 ≤ δ := min_le_left _ _
            exact ⟨by linarith, by linarith⟩
          exact hng (hδ_good hdist)
      linarith
    exact Set.mem_biUnion hsx_F ⟨hsx_lt_x, hx_lt_next⟩
  -- Measure bound: volume.real G ≤ ∑ s ∈ F, (nextBad s - s)
  have hsum_ge : (264 : ℝ) / 9500 ≤ ∑ s ∈ F, max 0 (nextBad s - s) := by
    have hvol_le : volume G ≤ ∑ s ∈ F, volume (Set.Ioo s (nextBad s)) :=
      (measure_mono hG_sub_union).trans (measure_biUnion_finset_le F _)
    have hfin_term : ∀ s ∈ F, volume (Set.Ioo s (nextBad s)) ≠ ⊤ := fun s _ => by
      simp [Real.volume_Ioo]
    have hfin_sum : (∑ s ∈ F, volume (Set.Ioo s (nextBad s))) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr hfin_term
    have hreal_le : volume.real G ≤ ∑ s ∈ F, volume.real (Set.Ioo s (nextBad s)) := by
      unfold Measure.real
      rw [← ENNReal.toReal_sum hfin_term]
      exact ENNReal.toReal_mono hfin_sum hvol_le
    have hterm_eq : ∀ s ∈ F, volume.real (Set.Ioo s (nextBad s)) = max 0 (nextBad s - s) := by
      intro s _
      simp only [Measure.real, Real.volume_Ioo]
      by_cases hle : nextBad s - s ≤ 0
      · rw [ENNReal.ofReal_of_nonpos hle, ENNReal.toReal_zero, max_eq_left hle]
      · push Not at hle
        rw [ENNReal.toReal_ofReal hle.le, max_eq_right hle.le]
    rw [Finset.sum_congr rfl hterm_eq] at hreal_le
    exact hvol.trans hreal_le
  have hF_ne : F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_ge
    norm_num at hsum_ge
  have hex_max : ∃ s ∈ F, (264 : ℝ) / 9500 ≤ (F.card : ℝ) * max 0 (nextBad s - s) := by
    by_contra! hall
    have hlt : ∑ s ∈ F, max 0 (nextBad s - s) < ∑ _s ∈ F, ((264 : ℝ) / 9500) / (F.card : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty hF_ne fun s hs => ?_
      have hFpos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast hF_ne.card_pos
      exact (lt_div_iff₀' hFpos).mpr (hall s hs)
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hFne : (F.card : ℝ) ≠ 0 := by exact_mod_cast hF_ne.card_pos.ne'
    rw [mul_div_cancel₀ _ hFne] at hlt
    linarith
  obtain ⟨s, hsF, hs_ge⟩ := hex_max
  have hs_pos_len : 0 < nextBad s - s := by
    by_contra! hle
    have hmax : max 0 (nextBad s - s) = 0 := max_eq_left hle
    rw [hmax, mul_zero] at hs_ge
    norm_num at hs_ge
  have hmax_eq : max 0 (nextBad s - s) = nextBad s - s := max_eq_right hs_pos_len.le
  rw [hmax_eq] at hs_ge
  have hs_in : s ∈ starts := hfin.mem_toFinset.mp hsF
  rw [hstarts_def] at hs_in
  have hcard_eq : F.card = starts.ncard := by
    rw [Set.ncard_eq_toFinset_card starts hfin]
  refine ⟨s, nextBad s, hs_in.1.1, by linarith, hnext_le1 s hsF, hIoo_sub_good s hsF, ?_⟩
  rwa [← hcard_eq]

/-! ### Measure of preimage of an interval under `τ ↦ Int.fract (g * τ)` -/

private lemma preimage_fract_Ioo_measure {g : ℕ} (hg : 0 < g) {α β : ℝ}
    (h0 : 0 ≤ α) (hab : α < β) (h1 : β ≤ 1) :
    let E := {τ : ℝ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧ Int.fract ((g : ℝ) * τ) ∈ Set.Ioo α β}
    β - α ≤ volume.real E := by
  dsimp only
  let E := {τ : ℝ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧ Int.fract ((g : ℝ) * τ) ∈ Set.Ioo α β}
  let I : ℕ → Set ℝ := fun r => Set.Ioo (((r : ℝ) + α) / (g : ℝ)) (((r : ℝ) + β) / (g : ℝ))
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hsub : (⋃ r ∈ Finset.range g, I r) ⊆ E := by
    intro τ hτ
    rcases Set.mem_iUnion₂.mp hτ with ⟨r, hr, hτI⟩
    have hrg : r < g := Finset.mem_range.mp hr
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hr1_le : (r : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast hrg
    have hτ1 : 0 < τ := lt_of_le_of_lt (div_nonneg (by linarith) hgR.le) hτI.1
    have hτ2 : τ < 1 := lt_of_lt_of_le hτI.2 ((div_le_one hgR).mpr (by linarith))
    have hgτ1 : (r : ℝ) + α < (g : ℝ) * τ := by
      have := (div_lt_iff₀ hgR).mp hτI.1; linarith
    have hgτ2 : (g : ℝ) * τ < (r : ℝ) + β := by
      have := (lt_div_iff₀ hgR).mp hτI.2; linarith
    have hfl : ⌊(g : ℝ) * τ⌋ = (r : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hfr : Int.fract ((g : ℝ) * τ) = (g : ℝ) * τ - (r : ℝ) := by
      rw [Int.fract, hfl]; push_cast; rfl
    exact ⟨⟨hτ1, hτ2⟩, by rw [hfr]; exact ⟨by linarith, by linarith⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range g : Set ℕ) I := by
    intro r1 _ r2 _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro τ h1' h2'
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hr12 : (r1 : ℝ) + 1 ≤ (r2 : ℝ) := by exact_mod_cast hlt
      have hup : ((r1 : ℝ) + β) / (g : ℝ) ≤ ((r2 : ℝ) + α) / (g : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hgR.le
      linarith [h1'.2, h2'.1]
    · have hr21 : (r2 : ℝ) + 1 ≤ (r1 : ℝ) := by exact_mod_cast hgt
      have hup : ((r2 : ℝ) + β) / (g : ℝ) ≤ ((r1 : ℝ) + α) / (g : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hgR.le
      linarith [h2'.2, h1'.1]
  have hvol_union : volume (⋃ r ∈ Finset.range g, I r) = ∑ r ∈ Finset.range g, volume (I r) :=
    measure_biUnion_finset hdisj fun _ _ => measurableSet_Ioo
  have hterm : ∀ r ∈ Finset.range g, volume (I r) = ENNReal.ofReal ((β - α) / (g : ℝ)) := by
    intro r _
    simp only [I, Real.volume_Ioo]
    congr 1
    field_simp [hgR.ne']
    ring
  have hE_fin : volume E ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (show E ⊆ Set.Ioo (0 : ℝ) 1 from fun _ h => h.1))
      (by simp : volume (Set.Ioo (0 : ℝ) 1) < ⊤)).ne
  have hvol_ge : ENNReal.ofReal (β - α) ≤ volume E := by
    calc
      ENNReal.ofReal (β - α)
          = ENNReal.ofReal ((g : ℝ) * ((β - α) / (g : ℝ))) := by
            congr 1; field_simp [hgR.ne']
      _ = (g : ℕ) • ENNReal.ofReal ((β - α) / (g : ℝ)) := by
            rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg g)]
      _ = ∑ r ∈ Finset.range g, volume (I r) := by
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range]
      _ = volume (⋃ r ∈ Finset.range g, I r) := hvol_union.symm
      _ ≤ volume E := measure_mono hsub
  have hreal := ENNReal.toReal_mono hE_fin hvol_ge
  rwa [ENNReal.toReal_ofReal (by linarith)] at hreal

private lemma preimage_fract_two_Ioo_measure {g : ℕ} (hg : 0 < g) {α β : ℝ}
    (h0 : 0 < β) (hba : β ≤ α) (h1 : α < 1) :
    let E := {τ : ℝ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (Int.fract ((g : ℝ) * τ) ∈ Set.Ioo α 1 ∨ Int.fract ((g : ℝ) * τ) ∈ Set.Ioo 0 β)}
    (1 - α) + β ≤ volume.real E := by
  dsimp only
  let E1 := {τ : ℝ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧ Int.fract ((g : ℝ) * τ) ∈ Set.Ioo α 1}
  let E2 := {τ : ℝ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧ Int.fract ((g : ℝ) * τ) ∈ Set.Ioo 0 β}
  let E := {τ : ℝ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧
    (Int.fract ((g : ℝ) * τ) ∈ Set.Ioo α 1 ∨ Int.fract ((g : ℝ) * τ) ∈ Set.Ioo 0 β)}
  have hdisj : Disjoint E1 E2 := by
    rw [Set.disjoint_left]
    rintro τ ⟨_, h1'⟩ ⟨_, h2'⟩
    linarith [h1'.1, h2'.2]
  have hunion : E1 ∪ E2 = E := by
    ext τ; simp only [Set.mem_union, E1, E2, E, Set.mem_ofPred_eq]; tauto
  have hE2_meas : MeasurableSet E2 := by
    have heq : E2 = Set.Ioo (0 : ℝ) 1 ∩ (fun τ : ℝ => Int.fract ((g : ℝ) * τ)) ⁻¹' Set.Ioo 0 β := rfl
    rw [heq]
    exact measurableSet_Ioo.inter
      (measurableSet_Ioo.preimage (measurable_fract.comp (measurable_const.mul measurable_id)))
  have hE1_fin : volume E1 ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (show E1 ⊆ Set.Ioo (0 : ℝ) 1 from fun _ h => h.1))
      (by simp : volume (Set.Ioo (0 : ℝ) 1) < ⊤)).ne
  have hE2_fin : volume E2 ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (show E2 ⊆ Set.Ioo (0 : ℝ) 1 from fun _ h => h.1))
      (by simp : volume (Set.Ioo (0 : ℝ) 1) < ⊤)).ne
  have hadd : volume.real E = volume.real E1 + volume.real E2 := by
    unfold Measure.real
    rw [← hunion, measure_union hdisj hE2_meas, ENNReal.toReal_add hE1_fin hE2_fin]
  have h1' := preimage_fract_Ioo_measure hg (by linarith : 0 ≤ α) h1 le_rfl
  have h2' := preimage_fract_Ioo_measure hg le_rfl h0 (by linarith : β ≤ 1)
  linarith

private lemma pullback_interval_vol {p g : ℕ} (hp_pos : (0 : ℝ) < (p : ℝ)) (hg_pos : 0 < g)
    {a b1 : ℝ} (hab1 : a < b1) (hplen_ge : (363 : ℝ) / 500 ≤ (p : ℝ) * (b1 - a))
    (hplen_le1 : (p : ℝ) * (b1 - a) ≤ 1) :
    (363 : ℝ) / 500 ≤ volume.real {τ : ℝ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ k : ℤ, (Int.fract ((g : ℝ) * τ) + (k : ℝ)) / (p : ℝ) ∈ Set.Ioo a b1} := by
  let G1 : Set ℝ := {τ : ℝ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∃ k : ℤ, (Int.fract ((g : ℝ) * τ) + (k : ℝ)) / (p : ℝ) ∈ Set.Ioo a b1}
  let k0 : ℤ := ⌊(p : ℝ) * a⌋
  have hk0_le : (k0 : ℝ) ≤ (p : ℝ) * a := Int.floor_le _
  have hk0_lt : (p : ℝ) * a < (k0 : ℝ) + 1 := Int.lt_floor_add_one _
  have hG1_fin : volume G1 ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (show G1 ⊆ Set.Ioo (0 : ℝ) 1 from fun _ h => h.1))
      (by simp : volume (Set.Ioo (0 : ℝ) 1) < ⊤)).ne
  by_cases hwrap : (p : ℝ) * b1 ≤ (k0 : ℝ) + 1
  · let α : ℝ := (p : ℝ) * a - (k0 : ℝ)
    let β : ℝ := (p : ℝ) * b1 - (k0 : ℝ)
    have hα0 : 0 ≤ α := by dsimp [α]; linarith
    have hαβ : α < β := by
      dsimp [α, β]
      have := mul_lt_mul_of_pos_left hab1 hp_pos
      linarith
    have hβ1 : β ≤ 1 := by dsimp [β]; linarith
    let E0 := {τ : ℝ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧ Int.fract ((g : ℝ) * τ) ∈ Set.Ioo α β}
    have hsub : E0 ⊆ G1 := by
      rintro τ ⟨hτ, hfr⟩
      refine ⟨hτ, k0, ?_, ?_⟩
      · rw [lt_div_iff₀ hp_pos]; dsimp [α] at hfr; linarith [hfr.1]
      · rw [div_lt_iff₀ hp_pos]; dsimp [β] at hfr; linarith [hfr.2]
    have hvol0 := preimage_fract_Ioo_measure hg_pos hα0 hαβ hβ1
    have hlen0 : β - α = (p : ℝ) * (b1 - a) := by dsimp [α, β]; ring
    exact hplen_ge.trans (hlen0 ▸ hvol0.trans (ENNReal.toReal_mono hG1_fin (measure_mono hsub)))
  · push Not at hwrap
    let α : ℝ := (p : ℝ) * a - (k0 : ℝ)
    let β : ℝ := (p : ℝ) * b1 - ((k0 : ℝ) + 1)
    have hβ0 : 0 < β := by dsimp [β]; linarith
    have hβα : β ≤ α := by dsimp [α, β]; linarith
    have hα1 : α < 1 := by dsimp [α]; linarith
    let E0 := {τ : ℝ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (Int.fract ((g : ℝ) * τ) ∈ Set.Ioo α 1 ∨ Int.fract ((g : ℝ) * τ) ∈ Set.Ioo 0 β)}
    have hsub : E0 ⊆ G1 := by
      rintro τ ⟨hτ, hfr | hfr⟩
      · refine ⟨hτ, k0, ?_, ?_⟩
        · rw [lt_div_iff₀ hp_pos]; dsimp [α] at hfr; linarith [hfr.1]
        · rw [div_lt_iff₀ hp_pos]; linarith [hfr.2]
      · refine ⟨hτ, k0 + 1, ?_, ?_⟩
        · rw [lt_div_iff₀ hp_pos]; push_cast; linarith [hfr.1]
        · rw [div_lt_iff₀ hp_pos]; push_cast; dsimp [β] at hfr; linarith [hfr.2]
    have hvol0 := preimage_fract_two_Ioo_measure hg_pos hβ0 hβα hα1
    have hlen0 : (1 - α) + β = (p : ℝ) * (b1 - a) := by dsimp [α, β]; ring
    exact hplen_ge.trans (hlen0 ▸ hvol0.trans (ENNReal.toReal_mono hG1_fin (measure_mono hsub)))

theorem main_proof :
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    ∀ (p : ℕ), p.Prime → 2390413893210433 ≤ p →
      ∀ (b : Fin 8 → ℕ), Function.Injective b → (∀ j, 0 < b j) →
      ∀ (U : ℕ), (¬ p ∣ U) →
      ∀ (q : Fin 11 → ℤ) (c : Fin 11 → ℕ), (∀ i, 0 < c i) →
        24 * (∑ i, c i) < p →
        let V : Fin 11 → ℤ := fun i => (p : ℤ) * q i + (c i : ℤ) * (U : ℤ)
        (∀ i, V i ≠ 0) → Function.Injective (fun i => (V i).natAbs) →
        (∀ i, ¬ (p : ℤ) ∣ V i) →
        (∀ i j, q i * (c j : ℤ) = q j * (c i : ℤ)) →
        (1 : ℝ) / 100 ≤ MeasureTheory.volume.real {τ : ℝ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧
          (∀ j, 1 / 20 < ρ ((b j : ℝ) * τ)) ∧
          ∃ l : Fin p, ∀ i, 1 / 20 < ρ ((V i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ)))} := by
  classical
  dsimp only
  intro p hp hp_big b hb_inj hb_pos U _hU q c hc_pos h24K hV_ne hV_inj hV_ndvd hsame
  let V : Fin 11 → ℤ := fun i => (p : ℤ) * q i + (c i : ℤ) * (U : ℤ)
  -- Step 1: Factor out g = gcd(|V i|), get primitive d i = |V i| / g with d i ≤ c i
  let A : Fin 11 → ℕ := fun i => (V i).natAbs
  have hA_pos : ∀ i, 0 < A i := fun i => Int.natAbs_pos.mpr (hV_ne i)
  let g : ℕ := Finset.univ.gcd A
  have hg_dvd : ∀ i, g ∣ A i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos (hg_dvd 0) (hA_pos 0)
  let d : Fin 11 → ℕ := fun i => A i / g
  have hg_mul : ∀ i, g * d i = A i := fun i => Nat.mul_div_cancel' (hg_dvd i)
  have hd_pos : ∀ i, 0 < d i := fun i => by
    have h1 := hg_mul i
    have h2 := hA_pos i
    by_contra! h0
    have : d i = 0 := by omega
    rw [this, mul_zero] at h1
    omega
  have hd_inj : Function.Injective d := fun i j hij => by
    apply hV_inj
    change A i = A j
    rw [← hg_mul i, ← hg_mul j, hij]
  have hd_gcd : Finset.univ.gcd d = 1 := by
    let k := Finset.univ.gcd d
    have hgk_dvd : ∀ i, g * k ∣ A i := fun i => by
      rw [← hg_mul i]
      exact mul_dvd_mul_left g (Finset.gcd_dvd (Finset.mem_univ i))
    have hgk_g : g * k ∣ g := Finset.dvd_gcd fun i _ => hgk_dvd i
    obtain ⟨t, ht⟩ := hgk_g
    have hkt : k * t = 1 := by
      have : g * (k * t) = g * 1 := by linarith
      exact mul_left_cancel₀ hg_pos.ne' this
    exact Nat.eq_one_of_mul_eq_one_right hkt
  have hg_ndvd : ¬ p ∣ g := by
    intro hpg
    have hpA : p ∣ A 0 := hpg.trans (hg_dvd 0)
    have hpV : (p : ℤ) ∣ V 0 := Int.natCast_dvd.mpr hpA
    exact hV_ndvd 0 hpV
  have hd_le_c : ∀ i, d i ≤ c i := by
    have hVc : ∀ i j, V i * (c j : ℤ) = V j * (c i : ℤ) := fun i j => by
      dsimp [V]
      have h1 := hsame i j
      calc
        ((p : ℤ) * q i + (c i : ℤ) * (U : ℤ)) * (c j : ℤ)
            = (p : ℤ) * (q i * (c j : ℤ)) + (U : ℤ) * (c i : ℤ) * (c j : ℤ) := by ring
        _ = (p : ℤ) * (q j * (c i : ℤ)) + (U : ℤ) * (c i : ℤ) * (c j : ℤ) := by rw [h1]
        _ = ((p : ℤ) * q j + (c j : ℤ) * (U : ℤ)) * (c i : ℤ) := by ring
    have hAc : ∀ i j, A i * c j = A j * c i := fun i j => by
      have h := congrArg Int.natAbs (hVc i j)
      simpa [A, Int.natAbs_mul] using h
    have hdc : ∀ i j, d i * c j = d j * c i := fun i j => by
      have h := hAc i j
      rw [← hg_mul i, ← hg_mul j] at h
      have h' : g * (d i * c j) = g * (d j * c i) := by linarith
      exact mul_left_cancel₀ hg_pos.ne' h'
    intro i
    let m := Finset.univ.gcd (fun j => d j * c i)
    have hdi_m : d i ∣ m := Finset.dvd_gcd fun j _ => by
      rw [← hdc i j]; exact dvd_mul_right _ _
    have hci_m : c i ∣ m := Finset.dvd_gcd fun j _ => dvd_mul_left _ _
    obtain ⟨r, hr⟩ := hci_m
    have hr_d : ∀ j, r ∣ d j := fun j => by
      have hm_dvd : m ∣ d j * c i := Finset.gcd_dvd (Finset.mem_univ j)
      rw [hr] at hm_dvd
      obtain ⟨s, hs⟩ := hm_dvd
      refine ⟨s, ?_⟩
      have : c i * d j = c i * (r * s) := by linarith
      exact mul_left_cancel₀ (hc_pos i).ne' this
    have hr_1 : r ∣ 1 := by
      rw [← hd_gcd]
      exact Finset.dvd_gcd fun j _ => hr_d j
    have hr_eq1 : r = 1 := Nat.dvd_one.mp hr_1
    have hm_eq : m = c i := by rw [hr, hr_eq1, mul_one]
    rw [hm_eq] at hdi_m
    exact Nat.le_of_dvd (hc_pos i) hdi_m
  have h24d : 24 * (∑ i, d i) < p := by
    have hsum_le : (∑ i, d i) ≤ ∑ i, c i := Finset.sum_le_sum fun i _ => hd_le_c i
    omega
  -- Step 2: CoreForbiddenOverlap for 8-speed core (≥ 543/1900) and 11-speed d (≥ 264/9500)
  have hcore_ov := Conjectures.LonelyRunner.CoreForbiddenOverlap.1
  dsimp only at hcore_ov
  let Bset : Finset ℕ := Finset.univ.image b
  have hB_card : Bset.card = 8 := by
    rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin]
  have hB_pos : ∀ v ∈ Bset, 0 < v := by
    intro v hv; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact hb_pos j
  have hB_sav := hcore_ov Bset hB_pos (by omega) (by omega)
  rw [hB_card] at hB_sav
  let goodCore : Set ℝ := {τ : ℝ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ j : Fin 8, 1 / 20 < rho ((b j : ℝ) * τ)}
  have hgoodCore_vol : (543 : ℝ) / 1900 ≤ volume.real goodCore := by
    have hgoodCore_eq : goodCore = {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ v ∈ Bset, 1 / 20 < rho ((v : ℝ) * t)} := by
      ext t; simp [goodCore, Bset]
    rw [hgoodCore_eq, good_volume_from_bad Bset]
    have hbad_eq : {t : ℝ | ∃ v ∈ Bset, t ∈ Set.Ioo (0 : ℝ) 1 ∧ rho ((v : ℝ) * t) ≤ 1 / 20} =
        {t : ℝ | ∃ v ∈ Bset, t ∈ {t ∈ Set.Ioo (0 : ℝ) 1 |
          min (Int.fract ((v : ℝ) * t)) (1 - Int.fract ((v : ℝ) * t)) ≤ 1 / 20}} := by
      ext t; simp [rho]
    rw [hbad_eq]
    have h8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
    rw [h8] at hB_sav
    linarith
  let Dset : Finset ℕ := Finset.univ.image d
  have hD_card : Dset.card = 11 := by
    rw [Finset.card_image_of_injective _ hd_inj, Finset.card_univ, Fintype.card_fin]
  have hD_pos : ∀ v ∈ Dset, 0 < v := by
    intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact hd_pos i
  have hD_sav := hcore_ov Dset hD_pos (by omega) (by omega)
  rw [hD_card] at hD_sav
  have hgoodD_vol : (264 : ℝ) / 9500 ≤
      volume.real {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ i : Fin 11, 1 / 20 < rho ((d i : ℝ) * x)} := by
    have hgoodD_eq : {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ i : Fin 11, 1 / 20 < rho ((d i : ℝ) * x)} =
        {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ v ∈ Dset, 1 / 20 < rho ((v : ℝ) * t)} := by
      ext t; simp [Dset]
    rw [hgoodD_eq, good_volume_from_bad Dset]
    have hbad_eq : {t : ℝ | ∃ v ∈ Dset, t ∈ Set.Ioo (0 : ℝ) 1 ∧ rho ((v : ℝ) * t) ≤ 1 / 20} =
        {t : ℝ | ∃ v ∈ Dset, t ∈ {t ∈ Set.Ioo (0 : ℝ) 1 |
          min (Int.fract ((v : ℝ) * t)) (1 - Int.fract ((v : ℝ) * t)) ≤ 1 / 20}} := by
      ext t; simp [rho]
    rw [hbad_eq]
    have h11 : ((11 : ℕ) : ℝ) = 11 := by norm_num
    rw [h11] at hD_sav
    linarith
  -- Step 3: PrimitiveSpeedStrongGapCount gives a long good interval (a, b) with p * (b - a) ≥ 363 / 500
  have hgap := Conjectures.LonelyRunner.PrimitiveSpeedStrongGapCount d hd_inj hd_pos hd_gcd
  dsimp only at hgap
  rcases hgap with ⟨hstarts_fin, hstarts_card⟩
  let starts : Set ℝ := {x | x ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ (∀ i, 1 / 20 < rho ((d i : ℝ) * x)) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ Set.Ioo x (x + ε), ∀ i, 1 / 20 < rho ((d i : ℝ) * y)}
  obtain ⟨a, b0, ha0, hab0, hb01, hIoo_good, hlen_ge⟩ :=
    exists_long_good_interval d hd_pos rfl hstarts_fin hgoodD_vol
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_len : (363 : ℝ) / 500 ≤ (p : ℝ) * (b0 - a) := by
    have hm_bound : 27 * (starts.ncard : ℝ) ≤ (1033 / 1000 : ℝ) * (p : ℝ) := by
      have h1 : 9 * starts.ncard ≤ 8 * (∑ i, d i) + 11 * 2329089562800 := hstarts_card
      have h2 : 27 * starts.ncard ≤ 24 * (∑ i, d i) + 33 * 2329089562800 := by omega
      have h3 : (27 : ℝ) * (starts.ncard : ℝ) ≤ (p : ℝ) + 33 * 2329089562800 := by
        have h2R : (27 : ℝ) * (starts.ncard : ℝ) ≤ (24 : ℝ) * ((∑ i, d i : ℕ) : ℝ) + 33 * 2329089562800 := by
          exact_mod_cast h2
        have h24R : (24 : ℝ) * ((∑ i, d i : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast h24d
        linarith
      have hpR : (2390413893210433 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_big
      linarith
    have hm_pos : (0 : ℝ) < (starts.ncard : ℝ) := by
      by_contra! hle
      have h0 : (starts.ncard : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      rw [h0, zero_mul] at hlen_ge
      norm_num at hlen_ge
    have hmul : (363 / 500 : ℝ) * (starts.ncard : ℝ) ≤ (p : ℝ) * (starts.ncard : ℝ) * (b0 - a) := by
      have h1 : (363 / 500 : ℝ) * (starts.ncard : ℝ) ≤ (264 / 9500 : ℝ) * (p : ℝ) := by
        linarith
      have h2 : (264 / 9500 : ℝ) * (p : ℝ) ≤ (p : ℝ) * ((starts.ncard : ℝ) * (b0 - a)) := by
        have := mul_le_mul_of_nonneg_left hlen_ge hp_pos.le
        linarith
      linarith
    have hmul' : (starts.ncard : ℝ) * ((363 : ℝ) / 500) ≤ (starts.ncard : ℝ) * ((p : ℝ) * (b0 - a)) := by
      linarith
    exact le_of_mul_le_mul_left hmul' hm_pos
  -- Step 4: Shrink interval to b1 = min b0 (a + 1 / p), build E_u ⊆ (0,1) and pullback G1
  let b1 : ℝ := min b0 (a + 1 / (p : ℝ))
  have hb1_le_b0 : b1 ≤ b0 := min_le_left _ _
  have hab1 : a < b1 := lt_min hab0 (by linarith only [show (0 : ℝ) < 1 / (p : ℝ) by positivity])
  have hplen_ge : (363 : ℝ) / 500 ≤ (p : ℝ) * (b1 - a) := by
    by_cases h : b0 ≤ a + 1 / (p : ℝ)
    · rw [show b1 = b0 from min_eq_left h]; exact hp_len
    · rw [show b1 = a + 1 / (p : ℝ) from min_eq_right (le_of_not_ge h)]
      have heq : (p : ℝ) * (a + 1 / (p : ℝ) - a) = 1 := by field_simp [hp_pos.ne']; ring
      rw [heq]; norm_num
  have hplen_le1 : (p : ℝ) * (b1 - a) ≤ 1 := by
    have h1 : b1 - a ≤ 1 / (p : ℝ) := by
      have : b1 ≤ a + 1 / (p : ℝ) := min_le_right _ _
      linarith only [this]
    have h2 := mul_le_mul_of_nonneg_left h1 hp_pos.le
    have h3 : (p : ℝ) * (1 / (p : ℝ)) = 1 := by field_simp [hp_pos.ne']
    linarith only [h2, h3]
  let G1 : Set ℝ := {τ : ℝ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∃ k : ℤ, (Int.fract ((g : ℝ) * τ) + (k : ℝ)) / (p : ℝ) ∈ Set.Ioo a b1}
  have hG1_vol : (363 : ℝ) / 500 ≤ volume.real G1 :=
    pullback_interval_vol hp_pos hg_pos hab1 hplen_ge hplen_le1
  -- Step 5: Every τ ∈ goodCore ∩ G1 lies in the target set
  let target : Set ℝ := {τ : ℝ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧
    (∀ j, 1 / 20 < rho ((b j : ℝ) * τ)) ∧
    ∃ l : Fin p, ∀ i, 1 / 20 < rho ((V i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ)))}
  have hsub_target : goodCore ∩ G1 ⊆ target := by
    rintro τ ⟨⟨hτ_Ioo, hτ_b⟩, ⟨_, k, hk_mem⟩⟩
    refine ⟨hτ_Ioo, hτ_b, ?_⟩
    let : Fact p.Prime := ⟨hp⟩
    have hgz : (g : ZMod p) ≠ 0 := by
      intro hz
      exact hg_ndvd ((ZMod.natCast_eq_zero_iff g p).mp hz)
    let m0 : ℤ := ⌊(g : ℝ) * τ⌋
    let lZ : ZMod p := ((k - m0 : ℤ) : ZMod p) * (g : ZMod p)⁻¹
    let l : Fin p := ⟨lZ.val, ZMod.val_lt lZ⟩
    have hgl : ((((m0 + (g : ℤ) * (l.val : ℤ) - k) : ℤ) : ZMod p)) = 0 := by
      push_cast
      have hl_cast : (l.val : ZMod p) = lZ := ZMod.natCast_zmod_val lZ
      rw [hl_cast]
      dsimp [lZ]
      push_cast
      have hcancel : (g : ZMod p) * (((k : ZMod p) - (m0 : ZMod p)) * (g : ZMod p)⁻¹) =
          (k : ZMod p) - (m0 : ZMod p) := by
        rw [← mul_assoc, mul_comm (g : ZMod p), mul_assoc, mul_inv_cancel₀ hgz, mul_one]
      rw [hcancel]
      ring
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (m0 + (g : ℤ) * (l.val : ℤ) - k) p).mp hgl
    refine ⟨l, fun i => ?_⟩
    have hx_good : 1 / 20 < rho ((d i : ℝ) * ((Int.fract ((g : ℝ) * τ) + (k : ℝ)) / (p : ℝ))) :=
      hIoo_good _ ⟨hk_mem.1, hk_mem.2.trans_le hb1_le_b0⟩ i
    have hshift : (g : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ)) =
        (Int.fract ((g : ℝ) * τ) + (k : ℝ)) / (p : ℝ) + (t : ℝ) := by
      have htR : (m0 : ℝ) + (g : ℝ) * (l.val : ℝ) - (k : ℝ) = (p : ℝ) * (t : ℝ) := by exact_mod_cast ht
      have hfr : Int.fract ((g : ℝ) * τ) + (m0 : ℝ) = (g : ℝ) * τ := Int.fract_add_floor ((g : ℝ) * τ)
      field_simp [hp_pos.ne']
      linarith only [htR, hfr]
    have hVi_eq : (V i : ℝ) = ((A i : ℝ)) ∨ (V i : ℝ) = -((A i : ℝ)) := by
      rcases Int.natAbs_eq (V i) with hpos' | hneg'
      · left
        have h1 := congrArg (Int.cast (R := ℝ)) hpos'
        simpa [A] using h1
      · right
        have h1 := congrArg (Int.cast (R := ℝ)) hneg'
        simpa [A] using h1
    have hdi_g : (A i : ℝ) = (d i : ℝ) * (g : ℝ) := by
      have := hg_mul i
      have hR : (g : ℝ) * (d i : ℝ) = (A i : ℝ) := by exact_mod_cast this
      linarith
    have hrho_A : rho ((A i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ))) =
        rho ((d i : ℝ) * ((Int.fract ((g : ℝ) * τ) + (k : ℝ)) / (p : ℝ))) := by
      rw [hdi_g, mul_assoc, hshift, mul_add]
      have hint : (d i : ℝ) * (t : ℝ) = (((d i : ℤ) * t : ℤ) : ℝ) := by push_cast; rfl
      rw [hint, rho_add_int]
    rcases hVi_eq with hpos' | hneg'
    · rw [hpos', hrho_A]; exact hx_good
    · rw [hneg', neg_mul, rho_neg, hrho_A]; exact hx_good
  -- Step 6: Intersect goodCore and G1 inside (0, 1)
  have htarget_fin : volume target ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (show target ⊆ Set.Ioo (0 : ℝ) 1 from fun _ h => h.1))
      (by simp : volume (Set.Ioo (0 : ℝ) 1) < ⊤)).ne
  have hinter_vol : volume.real goodCore + volume.real G1 - 1 ≤ volume.real (goodCore ∩ G1) := by
    have hGC_meas : MeasurableSet goodCore := by
      have heq : goodCore = Set.Ioo (0 : ℝ) 1 ∩ ⋂ j : Fin 8, (fun τ : ℝ => rho ((b j : ℝ) * τ)) ⁻¹' Set.Ioi ((1 : ℝ) / 20) := by
        ext τ; simp [goodCore]
      rw [heq]
      exact measurableSet_Ioo.inter (MeasurableSet.iInter fun j =>
        measurableSet_Ioi.preimage (measurable_rho.comp (measurable_const.mul measurable_id)))
    have hsub_u : goodCore ∪ G1 ⊆ Set.Ioo (0 : ℝ) 1 :=
      Set.union_subset (fun _ h => h.1) (fun _ h => h.1)
    have hvol_u : volume (goodCore ∪ G1) ≤ volume (Set.Ioo (0 : ℝ) 1) := measure_mono hsub_u
    have hvol_add : volume (goodCore ∪ G1) + volume (goodCore ∩ G1) = volume goodCore + volume G1 :=
      measure_union_add_inter' hGC_meas G1
    have hfin1 : volume (goodCore ∪ G1) ≠ ⊤ :=
      (lt_of_le_of_lt hvol_u (by simp : volume (Set.Ioo (0 : ℝ) 1) < ⊤)).ne
    have hfin2 : volume (goodCore ∩ G1) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (show goodCore ∩ G1 ⊆ Set.Ioo (0 : ℝ) 1 from fun _ h => h.1.1))
        (by simp : volume (Set.Ioo (0 : ℝ) 1) < ⊤)).ne
    have hfin3 : volume goodCore ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (show goodCore ⊆ Set.Ioo (0 : ℝ) 1 from fun _ h => h.1))
        (by simp : volume (Set.Ioo (0 : ℝ) 1) < ⊤)).ne
    have hfin4 : volume G1 ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (show G1 ⊆ Set.Ioo (0 : ℝ) 1 from fun _ h => h.1))
        (by simp : volume (Set.Ioo (0 : ℝ) 1) < ⊤)).ne
    have hreal_add : volume.real (goodCore ∪ G1) + volume.real (goodCore ∩ G1) =
        volume.real goodCore + volume.real G1 := by
      unfold Measure.real
      rw [← ENNReal.toReal_add hfin1 hfin2, hvol_add, ENNReal.toReal_add hfin3 hfin4]
    have hreal_u : volume.real (goodCore ∪ G1) ≤ 1 := by
      have h1 : volume.real (Set.Ioo (0 : ℝ) 1) = 1 := by simp [Measure.real, Real.volume_Ioo]
      rw [← h1]
      exact ENNReal.toReal_mono (by simp) hvol_u
    linarith only [hreal_add, hreal_u]
  have hmono_target : volume.real (goodCore ∩ G1) ≤ volume.real target :=
    ENNReal.toReal_mono htarget_fin (measure_mono hsub_target)
  change (1 : ℝ) / 100 ≤ volume.real target
  linarith only [hgoodCore_vol, hG1_vol, hinter_vol, hmono_target]

end CommonSlopeSeedsProof

end

theorem Conjectures.LonelyRunner.CommonSlopeSeedsForOneGridShift : (by
  classical
  exact
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    ∀ (p : ℕ), p.Prime → 2390413893210433 ≤ p →
      ∀ (b : Fin 8 → ℕ), Function.Injective b → (∀ j, 0 < b j) →
      ∀ (U : ℕ), (¬ p ∣ U) →
      ∀ (q : Fin 11 → ℤ) (c : Fin 11 → ℕ), (∀ i, 0 < c i) →
        24 * (∑ i, c i) < p →
        let V : Fin 11 → ℤ := fun i => (p : ℤ) * q i + (c i : ℤ) * (U : ℤ)
        (∀ i, V i ≠ 0) → Function.Injective (fun i => (V i).natAbs) →
        (∀ i, ¬ (p : ℤ) ∣ V i) →
        (∀ i j, q i * (c j : ℤ) = q j * (c i : ℤ)) →
        (1 : ℝ) / 100 ≤ MeasureTheory.volume.real {τ : ℝ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧
          (∀ j, 1 / 20 < ρ ((b j : ℝ) * τ)) ∧
          ∃ l : Fin p, ∀ i, 1 / 20 < ρ ((V i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ)))}) := by
  exact CommonSlopeSeedsProof.main_proof

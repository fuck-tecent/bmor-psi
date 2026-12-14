import Mathlib
import Conjectures.LonelyRunner.HeightNineteenLowRankShiftDensity
import Conjectures.LonelyRunner.ShortRelationCommonUnitCoefficientBound
import Conjectures.LonelyRunner.MovingArcCoverMeasure
import Conjectures.LonelyRunner.PrimitiveSpeedStrongGapCount

open MeasureTheory Set
open scoped Pointwise

namespace LonelyRunnerPrimeCommonTime

private noncomputable def rho (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

private lemma rho_add_int (x : ℝ) (k : ℤ) : rho (x + (k : ℝ)) = rho x := by
  simp [rho, Int.fract_add_intCast]

private lemma rho_sub_int (x : ℝ) (k : ℤ) : rho (x - (k : ℝ)) = rho x := by
  have h : x - (k : ℝ) = x + ((-k : ℤ) : ℝ) := by push_cast; ring
  rw [h, rho_add_int]

private lemma rho_neg (x : ℝ) : rho (-x) = rho x := by
  unfold rho
  by_cases h0 : Int.fract x = 0
  · have h1 : Int.fract (-x) = 0 := by
      rw [Int.fract_eq_zero_iff] at h0 ⊢
      rcases h0 with ⟨k, hk⟩
      exact ⟨-k, by push_cast; linarith⟩
    simp [h0, h1]
  · have hpos : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm h0)
    have hlt : Int.fract x < 1 := Int.fract_lt_one x
    have h1 : Int.fract (-x) = 1 - Int.fract x := by
      rw [Int.fract_neg h0]
    rw [h1]
    have h2 : 1 - (1 - Int.fract x) = Int.fract x := by ring
    rw [h2, min_comm]

private lemma rho_nonneg (x : ℝ) : 0 ≤ rho x := by
  unfold rho
  exact le_min (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x])

private lemma rho_le_abs_sub_int (x : ℝ) (k : ℤ) : rho x ≤ |x - (k : ℝ)| := by
  unfold rho
  set m : ℤ := ⌊x⌋
  have hm_le : (m : ℝ) ≤ x := Int.floor_le x
  have hm_lt : x < (m : ℝ) + 1 := Int.lt_floor_add_one x
  have hfr : Int.fract x = x - (m : ℝ) := rfl
  rcases le_or_gt k m with hkm | hkm
  · have hkm' : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
    calc min (Int.fract x) (1 - Int.fract x)
        ≤ Int.fract x := min_le_left _ _
      _ = x - (m : ℝ) := hfr
      _ ≤ x - (k : ℝ) := by linarith
      _ ≤ |x - (k : ℝ)| := le_abs_self _
  · have hmk1 : m + 1 ≤ k := by omega
    have hmk1' : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hmk1
    calc min (Int.fract x) (1 - Int.fract x)
        ≤ 1 - Int.fract x := min_le_right _ _
      _ = (m : ℝ) + 1 - x := by rw [hfr]; ring
      _ ≤ (k : ℝ) - x := by linarith
      _ ≤ |(k : ℝ) - x| := le_abs_self _
      _ = |x - (k : ℝ)| := abs_sub_comm _ _

private lemma exists_int_rho_eq (x : ℝ) : ∃ k : ℤ, rho x = |x - (k : ℝ)| := by
  unfold rho
  set m : ℤ := ⌊x⌋
  have hm_le : (m : ℝ) ≤ x := Int.floor_le x
  have hm_lt : x < (m : ℝ) + 1 := Int.lt_floor_add_one x
  have hfr : Int.fract x = x - (m : ℝ) := rfl
  rcases le_total (Int.fract x) (1 - Int.fract x) with hle | hle
  · refine ⟨m, ?_⟩
    rw [min_eq_left hle, hfr, abs_of_nonneg (by linarith)]
  · refine ⟨m + 1, ?_⟩
    rw [min_eq_right hle, hfr]
    push_cast
    rw [abs_of_nonpos (by linarith)]
    ring

private lemma rho_le_rho_add_abs (x y : ℝ) : rho x ≤ rho y + |x - y| := by
  obtain ⟨k, hk⟩ := exists_int_rho_eq y
  calc rho x
      ≤ |x - (k : ℝ)| := rho_le_abs_sub_int x k
    _ = |(x - y) + (y - (k : ℝ))| := by ring_nf
    _ ≤ |x - y| + |y - (k : ℝ)| := abs_add_le _ _
    _ = rho y + |x - y| := by rw [← hk]; ring

private lemma continuous_rho : Continuous rho := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  rw [abs_lt]
  have h1 := rho_le_rho_add_abs y x
  have h2 := rho_le_rho_add_abs x y
  rw [abs_sub_comm x y] at h2
  constructor <;> linarith

private lemma exists_zmod_close (p : ℕ) (hp : p.Prime) (U : ZMod p) (hU : U ≠ 0) (τ y : ℝ) :
    ∃ (l : ZMod p) (k : ℤ),
      |((U.val : ℝ) * (τ + (l.val : ℝ))) / (p : ℝ) - y - (k : ℝ)| ≤ 1 / (2 * (p : ℝ)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  set k0 : ℤ := ⌊(p : ℝ) * y - (U.val : ℝ) * τ + 1 / 2⌋
  let l : ZMod p := U⁻¹ * (k0 : ZMod p)
  have hUl : U * l = (k0 : ZMod p) := by
    dsimp only [l]
    rw [← mul_assoc, mul_inv_cancel₀ hU, one_mul]
  have hdiv : ((p : ℤ)) ∣ ((U.val : ℤ) * (l.val : ℤ) - k0) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hUl, sub_self]
  obtain ⟨q, hq⟩ := hdiv
  refine ⟨l, q, ?_⟩
  have hqR : (U.val : ℝ) * (l.val : ℝ) - (k0 : ℝ) = (p : ℝ) * (q : ℝ) := by
    exact_mod_cast hq
  have hdiff : ((U.val : ℝ) * (τ + (l.val : ℝ))) / (p : ℝ) - y - (q : ℝ) =
      ((k0 : ℝ) - ((p : ℝ) * y - (U.val : ℝ) * τ)) / (p : ℝ) := by
    field_simp [hp_pos.ne']
    linarith
  rw [hdiff, abs_div, abs_of_pos hp_pos]
  have hk_lo : (k0 : ℝ) ≤ (p : ℝ) * y - (U.val : ℝ) * τ + 1 / 2 := Int.floor_le _
  have hk_hi : (p : ℝ) * y - (U.val : ℝ) * τ + 1 / 2 < (k0 : ℝ) + 1 := Int.lt_floor_add_one _
  have habs : |(k0 : ℝ) - ((p : ℝ) * y - (U.val : ℝ) * τ)| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  calc |(k0 : ℝ) - ((p : ℝ) * y - (U.val : ℝ) * τ)| / (p : ℝ)
      ≤ (1 / 2) / (p : ℝ) := div_le_div_of_nonneg_right habs hp_pos.le
    _ = 1 / (2 * (p : ℝ)) := by ring

-- ==== 测度与小组时长界 ====

private lemma volume_real_Ioo_zero_one : MeasureTheory.volume.real (Set.Ioo (0 : ℝ) 1) = 1 := by
  simp [Measure.real, Real.volume_Ioo]

private lemma volume_real_bad_single (v : ℕ) (hv : 0 < v) :
    MeasureTheory.volume.real {t ∈ Set.Ioo (0 : ℝ) 1 | rho ((v : ℝ) * t) ≤ 1 / 20} ≤ 1 / 10 := by
  have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  let A : Finset ℕ → Set ℝ := fun s =>
    (⋃ k ∈ s, Set.Icc ((k : ℝ) / (v : ℝ)) ((k : ℝ) / (v : ℝ) + 1 / (20 * (v : ℝ)))) ∪
    (⋃ k ∈ s, Set.Icc (((k : ℝ) + 1) / (v : ℝ) - 1 / (20 * (v : ℝ))) (((k : ℝ) + 1) / (v : ℝ)))
  have hsub : {t ∈ Set.Ioo (0 : ℝ) 1 | rho ((v : ℝ) * t) ≤ 1 / 20} ⊆ A (Finset.range v) := by
    intro t ⟨⟨ht0, ht1⟩, hrho⟩
    set k : ℤ := ⌊(v : ℝ) * t⌋
    have hk0 : 0 ≤ k := Int.floor_nonneg.mpr (mul_nonneg hvpos.le ht0.le)
    have hkv : k < (v : ℤ) := by
      rw [Int.floor_lt]
      have : (v : ℝ) * t < (v : ℝ) * 1 := mul_lt_mul_of_pos_left ht1 hvpos
      simpa using this
    let kn : ℕ := k.toNat
    have hkn_eq : (kn : ℤ) = k := Int.toNat_of_nonneg hk0
    have hkn_mem : kn ∈ Finset.range v := by
      rw [Finset.mem_range]
      omega
    have hkn_R : (kn : ℝ) = (k : ℝ) := by exact_mod_cast hkn_eq
    have hle_t : (kn : ℝ) ≤ (v : ℝ) * t := by rw [hkn_R]; exact Int.floor_le _
    have ht_lt : (v : ℝ) * t < (kn : ℝ) + 1 := by rw [hkn_R]; exact Int.lt_floor_add_one _
    have hfr : Int.fract ((v : ℝ) * t) = (v : ℝ) * t - (kn : ℝ) := by
      rw [Int.fract, hkn_R]
    unfold rho at hrho
    rw [min_le_iff] at hrho
    rcases hrho with h1 | h2
    · left
      refine Set.mem_biUnion hkn_mem ?_
      rw [Set.mem_Icc]
      constructor
      · exact (div_le_iff₀ hvpos).mpr (by linarith)
      · rw [hfr] at h1
        have : (v : ℝ) * t ≤ (kn : ℝ) + 1 / 20 := by linarith
        have hcalc : ((kn : ℝ) + 1 / 20) / (v : ℝ) = (kn : ℝ) / (v : ℝ) + 1 / (20 * (v : ℝ)) := by
          field_simp [hvpos.ne']
        rw [← hcalc]
        exact (le_div_iff₀ hvpos).mpr (by linarith)
    · right
      refine Set.mem_biUnion hkn_mem ?_
      rw [Set.mem_Icc]
      constructor
      · rw [hfr] at h2
        have : (kn : ℝ) + 1 - 1 / 20 ≤ (v : ℝ) * t := by linarith
        have hcalc : ((kn : ℝ) + 1 - 1 / 20) / (v : ℝ) =
            ((kn : ℝ) + 1) / (v : ℝ) - 1 / (20 * (v : ℝ)) := by
          field_simp [hvpos.ne']
        rw [← hcalc]
        exact (div_le_iff₀ hvpos).mpr (by linarith)
      · exact (le_div_iff₀ hvpos).mpr (by linarith)
  have hfin : MeasureTheory.volume (A (Finset.range v)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (by simp : (ENNReal.ofReal (1 / 10 : ℝ)) ≠ ⊤) ?_
    have h1 : MeasureTheory.volume
        (⋃ k ∈ Finset.range v, Set.Icc ((k : ℝ) / (v : ℝ)) ((k : ℝ) / (v : ℝ) + 1 / (20 * (v : ℝ))))
        ≤ ∑ k ∈ Finset.range v,
          MeasureTheory.volume (Set.Icc ((k : ℝ) / (v : ℝ)) ((k : ℝ) / (v : ℝ) + 1 / (20 * (v : ℝ)))) :=
      measure_biUnion_finset_le _ _
    have h2 : MeasureTheory.volume
        (⋃ k ∈ Finset.range v, Set.Icc (((k : ℝ) + 1) / (v : ℝ) - 1 / (20 * (v : ℝ))) (((k : ℝ) + 1) / (v : ℝ)))
        ≤ ∑ k ∈ Finset.range v,
          MeasureTheory.volume (Set.Icc (((k : ℝ) + 1) / (v : ℝ) - 1 / (20 * (v : ℝ))) (((k : ℝ) + 1) / (v : ℝ))) :=
      measure_biUnion_finset_le _ _
    have hlen1 : ∀ k ∈ Finset.range v,
        MeasureTheory.volume (Set.Icc ((k : ℝ) / (v : ℝ)) ((k : ℝ) / (v : ℝ) + 1 / (20 * (v : ℝ)))) =
        ENNReal.ofReal (1 / (20 * (v : ℝ))) := by
      intro k _
      rw [Real.volume_Icc]
      ring_nf
    have hlen2 : ∀ k ∈ Finset.range v,
        MeasureTheory.volume (Set.Icc (((k : ℝ) + 1) / (v : ℝ) - 1 / (20 * (v : ℝ))) (((k : ℝ) + 1) / (v : ℝ))) =
        ENNReal.ofReal (1 / (20 * (v : ℝ))) := by
      intro k _
      rw [Real.volume_Icc]
      ring_nf
    have hsum1 : (∑ k ∈ Finset.range v,
        MeasureTheory.volume (Set.Icc ((k : ℝ) / (v : ℝ)) ((k : ℝ) / (v : ℝ) + 1 / (20 * (v : ℝ))))) =
        ENNReal.ofReal (1 / 20) := by
      rw [Finset.sum_congr rfl hlen1, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg v)]
      congr 1
      field_simp [hvpos.ne']
    have hsum2 : (∑ k ∈ Finset.range v,
        MeasureTheory.volume (Set.Icc (((k : ℝ) + 1) / (v : ℝ) - 1 / (20 * (v : ℝ))) (((k : ℝ) + 1) / (v : ℝ)))) =
        ENNReal.ofReal (1 / 20) := by
      rw [Finset.sum_congr rfl hlen2, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg v)]
      congr 1
      field_simp [hvpos.ne']
    calc MeasureTheory.volume (A (Finset.range v))
        ≤ MeasureTheory.volume (⋃ k ∈ Finset.range v, Set.Icc ((k : ℝ) / (v : ℝ)) ((k : ℝ) / (v : ℝ) + 1 / (20 * (v : ℝ)))) +
          MeasureTheory.volume (⋃ k ∈ Finset.range v, Set.Icc (((k : ℝ) + 1) / (v : ℝ) - 1 / (20 * (v : ℝ))) (((k : ℝ) + 1) / (v : ℝ))) :=
            measure_union_le _ _
      _ ≤ ENNReal.ofReal (1 / 20) + ENNReal.ofReal (1 / 20) := add_le_add (h1.trans_eq hsum1) (h2.trans_eq hsum2)
      _ = ENNReal.ofReal (1 / 10) := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hle_enn : MeasureTheory.volume {t ∈ Set.Ioo (0 : ℝ) 1 | rho ((v : ℝ) * t) ≤ 1 / 20} ≤
      ENNReal.ofReal (1 / 10) := by
    calc MeasureTheory.volume {t ∈ Set.Ioo (0 : ℝ) 1 | rho ((v : ℝ) * t) ≤ 1 / 20}
        ≤ MeasureTheory.volume (A (Finset.range v)) := measure_mono hsub
      _ ≤ ENNReal.ofReal (1 / 10) := by
          have h1 : MeasureTheory.volume
              (⋃ k ∈ Finset.range v, Set.Icc ((k : ℝ) / (v : ℝ)) ((k : ℝ) / (v : ℝ) + 1 / (20 * (v : ℝ))))
              ≤ ∑ k ∈ Finset.range v,
                MeasureTheory.volume (Set.Icc ((k : ℝ) / (v : ℝ)) ((k : ℝ) / (v : ℝ) + 1 / (20 * (v : ℝ)))) :=
            measure_biUnion_finset_le _ _
          have h2 : MeasureTheory.volume
              (⋃ k ∈ Finset.range v, Set.Icc (((k : ℝ) + 1) / (v : ℝ) - 1 / (20 * (v : ℝ))) (((k : ℝ) + 1) / (v : ℝ)))
              ≤ ∑ k ∈ Finset.range v,
                MeasureTheory.volume (Set.Icc (((k : ℝ) + 1) / (v : ℝ) - 1 / (20 * (v : ℝ))) (((k : ℝ) + 1) / (v : ℝ))) :=
            measure_biUnion_finset_le _ _
          have hlen1 : ∀ k ∈ Finset.range v,
              MeasureTheory.volume (Set.Icc ((k : ℝ) / (v : ℝ)) ((k : ℝ) / (v : ℝ) + 1 / (20 * (v : ℝ)))) =
              ENNReal.ofReal (1 / (20 * (v : ℝ))) := by
            intro k _; rw [Real.volume_Icc]; ring_nf
          have hlen2 : ∀ k ∈ Finset.range v,
              MeasureTheory.volume (Set.Icc (((k : ℝ) + 1) / (v : ℝ) - 1 / (20 * (v : ℝ))) (((k : ℝ) + 1) / (v : ℝ))) =
              ENNReal.ofReal (1 / (20 * (v : ℝ))) := by
            intro k _; rw [Real.volume_Icc]; ring_nf
          have hsum1 : (∑ k ∈ Finset.range v,
              MeasureTheory.volume (Set.Icc ((k : ℝ) / (v : ℝ)) ((k : ℝ) / (v : ℝ) + 1 / (20 * (v : ℝ))))) =
              ENNReal.ofReal (1 / 20) := by
            rw [Finset.sum_congr rfl hlen1, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg v)]
            congr 1; field_simp [hvpos.ne']
          have hsum2 : (∑ k ∈ Finset.range v,
              MeasureTheory.volume (Set.Icc (((k : ℝ) + 1) / (v : ℝ) - 1 / (20 * (v : ℝ))) (((k : ℝ) + 1) / (v : ℝ)))) =
              ENNReal.ofReal (1 / 20) := by
            rw [Finset.sum_congr rfl hlen2, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg v)]
            congr 1; field_simp [hvpos.ne']
          calc MeasureTheory.volume (A (Finset.range v))
              ≤ MeasureTheory.volume (⋃ k ∈ Finset.range v, Set.Icc ((k : ℝ) / (v : ℝ)) ((k : ℝ) / (v : ℝ) + 1 / (20 * (v : ℝ)))) +
                MeasureTheory.volume (⋃ k ∈ Finset.range v, Set.Icc (((k : ℝ) + 1) / (v : ℝ) - 1 / (20 * (v : ℝ))) (((k : ℝ) + 1) / (v : ℝ))) :=
                  measure_union_le _ _
            _ ≤ ENNReal.ofReal (1 / 20) + ENNReal.ofReal (1 / 20) := add_le_add (h1.trans_eq hsum1) (h2.trans_eq hsum2)
            _ = ENNReal.ofReal (1 / 10) := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hreal := ENNReal.toReal_mono (by simp : ENNReal.ofReal (1 / 10 : ℝ) ≠ ⊤) hle_enn
  rw [ENNReal.toReal_ofReal (by norm_num)] at hreal
  exact hreal

private lemma isOpen_goodSet (T : Finset ℕ) :
    IsOpen {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ v ∈ T, 1 / 20 < rho ((v : ℝ) * t)} := by
  have heq : {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ v ∈ T, 1 / 20 < rho ((v : ℝ) * t)} =
      Set.Ioo (0 : ℝ) 1 ∩ ⋂ v ∈ T, {t : ℝ | 1 / 20 < rho ((v : ℝ) * t)} := by
    ext t; simp
  rw [heq]
  refine isOpen_Ioo.inter (isOpen_biInter_finset (fun v _ => ?_))
  exact isOpen_lt continuous_const (continuous_rho.comp (continuous_const.mul continuous_id))

private lemma goodSet_vol_eq_one_sub (T : Finset ℕ) :
    MeasureTheory.volume.real {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ v ∈ T, 1 / 20 < rho ((v : ℝ) * t)} =
      1 - MeasureTheory.volume.real {t : ℝ | ∃ v ∈ T, t ∈ Set.Ioo (0 : ℝ) 1 ∧ rho ((v : ℝ) * t) ≤ 1 / 20} := by
  let G : Set ℝ := {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ v ∈ T, 1 / 20 < rho ((v : ℝ) * t)}
  let B : Set ℝ := {t : ℝ | ∃ v ∈ T, t ∈ Set.Ioo (0 : ℝ) 1 ∧ rho ((v : ℝ) * t) ≤ 1 / 20}
  have hdisj : Disjoint G B := by
    rw [Set.disjoint_left]
    intro t htG ⟨v, hv, _, hvle⟩
    linarith [htG.2 v hv]
  have hunion : G ∪ B = Set.Ioo (0 : ℝ) 1 := by
    ext t
    constructor
    · rintro (ht | ⟨_, _, ht, _⟩)
      · exact ht.1
      · exact ht
    · intro ht
      by_cases h : ∀ v ∈ T, 1 / 20 < rho ((v : ℝ) * t)
      · exact Or.inl ⟨ht, h⟩
      · push Not at h
        rcases h with ⟨v, hv, hle⟩
        exact Or.inr ⟨v, hv, ht, hle⟩
  have hmeasB : MeasurableSet B := by
    have hBeq : B = ⋃ v ∈ T, {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ rho ((v : ℝ) * t) ≤ 1 / 20} := by
      ext t; simp only [B, Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    rw [hBeq]
    refine Finset.measurableSet_biUnion T (fun v _ => ?_)
    exact measurableSet_Ioo.inter
      (isClosed_le (continuous_rho.comp (continuous_const.mul continuous_id)) continuous_const).measurableSet
  have hfinG : MeasureTheory.volume G ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono (fun _ ht => ht.1))
  have hfinB : MeasureTheory.volume B ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono (fun _ ⟨_, _, ht, _⟩ => ht))
  have hadd := measureReal_union hdisj hmeasB (μ := MeasureTheory.volume)
  rw [hunion, volume_real_Ioo_zero_one] at hadd
  linarith

private lemma goodSet_vol_lower (hsaving : ∀ T : Finset ℕ, (∀ v ∈ T, 0 < v) → 3 ≤ T.card → T.card ≤ 11 →
    (3 : ℝ) / 190 + ((T.card : ℝ) - 3) * (7 / 500) ≤
      (T.card : ℝ) / 10 - MeasureTheory.volume.real {t : ℝ | ∃ v ∈ T, t ∈ Set.Ioo (0 : ℝ) 1 ∧ rho ((v : ℝ) * t) ≤ 1 / 20})
    (T : Finset ℕ) (hpos : ∀ v ∈ T, 0 < v) (h1 : 1 ≤ T.card) (h11 : T.card ≤ 11) :
    (if T.card = 8 then (543 : ℝ) / 1900 else if T.card ≤ 10 then (1081 : ℝ) / 9500 else (264 : ℝ) / 9500) ≤
      MeasureTheory.volume.real {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ v ∈ T, 1 / 20 < rho ((v : ℝ) * t)} := by
  rw [goodSet_vol_eq_one_sub]
  by_cases h3 : 3 ≤ T.card
  · have hs := hsaving T hpos h3 h11
    split_ifs with h8 h10
    · have hc : (T.card : ℝ) = 8 := by exact_mod_cast h8
      rw [hc] at hs
      linarith
    · have hc : (T.card : ℝ) ≤ 10 := by exact_mod_cast h10
      linarith
    · have hc : (T.card : ℝ) ≤ 11 := by exact_mod_cast h11
      linarith
  · have hle2 : T.card ≤ 2 := by omega
    have hBeq : {t : ℝ | ∃ v ∈ T, t ∈ Set.Ioo (0 : ℝ) 1 ∧ rho ((v : ℝ) * t) ≤ 1 / 20} =
        ⋃ v ∈ T, {t ∈ Set.Ioo (0 : ℝ) 1 | rho ((v : ℝ) * t) ≤ 1 / 20} := by
      ext t; simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    have hvolB : MeasureTheory.volume.real {t : ℝ | ∃ v ∈ T, t ∈ Set.Ioo (0 : ℝ) 1 ∧ rho ((v : ℝ) * t) ≤ 1 / 20} ≤
        (T.card : ℝ) / 10 := by
      rw [hBeq]
      have hfin : ∀ v ∈ T, MeasureTheory.volume {t ∈ Set.Ioo (0 : ℝ) 1 | rho ((v : ℝ) * t) ≤ 1 / 20} ≠ ⊤ :=
        fun v _ => ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono (fun _ ht => ht.1))
      have hsub := measureReal_biUnion_finset_le (μ := MeasureTheory.volume) T
        (fun v => {t ∈ Set.Ioo (0 : ℝ) 1 | rho ((v : ℝ) * t) ≤ 1 / 20})
      calc MeasureTheory.volume.real (⋃ v ∈ T, {t ∈ Set.Ioo (0 : ℝ) 1 | rho ((v : ℝ) * t) ≤ 1 / 20})
          ≤ ∑ v ∈ T, MeasureTheory.volume.real {t ∈ Set.Ioo (0 : ℝ) 1 | rho ((v : ℝ) * t) ≤ 1 / 20} := hsub
        _ ≤ ∑ _v ∈ T, (1 / 10 : ℝ) := Finset.sum_le_sum (fun v hv => volume_real_bad_single v (hpos v hv))
        _ = (T.card : ℝ) / 10 := by simp [div_eq_mul_inv]
    have hc : (T.card : ℝ) ≤ 2 := by exact_mod_cast hle2
    split_ifs with h8 h10
    · omega
    · linarith
    · omega

-- ==== 仿射切片测度下界 ====

private lemma volume_real_affine_slice (p : ℕ) (hp : 0 < p) (l : ℕ) (S : Set ℝ) :
    MeasureTheory.volume.real ((fun τ : ℝ => (τ + (l : ℝ)) / (p : ℝ)) '' S) =
      MeasureTheory.volume.real S / (p : ℝ) := by
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have himg : ((fun τ : ℝ => (τ + (l : ℝ)) / (p : ℝ)) '' S) =
      ((1 / (p : ℝ)) • ((fun τ : ℝ => τ + (l : ℝ)) '' S)) := by
    ext y
    simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨τ + (l : ℝ), ⟨τ, hτ, rfl⟩, by ring⟩
    · rintro ⟨x, ⟨τ, hτ, rfl⟩, rfl⟩
      exact ⟨τ, hτ, by ring⟩
  rw [himg, Measure.real, Measure.addHaar_smul, Module.finrank_self, pow_one, image_add_right,
    MeasureTheory.measure_preimage_add_right, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (div_pos one_pos hppos)]
  simp only [Measure.real]
  ring

private lemma volume_real_lower_of_shift_cover (p : ℕ) (hp : 0 < p)
    (G E : Set ℝ) (hG_sub : G ⊆ Set.Ioo (0 : ℝ) 1) (hG_meas : MeasurableSet G)
    (hE_sub : E ⊆ Set.Ioo (0 : ℝ) 1)
    (hcov : ∀ τ ∈ E, ∃ l : Fin p, (τ + (l.val : ℝ)) / (p : ℝ) ∈ G) :
    MeasureTheory.volume.real E / (p : ℝ) ≤ MeasureTheory.volume.real G := by
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  let El : Fin p → Set ℝ := fun l =>
    {τ ∈ Set.Ioo (0 : ℝ) 1 | (τ + (l.val : ℝ)) / (p : ℝ) ∈ G}
  let Gl : Fin p → Set ℝ := fun l =>
    (fun τ : ℝ => (τ + (l.val : ℝ)) / (p : ℝ)) '' El l
  have hE_union : E ⊆ ⋃ l : Fin p, El l := by
    intro τ hτ
    obtain ⟨l, hl⟩ := hcov τ hτ
    exact Set.mem_iUnion.mpr ⟨l, hE_sub hτ, hl⟩
  have hGl_sub : ∀ l : Fin p, Gl l ⊆ G := by
    rintro l _ ⟨τ, ⟨_, hG⟩, rfl⟩
    exact hG
  have hGl_meas : ∀ l : Fin p, MeasurableSet (Gl l) := by
    intro l
    have heq : Gl l = G ∩ Set.Ioo ((l.val : ℝ) / (p : ℝ)) (((l.val : ℝ) + 1) / (p : ℝ)) := by
      ext t
      constructor
      · rintro ⟨τ, ⟨⟨h0, h1⟩, hG⟩, rfl⟩
        refine ⟨hG, ?_, ?_⟩
        · exact div_lt_div_of_pos_right (by linarith) hppos
        · exact div_lt_div_of_pos_right (by linarith) hppos
      · rintro ⟨hG, hlt1, hlt2⟩
        refine ⟨(p : ℝ) * t - (l.val : ℝ), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · have : (l.val : ℝ) < (p : ℝ) * t := by
            have := (div_lt_iff₀ hppos).mp hlt1; linarith
          linarith
        · have : (p : ℝ) * t < (l.val : ℝ) + 1 := by
            have := (lt_div_iff₀ hppos).mp hlt2; linarith
          linarith
        · have heq' : ((p : ℝ) * t - (l.val : ℝ) + (l.val : ℝ)) / (p : ℝ) = t := by
            field_simp [hppos.ne']; ring
          rw [heq']; exact hG
        · field_simp [hppos.ne']; ring
    rw [heq]
    exact hG_meas.inter measurableSet_Ioo
  have hGl_disj : Pairwise (Function.onFun Disjoint Gl) := by
    intro l1 l2 hne
    rw [Function.onFun, Set.disjoint_left]
    rintro t ⟨τ1, ⟨⟨h10, h11⟩, _⟩, rfl⟩ ⟨τ2, ⟨⟨h20, h21⟩, _⟩, heq⟩
    have hmul : τ1 + (l1.val : ℝ) = τ2 + (l2.val : ℝ) := by
      have := congrArg (fun x => x * (p : ℝ)) heq
      field_simp [hppos.ne'] at this
      linarith
    have hlt : |(l1.val : ℝ) - (l2.val : ℝ)| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have hint : l1.val = l2.val := by
      by_contra h
      have h1 : (1 : ℝ) ≤ |(l1.val : ℝ) - (l2.val : ℝ)| := by
        have : (1 : ℤ) ≤ |(l1.val : ℤ) - (l2.val : ℤ)| := Int.one_le_abs (by omega)
        exact_mod_cast this
      linarith
    exact hne (Fin.ext hint)
  have hG_fin : MeasureTheory.volume G ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono hG_sub)
  have hU_fin : MeasureTheory.volume (⋃ l : Fin p, El l) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ioo])
      (measure_mono (Set.iUnion_subset (fun _ _ ht => ht.1)))
  have hstep1 : MeasureTheory.volume.real E ≤ ∑ l : Fin p, MeasureTheory.volume.real (El l) := by
    calc MeasureTheory.volume.real E
        ≤ MeasureTheory.volume.real (⋃ l : Fin p, El l) := measureReal_mono hE_union hU_fin
      _ ≤ ∑ l : Fin p, MeasureTheory.volume.real (El l) := by
          have := measureReal_biUnion_finset_le (μ := MeasureTheory.volume) (Finset.univ : Finset (Fin p)) El
          simpa using this
  have hstep2 : (∑ l : Fin p, MeasureTheory.volume.real (Gl l)) ≤ MeasureTheory.volume.real G := by
    have hunion_sub : (⋃ l : Fin p, Gl l) ⊆ G := Set.iUnion_subset hGl_sub
    have hsum_eq : MeasureTheory.volume.real (⋃ l : Fin p, Gl l) =
        ∑ l : Fin p, MeasureTheory.volume.real (Gl l) := by
      have hfinGl : ∀ l : Fin p, MeasureTheory.volume (Gl l) ≠ ⊤ :=
        fun l => ne_top_of_le_ne_top hG_fin (measure_mono (hGl_sub l))
      have := measureReal_biUnion_finset (μ := MeasureTheory.volume) (s := Finset.univ)
        (f := Gl) (fun a _ b _ hab => hGl_disj hab) (fun l _ => hGl_meas l) (fun l _ => hfinGl l)
      simpa using this
    rw [← hsum_eq]
    exact measureReal_mono hunion_sub hG_fin
  have hstep3 : (∑ l : Fin p, MeasureTheory.volume.real (Gl l)) =
      (∑ l : Fin p, MeasureTheory.volume.real (El l)) / (p : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun l _ => volume_real_affine_slice p hp l.val (El l))
  calc MeasureTheory.volume.real E / (p : ℝ)
      ≤ (∑ l : Fin p, MeasureTheory.volume.real (El l)) / (p : ℝ) :=
        div_le_div_of_nonneg_right hstep1 hppos.le
    _ = ∑ l : Fin p, MeasureTheory.volume.real (Gl l) := hstep3.symm
    _ ≤ MeasureTheory.volume.real G := hstep2

-- ==== 有限断点开集的最长开区间引理 ====

private lemma exists_long_open_interval (U : Set ℝ) (hU_open : IsOpen U) (hU_sub : U ⊆ Set.Ioo (0 : ℝ) 1)
    (starts : Set ℝ)
    (hstarts_def : starts = {x | x ∈ Set.Ioo (0 : ℝ) 1 ∧ x ∉ U ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ Set.Ioo x (x + ε), y ∈ U})
    (hstarts_fin : starts.Finite) (hvol_pos : 0 < MeasureTheory.volume.real U) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ Set.Ioo a b ⊆ U ∧
      MeasureTheory.volume.real U ≤ ((starts.ncard + 1 : ℕ) : ℝ) * (b - a) := by
  let F : Finset ℝ := insert 0 (insert 1 hstarts_fin.toFinset)
  let xs : List ℝ := F.sort (· ≤ ·)
  have hxs_sorted : xs.Pairwise (· < ·) := by
    have hnd : xs.Nodup := F.sort_nodup (· ≤ ·)
    have hle : xs.Pairwise (· ≤ ·) := Finset.pairwise_sort F (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr (fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
        (List.pairwise_iff_getElem.mp hnd i j hi hj hij))
  have hF_mem_0 : (0 : ℝ) ∈ F := Finset.mem_insert_self 0 _
  have hF_mem_1 : (1 : ℝ) ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
  have hF_sub : ∀ x ∈ F, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    simp only [F, Finset.mem_insert, Set.Finite.mem_toFinset] at hx
    rcases hx with rfl | rfl | hs
    · norm_num
    · norm_num
    · rw [hstarts_def] at hs
      exact ⟨hs.1.1.le, hs.1.2.le⟩
  have hxs_len_ge : 2 ≤ xs.length := by
    have hcard : 2 ≤ F.card := by
      have h01 : ({0, 1} : Finset ℝ) ⊆ F := by
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      calc 2 = ({0, 1} : Finset ℝ).card := by norm_num
        _ ≤ F.card := Finset.card_le_card h01
    simpa [xs, Finset.length_sort] using hcard
  have hF_card_le : F.card ≤ starts.ncard + 2 := by
    have hnc : hstarts_fin.toFinset.card = starts.ncard := by
      rw [Set.ncard_eq_toFinset_card starts hstarts_fin]
    calc F.card ≤ (insert 1 hstarts_fin.toFinset).card + 1 := Finset.card_insert_le _ _
      _ ≤ hstarts_fin.toFinset.card + 1 + 1 := by linarith [Finset.card_insert_le (1 : ℝ) hstarts_fin.toFinset]
      _ = starts.ncard + 2 := by omega
  let m : ℕ := xs.length - 1
  have hm_pos : 0 < m := by omega
  have hm_le : m ≤ starts.ncard + 1 := by
    have : xs.length = F.card := Finset.length_sort _
    omega
  have hxs_get_lt : ∀ i j : ℕ, (hi : i < xs.length) → (hj : j < xs.length) → i < j →
      xs[i] < xs[j] := fun i j hi hj hij => List.pairwise_iff_getElem.mp hxs_sorted i j hi hj hij
  have hxs_head : xs[0]'(by omega) = 0 := by
    have hmem0 : (0 : ℝ) ∈ xs := (Finset.mem_sort (· ≤ ·)).mpr hF_mem_0
    have hge0 : 0 ≤ xs[0]'(by omega) := (hF_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).1
    have hle0 : xs[0]'(by omega) ≤ 0 := by
      obtain ⟨i, hi, hi0⟩ := List.mem_iff_getElem.mp hmem0
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hpos
      · exact hi0.le
      · exact (hxs_get_lt 0 i (by omega) hi hpos).le.trans hi0.le
    linarith
  have hxs_last : xs[m]'(by omega) = 1 := by
    have hmem1 : (1 : ℝ) ∈ xs := (Finset.mem_sort (· ≤ ·)).mpr hF_mem_1
    have hle1 : xs[m]'(by omega) ≤ 1 := (hF_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).2
    have hge1 : 1 ≤ xs[m]'(by omega) := by
      obtain ⟨i, hi, hi1⟩ := List.mem_iff_getElem.mp hmem1
      rcases eq_or_lt_of_le (show i ≤ m by omega) with rfl | hlt
      · exact hi1.ge
      · exact hi1.ge.trans (hxs_get_lt i m hi (by omega) hlt).le
    linarith
  have hno_start : ∀ (j : Fin m) (z : ℝ), xs[j.val]'(by omega) < z → z < xs[j.val + 1]'(by omega) → z ∉ starts := by
    intro j z hz1 hz2 hzs
    have hzF : z ∈ xs := (Finset.mem_sort (· ≤ ·)).mpr
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hstarts_fin.mem_toFinset.mpr hzs)))
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hzF
    rcases lt_trichotomy k j.val with hlt | rfl | hgt
    · linarith [hxs_get_lt k j.val hk (by omega) hlt]
    · linarith
    · have hk1 : j.val + 1 ≤ k := by omega
      rcases eq_or_lt_of_le hk1 with rfl | hgt2
      · linarith
      · linarith [hxs_get_lt (j.val + 1) k (by omega) hk hgt2]
  -- 对每个子区间 (xs[j], xs[j+1])，U 在其中的交要么空要么是开区间 (xs[j], b_j)
  have hseg : ∀ j : Fin m,
      (U ∩ Set.Ioo (xs[j.val]'(by omega)) (xs[j.val + 1]'(by omega)) = ∅) ∨
      (∃ b : ℝ, xs[j.val]'(by omega) < b ∧ b ≤ xs[j.val + 1]'(by omega) ∧
        Set.Ioo (xs[j.val]'(by omega)) b ⊆ U ∧
        U ∩ Set.Ioo (xs[j.val]'(by omega)) (xs[j.val + 1]'(by omega)) ⊆ Set.Icc (xs[j.val]'(by omega)) b) := by
    intro j
    set lj : ℝ := xs[j.val]'(by omega)
    set rj : ℝ := xs[j.val + 1]'(by omega)
    by_cases hemp : (U ∩ Set.Ioo lj rj).Nonempty
    · right
      have hbdd : BddAbove (U ∩ Set.Ioo lj rj) := ⟨rj, fun _ hx => hx.2.2.le⟩
      set b : ℝ := sSup (U ∩ Set.Ioo lj rj)
      obtain ⟨y0, hy0U, hy0l, hy0r⟩ := hemp
      have hlb : lj < b := lt_of_lt_of_le hy0l (le_csSup hbdd ⟨hy0U, hy0l, hy0r⟩)
      have hbr : b ≤ rj := csSup_le ⟨y0, hy0U, hy0l, hy0r⟩ (fun _ hx => hx.2.2.le)
      have hleft_fill : ∀ y ∈ U ∩ Set.Ioo lj rj, Set.Ioc lj y ⊆ U := by
        intro y ⟨hyU, hyl, hyr⟩
        let S : Set ℝ := {z ∈ Set.Icc lj y | Set.Ioc z y ⊆ U}
        have hSne : S.Nonempty := ⟨y, ⟨hyl.le, le_rfl⟩, by intro z hz; linarith [hz.1, hz.2]⟩
        have hSbdd : BddBelow S := ⟨lj, fun _ hz => hz.1.1⟩
        set a : ℝ := sInf S
        have hal : lj ≤ a := le_csInf hSne (fun _ hz => hz.1.1)
        have hay : a ≤ y := csInf_le hSbdd ⟨⟨hyl.le, le_rfl⟩, by intro z hz; linarith [hz.1, hz.2]⟩
        have hIoc_a : Set.Ioc a y ⊆ U := by
          intro w ⟨haw, hwy⟩
          obtain ⟨z, hzS, hzw⟩ := exists_lt_of_csInf_lt hSne haw
          exact hzS.2 ⟨hzw, hwy⟩
        have ha_eq : a = lj := by
          by_contra hne
          have hal_lt : lj < a := lt_of_le_of_ne hal (Ne.symm hne)
          have ha_lt_r : a < rj := lt_of_le_of_lt hay hyr
          have ha_notU : a ∉ U := by
            intro haU
            rw [Metric.isOpen_iff] at hU_open
            obtain ⟨δ, hδ, hball⟩ := hU_open a haU
            let a' := max lj (a - δ / 2)
            have ha'S : a' ∈ S := by
              refine ⟨⟨le_max_left _ _, max_le hyl.le (by linarith)⟩, ?_⟩
              intro w ⟨haw, hwy⟩
              by_cases hwa : a < w
              · exact hIoc_a ⟨hwa, hwy⟩
              · apply hball
                rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                have : a - δ / 2 < w := lt_of_le_of_lt (le_max_right _ _) haw
                constructor <;> linarith
            have ha'lt : a' < a := max_lt hal_lt (by linarith)
            linarith [csInf_le hSbdd ha'S]
          have hay_lt : a < y := lt_of_le_of_ne hay (fun h => ha_notU (h ▸ hyU))
          have ha_in_starts : a ∈ starts := by
            rw [hstarts_def]
            refine ⟨⟨?_, ?_⟩, ha_notU, y - a, by linarith, fun w ⟨hw1, hw2⟩ => hIoc_a ⟨hw1, by linarith⟩⟩
            · have : 0 ≤ lj := (hF_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).1
              linarith
            · have : rj ≤ 1 := (hF_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).2
              linarith
          exact hno_start j a hal_lt ha_lt_r ha_in_starts
        rw [← ha_eq]
        exact hIoc_a
      refine ⟨b, hlb, hbr, ?_, ?_⟩
      · intro z ⟨hzl, hzb⟩
        obtain ⟨y, hy, hzy⟩ := exists_lt_of_lt_csSup (s := U ∩ Set.Ioo lj rj) ⟨y0, hy0U, hy0l, hy0r⟩ hzb
        exact hleft_fill y hy ⟨hzl, hzy.le⟩
      · intro z hz
        exact ⟨hz.2.1.le, le_csSup hbdd hz⟩
    · left
      exact Set.not_nonempty_iff_eq_empty.mp hemp
  -- U 覆盖于 ⋃ j, (U ∩ Ioo xs[j] xs[j+1]) 与有限点集 F 之间
  have hU_cov : U ⊆ (⋃ j : Fin m, U ∩ Set.Ioo (xs[j.val]'(by omega)) (xs[j.val + 1]'(by omega))) ∪ (F : Set ℝ) := by
    intro x hxU
    by_cases hxF : x ∈ F
    · exact Or.inr hxF
    · left
      have hx01 := hU_sub hxU
      have hex : ∃ j : Fin m, xs[j.val]'(by omega) < x ∧ x < xs[j.val + 1]'(by omega) := by
        let J := (Finset.univ : Finset (Fin xs.length)).filter (fun i => xs[i.val]'(i.isLt) < x)
        have h0J : ⟨0, by omega⟩ ∈ J := by
          simp [J, hxs_head, hx01.1]
        let i0 := J.max' ⟨⟨0, by omega⟩, h0J⟩
        have hi0_lt : xs[i0.val]'(i0.isLt) < x := (Finset.mem_filter.mp (Finset.max'_mem J _)).2
        have hi0_lt_m : i0.val < m := by
          by_contra hge
          have heq : i0.val = m := by omega
          have : xs[i0.val]'(i0.isLt) = 1 := by simp [heq, hxs_last]
          linarith [hx01.2]
        refine ⟨⟨i0.val, hi0_lt_m⟩, hi0_lt, ?_⟩
        have hnotlt : ¬ xs[i0.val + 1]'(by omega) < x := by
          intro hlt
          have hmem : (⟨i0.val + 1, by omega⟩ : Fin xs.length) ∈ J := by
            simp [J, hlt]
          have hle := Finset.le_max' J ⟨i0.val + 1, by omega⟩ hmem
          have : i0.val + 1 ≤ i0.val := hle
          omega
        have hne : xs[i0.val + 1]'(by omega) ≠ x := fun h => hxF ((Finset.mem_sort (· ≤ ·)).mp (h ▸ List.getElem_mem _))
        exact lt_of_le_of_ne (not_lt.mp hnotlt) hne.symm
      obtain ⟨j, hj1, hj2⟩ := hex
      exact Set.mem_iUnion.mpr ⟨j, hxU, hj1, hj2⟩
  -- 由鸽巢原理，必存在 j 使 volume.real (U ∩ Ioo xs[j] xs[j+1]) ≥ volume.real U / m
  have hsum_ge : MeasureTheory.volume.real U ≤
      ∑ j : Fin m, MeasureTheory.volume.real (U ∩ Set.Ioo (xs[j.val]'(by omega)) (xs[j.val + 1]'(by omega))) := by
    have hF_vol : MeasureTheory.volume.real (F : Set ℝ) = 0 := by
      simp [Measure.real, Set.Finite.measure_zero F.finite_toSet]
    have hfin_rhs : MeasureTheory.volume
        ((⋃ j : Fin m, U ∩ Set.Ioo (xs[j.val]'(by omega)) (xs[j.val + 1]'(by omega))) ∪ (F : Set ℝ)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (by simp [Real.volume_Ioo] : MeasureTheory.volume (Set.Ioo (0 : ℝ) 1) + 0 ≠ ⊤) ?_
      calc MeasureTheory.volume ((⋃ j : Fin m, U ∩ Set.Ioo (xs[j.val]'(by omega)) (xs[j.val + 1]'(by omega))) ∪ (F : Set ℝ))
          ≤ MeasureTheory.volume (⋃ j : Fin m, U ∩ Set.Ioo (xs[j.val]'(by omega)) (xs[j.val + 1]'(by omega))) +
            MeasureTheory.volume (F : Set ℝ) := measure_union_le _ _
        _ ≤ MeasureTheory.volume (Set.Ioo (0 : ℝ) 1) + 0 := by
            refine add_le_add (measure_mono (Set.iUnion_subset (fun _ _ hx => hU_sub hx.1))) ?_
            simp [Set.Finite.measure_zero F.finite_toSet]
    calc MeasureTheory.volume.real U
        ≤ MeasureTheory.volume.real
            ((⋃ j : Fin m, U ∩ Set.Ioo (xs[j.val]'(by omega)) (xs[j.val + 1]'(by omega))) ∪ (F : Set ℝ)) :=
          measureReal_mono hU_cov hfin_rhs
      _ ≤ MeasureTheory.volume.real (⋃ j : Fin m, U ∩ Set.Ioo (xs[j.val]'(by omega)) (xs[j.val + 1]'(by omega))) +
          MeasureTheory.volume.real (F : Set ℝ) := measureReal_union_le _ _
      _ = MeasureTheory.volume.real (⋃ j : Fin m, U ∩ Set.Ioo (xs[j.val]'(by omega)) (xs[j.val + 1]'(by omega))) := by
          rw [hF_vol, add_zero]
      _ ≤ ∑ j : Fin m, MeasureTheory.volume.real (U ∩ Set.Ioo (xs[j.val]'(by omega)) (xs[j.val + 1]'(by omega))) := by
          have := measureReal_biUnion_finset_le (μ := MeasureTheory.volume) (Finset.univ : Finset (Fin m))
            (fun j => U ∩ Set.Ioo (xs[j.val]'(by omega)) (xs[j.val + 1]'(by omega)))
          simpa using this
  have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  obtain ⟨j0, _, hj0_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
    (fun j => MeasureTheory.volume.real (U ∩ Set.Ioo (xs[j.val]'(by omega)) (xs[j.val + 1]'(by omega)))) hne_fin
  have hmax_ge : MeasureTheory.volume.real U ≤
      (m : ℝ) * MeasureTheory.volume.real (U ∩ Set.Ioo (xs[j0.val]'(by omega)) (xs[j0.val + 1]'(by omega))) := by
    calc MeasureTheory.volume.real U
        ≤ ∑ j : Fin m, MeasureTheory.volume.real (U ∩ Set.Ioo (xs[j.val]'(by omega)) (xs[j.val + 1]'(by omega))) := hsum_ge
      _ ≤ ∑ _j : Fin m, MeasureTheory.volume.real (U ∩ Set.Ioo (xs[j0.val]'(by omega)) (xs[j0.val + 1]'(by omega))) :=
          Finset.sum_le_sum (fun j hj => hj0_max j hj)
      _ = (m : ℝ) * MeasureTheory.volume.real (U ∩ Set.Ioo (xs[j0.val]'(by omega)) (xs[j0.val + 1]'(by omega))) := by
          simp
  rcases hseg j0 with hemp | ⟨b, hlb, hbr, hIoo_sub, hsub_Icc⟩
  · rw [hemp] at hmax_ge
    simp at hmax_ge
    linarith
  · have hvol_le_len : MeasureTheory.volume.real (U ∩ Set.Ioo (xs[j0.val]'(by omega)) (xs[j0.val + 1]'(by omega))) ≤
        b - xs[j0.val]'(by omega) := by
      calc MeasureTheory.volume.real (U ∩ Set.Ioo (xs[j0.val]'(by omega)) (xs[j0.val + 1]'(by omega)))
          ≤ MeasureTheory.volume.real (Set.Icc (xs[j0.val]'(by omega)) b) :=
            measureReal_mono hsub_Icc (by simp [Real.volume_Icc])
        _ = b - xs[j0.val]'(by omega) := by
            rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    have hm_leR : (m : ℝ) ≤ ((starts.ncard + 1 : ℕ) : ℝ) := by exact_mod_cast hm_le
    refine ⟨xs[j0.val]'(by omega), b,
      (hF_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).1,
      hlb,
      hbr.trans (hF_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).2,
      hIoo_sub, ?_⟩
    calc MeasureTheory.volume.real U
        ≤ (m : ℝ) * MeasureTheory.volume.real (U ∩ Set.Ioo (xs[j0.val]'(by omega)) (xs[j0.val + 1]'(by omega))) := hmax_ge
      _ ≤ (m : ℝ) * (b - xs[j0.val]'(by omega)) := mul_le_mul_of_nonneg_left hvol_le_len (Nat.cast_nonneg m)
      _ ≤ ((starts.ncard + 1 : ℕ) : ℝ) * (b - xs[j0.val]'(by omega)) :=
          mul_le_mul_of_nonneg_right hm_leR (by linarith)

-- ==== 同斜率下的交集测度引理 ====

private lemma same_slope_measure_lower (p g : ℕ) (hp : p.Prime) (hg : 0 < g) (hcop : Nat.Coprime p g)
    (G8 G : Set ℝ) (hG8_sub : G8 ⊆ Set.Ioo (0 : ℝ) 1) (hG8_meas : MeasurableSet G8)
    (hG_sub : G ⊆ Set.Ioo (0 : ℝ) 1) (hG_meas : MeasurableSet G)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hgood : ∀ (t : ℝ) (k : ℕ), t ∈ Set.Ioo (0 : ℝ) 1 →
      ((a + (k : ℝ)) / (g : ℝ) < t ∧ t < (b + (k : ℝ)) / (g : ℝ)) →
      Int.fract ((p : ℝ) * t) ∈ G8 → t ∈ G) :
    (MeasureTheory.volume.real G8 + min 1 ((p : ℝ) * (b - a)) - 1) / (p : ℝ) ≤
      MeasureTheory.volume.real G := by
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  let s : ℝ := min (b - a) (1 / (p : ℝ))
  have hs_pos : 0 < s := lt_min (by linarith) (div_pos one_pos hppos)
  have hs_le_ba : s ≤ b - a := min_le_left _ _
  have hs_le_invp : s ≤ 1 / (p : ℝ) := min_le_right _ _
  have hps_eq : (p : ℝ) * s = min 1 ((p : ℝ) * (b - a)) := by
    dsimp only [s]
    rw [mul_min_of_nonneg _ _ hppos.le]
    have h1 : (p : ℝ) * (1 / (p : ℝ)) = 1 := by field_simp [hppos.ne']
    rw [h1, min_comm]
  let Ik : Fin g → Set ℝ := fun k =>
    Set.Ioo ((a + (k.val : ℝ)) / (g : ℝ)) ((a + s + (k.val : ℝ)) / (g : ℝ))
  let H : Set ℝ := ⋃ k : Fin g, Ik k
  have hIk_sub : ∀ k : Fin g, Ik k ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro k t ⟨ht1, ht2⟩
    have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
    have hk1 : (k.val : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast k.isLt
    constructor
    · exact lt_of_le_of_lt (div_nonneg (by linarith) hgpos.le) ht1
    · exact lt_of_lt_of_le ht2 ((div_le_one hgpos).mpr (by linarith))
  have hIk_disj : Pairwise (Function.onFun Disjoint Ik) := by
    intro k1 k2 hne
    rw [Function.onFun, Set.disjoint_left]
    intro t ⟨h1l, h1r⟩ ⟨h2l, h2r⟩
    have hlt1 : a + (k1.val : ℝ) < (g : ℝ) * t := by
      have := (div_lt_iff₀ hgpos).mp h1l; linarith
    have hlt2 : (g : ℝ) * t < a + s + (k1.val : ℝ) := by
      have := (lt_div_iff₀ hgpos).mp h1r; linarith
    have hlt3 : a + (k2.val : ℝ) < (g : ℝ) * t := by
      have := (div_lt_iff₀ hgpos).mp h2l; linarith
    have hlt4 : (g : ℝ) * t < a + s + (k2.val : ℝ) := by
      have := (lt_div_iff₀ hgpos).mp h2r; linarith
    have hs1 : s ≤ 1 := hs_le_ba.trans (by linarith)
    have hdiff : |(k1.val : ℝ) - (k2.val : ℝ)| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have heq : k1.val = k2.val := by
      by_contra h
      have : (1 : ℤ) ≤ |(k1.val : ℤ) - (k2.val : ℤ)| := Int.one_le_abs (by omega)
      have : (1 : ℝ) ≤ |(k1.val : ℝ) - (k2.val : ℝ)| := by exact_mod_cast this
      linarith
    exact hne (Fin.ext heq)
  have hH_vol : MeasureTheory.volume.real H = s := by
    have hfinIk : ∀ k : Fin g, MeasureTheory.volume (Ik k) ≠ ⊤ :=
      fun k => ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono (hIk_sub k))
    have heq := measureReal_biUnion_finset (μ := MeasureTheory.volume) (s := Finset.univ)
      (f := Ik) (fun k1 _ k2 _ hne => hIk_disj hne) (fun _ _ => measurableSet_Ioo) (fun k _ => hfinIk k)
    have hH' : H = ⋃ k ∈ (Finset.univ : Finset (Fin g)), Ik k := by simp [H]
    rw [hH', heq]
    have hlen : ∀ k ∈ (Finset.univ : Finset (Fin g)), MeasureTheory.volume.real (Ik k) = s / (g : ℝ) := by
      intro k _
      dsimp only [Ik]
      rw [Measure.real, Real.volume_Ioo]
      have hsub : (a + s + (k.val : ℝ)) / (g : ℝ) - (a + (k.val : ℝ)) / (g : ℝ) = s / (g : ℝ) := by
        field_simp [hgpos.ne']; ring
      rw [hsub, ENNReal.toReal_ofReal (div_nonneg hs_pos.le hgpos.le)]
    rw [Finset.sum_congr rfl hlen, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hgpos.ne']
  -- 定义 El l = {τ ∈ (0,1) | (τ + l)/p ∈ H}，证 El 两两不相交且测度和为 p * s
  let El : Fin p → Set ℝ := fun l => {τ ∈ Set.Ioo (0 : ℝ) 1 | (τ + (l.val : ℝ)) / (p : ℝ) ∈ H}
  have hEl_disj : Pairwise (Function.onFun Disjoint El) := by
    intro l1 l2 hne
    rw [Function.onFun, Set.disjoint_left]
    intro τ ⟨_, h1⟩ ⟨_, h2⟩
    rcases Set.mem_iUnion.mp h1 with ⟨k1, h1l, h1r⟩
    rcases Set.mem_iUnion.mp h2 with ⟨k2, h2l, h2r⟩
    set t1 := (τ + (l1.val : ℝ)) / (p : ℝ)
    set t2 := (τ + (l2.val : ℝ)) / (p : ℝ)
    have hgt1_l : a + (k1.val : ℝ) < (g : ℝ) * t1 := by
      have := (div_lt_iff₀ hgpos).mp h1l; linarith
    have hgt1_r : (g : ℝ) * t1 < a + s + (k1.val : ℝ) := by
      have := (lt_div_iff₀ hgpos).mp h1r; linarith
    have hgt2_l : a + (k2.val : ℝ) < (g : ℝ) * t2 := by
      have := (div_lt_iff₀ hgpos).mp h2l; linarith
    have hgt2_r : (g : ℝ) * t2 < a + s + (k2.val : ℝ) := by
      have := (lt_div_iff₀ hgpos).mp h2r; linarith
    have hdiff_t : (p : ℝ) * (t1 - t2) = (l1.val : ℝ) - (l2.val : ℝ) := by
      dsimp only [t1, t2]; field_simp [hppos.ne']; ring
    have hps1 : (p : ℝ) * s ≤ 1 := by
      calc (p : ℝ) * s ≤ (p : ℝ) * (1 / (p : ℝ)) := mul_le_mul_of_nonneg_left hs_le_invp hppos.le
        _ = 1 := by field_simp [hppos.ne']
    have habs_int : |((g : ℤ) * ((l1.val : ℤ) - (l2.val : ℤ)) - (p : ℤ) * ((k1.val : ℤ) - (k2.val : ℤ)) : ℝ)| < 1 := by
      have heq_r : ((g : ℤ) * ((l1.val : ℤ) - (l2.val : ℤ)) - (p : ℤ) * ((k1.val : ℤ) - (k2.val : ℤ)) : ℝ) =
          (p : ℝ) * (((g : ℝ) * t1 - (k1.val : ℝ)) - ((g : ℝ) * t2 - (k2.val : ℝ))) := by
        push_cast
        have : (g : ℝ) * ((l1.val : ℝ) - (l2.val : ℝ)) = (p : ℝ) * ((g : ℝ) * (t1 - t2)) := by
          rw [← hdiff_t]; ring
        linarith
      rw [heq_r, abs_mul, abs_of_pos hppos]
      have h1 : |((g : ℝ) * t1 - (k1.val : ℝ)) - ((g : ℝ) * t2 - (k2.val : ℝ))| < s := by
        rw [abs_lt]; constructor <;> linarith
      calc (p : ℝ) * |((g : ℝ) * t1 - (k1.val : ℝ)) - ((g : ℝ) * t2 - (k2.val : ℝ))|
          < (p : ℝ) * s := mul_lt_mul_of_pos_left h1 hppos
        _ ≤ 1 := hps1
    have hzero : (g : ℤ) * ((l1.val : ℤ) - (l2.val : ℤ)) = (p : ℤ) * ((k1.val : ℤ) - (k2.val : ℤ)) := by
      have habs_z : |(g : ℤ) * ((l1.val : ℤ) - (l2.val : ℤ)) - (p : ℤ) * ((k1.val : ℤ) - (k2.val : ℤ))| < 1 := by
        exact_mod_cast habs_int
      have hlt := abs_lt.mp habs_z
      linarith
    have hdvd_p : (p : ℤ) ∣ (l1.val : ℤ) - (l2.val : ℤ) := by
      have h1 : (p : ℤ) ∣ (g : ℤ) * ((l1.val : ℤ) - (l2.val : ℤ)) := ⟨(k1.val : ℤ) - (k2.val : ℤ), hzero⟩
      have hcopZ : IsCoprime (p : ℤ) (g : ℤ) := by
        rw [Int.isCoprime_iff_nat_coprime]; simpa using hcop
      exact hcopZ.dvd_of_dvd_mul_left h1
    obtain ⟨q, hq⟩ := hdvd_p
    have hq0 : q = 0 := by
      have hl1 : (l1.val : ℤ) < (p : ℤ) := by exact_mod_cast l1.isLt
      have hl2 : (l2.val : ℤ) < (p : ℤ) := by exact_mod_cast l2.isLt
      nlinarith
    have heql : l1.val = l2.val := by
      rw [hq0, mul_zero] at hq
      omega
    exact hne (Fin.ext heql)
  have hH_meas : MeasurableSet H := MeasurableSet.iUnion (fun _ => measurableSet_Ioo)
  have hEl_meas : ∀ l : Fin p, MeasurableSet (El l) := by
    intro l
    have hcont : Continuous (fun τ : ℝ => (τ + (l.val : ℝ)) / (p : ℝ)) := by fun_prop
    exact measurableSet_Ioo.inter (hH_meas.preimage hcont.measurable)
  let A : Set ℝ := ⋃ l : Fin p, El l
  have hA_meas : MeasurableSet A := MeasurableSet.iUnion hEl_meas
  have hA_sub : A ⊆ Set.Ioo (0 : ℝ) 1 := Set.iUnion_subset (fun _ _ ht => ht.1)
  have hA_vol : MeasureTheory.volume.real A = (p : ℝ) * s := by
    have hfinEl : ∀ l : Fin p, MeasureTheory.volume (El l) ≠ ⊤ :=
      fun l => ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono (fun _ ht => ht.1))
    have hA' : A = ⋃ l ∈ (Finset.univ : Finset (Fin p)), El l := by simp [A]
    rw [hA', measureReal_biUnion_finset (fun l1 _ l2 _ hne => hEl_disj hne) (fun l _ => hEl_meas l) (fun l _ => hfinEl l)]
    have hHl_eq : ∀ l : Fin p,
        ((fun τ : ℝ => (τ + (l.val : ℝ)) / (p : ℝ)) '' El l) =
          H ∩ Set.Ioo ((l.val : ℝ) / (p : ℝ)) (((l.val : ℝ) + 1) / (p : ℝ)) := by
      intro l
      ext t
      constructor
      · rintro ⟨τ, ⟨⟨h0, h1⟩, hH⟩, rfl⟩
        exact ⟨hH, div_lt_div_of_pos_right (by linarith) hppos, div_lt_div_of_pos_right (by linarith) hppos⟩
      · rintro ⟨hH, hlt1, hlt2⟩
        refine ⟨(p : ℝ) * t - (l.val : ℝ), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · have := (div_lt_iff₀ hppos).mp hlt1; linarith
        · have := (lt_div_iff₀ hppos).mp hlt2; linarith
        · have heq : ((p : ℝ) * t - (l.val : ℝ) + (l.val : ℝ)) / (p : ℝ) = t := by field_simp [hppos.ne']; ring
          rw [heq]; exact hH
        · field_simp [hppos.ne']; ring
    have hH_decomp : H ⊆ (⋃ l : Fin p, H ∩ Set.Ioo ((l.val : ℝ) / (p : ℝ)) (((l.val : ℝ) + 1) / (p : ℝ))) ∪
        ((Finset.range (p + 1)).image (fun l : ℕ => (l : ℝ) / (p : ℝ)) : Set ℝ) := by
      intro t htH
      have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := by
        rcases Set.mem_iUnion.mp htH with ⟨k, hk⟩
        exact hIk_sub k hk
      set m0 : ℤ := ⌊(p : ℝ) * t⌋
      have hm0_nn : 0 ≤ m0 := Int.floor_nonneg.mpr (mul_nonneg hppos.le ht01.1.le)
      have hm0_lt : m0 < (p : ℤ) := by
        rw [Int.floor_lt]
        have := mul_lt_mul_of_pos_left ht01.2 hppos
        simpa using this
      let ln : ℕ := m0.toNat
      have hln_lt : ln < p := by omega
      have hln_R : (ln : ℝ) = (m0 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm0_nn
      by_cases heq_pt : (p : ℝ) * t = (ln : ℝ)
      · right
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range]
        refine ⟨ln, by omega, ?_⟩
        field_simp [hppos.ne']
        linarith
      · left
        have hlt1 : (ln : ℝ) < (p : ℝ) * t := lt_of_le_of_ne (by rw [hln_R]; exact Int.floor_le _) (Ne.symm heq_pt)
        have hlt2 : (p : ℝ) * t < (ln : ℝ) + 1 := by rw [hln_R]; exact Int.lt_floor_add_one _
        exact Set.mem_iUnion.mpr ⟨⟨ln, hln_lt⟩, htH,
          (div_lt_iff₀ hppos).mpr (by linarith), (lt_div_iff₀ hppos).mpr (by linarith)⟩
    have hH_ge : MeasureTheory.volume.real H ≤
        ∑ l : Fin p, MeasureTheory.volume.real (H ∩ Set.Ioo ((l.val : ℝ) / (p : ℝ)) (((l.val : ℝ) + 1) / (p : ℝ))) := by
      let pts : Set ℝ := ((Finset.range (p + 1)).image (fun l : ℕ => (l : ℝ) / (p : ℝ)) : Set ℝ)
      have hpts0 : MeasureTheory.volume pts = 0 := Set.Finite.measure_zero (Finset.finite_toSet _) MeasureTheory.volume
      have hpts_vol : MeasureTheory.volume.real pts = 0 := by
        simp [Measure.real, hpts0]
      have hfin : MeasureTheory.volume
          ((⋃ l : Fin p, H ∩ Set.Ioo ((l.val : ℝ) / (p : ℝ)) (((l.val : ℝ) + 1) / (p : ℝ))) ∪ pts) ≠ ⊤ := by
        refine ne_top_of_le_ne_top (by simp [Real.volume_Ioo] : MeasureTheory.volume (Set.Ioo (0 : ℝ) 1) + 0 ≠ ⊤) ?_
        calc MeasureTheory.volume ((⋃ l : Fin p, H ∩ Set.Ioo ((l.val : ℝ) / (p : ℝ)) (((l.val : ℝ) + 1) / (p : ℝ))) ∪ pts)
            ≤ MeasureTheory.volume (⋃ l : Fin p, H ∩ Set.Ioo ((l.val : ℝ) / (p : ℝ)) (((l.val : ℝ) + 1) / (p : ℝ))) +
              MeasureTheory.volume pts := measure_union_le _ _
          _ ≤ MeasureTheory.volume (Set.Ioo (0 : ℝ) 1) + 0 := by
              refine add_le_add (measure_mono (Set.iUnion_subset (fun _ _ hx => by
                rcases Set.mem_iUnion.mp hx.1 with ⟨k, hk⟩; exact hIk_sub k hk))) (le_of_eq hpts0)
      calc MeasureTheory.volume.real H
          ≤ MeasureTheory.volume.real ((⋃ l : Fin p, H ∩ Set.Ioo ((l.val : ℝ) / (p : ℝ)) (((l.val : ℝ) + 1) / (p : ℝ))) ∪ pts) :=
            measureReal_mono hH_decomp hfin
        _ ≤ MeasureTheory.volume.real (⋃ l : Fin p, H ∩ Set.Ioo ((l.val : ℝ) / (p : ℝ)) (((l.val : ℝ) + 1) / (p : ℝ))) +
            MeasureTheory.volume.real pts := measureReal_union_le _ _
        _ = MeasureTheory.volume.real (⋃ l : Fin p, H ∩ Set.Ioo ((l.val : ℝ) / (p : ℝ)) (((l.val : ℝ) + 1) / (p : ℝ))) := by
            rw [hpts_vol, add_zero]
        _ ≤ ∑ l : Fin p, MeasureTheory.volume.real (H ∩ Set.Ioo ((l.val : ℝ) / (p : ℝ)) (((l.val : ℝ) + 1) / (p : ℝ))) := by
            have := measureReal_biUnion_finset_le (μ := MeasureTheory.volume) (Finset.univ : Finset (Fin p))
              (fun l => H ∩ Set.Ioo ((l.val : ℝ) / (p : ℝ)) (((l.val : ℝ) + 1) / (p : ℝ)))
            simpa using this
    have hH_le : (∑ l : Fin p, MeasureTheory.volume.real (H ∩ Set.Ioo ((l.val : ℝ) / (p : ℝ)) (((l.val : ℝ) + 1) / (p : ℝ)))) ≤
        MeasureTheory.volume.real H := by
      have hdisjH : Pairwise (Function.onFun Disjoint (fun l : Fin p => H ∩ Set.Ioo ((l.val : ℝ) / (p : ℝ)) (((l.val : ℝ) + 1) / (p : ℝ)))) := by
        intro l1 l2 hne
        rw [Function.onFun, Set.disjoint_left]
        intro t ⟨_, h1l, h1r⟩ ⟨_, h2l, h2r⟩
        have hlt1 : (l1.val : ℝ) < (p : ℝ) * t := by have := (div_lt_iff₀ hppos).mp h1l; linarith
        have hlt2 : (p : ℝ) * t < (l1.val : ℝ) + 1 := by have := (lt_div_iff₀ hppos).mp h1r; linarith
        have hlt3 : (l2.val : ℝ) < (p : ℝ) * t := by have := (div_lt_iff₀ hppos).mp h2l; linarith
        have hlt4 : (p : ℝ) * t < (l2.val : ℝ) + 1 := by have := (lt_div_iff₀ hppos).mp h2r; linarith
        have : l1.val = l2.val := by
          by_contra h
          have : (1 : ℤ) ≤ |(l1.val : ℤ) - (l2.val : ℤ)| := Int.one_le_abs (by omega)
          have : (1 : ℝ) ≤ |(l1.val : ℝ) - (l2.val : ℝ)| := by exact_mod_cast this
          have : |(l1.val : ℝ) - (l2.val : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
          linarith
        exact hne (Fin.ext this)
      have hfinH : MeasureTheory.volume H ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp [Real.volume_Ioo])
          (measure_mono (Set.iUnion_subset (fun k => hIk_sub k)))
      have hfinHI : ∀ l : Fin p, MeasureTheory.volume (H ∩ Set.Ioo ((l.val : ℝ) / (p : ℝ)) (((l.val : ℝ) + 1) / (p : ℝ))) ≠ ⊤ :=
        fun _ => ne_top_of_le_ne_top hfinH (measure_mono Set.inter_subset_left)
      have heq := measureReal_biUnion_finset (μ := MeasureTheory.volume) (s := Finset.univ)
        (f := fun l : Fin p => H ∩ Set.Ioo ((l.val : ℝ) / (p : ℝ)) (((l.val : ℝ) + 1) / (p : ℝ)))
        (fun a _ b _ hne => hdisjH hne) (fun _ _ => hH_meas.inter measurableSet_Ioo) (fun l _ => hfinHI l)
      have hsub : (⋃ l ∈ (Finset.univ : Finset (Fin p)), H ∩ Set.Ioo ((l.val : ℝ) / (p : ℝ)) (((l.val : ℝ) + 1) / (p : ℝ))) ⊆ H :=
        Set.iUnion₂_subset (fun _ _ => Set.inter_subset_left)
      rw [← heq]
      exact measureReal_mono hsub hfinH
    have hH_eq_sum : MeasureTheory.volume.real H =
        ∑ l : Fin p, MeasureTheory.volume.real (H ∩ Set.Ioo ((l.val : ℝ) / (p : ℝ)) (((l.val : ℝ) + 1) / (p : ℝ))) :=
      le_antisymm hH_ge hH_le
    have hrel : ∀ l : Fin p, MeasureTheory.volume.real (El l) =
        (p : ℝ) * MeasureTheory.volume.real (H ∩ Set.Ioo ((l.val : ℝ) / (p : ℝ)) (((l.val : ℝ) + 1) / (p : ℝ))) := by
      intro l
      rw [← hHl_eq l, volume_real_affine_slice p hp.pos l.val (El l)]
      field_simp [hppos.ne']
    simp_rw [hrel]
    rw [← Finset.mul_sum, ← hH_eq_sum, hH_vol]
  -- 对 E = G8 ∩ A，套用切片覆盖引理
  have hcov : ∀ τ ∈ G8 ∩ A, ∃ l : Fin p, (τ + (l.val : ℝ)) / (p : ℝ) ∈ G := by
    intro τ ⟨hτ8, hτA⟩
    rcases Set.mem_iUnion.mp hτA with ⟨l, ⟨hτ0, hτ1⟩, hH⟩
    rcases Set.mem_iUnion.mp hH with ⟨k, hkl, hkr⟩
    refine ⟨l, ?_⟩
    set t := (τ + (l.val : ℝ)) / (p : ℝ)
    have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := hIk_sub k ⟨hkl, hkr⟩
    have hfr : Int.fract ((p : ℝ) * t) = τ := by
      have heq : (p : ℝ) * t = τ + ((l.val : ℤ) : ℝ) := by
        dsimp only [t]; field_simp [hppos.ne']; push_cast; ring
      rw [heq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hτ0.le, hτ1⟩]
    refine hgood t k.val ht01 ⟨hkl, lt_of_lt_of_le hkr (div_le_div_of_nonneg_right (by linarith) hgpos.le)⟩ ?_
    rw [hfr]; exact hτ8
  have hG8A_ge : MeasureTheory.volume.real G8 + MeasureTheory.volume.real A - 1 ≤
      MeasureTheory.volume.real (G8 ∩ A) := by
    have hfin1 : MeasureTheory.volume G8 ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono hG8_sub)
    have hfin2 : MeasureTheory.volume A ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono hA_sub)
    have hadd := measureReal_union_add_inter (μ := MeasureTheory.volume) (s := G8) (t := A) hA_meas hfin1 hfin2
    have hunion_le : MeasureTheory.volume.real (G8 ∪ A) ≤ 1 := by
      rw [← volume_real_Ioo_zero_one]
      exact measureReal_mono (Set.union_subset hG8_sub hA_sub) (by simp [Real.volume_Ioo])
    linarith
  have hslice := volume_real_lower_of_shift_cover p hp.pos G (G8 ∩ A) hG_sub hG_meas
    (fun _ h => hG8_sub h.1) hcov
  calc (MeasureTheory.volume.real G8 + min 1 ((p : ℝ) * (b - a)) - 1) / (p : ℝ)
      = (MeasureTheory.volume.real G8 + MeasureTheory.volume.real A - 1) / (p : ℝ) := by
        rw [hA_vol, hps_eq]
    _ ≤ MeasureTheory.volume.real (G8 ∩ A) / (p : ℝ) := div_le_div_of_nonneg_right hG8A_ge hppos.le
    _ ≤ MeasureTheory.volume.real G := hslice

end LonelyRunnerPrimeCommonTime

open LonelyRunnerPrimeCommonTime

set_option maxHeartbeats 800000 in
theorem Conjectures.LonelyRunner.PrimeDivisibilityCommonTime : (by
  classical
  exact
    let bad : ℕ → Set ℝ := fun v => {t ∈ Set.Ioo (0 : ℝ) 1 |
      min (Int.fract ((v : ℝ) * t)) (1 - Int.fract ((v : ℝ) * t)) ≤ 1 / 20}
    let vol : Set ℝ → ℝ := fun s => MeasureTheory.volume.real s
    let saving : Finset ℕ → ℝ := fun T =>
      (T.card : ℝ) / 10 - vol {t : ℝ | ∃ v ∈ T, t ∈ bad v}
    (∀ T : Finset ℕ, (∀ v ∈ T, 0 < v) → 3 ≤ T.card → T.card ≤ 11 →
      (3 : ℝ) / 190 + ((T.card : ℝ) - 3) * (7 / 500) ≤ saving T) →
    ∀ (p : ℕ), p.Prime → 304190593566912163 ≤ p →
    ∀ (v : Fin 19 → ℕ), Function.Injective v → (∀ i, 0 < v i) →
    (Finset.univ.filter (fun i => p ∣ v i)).card = 8 →
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    let L : ℝ := if 388719926750912329 ≤ p then 79 / 9500 else 1 / 220
    L / (p : ℝ) ≤ vol {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ i, 1 / 20 < ρ ((v i : ℝ) * t)}) := by
  intro bad vol saving hsaving p hp hp_ge v hv_inj hv_pos hcard8 ρ L
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_12 : 10 ^ 12 ≤ p := by omega
  -- 整理 hsaving 到 rho 形式
  have hsav : ∀ T : Finset ℕ, (∀ w ∈ T, 0 < w) → 3 ≤ T.card → T.card ≤ 11 →
      (3 : ℝ) / 190 + ((T.card : ℝ) - 3) * (7 / 500) ≤
        (T.card : ℝ) / 10 - MeasureTheory.volume.real {t : ℝ | ∃ w ∈ T, t ∈ Set.Ioo (0 : ℝ) 1 ∧ rho ((w : ℝ) * t) ≤ 1 / 20} :=
    fun T hT h3 h11 => hsaving T hT h3 h11
  -- 将 Fin 19 拆成 S0 (8 项被 p 整除) 与 S1 (11 项不被 p 整除)
  let S0 : Finset (Fin 19) := Finset.univ.filter (fun i => p ∣ v i)
  let S1 : Finset (Fin 19) := Finset.univ.filter (fun i => ¬ p ∣ v i)
  have hS0_card : S0.card = 8 := hcard8
  have hS1_card : S1.card = 11 := by
    have hcompl : S0.card + S1.card = 19 := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 19))) (p := fun i => p ∣ v i)
      simpa [S0, S1] using h
    omega
  let e0 : Fin 8 ≃ S0 := (Fintype.equivFinOfCardEq (by simp [hS0_card])).symm
  let e1 : Fin 11 ≃ S1 := (Fintype.equivFinOfCardEq (by simp [hS1_card])).symm
  let w : Fin 8 → ℕ := fun j => v (e0 j).val / p
  let v1 : Fin 11 → ℕ := fun i => v (e1 i).val
  have hw_mul : ∀ j : Fin 8, p * w j = v (e0 j).val := fun j =>
    Nat.mul_div_cancel' (Finset.mem_filter.mp (e0 j).property).2
  have hw_pos : ∀ j : Fin 8, 0 < w j := by
    intro j
    have h1 := hv_pos (e0 j).val
    rw [← hw_mul j] at h1
    exact Nat.pos_of_mul_pos_left h1
  have hw_inj : Function.Injective w := by
    intro j1 j2 h
    have hmul : v (e0 j1).val = v (e0 j2).val := by rw [← hw_mul j1, ← hw_mul j2, h]
    exact e0.injective (Subtype.ext (hv_inj hmul))
  have hv1_pos : ∀ i : Fin 11, 0 < v1 i := fun i => hv_pos (e1 i).val
  have hv1_inj : Function.Injective v1 := fun i1 i2 h => e1.injective (Subtype.ext (hv_inj h))
  have hv1_ndvd : ∀ i : Fin 11, ¬ p ∣ v1 i := fun i => (Finset.mem_filter.mp (e1 i).property).2
  -- 目标集合 G 与 8 项好集合 G8
  let G : Set ℝ := {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ i, 1 / 20 < rho ((v i : ℝ) * t)}
  let T8 : Finset ℕ := Finset.univ.image w
  have hT8_card : T8.card = 8 := by rw [Finset.card_image_of_injective _ hw_inj]; simp
  have hT8_pos : ∀ x ∈ T8, 0 < x := by rintro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact hw_pos j
  let G8 : Set ℝ := {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ x ∈ T8, 1 / 20 < rho ((x : ℝ) * t)}
  have hG8_vol : (543 : ℝ) / 1900 ≤ MeasureTheory.volume.real G8 := by
    have h := goodSet_vol_lower hsav T8 hT8_pos (by omega) (by omega)
    simp only [hT8_card, ↓reduceIte] at h
    exact h
  have hG8_meas : MeasurableSet G8 := (isOpen_goodSet T8).measurableSet
  have hG_meas : MeasurableSet G := by
    let T19 : Finset ℕ := Finset.univ.image v
    have hGeq : G = {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ x ∈ T19, 1 / 20 < rho ((x : ℝ) * t)} := by
      ext t; simp [G, T19]
    rw [hGeq]
    exact (isOpen_goodSet T19).measurableSet
  -- 关键拼装性质：若 τ ∈ G8 且 l : Fin p 使 11 项全好，则 (τ + l)/p ∈ G
  have hmem_G : ∀ (τ : ℝ) (l : Fin p), τ ∈ G8 →
      (∀ i : Fin 11, 1 / 20 < rho ((v1 i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ)))) →
      (τ + (l.val : ℝ)) / (p : ℝ) ∈ G := by
    intro τ l hτ8 h11
    refine ⟨⟨div_pos (by have h0 : 0 < τ := hτ8.1.1; have hl0 : (0 : ℝ) ≤ (l.val : ℝ) := Nat.cast_nonneg _; linarith) hp_pos, ?_⟩, ?_⟩
    · have hl1 : (l.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast l.isLt
      exact (div_lt_one hp_pos).mpr (by linarith [hτ8.1.2])
    · intro idx
      by_cases hdvd : p ∣ v idx
      · let j : Fin 8 := e0.symm ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdvd⟩⟩
        have hvj : v idx = p * w j := by
          have := hw_mul j
          have heq : (e0 j).val = idx := by simp [j]
          rw [heq] at this
          exact this.symm
        rw [hvj]
        have hcalc : ((p * w j : ℕ) : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ)) =
            (w j : ℝ) * τ + ((w j * l.val : ℤ) : ℝ) := by
          push_cast; field_simp [hp_pos.ne']
        rw [hcalc, rho_add_int]
        exact hτ8.2 (w j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      · let i : Fin 11 := e1.symm ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdvd⟩⟩
        have hvi : v idx = v1 i := by
          dsimp only [v1]
          have heq : (e1 i).val = idx := by simp [i]
          rw [heq]
        rw [hvi]
        exact h11 i
  -- 定义 u : Fin 11 → ZMod p
  let u : Fin 11 → ZMod p := fun i => (v1 i : ZMod p)
  have hu_ne : ∀ i : Fin 11, u i ≠ 0 := by
    intro i h0
    exact hv1_ndvd i ((ZMod.natCast_eq_zero_iff (v1 i) p).mp h0)
  let shortRows : Prop := ∃ (h : Fin 9 → Fin 11 → ℤ),
    LinearIndependent (ZMod p) (fun i j => (h i j : ZMod p)) ∧
    ∀ i, (∀ j, (h i j).natAbs ≤ 19) ∧
      (Finset.univ.filter (fun j => h i j ≠ 0)).card ≤ 3 ∧
      (∑ j, (h i j : ZMod p) * u j) = 0
  have hL_le : L ≤ 79 / 9500 := by
    dsimp only [L]; split_ifs <;> norm_num
  -- 分情况讨论 shortRows
  by_cases hshort : shortRows
  · -- 高秩情况：调用 ShortRelationCommonUnitCoefficientBound
    obtain ⟨U, a, hU_ne, ha_prop, ha_sum_sq⟩ :=
      Conjectures.LonelyRunner.ShortRelationCommonUnitCoefficientBound p hp hp_12 u hu_ne hshort
    let C : ℕ := if 388719926750912329 ≤ p then 26 else 23
    have hC_ge : 9 ≤ C := by dsimp only [C]; split_ifs <;> omega
    have hp_TC : 575029477442178 * C ^ 2 + 1 ≤ p := by
      dsimp only [C]; split_ifs with h26
      · have hval : 575029477442178 * 26 ^ 2 + 1 = 388719926750912329 := by norm_num
        linarith
      · have hval : 575029477442178 * 23 ^ 2 + 1 = 304190593566912163 := by norm_num
        linarith
    let c : Fin 11 → ℕ := fun i => (a i).natAbs
    have hc_pos : ∀ i, 0 < c i := fun i => Int.natAbs_pos.mpr (ha_prop i).1
    let K : ℕ := ∑ i, c i
    have hK_pos : 0 < K := Finset.sum_pos (fun i _ => hc_pos i) Finset.univ_nonempty
    have hCK_lt_p : C * K < p := by
      have h1 : (C * K) ^ 2 < p ^ 2 := by
        calc (C * K) ^ 2 = C ^ 2 * K ^ 2 := by ring
          _ ≤ C ^ 2 * (575029477442178 * p) := Nat.mul_le_mul_left _ ha_sum_sq
          _ = (575029477442178 * C ^ 2) * p := by ring
          _ < p * p := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_succ_le hp_TC) hp.pos
          _ = p ^ 2 := by ring
      by_contra h
      push Not at h
      have h2 : p ^ 2 ≤ (C * K) ^ 2 := by
        simpa [sq] using Nat.mul_le_mul h h
      exact Nat.not_lt_of_ge h2 h1
    -- 统一符号 s i ∈ {1, -1} 使 s i * v1 i ≡ c i * U.val (mod p)
    let sgn : Fin 11 → ℤ := fun i => if 0 ≤ a i then 1 else -1
    have hsgn_mul : ∀ i, sgn i * a i = (c i : ℤ) := by
      intro i
      dsimp only [sgn, c]
      split_ifs with h
      · simp [Int.natAbs_of_nonneg h]
      · push Not at h
        have h1 := Int.ofNat_natAbs_of_nonpos h.le
        linarith
    have hsgn_sq : ∀ i, sgn i * sgn i = 1 := by
      intro i; dsimp only [sgn]; split_ifs <;> norm_num
    have hdiv_q : ∀ i : Fin 11, (p : ℤ) ∣ (sgn i * (v1 i : ℤ) - (c i : ℤ) * (U.val : ℤ)) := by
      intro i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val]
      have h1 : (v1 i : ZMod p) = (a i : ZMod p) * U := (ha_prop i).2
      rw [h1, ← mul_assoc]
      have h2 : (sgn i : ZMod p) * (a i : ZMod p) = (c i : ZMod p) := by
        have := congrArg (Int.cast (R := ZMod p)) (hsgn_mul i)
        simpa using this
      rw [h2, sub_self]
    let q : Fin 11 → ℤ := fun i => (sgn i * (v1 i : ℤ) - (c i : ℤ) * (U.val : ℤ)) / (p : ℤ)
    have hq_eq : ∀ i : Fin 11, sgn i * (v1 i : ℤ) = (c i : ℤ) * (U.val : ℤ) + (p : ℤ) * q i := by
      intro i
      have h := Int.mul_ediv_cancel' (hdiv_q i)
      linarith
    have hrho_trans : ∀ (i : Fin 11) (τ : ℝ) (l : Fin p),
        rho ((v1 i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ))) =
        rho ((q i : ℝ) * τ + (c i : ℝ) * (((U.val : ℝ) * (τ + (l.val : ℝ))) / (p : ℝ))) := by
      intro i τ l
      have hsgn_abs : rho ((v1 i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ))) =
          rho ((sgn i : ℝ) * ((v1 i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ)))) := by
        dsimp only [sgn]; split_ifs
        · simp
        · simp [rho_neg]
      rw [hsgn_abs]
      have hqR : (sgn i : ℝ) * (v1 i : ℝ) = (c i : ℝ) * (U.val : ℝ) + (p : ℝ) * (q i : ℝ) := by
        exact_mod_cast hq_eq i
      have hcalc : (sgn i : ℝ) * ((v1 i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ))) =
          ((q i : ℝ) * τ + (c i : ℝ) * (((U.val : ℝ) * (τ + (l.val : ℝ))) / (p : ℝ))) +
          ((q i * (l.val : ℤ) : ℤ) : ℝ) := by
        push_cast
        have h1 : (sgn i : ℝ) * ((v1 i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ))) =
            ((sgn i : ℝ) * (v1 i : ℝ)) * ((τ + (l.val : ℝ)) / (p : ℝ)) := by ring
        rw [h1, hqR]
        field_simp [hp_pos.ne']
        ring
      rw [hcalc, rho_add_int]
    let same : Fin 11 → Fin 11 → Prop := fun i j => q i * (c j : ℤ) = q j * (c i : ℤ)
    have hsame_iff : ∀ i j, same i j ↔ sgn i * (v1 i : ℤ) * (c j : ℤ) = sgn j * (v1 j : ℤ) * (c i : ℤ) := by
      intro i j
      dsimp only [same]
      have hi := hq_eq i
      have hj := hq_eq j
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      constructor
      · intro h
        calc sgn i * (v1 i : ℤ) * (c j : ℤ)
            = ((c i : ℤ) * (U.val : ℤ) + (p : ℤ) * q i) * (c j : ℤ) := by rw [hi]
          _ = (c i : ℤ) * (c j : ℤ) * (U.val : ℤ) + (p : ℤ) * (q i * (c j : ℤ)) := by ring
          _ = (c i : ℤ) * (c j : ℤ) * (U.val : ℤ) + (p : ℤ) * (q j * (c i : ℤ)) := by rw [h]
          _ = ((c j : ℤ) * (U.val : ℤ) + (p : ℤ) * q j) * (c i : ℤ) := by ring
          _ = sgn j * (v1 j : ℤ) * (c i : ℤ) := by rw [hj]
      · intro h
        have h1 : (p : ℤ) * (q i * (c j : ℤ)) = (p : ℤ) * (q j * (c i : ℤ)) := by
          have : (c i : ℤ) * (c j : ℤ) * (U.val : ℤ) + (p : ℤ) * (q i * (c j : ℤ)) =
                 (c i : ℤ) * (c j : ℤ) * (U.val : ℤ) + (p : ℤ) * (q j * (c i : ℤ)) := by
            calc (c i : ℤ) * (c j : ℤ) * (U.val : ℤ) + (p : ℤ) * (q i * (c j : ℤ))
                = ((c i : ℤ) * (U.val : ℤ) + (p : ℤ) * q i) * (c j : ℤ) := by ring
              _ = sgn i * (v1 i : ℤ) * (c j : ℤ) := by rw [← hi]
              _ = sgn j * (v1 j : ℤ) * (c i : ℤ) := h
              _ = ((c j : ℤ) * (U.val : ℤ) + (p : ℤ) * q j) * (c i : ℤ) := by rw [hj]
              _ = (c i : ℤ) * (c j : ℤ) * (U.val : ℤ) + (p : ℤ) * (q j * (c i : ℤ)) := by ring
          linarith
        exact mul_left_cancel₀ hp0 h1
    -- 分异斜率与同斜率
    by_cases hdiff_slope : ∃ i j, ¬ same i j
    · -- 子情况 2a：异斜率，调用 MovingArcCoverMeasure
      have hclass_bound : ∀ i : Fin 11, (1081 : ℝ) / 9500 ≤
          MeasureTheory.volume.real {y : ℝ | y ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ j, same i j → 1 / 20 < rho ((c j : ℝ) * y)} := by
        intro i
        let Ei : Finset (Fin 11) := Finset.univ.filter (fun j => same i j)
        have hi_mem : i ∈ Ei := by simp [Ei, same]
        have hEi_le10 : Ei.card ≤ 10 := by
          obtain ⟨i0, j0, hne⟩ := hdiff_slope
          have hex_out : ∃ k : Fin 11, k ∉ Ei := by
            by_cases h1 : same i i0
            · refine ⟨j0, fun hj0 => hne ?_⟩
              have hj0' : same i j0 := (Finset.mem_filter.mp hj0).2
              dsimp only [same] at h1 hj0' ⊢
              have hci : (c i : ℤ) ≠ 0 := by exact_mod_cast (hc_pos i).ne'
              have : (c i : ℤ) * (q i0 * (c j0 : ℤ)) = (c i : ℤ) * (q j0 * (c i0 : ℤ)) := by
                calc (c i : ℤ) * (q i0 * (c j0 : ℤ))
                    = (q i0 * (c i : ℤ)) * (c j0 : ℤ) := by ring
                  _ = (q i * (c i0 : ℤ)) * (c j0 : ℤ) := by rw [← h1]
                  _ = (q i * (c j0 : ℤ)) * (c i0 : ℤ) := by ring
                  _ = (q j0 * (c i : ℤ)) * (c i0 : ℤ) := by rw [hj0']
                  _ = (c i : ℤ) * (q j0 * (c i0 : ℤ)) := by ring
              exact mul_left_cancel₀ hci this
            · exact ⟨i0, fun hi0 => h1 (Finset.mem_filter.mp hi0).2⟩
          obtain ⟨k, hk⟩ := hex_out
          have hsub : Ei ⊆ Finset.univ.erase k := fun x hx => Finset.mem_erase.mpr ⟨fun h => hk (h ▸ hx), Finset.mem_univ _⟩
          calc Ei.card ≤ (Finset.univ.erase k).card := Finset.card_le_card hsub
            _ = 10 := by simp
        let Ti : Finset ℕ := Ei.image c
        have hTi_pos : ∀ x ∈ Ti, 0 < x := by
          rintro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact hc_pos j
        have hTi_card_ge1 : 1 ≤ Ti.card := Finset.card_pos.mpr ⟨c i, Finset.mem_image_of_mem c hi_mem⟩
        have hTi_card_le10 : Ti.card ≤ 10 := (Finset.card_image_le).trans hEi_le10
        have hset_eq : {y : ℝ | y ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ j, same i j → 1 / 20 < rho ((c j : ℝ) * y)} =
            {y : ℝ | y ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ x ∈ Ti, 1 / 20 < rho ((x : ℝ) * y)} := by
          ext y
          simp only [Set.mem_setOf_eq, Ti, Finset.mem_image, Ei, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hy, h⟩; exact ⟨hy, fun x ⟨j, hj, hx⟩ => hx ▸ h j hj⟩
          · rintro ⟨hy, h⟩; exact ⟨hy, fun j hj => h (c j) ⟨j, hj, rfl⟩⟩
        rw [hset_eq]
        have hlow := goodSet_vol_lower hsav Ti hTi_pos hTi_card_ge1 (by omega)
        by_cases h8 : Ti.card = 8
        · simp only [h8, ↓reduceIte] at hlow; linarith
        · simp only [h8, hTi_card_le10, ↓reduceIte] at hlow; exact hlow
      have hcover_vol := Conjectures.LonelyRunner.MovingArcCoverMeasure q c hc_pos hdiff_slope hclass_bound C hC_ge
      let h_step : ℝ := 1 / ((C : ℝ) * (K : ℝ))
      let cover : Set ℝ := {τ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ y : ℝ, ∃ i, rho ((q i : ℝ) * τ + (c i : ℝ) * y) ≤ 1 / 20 + (c i : ℝ) * h_step / 2}
      have hcov_shift : ∀ τ ∈ G8 \ cover, ∃ l : Fin p, (τ + (l.val : ℝ)) / (p : ℝ) ∈ G := by
        intro τ ⟨hτ8, hτnc⟩
        have hex_y : ∃ y : ℝ, ∀ i : Fin 11, 1 / 20 + (c i : ℝ) * h_step / 2 < rho ((q i : ℝ) * τ + (c i : ℝ) * y) := by
          by_contra hall
          push Not at hall
          exact hτnc ⟨hτ8.1, hall⟩
        obtain ⟨y, hy⟩ := hex_y
        obtain ⟨lZ, kZ, hclose⟩ := exists_zmod_close p hp U hU_ne τ y
        let l : Fin p := ⟨lZ.val, ZMod.val_lt lZ⟩
        refine ⟨l, hmem_G τ l hτ8 (fun i => ?_)⟩
        rw [hrho_trans i τ l]
        have hstep_lt : 1 / (2 * (p : ℝ)) < h_step / 2 := by
          dsimp only [h_step]
          have hCK_R : (C : ℝ) * (K : ℝ) < (p : ℝ) := by exact_mod_cast hCK_lt_p
          have hCK_pos : 0 < (C : ℝ) * (K : ℝ) := mul_pos (by exact_mod_cast (by omega : 0 < C)) (by exact_mod_cast hK_pos)
          have h1 : 1 / (p : ℝ) < 1 / ((C : ℝ) * (K : ℝ)) := one_div_lt_one_div_of_lt hCK_pos hCK_R
          have h2 : 1 / (2 * (p : ℝ)) = (1 / (p : ℝ)) / 2 := by ring
          linarith
        have hci_pos : (0 : ℝ) < (c i : ℝ) := by exact_mod_cast hc_pos i
        have hlip := rho_le_rho_add_abs
          ((q i : ℝ) * τ + (c i : ℝ) * y)
          ((q i : ℝ) * τ + (c i : ℝ) * (((U.val : ℝ) * (τ + (l.val : ℝ))) / (p : ℝ)) - (c i : ℝ) * (kZ : ℝ))
        have hrho_shift : rho ((q i : ℝ) * τ + (c i : ℝ) * (((U.val : ℝ) * (τ + (l.val : ℝ))) / (p : ℝ)) - (c i : ℝ) * (kZ : ℝ)) =
            rho ((q i : ℝ) * τ + (c i : ℝ) * (((U.val : ℝ) * (τ + (l.val : ℝ))) / (p : ℝ))) := by
          have heq : (q i : ℝ) * τ + (c i : ℝ) * (((U.val : ℝ) * (τ + (l.val : ℝ))) / (p : ℝ)) - (c i : ℝ) * (kZ : ℝ) =
              ((q i : ℝ) * τ + (c i : ℝ) * (((U.val : ℝ) * (τ + (l.val : ℝ))) / (p : ℝ))) - (((c i : ℤ) * kZ : ℤ) : ℝ) := by
            push_cast; ring
          rw [heq, rho_sub_int]
        rw [hrho_shift] at hlip
        have habs_diff : |((q i : ℝ) * τ + (c i : ℝ) * y) -
            ((q i : ℝ) * τ + (c i : ℝ) * (((U.val : ℝ) * (τ + (l.val : ℝ))) / (p : ℝ)) - (c i : ℝ) * (kZ : ℝ))| ≤
            (c i : ℝ) * (1 / (2 * (p : ℝ))) := by
          have heq : ((q i : ℝ) * τ + (c i : ℝ) * y) -
              ((q i : ℝ) * τ + (c i : ℝ) * (((U.val : ℝ) * (τ + (l.val : ℝ))) / (p : ℝ)) - (c i : ℝ) * (kZ : ℝ)) =
              -(c i : ℝ) * (((U.val : ℝ) * (τ + (l.val : ℝ))) / (p : ℝ) - y - (kZ : ℝ)) := by ring
          rw [heq, abs_mul, abs_neg, abs_of_pos hci_pos]
          exact mul_le_mul_of_nonneg_left hclose hci_pos.le
        have hstrict : (c i : ℝ) * (1 / (2 * (p : ℝ))) < (c i : ℝ) * (h_step / 2) :=
          mul_lt_mul_of_pos_left hstep_lt hci_pos
        linarith [hy i]
      have hG8_diff : MeasureTheory.volume.real G8 - MeasureTheory.volume.real cover ≤
          MeasureTheory.volume.real (G8 \ cover) := by
        have hsub : G8 ⊆ (G8 \ cover) ∪ cover := fun x hx => by
          by_cases hc : x ∈ cover
          · exact Or.inr hc
          · exact Or.inl ⟨hx, hc⟩
        have hfin : MeasureTheory.volume ((G8 \ cover) ∪ cover) ≠ ⊤ :=
          ne_top_of_le_ne_top (by simp [Real.volume_Ioo])
            (measure_mono (Set.union_subset (fun _ h => h.1.1) (fun _ h => h.1)))
        have h1 := measureReal_mono hsub hfin
        have h2 := measureReal_union_le (μ := MeasureTheory.volume) (G8 \ cover) cover
        linarith
      have hslice := volume_real_lower_of_shift_cover p hp.pos G (G8 \ cover)
        (fun _ h => h.1) hG_meas (fun _ h => h.1.1) hcov_shift
      have hnum : L ≤ MeasureTheory.volume.real G8 - MeasureTheory.volume.real cover := by
        have hc_le : MeasureTheory.volume.real cover ≤ ((20 : ℝ) / 11) * (1 / 10 + 1 / (C : ℝ)) := hcover_vol
        dsimp only [L, C] at hc_le ⊢
        split_ifs at hc_le ⊢
        · norm_num at hc_le; linarith
        · norm_num at hc_le; linarith
      calc L / (p : ℝ)
          ≤ (MeasureTheory.volume.real G8 - MeasureTheory.volume.real cover) / (p : ℝ) :=
            div_le_div_of_nonneg_right hnum hp_pos.le
        _ ≤ MeasureTheory.volume.real (G8 \ cover) / (p : ℝ) :=
            div_le_div_of_nonneg_right hG8_diff hp_pos.le
        _ ≤ MeasureTheory.volume.real G := hslice
    · -- 子情况 2b：同斜率，调用 PrimitiveSpeedStrongGapCount
      push Not at hdiff_slope
      let g : ℕ := Finset.univ.gcd v1
      have hg_pos : 0 < g := by
        refine Nat.pos_of_ne_zero (fun h0 => ?_)
        have := Finset.gcd_eq_zero_iff.mp h0 (0 : Fin 11) (Finset.mem_univ _)
        exact (hv1_pos 0).ne' this
      have hcop : Nat.Coprime p g := by
        rw [hp.coprime_iff_not_dvd]
        intro hdvd
        exact hv1_ndvd 0 (hdvd.trans (Finset.gcd_dvd (Finset.mem_univ (0 : Fin 11))))
      let d : Fin 11 → ℕ := fun i => v1 i / g
      have hd_mul : ∀ i, g * d i = v1 i := fun i =>
        Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))
      have hd_pos : ∀ i, 0 < d i := by
        intro i
        have h1 := hv1_pos i
        rw [← hd_mul i] at h1
        exact Nat.pos_of_mul_pos_left h1
      have hd_inj : Function.Injective d := by
        intro i1 i2 h
        exact hv1_inj (by rw [← hd_mul i1, ← hd_mul i2, h])
      have hd_gcd : Finset.univ.gcd d = 1 := by
        have h1 : g * Finset.univ.gcd d = Finset.univ.gcd (fun i => g * d i) := by
          simpa using (Finset.gcd_mul_left (s := (Finset.univ : Finset (Fin 11))) (f := d) (a := g)).symm
        have h2 : Finset.univ.gcd (fun i => g * d i) = g := by
          have : (fun i => g * d i) = v1 := funext hd_mul
          rw [this]
        rw [h2] at h1
        exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using h1)
      -- 证明 d i ≤ c i，从而 ∑ d i ≤ K
      have hd_le_c : ∀ i, d i ≤ c i := by
        have hprop : ∀ i j, d i * c j = d j * c i := by
          intro i j
          have hs := (hsame_iff i j).mp (hdiff_slope i j)
          have hsgn_eq : sgn i = sgn j := by
            by_contra hne
            have h1 : 0 < (v1 i : ℤ) * (c j : ℤ) := mul_pos (by exact_mod_cast hv1_pos i) (by exact_mod_cast hc_pos j)
            have h2 : 0 < (v1 j : ℤ) * (c i : ℤ) := mul_pos (by exact_mod_cast hv1_pos j) (by exact_mod_cast hc_pos i)
            dsimp only [sgn] at hs hne
            split_ifs at hs hne <;> first | exact absurd rfl hne | linarith
          have hv_eq : (v1 i : ℤ) * (c j : ℤ) = (v1 j : ℤ) * (c i : ℤ) := by
            rw [hsgn_eq] at hs
            have hne0 : sgn j ≠ 0 := by dsimp only [sgn]; split_ifs <;> norm_num
            have hmul : sgn j * ((v1 i : ℤ) * (c j : ℤ)) = sgn j * ((v1 j : ℤ) * (c i : ℤ)) := by linarith
            exact mul_left_cancel₀ hne0 hmul
          have hv_nat : v1 i * c j = v1 j * c i := by exact_mod_cast hv_eq
          rw [← hd_mul i, ← hd_mul j] at hv_nat
          have : g * (d i * c j) = g * (d j * c i) := by linarith
          exact Nat.eq_of_mul_eq_mul_left hg_pos this
        intro i
        have hdvd_ci : d i ∣ c i := by
          have h1 : ∀ j ∈ (Finset.univ : Finset (Fin 11)), d i ∣ d j * c i := fun j _ =>
            ⟨c j, (hprop i j).symm⟩
          have h2 : d i ∣ Finset.univ.gcd (fun j => d j * c i) := Finset.dvd_gcd h1
          have h3 : Finset.univ.gcd (fun j => d j * c i) = (Finset.univ.gcd d) * c i := by
            have : (fun j => d j * c i) = (fun j => c i * d j) := funext (fun j => mul_comm _ _)
            rw [this]
            simpa [mul_comm] using Finset.gcd_mul_left (s := (Finset.univ : Finset (Fin 11))) (f := d) (a := c i)
          rw [h3, hd_gcd, one_mul] at h2
          exact h2
        exact Nat.le_of_dvd (hc_pos i) hdvd_ci
      have hsum_d_le : ∑ i, d i ≤ K := Finset.sum_le_sum (fun i _ => hd_le_c i)
      -- 调用 PrimitiveSpeedStrongGapCount
      have hgap := Conjectures.LonelyRunner.PrimitiveSpeedStrongGapCount d hd_inj hd_pos hd_gcd
      let U : Set ℝ := {x | x ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ i, 1 / 20 < rho ((d i : ℝ) * x)}
      let starts : Set ℝ := {x | x ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ (∀ i, 1 / 20 < rho ((d i : ℝ) * x)) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ Set.Ioo x (x + ε), ∀ i, 1 / 20 < rho ((d i : ℝ) * y)}
      have hstarts_fin : starts.Finite := hgap.1
      have hstarts_card : 9 * starts.ncard ≤ 8 * (∑ i, d i) + 11 * 2329089562800 := hgap.2
      let Td : Finset ℕ := Finset.univ.image d
      have hTd_card : Td.card = 11 := by rw [Finset.card_image_of_injective _ hd_inj]; simp
      have hTd_pos : ∀ x ∈ Td, 0 < x := by rintro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hd_pos i
      have hU_eq : U = {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ y ∈ Td, 1 / 20 < rho ((y : ℝ) * x)} := by
        ext x; simp [U, Td]
      have hU_open : IsOpen U := by rw [hU_eq]; exact isOpen_goodSet Td
      have hU_vol : (264 : ℝ) / 9500 ≤ MeasureTheory.volume.real U := by
        rw [hU_eq]
        have h := goodSet_vol_lower hsav Td hTd_pos (by omega) (by omega)
        simpa [hTd_card] using h
      have hstarts_eq : starts = {x | x ∈ Set.Ioo (0 : ℝ) 1 ∧ x ∉ U ∧
          ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ Set.Ioo x (x + ε), y ∈ U} := by
        ext x
        simp only [starts, U, Set.mem_setOf_eq]
        constructor
        · rintro ⟨hx, hnot, ε, hε, hIoo⟩
          refine ⟨hx, fun h => hnot h.2, min ε (1 - x), lt_min hε (by linarith [hx.2]), fun y hy => ?_⟩
          refine ⟨⟨by linarith [hx.1, hy.1], by linarith [hy.2, min_le_right ε (1 - x)]⟩,
            hIoo y ⟨hy.1, lt_of_lt_of_le hy.2 (by linarith [min_le_left ε (1 - x)])⟩⟩
        · rintro ⟨hx, hnot, ε, hε, hIoo⟩
          exact ⟨hx, fun h => hnot ⟨hx, h⟩, ε, hε, fun y hy => (hIoo y hy).2⟩
      obtain ⟨a, b, ha, hab, hb, hIoo_sub, hlong⟩ :=
        exists_long_open_interval U hU_open (fun _ h => h.1) starts hstarts_eq hstarts_fin (by linarith)
      -- 用 same_slope_measure_lower 推出测度下界
      have hgood_t : ∀ (t : ℝ) (k : ℕ), t ∈ Set.Ioo (0 : ℝ) 1 →
          ((a + (k : ℝ)) / (g : ℝ) < t ∧ t < (b + (k : ℝ)) / (g : ℝ)) →
          Int.fract ((p : ℝ) * t) ∈ G8 → t ∈ G := by
        intro t k ht01 ⟨hkl, hkr⟩ hfr8
        refine ⟨ht01, fun idx => ?_⟩
        by_cases hdvd : p ∣ v idx
        · let j : Fin 8 := e0.symm ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdvd⟩⟩
          have hvj : v idx = p * w j := by
            have := hw_mul j; have heq : (e0 j).val = idx := by simp [j]
            rw [heq] at this; exact this.symm
          rw [hvj]
          have hcalc : ((p * w j : ℕ) : ℝ) * t =
              (w j : ℝ) * Int.fract ((p : ℝ) * t) + ((w j * ⌊(p : ℝ) * t⌋ : ℤ) : ℝ) := by
            rw [Int.fract]; push_cast; ring
          rw [hcalc, rho_add_int]
          exact hfr8.2 (w j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        · let i : Fin 11 := e1.symm ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdvd⟩⟩
          have hvi : v idx = g * d i := by
            have heq : (e1 i).val = idx := by simp [i]
            have := hd_mul i
            dsimp only [v1] at this
            rw [heq] at this
            exact this.symm
          rw [hvi]
          have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
          have hgt1 : a < (g : ℝ) * t - (k : ℝ) := by
            have := (div_lt_iff₀ hgpos).mp hkl; linarith
          have hgt2 : (g : ℝ) * t - (k : ℝ) < b := by
            have := (lt_div_iff₀ hgpos).mp hkr; linarith
          have hxU : (g : ℝ) * t - (k : ℝ) ∈ U := hIoo_sub ⟨hgt1, hgt2⟩
          have hcalc : ((g * d i : ℕ) : ℝ) * t =
              (d i : ℝ) * ((g : ℝ) * t - (k : ℝ)) + (((d i : ℤ) * (k : ℤ) : ℤ) : ℝ) := by
            push_cast; ring
          rw [hcalc, rho_add_int]
          exact hxU.2 i
      have hmeas := same_slope_measure_lower p g hp hg_pos hcop G8 G
        (fun _ h => h.1) hG8_meas (fun _ h => h.1) hG_meas a b ha hab hb hgood_t
      -- 算术收尾：比较 (G8 + min 1 (p*(b-a)) - 1) 与 L
      have hnum : L ≤ MeasureTheory.volume.real G8 + min 1 ((p : ℝ) * (b - a)) - 1 := by
        have hba_pos : 0 < b - a := by linarith
        have hN_pos : (0 : ℝ) < ((starts.ncard + 1 : ℕ) : ℝ) := by positivity
        have hba_ge : (264 : ℝ) / 9500 / ((starts.ncard + 1 : ℕ) : ℝ) ≤ b - a := by
          rw [div_le_iff₀ hN_pos]
          linarith
        dsimp only [L, C] at hCK_lt_p hp_TC ⊢
        split_ifs at hCK_lt_p hp_TC ⊢ with h26
        · have hN_lt : ((starts.ncard + 1 : ℕ) : ℝ) ≤ (p : ℝ) / 26 := by
            have h1 : 9 * starts.ncard ≤ 8 * K + 11 * 2329089562800 :=
              hstarts_card.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hsum_d_le) _)
            have h2 : 26 * K < p := hCK_lt_p
            have h1R : 9 * (starts.ncard : ℝ) ≤ 8 * (K : ℝ) + 11 * 2329089562800 := by exact_mod_cast h1
            have h2R : 26 * (K : ℝ) < (p : ℝ) := by exact_mod_cast h2
            have hpR : (388719926750912329 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h26
            push_cast
            linarith
          have hpba : (6864 : ℝ) / 9500 ≤ (p : ℝ) * (b - a) := by
            have h1 : (264 : ℝ) / 9500 ≤ ((starts.ncard + 1 : ℕ) : ℝ) * (b - a) := by linarith
            calc (6864 : ℝ) / 9500 = 26 * ((264 : ℝ) / 9500) := by norm_num
              _ ≤ 26 * (((starts.ncard + 1 : ℕ) : ℝ) * (b - a)) := by linarith
              _ = (26 * ((starts.ncard + 1 : ℕ) : ℝ)) * (b - a) := by ring
              _ ≤ (p : ℝ) * (b - a) := mul_le_mul_of_nonneg_right (by linarith) hba_pos.le
          have hmin : (6864 : ℝ) / 9500 ≤ min 1 ((p : ℝ) * (b - a)) :=
            le_min (by norm_num) hpba
          linarith
        · have hN_lt : 50000 * ((starts.ncard + 1 : ℕ) : ℝ) ≤ 1933 * (p : ℝ) := by
            have h1 : 9 * starts.ncard ≤ 8 * K + 11 * 2329089562800 :=
              hstarts_card.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hsum_d_le) _)
            have h2 : 23 * K < p := hCK_lt_p
            have h1R : 9 * (starts.ncard : ℝ) ≤ 8 * (K : ℝ) + 11 * 2329089562800 := by exact_mod_cast h1
            have h2R : 23 * (K : ℝ) < (p : ℝ) := by exact_mod_cast h2
            have hpR : (304190593566912163 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
            push_cast
            linarith
          have hpba : (26400 : ℝ) / 36727 ≤ (p : ℝ) * (b - a) := by
            have h1 : (264 : ℝ) / 9500 ≤ ((starts.ncard + 1 : ℕ) : ℝ) * (b - a) := by linarith
            have h2 : (50000 : ℝ) * ((264 : ℝ) / 9500) ≤ (1933 * (p : ℝ)) * (b - a) := by
              calc (50000 : ℝ) * ((264 : ℝ) / 9500)
                  ≤ (50000 : ℝ) * (((starts.ncard + 1 : ℕ) : ℝ) * (b - a)) := by linarith
                _ = (50000 * ((starts.ncard + 1 : ℕ) : ℝ)) * (b - a) := by ring
                _ ≤ (1933 * (p : ℝ)) * (b - a) := mul_le_mul_of_nonneg_right hN_lt hba_pos.le
            linarith
          have hmin : (26400 : ℝ) / 36727 ≤ min 1 ((p : ℝ) * (b - a)) :=
            le_min (by norm_num) hpba
          linarith
      exact (div_le_div_of_nonneg_right hnum hp_pos.le).trans hmeas
  · -- 低秩情况：调用 HeightNineteenLowRankShiftDensity
    have hcov_low : ∀ τ ∈ G8, ∃ l : Fin p, (τ + (l.val : ℝ)) / (p : ℝ) ∈ G := by
      intro τ hτ8
      let z : Fin 11 → ℝ := fun i => (v1 i : ℝ) * τ / (p : ℝ)
      have hdens := Conjectures.LonelyRunner.HeightNineteenLowRankShiftDensity p hp hp_12 u hu_ne hshort z
      let good : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).filter
        (fun l : ZMod p => ∀ i, (1 : ℝ) / 20 < rho (z i + ((l * u i).val : ℝ) / (p : ℝ)))
      have hgood_ne : good.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hdens' : (1 : ℝ) / 2000 < (good.card : ℝ) / (p : ℝ) := hdens
        have : (good.card : ℝ) / (p : ℝ) = 0 := by simp [hemp]
        linarith
      obtain ⟨lZ, hlZ⟩ := hgood_ne
      have hl_ok := (Finset.mem_filter.mp hlZ).2
      let l : Fin p := ⟨lZ.val, ZMod.val_lt lZ⟩
      refine ⟨l, hmem_G τ l hτ8 (fun i => ?_)⟩
      have hdiv : ((p : ℤ)) ∣ ((v1 i : ℤ) * (l.val : ℤ) - ((lZ * u i).val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        dsimp only [l, u]
        rw [mul_comm, sub_self]
      obtain ⟨q0, hq0⟩ := hdiv
      have hq0R : (v1 i : ℝ) * (l.val : ℝ) - ((lZ * u i).val : ℝ) = (p : ℝ) * (q0 : ℝ) := by
        exact_mod_cast hq0
      have hcalc : (v1 i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ)) =
          (z i + ((lZ * u i).val : ℝ) / (p : ℝ)) + (q0 : ℝ) := by
        dsimp only [z]
        field_simp [hp_pos.ne']
        linarith
      rw [hcalc, rho_add_int]
      exact hl_ok i
    have hslice := volume_real_lower_of_shift_cover p hp.pos G G8
      (fun _ h => h.1) hG_meas (fun _ h => h.1) hcov_low
    calc L / (p : ℝ)
        ≤ ((543 : ℝ) / 1900) / (p : ℝ) := div_le_div_of_nonneg_right (by linarith) hp_pos.le
      _ ≤ MeasureTheory.volume.real G8 / (p : ℝ) := div_le_div_of_nonneg_right hG8_vol hp_pos.le
      _ ≤ MeasureTheory.volume.real G := hslice

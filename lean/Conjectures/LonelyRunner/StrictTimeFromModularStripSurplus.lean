import Mathlib
import Conjectures.LonelyRunner.TwelveStripsModuloFourHundredFortyThree

namespace StrictTime443Aux

open MeasureTheory Set

private noncomputable def rho (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

private lemma rho_add_int (x : ℝ) (k : ℤ) : rho (x + (k : ℝ)) = rho x := by
  simp only [rho, Int.fract_add_intCast]

private lemma rho_neg (x : ℝ) : rho (-x) = rho x := by
  by_cases h0 : Int.fract x = 0
  · have hx : x = (⌊x⌋ : ℝ) := by
      have h := Int.fract_add_floor x
      linarith
    have hneg : Int.fract (-x) = 0 := by
      rw [hx, ← Int.cast_neg]
      exact Int.fract_intCast (-⌊x⌋)
    simp only [rho, h0, hneg]
  · have hpos : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm h0)
    have hlt : Int.fract x < 1 := Int.fract_lt_one x
    have hfr : Int.fract (-x) = 1 - Int.fract x := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, ⟨-⌊x⌋ - 1, ?_⟩⟩
      have h := Int.fract_add_floor x
      push_cast
      linarith
    simp only [rho, hfr, sub_sub_cancel, min_comm]

private lemma rho_le_iff_fract_add_le {x r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    rho x ≤ r ↔ Int.fract (x + r) ≤ 2 * r := by
  have hf0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hf1 : Int.fract x < 1 := Int.fract_lt_one x
  have hfl : Int.fract x + (⌊x⌋ : ℝ) = x := Int.fract_add_floor x
  by_cases hsplit : Int.fract x + r < 1
  · have hfr : Int.fract (x + r) = Int.fract x + r := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, hsplit, ⟨⌊x⌋, by linarith⟩⟩
    rw [hfr]
    constructor
    · intro hle
      rcases min_le_iff.mp hle with h1 | h2 <;> linarith
    · intro hle
      exact min_le_of_left_le (by linarith)
  · have hge : 1 ≤ Int.fract x + r := not_lt.mp hsplit
    have hfr : Int.fract (x + r) = Int.fract x + r - 1 := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, ⟨⌊x⌋ + 1, ?_⟩⟩
      push_cast
      linarith
    rw [hfr]
    constructor
    · intro _
      linarith
    · intro _
      exact min_le_of_right_le (by linarith)

private lemma measurable_int_fract : Measurable (Int.fract : ℝ → ℝ) := by
  have hfloor : Measurable (fun x : ℝ => (⌊x⌋ : ℝ)) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp Int.floor_mono.measurable
  have hfun : (Int.fract : ℝ → ℝ) = fun x => x - (⌊x⌋ : ℝ) := funext fun _ => rfl
  rw [hfun]
  exact measurable_id.sub hfloor

private lemma measurable_rho : Measurable rho :=
  measurable_int_fract.min (measurable_const.sub measurable_int_fract)

private lemma volume_fract_le_Ico_unit (c δ : ℝ) (_hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1) :
    volume {z : ℝ | z ∈ Ico c (c + 1) ∧ Int.fract z ≤ δ} ≤ ENNReal.ofReal δ := by
  set m : ℤ := ⌊c⌋
  set α : ℝ := Int.fract c
  have hα0 : 0 ≤ α := Int.fract_nonneg c
  have hα1 : α < 1 := Int.fract_lt_one c
  have hc_eq : c = (m : ℝ) + α := by
    have := Int.fract_add_floor c
    dsimp only [m, α]
    linarith
  have hsub1 : ∀ z, z ∈ Ico ((m : ℝ) + α) ((m : ℝ) + 1) → Int.fract z = z - (m : ℝ) := by
    intro z hz
    rw [Int.fract_eq_iff]
    exact ⟨by linarith [hz.1], by linarith [hz.2], ⟨m, by ring⟩⟩
  have hsub2 : ∀ z, z ∈ Ico ((m : ℝ) + 1) ((m : ℝ) + 1 + α) → Int.fract z = z - ((m : ℝ) + 1) := by
    intro z hz
    rw [Int.fract_eq_iff]
    refine ⟨by linarith [hz.1], by linarith [hz.2], ⟨m + 1, ?_⟩⟩
    push_cast
    ring
  by_cases hδα : δ ≤ α
  · have hcov : {z : ℝ | z ∈ Ico c (c + 1) ∧ Int.fract z ≤ δ} ⊆
        {(m : ℝ) + α} ∪ Icc ((m : ℝ) + 1) ((m : ℝ) + 1 + δ) := by
      intro z ⟨hz, hfz⟩
      by_cases hlt : z < (m : ℝ) + 1
      · left
        have hz1 : z ∈ Ico ((m : ℝ) + α) ((m : ℝ) + 1) := ⟨by linarith [hz.1, hc_eq], hlt⟩
        rw [hsub1 z hz1] at hfz
        show z = (m : ℝ) + α
        linarith [hz.1, hc_eq]
      · right
        have hz2 : z ∈ Ico ((m : ℝ) + 1) ((m : ℝ) + 1 + α) :=
          ⟨not_lt.mp hlt, by linarith [hz.2, hc_eq]⟩
        rw [hsub2 z hz2] at hfz
        exact ⟨hz2.1, by linarith⟩
    calc volume {z : ℝ | z ∈ Ico c (c + 1) ∧ Int.fract z ≤ δ}
        ≤ volume ({(m : ℝ) + α} ∪ Icc ((m : ℝ) + 1) ((m : ℝ) + 1 + δ)) := measure_mono hcov
      _ ≤ volume ({(m : ℝ) + α} : Set ℝ) + volume (Icc ((m : ℝ) + 1) ((m : ℝ) + 1 + δ)) :=
          measure_union_le _ _
      _ = 0 + ENNReal.ofReal (((m : ℝ) + 1 + δ) - ((m : ℝ) + 1)) := by
          rw [Real.volume_singleton, Real.volume_Icc]
      _ = ENNReal.ofReal δ := by
          rw [zero_add]
          congr 1
          ring
  · have hαδ : α < δ := not_le.mp hδα
    have hcov : {z : ℝ | z ∈ Ico c (c + 1) ∧ Int.fract z ≤ δ} ⊆
        Icc ((m : ℝ) + α) ((m : ℝ) + δ) ∪ Ico ((m : ℝ) + 1) ((m : ℝ) + 1 + α) := by
      intro z ⟨hz, hfz⟩
      by_cases hlt : z < (m : ℝ) + 1
      · left
        have hz1 : z ∈ Ico ((m : ℝ) + α) ((m : ℝ) + 1) := ⟨by linarith [hz.1, hc_eq], hlt⟩
        rw [hsub1 z hz1] at hfz
        exact ⟨hz1.1, by linarith⟩
      · right
        exact ⟨not_lt.mp hlt, by linarith [hz.2, hc_eq]⟩
    calc volume {z : ℝ | z ∈ Ico c (c + 1) ∧ Int.fract z ≤ δ}
        ≤ volume (Icc ((m : ℝ) + α) ((m : ℝ) + δ) ∪ Ico ((m : ℝ) + 1) ((m : ℝ) + 1 + α)) :=
          measure_mono hcov
      _ ≤ volume (Icc ((m : ℝ) + α) ((m : ℝ) + δ)) +
          volume (Ico ((m : ℝ) + 1) ((m : ℝ) + 1 + α)) := measure_union_le _ _
      _ = ENNReal.ofReal (δ - α) + ENNReal.ofReal α := by
          rw [Real.volume_Icc, Real.volume_Ico]
          ring_nf
      _ = ENNReal.ofReal ((δ - α) + α) := (ENNReal.ofReal_add (by linarith) hα0).symm
      _ = ENNReal.ofReal δ := by ring_nf

private lemma volume_fract_le_nat (c δ : ℝ) (n : ℕ) (hn : 0 < n) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    volume {y : ℝ | y ∈ Ioo (0 : ℝ) 1 ∧ Int.fract (c + (n : ℝ) * y) ≤ δ} ≤ ENNReal.ofReal δ := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let T : Set ℝ := {z : ℝ | z ∈ Ioo c (c + (n : ℝ)) ∧ Int.fract z ≤ δ}
  have hpre : {y : ℝ | y ∈ Ioo (0 : ℝ) 1 ∧ Int.fract (c + (n : ℝ) * y) ≤ δ} =
      (fun y : ℝ => (n : ℝ) * y) ⁻¹' ((fun z : ℝ => c + z) ⁻¹' T) := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, mem_Ioo, T]
    constructor
    · rintro ⟨⟨h0, h1⟩, hf⟩
      exact ⟨⟨by nlinarith, by nlinarith⟩, hf⟩
    · rintro ⟨⟨h0, h1⟩, hf⟩
      exact ⟨⟨by nlinarith, by nlinarith⟩, hf⟩
  have hvol_scale : volume {y : ℝ | y ∈ Ioo (0 : ℝ) 1 ∧ Int.fract (c + (n : ℝ) * y) ≤ δ} =
      ENNReal.ofReal |(n : ℝ)⁻¹| * volume T := by
    rw [hpre, Real.volume_preimage_mul_left hnR.ne', measure_preimage_add]
  have hcov : T ⊆ ⋃ j ∈ Finset.range n,
      {z : ℝ | z ∈ Ico (c + (j : ℝ)) (c + (j : ℝ) + 1) ∧ Int.fract z ≤ δ} := by
    intro z ⟨⟨hlo, hhi⟩, hf⟩
    have hnn : 0 ≤ z - c := by linarith
    set j : ℕ := ⌊z - c⌋₊
    have hj_lt : j < n := by
      have h1 : (j : ℝ) ≤ z - c := Nat.floor_le hnn
      have h2 : (j : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast h2
    refine mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
    have hj1 : (j : ℝ) ≤ z - c := Nat.floor_le hnn
    have hj2 : z - c < (j : ℝ) + 1 := Nat.lt_floor_add_one (z - c)
    exact ⟨⟨by linarith, by linarith⟩, hf⟩
  have hpiece : ∀ j : ℕ,
      volume {z : ℝ | z ∈ Ico (c + (j : ℝ)) (c + (j : ℝ) + 1) ∧ Int.fract z ≤ δ} ≤
        ENNReal.ofReal δ := by
    intro j
    exact volume_fract_le_Ico_unit (c + (j : ℝ)) δ hδ0 hδ1
  have hT_le : volume T ≤ (n : ENNReal) * ENNReal.ofReal δ := by
    calc volume T
        ≤ volume (⋃ j ∈ Finset.range n,
            {z : ℝ | z ∈ Ico (c + (j : ℝ)) (c + (j : ℝ) + 1) ∧ Int.fract z ≤ δ}) :=
          measure_mono hcov
      _ ≤ ∑ j ∈ Finset.range n,
            volume {z : ℝ | z ∈ Ico (c + (j : ℝ)) (c + (j : ℝ) + 1) ∧ Int.fract z ≤ δ} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ Finset.range n, ENNReal.ofReal δ :=
          Finset.sum_le_sum fun j _ => hpiece j
      _ = (n : ENNReal) * ENNReal.ofReal δ := by simp
  rw [hvol_scale, abs_of_pos (inv_pos.mpr hnR)]
  calc ENNReal.ofReal (n : ℝ)⁻¹ * volume T
      ≤ ENNReal.ofReal (n : ℝ)⁻¹ * ((n : ENNReal) * ENNReal.ofReal δ) := by
        gcongr
    _ = (ENNReal.ofReal (n : ℝ)⁻¹ * ENNReal.ofReal (n : ℝ)) * ENNReal.ofReal δ := by
        rw [ENNReal.ofReal_natCast, mul_assoc]
    _ = ENNReal.ofReal ((n : ℝ)⁻¹ * (n : ℝ)) * ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hnR.le)]
    _ = ENNReal.ofReal δ := by
        rw [inv_mul_cancel₀ hnR.ne', ENNReal.ofReal_one, one_mul]

private lemma volume_fract_le (c δ : ℝ) (k : ℤ) (hk : k ≠ 0) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    volume {y : ℝ | y ∈ Ioo (0 : ℝ) 1 ∧ Int.fract (c + (k : ℝ) * y) ≤ δ} ≤ ENNReal.ofReal δ := by
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · have hnat_pos : 0 < (-k).toNat := by omega
    have hcast : (((-k).toNat : ℕ) : ℝ) = -(k : ℝ) := by
      have h1 : (((-k).toNat : ℕ) : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h1
    let S : Set ℝ := {y : ℝ | y ∈ Ioo (0 : ℝ) 1 ∧ Int.fract (c + (k : ℝ) * y) ≤ δ}
    let S' : Set ℝ := {y : ℝ | y ∈ Ioo (0 : ℝ) 1 ∧ Int.fract ((c + (k : ℝ)) + (((-k).toNat : ℕ) : ℝ) * y) ≤ δ}
    have hpre : S = (fun y : ℝ => (-1 : ℝ) * y) ⁻¹' ((fun z : ℝ => (1 : ℝ) + z) ⁻¹' S') := by
      ext y
      simp only [S, S', mem_preimage, mem_ofPred_eq, mem_Ioo]
      have heq : (c + (k : ℝ)) + (((-k).toNat : ℕ) : ℝ) * (1 + (-1 : ℝ) * y) = c + (k : ℝ) * y := by
        rw [hcast]; ring
      rw [heq]
      constructor
      · rintro ⟨⟨h0, h1⟩, hf⟩; exact ⟨⟨by linarith, by linarith⟩, hf⟩
      · rintro ⟨⟨h0, h1⟩, hf⟩; exact ⟨⟨by linarith, by linarith⟩, hf⟩
    have hvol : volume S = volume S' := by
      rw [hpre, Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0), measure_preimage_add]
      norm_num
    rw [show {y : ℝ | y ∈ Ioo (0 : ℝ) 1 ∧ Int.fract (c + (k : ℝ) * y) ≤ δ} = S from rfl, hvol]
    exact volume_fract_le_nat (c + (k : ℝ)) δ (-k).toNat hnat_pos hδ0 hδ1
  · have hnat_pos : 0 < k.toNat := by omega
    have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      have h1 : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h1
    simpa [hcast] using volume_fract_le_nat c δ k.toNat hnat_pos hδ0 hδ1

private lemma volume_rho_le (c r : ℝ) (k : ℤ) (hk : k ≠ 0) (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    volume {y : ℝ | y ∈ Ioo (0 : ℝ) 1 ∧ rho (c + (k : ℝ) * y) ≤ r} ≤ ENNReal.ofReal (2 * r) := by
  have heq : {y : ℝ | y ∈ Ioo (0 : ℝ) 1 ∧ rho (c + (k : ℝ) * y) ≤ r} =
      {y : ℝ | y ∈ Ioo (0 : ℝ) 1 ∧ Int.fract ((c + r) + (k : ℝ) * y) ≤ 2 * r} := by
    ext y
    simp only [mem_ofPred_eq]
    have hadd : (c + r) + (k : ℝ) * y = (c + (k : ℝ) * y) + r := by ring
    rw [hadd, rho_le_iff_fract_add_le hr0 hr1]
  rw [heq]
  exact volume_fract_le (c + r) (2 * r) k hk (by linarith) (by linarith)

private lemma main_normalized
    (d : Fin 12 → ZMod 443) (h : ℕ)
    (hd0 : ∀ i, d i ≠ 0)
    (hsurplus : ∀ s : Fin 12 → ZMod 443,
      h ≤ (Finset.univ.filter (fun x : ZMod 443 =>
        ∀ i, 43 ≤ (d i * x - s i).val)).card)
    (u : ZMod 443) (v : Fin 12 → ℤ) (b : Fin 8 → ℤ)
    (hu : IsUnit u) (hb0 : ∀ j, b j ≠ 0) (hv0 : ∀ i, v i ≠ 0)
    (hv_mod : ∀ i, (v i : ZMod 443) = u * d i)
    (θ : Fin 12 → ℝ) (φ : Fin 8 → ℝ) (r : ℝ)
    (hr0 : 0 < r) (hr44 : 886 * r ≤ 44) :
    ((h : ℝ) * (1 - 16 * r) - 12 * max 0 (886 * r - 43)) / 443 ≤
      volume.real {t : ℝ | t ∈ Ioo (0 : ℝ) 1 ∧
        (∀ i, r < rho (θ i + (v i : ℝ) * t)) ∧
        (∀ j, r < rho (φ j + 443 * (b j : ℝ) * t))} := by
  have : Fact (Nat.Prime 443) := ⟨by norm_num⟩
  have hr_half : r < 1 / 2 := by linarith
  set ε : ℝ := max 0 (886 * r - 43)
  have hε0 : 0 ≤ ε := le_max_left 0 _
  have hε1 : ε ≤ 1 := max_le (by norm_num) (by linarith)
  let Good : Set ℝ := {t : ℝ | t ∈ Ioo (0 : ℝ) 1 ∧
    (∀ i, r < rho (θ i + (v i : ℝ) * t)) ∧
    (∀ j, r < rho (φ j + 443 * (b j : ℝ) * t))}
  have hGood_meas : MeasurableSet Good := by
    have h1 : MeasurableSet (Ioo (0 : ℝ) 1) := measurableSet_Ioo
    have h2 : MeasurableSet {t : ℝ | ∀ i : Fin 12, r < rho (θ i + (v i : ℝ) * t)} := by
      have : {t : ℝ | ∀ i : Fin 12, r < rho (θ i + (v i : ℝ) * t)} =
          ⋂ i : Fin 12, (fun t => rho (θ i + (v i : ℝ) * t)) ⁻¹' Ioi r := by
        ext t; simp
      rw [this]
      refine MeasurableSet.iInter fun i => measurableSet_Ioi.preimage ?_
      exact measurable_rho.comp (measurable_const.add (measurable_const.mul measurable_id))
    have h3 : MeasurableSet {t : ℝ | ∀ j : Fin 8, r < rho (φ j + 443 * (b j : ℝ) * t)} := by
      have : {t : ℝ | ∀ j : Fin 8, r < rho (φ j + 443 * (b j : ℝ) * t)} =
          ⋂ j : Fin 8, (fun t => rho (φ j + 443 * (b j : ℝ) * t)) ⁻¹' Ioi r := by
        ext t; simp
      rw [this]
      refine MeasurableSet.iInter fun j => measurableSet_Ioi.preimage ?_
      exact measurable_rho.comp (measurable_const.add (measurable_const.mul measurable_id))
    exact h1.inter (h2.inter h3)
  let Slice : ZMod 443 → Set ℝ := fun x =>
    Good ∩ Ioo ((x.val : ℝ) / 443) (((x.val : ℝ) + 1) / 443)
  let Piece : ZMod 443 → Set ℝ := fun x =>
    {y : ℝ | y ∈ Ioo (0 : ℝ) 1 ∧ ((x.val : ℝ) + y) / 443 ∈ Good}
  have hSlice_meas : ∀ x : ZMod 443, MeasurableSet (Slice x) := fun x =>
    hGood_meas.inter measurableSet_Ioo
  have hPiece_eq : ∀ x : ZMod 443,
      Piece x = (fun y : ℝ => (1 / 443 : ℝ) * y) ⁻¹'
        ((fun z : ℝ => (x.val : ℝ) / 443 + z) ⁻¹' Slice x) := by
    intro x
    ext y
    simp only [Piece, Slice, mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_Ioo]
    have hlin : (x.val : ℝ) / 443 + (1 / 443 : ℝ) * y = ((x.val : ℝ) + y) / 443 := by ring
    rw [hlin]
    constructor
    · rintro ⟨⟨h0, h1⟩, hG⟩
      exact ⟨hG, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨hG, ⟨h0, h1⟩⟩
      exact ⟨⟨by linarith, by linarith⟩, hG⟩
  have hPiece_meas : ∀ x : ZMod 443, MeasurableSet (Piece x) := fun x => by
    rw [hPiece_eq x]
    exact (hSlice_meas x).preimage
      ((measurable_const.add measurable_id).comp (measurable_const.mul measurable_id))
  have hPiece_vol : ∀ x : ZMod 443, volume (Piece x) = ENNReal.ofReal 443 * volume (Slice x) := by
    intro x
    rw [hPiece_eq x, Real.volume_preimage_mul_left (by norm_num : (1 / 443 : ℝ) ≠ 0),
      measure_preimage_add]
    have h443 : |(1 / 443 : ℝ)⁻¹| = 443 := by norm_num
    rw [h443]
  have hSlice_disj : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod 443)) Slice := by
    intro x₁ _ x₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro t ht1 ht2
    have hval_ne : x₁.val ≠ x₂.val := fun h => hne (ZMod.val_injective 443 h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have : (x₁.val : ℝ) + 1 ≤ (x₂.val : ℝ) := by exact_mod_cast hlt
      linarith [ht1.2.2, ht2.2.1]
    · have : (x₂.val : ℝ) + 1 ≤ (x₁.val : ℝ) := by exact_mod_cast hgt
      linarith [ht2.2.2, ht1.2.1]
  have hSum_Piece_le : ∑ x : ZMod 443, volume (Piece x) ≤ ENNReal.ofReal 443 * volume Good := by
    have hsub : (⋃ x ∈ (Finset.univ : Finset (ZMod 443)), Slice x) ⊆ Good := by
      intro t ht
      rcases mem_iUnion₂.mp ht with ⟨x, _, hx⟩
      exact hx.1
    have hsum_slice : ∑ x : ZMod 443, volume (Slice x) ≤ volume Good := by
      rw [← measure_biUnion_finset hSlice_disj (fun x _ => hSlice_meas x)]
      exact measure_mono hsub
    calc ∑ x : ZMod 443, volume (Piece x)
        = ∑ x : ZMod 443, ENNReal.ofReal 443 * volume (Slice x) := by
          refine Finset.sum_congr rfl fun x _ => hPiece_vol x
      _ = ENNReal.ofReal 443 * ∑ x : ZMod 443, volume (Slice x) := (Finset.mul_sum _ _ _).symm
      _ ≤ ENNReal.ofReal 443 * volume Good := by gcongr
  let Bad_fast : Fin 8 → Set ℝ := fun j =>
    {y : ℝ | y ∈ Ioo (0 : ℝ) 1 ∧ rho (φ j + (b j : ℝ) * y) ≤ r}
  let G_fast : Set ℝ := {y : ℝ | y ∈ Ioo (0 : ℝ) 1 ∧ ∀ j : Fin 8, r < rho (φ j + (b j : ℝ) * y)}
  have hG_fast_meas : MeasurableSet G_fast := by
    have h1 : MeasurableSet {y : ℝ | ∀ j : Fin 8, r < rho (φ j + (b j : ℝ) * y)} := by
      have : {y : ℝ | ∀ j : Fin 8, r < rho (φ j + (b j : ℝ) * y)} =
          ⋂ j : Fin 8, (fun y => rho (φ j + (b j : ℝ) * y)) ⁻¹' Ioi r := by
        ext y; simp
      rw [this]
      refine MeasurableSet.iInter fun j => measurableSet_Ioi.preimage ?_
      exact measurable_rho.comp (measurable_const.add (measurable_const.mul measurable_id))
    exact measurableSet_Ioo.inter h1
  have hG_fast_cov : Ioo (0 : ℝ) 1 ⊆ G_fast ∪ ⋃ j ∈ (Finset.univ : Finset (Fin 8)), Bad_fast j := by
    intro y hy
    by_cases hall : ∀ j : Fin 8, r < rho (φ j + (b j : ℝ) * y)
    · exact Or.inl ⟨hy, hall⟩
    · push Not at hall
      rcases hall with ⟨j, hj⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, ⟨hy, hj⟩⟩)
  have hG_fast_lower : (1 : ENNReal) ≤ volume G_fast + ENNReal.ofReal (16 * r) := by
    have h1 : (1 : ENNReal) = volume (Ioo (0 : ℝ) 1) := by
      rw [Real.volume_Ioo]; norm_num
    rw [h1]
    calc volume (Ioo (0 : ℝ) 1)
        ≤ volume (G_fast ∪ ⋃ j ∈ (Finset.univ : Finset (Fin 8)), Bad_fast j) :=
          measure_mono hG_fast_cov
      _ ≤ volume G_fast + volume (⋃ j ∈ (Finset.univ : Finset (Fin 8)), Bad_fast j) :=
          measure_union_le _ _
      _ ≤ volume G_fast + ∑ j : Fin 8, volume (Bad_fast j) := by
          gcongr
          exact measure_biUnion_finset_le _ _
      _ ≤ volume G_fast + ∑ _j : Fin 8, ENNReal.ofReal (2 * r) := by
          gcongr with j _
          exact volume_rho_le (φ j) r (b j) (hb0 j) hr0 hr_half
      _ = volume G_fast + ENNReal.ofReal (16 * r) := by
          congr 1
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (8 : ℕ))]
          norm_num
          ring_nf
  let β : Fin 12 → ℝ → ℝ := fun i y => 443 * (θ i + r) + (v i : ℝ) * y
  let Bad_slow : Fin 12 → Set ℝ := fun i =>
    {y : ℝ | y ∈ Ioo (0 : ℝ) 1 ∧ Int.fract (β i y) ≤ ε}
  let Zero_f : Set ℝ := ⋃ i : Fin 12, {y : ℝ | y ∈ Ioo (0 : ℝ) 1 ∧ Int.fract (β i y) = 0}
  have hBad_slow_meas : ∀ i : Fin 12, MeasurableSet (Bad_slow i) := fun i => by
    have hβ : Measurable (β i) := measurable_const.add (measurable_const.mul measurable_id)
    have hset : Bad_slow i = Ioo (0 : ℝ) 1 ∩ (fun y => Int.fract (β i y)) ⁻¹' Iic ε := by
      ext y; simp [Bad_slow]
    rw [hset]
    exact measurableSet_Ioo.inter (measurableSet_Iic.preimage (measurable_int_fract.comp hβ))
  have hZero_null : volume Zero_f = 0 := by
    have hle : volume Zero_f ≤ ∑ i : Fin 12,
        volume {y : ℝ | y ∈ Ioo (0 : ℝ) 1 ∧ Int.fract (β i y) = 0} := by
      have : Zero_f = ⋃ i ∈ (Finset.univ : Finset (Fin 12)),
          {y : ℝ | y ∈ Ioo (0 : ℝ) 1 ∧ Int.fract (β i y) = 0} := by
        ext y; simp [Zero_f]
      rw [this]
      exact measure_biUnion_finset_le _ _
    have hzero : ∀ i : Fin 12,
        volume {y : ℝ | y ∈ Ioo (0 : ℝ) 1 ∧ Int.fract (β i y) = 0} = 0 := by
      intro i
      have hsub : {y : ℝ | y ∈ Ioo (0 : ℝ) 1 ∧ Int.fract (β i y) = 0} ⊆
          {y : ℝ | y ∈ Ioo (0 : ℝ) 1 ∧ Int.fract (β i y) ≤ 0} := fun y hy => ⟨hy.1, hy.2.le⟩
      have hle0 := (measure_mono hsub).trans
        (volume_fract_le (443 * (θ i + r)) 0 (v i) (hv0 i) le_rfl zero_le_one)
      rw [ENNReal.ofReal_zero] at hle0
      exact le_antisymm hle0 zero_le
    have hsum0 : ∑ i : Fin 12,
        volume {y : ℝ | y ∈ Ioo (0 : ℝ) 1 ∧ Int.fract (β i y) = 0} = 0 := by
      simp only [hzero, Finset.sum_const_zero]
    exact le_antisymm (hle.trans hsum0.le) zero_le
  have hBad_slow_vol : ∀ i : Fin 12, volume (Bad_slow i) ≤ ENNReal.ofReal ε := fun i =>
    volume_fract_le (443 * (θ i + r)) ε (v i) (hv0 i) hε0 hε1
  have hu_ne : u ≠ 0 := hu.ne_zero
  -- Fiberwise counting inequality for every y ∈ G_fast \ Zero_f
  have hpt : ∀ y ∈ G_fast \ Zero_f,
      (h : ENNReal) ≤
        (∑ x : ZMod 443, (Piece x).indicator (1 : ℝ → ENNReal) y) +
        (∑ i : Fin 12, (Bad_slow i).indicator (1 : ℝ → ENNReal) y) := by
    intro y ⟨⟨hy01, hfast⟩, hnotzero⟩
    have hnz : ∀ i : Fin 12, 0 < Int.fract (β i y) := by
      intro i
      have hne0 : Int.fract (β i y) ≠ 0 := fun heq =>
        hnotzero (mem_iUnion.mpr ⟨i, ⟨hy01, heq⟩⟩)
      exact lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hne0)
    let m : Fin 12 → ℤ := fun i => ⌊β i y⌋
    let s : Fin 12 → ZMod 443 := fun i => -((m i : ℤ) : ZMod 443)
    let S_mod : Finset (ZMod 443) :=
      Finset.univ.filter (fun x' : ZMod 443 => ∀ i : Fin 12, 43 ≤ (d i * x' - s i).val)
    let S_x : Finset (ZMod 443) :=
      Finset.univ.filter (fun x : ZMod 443 => ∀ i : Fin 12, 43 ≤ (d i * (u * x) - s i).val)
    have hcard_eq : S_x.card = S_mod.card := by
      refine Finset.card_bij (fun x _ => u * x) ?_ ?_ ?_
      · intro x hx
        simp only [S_x, S_mod, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx
      · intro x₁ _ x₂ _ heq
        exact mul_left_cancel₀ hu_ne heq
      · intro x' hx'
        refine ⟨u⁻¹ * x', ?_, ?_⟩
        · simp only [S_x, S_mod, Finset.mem_filter, Finset.mem_univ, true_and] at hx' ⊢
          simpa [mul_inv_cancel_left₀ hu_ne] using hx'
        · exact mul_inv_cancel_left₀ hu_ne x'
    let Good_x : Finset (ZMod 443) := Finset.univ.filter (fun x : ZMod 443 => y ∈ Piece x)
    let Bad_i : Finset (Fin 12) := Finset.univ.filter (fun i : Fin 12 => y ∈ Bad_slow i)
    let x_bad : Fin 12 → ZMod 443 := fun i => (u * d i)⁻¹ * (s i + 43)
    have hsub : S_x ⊆ Good_x ∪ Bad_i.image x_bad := by
      intro x hx
      by_cases hxG : x ∈ Good_x
      · exact Finset.mem_union_left _ hxG
      · apply Finset.mem_union_right
        have hnotP : y ∉ Piece x := by
          intro hP
          exact hxG (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hP⟩)
        set tx : ℝ := ((x.val : ℝ) + y) / 443
        have htx01 : tx ∈ Ioo (0 : ℝ) 1 := by
          have hxlt : (x.val : ℝ) < 443 := by exact_mod_cast ZMod.val_lt x
          have hxnn : (0 : ℝ) ≤ (x.val : ℝ) := Nat.cast_nonneg _
          have hxle : (x.val : ℝ) ≤ 442 := by
            have : x.val ≤ 442 := Nat.le_pred_of_lt (ZMod.val_lt x)
            exact_mod_cast this
          exact ⟨by dsimp only [tx]; linarith [hy01.1], by dsimp only [tx]; linarith [hy01.2]⟩
        have htx_fast : ∀ j : Fin 8, r < rho (φ j + 443 * (b j : ℝ) * tx) := by
          intro j
          have heq : φ j + 443 * (b j : ℝ) * tx =
              (φ j + (b j : ℝ) * y) + (((b j) * (x.val : ℤ) : ℤ) : ℝ) := by
            dsimp only [tx]
            push_cast
            ring
          rw [heq, rho_add_int]
          exact hfast j
        have hex_slow : ∃ i : Fin 12, ¬ (r < rho (θ i + (v i : ℝ) * tx)) := by
          by_contra hall
          push Not at hall
          exact hnotP ⟨hy01, ⟨htx01, hall, htx_fast⟩⟩
        rcases hex_slow with ⟨i, hi_fail⟩
        have hx_mod : 43 ≤ (d i * (u * x) - s i).val :=
          (Finset.mem_filter.mp hx).2 i
        set z : ℕ := (d i * (u * x) - s i).val
        have hz_lt : z < 443 := ZMod.val_lt _
        have hmod_eq : d i * (u * x) - s i = (((v i * (x.val : ℤ) + m i : ℤ)) : ZMod 443) := by
          have h1 : d i * (u * x) = (v i : ZMod 443) * x := by
            rw [hv_mod i]; ring
          rw [h1]
          dsimp only [s]
          push_cast
          rw [ZMod.natCast_zmod_val, sub_neg_eq_add]
        have hcast_eq : (((v i * (x.val : ℤ) + m i : ℤ)) : ZMod 443) = ((z : ℤ) : ZMod 443) := by
          rw [← hmod_eq, Int.cast_natCast]
          exact (ZMod.natCast_zmod_val _).symm
        have hdvd : (443 : ℤ) ∣ (v i * (x.val : ℤ) + m i) - (z : ℤ) := by
          have hsub_dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub (z : ℤ)
            (v i * (x.val : ℤ) + m i) 443).mp hcast_eq.symm
          exact hsub_dvd
        rcases hdvd with ⟨q, hq⟩
        have hqR : (v i : ℝ) * (x.val : ℝ) + (m i : ℝ) - 443 * (q : ℝ) = (z : ℝ) := by
          have hqR' : ((v i * (x.val : ℤ) + m i) - (z : ℤ) : ℝ) = ((443 * q : ℤ) : ℝ) := by
            exact_mod_cast hq
          push_cast at hqR'
          linarith
        set fi : ℝ := Int.fract (β i y)
        have hfi_pos : 0 < fi := hnz i
        have hfi_lt1 : fi < 1 := Int.fract_lt_one _
        have hfl_eq : fi + (m i : ℝ) = β i y := Int.fract_add_floor (β i y)
        have hkey_eq : θ i + (v i : ℝ) * tx - (q : ℝ) = ((z : ℝ) + fi) / 443 - r := by
          have h443 : 443 * (θ i + (v i : ℝ) * tx + r - (q : ℝ)) = (z : ℝ) + fi := by
            dsimp only [tx]
            have hβ_def : β i y = 443 * (θ i + r) + (v i : ℝ) * y := rfl
            linarith [hfl_eq, hqR, hβ_def]
          linarith
        have hnot_gt : ¬ (886 * r < (z : ℝ) + fi) := by
          intro hgt
          have hz_le442 : (z : ℝ) ≤ 442 := by
            have : z ≤ 442 := Nat.le_pred_of_lt hz_lt
            exact_mod_cast this
          set w : ℝ := ((z : ℝ) + fi) / 443 - r
          have hw_gt_r : r < w := by dsimp only [w]; linarith
          have hw_lt_1r : w < 1 - r := by dsimp only [w]; linarith
          have hfr_w : Int.fract (θ i + (v i : ℝ) * tx) = w := by
            have h1 : θ i + (v i : ℝ) * tx = w + (q : ℝ) := by
              linarith [hkey_eq]
            rw [h1, Int.fract_add_intCast, Int.fract_eq_self]
            exact ⟨by linarith, by linarith⟩
          have hrho_gt : r < rho (θ i + (v i : ℝ) * tx) := by
            rw [rho, hfr_w, lt_min_iff]
            exact ⟨hw_gt_r, by linarith⟩
          exact hi_fail hrho_gt
        have hz_eq43 : z = 43 := by
          by_contra hne43
          have hz44 : 44 ≤ z := by omega
          have hz44R : (44 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz44
          exact hnot_gt (by linarith)
        have hfi_le : fi ≤ ε := by
          have hz43R : (z : ℝ) = 43 := by exact_mod_cast hz_eq43
          have hle1 : fi ≤ 886 * r - 43 := by linarith [not_lt.mp hnot_gt, hz43R]
          exact hle1.trans (le_max_right 0 _)
        have hi_bad : i ∈ Bad_i := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨hy01, hfi_le⟩⟩
        have hx_eq : x = x_bad i := by
          have hzm : d i * (u * x) - s i = (43 : ZMod 443) := by
            have h1 : ((z : ℕ) : ZMod 443) = d i * (u * x) - s i := ZMod.natCast_zmod_val _
            rw [← h1, hz_eq43]
            norm_num
          have hmul : (u * d i) * x = s i + 43 := by
            have h2 : d i * (u * x) = 43 + s i := eq_add_of_sub_eq hzm
            rw [mul_comm u (d i), mul_assoc, h2, add_comm]
          have hud_ne : u * d i ≠ 0 := mul_ne_zero hu_ne (hd0 i)
          dsimp only [x_bad]
          rw [← hmul, inv_mul_cancel_left₀ hud_ne]
        exact Finset.mem_image.mpr ⟨i, hi_bad, hx_eq.symm⟩
    have hnat : h ≤ Good_x.card + Bad_i.card := by
      calc h ≤ S_mod.card := hsurplus s
        _ = S_x.card := hcard_eq.symm
        _ ≤ (Good_x ∪ Bad_i.image x_bad).card := Finset.card_le_card hsub
        _ ≤ Good_x.card + (Bad_i.image x_bad).card := Finset.card_union_le _ _
        _ ≤ Good_x.card + Bad_i.card := Nat.add_le_add_left Finset.card_image_le _
    have hsum_G : (Good_x.card : ENNReal) =
        ∑ x : ZMod 443, (Piece x).indicator (1 : ℝ → ENNReal) y := by
      have h1 : ∀ x : ZMod 443,
          (Piece x).indicator (1 : ℝ → ENNReal) y = if y ∈ Piece x then (1 : ENNReal) else 0 := by
        intro x; simp [Set.indicator]
      simp_rw [h1, Finset.sum_boole, Good_x]
    have hsum_B : (Bad_i.card : ENNReal) =
        ∑ i : Fin 12, (Bad_slow i).indicator (1 : ℝ → ENNReal) y := by
      have h1 : ∀ i : Fin 12,
          (Bad_slow i).indicator (1 : ℝ → ENNReal) y = if y ∈ Bad_slow i then (1 : ENNReal) else 0 := by
        intro i; simp [Set.indicator]
      simp_rw [h1, Finset.sum_boole, Bad_i]
    rw [← hsum_G, ← hsum_B, ← Nat.cast_add]
    exact_mod_cast hnat
  -- Integrate the pointwise ENNReal inequality over G_fast \ Zero_f
  have hZero_meas : MeasurableSet Zero_f := by
    refine MeasurableSet.iUnion fun i => ?_
    have hβ : Measurable (β i) := measurable_const.add (measurable_const.mul measurable_id)
    have hset : {y : ℝ | y ∈ Ioo (0 : ℝ) 1 ∧ Int.fract (β i y) = 0} =
        Ioo (0 : ℝ) 1 ∩ (fun y => Int.fract (β i y)) ⁻¹' {(0 : ℝ)} := by
      ext y; simp
    rw [hset]
    exact measurableSet_Ioo.inter ((measurableSet_singleton 0).preimage (measurable_int_fract.comp hβ))
  let S_dom : Set ℝ := G_fast \ Zero_f
  have hS_dom_meas : MeasurableSet S_dom := hG_fast_meas.diff hZero_meas
  have hS_dom_vol : volume S_dom = volume G_fast := measure_sdiff_null hZero_null
  have hm_piece : ∀ x : ZMod 443, Measurable ((Piece x).indicator (1 : ℝ → ENNReal)) := fun x =>
    measurable_const.indicator (hPiece_meas x)
  have hm_bad : ∀ i : Fin 12, Measurable ((Bad_slow i).indicator (1 : ℝ → ENNReal)) := fun i =>
    measurable_const.indicator (hBad_slow_meas i)
  have hm_sumP : Measurable (fun y => ∑ x : ZMod 443, (Piece x).indicator (1 : ℝ → ENNReal) y) :=
    Finset.measurable_sum _ fun x _ => hm_piece x
  have hlint_ineq : (h : ENNReal) * volume G_fast ≤
      ENNReal.ofReal 443 * volume Good + ENNReal.ofReal (12 * ε) := by
    calc (h : ENNReal) * volume G_fast
        = (h : ENNReal) * volume S_dom := by rw [hS_dom_vol]
      _ = ∫⁻ _y in S_dom, (h : ENNReal) := (setLIntegral_const S_dom (h : ENNReal)).symm
      _ ≤ ∫⁻ y in S_dom,
            ((∑ x : ZMod 443, (Piece x).indicator (1 : ℝ → ENNReal) y) +
             (∑ i : Fin 12, (Bad_slow i).indicator (1 : ℝ → ENNReal) y)) := by
          refine setLIntegral_mono_ae' hS_dom_meas (Filter.Eventually.of_forall fun y hy => ?_)
          exact hpt y hy
      _ ≤ ∫⁻ y,
            ((∑ x : ZMod 443, (Piece x).indicator (1 : ℝ → ENNReal) y) +
             (∑ i : Fin 12, (Bad_slow i).indicator (1 : ℝ → ENNReal) y)) :=
          setLIntegral_le_lintegral _ _
      _ = (∫⁻ y, ∑ x : ZMod 443, (Piece x).indicator (1 : ℝ → ENNReal) y) +
          (∫⁻ y, ∑ i : Fin 12, (Bad_slow i).indicator (1 : ℝ → ENNReal) y) :=
          lintegral_add_left hm_sumP _
      _ = (∑ x : ZMod 443, ∫⁻ y, (Piece x).indicator (1 : ℝ → ENNReal) y) +
          (∑ i : Fin 12, ∫⁻ y, (Bad_slow i).indicator (1 : ℝ → ENNReal) y) := by
          rw [lintegral_finsetSum _ (fun x _ => hm_piece x),
            lintegral_finsetSum _ (fun i _ => hm_bad i)]
      _ = (∑ x : ZMod 443, volume (Piece x)) + (∑ i : Fin 12, volume (Bad_slow i)) := by
          congr 1
          · exact Finset.sum_congr rfl fun x _ => lintegral_indicator_one (hPiece_meas x)
          · exact Finset.sum_congr rfl fun i _ => lintegral_indicator_one (hBad_slow_meas i)
      _ ≤ ENNReal.ofReal 443 * volume Good + ∑ _i : Fin 12, ENNReal.ofReal ε := by
          gcongr with i _
          exact hBad_slow_vol i
      _ = ENNReal.ofReal 443 * volume Good + ENNReal.ofReal (12 * ε) := by
          congr 1
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (12 : ℕ))]
          norm_num
  -- Convert the two ENNReal inequalities to ℝ
  have hG_fast_fin : volume G_fast ≠ ⊤ := by
    have hle : volume G_fast ≤ volume (Ioo (0 : ℝ) 1) := measure_mono fun y hy => hy.1
    rw [Real.volume_Ioo] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hGood_fin : volume Good ≠ ⊤ := by
    have hle : volume Good ≤ volume (Ioo (0 : ℝ) 1) := measure_mono fun t ht => ht.1
    rw [Real.volume_Ioo] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hG_fast_real : 1 - 16 * r ≤ volume.real G_fast := by
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hG_fast_fin, ENNReal.ofReal_ne_top⟩)
      hG_fast_lower
    rw [ENNReal.toReal_one, ENNReal.toReal_add hG_fast_fin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ 16 * r)] at hto
    rw [MeasureTheory.measureReal_def]
    linarith
  have hmain_real : (h : ℝ) * volume.real G_fast ≤ 443 * volume.real Good + 12 * ε := by
    have hrhs_ne : ENNReal.ofReal 443 * volume Good + ENNReal.ofReal (12 * ε) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGood_fin, ENNReal.ofReal_ne_top⟩
    have hto := ENNReal.toReal_mono hrhs_ne hlint_ineq
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGood_fin) ENNReal.ofReal_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 443),
      ENNReal.toReal_ofReal (by linarith : 0 ≤ 12 * ε)] at hto
    simpa only [MeasureTheory.measureReal_def] using hto
  have hh_nn : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  have hstep : (h : ℝ) * (1 - 16 * r) ≤ 443 * volume.real Good + 12 * ε :=
    (mul_le_mul_of_nonneg_left hG_fast_real hh_nn).trans hmain_real
  linarith

end StrictTime443Aux

theorem Conjectures.LonelyRunner.StrictTimeFromModularStripSurplus : (by
  classical
  exact
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    let A : Fin 12 → ZMod 443 := ![1,2,3,4,5,6,7,8,9,10,12,71]
    let B : Fin 12 → ZMod 443 := ![1,2,3,4,5,6,7,8,9,10,135,150]
    ∀ (d : Fin 12 → ZMod 443) (h : ℕ),
      1 ≤ h → (∀ i, d i ≠ 0) →
      ((h = 1 ∧ (d = A ∨ d = B)) ∨
        (∀ s : Fin 12 → ZMod 443,
          h ≤ (Finset.univ.filter (fun x : ZMod 443 =>
            ∀ i, 43 ≤ (d i * x - s i).val)).card)) →
      ∀ (u : ZMod 443) (v : Fin 12 → ℤ) (b : Fin 8 → ℤ),
        IsUnit u → (∀ j, b j ≠ 0) → (∀ i, v i ≠ 0) →
        (∀ i, (v i : ZMod 443) = u * d i ∨ (v i : ZMod 443) = -(u * d i)) →
        ∀ (θ : Fin 12 → ℝ) (φ : Fin 8 → ℝ) (r : ℝ),
          0 < r → 886 * r ≤ 44 →
          ((h : ℝ) * (1 - 16 * r) - 12 * max 0 (886 * r - 43)) / 443 ≤
            MeasureTheory.volume.real {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧
              (∀ i, r < ρ (θ i + (v i : ℝ) * t)) ∧
              (∀ j, r < ρ (φ j + 443 * (b j : ℝ) * t))}) := by
  classical
  intro ρ A B d h hh1 hd0 hbranch u v b hu hb0 hv0 hvpm θ φ r hr0 hr44
  have hsurplus : ∀ s : Fin 12 → ZMod 443,
      h ≤ (Finset.univ.filter (fun x : ZMod 443 =>
        ∀ i, 43 ≤ (d i * x - s i).val)).card := by
    rcases hbranch with ⟨hh_eq, hd_eq⟩ | hgen
    · subst hh_eq
      obtain ⟨hA, hB⟩ := Conjectures.LonelyRunner.TwelveStripsModuloFourHundredFortyThree
      intro s
      have hex : ∃ x : ZMod 443, ∀ i : Fin 12, 43 ≤ (d i * x - s i).val := by
        rcases hd_eq with rfl | rfl
        · exact hA s
        · exact hB s
      rcases hex with ⟨x, hx⟩
      exact Finset.one_le_card.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
    · exact hgen
  let v' : Fin 12 → ℤ := fun i => if (v i : ZMod 443) = u * d i then v i else -v i
  let θ' : Fin 12 → ℝ := fun i => if (v i : ZMod 443) = u * d i then θ i else -θ i
  have hv'0 : ∀ i, v' i ≠ 0 := by
    intro i
    dsimp only [v']
    split_ifs
    · exact hv0 i
    · exact neg_ne_zero.mpr (hv0 i)
  have hv'_mod : ∀ i, (v' i : ZMod 443) = u * d i := by
    intro i
    dsimp only [v']
    split_ifs with heq
    · exact heq
    · rcases hvpm i with h1 | h2
      · exact (heq h1).elim
      · rw [Int.cast_neg, h2, neg_neg]
  have hset_eq :
      {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧
        (∀ i, r < StrictTime443Aux.rho (θ' i + (v' i : ℝ) * t)) ∧
        (∀ j, r < StrictTime443Aux.rho (φ j + 443 * (b j : ℝ) * t))} =
      {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧
        (∀ i, r < min (Int.fract (θ i + (v i : ℝ) * t))
          (1 - Int.fract (θ i + (v i : ℝ) * t))) ∧
        (∀ j, r < min (Int.fract (φ j + 443 * (b j : ℝ) * t))
          (1 - Int.fract (φ j + 443 * (b j : ℝ) * t)))} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    have hrho_i : ∀ i : Fin 12,
        StrictTime443Aux.rho (θ' i + (v' i : ℝ) * t) =
          min (Int.fract (θ i + (v i : ℝ) * t)) (1 - Int.fract (θ i + (v i : ℝ) * t)) := by
      intro i
      dsimp only [v', θ']
      split_ifs
      · rfl
      · have hneg : -θ i + ((-v i : ℤ) : ℝ) * t = -(θ i + (v i : ℝ) * t) := by
          push_cast; ring
        rw [hneg, StrictTime443Aux.rho_neg]
        rfl
    simp_rw [hrho_i]
    rfl
  rw [← hset_eq]
  exact StrictTime443Aux.main_normalized d h hd0 hsurplus u v' b hu hb0 hv'0 hv'_mod θ' φ r hr0 hr44

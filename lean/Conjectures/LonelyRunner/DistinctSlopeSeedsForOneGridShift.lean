import Mathlib
import Conjectures.LonelyRunner.CoreForbiddenOverlap
import Conjectures.LonelyRunner.MovingArcCoverMeasure

noncomputable section

namespace DistinctSlopeSeedsProof

open Finset MeasureTheory Set

private def rho (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

private lemma rho_add_int (x : ℝ) (n : ℤ) : rho (x + n) = rho x := by
  simp only [rho, Int.fract_add_intCast]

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

private lemma measurable_rho : Measurable rho :=
  measurable_fract.min (measurable_const.sub measurable_fract)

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
      ext t; simp only [bad, Set.mem_iUnion, Set.mem_setOf_eq]; exact ⟨fun ⟨v, hv, h1, h2⟩ => ⟨v, hv, h1, h2⟩, fun ⟨v, hv, h1, h2⟩ => ⟨v, hv, h1, h2⟩⟩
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

private lemma extend_finset_to_card (T : Finset ℕ) (hpos : ∀ v ∈ T, 0 < v)
    (k : ℕ) (hle : T.card ≤ k) :
    ∃ T' : Finset ℕ, T ⊆ T' ∧ T'.card = k ∧ ∀ v ∈ T', 0 < v := by
  classical
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
  revert T
  induction m with
  | zero =>
    intro T hpos _ hm
    exact ⟨T, Finset.Subset.rfl, by omega, hpos⟩
  | succ r ih =>
    intro T hpos hle hm
    let x : ℕ := T.sup id + 1
    have hx_pos : 0 < x := by positivity
    have hx_not : x ∉ T := by
      intro hx
      have hle' : x ≤ T.sup id := Finset.le_sup (f := id) hx
      omega
    let T1 := insert x T
    have hT1_card : T1.card = T.card + 1 := Finset.card_insert_of_notMem hx_not
    have hT1_pos : ∀ v ∈ T1, 0 < v := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvT
      · exact hx_pos
      · exact hpos v hvT
    obtain ⟨T', hsub, hcard, hpos'⟩ := ih T1 hT1_pos (by omega) (by omega)
    exact ⟨T', (Finset.subset_insert x T).trans hsub, hcard, hpos'⟩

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
        (∃ i j, q i * (c j : ℤ) ≠ q j * (c i : ℤ)) →
        (1 : ℝ) / 100 ≤ MeasureTheory.volume.real {τ : ℝ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧
          (∀ j, 1 / 20 < ρ ((b j : ℝ) * τ)) ∧
          ∃ l : Fin p, ∀ i, 1 / 20 < ρ ((V i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ)))} := by
  classical
  dsimp only
  intro p hp hp_big b hb_inj hb_pos U hU q c hc_pos h24K hV_ne hV_inj _hV_ndvd hdiff
  have hcore_ov := Conjectures.LonelyRunner.CoreForbiddenOverlap.1
  dsimp only at hcore_ov
  -- Step 1: 8-speed core good measure ≥ 543 / 1900
  let Bset : Finset ℕ := Finset.univ.image b
  have hB_card : Bset.card = 8 := by
    rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin]
  have hB_pos : ∀ v ∈ Bset, 0 < v := by
    intro v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact hb_pos j
  have hB_sav := hcore_ov Bset hB_pos (by omega) (by omega)
  rw [hB_card] at hB_sav
  let goodCore : Set ℝ := {τ : ℝ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ j : Fin 8, 1 / 20 < rho ((b j : ℝ) * τ)}
  have hgoodCore_eq : goodCore = {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ v ∈ Bset, 1 / 20 < rho ((v : ℝ) * t)} := by
    ext t
    simp [goodCore, Bset]
  have hgoodCore_vol : (543 : ℝ) / 1900 ≤ volume.real goodCore := by
    rw [hgoodCore_eq, good_volume_from_bad Bset]
    have hbad_eq : {t : ℝ | ∃ v ∈ Bset, t ∈ Set.Ioo (0 : ℝ) 1 ∧ rho ((v : ℝ) * t) ≤ 1 / 20} =
        {t : ℝ | ∃ v ∈ Bset, t ∈ {t ∈ Set.Ioo (0 : ℝ) 1 |
          min (Int.fract ((v : ℝ) * t)) (1 - Int.fract ((v : ℝ) * t)) ≤ 1 / 20}} := by
      ext t; simp [rho]
    rw [hbad_eq]
    have h8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
    rw [h8] at hB_sav
    linarith
  -- Step 2: Each slope class has good measure ≥ 1081 / 9500
  let same : Fin 11 → Fin 11 → Prop := fun i j => q i * (c j : ℤ) = q j * (c i : ℤ)
  have hclass_good : ∀ i : Fin 11,
      (1081 : ℝ) / 9500 ≤ volume.real
        {y : ℝ | y ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ j, same i j → 1 / 20 < rho ((c j : ℝ) * y)} := by
    intro i
    let cls := Finset.univ.filter (fun j : Fin 11 => same i j)
    have hcls_lt : cls.card < 11 := by
      obtain ⟨i0, j0, hne⟩ := hdiff
      have hnot_both : ¬ (same i i0 ∧ same i j0) := by
        rintro ⟨h1, h2⟩
        have hci : (c i : ℤ) ≠ 0 := by exact_mod_cast (hc_pos i).ne'
        have hmul : (q i0 * (c j0 : ℤ)) * (c i : ℤ) = (q j0 * (c i0 : ℤ)) * (c i : ℤ) := by
          calc
            (q i0 * (c j0 : ℤ)) * (c i : ℤ) = (q i0 * (c i : ℤ)) * (c j0 : ℤ) := by ring
            _ = (q i * (c i0 : ℤ)) * (c j0 : ℤ) := by rw [← h1]
            _ = (q i * (c j0 : ℤ)) * (c i0 : ℤ) := by ring
            _ = (q j0 * (c i : ℤ)) * (c i0 : ℤ) := by rw [h2]
            _ = (q j0 * (c i0 : ℤ)) * (c i : ℤ) := by ring
        exact hne (mul_right_cancel₀ hci hmul)
      have hsub : cls ⊂ (Finset.univ : Finset (Fin 11)) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => ?_⟩
        have hi0 : i0 ∈ cls := heq.symm ▸ Finset.mem_univ i0
        have hj0 : j0 ∈ cls := heq.symm ▸ Finset.mem_univ j0
        exact hnot_both ⟨(Finset.mem_filter.mp hi0).2, (Finset.mem_filter.mp hj0).2⟩
      have hcard_lt := Finset.card_lt_card hsub
      simpa using hcard_lt
    let Ci : Finset ℕ := cls.image c
    have hCi_le10 : Ci.card ≤ 10 := by
      have h1 := Finset.card_image_le (s := cls) (f := c)
      dsimp [Ci]
      omega
    have hCi_pos : ∀ v ∈ Ci, 0 < v := by
      intro v hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      exact hc_pos j
    obtain ⟨T', hCi_sub, hT'_card, hT'_pos⟩ := extend_finset_to_card Ci hCi_pos 10 hCi_le10
    have hT'_sav := hcore_ov T' hT'_pos (by omega) (by omega)
    rw [hT'_card] at hT'_sav
    have hgoodT'_vol : (1081 : ℝ) / 9500 ≤
        volume.real {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ v ∈ T', 1 / 20 < rho ((v : ℝ) * t)} := by
      rw [good_volume_from_bad T']
      have hbad_eq : {t : ℝ | ∃ v ∈ T', t ∈ Set.Ioo (0 : ℝ) 1 ∧ rho ((v : ℝ) * t) ≤ 1 / 20} =
          {t : ℝ | ∃ v ∈ T', t ∈ {t ∈ Set.Ioo (0 : ℝ) 1 |
            min (Int.fract ((v : ℝ) * t)) (1 - Int.fract ((v : ℝ) * t)) ≤ 1 / 20}} := by
        ext t; simp [rho]
      rw [hbad_eq]
      have h10 : ((10 : ℕ) : ℝ) = 10 := by norm_num
      rw [h10] at hT'_sav
      linarith
    have hsub_good : {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ v ∈ T', 1 / 20 < rho ((v : ℝ) * t)} ⊆
        {y : ℝ | y ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ j, same i j → 1 / 20 < rho ((c j : ℝ) * y)} := by
      rintro y ⟨hy, hall⟩
      refine ⟨hy, fun j hj => hall (c j) (hCi_sub (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩))⟩
    have hfin : volume {y : ℝ | y ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ j, same i j → 1 / 20 < rho ((c j : ℝ) * y)} ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (show {y : ℝ | y ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ j, same i j → 1 / 20 < rho ((c j : ℝ) * y)} ⊆ Set.Ioo (0 : ℝ) 1 from fun _ h => h.1))
        (by simp : volume (Set.Ioo (0 : ℝ) 1) < ⊤)).ne
    exact hgoodT'_vol.trans (ENNReal.toReal_mono hfin (measure_mono hsub_good))
  -- Step 3: Apply MovingArcCoverMeasure with C = 24
  let K : ℕ := ∑ i, c i
  let h : ℝ := 1 / ((24 : ℝ) * (K : ℝ))
  let cover : Set ℝ := {τ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ y : ℝ, ∃ i, rho ((q i : ℝ) * τ + (c i : ℝ) * y) ≤ 1 / 20 + (c i : ℝ) * h / 2}
  have hcover_vol : volume.real cover ≤ ((20 : ℝ) / 11) * (1 / 10 + 1 / (24 : ℝ)) := by
    have hmov := Conjectures.LonelyRunner.MovingArcCoverMeasure q c hc_pos hdiff
      (fun i => by simpa only [rho] using hclass_good i) 24 (by norm_num)
    simpa only [cover, h, K, rho, Nat.cast_ofNat] using hmov
  -- Step 4: Every τ ∈ goodCore \ cover belongs to the target set
  let target : Set ℝ := {τ : ℝ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧
    (∀ j, 1 / 20 < rho ((b j : ℝ) * τ)) ∧
    ∃ l : Fin p, ∀ i, 1 / 20 < rho ((((p : ℤ) * q i + (c i : ℤ) * (U : ℤ)) : ℤ) * ((τ + (l.val : ℝ)) / (p : ℝ)))}
  have hsub_target : goodCore \ cover ⊆ target := by
    rintro τ ⟨⟨hτ_Ioo, hτ_b⟩, hτ_ncov⟩
    refine ⟨hτ_Ioo, hτ_b, ?_⟩
    have hex_y : ∃ y : ℝ, ∀ i, 1 / 20 + (c i : ℝ) * h / 2 < rho ((q i : ℝ) * τ + (c i : ℝ) * y) := by
      by_contra! hall
      exact hτ_ncov ⟨hτ_Ioo, hall⟩
    obtain ⟨y, hy⟩ := hex_y
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    let z : ℝ := y - (U : ℝ) * τ / (p : ℝ)
    let m : ℤ := round ((p : ℝ) * z)
    have hm_dist : |(p : ℝ) * z - (m : ℝ)| ≤ 1 / 2 := abs_sub_round ((p : ℝ) * z)
    let : Fact p.Prime := ⟨hp⟩
    have hUz : (U : ZMod p) ≠ 0 := by
      intro hz
      exact hU ((ZMod.natCast_eq_zero_iff U p).mp hz)
    let lZ : ZMod p := (m : ZMod p) * (U : ZMod p)⁻¹
    let l : Fin p := ⟨lZ.val, ZMod.val_lt lZ⟩
    have hUl : ((((U : ℤ) * (l.val : ℤ) - m) : ℤ) : ZMod p) = 0 := by
      push_cast
      have hl_cast : (l.val : ZMod p) = lZ := ZMod.natCast_zmod_val lZ
      rw [hl_cast]
      dsimp [lZ]
      rw [← mul_assoc, mul_comm (U : ZMod p), mul_assoc, mul_inv_cancel₀ hUz, mul_one, sub_self]
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((U : ℤ) * (l.val : ℤ) - m) p).mp hUl
    refine ⟨l, fun i => ?_⟩
    have hdecomp :
        ((((p : ℤ) * q i + (c i : ℤ) * (U : ℤ)) : ℤ) : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ)) =
        ((q i : ℝ) * τ + (c i : ℝ) * y) +
        (((q i * (l.val : ℤ) + (c i : ℤ) * t) : ℤ) : ℝ) +
        (c i : ℝ) * ((m : ℝ) - (p : ℝ) * z) / (p : ℝ) := by
      have htR : (U : ℝ) * (l.val : ℝ) - (m : ℝ) = (p : ℝ) * (t : ℝ) := by exact_mod_cast ht
      have hci : (c i : ℝ) * ((U : ℝ) * (l.val : ℝ) - (m : ℝ)) = (c i : ℝ) * ((p : ℝ) * (t : ℝ)) :=
        congrArg ((c i : ℝ) * ·) htR
      push_cast
      dsimp [z]
      field_simp [hp_pos.ne']
      linarith only [hci]
    rw [hdecomp]
    have hper : rho (((q i : ℝ) * τ + (c i : ℝ) * y) +
          (((q i * (l.val : ℤ) + (c i : ℤ) * t) : ℤ) : ℝ) +
          (c i : ℝ) * ((m : ℝ) - (p : ℝ) * z) / (p : ℝ)) =
        rho (((q i : ℝ) * τ + (c i : ℝ) * y) + (c i : ℝ) * ((m : ℝ) - (p : ℝ) * z) / (p : ℝ)) := by
      rw [show ((q i : ℝ) * τ + (c i : ℝ) * y) +
            (((q i * (l.val : ℤ) + (c i : ℤ) * t) : ℤ) : ℝ) +
            (c i : ℝ) * ((m : ℝ) - (p : ℝ) * z) / (p : ℝ) =
          (((q i : ℝ) * τ + (c i : ℝ) * y) + (c i : ℝ) * ((m : ℝ) - (p : ℝ) * z) / (p : ℝ)) +
            (((q i * (l.val : ℤ) + (c i : ℤ) * t) : ℤ) : ℝ) by ring]
      exact rho_add_int _ _
    rw [hper]
    have hlip := rho_sub_le ((q i : ℝ) * τ + (c i : ℝ) * y)
      (((q i : ℝ) * τ + (c i : ℝ) * y) + (c i : ℝ) * ((m : ℝ) - (p : ℝ) * z) / (p : ℝ))
    have hdiff_abs : |((q i : ℝ) * τ + (c i : ℝ) * y) -
        (((q i : ℝ) * τ + (c i : ℝ) * y) + (c i : ℝ) * ((m : ℝ) - (p : ℝ) * z) / (p : ℝ))| ≤
        (c i : ℝ) * h / 2 := by
      have hrew : ((q i : ℝ) * τ + (c i : ℝ) * y) -
          (((q i : ℝ) * τ + (c i : ℝ) * y) + (c i : ℝ) * ((m : ℝ) - (p : ℝ) * z) / (p : ℝ)) =
          (c i : ℝ) * ((p : ℝ) * z - (m : ℝ)) / (p : ℝ) := by ring
      rw [hrew, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg (c i)), abs_of_pos hp_pos]
      have hKpos : (0 : ℝ) < (K : ℝ) := by
        have h1 : 0 < c 0 := hc_pos 0
        have h2 : c 0 ≤ K := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
        exact_mod_cast (lt_of_lt_of_le h1 h2)
      have h24KR : (24 : ℝ) * (K : ℝ) < (p : ℝ) := by exact_mod_cast h24K
      have hdiv_le : (1 : ℝ) / (2 * (p : ℝ)) ≤ h / 2 := by
        dsimp [h]
        have hrew2 : 1 / ((24 : ℝ) * (K : ℝ)) / 2 = 1 / (2 * (24 * (K : ℝ))) := by ring
        rw [hrew2]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      calc
        (c i : ℝ) * |(p : ℝ) * z - (m : ℝ)| / (p : ℝ)
            ≤ (c i : ℝ) * (1 / 2) / (p : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm_dist (Nat.cast_nonneg _)) hp_pos.le
        _ = (c i : ℝ) * (1 / (2 * (p : ℝ))) := by ring
        _ ≤ (c i : ℝ) * (h / 2) := mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _)
        _ = (c i : ℝ) * h / 2 := by ring
    linarith [hy i, hlip, hdiff_abs]
  -- Step 5: Combine volumes
  have htarget_fin : volume target ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (show target ⊆ Set.Ioo (0 : ℝ) 1 from fun _ h => h.1))
      (by simp : volume (Set.Ioo (0 : ℝ) 1) < ⊤)).ne
  have hdiff_fin : volume (goodCore \ cover) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (show goodCore \ cover ⊆ Set.Ioo (0 : ℝ) 1 from fun _ h => h.1.1))
      (by simp : volume (Set.Ioo (0 : ℝ) 1) < ⊤)).ne
  have hcov_fin : volume cover ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (show cover ⊆ Set.Ioo (0 : ℝ) 1 from fun _ h => h.1))
      (by simp : volume (Set.Ioo (0 : ℝ) 1) < ⊤)).ne
  have huni_le : volume.real goodCore ≤ volume.real (goodCore \ cover) + volume.real cover := by
    have hsub : goodCore ⊆ (goodCore \ cover) ∪ cover := fun τ hτ => by
      by_cases hc : τ ∈ cover
      · exact Or.inr hc
      · exact Or.inl ⟨hτ, hc⟩
    have hm1 : volume goodCore ≤ volume (goodCore \ cover) + volume cover :=
      (measure_mono hsub).trans (measure_union_le _ _)
    unfold Measure.real
    rw [← ENNReal.toReal_add hdiff_fin hcov_fin]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hdiff_fin, hcov_fin⟩) hm1
  have hmono_target : volume.real (goodCore \ cover) ≤ volume.real target :=
    ENNReal.toReal_mono htarget_fin (measure_mono hsub_target)
  change (1 : ℝ) / 100 ≤ volume.real target
  linarith [hgoodCore_vol, hcover_vol, huni_le, hmono_target]

end DistinctSlopeSeedsProof

end

theorem Conjectures.LonelyRunner.DistinctSlopeSeedsForOneGridShift : (by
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
        (∃ i j, q i * (c j : ℤ) ≠ q j * (c i : ℤ)) →
        (1 : ℝ) / 100 ≤ MeasureTheory.volume.real {τ : ℝ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧
          (∀ j, 1 / 20 < ρ ((b j : ℝ) * τ)) ∧
          ∃ l : Fin p, ∀ i, 1 / 20 < ρ ((V i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ)))}) := by
  exact DistinctSlopeSeedsProof.main_proof

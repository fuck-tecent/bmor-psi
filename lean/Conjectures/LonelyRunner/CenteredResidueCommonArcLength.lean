import Mathlib

open Set MeasureTheory

private def lrNear (x : ℝ) : Prop :=
  min (Int.fract x) (1 - Int.fract x) ≤ 1 / 20

private theorem lrNear_iff (x : ℝ) :
    lrNear x ↔ ∃ j : ℤ, -1 ≤ 20 * (x - j) ∧ 20 * (x - j) ≤ 1 := by
  have h := Int.floor_add_fract x
  rw [lrNear, min_le_iff]
  constructor
  · rintro (ha | ha)
    · exact ⟨⌊x⌋, by linarith [Int.fract_nonneg x], by linarith⟩
    · refine ⟨⌊x⌋ + 1, ?_, ?_⟩ <;> push_cast <;> linarith [Int.fract_lt_one x]
  · rintro ⟨j, hj, hk⟩
    rcases le_or_gt j ⌊x⌋ with he | he
    · have he' : (j : ℝ) ≤ ⌊x⌋ := by exact_mod_cast he
      left
      linarith
    · have he' : (⌊x⌋ : ℝ) + 1 ≤ j := by exact_mod_cast (show ⌊x⌋ + 1 ≤ j by omega)
      right
      linarith

private def lrW (c k v : ℕ) : ℚ :=
  ((20 : ℤ) * (((↑(c/2) : ℤ) - (v : ℤ)*k) % (c : ℤ) - ↑(c/2)) : ℤ)

private theorem lrW_eq {c k v : ℕ} (hc : 0 < c) (j : ℤ)
    (hl : -2 * (c : ℝ) ≤ 20 * ((c : ℝ) * j - (v : ℝ) * k))
    (hu : 20 * ((c : ℝ) * j - (v : ℝ) * k) ≤ 2 * (c : ℝ)) :
    (lrW c k v : ℝ) = 20 * ((c : ℝ) * j - (v : ℝ) * k) := by
  have h₁ : -2 * (c : ℤ) ≤ 20 * ((c : ℤ) * j - (v : ℤ) * k) := by exact_mod_cast hl
  have h₂ : 20 * ((c : ℤ) * j - (v : ℤ) * k) ≤ 2 * (c : ℤ) := by exact_mod_cast hu
  let a := (↑(c/2) : ℤ) - (v : ℤ)*k
  have he : a % (c : ℤ) = a + (c : ℤ) * j := by
    have ha : 0 ≤ a + (c : ℤ) * j := by dsimp [a]; omega
    have hb : a + (c : ℤ) * j < c := by dsimp [a]; omega
    rw [← Int.emod_eq_of_lt ha hb, Int.add_mul_emod_self_left]
  unfold lrW
  dsimp only [a] at he
  rw [he]
  push_cast
  ring

private theorem lrW_repr (c k v : ℕ) :
    ∃ j : ℤ, (lrW c k v : ℝ) = 20 * ((c : ℝ) * j - (v : ℝ) * k) := by
  let a := (↑(c/2) : ℤ) - (v : ℤ)*k
  refine ⟨-(a / (c : ℤ)), ?_⟩
  have he : a % (c : ℤ) = a - (c : ℤ) * (a / (c : ℤ)) :=
    eq_sub_of_add_eq (Int.emod_add_mul_ediv a c)
  unfold lrW
  dsimp [a] at he ⊢
  rw [he]
  push_cast
  ring

private def lrL (c k v : ℕ) : ℚ := (lrW c k v - c) / (v : ℚ)
private def lrU (c k v : ℕ) : ℚ := (lrW c k v + c) / (v : ℚ)
private noncomputable def lrY (c k : ℕ) (t : ℝ) : ℝ := 20 * ((c : ℝ) * t - k)

private theorem lrBounds {c k v : ℕ} {t : ℝ} (hv : 0 < v) :
    ((lrL c k v : ℝ) ≤ lrY c k t ∧ lrY c k t ≤ (lrU c k v : ℝ)) ↔
    (lrW c k v : ℝ) - c ≤ lrY c k t * v ∧ lrY c k t * v ≤ (lrW c k v : ℝ) + c := by
  have hp : (0 : ℝ) < v := by exact_mod_cast hv
  unfold lrL lrU
  rw [Rat.cast_div, Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_natCast,
    Rat.cast_natCast, div_le_iff₀ hp, le_div_iff₀ hp]

private theorem lrForward {c k v : ℕ} {t : ℝ} (hc : 0 < c) (hv : 0 < v) (hv' : v ≤ c)
    (hy : -1 ≤ lrY c k t ∧ lrY c k t ≤ 1) (h : lrNear (v * t)) :
    (lrL c k v : ℝ) ≤ lrY c k t ∧ lrY c k t ≤ (lrU c k v : ℝ) := by
  obtain ⟨j, hj, hj'⟩ := (lrNear_iff _).mp h
  have hp : (0 : ℝ) < c := by exact_mod_cast hc
  have hq : (0 : ℝ) < v := by exact_mod_cast hv
  have hr : (v : ℝ) ≤ c := by exact_mod_cast hv'
  have h₁ := mul_le_mul_of_nonneg_left hj hp.le
  have h₂ := mul_le_mul_of_nonneg_left hj' hp.le
  have h₃ := mul_le_mul_of_nonneg_right hy.1 hq.le
  have h₄ := mul_le_mul_of_nonneg_right hy.2 hq.le
  unfold lrY at h₃ h₄
  rw [lrBounds hv, lrW_eq hc j]
  · unfold lrY
    constructor <;> linarith only [h₁, h₂]
  · linarith only [h₂, h₃, hr]
  · linarith only [h₁, h₄, hr]

private theorem lrBackward {c k v : ℕ} {t : ℝ} (hc : 0 < c) (hv : 0 < v)
    (h : (lrL c k v : ℝ) ≤ lrY c k t ∧ lrY c k t ≤ (lrU c k v : ℝ)) :
    lrNear (v * t) := by
  obtain ⟨j, hj⟩ := lrW_repr c k v
  rw [lrBounds hv, hj] at h
  unfold lrY at h
  have hp : (0 : ℝ) < c := by exact_mod_cast hc
  apply (lrNear_iff _).mpr
  refine ⟨j, ?_, ?_⟩
  · apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [h.1]
  · apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [h.2]

private def lrLo (D : Finset ℕ) (c k : ℕ) := (D.image (lrL c k)).max.unbotD 0
private def lrHi (D : Finset ℕ) (c k : ℕ) := (D.image (lrU c k)).min.untopD 0

private noncomputable def lrArc (D : Finset ℕ) (c k : ℕ) : Set ℝ :=
  Icc (((lrLo D c k : ℝ) + 20 * (k : ℝ)) / (20 * (c : ℝ)))
    (((lrHi D c k : ℝ) + 20 * (k : ℝ)) / (20 * (c : ℝ)))

private theorem lrMem {D : Finset ℕ} {c k : ℕ} {t : ℝ} (hD : D.Nonempty) (hc : 0 < c) :
    t ∈ lrArc D c k ↔ ∀ v ∈ D,
      (lrL c k v : ℝ) ≤ lrY c k t ∧ lrY c k t ≤ (lrU c k v : ℝ) := by
  have hp : (0 : ℝ) < 20 * (c : ℝ) := by positivity
  rw [lrArc, mem_Icc, div_le_iff₀ hp, le_div_iff₀ hp, lrLo, lrHi,
    ← Finset.coe_max' (hD.image (lrL c k)), ← Finset.coe_min' (hD.image (lrU c k)),
    WithBot.unbotD_coe, WithTop.untopD_coe]
  unfold lrY
  constructor
  · rintro ⟨ha, hb⟩ v hv
    have hl := Finset.le_max' _ _ (Finset.mem_image_of_mem (lrL c k) hv)
    have hu := Finset.min'_le _ _ (Finset.mem_image_of_mem (lrU c k) hv)
    have hl' := (Rat.cast_le (K := ℝ)).mpr hl
    have hu' := (Rat.cast_le (K := ℝ)).mpr hu
    constructor <;> linarith only [ha, hb, hl', hu']
  · intro h
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hD.image (lrL c k)))
    obtain ⟨u, hu, hf⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hD.image (lrU c k)))
    rw [← he, ← hf]
    constructor <;> linarith only [(h v hv).1, (h u hu).2]

private theorem lrSmall {D : Finset ℕ} {c k : ℕ} {t : ℝ} (hc : 0 < c) (hm : c ∈ D)
    (ht : t ∈ lrArc D c k) : -1 ≤ lrY c k t ∧ lrY c k t ≤ 1 := by
  have hw : (lrW c k c : ℝ) = 0 := by
    have hp : (0 : ℝ) < c := by exact_mod_cast hc
    rw [lrW_eq hc (k : ℤ)] <;> push_cast <;> linarith
  have h := (lrBounds hc).mp ((lrMem ⟨c, hm⟩ hc).mp ht c hm)
  rw [hw] at h
  have hp : (0 : ℝ) < c := by exact_mod_cast hc
  constructor <;> apply (mul_le_mul_iff_left₀ hp).mp <;> linarith only [h.1, h.2]

private def lrSet (D : Finset ℕ) : Set ℝ := {t | ∀ v ∈ D, lrNear (v * t)}

private theorem lrShift (D : Finset ℕ) (a : ℝ) :
    volume.real (Ioo 0 1 ∩ lrSet D) = volume.real (Ioo a (a + 1) ∩ lrSet D) := by
  classical
  have hs : MeasurableSet (lrSet D) := by
    have he : lrSet D = ⋂ v ∈ D, {t : ℝ | lrNear (v * t)} := by
      ext t
      simp [lrSet]
    rw [he]
    apply D.measurableSet_biInter
    intro v _
    have hf : Measurable (fun t : ℝ => Int.fract (v * t)) :=
      (measurable_const.mul measurable_id).fract
    exact measurableSet_le (hf.min ((measurable_const (a := (1 : ℝ))).sub hf))
      (measurable_const (a := (1 / 20 : ℝ)))
  have hp : Function.Periodic ((lrSet D).indicator (fun _ => (1 : ℝ))) 1 := by
    intro t
    have he : t + 1 ∈ lrSet D ↔ t ∈ lrSet D := by
      simp only [lrSet, mem_ofPred_eq, lrNear, mul_add, mul_one, Int.fract_add_natCast]
    by_cases ht : t ∈ lrSet D
    · rw [indicator_of_mem (he.mpr ht), indicator_of_mem ht]
    · rw [indicator_of_notMem (mt he.mp ht), indicator_of_notMem ht]
  have h := hp.intervalIntegral_add_eq 0 a
  rw [zero_add, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by linarith : a ≤ a + 1),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    setIntegral_indicator hs, setIntegral_indicator hs,
    setIntegral_one_eq_measureReal, setIntegral_one_eq_measureReal] at h
  exact h

private theorem lrSplit {D : Finset ℕ} {c : ℕ} (hc : 0 < c) (hm : c ∈ D)
    (hv : ∀ v ∈ D, 0 < v) (hmax : ∀ v ∈ D, v ≤ c) :
    Ioo ((-1 : ℝ) / (2 * (c : ℝ))) (-1 / (2 * (c : ℝ)) + 1) ∩ lrSet D =
      ⋃ k ∈ Finset.range c, lrArc D c k := by
  have hp : (0 : ℝ) < 2 * (c : ℝ) := by positivity
  ext t
  rw [mem_inter_iff, mem_Ioo, mem_iUnion₂]
  constructor
  · rintro ⟨⟨ha, hb⟩, ht⟩
    have ha' := (div_lt_iff₀ hp).mp ha
    have hb' := (lt_div_iff₀ hp).mp (show t - 1 < -1 / (2 * (c : ℝ)) by linarith)
    obtain ⟨j, hj, hj'⟩ := (lrNear_iff _).mp (ht c hm)
    have h₁ : (-1 : ℤ) < j := by
      exact_mod_cast (show (-1 : ℝ) < j by linarith only [ha', hj'])
    have h₂ : j < (c : ℤ) := by
      exact_mod_cast (show (j : ℝ) < c by linarith only [hb', hj])
    have he : (j.toNat : ℝ) = j := by exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ j))
    refine ⟨j.toNat, Finset.mem_range.mpr (by omega), ?_⟩
    apply (lrMem ⟨c, hm⟩ hc).mpr
    intro v h
    refine lrForward hc (hv v h) (hmax v h) ?_ (ht v h)
    rw [lrY, he]
    exact ⟨hj, hj'⟩
  · rintro ⟨k, hk, ht⟩
    have hk' : (k : ℝ) + 1 ≤ c := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hy := lrSmall hc hm ht
    unfold lrY at hy
    refine ⟨⟨(div_lt_iff₀ hp).mpr ?_, ?_⟩, ?_⟩
    · linarith only [hy.1, Nat.cast_nonneg (α := ℝ) k]
    · have he : t - 1 < -1 / (2 * (c : ℝ)) := (lt_div_iff₀ hp).mpr (by
        linarith only [hy.2, hk'])
      linarith
    · intro v h
      exact lrBackward hc (hv v h) ((lrMem ⟨c, hm⟩ hc).mp ht v h)

private theorem lrVolume {D : Finset ℕ} {c : ℕ} (hc : 0 < c) (hm : c ∈ D)
    (hv : ∀ v ∈ D, 0 < v) (hmax : ∀ v ∈ D, v ≤ c) :
    volume.real (Ioo 0 1 ∩ lrSet D) =
      (((∑ k ∈ Finset.range c, max 0 (lrHi D c k - lrLo D c k)) / (20 * (c : ℚ)) : ℚ) : ℝ) := by
  have hd : Set.PairwiseDisjoint (↑(Finset.range c)) (lrArc D c) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro t hi hj
    have ha := lrSmall hc hm hi
    have hb := lrSmall hc hm hj
    unfold lrY at ha hb
    rcases lt_or_gt_of_ne hij with h | h
    · have ht : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
      linarith only [ha.2, hb.1, ht]
    · have ht : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
      linarith only [ha.1, hb.2, ht]
  rw [lrShift D ((-1 : ℝ) / (2 * (c : ℝ))), lrSplit hc hm hv hmax,
    measureReal_biUnion_finset (μ := volume) hd (fun _ _ => measurableSet_Icc)
      (fun _ _ => measure_Icc_lt_top.ne), Rat.cast_div, Rat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  have hp : (0 : ℝ) ≤ 20 * (c : ℝ) := by positivity
  rw [lrArc, Real.volume_real_Icc, ← sub_div, add_sub_add_right_eq_sub,
    Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_ofNat, ← max_div_div_right hp, zero_div, max_comm]

theorem Conjectures.LonelyRunner.CenteredResidueCommonArcLength : (by
  classical
  exact
    let bad : ℕ → Set ℝ := fun v => {t ∈ Set.Ioo (0 : ℝ) 1 |
      min (Int.fract ((v : ℝ) * t)) (1 - Int.fract ((v : ℝ) * t)) ≤ 1 / 20}
    let vol : Set ℝ → ℝ := fun s => MeasureTheory.volume.real s
    let exactLen : Finset ℕ → ℚ := fun D =>
      let c := D.sup id
      let w : ℕ → ℕ → ℚ := fun k v =>
        ((20 : ℤ) * (((↑(c/2) : ℤ) - (v : ℤ)*k) % (c : ℤ) - ↑(c/2)) : ℤ)
      (∑ k ∈ Finset.range c,
        let lo := ((D.image (fun v => (w k v - c) / (v : ℚ))).max).unbotD 0
        let hi := ((D.image (fun v => (w k v + c) / (v : ℚ))).min).untopD 0
        max 0 (hi-lo)) / (20 * (c : ℚ))
    ∀ D : Finset ℕ, D.Nonempty → (∀ v ∈ D, 0 < v) →
      vol {t ∈ Set.Ioo (0 : ℝ) 1 | ∀ v ∈ D, t ∈ bad v} = (exactLen D : ℝ)) := by
  classical
  intro _ _ _ D hD hv
  let c := D.sup id
  have hm : c ∈ D := by
    simpa only [Set.image_id, Finset.mem_coe] using
      (Finset.sup_mem_of_nonempty (f := id) hD)
  have hmax : ∀ v ∈ D, v ≤ c := fun _ h => Finset.le_sup (f := id) h
  have he : {t ∈ Ioo (0 : ℝ) 1 | ∀ v ∈ D, t ∈ Ioo (0 : ℝ) 1 ∧ lrNear (v * t)} =
      Ioo 0 1 ∩ lrSet D := by
    ext t
    exact ⟨fun h => ⟨h.1, fun v h' => (h.2 v h').2⟩,
      fun h => ⟨h.1, fun v h' => ⟨h.1, h.2 v h'⟩⟩⟩
  exact (congrArg (fun s : Set ℝ => volume.real s) he).trans (lrVolume (hv c hm) hm hv hmax)

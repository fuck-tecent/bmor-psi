import Mathlib
import Conjectures.LonelyRunner.PeriodicTimeSplittingAndSpeedDilation

open MeasureTheory
noncomputable section

namespace LrArcGrid

private def bad (v : ℕ) : Set ℝ :=
  {t ∈ Set.Ioo (0 : ℝ) 1 |
    min (Int.fract ((v : ℝ) * t)) (1 - Int.fract ((v : ℝ) * t)) ≤ 1 / 20}

private def arc (v : ℕ) : Set ℝ :=
  {t : ℝ | Int.fract ((v : ℝ) * t + 1/20) < 1/10}

private def mass (S : Set ℝ) := volume.real (Set.Ioo (0 : ℝ) 1 ∩ S)

private lemma arc_meas (v : ℕ) : MeasurableSet (arc v) :=
  measurableSet_lt (measurable_fract.comp
    ((measurable_const.mul measurable_id).add measurable_const)) measurable_const

private lemma shift (v j : ℕ) (t : ℝ) :
    t + (j : ℝ) ∈ arc v ↔ t ∈ arc v := by
  unfold arc
  simp only [Set.mem_setOf_eq]
  rw [show (v : ℝ) * (t + j) + 1/20 = (v * t + 1/20) + ((v * j : ℕ) : ℤ) by
    push_cast; ring, Int.fract_add_intCast]

private lemma periodic_arc (v : ℕ) (t : ℝ) : t+1 ∈ arc v ↔ t ∈ arc v := by
  simpa only [Nat.cast_one] using shift v 1 t

private lemma invariant_arc {d v : ℕ} (hd : 0 < d) (hv : d ∣ v) (t : ℝ) (j : ℕ) :
    (t + j) / (d : ℝ) ∈ arc v ↔ t / (d : ℝ) ∈ arc v := by
  obtain ⟨k, rfl⟩ := hv
  have hd' : (d : ℝ) ≠ 0 := by positivity
  unfold arc
  simp only [Set.mem_setOf_eq]
  rw [show ((d*k : ℕ) : ℝ) * ((t+j)/d) + 1/20 =
      (((d*k : ℕ) : ℝ) * (t/d) + 1/20) + ((k*j : ℕ) : ℤ) by
        push_cast; field_simp; ring, Int.fract_add_intCast]

-- A half-open interval of scaled length at most K has at most K occupied bins.
private lemma count_bins {d v K : ℕ} (hd : 0 < d) (hc : Nat.gcd d v = 1)
    (t l u : ℝ) (hw : (d : ℝ) * (u - l) ≤ K)
    (s : Finset ℕ) (hs : ∀ i ∈ s, i < d)
    (hb : ∀ i ∈ s, Int.fract ((v : ℝ)*((t+i)/d) + 1/20) ∈ Set.Ico l u) :
    s.card ≤ K := by
  let x := fun i : ℕ => (v : ℝ)*((t+i)/d) + 1/20
  let y := fun i : ℕ => (d : ℝ) * (Int.fract (x i) - l)
  have hd' : (0 : ℝ) < d := by positivity
  have bounds (i : ℕ) (hi : i ∈ s) : 0 ≤ y i ∧ y i < K := by
    have hi' : l ≤ Int.fract (x i) ∧ Int.fract (x i) < u := hb i hi
    exact ⟨mul_nonneg hd'.le (sub_nonneg.mpr hi'.1),
      lt_of_lt_of_le (mul_lt_mul_of_pos_left (sub_lt_sub_right hi'.2 l) hd') hw⟩
  let bin := fun i : ℕ => ⌊y i⌋₊
  have inj : Set.InjOn bin (s : Set ℕ) := by
    intro i hi j hj he
    have bi := Nat.floor_le (bounds i hi).1
    have bj := Nat.floor_le (bounds j hj).1
    have ci := Nat.lt_floor_add_one (y i)
    have cj := Nat.lt_floor_add_one (y j)
    change ⌊y i⌋₊ = ⌊y j⌋₊ at he
    rw [he] at bi ci
    let r : ℤ := ((v*j : ℕ) : ℤ) - ((v*i : ℕ) : ℤ) - (d : ℤ)*(⌊x j⌋ - ⌊x i⌋)
    have hr : (r : ℝ) = y j - y i := by
      dsimp only [r, y]
      unfold Int.fract
      dsimp only [x]
      push_cast
      field_simp
      <;> ring
    have hr1 : (-1 : ℝ) < r := by linarith only [hr, bj, ci]
    have hr2 : (r : ℝ) < 1 := by linarith only [hr, bi, cj]
    have h1 : (-1 : ℤ) < r := by exact_mod_cast hr1
    have h2 : r < 1 := by exact_mod_cast hr2
    have hz : r = 0 := by omega
    have hm : v*i ≡ v*j [MOD d] := by
      rw [Nat.modEq_iff_dvd]
      exact ⟨⌊x j⌋ - ⌊x i⌋, sub_eq_zero.mp hz⟩
    exact (Nat.ModEq.cancel_left_of_coprime hc hm).eq_of_lt_of_lt (hs i hi) (hs j hj)
  have sub : s.image bin ⊆ Finset.range K := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr ((Nat.floor_lt (bounds i hi).1).mpr (bounds i hi).2)
  simpa only [Finset.card_image_of_injOn inj, Finset.card_range] using Finset.card_le_card sub

private def cell (d : ℕ) (S : Set ℝ) (j : ℕ) : Set ℝ :=
  {t ∈ Set.Ico (0 : ℝ) 1 | (t + j) / (d : ℝ) ∈ S}

private lemma cell_meas (d : ℕ) {S : Set ℝ} (h : MeasurableSet S) (j : ℕ) :
    MeasurableSet (cell d S j) :=
  measurableSet_Ico.inter (h.preimage (show Measurable (fun t : ℝ => (t + j) / (d : ℝ)) by
    fun_prop))

private lemma split_mass {d : ℕ} (hd : 0 < d) {S : Set ℝ}
    (hm : MeasurableSet S) (hp : ∀ t : ℝ, t+1 ∈ S ↔ t ∈ S) :
    mass S = (∑ j ∈ Finset.range d, volume.real (cell d S j)) / (d : ℝ) := by
  simpa only [zero_add, mass, cell] using
    Conjectures.LonelyRunner.PeriodicTimeSplittingAndSpeedDilation.1 d hd S hm hp 0

private lemma grid {d v K : ℕ} (hd : 0 < d) (hc : Nat.gcd d v = 1)
    {A B : Set ℝ} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (pa : ∀ t : ℝ, t+1 ∈ A ↔ t ∈ A) (pb : ∀ t : ℝ, t+1 ∈ B ↔ t ∈ B)
    (stable : ∀ (t : ℝ) (j : ℕ), (t+j)/(d : ℝ) ∈ A ↔ t/(d : ℝ) ∈ A)
    (l u : ℝ) (hw : (d : ℝ) * (u-l) ≤ K)
    (band : ∀ t ∈ B, Int.fract ((v : ℝ)*t + 1/20) ∈ Set.Ico l u) :
    mass (A ∩ B) ≤ mass A * (K : ℝ) / d := by
  classical
  let C := cell d A 0
  let D := cell d (A ∩ B)
  have hC : MeasurableSet C := cell_meas d ha 0
  have hD (j : ℕ) : MeasurableSet (D j) := cell_meas d (ha.inter hb) j
  have ceq (j : ℕ) : cell d A j = C := by
    ext t
    simp only [C, cell, Set.mem_setOf_eq, stable, Nat.cast_zero, add_zero]
  have mA : mass A = volume.real C := by
    rw [split_mass hd ha pa]
    simp only [ceq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hd' : (d : ℝ) ≠ 0 := by positivity
    field_simp
  have pp (t : ℝ) : t+1 ∈ A ∩ B ↔ t ∈ A ∩ B := and_congr (pa t) (pb t)
  rw [split_mass hd (ha.inter hb) pp, mA]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let I := fun S : Set ℝ => S.indicator (1 : ℝ → ℝ)
  have intI (S : Set ℝ) (hm : MeasurableSet S) (hs : S ⊆ Set.Ico 0 1) :
      Integrable (I S) volume := by
    apply (integrable_indicator_iff hm).2
    have hh : volume (Set.Ico (0 : ℝ) 1) < ⊤ := by
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_lt_top
    exact integrableOn_const (ne_of_lt (lt_of_le_of_lt (measure_mono hs) hh))
  have intD (j : ℕ) (_ : j ∈ Finset.range d) : Integrable (I (D j)) volume :=
    intI _ (hD j) (fun _ h => h.1)
  have intC : Integrable (I C) volume := intI _ hC (fun _ h => h.1)
  have point (t : ℝ) : (∑ j ∈ Finset.range d, I (D j) t) ≤ (K : ℝ) * I C t := by
    by_cases ht : t ∈ C
    · let s := (Finset.range d).filter (fun j => t ∈ D j)
      have cnt : s.card ≤ K := by
        apply count_bins hd hc t l u hw
        · exact fun j hj => Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        · intro j hj
          have hj' : t ∈ D j := (Finset.mem_filter.mp hj).2
          exact band _ hj'.2.2
      have ee : (∑ j ∈ Finset.range d, I (D j) t) = (s.card : ℝ) := by
        simp only [I, Set.indicator, Pi.one_apply, s, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [ee, show I C t = 1 from Set.indicator_of_mem ht _, mul_one]
      exact_mod_cast cnt
    · have hzero (j : ℕ) : I (D j) t = 0 := by
        apply Set.indicator_of_notMem
        intro hj
        apply ht
        rw [← ceq j]
        exact ⟨hj.1, hj.2.1⟩
      have hct : I C t = 0 := Set.indicator_of_notMem ht _
      simp only [hzero, Finset.sum_const_zero, hct, mul_zero, le_refl]
  calc
    _ = ∑ j ∈ Finset.range d, ∫ t, I (D j) t := by
      apply Finset.sum_congr rfl
      intro j _
      exact (integral_indicator_one (μ := volume) (hD j)).symm
    _ = ∫ t, ∑ j ∈ Finset.range d, I (D j) t := (integral_finsetSum _ intD).symm
    _ ≤ ∫ t, (K : ℝ) * I C t :=
      integral_mono (integrable_finsetSum _ intD) (intC.const_mul _) point
    _ = volume.real C * (K : ℝ) := by
      rw [integral_const_mul, mul_comm]
      exact congrArg (fun r : ℝ => r * K) (integral_indicator_one (μ := volume) hC)


private lemma two {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    volume.real (bad x ∩ bad y) = mass (arc x ∩ arc y) := by
  have h := (Conjectures.LonelyRunner.PeriodicTimeSplittingAndSpeedDilation.2.2
    {x,y} (by simp [hx, hy]) 1 (by decide)).1
  change volume.real {t ∈ Set.Ioo (0 : ℝ) 1 | ∀ v ∈ ({x,y} : Finset ℕ), t ∈ bad v} =
    volume.real {t ∈ Set.Ioo (0 : ℝ) 1 | ∀ v ∈ ({x,y} : Finset ℕ), t ∈ arc v} at h
  rw [← show {t ∈ Set.Ioo (0 : ℝ) 1 | ∀ v ∈ ({x,y} : Finset ℕ), t ∈ bad v} =
    bad x ∩ bad y by ext t; simp [bad] <;> tauto, h]
  unfold mass
  congr 1
  ext t
  simp

private lemma three {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    volume.real (bad x ∩ bad y ∩ bad z) = mass (arc x ∩ arc y ∩ arc z) := by
  have h := (Conjectures.LonelyRunner.PeriodicTimeSplittingAndSpeedDilation.2.2
    {x,y,z} (by simp [hx, hy, hz]) 1 (by decide)).1
  change volume.real {t ∈ Set.Ioo (0 : ℝ) 1 | ∀ v ∈ ({x,y,z} : Finset ℕ), t ∈ bad v} =
    volume.real {t ∈ Set.Ioo (0 : ℝ) 1 | ∀ v ∈ ({x,y,z} : Finset ℕ), t ∈ arc v} at h
  rw [← show {t ∈ Set.Ioo (0 : ℝ) 1 | ∀ v ∈ ({x,y,z} : Finset ℕ), t ∈ bad v} =
    bad x ∩ bad y ∩ bad z by ext t; simp [bad] <;> tauto, h]
  unfold mass
  congr 1
  ext t
  simp [and_assoc]

private lemma one {v : ℕ} (hv : 0 < v) : mass (arc v) = 1/10 := by
  have h := two hv hv
  rw [Set.inter_self, Set.inter_self] at h
  rw [← h]
  exact Conjectures.LonelyRunner.PeriodicTimeSplittingAndSpeedDilation.2.1 v hv

private lemma reduce_pair {a b g : ℕ} (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) :
    volume.real (bad (g*a) ∩ bad (g*b)) = volume.real (bad a ∩ bad b) := by
  have h := (Conjectures.LonelyRunner.PeriodicTimeSplittingAndSpeedDilation.2.2
    {a,b} (by simp [ha,hb]) g hg).2.2.1
  let allB := fun T : Finset ℕ => {t ∈ Set.Ioo (0 : ℝ) 1 | ∀ v ∈ T, t ∈ bad v}
  change volume.real (allB (({a,b} : Finset ℕ).image (fun v => g*v))) =
    volume.real (allB {a,b}) at h
  have e (x y : ℕ) : allB {x,y} = bad x ∩ bad y := by
    ext t
    simp [allB, bad] <;> tauto
  simpa only [Finset.image_insert, Finset.image_singleton, e] using h

private lemma coprime_lower {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : Nat.gcd b a = 1) :
    (1 : ℝ)/100 - 1/(10 * (b : ℝ)) ≤ volume.real (bad a ∩ bad b) := by
  let K := b - b / 10
  have hw : (b : ℝ) * (1 - 1/10) ≤ K := by
    have hn : 9 * b ≤ 10 * K := by dsimp [K]; omega
    have hn' : 9 * (b : ℝ) ≤ 10 * (K : ℝ) := by exact_mod_cast hn
    linarith
  have ha' : MeasurableSet (arc a)ᶜ := (arc_meas a).compl
  have hp (t : ℝ) : t + 1 ∈ (arc a)ᶜ ↔ t ∈ (arc a)ᶜ := not_congr (periodic_arc a t)
  have g := grid hb hc (arc_meas b) ha' (periodic_arc b) hp
    (invariant_arc hb (dvd_refl b)) (1/10) 1 hw
    (fun t ht => ⟨le_of_not_gt ht, Int.fract_lt_one _⟩)
  have hsum : mass (arc b) ≤ mass (arc b ∩ arc a) + mass (arc b ∩ (arc a)ᶜ) := by
    unfold mass
    have eq : Set.Ioo (0 : ℝ) 1 ∩ arc b =
        (Set.Ioo 0 1 ∩ (arc b ∩ arc a)) ∪ (Set.Ioo 0 1 ∩ (arc b ∩ (arc a)ᶜ)) := by
      ext t
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      tauto
    rw [eq]
    exact measureReal_union_le _ _
  rw [one hb] at g hsum
  rw [two ha hb, Set.inter_comm (arc a)]
  have he : 10 * K ≤ 9 * b + 10 := by dsimp [K]; omega
  have he' : 10 * (K : ℝ) ≤ 9 * (b : ℝ) + 10 := by exact_mod_cast he
  have hb' : (0 : ℝ) < b := by positivity
  have hl : (1 : ℝ)/100 - 1/(10 * b) ≤ 1/10 - (1/10) * K / b := by
    field_simp <;> linarith
  linarith only [hl, hsum, g]

private lemma lower {v c : ℕ} (hv : 0 < v) (hc : 0 < c) :
    (1 : ℝ)/100 - (Nat.gcd v c : ℝ)/(10*(c : ℝ)) ≤ volume.real (bad v ∩ bad c) := by
  let g := Nat.gcd v c
  let a := v/g
  let b := c/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left c hv
  have ea : g*a = v := Nat.mul_div_cancel' (Nat.gcd_dvd_left v c)
  have eb : g*b = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right v c)
  have ha : 0 < a := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at ea; omega)
  have hb : 0 < b := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at eb; omega)
  have cp : Nat.gcd b a = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← Nat.gcd_mul_left, eb, ea, Nat.gcd_comm, mul_one]
  have h := coprime_lower ha hb cp
  rw [← reduce_pair ha hb hg, ea, eb] at h
  have ee : (Nat.gcd v c : ℝ)/(10*(c : ℝ)) = 1/(10*(b : ℝ)) := by
    change (g : ℝ) / (10 * (c : ℝ)) = _
    have ec : (c : ℝ) = (g : ℝ)*b := by exact_mod_cast eb.symm
    rw [ec]
    field_simp
  rw [ee]
  exact h


-- On this range the half-open arc has no contribution from the two neighboring turns.
private lemma narrow {x : ℝ} (lo : -(19/20) ≤ x) (hi : x < 19/20) :
    Int.fract (x + 1/20) < 1/10 ↔ -(1/20) ≤ x ∧ x < 1/20 := by
  constructor
  · intro h
    have h0 := Int.fract_nonneg (x + 1/20)
    unfold Int.fract at h h0
    have low : (-1 : ℝ) < (⌊x + 1/20⌋ : ℝ) := by linarith
    have high : (⌊x + 1/20⌋ : ℝ) < 1 := by linarith
    have low' : (-1 : ℤ) < ⌊x + 1/20⌋ := by exact_mod_cast low
    have high' : ⌊x + 1/20⌋ < 1 := by exact_mod_cast high
    have e : ⌊x + 1/20⌋ = 0 := by omega
    rw [e, Int.cast_zero] at h h0
    constructor <;> linarith
  · rintro ⟨hl,hr⟩
    have e : ⌊x + 1/20⌋ = 0 := by
      rw [Int.floor_eq_iff, Int.cast_zero]
      constructor <;> linarith
    unfold Int.fract
    rw [e, Int.cast_zero]
    linarith

private lemma shrink {a b t : ℝ} (hab : a ≤ b) (hba : b ≤ 19*a)
    (ha : 0 < a) (ht : -(1/20) ≤ a*t ∧ a*t < 1/20) :
    -(19/20) ≤ b*t ∧ b*t < 19/20 := by
  rcases le_total 0 t with h | h
  · have h1 := mul_le_mul_of_nonneg_right hba h
    have h2 := mul_nonneg (ha.le.trans hab) h
    constructor <;> linarith
  · have h1 := mul_le_mul_of_nonpos_right hba h
    have h2 := mul_nonpos_of_nonneg_of_nonpos (ha.le.trans hab) h
    constructor <;> linarith

private lemma smaller {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ht : -(1/20) ≤ b*t ∧ b*t < 1/20) :
    -(1/20) ≤ a*t ∧ a*t < 1/20 := by
  rcases le_total 0 t with h | h
  · have h1 := mul_le_mul_of_nonneg_right hab h
    have h2 := mul_nonneg ha.le h
    constructor <;> linarith
  · have h1 := mul_le_mul_of_nonpos_right hab h
    have h2 := mul_nonpos_of_nonneg_of_nonpos ha.le h
    constructor <;> linarith

private lemma central {b c : ℕ} (hb : 1 < b) (hc : b < c) (hb' : b ≤ 19) (hc' : c ≤ 19*b) :
    volume.real (bad 1 ∩ bad b ∩ bad c) = 1/(10*(c : ℝ)) := by
  have bp : 0 < b := by omega
  have cp : 0 < c := by omega
  have bp' : (0 : ℝ) < b := by positivity
  have cp' : (0 : ℝ) < c := by positivity
  have B : (1 : ℝ) ≤ b := by exact_mod_cast hb.le
  have C : (b : ℝ) ≤ c := by exact_mod_cast hc.le
  have B' : (b : ℝ) ≤ 19 := by exact_mod_cast hb'
  have C' : (c : ℝ) ≤ 19*b := by exact_mod_cast hc'
  let E := arc 1 ∩ arc b ∩ arc c
  have em : MeasurableSet E := ((arc_meas 1).inter (arc_meas b)).inter (arc_meas c)
  have ep (t : ℝ) : t+1 ∈ E ↔ t ∈ E :=
    and_congr (and_congr (periodic_arc 1 t) (periodic_arc b t)) (periodic_arc c t)
  have eq : {t ∈ Set.Ico (-1/20 : ℝ) (-1/20+1) | t ∈ E} =
      Set.Ico (-(1/20)/(c : ℝ)) ((1/20)/(c : ℝ)) := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_Ico, E, Set.mem_inter_iff, arc, Nat.cast_one, one_mul,
      div_le_iff₀ cp', lt_div_iff₀ cp']
    rw [mul_comm t (c : ℝ)]
    constructor
    · rintro ⟨⟨l,r⟩, ⟨h1,h2⟩,h3⟩
      have t1 := (narrow (x := t) (by linarith) (by linarith)).mp h1
      have tb := shrink (a := 1) (b := b) (t := t) B (by linarith) (by norm_num)
        (by simpa only [one_mul] using t1)
      have t2 := (narrow tb.1 tb.2).mp h2
      have tc := shrink C C' bp' t2
      exact (narrow tc.1 tc.2).mp h3
    · intro h
      have t2 := smaller bp' C h
      have t1 := smaller (by norm_num : (0 : ℝ) < 1) B t2
      rw [one_mul] at t1
      refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, ?_⟩
      · exact (narrow (x := t) (by linarith) (by linarith)).mpr t1
      · exact (narrow (x := b*t) (by linarith) (by linarith)).mpr t2
      · exact (narrow (x := c*t) (by linarith) (by linarith)).mpr h
  rw [three (by decide : 0 < 1) bp cp]
  change volume.real (Set.Ioo (0 : ℝ) 1 ∩ E) = _
  have sp := Conjectures.LonelyRunner.PeriodicTimeSplittingAndSpeedDilation.1
    1 (by decide) E em ep (-1/20)
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero,
    Nat.cast_one, div_one] at sp
  rw [sp, eq, measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal]
  · ring
  · have h : (0 : ℝ) < (1/20)/(c : ℝ) := by positivity
    rw [neg_div]
    linarith

end LrArcGrid

open LrArcGrid

theorem Conjectures.LonelyRunner.PrimitiveTripleGridAndCentralArcBounds : (by
  classical
  exact
    let bad : ℕ → Set ℝ := fun v => {t ∈ Set.Ioo (0 : ℝ) 1 |
      min (Int.fract ((v : ℝ) * t)) (1 - Int.fract ((v : ℝ) * t)) ≤ 1 / 20}
    let vol : Set ℝ → ℝ := fun s => MeasureTheory.volume.real s
    (∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → Nat.gcd (Nat.gcd x y) z = 1 →
      let d := Nat.gcd x y
      vol (bad x ∩ bad y ∩ bad z) ≤ vol (bad x ∩ bad y) * (↑((d+9)/10) : ℝ) / d) ∧
    (∀ b c : ℕ, 1 < b → b < c → b ≤ 19 → c ≤ 19*b →
      vol (bad 1 ∩ bad b ∩ bad c) = 1/(10*(c : ℝ))) ∧
    ∀ v c : ℕ, 0 < v → v < c →
      (1 : ℝ)/100 - (Nat.gcd v c : ℝ)/(10*(c : ℝ)) ≤ vol (bad v ∩ bad c)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x y z hx hy hz hc
    let d := Nat.gcd x y
    have hd : 0 < d := Nat.gcd_pos_of_pos_left y hx
    have hw : (d : ℝ) * (1/10 - 0) ≤ (↑((d+9)/10 : ℕ) : ℝ) := by
      have he : d ≤ 10 * ((d+9)/10) := by omega
      have he' : (d : ℝ) ≤ 10 * (↑((d+9)/10 : ℕ) : ℝ) := by exact_mod_cast he
      linarith
    have h := grid hd hc ((arc_meas x).inter (arc_meas y)) (arc_meas z)
      (fun t => and_congr (periodic_arc x t) (periodic_arc y t)) (periodic_arc z)
      (fun t j => and_congr (invariant_arc hd (Nat.gcd_dvd_left x y) t j)
        (invariant_arc hd (Nat.gcd_dvd_right x y) t j))
      0 (1/10) hw (fun t ht => ⟨Int.fract_nonneg _, ht⟩)
    rw [← three hx hy hz, ← two hx hy] at h
    exact h
  · intro b c hb hc hb' hc'
    exact central hb hc hb' hc'
  · intro v c hv hc
    exact lower hv (lt_trans hv hc)

end


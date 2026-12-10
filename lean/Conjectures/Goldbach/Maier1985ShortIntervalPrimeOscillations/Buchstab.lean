import Mathlib
import Lib.Speed

noncomputable section

namespace Conjectures.Goldbach.Maier1985.Buchstab

open Real Set Filter Topology MeasureTheory

/-- Piecewise recursive definition of the Buchstab function on `[1, k + 2]`. -/
def buchstabAux : ℕ → ℝ → ℝ
  | 0, u => if 1 ≤ u then 1 / u else 0
  | k + 1, u =>
      if u ≤ (k + 2 : ℝ) then buchstabAux k u
      else
        (((k + 2 : ℝ) * buchstabAux k (k + 2 : ℝ)) +
          ∫ t in (k + 2 : ℝ)..u, buchstabAux k (t - 1)) / u

/-- The Buchstab function `ω : ℝ → ℝ` on `[1, ∞)` (zero for `u < 1`). -/
def buchstab (u : ℝ) : ℝ :=
  buchstabAux (Nat.floor u) u

lemma buchstabAux_eq_of_le {k m : ℕ} (hkm : k ≤ m) {u : ℝ} (hu : u ≤ (k + 2 : ℝ)) :
    buchstabAux m u = buchstabAux k u := by
  induction m with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
    subst hk0
    rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · rfl
    · have hle : k ≤ m := Nat.lt_succ_iff.mp hlt
      have hu' : u ≤ (m + 2 : ℝ) := by
        have hkmR : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
        linarith
      simp only [buchstabAux, hu', ↓reduceIte]
      exact ih hle

lemma buchstab_eq_aux {k : ℕ} {u : ℝ} (hu : u ≤ (k + 2 : ℝ)) :
    buchstab u = buchstabAux k u := by
  unfold buchstab
  by_cases hkn : k ≤ Nat.floor u
  · exact buchstabAux_eq_of_le hkn hu
  · have hnk : Nat.floor u ≤ k := le_of_not_ge hkn
    have hun : u ≤ (Nat.floor u + 2 : ℝ) := by
      by_cases hu0 : 0 ≤ u
      · have hlt : u < (Nat.floor u : ℝ) + 1 := Nat.lt_floor_add_one u
        linarith
      · have hfl : Nat.floor u = 0 := Nat.floor_of_nonpos (le_of_not_ge hu0)
        rw [hfl]
        linarith
    exact (buchstabAux_eq_of_le hnk hun).symm

lemma buchstab_of_lt_one {u : ℝ} (hu : u < 1) : buchstab u = 0 := by
  rw [buchstab_eq_aux (k := 0) (by linarith)]
  simp only [buchstabAux, not_le.mpr hu, ↓reduceIte]

lemma buchstab_eq_inv {u : ℝ} (h1 : 1 ≤ u) (h2 : u ≤ 2) : buchstab u = 1 / u := by
  rw [buchstab_eq_aux (k := 0) (by linarith)]
  simp only [buchstabAux, h1, ↓reduceIte]

lemma buchstab_step_formula {k : ℕ} {u : ℝ} (hlo : (k + 2 : ℝ) ≤ u) (hhi : u ≤ (k + 3 : ℝ)) :
    buchstab u =
      (((k + 2 : ℝ) * buchstab (k + 2 : ℝ)) +
        ∫ t in (k + 2 : ℝ)..u, buchstab (t - 1)) / u := by
  have hk2 : (k + 2 : ℝ) ≤ (k + 2 : ℝ) := le_rfl
  have hbu : buchstab u = buchstabAux (k + 1) u := by
    apply buchstab_eq_aux
    push_cast
    linarith
  have hbk : buchstab (k + 2 : ℝ) = buchstabAux k (k + 2 : ℝ) := buchstab_eq_aux hk2
  rw [hbu, hbk]
  by_cases heq : u = (k + 2 : ℝ)
  · subst heq
    simp only [buchstabAux, le_refl, ↓reduceIte, intervalIntegral.integral_same, add_zero]
    have hpos : (k + 2 : ℝ) ≠ 0 := by positivity
    field_simp [hpos]
  · have hlt : ¬ u ≤ (k + 2 : ℝ) := not_le.mpr (lt_of_le_of_ne hlo (Ne.symm heq))
    simp only [buchstabAux, hlt, ↓reduceIte]
    congr 2
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hlo] at ht
    exact (buchstab_eq_aux (k := k) (by linarith [ht.2])).symm

lemma continuousOn_buchstab_Icc (k : ℕ) :
    ContinuousOn buchstab (Set.Icc (1 : ℝ) (k + 2 : ℝ)) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_add]
    have h1 : ContinuousOn (fun u : ℝ => 1 / u) (Set.Icc (1 : ℝ) 2) := by
      apply ContinuousOn.div continuousOn_const continuousOn_id
      intro x hx
      dsimp only [id_eq]
      linarith [hx.1]
    exact h1.congr (fun u hu => buchstab_eq_inv hu.1 hu.2)
  | succ k ih =>
    have hEqUnion :
        Set.Icc (1 : ℝ) ((k + 1 : ℕ) + 2 : ℝ) =
          Set.Icc (1 : ℝ) (k + 2 : ℝ) ∪ Set.Icc (k + 2 : ℝ) (k + 3 : ℝ) := by
      have h12 : (1 : ℝ) ≤ (k + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h23 : (k + 2 : ℝ) ≤ (k + 3 : ℝ) := by linarith
      rw [Set.Icc_union_Icc_eq_Icc h12 h23]
      push_cast
      ring_nf
    rw [hEqUnion]
    apply ContinuousOn.union_of_isClosed ih _ isClosed_Icc isClosed_Icc
    have hShift : ContinuousOn (fun t : ℝ => buchstab (t - 1)) (Set.Icc (k + 2 : ℝ) (k + 3 : ℝ)) := by
      apply ih.comp (continuous_id.sub continuous_const).continuousOn
      intro t ht
      change 1 ≤ t - 1 ∧ t - 1 ≤ (k : ℝ) + 2
      constructor <;> linarith [ht.1, ht.2, Nat.cast_nonneg (α := ℝ) k]
    have hIntOn : IntegrableOn (fun t : ℝ => buchstab (t - 1))
        (Set.uIcc (k + 2 : ℝ) (k + 3 : ℝ)) volume := by
      rw [Set.uIcc_of_le (by linarith : (k + 2 : ℝ) ≤ k + 3)]
      exact hShift.integrableOn_Icc
    have hPrim : ContinuousOn (fun u : ℝ => ∫ t in (k + 2 : ℝ)..u, buchstab (t - 1))
        (Set.Icc (k + 2 : ℝ) (k + 3 : ℝ)) := by
      have h := intervalIntegral.continuousOn_primitive_interval hIntOn
      rwa [Set.uIcc_of_le (by linarith : (k + 2 : ℝ) ≤ k + 3)] at h
    have hExpr : ContinuousOn
        (fun u : ℝ => (((k + 2 : ℝ) * buchstab (k + 2 : ℝ)) +
          ∫ t in (k + 2 : ℝ)..u, buchstab (t - 1)) / u)
        (Set.Icc (k + 2 : ℝ) (k + 3 : ℝ)) := by
      apply ContinuousOn.div (continuousOn_const.add hPrim) continuousOn_id
      intro x hx
      dsimp only [id_eq]
      linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
    exact hExpr.congr (fun u hu => buchstab_step_formula hu.1 hu.2)

lemma continuousOn_buchstab_Ici : ContinuousOn buchstab (Set.Ici (1 : ℝ)) := by
  intro x hx
  have hmem : Set.Icc (1 : ℝ) ((Nat.floor x + 1 : ℕ) + 2 : ℝ) ∈ 𝓝[Set.Ici (1 : ℝ)] x := by
    have hlt : x < ((Nat.floor x + 1 : ℕ) + 2 : ℝ) := by
      have h1 : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
      push_cast
      linarith
    have hsub : Set.Ici (1 : ℝ) ∩ Set.Iio ((Nat.floor x + 1 : ℕ) + 2 : ℝ) ⊆
        Set.Icc (1 : ℝ) ((Nat.floor x + 1 : ℕ) + 2 : ℝ) := by
      intro y hy
      exact ⟨hy.1, le_of_lt hy.2⟩
    refine Filter.mem_of_superset ?_ hsub
    exact inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds hlt)
  have hcont := continuousOn_buchstab_Icc (Nat.floor x + 1) x ⟨hx, by
    have h1 : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
    push_cast
    linarith⟩
  exact hcont.mono_of_mem_nhdsWithin hmem

lemma intervalIntegrable_buchstab_sub_one {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => buchstab (t - 1)) volume a b := by
  have hcont : ContinuousOn (fun t : ℝ => buchstab (t - 1)) (Set.Icc a b) := by
    apply continuousOn_buchstab_Ici.comp (continuous_id.sub continuous_const).continuousOn
    intro t ht
    change 1 ≤ t - 1
    linarith [ht.1]
  exact hcont.intervalIntegrable_of_Icc hab

lemma buchstab_integral_from_two_aux (k : ℕ) :
    ∀ u : ℝ, 2 ≤ u → u ≤ (k + 2 : ℝ) →
      u * buchstab u = 1 + ∫ t in (2 : ℝ)..u, buchstab (t - 1) := by
  induction k with
  | zero =>
    intro u h2 hu
    simp only [Nat.cast_zero, zero_add] at hu
    have heq : u = 2 := le_antisymm hu h2
    subst heq
    rw [buchstab_eq_inv (by norm_num) (by norm_num), intervalIntegral.integral_same]
    norm_num
  | succ k ih =>
    intro u h2 hu
    by_cases hle : u ≤ (k + 2 : ℝ)
    · exact ih u h2 hle
    · have hge : (k + 2 : ℝ) ≤ u := le_of_not_ge hle
      have hhi : u ≤ (k + 3 : ℝ) := by push_cast at hu; linarith
      have hstep := buchstab_step_formula (k := k) hge hhi
      have hu0 : u ≠ 0 := by linarith
      have hmul : u * buchstab u = (k + 2 : ℝ) * buchstab (k + 2 : ℝ) +
          ∫ t in (k + 2 : ℝ)..u, buchstab (t - 1) := by
        rw [hstep]
        field_simp [hu0]
      have hk2_ge : (2 : ℝ) ≤ (k + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hprev := ih (k + 2 : ℝ) hk2_ge le_rfl
      have hInt1 := intervalIntegrable_buchstab_sub_one (le_refl (2 : ℝ)) hk2_ge
      have hInt2 := intervalIntegrable_buchstab_sub_one hk2_ge hge
      rw [hmul, hprev, add_assoc, intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2]

lemma buchstab_integral_eq {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * buchstab b - a * buchstab a = ∫ t in a..b, buchstab (t - 1) := by
  have hb : 2 ≤ b := ha.trans hab
  have hfa := buchstab_integral_from_two_aux (Nat.floor a) a ha (by
    have h1 : a < (Nat.floor a : ℝ) + 1 := Nat.lt_floor_add_one a
    linarith)
  have hfb := buchstab_integral_from_two_aux (Nat.floor b) b hb (by
    have h1 : b < (Nat.floor b : ℝ) + 1 := Nat.lt_floor_add_one b
    linarith)
  have hInt1 := intervalIntegrable_buchstab_sub_one (le_refl (2 : ℝ)) ha
  have hInt2 := intervalIntegrable_buchstab_sub_one ha hab
  rw [hfb, hfa, ← intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2]
  ring

lemma buchstab_hasDerivAt {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun x : ℝ => x * buchstab x) (buchstab (u - 1)) u := by
  have hInt : IntervalIntegrable (fun t : ℝ => buchstab (t - 1)) volume 2 u :=
    intervalIntegrable_buchstab_sub_one le_rfl hu.le
  have hCont : ContinuousOn (fun t : ℝ => buchstab (t - 1)) (Set.Ioi (2 : ℝ)) := by
    apply continuousOn_buchstab_Ici.comp (continuous_id.sub continuous_const).continuousOn
    intro t ht
    change 1 ≤ t - 1
    linarith [Set.mem_Ioi.mp ht]
  have hMeas : StronglyMeasurableAtFilter (fun t : ℝ => buchstab (t - 1)) (𝓝 u) volume :=
    hCont.stronglyMeasurableAtFilter isOpen_Ioi u hu
  have hContAt : ContinuousAt (fun t : ℝ => buchstab (t - 1)) u :=
    hCont.continuousAt (isOpen_Ioi.mem_nhds hu)
  have hDerivInt : HasDerivAt (fun x : ℝ => 1 + ∫ t in (2 : ℝ)..x, buchstab (t - 1))
      (buchstab (u - 1)) u := by
    have h0 := intervalIntegral.integral_hasDerivAt_right hInt hMeas hContAt
    exact h0.const_add 1
  refine hDerivInt.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds (by exact hu : u ∈ Set.Ioi (2 : ℝ))] with x hx
  have hx2 : 2 ≤ x := le_of_lt (Set.mem_Ioi.mp hx)
  exact buchstab_integral_from_two_aux (Nat.floor x) x hx2 (by
    have h1 : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
    linarith)

private lemma intervalIntegral_nonpos_of_le {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, f x ≤ 0) :
    ∫ x in a..b, f x ≤ 0 := by
  have h := intervalIntegral.integral_nonneg (μ := volume) hab (f := fun x => -f x)
    (fun x hx => neg_nonneg.mpr (hf x hx))
  rw [intervalIntegral.integral_neg] at h
  linarith

lemma buchstab_sub_const_eq {a b c : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * (buchstab b - c) = a * (buchstab a - c) + ∫ t in a..b, (buchstab (t - 1) - c) := by
  have hInt1 := intervalIntegrable_buchstab_sub_one ha hab
  have hInt2 : IntervalIntegrable (fun _ : ℝ => c) volume a b := intervalIntegrable_const
  rw [intervalIntegral.integral_sub hInt1 hInt2, intervalIntegral.integral_const, smul_eq_mul]
  have heq := buchstab_integral_eq ha hab
  linarith

lemma buchstab_ge_of_Icc {a c : ℝ} (ha : 1 ≤ a)
    (hc : ∀ t ∈ Set.Icc a (a + 1), c ≤ buchstab t) :
    ∀ v : ℝ, a ≤ v → c ≤ buchstab v := by
  have hstep : ∀ k : ℕ, ∀ v ∈ Set.Icc (a + k) (a + k + 1), c ≤ buchstab v := by
    intro k
    induction k with
    | zero =>
      intro v hv
      simp only [Nat.cast_zero, add_zero] at hv
      exact hc v hv
    | succ k ih =>
      intro v hv
      have hlo : a + k + 1 ≤ v := by push_cast at hv; linarith [hv.1]
      have hhi : v ≤ a + k + 2 := by push_cast at hv; linarith [hv.2]
      have hge2 : 2 ≤ a + k + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hvpos : 0 < v := by linarith
      have heq := buchstab_sub_const_eq (c := c) hge2 hlo
      have hstart : c ≤ buchstab (a + k + 1) := ih (a + k + 1) ⟨by linarith, le_rfl⟩
      have hIntNonneg : 0 ≤ ∫ t in (a + k + 1)..v, (buchstab (t - 1) - c) := by
        apply intervalIntegral.integral_nonneg hlo
        intro t ht
        have hmem : t - 1 ∈ Set.Icc (a + k) (a + k + 1) := by
          constructor <;> linarith [ht.1, ht.2]
        linarith [ih (t - 1) hmem]
      have hmul : 0 ≤ v * (buchstab v - c) := by
        rw [heq]
        have h1 : 0 ≤ (a + k + 1) * (buchstab (a + k + 1) - c) :=
          mul_nonneg (by linarith) (sub_nonneg.mpr hstart)
        linarith
      have hsub : 0 ≤ buchstab v - c := nonneg_of_mul_nonneg_right hmul hvpos
      linarith
  intro v hv
  let k : ℕ := Nat.floor (v - a)
  have hk1 : (k : ℝ) ≤ v - a := Nat.floor_le (sub_nonneg.mpr hv)
  have hk2 : v - a < (k : ℝ) + 1 := Nat.lt_floor_add_one (v - a)
  exact hstep k v ⟨by linarith, by linarith⟩

lemma buchstab_le_of_Icc {a c : ℝ} (ha : 1 ≤ a)
    (hc : ∀ t ∈ Set.Icc a (a + 1), buchstab t ≤ c) :
    ∀ v : ℝ, a ≤ v → buchstab v ≤ c := by
  have hstep : ∀ k : ℕ, ∀ v ∈ Set.Icc (a + k) (a + k + 1), buchstab v ≤ c := by
    intro k
    induction k with
    | zero =>
      intro v hv
      simp only [Nat.cast_zero, add_zero] at hv
      exact hc v hv
    | succ k ih =>
      intro v hv
      have hlo : a + k + 1 ≤ v := by push_cast at hv; linarith [hv.1]
      have hhi : v ≤ a + k + 2 := by push_cast at hv; linarith [hv.2]
      have hge2 : 2 ≤ a + k + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hvpos : 0 < v := by linarith
      have heq := buchstab_sub_const_eq (c := c) hge2 hlo
      have hstart : buchstab (a + k + 1) ≤ c := ih (a + k + 1) ⟨by linarith, le_rfl⟩
      have hIntNonpos : ∫ t in (a + k + 1)..v, (buchstab (t - 1) - c) ≤ 0 := by
        apply intervalIntegral_nonpos_of_le hlo
        intro t ht
        have hmem : t - 1 ∈ Set.Icc (a + k) (a + k + 1) := by
          constructor <;> linarith [ht.1, ht.2]
        linarith [ih (t - 1) hmem]
      have hmul : v * (buchstab v - c) ≤ 0 := by
        rw [heq]
        have h1 : (a + k + 1) * (buchstab (a + k + 1) - c) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hstart)
        linarith
      have hsub : buchstab v - c ≤ 0 := nonpos_of_mul_nonpos_right hmul hvpos
      linarith
  intro v hv
  let k : ℕ := Nat.floor (v - a)
  have hk1 : (k : ℝ) ≤ v - a := Nat.floor_le (sub_nonneg.mpr hv)
  have hk2 : v - a < (k : ℝ) + 1 := Nat.lt_floor_add_one (v - a)
  exact hstep k v ⟨by linarith, by linarith⟩

lemma buchstab_mem_Icc {u : ℝ} (hu : 1 ≤ u) :
    (1 / 2 : ℝ) ≤ buchstab u ∧ buchstab u ≤ 1 := by
  constructor
  · apply buchstab_ge_of_Icc (a := 1) le_rfl _ u hu
    intro t ht
    rw [buchstab_eq_inv ht.1 (by linarith [ht.2])]
    have ht0 : (0 : ℝ) < t := by linarith [ht.1]
    rw [le_div_iff₀ ht0]
    linarith [ht.2]
  · apply buchstab_le_of_Icc (a := 1) le_rfl _ u hu
    intro t ht
    rw [buchstab_eq_inv ht.1 (by linarith [ht.2])]
    exact div_le_one_of_le₀ ht.1 (by linarith [ht.1])

/-- Upper and lower envelopes on unit intervals `[k + 1, k + 2]`. -/
def buchstabSup (k : ℕ) : ℝ :=
  sSup (buchstab '' Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2))

def buchstabInf (k : ℕ) : ℝ :=
  sInf (buchstab '' Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2))

lemma buchstab_img_compact (k : ℕ) :
    IsCompact (buchstab '' Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2)) := by
  apply isCompact_Icc.image_of_continuousOn
  apply continuousOn_buchstab_Ici.mono
  intro t ht
  change 1 ≤ t
  linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]

lemma buchstab_img_nonempty (k : ℕ) :
    (buchstab '' Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2)).Nonempty :=
  ⟨buchstab ((k : ℝ) + 1), (k : ℝ) + 1, ⟨le_rfl, by linarith⟩, rfl⟩

lemma le_buchstabSup {k : ℕ} {t : ℝ} (ht : t ∈ Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2)) :
    buchstab t ≤ buchstabSup k :=
  le_csSup (buchstab_img_compact k).bddAbove ⟨t, ht, rfl⟩

lemma buchstabInf_le {k : ℕ} {t : ℝ} (ht : t ∈ Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2)) :
    buchstabInf k ≤ buchstab t :=
  csInf_le (buchstab_img_compact k).bddBelow ⟨t, ht, rfl⟩

lemma buchstabInf_le_buchstabSup (k : ℕ) : buchstabInf k ≤ buchstabSup k := by
  have h1 := buchstabInf_le (k := k) (t := (k : ℝ) + 1) ⟨le_rfl, by linarith⟩
  have h2 := le_buchstabSup (k := k) (t := (k : ℝ) + 1) ⟨le_rfl, by linarith⟩
  linarith

lemma buchstabSup_le_of_forall {k : ℕ} {c : ℝ}
    (hc : ∀ t ∈ Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2), buchstab t ≤ c) :
    buchstabSup k ≤ c := by
  apply csSup_le (buchstab_img_nonempty k)
  rintro _ ⟨t, ht, rfl⟩
  exact hc t ht

lemma le_buchstabInf_of_forall {k : ℕ} {c : ℝ}
    (hc : ∀ t ∈ Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2), c ≤ buchstab t) :
    c ≤ buchstabInf k := by
  apply le_csInf (buchstab_img_nonempty k)
  rintro _ ⟨t, ht, rfl⟩
  exact hc t ht

lemma buchstabSup_antitone_step (k : ℕ) : buchstabSup (k + 1) ≤ buchstabSup k := by
  apply buchstabSup_le_of_forall
  intro v hv
  apply buchstab_le_of_Icc (a := (k : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  · intro t ht
    exact le_buchstabSup ⟨ht.1, by linarith [ht.2]⟩
  · push_cast at hv
    linarith [hv.1]

lemma buchstabInf_monotone_step (k : ℕ) : buchstabInf k ≤ buchstabInf (k + 1) := by
  apply le_buchstabInf_of_forall
  intro v hv
  apply buchstab_ge_of_Icc (a := (k : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  · intro t ht
    exact buchstabInf_le ⟨ht.1, by linarith [ht.2]⟩
  · push_cast at hv
    linarith [hv.1]

lemma buchstab_osc_contract (k : ℕ) :
    buchstabSup (k + 1) - buchstabInf (k + 1) ≤ (3 / 4 : ℝ) * (buchstabSup k - buchstabInf k) := by
  set M := buchstabSup k
  set m := buchstabInf k
  have hmM : m ≤ M := buchstabInf_le_buchstabSup k
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  by_cases hmid : buchstab ((k : ℝ) + 2) ≤ (M + m) / 2
  · have hM1 : buchstabSup (k + 1) ≤ M - (1 / 4 : ℝ) * (M - m) := by
      apply buchstabSup_le_of_forall
      intro v hv
      have hlo : (k : ℝ) + 2 ≤ v := by push_cast at hv; linarith [hv.1]
      have hhi : v ≤ (k : ℝ) + 3 := by push_cast at hv; linarith [hv.2]
      have hvpos : 0 < v := by linarith
      have heq := buchstab_sub_const_eq (c := M) (by linarith) hlo
      have hIntNonpos : ∫ t in ((k : ℝ) + 2)..v, (buchstab (t - 1) - M) ≤ 0 := by
        apply intervalIntegral_nonpos_of_le hlo
        intro t ht
        have hmem : t - 1 ∈ Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2) := by
          constructor <;> linarith [ht.1, ht.2]
        linarith [le_buchstabSup hmem]
      have hstart : ((k : ℝ) + 2) * (buchstab ((k : ℝ) + 2) - M) ≤
          -((k : ℝ) + 2) * ((M - m) / 2) := by
        nlinarith
      have hmul : v * (buchstab v - M) ≤ -((k : ℝ) + 2) * ((M - m) / 2) := by linarith
      have hratio : ((k : ℝ) + 3) / 4 ≤ ((k : ℝ) + 2) / 2 := by linarith
      have hvbound : v * ((1 / 4 : ℝ) * (M - m)) ≤ ((k : ℝ) + 2) * ((M - m) / 2) := by
        nlinarith
      have hfinal : v * (buchstab v - (M - (1 / 4 : ℝ) * (M - m))) ≤ 0 := by nlinarith
      have hsub := nonpos_of_mul_nonpos_right hfinal hvpos
      linarith
    have hm1 : m ≤ buchstabInf (k + 1) := buchstabInf_monotone_step k
    linarith
  · have hmid' : (M + m) / 2 ≤ buchstab ((k : ℝ) + 2) := le_of_not_ge hmid
    have hm1 : m + (1 / 4 : ℝ) * (M - m) ≤ buchstabInf (k + 1) := by
      apply le_buchstabInf_of_forall
      intro v hv
      have hlo : (k : ℝ) + 2 ≤ v := by push_cast at hv; linarith [hv.1]
      have hhi : v ≤ (k : ℝ) + 3 := by push_cast at hv; linarith [hv.2]
      have hvpos : 0 < v := by linarith
      have heq := buchstab_sub_const_eq (c := m) (by linarith) hlo
      have hIntNonneg : 0 ≤ ∫ t in ((k : ℝ) + 2)..v, (buchstab (t - 1) - m) := by
        apply intervalIntegral.integral_nonneg hlo
        intro t ht
        have hmem : t - 1 ∈ Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2) := by
          constructor <;> linarith [ht.1, ht.2]
        linarith [buchstabInf_le hmem]
      have hstart : ((k : ℝ) + 2) * ((M - m) / 2) ≤
          ((k : ℝ) + 2) * (buchstab ((k : ℝ) + 2) - m) := by
        nlinarith
      have hmul : ((k : ℝ) + 2) * ((M - m) / 2) ≤ v * (buchstab v - m) := by linarith
      have hvbound : v * ((1 / 4 : ℝ) * (M - m)) ≤ ((k : ℝ) + 2) * ((M - m) / 2) := by
        nlinarith
      have hfinal : 0 ≤ v * (buchstab v - (m + (1 / 4 : ℝ) * (M - m))) := by nlinarith
      have hsub := nonneg_of_mul_nonneg_right hfinal hvpos
      linarith
    have hM1 : buchstabSup (k + 1) ≤ M := buchstabSup_antitone_step k
    linarith

lemma buchstab_osc_pow (k : ℕ) :
    buchstabSup k - buchstabInf k ≤ (3 / 4 : ℝ) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    have hM : buchstabSup 0 ≤ 1 := by
      apply buchstabSup_le_of_forall
      intro t ht
      exact (buchstab_mem_Icc (by linarith [ht.1])).2
    have hm : (1 / 2 : ℝ) ≤ buchstabInf 0 := by
      apply le_buchstabInf_of_forall
      intro t ht
      exact (buchstab_mem_Icc (by linarith [ht.1])).1
    linarith
  | succ k ih =>
    rw [pow_succ']
    exact (buchstab_osc_contract k).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

lemma buchstab_exists_limit :
    ∃ L : ℝ, Tendsto buchstab atTop (𝓝 L) := by
  have hmono : Monotone buchstabInf := monotone_nat_of_le_succ buchstabInf_monotone_step
  have hbdd : BddAbove (Set.range buchstabInf) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hle := buchstabInf_le (k := k) (t := (k : ℝ) + 1) ⟨le_rfl, by linarith⟩
    exact hle.trans (buchstab_mem_Icc (by linarith [Nat.cast_nonneg (α := ℝ) k])).2
  set L := ⨆ k : ℕ, buchstabInf k
  have hInfLim : Tendsto buchstabInf atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbdd
  have hOscLim : Tendsto (fun k : ℕ => buchstabSup k - buchstabInf k) atTop (𝓝 0) := by
    apply squeeze_zero (fun k => sub_nonneg.mpr (buchstabInf_le_buchstabSup k)) buchstab_osc_pow
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hSupLim : Tendsto buchstabSup atTop (𝓝 L) := by
    have h := hOscLim.add hInfLim
    simp only [sub_add_cancel, zero_add] at h
    exact h
  refine ⟨L, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K1, hK1⟩ := (Metric.tendsto_atTop.mp hInfLim) ε hε
  obtain ⟨K2, hK2⟩ := (Metric.tendsto_atTop.mp hSupLim) ε hε
  refine ⟨((max K1 K2 : ℕ) : ℝ) + 1, fun u hu => ?_⟩
  have hu1 : 1 ≤ u := by linarith [Nat.cast_nonneg (α := ℝ) (max K1 K2)]
  let k : ℕ := Nat.floor (u - 1)
  have hk_ge : max K1 K2 ≤ k := by
    apply Nat.le_floor
    linarith
  have hk1 : (k : ℝ) + 1 ≤ u := by
    have := Nat.floor_le (sub_nonneg.mpr hu1)
    linarith
  have hk2 : u ≤ (k : ℝ) + 2 := by
    have := Nat.lt_floor_add_one (u - 1)
    linarith
  have hlo : buchstabInf k ≤ buchstab u := buchstabInf_le ⟨hk1, hk2⟩
  have hhi : buchstab u ≤ buchstabSup k := le_buchstabSup ⟨hk1, hk2⟩
  have hd1 : |buchstabInf k - L| < ε := by
    simpa only [Real.dist_eq] using hK1 k (le_trans (le_max_left _ _) hk_ge)
  have hd2 : |buchstabSup k - L| < ε := by
    simpa only [Real.dist_eq] using hK2 k (le_trans (le_max_right _ _) hk_ge)
  rw [Real.dist_eq, abs_lt]
  have hd1' := abs_lt.mp hd1
  have hd2' := abs_lt.mp hd2
  constructor <;> linarith

lemma buchstab_not_const_on_unit_Icc (L : ℝ) (T : ℕ) (hT : 1 ≤ T) :
    ¬ ∀ t ∈ Set.Icc (T : ℝ) ((T : ℝ) + 1), buchstab t = L := by
  induction T with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro hconst
      have h1 := hconst 1 ⟨by norm_num, by norm_num⟩
      have h2 := hconst 2 ⟨by norm_num, by norm_num⟩
      rw [buchstab_eq_inv (by norm_num) (by norm_num)] at h1 h2
      norm_num at h1 h2
      linarith
    | succ m =>
      intro hconst
      have hm1 : 1 ≤ m + 1 := by omega
      apply ih hm1
      have hOpen : ∀ s ∈ Set.Ioo ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) + 1), buchstab s = L := by
        intro s hs
        have ht2 : 2 < s + 1 := by
          push_cast at hs
          linarith [hs.1, Nat.cast_nonneg (α := ℝ) m]
        have hd1 : HasDerivAt (fun x : ℝ => x * buchstab x) (buchstab s) (s + 1) := by
          simpa only [add_sub_cancel_right] using buchstab_hasDerivAt ht2
        have hd2 : HasDerivAt (fun x : ℝ => x * buchstab x) L (s + 1) := by
          have hlin : HasDerivAt (fun x : ℝ => x * L) L (s + 1) := by
            simpa only [one_mul] using (hasDerivAt_id' (s + 1)).mul_const L
          refine hlin.congr_of_eventuallyEq ?_
          have hIoo : s + 1 ∈ Set.Ioo ((m + 2 : ℕ) : ℝ) (((m + 2 : ℕ) : ℝ) + 1) := by
            push_cast at hs ⊢
            constructor <;> linarith [hs.1, hs.2]
          filter_upwards [isOpen_Ioo.mem_nhds hIoo] with x hx
          have hxIcc : x ∈ Set.Icc ((m + 2 : ℕ) : ℝ) (((m + 2 : ℕ) : ℝ) + 1) :=
            ⟨le_of_lt hx.1, le_of_lt hx.2⟩
          rw [hconst x hxIcc]
        exact hd1.unique hd2
      intro s hs
      have hCont : ContinuousOn buchstab (Set.Icc ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) + 1)) := by
        apply continuousOn_buchstab_Ici.mono
        intro x hx
        change 1 ≤ x
        push_cast at hx
        linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]
      have hClos : Set.Icc ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) + 1) ⊆
          closure (Set.Ioo ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) + 1)) := by
        rw [closure_Ioo (by push_cast; linarith)]
      have hEq : Set.EqOn buchstab (fun _ => L)
          (Set.Ioo ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) + 1)) := hOpen
      have hEqClos := Set.EqOn.of_subset_closure hEq hCont continuousOn_const
        Set.Ioo_subset_Icc_self hClos
      exact hEqClos hs

lemma buchstab_oscillates_around_limit {L : ℝ} (hL : Tendsto buchstab atTop (𝓝 L))
    (T : ℕ) (hT : 1 ≤ T) :
    (∃ u ∈ Set.Icc (T : ℝ) ((T : ℝ) + 1), L < buchstab u) ∧
    (∃ u ∈ Set.Icc (T : ℝ) ((T : ℝ) + 1), buchstab u < L) := by
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hCont : ContinuousOn buchstab (Set.Icc (T : ℝ) ((T : ℝ) + 1)) := by
    apply continuousOn_buchstab_Ici.mono
    intro x hx
    change 1 ≤ x
    linarith [hx.1]
  constructor
  · by_contra hno
    push Not at hno
    have hnotConst := buchstab_not_const_on_unit_Icc L T hT
    have hexLt : ∃ t0 ∈ Set.Icc (T : ℝ) ((T : ℝ) + 1), buchstab t0 < L := by
      by_contra hall
      push Not at hall
      apply hnotConst
      intro t ht
      exact le_antisymm (hno t ht) (hall t ht)
    obtain ⟨t0, ht0, hlt0⟩ := hexLt
    have hAllLe : ∀ v : ℝ, (T : ℝ) ≤ v → buchstab v ≤ L := buchstab_le_of_Icc hT1 hno
    have hIntNeg : ∫ s in (T : ℝ)..((T : ℝ) + 1), (L - buchstab s) > 0 := by
      have hContSub : ContinuousOn (fun s => L - buchstab s) (Set.Icc (T : ℝ) ((T : ℝ) + 1)) :=
        continuousOn_const.sub hCont
      have hNonneg : ∀ s ∈ Set.Ioc (T : ℝ) ((T : ℝ) + 1), 0 ≤ L - buchstab s :=
        fun s hs => sub_nonneg.mpr (hno s ⟨le_of_lt hs.1, hs.2⟩)
      have hPos0 : 0 < L - buchstab t0 := sub_pos.mpr hlt0
      exact intervalIntegral.integral_pos (by linarith) hContSub hNonneg ⟨t0, ht0, hPos0⟩
    set I := ∫ s in (T : ℝ)..((T : ℝ) + 1), (L - buchstab s)
    set c := L - I / ((T : ℝ) + 3)
    have hc_lt : c < L := by
      have hpos : 0 < I / ((T : ℝ) + 3) := div_pos hIntNeg (by linarith)
      linarith
    have hNextLe : ∀ v ∈ Set.Icc ((T : ℝ) + 2) ((T : ℝ) + 3), buchstab v ≤ c := by
      intro v hv
      have hlo : (T : ℝ) + 1 ≤ v := by linarith [hv.1]
      have hvpos : 0 < v := by linarith [hv.1]
      have heq := buchstab_sub_const_eq (c := L) (by linarith) hlo
      have hstart : ((T : ℝ) + 1) * (buchstab ((T : ℝ) + 1) - L) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr (hAllLe _ (by linarith)))
      have hInt1 := intervalIntegrable_buchstab_sub_one (a := (T : ℝ) + 1) (b := (T : ℝ) + 2)
        (by linarith) (by linarith)
      have hInt2 := intervalIntegrable_buchstab_sub_one (a := (T : ℝ) + 2) (b := v)
        (by linarith) hv.1
      have hSplit :
          ∫ t in ((T : ℝ) + 1)..v, (buchstab (t - 1) - L) =
            (∫ t in ((T : ℝ) + 1)..((T : ℝ) + 2), (buchstab (t - 1) - L)) +
            ∫ t in ((T : ℝ) + 2)..v, (buchstab (t - 1) - L) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hInt1.sub intervalIntegrable_const) (hInt2.sub intervalIntegrable_const)]
      have hFirst : ∫ t in ((T : ℝ) + 1)..((T : ℝ) + 2), (buchstab (t - 1) - L) = -I := by
        have hcomp := intervalIntegral.integral_comp_sub_right (f := fun s => buchstab s - L)
          (a := (T : ℝ) + 1) (b := (T : ℝ) + 2) (d := 1)
        simp only [add_sub_cancel_right] at hcomp
        rw [show (T : ℝ) + 2 - 1 = (T : ℝ) + 1 by ring] at hcomp
        rw [hcomp]
        have hneg : (fun s => buchstab s - L) = fun s => -(L - buchstab s) := by
          ext s; ring
        rw [hneg, intervalIntegral.integral_neg]
      have hSecond : ∫ t in ((T : ℝ) + 2)..v, (buchstab (t - 1) - L) ≤ 0 := by
        apply intervalIntegral_nonpos_of_le hv.1
        intro t ht
        exact sub_nonpos.mpr (hAllLe (t - 1) (by linarith [ht.1]))
      have hmul : v * (buchstab v - L) ≤ -I := by linarith
      have hvI : -I ≤ -(v * (I / ((T : ℝ) + 3))) := by
        have h1 : v * (I / ((T : ℝ) + 3)) ≤ ((T : ℝ) + 3) * (I / ((T : ℝ) + 3)) :=
          mul_le_mul_of_nonneg_right hv.2 (div_nonneg hIntNeg.le (by linarith))
        have h2 : ((T : ℝ) + 3) * (I / ((T : ℝ) + 3)) = I := by
          field_simp [show (T : ℝ) + 3 ≠ 0 by linarith]
        linarith
      have hfinal : v * (buchstab v - c) ≤ 0 := by
        have hrew : v * (buchstab v - c) = v * (buchstab v - L) + v * (I / ((T : ℝ) + 3)) := by
          dsimp only [c]; ring
        linarith
      linarith [nonpos_of_mul_nonpos_right hfinal hvpos]
    have hTail : ∀ v : ℝ, (T : ℝ) + 2 ≤ v → buchstab v ≤ c :=
      buchstab_le_of_Icc (a := (T : ℝ) + 2) (by linarith)
        (fun t ht => hNextLe t ⟨ht.1, by linarith [ht.2]⟩)
    have hLimLe : L ≤ c := le_of_tendsto hL (Filter.eventually_atTop.mpr ⟨(T : ℝ) + 2, hTail⟩)
    linarith
  · by_contra hno
    push Not at hno
    have hnotConst := buchstab_not_const_on_unit_Icc L T hT
    have hexGt : ∃ t0 ∈ Set.Icc (T : ℝ) ((T : ℝ) + 1), L < buchstab t0 := by
      by_contra hall
      push Not at hall
      apply hnotConst
      intro t ht
      exact le_antisymm (hall t ht) (hno t ht)
    obtain ⟨t0, ht0, hgt0⟩ := hexGt
    have hAllGe : ∀ v : ℝ, (T : ℝ) ≤ v → L ≤ buchstab v := buchstab_ge_of_Icc hT1 hno
    have hIntPos : ∫ s in (T : ℝ)..((T : ℝ) + 1), (buchstab s - L) > 0 := by
      have hContSub : ContinuousOn (fun s => buchstab s - L) (Set.Icc (T : ℝ) ((T : ℝ) + 1)) :=
        hCont.sub continuousOn_const
      have hNonneg : ∀ s ∈ Set.Ioc (T : ℝ) ((T : ℝ) + 1), 0 ≤ buchstab s - L :=
        fun s hs => sub_nonneg.mpr (hno s ⟨le_of_lt hs.1, hs.2⟩)
      have hPos0 : 0 < buchstab t0 - L := sub_pos.mpr hgt0
      exact intervalIntegral.integral_pos (by linarith) hContSub hNonneg ⟨t0, ht0, hPos0⟩
    set I := ∫ s in (T : ℝ)..((T : ℝ) + 1), (buchstab s - L)
    set c := L + I / ((T : ℝ) + 3)
    have hc_gt : L < c := by
      have hpos : 0 < I / ((T : ℝ) + 3) := div_pos hIntPos (by linarith)
      linarith
    have hNextGe : ∀ v ∈ Set.Icc ((T : ℝ) + 2) ((T : ℝ) + 3), c ≤ buchstab v := by
      intro v hv
      have hlo : (T : ℝ) + 1 ≤ v := by linarith [hv.1]
      have hvpos : 0 < v := by linarith [hv.1]
      have heq := buchstab_sub_const_eq (c := L) (by linarith) hlo
      have hstart : 0 ≤ ((T : ℝ) + 1) * (buchstab ((T : ℝ) + 1) - L) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr (hAllGe _ (by linarith)))
      have hInt1 := intervalIntegrable_buchstab_sub_one (a := (T : ℝ) + 1) (b := (T : ℝ) + 2)
        (by linarith) (by linarith)
      have hInt2 := intervalIntegrable_buchstab_sub_one (a := (T : ℝ) + 2) (b := v)
        (by linarith) hv.1
      have hSplit :
          ∫ t in ((T : ℝ) + 1)..v, (buchstab (t - 1) - L) =
            (∫ t in ((T : ℝ) + 1)..((T : ℝ) + 2), (buchstab (t - 1) - L)) +
            ∫ t in ((T : ℝ) + 2)..v, (buchstab (t - 1) - L) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hInt1.sub intervalIntegrable_const) (hInt2.sub intervalIntegrable_const)]
      have hFirst : ∫ t in ((T : ℝ) + 1)..((T : ℝ) + 2), (buchstab (t - 1) - L) = I := by
        have hcomp := intervalIntegral.integral_comp_sub_right (f := fun s => buchstab s - L)
          (a := (T : ℝ) + 1) (b := (T : ℝ) + 2) (d := 1)
        simp only [add_sub_cancel_right] at hcomp
        rw [show (T : ℝ) + 2 - 1 = (T : ℝ) + 1 by ring] at hcomp
        exact hcomp
      have hSecond : 0 ≤ ∫ t in ((T : ℝ) + 2)..v, (buchstab (t - 1) - L) := by
        apply intervalIntegral.integral_nonneg hv.1
        intro t ht
        exact sub_nonneg.mpr (hAllGe (t - 1) (by linarith [ht.1]))
      have hmul : I ≤ v * (buchstab v - L) := by linarith
      have hvI : v * (I / ((T : ℝ) + 3)) ≤ I := by
        have h1 : v * (I / ((T : ℝ) + 3)) ≤ ((T : ℝ) + 3) * (I / ((T : ℝ) + 3)) :=
          mul_le_mul_of_nonneg_right hv.2 (div_nonneg hIntPos.le (by linarith))
        have h2 : ((T : ℝ) + 3) * (I / ((T : ℝ) + 3)) = I := by
          field_simp [show (T : ℝ) + 3 ≠ 0 by linarith]
        linarith
      have hfinal : 0 ≤ v * (buchstab v - c) := by
        have hrew : v * (buchstab v - c) = v * (buchstab v - L) - v * (I / ((T : ℝ) + 3)) := by
          dsimp only [c]; ring
        linarith
      linarith [nonneg_of_mul_nonneg_right hfinal hvpos]
    have hTail : ∀ v : ℝ, (T : ℝ) + 2 ≤ v → c ≤ buchstab v :=
      buchstab_ge_of_Icc (a := (T : ℝ) + 2) (by linarith)
        (fun t ht => hNextGe t ⟨ht.1, by linarith [ht.2]⟩)
    have hLimGe : c ≤ L := ge_of_tendsto hL (Filter.eventually_atTop.mpr ⟨(T : ℝ) + 2, hTail⟩)
    linarith

/-! ### Laplace Transform Identification of `L = exp (-γ)` -/

def laplaceBuchstab (s : ℝ) : ℝ :=
  ∫ u in Set.Ioi (1 : ℝ), buchstab u * Real.exp (-(s * u))

def expInt1 (s : ℝ) : ℝ :=
  ∫ t in Set.Ioi s, Real.exp (-t) / t

lemma integrableOn_exp_neg_mul {s : ℝ} (hs : 0 < s) (a : ℝ) :
    IntegrableOn (fun u : ℝ => Real.exp (-(s * u))) (Set.Ioi a) volume := by
  have h := integrableOn_exp_mul_Ioi (a := -s) (by linarith) a
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  ring_nf

lemma integrableOn_mul_exp_neg_mul {s : ℝ} (hs : 0 < s) (a : ℝ) :
    IntegrableOn (fun u : ℝ => u * Real.exp (-(s * u))) (Set.Ioi a) volume := by
  have h1 := integrableOn_exp_neg_mul (s := s / 2) (by linarith) a
  have hdom : IntegrableOn (fun u : ℝ => (2 / s) * Real.exp (-((s / 2) * u))) (Set.Ioi a) volume :=
    h1.const_mul (2 / s)
  have hmeas : AEStronglyMeasurable (fun u : ℝ => u * Real.exp (-(s * u))) (volume.restrict (Set.Ioi a)) :=
    (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).aestronglyMeasurable
  have ha0 : IntegrableOn (fun u : ℝ => |u| * Real.exp (-(s * u))) (Set.Ioi (max a 0)) volume := by
    refine Integrable.mono' (hdom.mono_set (Set.Ioi_subset_Ioi (le_max_left a 0)))
      ((continuous_abs.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := le_trans (le_max_right a 0) (le_of_lt hu)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg u) (Real.exp_pos _).le), abs_of_nonneg hu0]
    have hexp : (s / 2) * u ≤ Real.exp ((s / 2) * u) := by
      linarith [Real.add_one_le_exp ((s / 2) * u)]
    have hsplit : Real.exp (-(s * u)) = Real.exp (-((s / 2) * u)) * Real.exp (-((s / 2) * u)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have hstep : u * Real.exp (-((s / 2) * u)) ≤ 2 / s := by
      have hmul : (s / 2) * (u * Real.exp (-((s / 2) * u))) ≤ 1 := by
        have hpos := Real.exp_pos ((s / 2) * u)
        calc (s / 2) * (u * Real.exp (-((s / 2) * u)))
            = ((s / 2) * u) * (Real.exp ((s / 2) * u))⁻¹ := by rw [Real.exp_neg]; ring
          _ ≤ Real.exp ((s / 2) * u) * (Real.exp ((s / 2) * u))⁻¹ :=
              mul_le_mul_of_nonneg_right hexp (inv_nonneg.mpr hpos.le)
          _ = 1 := mul_inv_cancel₀ hpos.ne'
      rw [le_div_iff₀ hs]
      linarith
    calc u * (Real.exp (-((s / 2) * u)) * Real.exp (-((s / 2) * u)))
        = (u * Real.exp (-((s / 2) * u))) * Real.exp (-((s / 2) * u)) := by ring
      _ ≤ (2 / s) * Real.exp (-((s / 2) * u)) :=
          mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le
  have hTail : IntegrableOn (fun u : ℝ => u * Real.exp (-(s * u))) (Set.Ioi (max a 0)) volume := by
    refine ha0.congr_fun (fun u hu => ?_) measurableSet_Ioi
    have hu0 : 0 ≤ u := le_trans (le_max_right a 0) (le_of_lt hu)
    dsimp only
    rw [abs_of_nonneg hu0]
  have hHead : IntegrableOn (fun u : ℝ => u * Real.exp (-(s * u))) (Set.Ioc a (max a 0)) volume := by
    have hcont : Continuous (fun u : ℝ => u * Real.exp (-(s * u))) :=
      continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
    exact (hcont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hunion : Set.Ioi a = Set.Ioc a (max a 0) ∪ Set.Ioi (max a 0) :=
    (Set.Ioc_union_Ioi_eq_Ioi (le_max_left a 0)).symm
  rw [hunion]
  exact hHead.union hTail

lemma integrableOn_buchstab_exp {s : ℝ} (hs : 0 < s) (a : ℝ) (ha : 1 ≤ a) :
    IntegrableOn (fun u : ℝ => buchstab u * Real.exp (-(s * u))) (Set.Ioi a) volume := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ => buchstab u * Real.exp (-(s * u)))
      (volume.restrict (Set.Ioi a)) := by
    have hcont : ContinuousOn (fun u : ℝ => buchstab u * Real.exp (-(s * u))) (Set.Ioi a) := by
      refine ContinuousOn.mul (continuousOn_buchstab_Ici.mono ?_) ?_
      · intro u hu; change 1 ≤ u; linarith [Set.mem_Ioi.mp hu]
      · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine Integrable.mono' (integrableOn_exp_neg_mul hs a) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu1 : 1 ≤ u := le_trans ha (le_of_lt hu)
  have hb := buchstab_mem_Icc hu1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [hb.1]) (Real.exp_pos _).le)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le hb.2

lemma integrableOn_mul_buchstab_exp {s : ℝ} (hs : 0 < s) (a : ℝ) (ha : 1 ≤ a) :
    IntegrableOn (fun u : ℝ => u * buchstab u * Real.exp (-(s * u))) (Set.Ioi a) volume := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ => u * buchstab u * Real.exp (-(s * u)))
      (volume.restrict (Set.Ioi a)) := by
    have hcont : ContinuousOn (fun u : ℝ => u * buchstab u * Real.exp (-(s * u))) (Set.Ioi a) := by
      refine ContinuousOn.mul (ContinuousOn.mul continuousOn_id (continuousOn_buchstab_Ici.mono ?_)) ?_
      · intro u hu; change 1 ≤ u; linarith [Set.mem_Ioi.mp hu]
      · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine Integrable.mono' (integrableOn_mul_exp_neg_mul hs a) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu1 : 1 ≤ u := le_trans ha (le_of_lt hu)
  have hb := buchstab_mem_Icc hu1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith [hb.1])) (Real.exp_pos _).le)]
  have h1 : u * buchstab u ≤ u := mul_le_of_le_one_right (by linarith) hb.2
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

lemma integrableOn_exp_div {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Set.Ioi s) volume := by
  have hdom : IntegrableOn (fun t : ℝ => (1 / s) * Real.exp (-t)) (Set.Ioi s) volume := by
    have h : IntegrableOn (fun t : ℝ => (1 / s) * Real.exp (-(1 * t))) (Set.Ioi s) volume :=
      (integrableOn_exp_neg_mul (s := 1) one_pos s).const_mul (1 / s)
    refine IntegrableOn.congr_fun h (fun t _ => ?_) measurableSet_Ioi
    simp only [one_mul]
  have hcont : ContinuousOn (fun t : ℝ => Real.exp (-t) / t) (Set.Ioi s) := by
    apply ContinuousOn.div (Real.continuous_exp.comp continuous_neg).continuousOn continuousOn_id
    intro t ht
    dsimp only [id_eq]
    linarith [Set.mem_Ioi.mp ht]
  refine Integrable.mono' hdom (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htpos : 0 < t := lt_trans hs ht
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le htpos.le),
    div_eq_mul_inv, mul_comm (1 / s), one_div]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hs (le_of_lt ht)) (Real.exp_pos _).le

lemma hasDerivAt_laplaceBuchstab_raw {s : ℝ} (hs : 0 < s) :
    HasDerivAt laplaceBuchstab
      (-∫ u in Set.Ioi (1 : ℝ), u * buchstab u * Real.exp (-(s * u))) s := by
  let F : ℝ → ℝ → ℝ := fun x u => buchstab u * Real.exp (-(x * u))
  let F' : ℝ → ℝ → ℝ := fun x u => -(u * buchstab u * Real.exp (-(x * u)))
  let bound : ℝ → ℝ := fun u => u * Real.exp (-((s / 2) * u))
  have hs_mem : s ∈ Set.Ioi (s / 2) := by change s / 2 < s; linarith
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi (1 : ℝ)))
    (F := F) (F' := F') (x₀ := s) (s := Set.Ioi (s / 2)) (bound := bound)
    (isOpen_Ioi.mem_nhds hs_mem)
    (by
      filter_upwards [isOpen_Ioi.mem_nhds hs_mem] with x hx
      exact (integrableOn_buchstab_exp (by linarith [Set.mem_Ioi.mp hx]) 1 le_rfl).aestronglyMeasurable)
    (integrableOn_buchstab_exp hs 1 le_rfl)
    ((integrableOn_mul_buchstab_exp hs 1 le_rfl).neg.aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu x hx
      have hu1 : 1 ≤ u := le_of_lt hu
      have hb := buchstab_mem_Icc hu1
      have hxs : s / 2 < x := hx
      rw [Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith [hb.1])) (Real.exp_pos _).le)]
      have h1 : u * buchstab u ≤ u := mul_le_of_le_one_right (by linarith) hb.2
      have h2 : Real.exp (-(x * u)) ≤ Real.exp (-((s / 2) * u)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact mul_le_mul h1 h2 (Real.exp_pos _).le (by linarith))
    (integrableOn_mul_exp_neg_mul (by linarith) 1)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ x _
      have hd1 : HasDerivAt (fun t : ℝ => -(t * u)) (-u) x := by
        have h := ((hasDerivAt_id' x).mul_const u).neg
        convert h using 1
        ring
      have hd2 : HasDerivAt (fun t : ℝ => Real.exp (-(t * u))) (Real.exp (-(x * u)) * (-u)) x :=
        hd1.exp
      have hd3 := hd2.const_mul (buchstab u)
      convert hd3 using 1
      ring)
  have hEq : (∫ u in Set.Ioi (1 : ℝ), F' s u) =
      -∫ u in Set.Ioi (1 : ℝ), u * buchstab u * Real.exp (-(s * u)) := by
    simp only [F', integral_neg]
  rw [hEq] at hres
  exact hres.2

lemma integral_exp_neg_mul_Ioc {s a b : ℝ} (hs : 0 < s) (hab : a ≤ b) :
    ∫ u in Set.Ioc a b, Real.exp (-(s * u)) =
      (Real.exp (-(s * a)) - Real.exp (-(s * b))) / s := by
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => -Real.exp (-(s * t)) / s) (Real.exp (-(s * u))) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => -(s * t)) (-s) u := by
      have h := ((hasDerivAt_id' u).const_mul s).neg
      convert h using 1
      ring
    have h2 := (h1.exp.neg).div_const s
    convert h2 using 1
    field_simp [hs.ne']
  have hInt : IntervalIntegrable (fun u : ℝ => Real.exp (-(s * u))) volume a b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt]
  ring

private lemma integrableOn_buchstab_sub_one_exp {s a : ℝ} (hs : 0 < s) (ha : 2 ≤ a) :
    IntegrableOn (fun u : ℝ => buchstab (u - 1) * Real.exp (-(s * u))) (Set.Ioi a) volume := by
  have hcont : ContinuousOn (fun u : ℝ => buchstab (u - 1) * Real.exp (-(s * u))) (Set.Ioi a) := by
    refine ContinuousOn.mul (continuousOn_buchstab_Ici.comp (continuous_id.sub continuous_const).continuousOn ?_) ?_
    · intro u hu; change 1 ≤ u - 1; linarith [Set.mem_Ioi.mp hu]
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
  refine Integrable.mono' (integrableOn_exp_neg_mul hs a) (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu1 : 1 ≤ u - 1 := by linarith [Set.mem_Ioi.mp hu]
  have hb := buchstab_mem_Icc hu1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [hb.1]) (Real.exp_pos _).le)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le hb.2

lemma integral_mul_buchstab_exp_Ioi_two {s : ℝ} (hs : 0 < s) :
    ∫ u in Set.Ioi (2 : ℝ), u * buchstab u * Real.exp (-(s * u)) =
      Real.exp (-(2 * s)) / s + (Real.exp (-s) / s) * laplaceBuchstab s := by
  have hIBP : ∀ a B : ℝ, 2 < a → a ≤ B →
      ∫ u in a..B, u * buchstab u * Real.exp (-(s * u)) =
        (a * buchstab a * Real.exp (-(s * a)) - B * buchstab B * Real.exp (-(s * B))) / s +
        (1 / s) * ∫ u in a..B, buchstab (u - 1) * Real.exp (-(s * u)) := by
    intro a B ha2 haB
    have hderiv : ∀ u ∈ Set.uIcc a B,
        HasDerivAt (fun t : ℝ => (t * buchstab t) * (-Real.exp (-(s * t)) / s))
          (buchstab (u - 1) * (-Real.exp (-(s * u)) / s) +
            (u * buchstab u) * Real.exp (-(s * u))) u := by
      intro u hu
      rw [Set.uIcc_of_le haB] at hu
      have hu2 : 2 < u := lt_of_lt_of_le ha2 hu.1
      have hd1 := buchstab_hasDerivAt hu2
      have hd2 : HasDerivAt (fun t : ℝ => -Real.exp (-(s * t)) / s) (Real.exp (-(s * u))) u := by
        have h1 : HasDerivAt (fun t : ℝ => -(s * t)) (-s) u := by
          have h := ((hasDerivAt_id' u).const_mul s).neg
          convert h using 1
          ring
        have h2 := (h1.exp.neg).div_const s
        convert h2 using 1
        field_simp [hs.ne']
      exact hd1.mul hd2
    have hCont1 : ContinuousOn (fun u : ℝ => u * buchstab u * Real.exp (-(s * u))) (Set.Icc a B) := by
      refine ContinuousOn.mul (ContinuousOn.mul continuousOn_id (continuousOn_buchstab_Ici.mono ?_)) ?_
      · intro u hu; change 1 ≤ u; linarith [hu.1]
      · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
    have hCont2 : ContinuousOn (fun u : ℝ => buchstab (u - 1) * (-Real.exp (-(s * u)) / s)) (Set.Icc a B) := by
      refine ContinuousOn.mul (continuousOn_buchstab_Ici.comp (continuous_id.sub continuous_const).continuousOn ?_) ?_
      · intro u hu; change 1 ≤ u - 1; linarith [hu.1]
      · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).neg).div_const s).continuousOn
    have hInt1 := hCont1.intervalIntegrable_of_Icc (μ := volume) haB
    have hInt2 := hCont2.intervalIntegrable_of_Icc (μ := volume) haB
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hInt2.add hInt1)
    rw [intervalIntegral.integral_add hInt2 hInt1] at hftc
    have hrew : ∫ u in a..B, buchstab (u - 1) * (-Real.exp (-(s * u)) / s) =
        -((1 / s) * ∫ u in a..B, buchstab (u - 1) * Real.exp (-(s * u))) := by
      have hfn : (fun u : ℝ => buchstab (u - 1) * (-Real.exp (-(s * u)) / s)) =
          fun u : ℝ => -(1 / s) * (buchstab (u - 1) * Real.exp (-(s * u))) := by
        ext u; ring
      rw [hfn, intervalIntegral.integral_const_mul]
      ring
    have halg : B * buchstab B * (-Real.exp (-(s * B)) / s) -
        a * buchstab a * (-Real.exp (-(s * a)) / s) =
        (a * buchstab a * Real.exp (-(s * a)) - B * buchstab B * Real.exp (-(s * B))) / s := by
      ring
    linarith
  -- Let B → ∞ for fixed a > 2
  have hFromA : ∀ a : ℝ, 2 < a →
      ∫ u in Set.Ioi a, u * buchstab u * Real.exp (-(s * u)) =
        a * buchstab a * Real.exp (-(s * a)) / s +
        (1 / s) * ∫ u in Set.Ioi a, buchstab (u - 1) * Real.exp (-(s * u)) := by
    intro a ha2
    have hIntL := integrableOn_mul_buchstab_exp hs a (by linarith)
    have hLimL : Tendsto (fun B : ℝ => ∫ u in a..B, u * buchstab u * Real.exp (-(s * u)))
        atTop (𝓝 (∫ u in Set.Ioi a, u * buchstab u * Real.exp (-(s * u)))) :=
      intervalIntegral_tendsto_integral_Ioi a hIntL tendsto_id
    have hIntR : IntegrableOn (fun u : ℝ => buchstab (u - 1) * Real.exp (-(s * u))) (Set.Ioi a) volume :=
      integrableOn_buchstab_sub_one_exp hs (le_of_lt ha2)
    have hLimRint : Tendsto (fun B : ℝ => ∫ u in a..B, buchstab (u - 1) * Real.exp (-(s * u)))
        atTop (𝓝 (∫ u in Set.Ioi a, buchstab (u - 1) * Real.exp (-(s * u)))) :=
      intervalIntegral_tendsto_integral_Ioi a hIntR tendsto_id
    have hLimB : Tendsto (fun B : ℝ => B * buchstab B * Real.exp (-(s * B))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun B : ℝ => B * Real.exp (-(s * B))) atTop (𝓝 0) := by
        have ht := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have hcomp := ht.comp (tendsto_id.const_mul_atTop hs)
        have hdiv := hcomp.div_const s
        simp only [zero_div] at hdiv
        refine hdiv.congr fun B => ?_
        dsimp only [Function.comp_apply, id_eq]
        rw [pow_one]
        field_simp [hs.ne']
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with B hB
      have hb := buchstab_mem_Icc hB
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith [hb.1])) (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by linarith) hb.2) (Real.exp_pos _).le
    have hLimRHS : Tendsto (fun B : ℝ =>
        (a * buchstab a * Real.exp (-(s * a)) - B * buchstab B * Real.exp (-(s * B))) / s +
        (1 / s) * ∫ u in a..B, buchstab (u - 1) * Real.exp (-(s * u)))
        atTop (𝓝 (a * buchstab a * Real.exp (-(s * a)) / s +
          (1 / s) * ∫ u in Set.Ioi a, buchstab (u - 1) * Real.exp (-(s * u)))) := by
      have h1 := (((tendsto_const_nhds (x := a * buchstab a * Real.exp (-(s * a)))).sub hLimB).div_const s).add (hLimRint.const_mul (1 / s))
      simpa only [sub_zero] using h1
    refine tendsto_nhds_unique hLimL (hLimRHS.congr' ?_)
    filter_upwards [eventually_ge_atTop a] with B hB
    exact (hIBP a B ha2 hB).symm
  -- Now let a → 2^+ using DCT on Ioi 2
  have hIntAllL := integrableOn_mul_buchstab_exp hs 2 (by norm_num)
  have hIntAllR : IntegrableOn (fun u : ℝ => buchstab (u - 1) * Real.exp (-(s * u))) (Set.Ioi (2 : ℝ)) volume :=
    integrableOn_buchstab_sub_one_exp hs le_rfl
  have hTendL : Tendsto (fun n : ℕ => ∫ u in Set.Ioi (2 + 1 / ((n : ℝ) + 1)),
      u * buchstab u * Real.exp (-(s * u)))
      atTop (𝓝 (∫ u in Set.Ioi (2 : ℝ), u * buchstab u * Real.exp (-(s * u)))) := by
    have hseq : Tendsto (fun n : ℕ => (2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (2 : ℝ)) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hEqInd : ∀ n : ℕ,
        ∫ u in Set.Ioi (2 + 1 / ((n : ℝ) + 1)), u * buchstab u * Real.exp (-(s * u)) =
        ∫ u in Set.Ioi (2 : ℝ), (Set.Ioi (2 + 1 / ((n : ℝ) + 1))).indicator
          (fun u : ℝ => u * buchstab u * Real.exp (-(s * u))) u := by
      intro n
      have hle2 : (2 : ℝ) ≤ 2 + 1 / ((n : ℝ) + 1) := by
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr
        (Set.Ioi_subset_Ioi hle2)]
    simp_rw [hEqInd]
    apply tendsto_integral_of_dominated_convergence (bound := fun u => ‖u * buchstab u * Real.exp (-(s * u))‖)
    · intro n
      exact hIntAllL.aestronglyMeasurable.indicator measurableSet_Ioi
    · exact hIntAllL.norm
    · intro n
      filter_upwards with u
      exact norm_indicator_le_norm_self _ _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu2 : 2 < u := hu
      have hev : ∀ᶠ n : ℕ in atTop, u ∈ Set.Ioi (2 + 1 / ((n : ℝ) + 1)) := by
        have hlt := hseq.eventually (gt_mem_nhds hu2)
        filter_upwards [hlt] with n hn
        exact hn
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => (Set.indicator_of_mem hn _).symm)
  have hTendR : Tendsto (fun n : ℕ => ∫ u in Set.Ioi (2 + 1 / ((n : ℝ) + 1)),
      buchstab (u - 1) * Real.exp (-(s * u)))
      atTop (𝓝 (∫ u in Set.Ioi (2 : ℝ), buchstab (u - 1) * Real.exp (-(s * u)))) := by
    have hseq : Tendsto (fun n : ℕ => (2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (2 : ℝ)) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hEqInd : ∀ n : ℕ,
        ∫ u in Set.Ioi (2 + 1 / ((n : ℝ) + 1)), buchstab (u - 1) * Real.exp (-(s * u)) =
        ∫ u in Set.Ioi (2 : ℝ), (Set.Ioi (2 + 1 / ((n : ℝ) + 1))).indicator
          (fun u : ℝ => buchstab (u - 1) * Real.exp (-(s * u))) u := by
      intro n
      have hle2 : (2 : ℝ) ≤ 2 + 1 / ((n : ℝ) + 1) := by
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr
        (Set.Ioi_subset_Ioi hle2)]
    simp_rw [hEqInd]
    apply tendsto_integral_of_dominated_convergence (bound := fun u => ‖buchstab (u - 1) * Real.exp (-(s * u))‖)
    · intro n
      exact hIntAllR.aestronglyMeasurable.indicator measurableSet_Ioi
    · exact hIntAllR.norm
    · intro n
      filter_upwards with u
      exact norm_indicator_le_norm_self _ _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hev : ∀ᶠ n : ℕ in atTop, u ∈ Set.Ioi (2 + 1 / ((n : ℝ) + 1)) := by
        filter_upwards [hseq.eventually (gt_mem_nhds hu)] with n hn
        exact hn
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => (Set.indicator_of_mem hn _).symm)
  have hTendA : Tendsto (fun n : ℕ => (2 + 1 / ((n : ℝ) + 1)) *
      buchstab (2 + 1 / ((n : ℝ) + 1)) * Real.exp (-(s * (2 + 1 / ((n : ℝ) + 1)))))
      atTop (𝓝 (Real.exp (-(2 * s)))) := by
    have hseq : Tendsto (fun n : ℕ => (2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝[Set.Ici (1 : ℝ)] (2 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa only [add_zero] using
          tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      · filter_upwards with n
        change 1 ≤ 2 + 1 / ((n : ℝ) + 1)
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hCont2 : ContinuousWithinAt (fun x : ℝ => x * buchstab x * Real.exp (-(s * x)))
        (Set.Ici (1 : ℝ)) 2 := by
      have h1 : ContinuousOn (fun x : ℝ => x * buchstab x * Real.exp (-(s * x))) (Set.Ici (1 : ℝ)) :=
        (continuousOn_id.mul continuousOn_buchstab_Ici).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
      exact h1 2 (by norm_num)
    have hlim := hCont2.tendsto.comp hseq
    have hval : (2 : ℝ) * buchstab 2 * Real.exp (-(s * 2)) = Real.exp (-(2 * s)) := by
      rw [buchstab_eq_inv (by norm_num) (by norm_num)]
      ring_nf
    rw [hval] at hlim
    exact hlim
  have hMain := tendsto_nhds_unique hTendL
    (((hTendA.div_const s).add (hTendR.const_mul (1 / s))).congr fun n =>
      (hFromA (2 + 1 / ((n : ℝ) + 1)) (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])).symm)
  -- Shift the integral ∫_{Ioi 2} buchstab (u - 1) exp (-s u) du = exp (-s) * laplaceBuchstab s
  have hShift : ∫ u in Set.Ioi (2 : ℝ), buchstab (u - 1) * Real.exp (-(s * u)) =
      Real.exp (-s) * laplaceBuchstab s := by
    unfold laplaceBuchstab
    rw [← integral_const_mul]
    have hcomp := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun v : ℝ => Set.indicator (Set.Ioi (1 : ℝ))
        (fun w => Real.exp (-s) * (buchstab w * Real.exp (-(s * w)))) v) (1 : ℝ)
    have hEq1 : ∫ u in Set.Ioi (2 : ℝ), buchstab (u - 1) * Real.exp (-(s * u)) =
        ∫ u : ℝ, Set.indicator (Set.Ioi (1 : ℝ))
          (fun w => Real.exp (-s) * (buchstab w * Real.exp (-(s * w)))) (u - 1) := by
      rw [← integral_indicator measurableSet_Ioi]
      congr 1; ext u
      by_cases hu : 2 < u
      · have hu1 : 1 < u - 1 := by linarith
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu), Set.indicator_of_mem (Set.mem_Ioi.mpr hu1)]
        rw [show -(s * u) = -s + -(s * (u - 1)) by ring, Real.exp_add]
        ring
      · have hu1 : ¬ 1 < u - 1 := by linarith
        rw [Set.indicator_of_notMem (by simpa using hu), Set.indicator_of_notMem (by simpa using hu1)]
    rw [hEq1, hcomp, integral_indicator measurableSet_Ioi]
  rw [hMain, hShift]
  ring

lemma hasDerivAt_laplaceBuchstab {s : ℝ} (hs : 0 < s) :
    HasDerivAt laplaceBuchstab (-(Real.exp (-s) / s) * (1 + laplaceBuchstab s)) s := by
  have hraw := hasDerivAt_laplaceBuchstab_raw hs
  have hSplit :
      ∫ u in Set.Ioi (1 : ℝ), u * buchstab u * Real.exp (-(s * u)) =
        (∫ u in Set.Ioc (1 : ℝ) 2, u * buchstab u * Real.exp (-(s * u))) +
        ∫ u in Set.Ioi (2 : ℝ), u * buchstab u * Real.exp (-(s * u)) := by
    have h1 := (integrableOn_mul_buchstab_exp hs 1 le_rfl).mono_set
      (Set.Ioc_subset_Ioi_self : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi 1)
    have h2 := integrableOn_mul_buchstab_exp hs 2 (by norm_num)
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2,
      Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1 : ℝ) ≤ 2)]
  have hIoc : ∫ u in Set.Ioc (1 : ℝ) 2, u * buchstab u * Real.exp (-(s * u)) =
      (Real.exp (-s) - Real.exp (-(2 * s))) / s := by
    have hcongr : ∫ u in Set.Ioc (1 : ℝ) 2, u * buchstab u * Real.exp (-(s * u)) =
        ∫ u in Set.Ioc (1 : ℝ) 2, Real.exp (-(s * u)) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      have hu1 : 1 ≤ u := le_of_lt hu.1
      dsimp only
      rw [buchstab_eq_inv hu1 hu.2]
      have hu0 : u ≠ 0 := by linarith
      field_simp [hu0]
    rw [hcongr, integral_exp_neg_mul_Ioc hs (by norm_num : (1 : ℝ) ≤ 2)]
    ring_nf
  have hIoi := integral_mul_buchstab_exp_Ioi_two hs
  convert hraw using 1
  rw [hSplit, hIoc, hIoi]
  ring

lemma hasDerivAt_expInt1 {s : ℝ} (hs : 0 < s) :
    HasDerivAt expInt1 (-(Real.exp (-s) / s)) s := by
  set a := s / 2
  have ha0 : 0 < a := by positivity
  have has : a < s := by dsimp only [a]; linarith
  have hIntA := integrableOn_exp_div ha0
  have hEq : ∀ x ∈ Set.Ioi a,
      expInt1 x = (∫ t in Set.Ioi a, Real.exp (-t) / t) - ∫ t in a..x, Real.exp (-t) / t := by
    intro x hx
    have hax : a ≤ x := le_of_lt hx
    have h1 := hIntA.mono_set (Set.Ioc_subset_Ioi_self : Set.Ioc a x ⊆ Set.Ioi a)
    have h2 := integrableOn_exp_div (lt_trans ha0 hx)
    have hunion := setIntegral_union (s := Set.Ioc a x) (t := Set.Ioi x)
      Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2
    rw [Set.Ioc_union_Ioi_eq_Ioi hax, ← intervalIntegral.integral_of_le hax] at hunion
    unfold expInt1
    linarith
  have hCont0 : ContinuousOn (fun t : ℝ => Real.exp (-t) / t) (Set.Ioi (0 : ℝ)) := by
    apply ContinuousOn.div (Real.continuous_exp.comp continuous_neg).continuousOn continuousOn_id
    intro t ht; exact ne_of_gt ht
  have hInt : IntervalIntegrable (fun t : ℝ => Real.exp (-t) / t) volume a s := by
    refine (hCont0.mono ?_).intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le has.le] at ht
    exact lt_of_lt_of_le ha0 ht.1
  have hMeas : StronglyMeasurableAtFilter (fun t : ℝ => Real.exp (-t) / t) (𝓝 s) volume :=
    hCont0.stronglyMeasurableAtFilter isOpen_Ioi s hs
  have hContAt : ContinuousAt (fun t : ℝ => Real.exp (-t) / t) s :=
    hCont0.continuousAt (isOpen_Ioi.mem_nhds hs)
  have hdInt : HasDerivAt (fun x : ℝ => ∫ t in a..x, Real.exp (-t) / t) (Real.exp (-s) / s) s :=
    intervalIntegral.integral_hasDerivAt_right hInt hMeas hContAt
  have hdSub : HasDerivAt (fun x : ℝ => (∫ t in Set.Ioi a, Real.exp (-t) / t) -
      ∫ t in a..x, Real.exp (-t) / t) (-(Real.exp (-s) / s)) s :=
    hdInt.const_sub (∫ t in Set.Ioi a, Real.exp (-t) / t)
  refine hdSub.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds (by exact has : s ∈ Set.Ioi a)] with x hx
  exact hEq x hx

lemma integral_exp_neg_mul_Ioi {s a : ℝ} (hs : 0 < s) :
    ∫ u in Set.Ioi a, Real.exp (-(s * u)) = Real.exp (-(s * a)) / s := by
  have hInt := integrableOn_exp_neg_mul hs a
  have hLim1 : Tendsto (fun B : ℝ => ∫ u in a..B, Real.exp (-(s * u)))
      atTop (𝓝 (∫ u in Set.Ioi a, Real.exp (-(s * u)))) :=
    intervalIntegral_tendsto_integral_Ioi a hInt tendsto_id
  have hLimB : Tendsto (fun B : ℝ => Real.exp (-(s * B))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun B : ℝ => -(s * B)) atTop atBot := by
      have hpos : Tendsto (fun B : ℝ => s * B) atTop atTop :=
        tendsto_id.const_mul_atTop hs
      exact tendsto_neg_atTop_atBot.comp hpos
    exact Real.tendsto_exp_atBot.comp h1
  have hLim2 : Tendsto (fun B : ℝ => (Real.exp (-(s * a)) - Real.exp (-(s * B))) / s)
      atTop (𝓝 (Real.exp (-(s * a)) / s)) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hLimB).div_const s
  refine tendsto_nhds_unique hLim1 (hLim2.congr' ?_)
  filter_upwards [eventually_ge_atTop a] with B hB
  rw [intervalIntegral.integral_of_le hB, integral_exp_neg_mul_Ioc hs hB]

lemma tendsto_laplaceBuchstab_atTop :
    Tendsto laplaceBuchstab atTop (𝓝 0) := by
  have h0 : Tendsto (fun s : ℝ => Real.exp (-s) / s) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h2 : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa only [div_eq_mul_inv, mul_zero] using h1.mul h2
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [Real.norm_eq_abs]
  have hnonneg : 0 ≤ laplaceBuchstab s := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro u hu
    have hb := buchstab_mem_Icc (le_of_lt hu)
    exact mul_nonneg (by linarith [hb.1]) (Real.exp_pos _).le
  rw [abs_of_nonneg hnonneg]
  unfold laplaceBuchstab
  have hle : ∫ u in Set.Ioi (1 : ℝ), buchstab u * Real.exp (-(s * u)) ≤
      ∫ u in Set.Ioi (1 : ℝ), Real.exp (-(s * u)) := by
    apply setIntegral_mono_on (integrableOn_buchstab_exp hs 1 le_rfl)
      (integrableOn_exp_neg_mul hs 1) measurableSet_Ioi
    intro u hu
    exact mul_le_of_le_one_left (Real.exp_pos _).le (buchstab_mem_Icc (le_of_lt hu)).2
  rw [integral_exp_neg_mul_Ioi hs, mul_one] at hle
  exact hle

lemma tendsto_expInt1_atTop :
    Tendsto expInt1 atTop (𝓝 0) := by
  have h0 : Tendsto (fun s : ℝ => Real.exp (-s) / s) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h2 : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa only [div_eq_mul_inv, mul_zero] using h1.mul h2
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [Real.norm_eq_abs]
  have hnonneg : 0 ≤ expInt1 s := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    exact div_nonneg (Real.exp_pos _).le (le_of_lt (lt_trans hs ht))
  rw [abs_of_nonneg hnonneg]
  unfold expInt1
  have hdom : IntegrableOn (fun t : ℝ => (1 / s) * Real.exp (-t)) (Set.Ioi s) volume := by
    have h : IntegrableOn (fun t : ℝ => (1 / s) * Real.exp (-(1 * t))) (Set.Ioi s) volume :=
      (integrableOn_exp_neg_mul (s := 1) one_pos s).const_mul (1 / s)
    refine IntegrableOn.congr_fun h (fun t _ => ?_) measurableSet_Ioi
    simp only [one_mul]
  have hle : ∫ t in Set.Ioi s, Real.exp (-t) / t ≤
      ∫ t in Set.Ioi s, (1 / s) * Real.exp (-t) := by
    apply setIntegral_mono_on (integrableOn_exp_div hs) hdom measurableSet_Ioi
    intro t ht
    rw [div_eq_mul_inv, mul_comm (1 / s), one_div]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hs (le_of_lt ht)) (Real.exp_pos _).le
  have hval : ∫ t in Set.Ioi s, (1 / s) * Real.exp (-t) = Real.exp (-s) / s := by
    rw [integral_const_mul]
    have h := integral_exp_neg_mul_Ioi (s := 1) (a := s) one_pos
    simp only [one_mul, div_one] at h
    rw [h]
    ring
  linarith

lemma laplace_ident {s : ℝ} (hs : 0 < s) :
    1 + laplaceBuchstab s = Real.exp (expInt1 s) := by
  let H : ℝ → ℝ := fun t => (1 + laplaceBuchstab t) * Real.exp (-expInt1 t)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt H 0 t := by
    intro t ht
    have h1 : HasDerivAt (fun x : ℝ => 1 + laplaceBuchstab x)
        (-(Real.exp (-t) / t) * (1 + laplaceBuchstab t)) t :=
      (hasDerivAt_laplaceBuchstab ht).const_add 1
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-expInt1 x))
        (Real.exp (-expInt1 t) * (Real.exp (-t) / t)) t := by
      have hn : HasDerivAt (fun x : ℝ => -expInt1 x) (Real.exp (-t) / t) t := by
        convert (hasDerivAt_expInt1 ht).neg using 1
        ring
      exact hn.exp
    convert h1.mul h2 using 1
    ring
  have hconst : ∀ t : ℝ, s ≤ t → H t = H s := by
    intro t hst
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := t) (f := H)
      (f' := fun _ => 0)
      (fun x hx => by
        rw [Set.uIcc_of_le hst] at hx
        exact hderiv x (lt_of_lt_of_le hs hx.1))
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    linarith
  have hLim : Tendsto H atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ => 1 + laplaceBuchstab t) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add tendsto_laplaceBuchstab_atTop
    have h2 : Tendsto (fun t : ℝ => Real.exp (-expInt1 t)) atTop (𝓝 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp tendsto_expInt1_atTop.neg
      rw [Real.exp_zero] at h
      exact h
    simpa only [mul_one] using h1.mul h2
  have hConstLim : Tendsto (fun _ : ℝ => H s) atTop (𝓝 1) := by
    refine hLim.congr' ?_
    filter_upwards [eventually_ge_atTop s] with t ht
    exact hconst t ht
  have hHs : H s = 1 := tendsto_nhds_unique tendsto_const_nhds hConstLim
  have hexp : Real.exp (-expInt1 s) * Real.exp (expInt1 s) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc 1 + laplaceBuchstab s
      = (1 + laplaceBuchstab s) * (Real.exp (-expInt1 s) * Real.exp (expInt1 s)) := by rw [hexp, mul_one]
    _ = H s * Real.exp (expInt1 s) := by dsimp only [H]; ring
    _ = Real.exp (expInt1 s) := by rw [hHs, one_mul]

lemma tendsto_mul_laplaceBuchstab_nhdsGT_zero {L : ℝ} (hL : Tendsto buchstab atTop (𝓝 L)) :
    Tendsto (fun s : ℝ => s * (1 + laplaceBuchstab s)) (𝓝[>] 0) (𝓝 L) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨M0, hM0⟩ := (Metric.tendsto_atTop.mp hL) (ε / 4) (by linarith)
  set M := max M0 1
  have hM1 : 1 ≤ M := le_max_right M0 1
  have htail : ∀ u : ℝ, M ≤ u → |buchstab u - L| ≤ ε / 4 := by
    intro u hu
    have h := hM0 u (le_trans (le_max_left M0 1) hu)
    rw [Real.dist_eq] at h
    exact le_of_lt h
  set C := 1 + (M - 1) * (1 + |L|) + |L|
  have hCpos : 0 < C := by
    have h1 : 0 ≤ (M - 1) * (1 + |L|) := mul_nonneg (by linarith) (by positivity)
    have h2 : 0 ≤ |L| := abs_nonneg L
    linarith
  refine ⟨min 1 (ε / (4 * C)), lt_min one_pos (div_pos hε (by linarith)), ?_⟩
  intro s hs hdist
  have hs0 : 0 < s := hs
  rw [Real.dist_eq, sub_zero, abs_of_pos hs0] at hdist
  have hs1 : s < 1 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hsC : s < ε / (4 * C) := lt_of_lt_of_le hdist (min_le_right _ _)
  have hsC_mul : s * C < ε / 4 := by
    have := (lt_div_iff₀ (show (0 : ℝ) < 4 * C by linarith)).mp hsC
    linarith
  -- Rewrite s * laplaceBuchstab s - L * exp (-s) = s * ∫_{Ioi 1} (buchstab u - L) exp (-s u)
  have hIntB := integrableOn_buchstab_exp hs0 1 le_rfl
  have hIntL : IntegrableOn (fun u : ℝ => L * Real.exp (-(s * u))) (Set.Ioi (1 : ℝ)) volume :=
    (integrableOn_exp_neg_mul hs0 1).const_mul L
  have hIntSub : IntegrableOn (fun u : ℝ => (buchstab u - L) * Real.exp (-(s * u)))
      (Set.Ioi (1 : ℝ)) volume := by
    have h := hIntB.sub hIntL
    refine IntegrableOn.congr_fun h (fun u _ => ?_) measurableSet_Ioi
    dsimp only [Pi.sub_apply]
    ring
  have hDiffEq : laplaceBuchstab s - L * (Real.exp (-s) / s) =
      ∫ u in Set.Ioi (1 : ℝ), (buchstab u - L) * Real.exp (-(s * u)) := by
    have hLval : ∫ u in Set.Ioi (1 : ℝ), L * Real.exp (-(s * u)) = L * (Real.exp (-s) / s) := by
      rw [integral_const_mul, integral_exp_neg_mul_Ioi hs0, mul_one]
    unfold laplaceBuchstab
    rw [← hLval, ← integral_sub hIntB hIntL]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _; ring
  have hSplit :
      ∫ u in Set.Ioi (1 : ℝ), (buchstab u - L) * Real.exp (-(s * u)) =
        (∫ u in Set.Ioc (1 : ℝ) M, (buchstab u - L) * Real.exp (-(s * u))) +
        ∫ u in Set.Ioi M, (buchstab u - L) * Real.exp (-(s * u)) := by
    have h1 := hIntSub.mono_set (Set.Ioc_subset_Ioi_self : Set.Ioc (1 : ℝ) M ⊆ Set.Ioi 1)
    have h2 := hIntSub.mono_set (Set.Ioi_subset_Ioi hM1)
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2,
      Set.Ioc_union_Ioi_eq_Ioi hM1]
  -- Bound head integral on Ioc 1 M
  have hHead : |∫ u in Set.Ioc (1 : ℝ) M, (buchstab u - L) * Real.exp (-(s * u))| ≤
      (M - 1) * (1 + |L|) := by
    have h1 : ‖∫ u in Set.Ioc (1 : ℝ) M, (buchstab u - L) * Real.exp (-(s * u))‖ ≤
        ∫ u in Set.Ioc (1 : ℝ) M, ‖(buchstab u - L) * Real.exp (-(s * u))‖ :=
      norm_integral_le_integral_norm _
    have h2 : ∫ u in Set.Ioc (1 : ℝ) M, ‖(buchstab u - L) * Real.exp (-(s * u))‖ ≤
        ∫ u in Set.Ioc (1 : ℝ) M, (1 + |L|) := by
      apply setIntegral_mono_on (hIntSub.mono_set (Set.Ioc_subset_Ioi_self : Set.Ioc (1 : ℝ) M ⊆ Set.Ioi 1)).norm
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
      intro u hu
      have hu1 : 1 ≤ u := le_of_lt hu.1
      have hb := buchstab_mem_Icc hu1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hbl : |buchstab u - L| ≤ 1 + |L| := by
        calc |buchstab u - L| ≤ |buchstab u| + |L| := abs_sub _ _
          _ ≤ 1 + |L| := by rw [abs_of_nonneg (by linarith [hb.1])]; linarith [hb.2]
      have hexp1 : Real.exp (-(s * u)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith
      calc |buchstab u - L| * Real.exp (-(s * u))
          ≤ |buchstab u - L| * 1 := mul_le_mul_of_nonneg_left hexp1 (abs_nonneg _)
        _ ≤ 1 + |L| := by linarith
    have h3 : ∫ u in Set.Ioc (1 : ℝ) M, (1 + |L|) = (M - 1) * (1 + |L|) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    rw [Real.norm_eq_abs] at h1
    linarith
  -- Bound tail integral on Ioi M
  have hTail : s * |∫ u in Set.Ioi M, (buchstab u - L) * Real.exp (-(s * u))| ≤ ε / 4 := by
    have h1 : ‖∫ u in Set.Ioi M, (buchstab u - L) * Real.exp (-(s * u))‖ ≤
        ∫ u in Set.Ioi M, ‖(buchstab u - L) * Real.exp (-(s * u))‖ :=
      norm_integral_le_integral_norm _
    have h2 : ∫ u in Set.Ioi M, ‖(buchstab u - L) * Real.exp (-(s * u))‖ ≤
        ∫ u in Set.Ioi M, (ε / 4) * Real.exp (-(s * u)) := by
      apply setIntegral_mono_on (hIntSub.mono_set (Set.Ioi_subset_Ioi hM1)).norm
        ((integrableOn_exp_neg_mul hs0 M).const_mul (ε / 4)) measurableSet_Ioi
      intro u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (htail u (le_of_lt hu)) (Real.exp_pos _).le
    have h3 : ∫ u in Set.Ioi M, (ε / 4) * Real.exp (-(s * u)) =
        (ε / 4) * (Real.exp (-(s * M)) / s) := by
      rw [integral_const_mul, integral_exp_neg_mul_Ioi hs0]
    rw [Real.norm_eq_abs] at h1
    have h4 : |∫ u in Set.Ioi M, (buchstab u - L) * Real.exp (-(s * u))| ≤
        (ε / 4) * (Real.exp (-(s * M)) / s) := by linarith
    have h5 : s * |∫ u in Set.Ioi M, (buchstab u - L) * Real.exp (-(s * u))| ≤
        (ε / 4) * Real.exp (-(s * M)) := by
      have := mul_le_mul_of_nonneg_left h4 hs0.le
      have hsimp : s * ((ε / 4) * (Real.exp (-(s * M)) / s)) = (ε / 4) * Real.exp (-(s * M)) := by
        field_simp [hs0.ne']
      linarith
    have hexp1 : Real.exp (-(s * M)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    have h6 : (ε / 4) * Real.exp (-(s * M)) ≤ ε / 4 := by nlinarith
    linarith
  -- Bound |L * (exp (-s) - 1)| ≤ s * |L|
  have hExpDiff : |L * (Real.exp (-s) - 1)| ≤ s * |L| := by
    have hle1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hge1 : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
    rw [abs_mul, abs_of_nonpos (by linarith : Real.exp (-s) - 1 ≤ 0)]
    have hneg : -(Real.exp (-s) - 1) ≤ s := by linarith
    have := mul_le_mul_of_nonneg_left hneg (abs_nonneg L)
    linarith
  -- Put everything together
  rw [Real.dist_eq]
  have hdecomp : s * (1 + laplaceBuchstab s) - L =
      s + L * (Real.exp (-s) - 1) +
      s * (∫ u in Set.Ioc (1 : ℝ) M, (buchstab u - L) * Real.exp (-(s * u))) +
      s * (∫ u in Set.Ioi M, (buchstab u - L) * Real.exp (-(s * u))) := by
    have hmul := congrArg (s * ·) hDiffEq
    have hsimp : s * (laplaceBuchstab s - L * (Real.exp (-s) / s)) =
        s * laplaceBuchstab s - L * Real.exp (-s) := by
      field_simp [hs0.ne']
    rw [hsimp, hSplit, mul_add] at hmul
    linarith
  rw [hdecomp]
  have htri : |s + L * (Real.exp (-s) - 1) +
      s * (∫ u in Set.Ioc (1 : ℝ) M, (buchstab u - L) * Real.exp (-(s * u))) +
      s * (∫ u in Set.Ioi M, (buchstab u - L) * Real.exp (-(s * u)))| ≤
      |s| + |L * (Real.exp (-s) - 1)| +
      |s * (∫ u in Set.Ioc (1 : ℝ) M, (buchstab u - L) * Real.exp (-(s * u)))| +
      |s * (∫ u in Set.Ioi M, (buchstab u - L) * Real.exp (-(s * u)))| := by
    calc |s + L * (Real.exp (-s) - 1) +
            s * (∫ u in Set.Ioc (1 : ℝ) M, (buchstab u - L) * Real.exp (-(s * u))) +
            s * (∫ u in Set.Ioi M, (buchstab u - L) * Real.exp (-(s * u)))|
        ≤ |s + L * (Real.exp (-s) - 1) +
            s * (∫ u in Set.Ioc (1 : ℝ) M, (buchstab u - L) * Real.exp (-(s * u)))| +
          |s * (∫ u in Set.Ioi M, (buchstab u - L) * Real.exp (-(s * u)))| := abs_add_le _ _
      _ ≤ |s + L * (Real.exp (-s) - 1)| +
          |s * (∫ u in Set.Ioc (1 : ℝ) M, (buchstab u - L) * Real.exp (-(s * u)))| +
          |s * (∫ u in Set.Ioi M, (buchstab u - L) * Real.exp (-(s * u)))| := by
            linarith [abs_add_le (s + L * (Real.exp (-s) - 1))
              (s * (∫ u in Set.Ioc (1 : ℝ) M, (buchstab u - L) * Real.exp (-(s * u))))]
      _ ≤ |s| + |L * (Real.exp (-s) - 1)| +
          |s * (∫ u in Set.Ioc (1 : ℝ) M, (buchstab u - L) * Real.exp (-(s * u)))| +
          |s * (∫ u in Set.Ioi M, (buchstab u - L) * Real.exp (-(s * u)))| := by
            linarith [abs_add_le s (L * (Real.exp (-s) - 1))]
  have h1 : |s| = s := abs_of_pos hs0
  have h2 : |s * (∫ u in Set.Ioc (1 : ℝ) M, (buchstab u - L) * Real.exp (-(s * u)))| ≤
      s * ((M - 1) * (1 + |L|)) := by
    rw [abs_mul, abs_of_pos hs0]
    exact mul_le_mul_of_nonneg_left hHead hs0.le
  have h3 : |s * (∫ u in Set.Ioi M, (buchstab u - L) * Real.exp (-(s * u)))| ≤ ε / 4 := by
    rw [abs_mul, abs_of_pos hs0]
    exact hTail
  have hsumC : s + s * |L| + s * ((M - 1) * (1 + |L|)) = s * C := by
    dsimp only [C]; ring
  linarith

lemma integrableOn_log_mul_exp_neg_Ioi_zero :
    IntegrableOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Set.Ioi (0 : ℝ)) volume := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
    (Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)).symm
  rw [hunion]
  apply IntegrableOn.union
  · have hrpow : IntegrableOn (fun t : ℝ => (2 : ℝ) * t ^ (-(1 / 2 : ℝ))) (Set.Ioc (0 : ℝ) 1) volume :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1 / 2 : ℝ))
        (by norm_num)).1).const_mul 2
    have hmeas : AEStronglyMeasurable (fun t : ℝ => Real.log t * Real.exp (-t))
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      have hcont : ContinuousOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Set.Ioc (0 : ℝ) 1) := by
        refine ContinuousOn.mul (Real.continuousOn_log.mono ?_)
          (Real.continuous_exp.comp continuous_neg).continuousOn
        intro t ht; exact ne_of_gt ht.1
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    refine Integrable.mono' hrpow hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hlog_neg : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1
    have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hinv : Real.log ((Real.sqrt t)⁻¹) ≤ (Real.sqrt t)⁻¹ := by
      linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hsq)]
    have hlog_sq : Real.log t = 2 * Real.log (Real.sqrt t) := by
      have h := Real.log_pow (Real.sqrt t) 2
      rw [Real.sq_sqrt ht0.le] at h
      push_cast at h
      exact h
    rw [Real.log_inv] at hinv
    have habs_log : |Real.log t| ≤ 2 * t ^ (-(1 / 2 : ℝ)) := by
      rw [abs_of_nonpos hlog_neg, Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow]
      linarith
    calc |Real.log t| * Real.exp (-t)
        ≤ |Real.log t| * 1 := mul_le_mul_of_nonneg_left hexp1 (abs_nonneg _)
      _ ≤ 2 * t ^ (-(1 / 2 : ℝ)) := by linarith
  · have hdom : IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Set.Ioi (1 : ℝ)) volume := by
      have h := integrableOn_mul_exp_neg_mul (s := 1) one_pos 1
      refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
      simp only [one_mul]
    have hmeas : AEStronglyMeasurable (fun t : ℝ => Real.log t * Real.exp (-t))
        (volume.restrict (Set.Ioi (1 : ℝ))) := by
      have hcont : ContinuousOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Set.Ioi (1 : ℝ)) := by
        refine ContinuousOn.mul (Real.continuousOn_log.mono ?_)
          (Real.continuous_exp.comp continuous_neg).continuousOn
        intro t ht; exact ne_of_gt (lt_trans one_pos ht)
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    refine Integrable.mono' hdom hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := ht
    have hlog0 : 0 ≤ Real.log t := Real.log_nonneg (le_of_lt ht1)
    have hlogt : Real.log t ≤ t := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlog0 (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right hlogt (Real.exp_pos _).le

lemma expInt1_add_log_eq {s : ℝ} (hs : 0 < s) :
    expInt1 s + Real.log s =
      (1 - Real.exp (-s)) * Real.log s + ∫ t in Set.Ioi s, Real.log t * Real.exp (-t) := by
  have hIBP : ∀ B : ℝ, s ≤ B →
      ∫ t in s..B, Real.exp (-t) / t =
        Real.exp (-B) * Real.log B - Real.exp (-s) * Real.log s +
        ∫ t in s..B, Real.log t * Real.exp (-t) := by
    intro B hsB
    have hderiv : ∀ t ∈ Set.uIcc s B,
        HasDerivAt (fun x : ℝ => Real.exp (-x) * Real.log x)
          (Real.exp (-t) / t - Real.log t * Real.exp (-t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hsB] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hs ht.1
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
        have hneg : HasDerivAt (fun x : ℝ => -x) (-1) t := hasDerivAt_neg t
        convert hneg.exp using 1
        ring
      have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
      convert h1.mul h2 using 1
      rw [div_eq_mul_inv]
      ring
    have hCont1 : ContinuousOn (fun t : ℝ => Real.exp (-t) / t) (Set.Icc s B) := by
      apply ContinuousOn.div (Real.continuous_exp.comp continuous_neg).continuousOn continuousOn_id
      intro t ht; exact ne_of_gt (lt_of_lt_of_le hs ht.1)
    have hCont2 : ContinuousOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Set.Icc s B) := by
      refine ContinuousOn.mul (Real.continuousOn_log.mono ?_)
        (Real.continuous_exp.comp continuous_neg).continuousOn
      intro t ht; exact ne_of_gt (lt_of_lt_of_le hs ht.1)
    have hInt1 := hCont1.intervalIntegrable_of_Icc (μ := volume) hsB
    have hInt2 := hCont2.intervalIntegrable_of_Icc (μ := volume) hsB
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hInt1.sub hInt2)
    rw [intervalIntegral.integral_sub hInt1 hInt2] at hftc
    linarith
  have hLimL : Tendsto (fun B : ℝ => ∫ t in s..B, Real.exp (-t) / t) atTop (𝓝 (expInt1 s)) :=
    intervalIntegral_tendsto_integral_Ioi s (integrableOn_exp_div hs) tendsto_id
  have hIntLogS : IntegrableOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Set.Ioi s) volume :=
    integrableOn_log_mul_exp_neg_Ioi_zero.mono_set (Set.Ioi_subset_Ioi hs.le)
  have hLimLog : Tendsto (fun B : ℝ => ∫ t in s..B, Real.log t * Real.exp (-t))
      atTop (𝓝 (∫ t in Set.Ioi s, Real.log t * Real.exp (-t))) :=
    intervalIntegral_tendsto_integral_Ioi s hIntLogS tendsto_id
  have hLimB : Tendsto (fun B : ℝ => Real.exp (-B) * Real.log B) atTop (𝓝 0) := by
    have h0 : Tendsto (fun B : ℝ => B * Real.exp (-B)) atTop (𝓝 0) := by
      simpa only [pow_one] using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with B hB
    have hlog0 : 0 ≤ Real.log B := Real.log_nonneg hB
    have hlogB : Real.log B ≤ B := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hlog0), mul_comm]
    exact mul_le_mul_of_nonneg_right hlogB (Real.exp_pos _).le
  have hLimR : Tendsto (fun B : ℝ =>
      Real.exp (-B) * Real.log B - Real.exp (-s) * Real.log s +
      ∫ t in s..B, Real.log t * Real.exp (-t))
      atTop (𝓝 (-Real.exp (-s) * Real.log s + ∫ t in Set.Ioi s, Real.log t * Real.exp (-t))) := by
    have h := (hLimB.sub (tendsto_const_nhds (x := Real.exp (-s) * Real.log s))).add hLimLog
    simpa only [zero_sub, neg_mul] using h
  have hMain : expInt1 s =
      -Real.exp (-s) * Real.log s + ∫ t in Set.Ioi s, Real.log t * Real.exp (-t) := by
    refine tendsto_nhds_unique hLimL (hLimR.congr' ?_)
    filter_upwards [eventually_ge_atTop s] with B hB
    exact (hIBP B hB).symm
  linarith

lemma tendsto_expInt1_add_log_nhdsGT_zero :
    Tendsto (fun s : ℝ => expInt1 s + Real.log s) (𝓝[>] 0)
      (𝓝 (-Real.eulerMascheroniConstant)) := by
  -- Term 1: (1 - exp (-s)) * log s → 0 as s → 0^+
  have hTerm1 : Tendsto (fun s : ℝ => (1 - Real.exp (-s)) * Real.log s) (𝓝[>] 0) (𝓝 0) := by
    have hsqrt : Tendsto (fun s : ℝ => 2 * Real.sqrt s) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa only [Real.sqrt_zero, mul_zero] using h.const_mul 2
    refine squeeze_zero_norm' ?_ hsqrt
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
    filter_upwards [hIoo] with s hs
    have hs0 : 0 < s := hs.1
    have hs1 : s < 1 := hs.2
    rw [Real.norm_eq_abs, abs_mul]
    have h1e : 0 ≤ 1 - Real.exp (-s) := by
      have := Real.exp_le_one_iff.mpr (show -s ≤ 0 by linarith)
      linarith
    have h1e_le : 1 - Real.exp (-s) ≤ s := by
      linarith [Real.add_one_le_exp (-s)]
    have hlog_neg : Real.log s ≤ 0 := Real.log_nonpos hs0.le hs1.le
    have hneg_log : -Real.log s ≤ 2 / Real.sqrt s := by
      have hsq : Real.sqrt s > 0 := Real.sqrt_pos.mpr hs0
      have hinv : Real.log ((Real.sqrt s)⁻¹) ≤ (Real.sqrt s)⁻¹ := by
        linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hsq)]
      have hlog_sq : Real.log s = 2 * Real.log (Real.sqrt s) := by
        have h := Real.log_pow (Real.sqrt s) 2
        rw [Real.sq_sqrt hs0.le] at h
        push_cast at h
        exact h
      rw [Real.log_inv] at hinv
      rw [hlog_sq, div_eq_mul_inv]
      linarith
    rw [abs_of_nonneg h1e, abs_of_nonpos hlog_neg]
    have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
    calc (1 - Real.exp (-s)) * -Real.log s
        ≤ s * (2 / Real.sqrt s) :=
          mul_le_mul h1e_le hneg_log (by linarith) hs0.le
      _ = 2 * Real.sqrt s := by
          have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0.le
          field_simp [hsq_pos.ne']
          linarith
  -- Term 2: ∫_{Ioi s} log t * exp (-t) → ∫_{Ioi 0} log t * exp (-t) as s → 0^+
  have hTerm2 : Tendsto (fun s : ℝ => ∫ t in Set.Ioi s, Real.log t * Real.exp (-t))
      (𝓝[>] 0) (𝓝 (∫ t in Set.Ioi (0 : ℝ), Real.log t * Real.exp (-t))) := by
    have hInt0 := integrableOn_log_mul_exp_neg_Ioi_zero
    have hEqInd : ∀ s : ℝ, 0 < s →
        ∫ t in Set.Ioi s, Real.log t * Real.exp (-t) =
        ∫ t in Set.Ioi (0 : ℝ), (Set.Ioi s).indicator
          (fun t : ℝ => Real.log t * Real.exp (-t)) t := by
      intro s hs
      rw [setIntegral_indicator measurableSet_Ioi,
        Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hs.le)]
    have hLimInd : Tendsto (fun s : ℝ => ∫ t in Set.Ioi (0 : ℝ),
        (Set.Ioi s).indicator (fun t : ℝ => Real.log t * Real.exp (-t)) t)
        (𝓝[>] 0) (𝓝 (∫ t in Set.Ioi (0 : ℝ), Real.log t * Real.exp (-t))) := by
      apply tendsto_integral_filter_of_dominated_convergence
        (bound := fun t => ‖Real.log t * Real.exp (-t)‖)
      · filter_upwards with s
        exact hInt0.aestronglyMeasurable.indicator measurableSet_Ioi
      · filter_upwards with s
        filter_upwards with t
        exact norm_indicator_le_norm_self _ _
      · exact hInt0.norm
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, t ∈ Set.Ioi s := by
          filter_upwards [Ioo_mem_nhdsGT ht0] with s hs
          exact hs.2
        exact tendsto_const_nhds.congr' (hev.mono fun s hs => (Set.indicator_of_mem hs _).symm)
    refine hLimInd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hEqInd s hs).symm
  have hSum := hTerm1.add hTerm2
  rw [zero_add, ← neg_neg (∫ t in Set.Ioi (0 : ℝ), Real.log t * Real.exp (-t)),
    ← Real.eulerMascheroniConstant_eq_neg_integral_log] at hSum
  refine hSum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (expInt1_add_log_eq hs).symm

theorem buchstab_tendsto_exp_neg_gamma :
    Tendsto buchstab atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  obtain ⟨L, hL⟩ := buchstab_exists_limit
  have h1 : Tendsto (fun s : ℝ => s * (1 + laplaceBuchstab s)) (𝓝[>] 0) (𝓝 L) :=
    tendsto_mul_laplaceBuchstab_nhdsGT_zero hL
  have h2 : Tendsto (fun s : ℝ => Real.exp (expInt1 s + Real.log s)) (𝓝[>] 0)
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) :=
    (Real.continuous_exp.tendsto _).comp tendsto_expInt1_add_log_nhdsGT_zero
  have hEq : (fun s : ℝ => s * (1 + laplaceBuchstab s)) =ᶠ[𝓝[>] 0]
      (fun s : ℝ => Real.exp (expInt1 s + Real.log s)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : 0 < s := hs
    rw [laplace_ident hs0, Real.exp_add, Real.exp_log hs0, mul_comm]
  have hLeq : L = Real.exp (-Real.eulerMascheroniConstant) :=
    tendsto_nhds_unique (h1.congr' hEq) h2
  rwa [← hLeq]

theorem buchstab_oscillates_above_below {lam_exp : ℝ} (_hlam : 1 < lam_exp) :
    (∃ u : ℝ, lam_exp < u ∧ 1 < Real.exp Real.eulerMascheroniConstant * buchstab u) ∧
    (∃ u : ℝ, lam_exp < u ∧ Real.exp Real.eulerMascheroniConstant * buchstab u < 1) := by
  let T : ℕ := Nat.ceil lam_exp + 1
  have hT1 : 1 ≤ T := by omega
  have hlamT : lam_exp < (T : ℝ) := by
    have h := Nat.le_ceil lam_exp
    push_cast [T]
    linarith
  obtain ⟨⟨u_pos, hu_pos, hgt⟩, ⟨u_neg, hu_neg, hlt⟩⟩ :=
    buchstab_oscillates_around_limit buchstab_tendsto_exp_neg_gamma T hT1
  have hexp_pos : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
  have hcancel : Real.exp Real.eulerMascheroniConstant *
      Real.exp (-Real.eulerMascheroniConstant) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  constructor
  · refine ⟨u_pos, lt_of_lt_of_le hlamT hu_pos.1, ?_⟩
    have hmul := mul_lt_mul_of_pos_left hgt hexp_pos
    rwa [hcancel] at hmul
  · refine ⟨u_neg, lt_of_lt_of_le hlamT hu_neg.1, ?_⟩
    have hmul := mul_lt_mul_of_pos_left hlt hexp_pos
    rwa [hcancel] at hmul

end Conjectures.Goldbach.Maier1985.Buchstab

import Mathlib

namespace Conjectures.TriangleLogSaving.Lc1Aux

open MeasureTheory Set

noncomputable section

/-- Exact Buchstab-type iteration matching `Conjectures.TriangleLogSaving.Lc1`. -/
def fIter : ℕ → ℝ → ℝ :=
  Nat.rec (fun _ : ℝ => (1 : ℝ)) (fun _ g u =>
    if u ≤ 2 then 1 else 1 + ∫ t in (1 : ℝ)..(u - 1), g t / t)

def Fbuch (u : ℝ) : ℝ := fIter ⌈u⌉₊ u

def vFunc (a : ℝ) : ℝ := 3 * (Fbuch (1 / a) - Fbuch 4 + 1) / 73

lemma fIter_zero (u : ℝ) : fIter 0 u = 1 := rfl

lemma fIter_succ (k : ℕ) (u : ℝ) :
    fIter (k + 1) u = if u ≤ 2 then 1 else 1 + ∫ t in (1 : ℝ)..(u - 1), fIter k t / t := rfl

lemma fIter_succ_eq_max (k : ℕ) (u : ℝ) :
    fIter (k + 1) u = 1 + ∫ t in (1 : ℝ)..(max 1 (u - 1)), fIter k t / t := by
  rw [fIter_succ]
  by_cases hu : u ≤ 2
  · simp only [hu, ↓reduceIte, max_eq_left (by linarith : u - 1 ≤ 1),
      intervalIntegral.integral_same, add_zero]
  · simp only [hu, ↓reduceIte, max_eq_right (by linarith : (1 : ℝ) ≤ u - 1)]

lemma fIter_le_two (k : ℕ) {u : ℝ} (hu : u ≤ 2) : fIter k u = 1 := by
  cases k with
  | zero => rfl
  | succ k => simp [fIter_succ, hu]

lemma fIter_stabilize :
    ∀ k m : ℕ, k ≤ m → ∀ u : ℝ, u ≤ (k : ℝ) + 2 → fIter k u = fIter m u := by
  intro k
  induction k with
  | zero =>
    intro m _ u hu
    rw [fIter_zero, fIter_le_two m (by push_cast at hu; linarith)]
  | succ k ih =>
    intro m hkm u hu
    cases m with
    | zero => omega
    | succ m =>
      have hkm' : k ≤ m := by omega
      rw [fIter_succ, fIter_succ]
      by_cases hu2 : u ≤ 2
      · simp [hu2]
      · simp only [hu2, ↓reduceIte]
        congr 1
        refine intervalIntegral.integral_congr fun t ht => ?_
        have ht_le : t ≤ (k : ℝ) + 2 := by
          have h1 : t ≤ max 1 (u - 1) :=
            (Set.mem_uIcc.mp ht).elim (fun h => h.2.trans (le_max_right _ _))
              (fun h => h.2.trans (le_max_left _ _))
          have h2 : max (1 : ℝ) (u - 1) ≤ (k : ℝ) + 2 :=
            max_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by push_cast at hu; linarith)
          exact h1.trans h2
        rw [ih m hkm' t ht_le]

lemma Fbuch_eq_fIter (k : ℕ) {u : ℝ} (hu : u ≤ (k : ℝ) + 2) : Fbuch u = fIter k u := by
  unfold Fbuch
  let m := max ⌈u⌉₊ k
  have h1 : u ≤ (⌈u⌉₊ : ℝ) + 2 := by linarith [Nat.le_ceil u]
  rw [fIter_stabilize ⌈u⌉₊ m (le_max_left _ _) u h1,
      ← fIter_stabilize k m (le_max_right _ _) u hu]

lemma Fbuch_of_le_two {u : ℝ} (hu : u ≤ 2) : Fbuch u = 1 := by
  rw [Fbuch_eq_fIter 0 (by linarith), fIter_zero]

lemma Fbuch_of_two_lt {u : ℝ} (hu : 2 < u) :
    Fbuch u = 1 + ∫ t in (1 : ℝ)..(u - 1), Fbuch t / t := by
  let k := ⌈u⌉₊
  have hu_le : u ≤ (k : ℝ) + 3 := by linarith [Nat.le_ceil u]
  rw [Fbuch_eq_fIter (k + 1) (by push_cast; linarith), fIter_succ]
  simp only [not_le_of_gt hu, ↓reduceIte]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  have ht_le : t ≤ (k : ℝ) + 2 := by
    rcases Set.mem_uIcc.mp ht with h | h
    · linarith [h.2]
    · linarith [h.1, h.2]
  rw [Fbuch_eq_fIter k ht_le]

lemma Fbuch_eq_max (u : ℝ) :
    Fbuch u = 1 + ∫ t in (1 : ℝ)..(max 1 (u - 1)), Fbuch t / t := by
  by_cases hu : u ≤ 2
  · rw [Fbuch_of_le_two hu, max_eq_left (by linarith), intervalIntegral.integral_same, add_zero]
  · rw [Fbuch_of_two_lt (lt_of_not_ge hu), max_eq_right (by linarith)]

lemma fIter_props : ∀ k : ℕ,
    ContinuousOn (fIter k) (Ici 1) ∧
    (∀ u : ℝ, 1 ≤ u → 1 ≤ fIter k u ∧ fIter k u ≤ u) ∧
    MonotoneOn (fIter k) (Ici 1) := by
  intro k
  induction k with
  | zero =>
    exact ⟨continuousOn_const, fun u hu => ⟨le_rfl, hu⟩, monotoneOn_const⟩
  | succ k ih =>
    rcases ih with ⟨hcont, hbd, _⟩
    have hdiv_cont : ContinuousOn (fun t : ℝ => fIter k t / t) (Ici 1) :=
      hcont.div continuousOn_id (fun t ht => by linarith [Set.mem_Ici.mp ht])
    have hint_on : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b →
        IntervalIntegrable (fun t : ℝ => fIter k t / t) volume a b := fun a b ha hb =>
      (hdiv_cont.mono (fun t (ht : t ∈ uIcc a b) => le_trans (le_min ha hb) ht.1)).intervalIntegrable
    have hprim_cont : ContinuousOn (fun y : ℝ => ∫ t in (1 : ℝ)..y, fIter k t / t) (Ici 1) := by
      intro y hy
      have hy1 : 1 ≤ y := Set.mem_Ici.mp hy
      have hint_u : IntegrableOn (fun t : ℝ => fIter k t / t) (uIcc 1 (y + 1)) volume := by
        rw [Set.uIcc_of_le (by linarith)]
        exact (hdiv_cont.mono (fun t (ht : t ∈ Icc (1 : ℝ) (y + 1)) => ht.1)).integrableOn_Icc
      have h1 : ContinuousOn (fun x : ℝ => ∫ t in (1 : ℝ)..x, fIter k t / t) (Icc 1 (y + 1)) := by
        have h := intervalIntegral.continuousOn_primitive_interval hint_u
        rwa [Set.uIcc_of_le (by linarith)] at h
      have hmem : Icc 1 (y + 1) ∈ nhdsWithin y (Ici 1) := by
        refine Metric.mem_nhdsWithin_iff.mpr ⟨1, zero_lt_one, fun z ⟨hz1, hz2⟩ => ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz1
        exact ⟨hz2, by linarith⟩
      exact (h1.continuousWithinAt ⟨hy, by linarith⟩).mono_of_mem_nhdsWithin hmem
    have hcont_succ : ContinuousOn (fIter (k + 1)) (Ici 1) := by
      have hfun : fIter (k + 1) = fun u => 1 + ∫ t in (1 : ℝ)..(max 1 (u - 1)), fIter k t / t :=
        funext (fIter_succ_eq_max k)
      rw [hfun]
      refine continuousOn_const.add (hprim_cont.comp ?_ (fun u _ => le_max_left 1 (u - 1)))
      exact (continuous_const.max (continuous_id.sub continuous_const)).continuousOn
    have hbd_succ : ∀ u : ℝ, 1 ≤ u → 1 ≤ fIter (k + 1) u ∧ fIter (k + 1) u ≤ u := by
      intro u hu
      rw [fIter_succ]
      by_cases hu2 : u ≤ 2
      · simp only [hu2, ↓reduceIte]; exact ⟨le_rfl, hu⟩
      · simp only [hu2, ↓reduceIte]
        have hu2' : 2 < u := lt_of_not_ge hu2
        have hlo : 0 ≤ ∫ t in (1 : ℝ)..(u - 1), fIter k t / t :=
          intervalIntegral.integral_nonneg (by linarith) fun t ht =>
            div_nonneg (by linarith [(hbd t ht.1).1]) (by linarith [ht.1])
        have hhi : (∫ t in (1 : ℝ)..(u - 1), fIter k t / t) ≤ u - 2 := by
          have hpt : ∀ t ∈ Icc (1 : ℝ) (u - 1), fIter k t / t ≤ 1 := fun t ht =>
            (div_le_one (by linarith [ht.1])).mpr (hbd t ht.1).2
          have hm := intervalIntegral.integral_mono_on (by linarith)
            (hint_on 1 (u - 1) le_rfl (by linarith)) intervalIntegrable_const hpt
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hm
          linarith
        exact ⟨by linarith, by linarith⟩
    have hmono_succ : MonotoneOn (fIter (k + 1)) (Ici 1) := by
      intro a _ b _ hab
      rw [fIter_succ_eq_max, fIter_succ_eq_max]
      let a' := max (1 : ℝ) (a - 1)
      let b' := max (1 : ℝ) (b - 1)
      have hab' : a' ≤ b' := max_le_max le_rfl (by linarith)
      have ha' : 1 ≤ a' := le_max_left _ _
      have hb' : 1 ≤ b' := le_max_left _ _
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hint_on 1 a' le_rfl ha') (hint_on a' b' ha' hb')).symm
      have hnn : 0 ≤ ∫ t in a'..b', fIter k t / t :=
        intervalIntegral.integral_nonneg hab' fun t ht =>
          div_nonneg (by linarith [(hbd t (ha'.trans ht.1)).1]) (by linarith [ha'.trans ht.1])
      linarith
    exact ⟨hcont_succ, hbd_succ, hmono_succ⟩

lemma Fbuch_continuousOn : ContinuousOn Fbuch (Ici 1) := by
  intro u hu
  let k := ⌈u⌉₊ + 1
  have h1 : ContinuousOn (fIter k) (Icc 1 (u + 1)) :=
    (fIter_props k).1.mono (fun t ht => ht.1)
  have hmem : Icc 1 (u + 1) ∈ nhdsWithin u (Ici 1) := by
    refine Metric.mem_nhdsWithin_iff.mpr ⟨1, zero_lt_one, fun z ⟨hz1, hz2⟩ => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz1
    exact ⟨hz2, by linarith⟩
  have hcongr : Fbuch =ᶠ[nhdsWithin u (Ici 1)] fIter k := by
    filter_upwards [hmem] with z hz
    have hz_le : z ≤ (k : ℝ) + 2 := by
      dsimp only [k]; push_cast; linarith [hz.2, Nat.le_ceil u]
    exact Fbuch_eq_fIter k hz_le
  exact ((h1.continuousWithinAt ⟨hu, by linarith⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
    hcongr (Fbuch_eq_fIter k (by dsimp only [k]; push_cast; linarith [Nat.le_ceil u]))

lemma Fbuch_bounds {u : ℝ} (hu : 1 ≤ u) : 1 ≤ Fbuch u ∧ Fbuch u ≤ u := by
  rw [Fbuch_eq_fIter ⌈u⌉₊ (by linarith [Nat.le_ceil u])]
  exact (fIter_props ⌈u⌉₊).2.1 u hu

lemma Fbuch_mono : MonotoneOn Fbuch (Ici 1) := by
  intro a ha b hb hab
  let k := ⌈b⌉₊
  rw [Fbuch_eq_fIter k (hab.trans (by linarith [Nat.le_ceil b])),
      Fbuch_eq_fIter k (by linarith [Nat.le_ceil b])]
  exact (fIter_props k).2.2 ha hb hab

lemma Fbuch_div_intervalIntegrable {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntervalIntegrable (fun t : ℝ => Fbuch t / t) volume a b := by
  have hcont : ContinuousOn (fun t : ℝ => Fbuch t / t) (Ici 1) :=
    Fbuch_continuousOn.div continuousOn_id (fun t ht => by linarith [Set.mem_Ici.mp ht])
  exact (hcont.mono (fun t (ht : t ∈ uIcc a b) => le_trans (le_min ha hb) ht.1)).intervalIntegrable

lemma Fbuch_sub_eq_integral {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    Fbuch b - Fbuch a = ∫ t in (a - 1)..(b - 1), Fbuch t / t := by
  rw [Fbuch_eq_max b, Fbuch_eq_max a,
      max_eq_right (by linarith : (1 : ℝ) ≤ b - 1),
      max_eq_right (by linarith : (1 : ℝ) ≤ a - 1)]
  have h := intervalIntegral.integral_add_adjacent_intervals
    (Fbuch_div_intervalIntegrable le_rfl (by linarith : (1 : ℝ) ≤ a - 1))
    (Fbuch_div_intervalIntegrable (by linarith : (1 : ℝ) ≤ a - 1) (by linarith : (1 : ℝ) ≤ b - 1))
  linarith

lemma Fbuch_lipschitz {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    0 ≤ Fbuch b - Fbuch a ∧ Fbuch b - Fbuch a ≤ b - a := by
  refine ⟨sub_nonneg.mpr (Fbuch_mono ha (ha.trans hab) hab), ?_⟩
  rw [Fbuch_eq_max b, Fbuch_eq_max a]
  let a' := max (1 : ℝ) (a - 1)
  let b' := max (1 : ℝ) (b - 1)
  have hab' : a' ≤ b' := max_le_max le_rfl (by linarith)
  have ha' : 1 ≤ a' := le_max_left _ _
  have hb' : 1 ≤ b' := le_max_left _ _
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (Fbuch_div_intervalIntegrable le_rfl ha') (Fbuch_div_intervalIntegrable ha' hb')
  have hdiff : (1 + ∫ t in (1 : ℝ)..b', Fbuch t / t) - (1 + ∫ t in (1 : ℝ)..a', Fbuch t / t) =
      ∫ t in a'..b', Fbuch t / t := by linarith
  rw [hdiff]
  have hpt : ∀ t ∈ Icc a' b', Fbuch t / t ≤ 1 := fun t ht =>
    (div_le_one (by linarith [ha'.trans ht.1])).mpr (Fbuch_bounds (ha'.trans ht.1)).2
  have hm := intervalIntegral.integral_mono_on hab' (Fbuch_div_intervalIntegrable ha' hb')
    intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hm
  have hgap : b' - a' ≤ b - a := by
    dsimp only [a', b']
    by_cases h1 : b - 1 ≤ 1
    · rw [max_eq_left h1, max_eq_left (by linarith)]; linarith
    · rw [max_eq_right (le_of_not_ge h1)]
      have : a - 1 ≤ max (1 : ℝ) (a - 1) := le_max_right _ _
      linarith
  exact hm.trans hgap

lemma Fbuch_on_Icc_two_three {u : ℝ} (hu2 : 2 ≤ u) (hu3 : u ≤ 3) :
    Fbuch u = 1 + Real.log (u - 1) := by
  by_cases h : u = 2
  · subst h; rw [Fbuch_of_le_two le_rfl]; norm_num
  · have hu2' : 2 < u := lt_of_le_of_ne hu2 (Ne.symm h)
    rw [Fbuch_of_two_lt hu2']
    have heq : (∫ t in (1 : ℝ)..(u - 1), Fbuch t / t) = ∫ t in (1 : ℝ)..(u - 1), t⁻¹ := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht_le2 : t ≤ 2 := by
        rcases Set.mem_uIcc.mp ht with h1 | h1
        · linarith [h1.2]
        · linarith [h1.1, h1.2]
      rw [Fbuch_of_le_two ht_le2, one_div]
    rw [heq, integral_inv_of_pos zero_lt_one (by linarith), div_one]

lemma Fbuch_three : Fbuch 3 = 1 + Real.log 2 := by
  have h := Fbuch_on_Icc_two_three (by norm_num : (2 : ℝ) ≤ 3) le_rfl
  norm_num at h
  exact h

private lemma Fbuch_Icc_three_four_bounds {u : ℝ} (hu3 : 3 ≤ u) (hu4 : u ≤ 4) :
    1 + Real.log 2 + (1 / 2 : ℝ) * (u - 3) ≤ Fbuch u ∧
    Fbuch u ≤ 1 + Real.log 2 + (597 / 1000 : ℝ) * (u - 3) := by
  have hsub := Fbuch_sub_eq_integral (a := 3) (b := u) (by norm_num) hu3
  rw [Fbuch_three] at hsub
  have hint : (∫ t in (2 : ℝ)..(u - 1), Fbuch t / t) =
      ∫ t in (2 : ℝ)..(u - 1), (1 + Real.log (t - 1)) / t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht' : t ∈ Icc (2 : ℝ) (u - 1) := by
      rwa [Set.uIcc_of_le (by linarith : (2 : ℝ) ≤ u - 1)] at ht
    rw [Fbuch_on_Icc_two_three ht'.1 (by linarith [ht'.2])]
  have hcont : ContinuousOn (fun t : ℝ => (1 + Real.log (t - 1)) / t) (Icc 2 (u - 1)) := by
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht => by linarith [ht.1])
    refine continuousOn_const.add (ContinuousOn.log (continuousOn_id.sub continuousOn_const)
      (fun t ht => by linarith [ht.1]))
  have hint_ib : IntervalIntegrable (fun t : ℝ => (1 + Real.log (t - 1)) / t) volume 2 (u - 1) :=
    hcont.intervalIntegrable_of_Icc (by linarith)
  have hlo : (1 / 2 : ℝ) * (u - 3) ≤ ∫ t in (2 : ℝ)..(u - 1), (1 + Real.log (t - 1)) / t := by
    have hpt : ∀ t ∈ Icc (2 : ℝ) (u - 1), (1 / 2 : ℝ) ≤ (1 + Real.log (t - 1)) / t := by
      intro t ht
      have ht1_pos : 0 < t - 1 := by linarith [ht.1]
      have ht1_le2 : t - 1 ≤ 2 := by linarith [ht.2]
      have hlog : 1 - (t - 1)⁻¹ ≤ Real.log (t - 1) := Real.one_sub_inv_le_log_of_pos ht1_pos
      have hstep : (t - 2) / 2 ≤ 1 - (t - 1)⁻¹ := by
        have h1 : 1 - (t - 1)⁻¹ = (t - 2) / (t - 1) := by
          field_simp [ht1_pos.ne']; ring
        rw [h1]
        exact div_le_div_of_nonneg_left (by linarith [ht.1]) ht1_pos ht1_le2
      have hnum : t / 2 ≤ 1 + Real.log (t - 1) := by linarith
      rw [le_div_iff₀ (by linarith [ht.1])]
      linarith
    have hm := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint_ib hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  have hhi : (∫ t in (2 : ℝ)..(u - 1), (1 + Real.log (t - 1)) / t) ≤ (597 / 1000 : ℝ) * (u - 3) := by
    have hpt : ∀ t ∈ Icc (2 : ℝ) (u - 1), (1 + Real.log (t - 1)) / t ≤ (597 / 1000 : ℝ) := by
      intro t ht
      have ht1_pos : 0 < t - 1 := by linarith [ht.1]
      have hlog_split : Real.log (t - 1) = Real.log 2 + Real.log ((t - 1) / 2) := by
        rw [Real.log_div ht1_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]; ring
      have hlog_ub : Real.log ((t - 1) / 2) ≤ (t - 1) / 2 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hl2 : Real.log 2 < 694 / 1000 := by linarith [Real.log_two_lt_d9]
      have hnum : 1 + Real.log (t - 1) ≤ t / 2 + 194 / 1000 := by linarith
      rw [div_le_iff₀ (by linarith [ht.1])]
      nlinarith [ht.1]
    have hm := intervalIntegral.integral_mono_on (by linarith) hint_ib intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  have hnorm : (3 : ℝ) - 1 = 2 := by norm_num
  rw [hnorm, hint] at hsub
  exact ⟨by linarith, by linarith⟩

lemma Fbuch_four_bounds : (2193 / 1000 : ℝ) ≤ Fbuch 4 ∧ Fbuch 4 ≤ (2291 / 1000 : ℝ) := by
  have h := Fbuch_Icc_three_four_bounds (u := 4) (by norm_num) le_rfl
  have hl2_lo : (6931 / 10000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < (6932 / 10000 : ℝ) := by linarith [Real.log_two_lt_d9]
  exact ⟨by linarith, by linarith⟩

lemma Fbuch_linear_bounds : ∀ u : ℝ, 3 ≤ u →
    (548 / 1000 : ℝ) * u ≤ Fbuch u ∧ Fbuch u ≤ (573 / 1000 : ℝ) * u := by
  have hstep : ∀ n : ℕ, ∀ u : ℝ, 3 ≤ u → u ≤ (n : ℝ) + 4 →
      (548 / 1000 : ℝ) * u ≤ Fbuch u ∧ Fbuch u ≤ (573 / 1000 : ℝ) * u := by
    intro n
    induction n with
    | zero =>
      intro u hu3 hu4
      have hu4' : u ≤ 4 := by simpa using hu4
      have h := Fbuch_Icc_three_four_bounds hu3 hu4'
      have hl2_lo : (6931 / 10000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hl2_hi : Real.log 2 < (6932 / 10000 : ℝ) := by linarith [Real.log_two_lt_d9]
      exact ⟨by linarith, by linarith⟩
    | succ n ih =>
      intro u hu3 hu5
      by_cases hle : u ≤ (n : ℝ) + 4
      · exact ih u hu3 hle
      · let c : ℝ := (n : ℝ) + 4
        have hcu : c ≤ u := le_of_not_ge hle
        have huc1 : u ≤ c + 1 := by dsimp only [c]; push_cast at hu5; linarith
        have hc3 : 3 ≤ c := by dsimp only [c]; linarith [Nat.cast_nonneg (α := ℝ) n]
        have hFc := ih c hc3 le_rfl
        have hsub := Fbuch_sub_eq_integral (a := c) (b := u) (by linarith) hcu
        have hlo_pt : ∀ t ∈ Icc (c - 1) (u - 1), (548 / 1000 : ℝ) ≤ Fbuch t / t := by
          intro t ht
          have ht3 : 3 ≤ t := by dsimp only [c] at ht; linarith [ht.1, Nat.cast_nonneg (α := ℝ) n]
          have htc : t ≤ (n : ℝ) + 4 := by dsimp only [c] at huc1; linarith [ht.2]
          exact (le_div_iff₀ (by linarith)).mpr (ih t ht3 htc).1
        have hhi_pt : ∀ t ∈ Icc (c - 1) (u - 1), Fbuch t / t ≤ (573 / 1000 : ℝ) := by
          intro t ht
          have ht3 : 3 ≤ t := by dsimp only [c] at ht; linarith [ht.1, Nat.cast_nonneg (α := ℝ) n]
          have htc : t ≤ (n : ℝ) + 4 := by dsimp only [c] at huc1; linarith [ht.2]
          exact (div_le_iff₀ (by linarith)).mpr (ih t ht3 htc).2
        have hlo := intervalIntegral.integral_mono_on (by linarith)
          intervalIntegrable_const (Fbuch_div_intervalIntegrable (by linarith) (by linarith)) hlo_pt
        have hhi := intervalIntegral.integral_mono_on (by linarith)
          (Fbuch_div_intervalIntegrable (by linarith) (by linarith)) intervalIntegrable_const hhi_pt
        rw [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
        exact ⟨by linarith, by linarith⟩
  intro u hu3
  exact hstep ⌈u⌉₊ u hu3 (by linarith [Nat.le_ceil u])

lemma vFunc_numeric_bounds : vFunc (23 / 1000) < 1 ∧ 1 < vFunc (1 / 50) := by
  unfold vFunc
  have h4 := Fbuch_four_bounds
  have h1 := (Fbuch_linear_bounds (1 / (23 / 1000 : ℝ)) (by norm_num)).2
  have h2 := (Fbuch_linear_bounds (1 / (1 / 50 : ℝ)) (by norm_num)).1
  constructor <;> linarith

end

end Conjectures.TriangleLogSaving.Lc1Aux

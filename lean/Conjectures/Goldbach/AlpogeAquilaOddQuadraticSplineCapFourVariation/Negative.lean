import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Delay

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace AquilaSpline

theorem segment_mono {F D : ℝ → ℝ} {l r : ℝ} (h : l ≤ r) (hc : ContinuousOn F (Icc l r))
    (hd : ∀ x ∈ Ioo l r, HasDerivAt F (D x) x) (hs : ∀ x ∈ Ioo l r, 0 ≤ D x) :
    F l ≤ F r := by
  rcases h.eq_or_lt with rfl | hh
  · rfl
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope F D hh hc hd
  have hp := hs y hy
  rw [he] at hp
  have hz := (le_div_iff₀ (sub_pos.mpr hh)).mp hp
  simpa using sub_nonneg.mp (by simpa using hz : 0 ≤ F r-F l)

theorem segment_anti {F D : ℝ → ℝ} {l r : ℝ} (h : l ≤ r) (hc : ContinuousOn F (Icc l r))
    (hd : ∀ x ∈ Ioo l r, HasDerivAt F (D x) x) (hs : ∀ x ∈ Ioo l r, D x ≤ 0) :
    F r ≤ F l := by
  have hp := segment_mono (F := fun x ↦ -F x) h hc.neg (fun x hx ↦ (hd x hx).neg)
    (fun x hx ↦ neg_nonneg.mpr (hs x hx))
  exact neg_le_neg_iff.mp hp

theorem cumulative_identity (a : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    t * cumulative (-a) t =
      (1-a) * (∫ x in (0:ℝ)..t-1, cumulative (-a) x) +
      ∫ x in t-1..t, cumulative (-a) x := by
  let G := cumulative (-a)
  let P := fun x : ℝ ↦ ∫ y in (0:ℝ)..x, G y
  let F := fun x : ℝ ↦ x*G x - P x + a*P (x-1)
  have hg : Continuous G := cumulative_continuous _
  have hp : Continuous P := intervalIntegral.continuous_primitive (fun l r ↦ hg.intervalIntegrable l r) _
  have hdP (x : ℝ) : HasDerivAt P (G x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hd (x : ℝ) (hx : 1 < x) : HasDerivAt F 0 x := by
    have hh := (((hasDerivAt_id x).mul (cumulative_deriv (-a) hx)).sub (hdP x)).add
      (((hdP (x-1)).comp_sub_const x 1).const_mul a)
    convert hh using 1 <;> try rfl
    change 0 = 1 * G x + x*((-a)*G (x-1)/x) - G x + a*G (x-1)
    field_simp [show x ≠ 0 by linarith]
    ring
  have hP1 : P 1 = 1 := by
    change (∫ x in (0:ℝ)..1, G x) = 1
    calc
      _ = ∫ _ : ℝ in 0..1, (1:ℝ) := intervalIntegral.integral_congr (fun x hx ↦
        cumulative_initial _ (by simpa [uIcc_of_le zero_le_one] using hx.2))
      _ = _ := by simp
  have hF1 : F 1 = 0 := by simp [F,P,hP1,G,cumulative_initial _ le_rfl]
  have hc : Continuous F :=
    ((continuous_id.mul hg).sub hp).add (continuous_const.mul (hp.comp (continuous_id.sub continuous_const)))
  have he : F t = F 1 := by
    rcases ht.eq_or_lt with rfl | hh
    · rfl
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) hh hc.continuousOn
      (fun z hz ↦ hd z hz.1)
    have hh' := (eq_div_iff (sub_pos.mpr hh).ne').mp he
    linarith
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hg.intervalIntegrable 0 (t-1))
    (hg.intervalIntegrable (t-1) t)
  rw [hF1] at he
  change t*G t-P t+a*P (t-1) = 0 at he
  change P (t-1) + (∫ x in t-1..t, G x) = P t at hi
  change t*G t = (1-a)*P (t-1) + _
  linarith

theorem negative_cumulative_nonneg {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) (x : ℝ) :
    0 ≤ cumulative (-a) x := by
  by_cases hx : x ≤ 1
  · rw [cumulative_initial _ hx]
    norm_num
  have hx0 : 0 ≤ x := by linarith
  let G := cumulative (-a)
  have hg : Continuous G := cumulative_continuous _
  obtain ⟨y,hy,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hx0) hg.continuousOn
  suffices h : 0 ≤ G y from h.trans ((isMinOn_iff.mp hmin) x (right_mem_Icc.mpr hx0))
  by_contra! hn
  have hy1 : 1 < y := by
    by_contra! h
    have := cumulative_initial (-a) h
    change G y = 1 at this
    linarith
  have hlow (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ y) :
      (v-u)*G y ≤ ∫ s in u..v, G s := by
    have hh := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ ↦ G y) (g := G)
      huv intervalIntegrable_const (hg.intervalIntegrable _ _) (fun s hs ↦
        (isMinOn_iff.mp hmin) s ⟨hu.trans hs.1, hs.2.trans (hv.trans hy.2)⟩)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hh
  have h₁ := mul_le_mul_of_nonneg_left (hlow 0 (y-1) le_rfl (by linarith) (by linarith))
    (sub_nonneg.mpr hb)
  have h₂ := hlow (y-1) y (by linarith) (by linarith) le_rfl
  have hi := cumulative_identity a hy1.le
  change y*G y = _ at hi
  nlinarith only [h₁,h₂,hi,mul_neg_of_neg_of_pos hn (mul_pos ha (sub_pos.mpr hy1))]

theorem negative_cumulative_anti {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) : Antitone (cumulative (-a)) := by
  have h (l r : ℝ) (hl : 1 ≤ l) (hr : l ≤ r) : cumulative (-a) r ≤ cumulative (-a) l := by
    apply segment_anti hr (cumulative_continuous _).continuousOn
      (fun x hx ↦ cumulative_deriv (-a) (hl.trans_lt hx.1))
    intro x hx
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
      (negative_cumulative_nonneg ha hb _)) (by linarith [hx.1])
  intro l r hlr
  by_cases hl : 1 ≤ l
  · exact h _ _ hl hlr
  rw [cumulative_initial _ (le_of_not_ge hl)]
  by_cases hr : 1 ≤ r
  · simpa only [cumulative_initial _ (le_refl 1)] using h 1 r le_rfl hr
  · rw [cumulative_initial _ (le_of_not_ge hr)]

theorem negative_power_anti {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) {l r : ℝ}
    (hl : 1 ≤ l) (hr : l ≤ r) :
    r^a * cumulative (-a) r ≤ l^a * cumulative (-a) l := by
  have hp (x : ℝ) (hx : x ∈ Icc l r) : 0 < x := by linarith [hx.1]
  have hc : ContinuousOn (fun x : ℝ ↦ x^a*cumulative (-a) x) (Icc l r) :=
    (continuousOn_id.rpow_const (fun x hx ↦ Or.inl (hp x hx).ne')).mul (cumulative_continuous _).continuousOn
  let D := fun x : ℝ ↦ a*x^(a-1)*(cumulative (-a) x-cumulative (-a) (x-1))
  have hd (x : ℝ) (hx : x ∈ Ioo l r) : HasDerivAt (fun x : ℝ ↦ x^a*cumulative (-a) x) (D x) x := by
    have hpx := hp x (Ioo_subset_Icc_self hx)
    have hh := ((hasDerivAt_id x).rpow_const (p := a) (Or.inl hpx.ne')).mul
      (cumulative_deriv (-a) (hl.trans_lt hx.1))
    convert hh using 1 <;> try rfl
    simp only [D,id_eq,one_mul,Real.rpow_sub_one hpx.ne']
    ring
  apply segment_anti hr hc hd
  intro x hx
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha.le (Real.rpow_nonneg (hp x (Ioo_subset_Icc_self hx)).le _))
    (sub_nonpos.mpr (negative_cumulative_anti ha hb (by linarith)))

end AquilaSpline

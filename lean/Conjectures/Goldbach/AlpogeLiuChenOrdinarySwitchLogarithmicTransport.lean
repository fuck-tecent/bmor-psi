import Mathlib

open Set MeasureTheory

namespace ChenPrimeTransport

noncomputable def level (a c x : ℝ) : ℝ :=
  c + ∫ t in Ioc a x, (Real.log t)⁻¹

def rank (p : ℕ) : ℕ := ((Finset.Icc 2 p).filter Nat.Prime).card

theorem rank_lt {p q : ℕ} (hpq : p < q) (hq : q.Prime) : rank p < rank q := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset ?_).2
  · exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.two_le, le_rfl⟩, hq⟩,
      fun h => hpq.not_ge (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2⟩
  · intro n hn
    obtain ⟨hn', hpr⟩ := Finset.mem_filter.mp hn
    obtain ⟨h2, hnp⟩ := Finset.mem_Icc.mp hn'
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2, hnp.trans hpq.le⟩, hpr⟩

theorem logCont {x y : ℝ} (hx : 1 < x) :
    ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) (Icc x y) := by
  intro t ht
  have h := hx.trans_le ht.1
  exact ((Real.continuousAt_log (zero_lt_one.trans h).ne').inv₀ (Real.log_pos h).ne').continuousWithinAt

theorem level_diff {a c x y : ℝ} (ha : 1 < a) (hx : a ≤ x) (hxy : x ≤ y) :
    level a c y - level a c x = ∫ t in x..y, (Real.log t)⁻¹ := by
  have add := intervalIntegral.integral_add_adjacent_intervals
    ((logCont ha).intervalIntegrable_of_Icc (μ := volume) hx)
    ((logCont (ha.trans_le hx)).intervalIntegrable_of_Icc (μ := volume) hxy)
  rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le (hx.trans hxy)] at add
  unfold level
  linarith only [add]

theorem level_strict {a c : ℝ} (ha : 1 < a) : StrictMonoOn (level a c) (Ici a) := by
  intro x hx y _ hxy
  change a ≤ x at hx
  have oneX := ha.trans_le hx
  have pos := intervalIntegral.integral_pos hxy (logCont oneX)
    (fun t ht => (inv_pos.mpr (Real.log_pos (oneX.trans ht.1))).le)
    ⟨x, ⟨le_rfl, hxy.le⟩, inv_pos.mpr (Real.log_pos oneX)⟩
  linarith only [level_diff (c := c) ha hx hxy.le, pos]

theorem level_cont {a c b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ContinuousOn (level a c) (Icc a b) := by
  have hj := (logCont ha).intervalIntegrable_of_Icc (μ := volume) hab
  have h := intervalIntegral.continuousOn_primitive_interval' hj (left_mem_uIcc (a := a) (b := b))
  rw [uIcc_of_le hab] at h
  apply ((continuousOn_const (c := c)).add h).congr
  intro x hx
  change level a c x = c + ∫ t in a..x, (Real.log t)⁻¹
  rw [intervalIntegral.integral_of_le hx.1]
  rfl

theorem mass_lower {x y U : ℝ} (hx : 1 < x) (hxy : x ≤ y) (hyU : y ≤ U) :
    (y - x) / Real.log U ≤ ∫ t in x..y, (Real.log t)⁻¹ := by
  have hm := intervalIntegral.integral_mono_on (μ := volume) hxy
    (f := fun _ : ℝ => (Real.log U)⁻¹) intervalIntegrable_const
    ((logCont hx).intervalIntegrable_of_Icc hxy) (fun t ht =>
      inv_anti₀ (Real.log_pos (hx.trans_le ht.1))
        (Real.log_le_log (zero_lt_one.trans (hx.trans_le ht.1)) (ht.2.trans hyU)))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv] using hm

theorem brackets {a c p dm dp r : ℝ} (ha : 1 < a) (hm : 0 ≤ dm) (hd : 0 ≤ dp)
    (hp : 0 < p) (hal : a ≤ p * Real.exp (-dm))
    (errL : level a c p - (r-1) ≤ dm*p*Real.exp (-dm)/(Real.log p+dp))
    (errU : r - level a c p ≤ dp*p/(Real.log p+dp)) :
    level a c (p*Real.exp (-dm)) ≤ r-1 ∧ r ≤ level a c (p*Real.exp dp) := by
  let l := p * Real.exp (-dm)
  let u := p * Real.exp dp
  change a ≤ l at hal
  have hlp : l ≤ p := by
    dsimp [l]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hm)) hp.le).trans_eq (mul_one p)
  have hpu : p ≤ u := by
    dsimp [u]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr hd) hp.le
  have lpos : 0 < l := zero_lt_one.trans (ha.trans_le hal)
  have logU : Real.log u = Real.log p + dp := by
    simp [u, Real.log_mul hp.ne' (Real.exp_pos dp).ne']
  have den : 0 ≤ Real.log u := (Real.log_pos ((ha.trans_le hal).trans_le (hlp.trans hpu))).le
  have cancel : l * Real.exp dm = p := by simp [l, Real.exp_neg]
  have lhs : dm*p*Real.exp (-dm) ≤ p-l := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp dm) lpos.le
    rw [cancel] at h
    change dm*p*Real.exp (-dm) ≤ p - p*Real.exp (-dm)
    dsimp [l] at h
    linarith only [h]
  have rhs : dp*p ≤ u-p := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp dp) hp.le
    dsimp [u]
    linarith only [h]
  rw [← logU] at errL errU
  have hL := (div_le_div_of_nonneg_right lhs den).trans (mass_lower (ha.trans_le hal) hlp hpu)
  have hU := (div_le_div_of_nonneg_right rhs den).trans
    (mass_lower ((ha.trans_le hal).trans_le hlp) hpu le_rfl)
  have dL := level_diff (c := c) ha hal hlp
  have dU := level_diff (c := c) ha (hal.trans hlp) hpu
  exact ⟨by linarith only [dL, errL.trans hL], by linarith only [dU, errU.trans hU]⟩

theorem cell {a c l u r : ℝ} (ha : 1 < a) (hal : a ≤ l) (hlu : l ≤ u)
    (hL : level a c l ≤ r-1) (hU : r ≤ level a c u) :
    ∃ x y : ℝ, l ≤ x ∧ x ≤ y ∧ y ≤ u ∧ level a c x = r-1 ∧ level a c y = r ∧
      (∫ t in Ioc x y, (Real.log t)⁻¹) = 1 := by
  have cont := (level_cont (c := c) ha (hal.trans hlu)).mono (Icc_subset_Icc hal le_rfl)
  have iv := intermediate_value_Icc hlu cont
  obtain ⟨x, hx, hxr⟩ := iv (show r-1 ∈ Icc (level a c l) (level a c u) from ⟨hL, by linarith⟩)
  obtain ⟨y, hy, hyr⟩ := iv (show r ∈ Icc (level a c l) (level a c u) from ⟨by linarith, hU⟩)
  have xy : x ≤ y := by
    by_contra! h
    have hbad := level_strict (c := c) ha (hal.trans hy.1) (hal.trans hx.1) h
    linarith only [hbad, hxr, hyr]
  refine ⟨x, y, hx.1, xy, hy.2, hxr, hyr, ?_⟩
  have d := level_diff (c := c) ha (hal.trans hx.1) xy
  rw [intervalIntegral.integral_of_le xy] at d
  linarith only [d, hxr, hyr]

end ChenPrimeTransport

open ChenPrimeTransport

theorem Conjectures.Goldbach.AlpogeLiuChenOrdinarySwitchLogarithmicTransport : (by
  classical
  exact
    let π := fun p : ℕ => ((Finset.Icc 2 p).filter Nat.Prime).card
    let ℓ := fun (a c x : ℝ) => c + ∫ t in Set.Ioc a x, (Real.log t)⁻¹
    ∀ (P : Finset ℕ) (a c δminus δplus : ℝ),
      1 < a → 0 ≤ δminus → 0 ≤ δplus →
      (∀ p ∈ P, p.Prime ∧ a ≤ (p : ℝ)*Real.exp (-δminus)) →
      (∀ p ∈ P,
        ℓ a c (p : ℝ) - ((π p : ℝ)-1) ≤
          δminus*(p : ℝ)*Real.exp (-δminus)/(Real.log (p : ℝ)+δplus) ∧
        (π p : ℝ)-ℓ a c (p : ℝ) ≤
          δplus*(p : ℝ)/(Real.log (p : ℝ)+δplus)) →
      ∃ low high : ℕ → ℝ,
        (∀ p ∈ P,
          (p : ℝ)*Real.exp (-δminus) ≤ low p ∧ low p ≤ high p ∧
          high p ≤ (p : ℝ)*Real.exp δplus ∧
          ℓ a c (low p) = (π p : ℝ)-1 ∧ ℓ a c (high p) = (π p : ℝ) ∧
          (∫ t in Set.Ioc (low p) (high p), (Real.log t)⁻¹) = 1) ∧
        (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
          Disjoint (Set.Ioc (low p) (high p)) (Set.Ioc (low q) (high q)))) := by
  classical
  intro primeRank shiftedLevel P a c dm dp ha hm hd hP hE
  change ∀ p ∈ P, level a c p - ((rank p : ℝ)-1) ≤ _ ∧ (rank p : ℝ) - level a c p ≤ _ at hE
  have localCell (p : ℕ) : ∃ x y : ℝ, p ∈ P →
      (p:ℝ)*Real.exp (-dm) ≤ x ∧ x ≤ y ∧ y ≤ (p:ℝ)*Real.exp dp ∧
      level a c x = (rank p:ℝ)-1 ∧ level a c y = (rank p:ℝ) ∧
      (∫ t in Ioc x y, (Real.log t)⁻¹) = 1 := by
    by_cases h : p ∈ P
    · obtain ⟨hprime, hal⟩ := hP p h
      have hp : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
      obtain ⟨hl, hu⟩ := brackets ha hm hd hp hal (hE p h).1 (hE p h).2
      have lu : (p:ℝ)*Real.exp (-dm) ≤ (p:ℝ)*Real.exp dp :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hp.le
      obtain ⟨x, y, hxy⟩ := cell ha hal lu hl hu
      exact ⟨x, y, fun _ => hxy⟩
    · exact ⟨0, 0, fun h' => (h h').elim⟩
  choose low high hcell using localCell
  refine ⟨low, high, hcell, ?_⟩
  have sep (p q : ℕ) (hp : p ∈ P) (hq : q ∈ P) (hpq : p < q) : high p ≤ low q := by
    obtain ⟨hpL, hpLH, _, _, hpr, _⟩ := hcell p hp
    obtain ⟨hqL, _, _, hqr, _, _⟩ := hcell q hq
    have hn : rank p + 1 ≤ rank q := rank_lt hpq (hP q hq).1
    have hr : (rank p : ℝ) + 1 ≤ (rank q : ℝ) := by exact_mod_cast hn
    by_contra! h
    have hv := level_strict (c := c) ha ((hP q hq).2.trans hqL)
      (((hP p hp).2.trans hpL).trans hpLH) h
    linarith only [hv, hpr, hqr, hr]
  intro p hp q hq hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne hne with h | h
  · exact (sep p q hp hq h).not_gt (hy.1.trans_le hx.2)
  · exact (sep q p hq hp h).not_gt (hx.1.trans_le hy.2)

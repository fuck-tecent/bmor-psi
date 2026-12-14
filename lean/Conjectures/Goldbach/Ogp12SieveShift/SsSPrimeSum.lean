import Conjectures.Goldbach.Ogp12SieveShift.SsMertens
import Conjectures.Goldbach.Ogp12SieveShift.SsSeries

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open Finset Filter Topology ChenMertens
noncomputable section

def ssWindow (X : ℕ) (a b : ℝ) := ssPr ((X:ℝ)^b) \ ssPr ((X:ℝ)^a)

lemma ss_mem_window {X p : ℕ} {a b : ℝ} :
    p ∈ ssWindow X a b ↔ p.Prime ∧ (X:ℝ)^a ≤ p ∧ (p:ℝ) < (X:ℝ)^b := by
  rw [ssWindow, Finset.mem_sdiff, mem_ssPr, mem_ssPr]
  constructor
  · exact fun h => ⟨h.1.1, le_of_not_gt (fun e => h.2 ⟨h.1.1,e⟩),h.1.2⟩
  · exact fun h => ⟨⟨h.1,h.2.2⟩,fun e => h.2.1.not_gt e.2⟩

lemma ss_window_log {X p : ℕ} {a b : ℝ} (hx : 1 < (X:ℝ)) (hp : p ∈ ssWindow X a b) :
    Real.log p / Real.log X ∈ Set.Icc a b := by
  obtain ⟨hP,h1,h2⟩ := ss_mem_window.mp hp
  have hx' : 0 < (X:ℝ) := by linarith
  rw [Set.mem_Icc, le_div_iff₀ (Real.log_pos hx), div_le_iff₀ (Real.log_pos hx),
    ← Real.log_rpow hx', ← Real.log_rpow hx']
  exact ⟨Real.log_le_log (by positivity) h1,Real.log_le_log (by exact_mod_cast hP.pos) h2.le⟩

lemma ss_pr_mono {X : ℕ} {a b : ℝ} (hx : 1 < (X:ℝ)) (h : a ≤ b) :
    ssPr ((X:ℝ)^a) ⊆ ssPr ((X:ℝ)^b) := by
  intro p hp
  obtain ⟨h1,h2⟩ := mem_ssPr.mp hp
  exact mem_ssPr.mpr ⟨h1, h2.trans_le (Real.rpow_le_rpow_of_exponent_le hx.le h)⟩

lemma ss_window_add {X : ℕ} {a b d : ℝ} (hx : 1 < (X:ℝ)) (hab : a ≤ b) (hbd : b ≤ d)
    (u : ℕ → ℝ) : (∑ p ∈ ssWindow X a b, u p) + (∑ p ∈ ssWindow X b d, u p) =
      ∑ p ∈ ssWindow X a d, u p := by
  simp only [ssWindow, sum_sdiff_eq_sub (ss_pr_mono hx hab),
    sum_sdiff_eq_sub (ss_pr_mono hx hbd), sum_sdiff_eq_sub (ss_pr_mono hx (hab.trans hbd))]
  ring

lemma ss_recip_error {c : ℤ} (hc : c ≠ 0) {a b : ℝ} (hab : a < b)
    {X : ℕ} (hx : 1 < (X:ℝ)) (ha : 2 ≤ (X:ℝ)^a) :
    |(∑ p ∈ ssWindow X a b, ssG c p) -
      (primeRecipSumLt ((X:ℝ)^b) - primeRecipSumLt ((X:ℝ)^a))| ≤
        ssC c / Real.log ((X:ℝ)^a) := by
  have ht : (∑ p ∈ ssWindow X a b, 1 / (p:ℝ)) =
      primeRecipSumLt ((X:ℝ)^b) - primeRecipSumLt ((X:ℝ)^a) :=
    sum_sdiff_eq_sub (ss_pr_mono hx hab.le)
  rw [← ht, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum fun p _ => le_add_of_nonneg_right (abs_nonneg _)).trans
    (ssRem_sum hc (fun _ h => (ss_mem_window.mp h).1) (by linarith : 1 < (X:ℝ)^a)
      (fun _ h => (ss_mem_window.mp h).2.1))

set_option maxHeartbeats 600000 in
lemma ss_window_mass {a b : ℝ} (ha : 0 < a) (hab : a < b) {c : ℤ} (hc : c ≠ 0) :
    Tendsto (fun X : ℕ => ∑ p ∈ ssWindow X a b, ssG c p) atTop
      (𝓝 (Real.log b - Real.log a)) := by
  have htop : Tendsto (fun X : ℕ => (X:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun X : ℕ => (ssC c + 2*(mertensC+1))/Real.log ((X:ℝ)^a)) atTop
      (𝓝 (0:ℝ)) := tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp htop)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [htop.eventually (eventually_ge_atTop 2),he.eventually (gt_mem_nhds hε),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop 1)] with X hA he hx
  rw [Real.dist_eq]
  have hxa : 0 < (X:ℝ) := by linarith only [hx]
  have hAB := Real.rpow_le_rpow_of_exponent_le hx.le hab.le
  have h1 := abs_le.mp (mertens_reciprocal_sum_lt hA)
  have h2 := abs_le.mp ((mertens_reciprocal_sum_lt (hA.trans hAB)).trans
    (div_le_div_of_nonneg_left (by linarith only [mertensC_pos])
      (Real.log_pos (by linarith only [hA])) (Real.log_le_log (by linarith only [hA]) hAB)))
  have h3 := abs_le.mp (ss_recip_error hc hab hx hA)
  have hw (y : ℝ) (hy : 0 < y) :
      Real.log (Real.log ((X:ℝ)^y)) = Real.log y + Real.log (Real.log X) := by
    rw [Real.log_rpow hxa, Real.log_mul hy.ne' (Real.log_pos hx).ne']
  rw [hw a ha] at h1
  rw [hw b (ha.trans hab)] at h2
  rw [show (ssC c + 2*(mertensC+1))/Real.log ((X:ℝ)^a) = ssC c/Real.log ((X:ℝ)^a) +
    2*((mertensC+1)/Real.log ((X:ℝ)^a)) by ring] at he
  rw [abs_lt]
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,he]

def ssPrimeMean (f : ℝ → ℝ) (c : ℤ) (a b : ℝ) (X : ℕ) :=
  ∑ p ∈ ssWindow X a b, ssG c p * f (Real.log p / Real.log X)

lemma ss_cont_int {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    IntervalIntegrable (fun t => f t / t) MeasureTheory.volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc hab.le
    (hf.div continuousOn_id (fun _ h => (ha.trans_le h.1).ne'))

lemma ss_int_const {a b : ℝ} (ha : 0 < a) (hab : a < b) (r : ℝ) :
    (∫ t in a..b, r / t) = r * (Real.log b - Real.log a) := by
  simp_rw [div_eq_mul_inv r]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha (ha.trans hab),
    Real.log_div (ha.trans hab).ne' ha.ne']

set_option maxHeartbeats 600000 in
lemma ss_prime_piece {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) {c : ℤ} (hc : c ≠ 0)
    {ζ : ℝ} (hz : ∀ t ∈ Set.Icc a b, |f t - f a| ≤ ζ) {η : ℝ} (he : 0 < η) :
    ∀ᶠ X : ℕ in atTop, |ssPrimeMean f c a b X - (∫ t in a..b, f t / t)| <
      2 * ζ * (Real.log b - Real.log a) + η := by
  have hlo t (ht : t ∈ Set.Icc a b) : f a - ζ ≤ f t :=
    by linarith only [(abs_le.mp (hz t ht)).1]
  have hhi t (ht : t ∈ Set.Icc a b) : f t ≤ f a + ζ :=
    by linarith only [(abs_le.mp (hz t ht)).2]
  have hi1 : (f a - ζ) * (Real.log b - Real.log a) ≤ ∫ t in a..b, f t / t := by
    rw [← ss_int_const ha hab]
    exact intervalIntegral.integral_mono_on hab.le (ss_cont_int ha hab continuousOn_const)
      (ss_cont_int ha hab hf) (fun t ht => div_le_div_of_nonneg_right (hlo t ht) (ha.le.trans ht.1))
  have hi2 : (∫ t in a..b, f t / t) ≤ (f a + ζ) * (Real.log b - Real.log a) := by
    rw [← ss_int_const ha hab]
    exact intervalIntegral.integral_mono_on hab.le (ss_cont_int ha hab hf)
      (ss_cont_int ha hab continuousOn_const) (fun t ht => div_le_div_of_nonneg_right (hhi t ht) (ha.le.trans ht.1))
  have hm := ss_window_mass ha hab hc
  filter_upwards [Metric.tendsto_nhds.mp (hm.mul_const (f a - ζ)) η he,
    Metric.tendsto_nhds.mp (hm.mul_const (f a + ζ)) η he,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop 1)] with X h1 h2 hx
  rw [Real.dist_eq] at h1 h2
  have h3 : (∑ p ∈ ssWindow X a b, ssG c p) * (f a - ζ) ≤ ssPrimeMean f c a b X := by
    rw [sum_mul]
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hlo _ (ss_window_log hx hp))
      (ssG_mem c (ss_mem_window.mp hp).1).1
  have h4 : ssPrimeMean f c a b X ≤ (∑ p ∈ ssWindow X a b, ssG c p) * (f a + ζ) := by
    rw [sum_mul]
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hhi _ (ss_window_log hx hp))
      (ssG_mem c (ss_mem_window.mp hp).1).1
  rw [abs_lt]
  constructor <;> linarith only [hi1,hi2,(abs_lt.mp h1).1,(abs_lt.mp h2).2,h3,h4]

set_option maxHeartbeats 600000 in
lemma ss_prime_partition {a b : ℝ} (ha : 0 < a)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) {c : ℤ} (hc : c ≠ 0)
    {δ ζ : ℝ} (hd : 0 < δ)
    (hz : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |x-y| ≤ δ → |f x - f y| ≤ ζ)
    (n : ℕ) {u v : ℝ} (hu : a ≤ u) (hv : v ≤ b) (huv : u < v) (hw : v-u ≤ n*δ)
    {η : ℝ} (he : 0 < η) :
    ∀ᶠ X : ℕ in atTop, |ssPrimeMean f c u v X - (∫ t in u..v, f t / t)| <
      2 * ζ * (Real.log v - Real.log u) + η := by
  induction n generalizing u v η with
  | zero => simp only [Nat.cast_zero, zero_mul] at hw; linarith
  | succ n ih =>
    have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hu hv
    have hp := ha.trans_le hu
    by_cases h : v-u ≤ δ
    · apply ss_prime_piece hp huv (hf.mono hsub) hc _ he
      intro t ht
      apply hz t (hsub ht) u (hsub ⟨le_rfl,huv.le⟩)
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith only [ht.2,h]
    let w := u + δ
    have huw : u < w := by unfold w; linarith
    have hwv : w < v := by unfold w; linarith
    have he' := half_pos he
    have h1 := ss_prime_piece hp huw (hf.mono (Set.Icc_subset_Icc hu (hwv.le.trans hv))) hc
      (ζ:=ζ) (fun t ht => hz t ⟨hu.trans ht.1,ht.2.trans (hwv.le.trans hv)⟩ u
        (hsub ⟨le_rfl,huv.le⟩) (by
          rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
          exact sub_le_iff_le_add'.mpr ht.2)) he'
    have h2 := ih (u:=w) (hu.trans huw.le) hv hwv (by
      push_cast at hw
      unfold w
      linarith only [hw]) he'
    have hI := intervalIntegral.integral_add_adjacent_intervals
      (ss_cont_int hp huw (hf.mono (Set.Icc_subset_Icc hu (hwv.le.trans hv))))
      (ss_cont_int (hp.trans huw) hwv (hf.mono (Set.Icc_subset_Icc (hu.trans huw.le) hv)))
    filter_upwards [h1,h2,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_gt_atTop 1)] with X h1' h2' hx
    have hS : ssPrimeMean f c u w X + ssPrimeMean f c w v X = ssPrimeMean f c u v X :=
      ss_window_add hx huw.le hwv.le _
    rw [← hS, ← hI, add_sub_add_comm]
    apply (abs_add_le _ _).trans_lt
    linarith only [h1',h2']

theorem ss_prime_sum {a b : ℝ} (ha : 0 < a) (hab : a < b) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc a b)) {c : ℤ} (hc : c ≠ 0) :
    Tendsto (fun X : ℕ => ∑ p ∈ (ssPr ((X:ℝ)^b) \ ssPr ((X:ℝ)^a)),
      ssG c p * f (Real.log p / Real.log X)) atTop (𝓝 (∫ t in a..b, f t / t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hl : 0 < Real.log b - Real.log a := sub_pos.mpr (Real.log_lt_log ha hab)
  let ζ := ε / (4 * (Real.log b - Real.log a))
  have hz : 0 < ζ := by unfold ζ; positivity
  obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) ζ hz
  simp_rw [Real.dist_eq] at hu
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/δ)
  have h := ss_prime_partition ha hf hc hd hu n le_rfl le_rfl hab
    ((div_lt_iff₀ hd).mp hn).le (half_pos hε)
  rw [show 2*ζ*(Real.log b - Real.log a) + ε/2 = ε by unfold ζ; field_simp; ring] at h
  simp_rw [Real.dist_eq]
  exact h

end
end Conjectures.Goldbach.Ogp12SieveShift_aux

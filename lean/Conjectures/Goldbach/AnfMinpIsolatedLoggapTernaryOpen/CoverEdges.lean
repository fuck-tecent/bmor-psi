import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.PrunedAnchorConcentration
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverScaleSum

namespace Goldbach.IsolatedLoggap

open Filter Finset
open scoped BigOperators Classical


def coverEdge (V : Finset ℤ) (q J : ℕ) (n : ℤ) : Finset ℤ :=
  V ∩ progression q n J

theorem coverEdge_subset (V : Finset ℤ) (q J : ℕ) (n : ℤ) : coverEdge V q J n ⊆ V :=
  inter_subset_left

theorem coverEdge_card_le (V : Finset ℤ) (q J : ℕ) (n : ℤ) :
    (coverEdge V q J n).card ≤ J :=
  (card_le_card inter_subset_right).trans (progression_card_le q n J)

private noncomputable def coverStartEvent (V : Finset ℤ) (q J Y : ℕ) (l : ℤ)
    (event : Finset ℤ → Prop) : Finset ℕ :=
  (range Y).filter (fun u : ℕ => event (coverEdge V q J (l+u)))

private theorem mem_coverStartEvent {V : Finset ℤ} {q J Y : ℕ} {l : ℤ}
    {event : Finset ℤ → Prop} {u : ℕ} :
    u ∈ coverStartEvent V q J Y l event ↔ u ∈ range Y ∧ event (coverEdge V q J (l+u)) := by
  simp [coverStartEvent]


noncomputable def coverProbability (V : Finset ℤ) (P₁ P₂ : Finset ℕ) (Y : ℕ) (l : ℤ)
    (J : ℕ) (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) (q : ℕ)
    (event : Finset ℤ → Prop) : ℝ :=
  (∑ u ∈ coverStartEvent V q J Y l event,
    weight P₂ a₂ (retained P₁ a₁ q (l+u) J)) / stepWeightSum P₁ P₂ Y l J a₁ a₂ q

private theorem coverStartWeight_bounds (P₁ P₂ : Finset ℕ) (a₁ : ResidueChoices P₁)
    (a₂ : ResidueChoices P₂) (q J : ℕ) (n : ℤ) (hP₂ : ∀ p ∈ P₂, p.Prime) :
    0 ≤ weight P₂ a₂ (retained P₁ a₁ q n J) ∧
    weight P₂ a₂ (retained P₁ a₁ q n J) ≤ 1 / sieveDensity P₂ ^ J := by
  obtain ⟨hσ, hσ₁⟩ := sieveDensity_pos_le_one P₂ hP₂
  exact weight_bounds P₂ a₂ _ ((card_filter_le _ _).trans (progression_card_le q n J)) hσ hσ₁

theorem coverProbability_nonneg (V : Finset ℤ) (P₁ P₂ : Finset ℕ) (Y : ℕ) (l : ℤ)
    (J : ℕ) (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) (q : ℕ)
    (hP₂ : ∀ p ∈ P₂, p.Prime) (event : Finset ℤ → Prop) :
    0 ≤ coverProbability V P₁ P₂ Y l J a₁ a₂ q event := by
  unfold coverProbability stepWeightSum
  exact div_nonneg (sum_nonneg fun u _ => (coverStartWeight_bounds P₁ P₂ a₁ a₂ q J (l+u) hP₂).1)
    (sum_nonneg fun u _ => (coverStartWeight_bounds P₁ P₂ a₁ a₂ q J (l+u) hP₂).1)

theorem coverProbability_all (V : Finset ℤ) (P₁ P₂ : Finset ℕ) (Y : ℕ) (l : ℤ)
    (J : ℕ) (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) (q : ℕ)
    (hT : 0 < stepWeightSum P₁ P₂ Y l J a₁ a₂ q) :
    coverProbability V P₁ P₂ Y l J a₁ a₂ q (fun _ => True) = 1 := by
  rw [coverProbability, show coverStartEvent V q J Y l (fun _ => True) = range Y by
    ext u
    simp [mem_coverStartEvent]]
  exact div_self hT.ne'

theorem coverProbability_mono (V : Finset ℤ) (P₁ P₂ : Finset ℕ) (Y : ℕ) (l : ℤ)
    (J : ℕ) (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) (q : ℕ)
    (hP₂ : ∀ p ∈ P₂, p.Prime) {E F : Finset ℤ → Prop}
    (h : ∀ e, E e → F e) :
    coverProbability V P₁ P₂ Y l J a₁ a₂ q E ≤ coverProbability V P₁ P₂ Y l J a₁ a₂ q F := by
  unfold coverProbability stepWeightSum
  apply div_le_div_of_nonneg_right
  · apply sum_le_sum_of_subset_of_nonneg
    · intro u hu
      rw [mem_coverStartEvent] at hu ⊢
      exact ⟨hu.1, h _ hu.2⟩
    · exact fun u _ _ => (coverStartWeight_bounds P₁ P₂ a₁ a₂ q J (l+u) hP₂).1
  · exact sum_nonneg fun u _ => (coverStartWeight_bounds P₁ P₂ a₁ a₂ q J (l+u) hP₂).1


theorem coverProbability_support (V : Finset ℤ) (P₁ P₂ : Finset ℕ) (Y : ℕ) (l : ℤ)
    (J : ℕ) (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) (q : ℕ)
    (hP₂ : ∀ p ∈ P₂, p.Prime) (hT : 0 < stepWeightSum P₁ P₂ Y l J a₁ a₂ q)
    (e : Finset ℤ) :
    0 < coverProbability V P₁ P₂ Y l J a₁ a₂ q (· = e) ↔
      ∃ u ∈ range Y, coverEdge V q J (l+u) = e ∧
        0 < weight P₂ a₂ (retained P₁ a₁ q (l+u) J) := by
  rw [coverProbability, lt_div_iff₀ hT, zero_mul]
  constructor
  · intro h
    by_contra hn
    apply h.not_ge
    refine sum_nonpos fun u hu => le_of_not_gt fun hw => hn ?_
    rw [mem_coverStartEvent] at hu
    exact ⟨u, hu.1, hu.2, hw⟩
  · rintro ⟨u, hu, he, hw⟩
    apply hw.trans_le
    exact single_le_sum (f := fun t : ℕ => weight P₂ a₂ (retained P₁ a₁ q (l+t) J))
      (fun t _ => (coverStartWeight_bounds P₁ P₂ a₁ a₂ q J (l+t) hP₂).1)
      (mem_coverStartEvent.mpr ⟨hu, he⟩)


theorem coverProbability_vertex_eq (V : Finset ℤ) (P₁ P₂ : Finset ℕ) (Y : ℕ) (l : ℤ)
    (J : ℕ) (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) {q : ℕ} {v : ℤ}
    (hq : 0 < q) (hv : v ∈ V) (hs : survives P₁ a₁ v ∧ survives P₂ a₂ v)
    (hstart : ∀ h ∈ Icc 1 J, l ≤ v-(q:ℤ)*h ∧ v-(q:ℤ)*h < l+Y) :
    coverProbability V P₁ P₂ Y l J a₁ a₂ q (fun e => v ∈ e) =
      (∑ h ∈ Icc 1 J, anchoredWeight P₁ P₂ a₁ a₂ q v J h) /
        stepWeightSum P₁ P₂ Y l J a₁ a₂ q := by
  let shift (h : ℕ) := (v-(q:ℤ)*h-l).toNat
  have hcast (h : ℕ) (hh : h ∈ Icc 1 J) : (shift h:ℤ) = v-(q:ℤ)*h-l :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hstart h hh).1)
  have hstart_eq (h : ℕ) (hh : h ∈ Icc 1 J) : l+(shift h:ℤ) = v-(q:ℤ)*h := by
    rw [hcast h hh]
    ring
  have hmap :
      (Icc 1 J).image shift = coverStartEvent V q J Y l (fun e => v ∈ e) := by
    ext u
    constructor
    · rintro hu
      obtain ⟨h, hh, rfl⟩ := mem_image.mp hu
      refine mem_coverStartEvent.mpr ⟨mem_range.mpr ?_, mem_inter.mpr ⟨hv, mem_image.mpr ⟨h, hh, ?_⟩⟩⟩
      · exact_mod_cast (show (shift h:ℤ) < Y by rw [hcast h hh]; linarith [(hstart h hh).2])
      · rw [hstart_eq h hh]
        ring
    · intro hu
      obtain ⟨h, hh, hhu⟩ := mem_image.mp (mem_inter.mp (mem_coverStartEvent.mp hu).2).2
      exact mem_image.mpr ⟨h, hh, by
        exact_mod_cast (show (shift h:ℤ) = u by rw [hcast h hh]; linarith only [hhu])⟩
  unfold coverProbability
  rw [← hmap, sum_image]
  · congr 1
    exact sum_congr rfl fun h hh => by rw [hstart_eq h hh, anchoredWeight, ite_eq_left hs]
  · intro i hi j hj he
    have hq' : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne'
    have he' := congrArg (fun u : ℕ => (u:ℤ)) he
    rw [hcast i hi, hcast j hj] at he'
    have hm : (q:ℤ)*(i:ℤ) = (q:ℤ)*(j:ℤ) := by linarith only [he']
    exact_mod_cast mul_left_cancel₀ hq' hm


theorem coverProbability_mass_lower (P₁ P₂ : Finset ℕ) (Y : ℕ) (Q : Finset ℕ) (l : ℤ)
    (J : ℕ) (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) {y t : ℝ} {q : ℕ}
    (hyY : y ≤ Y) (ht : t ≤ y/2)
    (hq : q ∈ prunedSteps P₁ P₂ Y Q l J t a₁ a₂) :
    y/2 ≤ stepWeightSum P₁ P₂ Y l J a₁ a₂ q := by
  obtain ⟨hqQ, hg⟩ := mem_sdiff.mp hq
  have h := abs_le.mp (le_of_not_gt fun hb => hg (mem_badPrimeSteps.mpr ⟨hqQ, hb⟩))
  linarith only [h.1, hyY, ht]


theorem coverProbability_vertex_le (V : Finset ℤ) (P₁ P₂ : Finset ℕ) (Y : ℕ) (l : ℤ)
    (J : ℕ) (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) {q : ℕ} {v : ℤ}
    (hP₂ : ∀ p ∈ P₂, p.Prime) (hq : 0 < q) (hv : v ∈ V)
    (hs : survives P₁ a₁ v ∧ survives P₂ a₂ v)
    (hstart : ∀ h ∈ Icc 1 J, l ≤ v-(q:ℤ)*h ∧ v-(q:ℤ)*h < l+Y)
    {y : ℝ} (hy : 0 < y) (hT : y/2 ≤ stepWeightSum P₁ P₂ Y l J a₁ a₂ q) :
    coverProbability V P₁ P₂ Y l J a₁ a₂ q (fun e => v ∈ e) ≤
      (J:ℝ) * (1 / sieveDensity P₂ ^ J) / (y/2) := by
  rw [coverProbability_vertex_eq V P₁ P₂ Y l J a₁ a₂ hq hv hs hstart]
  have hN : (∑ h ∈ Icc 1 J, anchoredWeight P₁ P₂ a₁ a₂ q v J h) ≤
      (J:ℝ) * (1 / sieveDensity P₂ ^ J) := by
    calc
      _ ≤ ∑ _h ∈ Icc 1 J, 1 / sieveDensity P₂ ^ J := by
        refine sum_le_sum fun h _ => ?_
        rw [anchoredWeight, ite_eq_left hs]
        exact (coverStartWeight_bounds P₁ P₂ a₁ a₂ q J (v-(q:ℤ)*h) hP₂).2
      _ = _ := by simp [Nat.card_Icc]
  have hσ := (sieveDensity_pos_le_one P₂ hP₂).1
  exact (div_le_div_of_nonneg_right hN ((half_pos hy).trans_le hT).le).trans
    (div_le_div_of_nonneg_left (by positivity) (half_pos hy) hT)

theorem dvd_sub_start_of_mem_coverEdge {V : Finset ℤ} {q J : ℕ} {n v : ℤ}
    (hv : v ∈ coverEdge V q J n) : (q:ℤ) ∣ v-n := by
  obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_inter.mp hv).2
  exact ⟨(j:ℤ), by ring⟩

theorem dvd_sub_of_mem_coverEdge {V : Finset ℤ} {q J : ℕ} {n v w : ℤ}
    (hv : v ∈ coverEdge V q J n) (hw : w ∈ coverEdge V q J n) : (q:ℤ) ∣ w-v := by
  convert dvd_sub (dvd_sub_start_of_mem_coverEdge hw) (dvd_sub_start_of_mem_coverEdge hv) using 1
  ring


theorem coverProbability_pair_eq_zero (V : Finset ℤ) (P₁ P₂ : Finset ℕ) (Y : ℕ) (l : ℤ)
    (J : ℕ) (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) {q : ℕ} {v w : ℤ}
    (h : ¬ q ∣ (w-v).natAbs) :
    coverProbability V P₁ P₂ Y l J a₁ a₂ q (fun e => v ∈ e ∧ w ∈ e) = 0 := by
  have he : coverStartEvent V q J Y l (fun e => v ∈ e ∧ w ∈ e) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨_, hv, hw⟩ := mem_coverStartEvent.mp hu
    exact h (Int.natCast_dvd.mp (dvd_sub_of_mem_coverEdge hv hw))
  simp [coverProbability, he]



theorem cover_codegree_le (Q : Finset ℕ) (p : ℕ → ℝ) {y : ℕ} {v w : ℤ} {B : ℝ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ 2*y < q^2) (hv : -(y:ℤ) ≤ v ∧ v ≤ y)
    (hw : -(y:ℤ) ≤ w ∧ w ≤ y) (hvw : v ≠ w)
    (hB : 0 ≤ B) (hp : ∀ q ∈ Q, p q ≤ B)
    (hzero : ∀ q ∈ Q, ¬ q ∣ (w-v).natAbs → p q = 0) :
    (∑ q ∈ Q, p q) ≤ B := by
  let D := Q.filter (fun q => q ∣ (w-v).natAbs)
  have hlen : (w-v).natAbs ≤ 2*y := by
    have h : |w-v| ≤ (2:ℤ)*y := abs_le.mpr ⟨by linarith [hv.2, hw.1], by linarith [hv.1, hw.2]⟩
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  have hpos : 0 < (w-v).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hvw.symm)
  have hcard : D.card ≤ 1 := by
    apply card_le_one.mpr
    intro q hq r hr
    by_contra hqr
    obtain ⟨hqQ, hqD⟩ := mem_filter.mp hq
    obtain ⟨hrQ, hrD⟩ := mem_filter.mp hr
    have hmul := Nat.Prime.dvd_mul_of_dvd_ne hqr (hQ q hqQ).1 (hQ r hrQ).1 hqD hrD
    have hle := (Nat.le_of_dvd hpos hmul).trans hlen
    have hqSq := (hQ q hqQ).2
    have hrSq := (hQ r hrQ).2
    rcases le_total q r with h | h
    · exact (not_lt_of_ge hle) (hqSq.trans_le (by simpa [pow_two] using Nat.mul_le_mul_left q h))
    · exact (not_lt_of_ge hle) (hrSq.trans_le (by simpa [pow_two] using Nat.mul_le_mul_right r h))
  calc
    _ = ∑ q ∈ D, p q := by
      symm
      exact sum_subset (filter_subset _ _) fun q hq hn => hzero q hq (fun hd => hn (mem_filter.mpr ⟨hq, hd⟩))
    _ ≤ ∑ _q ∈ D, B := sum_le_sum fun q hq => hp q (mem_filter.mp hq).1
    _ ≤ B := by
      have hD : (D.card:ℝ) ≤ 1 := by exact_mod_cast hcard
      simpa only [sum_const, nsmul_eq_mul, one_mul] using mul_le_mul_of_nonneg_right hD hB


theorem cover_log_scale_mono {x y : ℝ} (hx : 0 < x) (hlogx : 0 < Real.log x)
    (hllx : 2 ≤ Real.log (Real.log x)) (hxy : x ≤ y) :
    Real.sqrt (Real.log x) / Real.log (Real.log x) ≤
      Real.sqrt (Real.log y) / Real.log (Real.log y) := by
  let s := Real.sqrt (Real.log x)
  let t := Real.sqrt (Real.log y)
  have hlogxy := Real.log_le_log hx hxy
  have hlogy := hlogx.trans_le hlogxy
  have hs : 0 < s := Real.sqrt_pos.mpr hlogx
  have ht : 0 < t := Real.sqrt_pos.mpr hlogy
  have hst : s ≤ t := Real.sqrt_le_sqrt hlogxy
  have hlogs : Real.log s = Real.log (Real.log x) / 2 := Real.log_sqrt hlogx.le
  have hlogt : Real.log t = Real.log (Real.log y) / 2 := Real.log_sqrt hlogy.le
  have hl := Real.log_le_sub_one_of_pos (div_pos ht hs)
  rw [Real.log_div ht.ne' hs.ne'] at hl
  have hdiff : s * (Real.log t - Real.log s) ≤ t-s := by
    calc
      _ ≤ s * (t/s-1) := mul_le_mul_of_nonneg_left hl hs.le
      _ = _ := by field_simp
  have hlogs' : 1 ≤ Real.log s := by linarith only [hlogs, hllx]
  have hdiff' : t-s ≤ (t-s)*Real.log s := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlogs' (sub_nonneg.mpr hst)
  have hllx' : 0 < Real.log (Real.log x) := by linarith
  have hlly := hllx'.trans_le (Real.log_le_log hlogx hlogxy)
  apply (div_le_div_iff₀ hllx' hlly).mpr
  change s * Real.log (Real.log y) ≤ t * Real.log (Real.log x)
  rw [show Real.log (Real.log x) = 2 * Real.log s by linarith only [hlogs],
    show Real.log (Real.log y) = 2 * Real.log t by linarith only [hlogt]]
  nlinarith only [hdiff, hdiff']



theorem eventually_cover_scale_geometry :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x ≤ y →
      0 < Real.log x ∧ 0 < Real.log (Real.log x) ∧
      Real.sqrt (Real.log x) / Real.log (Real.log x) ≤
        Real.sqrt (Real.log y) / Real.log (Real.log y) ∧
      2*y < (y * Real.log (Real.log x) / Real.sqrt (Real.log x))^2 := by
  filter_upwards [eventually_ge_atTop (16:ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 2] with x hx hllx
  intro y hxy
  change 2 ≤ Real.log (Real.log x) at hllx
  have hx' : 0 < x := by linarith
  have hy : 0 < y := hx'.trans_le hxy
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hb : 1 ≤ Real.log (Real.log x) := by linarith
  refine ⟨hlogx, by linarith, cover_log_scale_mono hx' hlogx hllx hxy, ?_⟩
  have hsx : 4 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) hx'.le).mpr (by norm_num; exact hx)
  have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx')
  rw [Real.log_sqrt hx'.le] at hlog
  have hlog_lt : 2 * Real.log x < x := by
    nlinarith only [hlog, mul_le_mul_of_nonneg_right hsx (Real.sqrt_nonneg x), Real.sq_sqrt hx'.le]
  rw [div_pow, lt_div_iff₀ (pow_pos (Real.sqrt_pos.mpr hlogx) 2), Real.sq_sqrt hlogx.le]
  calc
    _ = y * (2 * Real.log x) := by ring
    _ < y*y := mul_lt_mul_of_pos_left (hlog_lt.trans_le hxy) hy
    _ ≤ _ := by
      rw [← pow_two y]
      exact pow_le_pow_left₀ hy.le (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hb hy.le) 2


theorem prime_cover_window_above_sqrt {x y H ξ : ℝ} {i q : ℕ}
    (hlogx : 0 < Real.log x) (hb : 0 < Real.log (Real.log x)) (hy : 0 < y)
    (hξ : 0 < ξ) (hH : 0 < H)
    (hscale : H ≤ Real.sqrt (Real.log x) / (ξ * Real.log (Real.log x)))
    (hz : 2*y < (y * Real.log (Real.log x) / Real.sqrt (Real.log x))^2)
    (hq : q ∈ primeClass 4 i ⌊(y/H)/ξ⌋₊ ⌊y/H⌋₊) :
    q.Prime ∧ 2*y < (q:ℝ)^2 := by
  let b := Real.log (Real.log x)
  let s := Real.sqrt (Real.log x)
  have hs : 0 < s := Real.sqrt_pos.mpr hlogx
  have hscale' : (ξ*H)*b ≤ s := by
    calc
      _ = H*(ξ*b) := by ring
      _ ≤ _ := (le_div_iff₀ (mul_pos hξ hb)).mp hscale
  have hlow : y*b/s ≤ (y/H)/ξ := by
    apply (le_div_iff₀ hξ).mpr
    apply (le_div_iff₀ hH).mpr
    calc
      _ = y*((ξ*H)*b)/s := by ring
      _ ≤ y*s/s := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hscale' hy.le) hs.le
      _ = y := by field_simp
  rw [primeClass, mem_filter, mem_Ioc] at hq
  have hq' : (y/H)/ξ < (q:ℝ) := (Nat.floor_lt (by positivity)).mp hq.1.1
  exact ⟨hq.2.2, hz.trans_le (pow_le_pow_left₀ (by positivity) (hlow.trans hq'.le) 2)⟩



theorem eventually_cover_weight_reserve {K : ℝ} (hK : 0 < K) :
    ∀ᶠ y : ℕ in atTop, ∀ (P : Finset ℕ) (J : ℕ),
      (∀ p ∈ P, p.Prime ∧ p ≤ y) →
      (J:ℝ) ≤ K * Real.sqrt (Real.log (y:ℝ)) / Real.log (Real.log (y:ℝ)) →
      (J:ℝ) ≤ (y:ℝ)^(1/40:ℝ) ∧ 1 / sieveDensity P ^ J ≤ (y:ℝ)^(1/40:ℝ) := by
  have hL : Tendsto (fun y : ℕ => Real.log (y:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ), hL.eventually_ge_atTop ((160*K)^2),
    (Real.tendsto_log_atTop.comp hL).eventually_ge_atTop 1, eventually_reciprocal_sum,
    eventually_log_rpow_bound (1/2) (1/40) (1/K) (by norm_num) (by positivity)] with
    y hy hLge hb hmert hgrowth
  intro P J hP hJ
  let l := Real.log (y:ℝ)
  let b := Real.log l
  let σ := sieveDensity P
  change 1 ≤ b at hb
  have hy' : 0 < (y:ℝ) := by exact_mod_cast (show 0 < y by omega)
  have hl : 0 ≤ l := Real.log_natCast_nonneg y
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hJb : (J:ℝ)*b ≤ K*Real.sqrt l := (le_div_iff₀ hb').mp hJ
  have hσ := (sieveDensity_pos_le_one P (fun p hp => (hP p hp).1)).1
  have hσlog : -Real.log σ ≤ 4*b := by
    linarith only [log_sieveDensity_lower P (fun p hp => (hP p hp).1), hmert P hP]
  constructor
  · calc
      _ ≤ (J:ℝ)*b := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg J)
      _ ≤ _ := hJb
      _ ≤ (y:ℝ)^(1/40:ℝ) := by
        rw [Real.sqrt_eq_rpow]
        calc
          _ ≤ K*(1/K*(y:ℝ)^(1/40:ℝ)) := mul_le_mul_of_nonneg_left hgrowth hK.le
          _ = _ := by field_simp
  · have hs : 160*K ≤ Real.sqrt l := (Real.le_sqrt (by positivity) hl).mpr hLge
    have hpow : (J:ℝ)*(-Real.log σ) ≤ l/40 := by
      calc
        _ ≤ (J:ℝ)*(4*b) := mul_le_mul_of_nonneg_left hσlog (Nat.cast_nonneg J)
        _ = 4*((J:ℝ)*b) := by ring
        _ ≤ 4*(K*Real.sqrt l) := mul_le_mul_of_nonneg_left hJb (by norm_num)
        _ ≤ _ := by
          nlinarith only [mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg l), Real.sq_sqrt hl]
    rw [show 1 / sieveDensity P ^ J = Real.exp ((J:ℝ)*(-Real.log σ)) by
      rw [mul_neg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hσ, one_div],
      Real.rpow_def_of_pos hy']
    apply Real.exp_le_exp.mpr
    change (J:ℝ)*(-Real.log σ) ≤ l * (1/40)
    linarith only [hpow]


theorem eventually_cover_vertex_probability {K : ℝ} (hK : 0 < K) :
    ∀ᶠ y : ℕ in atTop, ∀ (V : Finset ℤ) (P₁ P₂ : Finset ℕ) (Y : ℕ) (l : ℤ)
      (J : ℕ) (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) (q : ℕ) (v : ℤ),
      (∀ p ∈ P₂, p.Prime ∧ p ≤ y) →
      (J:ℝ) ≤ K * Real.sqrt (Real.log (y:ℝ)) / Real.log (Real.log (y:ℝ)) →
      0 < q → v ∈ V → (survives P₁ a₁ v ∧ survives P₂ a₂ v) →
      (∀ h ∈ Icc 1 J, l ≤ v-(q:ℤ)*h ∧ v-(q:ℤ)*h < l+Y) →
      (y:ℝ)/2 ≤ stepWeightSum P₁ P₂ Y l J a₁ a₂ q →
      coverProbability V P₁ P₂ Y l J a₁ a₂ q (fun e => v ∈ e) ≤ (y:ℝ)^(-1/2-1/100:ℝ) := by
  have hgrowth : Tendsto (fun y : ℕ => (y:ℝ)^(1/20:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/20)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_cover_weight_reserve hK, eventually_ge_atTop (2:ℕ),
    hgrowth.eventually_ge_atTop 2] with y hreserve hy htwo
  intro V P₁ P₂ Y l J a₁ a₂ q v hP₂ hJ hq hv hsurv hstart hT
  obtain ⟨hJ', hσ⟩ := hreserve P₂ J hP₂ hJ
  let u : ℝ := y
  have hu : 0 < u := Nat.cast_pos.mpr (by omega)
  have hu₁ : 1 ≤ u := by dsimp [u]; exact_mod_cast (show 1 ≤ y by omega)
  have hσ₀ := (sieveDensity_pos_le_one P₂ (fun p hp => (hP₂ p hp).1)).1
  have hnum : 2 * (J:ℝ) * (1/sieveDensity P₂^J) ≤ u^(1/10:ℝ) := by
    calc
      _ = 2 * ((J:ℝ) * (1/sieveDensity P₂^J)) := by ring
      _ ≤ u^(1/20:ℝ) * (u^(1/40:ℝ) * u^(1/40:ℝ)) := by
        exact mul_le_mul htwo (mul_le_mul hJ' hσ (by positivity) (by positivity))
          (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hu, ← Real.rpow_add hu]; norm_num
  calc
    _ ≤ (J:ℝ) * (1 / sieveDensity P₂ ^ J) / (u/2) :=
      coverProbability_vertex_le V P₁ P₂ Y l J a₁ a₂ (fun p hp => (hP₂ p hp).1)
        hq hv hsurv hstart hu hT
    _ = (2 * (J:ℝ) * (1 / sieveDensity P₂ ^ J)) / u := by ring
    _ ≤ u^(1/10:ℝ) / u := div_le_div_of_nonneg_right hnum hu.le
    _ = u^(-9/10:ℝ) := by
      rw [show (-9/10:ℝ) = 1/10 - 1 by norm_num, Real.rpow_sub hu, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hu₁ (by norm_num)



theorem eventually_cover_edge_hypotheses {K ξ : ℝ} (hK : 0 < K) (hξ : 1 < ξ) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℕ, x ≤ (y:ℝ) →
      ∀ (V : Finset ℤ) (Q : Finset ℕ) (P₁ P₂ : ℕ → Finset ℕ) (Y : ℕ) (l : ℤ)
        (J : ℕ → ℕ) (a₁ : ∀ q, ResidueChoices (P₁ q)) (a₂ : ∀ q, ResidueChoices (P₂ q)) (i : ℕ),
      (∀ v ∈ V, -(y:ℤ) ≤ v ∧ v ≤ y) →
      (∀ q ∈ Q, ∃ H : ℝ, 1 ≤ H ∧
        H ≤ Real.sqrt (Real.log x) / (ξ * Real.log (Real.log x)) ∧
        (J q:ℝ) ≤ K*H ∧ q ∈ primeClass 4 i ⌊((y:ℝ)/H)/ξ⌋₊ ⌊(y:ℝ)/H⌋₊) →
      (∀ q ∈ Q, ∀ p ∈ P₂ q, p.Prime ∧ p ≤ y) →
      (∀ q ∈ Q, ∀ v ∈ V, survives (P₁ q) (a₁ q) v ∧ survives (P₂ q) (a₂ q) v) →
      (∀ q ∈ Q, CoversStarts V {q} (J q) Y l) →
      (∀ q ∈ Q, (y:ℝ)/2 ≤ stepWeightSum (P₁ q) (P₂ q) Y l (J q) (a₁ q) (a₂ q) q) →
      let prob := fun q => coverProbability V (P₁ q) (P₂ q) Y l (J q) (a₁ q) (a₂ q) q
      (∀ q ∈ Q, ∀ n : ℤ, ((coverEdge V q (J q) n).card:ℝ) ≤
        K * Real.log (y:ℝ)^(1/2:ℝ) / Real.log (Real.log (y:ℝ))) ∧
      (∀ q ∈ Q, ∀ v ∈ V, prob q (fun e => v ∈ e) ≤ (y:ℝ)^(-1/2-1/100:ℝ)) ∧
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w →
        (∑ q ∈ Q, prob q (fun e => v ∈ e ∧ w ∈ e)) ≤ (y:ℝ)^(-1/2:ℝ)) := by
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.mp (eventually_cover_vertex_probability hK)
  filter_upwards [eventually_cover_scale_geometry, eventually_ge_atTop (y₀:ℝ),
    eventually_ge_atTop (2:ℝ)] with x hgeom hx₀ hx
  intro y hxy V Q P₁ P₂ Y l J a₁ a₂ i hV hscale hP₂ hsurv hstarts hT
  obtain ⟨hlogx, hb, hmono, hz⟩ := hgeom (y:ℝ) hxy
  have hy₁ : 1 ≤ (y:ℝ) := by linarith only [hx.trans hxy]
  have hy : 0 < (y:ℝ) := zero_lt_one.trans_le hy₁
  have hylarge : y₀ ≤ y := by exact_mod_cast hx₀.trans hxy
  have hparams (q : ℕ) (hq : q ∈ Q) : (q.Prime ∧ 2*y < q^2) ∧
      (J q:ℝ) ≤ K * Real.sqrt (Real.log (y:ℝ)) / Real.log (Real.log (y:ℝ)) := by
    obtain ⟨H, hH, hcap, hJ, hclass⟩ := hscale q hq
    have hξ' : 0 < ξ := by linarith
    have hH' : 0 < H := by linarith
    obtain ⟨hprime, hqsize⟩ := prime_cover_window_above_sqrt hlogx hb hy hξ' hH' hcap hz hclass
    refine ⟨⟨hprime, by exact_mod_cast hqsize⟩, hJ.trans ?_⟩
    have hden : Real.log (Real.log x) ≤ ξ * Real.log (Real.log x) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hξ.le hb.le
    have hweak : H ≤ Real.sqrt (Real.log x) / Real.log (Real.log x) :=
      hcap.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hb hden)
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left (hweak.trans hmono) hK.le
  let prob (q : ℕ) := coverProbability V (P₁ q) (P₂ q) Y l (J q) (a₁ q) (a₂ q) q
  have hvertex (q : ℕ) (hq : q ∈ Q) (v : ℤ) (hv : v ∈ V) :
      prob q (fun e => v ∈ e) ≤ (y:ℝ)^(-1/2-1/100:ℝ) := by
    exact hy₀ y hylarge V (P₁ q) (P₂ q) Y l (J q) (a₁ q) (a₂ q) q v (hP₂ q hq)
      (hparams q hq).2 (hparams q hq).1.1.pos hv (hsurv q hq v hv)
      (hstarts q hq v hv q (mem_singleton_self q)) (hT q hq)
  refine ⟨?_, hvertex, ?_⟩
  · intro q hq n
    rw [← Real.sqrt_eq_rpow]
    exact (Nat.cast_le.mpr (coverEdge_card_le V q (J q) n)).trans (hparams q hq).2
  · intro v hv w hw hvw
    refine cover_codegree_le Q (fun q => prob q (fun e => v ∈ e ∧ w ∈ e))
      (fun q hq => (hparams q hq).1) (hV v hv) (hV w hw) hvw (by positivity) ?_ ?_
    · intro q hq
      calc
        _ ≤ prob q (fun e => v ∈ e) := coverProbability_mono V (P₁ q) (P₂ q) Y l (J q)
          (a₁ q) (a₂ q) q (fun p hp => (hP₂ q hq p hp).1) (fun _ h => h.1)
        _ ≤ _ := (hvertex q hq v hv).trans (Real.rpow_le_rpow_of_exponent_le hy₁ (by norm_num))
    · intro q _ hq
      exact coverProbability_pair_eq_zero V (P₁ q) (P₂ q) Y l (J q) (a₁ q) (a₂ q) hq



theorem eventually_paper_cover_edge_hypotheses {δ K ξ : ℝ}
    (hδ : 0 < δ) (hK : 0 < K) (hξ : 1 < ξ) :
    ∀ᶠ x : ℝ in atTop,
      let y := ⌈x * (Real.log x)^δ⌉₊
      ∀ (V : Finset ℤ) (Q : Finset ℕ) (P₁ P₂ : ℕ → Finset ℕ) (Y : ℕ) (l : ℤ)
        (J : ℕ → ℕ) (a₁ : ∀ q, ResidueChoices (P₁ q)) (a₂ : ∀ q, ResidueChoices (P₂ q)) (i : ℕ),
      (∀ v ∈ V, -(y:ℤ) ≤ v ∧ v ≤ y) →
      (∀ q ∈ Q, ∃ j ∈ coverScaleIndices δ ξ x,
        (J q:ℝ) ≤ K * ξ^j ∧ q ∈ coverWindowPrimes ξ (coverScaleY δ x) (ξ^j) i) →
      (∀ q ∈ Q, ∀ p ∈ P₂ q, p.Prime ∧ p ≤ y) →
      (∀ q ∈ Q, ∀ v ∈ V, survives (P₁ q) (a₁ q) v ∧ survives (P₂ q) (a₂ q) v) →
      (∀ q ∈ Q, CoversStarts V {q} (J q) Y l) →
      (∀ q ∈ Q, (y:ℝ)/2 ≤ stepWeightSum (P₁ q) (P₂ q) Y l (J q) (a₁ q) (a₂ q) q) →
      let prob := fun q => coverProbability V (P₁ q) (P₂ q) Y l (J q) (a₁ q) (a₂ q) q
      Q.card ≤ y ∧
      (∀ q ∈ Q, ∀ n : ℤ, ((coverEdge V q (J q) n).card:ℝ) ≤
        K * Real.log (y:ℝ)^(1/2:ℝ) / Real.log (Real.log (y:ℝ))) ∧
      (∀ q ∈ Q, ∀ v ∈ V, prob q (fun e => v ∈ e) ≤ (y:ℝ)^(-1/2-1/100:ℝ)) ∧
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w →
        (∑ q ∈ Q, prob q (fun e => v ∈ e ∧ w ∈ e)) ≤ (y:ℝ)^(-1/2:ℝ)) := by
  filter_upwards [eventually_cover_edge_hypotheses hK hξ, eventually_coverScaleY_between hδ,
    eventually_cover_scale_geometry, eventually_mem_coverScaleIndices hδ hξ,
    eventually_ge_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1] with
    x hedge hys hgeom hindices hx hl
  dsimp only
  intro V Q P₁ P₂ Y l J a₁ a₂ i hV hwindow hP₂ hsurv hstarts hT
  let y := ⌈x * (Real.log x)^δ⌉₊
  have hxy : x ≤ (y:ℝ) := (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hl hδ.le)).trans hys.1
  have hy : 0 < coverScaleY δ x := (by linarith : 0 < x).trans_le hxy
  have hξ' : 0 < ξ := by linarith
  have hH (j : ℕ) : 1 ≤ ξ^j := one_le_pow₀ hξ.le
  have hQsub : Q ⊆ Icc 1 y := by
    intro q hq
    obtain ⟨j, _, _, hwin⟩ := hwindow q hq
    have hwin' := (mem_coverWindowPrimes hξ' hy.le (pow_pos hξ' j)).mp hwin
    apply mem_Icc.mpr
    refine ⟨hwin'.2.2.2.pos, ?_⟩
    exact_mod_cast (show (q:ℝ) ≤ (y:ℝ) from hwin'.2.1.trans (div_le_self hy.le (hH j)))
  have hcard : Q.card ≤ y := (card_le_card hQsub).trans_eq (by simp [Nat.card_Icc])
  obtain ⟨hlogx, hb, _, _⟩ := hgeom (y:ℝ) hxy
  have hcut : coverScaleY δ x / (ξ * coverScaleZ δ x) =
      Real.sqrt (Real.log x) / (ξ * Real.log (Real.log x)) := by
    rw [coverScaleZ]
    field_simp [hy.ne', hξ'.ne', (Real.sqrt_pos.mpr hlogx).ne', hb.ne']
  refine ⟨hcard, hedge y hxy V Q P₁ P₂ Y l J a₁ a₂ i hV ?_ hP₂ hsurv hstarts hT⟩
  intro q hq
  obtain ⟨j, hj, hJ, hwin⟩ := hwindow q hq
  exact ⟨ξ^j, hH j, (hindices j).mp hj |>.2.trans_eq hcut, hJ, hwin⟩

end Goldbach.IsolatedLoggap

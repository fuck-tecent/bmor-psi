import Mathlib
namespace GBNZ
noncomputable section
open Finset Filter
open scoped Classical Topology

open MeasureTheory
open scoped Interval
-- Arc geometry adapted from skayla, B22BalancedShortFactorResidual, c16c29f20
def shortUpper (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊

def height (n : ℕ) : ℕ := 256 * shortUpper n * (Nat.log 2 (n + 2)) ^ 2

def wide (n : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ shortUpper n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (height n : ℝ) / ((q : ℝ) * (n : ℝ))}

def arcDomain (n : ℕ) := Set.Ioc (0 : ℝ) 1 ∩ wide n

def phase (h : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * ((h : ℝ) * t) : ℝ) : ℂ) * Complex.I)

def kernel (s : Set ℝ) (h : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..1, s.indicator (phase h) t

theorem measurableSet_wide (n : ℕ) : MeasurableSet (wide n) := by
  let region (q a : ℕ) : Set ℝ :=
    if 1 ≤ q ∧ q ≤ shortUpper n ∧ a ≤ q ∧ Nat.Coprime a q then
      {t | |t - (a : ℝ) / (q : ℝ)| ≤ (height n : ℝ) / ((q : ℝ) * (n : ℝ))}
    else ∅
  have hr : ∀ q a, MeasurableSet (region q a) := by
    intro q a
    unfold region
    split
    · exact measurableSet_le (by fun_prop) measurable_const
    · exact MeasurableSet.empty
  have heq : wide n = ⋃ q : ℕ, ⋃ a : ℕ, region q a := by
    ext t
    simp only [wide, Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨q, a, h1, h2, ha, hc, ht⟩
      have h : 1 ≤ q ∧ q ≤ shortUpper n ∧ a ≤ q ∧ Nat.Coprime a q := ⟨h1, h2, ha, hc⟩
      exact ⟨q, a, by simpa only [region, ite_eq_left h, Set.mem_ofPred_eq] using ht⟩
    · rintro ⟨q, a, ht⟩
      by_cases h : 1 ≤ q ∧ q ≤ shortUpper n ∧ a ≤ q ∧ Nat.Coprime a q
      · exact ⟨q, a, h.1, h.2.1, h.2.2.1, h.2.2.2,
          by simpa only [region, ite_eq_left h, Set.mem_ofPred_eq] using ht⟩
      · simp only [region, ite_eq_right h, Set.notMem_empty] at ht
  rw [heq]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion (hr q)

theorem integral_phase (h : ℤ) :
    (∫ t in (0 : ℝ)..1, phase h t) = if h = 0 then 1 else 0 := by
  by_cases hh : h = 0
  · subst h
    simp [phase]
  · let c : ℂ := (h : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
    have hc : c ≠ 0 := by
      unfold c
      exact mul_ne_zero (by exact_mod_cast hh)
        (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
          Complex.I_ne_zero)
    have hp (t : ℝ) : phase h t = Complex.exp (c * (t : ℂ)) := by
      unfold phase c
      congr 1
      push_cast
      ring
    simp_rw [hp]
    rw [integral_exp_mul_complex hc, ite_eq_right hh]
    simp [c, Complex.exp_int_mul_two_pi_mul_I]

theorem kernel_complement (h : ℤ) (s : Set ℝ) (hs : MeasurableSet s) :
    kernel sᶜ h = (if h = 0 then 1 else 0) - kernel s h := by
  have hContinuous : Continuous (phase h) := by
    unfold phase
    fun_prop
  have hi : IntervalIntegrable (phase h) volume 0 1 := hContinuous.intervalIntegrable _ _
  have hsum :
      (fun t => sᶜ.indicator (phase h) t + s.indicator (phase h) t) = phase h := by
    funext t
    by_cases ht : t ∈ s
    · simp [Set.indicator_of_mem ht, Set.indicator_of_notMem
        (show t ∉ sᶜ by simpa only [Set.mem_compl_iff, not_not] using ht)]
    · simp [Set.indicator_of_notMem ht, Set.indicator_of_mem (show t ∈ sᶜ from ht)]
  have his : IntervalIntegrable (s.indicator (phase h)) volume 0 1 :=
    ⟨hi.1.indicator hs, hi.2.indicator hs⟩
  have hic : IntervalIntegrable (sᶜ.indicator (phase h)) volume 0 1 :=
    ⟨hi.1.indicator hs.compl, hi.2.indicator hs.compl⟩
  have heq := intervalIntegral.integral_add hic his
  rw [hsum, integral_phase] at heq
  exact eq_sub_of_add_eq heq.symm

abbrev ArcIndex := ℕ × ℕ

def arcIndices (n : ℕ) : Finset ArcIndex :=
  ((Icc 1 (shortUpper n)).product (range (shortUpper n + 1))).filter
    (fun i => i.2 ≤ i.1 ∧ i.2.Coprime i.1)

def arcCenter (i : ArcIndex) : ℝ := (i.2 : ℝ) / (i.1 : ℝ)

def arcRadius (n : ℕ) (i : ArcIndex) : ℝ := (height n : ℝ) / ((i.1 : ℝ) * (n : ℝ))

def rationalArc (n : ℕ) (i : ArcIndex) : Set ℝ :=
  Set.Icc (arcCenter i - arcRadius n i) (arcCenter i + arcRadius n i)

theorem mem_arcIndices {n : ℕ} {i : ArcIndex} :
    i ∈ arcIndices n ↔ 1 ≤ i.1 ∧ i.1 ≤ shortUpper n ∧ i.2 ≤ i.1 ∧ i.2.Coprime i.1 := by
  simp only [arcIndices, mem_filter, product_eq_sprod, mem_product, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨⟨hi, hq⟩, _⟩, ha, hc⟩
    exact ⟨hi, hq, ha, hc⟩
  · rintro ⟨hi, hq, ha, hc⟩
    exact ⟨⟨⟨hi, hq⟩, Nat.lt_succ_of_le (ha.trans hq)⟩, ha, hc⟩

theorem mem_rationalArc {n : ℕ} {i : ArcIndex} {t : ℝ} :
    t ∈ rationalArc n i ↔ |t - arcCenter i| ≤ arcRadius n i := by
  rw [abs_le]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩

theorem mem_wide_iff_rationalArc {n : ℕ} {t : ℝ} :
    t ∈ wide n ↔ ∃ i ∈ arcIndices n, t ∈ rationalArc n i := by
  constructor
  · rintro ⟨q, a, hq₁, hq₂, ha, hcop, ht⟩
    exact ⟨(q, a), mem_arcIndices.mpr ⟨hq₁, hq₂, ha, hcop⟩, mem_rationalArc.mpr ht⟩
  · rintro ⟨i, hi, ht⟩
    obtain ⟨hq₁, hq₂, ha, hcop⟩ := mem_arcIndices.mp hi
    exact ⟨i.1, i.2, hq₁, hq₂, ha, hcop, mem_rationalArc.mp ht⟩

private theorem crossProduct_ne {i j : ArcIndex} (hi : 1 ≤ i.1)
    (hci : i.2.Coprime i.1) (hcj : j.2.Coprime j.1) (hne : i ≠ j) :
    i.2 * j.1 ≠ j.2 * i.1 := by
  intro he
  have hdi : i.1 ∣ j.1 := hci.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left _ _)
  have hdj : j.1 ∣ i.1 := hcj.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left _ _)
  have hd : i.1 = j.1 := Nat.dvd_antisymm hdi hdj
  apply hne
  apply Prod.ext hd
  rw [← hd] at he
  exact Nat.eq_of_mul_eq_mul_right (by omega) he

theorem rationalArc_disjoint {n : ℕ} {i j : ArcIndex} (hsep : 2 * shortUpper n * height n < n)
    (hi : i ∈ arcIndices n) (hj : j ∈ arcIndices n) (hne : i ≠ j) :
    Disjoint (rationalArc n i) (rationalArc n j) := by
  obtain ⟨hi₁, hi₂, _, hci⟩ := mem_arcIndices.mp hi
  obtain ⟨hj₁, hj₂, _, hcj⟩ := mem_arcIndices.mp hj
  have hi₀ : (0 : ℝ) < (i.1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj₀ : (0 : ℝ) < (j.1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn₀ : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne' := crossProduct_ne hi₁ hci hcj hne
  have hGap : (1 : ℝ) ≤ |(i.2 : ℝ) * j.1 - (j.2 : ℝ) * i.1| := by
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hh : (i.2 : ℝ) * j.1 + 1 ≤ (j.2 : ℝ) * i.1 := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_nonpos (by linarith only [hh])]
      linarith only [hh]
    · have hh : (j.2 : ℝ) * i.1 + 1 ≤ (i.2 : ℝ) * j.1 := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_of_nonneg (by linarith only [hh])]
      linarith only [hh]
  have hcross : (arcCenter i - arcCenter j) * ((i.1 : ℝ) * j.1) =
      (i.2 : ℝ) * j.1 - (j.2 : ℝ) * i.1 := by
    unfold arcCenter
    field_simp
  have hradii : (arcRadius n i + arcRadius n j) * ((i.1 : ℝ) * j.1) =
      (height n : ℝ) * ((i.1 : ℝ) + j.1) / (n : ℝ) := by
    unfold arcRadius
    field_simp
    ring
  have hsmall : (height n : ℝ) * ((i.1 : ℝ) + j.1) / (n : ℝ) < 1 := by
    apply (div_lt_one hn₀).mpr
    have hi' : (i.1 : ℝ) ≤ (shortUpper n : ℝ) := by exact_mod_cast hi₂
    have hj' : (j.1 : ℝ) ≤ (shortUpper n : ℝ) := by exact_mod_cast hj₂
    have hq : (i.1 : ℝ) + j.1 ≤ 2 * (shortUpper n : ℝ) := by linarith only [hi', hj']
    have hH : (2 : ℝ) * (shortUpper n : ℝ) * (height n : ℝ) < (n : ℝ) := by exact_mod_cast hsep
    exact (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)).trans_lt
      (by simpa only [mul_comm (height n : ℝ) (2 * (shortUpper n : ℝ))] using hH)
  rw [← hcross, abs_mul, abs_of_pos (mul_pos hi₀ hj₀)] at hGap
  refine Set.disjoint_left.mpr fun x hxi hxj => ?_
  have hd : |arcCenter i - arcCenter j| ≤ arcRadius n i + arcRadius n j := calc
    _ = |(arcCenter i - x) + (x - arcCenter j)| := by ring_nf
    _ ≤ |arcCenter i - x| + |x - arcCenter j| := abs_add_le _ _
    _ ≤ _ := add_le_add (by simpa only [abs_sub_comm] using mem_rationalArc.mp hxi)
      (mem_rationalArc.mp hxj)
  have hle := hGap.trans (mul_le_mul_of_nonneg_right hd (mul_pos hi₀ hj₀).le)
  rw [hradii] at hle
  exact (not_lt_of_ge hle) hsmall

theorem wide_arcs_eventually_disjoint :
    ∀ᶠ n : ℕ in atTop, 2 * shortUpper n * height n < n := by
  let K : ℝ := 24 / Real.log 2
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 < K := by dsimp [K]; positivity
  have hlimit : Tendsto (fun n : ℕ => (512 * K ^ 2) * (n : ℝ) ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := 512 * K ^ 2)).mul h
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlimit.eventually_lt_const one_pos] with n hn hlim
  let x : ℝ := n
  have hx : (2 : ℝ) ≤ x := by
    change (2 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hx₀ : 0 < x := zero_lt_two.trans_le hx
  have hpower : (2 : ℝ) ^ Nat.log 2 (n + 2) ≤ x + 2 := by
    change (2 : ℝ) ^ Nat.log 2 (n + 2) ≤ (n : ℝ) + 2
    exact_mod_cast Nat.pow_log_le_self 2 (show n + 2 ≠ 0 by omega)
  have hlinear := (Real.log_le_log_iff (by positivity) (show 0 < x + 2 by linarith)).mpr hpower
  rw [Real.log_pow] at hlinear
  have hrpow : (x + 2) ^ (1 / 12 : ℝ) ≤ 2 * x ^ (1 / 12 : ℝ) := calc
    _ ≤ (2 * x) ^ (1 / 12 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith only [hx]) (by norm_num)
    _ = (2 : ℝ) ^ (1 / 12 : ℝ) * x ^ (1 / 12 : ℝ) :=
      Real.mul_rpow (by norm_num) hx₀.le
    _ ≤ _ := by
      gcongr
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (1 / 12 : ℝ) ≤ 1)
  have hL : (Nat.log 2 (n + 2) : ℝ) ≤ K * x ^ (1 / 12 : ℝ) := by
    have hlog := Real.log_le_rpow_div (show 0 ≤ x + 2 by positivity)
      (by norm_num : (0 : ℝ) < 1 / 12)
    have hh : (Nat.log 2 (n + 2) : ℝ) * Real.log 2 ≤ 24 * x ^ (1 / 12 : ℝ) := by
      linarith only [hlinear, hlog, hrpow]
    calc
      _ ≤ (24 * x ^ (1 / 12 : ℝ)) / Real.log 2 := (le_div_iff₀ hlog₂).2 hh
      _ = _ := by dsimp [K]; ring
  have hQ : (shortUpper n : ℝ) ≤ x ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hfactor : x ^ (5 / 6 : ℝ) = x ^ (-(1 / 6 : ℝ)) * x := by
    rw [show (5 / 6 : ℝ) = -(1 / 6) + 1 by norm_num, Real.rpow_add hx₀, Real.rpow_one]
  have hsep : (2 : ℝ) * (shortUpper n : ℝ) * (height n : ℝ) < x := calc
    _ = 512 * (shortUpper n : ℝ) ^ 2 * (Nat.log 2 (n + 2) : ℝ) ^ 2 := by
      unfold height
      push_cast
      ring
    _ ≤ 512 * (x ^ (1 / 3 : ℝ)) ^ 2 * (K * x ^ (1 / 12 : ℝ)) ^ 2 := by
      gcongr
    _ = (512 * K ^ 2) * ((x ^ (1 / 3 : ℝ)) ^ 2 * (x ^ (1 / 12 : ℝ)) ^ 2) := by ring
    _ = (512 * K ^ 2) * x ^ (5 / 6 : ℝ) := by
      rw [← Real.rpow_mul_natCast hx₀.le, ← Real.rpow_mul_natCast hx₀.le, ← Real.rpow_add hx₀]
      norm_num
    _ < x := by
      rw [hfactor, ← mul_assoc]
      simpa only [one_mul] using mul_lt_mul_of_pos_right hlim hx₀
  change (2 : ℝ) * (shortUpper n : ℝ) * (height n : ℝ) < (n : ℝ) at hsep
  exact_mod_cast hsep

section
open Set
theorem integral_centered_arc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r c : ℝ} (hr : 0 ≤ r) (hlo : 0 ≤ c-r) (hhi : c+r ≤ 1) (f : ℝ → E) :
    (∫ t in Set.Ioc (0 : ℝ) 1 ∩ Icc (c-r) (c+r), f t) =
      ∫ β in Set.Icc (-r) r, f (c+β) := by
  have hSet : Ioc (0 : ℝ) 1 ∩ Ioc (c-r) (c+r) = Ioc (c-r) (c+r) := by
    exact inter_eq_right.mpr (Ioc_subset_Ioc hlo hhi)
  calc
    _ = ∫ t in Set.Ioc (0 : ℝ) 1 ∩ Ioc (c-r) (c+r), f t := by
      apply setIntegral_congr_set
      filter_upwards [Ioc_ae_eq_Icc (μ := volume) (a := c-r) (b := c+r)] with x hx
      exact and_congr_right fun _ => hx.symm
    _ = ∫ t in c-r..c+r, f t := by rw [hSet,intervalIntegral.integral_of_le (by linarith only [hr])]
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith only [hr]),
        intervalIntegral.integral_comp_add_left]
      simp only [sub_eq_add_neg]

theorem integral_wrapped_arc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) {f : ℝ → E} (hf : Continuous f)
    (hp : Function.Periodic f 1) :
    (∫ t in Set.Ioc (0 : ℝ) 1 ∩ Icc (-r) r, f t) +
      (∫ t in Set.Ioc (0 : ℝ) 1 ∩ Icc (1-r) (1+r), f t) =
      ∫ β in Set.Icc (-r) r, f β := by
  have hleft : Ioc (0 : ℝ) 1 ∩ Icc (-r) r = Ioc 0 r := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_Ioc,Set.mem_Icc]
    constructor
    · exact fun h => ⟨h.1.1,h.2.2⟩
    · intro h
      exact ⟨⟨h.1,h.2.trans hr₁⟩,⟨by linarith only [h.1,hr],h.2⟩⟩
  have hright : Ioc (0 : ℝ) 1 ∩ Ioc (1-r) (1+r) = Ioc (1-r) 1 := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_Ioc]
    constructor
    · exact fun h => ⟨h.2.1,h.1.2⟩
    · intro h
      exact ⟨⟨by linarith only [h.1,hr₁],h.2⟩,⟨h.1,by linarith only [h.2,hr]⟩⟩
  have hrightAE : (Ioc (0 : ℝ) 1 ∩ Icc (1-r) (1+r)) =ᵐ[volume] Ioc (1-r) 1 := by
    rw [← hright]
    filter_upwards [Ioc_ae_eq_Icc (μ := volume) (a := 1-r) (b := 1+r)] with x hx
    exact and_congr_right fun _ => hx.symm
  rw [hleft,setIntegral_congr_set hrightAE, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith only [hr] : -r ≤ r),
    ← intervalIntegral.integral_of_le hr,
    ← intervalIntegral.integral_of_le (by linarith only [hr] : 1-r ≤ 1)]
  have hTranslate : (∫ t in 1-r..1, f t) = ∫ t in -r..0, f t := by
    have h := intervalIntegral.integral_comp_add_right (a := -r) (b := 0) f 1
    simp only [show (fun x : ℝ => f (x+1)) = f from funext hp,zero_add] at h
    simpa only [neg_add_eq_sub] using h.symm
  rw [hTranslate,add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

theorem arcRadius_inside {n q c : ℕ} (hn : 0 < n) (hq : 1 < q)
    (hH : height n ≤ n) (hc : c ≤ q) (hco : c.Coprime q) :
    0 ≤ (c : ℝ)/q-arcRadius n (q,c) ∧ (c : ℝ)/q+arcRadius n (q,c) ≤ 1 := by
  have hc₁ : 0 < c := by
    by_contra! h
    have h' : c=0 := by omega
    simp [h'] at hco
    omega
  have hc₂ : c < q := by
    by_contra! h
    have h' : c=q := by omega
    simp [h'] at hco
    omega
  have hq' : 0 < (q : ℝ) := by positivity
  have hn' : 0 < (n : ℝ) := by positivity
  have hr : arcRadius n (q,c) ≤ 1/(q : ℝ) := by
    unfold arcRadius
    change (height n : ℝ)/((q : ℝ)*n) ≤ _
    rw [div_mul_eq_div_div_swap]
    apply div_le_div_of_nonneg_right _ hq'.le
    exact (div_le_one hn').mpr (by exact_mod_cast hH)
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc₁
  have hc'' : (c : ℝ)+1 ≤ q := by exact_mod_cast hc₂
  constructor
  · exact sub_nonneg.mpr (hr.trans (div_le_div_of_nonneg_right hc' hq'.le))
  · calc
      _ ≤ (c : ℝ)/q+1/q := add_le_add_right hr _
      _ = ((c : ℝ)+1)/q := by rw [add_div]
      _ ≤ 1 := (div_le_one hq').mpr hc''

end
def chartRadius (n q : ℕ) : ℝ := (height n : ℝ)/((q : ℝ)*(n : ℝ))
def chartNumerators (q : ℕ) : Finset ℕ := (range q).filter (fun c => c.Coprime q)

theorem phase_periodic (h : ℤ) : Function.Periodic (phase h) 1 := by
  intro t
  unfold phase
  have hE : (((2 * Real.pi * ((h : ℝ) * (t+1)) : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi * ((h : ℝ) * t) : ℝ) : ℂ) * Complex.I) +
        (h : ℂ)*(2*(Real.pi : ℂ)*Complex.I) := by push_cast; ring
  rw [hE,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

private theorem wide_indicator_old_charts {E : Type*} [AddCommMonoid E]
    {n : ℕ} (hsep : 2*shortUpper n*height n<n) (f : ℝ → E) (t : ℝ) :
    (wide n).indicator f t = ∑ i ∈ arcIndices n, (rationalArc n i).indicator f t := by
  by_cases ht : t ∈ wide n
  · obtain ⟨i,hi,hti⟩ := mem_wide_iff_rationalArc.mp ht
    rw [Set.indicator_of_mem ht,sum_eq_single_of_mem i hi,Set.indicator_of_mem hti]
    intro j hj hji
    apply Set.indicator_of_notMem
    intro htj
    exact (Set.disjoint_left.mp (rationalArc_disjoint hsep hj hi hji)) htj hti
  · rw [Set.indicator_of_notMem ht]
    symm
    refine sum_eq_zero fun i hi => Set.indicator_of_notMem ?_ _
    exact fun hti => ht (mem_wide_iff_rationalArc.mpr ⟨i,hi,hti⟩)

private theorem arc_old_fibre (n q : ℕ) (hq : q ∈ Ioc 0 (shortUpper n)) :
    (arcIndices n).filter (fun i => i.1=q) =
      ((Icc 0 q).filter (fun c => c.Coprime q)).map
        ⟨fun c => (q,c),fun _ _ h => congrArg Prod.snd h⟩ := by
  ext i
  obtain ⟨x,c⟩ := i
  simp only [mem_filter,mem_arcIndices,Finset.mem_map,mem_Icc,zero_le,true_and]
  constructor
  · rintro ⟨⟨h₀,h₁,hc,hcop⟩,rfl⟩
    exact ⟨c,⟨hc,hcop⟩,rfl⟩
  · rintro ⟨d,⟨hd,hd'⟩,he⟩
    change (q,d)=(x,c) at he
    rcases Prod.mk.inj he with ⟨rfl,rfl⟩
    exact ⟨⟨(mem_Ioc.mp hq).1,(mem_Ioc.mp hq).2,hd,hd'⟩,rfl⟩

private theorem old_to_new_charts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n q : ℕ) (hn : 0 < n) (hH : height n ≤ n) (hq : 0 < q)
    {f : ℝ → E} (hf : Continuous f) (hp : Function.Periodic f 1) :
    (∑ c ∈ (Icc 0 q).filter (fun c => c.Coprime q),
      ∫ t in Set.Ioc (0 : ℝ) 1 ∩ rationalArc n (q,c), f t) =
      ∑ c ∈ chartNumerators q,
        ∫ β in Set.Icc (-(chartRadius n q)) (chartRadius n q), f ((c : ℝ)/q+β) := by
  have hr : 0 ≤ chartRadius n q := by unfold chartRadius; positivity
  by_cases hOne : q=1
  · subst q
    have hR : chartRadius n 1 ≤ 1 := by
      unfold chartRadius
      rw [Nat.cast_one,one_mul]
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast hH)
    have h1 : (Icc 0 1).filter (fun c : ℕ => c.Coprime 1) = {0,1} := by decide
    have h0 : chartNumerators 1 = {0} := by decide
    rw [h1,h0,sum_insert (by decide),sum_singleton,sum_singleton]
    have hArc0 : rationalArc n (1,0) = Set.Icc (-(chartRadius n 1)) (chartRadius n 1) := by
      simp [rationalArc,arcCenter,arcRadius,chartRadius]
    have hArc1 : rationalArc n (1,1) = Set.Icc (1-chartRadius n 1) (1+chartRadius n 1) := by
      simp [rationalArc,arcCenter,arcRadius,chartRadius]
    rw [hArc0,hArc1]
    simpa only [Nat.cast_zero,zero_div,zero_add] using integral_wrapped_arc hr hR hf hp
  · have hq' : 1<q := lt_of_le_of_ne hq (Ne.symm hOne)
    have hkeys : (Icc 0 q).filter (fun c => c.Coprime q) = chartNumerators q := by
      ext c
      simp only [chartNumerators,mem_filter,mem_Icc,zero_le,true_and,mem_range]
      constructor
      · intro h
        have hc : c ≠ q := by
          intro hh
          subst c
          simp at h
          omega
        exact ⟨lt_of_le_of_ne h.1 hc,h.2⟩
      · exact fun h => ⟨h.1.le,h.2⟩
    rw [hkeys]
    refine sum_congr rfl fun c hc => ?_
    obtain ⟨hc',hco⟩ := mem_filter.mp hc
    have hBounds := arcRadius_inside hn hq' hH (mem_range.mp hc').le hco
    exact integral_centered_arc hr hBounds.1 hBounds.2 f

/-- The entire original wide arc is the sum of centered charts over the
actual reduced fractions, including the joined modulus-one chart. -/
theorem integral_original_arc_charts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hn : 0 < n) (hH : height n ≤ n)
    (hsep : 2*shortUpper n*height n<n)
    {f : ℝ → E} (hf : Continuous f) (hp : Function.Periodic f 1) :
    (∫ t in arcDomain n, f t) =
      ∑ q ∈ Ioc 0 (shortUpper n), ∑ c ∈ chartNumerators q,
        ∫ β in Set.Icc (-(chartRadius n q)) (chartRadius n q), f ((c : ℝ)/q+β) := by
  have hw : ∫ t in arcDomain n, f t = ∫ t in Set.Ioc (0 : ℝ) 1, (wide n).indicator f t := by
    rw [setIntegral_indicator (measurableSet_wide n),arcDomain,Set.inter_comm]
  have hi (i : ArcIndex) (_ : i ∈ arcIndices n) :
      IntegrableOn ((rationalArc n i).indicator f) (Set.Ioc (0 : ℝ) 1) :=
    ((hf.intervalIntegrable 0 1).1).indicator measurableSet_Icc
  rw [hw]
  simp_rw [wide_indicator_old_charts hsep f]
  rw [integral_finsetSum _ hi]
  have hRewrite (i : ArcIndex) :
      (∫ t in Set.Ioc (0 : ℝ) 1, (rationalArc n i).indicator f t) =
        ∫ t in Set.Ioc (0 : ℝ) 1 ∩ rationalArc n i, f t := by
    rw [setIntegral_indicator (show MeasurableSet (rationalArc n i) from measurableSet_Icc),Set.inter_comm]
  simp_rw [hRewrite]
  have hq (i : ArcIndex) (hi : i ∈ arcIndices n) : i.1 ∈ Ioc 0 (shortUpper n) :=
    mem_Ioc.mpr ⟨(mem_arcIndices.mp hi).1,(mem_arcIndices.mp hi).2.1⟩
  rw [← sum_fiberwise_of_maps_to hq (fun i => ∫ t in Set.Ioc (0 : ℝ) 1 ∩ rationalArc n i, f t)]
  refine sum_congr rfl fun q hq' => ?_
  rw [arc_old_fibre n q hq',sum_map]
  exact old_to_new_charts n q hn hH (mem_Ioc.mp hq').1 hf hp

end
end GBNZ

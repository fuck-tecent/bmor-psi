import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationSqrtBothSignsPairCount.CompleteSum

/-!
A loss-free bound for the `2^(d+1)+2`-th moment of the dyadic Weyl sum of `d`-th powers,
`d ≥ 3`, by the circle method: the major-arc envelope comes from the verified row approximation
and complete-sum saving of `KcDeviationNearPointGrh`, the minor arcs from its Weyl bound together
with the (lossy) Hua-type moment bound of `KcDeviationWindowPowerManyPairs`.
The rational-box bookkeeping is adapted from `KcDeviationNearPointGrh.PrimeMomentClosure`.
-/

open Finset MeasureTheory
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (phase)
open scoped BigOperators

noncomputable section

namespace KcSqrtPair

namespace PM

open KcNearMinor KcNearDenominator

def numerators (q : ℕ) : Finset ℕ := (Icc 0 q).filter (Nat.Coprime · q)

noncomputable def boxWidth (d : ℕ) (Y : ℝ) : ℝ := 2 * Y^(kappa d/2-d)

noncomputable def lower (d : ℕ) (Y : ℝ) (q a : ℕ) : ℝ :=
  (a:ℝ)/q - boxWidth d Y / q

noncomputable def upper (d : ℕ) (Y : ℝ) (q a : ℕ) : ℝ :=
  (a:ℝ)/q + boxWidth d Y / q

noncomputable def majorSet (d : ℕ) (Y : ℝ) : Set ℝ :=
  Set.Icc 0 1 ∩
    ⋃ q ∈ (↑(Icc 1 ⌊Y^(kappa d)⌋₊) : Set ℕ),
      ⋃ a ∈ (↑(numerators q) : Set ℕ), Set.Icc (lower d Y q a) (upper d Y q a)

theorem measurable_major (d : ℕ) (Y : ℝ) : MeasurableSet (majorSet d Y) :=
  measurableSet_Icc.inter
    (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Icc)

theorem width_lt_one (d : ℕ) (hd : 2 ≤ d) {Y : ℝ} (hY : 4 ≤ Y) :
    boxWidth d Y < 1 := by
  have hy0 : 0 < Y := by linarith
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hk1 : kappa d ≤ 1 := by
    unfold kappa
    apply (div_le_iff₀ (by positivity : (0:ℝ)<100*(d:ℝ))).mpr
    linarith
  unfold boxWidth
  have he : Y^(kappa d/2-(d:ℝ)) ≤ Y^(-1:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [Real.rpow_neg_one] at he
  have hinv : Y⁻¹ ≤ (4:ℝ)⁻¹ := inv_anti₀ (by norm_num) hY
  linarith

theorem eq_fraction (t : ℚ) (α : ℝ) :
    (t.den:ℝ)*(α-(t:ℝ)) = (t.den:ℝ)*α-t.num := by
  have hp : 0 < (t.den:ℝ) := Nat.cast_pos.mpr t.pos
  rw [Rat.cast_def]
  field_simp <;> ring

theorem num_bounds_of_box {Y α : ℝ} {d : ℕ} (hw : boxWidth d Y < 1)
    (hα : α ∈ Set.Icc (0:ℝ) 1) (t : ℚ) (ha : |(t.den:ℝ)*α-t.num| ≤ boxWidth d Y) :
    0 ≤ t.num ∧ t.num ≤ (t.den:ℤ) := by
  have hb₁ : 0 ≤ (t.den:ℝ)*α := by have := hα.1; positivity
  have hb₂ : (t.den:ℝ)*α ≤ t.den := mul_le_of_le_one_right (by positivity) hα.2
  obtain ⟨hlo,hhi⟩ := abs_le.mp ha
  have hnum₁ : (-1:ℝ) < (t.num:ℝ) := by linarith
  have hnum₂ : (t.num:ℝ) < (t.den:ℝ)+1 := by linarith
  constructor
  · have h : (-1:ℤ) < t.num := by exact_mod_cast hnum₁
    omega
  · have h : t.num < (t.den:ℤ)+1 := by exact_mod_cast hnum₂
    omega

theorem box_to_interval {d q a : ℕ} {Y α : ℝ} (hq : 0 < q) :
    α ∈ Set.Icc (lower d Y q a) (upper d Y q a) ↔
      |(q:ℝ)*α-(a:ℝ)| ≤ boxWidth d Y := by
  have hqr : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  rw [abs_le]
  change (a:ℝ)/q-boxWidth d Y/q ≤ α ∧ α ≤ (a:ℝ)/q+boxWidth d Y/q ↔ _
  rw [← sub_div, ← add_div, div_le_iff₀ hqr, le_div_iff₀ hqr]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem outside_major_is_minor (d : ℕ) (hd : 2 ≤ d) {Y α : ℝ} (hY : 4 ≤ Y)
    (hα : α ∈ Set.Icc (0:ℝ) 1) (hU : α ∉ majorSet d Y) :
    offRationalBoxes α (Y^(kappa d)) (boxWidth d Y) := by
  classical
  apply offRationalBoxes_iff_reduced.mpr
  intro t ht
  by_contra! hb
  obtain ⟨hn,hn'⟩ := num_bounds_of_box (width_lt_one d hd hY) hα t hb
  have ht' : t.den ≤ ⌊Y^(kappa d)⌋₊ :=
    (Nat.le_floor_iff (Real.rpow_nonneg (by linarith) _)).mpr ht
  have hnat : ((t.num.natAbs : ℕ) : ℤ) = t.num := Int.natAbs_of_nonneg hn
  have hnat' : (t.num.natAbs:ℝ) = (t.num:ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (fun n : ℤ => (n:ℝ)) hnat
  have hab : t.num.natAbs ≤ t.den := by
    exact_mod_cast (show (t.num.natAbs:ℤ) ≤ (t.den:ℤ) by rw [hnat]; exact hn')
  apply hU
  refine ⟨hα,?_⟩
  simp only [Set.mem_iUnion]
  refine ⟨t.den,mem_Icc.mpr ⟨t.pos,ht'⟩,t.num.natAbs,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hab⟩,t.reduced⟩,?_⟩
  apply (box_to_interval t.pos).mpr
  simpa only [hnat'] using hb


theorem fourier_eq_phase (k : ℤ) (t : ℝ) :
    fourier k (t : AddCircle (1 : ℝ)) = phase ((k : ℝ) * t) := by
  rw [fourier_coe_apply]
  unfold Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.phase
  congr 1
  push_cast
  ring

/-- The dyadic Weyl sum `∑_{Y < n ≤ 2Y} e(2 n^d α)`. -/
def Tsum (Y : ℝ) (d : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, phase (((2 * (n : ℤ) ^ d : ℤ) : ℝ) * α)

theorem Tsum_continuous (Y : ℝ) (d : ℕ) : Continuous (Tsum Y d) := by
  unfold Tsum Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.phase
  fun_prop

theorem summand_eq_Tsum {Y : ℝ} (hY : 0 ≤ Y) (d : ℕ) (α : ℝ) :
    summand Y d 1 α = Tsum Y d α := by
  unfold summand Tsum
  have hset : (Icc 0 ⌊2 * Y⌋₊).filter (fun n : ℕ => Y < (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y ∧ 1 ∣ n) =
      Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, one_dvd, and_true]
    constructor
    · rintro ⟨⟨_, h2⟩, h3, _⟩
      exact ⟨(Nat.floor_lt hY).mpr h3, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨Nat.zero_le _, h2⟩, (Nat.floor_lt hY).mp h1, ?_⟩
      exact (Nat.le_floor_iff (by linarith)).mp h2
  rw [hset]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [fourier_eq_phase]

theorem approx_Tsum (a : ℤ) (q d : ℕ) [NeZero q] (Y β : ℝ) (hY : 1 ≤ Y) :
    ‖Tsum Y d ((a : ℝ) / q + β) -
        ((∑ z : ZMod q, KcNearPointMajorBlockIndex.completePhase (2 * a) 1 d z) / (q : ℂ)) *
          KcNearPointDyadicRow.J Y β d‖ ≤
      (5 + 8 * Real.pi * (d : ℝ) * 3 ^ (d - 1)) * (q : ℝ) * (1 + |β| * Y ^ d) := by
  have h := KcNearPointDyadicRow.approx a q 1 d Y β (by norm_num) (by simpa using hY)
  have hsum : (∑ n ∈ Ioc ⌊Y / ((1 : ℕ) : ℝ)⌋₊ ⌊2 * Y / ((1 : ℕ) : ℝ)⌋₊,
      fourier (2 * ((1 * n : ℕ) : ℤ) ^ d) (((a : ℝ) / (q : ℝ) + β : ℝ) : AddCircle (1 : ℝ))) =
      Tsum Y d ((a : ℝ) / q + β) := by
    unfold Tsum
    simp only [Nat.cast_one, div_one, one_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [fourier_eq_phase]
  rw [hsum] at h
  simpa using h

theorem weaken_fourpi {Y β : ℝ} {d : ℕ} {J : ℂ} (hY : 0 ≤ Y)
    (h : ‖J‖ ≤ 3*Y/(1+|4*Real.pi*β| *Y^d)) : ‖J‖ ≤ 3*Y/(1+Y^d*|β|) := by
  apply h.trans
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hc : 1 ≤ 4*Real.pi := by linarith [Real.pi_gt_three]
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*Real.pi)]
  linarith [mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (abs_nonneg β) hc) (pow_nonneg hY d)]

theorem J_bound {Y β : ℝ} (hY : 0 < Y) (d : ℕ) (hd : 2 ≤ d) :
    ‖KcNearPointDyadicRow.J Y β d‖ ≤ 3 * Y / (1 + Y ^ d * |β|) := by
  apply weaken_fourpi hY.le
  have h := KcNearPointOscillatory.dyadic_power_integral hY (4 * Real.pi * β) d hd
  unfold KcNearPointDyadicRow.J KcNearPointQuadrature.phase
  exact h

/-- Complete sums with doubled numerator save a power of the modulus. -/
theorem complete_bound (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (a : ℤ),
    Int.gcd a q = 1 →
    ‖(∑ z : ZMod q, KcNearPointMajorBlockIndex.completePhase (2 * a) 1 d z) / (q : ℂ)‖ ≤
      C * (q : ℝ) ^ (-((3 / 4 : ℝ) / ((2 ^ (d - 1) : ℕ) : ℝ))) := by
  obtain ⟨C, hC, H⟩ := KcSqrtEWK.full_kernel_doubled d hd
  refine ⟨C, hC, fun q _ a ha => ?_⟩
  have h1 := H q a ha 1 (Nat.mem_divisors.mpr ⟨one_dvd q, NeZero.ne q⟩)
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [KcSqrtMRR.doubled_complete_sum_eq, norm_div, Complex.norm_natCast, div_le_iff₀ hq]
  refine h1.trans (le_of_eq ?_)
  push_cast
  ring


/-- Major-arc envelope for the dyadic Weyl sum. -/
theorem major_envelope (d : ℕ) (hd : 2 ≤ d) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (Y x : ℝ), 1 ≤ Y →
    x ∈ majorSet d Y →
    ∃ q ∈ Icc 1 ⌊Y ^ (kappa d)⌋₊, ∃ a ∈ numerators q,
      x ∈ Set.Icc (lower d Y q a) (upper d Y q a) ∧
      ‖Tsum Y d x‖ ≤ A * Y * (q : ℝ) ^ (-((3 / 4 : ℝ) / ((2 ^ (d - 1) : ℕ) : ℝ))) /
          (1 + Y ^ d * |x - (a : ℝ) / (q : ℝ)|) +
        (3 * (5 + 8 * Real.pi * (d : ℝ) * 3 ^ (d - 1))) * Y ^ (1 - (1 - kappa d)) := by
  obtain ⟨C, hC, Hc⟩ := complete_bound d hd
  refine ⟨3 * C, by positivity, ?_⟩
  intro Y x hY hx
  obtain ⟨_, hxU⟩ := hx
  simp only [Set.mem_iUnion] at hxU
  obtain ⟨q, hq, a, ha, hxa⟩ := hxU
  refine ⟨q, hq, a, ha, hxa, ?_⟩
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have hqQ : q ≤ ⌊Y ^ kappa d⌋₊ := (Finset.mem_Icc.mp hq).2
  haveI : NeZero q := ⟨by omega⟩
  have hac : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
  have hgcd : Int.gcd (a : ℤ) q = 1 := by simpa [Int.gcd, Nat.Coprime] using hac
  have hY0 : 0 < Y := by linarith
  have hk0 : 0 ≤ kappa d := by unfold kappa; positivity
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  set β := x - (a : ℝ) / q with hβ
  have hxβ : x = (a : ℝ) / q + β := by rw [hβ]; ring
  have hbox : |(q : ℝ) * x - (a : ℝ)| ≤ boxWidth d Y := (box_to_interval (by omega)).mp hxa
  have happ := approx_Tsum (a : ℤ) q d Y β hY
  have hcast : (((a : ℤ) : ℝ)) = (a : ℝ) := by push_cast; rfl
  rw [hcast, ← hxβ] at happ
  set S : ℂ := (∑ z : ZMod q, KcNearPointMajorBlockIndex.completePhase (2 * (a : ℤ)) 1 d z) /
    (q : ℂ) with hS_def
  have hS := Hc q (a : ℤ) hgcd
  have hJ := J_bound (β := β) hY0 d hd
  set δ : ℝ := (3 / 4 : ℝ) / ((2 ^ (d - 1) : ℕ) : ℝ) with hδ
  have hmain : ‖S * KcNearPointDyadicRow.J Y β d‖ ≤
      (3 * C) * Y * (q : ℝ) ^ (-δ) / (1 + Y ^ d * |β|) := by
    rw [norm_mul]
    have h0 : 0 ≤ C * (q : ℝ) ^ (-δ) := by positivity
    calc ‖S‖ * ‖KcNearPointDyadicRow.J Y β d‖
        ≤ (C * (q : ℝ) ^ (-δ)) * (3 * Y / (1 + Y ^ d * |β|)) :=
          mul_le_mul hS hJ (norm_nonneg _) h0
      _ = (3 * C) * Y * (q : ℝ) ^ (-δ) / (1 + Y ^ d * |β|) := by ring
  have hqY : (q : ℝ) ≤ Y ^ kappa d :=
    (Nat.cast_le.mpr hqQ).trans (Nat.floor_le (by positivity))
  have hqβ : (q : ℝ) * |β| ≤ boxWidth d Y := by
    have h1 : (q : ℝ) * β = (q : ℝ) * x - a := by
      rw [hβ]; field_simp
    calc (q : ℝ) * |β| = |(q : ℝ) * β| := by rw [abs_mul, abs_of_pos hqpos]
      _ = |(q : ℝ) * x - a| := by rw [h1]
      _ ≤ boxWidth d Y := hbox
  set Cm : ℝ := 5 + 8 * Real.pi * (d : ℝ) * 3 ^ (d - 1) with hCm
  have hCm0 : 0 ≤ Cm := by rw [hCm]; positivity
  have herr : Cm * (q : ℝ) * (1 + |β| * Y ^ d) ≤ (3 * Cm) * Y ^ (1 - (1 - kappa d)) := by
    have hY' : Y ^ (1 - (1 - kappa d)) = Y ^ kappa d := by congr 1; ring
    rw [hY']
    have hw : boxWidth d Y * Y ^ d = 2 * Y ^ (kappa d / 2) := by
      unfold boxWidth
      rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hY0]
      congr 2
      ring
    have hhalf : Y ^ (kappa d / 2) ≤ Y ^ kappa d :=
      Real.rpow_le_rpow_of_exponent_le hY (by linarith)
    have h2 : (q : ℝ) * (1 + |β| * Y ^ d) ≤ 3 * Y ^ kappa d := by
      have h3 := mul_le_mul_of_nonneg_right hqβ (pow_nonneg hY0.le d)
      have h4 : (q : ℝ) * (1 + |β| * Y ^ d) = q + (q * |β|) * Y ^ d := by ring
      rw [h4]
      linarith
    calc Cm * (q : ℝ) * (1 + |β| * Y ^ d) = Cm * ((q : ℝ) * (1 + |β| * Y ^ d)) := by ring
      _ ≤ Cm * (3 * Y ^ kappa d) := mul_le_mul_of_nonneg_left h2 hCm0
      _ = (3 * Cm) * Y ^ kappa d := by ring
  have htri : ‖Tsum Y d x‖ ≤ ‖Tsum Y d x - S * KcNearPointDyadicRow.J Y β d‖ +
      ‖S * KcNearPointDyadicRow.J Y β d‖ := by
    have := norm_add_le (Tsum Y d x - S * KcNearPointDyadicRow.J Y β d)
      (S * KcNearPointDyadicRow.J Y β d)
    rwa [sub_add_cancel] at this
  have hβabs : |x - (a : ℝ) / (q : ℝ)| = |β| := by rw [hβ]
  rw [hβabs]
  linarith

theorem lt_two_pow' (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]
    omega

theorem half_bounds (d : ℕ) (hd : 3 ≤ d) :
    d ≤ PrimePowerShift.half d ∧ PrimePowerShift.half d ≤ 2 ^ d := by
  unfold PrimePowerShift.half
  split_ifs with h3 h4
  · subst h3; norm_num
  · subst h4; norm_num
  · have key : ∀ n : ℕ, n * (n + 1) ≤ 2 ^ (n + 1) := by
      intro n
      induction n with
      | zero => norm_num
      | succ k ih =>
        have h2 := lt_two_pow' k
        have h5 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
        rw [h5, pow_succ]
        omega
    constructor
    · rw [Nat.le_div_iff_mul_le (by norm_num)]
      nlinarith
    · apply Nat.div_le_of_le_mul
      have := key d
      rw [pow_succ] at this
      linarith

set_option maxHeartbeats 1600000 in
/-- The loss-free moment bound for `d ≥ 3`. -/
theorem power_moment (d : ℕ) (hd : 3 ≤ d) :
    ∃ C Y₀ : ℝ, 0 < C ∧ 4 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      (solCount (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) d (2 ^ d + 1) : ℝ) ≤ C * Y ^ (2 * (2 ^ d + 1) - d) := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨A, hA, Hmaj⟩ := major_envelope d hd2
  obtain ⟨Y₁, C₂, hY₁, hC₂, Hmin⟩ := dyadic_minor d hd2
  obtain ⟨hsv, -⟩ := saving_bounds d hd2
  obtain ⟨hhalf1, hhalf2⟩ := half_bounds d hd
  have hdlt := lt_two_pow' d
  set j : ℕ := 2 ^ d + 1 with hj
  set m : ℕ := 2 * j with hm
  set m₀ : ℕ := 2 * PrimePowerShift.half d with hm₀
  have hm0m : m₀ < m := by omega
  have hdm₀ : d ≤ m₀ := by omega
  have hm0mR : (m₀ : ℝ) < m := by exact_mod_cast hm0m
  set u : ℝ := saving d * ((m : ℝ) - m₀) with hu_def
  have hu : 0 < u := mul_pos hsv (by linarith)
  obtain ⟨Cu, hCu, Hev⟩ := PrimePowerVM.all_moment_bounds PrimePowerVM.critical_all d hd u hu
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp Hev
  set Cm : ℝ := 5 + 8 * Real.pi * (d : ℝ) * 3 ^ (d - 1) with hCm
  set E : ℝ := 3 * Cm with hE
  set δ : ℝ := (3 / 4 : ℝ) / ((2 ^ (d - 1) : ℕ) : ℝ) with hδ
  set K₁ : ℝ := (2 * A) ^ m * (4 * Env.denominatorMass) + (2 * E) ^ m with hK₁
  set e₀ : ℝ := ((2 * PrimePowerShift.half d : ℕ) : ℝ) - d + u with he₀
  set K₂ : ℝ := C₂ ^ (m - m₀) * Cu * 2 ^ e₀ with hK₂
  have hE0 : 0 ≤ E := by rw [hE, hCm]; positivity
  have hdm0 := Env.denominatorMass_nonneg
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  refine ⟨K₁ + K₂ + 1, max (max Y₁ 4) ((N₀ : ℝ) + 1), by positivity,
    le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro Y hY
  have hY4 : 4 ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY
  have hYY₁ : Y₁ ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY
  have hYN : (N₀ : ℝ) + 1 ≤ Y := le_trans (le_max_right _ _) hY
  have hY1 : 1 ≤ Y := by linarith
  have hY0 : 0 < Y := by linarith
  set N : ℕ := ⌊2 * Y⌋₊ with hN
  have hNN₀ : N₀ ≤ N := by
    rw [hN]
    exact Nat.le_floor (by linarith)
  have hNle : (N : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
  set I : Finset ℕ := Ioc ⌊Y⌋₊ N with hI
  have hIsub : I ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
  -- the moments as integrals of the dyadic sum
  have hTsum : ∀ α, Tsum Y d α = ∑ r ∈ I, phase (((2 * (r : ℤ) ^ d : ℤ) : ℝ) * α) := fun α => rfl
  have hcount : ∀ k : ℕ, (solCount I d k : ℝ) =
      ∫ x in Set.Icc (0 : ℝ) 1, ‖Tsum Y d x‖ ^ (2 * k) := by
    intro k
    rw [← moment_eq_count I 2 (by norm_num) d k, Env.interval01_eq]
    rfl
  -- minor arcs
  have hk0 : 0 ≤ kappa d := by unfold kappa; positivity
  have hrho : 0 ≤ rho d := by unfold rho kappa; positivity
  have hminor : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ∉ majorSet d Y →
      ‖Tsum Y d x‖ ≤ C₂ * Y ^ (1 - saving d) := by
    intro x hx hxU
    have hoff := outside_major_is_minor d hd2 hY4 hx hxU
    have hl : ((1 : ℕ) : ℝ) ≤ Y ^ (2 * rho d) := by
      rw [Nat.cast_one]; exact Real.one_le_rpow hY1 (by positivity)
    have h := Hmin Y x 1 hYY₁ (by norm_num) hl hoff
    rwa [summand_eq_Tsum hY0.le] at h
  -- exponent conditions
  have he : (1 : ℝ) ≤ ((2 ^ (d - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_two_pow
  have h2d : (2 : ℝ) ^ d = 2 * ((2 ^ (d - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_succ']
    congr 1
    omega
  have hmR : (m : ℝ) = 2 * ((2 : ℝ) ^ d + 1) := by
    rw [hm, hj]; push_cast; ring
  have hκm : 3 ≤ δ * (m : ℝ) := by
    rw [hδ, hmR, h2d]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith
  have hkap1 : kappa d ≤ 1 / 2 := by
    unfold kappa
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hηm : (d : ℝ) ≤ (1 - kappa d) * (m : ℝ) := by
    have hdm : (d : ℝ) < 2 ^ d := by exact_mod_cast hdlt
    rw [hmR]
    nlinarith
  have hsplit := Env.moment_split (d := d) (m := m) (m₀ := m₀) (by omega) (by omega)
    hm0m.le (Y := Y) (A := A) (E := E) (κ := δ) (η := 1 - kappa d)
    (B₁ := C₂ * Y ^ (1 - saving d)) hY1 hA hE0 (by positivity) hκm hηm
    ⌊Y ^ (kappa d)⌋₊ numerators (fun q a => (a : ℝ) / (q : ℝ)) (lower d Y) (upper d Y)
    (by
      intro q _
      have hc := Finset.card_filter_le (s := Icc 0 q) (Nat.Coprime · q)
      simpa [numerators, Nat.card_Icc] using hc)
    (by
      intro q _ a _
      have hw : 0 ≤ boxWidth d Y := by unfold boxWidth; positivity
      have hq' : 0 ≤ boxWidth d Y / (q : ℝ) := by positivity
      unfold lower upper
      linarith)
    (measurable_major d Y) Set.inter_subset_left (Tsum_continuous Y d)
    (fun x hx => Hmaj Y x hY1 hx) hminor
  -- the lower moment through the lossy bound
  have hlow : (∫ x in Set.Icc (0 : ℝ) 1, ‖Tsum Y d x‖ ^ m₀) ≤ Cu * (N : ℝ) ^ e₀ := by
    rw [hm₀, ← hcount, ← vm_moment_eq_count I (by omega)]
    exact hN₀ N hNN₀ I hIsub
  have hm_eq : m = 2 * j := hm
  rw [hcount j, ← hm_eq]
  -- assemble
  have hB : (C₂ * Y ^ (1 - saving d)) ^ (m - m₀) * (Cu * (N : ℝ) ^ e₀) ≤
      K₂ * Y ^ (m - d) := by
    have he0 : 0 ≤ e₀ := by
      rw [he₀]
      have : (d : ℝ) ≤ ((2 * PrimePowerShift.half d : ℕ) : ℝ) := by exact_mod_cast hdm₀
      linarith
    have hNpow : (N : ℝ) ^ e₀ ≤ (2 * Y) ^ e₀ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hNle he0
    have h2Y : (2 * Y) ^ e₀ = 2 ^ e₀ * Y ^ e₀ := Real.mul_rpow (by norm_num) hY0.le
    have hpow1 : (C₂ * Y ^ (1 - saving d)) ^ (m - m₀) =
        C₂ ^ (m - m₀) * Y ^ ((1 - saving d) * ((m - m₀ : ℕ) : ℝ)) := by
      rw [mul_pow, Real.rpow_mul_natCast hY0.le]
    have hexp : (1 - saving d) * ((m - m₀ : ℕ) : ℝ) + e₀ = ((m - d : ℕ) : ℝ) := by
      rw [he₀, hu_def, Nat.cast_sub hm0m.le, Nat.cast_sub (by omega : d ≤ m), hm₀]
      push_cast
      ring
    have hYpow : Y ^ ((1 - saving d) * ((m - m₀ : ℕ) : ℝ)) * Y ^ e₀ = Y ^ (m - d) := by
      rw [← Real.rpow_add hY0, hexp, Real.rpow_natCast]
    calc (C₂ * Y ^ (1 - saving d)) ^ (m - m₀) * (Cu * (N : ℝ) ^ e₀)
        ≤ (C₂ * Y ^ (1 - saving d)) ^ (m - m₀) * (Cu * (2 ^ e₀ * Y ^ e₀)) := by
          rw [← h2Y]
          gcongr
      _ = C₂ ^ (m - m₀) * Cu * 2 ^ e₀ * (Y ^ ((1 - saving d) * ((m - m₀ : ℕ) : ℝ)) * Y ^ e₀) := by
          rw [hpow1]; ring
      _ = K₂ * Y ^ (m - d) := by rw [hYpow, hK₂]
  have hYmd : 0 ≤ Y ^ (m - d) := by positivity
  calc (∫ x in Set.Icc (0 : ℝ) 1, ‖Tsum Y d x‖ ^ m)
      ≤ K₁ * Y ^ (m - d) + (C₂ * Y ^ (1 - saving d)) ^ (m - m₀) *
          ∫ x in Set.Icc (0 : ℝ) 1, ‖Tsum Y d x‖ ^ m₀ := hsplit
    _ ≤ K₁ * Y ^ (m - d) + (C₂ * Y ^ (1 - saving d)) ^ (m - m₀) * (Cu * (N : ℝ) ^ e₀) := by
        gcongr
    _ ≤ K₁ * Y ^ (m - d) + K₂ * Y ^ (m - d) := by linarith
    _ ≤ (K₁ + K₂ + 1) * Y ^ (m - d) := by nlinarith

end PM

end KcSqrtPair

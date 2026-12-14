import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTagDigit
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPressureRowsLevel
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoGridSum
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPoleMain
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoScale
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoMaskLemmas
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTagCost
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPoleMainTail
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCoprimeMass
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoRamTail
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPoleCoeff
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.DyadicModels
import Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass.MinorScalarBounds

/- TwoResidualDefs -/
section

/-! The residual after detecting rough divisors, with zero extension. -/
namespace Lin2.Tag.Row
open Finset
noncomputable section

def residual (R : Row) (N n : ℕ) : ℝ :=
  prime N n - if n ∈ Icc 1 N then
    Real.log N / 2 * R.g N n * Trunc.sift ⌈(N:ℝ)^R.alpha⌉₊ n else 0

theorem residual_small (R : Row) (N : ℕ) : Small N (R.residual N) := by
  constructor
  · simp [residual, (small_prime N).1]
  intro n hn
  simp [residual, (small_prime N).2 n hn, not_le.mpr hn]

end
end Lin2.Tag.Row

end

/- TwoSourceDefs -/
section

/-! The two local counting estimates needed for the physical-space bound. -/
namespace Lin2

open Filter Finset
open scoped Classical
noncomputable section

def Uniform (W : ℕ → ℝ) (p : (H : ℕ) → [NeZero H] → ℕ → Prop) : Prop :=
  ∃ Y : ℕ, ∀ H : ℕ, ∀ [NeZero H], Wheel.Fits H W → Wheel.full H Y →
    ∀ᶠ N : ℕ in atTop, p H N

structure Source where
  S : ℕ → Finset ℕ
  u : ℕ → ℕ → ℝ
  α : ℝ

namespace Source

def base (F : Source) (N n : ℕ) : ℝ :=
  if n ∈ F.S N then Real.log N / 2 * F.u N n else 0

def Good (F : Source) (e c : ℝ) : Prop :=
  0 < F.α ∧
  (∀ᶠ N : ℕ in atTop, ∀ n ∈ F.S N, n ∈ Icc 1 N ∧
    ∀ p : ℕ, p.Prime → (p : ℝ) < (N : ℝ)^F.α → ¬p ∣ n) ∧
  ∀ H : ℕ, ∀ [NeZero H], 2 ∣ H → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ N : ℕ in atTop, ∀ a : ZMod H, IsUnit a →
    Real.log N / N *
      (∑ n ∈ (F.S N).filter (fun n : ℕ => (n : ZMod H) = a), F.u N n ^ 2) ≤
        e / (H.totient : ℝ) + ε ∧
    ∀ Δ : ℤ, Δ ≠ 0 →
      let B := H * Δ.natAbs
      Real.log N / N * (Real.log N / 2) *
        (∑ n ∈ (F.S N).filter (fun n : ℕ => (n : ZMod H) = a ∧
          ∀ q : ℕ, q.Prime → (q : ℝ) < (N : ℝ)^F.α → ¬ (q : ℤ) ∣ (n : ℤ) + Δ),
          F.u N n ^ 2) ≤
        (c + ε) * ((B : ℝ) / B.totient) / (2 * H.totient) + ε

def pure : Source :=
  ⟨fun N => N.primesLE.filter (fun p => (N:ℝ)^(1/6:ℝ) ≤ p), fun _ _ => 1, 1/6⟩

def rem (R : Tag.Row) : Source :=
  ⟨fun N => R.orderSet N (fun _ => True),
    fun N n => (if n.Prime then 1 else 0) - R.g N n, R.alpha⟩

def budget (H : ℕ) [NeZero H] (W : ℕ → ℝ) (N L : ℕ) (e c : ℝ) : ℝ :=
  e * (Real.log N / (2 * L)) * Wheel.diag H W L +
  c * (Wheel.joint H W L + (L:ℝ)⁻¹ ^ 2 * ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L,
    if i = j then 0 else Wheel.pair H W i j * Wheel.extra H i j)

end Source
end
end Lin2

end

/- TwoPoleMainLimit -/
section

/-! The untilted main term and its short-denominator remainder. The small
prime threshold is uniform. After fixing a wheel, the finite cutoff T may
depend on that wheel but is fixed before the limit in N. -/

namespace Lin2.Pole
open Finset Filter LinnikK3Outside.SteppedVariance
open scoped Topology
noncomputable section

theorem diag_nonneg (H : ℕ) [NeZero H] (W : ℕ → ℝ) (L : ℕ) :
    0 ≤ Wheel.diag H W L := by
  have hn (n : ℕ) : 0 ≤ model H n := by unfold model; split <;> positivity
  rw [Wheel.diag]
  refine mul_nonneg (by positivity) (sum_nonneg fun i _ => ?_)
  rw [Wheel.one]
  exact mul_nonneg (by positivity) (sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (hn _))

theorem diag_le {H : ℕ} [NeZero H] {W : ℕ → ℝ} (hf : Wheel.Fits H W) (L : ℕ) :
    Wheel.diag H W L ≤ 1.35 := by
  rw [Wheel.diag]
  by_cases hz : L = 0
  · norm_num [hz]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i (_ : i ∈ Icc 1 L) => hf.2.2.2.2.1 i)
    (by positivity : 0 ≤ (L:ℝ)⁻¹)).trans_eq ?_
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hz)]

private theorem mass_limit {H : ℕ} [NeZero H] (g : ℕ → ℕ) (p : ℝ)
    (hg : Tendsto (fun N => auxMass H (g N) / (2*(len N:ℝ))) atTop
      (𝓝 (H.totient / (H:ℝ) * p))) :
    Tendsto (fun N => (auxMass H (g N) - 1) * ((H:ℝ)/H.totient) / (2*(len N:ℝ)))
      atTop (𝓝 p) := by
  have hH := NeZero.pos H
  have hφ := Nat.totient_pos.mpr hH
  have hl : Tendsto (fun N => (1/2:ℝ) / len N) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp len_grows).const_div_atTop _
  have h := (hg.sub hl).mul_const ((H:ℝ) / H.totient)
  rw [sub_zero, show H.totient / (H:ℝ) * p * ((H:ℝ) / H.totient) = p by field_simp] at h
  exact h.congr' (Eventually.of_forall fun N => by simp only [div_eq_mul_inv, mul_inv_rev]; ring)

private theorem scaled_diag {H : ℕ} [NeZero H] {W : ℕ → ℝ} (hf : Wheel.Fits H W)
    (g : ℕ → ℕ) (p : ℝ) (hg : Tendsto (fun N => auxMass H (g N) / (2*(len N:ℝ)))
      atTop (𝓝 (H.totient / (H:ℝ) * p))) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      |(auxMass H (g N) - 1) * ((H:ℝ)/H.totient) / (2*(len N:ℝ)) *
        Wheel.diag H W (len N) - p * Wheel.diag H W (len N)| ≤ ε/2 := by
  filter_upwards [(Metric.tendsto_nhds.mp (mass_limit g p hg)) (ε/4) (by positivity)] with N h
  rw [Real.dist_eq] at h
  rw [← sub_mul, abs_mul, abs_of_nonneg (diag_nonneg H W (len N))]
  exact (mul_le_mul h.le (diag_le hf _) (diag_nonneg _ _ _) (by positivity)).trans
    (by linarith only [he])

theorem wheel_limit {W : ℕ → ℝ} (hW : ∃ C, ∀ n, |W n| ≤ C) {ε : ℝ} (he : 0 < ε) :
    ∃ Y : ℕ, ∀ H : ℕ, ∀ [NeZero H], Wheel.Fits H W → Wheel.full H Y → ∀ T : ℕ,
      ∀ᶠ N : ℕ in atTop,
        |wheel H N W false - (Wheel.joint H W (len N) + expo * factor * Wheel.diag H W (len N))| ≤ ε ∧
        (∑ d ∈ (Icc 2 (min T (cutoff N))).filter (fun d => d.Coprime H),
          row H (len N) W false d) ≤ ε := by
  obtain ⟨C,hC⟩ := hW
  obtain ⟨Y,_,hy⟩ := Wheel.ram_tail_all C (half_pos he)
  refine ⟨Y,?_⟩
  intro H _ hf hfull T
  have hs := hf.2.1
  have ht (L R : ℕ) : |rowError H L R W| ≤ ε/2 :=
    (rowError_le L R W).trans (hy H hs hfull W hC L R)
  have hp := scaled_diag hf cutoff (expo * factor) (by
    rw [← mul_assoc]
    exact aux_limit hs) he
  have hq := scaled_diag hf (fun N => min T (cutoff N)) 0 (by
    rw [mul_zero]
    exact aux_short) he
  filter_upwards [eventually_gt_atTop 0, hp, hq] with N hN hp hq
  constructor
  · rw [wheel_main hN, add_assoc, add_sub_add_left_eq_sub, add_sub_right_comm]
    exact (abs_add_le _ _).trans ((add_le_add hp (ht _ _)).trans_eq (add_halves ε))
  · by_cases hT : T = 0
    · simp [hT, he.le]
    have hR : 1 ≤ cutoff N := Nat.le_floor (by
      rw [Nat.cast_one]
      exact Real.one_le_rpow (by exact_mod_cast hN) (by norm_num [expo]))
    rw [rows_main _ (le_min (show 1 ≤ T by omega) hR)]
    rw [zero_mul, sub_zero] at hq
    exact (add_le_add (abs_le.mp hq).2 (abs_le.mp (ht _ _)).2).trans_eq (add_halves ε)

theorem wheel_limit_uniform {W : ℕ → ℝ} (hW : ∃ C, ∀ n, |W n| ≤ C) {ε : ℝ} (he : 0 < ε) :
    Uniform W (fun H [NeZero H] N =>
      |wheel H N W false - (Wheel.joint H W (len N) + expo * factor * Wheel.diag H W (len N))| ≤ ε) := by
  obtain ⟨Y,hY⟩ := wheel_limit hW he
  exact ⟨Y,fun H _ hf hfull => (hY H hf hfull 0).mono fun _ h => h.1⟩

end
end Lin2.Pole

end

/- TwoPoleWindow -/
section

/-! Integral bounds for the common Dirichlet kernel on each window. The
mass comparison follows the #2753 team's LongModelPole, using the band
estimates of Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8. The weighted
first moment of the square uses the dyadic majorant of kronos-00 from
LinnikK3GrhOutsideL2Mass.DyadicWindow. -/

namespace Lin2.Pole
open Finset Filter MeasureTheory LinnikK3Outside.SteppedVariance
open GoldbachLiLiuCanonicalPrefix
noncomputable section

theorem kernel_cont (N : ℕ) : Continuous (kernel N) := continuous_sharpSum _ _

private lemma kernel_B (N : ℕ) (x : ℝ) : ‖kernel N x‖ = ‖B N x‖ := by
  have he : kernel N x = phase x * B N x := by
    rw [kernel, sharpSum, show Icc 1 N = Ico 1 (N+1) by ext n; simp,
      sum_Ico_eq_sum_range, Nat.add_sub_cancel, B_eq_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_one, one_mul, ← phase_add]
    push_cast
    congr 1
    ring
  rw [he, norm_mul, norm_phase, one_mul]

private lemma kernel_edge (N : ℕ) {u : ℝ} (hu : |u| < 1/2) :
    |u| * ‖kernel N u‖ ≤ 1 := by
  by_cases h : u = 0
  · simp [h]
  have hr : round u = 0 := round_eq_zero_iff.mpr ⟨(abs_lt.mp hu).1.le, (abs_lt.mp hu).2⟩
  have hs := LinnikK3Outside.MinorScalar.RealPhase.norm_sum_phase_le_envelope u N
  have hp (v : ℝ) : LinnikK3Outside.MinorScalar.RealPhase.phase v = phase v := by
    unfold LinnikK3Outside.MinorScalar.RealPhase.phase phase
    rw [mul_comm Complex.I]
  simp only [hp, ← B_eq_sum, LinnikK3Outside.MinorScalar.RealPhase.envelope,
    LinnikK3Outside.MinorScalar.RealPhase.integerDistance, hr, Int.cast_zero,
    sub_zero, ite_eq_right (abs_ne_zero.mpr h)] at hs
  have hm := (le_div_iff₀ (by positivity : 0 < 2 * |u|)).mp (hs.trans (min_le_right _ _))
  rw [kernel_B]
  linarith only [hm]

private lemma kernel_band (N : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) :
    (N:ℝ) - 1/(2*r) ≤ (∫ u in Set.Icc (-r) r, ‖kernel N u‖^2) ∧
      (∫ u in Set.Icc (-r) r, ‖kernel N u‖^2) ≤ (N:ℝ) := by
  have hw : kernel N = windowWeightedSum 0 N (fun _ => 1) := by
    unfold kernel sharpSum windowWeightedSum
    rw [show Ioc 0 N = Icc 1 N by ext x; simp only [mem_Ioc,mem_Icc]; omega]
    rfl
  have hl := centeredPole_band_lower 0 N (Nat.zero_le N) hr hr'
  rw [Nat.cast_zero, sub_zero] at hl
  simp only [hw, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hr.le)]
  exact ⟨hl, centeredPole_band_le 0 N hr.le hr'⟩

private lemma kernel_l1 {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 < r)
    (hr' : r ≤ 1/2) : (∫ u in Set.Icc (-r) r, ‖kernel N u‖) ≤ 64 * logScale N := by
  let I := range (Nat.log 2 N + 1)
  let F (i : ℕ) (x : ℝ) := ‖kernel (2^i) x‖^2 / ((2^i:ℕ):ℝ)
  have hF (i : ℕ) (_ : i ∈ I) : IntegrableOn (F i) (Set.Icc (-r) r) :=
    (((kernel_cont _).norm.pow 2).div_const _).integrableOn_Icc
  have hI (i : ℕ) : (∫ u in Set.Icc (-r) r, F i u) ≤ 1 := by
    unfold F
    rw [integral_div, div_le_iff₀ (by positivity), one_mul]
    exact (kernel_band _ hr hr').2
  calc
    _ ≤ ∫ u in Set.Icc (-r) r, 32 * ∑ i ∈ I, F i u := by
      refine setIntegral_mono (kernel_cont N).norm.integrableOn_Icc
        ((integrable_finsetSum I hF).const_mul _) fun x => ?_
      simp only [F, I, kernel_B]
      exact dyadic_majorant N hN x
    _ ≤ 32 * ∑ _i ∈ I, (1:ℝ) := by
      rw [integral_const_mul, integral_finsetSum I hF]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hI i) (by norm_num)
    _ ≤ _ := by
      simp only [I, sum_const, nsmul_eq_mul, mul_one, card_range, Nat.cast_add, Nat.cast_one]
      linarith only [count_dyadic_le hN]

private lemma variation {N : ℕ} (hN : 0 < N) (hl : 1 ≤ Real.log N) {r : ℝ} (hr : 0 < r)
    (hr' : r < 1/2) :
    (∫ u in Set.Icc (-r) r, |u| * ‖kernel N u‖^2) ≤ 256 * Real.log N := by
  have hK := (kernel_cont N).norm
  calc
    _ ≤ (∫ u in Set.Icc (-r) r, ‖kernel N u‖) := by
      refine setIntegral_mono_on (continuous_id'.abs.mul (hK.pow 2)).integrableOn_Icc
        hK.integrableOn_Icc measurableSet_Icc ?_
      intro u hu
      rw [sq, ← mul_assoc]
      exact mul_le_of_le_one_left (norm_nonneg _) (kernel_edge N ((abs_le.mpr hu).trans_lt hr'))
    _ ≤ _ := by linarith only [kernel_l1 hN hr hr'.le, logScale_le hN, hl]

theorem window_mass : ∀ᶠ N : ℕ in atTop, 0 < N ∧ 1 ≤ Real.log N ∧
    (2:ℝ)^(len N) * Real.log N ≤ (N:ℝ) / Real.log N ^ 5 ∧
    ∀ d ∈ Icc 1 (cutoff N),
      (N:ℝ) - (N:ℝ) / Real.log N ^ 5 ≤ (∫ u in window N d, ‖kernel N u‖^2) ∧
      (∫ u in window N d, ‖kernel N u‖^2) ≤ (N:ℝ) ∧
      (∫ u in window N d, |u| * ‖kernel N u‖^2) ≤ 256 * Real.log N := by
  have hlim := ((isLittleO_log_rpow_rpow_atTop (5:ℝ)
    (by norm_num [expo] : (0:ℝ)<1/2-expo)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_ge_atTop (9:ℕ), (len_mul_bound 6).eventually
    (gt_mem_nhds zero_lt_one), hlim.eventually (gt_mem_nhds zero_lt_one),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with N hN he hv hl
  change 1 ≤ Real.log (N:ℝ) at hl
  have hnp : (0:ℝ) < N := by positivity
  have hlp : 0 < Real.log N := zero_lt_one.trans_le hl
  have hns : 2 < Real.sqrt N := by
    rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [show (9:ℝ) ≤ N by exact_mod_cast hN]
  refine ⟨by omega, hl, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity), mul_assoc, ← pow_succ']
    exact ((div_lt_one hnp).mp he).le
  intro d hd
  obtain ⟨hd,hd'⟩ := mem_Icc.mp hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hr : 0 < radius N d := by unfold radius; positivity
  have hr' : radius N d < 1/2 := by
    apply one_div_lt_one_div_of_lt (by norm_num)
    exact hns.trans_le (le_mul_of_one_le_left (by positivity) hd1)
  have ⟨hlo,hhi⟩ := kernel_band N hr hr'.le
  refine ⟨le_trans (sub_le_sub_left ?_ _) hlo, hhi, variation (by omega) hl hr hr'⟩
  have hle : (d:ℝ) ≤ (N:ℝ)^expo := (Nat.cast_le.mpr hd').trans
    (Nat.floor_le (by positivity))
  change Real.log (N:ℝ) ^ (5:ℝ) / (N:ℝ)^(1/2-expo:ℝ) < 1 at hv
  rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast, div_lt_one (by positivity)] at hv
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((d:ℝ)*Real.sqrt N) * Real.log N ^ 5 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold radius
      field_simp
      norm_num
    _ ≤ (N:ℝ)^expo * Real.sqrt N * (N:ℝ)^(1/2-expo:ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hle (by positivity)) hv.le (by positivity)
        (by positivity)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hnp, ← Real.rpow_add hnp,
        show expo + 1/2 + (1/2-expo:ℝ) = 1 by ring, Real.rpow_one]

end
end Lin2.Pole

end

/- TwoPoleExpand -/
section

/-! Freeze the two binary multipliers while retaining the periodic weight
throughout the finite Fourier expansion of TwoWFourier. -/

namespace Lin2.Pole
open Finset Filter MeasureTheory LinnikK3Outside.SteppedVariance
noncomputable section

def budget (H : ℕ) (W : ℕ → ℝ) : ℝ := ∑ j ∈ range H, ‖wCoeff H W j‖

def moved (H L : ℕ) (W : ℕ → ℝ) (b : Bool) (d : ℕ) (x u : ℝ) : ℂ :=
  ∑ j ∈ range H, wCoeff H W j * ((mult b L (x+u) * z L (x+(j:ℝ)/H+u)) *
    coeff (H*d) (x+(j:ℝ)/H))

def res (H N d : ℕ) (x : ℝ) (j : ℕ) (u : ℝ) : ℂ :=
  SΛ N (x+(j:ℝ)/H+u) - coeff (H*d) (x+(j:ℝ)/H) * kernel N u

def twice (N : ℕ) (W : ℕ → ℝ) (b : Bool) (x : ℝ) : ℂ :=
  2 * (mult b (len N) x * wave W N (len N) (proxy N) x)

theorem budget_nonneg (H : ℕ) (W : ℕ → ℝ) : 0 ≤ budget H W :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem res_cont (H N d : ℕ) (x : ℝ) (j : ℕ) : Continuous (res H N d x j) :=
  ((continuous_sharpSum _ _).comp (continuous_const.add continuous_id')).sub
    (continuous_const.mul (kernel_cont N))

theorem mult_cont (b : Bool) (L : ℕ) : Continuous (mult b L) := by
  cases b
  · exact continuous_const
  · exact continuous_tilt _ _

theorem twice_cont (N : ℕ) (W : ℕ → ℝ) (b : Bool) : Continuous (twice N W b) :=
  continuous_const.mul ((mult_cont _ _).mul (continuous_sharpSum _ _))

theorem twice_periodic (N : ℕ) (W : ℕ → ℝ) (b : Bool) : Function.Periodic (twice N W b) 1 := by
  have hz : Function.Periodic (z (len N)) 1 := by
    intro x
    unfold z
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [mul_add, mul_one, phase_add]
    have ht : phase (jump i:ℝ) = 1 := by
      unfold phase
      convert Complex.exp_int_mul_two_pi_mul_I (jump i:ℤ) using 2
      push_cast
      ring
    rw [ht, mul_one]
  intro x
  simp only [twice, mult, tilt, hz x, wave, GBLin.LongArc.sharp_periodic _ _ x]

private theorem phase_gap (x y : ℝ) : ‖phase (x+y) - phase x‖ ≤ 8 * |y| := by
  rw [phase_add, ← mul_sub_one, norm_mul, norm_phase, one_mul]
  unfold phase
  rw [mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

theorem z_gap (L : ℕ) (x u : ℝ) :
    ‖z L (x+u) - z L x‖ ≤ 16 * (2:ℝ)^L * |u| := by
  by_cases hl : L = 0
  · simp [hl, z]
  have hle (i : ℕ) (hi : i ∈ Icc 1 L) :
      ‖phase ((jump i:ℝ)*(x+u)) - phase ((jump i:ℝ)*x)‖ ≤ 16 * (2:ℝ)^L * |u| := by
    rw [mul_add]
    have hi' : (jump i:ℝ) ≤ 2 * (2:ℝ)^L := by
      rw [jump, pow_succ']
      exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (mem_Icc.mp hi).2)
    refine (phase_gap _ _).trans ?_
    rw [abs_mul, Nat.abs_cast, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hi']) (abs_nonneg _)
  rw [z, z, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum hle))
    (by positivity : (0:ℝ) ≤ (L:ℝ)⁻¹)).trans_eq ?_
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity : (L:ℝ) ≠ 0)]

private theorem mult_le (L : ℕ) (b : Bool) (x : ℝ) : ‖mult b L x‖ ≤ 2 := by
  cases b
  · change ‖(1:ℂ)‖ ≤ 2
    norm_num
  · unfold mult tilt
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1+1/50),
      Complex.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/50)]
    linarith only [z_bound L x]

private theorem mult_gap (L : ℕ) (b : Bool) (x u : ℝ) :
    ‖mult b L (x+u) - mult b L x‖ ≤ 32 * (2:ℝ)^L * |u| := by
  cases b
  · simp only [mult, Bool.false_eq_true, ite_false, sub_self, norm_zero]
    positivity
  · simp only [mult, ↓reduceIte, tilt, sub_sub_sub_cancel_right, ← mul_sub, norm_mul]
    rw [← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1+1/50)]
    linarith only [z_gap L x u, norm_nonneg (z L (x+u) - z L x)]

private theorem product_gap (L : ℕ) (b : Bool) (x y u : ℝ) :
    ‖mult b L (x+u) * z L (y+u) - mult b L x * z L y‖ ≤
      64 * (2:ℝ)^L * |u| := by
  rw [show mult b L (x+u) * z L (y+u) - mult b L x * z L y =
    mult b L (x+u)*(z L (y+u)-z L y) + (mult b L (x+u)-mult b L x)*z L y by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  refine (add_le_add
    (mul_le_mul (mult_le _ _ _) (z_gap L y u) (norm_nonneg _) (by norm_num))
    (mul_le_mul (mult_gap L b x u) (z_bound _ _) (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

theorem moved_le {H d a : ℕ} (hH : 0 < H) (hd : 0 < d) (ha : a ∈ nums H d)
    (L : ℕ) (W : ℕ → ℝ) (b : Bool) (u : ℝ) :
    ‖moved H L W b d (center H d a) u‖ ≤ budget H W * (2 * (1 / (d.totient:ℝ))) := by
  rw [budget, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (coeff_le hH hd ha j)
    (norm_nonneg _) (by norm_num)) (norm_nonneg _)
  exact (mul_le_of_le_one_right (norm_nonneg _) (z_bound _ _)).trans (mult_le _ _ _)

theorem moved_zero (H d L : ℕ) (W : ℕ → ℝ) (b : Bool) (x : ℝ) :
    moved H L W b d x 0 = ampli H L W b d x := by
  rw [moved, ampli, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [add_zero, add_zero]
  ring

theorem moved_gap {H d a : ℕ} (hH : 0 < H) (hd : 0 < d) (ha : a ∈ nums H d)
    (L : ℕ) (W : ℕ → ℝ) (b : Bool) (u : ℝ) :
    ‖moved H L W b d (center H d a) u - ampli H L W b d (center H d a)‖ ≤
      budget H W * (64 * (2:ℝ)^L * |u| * (1 / (d.totient:ℝ))) := by
  rw [← moved_zero, moved, moved, ← sum_sub_distrib, budget, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [add_zero, add_zero, ← mul_sub, ← sub_mul, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (product_gap _ _ _ _ _) (coeff_le hH hd ha j)
    (norm_nonneg _) (by positivity)) (norm_nonneg _)

private lemma twice_proxy (N : ℕ) (x : ℝ) :
    2 * sharpSum N (proxy N) x = SΛ N x := by
  rw [SΛ, sharpSum, sharpSum, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [proxy, ite_eq_left (mem_Icc.mp hn).2, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

private lemma twice_sub {H : ℕ} (hH : 0 < H) {W : ℕ → ℝ} (hw : Function.Periodic W H)
    (N d : ℕ) (b : Bool) (x u : ℝ) :
    twice N W b (x+u) - moved H (len N) W b d x u * kernel N u =
      ∑ j ∈ range H, wCoeff H W j * (mult b (len N) (x+u) * z (len N) (x+(j:ℝ)/H+u)) *
        res H N d x j u := by
  rw [twice, wave_eq hH hw (proxy_small N), moved, sum_mul, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [res, ← twice_proxy, add_right_comm x u]
  ring

theorem res_bound {H : ℕ} (hH : 0 < H) {W : ℕ → ℝ} (hw : Function.Periodic W H)
    (N d : ℕ) (b : Bool) (x u : ℝ) :
    ‖twice N W b (x+u) - moved H (len N) W b d x u * kernel N u‖^2 ≤
      4 * H * budget H W ^ 2 * ∑ j ∈ range H, ‖res H N d x j u‖^2 := by
  rw [twice_sub hH hw]
  let e (j : ℕ) := ‖res H N d x j u‖
  have hCS : (∑ j ∈ range H, e j)^2 ≤ (H:ℝ) * ∑ j ∈ range H, e j ^ 2 := by
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_range] using
      sum_mul_sq_le_sq_mul_sq (range H) (fun _ => (1:ℝ)) e
  calc
    _ ≤ (∑ j ∈ range H, budget H W * 2 * e j)^2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)) 2
      rw [norm_mul, norm_mul, norm_mul]
      have hwj : ‖wCoeff H W j‖ ≤ budget H W :=
        single_le_sum (f := fun k => ‖wCoeff H W k‖) (fun _ _ => norm_nonneg _) hj
      exact mul_le_mul_of_nonneg_right (mul_le_mul hwj
        ((mul_le_of_le_one_right (norm_nonneg _) (z_bound _ _)).trans (mult_le _ _ _))
        (by positivity) (budget_nonneg H W)) (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum, mul_pow]
      refine (mul_le_mul_of_nonneg_left hCS (sq_nonneg _)).trans_eq ?_
      unfold e
      ring

end
end Lin2.Pole

end

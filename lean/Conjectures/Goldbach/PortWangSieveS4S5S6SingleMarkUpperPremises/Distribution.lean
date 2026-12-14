import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Selection
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Sieve
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Geometry
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Movement
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.UpperWeights
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.ArithmeticSums
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MixedMoment
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Allocation
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Mass
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Factorization
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Ordinary

section

/-! Each cell has a separate coefficient sequence, but the error is
uniform over the cell and all acceptable weights. The progression identity
and dyadic scale use FIGold.UpperBlock (Apache-2.0). -/
noncomputable section
namespace WangS4.Progressions
open Finset Filter WangSieve Goldbach.Dyadic2k.HighModulus
open Dyadic2k.RI hiding progressionError DirichletGRH
open FIGold (smallMods largeMods upperT upperSum)
open private FIGold.upper_split_error from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.UpperWeights

variable {η : ℝ} {k N : ℕ} {aU : ArithmeticFunction ℝ}

theorem tau_bound {w : ArithmeticFunction ℝ} {j J : ℕ} (hj : j ≤ J)
    (h : ∀ d, |w d| ≤ (d.divisors.card : ℝ)^j) (d : ℕ) :
    |w d| ≤ ((J:ℝ)+1) * (d.divisors.card : ℝ)^J := by
  by_cases hd : d = 0
  · subst d
    simp only [ArithmeticFunction.map_zero, abs_zero]
    positivity
  have hc : (1:ℝ) ≤ d.divisors.card := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hd⟩
  exact (h d).trans ((pow_le_pow_right₀ hc hj).trans
    (le_mul_of_one_le_left (by positivity) (by simp)))

theorem progression {w : ArithmeticFunction ℝ} (hs : Supported (WangS4.totalLevel k) w)
    (hc : ∀ d, w d ≠ 0 → Nat.Coprime N d) :
    upperSum N w = (N:ℝ) * oddTotientMass (WangS4.totalLevel k) w +
      (weightedError (smallMods k N) w (progressionError N) +
        weightedError (largeMods k N) w (progressionError N)) := by
  have hsup : ∀ d, w d ≠ 0 → Odd d ∧ d ≤ WangS4.totalLevel k :=
    fun d hd => Classical.byContradiction fun hn => hd (hs d hn)
  have hD : WangS4.totalLevel k ≤ upperT k :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (dyadic_one k) (by norm_num))
  have ht : weightedError (oddModuli (WangS4.totalLevel k)) w (progressionError N) =
      weightedError (oddModuli (upperT k)) w (progressionError N) := by
    unfold weightedError
    apply sum_subset
    · exact filter_subset_filter Odd (Icc_subset_Icc le_rfl hD)
    · intro d hd hn
      have hz : w d = 0 := by
        by_contra hne
        exact hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,
          (hsup d hne).2⟩, (hsup d hne).1⟩)
      rw [hz,zero_mul]
  rw [← FIGold.upper_split_error k N _ hc, ← ht]
  exact FIGold.upper_expansion N _ _ hsup

theorem dyadic_scale (hN : 1 < N) (hl : 2^k ≤ 2*N) (hu : N ≤ 2^k) :
    scale k ≤ 4 * base N := by
  have hn : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have h := mul_le_mul_of_nonneg_right (sing_half N) (Nat.cast_nonneg N (α := ℝ))
  refine (FIGold.upper_scale_le hN hl hu).trans ?_
  unfold base
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [h]) hn.le


def SmallDivisors (w : ArithmeticFunction ℝ) : Prop :=
  ∃ j : ℕ, j ≤ 3 ∧ ∀ r, |w r| ≤ (r.divisors.card : ℝ)^j

theorem three_factors (hs : Seed η N aU) (x y : ℝ)
    {f : ArithmeticFunction ℝ} (hf : ∀ r, |f r| ≤ 1) :
    SmallDivisors (markWeight N x y * (aU * f)) := by
  refine ⟨2,by decide,convolution_abs_le_divisors_pow (J := 0) (K := 1)
    (fun r => by simpa only [pow_zero] using markWeight_bound N x y r) ?_⟩
  exact convolution_abs_le_divisors_pow (J := 0) (K := 0)
    (fun r => by simpa only [pow_zero] using hs.bounded r)
    (fun r => by simpa only [pow_zero] using hf r)

theorem four_factors (hs : Seed η N aU) (x y : ℝ) (k : ℕ) :
    SmallDivisors (restoreWeight η x y k N aU) := by
  unfold restoreWeight restore
  refine ⟨3,by decide,convolution_abs_le_divisors_pow (J := 0) (K := 2)
    (fun r => by simpa only [pow_zero] using markWeight_bound N x y r) ?_⟩
  refine convolution_abs_le_divisors_pow (J := 0) (K := 1)
    (fun r => by simpa only [pow_zero] using hs.bounded r) ?_
  refine convolution_abs_le_divisors_pow (J := 0) (K := 0) ?_ ?_
  · intro n
    rw [pow_zero]
    exact marked_bounded (fun _ hp => band_info hp) n
  · intro n
    rw [pow_zero]
    exact rosserArithmeticWeight_abs_le_one _ _ _ _

def cap (k N : ℕ) (w : ArithmeticFunction ℝ) : ℝ :=
  (N:ℝ) * oddTotientMass (WangS4.totalLevel k) w + 1/100000000 * base N

def UniformAt (J k : ℕ) : Prop :=
  ∀ N : ℕ, Even N → 2^k ≤ 2*N → N ≤ 2^k →
    ∀ w : ArithmeticFunction ℝ, Supported (WangS4.totalLevel k) w →
      (∀ r, w r ≠ 0 → Nat.Coprime N r) → SmallDivisors w →
      WangS1.FlexSplit J k (↑w : ℕ → ℝ) → upperSum N w ≤ cap k N w

theorem eventual_uniform (hgrh : DirichletGRH) (high : WangS1.WindowHigh) (J : ℕ) :
    ∀ᶠ k : ℕ in atTop, UniformAt J k := by
  have he : (0:ℝ) < 1/1000000000 := by norm_num
  filter_upwards [FIGold.low_estimate hgrh 3 _ he,
    high hgrh (J+J+4) _ he, eventually_ge_atTop 200] with k hlo hhi hk
  intro N heven hl hu w hsup hc ht hf
  have hN : 1 < N := by
    have h : 4 ≤ (2:ℕ)^k := by
      exact (show 4 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  obtain ⟨j,hj,hb⟩ := ht
  have hl' := hlo N heven hl hu w (fun r _ => tau_bound hj hb r)
  have hh' := hhi N heven hl hu w ⟨(fun r _ => tau_bound (by omega : j ≤ J+J+4) hb r),
    hf.window hk⟩
  rw [progression hsup hc, cap]
  linarith only [dyadic_scale hN hl hu, (abs_le.mp hl').2, (abs_le.mp hh').2,
    base_pos universal_half hN]

end WangS4.Progressions

end
end

section

/-! The same distribution estimate applies to all 175 cells as well as
to both unpruned endpoint intervals. The level of the ordinary sieve is
rounded down, so no additional factor is needed at the endpoints. -/

noncomputable section
namespace WangS4.Progressions
open Finset Filter WangSieve Goldbach.Dyadic2k.HighModulus
open Dyadic2k.RI hiding progressionError DirichletGRH
open FIGold (upperSum)

def Applies (k N : ℕ) (w : ArithmeticFunction ℝ) : Prop := upperSum N w ≤ cap k N w

structure Estimates (η : ℝ) (k N : ℕ) (aU : ArithmeticFunction ℝ) : Prop where
  fourth : ∀ j < 175, Applies k N (selectedWeight η (a j) (b j) (d j) k N aU) ∧
    Applies k N (restoreWeight η (a j) (b j) k N aU)
  fifth : Applies k N (upperWeight η (1/4) (57/224) (265/1000) N aU)
  sixth : Applies k N (upperWeight η (57/224) (29/100) (2298/10000) N aU)

variable {k N : ℕ} {η : ℝ}

theorem mark_limit (N : ℕ) (x y : ℝ) (n : ℕ) (hn : markWeight N x y n ≠ 0) :
    (n:ℝ) ≤ (N:ℝ)^y := (mem_marks.mp (markWeight_mem hn)).2.2.2.2.2.le

theorem eventual_estimates (hgrh : DirichletGRH) (hη : η < 1/100000)
    (hsp : Splittings η) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Even N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ aU : ArithmeticFunction ℝ, Seed η N aU → Estimates η k N aU := by
  obtain ⟨J,_,hsplit⟩ := hsp
  have hreach : ∀ᶠ N : ℕ in atTop, 2 ≤ ⌊(N:ℝ)^upperExp⌋₊ :=
    (floor_power_tendsto (by norm_num [upperExp] : 0 < upperExp)).eventually_ge_atTop 2
  filter_upwards [hsplit, eventual_uniform hgrh WangS1.Pay.high J,
    eventually_on_block hreach, eventually_ge_atTop 200] with k hsp' ht he hk
  intro N hEven hl hu seed hs
  have hn : 2 ≤ N := by
    have h : 4 ≤ (2:ℕ)^k := by
      exact (show 4 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have hN : 1 ≤ N := by omega
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hsmall : ∀ n, smallLevel N < n → seed n = 0 :=
    fun n h => hs.support n (fun h' => h.not_ge h'.2)
  have hsplit' := hsp' N hn hl hu (largeQ η N) (Subset.refl _) seed hsmall hs.bounded
  have htest := ht N hEven hl hu
  have hη' : η ≤ 9/100 := by linarith
  have hr (x : ℝ) (h : upperExp ≤ x) : 2 ≤ ⌊(N:ℝ)^x⌋₊ :=
    (he N hl).trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hNR h))
  have hordinary (x y z : ℝ) (hy : 1/4 ≤ y) (hy' : y ≤ 29/100)
      (hz : upperExp ≤ z) (hyz : y + z ≤ 52/100) :
      Applies k N (upperWeight η x y z N seed) := by
    have hp := hsplit' y (by linarith) hy' (markWeight N x y)
      (mark_limit N x y) (markWeight_bound N x y)
    apply htest
    · exact Ordinary.upper_support hs hu (by linarith) (by unfold upperExp at hz; linarith)
        (by linarith)
    · exact fun _ h => upper_coprime hs hη' hN h
    · exact three_factors hs x y (rosserArithmeticWeight_abs_le_one _ _ _)
    · apply hp.2.1 _ (hr z hz) _ hy
      exact (Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le hNR (by linarith))
  refine ⟨?_,hordinary _ _ _ (by norm_num) (by norm_num) (by norm_num [upperExp]) (by norm_num),
    hordinary _ _ _ (by norm_num) (by norm_num) (by norm_num [upperExp]) (by norm_num)⟩
  intro j hj
  obtain ⟨h₁,h₂,h₃⟩ := interval_bounds hj
  have hd := (d_bounds hj).1
  have hp := hsplit' (b j) (by linarith) (by linarith) (markWeight N (a j) (b j))
    (mark_limit _ _ _) (markWeight_bound _ _ _)
  constructor
  · apply htest
    · exact selected_support hs hu (by linarith) (by linarith) (bd j).le
    · exact fun _ h => selected_coprime hs hη' hN h
    · exact three_factors hs _ _ (goodUpper_abs_le_one _ _ _)
    · exact hp.1 _ (hr _ (by unfold upperExp; linarith : upperExp ≤ d j))
        (Nat.floor_le (by positivity)) h₃
  · apply htest
    · exact restore_support hs (by omega) hu (by linarith)
    · exact fun _ h => restore_coprime hs hη' hN h
    · exact four_factors hs _ _ _
    · exact hp.2.2 _ (he N hl) (Nat.floor_le (by positivity)) h₃ _ (Subset.refl _)

end WangS4.Progressions

end
end

section

/-! Apply the uniform bound in every grid cell and absorb the entire
sum of distribution errors before passing back to prime counts. -/
noncomputable section
namespace WangS4
open Finset Filter WangSieve Dyadic2k.RI
open Progressions (Estimates Applies cap)
open FIGold (upperSum)

private theorem sum_caps {k N : ℕ} {w : ℕ → ArithmeticFunction ℝ} {c : ℝ}
    (ha : ∀ j < 175, Applies k N (w j))
    (hm : (∑ j ∈ range 175, (N:ℝ) * oddTotientMass (WangS4.totalLevel k) (w j)) ≤
        c * base N) :
    (∑ j ∈ range 175, upperSum N (w j)) ≤
      c * base N + 175 * (1/100000000 * base N) := by
  refine (sum_le_sum (s := range 175) fun j hj =>
    (show upperSum N (w j) ≤ cap k N (w j) from ha j (mem_range.mp hj))).trans ?_
  simp only [cap,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
  exact add_le_add_left hm _

theorem single_mark_counts (hgrh : Goldbach.Dyadic2k.HighModulus.DirichletGRH) :
    CountBounds := by
  obtain ⟨e₁,he₁,hs⟩ := selected_bound
  obtain ⟨e₂,he₂,hr⟩ := restore_bound
  let e := min e₁ e₂
  have he : 0 < e := lt_min he₁ he₂
  obtain ⟨η,hη,hη',hseed⟩ := exists_seed_pair he
  have hmain := hs e he (min_le_left _ _) η hη hη'
  have hrestore := hr e he (min_le_right _ _) η hη hη'
  have hdist := Progressions.eventual_estimates hgrh hη' (mark_splits hη)
  apply eventually_of_block
  filter_upwards [eventually_ge_atTop 1000, eventually_on_block hseed,
    eventually_on_block hmain, hrestore, hdist, eventually_on_block eventually_pointwise,
    eventually_on_block (eventually_gt_atTop 1)] with k hk hs' ha hb hc hd hn N hl hu hEven
  obtain ⟨aL,aU,hpair⟩ := hs' N hl
  have hSel := ha N hl k hu aL aU hpair
  have hFix := hb N hl hu aL aU hpair
  have hAP := hc N hEven hl hu aU hpair.upper
  obtain ⟨h₄,h₅,h₆⟩ := hd N hl k hk hu η e hη' aL aU hpair
  have hpos := base_pos universal_half (hn N hl)
  refine ⟨?_,?_,?_⟩
  · rw [targetSum_grid]
    refine (sum_le_sum (fun j hj => h₄ j (mem_range.mp hj))).trans ?_
    rw [sum_add_distrib]
    have hf := sum_caps (w := fun j => selectedWeight η (a j) (b j) (d j) k N aU)
      (k := k) (fun j hj => (hAP.fourth j hj).1) hSel.fourth
    have hR := sum_caps (w := fun j => restoreWeight η (a j) (b j) k N aU)
      (k := k) (fun j hj => (hAP.fourth j hj).2) hFix
    exact (add_le_add hf hR).trans (by linarith only [hpos])
  · refine (h₅.trans hAP.fifth).trans ?_
    unfold cap
    linarith only [hSel.fifth,hpos]
  · refine (h₆.trans hAP.sixth).trans ?_
    unfold cap
    linarith only [hSel.sixth,hpos]

end WangS4

end
end

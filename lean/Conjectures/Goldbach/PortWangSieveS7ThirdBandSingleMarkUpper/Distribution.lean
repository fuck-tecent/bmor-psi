import Conjectures.Goldbach.PortWangSieveS7ThirdBandSingleMarkUpper.Marked
import Conjectures.Goldbach.PortWangSieveS7ThirdBandSingleMarkUpper.Rate
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Boxes.Error
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Boxes.Estimate
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Sieve.Weights

/- Progression and error budgets adapted from
PortWangSieveS4S5S6SingleMarkUpperPremises.Distribution and
WeakChenLi2026S1SieveLower.Sieve.Weights (Goldbach-Proofs, Apache-2.0). -/
noncomputable section
namespace WangS7.Progressions
open Finset Filter WangSieve Goldbach.Dyadic2k.HighModulus
open Dyadic2k.RI hiding progressionError DirichletGRH

open FIGold (smallMods upperSum)
open WeakChenS1.Wang (largeMods)
open private WeakChenS1.Wang.AP.split_error from Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Sieve.Weights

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

theorem progression {w : ArithmeticFunction ℝ} (hs : Supported (WangS7.totalLevel k) w)
    (hc : ∀ d, w d ≠ 0 → Nat.Coprime N d) :
    upperSum N w = (N:ℝ) * oddTotientMass (WangS7.totalLevel k) w +
      (weightedError (smallMods k N) w (progressionError N) +
        weightedError (largeMods k N) w (progressionError N)) := by

  rw [← WeakChenS1.Wang.AP.split_error k N _ hc]
  exact FIGold.upper_expansion N _ _ (fun d hd => Classical.byContradiction fun hn => hd (hs d hn))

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

def cap (k N : ℕ) (w : ArithmeticFunction ℝ) : ℝ :=
  (N:ℝ) * oddTotientMass (WangS7.totalLevel k) w + 1/100000000 * base N

def UniformAt (J k : ℕ) : Prop :=
  ∀ N : ℕ, Even N → 2^k ≤ 2*N → N ≤ 2^k →
    ∀ w : ArithmeticFunction ℝ, Supported (WangS7.totalLevel k) w →
      (∀ r, w r ≠ 0 → Nat.Coprime N r) → SmallDivisors w →
      WangS1.RawSplit565 J k (↑w : ℕ → ℝ) → upperSum N w ≤ cap k N w

theorem eventual_uniform (hgrh : DirichletGRH) (high : WangS1.WindowHigh565) (J : ℕ) :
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
  change |weightedError (largeMods k N) w (progressionError N)| ≤ 1/1000000000 * scale k at hh'
  rw [progression hsup hc, cap]
  linarith only [dyadic_scale hN hl hu, (abs_le.mp hl').2, (abs_le.mp hh').2,
    base_pos universal_half hN]

def Applies (k N : ℕ) (w : ArithmeticFunction ℝ) : Prop := upperSum N w ≤ cap k N w

end WangS7.Progressions
end

noncomputable section
namespace WangS7
open Finset Filter WangSieve Dyadic2k.RI
open Progressions (Applies cap)
open FIGold (upperSum)

private theorem sum_caps {k N : ℕ} {w : ℕ → ArithmeticFunction ℝ} {c : ℝ}
    (ha : ∀ j < 125, Applies k N (w j))
    (hm : (∑ j ∈ range 125, (N:ℝ) * oddTotientMass (WangS7.totalLevel k) (w j)) ≤
        c * base N) :
    (∑ j ∈ range 125, upperSum N (w j)) ≤
      c * base N + 125 * (1/100000000 * base N) := by
  refine (sum_le_sum (s := range 125) fun j hj =>
    (show upperSum N (w j) ≤ cap k N (w j) from ha j (mem_range.mp hj))).trans ?_
  simp only [cap,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
  exact add_le_add_left hm _


theorem single_mark_counts (hgrh : Goldbach.Dyadic2k.HighModulus.DirichletGRH)
    (hin : WeakChenS1.Geo.SingleInput) :
    ∀ᶠ N : ℕ in atTop, Even N →
      targetSum N (25/128) (29/125) ≤ 22074/10000 * base N := by
  have hh := WangS1.distribution_of_good565
    (WangS1.Pay565.good (WeakChenS1.Geo.complete_of_single hin))
  obtain ⟨e,he,ht⟩ := ordinary_bound
  obtain ⟨η,hη,hη',hseed⟩ := exists_seed_pair he
  have hη'' : η ≤ 9/100 := by linarith
  obtain ⟨J,_,hsp⟩ := window_data hη hη''
  have hmain := ht e he le_rfl η hη hη'
  have hready := Point.level_ready (by norm_num : (0:ℝ) ≤ 9/100)
    (by norm_num : (9:ℝ)/100 < 33/100)
  apply eventually_of_block
  filter_upwards [eventually_on_block hseed, eventually_on_block hmain,
    Progressions.eventual_uniform hgrh hh J, hsp, eventually_on_block hready,
    eventually_on_block (eventually_gt_atTop 1)] with k hseed' hmass hup hsp' hr hn N hl hu hEven
  obtain ⟨aL,aU,hpair⟩ := hseed' N hl
  have hm := hmass N hl k hu aL aU hpair
  have hN : 1 < N := hn N hl
  have hap := hsp' N hN hl hu aU hpair.upper
  have hc (j : ℕ) (hj : j < 125) :
      Applies k N (upperWeight η (a j) (b j) (d j) N aU) := by
    obtain ⟨hx,hy,hz⟩ := interval_bounds hj
    apply hup N hEven hl hu
    · exact Ordinary.upper_support hpair.upper hu (by linarith)
        (by linarith [(d_bounds hj).1]) (bd j).le
    · exact fun _ h => marked_coprime hN.le hpair.upper hη'' h
    · exact Progressions.three_factors hpair.upper _ _ (rosserArithmeticWeight_abs_le_one _ _ _)
    · exact hap j hj
  have hp (j : ℕ) (hj : j ∈ range 125) :
      targetSum N (a j) (b j) ≤ upperSum N (upperWeight η (a j) (b j) (d j) N aU) := by
    obtain ⟨h2,hcut⟩ := hr N hl η (d j) (d_bounds (mem_range.mp hj)).1
    exact Point.ordinary hN hη'' hpair (by linarith [(interval_bounds (mem_range.mp hj)).1]) h2 hcut
  rw [targetSum_grid]
  refine (sum_le_sum hp).trans ((sum_caps (w := fun j => upperWeight η (a j) (b j) (d j) N aU)
    hc hm.seventh).trans ?_)
  linarith only [base_pos universal_half hN]

end WangS7
end

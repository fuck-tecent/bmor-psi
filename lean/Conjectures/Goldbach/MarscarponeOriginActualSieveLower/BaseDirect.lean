import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.BaseEvaluation

-- Adapted from the Goldbach community proof Greaves1982WeightedSieveRoughP2Goldbach.
namespace OriginSieve
open Finset Filter MeasureTheory intervalIntegral
open BuchstabSwitching ChenCore BjsBridge ChenMertens SieveDirect
open scoped BigOperators Classical Topology
noncomputable section


def marks (N : ℕ) := primeBinCoprime N 1 αg (1/3)
def sift (N : ℕ) := siftPrimes N 1 ((N : ℝ) ^ αg)
def score (I : Finset ℕ) (N : ℕ) :=
  sieveCount I (fun _ => 1) (sift N) - 1/2 *
    ∑ q ∈ marks N, sieveCount (I.filter (fun m => q ∣ m)) (fun _ => 1) (sift N)
def total (I : Finset ℕ) (X : ℝ) (N : ℕ) :=
  ∑ m ∈ moduli N, |discrepancy I X m|

lemma mark_prime {N p : ℕ} (hp : p ∈ marks N) : p.Prime :=
  (mem_primeBin_iff.mp (mem_filter.mp hp).1).1

lemma all_errors (I : Finset ℕ) (X : ℝ) (N : ℕ) :
    gRemSum I X N 1 + 1/2 * ∑ q ∈ marks N, gRemSum I X N q ≤ total I X N := by
  let F : Finset ℕ → ℝ := fun t =>
    ∑ m ∈ (moduli N).filter (fun m => tag N m = t), |discrepancy I X m|
  have hf : ∀ t, 0 ≤ F t := fun _ => sum_nonneg fun _ _ => abs_nonneg _
  have hj : Set.InjOn Nat.primeFactors (marks N) := by
    intro a ha b hb he
    rw [(mark_prime ha).primeFactors, (mark_prime hb).primeFactors] at he
    simpa using he
  have hno : Nat.primeFactors 1 ∉ (marks N).image Nat.primeFactors := by
    intro h
    obtain ⟨p,hp,he⟩ := mem_image.mp h
    simp [(mark_prime hp).primeFactors] at he
  have h : ∑ t ∈ insert (Nat.primeFactors 1) ((marks N).image Nat.primeFactors), F t ≤ total I X N :=
    sum_fiberwise_le_sum_of_sum_fiber_nonneg (s := moduli N) (g := tag N)
      (f := fun m => |discrepancy I X m|) (fun y _ => hf y)
  rw [sum_insert hno, sum_image hj] at h
  exact le_trans (add_le_add le_rfl (mul_le_of_le_one_left (sum_nonneg fun _ _ => hf _) (by norm_num))) h

def margin (δ : ℝ) :=
  gKernel true θg - 2 * δ -
    ∫ u in αg..(1/3 : ℝ), (1/u) * ((gKernel false (θg - u) + δ) / 2)

set_option maxHeartbeats 800000 in
theorem direct {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (I : Finset ℕ) (X : ℝ), 0 ≤ X →
      margin δ * scale N X ≤ score I N + total I X N := by
  obtain ⟨N_l, _, hLow⟩ := greaves_sieve_eval true hδ
  obtain ⟨N_s, _, hSieve⟩ := greaves_sieve_eval false hδ
  let G : ℝ → ℝ → ℝ := fun _ u => (gKernel false (θg - u) + δ) / 2
  have hG_cont : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2)
      ({(0 : ℝ)} ×ˢ Set.Icc (αg : ℝ) (1 / 3 : ℝ)) := by
    have h1 : ContinuousOn (fun u : ℝ => gKernel false (θg - u)) (Set.Icc (αg) (1 / 3)) :=
      (gKernel_continuousOn_Ioi false).comp (continuousOn_const.sub continuousOn_id)
        fun u hu => by unfold θg; simp; linarith [hu.2]
    exact (((h1.add continuousOn_const).div_const 2).comp continuousOn_snd fun p hp => hp.2)
  obtain ⟨N_m, hMert⟩ := primeBin_weighted_sum_uniform (a := αg) (b := 1 / 3)
    (by unfold αg; norm_num) (by unfold αg; norm_num) isCompact_singleton hG_cont 0 δ hδ

  filter_upwards [eventually_ge_atTop N_l, eventually_ge_atTop N_s,
    eventually_ge_atTop N_m, eventually_ge_atTop 4] with N hNl hNs hNm hN
  intro hEven I X hX
  have hscale : 0 ≤ scale N X :=
    div_nonneg (mul_nonneg (singularFactor_pos N 1).le hX) (Real.log_natCast_nonneg _)
  have hl := hLow N 1 I X hX (by simp) hNl hEven le_rfl (Nat.coprime_one_right _)
    (fun p hp => (mem_filter.mp hp).2.1.not_dvd_one) (by simp [θg,αg]; norm_num) (by simp)
  simp only [↓reduceIte, Nat.cast_one, Real.log_one, zero_div, sub_zero, Nat.totient_one,
    div_one, one_dvd, filter_true] at hl
  have hq_bound : ∀ q ∈ primeBinCoprime N 1 (αg) (1 / 3),
      sieveCount (I.filter (fun m => q ∣ m)) (fun _ => (1 : ℝ))
        (siftPrimes N 1 ((N : ℝ) ^ αg)) ≤
      (gKernel false (θg - Real.log (q : ℝ) / Real.log (N : ℝ)) + δ) *
        scale N X / ((q : ℝ) - 1) + gRemSum I X N q := by
    intro q hq
    rcases mem_filter.mp hq with ⟨hqBin, hqndvd⟩
    have hqndvdN : ¬ q ∣ N := by simpa using hqndvd
    obtain ⟨hqP, hq_lo, hq_hi⟩ := mem_primeBin_iff.mp hqBin
    have hcopNq : Nat.Coprime N q := (hqP.coprime_iff_not_dvd.mpr hqndvdN).symm
    have hq_sift : ∀ p ∈ siftPrimes N 1 ((N : ℝ) ^ αg), ¬ p ∣ q := fun p hp hdiv => by
      have hpP : p.Prime := (mem_filter.mp hp).2.1
      have hplt : (p : ℝ) < (N : ℝ) ^ αg := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hp).1)
      rcases (Nat.dvd_prime hqP).mp hdiv with hp1 | rfl
      · have := hpP.two_le; omega
      · exact hplt.not_ge hq_lo
    have hlog_mem := log_div_log_mem_Ico_of_mem_primeBin (by omega : 2 ≤ N) hqBin
    have hrem_lo : αg + 1 / 100 ≤ θg - Real.log (q : ℝ) / Real.log (N : ℝ) := by
      unfold αg θg; unfold αg at hlog_mem; linarith [hlog_mem.2]
    have hrem_hi : θg - Real.log (q : ℝ) / Real.log (N : ℝ) ≤ θg := by
      unfold αg at hlog_mem; linarith [hlog_mem.1]
    have hS := hSieve N q I X hX (by simpa [hqP.primeFactors] using hq_lo) hNs hEven hqP.one_le hcopNq hq_sift hrem_lo hrem_hi
    simp only [Bool.false_eq_true, ↓reduceIte] at hS
    have htot : (q.totient : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.totient_prime hqP, Nat.cast_sub hqP.one_le, Nat.cast_one]
    rwa [htot] at hS
  have hsum_q :
      (1 / 2 : ℝ) * (∑ q ∈ primeBinCoprime N 1 (αg) (1 / 3),
        sieveCount (I.filter (fun m => q ∣ m)) (fun _ => (1 : ℝ))
          (siftPrimes N 1 ((N : ℝ) ^ αg))) ≤
      (∑ q ∈ primeBinCoprime N 1 (αg) (1 / 3),
        (1 / ((q : ℝ) - 1)) * G 0 (Real.log (q : ℝ) / Real.log (N : ℝ))) * scale N X +
      (1 / 2 : ℝ) * (∑ q ∈ primeBinCoprime N 1 (αg) (1 / 3), gRemSum I X N q) := by
    have h1 := Finset.sum_le_sum hq_bound
    rw [Finset.sum_add_distrib] at h1
    have hrew : (1 / 2 : ℝ) * (∑ q ∈ primeBinCoprime N 1 (αg) (1 / 3),
        (gKernel false (θg - Real.log (q : ℝ) / Real.log (N : ℝ)) + δ) *
          scale N X / ((q : ℝ) - 1)) =
        (∑ q ∈ primeBinCoprime N 1 (αg) (1 / 3),
          (1 / ((q : ℝ) - 1)) * G 0 (Real.log (q : ℝ) / Real.log (N : ℝ))) * scale N X := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp [G]; ring
    linarith
  have hMert_N := (hMert N 1 ∅ 0 (Set.mem_singleton 0) hNm le_rfl (by omega) (by simp)).2
  simp only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true] at hMert_N

  have hu := mul_le_mul_of_nonneg_right (abs_le.mp hMert_N).2 hscale
  have hr := all_errors I X N
  unfold marks at hr
  unfold margin score marks sift
  dsimp only [G] at hu hsum_q
  linarith only [hl,hu,hr,hsum_q]

end
end OriginSieve

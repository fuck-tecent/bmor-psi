import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.MarkLabel
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutReady

/-! Dyadic frame and exclusion of small primes. Adapted from the Goldbach-Proofs
contributors' PortWangSieveSbbSameBandPairLowerPremise.MarkData (Apache-2.0),
based on WeakChenLi2026S2SieveLower/CutReady.lean at
af9cab63c3166acd61386b8627e2019becb05e4d and logtrusoul's
RoughSemiprimeJointTenth/SieveWeights.lean at
535756d182695a46dcc52db63def774131db933d (Apache-2.0). -/

open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (block_half rough_cut)
namespace PM.Mark
variable {c : Cell} {k N : ℕ} {η : ℝ}

private lemma band_cap (hu : N ≤ 2^k) {p : ℕ} (hp : p ∈ band η (9/100) N) :
    (p:ℝ) ≤ (2^k:ℝ)^(0.09:ℝ) := by
  rw [show (0.09:ℝ) = 9/100 by norm_num]
  exact (band_mem.mp hp).2.2.2.2.trans
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num))

private lemma frame (hc : c.Valid) (hu : N ≤ 2^k) (hd : 2 ≤ c.level N) :
    Wang2.Sort.Frame c.R k (c.level N) (band η (9/100) N) := by
  have hm : (N:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hu
  have ht : (1:ℝ) ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hD : (c.level N:ℝ) ≤ (2^k:ℝ)^c.d :=
    (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^c.d)).trans
      (Real.rpow_le_rpow (by positivity) hm (by linarith [hc.dpos]))
  have hs {a : ℝ} (ha : a ≤ 1) : (2^k:ℝ)^a ≤ ((2^k : ℕ) : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le ht ha).trans_eq (by simp)
  have hdR : c.d ≤ c.R - 1/100000 := by unfold Cell.d Cell.R; linarith
  have hd1 : c.d ≤ 1 := by
    unfold Cell.d
    linarith [hc.hhi,hc.slo,hc.st,hc.sS,hc.tT]
  exact ⟨hd,hD.trans (Real.rpow_le_rpow_of_exponent_le ht hdR),
    Nat.cast_le.mp (hD.trans (hs hd1)),fun _ h => (band_mem.mp h).1,
    fun _ h => (band_cap hu h).trans (Real.rpow_le_rpow_of_exponent_le ht (by norm_num)),
    fun _ h => Nat.cast_le.mp ((band_cap hu h).trans (hs (by norm_num)))⟩

private lemma separated {C : Finset ℕ} {a b : ℝ} (hn : 2 ≤ N) (ha : 0.09 < a)
    (hC : ∀ p ∈ C, p ∈ WangS4.marks N a b) :
    Disjoint C (band η (9/100) N) := by
  refine disjoint_left.mpr fun p hp hp' => ?_
  have h1 : (1:ℝ) < N := by exact_mod_cast hn
  have hh := Real.rpow_lt_rpow_of_exponent_lt h1 (by linarith : (9/100:ℝ) < a)
  exact (not_le_of_gt hh) ((WangS4.mem_marks.mp (hC p hp)).2.2.2.2.1.trans
    (band_mem.mp hp').2.2.2.2)

theorem data_eventually {c : Cell} (hc : c.Valid) (hη : 0 < η) (hη' : η ≤ 1/10^10) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ (s t : ℝ) (A B : Finset ℕ),
      c.s ≤ s → s ≤ c.S + 0.000001 → c.t ≤ t → t ≤ c.T + 0.000001 → s ≤ t →
      (∀ p ∈ A, p ∈ c.left N ∧ up k p = s) →
      (∀ p ∈ B, p ∈ c.right N ∧ up k p = t) →
      Disjoint A B →
      Data c k (c.level N) s t A B (band η (9/100) N) := by
  have hd := (floor_power_tendsto (by linarith [hc.dpos] : 0 < c.d)).eventually_ge_atTop 2
  filter_upwards [rough_cut (half_pos hη),eventually_on_block hd] with
    k hr hd' N hn hl hu s t A B hs hS ht hT hst hA hB hab
  have hN : (1:ℝ) < N := by exact_mod_cast hn
  have hmark {a b : ℝ} (ha : 0.09 < a) {p : ℕ} (hp : p ∈ WangS4.marks N a b) :
      (N:ℝ)^η < p :=
    (Real.rpow_lt_rpow_of_exponent_lt hN (by linarith : η < a)).trans_le
      (WangS4.mem_marks.mp hp).2.2.2.2.1
  have ht₀ := hc.slo.trans_le hc.st
  refine ⟨hc,frame hc hu (hd' N hl),fun _ hp => band_cap hu hp,?_,hs,hS,ht,hT,hst,
    fun p hp => ⟨(WangS4.mem_marks.mp (hA p hp).1).2.1, (hA p hp).2⟩,
    fun p hp => ⟨(WangS4.mem_marks.mp (hB p hp).1).2.1, (hB p hp).2⟩,
    hab,separated hn hc.slo (b := c.S) (fun p hp => (hA p hp).1),
    separated hn ht₀ (b := c.T) (fun p hp => (hB p hp).1)⟩
  intro p hp he
  have h : (N:ℝ)^η < p := by
    rcases mem_union.mp hp with hp|hp
    · rcases mem_union.mp hp with hp|hp
      · exact hmark hc.slo (b := c.S) (hA p hp).1
      · exact hmark ht₀ (b := c.T) (hB p hp).1
    · exact (band_mem.mp hp).2.2.2.1
  have hx := (block_half hn hl hη.le).trans_lt h
  exact (hr.trans_lt hx).not_ge (Nat.cast_le.mpr (Nat.mem_primesLE.mp he).1)

end PM.Mark

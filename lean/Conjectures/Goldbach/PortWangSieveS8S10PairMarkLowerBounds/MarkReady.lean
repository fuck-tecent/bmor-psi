import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.MarkData
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.MarkCap
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.MarkCombine

/-! Splitting the marked lower sieve into two ranges.
Adapted from PortWangSieveSbbSameBandPairLowerPremise.MarkReady (Apache-2.0).
Seed bounds adapted from WeakChenLi2026S2SieveLower/CutReady.lean at
goldbach-proofs af9cab63c3166acd61386b8627e2019becb05e4d (Apache-2.0). -/

open Finset Filter WangSieve Dyadic2k.RI
open WangS1.Split (Bounded Length liftSeed)
namespace PM.Mark

theorem both_ready {c : Cell} (hc : c.Valid) (hd : CanPack c) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/10^10) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N →
      2^k ≤ 2*N → N ≤ 2^k →
      ∀ (s t : ℝ) (A B : Finset ℕ) (seed : ArithmeticFunction ℝ),
      c.s ≤ s → s ≤ c.S + 0.000001 → c.t ≤ t → t ≤ c.T + 0.000001 → s ≤ t →
      (∀ p ∈ A, p ∈ c.left N ∧ up k p = s) →
      (∀ p ∈ B, p ∈ c.right N ∧ up k p = t) →
      Disjoint A B → WangSieve.Seed η N seed →
      let D := c.level N
      let P := band η (9/100) N
      let whi := line c true k D s t A B P seed
      let wlo := line c false k D s t A B P seed
      BB.Pack.Ready k N J whi ∧ Wang2.Pack.Unit N wlo ∧ Wang2.Pack.Small 1 wlo ∧
        Wang2.Pack.Capped (2^k) 0.49501 wlo := by
  obtain ⟨J,hJ,hr⟩ := combine hd η hη
  refine ⟨J,hJ,?_⟩
  filter_upwards [hr,data_eventually hc hη hη',eventually_gt_atTop 0] with
    k he hdata hk N hN hl hu s t A B seed hs hs' ht ht' hst hA hB hab hseed
  have f := hdata N hN hl hu s t A B hs hs' ht ht' hst hA hB hab
  have hs₀ : Bounded 0 (liftSeed seed) := by
    intro n
    change ‖(seed n:ℂ)‖ ≤ _
    simpa using hseed.bounded n
  have hsL : Length k (1/100000) (liftSeed seed) := by
    intro n hn
    have hn' : n ≤ smallLevel N := le_of_not_gt (fun h => hn
      (by simp [liftSeed,hseed.support n (by omega)]))
    exact (Nat.cast_le.mpr hn').trans
      ((Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(1/100000:ℝ))).trans
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num)))
  have hunit : Wang2.Pack.Unit N seed :=
    fun _ h => prime_support_coprime (fun _ hp => (primeSet_mem.mp hp).2.2.1) hseed.prime h
  have hcp : ∀ p ∈ A ∪ B ∪ band η (9/100) N, ¬ p ∣ N := by
    intro p hp
    rcases mem_union.mp hp with hp|hp
    · rcases mem_union.mp hp with hp|hp
      · exact (WangS4.mem_marks.mp (hA p hp).1).2.2.2.1
      · exact (WangS4.mem_marks.mp (hB p hp).1).2.2.2.1
    · exact (band_mem.mp hp).2.2.1
  exact ⟨he hN hl hu f (fun _ hp => (band_mem.mp hp).2.2.2.1.le) hseed
    (line_unit f true hunit hcp) (line_small f true hs₀) (line_capped f true hk hsL),
    line_unit f false hunit hcp,line_small f false hs₀,line_low_capped f hk hsL⟩

end PM.Mark

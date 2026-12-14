import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CountKernel
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.MarkReady

/-! Adapted from PortWangSieveSbbSameBandPairLowerPremise.HBLine,
CountKernel and CountSaving by the Goldbach-Proofs contributors (Apache-2.0).
The unmarked sieve is fixed over the full cell. Only the decomposition
into the two ranges changes with the labels of the marked primes. -/

open Goldbach.Dyadic2k.HighModulus Finset Filter WangSieve
open Wang2.Pack (Weight save clean)
open BB.Count (thetaWeight revenue volume Price)
open BB.Blocks PM.Mark
open scoped Classical
noncomputable section
namespace PM.Count

theorem line_saving {c : Cell} (hc : c.Valid) (hd : CanPack c)
    (hgrh : DirichletGRH) (hGood : BB.Move.GoodPay BB.Rates.Contract)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/10^10) (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Site k N → ∀ seed : Weight, Seed η N seed →
      Rectangles c η k N seed (clean N thetaWeight) a := by
  obtain ⟨J,_,hr⟩ := both_ready hc hd hη hη'
  filter_upwards [hr,BB.Count.theta_split hgrh hGood J a,up_range]
    with k hready hsplit hrange N hn seed hseed s hs t ht hst A B hA hB hab
  have hn' : 2 ≤ N := by have := hn.big; omega
  have h₀ := hrange N hn' hn.low hn.high
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
  obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
  obtain ⟨hs,hS⟩ := h₀ c.s c.S (by linarith [hc.slo]) (by linarith [hc.shi]) p hp
  obtain ⟨ht,hT⟩ := h₀ c.t c.T (by linarith [hc.slo,hc.st]) (by linarith [hc.thi]) q hq
  have hh := hready N hn' hn.low hn.high _ _ A B seed hs hS ht hT hst
    (fun _ hi => mem_filter.mp (hA hi)) (fun _ hi => mem_filter.mp (hB hi)) hab hseed
  let D := c.level N
  let P := band η (9/100) N
  let wh := line c true k D (up k p) (up k q) A B P seed
  let wl := line c false k D (up k p) (up k q) A B P seed
  have hv (d : ℕ) (hne : (wh + wl) d ≠ 0) : N.Coprime d ∧ R6Up (2^k) d 0.595 := by
    by_cases hz : wh d = 0
    · rw [add_apply,hz,zero_add] at hne
      have hb := hh.2.2.2 d hne
      have h1 : (1:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast hn.scale.le
      exact ⟨hh.2.1 d hne,hb.nn,hb.le.trans
        (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))⟩
    · exact ⟨hh.1.unit d hz,hh.1.level d hz⟩
  dsimp only
  rw [← line_eq c k D (up k p) (up k q) A B P seed]
  exact ⟨hsplit N hn wh wl hh.1 hh.2.1 hh.2.2.1 hh.2.2.2,
    fun d h => (hv d h).1, fun d h => (hv d h).2⟩

theorem total_saving {c : Cell} (hc : c.Valid) (hd : CanPack c)
    (hgrh : DirichletGRH) (hGood : BB.Move.GoodPay BB.Rates.Contract)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/10^10) (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Site k N → ∀ seed : Weight, Seed η N seed →
      |revenue N (full c η k N seed) - volume N * Price k (full c η k N seed)| ≤
        save (2^k) a := by
  filter_upwards [line_saving hc hd hgrh hGood hη hη' (a+5),
    Wang2.Pack.k_log,logs.eventually_ge_atTop 2,dyadic.eventually r6_large]
    with k hrect hk hl hlarge N hn seed hseed
  have : R6Large (2^k) := hlarge
  have hr := hrect N hn seed hseed
  rw [← BB.Count.pool_price hn hr.scope.1 hr.scope.2]
  exact hr.saving hc hn hk hl

end PM.Count
end

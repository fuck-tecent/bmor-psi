import Conjectures.BenGreen.ParityPredecessor.BoxLive53
import Conjectures.BenGreen.ParityPredecessor.StripLive53
import Conjectures.BenGreen.ParityPredecessor.HitPool53

open Filter Finset

theorem Conjectures.BenGreen.ParityPredecessor : (by
  classical
  exact
    {p : ℕ | p.Prime ∧ Odd (p-1).primeFactorsList.length}.Infinite) := by
  classical
  have g : GoldbachQuasiRh.q7f (1/2:ℝ) := fun Q _ χ z _ hpos hlt hzero =>
    (New.zeros_on_line New.grh Q χ z hpos hlt hzero).le
  obtain ⟨k,hk,A0,hA,hm⟩ := BG53.minorReady
  refine BG53.finish53 k (ChowlaPoolTypeI.poolH (1/2)) BG53.rough BG53.big_prime_rough
    (BG53.pool_hit53 g k hk) ?_
  intro J hJ ε he
  exact BG53.mask_vanish _ J (BG53.strip_live53 g k J hJ)
    (BG53.box_live53 g k hk A0 hA hm J hJ) ε he

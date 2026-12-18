import Conjectures.TriangleLogSaving.Am107.ModeCore
import Mathlib.MeasureTheory.Measure.Basic
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.SiegelWalfisz
namespace Mode
open LixiangAnalyticNumberTheory.PrimeDistribution

theorem sw : SW := by
  intro A hA
  obtain ⟨C,hC,c,hc,h⟩ := siegelWalfisz A hA.le
  refine ⟨C,c,hC,hc,?_⟩
  intro n q a hn hq hx ha hac
  have hr := h n q a (by exact_mod_cast hn) hq hx hac
  simpa only [psiAP,Nat.floor_natCast,Nat.ModEq,Nat.mod_eq_of_lt ha,ap] using hr

end Mode

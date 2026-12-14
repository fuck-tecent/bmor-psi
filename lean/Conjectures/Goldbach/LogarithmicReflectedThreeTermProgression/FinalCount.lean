import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.MomentWindow
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.LocalRoth
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Sieve
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Extract
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.PairDensity
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.WrapFinal

/-! Choose a common scale for the local transference estimates and apply the density bound. -/

noncomputable section
namespace ShortAP
open Filter Finset
open scoped BigOperators Topology Asymptotics ComplexConjugate

theorem positive : PositiveCounts := by
  obtain ⟨v,ε,q₀,hv,hε,hr⟩ := local_roth (c0^2 / 200) (by unfold c0; positivity)
  intro A
  refine ⟨v,hv,?_⟩
  let δ := min (1/100000 : ℝ) (ε/100000)
  have hd : 0 < δ := by unfold δ; positivity
  have hsm : δ ≤ 1/100000 := min_le_left _ _
  have hep : δ ≤ ε/100000 := min_le_right _ _
  have h1 : δ ≤ 1 := by linarith
  have hhalf : 8192 * δ ≤ 1/2 := by linarith
  have htiny : 8192 * δ ≤ ε := by linarith
  have htriple : 3 * (8192 * δ) ≤ ε := by linarith
  have herr : δ + 2 * δ ≤ ε := by linarith
  filter_upwards [Patterns.eventual_control A hd h1, exists_sieve, eventually_H_le,
    eventually_q_ge q₀, pair_density A, separated_P A hd, separated_T A hd]
    with X hc hν hH hq hm hp ht
  intro q _ a b N₀ E s
  obtain ⟨ν,hν⟩ := hν
  have cr := hc s hν
  have hw : ∀ i ∈ windows X b E, ∀ t : ZMod q, 0 ≤ F X i t ∧ F X i t ≤ wt X ν i t :=
    fun i hi t => ⟨(s.f_le hH hν hi t).1,(s.f_le hH hν hi t).2.1⟩
  have hsp := signedP_le hw (hp s hH hν) cr.p_cost
  have hst := signedT_le hw (ht s hH hν) cr.t_cost
  exact ⟨ν,hν,avg_density_le_two (cr.energy_le.trans hhalf),
    hr q s.prime (hq q s.lower) _ _ _ hw (hm s hν)
      (cr.energy_le.trans htiny) (cr.P_le.trans htriple) (cr.T_le.trans htriple)
      (cr.six_le.trans htiny) ((le_abs_self _).trans (hsp.trans herr))
      ((le_abs_self _).trans (hst.trans herr))⟩

end ShortAP

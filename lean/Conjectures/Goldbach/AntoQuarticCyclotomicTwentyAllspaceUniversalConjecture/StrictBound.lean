import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.TestEscape
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.DualRise
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.IncrementMin
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.DualSchedule
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.CutFinish
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Zero

/-!
# The four-position argument at conductor twenty

The extra Selberg test has small correlation with every Fourier layer.
Its value on primes is the increment of the Selberg denominator, so the
residual in the quadratic estimate has a uniform positive lower bound.

The finite grids, Fourier layers, sieve and analytic inputs are adapted
from @zhengjieji's conductor-seven proof (108bb05fa) and MaynardIdealAnalytic,
via the conductor-fifteen port. Apache License 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/

open Seven Filter Finset CMGold
open scoped Classical BigOperators

namespace Twenty
open Twenty.ConeSelection Twenty.WedgeGrid
namespace WedgeGrid.Margin
variable {θ κ u : ℝ} {z : O} (r : Margin) (cut : Cut)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem separated_at (hz : z ≠ 0) (hθ : 0 < θ) (D : ℕ) [NeZero D]
    (h : DualBudget (cut.s/120) 1 κ u) (hd : cut.d ≤ u/100)
    (hr : r.u = cut.d / 10^12) : r.cutSeparatedAt cut z D θ := by
  refine Eventually.of_forall fun Y p ε δ c C he he' hδ hc => ?_
  have hm := freezeStep_pos Y
  by_cases hC : 0 < C
  case neg =>
    filter_upwards [positive_C (m:=freezeStep Y) (z:=z) (ε:=ε) (C:=C) hδ hc] with t ht q
    exact (hC (ht q)).elim
  filter_upwards [cut.mixed_schedule r (C:=C) h hd p hm hz hθ hδ he he' hc 102,
    cut.mixed_inputs r hd p z hc,cut.increment_levels,cut.increment_growth p z,
    cut.increment_min p z,r.increment_grid (power D p.A),r.mixed_fourth_grid hc hC,
    scaleT_log,density_floor (freezeStep Y) hz,r.volume hδ,r.cover_eventually,
    axis_small p.A z hm,
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually (eventually_ge_atTop (100000:ℝ)),
    eventually_ge_atTop (2:ℝ),eventually_ge_atTop (100*(D:ℝ)^2),
    eventually_ge_atTop ((100*(D:ℝ))^2),eventually_ge_atTop ((D:ℝ)^2*(100*D)^4)]
    with t hmix hin hl hg hmin hinc hfour hT hfloor hvol hcov hax htl ht hd₁ hd₂ hd₃
  intro q a inst N inst' G hlow hupp g hgg j
  let M := cutoff D p.A t
  let J := q.selSmall M
  let A := selUpper M (cut.stop t)
  let L := selG A (cut.stop t) - selG A (cut.start t)
  let V := q.selPrice (inner t) (r.drawSize t) r.count
  let U := q.dualRise a.n J A (cut.start t) (cut.stop t) j
  have hn := inner_size htl hT.2.1 a.lo
  have hv := hvol (n := a.n) (by linarith only [a.lo,sq_nonneg (unitRoom (scaleT t))])
  have hp := q.density_pos hT.1
  have hp' := hfloor q
  have hF := q.F_indicator (q.cell_injective a.inj)
  have hv₀ : 0 < V := q.selPrice_pos hcov.1
  have hmass := q.F_mass_lower hT.1 he he' a.level a.size
  have hpv : q.density * V ≤ totalMass (q.F a.n) := by
    have hh : V ≤ 3 * Fintype.card (q.Δ a.n) := q.selPrice_card a.level hv
    linarith only [mul_le_mul_of_nonneg_left hh hp.le,hmass,
      mul_nonneg hp.le (Nat.cast_nonneg (α:=ℝ) (Fintype.card (q.Δ a.n)))]
  have hV := q.selPrice_mass hT.1 he he' a.level a.size hv (by linarith only [ht]) hp'
  have hnonneg := (mul_nonneg hp.le hv₀.le).trans hpv
  obtain ⟨hI,hM,hM',hE,hA,hdis,hfix⟩ := hin q
  have hA' : ∀ P ∈ A, Prime P ∧ (P.absNorm:ℝ) ≤ Real.exp (selLog t) := by
    intro P hP
    have hh := hA P (mem_union_left _ hP)
    exact ⟨hh.1,hh.2.1⟩
  have hL : 1 ≤ cut.start t := (Nat.pow_pos hT.1).trans_le hl.1
  have hE' : cut.stop t ≤ (scaleT t)^3 := by exact_mod_cast hE
  have hsys := cut_system (D:=D) cut G (gridMap a.n) z (scaleT t) hθ
  have hpow := test_power p ht hlow
  unfold cutSeparation
  refine G.escape_increment r cut hr ht hd₁ hd₂ hd₃ hp hnonneg hv₀.le hpv hp' hV hpow
    (q.selMask_nonneg _ _ _ _) (hF j) (test_layer _ hF j (hsys.pos g hgg) (hsys.mass g hgg))
    (L:=L) (ρ:=primeDensity J) (U:=U) (hg q).1 (hg q).2 ?_ ?_ ?_ ?_ ?_
  · intro y hy
    exact q.dualRise_prime hn hc.le (fun P hP => ⟨(hA P hP).1,(hA P hP).2.2⟩) hL hl.2.1 j hy
  · intro y hy
    exact q.dualRise_mask hn j hy
  · intro x hx v
    exact q.dualLift_outside _ x hx (hax G p.long.gamma hupp g hgg v)
      (G.lattice (splitTuple q.φ) z g v v.property)
  · exact hinc q hn j hM hM' hL hl.2.1 hE' hA' hdis hfix (hmin q)
  intro i
  let W := q.dualLift a.n (dualMixed J A (cut.start t) (cut.stop t)
    (r.levels D t i) (shiftedPosition z q.b₀ j))
  refine ⟨W,if gateLevel D i ≤ 1-cut.d then min (θ/120) 1 else cut.s/120,
    fun x v => q.dualRise_selU (M:=M) J (cut.start t) hn j (r.levels D t) G g x v i
      (hI i).2.1 (hI i).2.2,?_,hmix q a j i,
    hfour q hn J j hL hl.2.1 (hI i).1 hA' hfix⟩
  intro ξ hξ
  have hχ := cut.support G (gridMap a.n) z (scaleT t) hθ g (q.F a.n j) i ξ hξ
  split
  · exact lt_of_le_of_lt (min_le_left _ _) hχ.1
  · rename_i hgt
    exact hχ.2 (lt_of_not_ge hgt)

theorem separated (hz : z ≠ 0) (h : DualBudget (cut.s/120) 1 κ u) (hd : cut.d ≤ u/100)
    (hr : r.u = cut.d / 10^12) : r.cutSeparated cut z := by
  intro θ hθ
  have hu := r.pos
  obtain ⟨D,hD⟩ := exists_nat_gt (2/(r.u*θ))
  have h₀ : 0 < (D:ℝ) := lt_trans (by positivity) hD
  let : NeZero D := ⟨(Nat.cast_pos.mp h₀).ne'⟩
  refine ⟨D,inferInstance,?_,r.separated_at cut hz hθ D h hd hr⟩
  rw [← div_eq_mul_inv,div_le_iff₀ h₀]
  linarith only [(div_lt_iff₀ (by positivity : 0 < r.u*θ)).mp hD]

end WedgeGrid.Margin

theorem universal (z : O) : Represents z := by
  by_cases hz : z = 0
  · exact hz.symm ▸ represents_zero
  exact represents_of_cutSeparated hz fun cut _ _ h hd r hr => r.separated cut hz h hd hr

end Twenty

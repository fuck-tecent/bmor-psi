import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Conjectures.ArxivProblems.KrzyzCoefficients.Part25

/-
Mira and contributors, Krzyz coefficient conjecture.
https://github.com/Mira-Cult/math/tree/7f4b795ce07c9d5318fa052b767281559d46b321/notes/analysis/krzyz/lean

MIT License

Copyright (c) 2026 Mira and the respective contributors

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
associated documentation files (the 'Software'), to deal in the Software without restriction, including
without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the
following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial
portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT
LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO
EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER
IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE
USE OR OTHER DEALINGS IN THE SOFTWARE.
-/

/- Original module Krzyz.Data. -/
section SourceData

/-!
# The concrete period attached to an atomic graph

The cut may be any boundary point at height zero. The model is
evaluated in the original coordinates, independently of that cut.
-/

open Set MeasureTheory
section
noncomputable section
namespace Krzyz.Phase.Graph.Reps

variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {g : Graph a n} (s : g.Reps)

def data (ψ : ℝ → ℝ) : Period N where
  domain := Ioc s.c (s.c + period n)
  measurable := measurableSet_Ioc
  pieces := s.pieces
  inside := s.inside
  isOpen := fun _ => isOpen_Ioo
  pairwise := s.pairwise
  ρ := g.ρ
  ψ := ψ
  H := fun i => Average.H (s.L i) (s.R i) (fun x => ψ x - Real.cos x)

theorem comparison {ψ : ℝ → ℝ} (hp : ∀ t, 0 ≤ ψ t)
    (hlower : ∀ l r x : ℝ, x ∈ Ioo l r →
      0 ≤ Average.correction (fun t => ψ t - Real.cos t) ψ l r x) :
    (s.data ψ).Comparison where
  density _ _ hx := g.ρ_pos (g.regular_above (s.positive hx))
  outside x _ := mul_nonneg (g.ρ_nonneg x) (hp x)
  lower i x hx := hlower (s.L i) (s.R i) x hx

end Krzyz.Phase.Graph.Reps
end
end

end SourceData

/- Original module Krzyz.HarmonicSeries. -/
section SourceHarmonicSeries

open Complex Filter Topology Set Metric
section
noncomputable section
namespace Krzyz.HarmonicSeries
open Krzyz.Slit (upper upper_open)

/-- The analytic core of the periodic slit-series identity. -/
theorem derivative_identity_core (X S : ℂ → ℂ)
    (hX : DiffContOnCl ℂ X upper) (hS : DiffContOnCl ℂ S upper)
    (hbound : ∃ C : ℝ, ∀ z ∈ upper, |(X z - z + S z).im| ≤ C)
    (htrace : ∀ t : ℝ, (X t - t + S t).im = 0)
    (z : ℂ) (hz : z ∈ upper) : deriv X z + deriv S z = 1 := by
  let D : ℂ → ℂ := fun z => X z - z + S z
  have hD : DiffContOnCl ℂ D upper := by
    exact (hX.sub differentiable_id.diffContOnCl).add hS
  obtain ⟨c, hc⟩ := Krzyz.HalfPlane.real_constant hD hbound htrace
  have hEq : D =ᶠ[𝓝 z] fun _ => (c : ℂ) := by
    filter_upwards [upper_open.mem_nhds hz] with w hw
    exact hc w hw
  have hzero : deriv D z = 0 := by rw [hEq.deriv_eq]; simp
  have hx := hX.differentiableAt upper_open hz
  have hs := hS.differentiableAt upper_open hz
  have hder : deriv D z = deriv X z - 1 + deriv S z := by
    change deriv ((X - id) + S) z = deriv X z - 1 + deriv S z
    rw [deriv_add (hx.sub differentiableAt_id) hs,
      deriv_sub hx differentiableAt_id, deriv_id]
  rw [hder] at hzero
  linear_combination hzero

def shifted (T : ℝ) (k : ℤ) (z : ℂ) : ℂ := z - ((k : ℝ) * T : ℂ)

def term (Z : ℂ → ℂ) (T : ℝ) (k : ℤ) (z : ℂ) : ℂ :=
  Z (shifted T k z) - ((Z (shifted T k 0)).re : ℂ)

def series (Z : ℂ → ℂ) (T : ℝ) (z : ℂ) : ℂ := ∑' k : ℤ, term Z T k z

def totalSeries {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ) (z : ℂ) : ℂ :=
  ∑ i, series (Z i) T z

private lemma shifted_im (T : ℝ) (k : ℤ) (z : ℂ) : (shifted T k z).im = z.im := by
  simp [shifted]

private lemma term_diffContOnCl (Z : ℂ → ℂ) (T : ℝ) (k : ℤ)
    (hZ : DiffContOnCl ℂ Z upper) : DiffContOnCl ℂ (term Z T k) upper := by
  have hshift : DiffContOnCl ℂ (shifted T k) upper := by
    exact (differentiable_id.sub_const _).diffContOnCl
  have hmap : MapsTo (shifted T k) upper upper := by
    intro z hz
    simpa [upper, shifted_im] using hz
  exact (hZ.comp hshift hmap).sub_const _

/-- A local uniform M-test on the closed half-plane for the regularized translates. -/
def LocalMajorant (Z : ℂ → ℂ) (T : ℝ) : Prop :=
  ∀ z : ℂ, 0 ≤ z.im → ∃ r > (0 : ℝ), ∃ u : ℤ → ℝ,
    Summable u ∧ ∀ k : ℤ, ∀ w ∈ ball z r, 0 ≤ w.im → ‖term Z T k w‖ ≤ u k

private lemma series_diffContOnCl (Z : ℂ → ℂ) (T : ℝ)
    (hZ : DiffContOnCl ℂ Z upper) (hM : LocalMajorant Z T) :
    DiffContOnCl ℂ (series Z T) upper := by
  have hdiff : DifferentiableOn ℂ (series Z T) upper := by
    apply differentiableOn_of_locally_differentiableOn
    intro z hz
    obtain ⟨r, hr, u, hu, hm⟩ := hM z hz.le
    refine ⟨ball z r, isOpen_ball, mem_ball_self hr, ?_⟩
    apply differentiableOn_tsum_of_summable_norm hu
    · intro k
      exact (term_diffContOnCl Z T k hZ).differentiableOn.mono inter_subset_left
    · exact upper_open.inter isOpen_ball
    · intro k w hw
      exact hm k w hw.2 (by exact hw.1.le)
  have hcont : ContinuousOn (series Z T) (closure upper) := by
    apply continuousOn_of_locally_continuousOn
    intro z hz
    have hi : 0 ≤ z.im := by simpa [upper, closure_setOfPred_lt_im] using hz
    obtain ⟨r, hr, u, hu, hm⟩ := hM z hi
    refine ⟨ball z r, isOpen_ball, mem_ball_self hr, ?_⟩
    apply continuousOn_tsum
    · intro k
      exact (term_diffContOnCl Z T k hZ).continuousOn.mono inter_subset_left
    · exact hu
    · intro k w hw
      have hwi : 0 ≤ w.im := by simpa [upper, closure_setOfPred_lt_im] using hw.1
      exact hm k w hw.2 hwi
  exact ⟨hdiff, hcont⟩

private lemma totalSeries_diffContOnCl {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) upper)
    (hM : ∀ i, LocalMajorant (Z i) T) :
    DiffContOnCl ℂ (totalSeries Z T) upper := by
  constructor
  · exact DifferentiableOn.fun_sum (fun i _ =>
      (series_diffContOnCl (Z i) T (hZ i) (hM i)).differentiableOn)
  · exact continuousOn_finsetSum _ (fun i _ =>
      (series_diffContOnCl (Z i) T (hZ i) (hM i)).continuousOn)

private lemma deriv_term (Z : ℂ → ℂ) (T : ℝ) (k : ℤ)
    (hZ : DiffContOnCl ℂ Z upper) (z : ℂ) (hz : z ∈ upper) :
    deriv (term Z T k) z = deriv Z (shifted T k z) := by
  have hsh : shifted T k z ∈ upper := by simpa [upper, shifted_im] using hz
  have hZ' := (hZ.differentiableAt upper_open hsh).hasDerivAt
  have hshift : HasDerivAt (shifted T k) 1 z := by
    change HasDerivAt (fun x : ℂ => x - ((k : ℝ) * T : ℂ)) 1 z
    exact (hasDerivAt_id z).sub_const _
  have hterm : HasDerivAt (term Z T k) (deriv Z (shifted T k z)) z := by
    change HasDerivAt
      (fun x : ℂ => Z (shifted T k x) - ((Z (shifted T k 0)).re : ℂ))
      (deriv Z (shifted T k z)) z
    simpa only [Function.comp_def, mul_one] using
      (hZ'.comp z hshift).sub_const ((Z (shifted T k 0)).re : ℂ)
  exact hterm.deriv

private lemma hasSum_deriv_series (Z : ℂ → ℂ) (T : ℝ)
    (hZ : DiffContOnCl ℂ Z upper) (hM : LocalMajorant Z T)
    (z : ℂ) (hz : z ∈ upper) :
    HasSum (fun k : ℤ => deriv Z (shifted T k z)) (deriv (series Z T) z) := by
  obtain ⟨r, hr, u, hu, hm⟩ := hM z hz.le
  have hsum := Complex.hasSum_deriv_of_summable_norm (U := upper ∩ ball z r)
    (F := fun k : ℤ => term Z T k) hu
    (fun k => (term_diffContOnCl Z T k hZ).differentiableOn.mono inter_subset_left)
    (upper_open.inter isOpen_ball)
    (fun k w hw => hm k w hw.2 hw.1.le)
    ⟨hz, mem_ball_self hr⟩
  have heq : (fun k : ℤ => deriv (term Z T k) z) =
      (fun k : ℤ => deriv Z (shifted T k z)) := by
    funext k
    exact deriv_term Z T k hZ z hz
  rw [heq] at hsum
  exact hsum

private lemma deriv_totalSeries {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) upper)
    (hM : ∀ i, LocalMajorant (Z i) T)
    (z : ℂ) (hz : z ∈ upper) :
    deriv (totalSeries Z T) z =
      ∑ i, ∑' k : ℤ, deriv (Z i) (shifted T k z) := by
  change deriv (fun z => ∑ i, series (Z i) T z) z = _
  rw [deriv_fun_sum (fun i _ =>
    (series_diffContOnCl (Z i) T (hZ i) (hM i)).differentiableAt upper_open hz)]
  apply Finset.sum_congr rfl
  intro i _
  exact (hasSum_deriv_series (Z i) T (hZ i) (hM i) z hz).tsum_eq.symm

private lemma series_summable_at (Z : ℂ → ℂ) (T : ℝ)
    (hM : LocalMajorant Z T) (t : ℝ) :
    Summable (fun k : ℤ => term Z T k t) := by
  obtain ⟨r, hr, u, hu, hm⟩ := hM t (by simp)
  exact Summable.of_norm_bounded hu (fun k => hm k t (mem_ball_self hr) (by simp))

private lemma totalSeries_boundary_im {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hM : ∀ i, LocalMajorant (Z i) T) (t : ℝ) :
    (totalSeries Z T t).im =
      ∑ i, ∑' k : ℤ, (Z i (shifted T k t)).im := by
  simp only [totalSeries, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [series, Complex.im_tsum (series_summable_at (Z i) T (hM i) t)]
  congr 1
  funext k
  simp [term]

theorem periodic_derivative_identity {N : ℕ} (X : ℂ → ℂ)
    (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hX : DiffContOnCl ℂ X upper)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) upper)
    (hM : ∀ i, LocalMajorant (Z i) T)
    (hBX : ∃ C : ℝ, ∀ z ∈ upper, |(X z - z).im| ≤ C)
    (hBS : ∃ C : ℝ, ∀ z ∈ upper, |(totalSeries Z T z).im| ≤ C)
    (htrace : ∀ t : ℝ,
      (X t - t).im + ∑ i, ∑' k : ℤ, (Z i (shifted T k t)).im = 0)
    (z : ℂ) (hz : z ∈ upper) :
    deriv X z + ∑ i, ∑' k : ℤ, deriv (Z i) (shifted T k z) = 1 := by
  have hS := totalSeries_diffContOnCl Z T hZ hM
  have hbound : ∃ C : ℝ, ∀ w ∈ upper,
      |(X w - w + totalSeries Z T w).im| ≤ C := by
    obtain ⟨C, hC⟩ := hBX
    obtain ⟨B, hB⟩ := hBS
    refine ⟨C + B, ?_⟩
    intro w hw
    rw [Complex.add_im]
    exact (abs_add_le _ _).trans (add_le_add (hC w hw) (hB w hw))
  have hboundary : ∀ t : ℝ, (X t - t + totalSeries Z T t).im = 0 := by
    intro t
    rw [Complex.add_im, totalSeries_boundary_im Z T hM t]
    exact htrace t
  have hcore := derivative_identity_core X (totalSeries Z T) hX hS hbound hboundary z hz
  rwa [deriv_totalSeries Z T hZ hM z hz] at hcore

theorem periodic_derivative_tendsto {N : ℕ} (X : ℂ → ℂ)
    (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hX : DiffContOnCl ℂ X upper)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) upper)
    (hM : ∀ i, LocalMajorant (Z i) T)
    (hBX : ∃ C : ℝ, ∀ z ∈ upper, |(X z - z).im| ≤ C)
    (hBS : ∃ C : ℝ, ∀ z ∈ upper, |(totalSeries Z T z).im| ≤ C)
    (htrace : ∀ t : ℝ,
      (X t - t).im + ∑ i, ∑' k : ℤ, (Z i (shifted T k t)).im = 0)
    (t : ℝ) :
    Tendsto (fun z : ℂ => deriv X z +
      ∑ i, ∑' k : ℤ, deriv (Z i) (shifted T k z))
      (𝓝[upper] (t : ℂ)) (𝓝 (1 : ℂ)) := by
  apply tendsto_def.mpr
  intro S hS
  filter_upwards [self_mem_nhdsWithin] with z hz
  change deriv X z + (∑ i, ∑' k : ℤ, deriv (Z i) (shifted T k z)) ∈ S
  rw [periodic_derivative_identity X Z T hX hZ hM hBX hBS htrace z hz]
  exact mem_of_mem_nhds hS

/-- Local summable bounds for the derivative lattice near one real point. -/
def LocalDerivativeMajorantAt {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ) (t : ℝ) : Prop :=
  ∀ i, ∃ r > (0 : ℝ), ∃ u : ℤ → ℝ, Summable u ∧
    ∀ k : ℤ, ∀ z ∈ ball (t : ℂ) r, z ∈ upper →
      ‖deriv (Z i) (shifted T k z)‖ ≤ u k

private lemma tendsto_deriv_series_at {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (t : ℝ) (d : Fin N → ℤ → ℂ)
    (hDM : LocalDerivativeMajorantAt Z T t)
    (hDlim : ∀ i k, Tendsto (fun z : ℂ => deriv (Z i) (shifted T k z))
      (𝓝[upper] (t : ℂ)) (𝓝 (d i k))) :
    Tendsto (fun z : ℂ => ∑ i, ∑' k : ℤ, deriv (Z i) (shifted T k z))
      (𝓝[upper] (t : ℂ)) (𝓝 (∑ i, ∑' k : ℤ, d i k)) := by
  apply tendsto_finsetSum
  intro i _
  obtain ⟨r, hr, u, hu, hm⟩ := hDM i
  apply tendsto_tsum_of_dominated_convergence hu (hDlim i)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (t : ℂ) hr),
    self_mem_nhdsWithin] with z hzball hzupper
  exact fun k => hm k z hzball hzupper

theorem periodic_derivative_boundary_real {N : ℕ} (X : ℂ → ℂ)
    (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hX : DiffContOnCl ℂ X upper)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) upper)
    (hM : ∀ i, LocalMajorant (Z i) T)
    (hBX : ∃ C : ℝ, ∀ z ∈ upper, |(X z - z).im| ≤ C)
    (hBS : ∃ C : ℝ, ∀ z ∈ upper, |(totalSeries Z T z).im| ≤ C)
    (htrace : ∀ t : ℝ,
      (X t - t).im + ∑ i, ∑' k : ℤ, (Z i (shifted T k t)).im = 0)
    (t : ℝ) (dX : ℂ) (d : Fin N → ℤ → ℂ)
    (hXlim : Tendsto (fun z : ℂ => deriv X z) (𝓝[upper] (t : ℂ)) (𝓝 dX))
    (hDM : LocalDerivativeMajorantAt Z T t)
    (hDlim : ∀ i k, Tendsto (fun z : ℂ => deriv (Z i) (shifted T k z))
      (𝓝[upper] (t : ℂ)) (𝓝 (d i k))) :
    dX.re + ∑ i, ∑' k : ℤ, (d i k).re = 1 := by
  let : NeBot (𝓝[upper] (t : ℂ)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (Krzyz.HalfPlane.real_mem t)
  have hlimit := hXlim.add (tendsto_deriv_series_at Z T t d hDM hDlim)
  have hconst := periodic_derivative_tendsto X Z T hX hZ hM hBX hBS htrace t
  have heq : dX + ∑ i, ∑' k : ℤ, d i k = 1 := tendsto_nhds_unique hlimit hconst
  have hre := congrArg Complex.re heq
  simp only [Complex.add_re, Complex.re_sum, Complex.one_re] at hre
  have hsum (i : Fin N) : Summable (fun k : ℤ => d i k) := by
    obtain ⟨r, hr, u, hu, hm⟩ := hDM i
    have hbound (k : ℤ) : ‖d i k‖ ≤ u k := by
      apply le_of_tendsto (tendsto_norm.comp (hDlim i k))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (t : ℂ) hr),
        self_mem_nhdsWithin] with z hzball hzupper
      exact hm k z hzball hzupper
    exact hu.of_norm_bounded hbound
  simpa only [Complex.re_tsum (hsum _)] using hre

def partialSum {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (S : Finset ℤ) (z : ℂ) : ℂ :=
  ∑ i, ∑ k ∈ S, term (Z i) T k z

private lemma partial_diffContOnCl {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) upper) (S : Finset ℤ) :
    DiffContOnCl ℂ (partialSum Z T S) upper := by
  constructor
  · exact DifferentiableOn.fun_sum (fun i _ =>
      DifferentiableOn.fun_sum (fun k _ =>
        (term_diffContOnCl (Z i) T k (hZ i)).differentiableOn))
  · exact continuousOn_finsetSum _ (fun i _ =>
      continuousOn_finsetSum _ (fun k _ =>
        (term_diffContOnCl (Z i) T k (hZ i)).continuousOn))

private lemma partial_im {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (S : Finset ℤ) (z : ℂ) :
    (partialSum Z T S z).im = ∑ i, ∑ k ∈ S, (Z i (shifted T k z)).im := by
  simp [partialSum, term, Complex.im_sum]

private lemma series_summable_on_closed (Z : ℂ → ℂ) (T : ℝ)
    (hM : LocalMajorant Z T) (z : ℂ) (hz : 0 ≤ z.im) :
    Summable (fun k : ℤ => term Z T k z) := by
  obtain ⟨r, hr, u, hu, hm⟩ := hM z hz
  exact hu.of_norm_bounded (fun k => hm k z (mem_ball_self hr) hz)

private lemma partial_tendsto_total {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hM : ∀ i, LocalMajorant (Z i) T) (z : ℂ) (hz : 0 ≤ z.im) :
    Tendsto (fun S : Finset ℤ => partialSum Z T S z) atTop (𝓝 (totalSeries Z T z)) := by
  apply tendsto_finsetSum
  intro i _
  exact (series_summable_on_closed (Z i) T (hM i) z hz).hasSum

/-- The imaginary lattice sum is bounded if every finite boundary partialSum sum
has the same bound. The weak half-plane maximum principle propagates it. -/
theorem totalSeries_im_bounded_of_partial {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) upper)
    (hM : ∀ i, LocalMajorant (Z i) T)
    (hZbound : ∀ i, ∃ C : ℝ, ∀ z ∈ upper, |(Z i z).im| ≤ C)
    (B : ℝ) (hpartial : ∀ S : Finset ℤ, ∀ t : ℝ,
      |(partialSum Z T S t).im| ≤ B) :
    ∀ z ∈ upper, |(totalSeries Z T z).im| ≤ B := by
  classical
  choose C hC using hZbound
  have hpart (S : Finset ℤ) (z : ℂ) (hz : z ∈ upper) :
      |(partialSum Z T S z).im| ≤ B := by
    have hD := partial_diffContOnCl Z T hZ S
    have hinside : ∃ A : ℝ, ∀ w ∈ upper, (partialSum Z T S w).im ≤ A := by
      refine ⟨∑ i, ∑ k ∈ S, C i, ?_⟩
      intro w hw
      rw [partial_im]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro k _
      have hs : shifted T k w ∈ upper := by simpa [upper, shifted_im] using hw
      exact (le_abs_self _).trans (hC i _ hs)
    have hline : ∀ t : ℝ, (partialSum Z T S t).im ≤ B :=
      fun t => (le_abs_self _).trans (hpartial S t)
    have hplus := Krzyz.HalfPlane.weak hD hinside hline (show 0 ≤ z.im from hz.le)
    have hminus : ∃ A : ℝ, ∀ w ∈ upper, ((-partialSum Z T S) w).im ≤ A := by
      refine ⟨∑ i, ∑ k ∈ S, C i, ?_⟩
      intro w hw
      rw [Pi.neg_apply, Complex.neg_im, partial_im]
      simp only [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro k _
      have hs : shifted T k w ∈ upper := by simpa [upper, shifted_im] using hw
      exact (neg_le_abs _).trans (hC i _ hs)
    have hlineNeg : ∀ t : ℝ, ((-partialSum Z T S) t).im ≤ B := by
      intro t
      simpa using (neg_le_abs (partialSum Z T S t).im).trans (hpartial S t)
    have hneg := Krzyz.HalfPlane.weak hD.neg hminus hlineNeg (show 0 ≤ z.im from hz.le)
    apply abs_le.mpr
    constructor
    · simp only [Pi.neg_apply, Complex.neg_im] at hneg
      linarith
    · exact hplus
  intro z hz
  have hlim := partial_tendsto_total Z T hM z hz.le
  have hlimabs : Tendsto (fun S : Finset ℤ => |(partialSum Z T S z).im|)
      atTop (𝓝 |(totalSeries Z T z).im|) :=
    (continuous_abs.comp continuous_im).continuousAt.tendsto.comp hlim
  exact le_of_tendsto hlimabs (Eventually.of_forall fun S => hpart S z hz)

/-- Quantitative facts needed from a bounded slit branch at infinity. -/
structure FarBounds (Z : ℂ → ℂ) where
  C : ℝ
  R : ℝ
  Cpos : 0 < C
  Rpos : 0 < R
  differentiable : ∀ q : ℂ, R ≤ ‖q‖ → DifferentiableAt ℂ Z q
  deriv_le : ∀ q : ℂ, R ≤ ‖q‖ → ‖deriv Z q‖ ≤ C / ‖q‖ ^ 2
  im_le : ∀ q : ℂ, R ≤ ‖q‖ → |(Z q).im| ≤ C * (|q.im| + 1) / ‖q‖ ^ 2

private lemma norm_shifted_zero (T : ℝ) (hT : 0 ≤ T) (k : ℤ) :
    ‖shifted T k 0‖ = |(k : ℝ)| * T := by
  simp [shifted, Complex.norm_real, abs_of_nonneg hT]

private lemma far_norm_in_ball (T M : ℝ) (hT : 0 ≤ T) (_hM : 0 ≤ M)
    (k : ℤ) (hfar : 2 * M ≤ |(k : ℝ)| * T)
    {q : ℂ} (hq : q ∈ closedBall (shifted T k 0) M) :
    |(k : ℝ)| * T / 2 ≤ ‖q‖ := by
  have hd : ‖q - shifted T k 0‖ ≤ M := by
    simpa [mem_closedBall, dist_eq_norm] using hq
  have hn : ‖shifted T k 0‖ ≤ ‖q - shifted T k 0‖ + ‖q‖ := by
    calc
      ‖shifted T k 0‖ = ‖-(q - shifted T k 0) + q‖ := by congr 1; abel
      _ ≤ ‖-(q - shifted T k 0)‖ + ‖q‖ := norm_add_le _ _
      _ = ‖q - shifted T k 0‖ + ‖q‖ := by rw [norm_neg]
  rw [norm_shifted_zero T hT k] at hn
  linarith

private lemma term_far_bound (Z : ℂ → ℂ) (b : FarBounds Z)
    (T M : ℝ) (hT : 0 < T) (hM : 0 ≤ M)
    (k : ℤ) (hlarge : 2 * (M + b.R) ≤ |(k : ℝ)| * T)
    (w : ℂ) (hw : ‖w‖ ≤ M) :
    ‖term Z T k w‖ ≤
      (b.C / (|(k : ℝ)| * T / 2) ^ 2) * M +
        b.C / (|(k : ℝ)| * T) ^ 2 := by
  let p := shifted T k 0
  let q := shifted T k w
  let r := |(k : ℝ)| * T
  have hrpos : 0 < r := by dsimp [r] at *; linarith [b.Rpos]
  have hhalf : 0 < r / 2 := by linarith
  have hrM : 2 * M ≤ r := by dsimp [r] at *; linarith [b.Rpos]
  have hrR : b.R ≤ r / 2 := by dsimp [r] at *; linarith [hM]
  have hp : p ∈ closedBall p M := by simp [hM]
  have hq : q ∈ closedBall p M := by
    simp only [mem_closedBall, dist_eq_norm]
    have heq : q - p = w := by dsimp [q, p, shifted]; ring
    simpa [heq] using hw
  have hfar (x : ℂ) (hx : x ∈ closedBall p M) : r / 2 ≤ ‖x‖ :=
    far_norm_in_ball T M hT.le hM k hrM hx
  have hZdiff (x : ℂ) (hx : x ∈ closedBall p M) : DifferentiableAt ℂ Z x :=
    b.differentiable x (hrR.trans (hfar x hx))
  have hZderiv (x : ℂ) (hx : x ∈ closedBall p M) :
      ‖deriv Z x‖ ≤ b.C / (r / 2) ^ 2 := by
    have h0 := b.deriv_le x (hrR.trans (hfar x hx))
    have hsq : (r / 2) ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [hfar x hx]
    exact h0.trans (div_le_div_of_nonneg_left b.Cpos.le (sq_pos_of_pos hhalf) hsq)
  have hmean : ‖Z q - Z p‖ ≤ (b.C / (r / 2) ^ 2) * ‖q - p‖ :=
    (convex_closedBall p M).norm_image_sub_le_of_norm_deriv_le hZdiff hZderiv hp hq
  have hdist : ‖q - p‖ ≤ M := by simpa [mem_closedBall, dist_eq_norm] using hq
  have hmean' : ‖Z q - Z p‖ ≤ (b.C / (r / 2) ^ 2) * M :=
    hmean.trans (mul_le_mul_of_nonneg_left hdist (div_nonneg b.Cpos.le (sq_nonneg _)))
  have him : |(Z p).im| ≤ b.C / r ^ 2 := by
    have h0 := b.im_le p (hrR.trans (hfar p hp))
    have hpim : p.im = 0 := by simp [p, shifted]
    have hpnorm : ‖p‖ = r := norm_shifted_zero T hT.le k
    simpa [hpim, hpnorm] using h0
  have hiden : Z p - ((Z p).re : ℂ) = ((Z p).im : ℂ) * I := by
    apply Complex.ext <;> simp
  have hnorm : ‖Z p - ((Z p).re : ℂ)‖ = |(Z p).im| := by
    rw [hiden, norm_mul]
    simp
  calc
    ‖term Z T k w‖ = ‖(Z q - Z p) + (Z p - ((Z p).re : ℂ))‖ := by
      unfold term
      change ‖Z q - ((Z p).re : ℂ)‖ = _
      congr 1
      abel
    _ ≤ ‖Z q - Z p‖ + ‖Z p - ((Z p).re : ℂ)‖ := norm_add_le _ _
    _ = ‖Z q - Z p‖ + |(Z p).im| := by rw [hnorm]
    _ ≤ (b.C / (r / 2) ^ 2) * M + b.C / r ^ 2 := add_le_add hmean' him
    _ = (b.C / (|(k : ℝ)| * T / 2) ^ 2) * M +
          b.C / (|(k : ℝ)| * T) ^ 2 := rfl

private lemma term_far_pseries (Z : ℂ → ℂ) (b : FarBounds Z)
    (T M : ℝ) (hT : 0 < T) (hM : 0 ≤ M)
    (k : ℤ) (hlarge : 2 * (M + b.R) ≤ |(k : ℝ)| * T)
    (w : ℂ) (hw : ‖w‖ ≤ M) :
    ‖term Z T k w‖ ≤ ((4 * b.C * M + b.C) / T ^ 2) / (k : ℝ) ^ 2 := by
  have h := term_far_bound Z b T M hT hM k hlarge w hw
  have hk : (k : ℝ) ≠ 0 := by
    intro he
    rw [he, abs_zero, zero_mul] at hlarge
    linarith [b.Rpos]
  have hT0 : T ≠ 0 := hT.ne'
  calc
    ‖term Z T k w‖ ≤ (b.C / (|(k : ℝ)| * T / 2) ^ 2) * M +
        b.C / (|(k : ℝ)| * T) ^ 2 := h
    _ = ((4 * b.C * M + b.C) / T ^ 2) / (k : ℝ) ^ 2 := by
      rw [mul_pow, sq_abs]
      field_simp
      simp only [sq_abs]
      ring

theorem localMajorant_of_farBounds (Z : ℂ → ℂ) (T : ℝ) (hT : 0 < T)
    (hZ : DiffContOnCl ℂ Z upper) (b : FarBounds Z) : LocalMajorant Z T := by
  intro z hz
  let M : ℝ := ‖z‖ + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hcast : Tendsto (fun k : ℤ => (k : ℝ)) cofinite (Bornology.cobounded ℝ) := by
    rw [Int.cofinite_eq]
    exact tendsto_intCast_atBot_sup_atTop_cobounded
  have hnorm : Tendsto (fun k : ℤ => |(k : ℝ)|) cofinite atTop := by
    simpa [Real.norm_eq_abs] using tendsto_norm_atTop_iff_cobounded.mpr hcast
  have hev : ∀ᶠ k : ℤ in cofinite, 2 * (M + b.R) ≤ |(k : ℝ)| * T := by
    have he := (tendsto_atTop.1 hnorm) (2 * (M + b.R) / T)
    filter_upwards [he] with k hk
    exact (div_le_iff₀ hT).mp hk
  have hbad : {k : ℤ | ¬ 2 * (M + b.R) ≤ |(k : ℝ)| * T}.Finite :=
    Filter.eventually_cofinite.mp hev
  let F : Finset ℤ := hbad.toFinset
  let K : Set ℂ := closedBall z 1 ∩ closure upper
  have hK : IsCompact K :=
    (isCompact_closedBall z 1).inter_right isClosed_closure
  have hBk (k : ℤ) : ∃ B : ℝ, ∀ w ∈ K, ‖term Z T k w‖ ≤ B := by
    have ht : ContinuousOn (term Z T k) K :=
      (term_diffContOnCl Z T k hZ).continuousOn.mono (by
        intro w hw
        exact hw.2)
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp
      (hK.image_of_continuousOn ht).isBounded
    refine ⟨B, ?_⟩
    intro w hw
    exact hB _ ⟨w, hw, rfl⟩
  choose B hB using hBk
  let D : ℝ := (4 * b.C * M + b.C) / T ^ 2
  let u : ℤ → ℝ := fun k => if k ∈ F then B k else D / (k : ℝ) ^ 2
  have hp : Summable (fun k : ℤ => (1 : ℝ) / (k : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  have hpD : Summable (fun k : ℤ => D / (k : ℝ) ^ 2) := by
    simpa [div_eq_mul_inv] using hp.mul_left D
  have hu : Summable u := by
    apply hpD.congr_cofinite
    filter_upwards [F.eventually_cofinite_notMem] with k hk
    simp [u, hk]
  refine ⟨1, by norm_num, u, hu, ?_⟩
  intro k w hw hwi
  have hwclosed : w ∈ K := by
    have hwball : w ∈ closedBall z 1 := ball_subset_closedBall hw
    have hwupper : w ∈ closure upper := by
      simpa [upper, closure_setOfPred_lt_im] using hwi
    exact ⟨hwball, hwupper⟩
  by_cases hk : k ∈ F
  · simpa [u, hk] using hB k w hwclosed
  · have hlarge : 2 * (M + b.R) ≤ |(k : ℝ)| * T := by
      by_contra hnot
      exact hk (hbad.mem_toFinset.mpr hnot)
    have hwM : ‖w‖ ≤ M := by
      have hd : ‖w - z‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw
      calc
        ‖w‖ = ‖(w - z) + z‖ := by simp
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ M := by dsimp [M]; linarith
    simpa [u, hk, D] using term_far_pseries Z b T M hT hM k hlarge w hwM

private lemma deriv_far_pseries (Z : ℂ → ℂ) (b : FarBounds Z)
    (T M : ℝ) (hT : 0 < T) (hM : 0 ≤ M)
    (k : ℤ) (hlarge : 2 * (M + b.R) ≤ |(k : ℝ)| * T)
    (z : ℂ) (hz : ‖z‖ ≤ M) :
    ‖deriv Z (shifted T k z)‖ ≤ (4 * b.C / T ^ 2) / (k : ℝ) ^ 2 := by
  let q := shifted T k z
  let p := shifted T k 0
  let r := |(k : ℝ)| * T
  have hM2 : 2 * M ≤ r := by dsimp [r] at *; linarith [b.Rpos]
  have hR2 : b.R ≤ r / 2 := by dsimp [r] at *; linarith [hM]
  have hq : q ∈ closedBall p M := by
    have heq : q - p = z := by dsimp [q, p, shifted]; ring
    simpa [mem_closedBall, dist_eq_norm, heq] using hz
  have hnorm : r / 2 ≤ ‖q‖ := far_norm_in_ball T M hT.le hM k hM2 hq
  have hrpos : 0 < r / 2 := lt_of_lt_of_le b.Rpos hR2
  have h0 := b.deriv_le q (hR2.trans hnorm)
  have hsq : (r / 2) ^ 2 ≤ ‖q‖ ^ 2 := by nlinarith
  have h1 : ‖deriv Z q‖ ≤ b.C / (r / 2) ^ 2 :=
    h0.trans (div_le_div_of_nonneg_left b.Cpos.le (sq_pos_of_pos hrpos) hsq)
  have hk : (k : ℝ) ≠ 0 := by
    intro he
    rw [he, abs_zero, zero_mul] at hlarge
    linarith [b.Rpos]
  have hT0 : T ≠ 0 := hT.ne'
  calc
    ‖deriv Z (shifted T k z)‖ ≤ b.C / (r / 2) ^ 2 := h1
    _ = (4 * b.C / T ^ 2) / (k : ℝ) ^ 2 := by
      dsimp [r]
      rw [div_pow, mul_pow]
      field_simp
      simp only [sq_abs]
      ring

/-- The far-field derivative estimate and the individual boundary limits give a
summable derivative majorant on a common one-sided neighborhood. -/
theorem localDerivativeMajorantAt_of_farBounds {N : ℕ}
    (Z : Fin N → ℂ → ℂ) (T : ℝ) (hT : 0 < T)
    (b : ∀ i, FarBounds (Z i)) (t : ℝ) (d : Fin N → ℤ → ℂ)
    (hDlim : ∀ i k, Tendsto (fun z : ℂ => deriv (Z i) (shifted T k z))
      (𝓝[upper] (t : ℂ)) (𝓝 (d i k))) :
    LocalDerivativeMajorantAt Z T t := by
  intro i
  let M : ℝ := ‖(t : ℂ)‖ + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hcast : Tendsto (fun k : ℤ => (k : ℝ)) cofinite (Bornology.cobounded ℝ) := by
    rw [Int.cofinite_eq]
    exact tendsto_intCast_atBot_sup_atTop_cobounded
  have hnorm : Tendsto (fun k : ℤ => |(k : ℝ)|) cofinite atTop := by
    simpa [Real.norm_eq_abs] using tendsto_norm_atTop_iff_cobounded.mpr hcast
  have hev : ∀ᶠ k : ℤ in cofinite, 2 * (M + (b i).R) ≤ |(k : ℝ)| * T := by
    have he := (tendsto_atTop.1 hnorm) (2 * (M + (b i).R) / T)
    filter_upwards [he] with k hk
    exact (div_le_iff₀ hT).mp hk
  have hbad : {k : ℤ | ¬ 2 * (M + (b i).R) ≤ |(k : ℝ)| * T}.Finite :=
    Filter.eventually_cofinite.mp hev
  let F : Finset ℤ := hbad.toFinset
  have hnear (k : ℤ) : ∀ᶠ z : ℂ in 𝓝[upper] (t : ℂ),
      ‖deriv (Z i) (shifted T k z)‖ ≤ ‖d i k‖ + 1 := by
    have he := (tendsto_norm.comp (hDlim i k)).eventually
      (eventually_lt_nhds (by linarith : ‖d i k‖ < ‖d i k‖ + 1))
    exact he.mono (fun _ hz => hz.le)
  have hfinite : ∀ᶠ z : ℂ in 𝓝[upper] (t : ℂ), ∀ k ∈ F,
      ‖deriv (Z i) (shifted T k z)‖ ≤ ‖d i k‖ + 1 :=
    (Filter.eventually_all_finset F).mpr (fun k _ => hnear k)
  obtain ⟨r, hr, hrbound⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_nhdsWithin_iff.mp hfinite)
  let r' : ℝ := min r 1
  have hr' : 0 < r' := lt_min hr (by norm_num)
  let D : ℝ := 4 * (b i).C / T ^ 2
  let u : ℤ → ℝ := fun k => if k ∈ F then ‖d i k‖ + 1 else D / (k : ℝ) ^ 2
  have hp : Summable (fun k : ℤ => (1 : ℝ) / (k : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  have hpD : Summable (fun k : ℤ => D / (k : ℝ) ^ 2) := by
    simpa [div_eq_mul_inv] using hp.mul_left D
  have hu : Summable u := by
    apply hpD.congr_cofinite
    filter_upwards [F.eventually_cofinite_notMem] with k hk
    simp [u, hk]
  refine ⟨r', hr', u, hu, ?_⟩
  intro k z hz hzupper
  have hzball : z ∈ ball (t : ℂ) r := ball_subset_ball (min_le_left _ _) hz
  by_cases hk : k ∈ F
  · simpa [u, hk] using hrbound z hzball hzupper k hk
  · have hlarge : 2 * (M + (b i).R) ≤ |(k : ℝ)| * T := by
      by_contra hnot
      exact hk (hbad.mem_toFinset.mpr hnot)
    have hzM : ‖z‖ ≤ M := by
      have hd : ‖z - (t : ℂ)‖ < 1 := by
        have hz1 : z ∈ ball (t : ℂ) 1 := ball_subset_ball (min_le_right _ _) hz
        simpa [mem_ball, dist_eq_norm] using hz1
      calc
        ‖z‖ = ‖(z - (t : ℂ)) + (t : ℂ)‖ := by simp
        _ ≤ ‖z - (t : ℂ)‖ + ‖(t : ℂ)‖ := norm_add_le _ _
        _ ≤ M := by dsimp [M]; linarith
    simpa [u, hk, D] using deriv_far_pseries (Z i) (b i) T M hT hM k hlarge z hzM

/-- A ready-to-use form of the interior periodic identity with the slit
far-field estimate and the finite boundary bound as inputs. -/
theorem periodic_derivative_identity_of_farBounds {N : ℕ} (X : ℂ → ℂ)
    (Z : Fin N → ℂ → ℂ) (T : ℝ) (hT : 0 < T)
    (hX : DiffContOnCl ℂ X upper)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) upper)
    (b : ∀ i, FarBounds (Z i))
    (hBX : ∃ C : ℝ, ∀ z ∈ upper, |(X z - z).im| ≤ C)
    (hZbound : ∀ i, ∃ C : ℝ, ∀ z ∈ upper, |(Z i z).im| ≤ C)
    (B : ℝ) (hpartial : ∀ S : Finset ℤ, ∀ t : ℝ,
      |(partialSum Z T S t).im| ≤ B)
    (htrace : ∀ t : ℝ,
      (X t - t).im + ∑ i, ∑' k : ℤ, (Z i (shifted T k t)).im = 0)
    (z : ℂ) (hz : z ∈ upper) :
    deriv X z + ∑ i, ∑' k : ℤ, deriv (Z i) (shifted T k z) = 1 := by
  have hM : ∀ i, LocalMajorant (Z i) T :=
    fun i => localMajorant_of_farBounds (Z i) T hT (hZ i) (b i)
  have hBS : ∃ C : ℝ, ∀ w ∈ upper, |(totalSeries Z T w).im| ≤ C :=
    ⟨B, totalSeries_im_bounded_of_partial Z T hZ hM hZbound B hpartial⟩
  exact periodic_derivative_identity X Z T hX hZ hM hBX hBS htrace z hz

/-- The pointwise real boundary version of the periodic identity. Only
one-sided derivative limits are needed at the chosen regular point. -/
theorem periodic_derivative_boundary_real_of_farBounds {N : ℕ} (X : ℂ → ℂ)
    (Z : Fin N → ℂ → ℂ) (T : ℝ) (hT : 0 < T)
    (hX : DiffContOnCl ℂ X upper)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) upper)
    (b : ∀ i, FarBounds (Z i))
    (hBX : ∃ C : ℝ, ∀ z ∈ upper, |(X z - z).im| ≤ C)
    (hZbound : ∀ i, ∃ C : ℝ, ∀ z ∈ upper, |(Z i z).im| ≤ C)
    (B : ℝ) (hpartial : ∀ S : Finset ℤ, ∀ t : ℝ,
      |(partialSum Z T S t).im| ≤ B)
    (htrace : ∀ t : ℝ,
      (X t - t).im + ∑ i, ∑' k : ℤ, (Z i (shifted T k t)).im = 0)
    (t : ℝ) (dX : ℂ) (d : Fin N → ℤ → ℂ)
    (hXlim : Tendsto (fun z : ℂ => deriv X z) (𝓝[upper] (t : ℂ)) (𝓝 dX))
    (hDlim : ∀ i k, Tendsto (fun z : ℂ => deriv (Z i) (shifted T k z))
      (𝓝[upper] (t : ℂ)) (𝓝 (d i k))) :
    dX.re + ∑ i, ∑' k : ℤ, (d i k).re = 1 := by
  have hM : ∀ i, LocalMajorant (Z i) T :=
    fun i => localMajorant_of_farBounds (Z i) T hT (hZ i) (b i)
  have hBS : ∃ C : ℝ, ∀ w ∈ upper, |(totalSeries Z T w).im| ≤ C :=
    ⟨B, totalSeries_im_bounded_of_partial Z T hZ hM hZbound B hpartial⟩
  have hDM := localDerivativeMajorantAt_of_farBounds Z T hT b t d hDlim
  exact periodic_derivative_boundary_real X Z T hX hZ hM hBX hBS htrace
    t dX d hXlim hDM hDlim

end Krzyz.HarmonicSeries
end
end

end SourceHarmonicSeries

/- Original module Krzyz.DensityIdentity. -/
section SourceDensityIdentity

/-!
# The density identity for all periodic translates of the slits

The pointwise density identity follows from the boundary
values of the slit branches. At each real point at most one translated
branch has nonzero imaginary part. This gives both the cancellation of
the full trace and a uniform bound for all its finite initial sums.
-/

open Set Filter Topology Complex MeasureTheory
open Krzyz.Slit (upper upper_open)
open Krzyz.HarmonicSeries
open scoped Classical
section
noncomputable section
namespace Krzyz.Phase.Graph.Reps

variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {g : Graph a n} (s : g.Reps)

/-- Choose the slit branch for the representative at the given node. -/
def slit (i : Fin N) : SlitData g (s.l i) (s.u i) (s.r i) i :=
  g.slitData (s.arc i) (s.node i)

/-- Real part of the derivative on the upper side of the slit. -/
def realTrace (i : Fin N) (x : ℝ) : ℝ := ((s.slit i).h₀ x).re

theorem integrable_realTrace (i : Fin N) : Integrable (s.realTrace i) :=
  (s.slit i).integrable.re

theorem realTrace_of_mem (i : Fin N) {x : ℝ} (hx : x ∈ s.pieces i) :
    s.realTrace i x = g.ρ x :=
  (s.slit i).h₀_re x hx

private lemma shifted_real (T : ℝ) (k : ℤ) (t : ℝ) :
    shifted T k t = ((t - k • T : ℝ) : ℂ) := by
  simp [shifted, zsmul_eq_mul]

private lemma shifted_trace_im (i : Fin N) (k : ℤ) (t : ℝ) :
    ((s.slit i).Z (shifted (period n) k t)).im =
      if t - k • period n ∈ s.pieces i then -(g.X₀ t).im else 0 := by
  have he : (g.X₀ (t - k • period n)).im = (g.X₀ t).im :=
    (g.X₀_im_periodic.zsmul k).sub_eq t
  rw [shifted_real, (s.slit i).im_trace, he]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- In the imaginary boundary sum there is at most one nonzero term.
When the height vanishes the choice of the index has no effect. -/
private lemma trace_support (t : ℝ) :
    ∃ (i : Fin N) (k : ℤ), ∀ j m,
      ((s.slit j).Z (shifted (period n) m t)).im =
        if m = k then (if j = i then -(g.X₀ t).im else 0) else 0 := by
  by_cases ht : 0 < (g.X₀ t).im
  · obtain ⟨⟨i, k⟩, h, hu⟩ := (s.positive_iff_existsUnique t).mp ht
    refine ⟨i, k, fun j m => ?_⟩
    rw [s.shifted_trace_im]
    by_cases hj : t - m • period n ∈ s.pieces j
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu (j, m) hj)
      simp only [ite_eq_left hj, ↓reduceIte]
    · rw [ite_eq_right hj]
      split
      · split
        · subst_vars
          exact (hj h).elim
        · rfl
      · rfl
  · have he : (g.X₀ t).im = 0 :=
      le_antisymm (not_lt.mp ht) (by rw [g.X₀_im]; exact g.nonneg _)
    refine ⟨⟨0, g.hN⟩, 0, fun j m => ?_⟩
    simp [s.shifted_trace_im, he]

/-- Cancellation of the imaginary boundary values on the entire real line. -/
theorem trace_cancellation (t : ℝ) :
    (g.X₀ t).im + ∑ i, ∑' k : ℤ, ((s.slit i).Z (shifted (period n) k t)).im = 0 := by
  obtain ⟨i, k, h⟩ := s.trace_support t
  simp [h]

private lemma partial_bound :
    ∃ B : ℝ, ∀ S : Finset ℤ, ∀ t : ℝ,
      |(partialSum (fun i => (s.slit i).Z) (period n) S t).im| ≤ B := by
  obtain ⟨B, hB⟩ := (g.per.isBounded_of_continuous (period_pos g.hn).ne' g.cont).exists_norm_le
  refine ⟨B, fun S t => ?_⟩
  have ht : |(g.X₀ t).im| ≤ B := by
    rw [g.X₀_im, ← Real.norm_eq_abs]
    exact hB _ (mem_range_self _)
  obtain ⟨i, k, h⟩ := s.trace_support t
  by_cases hk : k ∈ S
  · simpa [partialSum, HarmonicSeries.term, Complex.im_sum, h, hk] using ht
  · simpa [partialSum, HarmonicSeries.term, Complex.im_sum, h, hk] using
      (abs_nonneg _).trans ht

private lemma farBounds (i : Fin N) : Nonempty (FarBounds (s.slit i).Z) := by
  obtain ⟨C, R, hC, hR, hb⟩ := (s.slit i).bounds_with_deriv
  exact ⟨⟨C, R, hC, hR, fun q hq => (hb q hq).1, fun q hq => (hb q hq).2.2.1,
    fun q hq => (hb q hq).2.2.2⟩⟩

private lemma im_bound (i : Fin N) :
    ∃ C : ℝ, ∀ z ∈ upper, |((s.slit i).Z z).im| ≤ C := by
  obtain ⟨C, _, hc⟩ := (s.slit i).bounded
  exact ⟨C, fun z hz => (abs_im_le_norm _).trans (hc z (le_of_lt hz))⟩

private lemma shifted_deriv_limit {t : ℝ} (ht : t ∉ s.endpoints) (i : Fin N) (k : ℤ) :
    Tendsto (fun z => deriv (s.slit i).Z (shifted (period n) k z)) (𝓝[upper] (t : ℂ))
      (𝓝 ((s.slit i).h₀ (t - k • period n))) := by
  have hl : t - k • period n ≠ s.L i :=
    fun he => ht (Or.inl ⟨(i, k), (sub_eq_iff_eq_add.mp he).symm⟩)
  have hr : t - k • period n ≠ s.R i :=
    fun he => ht (Or.inr ⟨(i, k), (sub_eq_iff_eq_add.mp he).symm⟩)
  have hshift : Tendsto (shifted (period n) k) (𝓝[upper] (t : ℂ))
      (𝓝[upper] ((t - k • period n : ℝ) : ℂ)) := by
    rw [← shifted_real, tendsto_nhdsWithin_iff]
    refine ⟨((continuous_id.sub continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa [upper, shifted] using hz
  exact ((s.slit i).deriv_limit _ hl hr).comp hshift

private lemma extended_deriv_limit {X : ℂ → ℂ} (hX : IsPrimary a n X) {t : ℝ}
    (ht : deriv (Q a n) (g.X₀ t) ≠ 0) :
    Tendsto (deriv (Slit.extend X g.X₀)) (𝓝[upper] (t : ℂ)) (𝓝 (g.D t)) := by
  apply (g.derivative_limit hX ht).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have he : Slit.extend X g.X₀ =ᶠ[𝓝 z] X := by
    filter_upwards [upper_open.mem_nhds hz] with w hw using Slit.extend_of_mem _ _ hw
  exact he.deriv_eq.symm

private lemma extended_im_bound {X : ℂ → ℂ} (hX : IsPrimary a n X) :
    ∃ C : ℝ, ∀ z ∈ upper, |(Slit.extend X g.X₀ z - z).im| ≤ C := by
  obtain ⟨C, hC⟩ := g.displacement hX
  refine ⟨C, fun z hz => ?_⟩
  rw [Slit.extend_of_mem _ _ hz]
  exact (abs_im_le_norm _).trans (hC z hz)

/-- The pointwise identity off the critical values and the translated
endpoints, obtained by taking upper-side derivative limits. -/
theorem density_at {t : ℝ} (hreg : deriv (Q a n) (g.X₀ t) ≠ 0) (ht : t ∉ s.endpoints) :
    g.ρ t + ∑ i, ∑' k : ℤ, s.realTrace i (t - k • period n) = 1 := by
  obtain ⟨X, hX⟩ := primary a g.hn
  obtain ⟨B, hB⟩ := s.partial_bound
  refine periodic_derivative_boundary_real_of_farBounds (Slit.extend X g.X₀)
    (fun i => (s.slit i).Z) (period n) (period_pos g.hn)
    (Slit.diffContOnCl_extend hX.1 (g.X₀_approach hX)) (fun i => (s.slit i).diffContOnCl)
    (fun i => Classical.choice (s.farBounds i)) (extended_im_bound (g := g) hX) s.im_bound
    B hB ?_ t (g.D t) (fun i k => (s.slit i).h₀ (t - k • period n))
    (extended_deriv_limit hX hreg) (s.shifted_deriv_limit ht)
  intro x
  simpa only [Slit.extend_ofReal, sub_im, ofReal_im, sub_zero] using s.trace_cancellation x

/-- Equation (3) on the real line. The exceptional set is countable. -/
theorem density :
    ∀ᵐ x : ℝ, g.ρ x + ∑ i, ∑' k : ℤ, s.realTrace i (x - k • period n) = 1 := by
  filter_upwards [g.countable_critical.ae_notMem volume, s.countable_endpoints.ae_notMem volume]
    with t hc ht
  exact s.density_at hc ht

/-- The countable exceptional sets coincide. In a pole gap the right
endpoint of the left arc and the left endpoint of the right arc bracket
every zero of the height. A third, distinct zero of the slope in this
gap would contradict strict convexity. -/
theorem mem_endpoints_iff_critical (t : ℝ) :
    t ∈ s.endpoints ↔ deriv (Q a n) (g.X₀ t) = 0 := by
  constructor
  · intro ht
    have he := g.X₀_real (s.zero_of_mem_endpoints ht)
    have hr := g.X₀_regular t
    rw [he] at hr ⊢
    have hs : realSlope a n (g.χ.symm t) = 0 := by
      obtain ⟨l, u, r, ha, h⟩ := (s.mem_endpoints_iff t).mp ht
      rcases h with hl | hr
      · rw [hl, g.χ.symm_apply_apply]
        exact g.endpoint_slope ha (by simp)
      · rw [hr, g.χ.symm_apply_apply]
        exact g.endpoint_slope ha (by simp)
    rw [deriv_Q_eq_realSlope a g.hn hr, hs]
    simp
  · intro hc
    let x := g.χ.symm t
    have hz : g.w x = 0 := by
      rw [show x = g.χ.symm t from rfl, ← g.X₀_im, g.critical_real hc, ofReal_im]
    have hx : RegularAt a n x := ((g.inactive x).mp hz).1
    have hs : realSlope a n x = 0 := by
      have hn : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt g.hn
      rw [g.critical_real hc, deriv_Q_eq_realSlope a g.hn hx] at hc
      simpa [hn] using hc
    obtain ⟨u, v, hgap, hux, hxv⟩ := exists_gap a g.hn g.hN hx
    obtain ⟨p, r, ha⟩ := g.arc_at hgap.2.1
    obtain ⟨l, q, hb⟩ := g.arc_at hgap.2.2.1
    have hr : r ≤ x := le_of_not_gt fun h => (ha.positive x ⟨ha.left.trans hux, h⟩).ne' hz
    have hl : x ≤ l := le_of_not_gt fun h => (hb.positive x ⟨h, hxv.trans hb.right⟩).ne' hz
    have hf := strictConvexOn_realSlope a g.hn g.hN (convex_Ioo u v) hgap.2.2.2
    have he : x = r ∨ x = l := by
      rcases strictConvex_zeros hf ⟨hux, hxv⟩ ⟨ha.right, hr.trans_lt hxv⟩
        ⟨hux.trans_le hl, hb.left⟩ hs (g.endpoint_slope ha (by simp))
        (g.endpoint_slope hb (by simp)) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl (le_antisymm (hl.trans h.ge) hr)
    have ht : t = g.χ x := (g.χ.apply_symm_apply t).symm
    apply (s.mem_endpoints_iff t).mpr
    rcases he with h | h
    · exact ⟨p, u, r, ha, Or.inr (ht.trans (congrArg g.χ h))⟩
    · exact ⟨l, v, q, hb, Or.inl (ht.trans (congrArg g.χ h))⟩

/-- The pointwise version of (3) requires exclusion of the endpoints alone. -/
theorem density_of_notMem_endpoints {t : ℝ} (ht : t ∉ s.endpoints) :
    g.ρ t + ∑ i, ∑' k : ℤ, s.realTrace i (t - k • period n) = 1 :=
  s.density_at (fun h => ht ((s.mem_endpoints_iff_critical t).mpr h)) ht

end Krzyz.Phase.Graph.Reps
end
end

end SourceDensityIdentity

/- Original module Krzyz.Fubini. -/
section SourceFubini

/-!
# Fubini for the signed interval average

In inverse phase coordinates the density is a probability kernel
from the open interval to its exterior. The signed integral identity follows by
integrating the signed kernel against a bounded continuous test function.
No values at the two endpoints are prescribed.
-/

section

open Set Filter MeasureTheory

noncomputable section
namespace Krzyz.Average

variable {l r M : ℝ} {ρ F h : ℝ → ℝ}

private theorem measurable_density_pair (l r : ℝ) :
    Measurable (fun p : ℝ × ℝ => density l r p.1 p.2) := by
  have hW : Continuous (fun p : ℝ × ℝ => W l r p.1) :=
    ((continuous_fst.sub continuous_const).mul (continuous_const.sub continuous_fst)).sqrt
  have hS : Continuous (fun p : ℝ × ℝ => S l r p.2) :=
    ((continuous_snd.sub continuous_const).mul (continuous_snd.sub continuous_const)).sqrt
  have hd : Continuous (fun p : ℝ × ℝ => Real.pi * |p.1 - p.2| * S l r p.2) :=
    (continuous_const.mul (continuous_fst.sub continuous_snd).abs).mul hS
  exact hW.measurable.div hd.measurable

/-- The kernel weighted by an integrable, possibly signed interval density
is integrable on the product. Its inner integral of the norm equals the
norm of the weight almost everywhere. -/
theorem integrable_density_prod (hρ : IntegrableOn ρ (Ioo l r))
    (hm : ∀ x ∈ Ioo l r, IntegrableOn (density l r x) (outside l r) ∧
      (∫ t in outside l r, density l r x t) = 1) :
    Integrable (fun p : ℝ × ℝ => ρ p.1 * density l r p.1 p.2)
      ((volume.restrict (Ioo l r)).prod (volume.restrict (outside l r))) := by
  change Integrable ρ (volume.restrict (Ioo l r)) at hρ
  have hi : ∀ᵐ x ∂volume.restrict (Ioo l r), x ∈ Ioo l r :=
    ae_restrict_mem measurableSet_Ioo
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => ρ p.1 * density l r p.1 p.2)
      ((volume.restrict (Ioo l r)).prod (volume.restrict (outside l r))) :=
    hρ.aestronglyMeasurable.comp_fst.mul (measurable_density_pair l r).aestronglyMeasurable
  apply (integrable_prod_iff hmeas).mpr
  constructor
  · filter_upwards [hi] with x hx
    have hi' : Integrable (density l r x) (volume.restrict (outside l r)) := (hm x hx).1
    exact hi'.const_mul (ρ x)
  · apply hρ.norm.congr
    filter_upwards [hi] with x hx
    change ‖ρ x‖ = ∫ t in outside l r, ‖ρ x * density l r x t‖
    calc
      _ = ∫ t in outside l r, ‖ρ x‖ * density l r x t := by
        rw [integral_const_mul, (hm x hx).2, mul_one]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [Regularity.ae_exterior (l := l) (r := r)] with t ht
        rw [norm_mul, Real.norm_eq_abs (density l r x t), abs_of_pos (Regularity.positive hx ht)]

/-- The signed integral identity for the density, with integrability
of both sides. The test function may have either sign. -/
theorem fubini (_hlr : l < r) (hρ : IntegrableOn ρ (Ioo l r))
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
    (hm : ∀ x ∈ Ioo l r, IntegrableOn (density l r x) (outside l r) ∧
      (∫ t in outside l r, density l r x t) = 1)
    (hin : ∀ x ∈ Ioo l r, h x = ρ x)
    (hout : ∀ t ∈ outside l r,
      IntegrableOn (fun x => ρ x * density l r x t) (Ioo l r) ∧
      h t = -(∫ x in Ioo l r, ρ x * density l r x t)) :
    Integrable (fun t => F t * h t) ∧
    IntegrableOn (fun x => ρ x * (F x - H l r F x)) (Ioo l r) ∧
    (∫ t, F t * h t) = ∫ x in Ioo l r, ρ x * (F x - H l r F x) := by
  let μ : Measure ℝ := volume.restrict (Ioo l r)
  let ν : Measure ℝ := volume.restrict (outside l r)
  change Integrable ρ μ at hρ
  have hi : ∀ᵐ x ∂μ, x ∈ Ioo l r := ae_restrict_mem measurableSet_Ioo
  have hext : ∀ᵐ t ∂ν, t ∈ outside l r := Regularity.ae_exterior
  have hf (x : ℝ) : ‖F x‖ ≤ M := by rw [Real.norm_eq_abs]; exact hB _
  let K (p : ℝ × ℝ) := ρ p.1 * density l r p.1 p.2 * F p.2
  have hK : Integrable K (μ.prod ν) :=
    (integrable_density_prod hρ hm).mul_bdd (g := fun p : ℝ × ℝ => F p.2) (c := M)
      (hF.comp continuous_snd).aestronglyMeasurable (Eventually.of_forall (fun p => hf p.2))
  have e1 : (fun x => ∫ t, K (x, t) ∂ν) =ᵐ[μ] fun x => ρ x * H l r F x := by
    filter_upwards [hi] with x hx
    simp only [K, H, ite_eq_left hx, mul_assoc, integral_const_mul, ν]
  have e2 : (fun t => F t * h t) =ᵐ[ν] fun t => -(∫ x, K (x, t) ∂μ) := by
    filter_upwards [hext] with t ht
    simp only [K, μ, (hout t ht).2, mul_neg, integral_mul_const]
    rw [mul_comm]
  have hExt : IntegrableOn (fun t => F t * h t) (outside l r) :=
    hK.integral_prod_right.neg.congr e2.symm
  have e0 : (fun x => F x * h x) =ᵐ[μ] fun x => ρ x * F x := by
    filter_upwards [hi] with x hx
    rw [hin x hx, mul_comm]
  have h0 := hρ.mul_bdd (c := M) hF.aestronglyMeasurable (Eventually.of_forall hf)
  have hInt : IntegrableOn (fun x => F x * h x) (Ioo l r) := h0.congr e0.symm
  have c : (Icc l r)ᶜ = outside l r := by
    ext x
    simp only [mem_compl_iff, mem_Icc, outside, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  have heq : Ioo l r =ᵐ[volume] Icc l r := Ioo_ae_eq_Icc
  have htotal : Integrable (fun x => F x * h x) := by
    rw [← integrableOn_univ, ← union_compl_self (Icc l r), integrableOn_union, c]
    exact ⟨hInt.congr_set_ae heq.symm, hExt⟩
  have h1 := hK.integral_prod_left.congr e1
  have hR : IntegrableOn (fun x => ρ x * (F x - H l r F x)) (Ioo l r) := by
    simp only [mul_sub]
    exact h0.sub h1
  refine ⟨htotal, hR, ?_⟩
  rw [← integral_add_compl (s := Icc l r) measurableSet_Icc htotal, c,
    setIntegral_congr_set heq.symm, integral_congr_ae e0, integral_congr_ae e2,
    integral_neg, ← integral_prod_symm K hK, integral_prod K hK, integral_congr_ae e1]
  simp only [mul_sub]
  rw [integral_sub h0 h1, sub_eq_add_neg]

end Krzyz.Average
end
end

end SourceFubini

/- Original module Krzyz.Horizontal. -/
section SourceHorizontal

/-!
# Horizontal coefficient integrals for the primary inverse
-/

open Complex Metric Set Filter Topology
section
noncomputable section
namespace Krzyz.Phase

variable {n N : ℕ} {f : ℂ → ℂ}

private def line (y t : ℝ) : ℂ := (t : ℂ) + (y : ℂ) * I

private lemma line_im (y t : ℝ) : (line y t).im = y := by simp [line]

private lemma line_add_period (y t : ℝ) (n : ℕ) :
    line y (t + period n) = line y t + period n := by
  simp [line]
  ring

private lemma lift_line_circle (hn : 1 ≤ n) (y θ : ℝ) :
    lift n (line y ((n : ℝ) * θ)) =
      circleMap 0 (Real.exp (-y / n)) θ := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  unfold lift line circleMap
  push_cast
  have he : I * ((n : ℂ) * (θ : ℂ) + (y : ℂ) * I) / n =
      ((-y / n : ℝ) : ℂ) + (θ : ℂ) * I := by
    push_cast
    field_simp
    rw [mul_add, ← mul_assoc I I (y : ℂ), I_mul_I]
    ring
  rw [he, Complex.exp_add]
  push_cast
  ring

private lemma lift_pow (hn : 1 ≤ n) (z : ℂ) :
    (lift n z) ^ n = exp (I * z) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  unfold lift
  rw [← Complex.exp_nat_mul]
  congr 1
  field_simp

private lemma line_exp_periodic (n : ℕ) (y t : ℝ) :
    exp (I * line y (t + period n)) = exp (I * line y t) := by
  rw [line_add_period, mul_add, Complex.exp_add]
  have h : exp (I * (period n : ℂ)) = 1 := by
    unfold period
    push_cast
    simpa [mul_assoc, mul_comm, mul_left_comm] using Complex.exp_nat_mul_two_pi_mul_I n
  simp [h]

private lemma circle_minus_integrand (hn : 1 ≤ n) (y θ : ℝ) (f : ℂ → ℂ) :
    deriv (circleMap 0 (Real.exp (-y / n))) θ *
      ((1 / circleMap 0 (Real.exp (-y / n)) θ ^ (n + 1)) *
        f (circleMap 0 (Real.exp (-y / n)) θ)) =
      I * (exp (-(I * line y ((n : ℝ) * θ))) *
        f (lift n (line y ((n : ℝ) * θ)))) := by
  let z := line y ((n : ℝ) * θ)
  have he : circleMap 0 (Real.exp (-y / n)) θ = lift n z :=
    (lift_line_circle hn y θ).symm
  have hz : lift n z ≠ 0 := by unfold lift; exact exp_ne_zero _
  rw [deriv_circleMap, he]
  have hpow : (lift n z) ^ n = exp (I * z) := lift_pow hn z
  have he' : exp (-(I * z)) = (lift n z ^ n)⁻¹ := by rw [hpow, exp_neg]
  change lift n z * I * ((1 / lift n z ^ (n + 1)) * f (lift n z)) =
    I * (exp (-(I * z)) * f (lift n z))
  rw [he']
  field_simp [hz]
  rw [pow_succ]
  ring

private lemma circle_plus_integrand (hn : 1 ≤ n) (y θ : ℝ) (f : ℂ → ℂ) :
    deriv (circleMap 0 (Real.exp (-y / n))) θ *
      ((circleMap 0 (Real.exp (-y / n)) θ ^ (n - 1) /
        f (circleMap 0 (Real.exp (-y / n)) θ))) =
      I * (exp (I * line y ((n : ℝ) * θ)) /
        f (lift n (line y ((n : ℝ) * θ)))) := by
  let z := line y ((n : ℝ) * θ)
  have he : circleMap 0 (Real.exp (-y / n)) θ = lift n z :=
    (lift_line_circle hn y θ).symm
  have hz : lift n z ≠ 0 := by unfold lift; exact exp_ne_zero _
  rw [deriv_circleMap, he, ← lift_pow hn z]
  have hn' : n - 1 + 1 = n := by omega
  change lift n z * I * (lift n z ^ (n - 1) / f (lift n z)) =
    I * (lift n z ^ n / f (lift n z))
  rw [show lift n z ^ n = lift n z ^ (n - 1) * lift n z by rw [← pow_succ, hn']]
  ring

private lemma atoms_analyticOn (a : Atoms N f) :
    AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) := by
  have h := Krzyz.Trace.atomFn_analyticOn a.node a.mass a.unit (ξ := (1 : ℂ))
  apply h.congr Metric.isOpen_ball
  intro z hz
  simpa [Krzyz.Trace.atomFn, Krzyz.herglotz] using (a.repr z hz).symm

private lemma base_minus_theta (a : Atoms N f) (hn : 1 ≤ n) (y : ℝ) (hy : 0 < y) :
    (∫ θ : ℝ in 0..2 * Real.pi,
      exp (-(I * line y ((n : ℝ) * θ))) * f (lift n (line y ((n : ℝ) * θ)))) =
      (2 * Real.pi : ℂ) * coeff n f := by
  let r := Real.exp (-y / n)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    unfold r
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hy) (by positivity)
  have hd : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) r) :=
    (atoms_analyticOn a).differentiableOn.diffContOnCl_ball
      (Metric.closedBall_subset_ball hr1)
  have hc := hd.circleIntegral_one_div_sub_center_pow_smul hr n
  have he : (∮ z in C((0 : ℂ), r), (1 / (z - 0) ^ (n + 1)) • f z) =
      I * ∫ θ : ℝ in 0..2 * Real.pi,
        exp (-(I * line y ((n : ℝ) * θ))) * f (lift n (line y ((n : ℝ) * θ))) := by
    rw [circleIntegral]
    simp only [sub_zero, smul_eq_mul]
    simp_rw [show r = Real.exp (-y / n) from rfl,
      circle_minus_integrand hn]
    rw [← intervalIntegral.integral_const_mul]
  rw [he] at hc
  have hcoeff : I * (∫ θ : ℝ in 0..2 * Real.pi,
      exp (-(I * line y ((n : ℝ) * θ))) * f (lift n (line y ((n : ℝ) * θ)))) =
      (2 * Real.pi * I) * coeff n f := by
    calc
      _ = (2 * Real.pi * I / n.factorial) * iteratedDeriv n f 0 := by
        simpa [smul_eq_mul] using hc
      _ = (2 * Real.pi * I) * coeff n f := by unfold coeff; ring
  apply (mul_left_cancel₀ I_ne_zero)
  simpa [mul_assoc, mul_comm, mul_left_comm] using hcoeff

private def minusFn (n : ℕ) (y : ℝ) (f : ℂ → ℂ) (t : ℝ) : ℂ :=
  exp (-(I * line y t)) * f (lift n (line y t))

private lemma minusFn_periodic (hn : 1 ≤ n) (y : ℝ) (f : ℂ → ℂ) :
    Function.Periodic (minusFn n y f) (period n) := by
  intro t
  simp only [minusFn, line_add_period, lift_periodic hn]
  have he := line_exp_periodic n y t
  rw [line_add_period] at he
  rw [exp_neg, exp_neg, he]

private lemma base_minus (a : Atoms N f) (hn : 1 ≤ n) (y : ℝ) (hy : 0 < y)
    (c : ℝ) :
    (∫ t : ℝ in c..c + period n, minusFn n y f t) =
      (period n : ℂ) * coeff n f := by
  have hsub := intervalIntegral.smul_integral_comp_mul_left (minusFn n y f) (n : ℝ)
    (a := (0 : ℝ)) (b := 2 * Real.pi)
  have hsub' : (n : ℂ) * (∫ θ : ℝ in 0..2 * Real.pi,
        minusFn n y f ((n : ℝ) * θ)) =
      ∫ t : ℝ in 0..period n, minusFn n y f t := by
    convert hsub using 1
    simp only [mul_zero]
    unfold period
    ring_nf
  have hper := (minusFn_periodic hn y f).intervalIntegral_add_eq c 0
  calc
    (∫ t : ℝ in c..c + period n, minusFn n y f t) =
        ∫ t : ℝ in 0..period n, minusFn n y f t := by simpa using hper
    _ = (n : ℂ) * (∫ θ : ℝ in 0..2 * Real.pi,
        minusFn n y f ((n : ℝ) * θ)) := hsub'.symm
    _ = (period n : ℂ) * coeff n f := by
      rw [show (∫ θ : ℝ in 0..2 * Real.pi,
        minusFn n y f ((n : ℝ) * θ)) = (2 * Real.pi : ℂ) * coeff n f from
        base_minus_theta a hn y hy]
      simp [period]
      ring

private lemma atoms_ne_zero (a : Atoms N f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : f z ≠ 0 := by
  rw [a.repr z hz]
  exact exp_ne_zero _

private lemma base_plus_theta (a : Atoms N f) (hn : 1 ≤ n) (y : ℝ) (hy : 0 < y) :
    (∫ θ : ℝ in 0..2 * Real.pi,
      exp (I * line y ((n : ℝ) * θ)) /
        f (lift n (line y ((n : ℝ) * θ)))) = 0 := by
  let r := Real.exp (-y / n)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    unfold r
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hy) (by positivity)
  have hd0 : DifferentiableOn ℂ (fun z : ℂ => z ^ (n - 1) / f z)
      (Metric.ball (0 : ℂ) 1) := by
    apply DifferentiableOn.div (by fun_prop) (atoms_analyticOn a).differentiableOn
    exact fun z hz => atoms_ne_zero a hz
  have hd : DiffContOnCl ℂ (fun z : ℂ => z ^ (n - 1) / f z)
      (Metric.ball (0 : ℂ) r) :=
    hd0.diffContOnCl_ball (Metric.closedBall_subset_ball hr1)
  have hc := hd.circleIntegral_eq_zero hr.le
  have he : (∮ z in C((0 : ℂ), r), z ^ (n - 1) / f z) =
      I * ∫ θ : ℝ in 0..2 * Real.pi,
        exp (I * line y ((n : ℝ) * θ)) /
          f (lift n (line y ((n : ℝ) * θ))) := by
    rw [circleIntegral]
    simp only [smul_eq_mul]
    simp_rw [show r = Real.exp (-y / n) from rfl, circle_plus_integrand hn]
    rw [← intervalIntegral.integral_const_mul]
  rw [he] at hc
  exact (mul_eq_zero.mp hc).resolve_left I_ne_zero

private def plusFn (n : ℕ) (y : ℝ) (f : ℂ → ℂ) (t : ℝ) : ℂ :=
  exp (I * line y t) / f (lift n (line y t))

private lemma plusFn_periodic (hn : 1 ≤ n) (y : ℝ) (f : ℂ → ℂ) :
    Function.Periodic (plusFn n y f) (period n) := by
  intro t
  simp only [plusFn, line_add_period, lift_periodic hn]
  rw [← line_add_period]
  exact congrArg (fun z => z / f (lift n (line y t))) (line_exp_periodic n y t)

private lemma base_plus (a : Atoms N f) (hn : 1 ≤ n) (y : ℝ) (hy : 0 < y)
    (c : ℝ) :
    (∫ t : ℝ in c..c + period n, plusFn n y f t) = 0 := by
  have hsub := intervalIntegral.smul_integral_comp_mul_left (plusFn n y f) (n : ℝ)
    (a := (0 : ℝ)) (b := 2 * Real.pi)
  have hsub' : (n : ℂ) * (∫ θ : ℝ in 0..2 * Real.pi,
        plusFn n y f ((n : ℝ) * θ)) =
      ∫ t : ℝ in 0..period n, plusFn n y f t := by
    convert hsub using 1
    simp only [mul_zero]
    unfold period
    ring_nf
  have hper := (plusFn_periodic hn y f).intervalIntegral_add_eq c 0
  calc
    (∫ t : ℝ in c..c + period n, plusFn n y f t) =
        ∫ t : ℝ in 0..period n, plusFn n y f t := by simpa using hper
    _ = (n : ℂ) * (∫ θ : ℝ in 0..2 * Real.pi,
        plusFn n y f ((n : ℝ) * θ)) := hsub'.symm
    _ = 0 := by rw [show (∫ θ : ℝ in 0..2 * Real.pi,
        plusFn n y f ((n : ℝ) * θ)) = 0 from base_plus_theta a hn y hy]; ring

private lemma upper_ball_of_bounds (K : Set ℂ) (δ M : ℝ) (hδ : 0 < δ)
    (hb : ∀ z ∈ K, δ ≤ z.im ∧ ‖z‖ ≤ M) :
    ∃ H R : ℝ, 0 < R ∧ K ⊆ Metric.ball ((H : ℂ) * I) R ∧
      Metric.ball ((H : ℂ) * I) R ⊆ Krzyz.Slit.upper := by
  let H := M ^ 2 / δ + δ + 1
  let R := H - δ / 2
  have hHδ : M ^ 2 < H * δ := by
    dsimp [H]
    have he : δ ≠ 0 := ne_of_gt hδ
    field_simp
    nlinarith [sq_nonneg δ]
  have hR : 0 < R := by
    dsimp [R, H]
    have hM : 0 ≤ M ^ 2 / δ := div_nonneg (sq_nonneg _) hδ.le
    linarith
  refine ⟨H, R, hR, ?_, ?_⟩
  · intro z hz
    obtain ⟨hzim, hznorm⟩ := hb z hz
    have hsq : ‖z - (H : ℂ) * I‖ ^ 2 = ‖z‖ ^ 2 + H ^ 2 - 2 * H * z.im := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      ring
    have hnormsq : ‖z‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg z]
    have hlt : ‖z - (H : ℂ) * I‖ ^ 2 < R ^ 2 := by
      rw [hsq]
      dsimp [R]
      nlinarith [sq_nonneg δ]
    have hnorm : ‖z - (H : ℂ) * I‖ < R := by nlinarith [norm_nonneg (z - (H : ℂ) * I)]
    simpa [Metric.mem_ball, dist_eq_norm] using hnorm
  · intro z hz
    have hn : ‖z - (H : ℂ) * I‖ < R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hi := abs_im_le_norm (z - (H : ℂ) * I)
    have hi' : |z.im - H| < R := by
      simpa [Complex.sub_im, Complex.mul_im] using lt_of_le_of_lt hi hn
    have hh : δ / 2 < z.im := by
      have := (abs_lt.mp hi').1
      dsimp [R] at this
      linarith
    exact lt_of_lt_of_le (by linarith : 0 < δ / 2) (le_of_lt hh)

private lemma primary_im_ge (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X) {q : ℂ}
    (hq : q ∈ Krzyz.Slit.upper) : q.im ≤ (X q).im := by
  obtain ⟨hXu, hQ, _, _⟩ := hX.2 q hq
  have hY : 0 ≤ (Y a n (X q)).im := by
    simpa only [Y, diskY, term] using
      im_diskY a (lift_disk hn hXu)
  have hqi := congrArg Complex.im hQ
  change (X q).im - (Y a n (X q)).im = q.im at hqi
  linarith

private lemma primary_path_ball (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X) (y : ℝ) (hy : 0 < y) (c : ℝ) :
    ∃ H R : ℝ, 0 < R ∧
      (∀ t ∈ Icc c (c + period n), X (line y t) ∈ Metric.ball ((H : ℂ) * I) R) ∧
      (∀ t ∈ Icc (X (line y c)).re ((X (line y c)).re + period n),
        line (X (line y c)).im t ∈ Metric.ball ((H : ℂ) * I) R) ∧
      Metric.ball ((H : ℂ) * I) R ⊆ Krzyz.Slit.upper := by
  let z₀ := X (line y c)
  let S : Set ℂ := (fun t : ℝ => X (line y t)) '' Icc c (c + period n)
  let T : Set ℂ := (line z₀.im) '' Icc z₀.re (z₀.re + period n)
  let K := S ∪ T
  have hline (h : ℝ) : Continuous (line h) := by unfold line; fun_prop
  have hXline : Continuous (fun t : ℝ => X (line y t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hX.1 _ (by simpa [Krzyz.Slit.upper, line_im] using hy)).continuousAt.comp
      (hline y).continuousAt
  have hK : IsCompact K :=
    (isCompact_Icc.image hXline).union
      (isCompact_Icc.image (hline z₀.im))
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hK.isBounded
  have hbounds : ∀ z ∈ K, y ≤ z.im ∧ ‖z‖ ≤ M := by
    intro z hz
    have hznorm : ‖z‖ ≤ M := by
      have hball := hM hz
      simpa [Metric.mem_closedBall, dist_zero_right] using hball
    constructor
    · rcases hz with hS | hT
      · obtain ⟨t, ht, rfl⟩ := hS
        simpa [line_im] using primary_im_ge a hn hX
          (by simpa [Krzyz.Slit.upper, line_im] using hy : line y t ∈ Krzyz.Slit.upper)
      · obtain ⟨t, ht, rfl⟩ := hT
        have hq : line y c ∈ Krzyz.Slit.upper := by
          simpa [Krzyz.Slit.upper, line_im] using hy
        simpa [line_im, z₀] using primary_im_ge a hn hX hq
    · exact hznorm
  obtain ⟨H, R, hR, hKB, hBU⟩ := upper_ball_of_bounds K y M hy hbounds
  refine ⟨H, R, hR, ?_, ?_, hBU⟩
  · intro t ht
    exact hKB (Or.inl ⟨t, ht, rfl⟩)
  · intro t ht
    exact hKB (Or.inr ⟨t, ht, rfl⟩)

private lemma hasDerivAt_comp_line {A : ℂ → ℂ} {A' : ℂ} (y t : ℝ)
    (hA : HasDerivAt A A' (line y t)) :
    HasDerivAt (fun s : ℝ => A (line y s)) A' t := by
  have hlin : HasDerivAt (fun s : ℂ => s + (y : ℂ) * I) 1 (t : ℂ) :=
    (hasDerivAt_id' (t : ℂ)).add_const ((y : ℂ) * I)
  have hA' : HasDerivAt A A' ((t : ℂ) + (y : ℂ) * I) := hA
  have h := hA'.comp (t : ℂ) hlin
  simpa only [Function.comp_def, line, mul_one] using h.comp_ofReal

private def minusG (n : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  exp (-(I * z)) * f (lift n z)

private def plusG (n : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  exp (I * z) / f (lift n z)

private lemma minusG_analyticOn (a : Atoms N f) (hn : 1 ≤ n) :
    AnalyticOnNhd ℂ (minusG n f) Krzyz.Slit.upper := by
  intro z hz
  have hf : AnalyticAt ℂ (fun z => f (lift n z)) z :=
    ((atoms_analyticOn a) _ (lift_disk hn hz)).comp (analytic_lift n z)
  exact ((analyticAt_const.mul analyticAt_id).neg.cexp').mul hf

private lemma plusG_analyticOn (a : Atoms N f) (hn : 1 ≤ n) :
    AnalyticOnNhd ℂ (plusG n f) Krzyz.Slit.upper := by
  intro z hz
  have hf : AnalyticAt ℂ (fun z => f (lift n z)) z :=
    ((atoms_analyticOn a) _ (lift_disk hn hz)).comp (analytic_lift n z)
  exact ((analyticAt_const.mul analyticAt_id).cexp').div hf
    (atoms_ne_zero a (lift_disk hn hz))

private lemma minusG_primary (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X) {q : ℂ}
    (hq : q ∈ Krzyz.Slit.upper) :
    minusG n f (X q) = exp (-(I * q)) := by
  obtain ⟨hz, heq, _, _⟩ := hX.2 q hq
  have he : -(I * q) = -(I * X q) + I * Y a n (X q) := by
    conv_lhs => rw [← heq]
    unfold Q
    ring
  rw [he, Complex.exp_add, phase_eq a hn hz]
  rfl

private lemma plusG_primary (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X) {q : ℂ}
    (hq : q ∈ Krzyz.Slit.upper) :
    plusG n f (X q) = exp (I * q) := by
  obtain ⟨hz, heq, _, _⟩ := hX.2 q hq
  have he : I * q = I * X q - I * Y a n (X q) := by
    conv_lhs => rw [← heq]
    unfold Q
    ring
  rw [he, Complex.exp_sub, phase_eq a hn hz]
  rfl

private lemma primary_integral_eq_base (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X) (G : ℂ → ℂ)
    (hG : AnalyticOnNhd ℂ G Krzyz.Slit.upper)
    (y : ℝ) (hy : 0 < y) (c : ℝ) :
    (∫ t : ℝ in c..c + period n,
      G (X (line y t)) * deriv X (line y t)) =
    ∫ t : ℝ in (X (line y c)).re..(X (line y c)).re + period n,
      G (line (X (line y c)).im t) := by
  obtain ⟨H, R, hR, hpath, hstraight, hBU⟩ := primary_path_ball a hn hX y hy c
  let B := Metric.ball ((H : ℂ) * I) R
  obtain ⟨F, hF⟩ := (hG.differentiableOn.mono hBU).isExactOn_ball
  have hline (h : ℝ) : Continuous (line h) := by unfold line; fun_prop
  have hqu (t : ℝ) : line y t ∈ Krzyz.Slit.upper := by
    simpa [Krzyz.Slit.upper, line_im] using hy
  have hXline : Continuous (fun t : ℝ => X (line y t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hX.1 _ (hqu t)).continuousAt.comp (hline y).continuousAt
  have hGpath : Continuous (fun t : ℝ => G (X (line y t))) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((hG _ (hX.2 _ (hqu t)).1).continuousAt.comp
      (hX.1 _ (hqu t)).continuousAt).comp (hline y).continuousAt
  have hdXpath : Continuous (fun t : ℝ => deriv X (line y t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((hX.1 _ (hqu t)).deriv.continuousAt).comp (hline y).continuousAt
  have hintpath : IntervalIntegrable
      (fun t : ℝ => G (X (line y t)) * deriv X (line y t)) MeasureTheory.volume c (c + period n) :=
    (hGpath.mul hdXpath).intervalIntegrable _ _
  have hderivpath (t : ℝ) (ht : t ∈ uIcc c (c + period n)) :
      HasDerivAt (fun s : ℝ => F (X (line y s)))
        (G (X (line y t)) * deriv X (line y t)) t := by
    have ht' : t ∈ Icc c (c + period n) := by
      have hle : c ≤ c + period n :=
        le_add_of_nonneg_right (by unfold period; positivity)
      simpa only [uIcc_of_le hle] using ht
    have hFX : HasDerivAt (fun q : ℂ => F (X q))
        (G (X (line y t)) * deriv X (line y t)) (line y t) := by
      convert (hF _ (hpath t ht')).comp _
        ((hX.1 _ (hqu t)).differentiableAt.hasDerivAt) using 1
      simp [Function.comp_def]
    exact hasDerivAt_comp_line y t hFX
  have hpathint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderivpath hintpath
  let z₀ := X (line y c)
  have hz₀u : z₀ ∈ Krzyz.Slit.upper := (hX.2 _ (hqu c)).1
  have hz₀pos : 0 < z₀.im := hz₀u
  have hGstraight : Continuous (fun t : ℝ => G (line z₀.im t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hG _ (by simpa [Krzyz.Slit.upper, line_im] using hz₀pos)).continuousAt.comp
      (hline z₀.im).continuousAt
  have hintstraight : IntervalIntegrable (fun t : ℝ => G (line z₀.im t)) MeasureTheory.volume
      z₀.re (z₀.re + period n) := hGstraight.intervalIntegrable _ _
  have hderivstraight (t : ℝ) (ht : t ∈ uIcc z₀.re (z₀.re + period n)) :
      HasDerivAt (fun s : ℝ => F (line z₀.im s)) (G (line z₀.im t)) t := by
    have ht' : t ∈ Icc z₀.re (z₀.re + period n) := by
      have hle : z₀.re ≤ z₀.re + period n :=
        le_add_of_nonneg_right (by unfold period; positivity)
      simpa only [uIcc_of_le hle] using ht
    exact hasDerivAt_comp_line z₀.im t (hF _ (hstraight t ht'))
  have hstraightint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    hderivstraight hintstraight
  have hstart : line z₀.im z₀.re = z₀ := by simp [line]
  have hend : line z₀.im (z₀.re + period n) = z₀ + period n := by
    rw [line_add_period, hstart]
  have hXend : X (line y (c + period n)) = z₀ + period n := by
    rw [line_add_period]
    exact (hX.2 _ (hqu c)).2.2.2
  rw [hXend] at hpathint
  rw [hstart, hend] at hstraightint
  exact hpathint.trans hstraightint.symm

theorem horizontal_minus (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X)
    (y : ℝ) (hy : 0 < y) (c : ℝ) :
    (∫ t : ℝ in c..c + period n,
      deriv X ((t : ℂ) + (y : ℂ) * I) *
        exp (-(I * ((t : ℂ) + (y : ℂ) * I)))) =
      (period n : ℂ) * coeff n f := by
  let z₀ := X (line y c)
  have hq (t : ℝ) : line y t ∈ Krzyz.Slit.upper := by
    simpa [Krzyz.Slit.upper, line_im] using hy
  have hz₀ : 0 < z₀.im := (hX.2 _ (hq c)).1
  calc
    (∫ t : ℝ in c..c + period n,
      deriv X ((t : ℂ) + (y : ℂ) * I) *
        exp (-(I * ((t : ℂ) + (y : ℂ) * I)))) =
      ∫ t : ℝ in c..c + period n,
        minusG n f (X (line y t)) * deriv X (line y t) := by
        congr 1
        funext t
        change deriv X (line y t) * exp (-(I * line y t)) =
          minusG n f (X (line y t)) * deriv X (line y t)
        rw [minusG_primary a hn hX (hq t)]
        ring
    _ = ∫ t : ℝ in z₀.re..z₀.re + period n, minusG n f (line z₀.im t) :=
      primary_integral_eq_base a hn hX (minusG n f) (minusG_analyticOn a hn) y hy c
    _ = (period n : ℂ) * coeff n f := by
      simpa only [minusG, minusFn] using base_minus a hn z₀.im hz₀ z₀.re

theorem horizontal_plus (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X)
    (y : ℝ) (hy : 0 < y) (c : ℝ) :
    (∫ t : ℝ in c..c + period n,
      deriv X ((t : ℂ) + (y : ℂ) * I) *
        exp (I * ((t : ℂ) + (y : ℂ) * I))) = 0 := by
  let z₀ := X (line y c)
  have hq (t : ℝ) : line y t ∈ Krzyz.Slit.upper := by
    simpa [Krzyz.Slit.upper, line_im] using hy
  have hz₀ : 0 < z₀.im := (hX.2 _ (hq c)).1
  calc
    (∫ t : ℝ in c..c + period n,
      deriv X ((t : ℂ) + (y : ℂ) * I) *
        exp (I * ((t : ℂ) + (y : ℂ) * I))) =
      ∫ t : ℝ in c..c + period n,
        plusG n f (X (line y t)) * deriv X (line y t) := by
        congr 1
        funext t
        change deriv X (line y t) * exp (I * line y t) =
          plusG n f (X (line y t)) * deriv X (line y t)
        rw [plusG_primary a hn hX (hq t)]
        ring
    _ = ∫ t : ℝ in z₀.re..z₀.re + period n, plusG n f (line z₀.im t) :=
      primary_integral_eq_base a hn hX (plusG n f) (plusG_analyticOn a hn) y hy c
    _ = 0 := by simpa only [plusG, plusFn] using base_plus a hn z₀.im hz₀ z₀.re

end Krzyz.Phase
end
end

end SourceHorizontal

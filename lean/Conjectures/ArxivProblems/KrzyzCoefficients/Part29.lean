import Conjectures.ArxivProblems.KrzyzCoefficients.Part28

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

/- Original module Krzyz.CoeffTrace. -/
section SourceCoeffTrace

/-!
# The trace identity for Taylor coefficients

We differentiate at the origin in the two complex variables. The
supporting phase for the objective is then fixed for both variations.
-/

open Set Filter Topology Complex
section
noncomputable section
namespace Krzyz.Trace

variable {n N : ℕ} {v : Fin N → ℂ} {m : Fin N → ℝ} {d e : Direction N}

/-- The second derivative in the parameter is analytic in the disk variable
near zero. It is twice the coefficient of the second power of the parameter. -/
lemma analytic_secondFn (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N) :
    AnalyticAt ℂ (secondFn ξ v m d) 0 := by
  have hswap : AnalyticAt ℂ (fun q : ℂ × ℂ => (q.2, q.1)) (0, 0) :=
    analyticAt_snd.prod analyticAt_fst
  have h : AnalyticAt ℂ (Function.uncurry (fun z t => family ξ v m d t z))
      ((0, 0) : ℂ × ℂ) :=
    AnalyticAt.comp (g := Function.uncurry (family ξ v m d)) (f := fun q : ℂ × ℂ => (q.2, q.1)) (x := (0,0)) (analytic_family ξ v m d) hswap
  have hc := coeff_analyticAt_uncurry (n := 2) h
  have he : secondFn ξ v m d = fun z => (2 : ℂ) *
      coeff 2 (fun t => family ξ v m d t z) := by
    funext z
    unfold secondFn coeff
    norm_num
    ring
  rw [he]
  exact analyticAt_const.mul hc

theorem Pair.coeff_trace (h : Pair n v m d e) (ξ : ℂ) :
    iteratedDeriv 2 (fun t => coeff n (family ξ v m d t)) 0 +
    iteratedDeriv 2 (fun t => coeff n (family ξ v m e t)) 0 = 0 := by
  have hspin : (fun t => coeff n (family ξ v m (spin n N) t)) =
      fun _ => coeff n (atomFn ξ v m) := funext (spin_coeff ξ v m n)
  have hsum : coeff n (fun z => secondFn ξ v m d z + secondFn ξ v m e z) =
      coeff n (secondFn ξ v m (spin n N)) :=
    congrArg (fun a : ℂ => a / (n.factorial : ℂ)) ((h.sum_second ξ).iteratedDeriv_eq n)
  rw [iteratedDeriv_two_coeff_eq_coeff_iteratedDeriv_two (analytic_family ξ v m d),
    iteratedDeriv_two_coeff_eq_coeff_iteratedDeriv_two (analytic_family ξ v m e)]
  change coeff n (secondFn ξ v m d) + coeff n (secondFn ξ v m e) = 0
  rw [← coeff_add (analytic_secondFn ξ v m d) (analytic_secondFn ξ v m e), hsum]
  unfold secondFn
  rw [← iteratedDeriv_two_coeff_eq_coeff_iteratedDeriv_two (analytic_family ξ v m (spin n N)),
    hspin]
  simp [iteratedDeriv_const]

/-- With both paths available, one of the two second derivatives of
the perturbed functional must be positive. -/
theorem no_pair_at_max {L δ : ℝ} {p : Params N} (hδ : 0 < δ)
    (hp : IsMaxOn (perturbed n δ) (domain N L) p) (hv : ∀ j, ‖p.1 j‖ = 1)
    (hm : ∀ j, 0 < p.2 j) (hL : ∑ j, p.2 j < L)
    (h : Pair n p.1 p.2 d e) : False := by
  obtain ⟨ξ, -, hmax⟩ := path_max hp hv hm hL
  exact no_simultaneous_local_maxima
    (coeff_analyticAt_uncurry (n := n) (analytic_family ξ p.1 p.2 d))
    (coeff_analyticAt_uncurry (n := n) (analytic_family ξ p.1 p.2 e))
    (h.coeff_trace ξ) n δ hδ p.2 d.u e.u h.positive (hmax d) (hmax e)

end Krzyz.Trace
end
end

end SourceCoeffTrace

/- Original module Krzyz.Sequence. -/
section SourceSequence

/-!
# Tracking the perturbation in the ambient parameter space
-/

open Set Filter Topology
section
noncomputable section
namespace Krzyz.Perturb

theorem on_compact_set {K : Type*} [TopologicalSpace K]
    [FirstCountableTopology K] {S : Set K} (hc : IsCompact S) (hne : S.Nonempty)
    {J H : K → ℝ} (hJ : Continuous J) (hH : Continuous H) :
    ∃ (x : K) (u : ℕ → K) (t : ℕ → ℝ), x ∈ S ∧ IsMaxOn J S x ∧
      (∀ y ∈ S, IsMaxOn J S y → H y ≤ H x) ∧
      Tendsto u atTop (𝓝 x) ∧
      (∀ i, u i ∈ S) ∧ (∀ i, 0 < t i) ∧
      ∀ i, IsMaxOn (fun z => J z + t i * H z) S (u i) := by
  let : CompactSpace ↥S := isCompact_iff_compactSpace.mp hc
  let : Nonempty ↥S := hne.to_subtype
  let δ (i : ℕ) := 1 / ((i : ℝ) + 1)
  have hδ : ∀ i, 0 < δ i := fun i => by unfold δ; positivity
  obtain ⟨p, a, φ, hp, -, hlim, hy, hymax⟩ :=
    exists_lexicographic_perturbation_limit
      (fun q : S => J q.val) (fun q : S => H q.val)
      (hJ.comp continuous_subtype_val) (hH.comp continuous_subtype_val)
      δ hδ tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨a.val, fun i => (p (φ i)).val, δ ∘ φ, a.property, ?_, ?_,
    (continuous_subtype_val.tendsto a).comp hlim, fun i => (p (φ i)).property,
    fun i => hδ (φ i), ?_⟩
  · exact isMaxOn_iff.mpr fun q hq => hy (mem_univ (⟨q, hq⟩ : S))
  · intro q hq hm
    exact hymax ⟨q, hq⟩ (isMaxOn_iff.mpr (fun r _ => hm r.property))
  · exact fun i => isMaxOn_iff.mpr fun q hq => hp (φ i) (mem_univ (⟨q, hq⟩ : S))

end Krzyz.Perturb
end
end

end SourceSequence

/- Original module Krzyz.Select. -/
section SourceSelect

/-!
# Passing the zero restriction to a selected extremizer

We only need to control the roots at perturbed maxima with all masses
positive and the upper mass constraint inactive. No uniform claim over
all small perturbations is needed.
-/

open Set Filter Topology Complex
section
noncomputable section
namespace Krzyz.Trace

variable {N n : ℕ} {L : ℝ}

/-- The conclusion of the trace argument, before passing to the limit. -/
def InteriorExclusion (n N : ℕ) : Prop :=
  ∀ {L δ : ℝ} {p : Params N}, 0 < δ → IsMaxOn (perturbed n δ) (domain N L) p →
    (∀ j, ‖p.1 j‖ = 1) → (∀ j, 0 < p.2 j) → (∑ j, p.2 j) < L →
    ∀ z : ℂ, ‖z‖ < 1 → A n p.1 p.2 z ≠ 0

theorem limit_selection (cut : Cutoff n L) (hn : 1 ≤ n) (hN : N ≤ n)
    (hd : HasDegree n N) (hmin : ∀ k, 1 ≤ k → k ≤ n → HasDegree n k → N ≤ k)
    (hexcl : InteriorExclusion n N) :
    ∃ p ∈ domain N L, IsMaxOn (gain n) (domain N L) p ∧
      (∀ q ∈ domain N L, IsMaxOn (gain n) (domain N L) q → deviation n q ≤ deviation n p) ∧
      ∀ z : ℂ, ‖z‖ < 1 → A n p.1 p.2 z ≠ 0 := by
  have hne : (domain N L).Nonempty := by
    obtain ⟨f, hf, -, ⟨a⟩⟩ := hd
    exact ⟨(a.node, a.mass), cut.mem hn hf a⟩
  obtain ⟨y, p, t, hy, hgain, hdev, hlim, hp, ht, hpmax⟩ :=
    Perturb.on_compact_set (compact_domain N L) hne (continuous_gain n N)
      (continuous_deviation n N)
  refine ⟨y, hy, hgain, hdev, ?_⟩
  obtain ⟨hi, hs⟩ := interior_of_gain_max cut hn hN hd hmin hy hgain
  have hv (j : Fin N) : Tendsto (fun k => (p k).1 j) atTop (𝓝 (y.1 j)) :=
    ((continuous_apply j).comp continuous_fst).tendsto y |>.comp hlim
  have hm (j : Fin N) : Tendsto (fun k => (p k).2 j) atTop (𝓝 (y.2 j)) :=
    ((continuous_apply j).comp continuous_snd).tendsto y |>.comp hlim
  have hmpos : ∀ᶠ k in atTop, ∀ j, 0 < (p k).2 j :=
    eventually_all.mpr fun j => (hm j).eventually (lt_mem_nhds (hi j))
  have hsum : Tendsto (fun k => ∑ j, (p k).2 j) atTop (𝓝 (∑ j, y.2 j)) :=
    tendsto_finsetSum _ fun j _ => hm j
  apply A_no_interior_zero_limit n hn (fun k => (p k).1)
    (fun k => (p k).2) y.1 y.2 (fun k => (hp k).1) hv hm
  filter_upwards [hmpos, hsum.eventually (gt_mem_nhds hs)] with k hk hlt
  exact hexcl (ht k) (hpmax k) (hp k).1 hk hlt

end Krzyz.Trace
end
end

end SourceSelect

/- Original module Krzyz.Optimal. -/
section SourceOptimal

/-!
# The normalized selection of §1

The only remaining input here is exclusion of interior roots for
perturbed maxima. Rotation preserves the objective and transports
the roots by multiplication by a unit.
-/

open Complex
section
noncomputable section
namespace Krzyz

structure Optimal (n N : ℕ) where
  f : ℂ → ℂ
  extremal : IsExtremal n f
  normalized : Normalized n f
  a : Atoms N f
  maximal : ∀ g, IsExtremal n g → Normalized n g →
    ∀ b : Atoms N g, b.objective n ≤ a.objective n
  circle : ∀ z, Phase.slope a n z = 0 → ‖z‖ = 1

variable {n N : ℕ}

theorem Optimal.gap (o : Optimal n N) (hn : 1 ≤ n) (hN : 1 ≤ N) {u v : ℝ}
    (hg : Phase.Gap o.a n u v) : ∃ x ∈ Set.Ioo u v, Phase.realSlope o.a n x = 0 :=
  hg.exists_slope_zero hn hN o.circle

namespace Trace

theorem exists_optimal_of_exclusion (hn : 1 ≤ n) (hN : N ≤ n)
    (hd : HasDegree n N) (hmin : ∀ k, 1 ≤ k → k ≤ n → HasDegree n k → N ≤ k)
    (hexcl : InteriorExclusion n N) : Nonempty (Optimal n N) := by
  obtain ⟨L, cut⟩ := exists_cutoff n
  obtain ⟨p, hp, hmax, hdev, hno⟩ := limit_selection cut hn hN hd hmin hexcl
  obtain ⟨he, -⟩ := extremal_of_gain_max cut hn hd hp hmax
  obtain ⟨c, hc, hf, h0⟩ := normalize_nodes hn he
  let v (j : Fin N) := p.1 j * c
  have hu (j) : ‖v j‖ = 1 := by simp only [v, norm_mul, hp.1, hc, one_mul]
  obtain ⟨hpos, hinj⟩ := support_full hN hu hp.2.1 hf h0 hmin
  let a : Atoms N (atomFn 1 v p.2) := ⟨v, hinj, hu, p.2, hpos, fun z _ => by
    simp only [atomFn, one_mul]; rfl⟩
  refine ⟨⟨_, hf, h0, a, ?_, ?_⟩⟩
  · intro g hg _ b
    exact hdev (b.node, b.mass) (cut.mem hn hg b) (max_of_representation hn hg b L)
  intro z hz
  have hz' : A n p.1 p.2 (c * z) = 0 := by
    change A n v p.2 z = 0 at hz
    simpa only [A, v, U, mul_assoc] using hz
  have h := A_zero_norm_one n p.1 p.2 hp.1 hno (c * z) hz'
  simpa [norm_mul, hc] using h

end Trace
end Krzyz
end
end

end SourceOptimal

/- Original module Krzyz.Exclusion. -/
section SourceExclusion

/-!
# Selecting a maximizer with the circle property

An interior zero gives the two real directions of the trace argument.
Their coefficient accelerations cancel, while the second derivative
of the perturbation contributes a strictly positive term.
-/

section
namespace Krzyz
variable {n N : ℕ}

theorem Trace.interior_exclusion (hn : 1 ≤ n) (hN : 1 ≤ N) : InteriorExclusion n N := by
  intro L δ p hδ hmax hv hm hL z hz he
  obtain ⟨d, e, pair⟩ := pair_of_A_zero hn hN p.1 p.2 z hv hm hz he
  exact no_pair_at_max hδ hmax hv hm hL pair

/-- Section 1, starting with a minimum support size. -/
theorem exists_optimal (hn : 1 ≤ n) (hN : 1 ≤ N) (hle : N ≤ n)
    (hd : HasDegree n N) (hmin : ∀ k, 1 ≤ k → k ≤ n → HasDegree n k → N ≤ k) :
    Nonempty (Optimal n N) :=
  Trace.exists_optimal_of_exclusion hn hle hd hmin (Trace.interior_exclusion hn hN)

end Krzyz
end

end SourceExclusion

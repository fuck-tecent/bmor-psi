import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import Conjectures.ArxivProblems.KrzyzCoefficients.Part06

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

/- Original module Krzyz.Rotating. -/
section SourceRotating

/-!
# The rotation used to compare second derivatives

The coefficient identity holds even for complex parameters, as a
statement about analytic germs in z.
-/

open Complex Filter Topology
section
noncomputable section
namespace Krzyz.Trace

variable {N : ℕ} {v : Fin N → ℂ} {m : Fin N → ℝ} {ξ : ℂ}

lemma analytic_atom (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) :
    AnalyticAt ℂ (atomFn ξ v m) 0 := by
  have h : AnalyticAt ℂ (fun z => ∑ j, (m j : ℂ) * herglotz (v j) z) 0 :=
    Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (herglotz_analyticAt _)
  exact analyticAt_const.mul h.neg.cexp'

lemma analytic_family (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N) :
    AnalyticAt ℂ (Function.uncurry (family ξ v m d)) ((0,0) : ℂ × ℂ) := by
  let p : ℂ × ℂ := (0,0)
  have ht : AnalyticAt ℂ (fun w : ℂ × ℂ => w.1) p := analyticAt_fst
  have hb (b : ℝ) : AnalyticAt ℂ (fun w : ℂ × ℂ => exp (I * w.1 * b)) p :=
    ((analyticAt_const.mul ht).mul analyticAt_const).cexp'
  have hk (j : Fin N) : AnalyticAt ℂ
      (fun w : ℂ × ℂ => herglotz (v j * exp (I * w.1 * d.b j)) w.2) p := by
    have hprod : AnalyticAt ℂ (fun w : ℂ × ℂ => v j * exp (I * w.1 * d.b j) * w.2) p :=
      (analyticAt_const.mul (hb (d.b j))).mul analyticAt_snd
    exact (analyticAt_const.add hprod).div (analyticAt_const.sub hprod) (by simp [p])
  have hs : AnalyticAt ℂ (fun w : ℂ × ℂ => ∑ j, ((m j : ℂ) + w.1 * d.u j) *
      herglotz (v j * exp (I * w.1 * d.b j)) w.2) p :=
    Finset.analyticAt_fun_sum _ fun j _ =>
      (analyticAt_const.add (ht.mul analyticAt_const)).mul (hk j)
  exact (analyticAt_const.mul (hb d.c)).mul hs.neg.cexp'

private lemma scale_germ (n : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (c : ℂ) :
    iteratedDeriv n (fun z => f (c * z)) 0 = c ^ n * iteratedDeriv n f 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have h : deriv (fun z => f (c * z)) =ᶠ[𝓝 0] fun z => c * deriv f (c * z) := by
      have hc : Tendsto (fun z : ℂ => c * z) (𝓝 0) (𝓝 0) := by
        exact Continuous.tendsto' (by fun_prop) _ _ (mul_zero c)
      filter_upwards [hc.eventually hf.eventually_analyticAt] with z hz
      have hd := hz.differentiableAt.hasDerivAt.comp z ((hasDerivAt_id' z).const_mul c)
      simpa only [Function.comp_def, mul_one, one_mul, mul_comm c] using hd.deriv
    rw [iteratedDeriv_succ', h.iteratedDeriv_eq n, iteratedDeriv_const_mul_field,
      ih hf.deriv, iteratedDeriv_succ', pow_succ]
    ring

theorem spin_coeff (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) (n : ℕ) (t : ℂ) :
    coeff n (family ξ v m (spin n N) t) = coeff n (atomFn ξ v m) := by
  have he : family ξ v m (spin n N) t =
      fun z => exp (-((n : ℂ) * (I * t))) * atomFn ξ v m (exp (I * t) * z) := by
    funext z
    simp only [family, atomFn, spin, ofReal_zero, ofReal_one, ofReal_neg,
      ofReal_natCast, mul_zero, add_zero, mul_one, herglotz, mul_assoc]
    rw [show I * (t * -(n : ℂ)) = -((n : ℂ) * (I * t)) from by ring]
    ring
  rw [he, coeff_const_mul]
  unfold coeff
  rw [scale_germ n (analytic_atom ξ v m), ← Complex.exp_nat_mul, Complex.exp_neg]
  field_simp

end Krzyz.Trace
end
end

end SourceRotating

/- Original module Krzyz.Perturb. -/
section SourcePerturb

/-!
# Compact lexicographic selection by a vanishing perturbation

For continuous real-valued objectives on a nonempty compact first-countable
space, maximizers of `J + δ H` have subsequential limits that first maximize
`J`, then maximize `H` among the `J`-maximizers. The second theorem records a
closed-condition consequence when every `J`-maximizer is in an open interior
region and all perturbed maximizers in that region satisfy the condition.
-/

section
noncomputable section
namespace Krzyz.Perturb

open Filter Topology Set

/-- Choose a maximizer of each positive perturbation. One subsequential limit
is a `J`-maximizer that maximizes `H` among all `J`-maximizers. -/
theorem exists_lexicographic_perturbation_limit
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [FirstCountableTopology K] [Nonempty K]
    (J H : K → ℝ) (hJ : Continuous J) (hH : Continuous H)
    (δ : ℕ → ℝ) (hδpos : ∀ n, 0 < δ n)
    (hδlim : Tendsto δ atTop (𝓝 0)) :
    ∃ (chosen : ℕ → K) (a : K) (φ : ℕ → ℕ),
      (∀ n, IsMaxOn (fun x => J x + δ n * H x) univ (chosen n)) ∧
      StrictMono φ ∧
      Tendsto (chosen ∘ φ) atTop (𝓝 a) ∧
      IsMaxOn J univ a ∧
      (∀ y, IsMaxOn J univ y → H y ≤ H a) := by
  have hpert_exists : ∀ n, ∃ x : K,
      IsMaxOn (fun y => J y + δ n * H y) univ x := by
    intro n
    obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (hJ.add ((continuous_const : Continuous fun _ : K => δ n).mul hH)).continuousOn
    exact ⟨x, hx⟩
  let chosen : ℕ → K := fun n => Classical.choose (hpert_exists n)
  have hchosen (n : ℕ) :
      IsMaxOn (fun y => J y + δ n * H y) univ (chosen n) :=
    Classical.choose_spec (hpert_exists n)
  obtain ⟨a, -, φ, hφ, hlim⟩ :=
    isCompact_univ.tendsto_subseq (fun n => Set.mem_univ (chosen n))
  have hJmax_exists : ∃ y : K, IsMaxOn J univ y := by
    obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hJ.continuousOn
    exact ⟨y, hy⟩
  obtain ⟨y₀, hy₀max⟩ := hJmax_exists
  have hJbound : ∀ y : K, J y ≤ J y₀ := by
    intro y
    exact (isMaxOn_iff.mp hy₀max) y (Set.mem_univ y)

  let xsub : ℕ → K := fun n => chosen (φ n)
  have hxlim : Tendsto xsub atTop (𝓝 a) := by
    simpa [xsub, Function.comp_def] using hlim
  have hδsub : Tendsto (fun n => δ (φ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hδlim.comp hφ.tendsto_atTop
  have hJlim : Tendsto (fun n => J (xsub n)) atTop (𝓝 (J a)) := by
    simpa [Function.comp_def, xsub] using (hJ.tendsto a).comp hlim
  have hHlim : Tendsto (fun n => H (xsub n)) atTop (𝓝 (H a)) := by
    simpa [Function.comp_def, xsub] using (hH.tendsto a).comp hlim
  have hdiff : Tendsto (fun n => H (xsub n) - H y₀) atTop
      (𝓝 (H a - H y₀)) := by
    simpa using hHlim.sub_const (H y₀)
  have hprod : Tendsto (fun n => δ (φ n) * (H (xsub n) - H y₀)) atTop
      (𝓝 0) := by
    simpa using hδsub.mul hdiff
  have hcomparison_limit :
      Tendsto (fun n => J (xsub n) + δ (φ n) * (H (xsub n) - H y₀))
        atTop (𝓝 (J a)) := by
    simpa using hJlim.add hprod
  have hJlower : J y₀ ≤ J a := by
    apply ge_of_tendsto' hcomparison_limit
    intro n
    have hpert := (isMaxOn_iff.mp (hchosen (φ n))) y₀ (Set.mem_univ y₀)
    have hJle := hJbound (xsub n)
    dsimp [xsub] at hpert hJle ⊢
    nlinarith [hpert, hJle]
  have haJmax : IsMaxOn J univ a := by
    apply isMaxOn_iff.mpr
    intro y hy
    exact (hJbound y).trans hJlower

  have haHmax : ∀ y, IsMaxOn J univ y → H y ≤ H a := by
    intro y hymax
    have hy₀le : J y₀ ≤ J y := (isMaxOn_iff.mp hymax) y₀ (Set.mem_univ y₀)
    have hyle : J y ≤ J y₀ := hJbound y
    have hJeq : J y = J y₀ := le_antisymm hyle hy₀le
    have hpoint : ∀ n, H y ≤ H (xsub n) := by
      intro n
      have hpert := (isMaxOn_iff.mp (hchosen (φ n))) y (Set.mem_univ y)
      have hJle := hJbound (xsub n)
      have hmul : δ (φ n) * H y ≤ δ (φ n) * H (xsub n) := by
        dsimp [xsub] at hpert hJle ⊢
        rw [hJeq] at hpert
        nlinarith [hpert, hJle]
      exact le_of_mul_le_mul_left hmul (hδpos (φ n))
    exact ge_of_tendsto' hHlim hpoint
  exact ⟨chosen, a, φ, hchosen, hφ, hxlim, haJmax, haHmax⟩

/-- The selected limit also satisfies a closed condition if every primary
maximizer lies in an open region where all perturbed maximizers satisfy it. -/
theorem exists_lexicographic_limit_with_closed_condition
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [FirstCountableTopology K] [Nonempty K]
    (J H : K → ℝ) (hJ : Continuous J) (hH : Continuous H)
    (δ : ℕ → ℝ) (hδpos : ∀ n, 0 < δ n)
    (hδlim : Tendsto δ atTop (𝓝 0))
    (U C : Set K) (hUopen : IsOpen U) (hCclosed : IsClosed C)
    (hJinside : ∀ x, IsMaxOn J univ x → x ∈ U)
    (hpertgood : ∀ n x,
      IsMaxOn (fun y => J y + δ n * H y) univ x → x ∈ U → x ∈ C) :
    ∃ (chosen : ℕ → K) (a : K) (φ : ℕ → ℕ),
      (∀ n, IsMaxOn (fun x => J x + δ n * H x) univ (chosen n)) ∧
      StrictMono φ ∧
      Tendsto (chosen ∘ φ) atTop (𝓝 a) ∧
      IsMaxOn J univ a ∧
      (∀ y, IsMaxOn J univ y → H y ≤ H a) ∧
      a ∈ C := by
  obtain ⟨chosen, a, φ, hchosen, hφ, hlim, haJmax, haHmax⟩ :=
    exists_lexicographic_perturbation_limit J H hJ hH δ hδpos hδlim
  have haU : a ∈ U := hJinside a haJmax
  have hUevent : ∀ᶠ n in atTop, (chosen ∘ φ) n ∈ U :=
    hlim.eventually (hUopen.mem_nhds haU)
  have hCevent : ∀ᶠ n in atTop, (chosen ∘ φ) n ∈ C :=
    hUevent.mono fun n hn => hpertgood (φ n) (chosen (φ n)) (hchosen (φ n)) hn
  have haC : a ∈ C := hCclosed.mem_of_tendsto hlim hCevent
  exact ⟨chosen, a, φ, hchosen, hφ, hlim, haJmax, haHmax, haC⟩

end Krzyz.Perturb
end
end

end SourcePerturb

/- Original module Krzyz.Parameter. -/
section SourceParameter

/-!
# A compact parameter space for the perturbation

We maximize the norm of the coefficient directly. For each configuration
multiplying the function by a phase can make the coefficient real and
nonpositive, without changing either the mass vector or the norm.
-/

open Set Filter Topology Complex
section
noncomputable section
namespace Krzyz.Trace

abbrev Params (N : ℕ) := (Fin N → ℂ) × (Fin N → ℝ)

def domain (N : ℕ) (L : ℝ) : Set (Params N) :=
  {p | (∀ j, ‖p.1 j‖ = 1) ∧ (∀ j, 0 ≤ p.2 j) ∧ (∑ j, p.2 j) ≤ L}

variable {n N : ℕ} {L δ : ℝ} {v : Fin N → ℂ} {m : Fin N → ℝ} {f : ℂ → ℂ}

theorem compact_domain (N : ℕ) (L : ℝ) : IsCompact (domain N L) := by
  have h1 : IsCompact (univ.pi (fun _ : Fin N => Metric.sphere (0 : ℂ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_sphere _ _)
  have h2 : IsCompact (univ.pi (fun _ : Fin N => Icc 0 L)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  apply (h1.prod h2).of_isClosed_subset
  · have h₁ : IsClosed {p : Params N | ∀ j, ‖p.1 j‖ = 1} := by
      rw [ofPred_forall]
      exact isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const
    have h₂ : IsClosed {p : Params N | ∀ j, 0 ≤ p.2 j} := by
      rw [ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop)
    have h₃ : IsClosed {p : Params N | (∑ j, p.2 j) ≤ L} :=
      isClosed_le (by fun_prop) continuous_const
    exact h₁.inter (h₂.inter h₃)
  · rintro p ⟨hv, hm, hL⟩
    have hle (j : Fin N) : p.2 j ≤ L :=
      (Finset.single_le_sum (fun i _ => hm i) (Finset.mem_univ j)).trans hL
    exact ⟨fun j _ => by simpa only [Metric.mem_sphere, dist_zero_right] using hv j,
      fun j _ => ⟨hm j, hle j⟩⟩

def gain (n : ℕ) (p : Params N) : ℝ := ‖coeff n (atomFn 1 p.1 p.2)‖

def deviation (n : ℕ) (p : Params N) : ℝ := ∑ j, (p.2 j - 1 / (n : ℝ)) ^ 2

def perturbed (n : ℕ) (δ : ℝ) (p : Params N) : ℝ := gain n p + δ * deviation n p

lemma continuous_deviation (n N : ℕ) : Continuous (deviation (N := N) n) := by
  unfold deviation
  fun_prop

lemma gain_of_representation (a : Atoms N f) (n : ℕ) :
    gain n (a.node, a.mass) = ‖coeff n f‖ := by
  have he : atomFn 1 a.node a.mass =ᶠ[𝓝 0] f := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    rw [a.repr z hz, atomFn, one_mul]
    rfl
  simp only [gain, coeff, he.iteratedDeriv_eq n]

lemma gain_zero (hn : 1 ≤ n) (v : Fin N → ℂ) :
    gain n (v, 0) = 0 := by
  have he : atomFn 1 v 0 = fun _ => 1 := by funext z; simp [atomFn]
  simp [gain, he, coeff, iteratedDeriv_const, Nat.ne_of_gt hn]

lemma atom_scale (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) (n : ℕ) :
    coeff n (atomFn ξ v m) = ξ * coeff n (atomFn 1 v m) := by
  rw [← coeff_const_mul]
  congr 1
  funext z
  simp [atomFn]

lemma rotate_nodes (c : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) :
    atomFn 1 (fun j => v j * c) m = fun z => atomFn 1 v m (c * z) := by
  funext z
  simp only [atomFn, herglotz, mul_assoc]

/-- Normalize the coefficient by a rotation of the nodes alone. -/
lemma normalize_nodes (hn : 1 ≤ n) (he : IsExtremal n (atomFn 1 v m)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ IsExtremal n (atomFn 1 (fun j => v j * c) m) ∧
      Normalized n (atomFn 1 (fun j => v j * c) m) := by
  let w := coeff n (atomFn 1 v m)
  have hp : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) (lower_of_extremal hn he)
  have hnorm : ‖-(‖w‖ : ℂ) / w‖ = 1 := by
    rw [norm_div, norm_neg, Complex.norm_of_nonneg (norm_nonneg _), div_self hp.ne']
  obtain ⟨c, hc, hpow⟩ := unit_nth_root hn hnorm
  refine ⟨c, hc, ?_⟩
  rw [rotate_nodes]
  have hcoeff : coeff n (fun z => atomFn 1 v m (c * z)) = -(‖w‖ : ℂ) := by
    rw [coeff_scale he.1.1 hc.le, hpow]
    exact div_mul_cancel₀ _ (norm_pos_iff.mp hp)
  have hsize : ‖coeff n (fun z => atomFn 1 v m (c * z))‖ = ‖w‖ := by
    rw [hcoeff, norm_neg, Complex.norm_of_nonneg (norm_nonneg _)]
  refine ⟨⟨?_, fun g hg => (he.2 g hg).trans_eq hsize.symm⟩, ?_, ?_⟩
  · simpa using admissible_rotate he.1 (ζ := 1) norm_one hc
  · have ha : atomFn 1 v m 0 = (Real.exp (-(∑ j, m j)) : ℂ) := by
      simp [atomFn, herglotz]
    dsimp only
    rw [mul_zero, ha, Complex.norm_of_nonneg (Real.exp_pos _).le]
  · rw [hsize]
    exact hcoeff

end Krzyz.Trace
end
end

end SourceParameter

/- Original module Krzyz.Moving. -/
section SourceMoving

/-!
# Differentiating along a straight atomic variation

All derivatives in the path parameter are complex derivatives of germs.
No boundary integrals are differentiated.
-/

open Complex Filter Topology
section
noncomputable section
namespace Krzyz.Trace

variable {N : ℕ} {v : Fin N → ℂ} {m : Fin N → ℝ} {ξ z t : ℂ}

def moving (v b t : ℂ) : ℂ := v * exp (I * t * b)

def velocity (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N) (z t : ℂ) : ℂ :=
  (d.c : ℂ) + ∑ j, (((m j : ℂ) + t * d.u j) * d.b j *
    U (moving (v j) (d.b j) t) z + I * d.u j * herglotz (moving (v j) (d.b j) t) z)

def acceleration (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N) (z : ℂ) : ℂ :=
  ∑ j, (2 * d.b j * d.u j * U (v j) z +
    I * m j * (d.b j : ℂ) ^ 2 * U (v j) z * herglotz (v j) z)

lemma moving_mul_deriv (v b z t : ℂ) :
    HasDerivAt (fun w => moving v b w * z) (I * b * (moving v b t * z)) t := by
  have h := (((((hasDerivAt_id' t).const_mul I).mul_const b).cexp).const_mul v).mul_const z
  convert h using 1
  · rfl
  unfold moving
  ring

lemma kernel_deriv {v b : ℂ} (h : moving v b t * z ≠ 1) :
    HasDerivAt (fun w => herglotz (moving v b w) z)
      (-I * b * U (moving v b t) z) t := by
  have hd := moving_mul_deriv v b z t
  have he := (hd.const_add 1).fun_div (hd.const_sub 1) (sub_ne_zero.mpr h.symm)
  convert he using 1
  · rfl
  unfold U
  ring

lemma angular_deriv {v b : ℂ} (h : moving v b t * z ≠ 1) :
    HasDerivAt (fun w => U (moving v b w) z)
      (I * b * U (moving v b t) z * herglotz (moving v b t) z) t := by
  have hd := moving_mul_deriv v b z t
  have hn := sub_ne_zero.mpr h.symm
  have he := (hd.const_mul (-2)).fun_div ((hd.const_sub 1).pow 2) (pow_ne_zero _ hn)
  convert he using 1
  · rfl
  unfold U herglotz
  simp only [Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  ring

lemma velocity_deriv (d : Direction N) (h : ∀ j, v j * z ≠ 1) :
    HasDerivAt (velocity v m d z) (acceleration v m d z) 0 := by
  unfold velocity acceleration
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum
  intro j _
  have hn : moving (v j) (d.b j) 0 * z ≠ 1 := by simpa [moving] using h j
  have hv := (angular_deriv hn)
  have hu := kernel_deriv hn
  have hmu := (((hasDerivAt_id' (0 : ℂ)).mul_const (d.u j : ℂ)).const_add
    (m j : ℂ)).mul_const (d.b j : ℂ)
  convert (hmu.fun_mul hv).fun_add (hu.const_mul (I * d.u j)) using 1
  simp only [moving, mul_zero, zero_mul, exp_zero, mul_one]
  ring_nf
  simp [I_sq]
  ring

lemma velocity_zero (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N) (z : ℂ) :
    velocity v m d z 0 = field v m d z := by
  simp [velocity, moving, field]

lemma family_zero (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N) :
    family ξ v m d 0 = atomFn ξ v m := by
  funext z
  simp [family, atomFn]

lemma family_deriv (ξ : ℂ) (d : Direction N) (h : ∀ j, moving (v j) (d.b j) t * z ≠ 1) :
    HasDerivAt (fun w => family ξ v m d w z)
      (I * velocity v m d z t * family ξ v m d t z) t := by
  let J (j : Fin N) (w : ℂ) :=
    ((m j : ℂ) + w * d.u j) * herglotz (moving (v j) (d.b j) w) z
  let L (j : Fin N) := ((m j : ℂ) + t * d.u j) * d.b j * U (moving (v j) (d.b j) t) z +
    I * d.u j * herglotz (moving (v j) (d.b j) t) z
  have hd (j : Fin N) : HasDerivAt (J j) (-I * L j) t := by
    have hu := ((hasDerivAt_id' t).mul_const (d.u j : ℂ)).const_add (m j : ℂ)
    convert hu.fun_mul (kernel_deriv (h j)) using 1
    unfold L
    ring_nf
    simp [I_sq]
  have he := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hd j)
  rw [← Finset.mul_sum] at he
  have hξ := (((hasDerivAt_id' t).const_mul I).mul_const (d.c : ℂ)).cexp.const_mul ξ
  convert hξ.fun_mul he.neg.cexp using 1
  · rfl
  change I * ((d.c : ℂ) + ∑ j, L j) * (ξ * exp (I * t * d.c) * exp (-(∑ j, J j t))) = _
  simp only [Pi.neg_apply]
  ring

lemma second_at_zero (ξ : ℂ) (m : Fin N → ℝ) (d : Direction N) (h : ∀ j, v j * z ≠ 1) :
    iteratedDeriv 2 (fun w => family ξ v m d w z) 0 =
      (I * acceleration v m d z - field v m d z ^ 2) * atomFn ξ v m z := by
  have h0 : ∀ j, moving (v j) (d.b j) 0 * z ≠ 1 := by simpa [moving] using h
  have he : deriv (fun w => family ξ v m d w z) =ᶠ[𝓝 (0 : ℂ)]
      fun t => I * velocity v m d z t * family ξ v m d t z := by
    have hdom : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j, moving (v j) (d.b j) t * z ≠ 1 :=
      eventually_all.mpr fun j => (moving_mul_deriv (v j) (d.b j) z 0).continuousAt.eventually_ne (h0 j)
    exact hdom.mono fun _ ht => (family_deriv ξ d (m := m) ht).deriv
  have hd := ((velocity_deriv d (m := m) h).const_mul I).fun_mul (family_deriv ξ d (m := m) h0)
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one, he.deriv_eq,
    hd.deriv, velocity_zero, family_zero]
  ring_nf
  simp [I_sq]
  ring

end Krzyz.Trace
end
end

end SourceMoving

/- Original module Krzyz.Feasible. -/
section SourceFeasible

/-!
# Real paths through a perturbed maximizer

Work with the absolute value on the compact domain. At a maximizer a
single choice of the unit multiplier makes its value equal to minus the
real part. This real objective is bounded by the norm at every other
point of every path.
-/

open Complex Set Filter Topology
section
noncomputable section
namespace Krzyz.Trace

variable {n N : ℕ} {L δ : ℝ} {v : Fin N → ℂ} {m : Fin N → ℝ} {ξ : ℂ}

def shift (p : Params N) (d : Direction N) (t : ℝ) : Params N :=
  (fun j => moving (p.1 j) (d.b j) t, fun j => p.2 j + t * d.u j)

lemma turn_unit (t b : ℝ) : ‖exp (I * t * b)‖ = 1 := by
  rw [norm_exp]
  simp [mul_re]

lemma feasible {p : Params N} (hv : ∀ j, ‖p.1 j‖ = 1) (hm : ∀ j, 0 < p.2 j)
    (hL : ∑ j, p.2 j < L) (d : Direction N) :
    ∀ᶠ t in 𝓝 (0 : ℝ), shift p d t ∈ domain N L := by
  have hi : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, 0 < p.2 j + t * d.u j := by
    apply eventually_all.mpr
    intro j
    have hc : Continuous (fun t : ℝ => p.2 j + t * d.u j) := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hm j))
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∑ j, (p.2 j + t * d.u j) < L := by
    have hc : Continuous (fun t : ℝ => ∑ j, (p.2 j + t * d.u j)) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hL))
  filter_upwards [hi, hs] with t ht hl
  refine ⟨fun j => ?_, fun j => (ht j).le, hl.le⟩
  simp [shift, moving, turn_unit, hv]

lemma family_shift (ξ : ℂ) (p : Params N) (d : Direction N) (t : ℝ) :
    family ξ p.1 p.2 d t =
      atomFn (ξ * exp (I * t * d.c)) (shift p d t).1 (shift p d t).2 := by
  funext z
  simp only [atomFn, family, shift, moving, ofReal_add, ofReal_mul]

lemma supporting_phase (w : ℂ) : ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ -(ξ * w).re = ‖w‖ := by
  by_cases hw : w = 0
  · exact ⟨1, norm_one, by simp [hw]⟩
  refine ⟨-↑‖w‖ / w, ?_, ?_⟩
  · rw [norm_div, norm_neg, Complex.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hw)]
  · rw [div_mul_cancel₀ _ hw, neg_re, ofReal_re, neg_neg]

theorem path_max {p : Params N} (hp : IsMaxOn (perturbed n δ) (domain N L) p)
    (hv : ∀ j, ‖p.1 j‖ = 1) (hm : ∀ j, 0 < p.2 j) (hL : ∑ j, p.2 j < L) :
    ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ ∀ d : Direction N, IsLocalMax
      (fun t : ℝ => -(coeff n (family ξ p.1 p.2 d t)).re +
        δ * ∑ j, (p.2 j + t * d.u j - 1 / (n : ℝ)) ^ 2) 0 := by
  obtain ⟨ξ, hξ, hw⟩ := supporting_phase (coeff n (atomFn 1 p.1 p.2))
  refine ⟨ξ, hξ, fun d => ?_⟩
  filter_upwards [feasible hv hm hL d] with t ht
  rw [ofReal_zero, family_zero, atom_scale, hw]
  simp only [zero_mul, add_zero]
  apply le_trans _ (hp ht)
  apply add_le_add_left
  calc
    _ ≤ ‖coeff n (family ξ p.1 p.2 d t)‖ :=
      (neg_le_abs _).trans (abs_re_le_norm _)
    _ = gain n (shift p d t) := by
      rw [family_shift, atom_scale, norm_mul, norm_mul, hξ, turn_unit, one_mul, one_mul]
      rfl

end Krzyz.Trace
end
end

end SourceFeasible

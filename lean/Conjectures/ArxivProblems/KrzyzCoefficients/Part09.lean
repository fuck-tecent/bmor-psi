import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Choose
import Conjectures.ArxivProblems.KrzyzCoefficients.Part08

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

/- Original module Krzyz.Published. -/
section SourcePublished

/-!
# Exact interfaces for the two classical inputs

MSUV15, Introduction, (1)–(4). These propositions are theorem parameters,
established within the formalization. Their convention permits norm one, and
(3) uses positive real coefficients at degrees zero and n.
-/

open Filter Topology
section
noncomputable section
namespace Krzyz.Published

def Class (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < ‖f z‖ ∧ ‖f z‖ ≤ 1

/-- Attainment following (1). -/
def Attainment (n : ℕ) : Prop :=
  ∃ f, Class f ∧ ∀ g, Class g → ‖coeff n g‖ ≤ ‖coeff n f‖

/-- The finite exponential form (4) for an extremizer normalized as in (3).
The nodes here need not be distinct. -/
def Representation (n : ℕ) : Prop :=
  ∀ f, Class f → f 0 = (‖f 0‖ : ℂ) →
    (∀ g, Class g → g 0 = (‖g 0‖ : ℂ) → (coeff n g).re ≤ (coeff n f).re) →
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ ∃ (α : Fin k → ℂ) (r : Fin k → ℝ),
      (∀ j, ‖α j‖ = 1) ∧ (∀ j, 0 < r j) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = Complex.exp
        (∑ j, (r j : ℂ) * ((α j * z + 1) / (α j * z - 1)))

variable {n : ℕ} {f : ℂ → ℂ}

lemma of_admissible (hf : Admissible f) : Class f :=
  ⟨hf.1, fun z hz => ⟨(hf.2 z hz).1, (hf.2 z hz).2.le⟩⟩

lemma strict_or_zero (hn : 1 ≤ n) (hf : Class f) : Admissible f ∨ coeff n f = 0 := by
  by_cases h : ∃ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ = 1
  · right
    obtain ⟨z, hz, he⟩ := h
    have hm : IsMaxOn (norm ∘ f) (Metric.ball (0 : ℂ) 1) z :=
      fun x hx => (hf.2 x hx).2.trans_eq he.symm
    have heq : f =ᶠ[𝓝 (0 : ℂ)] fun _ => f z :=
      eventuallyEq_of_mem (Metric.ball_mem_nhds 0 zero_lt_one)
        (Complex.eq_const_of_exists_max hf.1 hz hm)
    unfold coeff
    rw [heq.iteratedDeriv_eq n]
    rw [iteratedDeriv_const, ite_eq_right (Nat.ne_of_gt hn), zero_div]
  · left
    exact ⟨hf.1, fun z hz => ⟨(hf.2 z hz).1, (hf.2 z hz).2.lt_of_ne
      (fun he => h ⟨z, hz, he⟩)⟩⟩

theorem exists_extremal (hn : 1 ≤ n) (h : Attainment n) : ∃ f, IsExtremal n f := by
  obtain ⟨f, hf, he⟩ := h
  rcases strict_or_zero hn hf with ha|hz
  · exact ⟨f, ha, fun g hg => he g (of_admissible hg)⟩
  · have hr : IsRotation n (model n 1 1) :=
      ⟨1, 1, norm_one, norm_one, fun _ _ => rfl⟩
    have hle := he _ (of_admissible (model_admissible hn (norm_one (α := ℂ)) (norm_one (α := ℂ))))
    rw [hz, norm_zero, norm_coeff_of_rotation hn hr] at hle
    exact False.elim (not_lt_of_ge hle (by positivity))

/-- Merge repeated nodes, adding their masses. -/
theorem merge {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (α : Fin k → ℂ) (r : Fin k → ℝ) (hα : ∀ j, ‖α j‖ = 1) (hr : ∀ j, 0 < r j)
    (he : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = Complex.exp
      (-(∑ j, (r j : ℂ) * ((1 + α j * z) / (1 - α j * z))))) :
    ∃ m, 1 ≤ m ∧ m ≤ n ∧ Nonempty (Atoms m f) := by
  let S := Finset.univ.image α
  let e := S.equivFin
  let q : Fin k → Fin S.card := fun i => e ⟨α i, Finset.mem_image_of_mem α (Finset.mem_univ i)⟩
  let node : Fin S.card → ℂ := fun j => (e.symm j).val
  have hinj : Function.Injective node := Subtype.val_injective.comp e.symm.injective
  have hnq (i : Fin k) : node (q i) = α i := by simp [node, q]
  have hsurj (j : Fin S.card) : ∃ i, q i = j := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e.symm j).property
    exact ⟨i, hinj ((hnq i).trans hi)⟩
  have hpos : 1 ≤ S.card := Fin.pos (q ⟨0, hk⟩)
  have hle : S.card ≤ k := Finset.card_image_le.trans_eq (by simp)
  let mass (j : Fin S.card) := ∑ i : Fin k with q i = j, r i
  refine ⟨S.card, hpos, hle.trans hkn, ⟨⟨node, hinj, ?_, mass, ?_, ?_⟩⟩⟩
  · intro j
    obtain ⟨i, rfl⟩ := hsurj j
    rw [hnq, hα]
  · intro j
    obtain ⟨i, hi⟩ := hsurj j
    exact Finset.sum_pos (fun i _ => hr i)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  · intro z hz
    rw [he z hz]
    congr 2
    rw [← Finset.sum_fiberwise Finset.univ q]
    apply Finset.sum_congr rfl
    intro j _
    unfold mass
    rw [Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← (Finset.mem_filter.mp hi).2, hnq]

theorem represents_maxima (hn : 1 ≤ n) (h : Representation n) : RepresentsMaxima n := by
  intro f he hnrm
  obtain ⟨c, hc, hc'⟩ := unit_nth_root (w := -1) hn (by simp)
  let g (z : ℂ) := f (c * z)
  have hg : Class g := of_admissible (by
    simpa [g] using admissible_rotate he.1 (norm_one (α := ℂ)) hc)
  have h0 : g 0 = (‖g 0‖ : ℂ) := by simpa only [g, mul_zero] using hnrm.1
  have hgcoeff : coeff n g = (‖coeff n f‖ : ℂ) := by
    unfold g
    rw [coeff_scale he.1.1 hc.le, hc', hnrm.2]
    simp
  have himax : ∀ w, Class w → w 0 = (‖w 0‖ : ℂ) → (coeff n w).re ≤ (coeff n g).re := by
    intro w hw _
    rw [hgcoeff, Complex.ofReal_re]
    apply (Complex.re_le_norm _).trans
    rcases strict_or_zero hn hw with ha|hz
    · exact he.2 w ha
    · rw [hz, norm_zero]
      exact norm_nonneg _
  obtain ⟨k, hk, hkn, α, r, hα, hr, hrepr⟩ := h g hg h0 himax
  apply merge hk hkn (fun i => α i * c⁻¹) r (by simp [hα, hc]) hr
  intro z hz
  have hi : ‖c⁻¹‖ = 1 := by simp [hc]
  have hval := hrepr (c⁻¹ * z) (mul_mem_disk hi.le hz)
  have hcn : c ≠ 0 := norm_pos_iff.mp (by rw [hc]; exact zero_lt_one)
  unfold g at hval
  rw [mul_inv_cancel_left₀ hcn] at hval
  rw [hval, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, add_comm _ (1 : ℂ), ← neg_sub (1 : ℂ), div_neg, mul_neg]

end Krzyz.Published
end
end

end SourcePublished

/- Original module Krzyz.Jets. -/
section SourceJets

/-!
# Finite Taylor data on the disk

A finite jet of the negative logarithm is encoded by a point in a
real convex hull of complex moment vectors. The length of an atomic
representation at this stage may exceed the degree. The first
variation will reduce the support at an extremizer.
-/

open Set MeasureTheory Complex
open Krzyz.Trace
section
noncomputable section
namespace Krzyz.Jet

def dimension (d : ℕ) := Module.finrank ℝ (Fin d → ℂ) + 1

def vector (d : ℕ) (u : ℂ) : Fin d → ℂ := fun i => u ^ ((i : ℕ) + 1)

def hull (d : ℕ) : Set (Fin d → ℂ) :=
  convexHull ℝ (vector d '' {u : ℂ | ‖u‖ = 1})

def moments (p : ℂ → ℂ) (d : ℕ) : Fin d → ℂ :=
  fun i => coeff ((i : ℕ) + 1) p / (2 * ((p 0).re : ℂ))

def direction (t : ℝ) := Complex.exp (-I * t)

def weight (p : ℂ → ℂ) (r t : ℝ) : ℝ :=
  (p (circleMap 0 r t)).re

def Match (d : ℕ) (f g : ℂ → ℂ) : Prop :=
  ∀ j : ℕ, j ≤ d → coeff j f = coeff j g

/-- The same finite dimension works for every admissible function. -/
def AtomicJets : Prop :=
  ∀ (d : ℕ) (f : ℂ → ℂ), Admissible f → f 0 = (‖f 0‖ : ℂ) →
    ∃ k, k ≤ dimension d ∧ ∃ (v : Fin k → ℂ) (m : Fin k → ℝ),
      (∀ i, ‖v i‖ = 1) ∧ (∀ i, 0 < m i) ∧ Match d f (atomFn 1 v m)

end Krzyz.Jet
end
end

end SourceJets

/- Original module Krzyz.AnalyticJet. -/
section SourceAnalyticJet

open Filter Topology Complex

section
noncomputable section
namespace Krzyz.Jet

private lemma iteratedDeriv_eq_zero_of_coeff_eq_zero {n : ℕ} {f : ℂ → ℂ}
    (h : Krzyz.coeff n f = 0) : iteratedDeriv n f 0 = 0 := by
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  unfold Krzyz.coeff at h
  rcases (div_eq_zero_iff.mp h) with hn | hd
  · exact hn
  · exact (hfac hd).elim

private lemma exp_neg_coeff_of_zero_jet {d : ℕ} {r : ℂ → ℂ}
    (hr : AnalyticAt ℂ r 0) (hjet : ∀ j : ℕ, j ≤ d → Krzyz.coeff j r = 0) :
    ∀ j : ℕ, j ≤ d →
      Krzyz.coeff j (fun z => Complex.exp (-r z)) =
        Krzyz.coeff j (fun _ : ℂ => (1 : ℂ)) := by
  let F : ℂ → ℂ := fun z => Complex.exp (-r z)
  have hF : AnalyticAt ℂ F 0 := by
    dsimp [F]
    exact analyticAt_cexp.comp hr.neg
  have hr0 : r 0 = 0 := by
    have h := hjet 0 (by omega)
    simpa [Krzyz.coeff] using h
  have hball := hr.exists_ball_analyticOnNhd
  obtain ⟨R, hRpos, hR⟩ := hball
  have hder : deriv F =ᶠ[𝓝 (0 : ℂ)] fun z => -deriv r z * F z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hRpos] with z hz
    have hrz : AnalyticAt ℂ r z := hR z hz
    have hcomp := (Complex.hasDerivAt_exp (-r z)).comp z
      (hrz.neg.differentiableAt.hasDerivAt)
    have hchain : deriv (fun w => Complex.exp (-r w)) z =
        Complex.exp (-r z) * deriv (-r) z := hcomp.deriv
    simpa [F, deriv_neg, mul_comm] using hchain
  intro j hj
  obtain rfl | n := j
  · simp [Krzyz.coeff, hr0]
  · have hn : n + 1 ≤ d := by simpa using hj
    have hRder (i : ℕ) (hi : i ≤ n) : iteratedDeriv i (deriv r) 0 = 0 := by
      have hc := iteratedDeriv_eq_zero_of_coeff_eq_zero (hjet (i + 1) (by omega))
      simpa [iteratedDeriv_succ'] using hc
    have hprod : iteratedDeriv n (fun z => -deriv r z * F z) 0 = 0 := by
      have hmul := iteratedDeriv_mul (n := n)
        (f := fun z => (-1 : ℂ) * deriv r z) (g := F)
        ((analyticAt_const.mul hr.deriv).contDiffAt) hF.contDiffAt
      change iteratedDeriv n ((fun z => -deriv r z) * F) 0 = 0
      rw [show (fun z => -deriv r z) = (fun z => (-1 : ℂ) * deriv r z) by
        funext z; ring]
      rw [hmul]
      apply Finset.sum_eq_zero
      intro i hi
      have hi' : i ≤ n := by
        have hlt := Finset.mem_range.mp hi
        omega
      rw [iteratedDeriv_const_mul_field]
      simp [hRder i hi']
    have hFiter : iteratedDeriv (n + 1) F 0 = 0 := by
      rw [iteratedDeriv_succ']
      rw [hder.iteratedDeriv_eq n]
      exact hprod
    have hFcoeff : Krzyz.coeff (n + 1) F = 0 := by
      unfold Krzyz.coeff
      rw [hFiter]
      simp
    have hconstDeriv : iteratedDeriv (n + 1) (fun _ : ℂ => (1 : ℂ)) 0 = 0 := by
      simp [iteratedDeriv_succ']
    have hconst : Krzyz.coeff (n + 1) (fun _ : ℂ => (1 : ℂ)) = 0 := by
      unfold Krzyz.coeff
      rw [hconstDeriv]
      exact div_eq_zero_iff.mpr (Or.inl rfl)
    rw [show Krzyz.coeff (n + 1) F = Krzyz.coeff (n + 1) (fun z => Complex.exp (-r z)) by rfl,
      hFcoeff, hconst]

private lemma coeff_const_one (n : ℕ) :
    Krzyz.coeff n (fun _ : ℂ => (1 : ℂ)) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [Krzyz.coeff]
  | succ n =>
      have hder : iteratedDeriv (n + 1) (fun _ : ℂ => (1 : ℂ)) 0 = 0 := by
        simp [iteratedDeriv_succ']
      unfold Krzyz.coeff
      rw [hder]
      exact div_eq_zero_iff.mpr (Or.inl rfl)

private lemma coeff_fun_sum {k n : ℕ} (f : Fin k → ℂ → ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) 0) :
    Krzyz.coeff n (fun z => ∑ i, f i z) = ∑ i, Krzyz.coeff n (f i) := by
  have hiter := iteratedDeriv_fun_sum (I := Finset.univ) (n := n) (x := (0 : ℂ))
    (fun i _ => (hf i).contDiffAt)
  unfold Krzyz.coeff
  rw [hiter]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]

private lemma coeff_herglotz {j : ℕ} (u : ℂ) (hj : 1 ≤ j) :
    Krzyz.coeff j (fun z => Krzyz.herglotz u z) = 2 * u ^ j := by
  have hrec := Krzyz.coeff_herglotz_mul j
    (f := fun _ : ℂ => (1 : ℂ)) analyticAt_const u
  have hsum : (∑ k ∈ Finset.range j,
      Krzyz.coeff (j - (k + 1)) (fun _ : ℂ => (1 : ℂ)) * u ^ (k + 1)) = u ^ j := by
    rw [Finset.sum_eq_single (j - 1)]
    · have hp : (j - 1) + 1 = j := by omega
      simp [coeff_const_one, hp]
    · intro k hk hkn
      have hklt : k < j := Finset.mem_range.mp hk
      have hne : j - (k + 1) ≠ 0 := by omega
      simp [coeff_const_one, hne]
    · intro hnot
      exfalso
      apply hnot
      exact Finset.mem_range.mpr (Nat.sub_lt hj (by omega))
  have hrec' : Krzyz.coeff j (fun z => Krzyz.herglotz u z * 1) =
      Krzyz.coeff j (fun _ : ℂ => (1 : ℂ)) + 2 * u ^ j := by
    simpa [hsum] using hrec
  have hconst : Krzyz.coeff j (fun _ : ℂ => (1 : ℂ)) = 0 := by
    have hj0 : j ≠ 0 := by omega
    rw [coeff_const_one]
    simp [hj0]
  have hrewrite : (fun z => Krzyz.herglotz u z * 1) =
      (fun z => Krzyz.herglotz u z) := by funext z; simp
  have hcoeffeq : Krzyz.coeff j (fun z => Krzyz.herglotz u z * 1) =
      Krzyz.coeff j (fun z => Krzyz.herglotz u z) := congrArg (Krzyz.coeff j) hrewrite
  rw [hcoeffeq, hconst] at hrec'
  simpa using hrec'

theorem match_kernel {d k : ℕ} {p : ℂ → ℂ} (v : Fin k → ℂ) (m : Fin k → ℝ)
    (him : (p 0).im = 0) (hs : ∑ i, m i = (p 0).re)
    (hc : ∀ j : ℕ, 1 ≤ j → j ≤ d →
      Krzyz.coeff j p = 2 * ∑ i, (m i : ℂ) * (v i ^ j)) :
    Match d p (fun z => ∑ i, (m i : ℂ) * Krzyz.herglotz (v i) z) := by
  let q : ℂ → ℂ := fun z => ∑ i, (m i : ℂ) * Krzyz.herglotz (v i) z
  have hterm (i : Fin k) : AnalyticAt ℂ (fun z => (m i : ℂ) * Krzyz.herglotz (v i) z) 0 :=
    analyticAt_const.mul (Krzyz.herglotz_analyticAt (v i))
  have hq : AnalyticAt ℂ q 0 := by
    dsimp [q]
    exact Finset.analyticAt_fun_sum _ fun i _ => hterm i
  have hsum (j : ℕ) : Krzyz.coeff j q =
      ∑ i, Krzyz.coeff j (fun z => (m i : ℂ) * Krzyz.herglotz (v i) z) := by
    dsimp [q]
    exact coeff_fun_sum _ hterm
  have hp0 : p 0 = ∑ i, (m i : ℂ) := by
    apply Complex.ext
    · simpa [Complex.re_sum] using hs.symm
    · simpa [Complex.im_sum] using him
  have hq0 : q 0 = ∑ i, (m i : ℂ) := by
    dsimp [q]
    simp [Krzyz.herglotz]
  intro j hj
  by_cases hzero : j = 0
  · subst j
    have hcp : Krzyz.coeff 0 p = p 0 := by simp [Krzyz.coeff]
    have hcq : Krzyz.coeff 0 q = q 0 := by simp [Krzyz.coeff]
    rw [hcp, hcq, hp0, hq0]
  · have hjpos : 1 ≤ j := by omega
    have hqcoeff : Krzyz.coeff j q = 2 * ∑ i, (m i : ℂ) * v i ^ j := by
      rw [hsum]
      calc
        (∑ i, Krzyz.coeff j (fun z => (m i : ℂ) * Krzyz.herglotz (v i) z)) =
            ∑ i, (m i : ℂ) * Krzyz.coeff j (fun z => Krzyz.herglotz (v i) z) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [Krzyz.coeff_const_mul]
        _ = ∑ i, 2 * ((m i : ℂ) * v i ^ j) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [coeff_herglotz (v i) hjpos]
              ring
        _ = 2 * ∑ i, (m i : ℂ) * v i ^ j := by rw [Finset.mul_sum]
    rw [hc j hjpos (by omega), hqcoeff]

theorem match_exp_neg {d : ℕ} {p q : ℂ → ℂ}
    (hp : AnalyticAt ℂ p 0) (hq : AnalyticAt ℂ q 0) (h : Match d p q) :
    Match d (fun z => Complex.exp (-p z)) (fun z => Complex.exp (-q z)) := by
  let r : ℂ → ℂ := fun z => p z - q z
  have hr : AnalyticAt ℂ r 0 := by dsimp [r]; exact hp.sub hq
  have hjet (j : ℕ) (hj : j ≤ d) : Krzyz.coeff j r = 0 := by
    change Krzyz.coeff j (fun z => p z + -q z) = 0
    have hadd : Krzyz.coeff j (fun z => p z + -q z) =
        Krzyz.coeff j p + Krzyz.coeff j (-q) := Krzyz.coeff_add hp hq.neg
    have hneg : -q = fun z => (-1 : ℂ) * q z := by
      funext z
      change -q z = (-1 : ℂ) * q z
      ring
    have hnegCoeff : Krzyz.coeff j (-q) = -Krzyz.coeff j q := by
      rw [hneg, Krzyz.coeff_const_mul]
      ring
    rw [hadd, hnegCoeff, h j hj]
    ring
  let u : ℂ → ℂ := fun z => Complex.exp (-q z)
  let v : ℂ → ℂ := fun z => Complex.exp (-r z) - 1
  have hu : AnalyticAt ℂ u 0 := by dsimp [u]; exact analyticAt_cexp.comp hq.neg
  have hv : AnalyticAt ℂ v 0 := by
    dsimp [v]
    exact (analyticAt_cexp.comp hr.neg).sub analyticAt_const
  have hvjet : ∀ j : ℕ, j ≤ d → Krzyz.coeff j v = 0 := by
    intro j hj
    have he := exp_neg_coeff_of_zero_jet hr hjet j hj
    have hE : AnalyticAt ℂ (fun z => Complex.exp (-r z)) 0 := analyticAt_cexp.comp hr.neg
    have hV : v = (fun z => Complex.exp (-r z)) + (fun _ : ℂ => (-1 : ℂ)) := by
      funext z
      dsimp [v]
      ring
    have hconstNeg : Krzyz.coeff j (fun _ : ℂ => (-1 : ℂ)) =
        -Krzyz.coeff j (fun _ : ℂ => (1 : ℂ)) := by
      have hfun : (fun _ : ℂ => (-1 : ℂ)) = fun z => (-1 : ℂ) * (1 : ℂ) := by
        funext z
        ring
      rw [hfun, Krzyz.coeff_const_mul]
      ring
    rw [hV]
    change Krzyz.coeff j (fun z => Complex.exp (-r z) + (-1 : ℂ)) = 0
    have hadd : Krzyz.coeff j (fun z => Complex.exp (-r z) + (-1 : ℂ)) =
        Krzyz.coeff j (fun z => Complex.exp (-r z)) +
          Krzyz.coeff j (fun _ : ℂ => (-1 : ℂ)) :=
      Krzyz.coeff_add hE analyticAt_const
    rw [hadd, he, hconstNeg]
    ring
  have hprodAnalytic : AnalyticAt ℂ (fun z => u z * v z) 0 := hu.mul hv
  have hprodcoeff : ∀ j : ℕ, j ≤ d → Krzyz.coeff j (fun z => u z * v z) = 0 := by
    intro j hj
    have hviter (k : ℕ) (hk : k ≤ d) : iteratedDeriv k v 0 = 0 :=
      iteratedDeriv_eq_zero_of_coeff_eq_zero (hvjet k hk)
    have hiter : iteratedDeriv j (fun z => u z * v z) 0 = 0 := by
      change iteratedDeriv j (u * v) 0 = 0
      rw [iteratedDeriv_mul (hu.contDiffAt) (hv.contDiffAt)]
      apply Finset.sum_eq_zero
      intro i hi
      have hi' : i ≤ j := by
        have hlt := Finset.mem_range.mp hi
        omega
      have hj' : j - i ≤ d := by omega
      simp [hviter (j - i) hj']
    unfold Krzyz.coeff
    rw [hiter]
    simp
  have hdecomp : (fun z => Complex.exp (-p z)) =
      fun z => Complex.exp (-q z) + u z * v z := by
    funext z
    dsimp [u, v, r]
    calc
      Complex.exp (-p z) = Complex.exp (-q z) * Complex.exp (-(p z - q z)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      _ = Complex.exp (-q z) +
          Complex.exp (-q z) * (Complex.exp (-(p z - q z)) - 1) := by ring
  intro j hj
  rw [hdecomp]
  have hadd : Krzyz.coeff j (fun z => Complex.exp (-q z) + u z * v z) =
      Krzyz.coeff j (fun z => Complex.exp (-q z)) + Krzyz.coeff j (u * v) :=
    Krzyz.coeff_add (analyticAt_cexp.comp hq.neg) hprodAnalytic
  have hprodzero := hprodcoeff j hj
  change Krzyz.coeff j (u * v) = 0 at hprodzero
  rw [hadd, hprodzero]
  simp

theorem match_exp_neg_atom {d k : ℕ} {p : ℂ → ℂ} {v : Fin k → ℂ} {m : Fin k → ℝ}
    (hp : AnalyticAt ℂ p 0) (him : (p 0).im = 0)
    (hs : ∑ i, m i = (p 0).re)
    (hc : ∀ j : ℕ, 1 ≤ j → j ≤ d →
      Krzyz.coeff j p = 2 * ∑ i, (m i : ℂ) * (v i ^ j)) :
    Match d (fun z => Complex.exp (-p z)) (Krzyz.Trace.atomFn 1 v m) := by
  let q : ℂ → ℂ := fun z => ∑ i, (m i : ℂ) * Krzyz.herglotz (v i) z
  have hq : AnalyticAt ℂ q 0 := by
    dsimp [q]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul (Krzyz.herglotz_analyticAt (v i))
  have hm : Match d p q := by
    have hmatch := match_kernel (p := p) v m him hs hc
    simpa [q] using hmatch
  have h := match_exp_neg hp hq hm
  have hfun : (fun z => Complex.exp (-q z)) = Krzyz.Trace.atomFn 1 v m := by
    funext z
    simp [q, Krzyz.Trace.atomFn]
  rw [← hfun]
  exact h

end Krzyz.Jet
end
end

end SourceAnalyticJet

/- Original module Krzyz.ConvexJets. -/
section SourceConvexJets

/-!
# Positive atoms for a jet in the convex hull

Carathéodory's theorem supplies a finite family
of moment vectors with positive real weights. The real affine dimension
bound applies before the weights are scaled by the mass at zero.
-/

open Set
section
noncomputable section
namespace Krzyz.Jet

/-- Recover unit nodes and normalized weights from convex hull membership. -/
theorem hull_weights {d : ℕ} {z : Fin d → ℂ} (h : z ∈ hull d) :
    ∃ k, k ≤ dimension d ∧ ∃ (v : Fin k → ℂ) (m : Fin k → ℝ),
      (∀ i, ‖v i‖ = 1) ∧ (∀ i, 0 < m i) ∧ (∑ i, m i) = 1 ∧
      z = ∑ i, m i • vector d (v i) := by
  unfold hull at h
  obtain ⟨ι, hι, a, w, ha, hind, hw, hsum, hz⟩ := eq_pos_convex_span_of_mem_convexHull h
  have hdim : Fintype.card ι ≤ dimension d :=
    hind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have hnodes (i : ι) : ∃ v : ℂ, ‖v‖ = 1 ∧ vector d v = a i :=
    ha (mem_range_self i)
  choose v hv he using hnodes
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, hdim, fun i => v (e i), fun i => w (e i),
    fun i => hv (e i), fun i => hw (e i), (e.sum_comp w).trans hsum, ?_⟩
  simp only [he]
  exact ((e.sum_comp (fun i => w i • a i)).trans hz).symm

/-- Rescale the normalized moments to the positive-order coefficients of p.
The imaginary part at zero does not enter these coefficients. -/
theorem exists_atoms_of_mem_hull {p : ℂ → ℂ} {d : ℕ} (h : moments p d ∈ hull d)
    (_h0 : (p 0).im = 0) (hpos : 0 < (p 0).re) :
    ∃ k, k ≤ dimension d ∧ ∃ (v : Fin k → ℂ) (m : Fin k → ℝ),
      (∀ i, ‖v i‖ = 1) ∧ (∀ i, 0 < m i) ∧ (∑ i, m i) = (p 0).re ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ d → coeff j p = 2 * ∑ i, (m i : ℂ) * (v i ^ j) := by
  obtain ⟨k, hk, v, w, hv, hw, hsum, hz⟩ := hull_weights h
  refine ⟨k, hk, v, fun i => (p 0).re * w i, hv, fun i => mul_pos hpos (hw i), ?_, ?_⟩
  · rw [← Finset.mul_sum, hsum, mul_one]
  intro j hj hjd
  let a : Fin d := ⟨j - 1, (Nat.sub_lt hj zero_lt_one).trans_le hjd⟩
  have ha : (a : ℕ) + 1 = j := Nat.sub_add_cancel hj
  have hcoord := congrFun hz a
  simp only [moments, Finset.sum_apply, Pi.smul_apply, vector, ha, Complex.real_smul] at hcoord
  have hden : (2 : ℂ) * (p 0).re ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hpos.ne')
  rw [(div_eq_iff hden).mp hcoord, mul_comm, mul_assoc]
  simp only [Complex.ofReal_mul, mul_assoc, Finset.mul_sum]

end Krzyz.Jet
end
end

end SourceConvexJets

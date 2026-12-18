import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.ZMod.Basic
import Conjectures.ArxivProblems.KrzyzCoefficients.Part29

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

/- Original module Krzyz.SelectedGraph. -/
section SourceSelectedGraph

/-!
# The selected graph and a reduction to data on one period

This step constructs the extremal atomic measure, the primary
boundary curve and the N intervals with a single pole in each.
The additional parameters concern the moment identities, comparison
with the model and rigidity when comparison is tight.
-/

open Set Complex
section
noncomputable section
namespace Krzyz

variable {N n : ℕ} {f : ℂ → ℂ}
namespace Phase

def Graph.of_circle (a : Atoms N f) (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hc : ∀ z, slope a n z = 0 → ‖z‖ = 1) : Graph a n where
  hn := hn
  hN := hN
  circle := hc
  w := verticalHeight hn hN a
  cont := verticalHeight_continuous hn hN a
  per := verticalHeight_periodic hn hN a
  nonneg := verticalHeight_nonneg hn hN a
  regular := verticalHeight_regular hn hN a
  real := verticalHeight_crosses hn hN a
  sign := fun _ => verticalHeight_signs hn hN a
  active := verticalHeight_pos_iff hn hN a

end Phase

/-- The period-level inputs to the deficit and the rigidity argument. -/
structure PeriodData (o : Optimal n N) where
  p : Period N
  moments : p.Moments n ‖coeff n o.f‖
  comparison : p.Comparison
  patches : p.ModelPatches n
  matchArcs : ∀ hn : 1 ≤ n, N = n → p.outside = 0 →
    (∀ i, ∀ x ∈ p.pieces i, p.K i x = 0) →
    ∃ X W, Phase.IsPrimary o.a n X ∧ Phase.IsPrimary (Phase.modelAtoms hn) n W ∧
      HalfPlane.Matched (X - W) (Phase.period n)

def PeriodData.selected {o : Optimal n N} (d : PeriodData o) : Selected n N :=
  ⟨o.f, o.extremal, o.normalized, o.a, o.maximal, d.p, d.moments,
   d.comparison, d.patches, d.matchArcs⟩

def PeriodConstruction (n : ℕ) : Prop :=
  ∀ {N : ℕ}, N ≤ n → ∀ (o : Optimal n N) (g : Phase.Graph o.a n),
    g.Reps → Nonempty (PeriodData o)

theorem phase_of_period (hn : 1 ≤ n) (hp : PeriodConstruction n) : PhaseConstruction n := by
  intro N hN hle hd hmin
  obtain ⟨o⟩ := exists_optimal hn hN hle hd hmin
  let g := Phase.Graph.of_circle o.a hn hN o.circle
  obtain ⟨s⟩ := g.nonempty_reps
  obtain ⟨d⟩ := hp hle o g s
  exact ⟨d.selected⟩

end Krzyz
end
end

end SourceSelectedGraph

/- Original module Krzyz.TightPeriod. -/
section SourceTightPeriod

/-!
# Exhausting the model intervals in one period

In the equality case the selected positive intervals are translates of
the model interval by integer multiples of 2π. Translating a selected
interval by a full period adds n to that integer. Uniqueness of the
translated graph component forces distinct residues, so equality of the
degree and the number of atoms suffices for exhaustion.
-/

open Set Real
section
noncomputable section
namespace Krzyz.Phase.Graph.Reps

variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {g : Graph a n} (s : g.Reps)

private theorem mem_model (i : Fin N) (k m : ℤ) (t : ℝ)
    (hl : s.L i = -Profile.R + (k : ℝ) * (2 * π))
    (hr : s.R i = Profile.R + (k : ℝ) * (2 * π)) :
    t - m • period n ∈ s.pieces i ↔
      t - ((k + n * m : ℤ) : ℝ) * (2 * π) ∈ Ioo (-Profile.R) Profile.R := by
  rw [pieces, mem_Ioo, mem_Ioo, hl, hr, zsmul_eq_mul, period]
  push_cast
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private theorem shift_of_cast {k j : ℤ} (hc : (k : ZMod n) = (j : ZMod n)) :
    ∃ m : ℤ, k + n * m = j := by
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub k j n).mp hc
  exact ⟨m, by rw [← hm, add_sub_cancel]⟩

/-- Any assignment of model shifts has distinct residues. When N = n
it gives a bijection onto the full set of residues. -/
theorem residue_bijective (he : N = n) (k : Fin N → ℤ)
    (hl : ∀ i, s.L i = -Profile.R + (k i : ℝ) * (2 * π))
    (hr : ∀ i, s.R i = Profile.R + (k i : ℝ) * (2 * π)) :
    Function.Bijective (fun i => (k i : ZMod n)) := by
  let : NeZero n := ⟨Nat.ne_of_gt g.hn⟩
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by rw [Fintype.card_fin, ZMod.card, he]⟩
  intro i j hij
  obtain ⟨m, hm⟩ := shift_of_cast (k := k i) (j := k j) (n := n) hij
  let t := (k j : ℝ) * (2 * π)
  have ht : t - (k j : ℝ) * (2 * π) ∈ Ioo (-Profile.R) Profile.R := by
    rw [show t = (k j : ℝ) * (2 * π) from rfl, sub_self]
    exact ⟨neg_lt_zero.mpr Profile.R_pos, Profile.R_pos⟩
  have hi : t - m • period n ∈ s.pieces i := by
    rw [s.mem_model i (k i) m t (hl i) (hr i), hm]
    exact ht
  have hj : t - (0 : ℤ) • period n ∈ s.pieces j := by
    rw [s.mem_model j (k j) 0 t (hl j) (hr j), mul_zero, add_zero]
    exact ht
  exact (s.translate_unique hi hj).1

/-- The inverse-phase positivity sets agree everywhere, including at the
endpoints and at all translates of the cut. -/
theorem same_of_matched (h : Graph Profile.atoms 1)
    (hheight : ∀ t, 0 < (h.X₀ t).im ↔
      ∃ k : ℤ, t - (k : ℝ) * (2 * π) ∈ Ioo (-Profile.R) Profile.R)
    (he : N = n)
    (hmatch : ∀ i, ∃ k : ℤ, s.L i = -Profile.R + (k : ℝ) * (2 * π) ∧
      s.R i = Profile.R + (k : ℝ) * (2 * π)) :
    ∀ t, 0 < (g.X₀ t).im ↔ 0 < (h.X₀ t).im := by
  choose k hl hr using hmatch
  have hsurj := (s.residue_bijective he k hl hr).2
  intro t
  rw [s.positive_iff t, hheight t]
  constructor
  · rintro ⟨i, m, hi⟩
    exact ⟨k i + n * m, (s.mem_model i (k i) m t (hl i) (hr i)).mp hi⟩
  · rintro ⟨j, hj⟩
    obtain ⟨i, hi⟩ := hsurj (j : ZMod n)
    obtain ⟨m, hm⟩ := shift_of_cast (k := k i) (j := j) (n := n) hi
    refine ⟨i, m, (s.mem_model i (k i) m t (hl i) (hr i)).mpr ?_⟩
    rw [hm]
    exact hj

end Krzyz.Phase.Graph.Reps
end
end

end SourceTightPeriod

/- Original module Krzyz.Realization. -/
section SourceRealization

/-!
# Realizing the period of a selected extremizer

The comparison and its equality case use just the test function on the
model graph. All the integrals in the resulting period data are taken
on the actual slit intervals of the given graph.
-/

open Set Real
section
noncomputable section
namespace Krzyz

theorem period_of_test (model : Phase.Graph Profile.atoms 1) {L : ℝ → ℝ}
    (h : Average.Test (fun t => Profile.ψ model t - cos t) (Profile.ψ model) L)
    (hmean : (∫ t in (0 : ℝ)..2 * π, Profile.ψ model t - cos t) = 2 * π / exp 1)
    (n : ℕ) : PeriodConstruction n := by
  intro N _ o g s
  have hc := s.comparison h.nonneg h.lower
  have hm : ∀ i, (∀ t ∈ s.pieces i, (s.data (Profile.ψ model)).K i t = 0) →
      ∃ k : ℤ, s.L i = -Profile.R + (k : ℝ) * (2 * π) ∧
        s.R i = Profile.R + (k : ℝ) * (2 * π) :=
    fun i hi => h.tight (s.L_lt_R i) hi
  obtain ⟨patches⟩ := s.patches h.active (s.continuous_K h) hm hc
  refine ⟨⟨s.data (Profile.ψ model), s.moments o.normalized h hmean, hc, patches, ?_⟩⟩
  intro hn he _ ht
  exact g.matchArcs model (s.same_of_matched model (Profile.X₀_im_pos_iff model) he
    (fun i => hm i (ht i)))

end Krzyz
end
end

end SourceRealization

/- Original module Krzyz.ModelTest. -/
section SourceModelTest

/-!
# Supplying the test function for the interval comparison

Positivity of the Abel transform transfers to the weighted right tail.
This is the last sign required by the comparison theorem. The mean and
the identity on an arbitrary slit use the same model inverse.
-/

open Set MeasureTheory Real
section
noncomputable section
namespace Krzyz
namespace Profile
open Phase

variable {g : Graph atoms 1} (s : g.SlitData (-(π/2)) 0 (π/2) 0) {X : ℂ → ℂ}

theorem right_tail (hX : Abel.ModelInverse X) (htX : ∀ t : ℝ, X t = g.X₀ t) :
    Average.RightTail (L s) := by
  intro l r x hlx hx4 hxR hRr
  let p (t : ℝ) := L s t / (t + 4)
  have h4 : ∀ t ∈ Icc R r, t + 4 ≠ 0 := by
    intro t ht
    exact ne_of_gt (by linarith [ht.1, R_pos])
  have hp : ContinuousOn p (Icc R r) :=
    (L_continuous s).continuousOn.div (by fun_prop) h4
  have hB : ∀ u ∈ Ioc R r, 0 < AbelPrefix.transform p R u :=
    fun _ hu => abel_positive s hX htX (fun _ ht => X₀_gap g ht) hu.1
  have hpos := Weighted.tailWeight_integral_pos hlx hx4 hxR hRr
    (AbelPrefix.intervalIntegrable_div_sqrt_sub hRr.le hp)
    (fun _ ht => AbelPrefix.weighted_prefix_nonneg hRr hp hB ht) (hB r ⟨hRr, le_rfl⟩)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hRr.le]
  refine lt_of_lt_of_eq hpos (intervalIntegral.integral_congr ?_)
  rw [uIcc_of_le hRr.le]
  intro t ht
  have ht4 := h4 t ht
  have htl : 0 ≤ t - l := sub_nonneg.mpr ((hlx.trans hxR).le.trans ht.1)
  simp only [p, Weighted.tailWeight, Average.W, Real.sqrt_mul htl]
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

theorem test (hX : Abel.ModelInverse X) (htail : Average.RightTail (L s)) :
    Average.Test (fun t => ψ g t - Real.cos t) (ψ g) (L s) :=
  ⟨fun _ => rfl, ψ_continuous g, ψ_even g, ψ_periodic g, ψ_nonneg g,
    ψ_pos_iff_translated_interval g, L_odd s, fun _ ht => L_zero s ht, L_increasing s,
    fun ⦃_ _ _⦄ hx => primitive s hX.primary hX.bounds hx, htail⟩

theorem mean (hX : Abel.ModelInverse X) (htX : ∀ t : ℝ, X t = g.X₀ t) :
    (∫ t in (0 : ℝ)..2 * π, ψ g t - Real.cos t) = 2 * π / exp 1 := by
  have he := hX.sine_mean hX.bounds
  simp_rw [htX] at he
  exact he

end Profile

theorem period_construction (n : ℕ) : PeriodConstruction n := by
  let g := Phase.Graph.of_circle Profile.atoms (n := 1) le_rfl le_rfl Profile.slope_roots
  let s := g.slitData (Profile.central_arc g) (j := 0) (by simp [Profile.node_eq, Phase.lift])
  obtain ⟨X, hX, htX⟩ := Profile.exists_model_inverse g
  intro N hN
  exact period_of_test g (Profile.test s hX (Profile.right_tail s hX htX)) (Profile.mean hX htX) n hN

end Krzyz
end
end

end SourceModelTest

/- Original module Krzyz.Conclusion. -/
section SourceConclusion

/-!
# Krzyż's coefficient conjecture

The first variation and exact finite Taylor data give attainment and
finite support. The phase construction at a minimum-support maximizer
then gives the bound and characterizes every equality case.
-/

section
noncomputable section
namespace Krzyz

/-- Attainment with the non-strict bound in MSUV15. -/
theorem classical_attainment {n : ℕ} (hn : 1 ≤ n) : Published.Attainment n :=
  Jet.attainment hn Jet.atomic_jets

/-- Representation of a normalized maximizer as in MSUV15, equation (4). -/
theorem classical_representation {n : ℕ} (hn : 1 ≤ n) : Published.Representation n :=
  Jet.representation hn Jet.atomic_jets

/-- The sharp coefficient bound and both directions of the equality case. -/
theorem krzyz : Conjecture := by
  intro n hn f hf
  exact conclusion_of_phase hn (Jet.exists_extremal hn Jet.atomic_jets)
    (Jet.represents_maxima hn Jet.atomic_jets) (phase_of_period hn (period_construction n)) hf

/-- In particular the supremum in every positive degree is a maximum. -/
theorem coefficient_maximum {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest {x : ℝ | ∃ f : ℂ → ℂ, Admissible f ∧ ‖coeff n f‖ = x} (2 / Real.exp 1) := by
  refine ⟨⟨model n 1 1, model_admissible hn norm_one norm_one, ?_⟩, ?_⟩
  · exact norm_coeff_of_rotation hn ⟨1, 1, norm_one, norm_one, fun _ _ => rfl⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact (krzyz n hn f hf).1

/-- The same bound and equality cases when the upper norm bound is
non-strict. A function taking a value of modulus one inside the disk
is constant there, hence cannot attain equality in positive degree. -/
theorem closed_bound {n : ℕ} (hn : 1 ≤ n) {f : ℂ → ℂ}
    (hf : Published.Class f) :
    ‖coeff n f‖ ≤ 2 / Real.exp 1 ∧
      (‖coeff n f‖ = 2 / Real.exp 1 ↔ IsRotation n f) := by
  rcases Published.strict_or_zero hn hf with ha|hz
  · exact krzyz n hn f ha
  have hl : ‖coeff n f‖ < 2 / Real.exp 1 := by rw [hz, norm_zero]; positivity
  exact ⟨hl.le, fun he => (hl.ne he).elim, norm_coeff_of_rotation hn⟩

end Krzyz
end
end

end SourceConclusion

import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseNumericalContradiction
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLaplaceDensity
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LogDerivativeDiskBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannDirichletZeroCount.Ostmann.ZeroDensity.PublishedComplexZeroDensity
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.LogDeriv

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityCorrelation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

inductive CorrelationSide where
  | left
  | right
  | both


noncomputable def primeDensityFourier (f : ∀ p : ℕ, ZMod p → ℂ) (p : ℕ) : ZMod p → ℂ :=
  if h : 0 < p then @densityFourier p ⟨h.ne'⟩ (f p) else fun _ => 0

theorem primeDensityFourier_eq {p : ℕ} [NeZero p] (f : ∀ p : ℕ, ZMod p → ℂ) :
    primeDensityFourier f p = densityFourier (f p) := by
  simp only [primeDensityFourier, dite_eq_left (Nat.pos_of_ne_zero (NeZero.ne p))]

noncomputable def correlationPrimeFactor (f : ∀ p : ℕ, ZMod p → ℂ)
    (side : ℕ → CorrelationSide) (a b : ∀ p : ℕ, (ZMod p)ˣ) (p : ℕ) (x : ZMod p) : ℂ :=
  match side p with
  | .left => primeDensityFourier f p ((a p : ZMod p) * x)
  | .right => conj (primeDensityFourier f p ((b p : ZMod p) * x))
  | .both => primeDensityFourier f p ((a p : ZMod p) * x) *
      conj (primeDensityFourier f p ((b p : ZMod p) * x))

noncomputable def correlationPrimeBound (side : ℕ → CorrelationSide) (p : ℕ) : ℝ :=
  match side p with
  | .left => (Real.sqrt (p : ℝ))⁻¹
  | .right => (Real.sqrt (p : ℝ))⁻¹
  | .both => 1

theorem correlationPrimeBound_nonneg (side : ℕ → CorrelationSide) (p : ℕ) :
    0 ≤ correlationPrimeBound side p := by
  unfold correlationPrimeBound
  split <;> positivity

theorem correlationPrimeFactor_coefficient_le {p : ℕ} [NeZero p]
    (f : ∀ p : ℕ, ZMod p → ℂ) (hf : ∀ x, ‖f p x‖ ≤ 1)
    (side : ℕ → CorrelationSide) (a b : ∀ p : ℕ, (ZMod p)ˣ) (u : ZMod p) :
    ‖additiveFourier (correlationPrimeFactor f side a b p) u‖ ≤
      correlationPrimeBound side p := by
  unfold correlationPrimeFactor correlationPrimeBound
  cases side p with
  | left =>
    simp only [primeDensityFourier_eq]
    exact densityFourier_unit_coefficient_le (f p) hf (a p) u
  | right =>
    simp only [primeDensityFourier_eq, additiveFourier_conj, Complex.norm_conj]
    exact densityFourier_unit_coefficient_le (f p) hf (b p) (-u)
  | both =>
    simp only [primeDensityFourier_eq]
    exact densityFourier_unit_cross_le_one (f p) (f p) hf hf (a p) (b p) u


theorem density_correlation_coefficient_bound (ps : List ℕ)
    (hp : ∀ p ∈ ps, p.Prime) (hc : ps.Pairwise Nat.Coprime)
    (f : ∀ p : ℕ, ZMod p → ℂ) (hf : ∀ p ∈ ps, ∀ x, ‖f p x‖ ≤ 1)
    (side : ℕ → CorrelationSide) (a b : ∀ p : ℕ, (ZMod p)ˣ) :
    let : NeZero ps.prod := ⟨(prime_list_prod_pos ps hp).ne'⟩
    ∀ u, ‖additiveFourier (primeCRTFunction ps hp hc (correlationPrimeFactor f side a b)) u‖ ≤
      (ps.map (correlationPrimeBound side)).prod := by
  apply primeCRTFunction_coefficient_le
  · intro p _
    exact correlationPrimeBound_nonneg side p
  · intro p h u
    let : NeZero p := ⟨(hp p h).ne_zero⟩
    exact correlationPrimeFactor_coefficient_le f (hf p h) side a b u


theorem density_correlation_weighted_sum_bound (ps : List ℕ)
    (hp : ∀ p ∈ ps, p.Prime) (hc : ps.Pairwise Nat.Coprime)
    (f : ∀ p : ℕ, ZMod p → ℂ) (hf : ∀ p ∈ ps, ∀ x, ‖f p x‖ ≤ 1)
    (side : ℕ → CorrelationSide) (a b : ∀ p : ℕ, (ZMod p)ˣ)
    (α : ℝ) (w : ℕ → ℂ) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, w n *
      (primeCRTFunction ps hp hc (correlationPrimeFactor f side a b) (n : ZMod ps.prod) *
        realAdditivePhase α ^ n)‖ ≤
      discreteVariation w N * (2 * (ps.map (correlationPrimeBound side)).prod *
        ((N : ℝ) + ps.prod * (1 + Real.log ps.prod))) := by
  let : NeZero ps.prod := ⟨(prime_list_prod_pos ps hp).ne'⟩
  apply weighted_periodic_linear_phase_bound
  · exact List.prod_nonneg (fun x hx => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
      exact correlationPrimeBound_nonneg side p)
  · exact density_correlation_coefficient_bound ps hp hc f hf side a b

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/GammaFactorialGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem gamma_factorial_growth : ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (s : ℂ), (1 / 4 : ℝ) ≤ s.re → s.re ≤ (N : ℝ) + 2 →
      ‖Complex.Gamma s‖ ≤ C + ((N + 1).factorial : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := gamma_positive_strip_bound (1 / 4) 2 (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro N s hs hs'
  by_cases hsmall : s.re ≤ 2
  · exact (hbound s hs hsmall).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · have hpos : 0 < s.re := by linarith
    have hm : Real.Gamma s.re ≤ Real.Gamma ((N : ℝ) + 2) :=
      Real.Gamma_strictMonoOn_Ici.monotoneOn (by change 2 ≤ s.re; linarith)
        (by change 2 ≤ (N : ℝ) + 2; linarith [Nat.cast_nonneg (α := ℝ) N]) hs'
    have he : Real.Gamma ((N : ℝ) + 2) = ((N + 1).factorial : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
        Real.Gamma_nat_eq_factorial (N + 1)
    calc
      _ ≤ Real.Gamma s.re := gamma_norm_le_real s hpos
      _ ≤ Real.Gamma ((N : ℝ) + 2) := hm
      _ = _ := he
      _ ≤ _ := le_add_of_nonneg_left hC.le

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterZeroPolynomial.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter Set
open scoped Topology BigOperators Classical

noncomputable def characterZeroPolynomial (χ : PrimitiveComplexCharacter)
    (S : Finset ℂ) (s : ℂ) : ℂ :=
  ∏ z ∈ S, (s - z) ^ analyticOrderNatAt χ.L z

theorem characterZeroPolynomial_analytic (χ : PrimitiveComplexCharacter)
    (S : Finset ℂ) (s : ℂ) : AnalyticAt ℂ (characterZeroPolynomial χ S) s := by
  exact S.analyticAt_fun_prod fun z _ => (analyticAt_id.sub analyticAt_const).pow _

theorem characterZeroPolynomial_ne_zero (χ : PrimitiveComplexCharacter)
    (S : Finset ℂ) (s : ℂ) (hs : s ∉ S) : characterZeroPolynomial χ S s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro z hz
  exact pow_ne_zero _ (sub_ne_zero.mpr (fun he => hs (he ▸ hz)))

theorem characterZeroPolynomial_insert (χ : PrimitiveComplexCharacter)
    (S : Finset ℂ) (z s : ℂ) (hz : z ∈ S) :
    characterZeroPolynomial χ S s =
      (s - z) ^ analyticOrderNatAt χ.L z * characterZeroPolynomial χ (S.erase z) s := by
  exact (Finset.mul_prod_erase S _ hz).symm


theorem character_remove_finite_zeros (χ : PrimitiveComplexCharacter) (S : Finset ℂ) :
    ∃ g : ℂ → ℂ, (∀ s, AnalyticAt ℂ g s) ∧
      (∀ s, χ.L s = characterZeroPolynomial χ S s * g s) ∧
      (∀ s ∈ S, g s ≠ 0) := by
  choose R hR hRne heR using fun z =>
    (χ.L_analytic z).analyticOrderAt_ne_top.mp (χ.L_order_ne_top z)
  let g : ℂ → ℂ := fun z => if z ∈ S then
    R z z / characterZeroPolynomial χ (S.erase z) z
    else χ.L z / characterZeroPolynomial χ S z
  have hlocal (z : ℂ) (hz : z ∈ S) :
      g =ᶠ[𝓝 z] fun s => R z s / characterZeroPolynomial χ (S.erase z) s := by
    have hav : ∀ᶠ s in 𝓝 z, s ∉ S.erase z :=
      (S.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [hav, heR z] with s hs he
    by_cases hsz : s = z
    · subst s
      simp only [g, ite_eq_left hz]
    · have hsS : s ∉ S := fun h => hs (Finset.mem_erase.mpr ⟨hsz, h⟩)
      simp only [g, ite_eq_right hsS]
      rw [characterZeroPolynomial_insert χ S z s hz, he]
      simp only [smul_eq_mul]
      exact mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.mpr hsz))
  have ha : ∀ s, AnalyticAt ℂ g s := by
    intro s
    by_cases hs : s ∈ S
    · exact ((hR s).div (characterZeroPolynomial_analytic χ (S.erase s) s)
        (characterZeroPolynomial_ne_zero χ (S.erase s) s (by simp))).congr
          (hlocal s hs).symm
    · apply ((χ.L_analytic s).div (characterZeroPolynomial_analytic χ S s)
        (characterZeroPolynomial_ne_zero χ S s hs)).congr
      have hav : ∀ᶠ z in 𝓝 s, z ∉ S := S.finite_toSet.isClosed.isOpen_compl.mem_nhds hs
      filter_upwards [hav] with z hz
      simp only [g, ite_eq_right hz, Pi.div_apply]
  refine ⟨g, ha, ?_, ?_⟩
  · intro s
    by_cases hs : s ∈ S
    · rw [(hlocal s hs).self_of_nhds, characterZeroPolynomial_insert χ S s s hs]
      have he := (heR s).self_of_nhds
      simp only [smul_eq_mul] at he
      rw [he]
      field_simp [characterZeroPolynomial_ne_zero χ (S.erase s) s (by simp)]
    · simp only [g, ite_eq_right hs]
      exact (mul_div_cancel₀ _ (characterZeroPolynomial_ne_zero χ S s hs)).symm
  · intro s hs
    simp only [g, ite_eq_left hs]
    exact div_ne_zero (hRne s) (characterZeroPolynomial_ne_zero χ (S.erase s) s (by simp))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/FiniteAnalyticZeroFactors.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter Set
open scoped Topology BigOperators Classical

noncomputable def finiteZeroPolynomial (f : ℂ → ℂ)
    (S : Finset ℂ) (s : ℂ) : ℂ :=
  ∏ z ∈ S, (s - z) ^ analyticOrderNatAt f z

theorem finiteZeroPolynomial_analytic (f : ℂ → ℂ)
    (S : Finset ℂ) (s : ℂ) : AnalyticAt ℂ (finiteZeroPolynomial f S) s := by
  exact S.analyticAt_fun_prod fun z _ => (analyticAt_id.sub analyticAt_const).pow _

theorem finiteZeroPolynomial_ne_zero (f : ℂ → ℂ)
    (S : Finset ℂ) (s : ℂ) (hs : s ∉ S) : finiteZeroPolynomial f S s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro z hz
  exact pow_ne_zero _ (sub_ne_zero.mpr (fun he => hs (he ▸ hz)))

theorem finiteZeroPolynomial_insert (f : ℂ → ℂ)
    (S : Finset ℂ) (z s : ℂ) (hz : z ∈ S) :
    finiteZeroPolynomial f S s =
      (s - z) ^ analyticOrderNatAt f z * finiteZeroPolynomial f (S.erase z) s := by
  exact (Finset.mul_prod_erase S _ hz).symm


theorem remove_finite_analytic_zeros (f : ℂ → ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) (horder : ∀ z, analyticOrderAt f z ≠ ⊤) (S : Finset ℂ) :
    ∃ g : ℂ → ℂ, (∀ s, AnalyticAt ℂ g s) ∧
      (∀ s, f s = finiteZeroPolynomial f S s * g s) ∧
      (∀ s ∈ S, g s ≠ 0) := by
  choose R hR hRne heR using fun z =>
    (hf z).analyticOrderAt_ne_top.mp (horder z)
  let g : ℂ → ℂ := fun z => if z ∈ S then
    R z z / finiteZeroPolynomial f (S.erase z) z
    else f z / finiteZeroPolynomial f S z
  have hlocal (z : ℂ) (hz : z ∈ S) :
      g =ᶠ[𝓝 z] fun s => R z s / finiteZeroPolynomial f (S.erase z) s := by
    have hav : ∀ᶠ s in 𝓝 z, s ∉ S.erase z :=
      (S.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [hav, heR z] with s hs he
    by_cases hsz : s = z
    · subst s
      simp only [g, ite_eq_left hz]
    · have hsS : s ∉ S := fun h => hs (Finset.mem_erase.mpr ⟨hsz, h⟩)
      simp only [g, ite_eq_right hsS]
      rw [finiteZeroPolynomial_insert f S z s hz, he]
      simp only [smul_eq_mul]
      exact mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.mpr hsz))
  have ha : ∀ s, AnalyticAt ℂ g s := by
    intro s
    by_cases hs : s ∈ S
    · exact ((hR s).div (finiteZeroPolynomial_analytic f (S.erase s) s)
        (finiteZeroPolynomial_ne_zero f (S.erase s) s (by simp))).congr
          (hlocal s hs).symm
    · apply ((hf s).div (finiteZeroPolynomial_analytic f S s)
        (finiteZeroPolynomial_ne_zero f S s hs)).congr
      have hav : ∀ᶠ z in 𝓝 s, z ∉ S := S.finite_toSet.isClosed.isOpen_compl.mem_nhds hs
      filter_upwards [hav] with z hz
      simp only [g, ite_eq_right hz, Pi.div_apply]
  refine ⟨g, ha, ?_, ?_⟩
  · intro s
    by_cases hs : s ∈ S
    · rw [(hlocal s hs).self_of_nhds, finiteZeroPolynomial_insert f S s s hs]
      have he := (heR s).self_of_nhds
      simp only [smul_eq_mul] at he
      rw [he]
      field_simp [finiteZeroPolynomial_ne_zero f (S.erase s) s (by simp)]
    · simp only [g, ite_eq_right hs]
      exact (mul_div_cancel₀ _ (finiteZeroPolynomial_ne_zero f S s hs)).symm
  · intro s hs
    simp only [g, ite_eq_left hs]
    exact div_ne_zero (hRne s) (finiteZeroPolynomial_ne_zero f (S.erase s) s (by simp))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/FiniteZeroQuotientGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Metric Set
open scoped BigOperators

theorem finite_zero_quotient_log_growth (f g : ℂ → ℂ) (S : Finset ℂ) (R : ℕ)
    (hS : ∀ z ∈ S, ‖z‖ ≤ (R : ℝ)) (A : ℝ) (_hA : 0 < A)
    (hg : ∀ z, AnalyticAt ℂ g z) (hne : ∀ z, g z ≠ 0)
    (he : ∀ z, f z = finiteZeroPolynomial f S z * g z)
    (hf : ∀ (N : ℕ) (z : ℂ), ‖z‖ ≤ (N : ℝ) + 1 →
      Real.log ‖f z‖ ≤ A * ((N : ℝ) + 3) * (1 + Real.log ((N : ℝ) + 3))) :
    ∀ (N : ℕ) (z : ℂ), ‖z‖ ≤ (N : ℝ) + 1 →
      Real.log ‖g z‖ ≤ A * ((N : ℝ) + R + 4) * (1 + Real.log ((N : ℝ) + R + 4)) := by
  intro N z hz
  let r : ℝ := (N : ℝ) + R + 2
  let B : ℝ := A * ((N : ℝ) + R + 4) * (1 + Real.log ((N : ℝ) + R + 4))
  have hr : 0 < r := by dsimp [r]; positivity
  have hbd : ∀ w ∈ sphere (0 : ℂ) r, ‖g w‖ ≤ Real.exp B := by
    intro w hw
    have hnw : ‖w‖ = r := by simpa using hw
    have hdist (u : ℂ) (hu : u ∈ S) : 1 ≤ ‖w - u‖ := by
      have hh := norm_le_norm_sub_add w u
      have hsu := hS u hu
      dsimp [r] at hnw
      linarith [Nat.cast_nonneg (α := ℝ) N]
    have hp : 1 ≤ ‖finiteZeroPolynomial f S w‖ := by
      rw [finiteZeroPolynomial, norm_prod]
      apply Finset.one_le_prod₀
      intro u hu
      rw [norm_pow]
      exact one_le_pow₀ (hdist u hu)
    have hfn : 0 < ‖f w‖ := by
      rw [he w, norm_mul]
      exact mul_pos (by linarith) (norm_pos_iff.mpr (hne w))
    have hlog := hf (N + R + 1) w (by push_cast; dsimp [r] at hnw; linarith)
    have hlog' : Real.log ‖f w‖ ≤ B := by
      simpa only [Nat.cast_add, Nat.cast_one, B,
        show (N : ℝ) + R + 1 + 3 = (N : ℝ) + R + 4 by ring] using hlog
    calc
      _ ≤ ‖finiteZeroPolynomial f S w‖ * ‖g w‖ := le_mul_of_one_le_left (norm_nonneg _) hp
      _ = ‖f w‖ := by rw [he w, norm_mul]
      _ ≤ Real.exp B := by simpa only [Real.exp_log hfn] using Real.exp_le_exp.mpr hlog'
  have hn : ‖g z‖ ≤ Real.exp B := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) r) isBounded_ball
    · exact DiffContOnCl.mk_ball (fun w _ => (hg w).differentiableAt.differentiableWithinAt)
        (fun w _ => (hg w).continuousAt.continuousWithinAt)
    · rwa [frontier_ball 0 hr.ne']
    · rw [closure_ball 0 hr.ne', mem_closedBall, dist_zero_right]
      dsimp [r]
      linarith [Nat.cast_nonneg (α := ℝ) R]
  have hh := Real.log_le_log (norm_pos_iff.mpr (hne z)) hn
  simpa only [Real.log_exp] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/HighZeroTailBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem zero_height_log_count {ι : Type*} (S : Finset ι) (h : ι → ℝ)
    (Q K : ℝ) (hQ : 1 ≤ Q) (hK : 0 ≤ K) (hh : ∀ i ∈ S, 0 ≤ h i)
    (hcount : ∀ t : ℝ, 0 ≤ t →
      ((S.filter (fun i => h i ≤ t)).card : ℝ) ≤ K * (t + 1) * Real.log (Q * (t + 2))) :
    ∀ s : ℝ, 0 ≤ s →
      ((S.filter (fun i => Real.log (1 + h i) ≤ s)).card : ℝ) ≤
        (2 * K * (Real.log Q + 3)) * Real.exp (2 * s) := by
  intro s hs
  have hQp : 0 < Q := by linarith
  have he : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have hsub : S.filter (fun i => Real.log (1 + h i) ≤ s) ⊆
      S.filter (fun i => h i ≤ Real.exp s) := by
    intro i hi
    obtain ⟨hiS, hi⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨hiS, ?_⟩
    have hpos : 0 < 1 + h i := by linarith [hh i hiS]
    have hex := (Real.log_le_iff_le_exp hpos).mp hi
    linarith
  have hlog : Real.log (Q * (Real.exp s + 2)) ≤ (Real.log Q + 3) * Real.exp s := by
    rw [Real.log_mul hQp.ne' (by positivity : Real.exp s + 2 ≠ 0)]
    have he2 : 3 ≤ Real.exp (2 : ℝ) := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hinside : Real.exp s + 2 ≤ Real.exp (s + 2) := by
      rw [Real.exp_add]
      nlinarith
    have hl := Real.log_le_log (by positivity : 0 < Real.exp s + 2) hinside
    rw [Real.log_exp] at hl
    have hq := mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ Real.log Q + 2)
    have hs' := Real.add_one_le_exp s
    nlinarith
  have hlog0 : 0 ≤ Real.log (Q * (Real.exp s + 2)) :=
    Real.log_nonneg (by nlinarith)
  calc
    _ ≤ ((S.filter (fun i => h i ≤ Real.exp s)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ K * (Real.exp s + 1) * Real.log (Q * (Real.exp s + 2)) :=
      hcount (Real.exp s) (Real.exp_nonneg _)
    _ ≤ (K * (2 * Real.exp s)) * ((Real.log Q + 3) * Real.exp s) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (by linarith) hK
      · exact hlog
      · exact hlog0
      · positivity
    _ = (2 * K * (Real.log Q + 3)) * Real.exp (2 * s) := by
      rw [show 2 * s = s + s by ring, Real.exp_add]
      ring

theorem finite_high_zero_tail_bound {ι : Type*} (S : Finset ι) (h : ι → ℝ)
    (Q K T : ℝ) (hQ : 1 ≤ Q) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hh : ∀ i ∈ S, T ≤ h i)
    (hcount : ∀ t : ℝ, 0 ≤ t →
      ((S.filter (fun i => h i ≤ t)).card : ℝ) ≤ K * (t + 1) * Real.log (Q * (t + 2))) :
    (∑ i ∈ S, Real.exp (-8 * Real.log (1 + h i))) ≤
      2 * (2 * K * (Real.log Q + 3)) ^ 2 * Real.exp (-4 * Real.log (1 + T)) := by
  have hh0 (i) (hi : i ∈ S) : 0 ≤ h i := hT.trans (hh i hi)
  have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have hu : 0 ≤ Real.log (1 + T) := Real.log_nonneg (by linarith)
  have hh' := finite_laplace_density_bound S (fun i => Real.log (1 + h i)) 2
    (2 * K * (Real.log Q + 3)) 8 (Real.log (1 + T)) (by norm_num) (by positivity)
    (by norm_num) hu
    (fun i hi => Real.log_le_log (by linarith : 0 < 1 + T) (by linarith [hh i hi]))
    (zero_height_log_count S h Q K hQ hK hh0 hcount)
  rw [show -(8 * Real.log (1 + T)) / 2 = -4 * Real.log (1 + T) by ring] at hh'
  exact hh'

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RectangleLogIntegrals.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Set
open scoped Interval

noncomputable def rectangleBoundaryIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x in a..b, f (x + c * I)) - (∫ x in a..b, f (x + d * I)) +
    I * (∫ y in c..d, f (b + y * I)) - I * (∫ y in c..d, f (a + y * I))

theorem reciprocal_horizontal_integral (a b h : ℝ) (hh : h ≠ 0) :
    (∫ x in a..b, ((x : ℂ) + h * I)⁻¹) = log (b + h * I) - log (a + h * I) := by
  have hne (x : ℝ) : (x : ℂ) + h * I ≠ 0 := by
    intro he
    have := congrArg Complex.im he
    simp only [add_im, ofReal_im, mul_im, I_im, I_re, ofReal_re, mul_one,
      mul_zero, add_zero, zero_add, zero_im] at this
    exact hh this
  have hc : Continuous (fun x : ℝ => ((x : ℂ) + h * I)⁻¹) :=
    (Complex.continuous_ofReal.add continuous_const).inv₀ hne
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hc.intervalIntegrable _ _)
  intro x _
  have hp := (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((h : ℂ) * I)
  have hs : (x : ℂ) + h * I ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    right
    simpa using hh
  simpa using hp.clog_real hs

theorem reciprocal_vertical_integral_right (x c d : ℝ) (hx : 0 < x) :
    I * (∫ y in c..d, ((x : ℂ) + y * I)⁻¹) =
      log (x + d * I) - log (x + c * I) := by
  have hne (y : ℝ) : (x : ℂ) + y * I ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  have hc : Continuous (fun y : ℝ => I * ((x : ℂ) + y * I)⁻¹) :=
    continuous_const.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).inv₀ hne)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hc.intervalIntegrable _ _)
  intro y _
  have hp := ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
  have hs : (x : ℂ) + y * I ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    left
    simpa using hx
  simpa [div_eq_mul_inv] using hp.clog_real hs

theorem reciprocal_vertical_integral_left (x c d : ℝ) (hx : x < 0) :
    I * (∫ y in c..d, ((x : ℂ) + y * I)⁻¹) =
      log (-(x + d * I)) - log (-(x + c * I)) := by
  have hne (y : ℝ) : (x : ℂ) + y * I ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  have hc : Continuous (fun y : ℝ => I * ((x : ℂ) + y * I)⁻¹) :=
    continuous_const.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).inv₀ hne)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hc.intervalIntegrable _ _)
  intro y _
  have hp := (((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)).neg
  have hs : -((x : ℂ) + y * I) ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    left
    simpa using neg_pos.mpr hx
  simpa only [Pi.neg_apply, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, one_mul, neg_div_neg_eq, div_eq_mul_inv, inv_neg, neg_mul_neg] using hp.clog_real hs

theorem log_neg_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    log (-z) = log z - (Real.pi : ℂ) * I := by
  apply Complex.ext
  · simp [log_re]
  · simpa only [log_im, sub_im, add_im, mul_im, ofReal_im, ofReal_re, I_re, I_im, mul_one, mul_zero, add_zero, zero_mul] using arg_neg_eq_arg_sub_pi_of_im_pos hz

theorem log_neg_of_im_neg {z : ℂ} (hz : z.im < 0) :
    log (-z) = log z + (Real.pi : ℂ) * I := by
  apply Complex.ext
  · simp [log_re]
  · simpa only [log_im, sub_im, add_im, mul_im, ofReal_im, ofReal_re, I_re, I_im, mul_one, mul_zero, add_zero, zero_mul] using arg_neg_eq_arg_add_pi_of_im_neg hz

theorem rectangleBoundaryIntegral_reciprocal (a b c d : ℝ)
    (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    rectangleBoundaryIntegral (fun z => z⁻¹) a b c d = 2 * (Real.pi : ℂ) * I := by
  rw [rectangleBoundaryIntegral, reciprocal_horizontal_integral a b c hc.ne,
    reciprocal_horizontal_integral a b d hd.ne', reciprocal_vertical_integral_right b c d hb,
    reciprocal_vertical_integral_left a c d ha,
    log_neg_of_im_pos (by simpa using hd), log_neg_of_im_neg (by simpa using hc)]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RectangleBoundary.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

open Complex MeasureTheory Set
open scoped Interval BigOperators

structure RectangleIntegrable (f : ℂ → ℂ) (a b c d : ℝ) : Prop where
  bottom : IntervalIntegrable (fun x : ℝ => f (x + c * I)) volume a b
  top : IntervalIntegrable (fun x : ℝ => f (x + d * I)) volume a b
  right : IntervalIntegrable (fun y : ℝ => f (b + y * I)) volume c d
  left : IntervalIntegrable (fun y : ℝ => f (a + y * I)) volume c d

theorem RectangleIntegrable.add {f g : ℂ → ℂ} {a b c d : ℝ}
    (hf : RectangleIntegrable f a b c d) (hg : RectangleIntegrable g a b c d) :
    RectangleIntegrable (fun z => f z + g z) a b c d :=
  ⟨hf.bottom.add hg.bottom, hf.top.add hg.top, hf.right.add hg.right, hf.left.add hg.left⟩

theorem rectangleBoundaryIntegral_add {f g : ℂ → ℂ} {a b c d : ℝ}
    (hf : RectangleIntegrable f a b c d) (hg : RectangleIntegrable g a b c d) :
    rectangleBoundaryIntegral (fun z => f z + g z) a b c d =
      rectangleBoundaryIntegral f a b c d + rectangleBoundaryIntegral g a b c d := by
  simp only [rectangleBoundaryIntegral, intervalIntegral.integral_add hf.bottom hg.bottom,
    intervalIntegral.integral_add hf.top hg.top, intervalIntegral.integral_add hf.right hg.right,
    intervalIntegral.integral_add hf.left hg.left]
  ring

theorem RectangleIntegrable.const_mul {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : RectangleIntegrable f a b c d) (v : ℂ) :
    RectangleIntegrable (fun z => v * f z) a b c d :=
  ⟨hf.bottom.const_mul v, hf.top.const_mul v, hf.right.const_mul v, hf.left.const_mul v⟩

theorem rectangleBoundaryIntegral_const_mul (f : ℂ → ℂ) (v : ℂ) (a b c d : ℝ) :
    rectangleBoundaryIntegral (fun z => v * f z) a b c d = v * rectangleBoundaryIntegral f a b c d := by
  simp only [rectangleBoundaryIntegral, intervalIntegral.integral_const_mul]
  ring

theorem RectangleIntegrable.sum {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} {a b c d : ℝ}
    (h : ∀ i ∈ S, RectangleIntegrable (f i) a b c d) :
    RectangleIntegrable (fun z => ∑ i ∈ S, f i z) a b c d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨by simp, by simp, by simp, by simp⟩
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem rectangleBoundaryIntegral_sum {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ}
    {a b c d : ℝ} (h : ∀ i ∈ S, RectangleIntegrable (f i) a b c d) :
    rectangleBoundaryIntegral (fun z => ∑ i ∈ S, f i z) a b c d =
      ∑ i ∈ S, rectangleBoundaryIntegral (f i) a b c d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rectangleBoundaryIntegral]
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    rw [rectangleBoundaryIntegral_add (h i (Finset.mem_insert_self _ _))
      (RectangleIntegrable.sum S (fun j hj => h j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]

theorem rectangleBoundaryIntegral_translate (f : ℂ → ℂ) (z : ℂ) (a b c d : ℝ) :
    rectangleBoundaryIntegral (fun s => f (s - z)) a b c d =
      rectangleBoundaryIntegral f (a - z.re) (b - z.re) (c - z.im) (d - z.im) := by
  have hh (h : ℝ) (x : ℝ) : (x : ℂ) + h * I - z =
      ((x - z.re : ℝ) : ℂ) + (h - z.im) * I := by
    apply Complex.ext <;> simp
  have hv (h : ℝ) (y : ℝ) : (h : ℂ) + y * I - z =
      ((h - z.re : ℝ) : ℂ) + (y - z.im) * I := by
    apply Complex.ext <;> simp
  have hi (h : ℝ) : (∫ x in a..b, f ((x : ℂ) + h * I - z)) =
      ∫ x in a - z.re..b - z.re, f ((x : ℂ) + (h - z.im) * I) := by
    rw [← intervalIntegral.integral_comp_sub_right (fun x : ℝ => f ((x : ℂ) + (h - z.im) * I)) z.re]
    apply intervalIntegral.integral_congr
    intro x _
    exact congrArg f (hh h x)
  have hj (h : ℝ) : (∫ y in c..d, f ((h : ℂ) + y * I - z)) =
      ∫ y in c - z.im..d - z.im, f (((h - z.re : ℝ) : ℂ) + y * I) := by
    rw [← intervalIntegral.integral_comp_sub_right (fun y : ℝ => f (((h - z.re : ℝ) : ℂ) + y * I)) z.im]
    apply intervalIntegral.integral_congr
    intro y _
    simpa only [Complex.ofReal_sub] using congrArg f (hv h y)
  unfold rectangleBoundaryIntegral
  rw [hi, hi, hj, hj]
  simp only [Complex.ofReal_sub]

theorem rectangleBoundaryIntegral_sub_inv (z : ℂ) (a b c d : ℝ)
    (ha : a < z.re) (hb : z.re < b) (hc : c < z.im) (hd : z.im < d) :
    rectangleBoundaryIntegral (fun s => (s - z)⁻¹) a b c d = 2 * (Real.pi : ℂ) * I := by
  rw [rectangleBoundaryIntegral_translate]
  exact rectangleBoundaryIntegral_reciprocal _ _ _ _ (sub_neg.mpr ha) (sub_pos.mpr hb)
    (sub_neg.mpr hc) (sub_pos.mpr hd)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RectangleGeometry.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

open Complex MeasureTheory Set
open scoped Interval

def contourRectangleBoundary (a b c d : ℝ) : Set ℂ :=
  {z | z.re ∈ uIcc a b ∧ z.im ∈ uIcc c d ∧
    (z.re = a ∨ z.re = b ∨ z.im = c ∨ z.im = d)}

theorem contourBoundary_bottom {a b c d x : ℝ} (hx : x ∈ uIcc a b) :
    (x : ℂ) + c * I ∈ contourRectangleBoundary a b c d := by
  simpa [contourRectangleBoundary] using hx

theorem contourBoundary_top {a b c d x : ℝ} (hx : x ∈ uIcc a b) :
    (x : ℂ) + d * I ∈ contourRectangleBoundary a b c d := by
  simpa [contourRectangleBoundary] using hx

theorem contourBoundary_right {a b c d y : ℝ} (hy : y ∈ uIcc c d) :
    (b : ℂ) + y * I ∈ contourRectangleBoundary a b c d := by
  simpa [contourRectangleBoundary] using hy

theorem contourBoundary_left {a b c d y : ℝ} (hy : y ∈ uIcc c d) :
    (a : ℂ) + y * I ∈ contourRectangleBoundary a b c d := by
  simpa [contourRectangleBoundary] using hy

theorem rectangleIntegrable_of_continuousOn {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : ContinuousOn f (contourRectangleBoundary a b c d)) :
    RectangleIntegrable f a b c d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hf.comp (continuous_ofReal.add continuous_const).continuousOn
      (fun _ hx => contourBoundary_bottom hx)).intervalIntegrable
  · exact (hf.comp (continuous_ofReal.add continuous_const).continuousOn
      (fun _ hx => contourBoundary_top hx)).intervalIntegrable
  · exact (hf.comp (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
      (fun _ hy => contourBoundary_right hy)).intervalIntegrable
  · exact (hf.comp (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
      (fun _ hy => contourBoundary_left hy)).intervalIntegrable

theorem rectangleBoundaryIntegral_congr {f g : ℂ → ℂ} {a b c d : ℝ}
    (h : EqOn f g (contourRectangleBoundary a b c d)) :
    rectangleBoundaryIntegral f a b c d = rectangleBoundaryIntegral g a b c d := by
  unfold rectangleBoundaryIntegral
  rw [intervalIntegral.integral_congr (fun x hx => h (contourBoundary_bottom hx)),
    intervalIntegral.integral_congr (fun x hx => h (contourBoundary_top hx)),
    intervalIntegral.integral_congr (fun y hy => h (contourBoundary_right hy)),
    intervalIntegral.integral_congr (fun y hy => h (contourBoundary_left hy))]

theorem contourBoundary_ne_interior {a b c d : ℝ} {z w : ℂ}
    (hz : a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d)
    (hw : w ∈ contourRectangleBoundary a b c d) : w ≠ z := by
  intro he
  subst w
  rcases hw.2.2 with ha | hb | hc | hd <;> linarith [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]

theorem rectangleIntegrable_sub_inv {a b c d : ℝ} {z : ℂ}
    (hz : a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d) :
    RectangleIntegrable (fun w => (w - z)⁻¹) a b c d := by
  apply rectangleIntegrable_of_continuousOn
  exact (continuous_id.sub continuous_const).continuousOn.inv₀
    (fun w hw => sub_ne_zero.mpr (contourBoundary_ne_interior hz hw))

theorem rectangleBoundaryIntegral_eq_zero {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : AnalyticOnNhd ℂ f (uIcc a b ×ℂ uIcc c d)) :
    rectangleBoundaryIntegral f a b c d = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + c * I) ((b : ℂ) + d * I) (by simpa using hf.differentiableOn)
  simpa [rectangleBoundaryIntegral, smul_eq_mul] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/LogDerivativeSecondBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter Metric Set
open scoped Topology

theorem deriv_logDeriv_norm_le_of_disk (g : ℂ → ℂ) (R A : ℝ)
    (hR : 0 < R) (hA : 0 < A)
    (hg : AnalyticOnNhd ℂ g (ball 0 R)) (hne : ∀ z ∈ ball 0 R, g z ≠ 0)
    (hlog : ∀ z ∈ ball 0 R, Real.log ‖g z‖ - Real.log ‖g 0‖ ≤ A) :
    ‖deriv (logDeriv g) 0‖ ≤ 16 * A / R ^ 2 := by
  obtain ⟨F, hF0, hF, heF⟩ := exists_normalized_log_on_ball g R hR hg hne
  have hd : DifferentiableOn ℂ F (ball 0 R) := fun z hz =>
    (hF z hz).differentiableAt.differentiableWithinAt
  have hreal : MapsTo F (ball 0 R) {z : ℂ | z.re ≤ A} := by
    intro z hz
    change (F z).re ≤ A
    rw [normalized_log_re g F z (hne 0 (mem_ball_self hR)) (heF z hz)]
    exact hlog z hz
  have hhalf : 0 < R / 2 := by positivity
  have hsmall (z : ℂ) (hz : z ∈ closedBall 0 (R / 2)) : z ∈ ball 0 R :=
    mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hz) (by linarith))
  have hdc : DiffContOnCl ℂ F (ball 0 (R / 2)) := by
    refine ⟨hd.mono (ball_subset_ball (by linarith)), ?_⟩
    rw [closure_ball 0 hhalf.ne']
    exact fun z hz => (hF z (hsmall z hz)).continuousAt.continuousWithinAt
  have hb : ∀ z ∈ sphere 0 (R / 2), ‖F z‖ ≤ 2 * A := by
    intro z hz
    have hn : ‖z‖ = R / 2 := by simpa using hz
    have hh := Complex.borelCaratheodory_zero hA hd hreal hR
      (hsmall z (sphere_subset_closedBall hz)) hF0
    rw [hn] at hh
    convert hh using 1
    field_simp
    ring
  have he : deriv F =ᶠ[𝓝 (0 : ℂ)] logDeriv g := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] with z hz
    exact (hF z hz).deriv
  have he' : iteratedDeriv 2 F 0 = deriv (logDeriv g) 0 := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using he.deriv_eq
  have hh := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hhalf hdc hb
  rw [he'] at hh
  convert hh using 1
  norm_num
  field_simp
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/LogDerivativeVanishing.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter Metric
open scoped Topology

theorem deriv_logDeriv_eq_zero_of_disk_bounds (g : ℂ → ℂ)
    (hg : ∀ z, AnalyticAt ℂ g z) (hne : ∀ z, g z ≠ 0)
    (R A : ℕ → ℝ) (hR : ∀ n, 0 < R n) (hA : ∀ n, 0 < A n)
    (hlog : ∀ n z, z ∈ ball 0 (R n) →
      Real.log ‖g z‖ - Real.log ‖g 0‖ ≤ A n)
    (hsmall : Tendsto (fun n => A n / (R n) ^ 2) atTop (𝓝 0)) :
    deriv (logDeriv g) 0 = 0 := by
  have hb (n : ℕ) : ‖deriv (logDeriv g) 0‖ ≤ 16 * (A n / (R n) ^ 2) := by
    simpa only [mul_div_assoc] using deriv_logDeriv_norm_le_of_disk g (R n) (A n)
      (hR n) (hA n) (fun z _ => hg z) (fun z _ => hne z) (hlog n)
  have ht : Tendsto (fun n => 16 * (A n / (R n) ^ 2)) atTop (𝓝 0) := by
    simpa using hsmall.const_mul 16
  have hh : ‖deriv (logDeriv g) 0‖ ≤ 0 := ge_of_tendsto ht (Eventually.of_forall hb)
  exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/PrimitiveCharacterCard.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def PrimitiveComplexCharacter.atModulus (χ : PrimitiveComplexCharacter)
    (q : ℕ) (h : χ.modulus = q) : DirichletCharacter ℂ q := h ▸ χ.character

theorem primitive_character_fiber_card (F : Finset PrimitiveComplexCharacter)
    (q : ℕ) (hq : 0 < q) : (F.filter (fun χ => χ.modulus = q)).card ≤ q := by
  let S := F.filter (fun χ => χ.modulus = q)
  let f : S → DirichletCharacter ℂ q := fun χ =>
    χ.val.atModulus q (Finset.mem_filter.mp χ.property).2
  have hf : Function.Injective f := by
    intro χ ψ he
    apply Subtype.ext
    have hχ := (Finset.mem_filter.mp χ.property).2
    have hψ := (Finset.mem_filter.mp ψ.property).2
    obtain ⟨⟨m, hm, c, hc, hn⟩, hmem⟩ := χ
    obtain ⟨⟨n, hp, d, hd, hd'⟩, hmem'⟩ := ψ
    dsimp at hχ hψ
    subst m
    subst n
    dsimp [f, PrimitiveComplexCharacter.atModulus] at he
    cases he
    rfl
  have : NeZero q := ⟨hq.ne'⟩
  calc
    _ = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (DirichletCharacter ℂ q) := Fintype.card_le_of_injective f hf
    _ = q.totient := by
      rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    _ ≤ q := Nat.totient_le q

theorem primitive_character_family_card (F : Finset PrimitiveComplexCharacter)
    (Q : ℕ) (hF : ∀ χ ∈ F, χ.modulus ≤ Q) : F.card ≤ Q ^ 2 := by
  have hmap : (F : Set PrimitiveComplexCharacter).MapsTo
      PrimitiveComplexCharacter.modulus (Finset.Icc 1 Q) := by
    intro χ hχ
    exact Finset.mem_Icc.mpr ⟨χ.positive, hF χ hχ⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, Q := by
      apply Finset.sum_le_sum
      intro q hq
      exact (primitive_character_fiber_card F q (Finset.mem_Icc.mp hq).1).trans
        (Finset.mem_Icc.mp hq).2
    _ = Q ^ 2 := by simp [Nat.card_Icc, pow_two]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/GammaLogDerivativeGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter
open scoped Topology

theorem gamma_logDeriv_nat (n : ℕ) :
    logDeriv Complex.Gamma ((n : ℂ) + 1) =
      (-Real.eulerMascheroniConstant + (harmonic n : ℝ) : ℂ) := by
  rw [logDeriv_apply, Complex.deriv_Gamma_nat, Complex.Gamma_nat_eq_factorial]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [mul_div_cancel_left₀ _ hn]
  push_cast
  rfl

theorem gamma_logDeriv_nat_re_tendsto :
    Tendsto (fun n : ℕ => (logDeriv Complex.Gamma ((n : ℂ) + 1)).re) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have h1 := Real.tendsto_harmonic_sub_log.eventually
    (lt_mem_nhds (show Real.eulerMascheroniConstant - 1 < Real.eulerMascheroniConstant by linarith))
  have h2 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (b + 1)
  filter_upwards [h1, h2] with n hn hn'
  simp only [Function.comp_apply] at hn'
  rw [gamma_logDeriv_nat]
  simp only [add_re, neg_re, ofReal_re]
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/LogarithmicDiskRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped Topology

theorem logarithmic_disk_rate (A b D : ℝ) (hb : 1 ≤ b) :
    Tendsto (fun n : ℕ =>
      (A * ((n : ℝ) + b) * (1 + Real.log ((n : ℝ) + b)) + D) / ((n : ℝ) + 1) ^ 2)
      atTop (𝓝 0) := by
  have hx : Tendsto (fun n : ℕ => (n : ℝ) + b) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n : ℕ => (b - 1) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hy
  have hr : Tendsto (fun n : ℕ => ((n : ℝ) + b) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have hh := hc.const_add 1
    convert hh using 1
    · funext n
      field_simp
      ring
    · simp
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + b) / ((n : ℝ) + b)) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero, Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hx
  have hlog' : Tendsto (fun n : ℕ => (1 + Real.log ((n : ℝ) + b)) / ((n : ℝ) + b)) atTop (𝓝 0) := by
    simpa only [zero_add, add_div] using (tendsto_const_nhds.div_atTop hx).add hlog
  have hpow : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hy
  have hd : Tendsto (fun n : ℕ => D / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hpow
  have hh := ((hr.pow 2).const_mul A).mul hlog' |>.add hd
  simp only [one_pow, mul_one, mul_zero, zero_add] at hh
  convert hh using 1
  funext n
  have hxn : (n : ℝ) + b ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hyn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hxn, hyn]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/FiniteZeroLogDerivative.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter Metric Set
open scoped Topology BigOperators


theorem finite_zero_quotient_logDeriv_constant (f g : ℂ → ℂ) (S : Finset ℂ)
    (hg : ∀ z, AnalyticAt ℂ g z) (hne : ∀ z, g z ≠ 0)
    (he : ∀ z, f z = finiteZeroPolynomial f S z * g z)
    (A : ℝ) (hA : 0 < A)
    (hf : ∀ (N : ℕ) (z : ℂ), ‖z‖ ≤ (N : ℝ) + 1 →
      Real.log ‖f z‖ ≤ A * ((N : ℝ) + 3) * (1 + Real.log ((N : ℝ) + 3))) :
    ∃ c : ℂ, ∀ z, logDeriv g z = c := by
  obtain ⟨R, hR⟩ := exists_nat_gt (∑ z ∈ S, ‖z‖)
  have hS : ∀ z ∈ S, ‖z‖ ≤ (R : ℝ) := by
    intro z hz
    exact (Finset.single_le_sum (fun w _ => norm_nonneg w) hz).trans hR.le
  have hgrowth := finite_zero_quotient_log_growth f g S R hS A hA hg hne he hf
  have hderiv : ∀ w, deriv (logDeriv g) w = 0 := by
    intro w
    obtain ⟨m, hm⟩ := exists_nat_gt ‖w‖
    let b : ℝ := (m : ℝ) + R + 4
    let D : ℝ := |Real.log ‖g w‖| + 1
    let B : ℕ → ℝ := fun n => A * ((n : ℝ) + b) * (1 + Real.log ((n : ℝ) + b)) + D
    have hb : 1 ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) R]
    have hB (n : ℕ) : 0 < B n := by
      have hl : 0 ≤ Real.log ((n : ℝ) + b) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
      dsimp [B, D]
      positivity
    have hlocal : ∀ (n : ℕ) (z : ℂ), z ∈ ball (0 : ℂ) ((n : ℝ) + 1) →
        Real.log ‖g (z + w)‖ - Real.log ‖g (0 + w)‖ ≤ B n := by
      intro n z hz
      have hzn : ‖z‖ < (n : ℝ) + 1 := by simpa only [mem_ball, dist_zero_right] using hz
      have hzw : ‖z + w‖ ≤ ((n + m : ℕ) : ℝ) + 1 := by
        have hh := norm_add_le z w
        push_cast
        linarith
      have hh := hgrowth (n + m) (z + w) hzw
      simp only [Nat.cast_add] at hh
      dsimp [B, b, D]
      simp only [zero_add]
      simp only [add_assoc] at hh ⊢
      linarith [neg_le_abs (Real.log ‖g w‖)]
    have hh := deriv_logDeriv_eq_zero_of_disk_bounds (fun z => g (z + w))
      (fun z => (hg (z + w)).comp (f := fun u : ℂ => u + w) (x := z) (by fun_prop))
      (fun z => hne (z + w)) (fun n => (n : ℝ) + 1) B (fun _ => by positivity) hB hlocal
      (logarithmic_disk_rate A b D hb)
    have hshift : logDeriv (fun z => g (z + w)) = fun z => logDeriv g (z + w) := by
      funext z
      have hc := logDeriv_comp (f := g) (g := fun u : ℂ => u + w) (x := z)
        (hg (z + w)).differentiableAt (differentiableAt_id.add_const w)
      simpa [Function.comp_def] using hc
    rw [hshift, deriv_comp_add_const, zero_add] at hh
    exact hh
  have hd : Differentiable ℂ (logDeriv g) := fun z =>
    ((hg z).deriv.div (hg z) (hne z)).differentiableAt
  refine ⟨logDeriv g 0, fun z => ?_⟩
  exact isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    hd.differentiableOn (fun w _ => hderiv w) (mem_univ z) (mem_univ 0)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/FiniteZeroPolynomialLogDerivative.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped BigOperators

theorem finiteZeroPolynomial_logDeriv (f : ℂ → ℂ) (S : Finset ℂ)
    (s : ℂ) (hs : s ∉ S) :
    logDeriv (finiteZeroPolynomial f S) s =
      ∑ z ∈ S, (analyticOrderNatAt f z : ℂ) / (s - z) := by
  change logDeriv (fun w => ∏ z ∈ S, (w - z) ^ analyticOrderNatAt f z) s = _
  rw [logDeriv_fun_prod]
  · apply Finset.sum_congr rfl
    intro z hz
    have hp := logDeriv_fun_pow (f := fun w : ℂ => w - z) (x := s)
      (differentiableAt_id.sub_const z) (analyticOrderNatAt f z)
    rw [hp]
    simp [logDeriv_apply, div_eq_mul_inv]
  · intro z hz
    exact pow_ne_zero _ (sub_ne_zero.mpr (fun he => hs (he ▸ hz)))
  · intro z _
    exact (differentiableAt_id.sub_const z).pow _

end Ostmann

end OAI

end

import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TruncatedQuadraticCorrelation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticGcdExpansion

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticDensitySum.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap

noncomputable def quadraticDensityTerm {q : ℕ} [NeZero q] (g : ZMod q → ℂ)
    (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ)) (R v : ℝ) (s w : ℕ) : ℂ :=
  g (a * (w : ZMod q) ^ 2 * (s : ZMod q)) *
    realAdditivePhase (θ * v * (w : ℝ) ^ 2 / q) ^ s *
      Φ ((s : ℝ) * v * (w : ℝ) ^ 2 / (R * q))

noncomputable def quadraticDensitySum {q : ℕ} [NeZero q] (g : ZMod q → ℂ)
    (W : Finset ℕ) (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ)) (R v : ℝ) (s : ℕ) : ℂ :=
  ((Real.sqrt (R * q / ((s : ℝ) * v)) : ℝ) : ℂ)⁻¹ *
    ∑ w ∈ W, quadraticDensityTerm g a θ Φ R v s w

noncomputable def unitQuadraticSupport {q : ℕ} (W : Finset ℕ) (a : ZMod q) : Finset ℕ :=
  by
    classical
    exact W.filter (fun w => IsUnit (a * (w : ZMod q) ^ 2))

noncomputable def quadraticUnitScalar {q : ℕ} (a : ZMod q) (w : ℕ) : (ZMod q)ˣ :=
  by
    classical
    exact if h : IsUnit (a * (w : ZMod q) ^ 2) then h.unit else 1

@[simp] theorem mem_unitQuadraticSupport {q : ℕ} (W : Finset ℕ) (a : ZMod q) (w : ℕ) :
    w ∈ unitQuadraticSupport W a ↔ w ∈ W ∧ IsUnit (a * (w : ZMod q) ^ 2) := by
  classical
  exact Finset.mem_filter

theorem unitQuadraticSupport_subset {q : ℕ} (W : Finset ℕ) (a : ZMod q) :
    unitQuadraticSupport W a ⊆ W := by
  intro w hw
  exact (mem_unitQuadraticSupport W a w).mp hw |>.1

theorem quadraticDensityTerm_nonunit {q : ℕ} [NeZero q] (g : ZMod q → ℂ)
    (hg : ∀ x, ¬IsUnit x → g x = 0) (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (R v : ℝ) (s w : ℕ) (hw : ¬IsUnit (a * (w : ZMod q) ^ 2)) :
    quadraticDensityTerm g a θ Φ R v s w = 0 := by
  have hn : ¬IsUnit (a * (w : ZMod q) ^ 2 * (s : ZMod q)) :=
    fun h => hw (isUnit_of_mul_isUnit_left h)
  simp only [quadraticDensityTerm, hg _ hn, zero_mul]

theorem quadraticDensityTerm_eq_wave {q : ℕ} [NeZero q] (g : ZMod q → ℂ)
    (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ)) (R v : ℝ) (s w : ℕ)
    (hw : IsUnit (a * (w : ZMod q) ^ 2)) (hw0 : 0 < w) (hR : 0 < R) (hv : 0 < v) :
    quadraticDensityTerm g a θ Φ R v s w =
      densityWave g (quadraticUnitScalar a w) Φ
        (θ * v * (w : ℝ) ^ 2 / q) (R * q / (v * (w : ℝ) ^ 2)) s := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw0
  have hy : (s : ℝ) / (R * q / (v * (w : ℝ) ^ 2)) =
      (s : ℝ) * v * (w : ℝ) ^ 2 / (R * q) := by field_simp
  simp only [quadraticDensityTerm, densityWave, quadraticUnitScalar, dite_eq_left hw,
    IsUnit.unit_spec, hy]
  ring


theorem quadraticDensitySum_eq_unit_waves {q : ℕ} [NeZero q] (g : ZMod q → ℂ)
    (hg : ∀ x, ¬IsUnit x → g x = 0) (W : Finset ℕ)
    (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ)) (R v : ℝ) (s : ℕ)
    (hW : ∀ w ∈ W, 0 < w) (hR : 0 < R) (hv : 0 < v) :
    quadraticDensitySum g W a θ Φ R v s =
      normalizedDensityWaveSum g (unitQuadraticSupport W a) (quadraticUnitScalar a) Φ
        (fun w => θ * v * (w : ℝ) ^ 2 / q) (fun w => R * q / (v * (w : ℝ) ^ 2)) R v s := by
  classical
  unfold quadraticDensitySum normalizedDensityWaveSum
  congr 1
  calc
    _ = ∑ w ∈ unitQuadraticSupport W a, quadraticDensityTerm g a θ Φ R v s w := by
      symm
      apply Finset.sum_subset (unitQuadraticSupport_subset W a)
      intro w hw hn
      have hnu : ¬IsUnit (a * (w : ZMod q) ^ 2) := by
        intro hu
        exact hn ((mem_unitQuadraticSupport W a w).mpr ⟨hw, hu⟩)
      exact quadraticDensityTerm_nonunit g hg a θ Φ R v s w hnu
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w hw
      obtain ⟨hw, hu⟩ := (mem_unitQuadraticSupport W a w).mp hw
      exact quadraticDensityTerm_eq_wave g a θ Φ R v s w hu (hW w hw) hR hv

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticDensityCorrelation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate SchwartzMap


theorem quadratic_density_correlation_bound (ps qs rs : List ℕ)
    (hp : ∀ p ∈ ps, p.Prime) (hq : ∀ p ∈ qs, p.Prime) (hr : ∀ p ∈ rs, p.Prime)
    (hcp : ps.Pairwise Nat.Coprime) (hcq : qs.Pairwise Nat.Coprime) (hcr : rs.Pairwise Nat.Coprime)
    (hrs : rs.toFinset = ps.toFinset ∪ qs.toFinset)
    (S : ∀ p : ℕ, Finset (ZMod p)) (W V : Finset ℕ)
    (a : ZMod ps.prod) (b : ZMod qs.prod) (Φ Ψ : 𝓢(ℝ, ℂ))
    (θ η R v C : ℝ) (M N : ℕ) (hR : 0 < R) (hv : 0 < v) (hC : 0 ≤ C)
    (hM : 0 < M) (hN : 0 < N) (hperiod : rs.prod ^ 2 ≤ N)
    (hW : ∀ w ∈ W, 0 < w ∧ (w : ℝ) ^ 2 ≤ C * R * ps.prod / ((N : ℝ) * v))
    (hV : ∀ w ∈ V, 0 < w ∧ (w : ℝ) ^ 2 ≤ C * R * qs.prod / ((N : ℝ) * v)) :
    let : NeZero ps.prod := ⟨(prime_list_prod_pos ps hp).ne'⟩
    let : NeZero qs.prod := ⟨(prime_list_prod_pos qs hq).ne'⟩
    ‖∑ n ∈ Finset.range N,
      quadraticDensitySum (densityFourier (densityCRTList ps hp hcp S).value) W a θ Φ R v (n + M) *
      conj (quadraticDensitySum (densityFourier (densityCRTList qs hq hcq S).value) V b η Ψ R v (n + M)) /
        ((n + M : ℕ) : ℂ)‖ ≤
      C * (4 * correlationWeightBudget Φ Ψ C C) *
        (rs.map (correlationPrimeBound (supportCorrelationSide ps.toFinset qs.toFinset))).prod := by
  intro _ _
  let : NeZero ps.prod := ⟨(prime_list_prod_pos ps hp).ne'⟩
  let : NeZero qs.prod := ⟨(prime_list_prod_pos qs hq).ne'⟩
  let f : ∀ p : ℕ, ZMod p → ℂ := fun p x => (centeredDensity (S p) x : ℂ)
  have hfnorm (p : ℕ) (hp' : p ∈ rs) (x : ZMod p) : ‖f p x‖ ≤ 1 := by
    let : NeZero p := ⟨(hr p hp').ne_zero⟩
    simpa only [f, Complex.norm_real, Real.norm_eq_abs] using centeredDensity_abs_le (S p) x
  have hep := densityCRTList_value_eq_primeCRTFunction ps hp hcp S
  have heq := densityCRTList_value_eq_primeCRTFunction qs hq hcq S
  have hgp : ∀ x, ¬IsUnit x → densityFourier (primeCRTFunction ps hp hcp f) x = 0 := by
    rw [← hep]
    exact (densityCRTList ps hp hcp S).fourier_nonunit
  have hgq : ∀ x, ¬IsUnit x → densityFourier (primeCRTFunction qs hq hcq f) x = 0 := by
    rw [← heq]
    exact (densityCRTList qs hq hcq S).fourier_nonunit
  have hpR : (0 : ℝ) < ps.prod := by exact_mod_cast prime_list_prod_pos ps hp
  have hqR : (0 : ℝ) < qs.prod := by exact_mod_cast prime_list_prod_pos qs hq
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  let W' := unitQuadraticSupport W a
  let V' := unitQuadraticSupport V b
  have hW' (w : ℕ) (hw : w ∈ W') :
      0 < w ∧ (w : ℝ) ^ 2 ≤ C * R * ps.prod / ((N : ℝ) * v) :=
    hW w (((mem_unitQuadraticSupport W a w).mp hw).1)
  have hV' (w : ℕ) (hw : w ∈ V') :
      0 < w ∧ (w : ℝ) ^ 2 ≤ C * R * qs.prod / ((N : ℝ) * v) :=
    hV w (((mem_unitQuadraticSupport V b w).mp hw).1)
  have hwp (s : ℕ) := quadraticDensitySum_eq_unit_waves
    (densityFourier (primeCRTFunction ps hp hcp f)) hgp W a θ Φ R v s
      (fun w hw => (hW w hw).1) hR hv
  have hwq (s : ℕ) := quadraticDensitySum_eq_unit_waves
    (densityFourier (primeCRTFunction qs hq hcq f)) hgq V b η Ψ R v s
      (fun w hw => (hV w hw).1) hR hv
  rw [hep, heq]
  change ‖∑ n ∈ Finset.range N,
    quadraticDensitySum (densityFourier (primeCRTFunction ps hp hcp f)) W a θ Φ R v (n + M) *
    conj (quadraticDensitySum (densityFourier (primeCRTFunction qs hq hcq f)) V b η Ψ R v (n + M)) /
      ((n + M : ℕ) : ℂ)‖ ≤ _
  simp_rw [hwp, hwq]
  apply truncated_quadratic_correlation_bound ps qs rs hp hq hr hcp hcq hcr hrs f hfnorm
    W' V' (quadraticUnitScalar a) (quadraticUnitScalar b) Φ Ψ
    (fun w => θ * v * (w : ℝ) ^ 2 / ps.prod) (fun w => R * ps.prod / (v * (w : ℝ) ^ 2))
    (fun w => η * v * (w : ℝ) ^ 2 / qs.prod) (fun w => R * qs.prod / (v * (w : ℝ) ^ 2))
    R v C C C M N hR hv hC hC hM hN hperiod
  · intro w hw
    exact (quadratic_support_scale R ps.prod v N C w hR hpR hv hNR (hW' w hw).1 (hW' w hw).2).1
  · intro w hw
    exact (quadratic_support_scale R qs.prod v N C w hR hqR hv hNR (hV' w hw).1 (hV' w hw).2).1
  · intro w hw
    exact (quadratic_support_scale R ps.prod v N C w hR hpR hv hNR (hW' w hw).1 (hW' w hw).2).2
  · intro w hw
    exact (quadratic_support_scale R qs.prod v N C w hR hqR hv hNR (hV' w hw).1 (hV' w hw).2).2
  · exact quadratic_support_pair_count W' V' R ps.prod qs.prod v N C hR hpR hv hNR hC hW' hV'

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticCompactCutoff.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap

noncomputable def quadraticCompactCutoff (q : ℕ) (R v C : ℝ) (N : ℕ) : Finset ℕ :=
  Finset.Ioc 0 ⌊Real.sqrt (C * R * q / ((N : ℝ) * v))⌋₊

theorem quadraticCompactCutoff_spec (q : ℕ) (R v C : ℝ) (N : ℕ)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (hC : 0 ≤ C) :
    ∀ w ∈ quadraticCompactCutoff q R v C N,
      0 < w ∧ (w : ℝ) ^ 2 ≤ C * R * q / ((N : ℝ) * v) := by
  intro w hw
  obtain ⟨hw0, hw⟩ := Finset.mem_Ioc.mp hw
  refine ⟨hw0, ?_⟩
  have hQ : 0 ≤ C * R * q / ((N : ℝ) * v) := by positivity
  have hle : (w : ℝ) ≤ Real.sqrt (C * R * q / ((N : ℝ) * v)) :=
    (Nat.cast_le.mpr hw).trans (Nat.floor_le (Real.sqrt_nonneg _))
  nlinarith [Real.sq_sqrt hQ, Real.sqrt_nonneg (C * R * q / ((N : ℝ) * v)), (Nat.cast_nonneg w : (0 : ℝ) ≤ w)]

theorem quadraticDensityTerm_mem_cutoff {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (R v C : ℝ) (N s w : ℕ) (hR : 0 < R) (hv : 0 < v) (hN : 0 < N)
    (hs : N ≤ s) (hw : 0 < w) (hΦ : ∀ x : ℝ, C < x → Φ x = 0)
    (hne : quadraticDensityTerm g a θ Φ R v s w ≠ 0) :
    w ∈ quadraticCompactCutoff q R v C N := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hsR : (N : ℝ) ≤ s := Nat.cast_le.mpr hs
  have hsupport : (s : ℝ) * v * (w : ℝ) ^ 2 / (R * q) ≤ C := by
    by_contra hh
    have hz := hΦ _ (lt_of_not_ge hh)
    exact hne (by simp only [quadraticDensityTerm, hz, mul_zero])
  have hb : (w : ℝ) ^ 2 ≤ C * R * q / ((N : ℝ) * v) := by
    apply (le_div_iff₀ (mul_pos hNR hv)).mpr
    have hh := (div_le_iff₀ (mul_pos hR hq)).mp hsupport
    have hm := mul_le_mul_of_nonneg_right hsR (show 0 ≤ v * (w : ℝ) ^ 2 by positivity)
    nlinarith only [hh, hm]
  exact Finset.mem_Ioc.mpr ⟨hw, Nat.le_floor (Real.le_sqrt_of_sq_le hb)⟩

noncomputable def positiveQuadraticSum {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ)) (R v : ℝ) (s : ℕ) : ℂ :=
  ((Real.sqrt (R * q / ((s : ℝ) * v)) : ℝ) : ℂ)⁻¹ *
    ∑' w : ℕ, if 0 < w then quadraticDensityTerm g a θ Φ R v s w else 0


theorem positiveQuadraticSum_eq_cutoff {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (R v C : ℝ) (N s : ℕ) (hR : 0 < R) (hv : 0 < v) (hN : 0 < N)
    (hs : N ≤ s) (hΦ : ∀ x : ℝ, C < x → Φ x = 0) :
    positiveQuadraticSum g a θ Φ R v s =
      quadraticDensitySum g (quadraticCompactCutoff q R v C N) a θ Φ R v s := by
  classical
  unfold positiveQuadraticSum quadraticDensitySum
  congr 1
  calc
    _ = ∑ w ∈ quadraticCompactCutoff q R v C N,
        if 0 < w then quadraticDensityTerm g a θ Φ R v s w else 0 := by
      apply tsum_eq_sum
      intro w hw
      by_cases hw0 : 0 < w
      · simp only [ite_eq_left hw0]
        by_contra hn
        exact hw (quadraticDensityTerm_mem_cutoff g a θ Φ R v C N s w hR hv hN hs hw0 hΦ hn)
      · simp only [ite_eq_right hw0]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w hw
      exact ite_eq_left (Finset.mem_Ioc.mp hw).1

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticCommonCutoff.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap

theorem quadraticCompactCutoff_mono (q N : ℕ) (R Rmax v H : ℝ)
    (hR : R ≤ Rmax) (hv : 0 ≤ v) (hH : 0 ≤ H) :
    quadraticCompactCutoff q R v H N ⊆ quadraticCompactCutoff q Rmax v H N := by
  unfold quadraticCompactCutoff
  apply Finset.Ioc_subset_Ioc le_rfl
  apply Nat.floor_mono
  apply Real.sqrt_le_sqrt
  gcongr

theorem positiveQuadraticSum_eq_upper_cutoff {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (R Rmax v H : ℝ) (s : ℕ) (hR : 0 < R) (hRmax : R ≤ Rmax)
    (hv : 0 < v) (hH : 0 ≤ H) (hs : 0 < s)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    positiveQuadraticSum g a θ Φ R v s =
      quadraticDensitySum g (quadraticCompactCutoff q Rmax v H s) a θ Φ R v s := by
  classical
  unfold positiveQuadraticSum quadraticDensitySum
  congr 1
  calc
    _ = ∑ w ∈ quadraticCompactCutoff q Rmax v H s,
        if 0 < w then quadraticDensityTerm g a θ Φ R v s w else 0 := by
      apply tsum_eq_sum
      intro w hw
      by_cases hw0 : 0 < w
      · simp only [ite_eq_left hw0]
        by_contra hn
        exact hw (quadraticCompactCutoff_mono q s R Rmax v H hRmax hv.le hH
          (quadraticDensityTerm_mem_cutoff g a θ Φ R v H s s w hR hv hs le_rfl hw0 hΦ hn))
      · simp only [ite_eq_right hw0]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w hw
      exact ite_eq_left (Finset.mem_Ioc.mp hw).1

end Ostmann

end OAI

end

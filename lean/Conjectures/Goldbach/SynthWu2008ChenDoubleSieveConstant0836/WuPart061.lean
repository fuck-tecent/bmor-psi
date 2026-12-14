import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart058
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart059

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingBlockSum

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

noncomputable def reboxingGeometricRaw {i : ℕ} (N : ℕ) (δ Δ : ℝ)
    (V : Fin i → ℝ) (t : ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ range r, ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
    (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
    ∑ p ∈ primeWindow N
      (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t j)
      (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t (j + 1)),
      (sourceSieveCount N (d * p) ((d * p) * N) (p : ℝ) : ℝ)

noncomputable def reboxingGeometricCutoff {i : ℕ} (N : ℕ) (δ Δ : ℝ)
    (V : Fin i → ℝ) (t : ℝ) (r : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range r, ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
    (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
    ∑ p ∈ primeWindow N
      (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t j)
      (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t (j + 1)),
      (sourceSieveCount N (d * p) ((d * p) * N) (wuLocalCutoff N δ (d * p) (u j)) : ℝ)

noncomputable def reboxingGeometricMain {i : ℕ} (upper : Bool) (k N0 N : ℕ)
    (δ Δ : ℝ) (V : Fin i → ℝ) (t : ℝ) (r : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range r, wuEffectiveCoefficient upper (k + 1) δ N0 (u j) *
    boxTheta N ((N : ℝ) ^ (1 / 2 - δ))
      (Fin.cons
        (primeWindow N
          (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t j)
          (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t (j + 1)))
        (convolutionWuWindows N Δ V))

theorem reboxingGeometricRaw_eq_s1_add_R2 {i : ℕ} (N : ℕ) (δ Δ : ℝ)
    (V : Fin i → ℝ) (t : ℝ) (r : ℕ) :
    reboxingGeometricRaw N δ Δ V t r =
      reboxingGeometricCutoff N δ Δ V t r
        (fun j => reboxingS1 ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t (j + 1)) +
      reboxingR2 N δ Δ V t r := by
  unfold reboxingGeometricRaw reboxingGeometricCutoff reboxingR2
  simp only [Finset.sum_sub_distrib, mul_sub]
  ring

theorem reboxingGeometricRaw_upper_s1 (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      let q := (N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)
      ∃ r : ℕ, reboxingAlpha q Δ t r ≤ q ^ (1 / s) ∧
        q ^ (1 / s) < reboxingAlpha q Δ t (r + 1) ∧
        reboxingGeometricRaw N δ Δ V t r ≤
          reboxingGeometricMain true k N0 N δ Δ V t r
            (fun j => reboxingS1 q Δ t (j + 1)) +
          ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T1, hT14, hblocks⟩ := wu_reboxed_block_upper_lower k hδ hδhi
  obtain ⟨T2, _, hparameters⟩ := reboxing_source_parameters k hδ hδhi
  obtain ⟨T3, hR2⟩ := reboxingR2_relative k hδ hδhi hε
  refine ⟨max T1 (max T2 T3), hT14.trans (le_max_left _ _), ?_⟩
  intro N0 hN0 N hN he i Δ V hb s t hs hst ht
  have h1 : T1 ≤ N0 := (le_max_left _ _).trans hN0
  have h2 : T2 ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (hN0.trans hN))
  have h3 : T3 ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (hN0.trans hN))
  let q := (N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)
  obtain ⟨r, hrlo, hrhi, hp⟩ := hparameters N h2 i Δ V hb s t hs hst ht
  refine ⟨r, hrlo, hrhi, ?_⟩
  have hcut :
      reboxingGeometricCutoff N δ Δ V t r (fun j => reboxingS1 q Δ t (j + 1)) ≤
        reboxingGeometricMain true k N0 N δ Δ V t r
          (fun j => reboxingS1 q Δ t (j + 1)) := by
    unfold reboxingGeometricCutoff reboxingGeometricMain
    apply Finset.sum_le_sum
    intro j hj
    have hpj := hp (j + 1) (by omega) (by have := mem_range.mp hj; omega)
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hpj
    have hcmp := hblocks N0 h1 N hN he i Δ V hb s t
      (reboxingAlpha q Δ t (j + 1)) hs (by linarith) ht hpj.1 hpj.2.1
      (reboxingS1 q Δ t (j + 1)) hpj.2.2.2.1 hpj.2.2.2.2.1
    have hprev := hpj.2.2.1
    simpa only [q, hprev, wuEffectiveCoefficient, ite_true,
      Nat.cast_add, Nat.cast_one] using hcmp.2
  have herror := (hR2 N h3 he i Δ V hb s t hs hst ht r hrlo).2
  rw [reboxingGeometricRaw_eq_s1_add_R2]
  exact add_le_add hcut herror

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingBoundaryR2ReverseBlock

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

theorem reboxingGeometricRaw_eq_s2_sub_R2Reverse {i : ℕ} (N : ℕ) (δ Δ : ℝ)
    (V : Fin i → ℝ) (t : ℝ) (r : ℕ) :
    reboxingGeometricRaw N δ Δ V t r =
      reboxingGeometricCutoff N δ Δ V t r
        (fun j => reboxingS2 ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t i (j + 1)) -
      reboxingR2Reverse N δ Δ V t r := by
  unfold reboxingGeometricRaw reboxingGeometricCutoff reboxingR2Reverse
  simp only [Finset.sum_sub_distrib, mul_sub]
  ring

theorem reboxingGeometricRaw_lower_s2 (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      let q := (N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)
      ∃ r : ℕ, reboxingAlpha q Δ t r ≤ q ^ (1 / s) ∧
        q ^ (1 / s) < reboxingAlpha q Δ t (r + 1) ∧
        reboxingGeometricMain false k N0 N δ Δ V t r
            (fun j => reboxingS2 q Δ t i (j + 1)) -
          ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) ≤
        reboxingGeometricRaw N δ Δ V t r := by
  obtain ⟨T1, hT14, hblocks⟩ := wu_reboxed_block_upper_lower k hδ hδhi
  obtain ⟨T2, _, hparameters⟩ := reboxing_source_parameters k hδ hδhi
  obtain ⟨T3, hR2⟩ := reboxingR2Reverse_relative k hδ hδhi hε
  refine ⟨max T1 (max T2 T3), hT14.trans (le_max_left _ _), ?_⟩
  intro N0 hN0 N hN he i Δ V hb s t hs hst ht
  have h1 : T1 ≤ N0 := (le_max_left _ _).trans hN0
  have h2 : T2 ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (hN0.trans hN))
  have h3 : T3 ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (hN0.trans hN))
  let q := (N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)
  obtain ⟨r, hrlo, hrhi, hp⟩ := hparameters N h2 i Δ V hb s t hs hst ht
  refine ⟨r, hrlo, hrhi, ?_⟩
  have hcut :
      reboxingGeometricMain false k N0 N δ Δ V t r
          (fun j => reboxingS2 q Δ t i (j + 1)) ≤
        reboxingGeometricCutoff N δ Δ V t r
          (fun j => reboxingS2 q Δ t i (j + 1)) := by
    unfold reboxingGeometricCutoff reboxingGeometricMain
    apply Finset.sum_le_sum
    intro j hj
    have hpj := hp (j + 1) (by omega) (by have := mem_range.mp hj; omega)
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hpj
    have hcmp := hblocks N0 h1 N hN he i Δ V hb s t
      (reboxingAlpha q Δ t (j + 1)) hs (by linarith) ht hpj.1 hpj.2.1
      (reboxingS2 q Δ t i (j + 1)) hpj.2.2.2.2.2.1 hpj.2.2.2.2.2.2.1
    have hprev := hpj.2.2.1
    simpa only [q, hprev, wuEffectiveCoefficient, Bool.false_eq_true, ↓reduceIte,
      Nat.cast_add, Nat.cast_one] using hcmp.1
  have herror := (hR2 N h3 he i Δ V hb s t hs hst ht r hrlo).2
  rw [reboxingGeometricRaw_eq_s2_sub_R2Reverse]
  exact sub_le_sub hcut herror

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3XGeometry

namespace Wu2008DoubleSieve

open Real

theorem omega3X_log_gap {N d p1 p2 p3 δ : ℝ}
    (hN : 1 < N) (hd : 1 ≤ d) (h1 : 0 < p1) (h2 : 1 < p2)
    (h12 : p1 < p2) (h23 : p2 < p3)
    (h3 : p3 ≤ (N ^ (1 / 2 - δ) / d) ^ (1 / 2 : ℝ))
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) :
    1 + 4 * δ / (1 / 2 - δ) <
      log (N / (d * p1 * p2 * p3)) / log p2 := by
  have hN0 : 0 < N := by linarith
  have hd0 : 0 < d := by linarith
  have h20 : 0 < p2 := by linarith
  have h30 : 0 < p3 := h20.trans h23
  have hc : 0 < 1 / 2 - δ := by linarith
  have hq : 0 < N ^ (1 / 2 - δ) / d := by positivity
  have hlogd : 0 ≤ log d := log_nonneg hd
  have hlog2 : 0 < log p2 := log_pos h2
  have hlog12 : log p1 < log p2 := log_lt_log h1 h12
  have hlog23 : log p2 < log p3 := log_lt_log h20 h23
  have hlog3 := log_le_log h30 h3
  rw [log_rpow hq, log_div (rpow_pos_of_pos hN0 _).ne' hd0.ne',
    log_rpow hN0] at hlog3
  have hlogx : log (N / (d * p1 * p2 * p3)) =
      log N - (log d + log p1 + log p2 + log p3) := by
    rw [log_div hN0.ne' (by positivity), log_mul (by positivity) h30.ne',
      log_mul (by positivity) h20.ne', log_mul hd0.ne' h1.ne']
  have hgap : 2 * δ * log N <
      log (N / (d * p1 * p2 * p3)) - log p2 := by
    rw [hlogx]
    nlinarith
  have hy : 2 * log p2 ≤ (1 / 2 - δ) * log N := by
    nlinarith
  have hratio : (4 * δ / (1 / 2 - δ)) * log p2 ≤ 2 * δ * log N := by
    have hmul :
        (4 * δ / (1 / 2 - δ) * log p2) * (1 / 2 - δ) ≤
          (2 * δ * log N) * (1 / 2 - δ) := by
      calc
        _ = (4 * δ / (1 / 2 - δ) * (1 / 2 - δ)) * log p2 := by ring
        _ = 2 * δ * (2 * log p2) := by rw [div_mul_cancel₀ _ hc.ne']; ring
        _ ≤ 2 * δ * ((1 / 2 - δ) * log N) :=
          mul_le_mul_of_nonneg_left hy (by positivity)
        _ = _ := by ring
    nlinarith
  apply (lt_div_iff₀ hlog2).mpr
  nlinarith

theorem omega3X_prime_triple_geometry {i k N d p1 p2 p3 : ℕ} {δ Δ s t : ℝ}
    {V : Fin i → ℝ} (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V) (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V))
    (hp : (p1, p2, p3) ∈ omega3XPrimes N δ s t d) :
    0 < omega3XScale N d p1 p2 p3 ∧
    (2 : ℝ) ≤ p2 ∧
    (p2 : ℝ) < omega3XScale N d p1 p2 p3 ∧
    (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ p2 ∧
    (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ omega3XScale N d p1 p2 p3 ∧
    omega3XScale N d p1 p2 p3 ≤ N ∧
    1 + 4 * δ / (1 / 2 - δ) <
      log (omega3XScale N d p1 p2 p3) / log p2 ∧
    log (omega3XScale N d p1 p2 p3) / log p2 ≤
      1 / (wuLocalExponent k δ / 10) := by
  obtain ⟨hp2, hp1, _, hp3, h23, h3s⟩ := mem_omega3XPrimes.mp hp
  have h1 := mem_primeWindow.mp hp1
  have h2 := mem_primeWindow.mp hp2
  have hsp := wu_buchstab_prime_window_bounds hN hδ hδhi hb hs hst ht hd
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hsp.1
  have hd0 : (0 : ℝ) < d := by linarith
  have h10 : (0 : ℝ) < p1 := by exact_mod_cast h1.1.pos
  have h21 : (1 : ℝ) < p2 := by exact_mod_cast h2.1.one_lt
  have h20 : (0 : ℝ) < p2 := by linarith
  have h30 : (0 : ℝ) < p3 := by exact_mod_cast hp3.pos
  have hx : 0 < omega3XScale N d p1 p2 p3 := by unfold omega3XScale; positivity
  have hgap := omega3X_log_gap hN1 hd1 h10 h21 h1.2.2.2
    (by exact_mod_cast h23) (h3s.trans hsp.2.2.2.2) hδ hδhi
  change 1 + 4 * δ / (1 / 2 - δ) <
    log (omega3XScale N d p1 p2 p3) / log p2 at hgap
  have hlog2 : 0 < log (p2 : ℝ) := log_pos h21
  have hc : 0 < 1 / 2 - δ := by linarith
  have hg0 : 0 < 4 * δ / (1 / 2 - δ) := by positivity
  have hxy : (p2 : ℝ) < omega3XScale N d p1 p2 p3 := by
    have hu : 1 < log (omega3XScale N d p1 p2 p3) / log p2 := by linarith
    have hl : log (p2 : ℝ) < log (omega3XScale N d p1 p2 p3) := by
      simpa only [one_mul] using (lt_div_iff₀ hlog2).mp hu
    exact (log_lt_log_iff h20 hx).mp hl
  have hyg : (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ p2 :=
    hsp.2.2.2.1.trans h2.2.2.1
  have hden : 1 ≤ (d : ℝ) * p1 * p2 * p3 := by
    have hn : 1 ≤ d * p1 * p2 * p3 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hsp.1 h1.1.pos) h2.1.pos) hp3.pos
    exact_mod_cast hn
  have hxN : omega3XScale N d p1 p2 p3 ≤ N := by
    exact div_le_self hN0.le hden
  have hη : 0 < wuLocalExponent k δ / 10 :=
    div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  have hlowlog := log_le_log (rpow_pos_of_pos hN0 _) hyg
  rw [log_rpow hN0] at hlowlog
  have hhighlog := log_le_log hx hxN
  have hu : log (omega3XScale N d p1 p2 p3) / log p2 ≤
      1 / (wuLocalExponent k δ / 10) := by
    apply (div_le_iff₀ hlog2).mpr
    calc
      _ ≤ log (N : ℝ) := hhighlog
      _ ≤ log (p2 : ℝ) / (wuLocalExponent k δ / 10) :=
        (le_div_iff₀ hη).mpr (by nlinarith)
      _ = _ := by ring
  exact ⟨hx, by exact_mod_cast h2.1.two_le, hxy, hyg, hyg.trans hxy.le,
    hxN, hgap, hu⟩

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3XPrimeMass

namespace Wu2008DoubleSieve

open Finset Real Filter LiLiuPrereqBuchstab

open scoped Classical Topology

theorem omega3X_prime_interval_reciprocal_le {N : ℕ} {η : ℝ}
    (hN : 2 ≤ N) (hη : 0 < η) (hstart : primeErrorStart ≤ (N : ℝ) ^ η) :
    (∑ p ∈ primesIcc ((N : ℝ) ^ η) N, 1 / (p : ℝ)) ≤ 5 / η := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogN : 0 < log (N : ℝ) :=
    log_pos (by exact_mod_cast (show 1 < N by omega))
  by_cases hbound : (N : ℝ) ^ η ≤ N
  · calc
      _ ≤ ∑ p ∈ primesIcc ((N : ℝ) ^ η) N,
          log (N : ℝ) * (1 / ((p : ℝ) * log p)) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpp, _, hpN⟩ := mem_primesIcc hN0.le |>.mp hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
        have hlogp : 0 < log (p : ℝ) :=
          log_pos (by exact_mod_cast hpp.one_lt)
        calc
          _ = log (p : ℝ) * (1 / ((p : ℝ) * log p)) := by
            field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (log_le_log hp0 hpN) (by positivity)
      _ = log (N : ℝ) *
          ∑ p ∈ primesIcc ((N : ℝ) ^ η) N, 1 / ((p : ℝ) * log p) :=
        (mul_sum ..).symm
      _ ≤ log (N : ℝ) * (5 / log ((N : ℝ) ^ η)) :=
        mul_le_mul_of_nonneg_left (sum_primesIcc_inv_mul_log_le hstart hbound) hlogN.le
      _ = 5 / η := by rw [log_rpow hN0]; field_simp
  · have hempty : primesIcc ((N : ℝ) ^ η) N = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨_, hpL, hpN⟩ := mem_primesIcc hN0.le |>.mp hp
      exact hbound (hpL.trans hpN)
    rw [hempty, sum_empty]
    positivity

theorem omega3X_prime_triple_reciprocal_le {N : ℕ} {η : ℝ}
    (hN : 2 ≤ N) (hη : 0 < η) (hstart : primeErrorStart ≤ (N : ℝ) ^ η)
    (S : Finset (ℕ × ℕ × ℕ))
    (hS : ∀ p ∈ S,
      p.1 ∈ primesIcc ((N : ℝ) ^ η) N ∧
      p.2.1 ∈ primesIcc ((N : ℝ) ^ η) N ∧
      p.2.2 ∈ primesIcc ((N : ℝ) ^ η) N) :
    (∑ p ∈ S, 1 / ((p.1 : ℝ) * p.2.1 * p.2.2)) ≤ (5 / η) ^ 3 := by
  let P := primesIcc ((N : ℝ) ^ η) N
  let H : ℝ := ∑ p ∈ P, 1 / (p : ℝ)
  have hH0 : 0 ≤ H := sum_nonneg fun p _ => by positivity
  have hH : H ≤ 5 / η := omega3X_prime_interval_reciprocal_le hN hη hstart
  have hsub : S ⊆ P.product (P.product P) := by
    intro p hp
    exact mem_product.mpr ⟨(hS p hp).1, mem_product.mpr (hS p hp).2⟩
  calc
    _ ≤ ∑ p ∈ P.product (P.product P),
        1 / ((p.1 : ℝ) * p.2.1 * p.2.2) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
    _ = H ^ 3 := by
      simp only [product_eq_sprod, sum_product]
      dsimp [H]
      rw [pow_succ, pow_two]
      simp only [sum_mul, mul_sum]
      apply sum_congr rfl
      intro p1 _
      apply sum_congr rfl
      intro p2 _
      apply sum_congr rfl
      intro p3 _
      ring
    _ ≤ _ := pow_le_pow_left₀ hH0 hH 3

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3XPrimeMassSource

namespace Wu2008DoubleSieve

open Finset Real Filter LiLiuPrereqBuchstab

open scoped Classical Topology

theorem omega3XPrimes_mem_prime_interval {i k N d : ℕ} {δ Δ s t : ℝ}
    {V : Fin i → ℝ} (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V) (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V))
    {p : ℕ × ℕ × ℕ} (hp : p ∈ omega3XPrimes N δ s t d) :
    p.1 ∈ primesIcc ((N : ℝ) ^ (wuLocalExponent k δ / 10)) N ∧
    p.2.1 ∈ primesIcc ((N : ℝ) ^ (wuLocalExponent k δ / 10)) N ∧
    p.2.2 ∈ primesIcc ((N : ℝ) ^ (wuLocalExponent k δ / 10)) N := by
  rcases p with ⟨p1, p2, p3⟩
  obtain ⟨hp2, hp1, hp3N, hp3, h23, _⟩ := mem_omega3XPrimes.mp hp
  have h1 := mem_primeWindow.mp hp1
  have h2 := mem_primeWindow.mp hp2
  have hsp := wu_buchstab_prime_window_bounds hN hδ hδhi hb hs hst ht hd
  have h12 : p1 < p2 := by exact_mod_cast h1.2.2.2
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlow1 := hsp.2.2.2.1.trans h1.2.2.1
  have hlow2 := hsp.2.2.2.1.trans h2.2.2.1
  refine ⟨(mem_primesIcc hN0).mpr ⟨h1.1, hlow1, ?_⟩,
    (mem_primesIcc hN0).mpr ⟨h2.1, hlow2, ?_⟩,
    (mem_primesIcc hN0).mpr ⟨hp3, ?_, ?_⟩⟩
  · exact_mod_cast (h12.le.trans h23.le).trans hp3N
  · exact_mod_cast h23.le.trans hp3N
  · exact hlow2.trans (by exact_mod_cast h23.le)
  · exact_mod_cast hp3N

theorem omega3XPrimes_reciprocal_source_le {i k N d : ℕ} {δ Δ s t : ℝ}
    {V : Fin i → ℝ} (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V) (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V))
    (hstart : primeErrorStart ≤ (N : ℝ) ^ (wuLocalExponent k δ / 10)) :
    (∑ p ∈ omega3XPrimes N δ s t d, 1 / ((p.1 : ℝ) * p.2.1 * p.2.2)) ≤
      (5 / (wuLocalExponent k δ / 10)) ^ 3 := by
  apply omega3X_prime_triple_reciprocal_le hN
    (div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)) hstart
  intro p hp
  exact omega3XPrimes_mem_prime_interval hN hδ hδhi hb hs hst ht hd hp

theorem omega3X_scale_mass_source_le {i k N d : ℕ} {δ Δ s t : ℝ}
    {V : Fin i → ℝ} (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V) (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V))
    (hstart : primeErrorStart ≤ (N : ℝ) ^ (wuLocalExponent k δ / 10)) :
    (∑ p ∈ omega3XPrimes N δ s t d,
      omega3XScale N d p.1 p.2.1 p.2.2 / log p.2.1) ≤
      ((5 / (wuLocalExponent k δ / 10)) ^ 3 / (wuLocalExponent k δ / 10)) *
        ((N : ℝ) / d / log N) := by
  let η := wuLocalExponent k δ / 10
  have hη : 0 < η := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogN : 0 < log (N : ℝ) :=
    log_pos (by exact_mod_cast (show 1 < N by omega))
  have hsum := omega3XPrimes_reciprocal_source_le hN hδ hδhi hb hs hst ht hd hstart
  calc
    _ ≤ ∑ p ∈ omega3XPrimes N δ s t d,
        ((N : ℝ) / d / (η * log N)) * (1 / ((p.1 : ℝ) * p.2.1 * p.2.2)) := by
      apply sum_le_sum
      intro p hp
      have hP := omega3XPrimes_mem_prime_interval hN hδ hδhi hb hs hst ht hd hp
      have hlow := ((mem_primesIcc hN0.le).mp hP.2.1).2.1
      have hlog := log_le_log (rpow_pos_of_pos hN0 _) hlow
      rw [log_rpow hN0] at hlog
      calc
        _ ≤ omega3XScale N d p.1 p.2.1 p.2.2 / (η * log N) :=
          div_le_div_of_nonneg_left (by unfold omega3XScale; positivity)
            (mul_pos hη hlogN) hlog
        _ = _ := by unfold omega3XScale; ring
    _ = ((N : ℝ) / d / (η * log N)) *
        ∑ p ∈ omega3XPrimes N δ s t d, 1 / ((p.1 : ℝ) * p.2.1 * p.2.2) :=
      (mul_sum ..).symm
    _ ≤ ((N : ℝ) / d / (η * log N)) * (5 / η) ^ 3 :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by dsimp [η]; ring

theorem omega3X_weighted_scale_mass_source_le {i k N : ℕ} {δ Δ s t : ℝ}
    {V : Fin i → ℝ} (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V) (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10)
    (hstart : primeErrorStart ≤ (N : ℝ) ^ (wuLocalExponent k δ / 10)) :
    let W := convolutionWuWindows N Δ V
    (∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
      ∑ p ∈ omega3XPrimes N δ s t d,
        omega3XScale N d p.1 p.2.1 p.2.2 / log p.2.1) ≤
      ((5 / (wuLocalExponent k δ / 10)) ^ 3 / (wuLocalExponent k δ / 10)) *
        ((N : ℝ) / log N) * boxConvolutionReciprocalMass W := by
  dsimp only
  unfold boxConvolutionReciprocalMass
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  calc
    _ ≤ (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
        (((5 / (wuLocalExponent k δ / 10)) ^ 3 / (wuLocalExponent k δ / 10)) *
          ((N : ℝ) / d / log N)) :=
      mul_le_mul_of_nonneg_left
        (omega3X_scale_mass_source_le hN hδ hδhi hb hs hst ht hd hstart)
        (Nat.cast_nonneg _)
    _ = _ := by ring

theorem omega3X_prime_mass_threshold (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      primeErrorStart ≤ (N : ℝ) ^ (wuLocalExponent k δ / 10) := by
  have hη : 0 < wuLocalExponent k δ / 10 :=
    div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop primeErrorStart))
  exact ⟨max 4 T, le_max_left _ _, fun N hN => hT N ((le_max_right _ _).trans hN)⟩

theorem omega3X_weighted_scale_mass_uniform (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) :
    ∃ (C : ℝ) (T : ℕ), 0 < C ∧ 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        let W := convolutionWuWindows N Δ V
        (∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
          ∑ p ∈ omega3XPrimes N δ s t d,
            omega3XScale N d p.1 p.2.1 p.2.2 / log p.2.1) ≤
          C * ((N : ℝ) / log N) * boxConvolutionReciprocalMass W := by
  obtain ⟨T, hT4, hT⟩ := omega3X_prime_mass_threshold k hδ hδhi
  have hη : 0 < wuLocalExponent k δ / 10 :=
    div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  refine ⟨(5 / (wuLocalExponent k δ / 10)) ^ 3 / (wuLocalExponent k δ / 10),
    T, by positivity, hT4, ?_⟩
  intro N hN i Δ V hb s t hs hst ht
  exact omega3X_weighted_scale_mass_source_le (by omega) hδ hδhi hb hs hst ht (hT N hN)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3XGeometryCompact

namespace Wu2008DoubleSieve

open Real

theorem omega3X_fixed_compact_geometry (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) :
    ∃ (u0 : ℝ) (M : ℕ),
      u0 = 1 + 2 * δ / (1 / 2 - δ) ∧
      1 < u0 ∧
      0 < wuLocalExponent k δ / 10 ∧
      1 / (wuLocalExponent k δ / 10) < M ∧
      u0 < M ∧
      ∀ N : ℕ, 2 ≤ N →
        ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
        ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
        ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        ∀ p ∈ omega3XPrimes N δ s t d,
          let x := omega3XScale N d p.1 p.2.1 p.2.2
          let y := (p.2.1 : ℝ)
          let u := log x / log y
          0 < x ∧ 2 ≤ y ∧ y ≤ x ∧
          (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ y ∧
          (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ x ∧
          x ≤ N ∧
          1 + 4 * δ / (1 / 2 - δ) < u ∧
          u ≤ 1 / (wuLocalExponent k δ / 10) ∧
          u ∈ Set.Icc u0 (M : ℝ) := by
  let u0 : ℝ := 1 + 2 * δ / (1 / 2 - δ)
  obtain ⟨M, hM⟩ := exists_nat_gt (max (1 / (wuLocalExponent k δ / 10)) u0)
  have hcap : 1 / (wuLocalExponent k δ / 10) < (M : ℝ) :=
    (le_max_left _ _).trans_lt hM
  have hu0M : u0 < (M : ℝ) := (le_max_right _ _).trans_lt hM
  have hc : 0 < 1 / 2 - δ := by linarith
  have hu0 : 1 < u0 := by
    have hh : 0 < 2 * δ / (1 / 2 - δ) := by positivity
    dsimp [u0]
    linarith
  have hη : 0 < wuLocalExponent k δ / 10 :=
    div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  refine ⟨u0, M, rfl, hu0, hη, hcap, hu0M, ?_⟩
  intro N hN i Δ V hb d hd s t hs hst ht p hp
  obtain ⟨hx, hy, hxy, hyg, hxg, hxN, hgap, hu⟩ :=
    omega3X_prime_triple_geometry hN hδ hδhi hb hs hst ht hd hp
  have hlow : u0 ≤ 1 + 4 * δ / (1 / 2 - δ) := by
    dsimp [u0]
    linarith [div_le_div_of_nonneg_right (by linarith : 2 * δ ≤ 4 * δ) hc.le]
  exact ⟨hx, hy, hxy.le, hyg, hxg, hxN, hgap, hu,
    ⟨hlow.trans hgap.le, hu.trans hcap.le⟩⟩

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3XIntegralDomain

namespace Wu2008DoubleSieve

open Real

noncomputable def omega3XPhi (N d : ℕ) (δ : ℝ) : ℝ :=
  log ((N : ℝ) / d) / log ((N : ℝ) ^ (1 / 2 - δ) / d)

theorem omega3XPhi_source_bounds {i k N d : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) :
    (N : ℝ) ^ (wuLocalExponent k δ) ≤ (N : ℝ) ^ (1 / 2 - δ) / d ∧
    1 < (N : ℝ) ^ (1 / 2 - δ) / d ∧
    2 + 2 * δ / (1 / 2 - δ) ≤ omega3XPhi N d δ ∧
    omega3XPhi N d δ ≤ 1 / wuLocalExponent k δ := by
  obtain ⟨hd0, _, hR⟩ := wuLocal_support_bounds (show 1 ≤ N by omega) hδ hδhi
    hb.2.2.2.2.1 ((boxSquaredPrefixes_iff _ _).mp hb.2.2.2.2.2) hd
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have hdpos : (0 : ℝ) < d := by linarith
  have hη := wuLocalExponent_pos k hδ hδhi
  have hc : 0 < 1 / 2 - δ := by linarith
  have hR1 := (one_lt_rpow hN1 hη).trans_le hR
  have hL : 0 < log ((N : ℝ) ^ (1 / 2 - δ) / d) := log_pos hR1
  have hlogR :
      log ((N : ℝ) ^ (1 / 2 - δ) / d) =
        (1 / 2 - δ) * log N - log d := by
    rw [log_div (rpow_pos_of_pos hN0 _).ne' hdpos.ne', log_rpow hN0]
  have hlogNd : log ((N : ℝ) / d) = log N - log d :=
    log_div hN0.ne' hdpos.ne'
  have hlogd : 0 ≤ log (d : ℝ) := log_nonneg hd1
  have hloglower := log_le_log (rpow_pos_of_pos hN0 _) hR
  rw [log_rpow hN0] at hloglower
  refine ⟨hR, hR1, ?_, ?_⟩
  · have heq : 2 + 2 * δ / (1 / 2 - δ) = 1 / (1 / 2 - δ) := by
      apply (eq_div_iff hc.ne').mpr
      rw [add_mul, div_mul_cancel₀ _ hc.ne']
      ring
    rw [heq, omega3XPhi, le_div_iff₀ hL, one_div, ← div_eq_inv_mul]
    apply (div_le_iff₀ hc).mpr
    rw [hlogR, hlogNd]
    nlinarith
  · rw [omega3XPhi, div_le_iff₀ hL, one_div, ← div_eq_inv_mul]
    apply (le_div_iff₀ hη).mpr
    rw [hlogNd]
    nlinarith

theorem omega3X_argument_bounds {φ a b c : ℝ}
    (hφ : 2 ≤ φ) (ha : a ∈ Set.Icc (1 / 10) (1 / 2))
    (hb : b ∈ Set.Icc (1 / 10) (1 / 2))
    (hc : c ∈ Set.Icc (1 / 10) (1 / 2)) :
    2 * φ - 3 ≤ (φ - a - b - c) / b ∧
    (φ - a - b - c) / b ≤ 10 * φ ∧
    1 ≤ (φ - a - b - c) / b := by
  have hb0 : 0 < b := by linarith [hb.1]
  have hlo : 2 * φ - 3 ≤ (φ - a - b - c) / b := by
    apply (le_div_iff₀ hb0).mpr
    nlinarith [ha.2, hb.2, hc.2]
  refine ⟨hlo, ?_, by linarith⟩
  apply (div_le_iff₀ hb0).mpr
  nlinarith [ha.1, hb.1, hc.1]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3XIntegralKernel

namespace Wu2008DoubleSieve

open Real Set MeasureTheory LiLiuPrereqBuchstab

noncomputable def omega3XIntegralKernel (φ a b c : ℝ) : ℝ :=
  buchstab ((φ - a - b - c) / b) / (a * b ^ 2 * c)

noncomputable def omega3XIntegral (s t φ : ℝ) : ℝ :=
  ∫ a in (1 / t)..(1 / s), ∫ b in a..(1 / s), ∫ c in b..(1 / s),
    omega3XIntegralKernel φ a b c

noncomputable def omega3XIntegralKernelExtension (φ a b c : ℝ) : ℝ :=
  omega3XIntegralKernel φ (max (1 / 10) a) (max (1 / 10) b) (max (1 / 10) c)

theorem omega3XIntegralKernelExtension_eq {φ a b c : ℝ}
    (ha : 1 / 10 ≤ a) (hb : 1 / 10 ≤ b) (hc : 1 / 10 ≤ c) :
    omega3XIntegralKernelExtension φ a b c = omega3XIntegralKernel φ a b c := by
  simp only [omega3XIntegralKernelExtension, max_eq_right ha, max_eq_right hb,
    max_eq_right hc]

theorem omega3XIntegralKernelExtension_continuous :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
      omega3XIntegralKernelExtension p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let A (p : ℝ × ℝ × ℝ × ℝ) := max (1 / 10) p.2.1
  let B (p : ℝ × ℝ × ℝ × ℝ) := max (1 / 10) p.2.2.1
  let C (p : ℝ × ℝ × ℝ × ℝ) := max (1 / 10) p.2.2.2
  have hA : Continuous A := continuous_const.max continuous_snd.fst
  have hB : Continuous B := continuous_const.max continuous_snd.snd.fst
  have hC : Continuous C := continuous_const.max continuous_snd.snd.snd
  have hpos (x : ℝ) : 0 < max (1 / 10 : ℝ) x := (by norm_num : (0 : ℝ) < 1 / 10).trans_le (le_max_left _ _)
  change Continuous (fun p => buchstab ((p.1 - A p - B p - C p) / B p) / (A p * B p ^ 2 * C p))
  exact (continuous_buchstab.comp
    ((((continuous_fst.sub hA).sub hB).sub hC).div hB fun p => (hpos p.2.2.1).ne')).div
    ((hA.mul (hB.pow 2)).mul hC) fun p =>
      (mul_pos (mul_pos (hpos p.2.1) (pow_pos (hpos p.2.2.1) _)) (hpos p.2.2.2)).ne'

theorem omega3XIntegralKernel_bounds {φ a b c : ℝ} (hφ : 2 ≤ φ)
    (ha : a ∈ Icc (1 / 10) (1 / 2))
    (hb : b ∈ Icc (1 / 10) (1 / 2))
    (hc : c ∈ Icc (1 / 10) (1 / 2)) :
    0 ≤ omega3XIntegralKernel φ a b c ∧ omega3XIntegralKernel φ a b c ≤ 10000 := by
  have hu := (omega3X_argument_bounds hφ ha hb hc).2.2
  have ha0 : 0 < a := by linarith [ha.1]
  have hb0 : 0 < b := by linarith [hb.1]
  have hc0 : 0 < c := by linarith [hc.1]
  have hden : 1 / 10000 ≤ a * b ^ 2 * c := by
    calc
      _ = (1 / 10 : ℝ) * (1 / 10) ^ 2 * (1 / 10) := by norm_num
      _ ≤ _ := by
        have hc10 : 0 ≤ (1 / 10 : ℝ) := by norm_num
        exact mul_le_mul (mul_le_mul ha.1 (pow_le_pow_left₀ hc10 hb.1 2)
          (sq_nonneg _) ha0.le) hc.1 hc10 (mul_nonneg ha0.le (sq_nonneg _))
  unfold omega3XIntegralKernel
  refine ⟨div_nonneg (by linarith [one_half_le_buchstab hu]) (by positivity), ?_⟩
  apply (div_le_iff₀ (by positivity : 0 < a * b ^ 2 * c)).mpr
  linarith [buchstab_le_one hu]

theorem omega3XIntegral_self (s φ : ℝ) : omega3XIntegral s s φ = 0 := by
  simp [omega3XIntegral]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3XBuchstabNormalization

namespace Wu2008DoubleSieve

open Finset Real LiLiuPrereqBuchstab

open scoped Classical

noncomputable def omega3XBuchstabMain {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) : ℝ :=
  ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
    ∑ p ∈ omega3XPrimes N δ s t d,
      let x := omega3XScale N d p.1 p.2.1 p.2.2
      x * buchstab (log x / log p.2.1) / log p.2.1

theorem omega3X_buchstab_coordinates {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x) :
    0 < log x ∧ 0 < log y ∧ 1 ≤ log x / log y ∧
      y = x ^ (1 / (log x / log y)) ∧
      (log x / log y) * buchstab (log x / log y) * x / log x =
        x * buchstab (log x / log y) / log y := by
  have hx : 1 < x := hy.trans_le hyx
  have hlx := log_pos hx
  have hly := log_pos hy
  have hu : 1 ≤ log x / log y := by
    apply (le_div_iff₀ hly).mpr
    simpa using log_le_log (by linarith : 0 < y) hyx
  refine ⟨hlx, hly, hu, ?_, ?_⟩
  · rw [rpow_def_of_pos (by linarith : 0 < x)]
    have he : log x * (1 / (log x / log y)) = log y := by
      field_simp
    rw [he, exp_log (by linarith : 0 < y)]
  · field_simp

theorem omega3X_buchstab_main_term_bounds {x y : ℝ}
    (hy : 1 < y) (hyx : y ≤ x) :
    0 < x * buchstab (log x / log y) / log y ∧
      x * buchstab (log x / log y) / log y ≤ x / log y := by
  obtain ⟨_, hly, hu, _, _⟩ := omega3X_buchstab_coordinates hy hyx
  have hx : 0 < x := by linarith
  have hw := buchstab_pos hu
  refine ⟨by positivity, ?_⟩
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right hx.le (buchstab_le_one hu)) hly.le

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3XPrimeQuadratureFinite

namespace Wu2008DoubleSieve

open Finset Real LiLiuPrereqBuchstab

open scoped Classical

theorem omega3XPrime_coordinate_mem {R A B : ℝ} (hR : 1 < R)
    {p : ℕ} (hp : p ∈ primesIcc (R ^ A) (R ^ B)) :
    log p / log R ∈ Set.Icc A B := by
  have hR0 : 0 < R := by linarith
  obtain ⟨hpp, hlo, hhi⟩ := (mem_primesIcc (rpow_nonneg hR0.le _)).mp hp
  have hl := log_le_log (rpow_pos_of_pos hR0 _) hlo
  have hu := log_le_log (by exact_mod_cast hpp.pos : (0 : ℝ) < p) hhi
  rw [log_rpow hR0] at hl hu
  exact ⟨(le_div_iff₀ (log_pos hR)).mpr hl, (div_le_iff₀ (log_pos hR)).mpr hu⟩

theorem omega3XPrime_buchstab_term_eq {N d p1 p2 p3 : ℕ} {δ : ℝ}
    (hN : 0 < N) (hd : 0 < d) (h1 : p1.Prime) (h2 : p2.Prime)
    (h3 : p3.Prime) (hR : 1 < (N : ℝ) ^ (1 / 2 - δ) / d) :
    let R := (N : ℝ) ^ (1 / 2 - δ) / d
    let x := omega3XScale N d p1 p2 p3
    x * buchstab (log x / log p2) / log p2 =
      (N : ℝ) / ((d : ℝ) * log R) *
        (primeOrderedBuchstabWeight (omega3XPhi N d δ)
          (log p1 / log R) (log p2 / log R) (log p3 / log R) /
            ((p1 : ℝ) * p2 * p3)) := by
  dsimp only
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h10 : (0 : ℝ) < p1 := by exact_mod_cast h1.pos
  have h20 : (0 : ℝ) < p2 := by exact_mod_cast h2.pos
  have h30 : (0 : ℝ) < p3 := by exact_mod_cast h3.pos
  have hL := (log_pos hR).ne'
  have hpL := (log_pos (show (1 : ℝ) < p2 by exact_mod_cast h2.one_lt)).ne'
  have hxlog : log (omega3XScale N d p1 p2 p3) =
      log ((N : ℝ) / d) - log p1 - log p2 - log p3 := by
    rw [omega3XScale, log_div hN0.ne' (by positivity),
      log_mul (by positivity) h30.ne', log_mul (by positivity) h20.ne',
      log_mul hd0.ne' h10.ne', log_div hN0.ne' hd0.ne']
    ring
  have hu :
      (omega3XPhi N d δ - log p1 / log ((N : ℝ) ^ (1 / 2 - δ) / d) -
        log p2 / log ((N : ℝ) ^ (1 / 2 - δ) / d) -
        log p3 / log ((N : ℝ) ^ (1 / 2 - δ) / d)) /
        (log p2 / log ((N : ℝ) ^ (1 / 2 - δ) / d)) =
        log (omega3XScale N d p1 p2 p3) / log p2 := by
    rw [omega3XPhi, hxlog]
    generalize log ((N : ℝ) ^ (1 / 2 - δ) / d) = L at hL ⊢
    field_simp
  rw [primeOrderedBuchstabWeight, hu, omega3XScale]
  generalize log ((N : ℝ) ^ (1 / 2 - δ) / d) = L at hL ⊢
  field_simp

theorem omega3XPrime_sum_le_nested {N d : ℕ} {δ s t : ℝ}
    (f : ℕ → ℕ → ℕ → ℝ)
    (hf : ∀ p1 ∈ primesIcc (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
      ∀ p2 ∈ primesIoc (p1 : ℝ) (wuLocalCutoff N δ d s),
      ∀ p3 ∈ primesIoc (p2 : ℝ) (wuLocalCutoff N δ d s), 0 ≤ f p1 p2 p3) :
    (∑ p ∈ omega3XPrimes N δ s t d, f p.1 p.2.1 p.2.2) ≤
      ∑ p1 ∈ primesIcc (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
        ∑ p2 ∈ primesIoc (p1 : ℝ) (wuLocalCutoff N δ d s),
          ∑ p3 ∈ primesIoc (p2 : ℝ) (wuLocalCutoff N δ d s), f p1 p2 p3 := by
  let U := (primesIcc (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s)).sigma
    fun p1 => (primesIoc (p1 : ℝ) (wuLocalCutoff N δ d s)).sigma
      fun p2 => primesIoc (p2 : ℝ) (wuLocalCutoff N δ d s)
  let e : ℕ × ℕ × ℕ → (p1 : ℕ) × (p2 : ℕ) × ℕ :=
    fun p => ⟨p.1, p.2.1, p.2.2⟩
  change _ ≤ ∑ p1 ∈ _, _
  rw [show (∑ p1 ∈ primesIcc (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
      ∑ p2 ∈ primesIoc (p1 : ℝ) (wuLocalCutoff N δ d s),
        ∑ p3 ∈ primesIoc (p2 : ℝ) (wuLocalCutoff N δ d s), f p1 p2 p3) =
      ∑ p ∈ U, f p.1 p.2.1 p.2.2 by simp only [U, sum_sigma]]
  have hinj : Set.InjOn e (omega3XPrimes N δ s t d) := by
    rintro ⟨p1, p2, p3⟩ _ ⟨q1, q2, q3⟩ _ he
    simpa only [e, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] using he
  have himage : (∑ p ∈ (omega3XPrimes N δ s t d).image e, f p.1 p.2.1 p.2.2) =
      ∑ p ∈ omega3XPrimes N δ s t d, f p.1 p.2.1 p.2.2 := sum_image hinj
  rw [← himage]
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    obtain ⟨h2, h1, _, h3, h23, h3s⟩ := mem_omega3XPrimes.mp hp
    have hp1 := mem_primeWindow.mp h1
    have hp2 := mem_primeWindow.mp h2
    have hs0 : 0 ≤ wuLocalCutoff N δ d s := by unfold wuLocalCutoff; positivity
    refine mem_sigma.mpr ⟨(mem_primesIcc hs0).mpr
      ⟨hp1.1, hp1.2.2.1, hp1.2.2.2.le.trans hp2.2.2.2.le⟩, ?_⟩
    exact mem_sigma.mpr ⟨(mem_primesIoc hs0).mpr
      ⟨hp2.1, hp1.2.2.2, hp2.2.2.2.le⟩,
      (mem_primesIoc hs0).mpr ⟨h3, by exact_mod_cast h23, h3s⟩⟩
  · intro p hp _
    obtain ⟨h1, h23⟩ := mem_sigma.mp hp
    obtain ⟨h2, h3⟩ := mem_sigma.mp h23
    exact hf p.1 h1 p.2.1 h2 p.2.2 h3

theorem omega3XPrime_buchstab_le_ordered {i k N d : ℕ} {δ Δ s t : ℝ}
    {V : Fin i → ℝ} (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V))
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) :
    let R := (N : ℝ) ^ (1 / 2 - δ) / d
    (∑ p ∈ omega3XPrimes N δ s t d,
      let x := omega3XScale N d p.1 p.2.1 p.2.2
      x * buchstab (log x / log p.2.1) / log p.2.1) ≤
      (N : ℝ) / ((d : ℝ) * log R) *
        primeOrderedTripleSum R (1 / t) (1 / s)
          (primeOrderedBuchstabWeight (omega3XPhi N d δ)) := by
  let R := (N : ℝ) ^ (1 / 2 - δ) / d
  have hg := omega3XPhi_source_bounds hN hδ hδhi hb hd
  have hR : 1 < R := hg.2.1
  have hd0 := boxConvolutionSupport_pos
    (fun j p hp => (mem_convolutionWuWindows.mp hp).1.pos) hd
  have hφ : 2 ≤ omega3XPhi N d δ := by
    have := hg.2.2.1
    have : 0 < 2 * δ / (1 / 2 - δ) := by positivity
    linarith
  have hA : 1 / 10 ≤ 1 / t := one_div_le_one_div_of_le (by linarith) ht
  have hB : 1 / s ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hs
  let f := fun p1 p2 p3 : ℕ =>
    (N : ℝ) / ((d : ℝ) * log R) *
      (primeOrderedBuchstabWeight (omega3XPhi N d δ)
        (log p1 / log R) (log p2 / log R) (log p3 / log R) /
          ((p1 : ℝ) * p2 * p3))
  have hf : ∀ p1 ∈ primesIcc (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
      ∀ p2 ∈ primesIoc (p1 : ℝ) (wuLocalCutoff N δ d s),
      ∀ p3 ∈ primesIoc (p2 : ℝ) (wuLocalCutoff N δ d s), 0 ≤ f p1 p2 p3 := by
    intro p1 hp1 p2 hp2 p3 hp3
    have hR0 : 0 ≤ R := by linarith
    have h1 := (mem_primesIcc (rpow_nonneg hR0 (1 / s))).mp hp1
    have h2 := (mem_primesIoc (rpow_nonneg hR0 (1 / s))).mp hp2
    have h3 := (mem_primesIoc (rpow_nonneg hR0 (1 / s))).mp hp3
    have hm1 := omega3XPrime_coordinate_mem hR hp1
    have hm2 := omega3XPrime_coordinate_mem hR ((mem_primesIcc
      (rpow_nonneg hR0 (1 / s))).mpr ⟨h2.1, h1.2.1.trans h2.2.1.le, h2.2.2⟩)
    have hm3 := omega3XPrime_coordinate_mem hR ((mem_primesIcc
      (rpow_nonneg hR0 (1 / s))).mpr
        ⟨h3.1, (h1.2.1.trans h2.2.1.le).trans h3.2.1.le, h3.2.2⟩)
    have hw := buchstab_pos (omega3X_argument_bounds hφ
      ⟨hA.trans hm1.1, hm1.2.trans hB⟩
      ⟨hA.trans hm2.1, hm2.2.trans hB⟩
      ⟨hA.trans hm3.1, hm3.2.trans hB⟩).2.2
    have hlR := log_pos hR
    have hl2 : 0 < log (p2 : ℝ) := log_pos (by exact_mod_cast h2.1.one_lt)
    dsimp [f, primeOrderedBuchstabWeight]
    positivity
  calc
    _ = ∑ p ∈ omega3XPrimes N δ s t d, f p.1 p.2.1 p.2.2 := by
      apply sum_congr rfl
      intro p hp
      have h := mem_omega3XPrimes.mp hp
      exact omega3XPrime_buchstab_term_eq (by omega) hd0
        (mem_primeWindow.mp h.2.1).1 (mem_primeWindow.mp h.1).1 h.2.2.2.1 hR
    _ ≤ _ := (omega3XPrime_sum_le_nested f hf).trans_eq (by
      simp only [primeOrderedTripleSum, mul_sum, f, wuLocalCutoff, R])

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3XBuchstabUniform

namespace Wu2008DoubleSieve

open Finset Real Filter LiLiuPrereqBuchstab

open scoped Classical Topology

theorem omega3X_buchstab_uniform (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      ∀ p ∈ omega3XPrimes N δ s t d,
        let x := omega3XScale N d p.1 p.2.1 p.2.2
        let y := (p.2.1 : ℝ)
        let B := x * buchstab (log x / log y) / log y
        primeErrorStart ≤ y ∧ 0 < B ∧
          |(roughCount x y : ℝ) - B| ≤ ε * (x / log y) := by
  obtain ⟨u0, M, _, hu0, hη, _, hu0M, hg⟩ :=
    omega3X_fixed_compact_geometry k hδ hδhi
  have hM : 2 ≤ M := by
    have : (1 : ℝ) < M := hu0.trans hu0M
    have : 1 < M := by exact_mod_cast this
    omega
  obtain ⟨X, _, hX⟩ := roughCount_uniform_buchstab_fixed M hM hu0 hε
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (max X primeErrorStart)))
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN i Δ V hb d hd s t hs hst ht p hp
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  obtain ⟨_, hy, hyx, hyg, hxg, _, _, _, hu⟩ :=
    hg N (by omega) i Δ V hb d hd s t hs hst ht p hp
  dsimp only at hy hyx hyg hxg hu ⊢
  have hgrowth := hT N ((le_max_right _ _).trans hN)
  have hxX := ((le_max_left X primeErrorStart).trans hgrowth).trans hxg
  have hyStart := ((le_max_right X primeErrorStart).trans hgrowth).trans hyg
  have hy1 : (1 : ℝ) < p.2.1 := by linarith
  obtain ⟨_, _, _, hcoord, hnorm⟩ := omega3X_buchstab_coordinates hy1 hyx
  obtain ⟨hpos, hrel⟩ := hX _ hxX _ hu
  rw [← hcoord, hnorm] at hrel
  rw [hnorm] at hpos
  refine ⟨hyStart, hpos, ?_⟩
  let B := omega3XScale N d p.1 p.2.1 p.2.2 *
    buchstab (log (omega3XScale N d p.1 p.2.1 p.2.2) / log p.2.1) / log p.2.1
  have heq : (roughCount (omega3XScale N d p.1 p.2.1 p.2.2) p.2.1 : ℝ) / B - 1 =
      ((roughCount (omega3XScale N d p.1 p.2.1 p.2.2) p.2.1 : ℝ) - B) / B := by
    have hB : B ≠ 0 := hpos.ne'
    field_simp
  change |(roughCount (omega3XScale N d p.1 p.2.1 p.2.2) p.2.1 : ℝ) / B - 1| < ε at hrel
  rw [heq, abs_div, abs_of_pos hpos] at hrel
  exact ((div_lt_iff₀ hpos).mp hrel).le.trans
    (mul_le_mul_of_nonneg_left (omega3X_buchstab_main_term_bounds hy1 hyx).2 hε.le)

theorem omega3XRoughMajorant_le_buchstab_error (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        let W := convolutionWuWindows N Δ V
        omega3XRoughMajorant N δ s t W ≤ omega3XBuchstabMain N δ s t W +
          ε * (∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
            ∑ p ∈ omega3XPrimes N δ s t d,
              omega3XScale N d p.1 p.2.1 p.2.2 / log p.2.1) := by
  obtain ⟨T, hT4, hT⟩ := omega3X_buchstab_uniform k hδ hδhi hε
  refine ⟨T, hT4, ?_⟩
  intro N hN i Δ V hb s t hs hst ht
  dsimp only
  unfold omega3XRoughMajorant omega3XBuchstabMain
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  apply sum_le_sum
  intro p hp
  have h := (hT N hN i Δ V hb d hd s t hs hst ht p hp).2.2
  have he := (le_abs_self ((roughCount (omega3XScale N d p.1 p.2.1 p.2.2) p.2.1 : ℝ) -
    omega3XScale N d p.1 p.2.1 p.2.2 *
      buchstab (log (omega3XScale N d p.1 p.2.1 p.2.2) / log p.2.1) / log p.2.1)).trans h
  have hm := mul_le_mul_of_nonneg_left he
    (Nat.cast_nonneg (convolutionCoeff (convolutionWuWindows N Δ V) d) : (0 : ℝ) ≤ _)
  nlinarith only [hm]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3XIntegralKernelIntegrability

namespace Wu2008DoubleSieve

open Real Set MeasureTheory

private theorem wu614_continuous_moving_integral {X : Type*} [TopologicalSpace X]
    {f : X → ℝ → ℝ} {l h : X → ℝ}
    (hf : Continuous f.uncurry) (hl : Continuous l) (hh : Continuous h) :
    Continuous (fun x => ∫ v in l x..h x, f x v) := by
  have hhi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) hf hh
  have hlo := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) hf hl
  convert hhi.sub hlo using 1
  ext x
  exact (intervalIntegral.integral_interval_sub_left
    ((hf.uncurry_left x).intervalIntegrable 0 (h x))
    ((hf.uncurry_left x).intervalIntegrable 0 (l x))).symm

theorem omega3XIntegral_innerExtension_continuous :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
      ∫ c in p.2.2.2..p.2.1,
        omega3XIntegralKernelExtension p.1 p.2.2.1 p.2.2.2 c) := by
  apply wu614_continuous_moving_integral
    (X := ℝ × ℝ × ℝ × ℝ)
    (l := fun p => p.2.2.2) (h := fun p => p.2.1)
    (f := fun p c => omega3XIntegralKernelExtension p.1 p.2.2.1 p.2.2.2 c)
  · exact omega3XIntegralKernelExtension_continuous.comp
      (f := fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ =>
        (p.1.1, p.1.2.2.1, p.1.2.2.2, p.2))
      (show Continuous (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ =>
        (p.1.1, p.1.2.2.1, p.1.2.2.2, p.2)) by fun_prop)
  · fun_prop
  · fun_prop

theorem omega3XIntegral_middleExtension_continuous :
    Continuous (fun p : ℝ × ℝ × ℝ =>
      ∫ b in p.2.2..p.2.1, ∫ c in b..p.2.1,
        omega3XIntegralKernelExtension p.1 p.2.2 b c) := by
  apply wu614_continuous_moving_integral
    (X := ℝ × ℝ × ℝ)
    (l := fun p => p.2.2) (h := fun p => p.2.1)
    (f := fun p b => ∫ c in b..p.2.1, omega3XIntegralKernelExtension p.1 p.2.2 b c)
  · exact omega3XIntegral_innerExtension_continuous.comp
      (f := fun p : (ℝ × ℝ × ℝ) × ℝ =>
        (p.1.1, p.1.2.1, p.1.2.2, p.2))
      (show Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ =>
        (p.1.1, p.1.2.1, p.1.2.2, p.2)) by fun_prop)
  · fun_prop
  · fun_prop

noncomputable def omega3XIntegralExtension (l h φ : ℝ) : ℝ :=
  ∫ a in l..h, ∫ b in a..h, ∫ c in b..h, omega3XIntegralKernelExtension φ a b c

theorem omega3XIntegral_innerExtension_eq {φ a b h : ℝ}
    (ha : 1 / 10 ≤ a) (hb : 1 / 10 ≤ b) (hbh : b ≤ h) :
    (∫ c in b..h, omega3XIntegralKernelExtension φ a b c) =
      ∫ c in b..h, omega3XIntegralKernel φ a b c := by
  apply intervalIntegral.integral_congr
  intro c hc
  rw [uIcc_of_le hbh] at hc
  exact omega3XIntegralKernelExtension_eq ha hb (hb.trans hc.1)

theorem omega3XIntegral_middleExtension_eq {φ a h : ℝ}
    (ha : 1 / 10 ≤ a) (hah : a ≤ h) :
    (∫ b in a..h, ∫ c in b..h, omega3XIntegralKernelExtension φ a b c) =
      ∫ b in a..h, ∫ c in b..h, omega3XIntegralKernel φ a b c := by
  apply intervalIntegral.integral_congr
  intro b hb
  rw [uIcc_of_le hah] at hb
  exact omega3XIntegral_innerExtension_eq ha (ha.trans hb.1) hb.2

theorem omega3XIntegralExtension_eq {φ l h : ℝ}
    (hl : 1 / 10 ≤ l) (hlh : l ≤ h) :
    omega3XIntegralExtension l h φ =
      ∫ a in l..h, ∫ b in a..h, ∫ c in b..h, omega3XIntegralKernel φ a b c := by
  apply intervalIntegral.integral_congr
  intro a ha
  rw [uIcc_of_le hlh] at ha
  exact omega3XIntegral_middleExtension_eq (hl.trans ha.1) ha.2

theorem omega3XIntegral_inner_continuousOn {φ a l h : ℝ}
    (ha : 1 / 10 ≤ a) (hl : 1 / 10 ≤ l) :
    ContinuousOn (fun b => ∫ c in b..h, omega3XIntegralKernel φ a b c) (Icc l h) := by
  have hcont : Continuous (fun b => ∫ c in b..h,
      omega3XIntegralKernelExtension φ a b c) :=
    omega3XIntegral_innerExtension_continuous.comp
      (f := fun b : ℝ => (φ, h, a, b))
      (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  apply hcont.continuousOn.congr
  intro b hb
  exact (omega3XIntegral_innerExtension_eq ha (hl.trans hb.1) hb.2).symm

theorem omega3XIntegral_middle_continuousOn {φ l h : ℝ} (hl : 1 / 10 ≤ l) :
    ContinuousOn (fun a => ∫ b in a..h, ∫ c in b..h,
      omega3XIntegralKernel φ a b c) (Icc l h) := by
  have hcont : Continuous (fun a => ∫ b in a..h, ∫ c in b..h,
      omega3XIntegralKernelExtension φ a b c) :=
    omega3XIntegral_middleExtension_continuous.comp
      (f := fun a : ℝ => (φ, h, a))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  apply hcont.continuousOn.congr
  intro a ha
  exact (omega3XIntegral_middleExtension_eq (hl.trans ha.1) ha.2).symm

theorem omega3XIntegralKernel_intervalIntegrable {φ a b h : ℝ}
    (ha : 1 / 10 ≤ a) (hb : 1 / 10 ≤ b) (hbh : b ≤ h) :
    IntervalIntegrable (omega3XIntegralKernel φ a b) volume b h := by
  have hcont : Continuous (fun c => omega3XIntegralKernelExtension φ a b c) :=
    omega3XIntegralKernelExtension_continuous.comp
      (f := fun c : ℝ => (φ, a, b, c))
      (show Continuous (fun c : ℝ => (φ, a, b, c)) by fun_prop)
  apply ContinuousOn.intervalIntegrable
  apply hcont.continuousOn.congr
  intro c hc
  rw [uIcc_of_le hbh] at hc
  exact (omega3XIntegralKernelExtension_eq ha hb (hb.trans hc.1)).symm

theorem omega3XIntegral_inner_intervalIntegrable {φ a h : ℝ}
    (ha : 1 / 10 ≤ a) (hah : a ≤ h) :
    IntervalIntegrable (fun b => ∫ c in b..h, omega3XIntegralKernel φ a b c)
      volume a h := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hah]
  exact omega3XIntegral_inner_continuousOn ha ha

theorem omega3XIntegral_middle_intervalIntegrable {φ l h : ℝ}
    (hl : 1 / 10 ≤ l) (hlh : l ≤ h) :
    IntervalIntegrable (fun a => ∫ b in a..h, ∫ c in b..h,
      omega3XIntegralKernel φ a b c) volume l h := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hlh]
  exact omega3XIntegral_middle_continuousOn hl

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3XIntegralEnvelope

namespace Wu2008DoubleSieve

open Real Set MeasureTheory

private theorem wu615_integral_box_bounds {φ l h : ℝ}
    (hφ : 2 ≤ φ) (hl : 1 / 10 ≤ l) (hlh : l ≤ h) (hh : h ≤ 1 / 2) :
    0 ≤ (∫ a in l..h, ∫ b in a..h, ∫ c in b..h, omega3XIntegralKernel φ a b c) ∧
    (∫ a in l..h, ∫ b in a..h, ∫ c in b..h, omega3XIntegralKernel φ a b c) ≤
      10000 * (h - l) ^ 3 := by
  have hwidth : 0 ≤ h - l := sub_nonneg.mpr hlh
  have hinner (a : ℝ) (ha : a ∈ Icc l h) (b : ℝ) (hb : b ∈ Icc a h) :
      0 ≤ (∫ c in b..h, omega3XIntegralKernel φ a b c) ∧
      (∫ c in b..h, omega3XIntegralKernel φ a b c) ≤ 10000 * (h - l) := by
    have hpoint (c : ℝ) (hc : c ∈ Icc b h) :=
      omega3XIntegralKernel_bounds hφ
        ⟨hl.trans ha.1, ha.2.trans hh⟩
        ⟨(hl.trans ha.1).trans hb.1, hb.2.trans hh⟩
        ⟨((hl.trans ha.1).trans hb.1).trans hc.1, hc.2.trans hh⟩
    refine ⟨intervalIntegral.integral_nonneg hb.2 (fun c hc => (hpoint c hc).1), ?_⟩
    calc
      _ ≤ ∫ _c in b..h, (10000 : ℝ) :=
        intervalIntegral.integral_mono_on hb.2
          (omega3XIntegralKernel_intervalIntegrable (hl.trans ha.1)
            ((hl.trans ha.1).trans hb.1) hb.2)
          (continuous_const.intervalIntegrable _ _) (fun c hc => (hpoint c hc).2)
      _ = (h - b) * 10000 := by simp
      _ ≤ _ := by linarith [ha.1, hb.1]
  have hmiddle (a : ℝ) (ha : a ∈ Icc l h) :
      0 ≤ (∫ b in a..h, ∫ c in b..h, omega3XIntegralKernel φ a b c) ∧
      (∫ b in a..h, ∫ c in b..h, omega3XIntegralKernel φ a b c) ≤
        10000 * (h - l) ^ 2 := by
    refine ⟨intervalIntegral.integral_nonneg ha.2
      (fun b hb => (hinner a ha b hb).1), ?_⟩
    calc
      _ ≤ ∫ _b in a..h, 10000 * (h - l) :=
        intervalIntegral.integral_mono_on ha.2
          (omega3XIntegral_inner_intervalIntegrable (hl.trans ha.1) ha.2)
          (continuous_const.intervalIntegrable _ _) (fun b hb => (hinner a ha b hb).2)
      _ = (h - a) * (10000 * (h - l)) := by simp; ring
      _ ≤ (h - l) * (10000 * (h - l)) :=
        mul_le_mul_of_nonneg_right (by linarith [ha.1]) (by positivity)
      _ = _ := by ring
  refine ⟨intervalIntegral.integral_nonneg hlh (fun a ha => (hmiddle a ha).1), ?_⟩
  calc
    _ ≤ ∫ _a in l..h, 10000 * (h - l) ^ 2 :=
      intervalIntegral.integral_mono_on hlh
        (omega3XIntegral_middle_intervalIntegrable hl hlh)
        (continuous_const.intervalIntegrable _ _) (fun a ha => (hmiddle a ha).2)
    _ = _ := by simp; ring

theorem omega3XIntegral_bounds {s t φ : ℝ}
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) (hφ : 2 ≤ φ) :
    0 ≤ omega3XIntegral s t φ ∧
    omega3XIntegral s t φ ≤ 10000 * (1 / s - 1 / t) ^ 3 := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := hs0.trans_le hst
  exact wu615_integral_box_bounds hφ (one_div_le_one_div_of_le ht0 ht)
    (one_div_le_one_div_of_le hs0 hst)
    (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hs)

theorem omega3XIntegral_nonneg {s t φ : ℝ}
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) (hφ : 2 ≤ φ) :
    0 ≤ omega3XIntegral s t φ :=
  (omega3XIntegral_bounds hs hst ht hφ).1

theorem omega3XIntegral_bddAbove {s t : ℝ}
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) :
    BddAbove ((fun φ => omega3XIntegral s t φ) '' Ici 2) := by
  refine ⟨10000 * (1 / s - 1 / t) ^ 3, ?_⟩
  rintro y ⟨φ, hφ, rfl⟩
  exact (omega3XIntegral_bounds hs hst ht hφ).2

noncomputable def omega3XIntegralEnvelope (s t : ℝ) : ℝ :=
  sSup ((fun φ => omega3XIntegral s t φ) '' Ici 2)

theorem omega3XIntegral_le_envelope {s t φ : ℝ}
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) (hφ : 2 ≤ φ) :
    omega3XIntegral s t φ ≤ omega3XIntegralEnvelope s t :=
  le_csSup (omega3XIntegral_bddAbove hs hst ht) (mem_image_of_mem _ hφ)

theorem omega3XIntegralEnvelope_bounds {s t : ℝ}
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) :
    0 ≤ omega3XIntegralEnvelope s t ∧
    omega3XIntegralEnvelope s t ≤ 10000 * (1 / s - 1 / t) ^ 3 := by
  refine ⟨(omega3XIntegral_nonneg hs hst ht (le_refl 2)).trans
    (omega3XIntegral_le_envelope hs hst ht (le_refl 2)), ?_⟩
  apply csSup_le
  · exact ⟨omega3XIntegral s t 2, mem_image_of_mem _ (show (2 : ℝ) ∈ Ici 2 by simp)⟩
  · rintro y ⟨φ, hφ, rfl⟩
    exact (omega3XIntegral_bounds hs hst ht hφ).2

theorem omega3XIntegralEnvelope_self (s : ℝ) : omega3XIntegralEnvelope s s = 0 := by
  have himage : ((fun φ => omega3XIntegral s s φ) '' Ici 2) = ({0} : Set ℝ) := by
    ext x
    constructor
    · rintro ⟨φ, _, rfl⟩
      simp [omega3XIntegral_self]
    · intro hx
      have hx0 : x = 0 := mem_singleton_iff.mp hx
      exact ⟨2, (show (2 : ℝ) ∈ Ici 2 by simp), by simp [hx0, omega3XIntegral_self]⟩
  simp [omega3XIntegralEnvelope, himage]

theorem omega3XIntegral_source_le_envelope {i k N d : ℕ} {δ Δ s t : ℝ}
    {V : Fin i → ℝ} (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V))
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) :
    0 ≤ omega3XIntegral s t (omega3XPhi N d δ) ∧
    omega3XIntegral s t (omega3XPhi N d δ) ≤ omega3XIntegralEnvelope s t := by
  have hφ := (omega3XPhi_source_bounds hN hδ hδhi hb hd).2.2.1
  have hgap : 0 < 2 * δ / (1 / 2 - δ) := by positivity
  have hφ2 : 2 ≤ omega3XPhi N d δ := by linarith
  exact ⟨omega3XIntegral_nonneg hs hst ht hφ2,
    omega3XIntegral_le_envelope hs hst ht hφ2⟩

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3LayerBounded

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def omega3LayerConstant (k : ℕ) (δ : ℝ) : ℝ :=
  (max 1 (1 / (wuLocalExponent k δ / 10))) ^ (k + 2)

noncomputable def omega3LayerCount (k : ℕ) (δ : ℝ) : ℕ :=
  ⌈omega3LayerConstant k δ⌉₊

theorem omega3LayerConstant_nonneg (k : ℕ) (δ : ℝ) :
    0 ≤ omega3LayerConstant k δ := by
  unfold omega3LayerConstant
  positivity

theorem omega3_cofactor_label_coefficient_pos {i N : ℕ} {δ s t : ℝ}
    {W : Fin i → Finset ℕ} {c : Omega3CofactorIndex}
    (hc : c ∈ omega3CofactorLabels N δ s t W) :
    0 < convolutionCoeff W c.1 := by
  rcases c with ⟨d, p2, p1, n⟩
  exact mem_boxConvolutionSupport.mp (mem_omega3CofactorLabels.mp hc).1

theorem omega3_cofactor_fibre_card_le_weight {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) (e : ℕ) :
    ((omega3LayerFibre (omega3CofactorLabels N δ s t W) e).card : ℝ) ≤
      ∑ c ∈ omega3LayerFibre (omega3CofactorLabels N δ s t W) e,
        (convolutionCoeff W c.1 : ℝ) := by
  calc
    _ = ∑ _c ∈ omega3LayerFibre (omega3CofactorLabels N δ s t W) e, (1 : ℝ) := by
      simp only [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
      apply sum_le_sum
      intro c hc
      exact_mod_cast omega3_cofactor_label_coefficient_pos (mem_filter.mp hc).1

noncomputable def omega3LayerCoefficient {i : ℕ} (W : Fin i → Finset ℕ)
    (L : Finset Omega3CofactorIndex) (j e : ℕ) : ℝ :=
  if e ∈ omega3LayerSupport L j then (convolutionCoeff W (omega3LayerLabel L j e).1 : ℝ)
  else 0

theorem omega3LayerCoefficient_eq {i : ℕ} (W : Fin i → Finset ℕ)
    {L : Finset Omega3CofactorIndex} {j e : ℕ} (he : e ∈ omega3LayerSupport L j) :
    omega3LayerCoefficient W L j e = convolutionCoeff W (omega3LayerLabel L j e).1 := by
  exact ite_eq_left he

theorem omega3LayerCoefficient_integer {i : ℕ} (W : Fin i → Finset ℕ)
    (L : Finset Omega3CofactorIndex) (j e : ℕ) :
    ∃ m : ℕ, omega3LayerCoefficient W L j e = m := by
  by_cases he : e ∈ omega3LayerSupport L j
  · exact ⟨_, omega3LayerCoefficient_eq W he⟩
  · exact ⟨0, by simp only [omega3LayerCoefficient, ite_eq_right he, Nat.cast_zero]⟩

theorem omega3LayerCoefficient_nonneg {i : ℕ} (W : Fin i → Finset ℕ)
    (L : Finset Omega3CofactorIndex) (j e : ℕ) :
    0 ≤ omega3LayerCoefficient W L j e := by
  obtain ⟨m, hm⟩ := omega3LayerCoefficient_integer W L j e
  rw [hm]
  exact Nat.cast_nonneg m

theorem omega3LayerCoefficient_le {i : ℕ} (W : Fin i → Finset ℕ)
    (L : Finset Omega3CofactorIndex) (j e : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hweight : (∑ c ∈ omega3LayerFibre L e, (convolutionCoeff W c.1 : ℝ)) ≤ C) :
    omega3LayerCoefficient W L j e ≤ C := by
  by_cases he : e ∈ omega3LayerSupport L j
  · rw [omega3LayerCoefficient_eq W he]
    exact (single_le_sum (f := fun c : Omega3CofactorIndex => (convolutionCoeff W c.1 : ℝ))
      (fun _ _ => Nat.cast_nonneg _)
      (omega3LayerLabel_mem_fibre (mem_filter.mp he).2)).trans hweight
  · simpa only [omega3LayerCoefficient, ite_eq_right he] using hC

theorem omega3Layer_weighted_sum {i : ℕ} (W : Fin i → Finset ℕ)
    (L : Finset Omega3CofactorIndex) (B : ℕ)
    (hB : ∀ e, (omega3LayerFibre L e).card ≤ B) (F : Omega3CofactorIndex → ℝ) :
    (∑ c ∈ L, (convolutionCoeff W c.1 : ℝ) * F c) =
      ∑ j ∈ range B, ∑ e ∈ omega3LayerSupport L j,
        omega3LayerCoefficient W L j e * F (omega3LayerLabel L j e) := by
  rw [omega3Layer_sum L B hB]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro e he
  rw [omega3LayerCoefficient_eq W he]

theorem omega3_cofactor_layers_bounded (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      let W := convolutionWuWindows N Δ V
      let L := omega3CofactorLabels N δ s t W
      (∀ e, (omega3LayerFibre L e).card ≤ omega3LayerCount k δ) ∧
      (∀ j e, 0 ≤ omega3LayerCoefficient W L j e ∧
        omega3LayerCoefficient W L j e ≤ omega3LayerConstant k δ) ∧
      (∀ F : Omega3CofactorIndex → ℝ,
        (∑ c ∈ L, (convolutionCoeff W c.1 : ℝ) * F c) =
          ∑ j ∈ range (omega3LayerCount k δ), ∑ e ∈ omega3LayerSupport L j,
            omega3LayerCoefficient W L j e * F (omega3LayerLabel L j e)) := by
  obtain ⟨T, hT4, hT⟩ := omega3_cofactor_labels_fibre_uniform k hδ hδhi
  refine ⟨T, hT4, ?_⟩
  intro N hN i Δ V hb s t hs hst ht W L
  have hweight : ∀ e, (∑ c ∈ omega3LayerFibre L e,
      (convolutionCoeff W c.1 : ℝ)) ≤ omega3LayerConstant k δ :=
    hT N hN i Δ V hb s t hs hst ht
  have hcard : ∀ e, (omega3LayerFibre L e).card ≤ omega3LayerCount k δ := by
    intro e
    exact_mod_cast (omega3_cofactor_fibre_card_le_weight N δ s t W e).trans
      ((hweight e).trans (Nat.le_ceil (omega3LayerConstant k δ)))
  refine ⟨hcard, ?_, fun F => omega3Layer_weighted_sum W L _ hcard F⟩
  intro j e
  exact ⟨omega3LayerCoefficient_nonneg W L j e,
    omega3LayerCoefficient_le W L j e (omega3LayerConstant_nonneg k δ) (hweight e)⟩

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3LayerGeometry

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def omega3LayerLower (L : Finset Omega3CofactorIndex) (j e : ℕ) : ℝ :=
  (omega3LayerLabel L j e).2.1

noncomputable def omega3LayerUpper (N : ℕ) (δ s : ℝ)
    (L : Finset Omega3CofactorIndex) (j e : ℕ) : ℝ :=
  min ((N : ℝ) / e) (wuLocalCutoff N δ (omega3LayerLabel L j e).1 s)

theorem omega3_cofactor_actual_profile_geometry {i k N : ℕ} {δ Δ s t : ℝ}
    {V : Fin i → ℝ} (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V) (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10)
    {c : Omega3CofactorIndex}
    (hc : c ∈ omega3CofactorLabels N δ s t (convolutionWuWindows N Δ V)) :
    let e := (omega3CofactorValue c : ℝ)
    let lower := (c.2.1 : ℝ)
    let upper := min ((N : ℝ) / e) (wuLocalCutoff N δ c.1 s)
    (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ e ∧
    e ≤ (N : ℝ) ^ (1 - wuLocalExponent k δ / 10) ∧
    (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ lower ∧
    lower ≤ upper ∧
    (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ upper ∧
    e * lower ≤ N ∧ e * upper ≤ N := by
  rcases c with ⟨d, p2, p1, n⟩
  obtain ⟨hd, h2, h1, _, hn, hsize, _⟩ := mem_omega3CofactorLabels.mp hc
  have hw := wu_buchstab_prime_window_bounds hN hδ hδhi hb hs hst ht hd
  have hp1 := (mem_primeWindow.mp h1).1.pos
  have hp2 := (mem_primeWindow.mp h2).1.pos
  have hp2lower : (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ p2 :=
    hw.2.2.2.1.trans (mem_primeWindow.mp h2).2.2.1
  have hepos : 0 < omega3CofactorValue ⟨d, p2, p1, n⟩ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hw.1 hn) hp1) hp2
  have heposr : (0 : ℝ) < omega3CofactorValue ⟨d, p2, p1, n⟩ := by
    exact_mod_cast hepos
  have hp2e : p2 ≤ omega3CofactorValue ⟨d, p2, p1, n⟩ :=
    Nat.le_mul_of_pos_left p2 (Nat.mul_pos (Nat.mul_pos hw.1 hn) hp1)
  have hsizeR : (omega3CofactorValue ⟨d, p2, p1, n⟩ : ℝ) * p2 ≤ N := by
    exact_mod_cast hsize
  have hlower : (p2 : ℝ) ≤ min ((N : ℝ) / omega3CofactorValue ⟨d, p2, p1, n⟩)
      (wuLocalCutoff N δ d s) := by
    apply le_min
    · exact (le_div_iff₀ heposr).mpr (by simpa only [mul_comm] using hsizeR)
    · exact (mem_primeWindow.mp h2).2.2.2.le
  refine ⟨hp2lower.trans (by exact_mod_cast hp2e),
    omega3_cofactor_power_gap (by omega) hp2lower hsize,
    hp2lower, hlower, hp2lower.trans hlower, hsizeR, ?_⟩
  have hu := (le_div_iff₀ heposr).mp
    (min_le_left ((N : ℝ) / omega3CofactorValue ⟨d, p2, p1, n⟩)
      (wuLocalCutoff N δ d s))
  simpa only [mul_comm] using hu

theorem omega3Layer_prime_fibre_iff {N : ℕ} {δ s : ℝ}
    {L : Finset Omega3CofactorIndex} {j e p : ℕ}
    (he : e ∈ omega3LayerSupport L j) (hepos : 0 < e) :
    p ∈ omega3CofactorPrimeFibreLE N δ s (omega3LayerLabel L j e) ↔
      p.Prime ∧ omega3LayerLower L j e < p ∧
        (p : ℝ) ≤ omega3LayerUpper N δ s L j e := by
  have hvalue := (omega3LayerLabel_mem he).2
  have her : (0 : ℝ) < e := by exact_mod_cast hepos
  simp only [omega3CofactorPrimeFibreLE, mem_filter, mem_range, Nat.lt_succ_iff,
    omega3LayerLower, omega3LayerUpper, le_min_iff, hvalue]
  constructor
  · rintro ⟨_, hp, hlow, hhigh, hsize⟩
    refine ⟨hp, by exact_mod_cast hlow, ?_, hhigh⟩
    apply (le_div_iff₀ her).mpr
    exact_mod_cast (by simpa only [Nat.mul_comm] using hsize : p * e ≤ N)
  · rintro ⟨hp, hlow, hsize, hhigh⟩
    have hsizeN : e * p ≤ N := by
      have h := (le_div_iff₀ her).mp hsize
      exact_mod_cast (by simpa only [mul_comm] using h : (e : ℝ) * p ≤ N)
    exact ⟨(Nat.le_mul_of_pos_left p hepos).trans hsizeN, hp,
      by exact_mod_cast hlow, hhigh, hsizeN⟩

theorem omega3Layer_actual_geometry {i k N : ℕ} {δ Δ s t : ℝ}
    {V : Fin i → ℝ} (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V) (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10)
    {j e : ℕ}
    (he : e ∈ omega3LayerSupport
      (omega3CofactorLabels N δ s t (convolutionWuWindows N Δ V)) j) :
    let L := omega3CofactorLabels N δ s t (convolutionWuWindows N Δ V)
    (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ e ∧
    (e : ℝ) ≤ (N : ℝ) ^ (1 - wuLocalExponent k δ / 10) ∧
    (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ omega3LayerLower L j e ∧
    omega3LayerLower L j e ≤ omega3LayerUpper N δ s L j e ∧
    (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ omega3LayerUpper N δ s L j e ∧
    (e : ℝ) * omega3LayerLower L j e ≤ N ∧
    (e : ℝ) * omega3LayerUpper N δ s L j e ≤ N := by
  have hlabel := omega3LayerLabel_mem he
  have hg := omega3_cofactor_actual_profile_geometry hN hδ hδhi hb hs hst ht hlabel.1
  simpa only [hlabel.2, omega3LayerLower, omega3LayerUpper] using hg

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3LayerResidual

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

theorem omega3Layer_coprime_weighted_sum {i : ℕ} (W : Fin i → Finset ℕ)
    (L : Finset Omega3CofactorIndex) (B : ℕ)
    (hB : ∀ e, (omega3LayerFibre L e).card ≤ B) (q : ℕ)
    (F : Omega3CofactorIndex → ℝ) :
    (∑ c ∈ L.filter (fun c => (omega3CofactorValue c).Coprime q),
      (convolutionCoeff W c.1 : ℝ) * F c) =
      ∑ j ∈ range B, ∑ e ∈ (omega3LayerSupport L j).filter (fun e => e.Coprime q),
        omega3LayerCoefficient W L j e * F (omega3LayerLabel L j e) := by
  have h := omega3Layer_weighted_sum W L B hB
    (fun c => if (omega3CofactorValue c).Coprime q then F c else 0)
  simp only [mul_ite, mul_zero] at h
  rw [sum_filter, h]
  apply sum_congr rfl
  intro j _
  rw [sum_filter]
  apply sum_congr rfl
  intro e he
  rw [(omega3LayerLabel_mem he).2]

theorem omega3Layer_coprime_abs_sum_le {i : ℕ} (W : Fin i → Finset ℕ)
    (L : Finset Omega3CofactorIndex) (B : ℕ)
    (hB : ∀ e, (omega3LayerFibre L e).card ≤ B) (q : ℕ)
    (F : Omega3CofactorIndex → ℝ) :
    |∑ c ∈ L.filter (fun c => (omega3CofactorValue c).Coprime q),
      (convolutionCoeff W c.1 : ℝ) * F c| ≤
      ∑ j ∈ range B,
        |∑ e ∈ (omega3LayerSupport L j).filter (fun e => e.Coprime q),
          omega3LayerCoefficient W L j e * F (omega3LayerLabel L j e)| := by
  rw [omega3Layer_coprime_weighted_sum W L B hB q F]
  exact abs_sum_le_sum_abs _ _

theorem omega3Layer_modulus_sum_le {i : ℕ} (W : Fin i → Finset ℕ)
    (L : Finset Omega3CofactorIndex) (B : ℕ)
    (hB : ∀ e, (omega3LayerFibre L e).card ≤ B)
    (Q : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ q ∈ Q, 0 ≤ w q)
    (F : ℕ → Omega3CofactorIndex → ℝ) :
    (∑ q ∈ Q, w q *
      |∑ c ∈ L.filter (fun c => (omega3CofactorValue c).Coprime q),
        (convolutionCoeff W c.1 : ℝ) * F q c|) ≤
      ∑ j ∈ range B, ∑ q ∈ Q, w q *
        |∑ e ∈ (omega3LayerSupport L j).filter (fun e => e.Coprime q),
          omega3LayerCoefficient W L j e * F q (omega3LayerLabel L j e)| := by
  rw [sum_comm]
  apply sum_le_sum
  intro q hq
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (omega3Layer_coprime_abs_sum_le W L B hB q (F q))
    (hw q hq)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3LayerActual

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

theorem omega3LayerConstant_pos (k : ℕ) (δ : ℝ) :
    0 < omega3LayerConstant k δ := by
  unfold omega3LayerConstant
  positivity

noncomputable def omega3LayerNormalizedCoefficient {i : ℕ} (k : ℕ) (δ : ℝ)
    (W : Fin i → Finset ℕ) (L : Finset Omega3CofactorIndex) (j e : ℕ) : ℝ :=
  omega3LayerCoefficient W L j e / omega3LayerConstant k δ

theorem omega3LayerNormalizedCoefficient_bounds {i : ℕ} (k : ℕ) (δ : ℝ)
    (W : Fin i → Finset ℕ) (L : Finset Omega3CofactorIndex) (j e : ℕ)
    (hbound : omega3LayerCoefficient W L j e ≤ omega3LayerConstant k δ) :
    0 ≤ omega3LayerNormalizedCoefficient k δ W L j e ∧
      omega3LayerNormalizedCoefficient k δ W L j e ≤ 1 := by
  exact ⟨div_nonneg (omega3LayerCoefficient_nonneg W L j e)
    (omega3LayerConstant_pos k δ).le,
    (div_le_one (omega3LayerConstant_pos k δ)).mpr hbound⟩

theorem omega3Layer_cofactor_test_sum {i : ℕ} (W : Fin i → Finset ℕ)
    (L : Finset Omega3CofactorIndex) (B : ℕ)
    (hB : ∀ e, (omega3LayerFibre L e).card ≤ B)
    (F : ℕ → Omega3CofactorIndex → ℝ) :
    (∑ c ∈ L, (convolutionCoeff W c.1 : ℝ) * F (omega3CofactorValue c) c) =
      ∑ j ∈ range B, ∑ e ∈ omega3LayerSupport L j,
        omega3LayerCoefficient W L j e * F e (omega3LayerLabel L j e) := by
  rw [omega3Layer_weighted_sum W L B hB]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro e he
  rw [(omega3LayerLabel_mem he).2]

theorem omega3Layer_normalized_test_sum {i : ℕ} (k : ℕ) (δ : ℝ)
    (W : Fin i → Finset ℕ) (L : Finset Omega3CofactorIndex) (B : ℕ)
    (hB : ∀ e, (omega3LayerFibre L e).card ≤ B)
    (F : ℕ → Omega3CofactorIndex → ℝ) :
    (∑ c ∈ L, (convolutionCoeff W c.1 : ℝ) * F (omega3CofactorValue c) c) =
      omega3LayerConstant k δ *
        ∑ j ∈ range B, ∑ e ∈ omega3LayerSupport L j,
          omega3LayerNormalizedCoefficient k δ W L j e *
            F e (omega3LayerLabel L j e) := by
  rw [omega3Layer_cofactor_test_sum W L B hB F, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  unfold omega3LayerNormalizedCoefficient
  field_simp [ne_of_gt (omega3LayerConstant_pos k δ)]

theorem omega3_cofactor_common_profile_layers (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      let W := convolutionWuWindows N Δ V
      let L := omega3CofactorLabels N δ s t W
      (∀ e, (omega3LayerFibre L e).card ≤ omega3LayerCount k δ) ∧
      (∀ j e,
        0 ≤ omega3LayerCoefficient W L j e ∧
        omega3LayerCoefficient W L j e ≤ omega3LayerConstant k δ ∧
        0 ≤ omega3LayerNormalizedCoefficient k δ W L j e ∧
        omega3LayerNormalizedCoefficient k δ W L j e ≤ 1) ∧
      (∀ j e, e ∈ omega3LayerSupport L j →
        omega3LayerLabel L j e ∈ L ∧
        omega3CofactorValue (omega3LayerLabel L j e) = e ∧
        0 < omega3LayerCoefficient W L j e ∧
        (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ e ∧
        (e : ℝ) ≤ (N : ℝ) ^ (1 - wuLocalExponent k δ / 10) ∧
        (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ omega3LayerLower L j e ∧
        omega3LayerLower L j e ≤ omega3LayerUpper N δ s L j e ∧
        (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ omega3LayerUpper N δ s L j e ∧
        (e : ℝ) * omega3LayerLower L j e ≤ N ∧
        (e : ℝ) * omega3LayerUpper N δ s L j e ≤ N) ∧
      (∀ F : ℕ → Omega3CofactorIndex → ℝ,
        (∑ c ∈ L, (convolutionCoeff W c.1 : ℝ) * F (omega3CofactorValue c) c) =
          ∑ j ∈ range (omega3LayerCount k δ), ∑ e ∈ omega3LayerSupport L j,
            omega3LayerCoefficient W L j e * F e (omega3LayerLabel L j e)) ∧
      (∀ F : ℕ → Omega3CofactorIndex → ℝ,
        (∑ c ∈ L, (convolutionCoeff W c.1 : ℝ) * F (omega3CofactorValue c) c) =
          omega3LayerConstant k δ *
            ∑ j ∈ range (omega3LayerCount k δ), ∑ e ∈ omega3LayerSupport L j,
              omega3LayerNormalizedCoefficient k δ W L j e *
                F e (omega3LayerLabel L j e)) := by
  obtain ⟨T, hT4, hT⟩ := omega3_cofactor_layers_bounded k hδ hδhi
  refine ⟨T, hT4, ?_⟩
  intro N hN i Δ V hb s t hs hst ht W L
  obtain ⟨hcard, hcoeff, _⟩ := hT N hN i Δ V hb s t hs hst ht
  refine ⟨hcard, ?_, ?_, omega3Layer_cofactor_test_sum W L _ hcard,
    omega3Layer_normalized_test_sum k δ W L _ hcard⟩
  · intro j e
    exact ⟨(hcoeff j e).1, (hcoeff j e).2,
      omega3LayerNormalizedCoefficient_bounds k δ W L j e (hcoeff j e).2⟩
  · intro j e he
    have hlabel := omega3LayerLabel_mem he
    refine ⟨hlabel.1, hlabel.2, ?_, ?_⟩
    · rw [omega3LayerCoefficient_eq W he]
      exact_mod_cast omega3_cofactor_label_coefficient_pos hlabel.1
    · exact omega3Layer_actual_geometry (hT4.trans hN |>.trans' (by norm_num))
        hδ hδhi hb hs hst ht he

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3LayerSieve

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def omega3LayerAPResidual {i : ℕ} (N : ℕ) (δ s : ℝ)
    (W : Fin i → Finset ℕ) (L : Finset Omega3CofactorIndex) (j q : ℕ) : ℝ :=
  ∑ e ∈ (omega3LayerSupport L j).filter (fun e => e.Coprime q),
    omega3LayerCoefficient W L j e *
      ((omega3SieveAPCount N δ s (omega3LayerLabel L j e) q : ℝ) -
        (omega3CofactorPrimeFibreLE N δ s (omega3LayerLabel L j e)).card /
          (Nat.totient q : ℝ))

noncomputable def omega3LayerR1 {i : ℕ} (N D : ℕ) (δ s Z : ℝ)
    (W : Fin i → Finset ℕ) (L : Finset Omega3CofactorIndex) (j : ℕ) : ℝ :=
  ∑ q ∈ omega3SieveModuli N D Z,
    (3 : ℝ) ^ q.primeFactors.card * |omega3LayerAPResidual N δ s W L j q|

theorem omega3SieveR1_le_common_layers {i : ℕ} (N D : ℕ) (δ s t Z : ℝ)
    (W : Fin i → Finset ℕ) (B : ℕ)
    (hB : ∀ e, (omega3LayerFibre (omega3CofactorLabels N δ s t W) e).card ≤ B) :
    omega3SieveR1 N D δ s t Z W ≤
      ∑ j ∈ range B,
        omega3LayerR1 N D δ s Z W (omega3CofactorLabels N δ s t W) j :=
  omega3Layer_modulus_sum_le W (omega3CofactorLabels N δ s t W) B hB
    (omega3SieveModuli N D Z) (fun q => (3 : ℝ) ^ q.primeFactors.card)
    (fun _ _ => by positivity)
    (fun q c => (omega3SieveAPCount N δ s c q : ℝ) -
      (omega3CofactorPrimeFibreLE N δ s c).card / (Nat.totient q : ℝ))

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3R1Layers

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def omega3ProfilePrimes (N : ℕ) (a b : ℝ) : Finset ℕ :=
  (range (N + 1)).filter (fun p => p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b)

noncomputable def omega3ProfileError (N q e : ℕ) (a b : ℝ) : ℝ :=
  (((omega3ProfilePrimes N a b).filter (fun p => Nat.ModEq q (e * p) N)).card : ℝ) -
    (omega3ProfilePrimes N a b).card / (Nat.totient q : ℝ)

theorem omega3Layer_prime_fibre_eq_profile {N : ℕ} {δ s : ℝ}
    {L : Finset Omega3CofactorIndex} {j e : ℕ}
    (he : e ∈ omega3LayerSupport L j) (hepos : 0 < e) :
    omega3CofactorPrimeFibreLE N δ s (omega3LayerLabel L j e) =
      omega3ProfilePrimes N (omega3LayerLower L j e) (omega3LayerUpper N δ s L j e) := by
  ext p
  constructor
  · intro hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (omega3Layer_prime_fibre_iff he hepos).mp hp⟩
  · intro hp
    exact (omega3Layer_prime_fibre_iff he hepos).mpr (mem_filter.mp hp).2

theorem omega3Layer_prime_error_eq_profile {N q : ℕ} {δ s : ℝ}
    {L : Finset Omega3CofactorIndex} {j e : ℕ}
    (he : e ∈ omega3LayerSupport L j) (hepos : 0 < e) :
    (omega3SieveAPCount N δ s (omega3LayerLabel L j e) q : ℝ) -
        (omega3CofactorPrimeFibreLE N δ s (omega3LayerLabel L j e)).card / (Nat.totient q : ℝ) =
      omega3ProfileError N q e (omega3LayerLower L j e) (omega3LayerUpper N δ s L j e) := by
  unfold omega3SieveAPCount omega3ProfileError
  rw [omega3Layer_prime_fibre_eq_profile he hepos, (omega3LayerLabel_mem he).2]

theorem omega3SieveR1_le_layers {i N D B : ℕ} {δ s t Z : ℝ}
    (W : Fin i → Finset ℕ)
    (hB : ∀ e, (omega3LayerFibre (omega3CofactorLabels N δ s t W) e).card ≤ B)
    (hpos : ∀ c ∈ omega3CofactorLabels N δ s t W, 0 < omega3CofactorValue c) :
    let L := omega3CofactorLabels N δ s t W
    omega3SieveR1 N D δ s t Z W ≤
      ∑ j ∈ range B, ∑ q ∈ omega3SieveModuli N D Z, (3 : ℝ) ^ q.primeFactors.card *
        |∑ e ∈ (omega3LayerSupport L j).filter (fun e => e.Coprime q),
          omega3LayerCoefficient W L j e *
            omega3ProfileError N q e (omega3LayerLower L j e) (omega3LayerUpper N δ s L j e)| := by
  dsimp only
  refine (omega3SieveR1_le_common_layers N D δ s t Z W B hB).trans_eq ?_
  apply sum_congr rfl
  intro j _
  unfold omega3LayerR1
  apply sum_congr rfl
  intro q _
  congr 2
  unfold omega3LayerAPResidual
  apply sum_congr rfl
  intro e he
  have he' := (mem_filter.mp he).1
  have hlabel := omega3LayerLabel_mem he'
  rw [omega3Layer_prime_error_eq_profile he' (hlabel.2 ▸ hpos _ hlabel.1)]

theorem omega3_source_R1_le_common_profiles (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 → ∀ D : ℕ, ∀ Z : ℝ,
        let W := convolutionWuWindows N Δ V
        let L := omega3CofactorLabels N δ s t W
        omega3SieveR1 N D δ s t Z W ≤
          ∑ j ∈ range (omega3LayerCount k δ), ∑ q ∈ omega3SieveModuli N D Z,
            (3 : ℝ) ^ q.primeFactors.card *
              |∑ e ∈ (omega3LayerSupport L j).filter (fun e => e.Coprime q),
                omega3LayerCoefficient W L j e *
                  omega3ProfileError N q e (omega3LayerLower L j e)
                    (omega3LayerUpper N δ s L j e)| := by
  obtain ⟨T, hT4, hT⟩ := omega3_cofactor_layers_bounded k hδ hδhi
  refine ⟨T, hT4, ?_⟩
  intro N hN i Δ V hb s t hs hst ht D Z
  have hcard := (hT N hN i Δ V hb s t hs hst ht).1
  apply omega3SieveR1_le_layers _ hcard
  intro c hc
  rcases c with ⟨d, p2, p1, n⟩
  obtain ⟨hd, h2, h1, _, hn, _, _⟩ := mem_omega3CofactorLabels.mp hc
  have hdpos := (omega3_source_support_le_Q (by omega) hδ hδhi hb hd).1
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hdpos hn)
    (mem_primeWindow.mp h1).1.pos) (mem_primeWindow.mp h2).1.pos

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3R1Prefix

namespace Wu2008DoubleSieve

open Finset Wu2004MeanValue

open scoped Classical

theorem mem_omega3ProfilePrimes_of_upper_le {N p : ℕ} {a b : ℝ}
    (hbN : b ≤ N) :
    p ∈ omega3ProfilePrimes N a b ↔ p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b := by
  constructor
  · intro hp
    exact (mem_filter.mp hp).2
  · intro hp
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_, hp⟩
    have hpN : p ≤ N := by exact_mod_cast hp.2.2.trans hbN
    omega

theorem mem_scaledPrimeSet_product_iff {q r e p : ℕ} {t : ℝ}
    (he : 0 < e) (ht : 0 ≤ t) :
    p ∈ scaledPrimeSet ((e : ℝ) * t) q r e ↔
      p.Prime ∧ (p : ℝ) ≤ t ∧ Nat.ModEq q (e * p) r := by
  have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  simp only [scaledPrimeSet, mul_div_cancel_left₀ _ he0, mem_filter, mem_range,
    Nat.lt_succ_iff, Nat.le_floor_iff ht]
  tauto

theorem omega3ProfilePrimes_filter_eq_prefix_sdiff {N q e : ℕ} {a b : ℝ}
    (he : 0 < e) (ha : 0 ≤ a) (hab : a ≤ b) (hbN : b ≤ N) :
    (omega3ProfilePrimes N a b).filter (fun p => Nat.ModEq q (e * p) N) =
      scaledPrimeSet ((e : ℝ) * b) q N e \ scaledPrimeSet ((e : ℝ) * a) q N e := by
  ext p
  simp only [mem_filter, mem_omega3ProfilePrimes_of_upper_le hbN, mem_sdiff,
    mem_scaledPrimeSet_product_iff he ha,
    mem_scaledPrimeSet_product_iff he (ha.trans hab)]
  constructor
  · rintro ⟨⟨hp, hpa, hpb⟩, hcong⟩
    exact ⟨⟨hp, hpb, hcong⟩, fun h => (not_le_of_gt hpa) h.2.1⟩
  · rintro ⟨⟨hp, hpb, hcong⟩, hnot⟩
    exact ⟨⟨hp, lt_of_not_ge (fun hpa => hnot ⟨hp, hpa, hcong⟩), hpb⟩, hcong⟩

theorem omega3ProfilePrimes_filter_card_eq_prefix_sub {N q e : ℕ} {a b : ℝ}
    (he : 0 < e) (ha : 0 ≤ a) (hab : a ≤ b) (hbN : b ≤ N) :
    (((omega3ProfilePrimes N a b).filter (fun p => Nat.ModEq q (e * p) N)).card : ℝ) =
      (scaledPrimeCount ((e : ℝ) * b) q N e : ℝ) -
        (scaledPrimeCount ((e : ℝ) * a) q N e : ℝ) := by
  have hsub : scaledPrimeSet ((e : ℝ) * a) q N e ⊆
      scaledPrimeSet ((e : ℝ) * b) q N e := by
    intro p hp
    obtain ⟨hp, hpa, hcong⟩ := (mem_scaledPrimeSet_product_iff he ha).mp hp
    exact (mem_scaledPrimeSet_product_iff he (ha.trans hab)).mpr
      ⟨hp, hpa.trans hab, hcong⟩
  rw [omega3ProfilePrimes_filter_eq_prefix_sdiff he ha hab hbN,
    card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
  rfl

theorem omega3ProfilePrimes_card_eq_primeCount_sub {N : ℕ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbN : b ≤ N) :
    ((omega3ProfilePrimes N a b).card : ℝ) = realPrimeCount b - realPrimeCount a := by
  have h := omega3ProfilePrimes_filter_card_eq_prefix_sub
    (N := N) (q := 1) (e := 1) (by omega) ha hab hbN
  rw [realPrimeCount_eq_scaled, realPrimeCount_eq_scaled]
  simpa [scaledPrimeCount, scaledPrimeSet, Nat.ModEq, Nat.mod_one] using h

theorem omega3ProfileError_eq_prefix_sub {N q e : ℕ} {a b : ℝ}
    (he : 0 < e) (ha : 0 ≤ a) (hab : a ≤ b) (hbN : b ≤ N) :
    omega3ProfileError N q e a b =
      ((scaledPrimeCount ((e : ℝ) * b) q N e : ℝ) - realPrimeCount b / q.totient) -
        ((scaledPrimeCount ((e : ℝ) * a) q N e : ℝ) - realPrimeCount a / q.totient) := by
  unfold omega3ProfileError
  rw [omega3ProfilePrimes_filter_card_eq_prefix_sub he ha hab hbN,
    omega3ProfilePrimes_card_eq_primeCount_sub ha hab hbN]
  ring

theorem sum_omega3ProfileError_eq_primeCenteredAPSum_sub
    (S : Finset ℕ) (f a b : ℕ → ℝ) (N q : ℕ)
    (he : ∀ e ∈ S, 0 < e)
    (ha : ∀ e ∈ S, 0 ≤ a e)
    (hab : ∀ e ∈ S, a e ≤ b e)
    (hbN : ∀ e ∈ S, b e ≤ N) :
    (∑ e ∈ S.filter (fun e => e.Coprime q),
      f e * omega3ProfileError N q e (a e) (b e)) =
      primeCenteredAPSum S f b q N - primeCenteredAPSum S f a q N := by
  simp only [primeCenteredAPSum, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e heS
  by_cases heq : e.Coprime q
  · rw [ite_eq_left heq, ite_eq_left heq, ite_eq_left heq,
      omega3ProfileError_eq_prefix_sub (he e heS) (ha e heS) (hab e heS) (hbN e heS)]
    ring
  · simp only [ite_eq_right heq, sub_self]

theorem abs_sum_omega3ProfileError_le_primeCenteredAPSum_add
    (S : Finset ℕ) (f a b : ℕ → ℝ) (N q : ℕ)
    (he : ∀ e ∈ S, 0 < e)
    (ha : ∀ e ∈ S, 0 ≤ a e)
    (hab : ∀ e ∈ S, a e ≤ b e)
    (hbN : ∀ e ∈ S, b e ≤ N) :
    |∑ e ∈ S.filter (fun e => e.Coprime q),
      f e * omega3ProfileError N q e (a e) (b e)| ≤
      |primeCenteredAPSum S f b q N| + |primeCenteredAPSum S f a q N| := by
  rw [sum_omega3ProfileError_eq_primeCenteredAPSum_sub S f a b N q he ha hab hbN]
  simpa only [sub_eq_add_neg, abs_neg] using
    abs_add_le (primeCenteredAPSum S f b q N) (-primeCenteredAPSum S f a q N)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.NinthProductProfile

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

def ninthPairProduct (t : ℕ × ℕ) : ℕ := t.1 * t.2

theorem ninth_ordered_prime_product_injective {a b a' b' : ℕ}
    (ha : a.Prime) (hb : b.Prime) (ha' : a'.Prime) (hb' : b'.Prime)
    (hab : a < b) (hab' : a' < b') (h : a * b = a' * b') :
    (a, b) = (a', b') := by
  have hd : a ∣ a' * b' := h ▸ dvd_mul_right a b
  rcases ha.dvd_mul.mp hd with haa | habb
  · have haa' : a = a' := ((Nat.dvd_prime ha').mp haa).resolve_left ha.ne_one
    have hbb' : b = b' := by have := ha.pos; nlinarith
    exact Prod.ext haa' hbb'
  · have hab' : a = b' := ((Nat.dvd_prime hb').mp habb).resolve_left ha.ne_one
    have hba' : b = a' := by have := ha.pos; nlinarith
    have := hb.pos
    omega

theorem ninthPairProduct_injOn (N : ℕ) (w u : ℝ) :
    Set.InjOn ninthPairProduct (ninthPairs N w u) := by
  rintro ⟨a, b⟩ ht ⟨a', b'⟩ ht' h
  obtain ⟨ha, hb, _, _, _, hab, _⟩ :=
    mem_lowerPairs_source.mp (mem_filter.mp ht).1
  obtain ⟨ha', hb', _, _, _, hab', _⟩ :=
    mem_lowerPairs_source.mp (mem_filter.mp ht').1
  exact ninth_ordered_prime_product_injective ha hb ha' hb' hab hab' h

noncomputable def M9 (N : ℕ) (w u : ℝ) : Finset ℕ :=
  (ninthPairs N w u).image ninthPairProduct

noncomputable def ninthProfileLower (u : ℝ) : ℝ := ((⌈u⌉ : ℤ) - 1 : ℤ)

noncomputable def ninthProfileUpper (N m : ℕ) : ℝ := ((N : ℝ) - 1) / m

theorem ninthProfileLower_lt (u : ℝ) : ninthProfileLower u < u := by
  have h := Int.ceil_lt_add_one u
  simp only [ninthProfileLower, Int.cast_sub, Int.cast_one]
  linarith

theorem ninthProfileLower_lt_nat_iff (u : ℝ) (c : ℕ) :
    ninthProfileLower u < (c : ℝ) ↔ u ≤ (c : ℝ) := by
  have h : (⌈u⌉ : ℤ) - 1 < (c : ℤ) ↔ (⌈u⌉ : ℤ) ≤ (c : ℤ) := by omega
  calc
    ninthProfileLower u < (c : ℝ) ↔ (⌈u⌉ : ℤ) - 1 < (c : ℤ) := by
      unfold ninthProfileLower
      norm_cast
    _ ↔ (⌈u⌉ : ℤ) ≤ (c : ℤ) := h
    _ ↔ u ≤ (c : ℝ) := by simpa only [Int.cast_natCast] using (Int.ceil_le (a := u) (z := (c : ℤ)))

theorem ninthProfileUpper_nat_iff {N m c : ℕ} (hN : 0 < N) (hm : 0 < m) :
    (c : ℝ) ≤ ninthProfileUpper N m ↔ m * c < N := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    exact_mod_cast Nat.cast_sub (show 1 ≤ N from hN)
  rw [ninthProfileUpper, le_div_iff₀ hmR, ← hcast]
  have h : c * m ≤ N - 1 ↔ m * c < N := by
    rw [Nat.mul_comm c m]
    omega
  exact_mod_cast h

theorem ninthPair_product_pos {N : ℕ} {w u : ℝ} {t : ℕ × ℕ}
    (ht : t ∈ ninthPairs N w u) : 0 < ninthPairProduct t := by
  obtain ⟨ha, hb, _⟩ := mem_lowerPairs_source.mp (mem_filter.mp ht).1
  exact Nat.mul_pos ha.pos hb.pos

theorem ninthPair_N_pos {N : ℕ} {w u : ℝ} {t : ℕ × ℕ}
    (ht : t ∈ ninthPairs N w u) : 0 < N := by
  obtain ⟨ha, _, _, _, _, _, hsize⟩ :=
    mem_lowerPairs_source.mp (mem_filter.mp ht).1
  have := (lower_pair_size_iff ha.pos).mpr hsize
  omega

theorem ninthPair_fibre_eq_profile {N : ℕ} {w u : ℝ} {t : ℕ × ℕ}
    (ht : t ∈ ninthPairs N w u) :
    (range (N + 1)).filter (fun c : ℕ =>
      c.Prime ∧ u ≤ (c : ℝ) ∧ t.1 * t.2 * c < N ∧
        (N - t.1 * t.2 * c).Prime) =
      (omega3ProfilePrimes N (ninthProfileLower u)
        (ninthProfileUpper N (ninthPairProduct t))).filter
          (fun c => (N - ninthPairProduct t * c).Prime) := by
  ext c
  simp only [omega3ProfilePrimes, mem_filter, ninthProfileLower_lt_nat_iff]
  rw [ninthProfileUpper_nat_iff (ninthPair_N_pos ht) (ninthPair_product_pos ht)]
  simp only [ninthPairProduct]
  tauto

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.NinthProductProfileGeometry

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def ninthProfileK1 : ℝ := 100 / 1327

noncomputable def ninthProfileK2 : ℝ := 25 / 206

noncomputable def ninthProfileSigma : ℝ := 1 / 2 - 3 * ninthProfileK1

noncomputable def ninthProfileW (N : ℕ) : ℝ := (N : ℝ) ^ ninthProfileK2

noncomputable def ninthProfileU (N : ℕ) : ℝ := (N : ℝ) ^ ninthProfileSigma

noncomputable def ninthProductSupport (N : ℕ) : Finset ℕ :=
  M9 N (ninthProfileW N) (ninthProfileU N)

theorem ninth_rpow_512 (r : ℝ) :
    (512 : ℝ) ^ (r / 9) = (2 : ℝ) ^ r := by
  calc
    (512 : ℝ) ^ (r / 9) = ((2 : ℝ) ^ (9 : ℝ)) ^ (r / 9) := by norm_num
    _ = (2 : ℝ) ^ ((9 : ℝ) * (r / 9)) :=
      (Real.rpow_mul (by norm_num) _ _).symm
    _ = _ := by congr 1; ring

theorem ninth_fixed_cutoffs_ge {N : ℕ} (hN : 512 ≤ N) :
    2 ≤ ninthProfileW N ∧ 4 ≤ ninthProfileU N := by
  have h512 : (512 : ℝ) ≤ N := by exact_mod_cast hN
  constructor
  · calc
      (2 : ℝ) = (512 : ℝ) ^ (1 / 9 : ℝ) := by
        rw [ninth_rpow_512]; norm_num
      _ ≤ (N : ℝ) ^ (1 / 9 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) h512 (by norm_num)
      _ ≤ ninthProfileW N :=
        Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by norm_num [ninthProfileK2])
  · calc
      (4 : ℝ) = (512 : ℝ) ^ (2 / 9 : ℝ) := by
        rw [ninth_rpow_512]; norm_num
      _ ≤ (N : ℝ) ^ (2 / 9 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) h512 (by norm_num)
      _ ≤ ninthProfileU N :=
        Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by norm_num [ninthProfileSigma, ninthProfileK1])

theorem ninth_fixed_lower_ge_two {N : ℕ} (hN : 512 ≤ N) :
    2 ≤ ninthProfileLower (ninthProfileU N) := by
  have hu := (ninth_fixed_cutoffs_ge hN).2
  have hc := Int.le_ceil (ninthProfileU N)
  simp only [ninthProfileLower, Int.cast_sub, Int.cast_one]
  linarith

theorem ninthPair_product_sq_lt {N : ℕ} {w u : ℝ} {t : ℕ × ℕ}
    (ht : t ∈ ninthPairs N w u) :
    (ninthPairProduct t : ℝ) ^ 2 < (N : ℝ) * u := by
  obtain ⟨hpair, hau⟩ := mem_filter.mp ht
  obtain ⟨ha, _, _, _, _, _, hsize⟩ := mem_lowerPairs_source.mp hpair
  have hs : (t.1 : ℝ) * t.2 ^ 2 < N := by
    exact_mod_cast (lower_pair_size_iff ha.pos).mpr hsize
  have haR : (0 : ℝ) < t.1 := by exact_mod_cast ha.pos
  have hNR : (0 : ℝ) < N := by exact_mod_cast ninthPair_N_pos ht
  calc
    (ninthPairProduct t : ℝ) ^ 2 = (t.1 : ℝ) * ((t.1 : ℝ) * t.2 ^ 2) := by
      simp only [ninthPairProduct, Nat.cast_mul]
      ring
    _ < (t.1 : ℝ) * N := mul_lt_mul_of_pos_left hs haR
    _ < u * N := mul_lt_mul_of_pos_right hau hNR
    _ = _ := by ring

theorem ninthProductSupport_balanced {N m : ℕ} (hN : 512 ≤ N)
    (hm : m ∈ ninthProductSupport N) :
    (N : ℝ) ^ ninthProfileK2 ≤ m ∧
      (m : ℝ) ≤ (N : ℝ) ^ (1 - ninthProfileK2) := by
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hm
  obtain ⟨ha, hb, _, hwa, _, _, _⟩ :=
    mem_lowerPairs_source.mp (mem_filter.mp ht).1
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  constructor
  · have hb1 : (1 : ℝ) ≤ t.2 := by exact_mod_cast hb.one_lt.le
    calc
      (N : ℝ) ^ ninthProfileK2 ≤ t.1 := hwa
      _ ≤ (t.1 : ℝ) * t.2 :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hb1
      _ = _ := by simp only [ninthPairProduct, Nat.cast_mul]
  · have hp := ninthPair_product_sq_lt ht
    have he : (N : ℝ) * ninthProfileU N ≤
        ((N : ℝ) ^ (1 - ninthProfileK2)) ^ 2 := by
      calc
        (N : ℝ) * ninthProfileU N =
            (N : ℝ) ^ (1 + ninthProfileSigma) := by
          rw [Real.rpow_add hNR, Real.rpow_one]
          rfl
        _ ≤ (N : ℝ) ^ ((1 - ninthProfileK2) * 2) :=
          Real.rpow_le_rpow_of_exponent_le hN1
            (by norm_num [ninthProfileK2, ninthProfileSigma, ninthProfileK1])
        _ = ((N : ℝ) ^ (1 - ninthProfileK2)) ^ 2 := by
          rw [Real.rpow_mul hNR.le]
          norm_num
    have hpos := Real.rpow_nonneg hNR.le (1 - ninthProfileK2)
    nlinarith

theorem ninthPair_profile_interval {N : ℕ} {w u : ℝ} {t : ℕ × ℕ}
    (ht : t ∈ ninthPairs N w u) :
    ninthProfileLower u ≤ ninthProfileUpper N (ninthPairProduct t) ∧
      (ninthPairProduct t : ℝ) * ninthProfileUpper N (ninthPairProduct t) ≤ N := by
  obtain ⟨ha, _, _, _, hub, _, hsize⟩ :=
    mem_lowerPairs_source.mp (mem_filter.mp ht).1
  have hm : (0 : ℝ) < ninthPairProduct t := by
    exact_mod_cast ninthPair_product_pos ht
  have hs : (ninthPairProduct t : ℝ) * t.2 < N := by
    have h := (lower_pair_size_iff ha.pos).mpr hsize
    have h' : ninthPairProduct t * t.2 < N := by
      simpa only [ninthPairProduct, pow_two, mul_assoc] using h
    exact_mod_cast h'
  have hml : (ninthPairProduct t : ℝ) * ninthProfileLower u < N :=
    (mul_lt_mul_of_pos_left ((ninthProfileLower_lt u).trans_le hub) hm).trans hs
  have hi : (ninthPairProduct t : ℤ) * ((⌈u⌉ : ℤ) - 1) < (N : ℤ) := by
    unfold ninthProfileLower at hml
    exact_mod_cast hml
  have hi' : (ninthPairProduct t : ℤ) * ((⌈u⌉ : ℤ) - 1) ≤ (N : ℤ) - 1 := by
    omega
  have hr : (ninthPairProduct t : ℝ) * ninthProfileLower u ≤ (N : ℝ) - 1 := by
    unfold ninthProfileLower
    exact_mod_cast hi'
  constructor
  · apply (le_div_iff₀ hm).mpr
    simpa only [mul_comm] using hr
  · have heq : (ninthPairProduct t : ℝ) *
        ninthProfileUpper N (ninthPairProduct t) = (N : ℝ) - 1 := by
      unfold ninthProfileUpper
      field_simp
    linarith

theorem ninthProductSupport_geometry {N : ℕ} (hN : 512 ≤ N)
    (m : ℕ) (hm : m ∈ ninthProductSupport N) :
    (N : ℝ) ^ ninthProfileK2 ≤ m ∧
      (m : ℝ) ≤ (N : ℝ) ^ (1 - ninthProfileK2) ∧
      2 ≤ ninthProfileLower (ninthProfileU N) ∧
      ninthProfileLower (ninthProfileU N) ≤ ninthProfileUpper N m ∧
      (m : ℝ) * ninthProfileUpper N m ≤ N := by
  obtain ⟨hlo, hhi⟩ := ninthProductSupport_balanced hN hm
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hm
  exact ⟨hlo, hhi, ninth_fixed_lower_ge_two hN, ninthPair_profile_interval ht⟩

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourthRowMotherCarriers

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def fourthRowMotherPrefixCarrier (N d : ℕ) (l : List ℕ) : Finset ℕ :=
  sourceSieveCarrier N (d * l.prod) (d * (l.take (l.length - 2)).prod * N)
    (l.getD (l.length - 2) 0)

noncomputable def fourthRowMotherSingle (N d M : ℕ) (a u : ℝ) : ℝ :=
  ∑ p ∈ primeWindow M a u, (sourceSieveCount N (d * p) (d * N) a : ℝ)

noncomputable def fourthRowMotherPair (N d M : ℕ) (a u v w : ℝ) : ℝ :=
  ∑ q ∈ primeWindow M v w, ∑ p ∈ primeWindow M a u,
    if p < q then (sourceSieveCount N (d * p * q) (d * N) a : ℝ) else 0

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourthRowMotherPairTriple

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

theorem fourthRowMother_fixed_carrier (N d k M : ℕ) (a : ℝ) (hdM : d ∣ M) :
    (sieveCarrier N d M a).filter (fun ell => k ∣ (N - ell) / d) =
      sourceSieveCarrier N (d * k) M a := by
  ext ell
  simp only [sieveCarrier, sourceSieveCarrier, mem_filter]
  constructor
  · rintro ⟨⟨hr, hp, hd, hs⟩, hk⟩
    exact ⟨hr, hp, (Nat.dvd_div_iff_mul_dvd hd).mp hk,
      (sifted_quotient_iff hd (fun _ _ hq _ => hq.of_dvd_right hdM)).mp hs⟩
  · rintro ⟨hr, hp, hdk, hs⟩
    have hd : d ∣ N - ell := (dvd_mul_right d k).trans hdk
    exact ⟨⟨hr, hp, hd,
      (sifted_quotient_iff hd (fun _ _ hq _ => hq.of_dvd_right hdM)).mpr hs⟩,
      (Nat.dvd_div_iff_mul_dvd hd).mpr hdk⟩

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingRawTransport

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

open MathlibNt.SieveTheory.SingularSeries

theorem reboxing_raw_repeated_fibre_le {N d : ℕ} {η z w : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hd : 0 < d) (hdN : d ≤ N)
    (hη : 0 < η) (hz : (N : ℝ) ^ η ≤ z) :
    (∑ p ∈ (primeWindow N z w).filter (fun p => p ∣ d),
      (sourceSieveCount N (d * p) ((d * p) * N) p : ℝ)) ≤
        (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ η) * (1 / η) := by
  let P := (primeWindow N z w).filter (fun p => p ∣ d)
  have hY : 0 < (N : ℝ) ^ η := rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hsub : P ⊆ largePrimeDivisors d ((N : ℝ) ^ η) := by
    intro p hp
    obtain ⟨hp, hpd⟩ := mem_filter.mp hp
    have hwin := mem_primeWindow.mp hp
    exact mem_largePrimeDivisors.mpr ⟨hwin.1, hpd, hd.ne', hz.trans hwin.2.2.1⟩
  have hcard : (P.card : ℝ) ≤ 1 / η := by
    have hc : (P.card : ℝ) ≤ (largePrimeDivisors d ((N : ℝ) ^ η)).card := by
      exact_mod_cast card_le_card hsub
    exact hc.trans (largePrimeDivisors_card_le_inv (show 1 < N by omega) hd hdN hη)
  calc
    _ ≤ ∑ _p ∈ P, (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ η) := by
      apply sum_le_sum
      intro p hp
      have hwin := mem_primeWindow.mp (mem_filter.mp hp).1
      have hc : (sourceSieveCount N (d * p) ((d * p) * N) p : ℝ) ≤ (N / (d * p) : ℕ) := by
        have hi := s3_source_count_le_positive_multiples hN he (d * p) ((d * p) * N) p
        unfold sourceSieveCount at hi ⊢
        push_cast
        exact_mod_cast hi
      refine hc.trans (Nat.cast_div_le.trans ?_)
      rw [Nat.cast_mul]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg N) (mul_pos hd0 hY)
        (mul_le_mul_of_nonneg_left (hz.trans hwin.2.2.1) hd0.le)
    _ = (P.card : ℝ) * ((N : ℝ) / ((d : ℝ) * (N : ℝ) ^ η)) := by simp
    _ ≤ _ := by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hcard (by positivity :
        0 ≤ (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ η))

noncomputable def reboxingRawPrimeSum {i : ℕ} (selected : Bool) (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) : ℝ :=
  ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
    ∑ p ∈ primeWindow (if selected then d * N else N)
        (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
      (sourceSieveCount N (d * p) ((d * p) * N) p : ℝ)

theorem reboxingRawPrimeSum_difference_le_mass {i k N : ℕ} {δ Δ s t : ℝ}
    {V : Fin i → ℝ} (hN : 4 ≤ N) (he : Even N)
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hb : wuSourceBox k δ N i Δ V)
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) :
    let W := convolutionWuWindows N Δ V
    let η := wuLocalExponent k δ / 10
    0 ≤ reboxingRawPrimeSum false N δ s t W - reboxingRawPrimeSum true N δ s t W ∧
      reboxingRawPrimeSum false N δ s t W - reboxingRawPrimeSum true N δ s t W ≤
        ((N : ℝ) / (η * (N : ℝ) ^ η)) * boxConvolutionReciprocalMass W := by
  dsimp only
  unfold reboxingRawPrimeSum
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub, primeWindow_modulus_sum_difference]
  constructor
  · exact sum_nonneg (fun d _ => mul_nonneg (Nat.cast_nonneg _)
      (sum_nonneg (fun p _ => by unfold sourceSieveCount; positivity)))
  · unfold boxConvolutionReciprocalMass
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    have hd' := wu_buchstab_prime_window_bounds (show 2 ≤ N by omega)
      hδ hδhi hb hs hst ht hd
    have hη : 0 < wuLocalExponent k δ / 10 :=
      div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
    have hf := reboxing_raw_repeated_fibre_le (w := wuLocalCutoff N δ d s)
      hN he hd'.1 hd'.2.1 hη hd'.2.2.2.1
    have hm := mul_le_mul_of_nonneg_left hf
      (Nat.cast_nonneg (convolutionCoeff (convolutionWuWindows N Δ V) d) : (0 : ℝ) ≤ _)
    convert hm using 1
    ring

theorem wu_raw_prime_transport_relative (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        let W := convolutionWuWindows N Δ V
        0 ≤ reboxingRawPrimeSum false N δ s t W - reboxingRawPrimeSum true N δ s t W ∧
          reboxingRawPrimeSum false N δ s t W - reboxingRawPrimeSum true N δ s t W ≤
            ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) W := by
  let η := wuLocalExponent k δ / 10
  have hη : 0 < η := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  have hU := liuUniversalProduct_pos
  have hbudget := box_eventually_log_power_budget 2
    (show 0 < 1 / (2 * ε * liuUniversalProduct * η) by positivity) hη
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (4 : ℕ), hbudget] with N hN hpay
  intro he i Δ V hb s t hs hst ht
  dsimp only
  let W := convolutionWuWindows N Δ V
  let Q := (N : ℝ) ^ (1 / 2 - δ)
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos hNr
  have hQN : Q ≤ N := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hNr.le
      (show 1 / 2 - δ ≤ 1 by linarith)
  have hsupport : ∀ d ∈ boxConvolutionSupport W, 0 < d ∧ 1 < Q / d ∧ Q / d ≤ N := by
    intro d hd
    have hd' := wu_buchstab_prime_window_bounds (show 2 ≤ N by omega)
      hδ hδhi hb hs hst ht hd
    refine ⟨hd'.1, hd'.2.2.1, ?_⟩
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd'.1
    exact (div_le_self (rpow_nonneg (Nat.cast_nonneg N) _) hd1).trans hQN
  have hθ := boxTheta_lower_of_support W hN
    (fun d hd => (hsupport d hd).1) (fun d hd => (hsupport d hd).2)
  have hf := reboxingRawPrimeSum_difference_le_mass hN he hδ hδhi hb hs hst ht
  refine ⟨hf.1, hf.2.trans ?_⟩
  have hmass : 0 ≤ boxConvolutionReciprocalMass W :=
    sum_nonneg (fun d _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg d))
  have hcoef : (N : ℝ) / (η * (N : ℝ) ^ η) ≤
      ε * (2 * liuUniversalProduct * (N : ℝ) / log N ^ 2) := by
    calc
      _ ≤ (N : ℝ) / (η * ((1 / (2 * ε * liuUniversalProduct * η)) * log (N : ℝ) ^ 2)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity)
          (mul_le_mul_of_nonneg_left hpay hη.le)
      _ = _ := by field_simp
  calc
    _ ≤ (ε * (2 * liuUniversalProduct * (N : ℝ) / log N ^ 2)) *
        boxConvolutionReciprocalMass W := mul_le_mul_of_nonneg_right hcoef hmass
    _ = ε * ((2 * liuUniversalProduct * (N : ℝ) / log N ^ 2) *
        boxConvolutionReciprocalMass W) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hθ hε.le

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingRawUpper

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

theorem reboxing_source_count_prime_modulus_eq (N d : ℕ) {p : ℕ} (hp : p.Prime) :
    sourceSieveCount N (d * p) ((d * p) * N) p =
      sourceSieveCount N (d * p) (d * N) p := by
  have hprod : ordinarySievePrimeProduct ((d * p) * N) p =
      ordinarySievePrimeProduct (d * N) p := by
    unfold ordinarySievePrimeProduct
    rw [show (d * p) * N = p * (d * N) by ring,
      primeWindow_mul_of_prime_above (d * N) hp le_rfl]
  have hc : sourceSieveCarrier N (d * p) ((d * p) * N) p =
      sourceSieveCarrier N (d * p) (d * N) p := by
    ext n
    simp only [sourceSieveCarrier, mem_filter, sifted_iff_product_coprime, hprod]
  exact congrArg (fun S : Finset ℕ => (S.card : ℤ)) hc

theorem reboxingRawPrimeSum_le_blocks_add_R1 {i k N : ℕ} {δ Δ s t : ℝ}
    {V : Fin i → ℝ} (hN : 4 ≤ N)
    (hb : wuSourceBox k δ N i Δ V) (ht : 0 < t) (r : ℕ) :
    reboxingRawPrimeSum true N δ s t (convolutionWuWindows N Δ V) ≤
      reboxingGeometricRaw N δ Δ V t r + reboxingR1 N δ Δ V s t r := by
  let W := convolutionWuWindows N Δ V
  let Q := (N : ℝ) ^ (1 / 2 - δ)
  let q := Q / (∏ l, V l)
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hΔ : 1 < Δ := by
    have hL := log_pos hNreal
    have hpow := rpow_pos_of_pos hL (-4 : ℝ)
    linarith [hb.2.1]
  have hV : ∀ j, 0 < V j := fun j =>
    (rpow_pos_of_pos (by linarith : (0 : ℝ) < N) _).trans_le (hb.2.2.2.2.1 j)
  have hQ : 0 < Q := rpow_pos_of_pos (by linarith) _
  have hq : 0 < q := div_pos hQ (prod_pos (fun j _ => hV j))
  have hpart := reboxingAlpha_convolution_sum_partition (t := t) hq hΔ N r W
    (fun d p => (sourceSieveCount N (d * p) ((d * p) * N) p : ℝ))
  change _ = reboxingGeometricRaw N δ Δ V t r at hpart
  rw [← hpart]
  unfold reboxingRawPrimeSum reboxingR1 reboxingBoundaryCount
  simp only [ite_true, W, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  let A := primeWindow N (reboxingAlpha q Δ t 0) (reboxingAlpha q Δ t r)
  let B := primeWindow N (reboxingAlpha q Δ t r) (wuLocalCutoff N δ d s)
  let S := primeWindow (d * N) (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s)
  let F : ℕ → ℝ := fun p => sourceSieveCount N (d * p) ((d * p) * N) p
  have hlo := (reboxing_support_cutoff_bounds hQ.le (by linarith : 0 < Δ) hV ht hd).1
  have hsub : S ⊆ A ∪ B := by
    intro p hp
    obtain ⟨hpp, hpc, hpl, hpu⟩ := mem_primeWindow.mp hp
    have hpN := (Nat.coprime_mul_iff_right.mp hpc).2
    have hlow : reboxingAlpha q Δ t 0 ≤ (p : ℝ) := by
      rw [reboxingAlpha_zero]
      exact hlo.trans hpl
    by_cases hc : (p : ℝ) < reboxingAlpha q Δ t r
    · exact mem_union_left _ (mem_primeWindow.mpr ⟨hpp, hpN, hlow, hc⟩)
    · exact mem_union_right _ (mem_primeWindow.mpr ⟨hpp, hpN, le_of_not_gt hc, hpu⟩)
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    have h1 := (mem_primeWindow.mp hp).2.2.2
    have h2 := (mem_primeWindow.mp hp').2.2.1
    linarith
  have hsum : (∑ p ∈ S, F p) ≤ (∑ p ∈ A, F p) + ∑ p ∈ B, F p := by
    rw [← Finset.sum_union hdis]
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p _ _
    dsimp [F]
    simp only [sourceSieveCount, Int.cast_natCast]
    positivity
  have hBsum : (∑ p ∈ B, F p) =
      ∑ p ∈ B, (sourceSieveCount N (d * p) (d * N) p : ℝ) := by
    apply Finset.sum_congr rfl
    intro p hp
    change (sourceSieveCount N (d * p) ((d * p) * N) p : ℝ) = _
    rw [reboxing_source_count_prime_modulus_eq N d (mem_primeWindow.mp hp).1]
  rw [hBsum] at hsum
  exact hsum

theorem reboxingRawPrimeSum_upper_geometric (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      let q := (N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)
      ∃ r : ℕ, reboxingAlpha q Δ t r ≤ q ^ (1 / s) ∧
        q ^ (1 / s) < reboxingAlpha q Δ t (r + 1) ∧
        reboxingRawPrimeSum true N δ s t (convolutionWuWindows N Δ V) ≤
          reboxingGeometricMain true k N0 N δ Δ V t r
            (fun j => reboxingS1 q Δ t (j + 1)) +
          ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T1, hT14, hupper⟩ := reboxingGeometricRaw_upper_s1 k hδ hδhi (half_pos hε)
  obtain ⟨T2, hR1⟩ := reboxingR1_relative k hδ hδhi (half_pos hε)
  refine ⟨max T1 T2, hT14.trans (le_max_left _ _), ?_⟩
  intro N0 hN0 N hN he i Δ V hb s t hs hst ht
  have h1 : T1 ≤ N0 := (le_max_left _ _).trans hN0
  have h2 : T2 ≤ N := (le_max_right _ _).trans (hN0.trans hN)
  have hN4 : 4 ≤ N := hT14.trans (h1.trans hN)
  obtain ⟨r, hrlo, hrhi, hmain⟩ := hupper N0 h1 N hN he i Δ V hb s t hs hst ht
  refine ⟨r, hrlo, hrhi, ?_⟩
  have hfinite := reboxingRawPrimeSum_le_blocks_add_R1 (s := s) hN4 hb
    (show 0 < t by linarith) r
  have herror := (hR1 N h2 he i Δ V hb s t hs hst ht r ⟨hrlo, hrhi⟩).2
  linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourthRowMotherBandLabels

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

theorem fourthRowMother_low_band_card (s : Finset ℕ) (χ : ℕ → ℕ) :
    (s.filter (fun p => χ p ≤ 1)).card =
      fourthRowMotherColourCount s χ 0 + fourthRowMotherColourCount s χ 1 := by
  have he : s.filter (fun p => χ p ≤ 1) =
      s.filter (fun p => χ p = 0) ∪ s.filter (fun p => χ p = 1) := by
    ext p
    simp only [mem_filter, mem_union]
    have he : χ p ≤ 1 ↔ χ p = 0 ∨ χ p = 1 := by omega
    rw [he, and_or_left]
  rw [he, card_union_of_disjoint]
  · rfl
  · apply disjoint_left.mpr
    intro p hp hq
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    omega

noncomputable def fourthRowMotherLowPairs (s : Finset ℕ) (χ : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  ((s.filter fun p => χ p ≤ 1) ×ˢ (s.filter fun p => χ p ≤ 1)).filter fun p => p.1 < p.2

theorem fourthRowMother_low_pairs_card (s : Finset ℕ) (χ : ℕ → ℕ) :
    (fourthRowMotherLowPairs s χ).card =
      (fourthRowMotherColourCount s χ 0 + fourthRowMotherColourCount s χ 1).choose 2 := by
  rw [fourthRowMotherLowPairs, card_product_filter_lt, fourthRowMother_low_band_card]

noncomputable def fourthRowMotherCrossPairs (s : Finset ℕ) (χ : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (s.filter fun p => χ p = 0) ×ˢ (s.filter fun p => χ p = 2)

theorem fourthRowMother_cross_pairs_card (s : Finset ℕ) (χ : ℕ → ℕ) :
    (fourthRowMotherCrossPairs s χ).card =
      fourthRowMotherColourCount s χ 0 * fourthRowMotherColourCount s χ 2 :=
  card_product _ _

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Gamma16IntegralIntegrability

namespace Wu2008DoubleSieve

open Set Real MeasureTheory LiLiuPrereqBuchstab

open scoped Interval

private theorem wu815_moving_continuous {X : Type*} [TopologicalSpace X]
    {f : X → ℝ → ℝ} {l h : X → ℝ}
    (hf : Continuous f.uncurry) (hl : Continuous l) (hh : Continuous h) :
    Continuous (fun x => ∫ v in l x..h x, f x v) := by
  have hhi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) hf hh
  have hlo := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) hf hl
  convert hhi.sub hlo using 1
  ext x
  exact (intervalIntegral.integral_interval_sub_left
    ((hf.uncurry_left x).intervalIntegrable 0 (h x))
    ((hf.uncurry_left x).intervalIntegrable 0 (l x))).symm

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Gamma16Profiles

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

abbrev Gamma16Profile := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ

def gamma16Cofactor (c : Gamma16Profile) : ℕ :=
  c.1 * c.2.2.2.2 * c.2.2.2.1 * c.2.2.1 * c.2.1

end Wu2008DoubleSieve

end

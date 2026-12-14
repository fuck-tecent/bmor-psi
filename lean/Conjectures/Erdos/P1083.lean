import Mathlib
import Conjectures.Erdos.P1083.Part117

/-
Erdős 1083. The logarithmic distance exponent in each fixed dimension at least three.

The geometric theorem is due to OpenAI, The higher-dimensional Erdős
distinct-distances conjecture. The two estimates used below are due to
that work and the classical grid construction. Here we pass to the
attained minimum over finite sets, then squeeze the logarithmic ratio.

Notices for the accompanying proof files

distinct-distances-lean4
Copyright 2026 Yao Xu
https://github.com/cadamcat/distinct-distances-lean4
Revision 1a5c79b9834ff8f4563ef94fa8046261aa8fddaf

That project includes definitions and a theorem statement from Google
DeepMind's Formal Conjectures. We retain the definitions of distanceSet
and distinctDistances, from FormalConjecturesForMathlib/Geometry/Metric.lean.
Copyright 2025 The Formal Conjectures Authors
https://github.com/google-deepmind/formal-conjectures
Revision 660712921cf75e22b926536e8430cb613517e3ff

The algebraic and geometric tools include portions of OpenAI's mathematics library.
https://github.com/openai/math
Revision adc7f1241b42e322a6451854ab7e4b4c146bf78a

These sources are licensed under the Apache License, Version 2.0.
See the repository LICENSE and https://www.apache.org/licenses/LICENSE-2.0
This adaptation selects the needed results, reorganizes the dependency graph
and modifies the proofs and instances to work with version 4.36.0.
The passage from estimates to the frozen limit is specific to this solution.
-/

open Filter

theorem Conjectures.Erdos.P1083 : (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
open scoped Topology in
∀ d : ℕ, 3 ≤ d →
  let f (n : ℕ) := sInf {k : ℕ | ∃ A : Finset (EuclideanSpace ℝ (Fin d)), A.card=n ∧
    (((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).image (fun p => dist p.1 p.2)).card = k};
  Tendsto (fun n : ℕ => Real.log (f n)/Real.log n) atTop (𝓝 ((2 : ℝ)/d))
) := by
  have bounds := DistinctDistances.jsp_000900
  intro d hd
  obtain ⟨c, C, hc, hC, hl, hu⟩ := bounds d hd
  let r : ℝ := 2 / (d : ℝ)
  let values (n : ℕ) := {k : ℕ | ∃ A : Finset (EuclideanSpace ℝ (Fin d)),
    A.card = n ∧ distinctDistances A = k}
  let f (n : ℕ) := sInf (values n)
  have same (A : Finset (EuclideanSpace ℝ (Fin d))) :
      letI := Classical.propDecidable;
      (((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).image (fun p => dist p.1 p.2)).card =
        distinctDistances A := by
    unfold distinctDistances distanceSet
    congr 2
    ext p
    simp [and_assoc]
  simp only [same]
  have ltend : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have endpoint (x : ℝ) :
      Tendsto (fun n : ℕ => Real.log x / Real.log n + r) atTop (nhds r) := by
    simpa using (tendsto_const_nhds (x := Real.log x)).div_atTop ltend |>.add_const r
  have both : ∀ᶠ n : ℕ in atTop,
      Real.log c / Real.log n + r ≤ Real.log (f n) / Real.log n ∧
      Real.log (f n) / Real.log n ≤ Real.log C / Real.log n + r := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨P, hPn, hPu⟩ := hu n hn
    have hv : distinctDistances P ∈ values n := ⟨P, hPn, rfl⟩
    have hmin : f n ∈ values n := Nat.sInf_mem ⟨_, hv⟩
    obtain ⟨Q,hQn,hQ⟩ := hmin
    have lo : c * (n : ℝ) ^ r ≤ (f n : ℝ) := by
      rw [← hQ, ← hQn]
      exact hl Q (hQn.symm ▸ hn)
    have hi : (f n : ℝ) ≤ C * (n : ℝ) ^ r :=
      le_trans (Nat.cast_le.mpr (Nat.sInf_le hv)) hPu
    have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n from hn)
    have hn0 : 0 < (n : ℝ) := by linarith
    have hlog := Real.log_pos hn1
    have hp := Real.rpow_pos_of_pos hn0 r
    have hp' := mul_pos hc hp
    have formula (y : ℝ) (hy : 0 < y) :
        Real.log y / Real.log n + r = Real.log (y * (n : ℝ) ^ r) / Real.log n := by
      rw [Real.log_mul hy.ne' hp.ne', Real.log_rpow hn0, add_div, mul_div_cancel_right₀ _ hlog.ne']
    rw [formula c hc, formula C hC]
    exact ⟨div_le_div_of_nonneg_right (Real.log_le_log hp' lo) hlog.le,
      div_le_div_of_nonneg_right (Real.log_le_log (hp'.trans_le lo) hi) hlog.le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (endpoint c) (endpoint C)
    (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)

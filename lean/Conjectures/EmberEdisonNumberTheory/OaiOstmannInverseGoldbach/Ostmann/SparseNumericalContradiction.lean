import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.UniformPhaseGrid
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseCoverageContradiction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLaplaceDensity
import Mathlib.Analysis.Calculus.LogDeriv

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PeriodicLinearPhase.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem stdAddChar_eq_realPhase {q : ℕ} [NeZero q] (u : ZMod q) :
    ZMod.stdAddChar u = realAdditivePhase ((u.val : ℝ) / q) := by
  calc
    _ = ZMod.stdAddChar ((u.val : ℕ) : ZMod q) := by rw [ZMod.natCast_zmod_val]
    _ = Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) / q) := by
      rw [← Int.cast_natCast, ZMod.stdAddChar_coe]
      push_cast
      rfl
    _ = _ := by
      unfold realAdditivePhase
      congr 1
      push_cast
      ring

theorem stdAddChar_mul_natCast {q : ℕ} [NeZero q] (u : ZMod q) (n : ℕ) :
    ZMod.stdAddChar (u * (n : ZMod q)) = ZMod.stdAddChar u ^ n := by
  induction n with
  | zero => simp [AddChar.map_zero_eq_one]
  | succ n ih => simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one,
      AddChar.map_add_eq_mul, ih, pow_succ]

theorem periodic_linear_phase_expansion (q : ℕ) [NeZero q]
    (f : ZMod q → ℂ) (α : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, f (n : ZMod q) * realAdditivePhase α ^ n) =
      ∑ u : ZMod q, additiveFourier f u *
        ∑ n ∈ Finset.range N, realAdditivePhase (α + (u.val : ℝ) / q) ^ n := by
  simp_rw [additiveFourier_inversion f, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [stdAddChar_mul_natCast, stdAddChar_eq_realPhase, realAdditivePhase_add, mul_pow]
  ring

theorem periodic_linear_phase_sum_bound (q : ℕ) [NeZero q]
    (f : ZMod q → ℂ) (A α : ℝ) (hA : 0 ≤ A)
    (hf : ∀ u, ‖additiveFourier f u‖ ≤ A) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, f (n : ZMod q) * realAdditivePhase α ^ n‖ ≤
      2 * A * ((N : ℝ) + q * (1 + Real.log q)) := by
  rw [periodic_linear_phase_expansion]
  have hgrid : (∑ u : ZMod q, ‖∑ n ∈ Finset.range N,
      realAdditivePhase (α + (u.val : ℝ) / q) ^ n‖) ≤
        2 * ((N : ℝ) + q * (1 + Real.log q)) := by
    have he := (ZMod.finEquiv q).toEquiv.sum_comp (fun u =>
      ‖∑ n ∈ Finset.range N, realAdditivePhase (α + (u.val : ℝ) / q) ^ n‖)
    have heq (i : Fin q) : ((ZMod.finEquiv q).toEquiv i).val = i.val := by
      cases q with
      | zero => exact Fin.elim0 i
      | succ q => rfl
    simp_rw [heq] at he
    exact he.symm.trans_le (uniform_phase_grid_bound q α N)
  calc
    _ ≤ ∑ u : ZMod q, ‖additiveFourier f u *
        ∑ n ∈ Finset.range N, realAdditivePhase (α + (u.val : ℝ) / q) ^ n‖ := norm_sum_le _ _
    _ ≤ ∑ u : ZMod q, A * ‖∑ n ∈ Finset.range N,
        realAdditivePhase (α + (u.val : ℝ) / q) ^ n‖ := by
      apply Finset.sum_le_sum
      intro u hu
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hf u) (norm_nonneg _)
    _ = A * (∑ u : ZMod q, ‖∑ n ∈ Finset.range N,
        realAdditivePhase (α + (u.val : ℝ) / q) ^ n‖) := (Finset.mul_sum _ _ _).symm
    _ ≤ A * (2 * ((N : ℝ) + q * (1 + Real.log q))) :=
      mul_le_mul_of_nonneg_left hgrid hA
    _ = _ := by ring

theorem weighted_periodic_linear_phase_bound (q : ℕ) [NeZero q]
    (f : ZMod q → ℂ) (A α : ℝ) (hA : 0 ≤ A)
    (hf : ∀ u, ‖additiveFourier f u‖ ≤ A) (w : ℕ → ℂ) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, w n * (f (n : ZMod q) * realAdditivePhase α ^ n)‖ ≤
      discreteVariation w N * (2 * A * ((N : ℝ) + q * (1 + Real.log q))) := by
  apply weighted_sum_le_variation
  intro n hn
  apply (periodic_linear_phase_sum_bound q f A α hA hf n).trans
  have hnn : (n : ℝ) ≤ N := by exact_mod_cast hn
  exact mul_le_mul_of_nonneg_left (add_le_add_left hnn _) (by positivity)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PrimeCRTFourier.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

noncomputable def primeCRTFunction (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime)
    (hc : ps.Pairwise Nat.Coprime) (F : ∀ p : ℕ, ZMod p → ℂ) : ZMod ps.prod → ℂ := by
  cases ps with
  | nil => exact fun _ => 1
  | cons p ps =>
    have hp' : ∀ q ∈ ps, q.Prime := fun q hq => hp q (List.mem_cons_of_mem p hq)
    have hcp := List.pairwise_cons.mp hc
    let e := ZMod.chineseRemainder (Nat.coprime_list_prod_right_iff.mpr hcp.1)
    exact fun x => F p (e x).1 * primeCRTFunction ps hp' hcp.2 F (e x).2

theorem primeCRTFunction_intCast (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime)
    (hc : ps.Pairwise Nat.Coprime) (F : ∀ p : ℕ, ZMod p → ℂ) (n : ℤ) :
    primeCRTFunction ps hp hc F (n : ZMod ps.prod) = (ps.map fun p => F p (n : ZMod p)).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp' : ∀ q ∈ ps, q.Prime := fun q hq => hp q (List.mem_cons_of_mem p hq)
    have hcp := List.pairwise_cons.mp hc
    change F p ((ZMod.chineseRemainder (Nat.coprime_list_prod_right_iff.mpr hcp.1))
      (n : ZMod (p * ps.prod))).1 * primeCRTFunction ps hp' hcp.2 F
        ((ZMod.chineseRemainder (Nat.coprime_list_prod_right_iff.mpr hcp.1))
          (n : ZMod (p * ps.prod))).2 = _
    rw [map_intCast]
    change F p (n : ZMod p) * primeCRTFunction ps hp' hcp.2 F (n : ZMod ps.prod) = _
    rw [ih hp' hcp.2]
    rfl

theorem primeCRTFunction_coefficient_le (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime)
    (hc : ps.Pairwise Nat.Coprime) (F : ∀ p : ℕ, ZMod p → ℂ) (A : ℕ → ℝ)
    (hA : ∀ p ∈ ps, 0 ≤ A p)
    (hF : ∀ p (h : p ∈ ps), ∀ u : ZMod p, ‖@additiveFourier p ⟨(hp p h).ne_zero⟩ (F p) u‖ ≤ A p) :
    let : NeZero ps.prod := ⟨(prime_list_prod_pos ps hp).ne'⟩
    ∀ u, ‖additiveFourier (primeCRTFunction ps hp hc F) u‖ ≤ (ps.map A).prod := by
  induction ps with
  | nil =>
    intro _ u
    change ZMod 1 at u
    change ‖additiveFourier (fun _ : ZMod 1 => (1 : ℂ)) u‖ ≤ 1
    simp [additiveFourier_apply]
  | cons p ps ih =>
    have hp' : ∀ q ∈ ps, q.Prime := fun q hq => hp q (List.mem_cons_of_mem p hq)
    have hcp := List.pairwise_cons.mp hc
    let : NeZero p := ⟨(hp p List.mem_cons_self).ne_zero⟩
    let : NeZero ps.prod := ⟨(prime_list_prod_pos ps hp').ne'⟩
    intro _ u
    change ZMod (p * ps.prod) at u
    change ‖additiveFourier (fun x : ZMod (p * ps.prod) =>
      F p ((ZMod.chineseRemainder (Nat.coprime_list_prod_right_iff.mpr hcp.1)) x).1 *
      primeCRTFunction ps hp' hcp.2 F
        ((ZMod.chineseRemainder (Nat.coprime_list_prod_right_iff.mpr hcp.1)) x).2) u‖ ≤ _
    rw [additiveFourier_crt (m := p) (n := ps.prod), norm_mul]
    exact mul_le_mul (hF p List.mem_cons_self _)
      (ih hp' hcp.2 (fun q hq => hA q (List.mem_cons_of_mem p hq))
        (fun q hq => hF q (List.mem_cons_of_mem p hq)) _)
      (norm_nonneg _) (hA p List.mem_cons_self)

theorem weighted_periodic_linear_long_bound (q : ℕ) [NeZero q]
    (f : ZMod q → ℂ) (A α : ℝ) (hA : 0 ≤ A)
    (hf : ∀ u, ‖additiveFourier f u‖ ≤ A) (w : ℕ → ℂ) (N : ℕ)
    (hN : (q : ℝ) * (1 + Real.log q) ≤ N) :
    ‖∑ n ∈ Finset.range N, w n * (f (n : ZMod q) * realAdditivePhase α ^ n)‖ ≤
      discreteVariation w N * (4 * A * N) := by
  apply (weighted_periodic_linear_phase_bound q f A α hA hf w N).trans
  apply mul_le_mul_of_nonneg_left _ (by
    unfold discreteVariation
    positivity)
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterLogDerivativePole.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped Topology

theorem PrimitiveComplexCharacter.logDeriv_local_split (χ : PrimitiveComplexCharacter)
    (z : ℂ) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ g z ≠ 0 ∧
      logDeriv χ.L =ᶠ[𝓝[≠] z] fun w =>
        (analyticOrderNatAt χ.L z : ℂ) / (w - z) + logDeriv g w := by
  obtain ⟨g, hg, hgne, he⟩ := (χ.L_analytic z).analyticOrderAt_ne_top.mp (χ.L_order_ne_top z)
  have he' : χ.L =ᶠ[𝓝 z] fun w => (w - z) ^ analyticOrderNatAt χ.L z * g w := by
    simpa only [smul_eq_mul] using he
  have hlog := logDeriv_congr_nhds he'
  refine ⟨g, hg, hgne, ?_⟩
  filter_upwards [hlog.filter_mono nhdsWithin_le_nhds,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually_ne hgne).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with w hw hgw hgnw hwz
  have hnz : w - z ≠ 0 := sub_ne_zero.mpr hwz
  rw [hw, logDeriv_fun_mul (f := fun u : ℂ => (u - z) ^ analyticOrderNatAt χ.L z)
    (g := g) w (pow_ne_zero _ hnz) hgnw
    ((differentiableAt_id.sub_const z).pow _) hgw.differentiableAt]
  have hp : logDeriv (fun u : ℂ => (u - z) ^ analyticOrderNatAt χ.L z) w =
      (analyticOrderNatAt χ.L z : ℂ) * logDeriv (fun u : ℂ => u - z) w := by
    simpa only [id_eq] using logDeriv_fun_pow
      (f := fun u : ℂ => u - z) (x := w) (differentiableAt_id.sub_const z)
      (analyticOrderNatAt χ.L z)
  rw [hp]
  simp [logDeriv_apply, div_eq_mul_inv]

theorem PrimitiveComplexCharacter.logDeriv_residue_limit (χ : PrimitiveComplexCharacter)
    (z : ℂ) : Tendsto (fun w => (w - z) * logDeriv χ.L w) (𝓝[≠] z)
      (𝓝 (analyticOrderNatAt χ.L z : ℂ)) := by
  obtain ⟨g, hg, hgne, hsplit⟩ := χ.logDeriv_local_split z
  have hcont : ContinuousAt (logDeriv g) z :=
    hg.deriv.continuousAt.div hg.continuousAt hgne
  have hlim : Tendsto (fun w => (analyticOrderNatAt χ.L z : ℂ) +
      (w - z) * logDeriv g w) (𝓝[≠] z) (𝓝 (analyticOrderNatAt χ.L z : ℂ)) := by
    have hsub : Tendsto (fun w : ℂ => w - z) (𝓝[≠] z) (𝓝 0) := by
      have hh : Tendsto (fun w : ℂ => w - z) (𝓝 z) (𝓝 (z - z)) := tendsto_id.sub_const z
      simpa only [sub_self] using hh.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds.add
      (hsub.mul (hcont.tendsto.mono_left nhdsWithin_le_nhds)))
  apply hlim.congr'
  filter_upwards [hsplit, self_mem_nhdsWithin] with w hw hwz
  rw [hw]
  field_simp [sub_ne_zero.mpr hwz]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseNumericalContradiction.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

 theorem sparse_sieve_numerical_bound (c U X Q D H L R : ℝ)
    (hc : 0 ≤ c) (hU : 0 < U) (hX : 0 < X) (hD : 0 ≤ D)
    (hQ : X / 4 ≤ Q ^ 2) (hDX : D ≤ 3 * X)
    (hb : c * U * X * (Q / 16 * Real.exp (-R)) ^ 2 ≤
      Real.exp L * (2 * U * Real.exp (-(8 / 5) * H)) * D ^ 2) :
    c ≤ 18432 * Real.exp (L - (8 / 5) * H + 2 * R) := by
  have hα : X / 1024 * Real.exp (-(2 * R)) ≤ (Q / 16 * Real.exp (-R)) ^ 2 := by
    have he : Real.exp (-(2 * R)) = Real.exp (-R) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [he]
    have hh := mul_le_mul_of_nonneg_right hQ (sq_nonneg (Real.exp (-R)))
    nlinarith only [hh]
  have hD2 : D ^ 2 ≤ 9 * X ^ 2 := by nlinarith only [hD, hDX, hX]
  have hleft := (mul_le_mul_of_nonneg_left hα (mul_nonneg (mul_nonneg hc hU.le) hX.le)).trans hb
  have hright := mul_le_mul_of_nonneg_left hD2
    (show 0 ≤ Real.exp L * (2 * U * Real.exp (-(8 / 5) * H)) by positivity)
  have hh := hleft.trans hright
  have heq : Real.exp (L - (8 / 5) * H + 2 * R) * Real.exp (-(2 * R)) =
      Real.exp L * Real.exp (-(8 / 5) * H) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  apply (mul_le_mul_iff_left₀ (show 0 < U * X ^ 2 * Real.exp (-(2 * R)) by positivity)).mp
  calc
    _ = 1024 * (c * U * X * (X / 1024 * Real.exp (-(2 * R)))) := by ring
    _ ≤ 1024 * (Real.exp L * (2 * U * Real.exp (-(8 / 5) * H)) * (9 * X ^ 2)) := by
      exact mul_le_mul_of_nonneg_left hh (by norm_num)
    _ = 18432 * U * X ^ 2 * (Real.exp L * Real.exp (-(8 / 5) * H)) := by ring
    _ = 18432 * U * X ^ 2 *
        (Real.exp (L - (8 / 5) * H + 2 * R) * Real.exp (-(2 * R))) := by rw [heq]
    _ = _ := by ring

 theorem sparse_sieve_numerical_impossible (c U X Q D H L : ℝ)
    (hc : 0 < c) (hU : 0 < U) (hX : 0 < X) (hD : 0 ≤ D)
    (hQ : X / 4 ≤ Q ^ 2) (hDX : D ≤ 3 * X) (hH : (17 / 25) * L ≤ H)
    (hmargin : 18432 * Real.exp (L - (8 / 5) * ((17 / 25) * L) +
      2 * L ^ (3 / 4 : ℝ)) < c)
    (hb : c * U * X * (Q / 16 * Real.exp (-(L ^ (3 / 4 : ℝ)))) ^ 2 ≤
      Real.exp L * (2 * U * Real.exp (-(8 / 5) * H)) * D ^ 2) : False := by
  have hh := sparse_sieve_numerical_bound c U X Q D H L (L ^ (3 / 4 : ℝ))
    hc.le hU hX hD hQ hDX hb
  have he : Real.exp (L - (8 / 5) * H + 2 * L ^ (3 / 4 : ℝ)) ≤
      Real.exp (L - (8 / 5) * ((17 / 25) * L) + 2 * L ^ (3 / 4 : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

end Ostmann

end OAI

end

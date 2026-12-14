import Conjectures.EmberEdisonNumberTheory.PrimeGap186Conditional.CharacterAverages

/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors.
Adapted from https://github.com/openai/PrimeGaps186/blob/61340d0b74163003b32756bb16e91d9209a5e330/PrimeGaps186.lean.
-/

private alias gap186AddLeAdd := add_le_add
private alias gap186AddPow := add_pow
private alias gap186IntegralComplexOfReal := integral_complex_ofReal
private alias gap186IntegralOneDivOfPos := integral_one_div_of_pos
private alias gap186MapNeZero := map_ne_zero
private alias gap186MulInvRev := mul_inv_rev
private alias gap186NeZeroOfDvdNeZero := ne_zero_of_dvd_ne_zero
private alias gap186NegApply := neg_apply
private alias gap186PermOfProdEqProd := perm_of_prod_eq_prod
private abbrev gap186Primorial := primorial
private alias gap186SumApply := sum_apply
private alias gap186TendstoRpowAtTop := tendsto_rpow_atTop
private alias gap186TsumSubtype := tsum_subtype

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

namespace PrimeGap186

section
open Set

theorem sum_inv_sq_circle_dist_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → UnitAddCircle) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s → δ ≤ dist (y r) (y s)) (i : ι) :
    (∑ j ∈ Finset.univ.erase i, (dist (y i) (y j) ^ 2)⁻¹) <
      Real.pi ^ 2 / (3 * δ ^ 2) := by
  classical
  have hpair : Pairwise fun j k => δ ≤ dist (y j) (y k) := fun j k hjk => hsep j k hjk
  let J := {j // j ≠ i}
  let f : J → ℝ := fun j => (dist (y i) (y j) ^ 2)⁻¹
  let e : J → ℕ ⊕ ℕ := packingKey y i δ
  let g : ℕ ⊕ ℕ → ℝ := packingMajorant δ
  let S : Finset (ℕ ⊕ ℕ) := Finset.univ.image e
  let project : ℕ ⊕ ℕ → ℕ := Sum.elim id id
  let T : Finset ℕ := insert 0 (S.image project)
  obtain ⟨m, hm⟩ := Finset.exists_notMem T
  have hm_zero : m ≠ 0 := by
    intro hm0
    apply hm
    simp [T, hm0]
  let missing : ℕ ⊕ ℕ := Sum.inl m
  have hmissing : missing ∉ S := by
    intro hmem
    apply hm
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    exact ⟨missing, hmem, by simp [project, missing]⟩
  have hmissing_pos : 0 < g missing := by
    have hm_pos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm_zero
    simp only [g, missing, packingMajorant, Sum.elim_inl]
    positivity
  have hsum_le : (∑ j : J, f j) ≤ ∑ j : J, g (e j) := by
    apply Finset.sum_le_sum
    intro j hj
    exact packingTerm_le_majorant y i hδ hpair j
  have hreindex : (∑ j : J, g (e j)) = ∑ k ∈ S, g k := by
    symm
    exact Finset.sum_image (packingKey_injective y i hδ hpair).injOn
  have hfinite_lt : (∑ k ∈ S, g k) < ∑' k, g k := by
    have hproper : (∑ k ∈ S, g k) < ∑ k ∈ insert missing S, g k := by
      rw [Finset.sum_insert hmissing]
      linarith
    exact hproper.trans_le ((hasSum_packingMajorant δ).summable.sum_le_tsum
      (insert missing S) (by
        intro k hk
        cases k <;>
          simp only [g, packingMajorant, Sum.elim_inl, Sum.elim_inr] <;> positivity))
  calc
    (∑ j ∈ Finset.univ.erase i, (dist (y i) (y j) ^ 2)⁻¹) = ∑ j : J, f j := by
      change (∑ j ∈ Finset.univ.erase i, (dist (y i) (y j) ^ 2)⁻¹) =
        ∑ j : {j // j ≠ i}, (dist (y i) (y j) ^ 2)⁻¹
      exact Finset.sum_subtype (p := fun j => j ≠ i)
        (Finset.univ.erase i) (fun j => by simp)
        (fun j => (dist (y i) (y j) ^ 2)⁻¹)
    _ ≤ ∑ j : J, g (e j) := hsum_le
    _ = ∑ k ∈ S, g k := hreindex
    _ < ∑' k, g k := hfinite_lt
    _ = Real.pi ^ 2 / (3 * δ ^ 2) := (hasSum_packingMajorant δ).tsum_eq

theorem sum_inv_sq_circle_dist_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → UnitAddCircle) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s → δ ≤ dist (y r) (y s)) (i : ι) :
    (∑ j ∈ Finset.univ.erase i, (dist (y i) (y j) ^ 2)⁻¹) ≤
      Real.pi ^ 2 / (3 * δ ^ 2) :=
  (sum_inv_sq_circle_dist_lt y hδ hsep i).le

end

noncomputable def cosecantPi (x : ℝ) : ℝ :=
  (Real.sin (Real.pi * x))⁻¹

theorem cos_le_quartic {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  let f : ℝ → ℝ := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y
  have hderiv (y : ℝ) :
      deriv f y = Real.sin y - (y - y ^ 3 / 6) := by
    simp (disch := fun_prop) [f]
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro y hy
    rw [hderiv]
    exact sub_nonneg.mpr (Real.sin_ge_sub_cube (interior_subset hy))
  have h := hmono (by simp) ht ht
  norm_num [f] at h
  linarith

theorem sq_mul_one_add_two_mul_abs_cos_le_three_mul_sin_sq {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ Real.pi / 2) :
    t ^ 2 * (1 + 2 * |Real.cos t|) ≤ 3 * Real.sin t ^ 2 := by
  have hcos0 : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [Real.pi_pos]) ht
  rw [abs_of_nonneg hcos0]
  have hcos := cos_le_quartic ht0
  have hsin := Real.sin_ge_sub_cube ht0
  have hsin0 : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht0
      (ht.trans (by linarith [Real.pi_pos]))
  have ht_two : t ≤ 2 := by linarith [Real.pi_lt_four]
  have hpoly0 : 0 ≤ t - t ^ 3 / 6 := by
    nlinarith [sq_nonneg t, mul_self_le_mul_self ht0 ht_two]
  have hsq : (t - t ^ 3 / 6) ^ 2 ≤ Real.sin t ^ 2 := by
    nlinarith
  nlinarith [sq_nonneg t]

theorem abs_sin_pi_eq_sin_pi_norm (x : ℝ) :
    |Real.sin (Real.pi * x)| =
      Real.sin (Real.pi * ‖(x : UnitAddCircle)‖) := by
  let z : ℝ := x - (round x : ℝ)
  have hzabs : |z| = ‖(x : UnitAddCircle)‖ := by
    simp only [z, UnitAddCircle.norm_eq]
  have hzle : |Real.pi * z| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := abs_sub_round x
    nlinarith [Real.pi_pos]
  have hlocal : |Real.sin (Real.pi * z)| = Real.sin (Real.pi * |z|) := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi hzle]
    rw [abs_mul, abs_of_pos Real.pi_pos]
  have hshift := Real.sin_sub_int_mul_pi (Real.pi * x) (round x)
  have habs := congrArg abs hshift
  rw [show Real.pi * x - (round x : ℝ) * Real.pi = Real.pi * z by
    simp [z]
    ring] at habs
  rw [abs_mul, abs_neg_one_zpow, one_mul] at habs
  rw [← habs, hlocal, hzabs]

theorem abs_cos_pi_eq_cos_pi_norm (x : ℝ) :
    |Real.cos (Real.pi * x)| =
      Real.cos (Real.pi * ‖(x : UnitAddCircle)‖) := by
  let z : ℝ := x - (round x : ℝ)
  have hzabs : |z| = ‖(x : UnitAddCircle)‖ := by
    simp only [z, UnitAddCircle.norm_eq]
  have htheta : Real.pi * |z| ≤ Real.pi / 2 := by
    have := abs_sub_round x
    dsimp [z]
    nlinarith [Real.pi_pos]
  have hcos0 : 0 ≤ Real.cos (Real.pi * |z|) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by
        have : 0 ≤ Real.pi * |z| := by positivity
        linarith [Real.pi_pos]) htheta
  have hlocal : |Real.cos (Real.pi * z)| = Real.cos (Real.pi * |z|) := by
    rw [← Real.cos_abs]
    rw [abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg hcos0]
  have hshift := Real.cos_sub_int_mul_pi (Real.pi * x) (round x)
  have habs := congrArg abs hshift
  rw [show Real.pi * x - (round x : ℝ) * Real.pi = Real.pi * z by
    simp [z]
    ring] at habs
  rw [abs_mul, abs_neg_one_zpow, one_mul] at habs
  rw [← habs, hlocal, hzabs]

theorem cosecantPi_sq_mul_one_add_two_abs_cos_le
    (x : ℝ) (hx : (x : UnitAddCircle) ≠ 0) :
    cosecantPi x ^ 2 * (1 + 2 * |Real.cos (Real.pi * x)|) ≤
      3 / (Real.pi ^ 2 * ‖(x : UnitAddCircle)‖ ^ 2) := by
  let d : ℝ := ‖(x : UnitAddCircle)‖
  let t : ℝ := Real.pi * d
  have hd0 : 0 < d := norm_pos_iff.mpr hx
  have hdhalf : d ≤ 1 / 2 := by
    simpa [d] using
      (AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero
        (x := (x : UnitAddCircle)))
  have ht0 : 0 ≤ t := by positivity
  have ht : t ≤ Real.pi / 2 := by
    dsimp [t]
    nlinarith [Real.pi_pos]
  have hsinpos : 0 < Real.sin t := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · linarith [Real.pi_pos]
  have htrig := sq_mul_one_add_two_mul_abs_cos_le_three_mul_sin_sq ht0 ht
  have hcost0 : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [Real.pi_pos]) ht
  rw [abs_of_nonneg hcost0] at htrig
  have hsinequal : |Real.sin (Real.pi * x)| = Real.sin t := by
    simpa [t, d] using abs_sin_pi_eq_sin_pi_norm x
  have hcosequal : |Real.cos (Real.pi * x)| = Real.cos t := by
    simpa [t, d] using abs_cos_pi_eq_cos_pi_norm x
  have hpi : 0 < Real.pi := Real.pi_pos
  change cosecantPi x ^ 2 * (1 + 2 * |Real.cos (Real.pi * x)|) ≤
    3 / (Real.pi ^ 2 * d ^ 2)
  rw [hcosequal]
  simp only [cosecantPi]
  rw [← sq_abs (Real.sin (Real.pi * x))⁻¹, abs_inv, hsinequal]
  rw [inv_pow, inv_mul_eq_div]
  rw [div_le_div_iff₀ (sq_pos_of_pos hsinpos)
    (mul_pos (sq_pos_of_pos hpi) (sq_pos_of_pos hd0))]
  dsimp [t] at htrig
  nlinarith

theorem cosecant_cotangent_majorant
    (x : ℝ) (hx : (x : UnitAddCircle) ≠ 0) :
    cosecantPi x ^ 2 +
        2 * |Real.cot (Real.pi * x) * cosecantPi x| ≤
      3 / (Real.pi ^ 2 * ‖(x : UnitAddCircle)‖ ^ 2) := by
  have hfactor := cosecantPi_sq_mul_one_add_two_abs_cos_le x hx
  convert hfactor using 1
  rw [Real.cot_eq_cos_div_sin, div_eq_mul_inv]
  simp only [cosecantPi]
  rw [abs_mul, abs_mul, mul_assoc, abs_mul_abs_self]
  ring

section
open scoped ComplexConjugate
open Finset Matrix

noncomputable def cosecantBilinearForm
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ r, ∑ s ∈ Finset.univ.erase r,
    u r * star (u s) *
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)

end

section
open scoped ComplexConjugate
open Finset Matrix

section CosecantHilbert
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def cosecantKernel (x : ι → ℝ) : Matrix ι ι ℂ := fun r s =>
  if r = s then 0
  else (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)

noncomputable def hermitianCosecantKernel (x : ι → ℝ) : Matrix ι ι ℂ :=
  Complex.I • cosecantKernel x

noncomputable def incomingCosecantSum (x : ι → ℝ) (u : ι → ℂ) (s : ι) : ℂ :=
  ∑ r ∈ Finset.univ.erase s,
    u r * (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)

omit [Fintype ι] in
theorem cosecantKernel_diag (x : ι → ℝ) (r : ι) : cosecantKernel x r r = 0 := by
  simp [cosecantKernel]

omit [Fintype ι] in
theorem cosecantKernel_swap (x : ι → ℝ) (r s : ι) :
    cosecantKernel x s r = -cosecantKernel x r s := by
  by_cases hrs : r = s
  · subst s
    simp [cosecantKernel]
  · rw [cosecantKernel, cosecantKernel, ite_eq_right hrs, ite_eq_right (Ne.symm hrs)]
    rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.sin_neg, inv_neg]
    norm_cast

omit [Fintype ι] in
theorem star_cosecantKernel (x : ι → ℝ) (r s : ι) :
    star (cosecantKernel x r s) = cosecantKernel x r s := by
  unfold cosecantKernel
  split_ifs
  · exact star_zero ℂ
  · exact Complex.conj_ofReal _

omit [Fintype ι] in
theorem hermitianCosecantKernel_isHermitian (x : ι → ℝ) :
    (hermitianCosecantKernel x).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro r s
  change star (Complex.I * (cosecantKernel x) s r) =
    Complex.I * (cosecantKernel x) r s
  rw [star_mul', star_cosecantKernel, cosecantKernel_swap x r s,
    Complex.star_def, Complex.conj_I, neg_mul_neg]

theorem incomingCosecantSum_eq_neg_mulVec (x : ι → ℝ) (u : ι → ℂ) (s : ι) :
    incomingCosecantSum x u s = -(cosecantKernel x *ᵥ u) s := by
  have hdiag : (cosecantKernel x) s s * u s = 0 := by
    rw [cosecantKernel_diag, zero_mul]
  have hsum :
      ∑ i ∈ Finset.univ.erase s, (cosecantKernel x) s i * u i =
        ∑ i, (cosecantKernel x) s i * u i :=
    Finset.sum_erase Finset.univ hdiag
  rw [incomingCosecantSum, mulVec, dotProduct, ← hsum]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  have hrs : r ≠ s := Finset.ne_of_mem_erase hr
  rw [show (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) =
      (cosecantKernel x) r s by simp [cosecantKernel, hrs]]
  rw [cosecantKernel_swap]
  ring

theorem incomingCosecantSum_of_eigenvector
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : hermitianCosecantKernel x *ᵥ u = (μ : ℂ) • u) (s : ι) :
    incomingCosecantSum x u s = Complex.I * μ * u s := by
  have hs := congr_fun hu s
  rw [incomingCosecantSum_eq_neg_mulVec]
  have hs' : Complex.I * (cosecantKernel x *ᵥ u) s = (μ : ℂ) * u s := by
    simpa only [hermitianCosecantKernel, smul_mulVec, Pi.smul_apply, smul_eq_mul]
      using hs
  calc
    -(cosecantKernel x *ᵥ u) s =
        Complex.I * (Complex.I * (cosecantKernel x *ᵥ u) s) := by
          rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    _ = Complex.I * ((μ : ℂ) * u s) := by rw [hs']
    _ = Complex.I * μ * u s := by ring

theorem sum_erase_eq_sum_ite (a : ι) (f : ι → ℂ) :
    ∑ b ∈ Finset.univ.erase a, f b = ∑ b, if b = a then 0 else f b := by
  simpa only [Finset.filter_ne', ite_not] using
    (Finset.sum_filter (s := Finset.univ) (fun b => b ≠ a) f)

theorem cosecantBilinearForm_eq_sum_star_mul_incomingCosecantSum
    (x : ι → ℝ) (u : ι → ℂ) :
    cosecantBilinearForm x u = ∑ s, star (u s) * incomingCosecantSum x u s := by
  rw [cosecantBilinearForm, Finset.sum_comm'
    (s := Finset.univ) (t := fun r : ι => Finset.univ.erase r)
    (t' := Finset.univ) (s' := fun s : ι => Finset.univ.erase s)
    (fun r s => by simp [ne_comm])]
  simp_rw [incomingCosecantSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro r hr
  ring

end CosecantHilbert
end

section
open scoped ComplexConjugate
open Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
omit [DecidableEq ι] in
theorem norm_inner_apply_le_of_orthonormal_eigenbasis
    (T : E →ₗ[ℂ] E) (b : OrthonormalBasis ι ℂ E) (μ : ι → ℝ)
    (hT : ∀ i, T (b i) = (μ i : ℂ) • b i)
    {C : ℝ} (hμ : ∀ i, |μ i| ≤ C) (u : E) :
    ‖inner ℂ u (T u)‖ ≤ C * ‖u‖ ^ 2 := by
  let a : ι → ℂ := fun i => (b.repr u).ofLp i
  have hu : ∑ i, a i • b i = u := b.sum_repr u
  have hTu : T u = ∑ i, ((μ i : ℂ) * a i) • b i := by
    rw [← hu, map_sum]
    simp only [map_smul, hT, smul_smul, mul_comm]
  have hinner :
      inner ℂ u (T u) = ∑ i, star (a i) * ((μ i : ℂ) * a i) := by
    rw [hTu, ← hu, sum_inner]
    simp only [inner_smul_left, b.orthonormal.inner_right_fintype, Complex.star_def]
  have hnorm : ∑ i, ‖a i‖ ^ 2 = ‖u‖ ^ 2 := by
    change (∑ i, ‖(b.repr u).ofLp i‖ ^ 2) = ‖u‖ ^ 2
    rw [← PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℂ) (b.repr u)]
    rw [b.repr.norm_map]
  rw [hinner, ← hnorm, Finset.mul_sum]
  apply norm_sum_le_of_le
  intro i _hi
  rw [norm_mul, norm_star, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [hμ i, norm_nonneg (a i)]

theorem norm_star_dotProduct_mulVec_le_of_eigenvalues
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    {C : ℝ} (hμ : ∀ i, |hA.eigenvalues i| ≤ C)
    (u : ι → ℂ) :
    ‖star u ⬝ᵥ (A *ᵥ u)‖ ≤ C * ∑ i, ‖u i‖ ^ 2 := by
  let U : EuclideanSpace ℂ ι := WithLp.toLp 2 u
  have hbound := norm_inner_apply_le_of_orthonormal_eigenbasis
    (ι := ι) (E := EuclideanSpace ℂ ι) ((Matrix.toLpLin 2 2) A)
    hA.eigenvectorBasis hA.eigenvalues
    (fun i => by
      rw [Matrix.toLpLin_apply, hA.mulVec_eigenvectorBasis]
      rw [WithLp.toLp_smul, WithLp.toLp_ofLp]
      exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _)
    hμ U
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hbound
  change ‖star u ⬝ᵥ (A *ᵥ u)‖ ≤ C * ∑ i, ‖u i‖ ^ 2
  simpa only [U, WithLp.ofLp_toLp, Matrix.toLpLin_apply,
    PiLp.norm_sq_eq_of_L2, dotProduct_comm] using hbound

theorem cosecantBilinearForm_eq_I_mul_hermitianForm
    (x : ι → ℝ) (u : ι → ℂ) :
    cosecantBilinearForm x u =
      Complex.I * (star u ⬝ᵥ (hermitianCosecantKernel x *ᵥ u)) := by
  rw [cosecantBilinearForm_eq_sum_star_mul_incomingCosecantSum, dotProduct]
  simp_rw [incomingCosecantSum_eq_neg_mulVec]
  rw [hermitianCosecantKernel, smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.star_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [mul_left_comm Complex.I (star (u s)), ← mul_assoc Complex.I Complex.I,
    Complex.I_mul_I, neg_one_mul]

theorem norm_cosecantBilinearForm_le_of_eigenvalue_sq_le
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (heigen : ∀ i,
      (hermitianCosecantKernel_isHermitian x).eigenvalues i ^ 2 ≤ δ⁻¹ ^ 2)
    (u : ι → ℂ) :
    ‖cosecantBilinearForm x u‖ ≤ δ⁻¹ * ∑ i, ‖u i‖ ^ 2 := by
  have hC : 0 ≤ δ⁻¹ := (inv_pos.mpr hδ).le
  have habs : ∀ i,
      |(hermitianCosecantKernel_isHermitian x).eigenvalues i| ≤ δ⁻¹ := by
    intro i
    exact abs_le_of_sq_le_sq (heigen i) hC
  rw [cosecantBilinearForm_eq_I_mul_hermitianForm, norm_mul, Complex.norm_I,
    one_mul]
  exact norm_star_dotProduct_mulVec_le_of_eigenvalues
    (hermitianCosecantKernel x) (hermitianCosecantKernel_isHermitian x)
    habs u

theorem norm_cosecantBilinearForm_le_of_normalized_eigenvector_estimate
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hanalytic : ∀ (μ : ℝ) (v : ι → ℂ),
      (∀ s, incomingCosecantSum x v s = Complex.I * μ * v s) →
      (∑ r, ‖v r‖ ^ 2) = 1 → μ ^ 2 ≤ δ⁻¹ ^ 2)
    (u : ι → ℂ) :
    ‖cosecantBilinearForm x u‖ ≤ δ⁻¹ * ∑ i, ‖u i‖ ^ 2 := by
  apply norm_cosecantBilinearForm_le_of_eigenvalue_sq_le x hδ
  intro i
  let hH := hermitianCosecantKernel_isHermitian x
  let v : ι → ℂ := (hH.eigenvectorBasis i).ofLp
  have hv : hermitianCosecantKernel x *ᵥ v =
      (hH.eigenvalues i : ℂ) • v := by
    have heig := hH.mulVec_eigenvectorBasis i
    change hermitianCosecantKernel x *ᵥ (hH.eigenvectorBasis i).ofLp =
      (hH.eigenvalues i : ℂ) • (hH.eigenvectorBasis i).ofLp
    rw [heig]
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  apply hanalytic (hH.eigenvalues i) v
  · exact fun s => incomingCosecantSum_of_eigenvector x v (hH.eigenvalues i) hv s
  · have hvnorm : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
    have hsquare := PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℂ) (hH.eigenvectorBasis i)
    simpa only [v, hvnorm, one_pow] using hsquare.symm

end

section
open scoped ComplexConjugate
open Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def conjugateCosecantRow (x : ι → ℝ) (u : ι → ℂ) (r : ι) : ℂ :=
  ∑ s ∈ Finset.univ.erase r,
    star (u s) * (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)

noncomputable def montgomeryVaughanS1 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ r, ∑ s ∈ Finset.univ.erase r,
    star (u s) * u s *
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) ^ 2

noncomputable def montgomeryVaughanS2 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ r, ∑ s ∈ Finset.univ.erase r,
    ∑ t ∈ (Finset.univ.erase r).erase s,
      star (u s) * u t *
        (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
        (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ)

theorem cauchyEnergy_eq_S1_add_S2 (x : ι → ℝ) (u : ι → ℂ) :
    (∑ r, (Complex.normSq (conjugateCosecantRow x u r) : ℂ)) =
      montgomeryVaughanS1 x u + montgomeryVaughanS2 x u := by
  rw [montgomeryVaughanS1, montgomeryVaughanS2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.sum_add_distrib]
  rw [conjugateCosecantRow, Complex.normSq_eq_conj_mul_self]
  rw [mul_comm]
  simp only [map_sum, map_mul, Complex.conj_ofReal]
  simp_rw [starRingEnd_apply, star_star]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mul_sum]
  rw [← Finset.sum_erase_add (Finset.univ.erase r)
    (fun t =>
      star (u s) *
        ↑(Real.sin (Real.pi * (x r - x s)))⁻¹ *
        (u t * ↑(Real.sin (Real.pi * (x r - x t)))⁻¹)) hs]
  ring_nf

theorem offDiagonal_sum_comm (f : ι → ι → ℂ) :
    (∑ s, ∑ r ∈ Finset.univ.erase s, f r s) =
      ∑ r, ∑ s ∈ Finset.univ.erase r, f r s :=
  Finset.sum_comm' fun _ _ => by simp [ne_comm]

omit [Fintype ι] in
theorem offDiagonal_sum_comm_on (S : Finset ι) (f : ι → ι → ℂ) :
    (∑ s ∈ S, ∑ r ∈ S.erase s, f s r) =
      ∑ r ∈ S, ∑ s ∈ S.erase r, f s r :=
  Finset.sum_comm' fun s r => by
    simp only [Finset.mem_erase, and_assoc, and_left_comm, ne_comm]

noncomputable def cotangentPiDiff (x : ι → ℝ) (r s : ι) : ℝ :=
  Real.cos (Real.pi * (x r - x s)) *
    (Real.sin (Real.pi * (x r - x s)))⁻¹

noncomputable def montgomeryVaughanA (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ r, ∑ s ∈ Finset.univ.erase r,
    ∑ t ∈ (Finset.univ.erase r).erase s,
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (cotangentPiDiff x r s : ℂ)

noncomputable def montgomeryVaughanB (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ r, ∑ s ∈ Finset.univ.erase r,
    ∑ t ∈ (Finset.univ.erase r).erase s,
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (cotangentPiDiff x r t : ℂ)

theorem montgomeryVaughanS2_eq_A_sub_B
    (x : ι → ℝ) (u : ι → ℂ)
    (htrig : ∀ r s t, r ≠ s → r ≠ t → s ≠ t →
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
          (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ) =
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
          ((cotangentPiDiff x r s : ℂ) - (cotangentPiDiff x r t : ℂ))) :
    montgomeryVaughanS2 x u =
      montgomeryVaughanA x u - montgomeryVaughanB x u := by
  rw [montgomeryVaughanS2, montgomeryVaughanA, montgomeryVaughanB,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have hrs : r ≠ s := Ne.symm (Finset.ne_of_mem_erase hs)
  have htr : t ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
  have hts : t ≠ s := Finset.ne_of_mem_erase ht
  have hi := htrig r s t hrs (Ne.symm htr) (Ne.symm hts)
  simpa only [mul_assoc, mul_sub] using
    congrArg (fun z : ℂ => star (u s) * u t * z) hi

omit [Fintype ι] [DecidableEq ι] in
theorem cotangentPiDiff_swap (x : ι → ℝ) (r s : ι) :
    cotangentPiDiff x s r = -cotangentPiDiff x r s := by
  rw [cotangentPiDiff, cotangentPiDiff]
  rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.cos_neg,
    Real.sin_neg, inv_neg]
  ring

theorem sum_reverse_cosecant_eq_neg_incomingCosecantSum (x : ι → ℝ) (u : ι → ℂ) (s : ι) :
    (∑ r ∈ Finset.univ.erase s,
      u r * (((Real.sin (Real.pi * (x s - x r)))⁻¹ : ℝ) : ℂ)) =
      -incomingCosecantSum x u s := by
  rw [incomingCosecantSum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.sin_neg, inv_neg]
  rw [Complex.ofReal_neg]
  ring

noncomputable def montgomeryVaughanS3 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ s, ∑ r ∈ Finset.univ.erase s, ∑ t ∈ Finset.univ.erase s,
    star (u s) * u t *
      (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
      (cotangentPiDiff x r s : ℂ)

noncomputable def montgomeryVaughanS4 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ t, ∑ r ∈ Finset.univ.erase t, ∑ s ∈ Finset.univ.erase t,
    star (u s) * u t *
      (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
      (cotangentPiDiff x r t : ℂ)

noncomputable def montgomeryVaughanS5 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ s, ∑ r ∈ Finset.univ.erase s,
    star (u s) * u r *
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
      (cotangentPiDiff x r s : ℂ)

noncomputable def cscCotangentKernel (x : ι → ℝ) : Matrix ι ι ℂ := fun s r =>
  if s = r then 0
  else (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
    (cotangentPiDiff x r s : ℂ)

omit [Fintype ι] in
theorem cscCotangentKernel_isHermitian (x : ι → ℝ) :
    (cscCotangentKernel x).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro s r
  by_cases hsr : s = r
  · subst r
    simp [cscCotangentKernel]
  · rw [cscCotangentKernel, cscCotangentKernel, ite_eq_right hsr,
      ite_eq_right (Ne.symm hsr)]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.sin_neg, inv_neg,
      cotangentPiDiff_swap]
    push_cast
    ring

theorem montgomeryVaughanS5_eq_star_dotProduct_mulVec
    (x : ι → ℝ) (u : ι → ℂ) :
    montgomeryVaughanS5 x u = star u ⬝ᵥ (cscCotangentKernel x *ᵥ u) := by
  rw [montgomeryVaughanS5, dotProduct]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro s hs
  have hdiag : (cscCotangentKernel x) s s * u s = 0 := by
    simp [cscCotangentKernel]
  have hsum :
      ∑ r ∈ Finset.univ.erase s, (cscCotangentKernel x) s r * u r =
        ∑ r, (cscCotangentKernel x) s r * u r :=
    Finset.sum_erase Finset.univ hdiag
  rw [← hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hrs : r ≠ s := Finset.ne_of_mem_erase hr
  rw [cscCotangentKernel, ite_eq_right (Ne.symm hrs)]
  rw [Pi.star_apply]
  ring

theorem montgomeryVaughanS5_im (x : ι → ℝ) (u : ι → ℂ) :
    (montgomeryVaughanS5 x u).im = 0 := by
  rw [montgomeryVaughanS5_eq_star_dotProduct_mulVec]
  exact (cscCotangentKernel_isHermitian x).im_star_dotProduct_mulVec_self u

theorem montgomeryVaughanS5_row_first (x : ι → ℝ) (u : ι → ℂ) :
    montgomeryVaughanS5 x u =
      ∑ r, ∑ s ∈ Finset.univ.erase r,
        star (u s) * u r *
          (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
          (cotangentPiDiff x r s : ℂ) := by
  rw [montgomeryVaughanS5]
  exact offDiagonal_sum_comm (fun r s =>
    star (u s) * u r *
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
      (cotangentPiDiff x r s : ℂ))

theorem montgomeryVaughanS5_same_orientation (x : ι → ℝ) (u : ι → ℂ) :
    montgomeryVaughanS5 x u =
      ∑ r, ∑ t ∈ Finset.univ.erase r,
        star (u r) * u t *
          (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ) *
          (cotangentPiDiff x r t : ℂ) := by
  rw [montgomeryVaughanS5]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro t ht
  rw [show x t - x r = -(x r - x t) by ring, mul_neg, Real.sin_neg, inv_neg,
    Complex.ofReal_neg, cotangentPiDiff_swap, Complex.ofReal_neg]
  ring

theorem montgomeryVaughanS3_eq_A_sub_S5 (x : ι → ℝ) (u : ι → ℂ) :
    montgomeryVaughanS3 x u =
      montgomeryVaughanA x u - montgomeryVaughanS5 x u := by
  rw [montgomeryVaughanS3, offDiagonal_sum_comm]
  rw [montgomeryVaughanA, montgomeryVaughanS5_row_first,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have hsr : s ≠ r := Finset.ne_of_mem_erase hs
  have hrmem : r ∈ Finset.univ.erase s := by simp [Ne.symm hsr]
  rw [← Finset.sum_erase_add (Finset.univ.erase s)
    (fun t =>
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (cotangentPiDiff x r s : ℂ)) hrmem]
  rw [Finset.erase_right_comm]
  rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.sin_neg, inv_neg,
    Complex.ofReal_neg]
  ring

theorem montgomeryVaughanS4_eq_B_add_S5 (x : ι → ℝ) (u : ι → ℂ) :
    montgomeryVaughanS4 x u =
      montgomeryVaughanB x u + montgomeryVaughanS5 x u := by
  rw [montgomeryVaughanS4, offDiagonal_sum_comm]
  rw [montgomeryVaughanB, montgomeryVaughanS5_same_orientation]
  conv_rhs => arg 1; arg 2; intro r; rw [offDiagonal_sum_comm_on]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have htr : t ≠ r := Finset.ne_of_mem_erase ht
  have hrmem : r ∈ Finset.univ.erase t := by simp [Ne.symm htr]
  rw [← Finset.sum_erase_add (Finset.univ.erase t)
    (fun s =>
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (cotangentPiDiff x r t : ℂ)) hrmem]
  rw [Finset.erase_right_comm]

theorem montgomeryVaughanS2_eq_S3_sub_S4_add_two_S5
    (x : ι → ℝ) (u : ι → ℂ)
    (htrig : ∀ r s t, r ≠ s → r ≠ t → s ≠ t →
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
          (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ) =
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
          ((cotangentPiDiff x r s : ℂ) - (cotangentPiDiff x r t : ℂ))) :
    montgomeryVaughanS2 x u =
      montgomeryVaughanS3 x u - montgomeryVaughanS4 x u +
        2 * montgomeryVaughanS5 x u := by
  rw [montgomeryVaughanS2_eq_A_sub_B x u htrig]
  have h3 := montgomeryVaughanS3_eq_A_sub_S5 x u
  have h4 := montgomeryVaughanS4_eq_B_add_S5 x u
  linear_combination -h3 + h4

theorem montgomeryVaughanS5_eq_ofReal_re (x : ι → ℝ) (u : ι → ℂ) :
    montgomeryVaughanS5 x u = ((montgomeryVaughanS5 x u).re : ℂ) :=
  Complex.ext rfl (montgomeryVaughanS5_im x u)

noncomputable def cotangentWeightedDiagonal (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ s, ∑ r ∈ Finset.univ.erase s,
    star (u s) * u s * (cotangentPiDiff x r s : ℂ)

theorem montgomeryVaughanS3_eq_of_cosecant_eigenvector
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, incomingCosecantSum x u s = Complex.I * μ * u s) :
    montgomeryVaughanS3 x u =
      (-Complex.I * μ) * cotangentWeightedDiagonal x u := by
  rw [montgomeryVaughanS3, cotangentWeightedDiagonal]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.sum_mul]
  simp_rw [mul_assoc (star (u s))]
  rw [← Finset.mul_sum, sum_reverse_cosecant_eq_neg_incomingCosecantSum, hu]
  ring

theorem montgomeryVaughanS4_eq_of_cosecant_eigenvector
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, incomingCosecantSum x u s = Complex.I * μ * u s) :
    montgomeryVaughanS4 x u =
      (-Complex.I * μ) * cotangentWeightedDiagonal x u := by
  rw [montgomeryVaughanS4, cotangentWeightedDiagonal]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hconj :
      (∑ s ∈ Finset.univ.erase t,
        star (u s) *
          (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ)) =
        -Complex.I * μ * star (u t) := by
    have hstar := congrArg star (hu t)
    rw [incomingCosecantSum] at hstar
    simp only [map_sum, map_mul, Complex.conj_ofReal, Complex.star_def,
      Complex.conj_I] at hstar
    simpa only [Complex.star_def] using hstar
  rw [← Finset.sum_mul]
  simp_rw [mul_right_comm _ (u t)]
  rw [← Finset.sum_mul, hconj]
  ring

theorem montgomeryVaughanS3_eq_S4_of_cosecant_eigenvector
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, incomingCosecantSum x u s = Complex.I * μ * u s) :
    montgomeryVaughanS3 x u = montgomeryVaughanS4 x u := by
  rw [montgomeryVaughanS3_eq_of_cosecant_eigenvector x u μ hu,
    montgomeryVaughanS4_eq_of_cosecant_eigenvector x u μ hu]

theorem montgomeryVaughanS2_eq_two_re_S5_of_cosecant_eigenvector
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (htrig : ∀ r s t, r ≠ s → r ≠ t → s ≠ t →
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
          (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ) =
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
          ((cotangentPiDiff x r s : ℂ) - (cotangentPiDiff x r t : ℂ)))
    (hu : ∀ s, incomingCosecantSum x u s = Complex.I * μ * u s) :
    montgomeryVaughanS2 x u =
      2 * ((montgomeryVaughanS5 x u).re : ℂ) := by
  rw [montgomeryVaughanS2_eq_S3_sub_S4_add_two_S5 x u htrig,
    montgomeryVaughanS3_eq_S4_of_cosecant_eigenvector x u μ hu, sub_self, zero_add]
  exact congrArg (fun z : ℂ => 2 * z) (montgomeryVaughanS5_eq_ofReal_re x u)

end

section
open scoped ComplexConjugate
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem conjugateCosecantRow_of_cosecant_eigenvector
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, incomingCosecantSum x u s = Complex.I * μ * u s) (r : ι) :
    conjugateCosecantRow x u r = Complex.I * μ * star (u r) := by
  have hstar := congrArg star (sum_reverse_cosecant_eq_neg_incomingCosecantSum x u r)
  simp only [map_sum, map_mul, Complex.conj_ofReal, map_neg, Complex.star_def] at hstar
  rw [hu] at hstar
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal] at hstar
  rw [conjugateCosecantRow]
  change (∑ s ∈ Finset.univ.erase r,
    (starRingEnd ℂ) (u s) *
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)) =
    Complex.I * μ * (starRingEnd ℂ) (u r)
  calc
    _ = -(-Complex.I * μ * (starRingEnd ℂ) (u r)) := hstar
    _ = Complex.I * μ * (starRingEnd ℂ) (u r) := by ring

theorem cauchyEnergy_eq_eigenvalue_sq
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, incomingCosecantSum x u s = Complex.I * μ * u s)
    (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
    (∑ r, (Complex.normSq (conjugateCosecantRow x u r) : ℂ)) = (μ ^ 2 : ℂ) := by
  have hsquare (r : ι) :
      Complex.normSq (Complex.I * (μ : ℂ) * star (u r)) = μ ^ 2 * ‖u r‖ ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_I,
      Complex.normSq_ofReal, Complex.star_def, Complex.normSq_conj,
      Complex.normSq_eq_norm_sq]
    simp only [one_mul, pow_two]
  simp_rw [conjugateCosecantRow_of_cosecant_eigenvector x u μ hu, hsquare]
  have hnormC : (∑ r, (‖u r‖ : ℂ) ^ 2) = 1 := by
    exact_mod_cast hnorm
  push_cast
  rw [← Finset.mul_sum, hnormC]
  norm_num

theorem eigenvalue_sq_eq_S1_add_two_re_S5
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (htrig : ∀ r s t, r ≠ s → r ≠ t → s ≠ t →
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
          (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ) =
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
          ((cotangentPiDiff x r s : ℂ) - (cotangentPiDiff x r t : ℂ)))
    (hu : ∀ s, incomingCosecantSum x u s = Complex.I * μ * u s)
    (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
    (μ ^ 2 : ℂ) = montgomeryVaughanS1 x u +
      2 * ((montgomeryVaughanS5 x u).re : ℂ) := by
  rw [← cauchyEnergy_eq_eigenvalue_sq x u μ hu hnorm,
    cauchyEnergy_eq_S1_add_S2,
    montgomeryVaughanS2_eq_two_re_S5_of_cosecant_eigenvector x u μ htrig hu]

theorem eigenvalue_sq_eq_re_S1_add_two_re_S5
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (htrig : ∀ r s t, r ≠ s → r ≠ t → s ≠ t →
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
          (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ) =
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
          ((cotangentPiDiff x r s : ℂ) - (cotangentPiDiff x r t : ℂ)))
    (hu : ∀ s, incomingCosecantSum x u s = Complex.I * μ * u s)
    (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
    μ ^ 2 = (montgomeryVaughanS1 x u).re +
      2 * (montgomeryVaughanS5 x u).re := by
  have h := congrArg Complex.re
    (eigenvalue_sq_eq_S1_add_two_re_S5 x u μ htrig hu hnorm)
  norm_num [pow_two, Complex.mul_re] at h
  simpa [pow_two] using h

end

theorem sin_pi_mul_ne_zero_of_unitAddCircle_ne_zero (a : ℝ)
    (ha : (a : UnitAddCircle) ≠ 0) :
    Real.sin (Real.pi * a) ≠ 0 := by
  rw [Real.sin_ne_zero_iff]
  intro n hn
  apply ha
  rw [AddCircle.coe_eq_zero_iff]
  refine ⟨n, ?_⟩
  have hna : (n : ℝ) = a := by
    nlinarith [Real.pi_pos]
  simpa [zsmul_eq_mul] using hna

theorem quotientDiff_ne_zero
    {ι : Type*} (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    {r s : ι} (hrs : r ≠ s) :
    ((x r - x s : ℝ) : UnitAddCircle) ≠ 0 := by
  change (x r : UnitAddCircle) - (x s : UnitAddCircle) ≠ 0
  exact sub_ne_zero.mpr (dist_pos.mp (hδ.trans_le (hsep r s hrs)))

theorem cosecantCotangentIdentity_of_separated
    {ι : Type*} (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle)) :
    ∀ r s t, r ≠ s → r ≠ t → s ≠ t →
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
          (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ) =
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
          ((cotangentPiDiff x r s : ℂ) - (cotangentPiDiff x r t : ℂ)) := by
  intro r s t hrs hrt hst
  have hrs0 := sin_pi_mul_ne_zero_of_unitAddCircle_ne_zero (x r - x s)
    (quotientDiff_ne_zero x hδ hsep hrs)
  have hrt0 := sin_pi_mul_ne_zero_of_unitAddCircle_ne_zero (x r - x t)
    (quotientDiff_ne_zero x hδ hsep hrt)
  have hst0 := sin_pi_mul_ne_zero_of_unitAddCircle_ne_zero (x s - x t)
    (quotientDiff_ne_zero x hδ hsep hst)
  have hreal : (Real.sin (Real.pi * (x r - x s)))⁻¹ * (Real.sin (Real.pi * (x r - x t)))⁻¹ =
      (Real.sin (Real.pi * (x s - x t)))⁻¹ * (cotangentPiDiff x r s - cotangentPiDiff x r t) := by
    dsimp [cotangentPiDiff]
    field_simp [hrs0, hrt0, hst0]
    rw [show Real.pi * (x s - x t) =
      Real.pi * (x r - x t) - Real.pi * (x r - x s) by ring, Real.sin_sub]
    ring
  exact_mod_cast hreal

section
open scoped ComplexConjugate
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def cscCotangentWeight (x : ι → ℝ) (r s : ι) : ℝ :=
  |cotangentPiDiff x r s * cosecantPi (x r - x s)|

theorem sum_csc_sq_add_two_weight_le_inv_sq
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    (s : ι) :
    (∑ r ∈ Finset.univ.erase s,
      (cosecantPi (x r - x s) ^ 2 + 2 * cscCotangentWeight x r s)) ≤
      δ⁻¹ ^ 2 := by
  calc
    (∑ r ∈ Finset.univ.erase s,
      (cosecantPi (x r - x s) ^ 2 + 2 * cscCotangentWeight x r s)) ≤
        ∑ r ∈ Finset.univ.erase s,
          3 / (Real.pi ^ 2 *
            dist (x r : UnitAddCircle) (x s : UnitAddCircle) ^ 2) := by
      apply Finset.sum_le_sum
      intro r hr
      simpa only [cscCotangentWeight, cotangentPiDiff,
        Real.cot_eq_cos_div_sin, div_eq_mul_inv, AddCircle.coe_sub, dist_eq_norm] using
        (cosecant_cotangent_majorant (x r - x s)
          (quotientDiff_ne_zero x hδ hsep (Finset.ne_of_mem_erase hr)))
    _ = (3 / Real.pi ^ 2) *
        ∑ r ∈ Finset.univ.erase s,
          (dist (x s : UnitAddCircle) (x r : UnitAddCircle) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [dist_comm (x s : UnitAddCircle) (x r : UnitAddCircle)]
      simp only [div_eq_mul_inv, gap186MulInvRev]
      ring
    _ ≤ (3 / Real.pi ^ 2) * (Real.pi ^ 2 / (3 * δ ^ 2)) := by
      apply mul_le_mul_of_nonneg_left
      · exact sum_inv_sq_circle_dist_le
          (fun r => (x r : UnitAddCircle)) hδ hsep s
      · positivity
    _ = δ⁻¹ ^ 2 := by
      field_simp [ne_of_gt Real.pi_pos, hδ.ne']

theorem montgomeryVaughanS5_re_le (x : ι → ℝ) (u : ι → ℂ) :
    (montgomeryVaughanS5 x u).re ≤
      ∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ * ‖u r‖ * cscCotangentWeight x r s := by
  rw [montgomeryVaughanS5, Complex.re_sum]
  apply Finset.sum_le_sum
  intro s hs
  rw [Complex.re_sum]
  apply Finset.sum_le_sum
  intro r hr
  apply (Complex.re_le_norm _).trans_eq
  simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
  rw [cscCotangentWeight, cosecantPi, cotangentPiDiff, abs_mul]
  simp only [abs_mul]
  ring

theorem two_mul_sum_norm_mul_norm_weight_le
    (x : ι → ℝ) (u : ι → ℂ) :
    2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
      ‖u s‖ * ‖u r‖ * cscCotangentWeight x r s) ≤
      2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ ^ 2 * cscCotangentWeight x r s) := by
  let D := ∑ s, ∑ r ∈ Finset.univ.erase s,
    ‖u s‖ ^ 2 * cscCotangentWeight x r s
  have hyoung :
      2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ * ‖u r‖ * cscCotangentWeight x r s) ≤
        ∑ s, ∑ r ∈ Finset.univ.erase s,
          (‖u s‖ ^ 2 + ‖u r‖ ^ 2) * cscCotangentWeight x r s := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s hs
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    calc
      2 * (‖u s‖ * ‖u r‖ * cscCotangentWeight x r s) =
          (2 * ‖u s‖ * ‖u r‖) * cscCotangentWeight x r s := by ring
      _ ≤ (‖u s‖ ^ 2 + ‖u r‖ ^ 2) * cscCotangentWeight x r s :=
        mul_le_mul_of_nonneg_right (two_mul_le_add_sq _ _) (abs_nonneg _)
  have hswap :
      (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u r‖ ^ 2 * cscCotangentWeight x r s) = D := by
    calc
      (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u r‖ ^ 2 * cscCotangentWeight x r s) =
          ∑ r, ∑ s ∈ Finset.univ.erase r,
            ‖u r‖ ^ 2 * cscCotangentWeight x r s :=
        Finset.sum_comm' (s := Finset.univ) (t := fun s : ι => Finset.univ.erase s)
          (t' := Finset.univ) (s' := fun r : ι => Finset.univ.erase r)
          (fun _ _ => by simp [ne_comm])
      _ = D := by
        change _ = ∑ r, ∑ s ∈ Finset.univ.erase r, ‖u r‖ ^ 2 * cscCotangentWeight x s r
        apply Finset.sum_congr rfl
        intro r hr
        apply Finset.sum_congr rfl
        intro s hs
        apply congrArg (fun w : ℝ => ‖u r‖ ^ 2 * w)
        rw [cscCotangentWeight, cscCotangentWeight, cotangentPiDiff_swap,
          show x s - x r = -(x r - x s) by ring,
          cosecantPi, cosecantPi, mul_neg, Real.sin_neg, inv_neg]
        congr 1
        ring
  calc
    2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
      ‖u s‖ * ‖u r‖ * cscCotangentWeight x r s) ≤
        ∑ s, ∑ r ∈ Finset.univ.erase s,
          (‖u s‖ ^ 2 + ‖u r‖ ^ 2) * cscCotangentWeight x r s := hyoung
    _ = D + D := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      rw [hswap]
    _ = 2 * D := by ring
    _ = 2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ ^ 2 * cscCotangentWeight x r s) := rfl

theorem montgomeryVaughan_energy_le
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    (u : ι → ℂ) (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
    (montgomeryVaughanS1 x u).re + 2 * (montgomeryVaughanS5 x u).re ≤
      δ⁻¹ ^ 2 := by
  have hS1 : (montgomeryVaughanS1 x u).re =
      ∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ ^ 2 * cosecantPi (x r - x s) ^ 2 := by
    calc
      _ = ∑ r, ∑ s ∈ Finset.univ.erase r,
          ‖u s‖ ^ 2 * cosecantPi (x r - x s) ^ 2 := by
        rw [montgomeryVaughanS1, Complex.re_sum]
        apply Finset.sum_congr rfl
        intro r hr
        rw [Complex.re_sum]
        apply Finset.sum_congr rfl
        intro s hs
        rw [show star (u s) * u s = (‖u s‖ ^ 2 : ℂ) by
          exact RCLike.conj_mul (u s)]
        rw [cosecantPi]
        norm_cast
      _ = _ := Finset.sum_comm' fun _ _ => by simp [ne_comm]
  have hS5 : 2 * (montgomeryVaughanS5 x u).re ≤
      2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ ^ 2 * cscCotangentWeight x r s) := by
    calc
      2 * (montgomeryVaughanS5 x u).re ≤
          2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
            ‖u s‖ * ‖u r‖ * cscCotangentWeight x r s) :=
        mul_le_mul_of_nonneg_left (montgomeryVaughanS5_re_le x u) (by norm_num)
      _ ≤ 2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
          ‖u s‖ ^ 2 * cscCotangentWeight x r s) :=
        two_mul_sum_norm_mul_norm_weight_le x u
  calc
    (montgomeryVaughanS1 x u).re + 2 * (montgomeryVaughanS5 x u).re ≤
        (montgomeryVaughanS1 x u).re +
          2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
            ‖u s‖ ^ 2 * cscCotangentWeight x r s) :=
      (add_le_add_right) hS5 _
    _ = ∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ ^ 2 *
          (cosecantPi (x r - x s) ^ 2 + 2 * cscCotangentWeight x r s) := by
      rw [hS1]
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      ring_nf
    _ ≤ ∑ s, ‖u s‖ ^ 2 * δ⁻¹ ^ 2 := by
      apply Finset.sum_le_sum
      intro s hs
      calc
        (∑ r ∈ Finset.univ.erase s,
          ‖u s‖ ^ 2 *
            (cosecantPi (x r - x s) ^ 2 + 2 * cscCotangentWeight x r s)) =
            ‖u s‖ ^ 2 *
              ∑ r ∈ Finset.univ.erase s,
                (cosecantPi (x r - x s) ^ 2 +
                  2 * cscCotangentWeight x r s) := by
          rw [Finset.mul_sum]
        _ ≤ ‖u s‖ ^ 2 * δ⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (sum_csc_sq_add_two_weight_le_inv_sq x hδ hsep s)
            (sq_nonneg ‖u s‖)
    _ = δ⁻¹ ^ 2 := by
      rw [← Finset.sum_mul, hnorm, one_mul]

theorem normalizedEigenvalue_sq_le_of_separated
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, incomingCosecantSum x u s = Complex.I * μ * u s)
    (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
    μ ^ 2 ≤ δ⁻¹ ^ 2 := by
  rw [eigenvalue_sq_eq_re_S1_add_two_re_S5 x u μ
    (cosecantCotangentIdentity_of_separated x hδ hsep) hu hnorm]
  exact montgomeryVaughan_energy_le x hδ hsep u hnorm

theorem norm_cosecantBilinearForm_le_of_separated
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    (u : ι → ℂ) :
    ‖cosecantBilinearForm x u‖ ≤ δ⁻¹ * ∑ i, ‖u i‖ ^ 2 := by
  apply norm_cosecantBilinearForm_le_of_normalized_eigenvector_estimate x hδ
  intro μ v hv hnorm
  exact normalizedEigenvalue_sq_le_of_separated x hδ hsep v μ hv hnorm

end

theorem norm_cosecantBilinearForm_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    (u : ι → ℂ) :
    ‖cosecantBilinearForm x u‖ ≤ δ⁻¹ * ∑ r, ‖u r‖ ^ 2 :=
  norm_cosecantBilinearForm_le_of_separated x hδ hsep u

section
open scoped ComplexConjugate

variable {ι : Type*} {κ : Type*}

def transposeSum
    (s : Finset ι) (C : ι → κ → ℂ) (v : ι → ℂ) (n : κ) : ℂ :=
  ∑ r ∈ s, C r n * v r

def matrixSum
    (t : Finset κ) (C : ι → κ → ℂ) (w : κ → ℂ) (r : ι) : ℂ :=
  ∑ n ∈ t, C r n * w n

theorem finite_transpose_l2_bound
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : ι → κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hdual : ∀ v : ι → ℂ,
      (∑ n, ‖∑ r, C r n * v r‖ ^ 2) ≤
        A * ∑ r, ‖v r‖ ^ 2)
    (w : κ → ℂ) :
    (∑ r, ‖∑ n, C r n * w n‖ ^ 2) ≤
      A * ∑ n, ‖w n‖ ^ 2 := by
  let z : ι → ℂ := matrixSum Finset.univ C w
  let v : ι → ℂ := fun r => star (z r)
  let L : ℝ := ∑ r, ‖z r‖ ^ 2
  let W : ℝ := ∑ n, ‖w n‖ ^ 2
  let R : ℝ := ∑ n, ‖transposeSum Finset.univ C v n‖ ^ 2
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpair : (L : ℂ) = ∑ n, w n * transposeSum Finset.univ C v n := by
    dsimp only [L, v, z, transposeSum]
    calc
      _ = ∑ r, star (matrixSum Finset.univ C w r) *
          matrixSum Finset.univ C w r := by
        simp only [Complex.ofReal_sum, Complex.star_def,
          ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      _ = _ := by
        unfold matrixSum
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_left_comm, mul_comm, mul_assoc]
  have hcs : L ^ 2 ≤ W * R := by
    calc
      L ^ 2 = ‖(L : ℂ)‖ ^ 2 := by rw [Complex.norm_of_nonneg hL]
      _ = ‖∑ n, w n * transposeSum Finset.univ C v n‖ ^ 2 := by rw [hpair]
      _ ≤ (∑ n, ‖w n‖ * ‖transposeSum Finset.univ C v n‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (by
            simpa only [norm_mul] using norm_sum_le Finset.univ
              (fun n => w n * transposeSum Finset.univ C v n)) 2
      _ ≤ W * R :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun n => ‖w n‖) (fun n => ‖transposeSum Finset.univ C v n‖)
  have hR : R ≤ A * L := by
    simpa only [R, transposeSum, L, v, norm_star] using hdual v
  have hsq : L ^ 2 ≤ (A * W) * L := by
    calc
      L ^ 2 ≤ W * R := hcs
      _ ≤ W * (A * L) := mul_le_mul_of_nonneg_left hR hW
      _ = (A * W) * L := by ring
  have hmain : L ≤ A * W := by
    rcases hL.eq_or_lt with hLzero | hLpos
    · rw [← hLzero]
      exact mul_nonneg hA hW
    · rw [← mul_le_mul_iff_right₀ hLpos]
      simpa only [pow_two, mul_assoc, mul_comm] using hsq
  dsimp only [L, W, z, matrixSum] at hmain
  exact hmain

end

theorem phase_half_denominator (t : ℝ) :
    (1 - (Real.fourierChar t : ℂ)) * Complex.I =
      2 * (Real.fourierChar (t / 2) : ℂ) * (Real.sin (Real.pi * t) : ℂ) := by
  have hdouble :
      (Real.fourierChar t : ℂ) =
        (Real.fourierChar (t / 2) : ℂ) * (Real.fourierChar (t / 2) : ℂ) := by
    simpa only [show t / 2 + t / 2 = t by ring, Circle.coe_mul] using
      congrArg (fun z : Circle ↦ (z : ℂ))
        (AddChar.map_add_eq_mul Real.fourierChar (t / 2) (t / 2))
  rw [hdouble]
  have hhalf :
      (Real.fourierChar (t / 2) : ℂ) =
        Complex.exp (Real.pi * Complex.I * t) := by
    rw [Real.fourierChar_apply]
    congr 1
    push_cast
    ring
  rw [hhalf, Complex.ofReal_sin]
  rw [show ((Real.pi * t : ℝ) : ℂ) =
      (Real.pi : ℂ) * (t : ℂ) by push_cast; rfl]
  change (1 - Complex.exp (Real.pi * Complex.I * t) *
      Complex.exp (Real.pi * Complex.I * t)) * Complex.I =
    2 * Complex.exp (Real.pi * Complex.I * t) *
      (Complex.sin (Real.pi * t) : ℂ)
  rw [Complex.sin]
  have hcancel :
      Complex.exp (Real.pi * Complex.I * t) *
          Complex.exp (-(Real.pi * Complex.I * t)) = 1 := by
    rw [← Complex.exp_add]
    simp
  ring_nf
  rw [show Complex.I * Complex.exp (Real.pi * Complex.I * t) *
      Complex.exp (-(Real.pi * Complex.I * t)) = Complex.I by
        rw [mul_assoc, hcancel, mul_one]]

theorem phase_ne_one_of_unitAddCircle_ne_zero (t : ℝ)
    (ht : (t : UnitAddCircle) ≠ 0) : (Real.fourierChar t : ℂ) ≠ 1 := by
  intro hphase
  apply ht
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  simpa [AddCircle.toCircle_apply_mk, Real.fourierChar_apply'] using hphase

theorem sum_phase_Ioc (t : ℝ) (ht : (t : UnitAddCircle) ≠ 0)
    (m0 N : ℕ) :
    (∑ n ∈ Finset.Ioc m0 (m0 + N),
      (Real.fourierChar ((n : ℝ) * t) : ℂ)) =
      (Real.fourierChar (((m0 : ℝ) + 1) * t) : ℂ) *
        ((1 - (Real.fourierChar ((N : ℝ) * t) : ℂ)) / (1 - (Real.fourierChar t : ℂ))) := by
  have hpow (n : ℕ) :
      (Real.fourierChar ((n : ℝ) * t) : ℂ) = (Real.fourierChar t : ℂ) ^ n := by
    simpa only [nsmul_eq_mul, Circle.coe_pow] using
      congrArg (fun z : Circle ↦ (z : ℂ))
        (AddChar.map_nsmul_eq_pow Real.fourierChar n t)
  have hstart :
      (Real.fourierChar (((m0 : ℝ) + 1) * t) : ℂ) =
        (Real.fourierChar t : ℂ) ^ (m0 + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hpow (m0 + 1)
  simp_rw [hpow, hstart]
  rw [← Finset.Ico_add_one_add_one_eq_Ioc m0 (m0 + N),
    geom_sum_Ico' (phase_ne_one_of_unitAddCircle_ne_zero t ht) (by omega),
    show m0 + N + 1 = (m0 + 1) + N by omega,
    pow_add (Real.fourierChar t : ℂ) (m0 + 1) N]
  ring

theorem phase_one_half_split (a t : ℝ) :
    (Real.fourierChar ((a + 1) * t) : ℂ) =
      (Real.fourierChar ((a + 1 / 2) * t) : ℂ) * (Real.fourierChar (t / 2) : ℂ) := by
  rw [show (a + 1) * t = (a + 1 / 2) * t + t / 2 by ring,
    AddChar.map_add_eq_mul, Circle.coe_mul]

theorem half_phase_ratio {H Z s : ℂ}
    (hden : (1 - Z) * Complex.I = 2 * H * s)
    (hZ : Z ≠ 1) (hs : s ≠ 0) :
    H * (1 - Z)⁻¹ = (Complex.I / 2) * s⁻¹ := by
  field_simp [sub_ne_zero.mpr hZ.symm, hs]
  linear_combination -hden

theorem sum_unitAddCircleAddChar_Ioc_eq_cosecant
    (t : ℝ) (ht : (t : UnitAddCircle) ≠ 0) (m0 N : ℕ) :
    (∑ n ∈ Finset.Ioc m0 (m0 + N),
      unitAddCircleAddChar (n • (t : UnitAddCircle))) =
      Complex.I / 2 *
        (Complex.exp (2 * Real.pi * Complex.I *
          (((m0 : ℝ) + 1 / 2) * t)) -
         Complex.exp (2 * Real.pi * Complex.I *
          ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t))) *
        (((Real.sin (Real.pi * t))⁻¹ : ℝ) : ℂ) := by
  have hchar (n : ℕ) :
      unitAddCircleAddChar (n • (t : UnitAddCircle)) =
        (Real.fourierChar ((n : ℝ) * t) : ℂ) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    change (AddCircle.toCircle (((n : ℝ) * t : ℝ) : UnitAddCircle) : ℂ) = _
    rw [AddCircle.toCircle_apply_mk, Real.fourierChar_apply']
    simp only [div_one]
  have hexp (x : ℝ) :
      (Real.fourierChar x : ℂ) = Complex.exp (2 * Real.pi * Complex.I * x) := by
    rw [Real.fourierChar_apply]
    congr 1
    push_cast
    ring
  simp_rw [hchar]
  rw [sum_phase_Ioc t ht m0 N]
  have hstart := phase_one_half_split (m0 : ℝ) t
  have hend :
      (Real.fourierChar (((m0 : ℝ) + 1) * t) : ℂ) *
          (Real.fourierChar ((N : ℝ) * t) : ℂ) =
        (Real.fourierChar ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t) : ℂ) *
          (Real.fourierChar (t / 2) : ℂ) := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul,
      show ((m0 : ℝ) + 1) * t + (N : ℝ) * t =
        (((m0 : ℝ) + (N : ℝ)) + 1) * t by ring]
    simpa only [Nat.cast_add] using phase_one_half_split ((m0 : ℝ) + (N : ℝ)) t
  have hnum :
      (Real.fourierChar (((m0 : ℝ) + 1) * t) : ℂ) *
          (1 - (Real.fourierChar ((N : ℝ) * t) : ℂ)) =
        ((Real.fourierChar (((m0 : ℝ) + 1 / 2) * t) : ℂ) -
          (Real.fourierChar ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t) : ℂ)) *
            (Real.fourierChar (t / 2) : ℂ) := by
    linear_combination hstart - hend
  have hratio :
      (Real.fourierChar (t / 2) : ℂ) * (1 - (Real.fourierChar t : ℂ))⁻¹ =
        (Complex.I / 2) * (Real.sin (Real.pi * t) : ℂ)⁻¹ :=
    half_phase_ratio (phase_half_denominator t)
      (phase_ne_one_of_unitAddCircle_ne_zero t ht)
      (Complex.ofReal_ne_zero.mpr
        (sin_pi_mul_ne_zero_of_unitAddCircle_ne_zero t ht))
  calc
    (Real.fourierChar (((m0 : ℝ) + 1) * t) : ℂ) *
        ((1 - (Real.fourierChar ((N : ℝ) * t) : ℂ)) /
          (1 - (Real.fourierChar t : ℂ))) =
        ((Real.fourierChar (((m0 : ℝ) + 1 / 2) * t) : ℂ) -
          (Real.fourierChar ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t) : ℂ)) *
          ((Real.fourierChar (t / 2) : ℂ) *
            (1 - (Real.fourierChar t : ℂ))⁻¹) := by
      rw [div_eq_mul_inv, ← mul_assoc, hnum, mul_assoc]
    _ = (Complex.I / 2) *
        ((Real.fourierChar (((m0 : ℝ) + 1 / 2) * t) : ℂ) -
          (Real.fourierChar ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t) : ℂ)) *
          (Real.sin (Real.pi * t) : ℂ)⁻¹ := by
      rw [hratio]
      ring
    _ = _ := by simp [hexp]

section
open scoped ComplexConjugate

theorem sum_phase_norm_sq_expand
    {ι : Type*} [Fintype ι]
    (S : Finset ℕ) (y : ι → ℝ) (v : ι → ℂ) :
    (((∑ n ∈ S, ‖∑ r, (Real.fourierChar ((n : ℝ) * y r) : ℂ) * v r‖ ^ 2 : ℝ) : ℂ)) =
      ∑ r, ∑ s,
        v r * star (v s) *
          ∑ n ∈ S, (Real.fourierChar ((n : ℝ) * (y r - y s)) : ℂ) := by
  calc
    (((∑ n ∈ S, ‖∑ r, (Real.fourierChar ((n : ℝ) * y r) : ℂ) * v r‖ ^ 2 :
        ℝ) : ℂ)) =
        ∑ n ∈ S,
          (∑ r, (Real.fourierChar ((n : ℝ) * y r) : ℂ) * v r) *
            star (∑ s, (Real.fourierChar ((n : ℝ) * y s) : ℂ) * v s) := by
      simp only [Complex.ofReal_sum, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    _ = ∑ n ∈ S, ∑ r, ∑ s,
          ((Real.fourierChar ((n : ℝ) * y r) : ℂ) * v r) *
            star ((Real.fourierChar ((n : ℝ) * y s) : ℂ) * v s) := by
      simp only [Complex.star_def, map_sum, Finset.sum_mul_sum]
    _ = ∑ r, ∑ s,
          v r * star (v s) *
            ∑ n ∈ S, (Real.fourierChar ((n : ℝ) * (y r - y s)) : ℂ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      simp only [sub_eq_add_neg, mul_add, mul_neg, AddChar.map_add_eq_mul,
        Circle.coe_mul, star_mul', Circle.star_addChar]
      ring

theorem sum_phase_norm_sq_eq_diag_add_offDiagonal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ℕ) (y : ι → ℝ) (v : ι → ℂ) :
    (((∑ n ∈ S, ‖∑ r, (Real.fourierChar ((n : ℝ) * y r) : ℂ) * v r‖ ^ 2 : ℝ) : ℂ)) =
      ((S.card : ℝ) * ∑ r, ‖v r‖ ^ 2 : ℝ) +
        ∑ r, ∑ s ∈ Finset.univ.erase r,
          v r * star (v s) *
            ∑ n ∈ S, (Real.fourierChar ((n : ℝ) * (y r - y s)) : ℂ) := by
  rw [sum_phase_norm_sq_expand S y v]
  calc
    (∑ r, ∑ s,
        v r * star (v s) *
          ∑ n ∈ S, (Real.fourierChar ((n : ℝ) * (y r - y s)) : ℂ)) =
        ∑ r, (v r * star (v r) *
            ∑ n ∈ S, (Real.fourierChar ((n : ℝ) * (y r - y r)) : ℂ) +
          ∑ s ∈ Finset.univ.erase r,
            v r * star (v s) *
              ∑ n ∈ S, (Real.fourierChar ((n : ℝ) * (y r - y s)) : ℂ)) := by
      apply Finset.sum_congr rfl
      intro r _
      exact (Finset.add_sum_erase Finset.univ
        (fun s => v r * star (v s) *
          ∑ n ∈ S, (Real.fourierChar ((n : ℝ) * (y r - y s)) : ℂ))
        (Finset.mem_univ r)).symm
    _ = ∑ r, (((S.card : ℝ) * ‖v r‖ ^ 2 : ℝ) : ℂ) +
          ∑ r, ∑ s ∈ Finset.univ.erase r,
            v r * star (v s) *
              ∑ n ∈ S, (Real.fourierChar ((n : ℝ) * (y r - y s)) : ℂ) := by
      rw [Finset.sum_add_distrib]
      apply congrArg (fun z : ℂ => z + _)
      apply Finset.sum_congr rfl
      intro r _
      simp only [sub_self, mul_zero, AddChar.map_zero_eq_one, Circle.coe_one,
        Finset.sum_const, nsmul_one]
      simp only [Complex.star_def, RCLike.mul_conj]
      push_cast
      exact mul_comm _ _
    _ = (((S.card : ℝ) * ∑ r, ‖v r‖ ^ 2 : ℝ) : ℂ) +
          ∑ r, ∑ s ∈ Finset.univ.erase r,
            v r * star (v s) *
              ∑ n ∈ S, (Real.fourierChar ((n : ℝ) * (y r - y s)) : ℂ) := by
      congr 1
      push_cast
      rw [Finset.mul_sum]

theorem sum_phase_Ioc_eq_cosecant
    (t : ℝ) (ht : (t : UnitAddCircle) ≠ 0) (m0 N : ℕ) :
    (∑ n ∈ Finset.Ioc m0 (m0 + N), (Real.fourierChar ((n : ℝ) * t) : ℂ)) =
      Complex.I / 2 *
        ((Real.fourierChar (((m0 : ℝ) + 1 / 2) * t) : ℂ) -
          (Real.fourierChar ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t) : ℂ)) *
        (((Real.sin (Real.pi * t))⁻¹ : ℝ) : ℂ) := by
  have hchar (n : ℕ) :
      unitAddCircleAddChar (n • (t : UnitAddCircle)) =
        (Real.fourierChar ((n : ℝ) * t) : ℂ) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    change (AddCircle.toCircle (((n : ℝ) * t : ℝ) : UnitAddCircle) : ℂ) = _
    rw [AddCircle.toCircle_apply_mk, Real.fourierChar_apply']
    simp only [div_one]
  have hexp (a : ℝ) :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((a : ℂ) + 1 / 2) * (t : ℂ))) =
          (Real.fourierChar ((a + 1 / 2) * t) : ℂ) := by
    rw [Real.fourierChar_apply]
    congr 1
    push_cast
    ring
  simpa only [hchar, hexp] using
    sum_unitAddCircleAddChar_Ioc_eq_cosecant t ht m0 N

theorem offDiagonal_eq_endpoint_forms
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (v : ι → ℂ)
    (hneq : ∀ r s, r ≠ s →
      ((y r - y s : ℝ) : UnitAddCircle) ≠ 0)
    (m0 N : ℕ) :
    (∑ r, ∑ s ∈ Finset.univ.erase r,
      v r * star (v s) *
        ∑ n ∈ Finset.Ioc m0 (m0 + N),
          (Real.fourierChar ((n : ℝ) * (y r - y s)) : ℂ)) =
      Complex.I / 2 *
        (cosecantBilinearForm y
            (fun r => v r * (Real.fourierChar (((m0 : ℝ) + 1 / 2) * y r) : ℂ)) -
          cosecantBilinearForm y
            (fun r => v r *
              (Real.fourierChar ((((m0 + N : ℕ) : ℝ) + 1 / 2) * y r) : ℂ))) := by
  rw [cosecantBilinearForm, cosecantBilinearForm]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hrs : r ≠ s := Ne.symm (Finset.ne_of_mem_erase hs)
  rw [sum_phase_Ioc_eq_cosecant (y r - y s) (hneq r s hrs)]
  simp only [sub_eq_add_neg, mul_add, mul_neg, AddChar.map_add_eq_mul,
    Circle.coe_mul, star_mul', Circle.star_addChar]
  ring

theorem norm_offDiagonal_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (y r : UnitAddCircle) (y s : UnitAddCircle))
    (v : ι → ℂ) (m0 N : ℕ) :
    ‖∑ r, ∑ s ∈ Finset.univ.erase r,
      v r * star (v s) *
        ∑ n ∈ Finset.Ioc m0 (m0 + N),
          (Real.fourierChar ((n : ℝ) * (y r - y s)) : ℂ)‖ ≤
      δ⁻¹ * ∑ r, ‖v r‖ ^ 2 := by
  have hneq : ∀ r s, r ≠ s →
      ((y r - y s : ℝ) : UnitAddCircle) ≠ 0 := by
    intro r s hrs
    rw [AddCircle.coe_sub]
    exact sub_ne_zero.mpr (dist_pos.mp (hδ.trans_le (hsep r s hrs)))
  rw [offDiagonal_eq_endpoint_forms y v hneq m0 N]
  let u₀ : ι → ℂ :=
    fun r => v r * (Real.fourierChar (((m0 : ℝ) + 1 / 2) * y r) : ℂ)
  let u₁ : ι → ℂ :=
    fun r => v r * (Real.fourierChar ((((m0 + N : ℕ) : ℝ) + 1 / 2) * y r) : ℂ)
  have h₀ := norm_cosecantBilinearForm_le y hδ hsep u₀
  have h₁ := norm_cosecantBilinearForm_le y hδ hsep u₁
  simp only [u₀, norm_mul, Circle.norm_coe, mul_one] at h₀
  simp only [u₁, norm_mul, Circle.norm_coe, mul_one] at h₁
  calc
    ‖Complex.I / 2 *
        (cosecantBilinearForm y u₀ - cosecantBilinearForm y u₁)‖ =
        (1 / 2 : ℝ) *
          ‖cosecantBilinearForm y u₀ - cosecantBilinearForm y u₁‖ := by
      rw [norm_mul, norm_div, Complex.norm_I]
      norm_num
    _ ≤ (1 / 2 : ℝ) *
        (‖cosecantBilinearForm y u₀‖ + ‖cosecantBilinearForm y u₁‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) *
        (δ⁻¹ * ∑ r, ‖v r‖ ^ 2 + δ⁻¹ * ∑ r, ‖v r‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) (by norm_num)
    _ = δ⁻¹ * ∑ r, ‖v r‖ ^ 2 := by ring

theorem sum_phase_norm_sq_Ioc_le
    {ι : Type*} [Fintype ι]
    (y : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (y r : UnitAddCircle) (y s : UnitAddCircle))
    (m0 N : ℕ) (v : ι → ℂ) :
    (∑ n ∈ Finset.Ioc m0 (m0 + N),
      ‖∑ r, (Real.fourierChar ((n : ℝ) * y r) : ℂ) * v r‖ ^ 2) ≤
      ((N : ℝ) + δ⁻¹) * ∑ r, ‖v r‖ ^ 2 := by
  classical
  let S : Finset ℕ := Finset.Ioc m0 (m0 + N)
  let E : ℝ := ∑ r, ‖v r‖ ^ 2
  let O : ℂ := ∑ r, ∑ s ∈ Finset.univ.erase r,
    v r * star (v s) *
      ∑ n ∈ S, (Real.fourierChar ((n : ℝ) * (y r - y s)) : ℂ)
  have hre' :
      (∑ n ∈ S, ‖∑ r, (Real.fourierChar ((n : ℝ) * y r) : ℂ) * v r‖ ^ 2) =
        (S.card : ℝ) * E + O.re := by
    simpa only [Complex.add_re, Complex.ofReal_re] using
      congrArg Complex.re (sum_phase_norm_sq_eq_diag_add_offDiagonal S y v)
  have hcard : (S.card : ℝ) = N := by simp [S]
  have hO : ‖O‖ ≤ δ⁻¹ * E := norm_offDiagonal_le y hδ hsep v m0 N
  calc
    (∑ n ∈ Finset.Ioc m0 (m0 + N),
        ‖∑ r, (Real.fourierChar ((n : ℝ) * y r) : ℂ) * v r‖ ^ 2) =
        (N : ℝ) * E + O.re := by rw [hre', hcard]
    _ ≤ (N : ℝ) * E + δ⁻¹ * E :=
      (add_le_add_right) ((Complex.re_le_norm O).trans hO) _
    _ = ((N : ℝ) + δ⁻¹) * ∑ r, ‖v r‖ ^ 2 := by
      dsimp only [E]
      ring

theorem sum_norm_sq_unitAddCircleAddChar_Ioc_le
    {ι : Type*} [Fintype ι]
    (x : ι → UnitAddCircle) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s → δ ≤ dist (x r) (x s))
    (m0 N : ℕ) (c : ℕ → ℂ) :
    (∑ r, ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
      c n * unitAddCircleAddChar (n • x r)‖ ^ 2) ≤
      ((N : ℝ) + δ⁻¹) *
        ∑ n ∈ Finset.Ioc m0 (m0 + N), ‖c n‖ ^ 2 := by
  classical
  let S : Finset ℕ := Finset.Ioc m0 (m0 + N)
  let y : ι → ℝ := fun r => AddCircle.equivIco 1 (0 : ℝ) (x r)
  let C : ι → {n : ℕ // n ∈ S} → ℂ :=
    fun r n => unitAddCircleAddChar (n.1 • x r)
  let w : {n : ℕ // n ∈ S} → ℂ := fun n => c n.1
  have hchar (r : ι) (n : ℕ) :
      unitAddCircleAddChar (n • x r) = (Real.fourierChar ((n : ℝ) * y r) : ℂ) := by
    calc
      _ = unitAddCircleAddChar (n • (y r : UnitAddCircle)) := by
        rw [show (y r : UnitAddCircle) = x r from AddCircle.coe_equivIco]
      _ = _ := by
        rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
        change (AddCircle.toCircle (((n : ℝ) * y r : ℝ) : UnitAddCircle) : ℂ) = _
        rw [AddCircle.toCircle_apply_mk, Real.fourierChar_apply']
        simp only [div_one]
  have hsep' : ∀ r s, r ≠ s →
      δ ≤ dist (y r : UnitAddCircle) (y s : UnitAddCircle) := by
    intro r s hrs
    simpa only [y, AddCircle.coe_equivIco] using hsep r s hrs
  have hA : 0 ≤ (N : ℝ) + δ⁻¹ :=
    (add_nonneg) (Nat.cast_nonneg N) (inv_nonneg.mpr hδ.le)
  have hdual : ∀ v : ι → ℂ,
      (∑ n : {n : ℕ // n ∈ S}, ‖∑ r, C r n * v r‖ ^ 2) ≤
        ((N : ℝ) + δ⁻¹) * ∑ r, ‖v r‖ ^ 2 := by
    intro v
    dsimp only [C]
    rw [Finset.sum_coe_sort S
      (fun n : ℕ => ‖∑ r, unitAddCircleAddChar (n • x r) * v r‖ ^ 2)]
    simpa only [S, hchar] using
      sum_phase_norm_sq_Ioc_le y hδ hsep' m0 N v
  have htranspose := finite_transpose_l2_bound C hA hdual w
  dsimp only [C, w] at htranspose
  have hinner (r : ι) :
      (∑ n : {n : ℕ // n ∈ S},
        unitAddCircleAddChar (n.1 • x r) * c n.1) =
        ∑ n ∈ S, unitAddCircleAddChar (n • x r) * c n :=
    Finset.sum_coe_sort S
      (fun n : ℕ => unitAddCircleAddChar (n • x r) * c n)
  simp_rw [hinner] at htranspose
  rw [Finset.sum_coe_sort S (fun n : ℕ => ‖c n‖ ^ 2)] at htranspose
  simpa only [S, mul_comm] using htranspose

end

theorem sum_norm_sq_reducedFraction_stdAddChar_Ioc_le
    (Q m0 N : ℕ) (c : ℕ → ℂ) :
    (∑ z : reducedFractionIndices Q,
      ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
        c n * ZMod.stdAddChar
          ((z.2 : ZMod z.1.1) * (n : ZMod z.1.1))‖ ^ 2) ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ Finset.Ioc m0 (m0 + N), ‖c n‖ ^ 2 := by
  classical
  by_cases hQ : Q = 0
  · subst Q
    have hempty : (Finset.univ : Finset (reducedFractionIndices 0)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z _hz
      have hq := z.1.2
      simp only [Finset.mem_Icc] at hq
      omega
    rw [hempty, Finset.sum_empty]
    positivity
  · have hQpos : (0 : ℝ) < Q := by
      exact_mod_cast Nat.pos_of_ne_zero hQ
    have hdelta : (0 : ℝ) < 1 / (Q : ℝ) ^ 2 :=
      div_pos zero_lt_one (sq_pos_of_pos hQpos)
    have hlarge := sum_norm_sq_unitAddCircleAddChar_Ioc_le
      (x := reducedFractionPoint)
      (δ := (1 : ℝ) / (Q : ℝ) ^ 2) hdelta
      (fun r s hrs => one_div_sq_le_dist_reducedFractionPoint hrs)
      m0 N c
    simp_rw [unitAddCircleAddChar_nsmul_reducedFractionPoint] at hlarge
    simpa only [inv_div, div_one] using hlarge

theorem sum_units_eq_sum_reduced
    (Q : ℕ) (f : reducedFractionIndices Q → ℝ) :
    (∑ q : positiveModuliUpTo Q, ∑ u : (ZMod q.1)ˣ, f ⟨q, u⟩) =
      ∑ z : reducedFractionIndices Q, f z := by
  convert! (Fintype.sum_sigma f).symm using 1
  congr 1; ext z; simp

theorem sum_weighted_norm_sq_primitiveTwists_Ioc_le
    (Q m0 N : ℕ) (c : ℕ → ℂ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (Nat.totient q : ℝ) *
        ∑ psi : primitiveCharacters q,
          ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
            c n * psi.1 n‖ ^ 2) ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ Finset.Ioc m0 (m0 + N), ‖c n‖ ^ 2 := by
  classical
  have hfixed :
      (∑ q : positiveModuliUpTo Q,
        (q.1 : ℝ) / (Nat.totient q.1 : ℝ) *
          ∑ psi : primitiveCharacters q.1,
            ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
              c n * psi.1 n‖ ^ 2) ≤
        ∑ q : positiveModuliUpTo Q,
          ∑ u : (ZMod q.1)ˣ,
            ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
              c n * ZMod.stdAddChar
                ((u : ZMod q.1) * (n : ZMod q.1))‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro q _hq
    exact weighted_sum_norm_sq_primitiveTwists_le_unitAdditiveSums
      (q := q.1) (Finset.Ioc m0 (m0 + N)) c
  have hlarge := sum_norm_sq_reducedFraction_stdAddChar_Ioc_le Q m0 N c
  rw [← sum_units_eq_sum_reduced] at hlarge
  rw [Finset.sum_coe_sort (Finset.Icc 1 Q)
    (fun q => (q : ℝ) / (Nat.totient q : ℝ) *
      ∑ psi : primitiveCharacters q,
        ‖∑ n ∈ Finset.Ioc m0 (m0 + N), c n * psi.1 n‖ ^ 2)] at hfixed
  have hIcc : Finset.Icc 1 Q = Finset.Ioc 0 Q := by
    simpa only [Nat.zero_add] using Finset.Icc_add_one_left_eq_Ioc (0 : ℕ) Q
  simpa only [hIcc] using hfixed.trans hlarge

theorem sum_weighted_norm_sq_primitiveTwists_subset_Ioc_le
    (Q m0 N : ℕ) (s : Finset ℕ)
    (hs : s ⊆ Finset.Ioc m0 (m0 + N)) (c : ℕ → ℂ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (Nat.totient q : ℝ) *
        ∑ psi : primitiveCharacters q,
          ‖∑ n ∈ s, c n * psi.1 n‖ ^ 2) ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ s, ‖c n‖ ^ 2 := by
  have hlarge := sum_weighted_norm_sq_primitiveTwists_Ioc_le Q m0 N
    (fun n => if n ∈ s then c n else 0)
  simp only [ite_mul, zero_mul, Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr hs] at hlarge
  simpa [apply_ite, Finset.inter_eq_right.mpr hs] using hlarge

theorem sum_weighted_norm_bilinear_primitiveTwists_subset_Ioc_le
    (Q m0 M n0 N : ℕ) (sm sn : Finset ℕ)
    (hm : sm ⊆ Finset.Ioc m0 (m0 + M))
    (hn : sn ⊆ Finset.Ioc n0 (n0 + N))
    (a b : ℕ → ℂ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ psi : primitiveCharacters q,
          ‖∑ m ∈ sm, ∑ n ∈ sn,
            a m * b n * psi.1 (m * n)‖) ≤
      Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2) := by
  let A : (q : ℕ) → primitiveCharacters q → ℂ := fun q psi =>
    ∑ m ∈ sm, a m * psi.1 m
  let B : (q : ℕ) → primitiveCharacters q → ℂ := fun q psi =>
    ∑ n ∈ sn, b n * psi.1 n
  have hcauchy := sum_weighted_norm_mul_primitiveTwists_le Q A B
  have hA := sum_weighted_norm_sq_primitiveTwists_subset_Ioc_le
    Q m0 M sm hm a
  have hB := sum_weighted_norm_sq_primitiveTwists_subset_Ioc_le
    Q n0 N sn hn b
  calc
    (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ psi : primitiveCharacters q,
            ‖∑ m ∈ sm, ∑ n ∈ sn,
              a m * b n * psi.1 (m * n)‖) =
        ∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ psi : primitiveCharacters q, ‖A q psi * B q psi‖ := by
      simp only [A, B, Finset.sum_mul_sum, map_mul, mul_mul_mul_comm]
    _ ≤ Real.sqrt
          (∑ q ∈ Finset.Ioc 0 Q,
            (q : ℝ) / (q.totient : ℝ) *
              ∑ psi : primitiveCharacters q, ‖A q psi‖ ^ 2) *
        Real.sqrt
          (∑ q ∈ Finset.Ioc 0 Q,
            (q : ℝ) / (q.totient : ℝ) *
              ∑ psi : primitiveCharacters q, ‖B q psi‖ ^ 2) := hcauchy
    _ ≤ Real.sqrt
          (((M : ℝ) + (Q : ℝ) ^ 2) * ∑ m ∈ sm, ‖a m‖ ^ 2) *
        Real.sqrt
          (((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ sn, ‖b n‖ ^ 2) :=
      mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ (M : ℝ) + (Q : ℝ) ^ 2),
        Real.sqrt_mul (by positivity : 0 ≤ (N : ℝ) + (Q : ℝ) ^ 2)]
      ring

section
open scoped ContDiff

theorem sum_divisor_weighted_nonnegative_sq_le
    (S : Finset ℕ) (J : ℕ) (v : ℕ → ℝ)
    (hv : ∀ q ∈ S, 0 ≤ v q) :
    (∑ q ∈ S, (q.divisors.card : ℝ) ^ J * v q) ^ 2 ≤
      (∑ q ∈ S, v q) *
        ∑ q ∈ S, (q.divisors.card : ℝ) ^ (2 * J) * v q := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S hv
    (fun q hq => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (hv q hq))
  intro q hq
  have hp : (q.divisors.card : ℝ) ^ (2 * J) =
      ((q.divisors.card : ℝ) ^ J) ^ 2 := by
    rw [Nat.mul_comm 2 J, pow_mul]
  rw [hp]
  nlinarith only [sq_nonneg ((q.divisors.card : ℝ) ^ J * v q)]

theorem sum_divisor_weighted_log_saving_of_two_bounds
    (S : Finset ℕ) (J : ℕ) (v : ℕ → ℝ)
    (hv : ∀ q ∈ S, 0 ≤ v q)
    (x L A K0 K1 : ℝ) (P : ℕ)
    (hx : 0 ≤ x) (hL : 0 < L) (hK0 : 0 < K0) (hK1 : 0 < K1)
    (hsmall : (∑ q ∈ S, v q) ≤ K0 * x / L ^ (2 * A + (P : ℝ)))
    (hlarge : (∑ q ∈ S, (q.divisors.card : ℝ) ^ (2 * J) * v q) ≤
      K1 * x * L ^ P) :
    (∑ q ∈ S, (q.divisors.card : ℝ) ^ J * v q) ≤
      (K0 + K1) * x / L ^ A := by
  have hCS := sum_divisor_weighted_nonnegative_sq_le S J v hv
  have hlarge0 : 0 ≤ ∑ q ∈ S, (q.divisors.card : ℝ) ^ (2 * J) * v q :=
    Finset.sum_nonneg fun q hq =>
      mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (hv q hq)
  have hsmallBound0 : 0 ≤ K0 * x / L ^ (2 * A + (P : ℝ)) := by positivity
  have hprod := mul_le_mul hsmall hlarge hlarge0 hsmallBound0
  have hpow : L ^ (2 * A + (P : ℝ)) = (L ^ A) ^ 2 * L ^ P := by
    rw [Real.rpow_add hL, Real.rpow_natCast]
    congr 1
    rw [show 2 * A = A * 2 by ring, Real.rpow_mul hL.le, Real.rpow_two]
  have hcancel :
      (K0 * x / L ^ (2 * A + (P : ℝ))) * (K1 * x * L ^ P) =
        (K0 * K1) * (x / L ^ A) ^ 2 := by
    rw [hpow]
    field_simp (disch := positivity)
  rw [hcancel] at hprod
  have hfactor : K0 * K1 ≤ (K0 + K1) ^ 2 := by
    nlinarith only [sq_nonneg K0, sq_nonneg K1, mul_pos hK0 hK1]
  have hsq :
      (∑ q ∈ S, (q.divisors.card : ℝ) ^ J * v q) ^ 2 ≤
        ((K0 + K1) * x / L ^ A) ^ 2 := by
    calc
      _ ≤ (K0 * K1) * (x / L ^ A) ^ 2 := hCS.trans hprod
      _ ≤ (K0 + K1) ^ 2 * (x / L ^ A) ^ 2 :=
        mul_le_mul_of_nonneg_right hfactor (sq_nonneg _)
      _ = _ := by ring
  have hright : 0 ≤ (K0 + K1) * x / L ^ A := by positivity
  nlinarith only [hsq, hright]

open Classical in
theorem vonMangoldt_closedInterval_support_and_envelope
    (x : ℝ) (hx : Real.exp 1 ≤ x) :
    let Λx : ℕ →₀ ℂ :=
      ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
        Finsupp.single n ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
    (∀ n ∈ Λx.support, 0 < n ∧ (n : ℝ) ≤ 2 * x) ∧
      (∀ n ∈ Λx.support, ‖Λx n‖ ≤ (1 + Real.log 2) * Real.log x) := by
  intro Λx
  let T := Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hlogx : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hx
  have hlog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hvalue (n : ℕ) :
      Λx n = if n ∈ T then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) else 0 := by
    simp only [Λx, T, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
  have hmem (n : ℕ) (hn : n ∈ Λx.support) : n ∈ T := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hn) (by rw [hvalue, ite_eq_right h])
  have hsupport (n : ℕ) (hn : n ∈ Λx.support) :
      0 < n ∧ (n : ℝ) ≤ 2 * x := by
    have hi := Finset.mem_Icc.mp (hmem n hn)
    have hlo : x ≤ (n : ℝ) :=
      (Nat.le_ceil x).trans (Nat.cast_le.mpr hi.1)
    have hpos : 0 < (n : ℝ) := hxpos.trans_le hlo
    refine ⟨Nat.cast_pos.mp hpos, ?_⟩
    exact (Nat.cast_le.mpr hi.2).trans (Nat.floor_le (by positivity))
  refine ⟨hsupport, ?_⟩
  intro n hn
  rw [hvalue, ite_eq_left (hmem n hn)]
  have hnorm :
      ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ =
        ArithmeticFunction.vonMangoldt n := by
    simp only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  rw [hnorm]
  calc
    _ ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
    _ ≤ Real.log (2 * x) :=
      Real.log_le_log (Nat.cast_pos.mpr (hsupport n hn).1) (hsupport n hn).2
    _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hxpos.ne'
    _ ≤ (1 + Real.log 2) * Real.log x := by nlinarith only [hlogx, hlog2]

theorem eventually_exp_neg_sqrt_sqrt_log_mul_rpow_le_rpow
    (A B c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp (-c * Real.sqrt (Real.sqrt (Real.log x))) * (Real.log x) ^ B ≤
        (Real.log x) ^ (-A) := by
  have hscale : Filter.Tendsto (fun x : ℝ => Real.exp (Real.sqrt (Real.log x)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  have hdecay := hscale.eventually
    (eventually_exp_neg_sqrt_log_mul_rpow_le_rpow (2 * A) (2 * B) c hc)
  filter_upwards [hdecay, Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hL : 0 ≤ Real.log x := (Real.log_pos hx1).le
  have hpower (s : ℝ) : Real.sqrt (Real.log x) ^ (2 * s) = (Real.log x) ^ s := by
    simpa using (Real.rpow_div_two_eq_sqrt (2 * s) hL).symm
  simpa only [Real.log_exp, show -(2 * A) = 2 * (-A) by ring, hpower] using hx

theorem largest_prime_scale_logarithmic_comparison
    (x : ℝ) (hx : Real.exp 1 ≤ x) (X : ℕ)
    (hX : Real.exp (Real.sqrt (Real.log x)) ≤ (X : ℝ))
    (D c : ℝ) (hD : 0 < D) (hc : 0 < c) :
    (Real.log x) ^ D ≤ (Real.log (X : ℝ)) ^ (2 * D) ∧
      Real.exp (-c * Real.sqrt (Real.log (X : ℝ))) ≤
        Real.exp (-c * Real.sqrt (Real.sqrt (Real.log x))) := by
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hlogx : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hX0 : 0 < (X : ℝ) :=
    (Real.exp_pos (Real.sqrt (Real.log x))).trans_le hX
  have hlog : Real.sqrt (Real.log x) ≤ Real.log (X : ℝ) :=
    (Real.le_log_iff_exp_le hX0).mpr hX
  constructor
  · have hpower : Real.sqrt (Real.log x) ^ (2 * D) = (Real.log x) ^ D := by
      simpa using (Real.rpow_div_two_eq_sqrt (2 * D) (by linarith : 0 ≤ Real.log x)).symm
    rw [← hpower]
    exact Real.rpow_le_rpow (Real.sqrt_nonneg _) hlog (by positivity)
  · apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hlog) (neg_nonpos.mpr hc.le)

theorem eventually_largest_prime_scale_sw_loss_le
    (A B c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ X : ℕ,
      Real.exp (Real.sqrt (Real.log x)) ≤ (X : ℝ) →
      Real.exp (-c * Real.sqrt (Real.log (X : ℝ))) * (Real.log x) ^ B ≤
        (Real.log x) ^ (-A) := by
  filter_upwards [eventually_exp_neg_sqrt_sqrt_log_mul_rpow_le_rpow A B c hc,
    Filter.eventually_ge_atTop (Real.exp 1)] with x hdecay hx
  intro X hX
  have hcomparison := (largest_prime_scale_logarithmic_comparison x hx X hX
    1 c zero_lt_one hc).2
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hlogx : 0 ≤ Real.log x := by
    have := (Real.le_log_iff_exp_le hx0).mpr hx
    linarith
  exact (mul_le_mul_of_nonneg_right hcomparison (Real.rpow_nonneg hlogx B)).trans hdecay

def coprimeResidues (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (Nat.Coprime · q)

theorem coprimeResidues_nonempty {q : ℕ} (hq : 0 < q) :
    (coprimeResidues q).Nonempty := by
  by_cases hq1 : q = 1
  · subst q
    simp [coprimeResidues]
  · have hq0 : q ≠ 0 := Nat.ne_of_gt hq
    have h1q : 1 < q :=
      Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hq0, hq1⟩
    refine ⟨1, ?_⟩
    simp [coprimeResidues, h1q]

def dyadicBlock (alpha : ℕ) : Finset ℕ :=
  Finset.Ioc (2 ^ alpha) (2 ^ (alpha + 1))

def dyadicExponentRange (X : ℕ) : Finset ℕ :=
  Finset.range (Nat.log 2 X + 1)

theorem mem_dyadicBlock_iff_log_pred_eq
    {t alpha : ℕ} (ht : 2 ≤ t) :
    t ∈ dyadicBlock alpha ↔ Nat.log 2 (t - 1) = alpha := by
  rw [dyadicBlock, Finset.mem_Ioc]
  constructor
  · intro hblock
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · omega
  · intro hlog
    have htPred : t - 1 ≠ 0 := by omega
    have hlower := Nat.pow_log_le_self 2 htPred
    have hupper := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (t - 1)
    rw [hlog] at hlower hupper
    constructor
    · omega
    · simpa only [Nat.succ_eq_add_one] using (show t ≤ 2 ^ alpha.succ by omega)

theorem sum_eq_sum_dyadicBlocks
    {A : Type*} [AddCommMonoid A] {X : ℕ}
    (s : Finset ℕ) (hs : ∀ t ∈ s, 2 ≤ t ∧ t ≤ X)
    (f : ℕ → A) :
    (∑ t ∈ s, f t) =
      ∑ alpha ∈ dyadicExponentRange X,
        ∑ t ∈ s.filter (fun t ↦ t ∈ dyadicBlock alpha), f t := by
  let exponent : ℕ → ℕ := fun t ↦ Nat.log 2 (t - 1)
  have hmaps : ∀ t ∈ s, exponent t ∈ dyadicExponentRange X := by
    intro t ht
    rw [dyadicExponentRange, Finset.mem_range]
    have htX := (hs t ht).2
    have hlog : Nat.log 2 (t - 1) ≤ Nat.log 2 X :=
      Nat.log_mono_right (by omega)
    exact Nat.lt_succ_of_le hlog
  have hfiber (alpha : ℕ) :
      s.filter (fun t ↦ t ∈ dyadicBlock alpha) =
        s.filter (fun t ↦ exponent t = alpha) := by
    ext t
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ht, hblock⟩
      exact ⟨ht, (mem_dyadicBlock_iff_log_pred_eq (hs t ht).1).mp hblock⟩
    · rintro ⟨ht, hlog⟩
      exact ⟨ht, (mem_dyadicBlock_iff_log_pred_eq (hs t ht).1).mpr hlog⟩
  symm
  calc
    (∑ alpha ∈ dyadicExponentRange X,
        ∑ t ∈ s.filter (fun t ↦ t ∈ dyadicBlock alpha), f t) =
        ∑ alpha ∈ dyadicExponentRange X,
          ∑ t ∈ s.filter (fun t ↦ exponent t = alpha), f t := by
      apply Finset.sum_congr rfl
      intro alpha _halpha
      rw [hfiber]
    _ = ∑ t ∈ s, f t :=
      Finset.sum_fiberwise_of_maps_to hmaps f

theorem card_dyadicExponentRange_le_log
    {X : ℕ} (hX : 0 < X) :
    ((dyadicExponentRange X).card : ℝ) ≤
      Real.log (2 * (X : ℝ)) / Real.log 2 := by
  have hpowNat : 2 ^ (Nat.log 2 X + 1) ≤ 2 * X := by
    calc
      2 ^ (Nat.log 2 X + 1) = 2 ^ Nat.log 2 X * 2 := by rw [pow_succ]
      _ ≤ X * 2 := Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 hX.ne')
      _ = 2 * X := Nat.mul_comm X 2
  have hpowReal :
      (2 : ℝ) ^ (Nat.log 2 X + 1) ≤ 2 * (X : ℝ) := by
    exact_mod_cast hpowNat
  have hlog := Real.log_le_log
    (pow_pos (by norm_num : (0 : ℝ) < 2) (Nat.log 2 X + 1)) hpowReal
  rw [Real.log_pow] at hlog
  rw [dyadicExponentRange, Finset.card_range]
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).2 hlog

noncomputable def vaughanFourthCoefficient (V : ℝ) (k : ℕ) : ℝ :=
  ∑ d ∈ k.divisors.filter (fun d : ℕ => (d : ℝ) ≤ V),
    ((ArithmeticFunction.moebius d : ℤ) : ℝ)

theorem sum_moebius_divisors_gcd
    {m P : ℕ} :
    (∑ d ∈ (m.gcd P).divisors,
      ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
      if Nat.Coprime m P then 1 else 0 := by
  change (∑ d ∈ (m.gcd P).divisors,
    (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d) = _
  rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.coe_moebius_mul_coe_zeta]
  by_cases h : Nat.Coprime m P <;> simp [h]

theorem abs_sum_moebius_div_coprime_le_one (D N : ℕ) :
    |∑ n ∈ (Finset.Ioc 0 N).filter (fun n => Nat.Coprime n D),
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ 1 := by
  classical
  by_cases hN : N = 0
  · subst N
    simp
  have hNPos : 0 < N := Nat.pos_of_ne_zero hN
  let S : Finset ℕ :=
    (Finset.Ioc 0 N).filter (fun n => Nat.Coprime n D)
  let P : ℕ := ∏ n ∈ S, n
  let A : Finset ℕ :=
    (Finset.Ioc 0 N).filter (fun m => Nat.Coprime m P)
  have hPCoprime : Nat.Coprime P D := by
    dsimp [P]
    apply Nat.Coprime.prod_left
    intro n hn
    exact (Finset.mem_filter.mp hn).2
  have hRestrictedDivisors (m : ℕ) (hm : m ∈ Finset.Ioc 0 N) :
      (m.gcd P).divisors =
        m.divisors.filter (fun n => Nat.Coprime n D) := by
    have hmPos : 0 < m := (Finset.mem_Ioc.mp hm).1
    have hGcdPos : 0 < m.gcd P := Nat.gcd_pos_of_pos_left P hmPos
    ext n
    simp only [Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨hnGcd, -⟩
      have hnm : n ∣ m := hnGcd.trans (Nat.gcd_dvd_left m P)
      have hnP : n ∣ P := hnGcd.trans (Nat.gcd_dvd_right m P)
      exact ⟨⟨hnm, hmPos.ne'⟩, Nat.Coprime.of_dvd_left hnP hPCoprime⟩
    · rintro ⟨⟨hnm, -⟩, hnCoprime⟩
      have hnPos : 0 < n := Nat.pos_of_dvd_of_pos hnm hmPos
      have hnLeN : n ≤ N :=
        (Nat.le_of_dvd hmPos hnm).trans (Finset.mem_Ioc.mp hm).2
      have hnS : n ∈ S :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨hnPos, hnLeN⟩, hnCoprime⟩
      have hnP : n ∣ P := by
        dsimp [P]
        exact Finset.dvd_prod_of_mem (fun k : ℕ => k) hnS
      exact ⟨Nat.dvd_gcd hnm hnP, hGcdPos.ne'⟩
  have hRangeDivisors (m : ℕ) (hm : m ∈ Finset.Ioc 0 N) :
      S.filter (fun n => n ∣ m) =
        m.divisors.filter (fun n => Nat.Coprime n D) := by
    have hmPos : 0 < m := (Finset.mem_Ioc.mp hm).1
    ext n
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨hnS, hnm⟩
      exact ⟨⟨hnm, hmPos.ne'⟩, (Finset.mem_filter.mp hnS).2⟩
    · rintro ⟨⟨hnm, -⟩, hnCoprime⟩
      have hnPos : 0 < n := Nat.pos_of_dvd_of_pos hnm hmPos
      have hnLeN : n ≤ N :=
        (Nat.le_of_dvd hmPos hnm).trans (Finset.mem_Ioc.mp hm).2
      exact ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨hnPos, hnLeN⟩, hnCoprime⟩, hnm⟩
  have hIndicator (m : ℕ) (hm : m ∈ Finset.Ioc 0 N) :
      (∑ n ∈ S, if n ∣ m then
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0) =
        if Nat.Coprime m P then 1 else 0 := by
    rw [← Finset.sum_filter, hRangeDivisors m hm, ← hRestrictedDivisors m hm]
    exact sum_moebius_divisors_gcd
  have hCardA :
      (A.card : ℝ) =
        ∑ n ∈ S, ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
          ((N / n : ℕ) : ℝ) := by
    calc
      (A.card : ℝ) =
          ∑ m ∈ Finset.Ioc 0 N,
            if Nat.Coprime m P then (1 : ℝ) else 0 := by
        simp [A]
      _ = ∑ m ∈ Finset.Ioc 0 N, ∑ n ∈ S,
            if n ∣ m then
              ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro m hm
        exact (hIndicator m hm).symm
      _ = ∑ n ∈ S, ∑ m ∈ Finset.Ioc 0 N,
            if n ∣ m then
              ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ n ∈ S, ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
            ((N / n : ℕ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          Nat.Ioc_filter_dvd_card_eq_div]
        ring
  have hDecomposition :
      (N : ℝ) * (∑ n ∈ S,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)) =
        (A.card : ℝ) +
          ∑ n ∈ S, ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
            (((N % n : ℕ) : ℝ) / (n : ℝ)) := by
    rw [hCardA, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnReal : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1.ne'
    conv_lhs => rw [← Nat.div_add_mod N n]
    push_cast
    field_simp
  have hEraseSum :
      (∑ n ∈ S, ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
          (((N % n : ℕ) : ℝ) / (n : ℝ))) =
        ∑ n ∈ S.erase 1, ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
          (((N % n : ℕ) : ℝ) / (n : ℝ)) := by
    by_cases hOne : 1 ∈ S
    · rw [← Finset.sum_erase_add _ _ hOne]
      simp [Nat.mod_one]
    · rw [Finset.erase_eq_of_notMem hOne]
  have hRemainder :
      |∑ n ∈ S, ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
          (((N % n : ℕ) : ℝ) / (n : ℝ))| ≤
        ((S.erase 1).card : ℝ) := by
    rw [hEraseSum]
    calc
      _ ≤ ∑ _n ∈ S.erase 1, (1 : ℝ) := by
        rw [← Real.norm_eq_abs]
        apply norm_sum_le_of_le
        intro n hn
        have hnPos : 0 < n :=
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hn)).1).1
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (show 0 ≤ ((N % n : ℕ) : ℝ) / (n : ℝ) by positivity)]
        exact (mul_le_of_le_one_left (by positivity)
          (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n))).trans
          ((div_le_one (by positivity)).2 (by exact_mod_cast (Nat.mod_lt N hnPos).le))
      _ = _ := by simp
  have hDisjoint : Disjoint A (S.erase 1) := by
    rw [Finset.disjoint_left]
    intro n hnA hnErase
    have hnS : n ∈ S := Finset.mem_of_mem_erase hnErase
    have hnDivP : n ∣ P := by
      dsimp [P]
      exact Finset.dvd_prod_of_mem (fun k : ℕ => k) hnS
    have hnCoprime : Nat.Coprime n P := (Finset.mem_filter.mp hnA).2
    have hnOne : n = 1 :=
      Nat.eq_one_of_dvd_coprimes hnCoprime (dvd_refl n) hnDivP
    exact (Finset.ne_of_mem_erase hnErase) hnOne
  have hASubset : A ⊆ Finset.Ioc 0 N := Finset.filter_subset _ _
  have hEraseSubset : S.erase 1 ⊆ Finset.Ioc 0 N :=
    (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
  have hCardNat : A.card + (S.erase 1).card ≤ N := by
    have hUnion := Finset.card_le_card
      (Finset.union_subset hASubset hEraseSubset)
    rw [Finset.card_union_of_disjoint hDisjoint, Nat.card_Ioc] at hUnion
    simpa using hUnion
  have hCard :
      (A.card : ℝ) + ((S.erase 1).card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hCardNat
  have hScaled :
      |(N : ℝ) * (∑ n ∈ S,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ))| ≤ (N : ℝ) := by
    rw [hDecomposition]
    exact ((abs_add_le _ _).trans (add_le_add le_rfl hRemainder)).trans
      (by simpa using hCard)
  have hNReal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNPos
  apply (mul_le_mul_iff_right₀ hNReal).mp
  simpa [S, abs_mul, abs_of_nonneg hNReal.le] using hScaled

def squarefreeCandidateIndices (N : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 N).filter (fun n ↦ ¬4 ∣ n ∧ ¬9 ∣ n)

theorem card_squarefreeCandidateIndices (N : ℕ) :
    (squarefreeCandidateIndices N).card =
      N - N / 4 - N / 9 + N / 36 := by
  let s := Finset.Ioc 0 N
  let a := s.filter (fun n ↦ 4 ∣ n)
  let na := s.filter (fun n ↦ ¬4 ∣ n)
  let b := s.filter (fun n ↦ 9 ∣ n)
  let ab := b.filter (fun n ↦ 4 ∣ n)
  let nab := na.filter (fun n ↦ 9 ∣ n)
  have hs : s.card = N := by
    simp [s, Nat.card_Ioc]
  have ha : a.card = N / 4 := by
    simpa only [a, s] using Nat.Ioc_filter_dvd_card_eq_div N 4
  have hb : b.card = N / 9 := by
    simpa only [b, s] using Nat.Ioc_filter_dvd_card_eq_div N 9
  have habFinset : ab = s.filter (fun n ↦ 36 ∣ n) := by
    ext n
    simp only [ab, b, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hn, h9⟩, h4⟩
      refine ⟨hn, ?_⟩
      simpa only [show 36 = 4 * 9 by norm_num] using
        (by norm_num : Nat.Coprime 4 9).mul_dvd_of_dvd_of_dvd h4 h9
    · rintro ⟨hn, h36⟩
      exact ⟨⟨hn, (by omega : 9 ∣ 36).trans h36⟩,
        (by omega : 4 ∣ 36).trans h36⟩
  have hab : ab.card = N / 36 := by
    rw [habFinset]
    exact Nat.Ioc_filter_dvd_card_eq_div N 36
  have hsplitA : a.card + na.card = s.card := by
    simpa only [a, na] using
      (Finset.card_filter_add_card_filter_not (s := s) (fun n ↦ 4 ∣ n))
  have hsplitB : ab.card + nab.card = b.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := b) (fun n ↦ 4 ∣ n)
    have hnotEq : b.filter (fun n ↦ ¬4 ∣ n) = nab := by
      ext n
      simp only [b, nab, na, Finset.mem_filter]
      tauto
    simpa only [ab, hnotEq] using h
  have hsplitNine : nab.card + (squarefreeCandidateIndices N).card =
      na.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := na) (fun n ↦ 9 ∣ n)
    have hcandEq : na.filter (fun n ↦ ¬9 ∣ n) =
        squarefreeCandidateIndices N := by
      ext n
      simp only [na, squarefreeCandidateIndices, Finset.mem_filter]
      tauto
    simpa only [nab, hcandEq] using h
  omega

theorem sum_sq_moebius_eq_card_squarefree (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N,
      (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2) =
      (((Finset.Ioc 0 N).filter Squarefree).card : ℝ) := by
  calc
    _ = ∑ n ∈ Finset.Ioc 0 N, if Squarefree n then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [← Int.cast_pow, ArithmeticFunction.moebius_sq]
      split_ifs <;> norm_num
    _ = _ := by simp

theorem squarefree_subset_candidateIndices (N : ℕ) :
    (Finset.Ioc 0 N).filter Squarefree ⊆ squarefreeCandidateIndices N := by
  intro n hn
  rcases Finset.mem_filter.mp hn with ⟨hnIoc, hsq⟩
  rw [squarefreeCandidateIndices, Finset.mem_filter]
  refine ⟨hnIoc, ?_, ?_⟩
  · intro h4
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq 2 Nat.prime_two)
      (by simpa using h4)
  · intro h9
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq 3 Nat.prime_three)
      (by simpa using h9)

theorem sum_sq_moebius_le_two_thirds (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N,
      (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2) ≤
      (2 / 3 : ℝ) * ((N : ℝ) + 2) := by
  rw [sum_sq_moebius_eq_card_squarefree]
  have hcard := Finset.card_le_card (squarefree_subset_candidateIndices N)
  have hcandidates :
      3 * (squarefreeCandidateIndices N).card ≤ 2 * (N + 2) := by
    rw [card_squarefreeCandidateIndices]
    omega
  have hcandidatesReal :
      (3 : ℝ) * ((squarefreeCandidateIndices N).card : ℝ) ≤
        2 * ((N : ℝ) + 2) := by
    exact_mod_cast hcandidates
  have hcardReal :
      (((Finset.Ioc 0 N).filter Squarefree).card : ℝ) ≤
        ((squarefreeCandidateIndices N).card : ℝ) := by
    exact_mod_cast hcard
  nlinarith

def moebiusSquare (n : ℕ) : ℝ :=
  (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2

def moebiusSquarePrefix (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 N, moebiusSquare n

theorem sum_range_moebiusSquare (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), moebiusSquare n) =
      moebiusSquarePrefix N := by
  rw [← Nat.Ico_zero_eq_range, Finset.Ico_add_one_right_eq_Icc,
    Finset.Icc_eq_cons_Ioc (Nat.zero_le N), Finset.sum_cons]
  simp [moebiusSquare, moebiusSquarePrefix]

theorem moebiusSquare_abel (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Ioc 0 N, moebiusSquare n / (n : ℝ)) =
      moebiusSquarePrefix N / (N : ℝ) +
        ∑ n ∈ Finset.Ioc 0 (N - 1), moebiusSquarePrefix n *
          ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
  have h := Finset.sum_Ioc_by_parts (fun n : ℕ ↦ ((n : ℝ))⁻¹)
    moebiusSquare (show 0 < N by omega)
  simp_rw [sum_range_moebiusSquare] at h
  have hprefixZero : moebiusSquarePrefix 0 = 0 := by
    simp [moebiusSquarePrefix]
  rw [hprefixZero] at h
  calc
    _ = ∑ n ∈ Finset.Ioc 0 N, (n : ℝ)⁻¹ * moebiusSquare n := by
      apply Finset.sum_congr rfl
      intro n _hn
      ring
    _ = (N : ℝ)⁻¹ * moebiusSquarePrefix N -
        ∑ n ∈ Finset.Ioc 0 (N - 1),
          (((n + 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) *
            moebiusSquarePrefix n := by
      simpa only [smul_eq_mul, mul_zero, sub_zero] using h
    _ = _ := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro n _hn
        ring

theorem moebiusSquare_abel_weights (N : ℕ) (hN : 1 ≤ N) :
    ((N : ℝ) + 2) / (N : ℝ) +
        ∑ n ∈ Finset.Ioc 0 (N - 1), ((n : ℝ) + 2) *
          ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) =
      (harmonic N : ℝ) + 2 := by
  rcases Nat.exists_eq_add_of_le hN with ⟨k, rfl⟩
  induction k with
  | zero => norm_num [harmonic]
  | succ k ih =>
      have ih' := ih (by omega : 1 ≤ 1 + k)
      simp only [show 1 + k - 1 = k by omega] at ih'
      rw [show 1 + (k + 1) - 1 = k + 1 by omega,
        Finset.sum_Ioc_succ_top (Nat.zero_le k),
        show 1 + (k + 1) = (1 + k) + 1 by omega, harmonic_succ]
      simp only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      calc
        _ = (((1 + k : ℕ) : ℝ) + 2) / ((1 + k : ℕ) : ℝ) +
              ∑ n ∈ Finset.Ioc 0 k, ((n : ℝ) + 2) *
                ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) +
              (((1 + k + 1 : ℕ) : ℝ))⁻¹ := by
            norm_num only [Nat.cast_add, Nat.cast_one]
            field_simp
            ring
        _ = ((harmonic (1 + k) : ℝ) + 2) +
              (((1 + k + 1 : ℕ) : ℝ))⁻¹ := by rw [ih']
        _ = _ := by ring

theorem sum_sq_moebius_div_le_two_thirds
    {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Ioc 0 N,
      (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2 / (n : ℝ)) ≤
      (2 / 3 : ℝ) * (Real.log (N : ℝ) + 3) := by
  change (∑ n ∈ Finset.Ioc 0 N, moebiusSquare n / (n : ℝ)) ≤ _
  rw [moebiusSquare_abel N hN]
  calc
    moebiusSquarePrefix N / (N : ℝ) +
          ∑ n ∈ Finset.Ioc 0 (N - 1), moebiusSquarePrefix n *
            ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) ≤
        (2 / 3 : ℝ) * ((N : ℝ) + 2) / (N : ℝ) +
          ∑ n ∈ Finset.Ioc 0 (N - 1),
            (2 / 3 : ℝ) * ((n : ℝ) + 2) *
              ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
      apply add_le_add
      · exact div_le_div_of_nonneg_right
          (by simpa [moebiusSquarePrefix, moebiusSquare] using
            sum_sq_moebius_le_two_thirds N)
          (by positivity)
      · apply Finset.sum_le_sum
        intro n hn
        have hnpos : 0 < n := (Finset.mem_Ioc.mp hn).1
        have hweight :
            0 ≤ (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ := by
          apply sub_nonneg.mpr
          exact inv_anti₀ (by exact_mod_cast hnpos) (by norm_num)
        exact mul_le_mul_of_nonneg_right
          (by simpa [moebiusSquarePrefix, moebiusSquare] using
            sum_sq_moebius_le_two_thirds n)
          hweight
    _ = (2 / 3 : ℝ) *
        (((N : ℝ) + 2) / (N : ℝ) +
          ∑ n ∈ Finset.Ioc 0 (N - 1), ((n : ℝ) + 2) *
            ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)) := by
      have hsum :
          (∑ n ∈ Finset.Ioc 0 (N - 1),
            (2 / 3 : ℝ) * ((n : ℝ) + 2) *
              ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)) =
          (2 / 3 : ℝ) *
            ∑ n ∈ Finset.Ioc 0 (N - 1), ((n : ℝ) + 2) *
              ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _hn
        ring
      rw [hsum]
      ring
    _ = (2 / 3 : ℝ) * ((harmonic N : ℝ) + 2) := by
      rw [moebiusSquare_abel_weights N hN]
    _ ≤ (2 / 3 : ℝ) * (Real.log (N : ℝ) + 3) := by
      have hH := harmonic_le_one_add_log N
      norm_num at hH ⊢
      linarith

theorem moebiusSquare_nonneg (n : ℕ) : 0 ≤ moebiusSquare n :=
  sq_nonneg _

noncomputable def moebiusSquareDiv : ArithmeticFunction ℝ :=
  ⟨fun n ↦ moebiusSquare n / (n : ℝ), by simp [moebiusSquare]⟩

theorem moebiusSquareDiv_nonneg (n : ℕ) :
    0 ≤ moebiusSquareDiv n :=
  div_nonneg (moebiusSquare_nonneg n) (Nat.cast_nonneg n)

theorem moebiusSquare_divisorCard_div_le_convolution (n : ℕ) :
    moebiusSquare n * (n.divisors.card : ℝ) / (n : ℝ) ≤
      (moebiusSquareDiv * moebiusSquareDiv) n := by
  rw [ArithmeticFunction.mul_apply]
  rw [show
      (∑ x ∈ n.divisorsAntidiagonal,
        moebiusSquareDiv x.1 * moebiusSquareDiv x.2) =
        ∑ d ∈ n.divisors, moebiusSquareDiv d * moebiusSquareDiv (n / d) from
      Nat.sum_divisorsAntidiagonal
        (fun a b ↦ moebiusSquareDiv a * moebiusSquareDiv b)]
  by_cases hsq : Squarefree n
  · have hgn : moebiusSquare n = 1 := by
      rw [moebiusSquare, ← Int.cast_pow, ArithmeticFunction.moebius_sq,
        ite_eq_left hsq]
      norm_num
    rw [hgn, one_mul]
    have hterm (d : ℕ) (hd : d ∈ n.divisors) :
        moebiusSquareDiv d * moebiusSquareDiv (n / d) =
          1 / (n : ℝ) := by
      have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hprodNat : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hprod : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast hprodNat
      have hgd : moebiusSquare d = 1 := by
        rw [moebiusSquare, ← Int.cast_pow, ArithmeticFunction.moebius_sq,
          ite_eq_left (hsq.squarefree_of_dvd hdvd)]
        norm_num
      have hgnd : moebiusSquare (n / d) = 1 := by
        rw [moebiusSquare, ← Int.cast_pow, ArithmeticFunction.moebius_sq,
          ite_eq_left (hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hdvd))]
        norm_num
      rw [moebiusSquareDiv, ArithmeticFunction.coe_mk, hgd, hgnd]
      norm_num only [one_div]
      rw [← mul_inv, hprod]
    calc
      (n.divisors.card : ℝ) / (n : ℝ) =
          ∑ _d ∈ n.divisors, 1 / (n : ℝ) := by
        simp [div_eq_mul_inv]
      _ = ∑ d ∈ n.divisors,
          moebiusSquareDiv d * moebiusSquareDiv (n / d) := by
        apply Finset.sum_congr rfl
        intro d hd
        exact (hterm d hd).symm
      _ ≤ _ := le_rfl
  · have hgn : moebiusSquare n = 0 := by
      rw [moebiusSquare, ← Int.cast_pow, ArithmeticFunction.moebius_sq,
        ite_eq_right hsq]
      norm_num
    rw [hgn, zero_mul, zero_div]
    exact Finset.sum_nonneg fun d _hd ↦
      mul_nonneg (moebiusSquareDiv_nonneg d)
        (moebiusSquareDiv_nonneg (n / d))

theorem sum_sq_moebius_mul_card_divisors_div_le_four_ninths
    {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Ioc 0 N,
      (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2 *
        (n.divisors.card : ℝ) / (n : ℝ)) ≤
      (4 / 9 : ℝ) * (Real.log (N : ℝ) + 3) ^ 2 := by
  let s := Finset.Ioc 0 N
  let box := s ×ˢ s
  let pairs := box.filter (fun x : ℕ × ℕ ↦ x.1 * x.2 ≤ N)
  have hpairsSubset : pairs ⊆ box := Finset.filter_subset _ _
  have hdrop :
      (∑ x ∈ pairs, moebiusSquareDiv x.1 * moebiusSquareDiv x.2) ≤
        ∑ x ∈ box, moebiusSquareDiv x.1 * moebiusSquareDiv x.2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hpairsSubset
    intro x _hx _hnot
    exact mul_nonneg (moebiusSquareDiv_nonneg x.1)
      (moebiusSquareDiv_nonneg x.2)
  have hfirst := sum_sq_moebius_div_le_two_thirds hN
  have hsumNonneg : 0 ≤ ∑ n ∈ s, moebiusSquareDiv n :=
    Finset.sum_nonneg fun n _hn ↦ moebiusSquareDiv_nonneg n
  have hrightNonneg :
      0 ≤ (2 / 3 : ℝ) * (Real.log (N : ℝ) + 3) := by
    have hlog : 0 ≤ Real.log (N : ℝ) := by
      exact Real.log_nonneg (by exact_mod_cast hN)
    positivity
  calc
    (∑ n ∈ Finset.Ioc 0 N,
        (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2 *
          (n.divisors.card : ℝ) / (n : ℝ)) ≤
        ∑ n ∈ Finset.Ioc 0 N,
          (moebiusSquareDiv * moebiusSquareDiv) n := by
      apply Finset.sum_le_sum
      intro n _hn
      simpa only [moebiusSquare] using
        moebiusSquare_divisorCard_div_le_convolution n
    _ = ∑ x ∈ pairs,
        moebiusSquareDiv x.1 * moebiusSquareDiv x.2 := by
      simpa only [s, box, pairs] using
        ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter
          moebiusSquareDiv moebiusSquareDiv N
    _ ≤ ∑ x ∈ box,
        moebiusSquareDiv x.1 * moebiusSquareDiv x.2 := hdrop
    _ = ∑ a ∈ s, ∑ b ∈ s, moebiusSquareDiv a * moebiusSquareDiv b :=
      Finset.sum_product' s s
        (fun a b ↦ moebiusSquareDiv a * moebiusSquareDiv b)
    _ = (∑ n ∈ s, moebiusSquareDiv n) ^ 2 := by
      rw [← Finset.sum_mul_sum]
      ring
    _ ≤ ((2 / 3 : ℝ) * (Real.log (N : ℝ) + 3)) ^ 2 := by
      apply (sq_le_sq₀ hsumNonneg hrightNonneg).2
      simpa only [s, moebiusSquareDiv, ArithmeticFunction.coe_mk,
        moebiusSquare] using hfirst
    _ = (4 / 9 : ℝ) * (Real.log (N : ℝ) + 3) ^ 2 := by ring

def squarefreeLcmPairs (Z B : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ioc 0 Z ×ˢ Finset.Ioc 0 Z).filter
    (fun p => Nat.lcm p.1 p.2 ≤ B ∧ Squarefree p.1 ∧ Squarefree p.2)

abbrev GcdDecompositionTriple := Σ _a : ℕ, Σ _b : ℕ, ℕ

def gcdDecompositionTriples (Z B : ℕ) :
    Finset GcdDecompositionTriple :=
  ((Finset.Ioc 0 Z).filter Squarefree).sigma (fun a =>
    ((Finset.Ioc 0 Z).filter Squarefree).sigma (fun b =>
      Finset.Ioc 0 (B / (a * b))))

def decomposeLcmPair (p : ℕ × ℕ) : GcdDecompositionTriple :=
  ⟨p.1 / Nat.gcd p.1 p.2,
    ⟨p.2 / Nat.gcd p.1 p.2, Nat.gcd p.1 p.2⟩⟩

theorem pairMass_eq_card_squarefreeLcmPairs (Z B : ℕ) :
    (∑ d ∈ Finset.Ioc 0 Z,
      ∑ e ∈ (Finset.Ioc 0 Z).filter (fun e => Nat.lcm d e ≤ B),
        (((ArithmeticFunction.moebius d : ℤ) : ℝ)) ^ 2 *
          (((ArithmeticFunction.moebius e : ℤ) : ℝ)) ^ 2) =
      ((squarefreeLcmPairs Z B).card : ℝ) := by
  unfold squarefreeLcmPairs
  rw [Finset.natCast_card_filter, Finset.sum_product]
  simp_rw [← Int.cast_pow, ArithmeticFunction.moebius_sq]
  apply Finset.sum_congr rfl
  intro d _hd
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _he
  by_cases hlcm : Nat.lcm d e ≤ B <;>
    by_cases hdSq : Squarefree d <;>
      by_cases heSq : Squarefree e <;> simp [hlcm, hdSq, heSq]

theorem lcm_eq_gcd_mul_div_mul_div
    {d e : ℕ} (hd : 0 < d) :
    Nat.lcm d e = Nat.gcd d e *
      ((d / Nat.gcd d e) * (e / Nat.gcd d e)) := by
  rw [← (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left e hd)).lcm_eq_mul,
    Nat.lcm_div (Nat.gcd_dvd_left d e) (Nat.gcd_dvd_right d e),
    Nat.mul_div_cancel' ((Nat.gcd_dvd_left d e).trans (Nat.dvd_lcm_left d e))]

theorem card_squarefreeLcmPairs_le_gcdDecompositionTriples
    (Z B : ℕ) :
    (squarefreeLcmPairs Z B).card ≤
      (gcdDecompositionTriples Z B).card := by
  apply Finset.card_le_card_of_injOn decomposeLcmPair
  · intro p hp
    rcases Finset.mem_filter.mp hp with
      ⟨hpProd, hlcm, hdSq, heSq⟩
    rcases Finset.mem_product.mp hpProd with ⟨hdZ, heZ⟩
    have hdPos : 0 < p.1 := (Finset.mem_Ioc.mp hdZ).1
    have hePos : 0 < p.2 := (Finset.mem_Ioc.mp heZ).1
    have hgPos : 0 < Nat.gcd p.1 p.2 :=
      Nat.gcd_pos_of_pos_left p.2 hdPos
    have haPos : 0 < p.1 / Nat.gcd p.1 p.2 :=
      Nat.div_pos
        (Nat.le_of_dvd hdPos (Nat.gcd_dvd_left p.1 p.2)) hgPos
    have hbPos : 0 < p.2 / Nat.gcd p.1 p.2 :=
      Nat.div_pos
        (Nat.le_of_dvd hePos (Nat.gcd_dvd_right p.1 p.2)) hgPos
    have haSq : Squarefree (p.1 / Nat.gcd p.1 p.2) :=
      hdSq.squarefree_of_dvd
        (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left p.1 p.2))
    have hbSq : Squarefree (p.2 / Nat.gcd p.1 p.2) :=
      heSq.squarefree_of_dvd
        (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right p.1 p.2))
    have hlcmEq := lcm_eq_gcd_mul_div_mul_div (e := p.2) hdPos
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨haPos, ?_⟩, haSq⟩, ?_⟩
    · exact (Nat.div_le_self p.1 _).trans (Finset.mem_Ioc.mp hdZ).2
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hbPos, ?_⟩, hbSq⟩, ?_⟩
    · exact (Nat.div_le_self p.2 _).trans (Finset.mem_Ioc.mp heZ).2
    change Nat.gcd p.1 p.2 ∈ Finset.Ioc 0
      (B / ((p.1 / Nat.gcd p.1 p.2) *
        (p.2 / Nat.gcd p.1 p.2)))
    apply Finset.mem_Ioc.mpr
    refine ⟨hgPos, (Nat.le_div_iff_mul_le (Nat.mul_pos haPos hbPos)).2 ?_⟩
    simpa only [← hlcmEq] using hlcm
  · intro p _hp q _hq hpq
    apply Prod.ext
    · have hfirst := congrArg
        (fun x : GcdDecompositionTriple => x.1 * x.2.2) hpq
      calc
        p.1 = (p.1 / Nat.gcd p.1 p.2) * Nat.gcd p.1 p.2 :=
          (Nat.div_mul_cancel (Nat.gcd_dvd_left p.1 p.2)).symm
        _ = (q.1 / Nat.gcd q.1 q.2) * Nat.gcd q.1 q.2 := by
          simpa only [decomposeLcmPair] using hfirst
        _ = q.1 := Nat.div_mul_cancel (Nat.gcd_dvd_left q.1 q.2)
    · have hsecond := congrArg
        (fun x : GcdDecompositionTriple => x.2.1 * x.2.2) hpq
      calc
        p.2 = (p.2 / Nat.gcd p.1 p.2) * Nat.gcd p.1 p.2 :=
          (Nat.div_mul_cancel (Nat.gcd_dvd_right p.1 p.2)).symm
        _ = (q.2 / Nat.gcd q.1 q.2) * Nat.gcd q.1 q.2 := by
          simpa only [decomposeLcmPair] using hsecond
        _ = q.2 := Nat.div_mul_cancel (Nat.gcd_dvd_right q.1 q.2)

theorem card_gcdDecompositionTriples (Z B : ℕ) :
    ((gcdDecompositionTriples Z B).card : ℝ) =
      ∑ a ∈ (Finset.Ioc 0 Z).filter Squarefree,
        ∑ b ∈ (Finset.Ioc 0 Z).filter Squarefree,
          ((B / (a * b) : ℕ) : ℝ) := by
  simp [gcdDecompositionTriples, Finset.card_sigma, Nat.card_Ioc]

theorem sum_inv_squarefree_eq_moebiusSquareMoment (Z : ℕ) :
    (∑ a ∈ (Finset.Ioc 0 Z).filter Squarefree, (a : ℝ)⁻¹) =
      ∑ a ∈ Finset.Ioc 0 Z,
        (((ArithmeticFunction.moebius a : ℤ) : ℝ)) ^ 2 / (a : ℝ) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _ha
  rw [← Int.cast_pow, ArithmeticFunction.moebius_sq]
  by_cases haSq : Squarefree a <;> simp [haSq]

theorem sum_cast_div_le_squarefreeMoment_sq (Z B : ℕ) :
    (∑ a ∈ (Finset.Ioc 0 Z).filter Squarefree,
      ∑ b ∈ (Finset.Ioc 0 Z).filter Squarefree,
        ((B / (a * b) : ℕ) : ℝ)) ≤
      (B : ℝ) *
        (∑ a ∈ (Finset.Ioc 0 Z).filter Squarefree, (a : ℝ)⁻¹) ^ 2 := by
  calc
    _ ≤ ∑ a ∈ (Finset.Ioc 0 Z).filter Squarefree,
        ∑ b ∈ (Finset.Ioc 0 Z).filter Squarefree,
          (B : ℝ) / ((a * b : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro a _ha
      apply Finset.sum_le_sum
      intro b _hb
      exact Nat.cast_div_le
    _ = _ := by
      rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      have ha0 : (a : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).1.ne'
      have hb0 : (b : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1).1.ne'
      push_cast
      field_simp

theorem sum_sq_moebius_pair_lcm_le
    {Z B : ℕ} (hZ : 1 ≤ Z) :
    (∑ d ∈ Finset.Ioc 0 Z,
      ∑ e ∈ (Finset.Ioc 0 Z).filter
        (fun e => Nat.lcm d e ≤ B),
        (((ArithmeticFunction.moebius d : ℤ) : ℝ)) ^ 2 *
          (((ArithmeticFunction.moebius e : ℤ) : ℝ)) ^ 2) ≤
      (B : ℝ) *
        ((2 / 3 : ℝ) * (Real.log (Z : ℝ) + 3)) ^ 2 := by
  rw [pairMass_eq_card_squarefreeLcmPairs]
  have hcardNat := card_squarefreeLcmPairs_le_gcdDecompositionTriples Z B
  have hcardReal :
      ((squarefreeLcmPairs Z B).card : ℝ) ≤
        ((gcdDecompositionTriples Z B).card : ℝ) := by
    exact_mod_cast hcardNat
  have hmoment := sum_sq_moebius_div_le_two_thirds hZ
  have hmoment' :
      (∑ a ∈ (Finset.Ioc 0 Z).filter Squarefree, (a : ℝ)⁻¹) ≤
        (2 / 3 : ℝ) * (Real.log (Z : ℝ) + 3) := by
    rw [sum_inv_squarefree_eq_moebiusSquareMoment]
    exact hmoment
  have hsumNonneg :
      0 ≤ ∑ a ∈ (Finset.Ioc 0 Z).filter Squarefree, (a : ℝ)⁻¹ :=
    Finset.sum_nonneg fun a _ha => inv_nonneg.mpr (Nat.cast_nonneg a)
  have hrightNonneg :
      0 ≤ (2 / 3 : ℝ) * (Real.log (Z : ℝ) + 3) := by
    have hlog : 0 ≤ Real.log (Z : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hZ)
    positivity
  calc
    ((squarefreeLcmPairs Z B).card : ℝ) ≤
        ((gcdDecompositionTriples Z B).card : ℝ) := hcardReal
    _ = ∑ a ∈ (Finset.Ioc 0 Z).filter Squarefree,
        ∑ b ∈ (Finset.Ioc 0 Z).filter Squarefree,
          ((B / (a * b) : ℕ) : ℝ) := card_gcdDecompositionTriples Z B
    _ ≤ (B : ℝ) *
        (∑ a ∈ (Finset.Ioc 0 Z).filter Squarefree, (a : ℝ)⁻¹) ^ 2 :=
      sum_cast_div_le_squarefreeMoment_sq Z B
    _ ≤ (B : ℝ) *
        ((2 / 3 : ℝ) * (Real.log (Z : ℝ) + 3)) ^ 2 := by
      apply mul_le_mul_of_nonneg_left
      · exact (sq_le_sq₀ hsumNonneg hrightNonneg).2 hmoment'
      · positivity

end

section
open scoped ContDiff

open scoped ArithmeticFunction.vonMangoldt

noncomputable def chebyshevProgressionSum (x q a : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 x with n % q = a % q,
    ArithmeticFunction.vonMangoldt n

theorem weightedEndpointRange_nonempty {x : ℕ} (hx : 2 ≤ x) :
    (Finset.Icc 2 x).Nonempty :=
  ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩

noncomputable def characterOrthogonalityKernel (q a n : ℕ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ q,
    χ (a : ZMod q)⁻¹ * χ (n : ZMod q)

theorem characterOrthogonalityKernel_eq_of_coprime
    {q a n : ℕ} [NeZero q] (ha : Nat.Coprime a q) :
    characterOrthogonalityKernel q a n =
      if (a : ZMod q) = (n : ZMod q) then (q.totient : ℂ) else 0 := by
  unfold characterOrthogonalityKernel
  have hunit : IsUnit (a : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    exact ha
  simpa using
    (DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit (n : ZMod q))

theorem characterOrthogonalityKernel_eq_mod_of_coprime
    {q a n : ℕ} [NeZero q] (ha : Nat.Coprime a q) :
    characterOrthogonalityKernel q a n =
      if a % q = n % q then (q.totient : ℂ) else 0 := by
  rw [characterOrthogonalityKernel_eq_of_coprime ha]
  congr 1
  simpa using (ZMod.natCast_eq_natCast_iff' a n q)

theorem inv_totient_mul_characterOrthogonalityKernel
    {q a n : ℕ} [NeZero q] (ha : Nat.Coprime a q) :
    (q.totient : ℂ)⁻¹ * characterOrthogonalityKernel q a n =
      if a % q = n % q then 1 else 0 := by
  rw [characterOrthogonalityKernel_eq_mod_of_coprime ha]
  split_ifs
  · rw [inv_mul_cancel₀]
    norm_num [Nat.totient_pos.mpr q.pos_of_neZero, NeZero.ne q]
  · simp

theorem chebyshevProgressionSum_complex_eq_character_average
    {x q a : ℕ} [NeZero q] (ha : Nat.Coprime a q) :
    (chebyshevProgressionSum x q a : ℂ) =
      (q.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          χ (a : ZMod q)⁻¹ * twistedChebyshevSum x q χ := by
  simp only [chebyshevProgressionSum, twistedChebyshevSum, Complex.ofReal_sum]
  rw [Finset.mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  simp only [← mul_assoc]
  rw [← Finset.sum_mul]
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  change (if n % q = a % q then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) =
    ((q.totient : ℂ)⁻¹ * characterOrthogonalityKernel q a n) *
      (ArithmeticFunction.vonMangoldt n : ℂ)
  rw [inv_totient_mul_characterOrthogonalityKernel ha]
  by_cases h : n % q = a % q
  · have h' : a % q = n % q := h.symm
    rw [ite_eq_left h, ite_eq_left h']
    simp
  · have h' : ¬a % q = n % q := fun h'' => h h''.symm
    rw [ite_eq_right h, ite_eq_right h']
    simp

theorem primitiveCharacter_eq_one_iff
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter = 1 ↔ χ = 1 := by
  constructor
  · intro h
    have hchange := χ.changeLevel_primitiveCharacter
    rw [h, DirichletCharacter.changeLevel_one] at hchange
    exact hchange.symm
  · rintro rfl
    exact DirichletCharacter.primitiveCharacter_one

theorem centeredPrimitive_sub_centered_eq
    {x q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    centeredTwistedChebyshevSum x χ.conductor χ.primitiveCharacter -
        centeredTwistedChebyshevSum x q χ =
      twistedChebyshevSum x χ.conductor χ.primitiveCharacter -
        twistedChebyshevSum x q χ := by
  classical
  simp only [centeredTwistedChebyshevSum]
  by_cases hχ : χ = 1
  · have hp := (primitiveCharacter_eq_one_iff χ).mpr hχ
    simp only [ite_eq_left hχ, ite_eq_left hp]
    ring
  · have hp : χ.primitiveCharacter ≠ 1 := fun hp => hχ ((primitiveCharacter_eq_one_iff χ).mp hp)
    simp only [ite_eq_right hχ, ite_eq_right hp, sub_zero]

theorem chebyshevProgressionSum_sub_global_eq_centered_character_average
    {x q a : ℕ} [NeZero q] (ha : Nat.Coprime a q) :
    ((chebyshevProgressionSum x q a -
        Chebyshev.psi (x : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          χ (a : ZMod q)⁻¹ * centeredTwistedChebyshevSum x q χ := by
  classical
  have hraw := chebyshevProgressionSum_complex_eq_character_average
    (x := x) (q := q) (a := a) ha
  have hone_inv : (1 : DirichletCharacter ℂ q) (a : ZMod q)⁻¹ = 1 := by
    have hunit : IsUnit (a : ZMod q) := by
      rw [ZMod.isUnit_iff_coprime]
      exact ha
    rcases hunit with ⟨u, hu⟩
    rw [← hu]
    rw [ZMod.inv_coe_unit]
    exact MulChar.one_apply_coe (R' := ℂ) (u⁻¹)
  simp_rw [centeredTwistedChebyshevSum]
  simp only [Complex.ofReal_sub, Complex.ofReal_div, hraw]
  rw [Finset.mul_sum]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  simp only [mul_ite, mul_zero, Fintype.sum_ite_eq', hone_inv, one_mul]
  rw [← Finset.mul_sum]
  push_cast
  ring

theorem abs_chebyshevProgressionSum_sub_global_le_centered_average
    {x q a : ℕ} [NeZero q] (ha : Nat.Coprime a q) :
    |chebyshevProgressionSum x q a -
        Chebyshev.psi (x : ℝ) / (q.totient : ℝ)| ≤
      (q.totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          ‖centeredTwistedChebyshevSum x q χ‖ := by
  have hunit : IsUnit (a : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    exact ha
  rcases hunit with ⟨u, hu⟩
  have hχnorm (χ : DirichletCharacter ℂ q) :
      ‖χ (a : ZMod q)⁻¹‖ = 1 := by
    rw [← hu, ZMod.inv_coe_unit]
    exact χ.unit_norm_eq_one (u⁻¹)
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  change ‖((chebyshevProgressionSum x q a -
      Chebyshev.psi (x : ℝ) / (q.totient : ℝ) : ℝ) : ℂ)‖ ≤ _
  rw [chebyshevProgressionSum_sub_global_eq_centered_character_average ha]
  rw [norm_mul]
  have hinvnorm : ‖(q.totient : ℂ)⁻¹‖ = (q.totient : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  rw [hinvnorm]
  apply mul_le_mul_of_nonneg_left
  · apply norm_sum_le_of_le
    intro χ _hχ
    simp only [norm_mul, hχnorm, one_mul, le_refl]
  · positivity

theorem norm_centeredTwistedChebyshevSum_le_log_sq_add_primitive
    {x q : ℕ} (χ : DirichletCharacter ℂ q)
    (hx : 2 ≤ x) (hq : 1 ≤ q) :
    ‖centeredTwistedChebyshevSum x q χ‖ ≤
      (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
        ‖centeredTwistedChebyshevSum
          x χ.conductor χ.primitiveCharacter‖ := by
  have hq0 : q ≠ 0 := by omega
  let : NeZero q := ⟨hq0⟩
  have hdiff := centeredPrimitive_sub_centered_eq (x := x) χ
  have hraw := norm_primitiveTwistedChebyshevSum_sub_le_log_mul_sq χ hx hq
  have hcenter :
      ‖centeredTwistedChebyshevSum
              x χ.conductor χ.primitiveCharacter -
            centeredTwistedChebyshevSum x q χ‖ ≤
        (Real.log ((q * x : ℕ) : ℝ)) ^ 2 := by
    rw [hdiff]
    exact hraw
  calc
    ‖centeredTwistedChebyshevSum x q χ‖ =
        ‖centeredTwistedChebyshevSum
            x χ.conductor χ.primitiveCharacter -
          (centeredTwistedChebyshevSum
              x χ.conductor χ.primitiveCharacter -
            centeredTwistedChebyshevSum x q χ)‖ := by
      congr 1
      ring
    _ ≤ ‖centeredTwistedChebyshevSum
            x χ.conductor χ.primitiveCharacter‖ +
        ‖centeredTwistedChebyshevSum
              x χ.conductor χ.primitiveCharacter -
            centeredTwistedChebyshevSum x q χ‖ := norm_sub_le _ _
    _ ≤ ‖centeredTwistedChebyshevSum
            x χ.conductor χ.primitiveCharacter‖ +
        (Real.log ((q * x : ℕ) : ℝ)) ^ 2 := by
      simpa [add_comm] using
        (add_le_add_left hcenter
          ‖centeredTwistedChebyshevSum
            x χ.conductor χ.primitiveCharacter‖)
    _ = (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
        ‖centeredTwistedChebyshevSum
          x χ.conductor χ.primitiveCharacter‖ := by ring

theorem inv_totient_mul_sum_norm_centered_le_log_sq_add_primitive
    {x q : ℕ} (hx : 2 ≤ x) (hq : 1 ≤ q) :
    (q.totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          ‖centeredTwistedChebyshevSum x q χ‖ ≤
      (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
        (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            ‖centeredTwistedChebyshevSum
              x χ.conductor χ.primitiveCharacter‖ := by
  have hq0 : q ≠ 0 := by omega
  let : NeZero q := ⟨hq0⟩
  have hpoint : ∀ χ : DirichletCharacter ℂ q,
      ‖centeredTwistedChebyshevSum x q χ‖ ≤
        (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
          ‖centeredTwistedChebyshevSum
            x χ.conductor χ.primitiveCharacter‖ := by
    intro χ
    exact norm_centeredTwistedChebyshevSum_le_log_sq_add_primitive χ hx hq
  have hsum :
      ∑ χ : DirichletCharacter ℂ q,
          ‖centeredTwistedChebyshevSum x q χ‖ ≤
        (q.totient : ℝ) * (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
          ∑ χ : DirichletCharacter ℂ q,
            ‖centeredTwistedChebyshevSum
              x χ.conductor χ.primitiveCharacter‖ := by
    calc
      ∑ χ : DirichletCharacter ℂ q,
          ‖centeredTwistedChebyshevSum x q χ‖ ≤
          ∑ χ : DirichletCharacter ℂ q,
            ((Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
              ‖centeredTwistedChebyshevSum
                x χ.conductor χ.primitiveCharacter‖) := by
        apply Finset.sum_le_sum
        intro χ hχ
        exact hpoint χ
      _ = (q.totient : ℝ) * (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
          ∑ χ : DirichletCharacter ℂ q,
            ‖centeredTwistedChebyshevSum
              x χ.conductor χ.primitiveCharacter‖ := by
        rw [Finset.sum_add_distrib]
        have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
          rw [← Nat.card_eq_fintype_card]
          exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
        simp [hcard, Finset.sum_const, nsmul_eq_mul]
  have hphi : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq0)
  have hmul := mul_le_mul_of_nonneg_left hsum
    (inv_nonneg.mpr hphi.le)
  calc
    (q.totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          ‖centeredTwistedChebyshevSum x q χ‖ ≤
      (q.totient : ℝ)⁻¹ *
        ((q.totient : ℝ) * (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
          ∑ χ : DirichletCharacter ℂ q,
            ‖centeredTwistedChebyshevSum
              x χ.conductor χ.primitiveCharacter‖) := hmul
    _ = (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
        (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            ‖centeredTwistedChebyshevSum
              x χ.conductor χ.primitiveCharacter‖ := by
      field_simp [hphi.ne']

theorem abs_chebyshevProgressionSum_sub_global_le_log_sq_add_primitive_average
    {x q a : ℕ} (hx : 2 ≤ x) (hq : 1 ≤ q)
    (ha : Nat.Coprime a q) :
    |chebyshevProgressionSum x q a -
        Chebyshev.psi (x : ℝ) / (q.totient : ℝ)| ≤
      (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
        (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            ‖centeredTwistedChebyshevSum
              x χ.conductor χ.primitiveCharacter‖ := by
  have hq0 : q ≠ 0 := by omega
  let : NeZero q := ⟨hq0⟩
  exact (abs_chebyshevProgressionSum_sub_global_le_centered_average ha).trans
    (inv_totient_mul_sum_norm_centered_le_log_sq_add_primitive hx hq)

noncomputable def vaughanThirdCoefficient
    (U V : ℝ) (t : ℕ) : ℝ :=
  ∑ md ∈ t.divisorsAntidiagonal.filter
      (fun md : ℕ × ℕ ↦
        (md.1 : ℝ) ≤ U ∧ (md.2 : ℝ) ≤ V),
    ArithmeticFunction.vonMangoldt md.1 *
      (ArithmeticFunction.moebius md.2 : ℝ)

theorem abs_vaughanThirdCoefficient_le_log
    (U V : ℝ) (t : ℕ) :
    |vaughanThirdCoefficient U V t| ≤ Real.log t := by
  unfold vaughanThirdCoefficient
  calc
    _ ≤ ∑ md ∈ t.divisorsAntidiagonal.filter
        (fun md : ℕ × ℕ ↦ (md.1 : ℝ) ≤ U ∧ (md.2 : ℝ) ≤ V),
        ArithmeticFunction.vonMangoldt md.1 := by
      rw [← Real.norm_eq_abs]
      apply norm_sum_le_of_le
      intro md _hmd
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
        (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := md.2))
    _ ≤ ∑ md ∈ t.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt md.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun md _hmd _hnot ↦ ArithmeticFunction.vonMangoldt_nonneg)
    _ = ∑ m ∈ t.divisors, ArithmeticFunction.vonMangoldt m :=
      Nat.sum_divisorsAntidiagonal (fun m _d ↦ ArithmeticFunction.vonMangoldt m)
    _ = Real.log t := ArithmeticFunction.vonMangoldt_sum

theorem norm_vaughanThirdCoefficient_le_log
    (U V : ℝ) (t : ℕ) :
    ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ)‖ ≤ Real.log t := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_vaughanThirdCoefficient_le_log U V t

theorem norm_vaughanThirdCoefficient_mul_character_le_log
    (U V : ℝ) (t q : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ) * χ t‖ ≤ Real.log t := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one t)).trans
    (norm_vaughanThirdCoefficient_le_log U V t)

theorem norm_vaughanThirdCoefficient_mul_character_le_log_cutoff
    {U V : ℝ} {t q : ℕ} (χ : DirichletCharacter ℂ q)
    (ht : 0 < t) (htU : (t : ℝ) ≤ U) :
    ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ) * χ t‖ ≤ Real.log U :=
  (norm_vaughanThirdCoefficient_mul_character_le_log U V t q χ).trans
    (Real.log_le_log (by exact_mod_cast ht) htU)

end

section
open scoped ContDiff

abbrev charactersOfConductor (q d : ℕ) :=
  {χ : DirichletCharacter ℂ q // χ.conductor = d}

noncomputable instance charactersOfConductorFintype (q d : ℕ) :
    Fintype (charactersOfConductor q d) := Fintype.ofFinite _

theorem card_primitiveCharacters_le_totient
    {q : ℕ} (hq : 0 < q) :
    Fintype.card (primitiveCharacters q) ≤ q.totient := by
  let : NeZero q := ⟨hq.ne'⟩
  calc
    Fintype.card (primitiveCharacters q) ≤
        Fintype.card (DirichletCharacter ℂ q) :=
      Fintype.card_subtype_le _
    _ = Nat.card (DirichletCharacter ℂ q) :=
      Nat.card_eq_fintype_card.symm
    _ = q.totient :=
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q

noncomputable def primitiveCharactersEquivConductorFiber
    {q d : ℕ} (hq : 0 < q) (hd : d ∣ q) :
    primitiveCharacters d ≃ charactersOfConductor q d := by
  letI : NeZero q := ⟨by omega⟩
  let f : primitiveCharacters d → charactersOfConductor q d := fun ψ ↦
    ⟨DirichletCharacter.changeLevel hd ψ.1, by
      rw [DirichletCharacter.conductor_changeLevel ψ.1 hd]
      exact (DirichletCharacter.isPrimitive_def ψ.1).mp ψ.2⟩
  have hf_injective : Function.Injective f := by
    intro ψ ψ' h
    apply Subtype.ext
    apply DirichletCharacter.changeLevel_injective hd
    exact congrArg Subtype.val h
  have hf_surjective : Function.Surjective f := by
    intro χ
    rcases χ with ⟨χ, hχ⟩
    subst d
    refine ⟨⟨χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive⟩, ?_⟩
    apply Subtype.ext
    exact χ.changeLevel_primitiveCharacter
  exact Equiv.ofBijective f ⟨hf_injective, hf_surjective⟩

theorem sum_characters_of_conductor_eq_sum_primitive
    {q d : ℕ} (hq : 0 < q) (hd : d ∣ q)
    {M : Type*} [AddCommMonoid M]
    (F : DirichletCharacter ℂ q → M) :
    (∑ χ : charactersOfConductor q d, F χ.1) =
      ∑ ψ : primitiveCharacters d,
        F (DirichletCharacter.changeLevel hd ψ.1) := by
  let : NeZero q := ⟨by omega⟩
  apply Fintype.sum_equiv (primitiveCharactersEquivConductorFiber hq hd).symm
      (fun χ : charactersOfConductor q d ↦ F χ.1)
      (fun ψ : primitiveCharacters d ↦
        F (DirichletCharacter.changeLevel hd ψ.1))
  intro χ
  have hχ := (primitiveCharactersEquivConductorFiber hq hd).apply_symm_apply χ
  exact (congrArg (fun z : charactersOfConductor q d ↦ F z.1) hχ).symm

noncomputable def conductorDivisor {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) : q.divisors :=
  ⟨χ.conductor, Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, by omega⟩⟩

noncomputable def conductorFiberEquiv {q : ℕ} (hq : 0 < q)
    (d : q.divisors) :
    {χ : DirichletCharacter ℂ q // conductorDivisor hq χ = d} ≃
      charactersOfConductor q d.1 where
  toFun χ := ⟨χ.1, congrArg Subtype.val χ.2⟩
  invFun χ := ⟨χ.1, Subtype.ext χ.2⟩
  left_inv χ := by
    apply Subtype.ext
    rfl
  right_inv χ := by
    apply Subtype.ext
    rfl

theorem sum_characters_eq_sum_conductor_fibers
    {q : ℕ} (hq : 0 < q)
    {M : Type*} [AddCommMonoid M]
    (F : DirichletCharacter ℂ q → M) :
    (∑ χ : DirichletCharacter ℂ q, F χ) =
      ∑ d : q.divisors,
        ∑ χ : charactersOfConductor q d.1, F χ.1 := by
  let g := conductorDivisor hq
  have hfiber := Fintype.sum_fiberwise g F
  rw [← hfiber]
  apply Fintype.sum_congr
  intro d
  exact Fintype.sum_equiv (conductorFiberEquiv hq d)
    (fun χ : {χ : DirichletCharacter ℂ q // g χ = d} ↦ F χ.1)
    (fun χ : charactersOfConductor q d.1 ↦ F χ.1)
    (fun χ ↦ rfl)

theorem sum_characters_eq_sum_divisor_primitive
    {q : ℕ} (hq : 0 < q)
    {M : Type*} [AddCommMonoid M]
    (F : DirichletCharacter ℂ q → M) :
    (∑ χ : DirichletCharacter ℂ q, F χ) =
      ∑ d : q.divisors,
        ∑ ψ : primitiveCharacters d.1,
          F (DirichletCharacter.changeLevel
            (Nat.dvd_of_mem_divisors d.2) ψ.1) := by
  rw [sum_characters_eq_sum_conductor_fibers hq F]
  apply Fintype.sum_congr
  intro d
  exact sum_characters_of_conductor_eq_sum_primitive hq
    (Nat.dvd_of_mem_divisors d.2) F

def positiveFactorPairs (Q : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ioc 0 Q ×ˢ Finset.Ioc 0 Q).filter
    (fun p ↦ p.1 * p.2 ≤ Q)

theorem sum_positiveFactorPairs_filter_fst_eq_sum_multipliers
    {Q : ℕ} {M : Type*} [AddCommMonoid M]
    (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ → M) :
    (∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦ P p.1),
      f p.1 p.2) =
      ∑ d ∈ Finset.Ioc 0 Q with P d,
        ∑ k ∈ Finset.Ioc 0 (Q / d), f d k := by
  refine Finset.sum_finset_product' _ _ _ ?_
  intro p
  by_cases hp : p.1 = 0
  · simp [positiveFactorPairs, hp]
  have hp0 : 0 < p.1 := Nat.pos_of_ne_zero hp
  have hmul := Nat.le_mul_of_pos_right p.2 hp0
  simp only [positiveFactorPairs, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Ioc, Nat.le_div_iff_mul_le hp0, Nat.mul_comm p.1 p.2]
  by_cases hP : P p.1 <;> simp [hP]
  omega

theorem sum_divisorsAntidiagonal_up_to_eq_sum_positiveFactorPairs
    {Q : ℕ} {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) :
    (∑ q ∈ Finset.Ioc 0 Q,
      ∑ p ∈ q.divisorsAntidiagonal, f p.1 p.2) =
      ∑ p ∈ positiveFactorPairs Q, f p.1 p.2 := by
  let T : Finset ℕ := Finset.Ioc 0 Q
  let g : ℕ × ℕ → ℕ := fun p ↦ p.1 * p.2
  have hmaps : ∀ p ∈ positiveFactorPairs Q, g p ∈ T := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp, hprod⟩
    rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
    rw [Finset.mem_Ioc] at hp₁ hp₂
    exact Finset.mem_Ioc.mpr ⟨Nat.mul_pos hp₁.1 hp₂.1, hprod⟩
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := positiveFactorPairs Q) (t := T) hmaps
    (fun p ↦ f p.1 p.2)
  rw [← hfiber]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le (N := Q)]
  · apply Finset.sum_congr
    · ext p
      simp only [positiveFactorPairs, g, Finset.mem_filter]
      constructor
      · rintro ⟨hp, hprod⟩
        exact ⟨⟨hp, hprod.le.trans (Finset.mem_Ioc.mp hq).2⟩, hprod⟩
      · rintro ⟨⟨hp, _⟩, hprod⟩
        exact ⟨hp, hprod⟩
    · intro p _
      rfl
  · exact (Finset.mem_Ioc.mp hq).1.ne'
  · exact (Finset.mem_Ioc.mp hq).2

theorem sum_divisors_up_to_eq_sum_positiveFactorPairs
    {Q : ℕ} {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) :
    (∑ q ∈ Finset.Ioc 0 Q,
      ∑ d ∈ q.divisors, f q d) =
      ∑ p ∈ positiveFactorPairs Q,
        f (p.1 * p.2) p.1 := by
  calc
    (∑ q ∈ Finset.Ioc 0 Q, ∑ d ∈ q.divisors, f q d) =
        ∑ q ∈ Finset.Ioc 0 Q,
          ∑ p ∈ q.divisorsAntidiagonal,
            f (p.1 * p.2) p.1 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [← Nat.sum_divisorsAntidiagonal
        (f := fun d _k ↦ f q d)]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Nat.mem_divisorsAntidiagonal] at hp
      rw [hp.1]
    _ = _ :=
      sum_divisorsAntidiagonal_up_to_eq_sum_positiveFactorPairs
        (fun d k ↦ f (d * k) d)

theorem sum_primitive_conductors_up_to_eq_sum_positiveFactorPairs
    {Q : ℕ} {M : Type*} [AddCommMonoid M]
    (F : ∀ {q d : ℕ}, d ∣ q → primitiveCharacters d → M) :
    (∑ q ∈ Finset.Ioc 0 Q,
      ∑ d : q.divisors,
        ∑ ψ : primitiveCharacters d.1,
          F (Nat.dvd_of_mem_divisors d.2) ψ) =
      ∑ p ∈ positiveFactorPairs Q,
        ∑ ψ : primitiveCharacters p.1,
          F (Nat.dvd_mul_right p.1 p.2) ψ := by
  let f : ℕ → ℕ → M := fun q d ↦
    if h : d ∣ q then
      ∑ ψ : primitiveCharacters d, F h ψ
    else 0
  have hdiv :
      (∑ q ∈ Finset.Ioc 0 Q,
        ∑ d : q.divisors,
          ∑ ψ : primitiveCharacters d.1,
            F (Nat.dvd_of_mem_divisors d.2) ψ) =
        ∑ q ∈ Finset.Ioc 0 Q,
          ∑ d ∈ q.divisors, f q d := by
    apply Finset.sum_congr rfl
    intro q hq
    calc
      (∑ d : q.divisors,
          ∑ ψ : primitiveCharacters d.1,
            F (Nat.dvd_of_mem_divisors d.2) ψ) =
          ∑ d : q.divisors, f q d.1 := by
        apply Fintype.sum_congr
        intro d
        simp only [f, dite_eq_left (Nat.dvd_of_mem_divisors d.2)]
      _ = ∑ d ∈ q.divisors, f q d :=
        (Finset.sum_subtype q.divisors
          (fun _ ↦ Iff.rfl) (f q)).symm
  rw [hdiv, sum_divisors_up_to_eq_sum_positiveFactorPairs]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [f, dite_eq_left (Nat.dvd_mul_right p.1 p.2)]

noncomputable def centeredProgressionDiscrepancy
    (x q a : ℕ) : ℝ :=
  |chebyshevProgressionSum x q a -
    Chebyshev.psi (x : ℝ) / (q.totient : ℝ)|

noncomputable def maxCenteredProgressionDiscrepancy
    (x q : ℕ) : ℝ :=
  if hq : 0 < q then
    (coprimeResidues q).sup' (coprimeResidues_nonempty hq)
      (centeredProgressionDiscrepancy x q)
  else 0

noncomputable def maxCenteredProgressionDiscrepancyUpTo
    (x q : ℕ) : ℝ :=
  if hx : 2 ≤ x then
    (Finset.Icc 2 x).sup' (weightedEndpointRange_nonempty hx)
      (fun y ↦ maxCenteredProgressionDiscrepancy y q)
  else 0

theorem maxCenteredProgressionDiscrepancyUpTo_eq_sup_endpoint_residues
    {x q : ℕ} (hx : 2 ≤ x) (hq : 0 < q) :
    maxCenteredProgressionDiscrepancyUpTo x q =
      (Finset.Icc 2 x).sup' (weightedEndpointRange_nonempty hx) (fun y ↦
        (coprimeResidues q).sup' (coprimeResidues_nonempty hq) (fun a ↦
          |chebyshevProgressionSum y q a -
            Chebyshev.psi (y : ℝ) / (q.totient : ℝ)|)) := by
  simp only [maxCenteredProgressionDiscrepancyUpTo, dite_eq_left hx,
    maxCenteredProgressionDiscrepancy, dite_eq_left hq]
  rfl

theorem sum_allModuli_log_sq_le
    (x Q : ℕ) (hx : 2 ≤ x) :
    (∑ q ∈ Finset.Icc 1 Q,
      Real.log ((q * x : ℕ) : ℝ) ^ 2) ≤
      (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q, Real.log ((Q * x : ℕ) : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      apply pow_le_pow_left₀ (Real.log_natCast_nonneg _)
      apply Real.log_le_log
      · exact_mod_cast Nat.mul_pos (Finset.mem_Icc.mp hq).1 (Nat.zero_lt_of_lt hx)
      · exact_mod_cast Nat.mul_le_mul_right x (Finset.mem_Icc.mp hq).2
    _ = _ := by simp [nsmul_eq_mul]

theorem one_div_nat_sq_le_two_mul_telescoping
    {m : ℕ} (hm : 0 < m) :
    (1 : ℝ) / (m : ℝ) ^ 2 ≤
      2 * ((1 : ℝ) / m - 1 / (m + 1)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmOneR : (1 : ℝ) ≤ m := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hm.ne')
  have hm1R : (0 : ℝ) < m + 1 := by positivity
  field_simp [ne_of_gt hmR, ne_of_gt hm1R]
  ring_nf
  nlinarith

theorem sum_Ico_one_div_nat_sq_le
    {D Q : ℕ} (hD : 0 < D) (hDQ : D ≤ Q) :
    (∑ m ∈ Finset.Ico D Q, (1 : ℝ) / (m : ℝ) ^ 2) ≤
      2 / (D : ℝ) := by
  calc
    (∑ m ∈ Finset.Ico D Q, (1 : ℝ) / (m : ℝ) ^ 2) ≤
        ∑ m ∈ Finset.Ico D Q,
          2 * ((1 : ℝ) / m - 1 / (m + 1)) := by
      apply Finset.sum_le_sum
      intro m hm
      exact one_div_nat_sq_le_two_mul_telescoping
        (lt_of_lt_of_le hD (Finset.mem_Ico.mp hm).1)
    _ = 2 * ((1 : ℝ) / D - 1 / Q) := by
      rw [← Finset.mul_sum]
      have htel := Finset.sum_Ico_sub (fun m : ℕ => -((1 : ℝ) / m)) hDQ
      simpa only [neg_sub_neg, Nat.cast_add, Nat.cast_one] using
        congrArg (fun x : ℝ => 2 * x) htel
    _ ≤ 2 / (D : ℝ) := by
      have hQnonneg : (0 : ℝ) ≤ 1 / Q := by positivity
      have hle : 2 * ((1 : ℝ) / D - 1 / Q) ≤ 2 * (1 / D) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ hQnonneg) (by norm_num)
      calc
        2 * ((1 : ℝ) / D - 1 / Q) ≤ 2 * (1 / D) := hle
        _ = 2 / (D : ℝ) := by ring

theorem squarefree_le_totient_mul_card_divisors
    {n : ℕ} (hn : Squarefree n) :
    n ≤ n.totient * n.divisors.card := by
  have hn0 : n ≠ 0 := hn.ne_zero
  have htot : n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul,
      Nat.prod_primeFactors_of_squarefree hn,
      Nat.div_self (Nat.pos_of_ne_zero hn0), one_mul]
  have hcard : n.divisors.card = ∏ p ∈ n.primeFactors, 2 := by
    rw [Nat.card_divisors hn0]
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_eq_one_of_squarefree hn
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
  calc
    n = ∏ p ∈ n.primeFactors, p :=
      (Nat.prod_primeFactors_of_squarefree hn).symm
    _ ≤ ∏ p ∈ n.primeFactors, ((p - 1) * 2) := by
      refine Finset.prod_le_prod ?_
      intro p hp
      have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
      omega
    _ = (∏ p ∈ n.primeFactors, (p - 1)) *
        ∏ p ∈ n.primeFactors, 2 := by
      rw [Finset.prod_mul_distrib]
    _ = n.totient * n.divisors.card := by rw [htot, hcard]

theorem inv_totient_le_card_divisors_div
    {n : ℕ} (hn : Squarefree n) :
    (Nat.totient n : ℝ)⁻¹ ≤ (n.divisors.card : ℝ) / n := by
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn.ne_zero
  rw [inv_eq_one_div, div_le_div_iff₀
    (by exact_mod_cast Nat.totient_pos.mpr hnpos) (by exact_mod_cast hnpos)]
  exact_mod_cast (by simpa [mul_comm] using squarefree_le_totient_mul_card_divisors hn)

noncomputable def squarefreeInvNatTotientSum (Q : ℕ) : ℝ := by
  classical
  exact ∑ d ∈ Finset.Icc 1 Q,
    if Squarefree d then (1 : ℝ) / ((d : ℝ) * Nat.totient d) else 0

def boundedPositiveProductPairs (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q)).filter
    (fun ab => ab.1 * ab.2 ≤ Q)

theorem sum_card_divisors_div_sq_eq_productPairSum (Q : ℕ) :
    (∑ n ∈ Finset.Icc 1 Q, (n.divisors.card : ℝ) / (n : ℝ) ^ 2) =
      ∑ ab ∈ boundedPositiveProductPairs Q,
        (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2) := by
  have h := sum_divisors_up_to_eq_sum_positiveFactorPairs (Q := Q)
    (fun n _ => (1 : ℝ) / (n : ℝ) ^ 2)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div, Nat.cast_mul, mul_pow] at h
  simpa only [boundedPositiveProductPairs, positiveFactorPairs,
    ← Finset.Icc_add_one_left_eq_Ioc, Nat.zero_add] using h

theorem sum_card_divisors_div_sq_le_four (Q : ℕ) :
    (∑ n ∈ Finset.Icc 1 Q, (n.divisors.card : ℝ) / (n : ℝ) ^ 2) ≤ 4 := by
  rw [sum_card_divisors_div_sq_eq_productPairSum]
  calc
    (∑ ab ∈ boundedPositiveProductPairs Q,
        (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2)) ≤
        ∑ ab ∈ (Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q),
          (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro ab hab habNot
        positivity
    _ = (∑ a ∈ Finset.Icc 1 Q, (1 : ℝ) / (a : ℝ) ^ 2) ^ 2 := by
      rw [Finset.sum_product]
      calc
        (∑ a ∈ Finset.Icc 1 Q, ∑ b ∈ Finset.Icc 1 Q,
            (1 : ℝ) / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) =
            ∑ a ∈ Finset.Icc 1 Q,
              ((1 : ℝ) / (a : ℝ) ^ 2) *
                (∑ b ∈ Finset.Icc 1 Q, (1 : ℝ) / (b : ℝ) ^ 2) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b hb
          ring
        _ = (∑ a ∈ Finset.Icc 1 Q, (1 : ℝ) / (a : ℝ) ^ 2) ^ 2 := by
          rw [← Finset.sum_mul, pow_two]
    _ ≤ 4 := by
      have htail := sum_Ico_one_div_nat_sq_le (D := 1) (Q := Q + 1)
        Nat.zero_lt_one (by omega)
      have hsum : (∑ a ∈ Finset.Icc 1 Q,
          (1 : ℝ) / (a : ℝ) ^ 2) ≤ 2 := by
        have hinterval : Finset.Ico 1 (Q + 1) = Finset.Icc 1 Q := by
          ext x
          simp
        rw [hinterval] at htail
        norm_num at htail
        simpa only [one_div] using htail
      have hnonneg : 0 ≤ ∑ a ∈ Finset.Icc 1 Q,
          (1 : ℝ) / (a : ℝ) ^ 2 := by
        apply Finset.sum_nonneg
        intro a ha
        exact div_nonneg zero_le_one (sq_nonneg (a : ℝ))
      nlinarith

theorem squarefreeInvNatTotientSum_le_four (Q : ℕ) :
    squarefreeInvNatTotientSum Q ≤ 4 := by
  unfold squarefreeInvNatTotientSum
  calc
    (∑ d ∈ Finset.Icc 1 Q,
        if Squarefree d then (1 : ℝ) / ((d : ℝ) * Nat.totient d) else 0) ≤
        ∑ d ∈ Finset.Icc 1 Q,
          (d.divisors.card : ℝ) / (d : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro d hd
      by_cases hsq : Squarefree d
      · rw [ite_eq_left hsq]
        have hinv := inv_totient_le_card_divisors_div hsq
        have hdNonneg : (0 : ℝ) ≤ 1 / d := by positivity
        calc
          (1 : ℝ) / ((d : ℝ) * Nat.totient d) =
              (1 / (d : ℝ)) * (Nat.totient d : ℝ)⁻¹ := by ring
          _ ≤ (1 / (d : ℝ)) * ((d.divisors.card : ℝ) / d) :=
            mul_le_mul_of_nonneg_left hinv hdNonneg
          _ = (d.divisors.card : ℝ) / (d : ℝ) ^ 2 := by ring
      · rw [ite_eq_right hsq]
        positivity
    _ ≤ 4 := sum_card_divisors_div_sq_le_four Q

theorem squarefree_div_totient_eq_sum_divisors_inv_totient
    {n : ℕ} (hn : Squarefree n) :
    (n : ℝ) / (Nat.totient n : ℝ) =
      ∑ a ∈ n.divisors, (Nat.totient a : ℝ)⁻¹ := by
  classical
  have hn0 : n ≠ 0 := hn.ne_zero
  have hterm : ∀ a ∈ n.divisors,
      (Nat.totient a : ℝ)⁻¹ =
        (Nat.totient (n / a) : ℝ) / (Nat.totient n : ℝ) := by
    intro a ha
    have hadvd : a ∣ n := Nat.dvd_of_mem_divisors ha
    have hmul : a * (n / a) = n := Nat.mul_div_cancel' hadvd
    have hcop : Nat.Coprime a (n / a) := by
      apply Nat.coprime_of_squarefree_mul
      rwa [hmul]
    have hphi : Nat.totient n =
        Nat.totient a * Nat.totient (n / a) := by
      calc
        Nat.totient n = Nat.totient (a * (n / a)) :=
          congrArg Nat.totient hmul.symm
        _ = Nat.totient a * Nat.totient (n / a) := Nat.totient_mul hcop
    have hapos : 0 < a := Nat.pos_of_mem_divisors ha
    have hqpos : 0 < n / a := Nat.div_pos
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hadvd) hapos
    have hphiA0 : (Nat.totient a : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Nat.totient_pos.mpr hapos))
    have hphiQ0 : (Nat.totient (n / a) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Nat.totient_pos.mpr hqpos))
    rw [hphi]
    push_cast
    field_simp
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_div]
  have hsum : (∑ a ∈ n.divisors,
      (Nat.totient (n / a) : ℝ)) = (n : ℝ) := by
    exact_mod_cast
      (Nat.sum_div_divisors n Nat.totient).trans (Nat.sum_totient n)
  rw [hsum]

theorem div_totient_eq_radical_div_totient_radical {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / (n.totient : ℝ) =
      ((UniqueFactorizationMonoid.radical (M := ℕ) n : ℕ) : ℝ) /
        (Nat.totient
          (UniqueFactorizationMonoid.radical (M := ℕ) n) : ℝ) := by
  let r : ℕ := UniqueFactorizationMonoid.radical (M := ℕ) n
  have hr : 0 < r := Nat.radical_pos n
  have hphiNQ : (n.totient : ℚ) =
      (n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors n
  have hphiRQ : (r.totient : ℚ) =
      (r : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) := by
    rw [Nat.totient_eq_mul_prod_factors r]
    congr 2
    exact Nat.primeFactors_radical n
  have hphiN : (n.totient : ℝ) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa using congrArg (Rat.castHom ℝ) hphiNQ
  have hphiR : (r.totient : ℝ) =
      (r : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa using congrArg (Rat.castHom ℝ) hphiRQ
  have hphiN0 : (n.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hn).ne'
  have hphiR0 : (r.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hr).ne'
  apply (div_eq_div_iff hphiN0 hphiR0).2
  rw [hphiN, hphiR]
  ring

theorem inv_totient_eq_sum_squarefree_divisors
    {n : ℕ} (hn : 0 < n) :
    (Nat.totient n : ℝ)⁻¹ =
      ∑ d ∈ n.divisors.filter Squarefree,
        (1 : ℝ) / ((n : ℝ) * Nat.totient d) := by
  let r : ℕ := UniqueFactorizationMonoid.radical (M := ℕ) n
  have hr : 0 < r := Nat.radical_pos n
  have hratio := div_totient_eq_radical_div_totient_radical hn
  have hfilter : n.divisors.filter Squarefree = r.divisors := by
    ext d
    constructor
    · intro hd
      have hdf := Finset.mem_filter.mp hd
      have hdn := (Nat.mem_divisors.mp hdf.1).1
      have hdr : d ∣ r :=
        (UniqueFactorizationMonoid.dvd_radical_iff
          hdf.2.isRadical hn.ne').2 hdn
      exact Nat.mem_divisors.mpr ⟨hdr, (Nat.radical_pos n).ne'⟩
    · intro hd
      have hdr := (Nat.mem_divisors.mp hd).1
      have hsq : Squarefree d :=
        UniqueFactorizationMonoid.squarefree_radical.squarefree_of_dvd hdr
      have hdn : d ∣ n :=
        (UniqueFactorizationMonoid.dvd_radical_iff
          hsq.isRadical hn.ne').1 hdr
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hdn, hn.ne'⟩, hsq⟩
  have hsum := squarefree_div_totient_eq_sum_divisors_inv_totient
    (UniqueFactorizationMonoid.squarefree_radical (a := n))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    (Nat.totient n : ℝ)⁻¹ =
        (1 / (n : ℝ)) * ((n : ℝ) / Nat.totient n) := by field_simp
    _ = (1 / (n : ℝ)) * ((r : ℝ) / Nat.totient r) := by
      rw [show r = UniqueFactorizationMonoid.radical (M := ℕ) n by rfl]
      rw [hratio]
    _ = (1 / (n : ℝ)) *
        ∑ d ∈ r.divisors, (Nat.totient d : ℝ)⁻¹ := by rw [hsum]
    _ = ∑ d ∈ n.divisors.filter Squarefree,
        (1 : ℝ) / ((n : ℝ) * Nat.totient d) := by
      rw [hfilter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring

def squarefreePositiveDivisors (K : ℕ) : Finset ℕ :=
  (Finset.Icc 1 K).filter Squarefree

noncomputable def reciprocalTotientPrefix (K : ℕ) : ℝ := by
  classical
  exact ∑ k ∈ Finset.Ioc 0 K, (Nat.totient k : ℝ)⁻¹

theorem reciprocalTotientPrefix_le_coefficient_mul_harmonic (K : ℕ) :
    reciprocalTotientPrefix K ≤
      squarefreeInvNatTotientSum K * ((harmonic K : ℚ) : ℝ) := by
  classical
  let S : Finset (Σ _n : ℕ, ℕ) :=
    (Finset.Ioc 0 K).sigma (fun n => n.divisors.filter Squarefree)
  let f : (Σ _n : ℕ, ℕ) → ℕ × ℕ :=
    fun x => (x.2, x.1 / x.2)
  let A : Finset ℕ := squarefreePositiveDivisors K
  let B : Finset ℕ := Finset.Icc 1 K
  let g : ℕ × ℕ → ℝ := fun ab =>
    (1 : ℝ) / ((ab.1 : ℝ) * Nat.totient ab.1) * (1 / (ab.2 : ℝ))
  have hinj : Set.InjOn f S := by
    intro x hx y hy hxy
    have hxmem := Finset.mem_sigma.mp hx
    have hymem := Finset.mem_sigma.mp hy
    have hd : x.2 = y.2 := congrArg Prod.fst hxy
    have hprod : x.2 * (x.1 / x.2) = y.2 * (y.1 / y.2) :=
      congrArg (fun z : ℕ × ℕ => z.1 * z.2) hxy
    apply Sigma.ext
    · calc
        x.1 = x.2 * (x.1 / x.2) :=
          (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors
            (Finset.mem_filter.mp hxmem.2).1)).symm
        _ = y.2 * (y.1 / y.2) := hprod
        _ = y.1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors
          (Finset.mem_filter.mp hymem.2).1)
    · simp [hd]
  have himage : S.image f ⊆ A ×ˢ B := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hxmem := Finset.mem_sigma.mp hx
    have hn := Finset.mem_Ioc.mp hxmem.1
    have hdmem := Finset.mem_filter.mp hxmem.2
    have hdvd := Nat.dvd_of_mem_divisors hdmem.1
    have hnpos : 0 < x.1 := hn.1
    have hdpos : 0 < x.2 := Nat.pos_of_dvd_of_pos hdvd hnpos
    have hdle : x.2 ≤ x.1 := Nat.le_of_dvd hnpos hdvd
    have hmpos : 0 < x.1 / x.2 := Nat.div_pos hdle hdpos
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hdpos, hdle.trans hn.2⟩, hdmem.2⟩, ?_⟩
    exact Finset.mem_Icc.mpr
      ⟨hmpos, (Nat.div_le_self _ _).trans hn.2⟩
  calc
    reciprocalTotientPrefix K =
        ∑ n ∈ Finset.Ioc 0 K,
          ∑ d ∈ n.divisors.filter Squarefree,
            (1 : ℝ) / ((n : ℝ) * Nat.totient d) := by
      unfold reciprocalTotientPrefix
      apply Finset.sum_congr rfl
      intro n hn
      exact inv_totient_eq_sum_squarefree_divisors (Finset.mem_Ioc.mp hn).1
    _ = ∑ x ∈ S, (1 : ℝ) / ((x.1 : ℝ) * Nat.totient x.2) := by
      unfold S
      rw [Finset.sum_sigma']
    _ = ∑ x ∈ S, g (f x) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hxmem := Finset.mem_sigma.mp hx
      have hdvd := Nat.dvd_of_mem_divisors
        (Finset.mem_filter.mp hxmem.2).1
      have hprod : x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' hdvd
      have hprodR : (x.1 : ℝ) =
          (x.2 : ℝ) * (x.1 / x.2 : ℕ) := by
        exact_mod_cast hprod.symm
      dsimp [g, f]
      rw [hprodR]
      ring
    _ = ∑ z ∈ S.image f, g z := by
      rw [Finset.sum_image]
      intro a ha b hb hab
      exact hinj ha hb hab
    _ ≤ ∑ z ∈ A ×ˢ B, g z := by
      apply Finset.sum_le_sum_of_subset_of_nonneg himage
      intro z hz hznot
      unfold g
      positivity
    _ = squarefreeInvNatTotientSum K * ((harmonic K : ℚ) : ℝ) := by
      unfold A B g squarefreePositiveDivisors
      rw [Finset.sum_product]
      calc
        (∑ d ∈ (Finset.Icc 1 K).filter Squarefree,
            ∑ m ∈ Finset.Icc 1 K,
              (1 : ℝ) / ((d : ℝ) * Nat.totient d) *
                (1 / (m : ℝ))) =
            ∑ d ∈ (Finset.Icc 1 K).filter Squarefree,
              ((1 : ℝ) / ((d : ℝ) * Nat.totient d)) *
                (∑ m ∈ Finset.Icc 1 K, (1 / (m : ℝ))) := by
          apply Finset.sum_congr rfl
          intro d hd
          rw [Finset.mul_sum]
        _ = (∑ d ∈ Finset.Icc 1 K,
              if Squarefree d then
                (1 : ℝ) / ((d : ℝ) * Nat.totient d) else 0) *
            (∑ m ∈ Finset.Icc 1 K, (1 / (m : ℝ))) := by
          rw [← Finset.sum_filter]
          rw [Finset.sum_mul]
        _ = squarefreeInvNatTotientSum K * ((harmonic K : ℚ) : ℝ) := by
          rw [show (∑ d ∈ Finset.Icc 1 K,
                if Squarefree d then
                  (1 : ℝ) / ((d : ℝ) * Nat.totient d) else 0) =
              squarefreeInvNatTotientSum K by rfl]
          rw [harmonic_eq_sum_Icc]
          norm_num [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

theorem reciprocalTotientPrefix_le_four_mul_harmonic (K : ℕ) :
    reciprocalTotientPrefix K ≤ 4 * ((harmonic K : ℚ) : ℝ) :=
  (reciprocalTotientPrefix_le_coefficient_mul_harmonic K).trans
    (mul_le_mul_of_nonneg_right (squarefreeInvNatTotientSum_le_four K)
      (by unfold harmonic; positivity))

theorem reciprocalTotientPrefix_le_four_mul_one_add_log
    {K : ℕ} (hK : 0 < K) :
    reciprocalTotientPrefix K ≤ 4 * (1 + Real.log K) := by
  calc
    reciprocalTotientPrefix K ≤ 4 * ((harmonic K : ℚ) : ℝ) :=
      reciprocalTotientPrefix_le_four_mul_harmonic K
    _ ≤ 4 * (1 + Real.log K) := by
      apply mul_le_mul_of_nonneg_left
      · have hKreal : (0 : ℝ) < K := by exact_mod_cast hK
        simpa [ne_of_gt hKreal] using harmonic_le_one_add_log K
      · norm_num

theorem inv_totient_mul_le_mul_inv_totient
    {d k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    ((d * k).totient : ℝ)⁻¹ ≤
      (d.totient : ℝ)⁻¹ * (k.totient : ℝ)⁻¹ := by
  rw [← mul_inv]
  exact inv_anti₀
    (by exact_mod_cast mul_pos (Nat.totient_pos.mpr hd) (Nat.totient_pos.mpr hk))
    (by exact_mod_cast Nat.totient_super_multiplicative d k)

theorem sum_inv_totient_mul_le_inv_totient_mul_sum
    (Q d : ℕ) (hd : 0 < d) :
    (∑ k ∈ Finset.Ioc 0 (Q / d),
      ((d * k).totient : ℝ)⁻¹) ≤
      (d.totient : ℝ)⁻¹ *
        ∑ k ∈ Finset.Ioc 0 (Q / d),
          (k.totient : ℝ)⁻¹ := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk =>
    inv_totient_mul_le_mul_inv_totient hd (Finset.mem_Ioc.mp hk).1

theorem primitiveCharacter_ne_one_of_one_lt
    {d : ℕ} (hd : 1 < d) (ψ : primitiveCharacters d) :
    ψ.1 ≠ (1 : DirichletCharacter ℂ d) := by
  let : NeZero d := ⟨by omega⟩
  intro hψ
  have hconductorOne : ψ.1.conductor = 1 :=
    (DirichletCharacter.eq_one_iff_conductor_eq_one).mp hψ
  have hconductorLevel : ψ.1.conductor = d :=
    (DirichletCharacter.isPrimitive_def ψ.1).mp ψ.2
  omega

theorem centeredTwistedChebyshevSum_eq_twisted_of_primitive
    {y d : ℕ} (hd : 1 < d) (ψ : primitiveCharacters d) :
    centeredTwistedChebyshevSum y d ψ.1 =
      twistedChebyshevSum y d ψ.1 := by
  classical
  simp [centeredTwistedChebyshevSum,
    primitiveCharacter_ne_one_of_one_lt hd ψ]

noncomputable def primitiveRawEndpointMaximum
    (x d : ℕ) (ψ : primitiveCharacters d) : ℝ :=
  if hx : 2 ≤ x then
    (Finset.Icc 2 x).sup' (weightedEndpointRange_nonempty hx)
      (fun y ↦ ‖twistedChebyshevSum y d ψ.1‖)
  else 0

theorem primitiveRawEndpointMaximum_nonneg
    (x d : ℕ) (ψ : primitiveCharacters d) :
    0 ≤ primitiveRawEndpointMaximum x d ψ := by
  unfold primitiveRawEndpointMaximum
  split_ifs with hx
  · exact (norm_nonneg _).trans (Finset.le_sup'
      (fun y ↦ ‖twistedChebyshevSum y d ψ.1‖)
      (weightedEndpointRange_nonempty hx).choose_spec)
  · rfl

theorem sum_primitiveRawEndpointMaximum_nonneg (x d : ℕ) :
    0 ≤ ∑ ψ : primitiveCharacters d,
      primitiveRawEndpointMaximum x d ψ := by
  apply Finset.sum_nonneg
  intro ψ hψ
  exact primitiveRawEndpointMaximum_nonneg x d ψ

noncomputable local instance realCutoffDecidableForMeanNormalization
    (Q1 : ℝ) : DecidablePred (fun q : ℕ ↦ Q1 < (q : ℝ)) :=
  Classical.decPred _

end

section
open scoped ContDiff

noncomputable def vaughanSecondTermIndices (V : ℝ) (y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 y).filter (fun d : ℕ ↦ (d : ℝ) ≤ V)

def vaughanSecondTermFactorPairs (y : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ioc 0 y ×ˢ Finset.Ioc 0 y).filter
    (fun p ↦ p.1 * p.2 ≤ y)

theorem sum_divisorsAntidiagonal_up_to_eq_sum_secondTermFactorPairs
    {y : ℕ} {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) :
    (∑ n ∈ Finset.Ioc 0 y,
      ∑ p ∈ n.divisorsAntidiagonal, f p.1 p.2) =
      ∑ p ∈ vaughanSecondTermFactorPairs y, f p.1 p.2 :=
  sum_divisorsAntidiagonal_up_to_eq_sum_positiveFactorPairs f

theorem mem_secondTermFactorPairs_filter_iff
    {V : ℝ} {y : ℕ} (p : ℕ × ℕ) :
    p ∈ (vaughanSecondTermFactorPairs y).filter
        (fun p ↦ (p.2 : ℝ) ≤ V) ↔
      p.2 ∈ vaughanSecondTermIndices V y ∧
        p.1 ∈ Finset.Icc 1 (y / p.2) := by
  by_cases hp : p.2 = 0
  · simp [vaughanSecondTermFactorPairs, vaughanSecondTermIndices, hp]
  have hp0 : 0 < p.2 := Nat.pos_of_ne_zero hp
  have hmul := Nat.le_mul_of_pos_right p.1 hp0
  simp only [vaughanSecondTermFactorPairs, vaughanSecondTermIndices,
    Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Finset.mem_Icc,
    Nat.le_div_iff_mul_le hp0]
  by_cases hV : (p.2 : ℝ) ≤ V <;> simp [hV]
  omega

theorem card_vaughanSecondTermIndices_le_cutoff
    {V : ℝ} (hV : 1 ≤ V) (y : ℕ) :
    ((vaughanSecondTermIndices V y).card : ℝ) ≤ V := by
  have hsubset : vaughanSecondTermIndices V y ⊆ Finset.Icc 1 ⌊V⌋₊ := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdy, hdV⟩
    exact Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hdy).1, Nat.le_floor hdV⟩
  have hcard := Finset.card_le_card hsubset
  calc
    ((vaughanSecondTermIndices V y).card : ℝ) ≤
        ((Finset.Icc 1 ⌊V⌋₊).card : ℝ) := by exact_mod_cast hcard
    _ = (⌊V⌋₊ : ℝ) := by simp [Nat.card_Icc]
    _ ≤ V := Nat.floor_le (zero_le_one.trans hV)

noncomputable def dirichletCharacterSuffixMaximum
    (x b q : ℕ) (χ : DirichletCharacter ℂ q) : ℝ :=
  if hx : 1 ≤ x then
    (Finset.Icc 1 x).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
      (fun a ↦ ‖dirichletCharacterIntervalSum a b q χ‖)
  else 0

theorem sum_log_sub_log_natPred_Icc (H : ℕ) :
    (∑ a ∈ Finset.Icc 2 H,
      (Real.log a - Real.log ((a - 1 : ℕ) : ℝ))) = Real.log H := by
  induction H with
  | zero => simp
  | succ H ih =>
      by_cases hH : 2 ≤ H + 1
      · rw [Finset.sum_Icc_succ_top hH, ih]
        have hpred : H + 1 - 1 = H := by omega
        rw [hpred]
        ring
      · have hzero : H = 0 := by omega
        subst H
        simp

theorem sum_character_mul_log_eq_sum_logIncrement_mul_suffixes
    (H q : ℕ) (χ : DirichletCharacter ℂ q) :
    (∑ h ∈ Finset.Icc 1 H, χ h * (Real.log h : ℂ)) =
      ∑ a ∈ Finset.Icc 2 H,
        ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          dirichletCharacterIntervalSum a H q χ := by
  have htail (a : ℕ) (ha : a ∈ Finset.Icc 2 H) :
      dirichletCharacterIntervalSum a H q χ =
        ∑ h ∈ Finset.Icc 1 H, if a ≤ h then χ h else 0 := by
    have hfinset :
        Finset.Icc a H =
          (Finset.Icc 1 H).filter (fun h : ℕ ↦ a ≤ h) := by
      have haBounds := Finset.mem_Icc.mp ha
      ext h
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
    rw [dirichletCharacterIntervalSum, hfinset, Finset.sum_filter]
  symm
  calc
    (∑ a ∈ Finset.Icc 2 H,
        ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          dirichletCharacterIntervalSum a H q χ) =
        ∑ a ∈ Finset.Icc 2 H,
          ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            ∑ h ∈ Finset.Icc 1 H, if a ≤ h then χ h else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [htail a ha]
    _ = ∑ h ∈ Finset.Icc 1 H,
        ∑ a ∈ Finset.Icc 2 H,
          ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            (if a ≤ h then χ h else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ h ∈ Finset.Icc 1 H, χ h * (Real.log h : ℂ) := by
      apply Finset.sum_congr rfl
      intro h hh
      have hfilter :
          (Finset.Icc 2 H).filter (fun a : ℕ ↦ a ≤ h) =
            Finset.Icc 2 h := by
        have hhBounds := Finset.mem_Icc.mp hh
        ext a
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      have hsumCast :
          (∑ a ∈ Finset.Icc 2 h,
            ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ)) =
              (Real.log h : ℂ) :=
        by
          rw [← Complex.ofReal_sum]
          exact congrArg (fun r : ℝ ↦ (r : ℂ))
            (sum_log_sub_log_natPred_Icc h)
      calc
        (∑ a ∈ Finset.Icc 2 H,
            ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
              (if a ≤ h then χ h else 0)) =
            (∑ a ∈ Finset.Icc 2 H,
              if a ≤ h then
                ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ)
              else 0) * χ h := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _ha
          split_ifs <;> simp
        _ = (∑ a ∈ Finset.Icc 2 h,
              ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ)) * χ h := by
          rw [← Finset.sum_filter, hfilter]
        _ = χ h * (Real.log h : ℂ) := by
          rw [hsumCast]
          exact mul_comm _ _

theorem norm_dirichletCharacterIntervalSum_le_suffixMaximum
    {a x b q : ℕ} (ha : a ∈ Finset.Icc 1 x)
    (χ : DirichletCharacter ℂ q) :
    ‖dirichletCharacterIntervalSum a b q χ‖ ≤
      dirichletCharacterSuffixMaximum x b q χ := by
  unfold dirichletCharacterSuffixMaximum
  split_ifs with hx
  · exact Finset.le_sup' (fun c ↦ ‖dirichletCharacterIntervalSum c b q χ‖) ha
  · exact False.elim
      (hx ((Finset.mem_Icc.mp ha).1.trans (Finset.mem_Icc.mp ha).2))

theorem norm_sum_character_mul_log_le_log_mul_suffixMaximum
    {H x q : ℕ} (hH : H ≤ x) (hx : 1 ≤ x)
    (χ : DirichletCharacter ℂ q) :
    ‖∑ h ∈ Finset.Icc 1 H, χ h * (Real.log h : ℂ)‖ ≤
      Real.log x * dirichletCharacterSuffixMaximum x H q χ := by
  rw [sum_character_mul_log_eq_sum_logIncrement_mul_suffixes]
  have hmaxNonneg :
      0 ≤ dirichletCharacterSuffixMaximum x H q χ :=
    (norm_nonneg (dirichletCharacterIntervalSum 1 H q χ)).trans
      (norm_dirichletCharacterIntervalSum_le_suffixMaximum
        (Finset.mem_Icc.mpr ⟨le_rfl, hx⟩) χ)
  calc
    _ ≤ ∑ a ∈ Finset.Icc 2 H,
        (Real.log a - Real.log ((a - 1 : ℕ) : ℝ)) *
          dirichletCharacterSuffixMaximum x H q χ := by
      apply norm_sum_le_of_le
      intro a ha
      have haBounds := Finset.mem_Icc.mp ha
      have hpredPos : 0 < ((a - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < a - 1 by omega)
      have hpredLe : ((a - 1 : ℕ) : ℝ) ≤ (a : ℝ) := by
        exact_mod_cast Nat.sub_le a 1
      have hdelta :
          0 ≤ Real.log a - Real.log ((a - 1 : ℕ) : ℝ) :=
        sub_nonneg.mpr (Real.log_le_log hpredPos hpredLe)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdelta]
      gcongr
      exact norm_dirichletCharacterIntervalSum_le_suffixMaximum
        (Finset.mem_Icc.mpr ⟨by omega, haBounds.2.trans hH⟩) χ
    _ = Real.log H * dirichletCharacterSuffixMaximum x H q χ := by
      rw [← Finset.sum_mul, sum_log_sub_log_natPred_Icc]
    _ ≤ Real.log x * dirichletCharacterSuffixMaximum x H q χ := by
      by_cases hHzero : H = 0
      · subst H
        simp only [Nat.cast_zero, Real.log_zero, zero_mul]
        exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hx)) hmaxNonneg
      · apply mul_le_mul_of_nonneg_right _ hmaxNonneg
        exact Real.log_le_log
          (by exact_mod_cast (Nat.pos_of_ne_zero hHzero))
          (by exact_mod_cast hH)

theorem sum_inv_vaughanSecondTermIndices_le_one_add_log
    {V : ℝ} (hV : 1 ≤ V) (y : ℕ) :
    (∑ d ∈ vaughanSecondTermIndices V y, ((d : ℝ))⁻¹) ≤
      1 + Real.log V := by
  have hsubset :
      vaughanSecondTermIndices V y ⊆ Finset.Icc 1 ⌊V⌋₊ := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdy, hdV⟩
    exact Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hdy).1, Nat.le_floor hdV⟩
  calc
    (∑ d ∈ vaughanSecondTermIndices V y, ((d : ℝ))⁻¹) ≤
        ∑ d ∈ Finset.Icc 1 ⌊V⌋₊, ((d : ℝ))⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro d _hd _hnot
      positivity
    _ = ((harmonic ⌊V⌋₊ : ℚ) : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ 1 + Real.log V := harmonic_floor_le_one_add_log V hV

theorem norm_dirichletCharacterIntervalSum_level_one_le_upper
    {a b : ℕ} (ha : 1 ≤ a) (chi : DirichletCharacter ℂ 1) :
    ‖dirichletCharacterIntervalSum a b 1 chi‖ ≤ (b : ℝ) := by
  have h := norm_sum_le_of_le (Finset.Icc a b) fun n _ => chi.norm_le_one n
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc] at h
  exact h.trans (by exact_mod_cast (show b + 1 - a ≤ b by omega))

noncomputable def primitiveCharacterOne : primitiveCharacters 1 :=
  ⟨(1 : DirichletCharacter ℂ 1),
    DirichletCharacter.isPrimitive_one_level_one⟩

noncomputable local instance primitiveCharactersOneUnique :
    Unique (primitiveCharacters 1) where
  default := primitiveCharacterOne
  uniq chi := by
    apply Subtype.ext
    exact DirichletCharacter.level_one chi.1

end

section
open scoped ContDiff

noncomputable def vaughanThirdSmallIndices (U : ℝ) (y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 y).filter (fun t : ℕ ↦ (t : ℝ) ≤ U)

noncomputable def vaughanThirdLargeIndices (U V : ℝ) (y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 y).filter
    (fun t : ℕ ↦ U < (t : ℝ) ∧ (t : ℝ) ≤ U * V)

noncomputable def vaughanTwistedSumThreeSmall
    (U V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ t ∈ vaughanThirdSmallIndices U y,
    ((vaughanThirdCoefficient U V t : ℝ) : ℂ) * χ t *
      dirichletCharacterIntervalSum 1 (y / t) q χ

noncomputable def vaughanTwistedSumThreeLarge
    (U V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ t ∈ vaughanThirdLargeIndices U V y,
    ((vaughanThirdCoefficient U V t : ℝ) : ℂ) * χ t *
      dirichletCharacterIntervalSum 1 (y / t) q χ

theorem mem_positiveFactorPairs_iff
    {y : ℕ} (p : ℕ × ℕ) :
    p ∈ positiveFactorPairs y ↔
      p.1 ∈ Finset.Icc 1 y ∧ p.2 ∈ Finset.Icc 1 (y / p.1) := by
  by_cases hp : p.1 = 0
  · simp [positiveFactorPairs, hp]
  have hp0 : 0 < p.1 := Nat.pos_of_ne_zero hp
  have hmul := Nat.le_mul_of_pos_right p.2 hp0
  simp only [positiveFactorPairs, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Ioc, Finset.mem_Icc, Nat.le_div_iff_mul_le hp0, Nat.mul_comm p.1 p.2]
  omega

theorem vaughanThirdCoefficient_eq_zero_of_cutoffProduct_lt
    {U V : ℝ} (hU : 0 ≤ U) (_hV : 0 ≤ V) {t : ℕ}
    (ht : U * V < (t : ℝ)) :
    vaughanThirdCoefficient U V t = 0 := by
  unfold vaughanThirdCoefficient
  apply Finset.sum_eq_zero
  intro md hmd
  rcases Finset.mem_filter.mp hmd with ⟨hmd, hcut⟩
  have hanti := Nat.mem_divisorsAntidiagonal.mp hmd
  have hle : (t : ℝ) ≤ U * V := by
    calc
      (t : ℝ) = (md.1 : ℝ) * (md.2 : ℝ) := by
        exact_mod_cast hanti.1.symm
      _ ≤ U * V := mul_le_mul hcut.1 hcut.2 (Nat.cast_nonneg _) hU
  exact False.elim ((not_le_of_gt ht) hle)

theorem card_vaughanThirdSmallIndices_le_cutoff
    {U : ℝ} (hU : 1 ≤ U) (y : ℕ) :
    ((vaughanThirdSmallIndices U y).card : ℝ) ≤ U :=
  card_vaughanSecondTermIndices_le_cutoff hU y

theorem norm_vaughanTwistedSumThreeSmall_le_log_mul_sum_prefix
    {U V : ℝ} {y q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖vaughanTwistedSumThreeSmall U V y q χ‖ ≤
      Real.log U *
        ∑ t ∈ vaughanThirdSmallIndices U y,
          ‖dirichletCharacterIntervalSum 1 (y / t) q χ‖ := by
  unfold vaughanTwistedSumThreeSmall
  rw [Finset.mul_sum]
  apply norm_sum_le_of_le
  intro t ht
  rcases Finset.mem_filter.mp ht with ⟨hty, htU⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (norm_vaughanThirdCoefficient_mul_character_le_log_cutoff χ
      (Finset.mem_Icc.mp hty).1 htU) (norm_nonneg _)

theorem norm_dirichletCharacterPrefixSum_le_upper
    {b q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖dirichletCharacterIntervalSum 1 b q χ‖ ≤ (b : ℝ) := by
  simpa [dirichletCharacterIntervalSum, Nat.card_Icc] using
    norm_sum_le_of_le (Finset.Icc 1 b) (fun n _ => χ.norm_le_one n)

theorem norm_vaughanTwistedSumThreeSmall_level_one_le_endpoint_mul_log_mul_one_add_log
    {U V : ℝ} {y : ℕ} (hU : 1 ≤ U)
    (χ : DirichletCharacter ℂ 1) :
    ‖vaughanTwistedSumThreeSmall U V y 1 χ‖ ≤
      (y : ℝ) * Real.log U * (1 + Real.log U) := by
  have hlogU : 0 ≤ Real.log U := Real.log_nonneg hU
  calc
    ‖vaughanTwistedSumThreeSmall U V y 1 χ‖ ≤
        Real.log U *
          ∑ t ∈ vaughanThirdSmallIndices U y,
            ‖dirichletCharacterIntervalSum 1 (y / t) 1 χ‖ :=
      norm_vaughanTwistedSumThreeSmall_le_log_mul_sum_prefix χ
    _ ≤ Real.log U *
        ∑ t ∈ vaughanThirdSmallIndices U y,
          (y : ℝ) * ((t : ℝ))⁻¹ := by
      gcongr with t _ht
      calc
        ‖dirichletCharacterIntervalSum 1 (y / t) 1 χ‖ ≤
            ((y / t : ℕ) : ℝ) :=
          norm_dirichletCharacterPrefixSum_le_upper χ
        _ ≤ (y : ℝ) / (t : ℝ) := Nat.cast_div_le
        _ = (y : ℝ) * ((t : ℝ))⁻¹ := by rw [div_eq_mul_inv]
    _ = (y : ℝ) * Real.log U *
        ∑ t ∈ vaughanThirdSmallIndices U y, ((t : ℝ))⁻¹ := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ (y : ℝ) * Real.log U * (1 + Real.log U) := by
      gcongr
      simpa [vaughanThirdSmallIndices, vaughanSecondTermIndices] using
        sum_inv_vaughanSecondTermIndices_le_one_add_log hU y

theorem norm_vaughanTwistedSumThreeSmall_level_one_lt_endpoint_mul_log_sq
    {U V : ℝ} {x y : ℕ}
    (hx : 4 ≤ x) (hU : 1 ≤ U) (hyx : y ≤ x)
    (χ : DirichletCharacter ℂ 1) :
    ‖vaughanTwistedSumThreeSmall U V y 1 χ‖ <
      (x : ℝ) * (Real.log ((x : ℝ) * U)) ^ 2 := by
  have hxpos : (0 : ℝ) < x := by
    exact_mod_cast (show 0 < x by omega)
  have hxone : (1 : ℝ) < x := by
    exact_mod_cast (show 1 < x by omega)
  have hUpos : (0 : ℝ) < U := zero_lt_one.trans_le hU
  have hlogU : 0 ≤ Real.log U := Real.log_nonneg hU
  have hlogTwo : (2 / 3 : ℝ) < Real.log 2 := by
    convert Real.lt_log_one_add_of_pos (x := (1 : ℝ)) (by norm_num) using 1 <;>
      norm_num
  have hlogFour : (4 / 3 : ℝ) < Real.log 4 := by
    calc
      (4 / 3 : ℝ) = 2 * (2 / 3) := by ring
      _ < 2 * Real.log 2 := by nlinarith
      _ = Real.log 4 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num,
          Real.log_mul (by norm_num) (by norm_num)]
        ring
  have hlogFourLe : Real.log (4 : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hx)
  have hlogx : 1 < Real.log (x : ℝ) := by linarith
  have hlogStrict :
      Real.log U * (1 + Real.log U) <
        (Real.log ((x : ℝ) * U)) ^ 2 := by
    rw [Real.log_mul hxpos.ne' hUpos.ne']
    have hterm :
        0 ≤ Real.log U * (2 * Real.log (x : ℝ) - 1) :=
      mul_nonneg hlogU (by linarith)
    have hsquare : 0 < (Real.log (x : ℝ)) ^ 2 :=
      sq_pos_of_pos (zero_lt_one.trans hlogx)
    nlinarith
  have hfactor :
      0 ≤ Real.log U * (1 + Real.log U) := by positivity
  calc
    ‖vaughanTwistedSumThreeSmall U V y 1 χ‖ ≤
        (y : ℝ) * Real.log U * (1 + Real.log U) :=
      norm_vaughanTwistedSumThreeSmall_level_one_le_endpoint_mul_log_mul_one_add_log
        hU χ
    _ ≤ (x : ℝ) * (Real.log U * (1 + Real.log U)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hyx) hfactor
    _ < (x : ℝ) * (Real.log ((x : ℝ) * U)) ^ 2 :=
      mul_lt_mul_of_pos_left hlogStrict hxpos

theorem norm_vaughanTwistedSumThreeSmall_lt_sqrt_mul_cutoff_mul_log_sq
    {Q U V : ℝ} {x y q : ℕ}
    (hx : 4 ≤ x) (hU : 1 ≤ U)
    (hq : 1 < q) (hqQ : (q : ℝ) ≤ Q)
    (hQsqrt : Q ≤ Real.sqrt (x : ℝ))
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ‖vaughanTwistedSumThreeSmall U V y q χ‖ <
      Real.sqrt (q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast Nat.zero_lt_of_lt hq
  have hsqrtq : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.2 hqpos
  have hlogq : 0 < Real.log (q : ℝ) :=
    Real.log_pos (by exact_mod_cast hq)
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  have hlogU : 0 ≤ Real.log U := Real.log_nonneg hU
  have hxone : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hsqrtxlt : Real.sqrt (x : ℝ) < (x : ℝ) :=
    Real.sqrt_lt_self_iff.mpr hxone
  have hxUpos : 0 < (x : ℝ) * U := by positivity
  have hU_lt_xU : U < (x : ℝ) * U := by nlinarith
  have hq_lt_xU : (q : ℝ) < (x : ℝ) * U :=
    (hqQ.trans hQsqrt).trans_lt (hsqrtxlt.trans_le (by nlinarith))
  have hlogU_lt : Real.log U < Real.log ((x : ℝ) * U) :=
    Real.strictMonoOn_log hUpos hxUpos hU_lt_xU
  have hlogq_lt : Real.log (q : ℝ) < Real.log ((x : ℝ) * U) :=
    Real.strictMonoOn_log hqpos hxUpos hq_lt_xU
  have hlogxUpos : 0 < Real.log ((x : ℝ) * U) :=
    Real.log_pos (hxone.trans_le (by nlinarith))
  have hlogs :
      Real.log U * Real.log (q : ℝ) <
        (Real.log ((x : ℝ) * U)) ^ 2 := by
    calc
      Real.log U * Real.log (q : ℝ) <
          Real.log ((x : ℝ) * U) * Real.log (q : ℝ) :=
        mul_lt_mul_of_pos_right hlogU_lt hlogq
      _ < Real.log ((x : ℝ) * U) * Real.log ((x : ℝ) * U) :=
        mul_lt_mul_of_pos_left hlogq_lt hlogxUpos
      _ = (Real.log ((x : ℝ) * U)) ^ 2 := by ring
  have hprefix (t : ℕ) (_ht : t ∈ vaughanThirdSmallIndices U y) :
      ‖dirichletCharacterIntervalSum 1 (y / t) q χ‖ ≤
        Real.sqrt (q : ℝ) * Real.log (q : ℝ) :=
    (norm_dirichletCharacterIntervalSum_lt_sqrt_mul_log
      hq χ hχ 1 (y / t)).le
  calc
    ‖vaughanTwistedSumThreeSmall U V y q χ‖ ≤
        Real.log U *
          ∑ t ∈ vaughanThirdSmallIndices U y,
            ‖dirichletCharacterIntervalSum 1 (y / t) q χ‖ :=
      norm_vaughanTwistedSumThreeSmall_le_log_mul_sum_prefix χ
    _ ≤ Real.log U *
        ∑ _t ∈ vaughanThirdSmallIndices U y,
          Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
      gcongr with t ht
      exact hprefix t ht
    _ = Real.log U * ((vaughanThirdSmallIndices U y).card : ℝ) *
        (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) := by
      simp [mul_assoc]
    _ ≤ Real.log U * U *
        (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) := by
      gcongr
      exact card_vaughanThirdSmallIndices_le_cutoff hU y
    _ = Real.sqrt (q : ℝ) * U *
        (Real.log U * Real.log (q : ℝ)) := by ring
    _ < Real.sqrt (q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
      gcongr

noncomputable def vaughanThirdLargeDyadicExponents
  (U V : ℝ) (x : ℕ) : Finset ℕ :=
  (dyadicExponentRange ⌊U * V⌋₊).filter (fun alpha ↦
    let M : ℕ := 2 ^ alpha
    U / 2 < (M : ℝ) ∧ (M : ℝ) ≤ U * V ∧ M < x)

noncomputable def vaughanThirdLargeDyadicIndices
    (U V : ℝ) (x alpha : ℕ) : Finset ℕ :=
  vaughanThirdLargeIndices U V x ∩ dyadicBlock alpha

def vaughanThirdLargeDyadicRIndices
    (x alpha : ℕ) : Finset ℕ :=
  Finset.Icc 1 (x / 2 ^ alpha)

theorem card_vaughanThirdLargeDyadicExponents_le_log
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V) (x : ℕ) :
    ((vaughanThirdLargeDyadicExponents U V x).card : ℝ) ≤
      Real.log (2 * U * V) / Real.log 2 := by
  have hUnonneg : 0 ≤ U := zero_le_one.trans hU
  have hUV : 1 ≤ U * V := by
    calc
      1 ≤ U := hU
      _ = U * 1 := (mul_one U).symm
      _ ≤ U * V := mul_le_mul_of_nonneg_left hV hUnonneg
  have hfloorPos : 0 < ⌊U * V⌋₊ := Nat.floor_pos.mpr hUV
  have hfloorLe : (⌊U * V⌋₊ : ℝ) ≤ U * V :=
    Nat.floor_le (zero_le_one.trans hUV)
  calc
    ((vaughanThirdLargeDyadicExponents U V x).card : ℝ) ≤
        ((dyadicExponentRange ⌊U * V⌋₊).card : ℝ) := by
      rw [vaughanThirdLargeDyadicExponents]
      exact_mod_cast Finset.card_filter_le
        (dyadicExponentRange ⌊U * V⌋₊) _
    _ ≤ Real.log (2 * (⌊U * V⌋₊ : ℝ)) / Real.log 2 :=
      card_dyadicExponentRange_le_log hfloorPos
    _ ≤ Real.log (2 * U * V) / Real.log 2 := by
      apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
      apply Real.log_le_log (by positivity)
      calc
        2 * (⌊U * V⌋₊ : ℝ) ≤ 2 * (U * V) :=
          mul_le_mul_of_nonneg_left hfloorLe (by norm_num)
        _ = 2 * U * V := by ring

noncomputable def vaughanTwistedSumThreeLargeEndpointMaximum
    (U V : ℝ) (x q : ℕ)
    (chi : DirichletCharacter ℂ q) : ℝ :=
  if hx : 1 ≤ x then
    (Finset.Icc 1 x).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
      (fun y ↦ ‖vaughanTwistedSumThreeLarge U V y q chi‖)
  else 0

theorem le_two_mul_pow_two_mul_div_of_pow_two_lt
    {x alpha : ℕ} (hMlt : 2 ^ alpha < x) :
    x ≤ ((2 ^ alpha + 2 ^ alpha) * (x / 2 ^ alpha)) := by
  have hpos : 0 < 2 ^ alpha := by positivity
  have hdiv : 2 ^ alpha ≤ 2 ^ alpha * (x / 2 ^ alpha) := by
    simpa using Nat.mul_le_mul_left (2 ^ alpha) (Nat.div_pos hMlt.le hpos)
  have hmod := Nat.mod_lt x hpos
  have hid := Nat.mod_add_div x (2 ^ alpha)
  rw [add_mul]
  omega

theorem sum_norm_sq_vaughanThirdCoefficient_dyadic_le
    (U V : ℝ) (x alpha : ℕ) :
    (∑ t ∈ vaughanThirdLargeDyadicIndices U V x alpha,
      ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ)‖ ^ 2) ≤
      ((2 ^ alpha : ℕ) : ℝ) *
        (Real.log (2 * ((2 ^ alpha : ℕ) : ℝ))) ^ 2 := by
  classical
  let M : ℕ := 2 ^ alpha
  have hMpos : 0 < M := by positivity
  have hlogNonneg : 0 ≤ Real.log (2 * (M : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * M by omega))
  have hcard : (vaughanThirdLargeDyadicIndices U V x alpha).card ≤ M := by
    calc
      (vaughanThirdLargeDyadicIndices U V x alpha).card ≤
          (dyadicBlock alpha).card :=
        Finset.card_le_card Finset.inter_subset_right
      _ = M := by
        rw [dyadicBlock, Nat.card_Ioc, pow_succ]
        dsimp only [M]
        omega
  calc
    (∑ t ∈ vaughanThirdLargeDyadicIndices U V x alpha,
        ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ)‖ ^ 2) ≤
        ∑ _t ∈ vaughanThirdLargeDyadicIndices U V x alpha,
          (Real.log (2 * (M : ℝ))) ^ 2 := by
      apply Finset.sum_le_sum
      intro t ht
      have htBlock := (Finset.mem_inter.mp ht).2
      have htBounds := Finset.mem_Ioc.mp (show t ∈ dyadicBlock alpha from htBlock)
      have htpos : 0 < t := hMpos.trans htBounds.1
      have htUpperNat : t ≤ M + M := by
        calc
          t ≤ 2 ^ (alpha + 1) := htBounds.2
          _ = M + M := by
            rw [pow_succ]
            dsimp only [M]
            omega
      have htUpper : (t : ℝ) ≤ 2 * (M : ℝ) := by
        have htUpperNat' : t ≤ 2 * M := by omega
        exact_mod_cast htUpperNat'
      have hnorm : ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ)‖ ≤
          Real.log (2 * (M : ℝ)) :=
        (norm_vaughanThirdCoefficient_le_log U V t).trans
          (Real.log_le_log (by exact_mod_cast htpos) htUpper)
      exact (sq_le_sq₀ (norm_nonneg _) hlogNonneg).2 hnorm
    _ = ((vaughanThirdLargeDyadicIndices U V x alpha).card : ℝ) *
        (Real.log (2 * (M : ℝ))) ^ 2 := by simp
    _ ≤ (M : ℝ) * (Real.log (2 * (M : ℝ))) ^ 2 := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
    _ = ((2 ^ alpha : ℕ) : ℝ) *
        (Real.log (2 * ((2 ^ alpha : ℕ) : ℝ))) ^ 2 := by rfl

theorem sqrt_sum_norm_sq_vaughanThirdCoefficient_dyadic_le
    (U V : ℝ) (x alpha : ℕ) :
    Real.sqrt (∑ t ∈ vaughanThirdLargeDyadicIndices U V x alpha,
      ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ)‖ ^ 2) ≤
      Real.sqrt ((2 ^ alpha : ℕ) : ℝ) *
        Real.log (2 * ((2 ^ alpha : ℕ) : ℝ)) := by
  have henergy := sum_norm_sq_vaughanThirdCoefficient_dyadic_le U V x alpha
  have hlogNonneg :
      0 ≤ Real.log (2 * ((2 ^ alpha : ℕ) : ℝ)) :=
    Real.log_nonneg (by
      have hpow : (1 : ℝ) ≤ ((2 ^ alpha : ℕ) : ℝ) := by
        exact_mod_cast (by simpa using Nat.one_le_pow' alpha 1)
      nlinarith)
  calc
    Real.sqrt (∑ t ∈ vaughanThirdLargeDyadicIndices U V x alpha,
        ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ)‖ ^ 2) ≤
        Real.sqrt (((2 ^ alpha : ℕ) : ℝ) *
          (Real.log (2 * ((2 ^ alpha : ℕ) : ℝ))) ^ 2) :=
      Real.sqrt_le_sqrt henergy
    _ = Real.sqrt ((2 ^ alpha : ℕ) : ℝ) *
        Real.log (2 * ((2 ^ alpha : ℕ) : ℝ)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs,
        abs_of_nonneg hlogNonneg]

noncomputable def vaughanFourthPairIndices (U V : ℝ) (y : ℕ) : Finset (ℕ × ℕ) :=
  (positiveFactorPairs y).filter (fun mk ↦
    U < (mk.1 : ℝ) ∧ V < (mk.2 : ℝ))

noncomputable def vaughanFourthDyadicExponents
    (U V : ℝ) (x : ℕ) : Finset ℕ :=
  (dyadicExponentRange ⌊(x : ℝ) / V⌋₊).filter (fun alpha ↦
    let M : ℕ := 2 ^ alpha
    U / 2 < (M : ℝ) ∧ (M : ℝ) < (x : ℝ) / V)

noncomputable def vaughanFourthDyadicMIndices
    (U V : ℝ) (x alpha : ℕ) : Finset ℕ :=
  (dyadicBlock alpha).filter (fun m ↦
    U < (m : ℝ) ∧ (m : ℝ) ≤ (x : ℝ) / V)

noncomputable def vaughanFourthDyadicKIndices
    (V : ℝ) (x alpha : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 (x / 2 ^ alpha)).filter (fun k ↦ V < (k : ℝ))

abbrev moebiusReal (n : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius n : ℤ) : ℝ)

def positiveNaturalsUpTo (N : ℕ) : Finset ℕ :=
  Finset.Ioc 0 N

theorem abs_moebiusReal_eq_sq (n : ℕ) :
    |moebiusReal n| = (moebiusReal n) ^ 2 := by
  rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;>
    simp [moebiusReal, h]

theorem gcd_lcm_mul_of_dvd_of_coprime
    {d g b : ℕ} (hg : g ∣ d) (hb : Nat.Coprime b d) :
    Nat.gcd d (g * b) = g ∧ Nat.lcm d (g * b) = d * b := by
  have hdEq : d = g * (d / g) := (Nat.mul_div_cancel' hg).symm
  have hcop : Nat.Coprime (d / g) b :=
    Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd hg) hb.symm
  constructor
  · rw [hdEq, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  · rw [hdEq, Nat.lcm_mul_left, hcop.lcm_eq_mul]
    ac_rfl

theorem moebius_mul_moebius_div_lcm_eq_of_dvd_of_coprime
    {d g b : ℕ} (hd : 0 < d) (hbPos : 0 < b)
    (hg : g ∣ d) (hb : Nat.Coprime b d) :
    moebiusReal d * moebiusReal (g * b) / (Nat.lcm d (g * b) : ℝ) =
      (moebiusReal d * moebiusReal g / (d : ℝ)) * (moebiusReal b / (b : ℝ)) := by
  have hcop : Nat.Coprime g b := (hb.coprime_dvd_right hg).symm
  have hmu :=
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  have hmuR : moebiusReal (g * b) = moebiusReal g * moebiusReal b := by exact_mod_cast hmu
  rw [hmuR, (gcd_lcm_mul_of_dvd_of_coprime hg hb).2]
  push_cast
  field_simp

def moebiusLcmFiberIndices (d Z B : ℕ) : Finset (Σ _g : ℕ, ℕ) :=
  d.divisors.sigma (fun g =>
    (positiveNaturalsUpTo (min (Z / g) (B / d))).filter
      (fun b => Nat.Coprime b d))

theorem abs_sum_moebius_mul_moebius_div_lcm_fiber_le
    {d Z B : ℕ} (hdZ : d ∈ positiveNaturalsUpTo Z) :
    |∑ e ∈ (positiveNaturalsUpTo Z).filter (fun e => Nat.lcm d e ≤ B),
      moebiusReal d * moebiusReal e / (Nat.lcm d e : ℝ)| ≤
      (moebiusReal d) ^ 2 * (d.divisors.card : ℝ) / (d : ℝ) := by
  have hdPos : 0 < d := (Finset.mem_Ioc.mp hdZ).1
  by_cases hdSq : Squarefree d
  · have hreindex :
        (∑ e ∈ (positiveNaturalsUpTo Z).filter (fun e => Nat.lcm d e ≤ B),
          moebiusReal d * moebiusReal e / (Nat.lcm d e : ℝ)) =
        ∑ x ∈ moebiusLcmFiberIndices d Z B,
          (moebiusReal d * moebiusReal x.1 / (d : ℝ)) *
            (moebiusReal x.2 / (x.2 : ℝ)) := by
      apply Finset.sum_bij_ne_zero
          (fun e _he _hne => ⟨Nat.gcd d e, e / Nat.gcd d e⟩)
      · intro e he hne
        rcases Finset.mem_filter.mp he with ⟨heZ, hlcm⟩
        have hePos : 0 < e := (Finset.mem_Ioc.mp heZ).1
        have hmuE : ArithmeticFunction.moebius e ≠ 0 := by
          intro hzero
          apply hne
          simp [moebiusReal, hzero]
        have heSq := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hmuE
        have hgPos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e hdPos
        have hgDvd : Nat.gcd d e ∣ d := Nat.gcd_dvd_left d e
        have hbCop : Nat.Coprime (e / Nat.gcd d e) d := by
          simpa only [Nat.gcd_comm] using
            Nat.coprime_div_gcd_of_squarefree (n := d) heSq
        have hbPos : 0 < e / Nat.gcd d e :=
          Nat.div_pos (Nat.le_of_dvd hePos (Nat.gcd_dvd_right d e)) hgPos
        have heEq : e = Nat.gcd d e * (e / Nat.gcd d e) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)).symm
        have hlcmEq : Nat.lcm d e = d * (e / Nat.gcd d e) := by
          calc
            Nat.lcm d e =
                Nat.lcm d (Nat.gcd d e * (e / Nat.gcd d e)) := by rw [← heEq]
            _ = d * (e / Nat.gcd d e) :=
              (gcd_lcm_mul_of_dvd_of_coprime hgDvd hbCop).2
        apply Finset.mem_sigma.mpr
        refine ⟨Nat.mem_divisors.mpr ⟨hgDvd, hdPos.ne'⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hbPos, ?_⟩, hbCop⟩⟩
        exact le_min (Nat.div_le_div_right (Finset.mem_Ioc.mp heZ).2)
          ((Nat.le_div_iff_mul_le hdPos).2
            (by simpa only [Nat.mul_comm, ← hlcmEq] using hlcm))
      · intro e₁ he₁ hn₁ e₂ he₂ hn₂ h
        have hprod := congrArg
          (fun x : Σ _g : ℕ, ℕ => x.1 * x.2) h
        calc
          e₁ = Nat.gcd d e₁ * (e₁ / Nat.gcd d e₁) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_right d e₁)).symm
          _ = Nat.gcd d e₂ * (e₂ / Nat.gcd d e₂) := by
            simpa only using hprod
          _ = e₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e₂)
      · rintro ⟨g, b⟩ hx hne
        rcases Finset.mem_sigma.mp hx with ⟨hgMem, hbMem⟩
        rcases Finset.mem_filter.mp hbMem with ⟨hbRange, hbCop⟩
        have hgDvd := Nat.dvd_of_mem_divisors hgMem
        have hgPos := Nat.pos_of_mem_divisors hgMem
        have hbData := Finset.mem_Ioc.mp hbRange
        have hdata := gcd_lcm_mul_of_dvd_of_coprime hgDvd hbCop
        refine ⟨g * b, ?_, ?_, ?_⟩
        · apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos hgPos hbData.1, ?_⟩, ?_⟩
          · simpa only [Nat.mul_comm] using
              (Nat.le_div_iff_mul_le hgPos).mp (le_min_iff.mp hbData.2).1
          · rw [hdata.2]
            simpa only [Nat.mul_comm] using
              (Nat.le_div_iff_mul_le hdPos).mp (le_min_iff.mp hbData.2).2
        · rw [moebius_mul_moebius_div_lcm_eq_of_dvd_of_coprime hdPos hbData.1 hgDvd hbCop]
          exact hne
        · apply Sigma.ext hdata.1
          simp only [hdata.1, Nat.mul_div_cancel_left b hgPos]
          exact HEq.rfl
      · intro e he hne
        rcases Finset.mem_filter.mp he with ⟨heZ, hlcm⟩
        have hePos : 0 < e := (Finset.mem_Ioc.mp heZ).1
        have hmuE : ArithmeticFunction.moebius e ≠ 0 := by
          intro hzero
          apply hne
          simp [moebiusReal, hzero]
        have heSq := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hmuE
        have hgPos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e hdPos
        have hbPos : 0 < e / Nat.gcd d e :=
          Nat.div_pos (Nat.le_of_dvd hePos (Nat.gcd_dvd_right d e)) hgPos
        have hbCop : Nat.Coprime (e / Nat.gcd d e) d := by
          simpa only [Nat.gcd_comm] using
            Nat.coprime_div_gcd_of_squarefree (n := d) heSq
        have heEq : e = Nat.gcd d e * (e / Nat.gcd d e) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)).symm
        calc
          moebiusReal d * moebiusReal e / (Nat.lcm d e : ℝ) =
              moebiusReal d * moebiusReal (Nat.gcd d e * (e / Nat.gcd d e)) /
                (Nat.lcm d (Nat.gcd d e * (e / Nat.gcd d e)) : ℝ) := by
                  rw [← heEq]
          _ = _ := moebius_mul_moebius_div_lcm_eq_of_dvd_of_coprime hdPos hbPos
            (Nat.gcd_dvd_left d e) hbCop
    rw [hreindex]
    unfold moebiusLcmFiberIndices
    change |∑ x ∈ d.divisors.sigma (fun g =>
      (positiveNaturalsUpTo (min (Z / g) (B / d))).filter
        (fun b => Nat.Coprime b d)),
      (fun g b => (moebiusReal d * moebiusReal g / (d : ℝ)) *
        (moebiusReal b / (b : ℝ))) x.1 x.2| ≤ _
    rw [← Finset.sum_sigma' d.divisors
      (fun g => (positiveNaturalsUpTo (min (Z / g) (B / d))).filter
        (fun b => Nat.Coprime b d))
      (fun g b => (moebiusReal d * moebiusReal g / (d : ℝ)) *
        (moebiusReal b / (b : ℝ)))]
    simp_rw [← Finset.mul_sum]
    calc
      |∑ g ∈ d.divisors, (moebiusReal d * moebiusReal g / (d : ℝ)) *
          ∑ b ∈ (positiveNaturalsUpTo (min (Z / g) (B / d))).filter
            (fun b => Nat.Coprime b d), moebiusReal b / (b : ℝ)| ≤
          ∑ g ∈ d.divisors, (moebiusReal d) ^ 2 / (d : ℝ) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            apply Finset.sum_le_sum
            intro g hgMem
            have hgSq := hdSq.squarefree_of_dvd
              (Nat.dvd_of_mem_divisors hgMem)
            have hdMu : (moebiusReal d) ^ 2 = 1 := by
              exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hdSq
            have hgMu : (moebiusReal g) ^ 2 = 1 := by
              exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hgSq
            have habs : |moebiusReal d * moebiusReal g / (d : ℝ)| =
                (moebiusReal d) ^ 2 / (d : ℝ) := by
              rw [abs_div, abs_mul, abs_moebiusReal_eq_sq, abs_moebiusReal_eq_sq,
                abs_of_pos (by exact_mod_cast hdPos), hdMu, hgMu]
              ring
            rw [abs_mul, habs]
            exact mul_le_of_le_one_right (by positivity)
              (abs_sum_moebius_div_coprime_le_one d
                (min (Z / g) (B / d)))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  · simp [moebiusReal, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hdSq]

theorem abs_sum_moebius_mul_moebius_div_lcm_le_four_ninths
    {Z B : ℕ} (hZ : 1 ≤ Z) :
    |∑ d ∈ Finset.Ioc 0 Z,
      ∑ e ∈ (Finset.Ioc 0 Z).filter
        (fun e => Nat.lcm d e ≤ B),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          ((ArithmeticFunction.moebius e : ℤ) : ℝ) /
            (Nat.lcm d e : ℝ)| ≤
      (4 / 9 : ℝ) * (Real.log (Z : ℝ) + 3) ^ 2 := by
  refine le_trans ?_ (sum_sq_moebius_mul_card_divisors_div_le_four_ninths hZ)
  rw [← Real.norm_eq_abs]
  apply norm_sum_le_of_le
  intro d hd
  simpa only [Real.norm_eq_abs, positiveNaturalsUpTo, moebiusReal] using
    (abs_sum_moebius_mul_moebius_div_lcm_fiber_le (B := B) hd)

theorem card_multiples_Ioc_eq_sub
    {a b p : ℕ} (hab : a ≤ b) :
    ((Finset.Ioc a b).filter (fun n => p ∣ n)).card = b / p - a / p := by
  let lower := (Finset.Ioc 0 a).filter (fun n => p ∣ n)
  let upper := (Finset.Ioc 0 b).filter (fun n => p ∣ n)
  have hsubset : lower ⊆ upper := by
    intro n hn
    simp only [lower, upper, Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
    omega
  have heq :
      (Finset.Ioc a b).filter (fun n => p ∣ n) = upper \ lower := by
    ext n
    simp only [lower, upper, Finset.mem_filter, Finset.mem_Ioc,
      Finset.mem_sdiff]
    omega
  rw [heq, Finset.card_sdiff_of_subset hsubset]
  simp only [lower, upper, Nat.Ioc_filter_dvd_card_eq_div]

theorem abs_cast_card_multiples_real_dyadic_sub_le_one
    {N : ℝ} (hN : 0 ≤ N) {p : ℕ} (hp : 0 < p) :
    |((((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
      (fun n => p ∣ n)).card : ℕ) : ℝ) - N / (p : ℝ)| ≤ 1 := by
  have hTwoN : N ≤ 2 * N := by linarith
  have hfloor : ⌊N⌋₊ ≤ ⌊2 * N⌋₊ := Nat.floor_mono hTwoN
  rw [card_multiples_Ioc_eq_sub hfloor]
  have hpReal : (0 : ℝ) < p := by exact_mod_cast hp
  have hdiv : N / (p : ℝ) ≤ 2 * N / (p : ℝ) :=
    (div_le_div_iff_of_pos_right hpReal).2 hTwoN
  have hfloorDiv : ⌊N / (p : ℝ)⌋₊ ≤ ⌊2 * N / (p : ℝ)⌋₊ :=
    Nat.floor_mono hdiv
  rw [← Nat.floor_div_natCast, ← Nat.floor_div_natCast,
    Nat.cast_sub hfloorDiv]
  have hNdiv : 0 ≤ N / (p : ℝ) := div_nonneg hN hpReal.le
  have hTwoNdiv : 0 ≤ 2 * N / (p : ℝ) := by positivity
  have hfloorN := Nat.floor_le hNdiv
  have hfloorTwoN := Nat.floor_le hTwoNdiv
  have hceilN := Nat.lt_floor_add_one (N / (p : ℝ))
  have hceilTwoN := Nat.lt_floor_add_one (2 * N / (p : ℝ))
  have hdouble : 2 * N / (p : ℝ) = 2 * (N / (p : ℝ)) := by ring
  rw [abs_le]
  constructor <;> nlinarith

theorem vaughanFourthCoefficient_eq_sum_filter_dvd
    {V : ℝ} (hV : 0 ≤ V) {n : ℕ} (hn : 0 < n) :
    vaughanFourthCoefficient V n =
      ∑ d ∈ (positiveNaturalsUpTo ⌊V⌋₊).filter (fun d => d ∣ n), moebiusReal d := by
  unfold vaughanFourthCoefficient positiveNaturalsUpTo
  apply Finset.sum_congr
  · ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hdn, -⟩, hdV⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdn hn, Nat.le_floor hdV⟩, hdn⟩
    · rintro ⟨⟨hdPos, hdV⟩, hdn⟩
      exact ⟨⟨hdn, hn.ne'⟩,
        (Nat.cast_le.mpr hdV).trans (Nat.floor_le hV)⟩
  · intro d hd
    rfl

theorem sum_sq_divisor_filter_eq_pair_count (D I : Finset ℕ) :
    (∑ n ∈ I, (∑ d ∈ D.filter (fun d => d ∣ n), moebiusReal d) ^ 2) =
      ∑ d ∈ D, ∑ e ∈ D, moebiusReal d * moebiusReal e *
        (((I.filter (fun n => Nat.lcm d e ∣ n)).card : ℕ) : ℝ) := by
  have hexpand (n : ℕ) :
      (∑ d ∈ D.filter (fun d => d ∣ n), moebiusReal d) ^ 2 =
        ∑ d ∈ D, ∑ e ∈ D,
          if d ∣ n ∧ e ∣ n then moebiusReal d * moebiusReal e else 0 := by
    rw [pow_two, Finset.sum_mul_sum]
    calc
      (∑ d ∈ D.filter (fun d => d ∣ n),
        ∑ e ∈ D.filter (fun e => e ∣ n), moebiusReal d * moebiusReal e) =
          ∑ d ∈ D, if d ∣ n then
            ∑ e ∈ D.filter (fun e => e ∣ n), moebiusReal d * moebiusReal e else 0 := by
              rw [← Finset.sum_filter]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro d hd
        by_cases hdn : d ∣ n
        · rw [ite_eq_left hdn, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro e he
          by_cases hen : e ∣ n <;> simp [hdn, hen]
        · simp [hdn]
  simp_rw [hexpand]
  calc
    (∑ n ∈ I, ∑ d ∈ D, ∑ e ∈ D,
      if d ∣ n ∧ e ∣ n then moebiusReal d * moebiusReal e else 0) =
      ∑ d ∈ D, ∑ e ∈ D, ∑ n ∈ I,
        if d ∣ n ∧ e ∣ n then moebiusReal d * moebiusReal e else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro d hd
          rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      calc
        (∑ n ∈ I, if d ∣ n ∧ e ∣ n then moebiusReal d * moebiusReal e else 0) =
            ∑ n ∈ I.filter (fun n => Nat.lcm d e ∣ n),
              moebiusReal d * moebiusReal e := by
                rw [Finset.sum_filter]
                apply Finset.sum_congr rfl
                intro n hn
                simp only [Nat.lcm_dvd_iff]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem sum_pair_count_eq_filter_lcm (Z A B : ℕ) :
    (∑ d ∈ positiveNaturalsUpTo Z, ∑ e ∈ positiveNaturalsUpTo Z,
      moebiusReal d * moebiusReal e *
        ((((Finset.Ioc A B).filter
          (fun n => Nat.lcm d e ∣ n)).card : ℕ) : ℝ)) =
      ∑ d ∈ positiveNaturalsUpTo Z,
        ∑ e ∈ (positiveNaturalsUpTo Z).filter (fun e => Nat.lcm d e ≤ B),
          moebiusReal d * moebiusReal e *
            ((((Finset.Ioc A B).filter
              (fun n => Nat.lcm d e ∣ n)).card : ℕ) : ℝ) := by
  apply Finset.sum_congr rfl
  intro d hd
  symm
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hle : Nat.lcm d e ≤ B
  · simp [hle]
  · rw [ite_eq_right hle]
    have hempty :
        (Finset.Ioc A B).filter (fun n => Nat.lcm d e ∣ n) = ∅ := by
      apply Finset.filter_false_of_mem
      intro n hnI hdiv
      have hnPos : 0 < n :=
        (Nat.zero_le A).trans_lt (Finset.mem_Ioc.mp hnI).1
      exact hle ((Nat.le_of_dvd hnPos hdiv).trans
        (Finset.mem_Ioc.mp hnI).2)
    simp [hempty]

theorem pair_count_sum_le_main_add_mass
    {N : ℝ} (hN : 0 ≤ N) (Z : ℕ) :
    (∑ d ∈ positiveNaturalsUpTo Z,
      ∑ e ∈ (positiveNaturalsUpTo Z).filter
        (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
        moebiusReal d * moebiusReal e *
          ((((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
            (fun n => Nat.lcm d e ∣ n)).card : ℕ) : ℝ)) ≤
      N * |∑ d ∈ positiveNaturalsUpTo Z,
        ∑ e ∈ (positiveNaturalsUpTo Z).filter
          (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
          moebiusReal d * moebiusReal e / (Nat.lcm d e : ℝ)| +
        ∑ d ∈ positiveNaturalsUpTo Z,
          ∑ e ∈ (positiveNaturalsUpTo Z).filter
            (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
            (moebiusReal d) ^ 2 * (moebiusReal e) ^ 2 := by
  let count : ℕ → ℕ → ℝ := fun d e =>
    ((((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
      (fun n => Nat.lcm d e ∣ n)).card : ℕ) : ℝ)
  let main : ℝ := ∑ d ∈ positiveNaturalsUpTo Z,
    ∑ e ∈ (positiveNaturalsUpTo Z).filter
      (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
      moebiusReal d * moebiusReal e / (Nat.lcm d e : ℝ)
  let error : ℝ := ∑ d ∈ positiveNaturalsUpTo Z,
    ∑ e ∈ (positiveNaturalsUpTo Z).filter
      (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
      moebiusReal d * moebiusReal e * (count d e - N / (Nat.lcm d e : ℝ))
  have hdecomp :
      (∑ d ∈ positiveNaturalsUpTo Z,
        ∑ e ∈ (positiveNaturalsUpTo Z).filter
          (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
          moebiusReal d * moebiusReal e * count d e) = N * main + error := by
    dsimp only [main, error]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    ring
  have herror :
      |error| ≤ ∑ d ∈ positiveNaturalsUpTo Z,
        ∑ e ∈ (positiveNaturalsUpTo Z).filter
          (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
          (moebiusReal d) ^ 2 * (moebiusReal e) ^ 2 := by
    dsimp only [error]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro d hd
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro e he
    have hdPos : 0 < d := (Finset.mem_Ioc.mp hd).1
    have hePos : 0 < e :=
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).1
    have hlcmPos : 0 < Nat.lcm d e := Nat.lcm_pos hdPos hePos
    have hcount := abs_cast_card_multiples_real_dyadic_sub_le_one hN hlcmPos
    change |moebiusReal d * moebiusReal e *
      (count d e - N / (Nat.lcm d e : ℝ))| ≤ _
    rw [abs_mul, abs_mul, abs_moebiusReal_eq_sq, abs_moebiusReal_eq_sq]
    exact mul_le_of_le_one_right
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hcount
  change (∑ d ∈ positiveNaturalsUpTo Z,
    ∑ e ∈ (positiveNaturalsUpTo Z).filter
      (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
      moebiusReal d * moebiusReal e * count d e) ≤ _
  rw [hdecomp]
  calc
    N * main + error ≤ |N * main + error| := le_abs_self _
    _ ≤ |N * main| + |error| := abs_add_le _ _
    _ = N * |main| + |error| := by rw [abs_mul, abs_of_nonneg hN]
    _ ≤ N * |main| +
        ∑ d ∈ positiveNaturalsUpTo Z,
          ∑ e ∈ (positiveNaturalsUpTo Z).filter
            (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
            (moebiusReal d) ^ 2 * (moebiusReal e) ^ 2 :=
      (add_le_add) le_rfl herror

theorem sum_sq_vaughanFourthCoefficient_dyadic_le
    {N V : ℝ} (hN : 1 ≤ N) (hV : 1 ≤ V) :
    (∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
      (vaughanFourthCoefficient V n) ^ 2) ≤
      (4 / 3 : ℝ) * N * (Real.log V + 3) ^ 2 := by
  have hNNonneg : 0 ≤ N := zero_le_one.trans hN
  have hVNonneg : 0 ≤ V := zero_le_one.trans hV
  have hFloorV : 1 ≤ ⌊V⌋₊ := (Nat.one_le_floor_iff V).2 hV
  have hExpanded :
      (∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        (vaughanFourthCoefficient V n) ^ 2) =
        ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          (∑ d ∈ (positiveNaturalsUpTo ⌊V⌋₊).filter (fun d => d ∣ n),
            moebiusReal d) ^ 2 := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [vaughanFourthCoefficient_eq_sum_filter_dvd hVNonneg
      ((Nat.zero_le ⌊N⌋₊).trans_lt (Finset.mem_Ioc.mp hn).1)]
  have hMain := abs_sum_moebius_mul_moebius_div_lcm_le_four_ninths
    (Z := ⌊V⌋₊) (B := ⌊2 * N⌋₊) hFloorV
  have hMass := sum_sq_moebius_pair_lcm_le
    (Z := ⌊V⌋₊) (B := ⌊2 * N⌋₊) hFloorV
  have hFloorTwoN : ((⌊2 * N⌋₊ : ℕ) : ℝ) ≤ 2 * N :=
    Nat.floor_le (mul_nonneg (by norm_num) hNNonneg)
  have hFloorVCast : ((⌊V⌋₊ : ℕ) : ℝ) ≤ V := Nat.floor_le hVNonneg
  have hFloorVPositive : (0 : ℝ) < (⌊V⌋₊ : ℕ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hFloorV)
  have hVPositive : 0 < V := zero_lt_one.trans_le hV
  have hLogLe : Real.log (⌊V⌋₊ : ℕ) ≤ Real.log V :=
    Real.strictMonoOn_log.monotoneOn
      hFloorVPositive hVPositive hFloorVCast
  have hLogFloorNonneg : 0 ≤ Real.log (⌊V⌋₊ : ℕ) :=
    Real.log_nonneg (by exact_mod_cast hFloorV)
  have hLogVNonneg : 0 ≤ Real.log V := Real.log_nonneg hV
  have hSquareLog :
      (Real.log (⌊V⌋₊ : ℕ) + 3) ^ 2 ≤ (Real.log V + 3) ^ 2 := by
    have hDiff : 0 ≤ (Real.log V + 3) -
        (Real.log (⌊V⌋₊ : ℕ) + 3) := sub_nonneg.mpr (by linarith)
    have hSum : 0 ≤ (Real.log V + 3) +
        (Real.log (⌊V⌋₊ : ℕ) + 3) := by linarith
    nlinarith [mul_nonneg hDiff hSum]
  calc
    (∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        (vaughanFourthCoefficient V n) ^ 2) =
        ∑ d ∈ positiveNaturalsUpTo ⌊V⌋₊,
          ∑ e ∈ (positiveNaturalsUpTo ⌊V⌋₊).filter
            (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
            moebiusReal d * moebiusReal e *
              ((((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
                (fun n => Nat.lcm d e ∣ n)).card : ℕ) : ℝ) := by
      rw [hExpanded,
        sum_sq_divisor_filter_eq_pair_count,
        sum_pair_count_eq_filter_lcm]
    _ ≤ N * |∑ d ∈ positiveNaturalsUpTo ⌊V⌋₊,
          ∑ e ∈ (positiveNaturalsUpTo ⌊V⌋₊).filter
            (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
            moebiusReal d * moebiusReal e / (Nat.lcm d e : ℝ)| +
        ∑ d ∈ positiveNaturalsUpTo ⌊V⌋₊,
          ∑ e ∈ (positiveNaturalsUpTo ⌊V⌋₊).filter
            (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
            (moebiusReal d) ^ 2 * (moebiusReal e) ^ 2 :=
      pair_count_sum_le_main_add_mass hNNonneg ⌊V⌋₊
    _ ≤ N * ((4 / 9 : ℝ) *
          (Real.log (⌊V⌋₊ : ℕ) + 3) ^ 2) +
        (⌊2 * N⌋₊ : ℕ) *
          ((2 / 3 : ℝ) * (Real.log (⌊V⌋₊ : ℕ) + 3)) ^ 2 :=
      (add_le_add) (mul_le_mul_of_nonneg_left hMain hNNonneg) hMass
    _ ≤ N * ((4 / 9 : ℝ) *
          (Real.log (⌊V⌋₊ : ℕ) + 3) ^ 2) +
        (2 * N) *
          ((2 / 3 : ℝ) * (Real.log (⌊V⌋₊ : ℕ) + 3)) ^ 2 :=
      (add_le_add) le_rfl
        (mul_le_mul_of_nonneg_right hFloorTwoN (sq_nonneg _))
    _ = (4 / 3 : ℝ) * N *
        (Real.log (⌊V⌋₊ : ℕ) + 3) ^ 2 := by ring
    _ ≤ (4 / 3 : ℝ) * N * (Real.log V + 3) ^ 2 :=
      mul_le_mul_of_nonneg_left hSquareLog
        (mul_nonneg (by norm_num) hNNonneg)

theorem sum_sq_vaughanFourthCoefficient_prefix_le
    {V : ℝ} (hV : 1 ≤ V) (X : ℕ) :
    (∑ n ∈ Finset.Ioc 0 X,
      (vaughanFourthCoefficient V n) ^ 2) ≤
      (4 / 3 : ℝ) * (X : ℝ) * (Real.log V + 3) ^ 2 := by
  induction X using Nat.strong_induction_on with
  | ind X ih =>
      by_cases hXZero : X = 0
      · subst X
        simp
      by_cases hXOne : X = 1
      · subst X
        have hLog : 0 ≤ Real.log V := Real.log_nonneg hV
        have hCoefficient : vaughanFourthCoefficient V 1 = 1 := by
          unfold vaughanFourthCoefficient
          rw [Nat.divisors_one]
          have hFilter :
              ({1} : Finset ℕ).filter (fun d : ℕ => (d : ℝ) ≤ V) = {1} := by
            apply Finset.filter_eq_self.mpr
            intro d hd
            simp only [Finset.mem_singleton] at hd
            subst d
            simpa only [Nat.cast_one] using hV
          rw [hFilter]
          simp
        norm_num [hCoefficient]
        nlinarith [sq_nonneg (Real.log V)]
      have hXTwo : 2 ≤ X := by omega
      have hHalfLt : X / 2 < X :=
        Nat.div_lt_self (Nat.zero_lt_of_lt hXTwo) (Nat.le_refl 2)
      have hLower := ih (X / 2) hHalfLt
      have hHalfReal : (1 : ℝ) ≤ (X : ℝ) / 2 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
        exact_mod_cast hXTwo
      have hUpper := sum_sq_vaughanFourthCoefficient_dyadic_le
        (N := (X : ℝ) / 2) (V := V) hHalfReal hV
      have hFloorHalf : ⌊(X : ℝ) / 2⌋₊ = X / 2 := by
        simpa using (Nat.floor_div_natCast (K := ℝ) (X : ℝ) 2)
      have hTwiceHalf : (2 : ℝ) * ((X : ℝ) / 2) = X := by ring
      rw [hFloorHalf, hTwiceHalf, Nat.floor_natCast] at hUpper
      have hHalfLe : X / 2 ≤ X := Nat.div_le_self X 2
      have hDisjoint :
          Disjoint (Finset.Ioc 0 (X / 2)) (Finset.Ioc (X / 2) X) :=
        Finset.Ioc_disjoint_Ioc_of_le le_rfl
      have hSplit :
          (∑ n ∈ Finset.Ioc 0 X,
            (vaughanFourthCoefficient V n) ^ 2) =
            (∑ n ∈ Finset.Ioc 0 (X / 2),
              (vaughanFourthCoefficient V n) ^ 2) +
            ∑ n ∈ Finset.Ioc (X / 2) X,
              (vaughanFourthCoefficient V n) ^ 2 := by
        rw [← Finset.sum_union hDisjoint,
          Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hHalfLe]
      have hLength :
          ((X / 2 : ℕ) : ℝ) + (X : ℝ) / 2 ≤ (X : ℝ) := by
        have hFloorLe : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2 :=
          Nat.cast_div_le
        linarith
      have hFactorNonneg :
          0 ≤ (4 / 3 : ℝ) * (Real.log V + 3) ^ 2 :=
        mul_nonneg (by norm_num) (sq_nonneg _)
      rw [hSplit]
      calc
        (∑ n ∈ Finset.Ioc 0 (X / 2),
            (vaughanFourthCoefficient V n) ^ 2) +
            ∑ n ∈ Finset.Ioc (X / 2) X,
              (vaughanFourthCoefficient V n) ^ 2 ≤
            (4 / 3 : ℝ) * ((X / 2 : ℕ) : ℝ) *
                (Real.log V + 3) ^ 2 +
              (4 / 3 : ℝ) * ((X : ℝ) / 2) *
                (Real.log V + 3) ^ 2 := add_le_add hLower hUpper
        _ = ((4 / 3 : ℝ) * (Real.log V + 3) ^ 2) *
              (((X / 2 : ℕ) : ℝ) + (X : ℝ) / 2) := by ring
        _ ≤ ((4 / 3 : ℝ) * (Real.log V + 3) ^ 2) * (X : ℝ) :=
          mul_le_mul_of_nonneg_left hLength hFactorNonneg
        _ = (4 / 3 : ℝ) * (X : ℝ) * (Real.log V + 3) ^ 2 := by ring

theorem sum_norm_sq_vaughanFourthCoefficient_Ioc_le
    {V : ℝ} {x M : ℕ} (hV : 1 ≤ V) (hM : 0 < M) :
    (∑ k ∈ (Finset.Ioc 0 (x / M)).filter
      (fun k : ℕ => V < (k : ℝ)),
      ‖(vaughanFourthCoefficient V k : ℂ)‖ ^ 2) ≤
      4 * (x : ℝ) / (3 * (M : ℝ)) *
        (Real.log (Real.exp 3 * V)) ^ 2 := by
  have hSubset :
      (Finset.Ioc 0 (x / M)).filter (fun k : ℕ => V < (k : ℝ)) ⊆
        Finset.Ioc 0 (x / M) := Finset.filter_subset _ _
  have hPrefix := sum_sq_vaughanFourthCoefficient_prefix_le hV (x / M)
  have hRestricted :
      (∑ k ∈ (Finset.Ioc 0 (x / M)).filter
          (fun k : ℕ => V < (k : ℝ)),
          ‖(vaughanFourthCoefficient V k : ℂ)‖ ^ 2) ≤
        ∑ k ∈ Finset.Ioc 0 (x / M),
          (vaughanFourthCoefficient V k) ^ 2 := by
    calc
      (∑ k ∈ (Finset.Ioc 0 (x / M)).filter
          (fun k : ℕ => V < (k : ℝ)),
          ‖(vaughanFourthCoefficient V k : ℂ)‖ ^ 2) =
          ∑ k ∈ (Finset.Ioc 0 (x / M)).filter
            (fun k : ℕ => V < (k : ℝ)),
            (vaughanFourthCoefficient V k) ^ 2 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ k ∈ Finset.Ioc 0 (x / M),
            (vaughanFourthCoefficient V k) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hSubset
        intro k hk hNot
        exact sq_nonneg _
  have hQuotient :
      (((x / M : ℕ) : ℝ)) ≤ (x : ℝ) / (M : ℝ) :=
    Nat.cast_div_le
  have hFactorNonneg :
      0 ≤ (4 / 3 : ℝ) * (Real.log V + 3) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have hLog : Real.log (Real.exp 3 * V) = Real.log V + 3 := by
    rw [Real.log_mul (Real.exp_ne_zero 3) (ne_of_gt (zero_lt_one.trans_le hV)),
      Real.log_exp]
    ring
  calc
    (∑ k ∈ (Finset.Ioc 0 (x / M)).filter
        (fun k : ℕ => V < (k : ℝ)),
        ‖(vaughanFourthCoefficient V k : ℂ)‖ ^ 2) ≤
        ∑ k ∈ Finset.Ioc 0 (x / M),
          (vaughanFourthCoefficient V k) ^ 2 := hRestricted
    _ ≤ (4 / 3 : ℝ) * (((x / M : ℕ) : ℝ)) *
          (Real.log V + 3) ^ 2 := hPrefix
    _ = ((4 / 3 : ℝ) * (Real.log V + 3) ^ 2) *
          (((x / M : ℕ) : ℝ)) := by ring
    _ ≤ ((4 / 3 : ℝ) * (Real.log V + 3) ^ 2) *
          ((x : ℝ) / (M : ℝ)) :=
      mul_le_mul_of_nonneg_left hQuotient hFactorNonneg
    _ = 4 * (x : ℝ) / (3 * (M : ℝ)) *
          (Real.log (Real.exp 3 * V)) ^ 2 := by
      rw [hLog]
      have hMReal : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      field_simp [hMReal]

theorem sqrt_sum_norm_sq_vaughanFourthCoefficient_dyadic_le
    {V : ℝ} {x alpha : ℕ} (hV : 1 ≤ V) :
    Real.sqrt (∑ k ∈ vaughanFourthDyadicKIndices V x alpha,
      ‖(vaughanFourthCoefficient V k : ℂ)‖ ^ 2) ≤
      2 / Real.sqrt 3 *
        Real.sqrt ((x : ℝ) / ((2 ^ alpha : ℕ) : ℝ)) *
        Real.log (Real.exp 3 * V) := by
  let M : ℕ := 2 ^ alpha
  have hM : 0 < M := by positivity
  have henergy := sum_norm_sq_vaughanFourthCoefficient_Ioc_le
    (V := V) (x := x) (M := M) hV hM
  have hLog : 0 ≤ Real.log (Real.exp 3 * V) := by
    apply Real.log_nonneg
    have hExp : 1 ≤ Real.exp (3 : ℝ) :=
      (Real.one_le_exp_iff).2 (by norm_num)
    nlinarith [mul_pos (Real.exp_pos 3) (zero_lt_one.trans_le hV)]
  have hBase : 0 ≤ 4 * (x : ℝ) / (3 * (M : ℝ)) := by positivity
  have hSqrt := Real.sqrt_le_sqrt henergy
  have hBaseEq :
      4 * (x : ℝ) / (3 * (M : ℝ)) =
        (4 / 3 : ℝ) * ((x : ℝ) / (M : ℝ)) := by ring
  have hSqrtFourThirds :
      Real.sqrt (4 / 3 : ℝ) = 2 / Real.sqrt 3 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4)]
    have hSqrtFour : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hSqrtFour]
  rw [Real.sqrt_mul hBase, Real.sqrt_sq hLog, hBaseEq,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 / 3),
    hSqrtFourThirds] at hSqrt
  simpa only [vaughanFourthDyadicKIndices, M] using hSqrt

noncomputable def siegelWalfiszConductorCutoff
    (D : ℝ) (x : ℕ) : ℕ :=
  Nat.floor (Real.log (x : ℝ) ^ D)

theorem natCast_siegelWalfiszConductorCutoff_le
    (D : ℝ) (x : ℕ) :
    ((siegelWalfiszConductorCutoff D x : ℕ) : ℝ) ≤
      Real.log (x : ℝ) ^ D := by
  unfold siegelWalfiszConductorCutoff
  exact Nat.floor_le
    (Real.rpow_nonneg (Real.log_natCast_nonneg x) D)

end

section
open scoped ContDiff

open scoped ArithmeticFunction.vonMangoldt

noncomputable def primitiveCenteredEndpointMaximum
    (x d : ℕ) (ψ : primitiveCharacters d) : ℝ :=
  if hx : 2 ≤ x then
    (Finset.Icc 2 x).sup' (weightedEndpointRange_nonempty hx)
      (fun y ↦ ‖centeredTwistedChebyshevSum y d ψ.1‖)
  else 0

noncomputable def inducingPrimitiveCenteredEndpointMaximum
    (x q : ℕ) (χ : DirichletCharacter ℂ q) : ℝ :=
  primitiveCenteredEndpointMaximum x χ.conductor
    ⟨χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive⟩

theorem centeredProgressionEndpointMaximum_le_log_sq_add_primitive
    {x q a : ℕ} (hx : 2 ≤ x) (hq : 1 ≤ q)
    (ha : Nat.Coprime a q) :
    (Finset.Icc 2 x).sup' (weightedEndpointRange_nonempty hx) (fun y ↦
      |chebyshevProgressionSum y q a -
        Chebyshev.psi (y : ℝ) / (q.totient : ℝ)|) ≤
      (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
        (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            inducingPrimitiveCenteredEndpointMaximum x q χ := by
  have hq0 : q ≠ 0 := by omega
  let : NeZero q := ⟨hq0⟩
  apply Finset.sup'_le (weightedEndpointRange_nonempty hx)
  intro y hy
  have hyBounds : 2 ≤ y ∧ y ≤ x := Finset.mem_Icc.mp hy
  have hqyPos : 0 < q * y := Nat.mul_pos (by omega) (by omega)
  have hqyOne : 1 ≤ q * y := Nat.one_le_iff_ne_zero.mpr hqyPos.ne'
  have hlogNonneg : 0 ≤ Real.log ((q * y : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast hqyOne
  have hlogLe :
      Real.log ((q * y : ℕ) : ℝ) ≤
        Real.log ((q * x : ℕ) : ℝ) := by
    apply Real.log_le_log
    · exact_mod_cast hqyPos
    · exact_mod_cast Nat.mul_le_mul_left q hyBounds.2
  have hlogSq :
      (Real.log ((q * y : ℕ) : ℝ)) ^ 2 ≤
        (Real.log ((q * x : ℕ) : ℝ)) ^ 2 :=
    (sq_le_sq₀ hlogNonneg (hlogNonneg.trans hlogLe)).2 hlogLe
  have hprimitive (χ : DirichletCharacter ℂ q) :
      ‖centeredTwistedChebyshevSum
          y χ.conductor χ.primitiveCharacter‖ ≤
        inducingPrimitiveCenteredEndpointMaximum x q χ := by
    unfold inducingPrimitiveCenteredEndpointMaximum
      primitiveCenteredEndpointMaximum
    rw [dite_eq_left hx]
    exact Finset.le_sup'
      (fun z ↦ ‖centeredTwistedChebyshevSum
        z χ.conductor χ.primitiveCharacter‖) hy
  have hsum :
      (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            ‖centeredTwistedChebyshevSum
              y χ.conductor χ.primitiveCharacter‖ ≤
        (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            inducingPrimitiveCenteredEndpointMaximum x q χ := by
    apply mul_le_mul_of_nonneg_left
    · apply Finset.sum_le_sum
      intro χ hχ
      exact hprimitive χ
    · positivity
  exact
    (abs_chebyshevProgressionSum_sub_global_le_log_sq_add_primitive_average
      hyBounds.1 hq ha).trans (add_le_add hlogSq hsum)

theorem centeredProgressionResidueEndpointMaximum_le_log_sq_add_primitive
    {x q : ℕ} (hx : 2 ≤ x) (hq : 1 ≤ q) :
    (Finset.Icc 2 x).sup' (weightedEndpointRange_nonempty hx) (fun y ↦
      (coprimeResidues q).sup'
          (coprimeResidues_nonempty (by omega)) (fun a ↦
        |chebyshevProgressionSum y q a -
          Chebyshev.psi (y : ℝ) / (q.totient : ℝ)|)) ≤
      (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
        (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            inducingPrimitiveCenteredEndpointMaximum x q χ := by
  apply Finset.sup'_le (weightedEndpointRange_nonempty hx)
  intro y hy
  apply Finset.sup'_le (coprimeResidues_nonempty (by omega))
  intro a ha
  have haCoprime : Nat.Coprime a q := by
    unfold coprimeResidues at ha
    exact (Finset.mem_filter.mp ha).2
  exact (Finset.le_sup'
      (fun z ↦ |chebyshevProgressionSum z q a -
        Chebyshev.psi (z : ℝ) / (q.totient : ℝ)|) hy).trans
    (centeredProgressionEndpointMaximum_le_log_sq_add_primitive
      hx hq haCoprime)

theorem primitiveCenteredEndpointMaximum_one
    (x : ℕ) (ψ : primitiveCharacters 1) :
    primitiveCenteredEndpointMaximum x 1 ψ = 0 := by
  classical
  unfold primitiveCenteredEndpointMaximum
  split_ifs with hx
  · rw [Finset.sup'_eq_of_forall]
    intro y hy
    rw [show (ψ.1 : DirichletCharacter ℂ 1) = 1 by
      exact DirichletCharacter.level_one ψ.1]
    simp [centeredTwistedChebyshevSum_one]
  · rfl

theorem sum_primitiveCenteredEndpointMaximum_one (x : ℕ) :
    (∑ ψ : primitiveCharacters 1,
      primitiveCenteredEndpointMaximum x 1 ψ) = 0 := by
  apply Fintype.sum_eq_zero
  intro ψ
  exact primitiveCenteredEndpointMaximum_one x ψ

theorem primitiveCharacter_apply_eq_of_isPrimitive
    {d : ℕ} (ψ : primitiveCharacters d) (a : ℤ) :
    ψ.1.primitiveCharacter a = ψ.1 a := by
  by_cases hcop : IsCoprime a d
  · simpa using ψ.1.primitiveCharacter_apply_of_isCoprime hcop
  · have hcon : ψ.1.conductor = d :=
      (DirichletCharacter.isPrimitive_def ψ.1).mp ψ.2
    have hcop' : ¬IsCoprime a ψ.1.conductor := by
      simpa [hcon] using hcop
    have hzero1 : ψ.1.primitiveCharacter a = 0 :=
      (DirichletCharacter.apply_eq_zero_iff _ _).2 hcop'
    have hzero2 : ψ.1 a = 0 :=
      (DirichletCharacter.apply_eq_zero_iff _ _).2 hcop
    rw [hzero1, hzero2]

theorem centeredTwistedChebyshevSum_changeLevel_primitive
    {y q d : ℕ} (hq : 0 < q) (hd : d ∣ q)
    (ψ : primitiveCharacters d) :
    centeredTwistedChebyshevSum y
        (DirichletCharacter.changeLevel hd ψ.1).conductor
        (DirichletCharacter.changeLevel hd ψ.1).primitiveCharacter =
      centeredTwistedChebyshevSum y d ψ.1 := by
  let : NeZero q := ⟨by omega⟩
  have hcon :
      (DirichletCharacter.changeLevel hd ψ.1).conductor = d := by
    rw [DirichletCharacter.conductor_changeLevel]
    exact (DirichletCharacter.isPrimitive_def ψ.1).mp ψ.2
  have hval (n : ℕ) :
      (DirichletCharacter.changeLevel hd ψ.1).primitiveCharacter n =
        ψ.1 n := by
    have h₁ := DirichletCharacter.primitiveCharacter_changeLevel_apply hd ψ.1
      (n : ℤ)
    have h₂ := primitiveCharacter_apply_eq_of_isPrimitive ψ (n : ℤ)
    simpa using h₁.trans h₂
  have hprincipal :
      ((DirichletCharacter.changeLevel hd ψ.1).primitiveCharacter = 1) ↔
        (ψ.1 = 1) := by
    rw [primitiveCharacter_eq_one_iff]
    exact DirichletCharacter.changeLevel_eq_one_iff hd
  unfold centeredTwistedChebyshevSum
  congr 1
  · unfold twistedChebyshevSum
    apply Finset.sum_congr rfl
    intro n hn
    rw [hval]
  · by_cases h :
        (DirichletCharacter.changeLevel hd ψ.1).primitiveCharacter = 1
    · rw [ite_eq_left h, ite_eq_left (hprincipal.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun hp ↦ h (hprincipal.mpr hp))]

theorem inducingPrimitiveCenteredEndpointMaximum_changeLevel
    {x q d : ℕ} (hq : 0 < q) (hd : d ∣ q)
    (ψ : primitiveCharacters d) :
    inducingPrimitiveCenteredEndpointMaximum x q
        (DirichletCharacter.changeLevel hd ψ.1) =
      primitiveCenteredEndpointMaximum x d ψ := by
  classical
  unfold inducingPrimitiveCenteredEndpointMaximum
    primitiveCenteredEndpointMaximum
  split_ifs with hx
  · apply Finset.sup'_congr (weightedEndpointRange_nonempty hx) rfl
    intro y hy
    rw [centeredTwistedChebyshevSum_changeLevel_primitive hq hd ψ]
  · rfl

theorem sum_inducingPrimitiveCenteredEndpointMaximum_eq_divisors
    {x q : ℕ} (hq : 0 < q) :
    (∑ χ : DirichletCharacter ℂ q,
      inducingPrimitiveCenteredEndpointMaximum x q χ) =
      ∑ d : q.divisors,
        ∑ ψ : primitiveCharacters d.1,
          primitiveCenteredEndpointMaximum x d.1 ψ := by
  rw [sum_characters_eq_sum_divisor_primitive hq]
  apply Fintype.sum_congr
  intro d
  apply Fintype.sum_congr
  intro ψ
  exact inducingPrimitiveCenteredEndpointMaximum_changeLevel hq
    (Nat.dvd_of_mem_divisors d.2) ψ

theorem vaughanLambdaTwo_apply (V : ℝ) (n : ℕ) :
    (arithmeticFunctionLowCutoff V
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
        ArithmeticFunction.log) n =
      ∑ hd ∈ n.divisorsAntidiagonal.filter
        (fun hd : ℕ × ℕ ↦ (hd.2 : ℝ) ≤ V),
        (ArithmeticFunction.moebius hd.2 : ℝ) * Real.log hd.1 := by
  rw [show arithmeticFunctionLowCutoff V
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          ArithmeticFunction.log =
      ArithmeticFunction.log *
        arithmeticFunctionLowCutoff V
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) by
    rw [mul_comm], ArithmeticFunction.mul_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro hd _hhd
  by_cases hdV : (hd.2 : ℝ) ≤ V
  · simp [arithmeticFunctionLowCutoff, hdV, mul_comm]
  · simp [arithmeticFunctionLowCutoff, hdV]

noncomputable def vaughanTwistedSumOne
    (U : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 y).filter (fun n : ℕ ↦ (n : ℝ) ≤ U),
    χ n * (ArithmeticFunction.vonMangoldt n : ℂ)

noncomputable def vaughanTwistedSumTwo
    (V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 y,
    χ n *
      ((∑ hd ∈ n.divisorsAntidiagonal.filter
          (fun hd : ℕ × ℕ ↦ (hd.2 : ℝ) ≤ V),
          (ArithmeticFunction.moebius hd.2 : ℝ) * Real.log hd.1 : ℝ) : ℂ)

noncomputable def vaughanTwistedSumThree
    (U V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 y,
    χ n *
      ((-∑ tr ∈ n.divisorsAntidiagonal,
          ∑ md ∈ tr.1.divisorsAntidiagonal.filter
            (fun md : ℕ × ℕ ↦
              (md.1 : ℝ) ≤ U ∧ (md.2 : ℝ) ≤ V),
            ArithmeticFunction.vonMangoldt md.1 *
              (ArithmeticFunction.moebius : ArithmeticFunction ℝ) md.2 : ℝ) : ℂ)

noncomputable def vaughanTwistedSumFour
    (U V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 y,
    χ n *
      ((-∑ mk ∈ n.divisorsAntidiagonal.filter
          (fun mk : ℕ × ℕ ↦
            U < (mk.1 : ℝ) ∧ V < (mk.2 : ℝ)),
          ArithmeticFunction.vonMangoldt mk.1 *
            ∑ d ∈ mk.2.divisors.filter
              (fun d : ℕ ↦ (d : ℝ) ≤ V),
              (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d : ℝ) : ℂ)

theorem norm_vaughanTwistedSumOne_le_cutoffSum
    (U : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖vaughanTwistedSumOne U y q χ‖ ≤
      ∑ n ∈ (Finset.Icc 1 y).filter (fun n : ℕ ↦ (n : ℝ) ≤ U),
        ArithmeticFunction.vonMangoldt n := by
  unfold vaughanTwistedSumOne
  apply norm_sum_le_of_le
  intro n _hn
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one n)

theorem vaughanTwistedSumOne_cutoffSum_le_psi (U : ℝ) (y : ℕ) :
    (∑ n ∈ (Finset.Icc 1 y).filter (fun n : ℕ ↦ (n : ℝ) ≤ U),
      ArithmeticFunction.vonMangoldt n) ≤ Chebyshev.psi U := by
  rw [Chebyshev.psi]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hnBounds := Finset.mem_Icc.mp hn'.1
    exact Finset.mem_Ioc.mpr
      ⟨Nat.zero_lt_one.trans_le hnBounds.1, Nat.le_floor hn'.2⟩
  · intro n _hn _hnnot
    exact ArithmeticFunction.vonMangoldt_nonneg

theorem norm_vaughanTwistedSumOne_le_psi
    (U : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖vaughanTwistedSumOne U y q χ‖ ≤ Chebyshev.psi U :=
  (norm_vaughanTwistedSumOne_le_cutoffSum U y q χ).trans
    (vaughanTwistedSumOne_cutoffSum_le_psi U y)

noncomputable def vaughanTwistedSumOneEndpointMaximum
    (U : ℝ) (x q : ℕ) (χ : DirichletCharacter ℂ q) : ℝ :=
  if hx : 1 ≤ x then
    (Finset.Icc 1 x).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
      (fun y ↦ ‖vaughanTwistedSumOne U y q χ‖)
  else 0

theorem vaughanTwistedSumOneEndpointMaximum_le_psi
    (U : ℝ) (x q : ℕ) (χ : DirichletCharacter ℂ q) :
    vaughanTwistedSumOneEndpointMaximum U x q χ ≤ Chebyshev.psi U := by
  unfold vaughanTwistedSumOneEndpointMaximum
  split_ifs with hx
  · apply Finset.sup'_le
    intro y _hy
    exact norm_vaughanTwistedSumOne_le_psi U y q χ
  · exact Chebyshev.psi_nonneg U

theorem sum_weightedPrimitiveVaughanTwistedSumOneEndpointMaximum_le
    {U B : ℝ} (hB : Chebyshev.psi U ≤ B) (x Q : ℕ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ χ : primitiveCharacters q,
          vaughanTwistedSumOneEndpointMaximum U x q χ.1) ≤
      B * (Q : ℝ) ^ 2 := by
  have hBnonneg : 0 ≤ B := (Chebyshev.psi_nonneg U).trans hB
  calc
    (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ χ : primitiveCharacters q,
            vaughanTwistedSumOneEndpointMaximum U x q χ.1) ≤
        ∑ q ∈ Finset.Ioc 0 Q, (q : ℝ) * B := by
      apply Finset.sum_le_sum
      intro q hq
      have hqpos : 0 < q := (Finset.mem_Ioc.mp hq).1
      have hphi : 0 < (q.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hqpos
      have hmass :
          (∑ χ : primitiveCharacters q,
            vaughanTwistedSumOneEndpointMaximum U x q χ.1) ≤
            (q.totient : ℝ) * B := by
        calc
          (∑ χ : primitiveCharacters q,
              vaughanTwistedSumOneEndpointMaximum U x q χ.1) ≤
              ∑ _χ : primitiveCharacters q, B := by
            apply Finset.sum_le_sum
            intro χ _hχ
            exact (vaughanTwistedSumOneEndpointMaximum_le_psi
              U x q χ.1).trans hB
          _ = (Fintype.card (primitiveCharacters q) : ℝ) * B := by
            simp
          _ ≤ (q.totient : ℝ) * B := by
            gcongr
            exact_mod_cast card_primitiveCharacters_le_totient hqpos
      calc
        (q : ℝ) / (q.totient : ℝ) *
            (∑ χ : primitiveCharacters q,
              vaughanTwistedSumOneEndpointMaximum U x q χ.1) ≤
            (q : ℝ) / (q.totient : ℝ) *
              ((q.totient : ℝ) * B) := by
          gcongr
        _ = (q : ℝ) * B := by field_simp
    _ ≤ ∑ _q ∈ Finset.Ioc 0 Q, (Q : ℝ) * B := by
      apply Finset.sum_le_sum
      intro q hq
      gcongr
      exact_mod_cast (Finset.mem_Ioc.mp hq).2
    _ = B * (Q : ℝ) ^ 2 := by
      simp [Nat.card_Ioc]
      ring

theorem norm_twistedChebyshevSum_le_psi
    (y q : ℕ) (chi : DirichletCharacter ℂ q) :
    ‖twistedChebyshevSum y q chi‖ ≤ Chebyshev.psi y := by
  rw [twistedChebyshevSum, Chebyshev.psi, Nat.floor_natCast,
    ← Finset.Icc_succ_left_eq_Ioc]
  apply norm_sum_le_of_le
  intro n _hn
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (chi.norm_le_one n)

theorem primitiveRawEndpointMaximum_le_psi
    (x q : ℕ) (chi : primitiveCharacters q) :
    primitiveRawEndpointMaximum x q chi ≤ Chebyshev.psi x := by
  unfold primitiveRawEndpointMaximum
  split_ifs with hx
  · apply Finset.sup'_le
    intro y hy
    exact (norm_twistedChebyshevSum_le_psi y q chi.1).trans
      (Chebyshev.psi_mono (by
        exact_mod_cast (Finset.mem_Icc.mp hy).2))
  · exact Chebyshev.psi_nonneg x

theorem sum_norm_sq_vonMangoldt_vaughanFourthDyadic_le_of_psi
    {A U V : ℝ} (_hA : 0 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    (x alpha : ℕ) :
    (∑ m ∈ vaughanFourthDyadicMIndices U V x alpha,
      ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)‖ ^ 2) ≤
      2 * A * (2 ^ alpha : ℕ) *
        Real.log (2 * ((2 ^ alpha : ℕ) : ℝ)) := by
  let M : ℕ := 2 ^ alpha
  have hMpos : 0 < M := by
    dsimp only [M]
    positivity
  have hMnonneg : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  have hlogNonneg : 0 ≤ Real.log (2 * (M : ℝ)) := by
    apply Real.log_nonneg
    have hMoneNat : 1 ≤ M := by omega
    have hMone : (1 : ℝ) ≤ M := by exact_mod_cast hMoneNat
    nlinarith
  have hsupport (m : ℕ)
      (hm : m ∈ vaughanFourthDyadicMIndices U V x alpha) :
      0 < m ∧ m ≤ 2 * M := by
    rcases Finset.mem_filter.mp hm with ⟨hmBlock, _hmCutoffs⟩
    rcases Finset.mem_Ioc.mp hmBlock with ⟨hMlt, hmUpper⟩
    refine ⟨hMpos.trans hMlt, ?_⟩
    simpa only [M, dyadicBlock, pow_succ, Nat.succ_eq_add_one,
      Nat.mul_comm] using hmUpper
  have hpoint (m : ℕ)
      (hm : m ∈ vaughanFourthDyadicMIndices U V x alpha) :
      ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)‖ ^ 2 ≤
        ArithmeticFunction.vonMangoldt m * Real.log (2 * (M : ℝ)) := by
    have hmBounds := hsupport m hm
    have hmPosReal : 0 < (m : ℝ) := by exact_mod_cast hmBounds.1
    have hmUpperReal : (m : ℝ) ≤ 2 * (M : ℝ) := by
      exact_mod_cast hmBounds.2
    simp only [Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, pow_two]
    apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log hmPosReal hmUpperReal)
  have hprefix :
      (∑ m ∈ vaughanFourthDyadicMIndices U V x alpha,
        ArithmeticFunction.vonMangoldt m) ≤
        Chebyshev.psi ((2 * M : ℕ) : ℝ) := by
    rw [Chebyshev.psi, Nat.floor_natCast]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      exact Finset.mem_Ioc.mpr (hsupport m hm)
    · intro m _hm _hmNot
      exact ArithmeticFunction.vonMangoldt_nonneg
  calc
    (∑ m ∈ vaughanFourthDyadicMIndices U V x alpha,
        ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)‖ ^ 2) ≤
        ∑ m ∈ vaughanFourthDyadicMIndices U V x alpha,
          ArithmeticFunction.vonMangoldt m * Real.log (2 * (M : ℝ)) := by
      apply Finset.sum_le_sum
      intro m hm
      exact hpoint m hm
    _ = (∑ m ∈ vaughanFourthDyadicMIndices U V x alpha,
          ArithmeticFunction.vonMangoldt m) * Real.log (2 * (M : ℝ)) := by
      rw [Finset.sum_mul]
    _ ≤ Chebyshev.psi ((2 * M : ℕ) : ℝ) *
        Real.log (2 * (M : ℝ)) :=
      mul_le_mul_of_nonneg_right hprefix hlogNonneg
    _ ≤ (A * ((2 * M : ℕ) : ℝ)) * Real.log (2 * (M : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ hlogNonneg
      exact hpsi _ (by positivity)
    _ = 2 * A * (M : ℝ) * Real.log (2 * (M : ℝ)) := by
      push_cast
      ring
    _ = 2 * A * (2 ^ alpha : ℕ) *
        Real.log (2 * ((2 ^ alpha : ℕ) : ℝ)) := by
      rfl

theorem sqrt_sum_norm_sq_vonMangoldt_vaughanFourthDyadic_le_of_psi
    {A U V : ℝ} (hA : 0 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    (x alpha : ℕ) :
    Real.sqrt (∑ m ∈ vaughanFourthDyadicMIndices U V x alpha,
      ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)‖ ^ 2) ≤
      Real.sqrt 2 * Real.sqrt A * Real.sqrt ((2 ^ alpha : ℕ) : ℝ) *
        Real.sqrt (Real.log (2 * ((2 ^ alpha : ℕ) : ℝ))) := by
  let M : ℕ := 2 ^ alpha
  have hMnonneg : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  have henergy :=
    sum_norm_sq_vonMangoldt_vaughanFourthDyadic_le_of_psi
      (A := A) (U := U) (V := V) hA hpsi x alpha
  change Real.sqrt (∑ m ∈ vaughanFourthDyadicMIndices U V x alpha,
      ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)‖ ^ 2) ≤
    Real.sqrt 2 * Real.sqrt A * Real.sqrt (M : ℝ) *
      Real.sqrt (Real.log (2 * (M : ℝ)))
  change (∑ m ∈ vaughanFourthDyadicMIndices U V x alpha,
      ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)‖ ^ 2) ≤
    2 * A * (M : ℝ) * Real.log (2 * (M : ℝ)) at henergy
  calc
    Real.sqrt (∑ m ∈ vaughanFourthDyadicMIndices U V x alpha,
        ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)‖ ^ 2) ≤
        Real.sqrt (2 * A * (M : ℝ) * Real.log (2 * (M : ℝ))) :=
      Real.sqrt_le_sqrt henergy
    _ = Real.sqrt (2 * (A * ((M : ℝ) * Real.log (2 * (M : ℝ))))) := by
      congr 1
      ring
    _ = Real.sqrt 2 * Real.sqrt (A *
        ((M : ℝ) * Real.log (2 * (M : ℝ)))) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    _ = Real.sqrt 2 * (Real.sqrt A *
        Real.sqrt ((M : ℝ) * Real.log (2 * (M : ℝ)))) := by
      rw [Real.sqrt_mul hA]
    _ = Real.sqrt 2 * Real.sqrt A * Real.sqrt (M : ℝ) *
        Real.sqrt (Real.log (2 * (M : ℝ))) := by
      rw [Real.sqrt_mul hMnonneg]
      ring

end

section
open scoped ContDiff

theorem maxCenteredProgressionDiscrepancyUpTo_le_log_sq_add_primitive
    {x q : ℕ} (hx : 2 ≤ x) (hq : 1 ≤ q) :
    maxCenteredProgressionDiscrepancyUpTo x q ≤
      Real.log ((q * x : ℕ) : ℝ) ^ 2 +
        (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            inducingPrimitiveCenteredEndpointMaximum x q χ := by
  rw [maxCenteredProgressionDiscrepancyUpTo_eq_sup_endpoint_residues
    hx (by omega)]
  exact
    centeredProgressionResidueEndpointMaximum_le_log_sq_add_primitive hx hq

noncomputable def smallConductorCenteredMass
    (x Q R : ℕ) : ℝ :=
  ∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦
      p.1 ≠ 1 ∧ p.1 ≤ R),
    ((p.1 * p.2).totient : ℝ)⁻¹ *
      ∑ ψ : primitiveCharacters p.1,
        primitiveCenteredEndpointMaximum x p.1 ψ

noncomputable def largeConductorCenteredMass
    (x Q R : ℕ) : ℝ :=
  ∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦
      p.1 ≠ 1 ∧ R < p.1),
    ((p.1 * p.2).totient : ℝ)⁻¹ *
      ∑ ψ : primitiveCharacters p.1,
        primitiveCenteredEndpointMaximum x p.1 ψ

theorem sum_weightedInducingPrimitiveCenteredEndpointMaximum_eq_allFactorPairs
    (x Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q,
      (q.totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          inducingPrimitiveCenteredEndpointMaximum x q χ) =
      ∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦ p.1 ≠ 1),
        ((p.1 * p.2).totient : ℝ)⁻¹ *
          ∑ ψ : primitiveCharacters p.1,
            primitiveCenteredEndpointMaximum x p.1 ψ := by
  classical
  have hindex : Finset.Icc 1 Q = Finset.Ioc 0 Q := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  let F : ∀ {q d : ℕ}, d ∣ q → primitiveCharacters d → ℝ :=
    fun {q d} _ ψ ↦
      (q.totient : ℝ)⁻¹ * primitiveCenteredEndpointMaximum x d ψ
  let G : ℕ × ℕ → ℝ := fun p ↦
    ((p.1 * p.2).totient : ℝ)⁻¹ *
      ∑ ψ : primitiveCharacters p.1,
        primitiveCenteredEndpointMaximum x p.1 ψ
  have hleft :
      (∑ q ∈ Finset.Icc 1 Q,
        (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            inducingPrimitiveCenteredEndpointMaximum x q χ) =
        ∑ q ∈ Finset.Ioc 0 Q,
          ∑ d : q.divisors,
            ∑ ψ : primitiveCharacters d.1,
              F (Nat.dvd_of_mem_divisors d.2) ψ := by
    rw [hindex]
    apply Finset.sum_congr rfl
    intro q hq
    have hqpos : 0 < q := (Finset.mem_Ioc.mp hq).1
    rw [sum_inducingPrimitiveCenteredEndpointMaximum_eq_divisors hqpos]
    rw [Finset.mul_sum]
    apply Fintype.sum_congr
    intro d
    rw [Finset.mul_sum]
  have hreindex :
      (∑ q ∈ Finset.Ioc 0 Q,
        ∑ d : q.divisors,
          ∑ ψ : primitiveCharacters d.1,
            F (Nat.dvd_of_mem_divisors d.2) ψ) =
        ∑ p ∈ positiveFactorPairs Q,
          ∑ ψ : primitiveCharacters p.1,
            F (Nat.dvd_mul_right p.1 p.2) ψ :=
    sum_primitive_conductors_up_to_eq_sum_positiveFactorPairs F
  have hright :
      (∑ p ∈ positiveFactorPairs Q,
        ∑ ψ : primitiveCharacters p.1,
          F (Nat.dvd_mul_right p.1 p.2) ψ) =
        ∑ p ∈ positiveFactorPairs Q, G p := by
    apply Finset.sum_congr rfl
    intro p hp
    change (∑ ψ : primitiveCharacters p.1,
      ((p.1 * p.2).totient : ℝ)⁻¹ *
        primitiveCenteredEndpointMaximum x p.1 ψ) = G p
    unfold G
    rw [Finset.mul_sum]
  have hzero : ∀ p ∈ positiveFactorPairs Q, p.1 = 1 → G p = 0 := by
    intro p hp hp1
    rcases p with ⟨d, k⟩
    simp only at hp1 ⊢
    subst d
    apply mul_eq_zero_of_right
    exact sum_primitiveCenteredEndpointMaximum_one x
  have hfilter :
      (∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦ p.1 ≠ 1), G p) =
        ∑ p ∈ positiveFactorPairs Q, G p := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hnot
    have hp1 : p.1 = 1 := by
      by_contra hpne
      exact hnot (Finset.mem_filter.mpr ⟨hp, hpne⟩)
    exact hzero p hp hp1
  exact hleft.trans (hreindex.trans (hright.trans hfilter.symm))

theorem allModulusCenteredCharacterMass_eq_small_add_large
    (x Q R : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q,
      (q.totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          inducingPrimitiveCenteredEndpointMaximum x q χ) =
      smallConductorCenteredMass x Q R +
        largeConductorCenteredMass x Q R := by
  classical
  rw [sum_weightedInducingPrimitiveCenteredEndpointMaximum_eq_allFactorPairs]
  unfold smallConductorCenteredMass largeConductorCenteredMass
  simpa only [Finset.filter_filter, not_le] using
    (Finset.sum_filter_add_sum_filter_not
      ((positiveFactorPairs Q).filter (fun p ↦ p.1 ≠ 1))
      (fun p ↦ p.1 ≤ R)
      (fun p ↦ ((p.1 * p.2).totient : ℝ)⁻¹ *
        ∑ ψ : primitiveCharacters p.1,
          primitiveCenteredEndpointMaximum x p.1 ψ)).symm

theorem
    sum_allModuli_maxCenteredProgressionDiscrepancyUpTo_le_log_sq_add_inducing
    (x Q : ℕ) (hx : 2 ≤ x) :
    (∑ q ∈ Finset.Icc 1 Q,
      maxCenteredProgressionDiscrepancyUpTo x q) ≤
      (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 +
        ∑ q ∈ Finset.Icc 1 Q,
          (q.totient : ℝ)⁻¹ *
            ∑ χ : DirichletCharacter ℂ q,
              inducingPrimitiveCenteredEndpointMaximum x q χ := by
  calc
    (∑ q ∈ Finset.Icc 1 Q,
        maxCenteredProgressionDiscrepancyUpTo x q) ≤
        ∑ q ∈ Finset.Icc 1 Q,
          (Real.log ((q * x : ℕ) : ℝ) ^ 2 +
            (q.totient : ℝ)⁻¹ *
              ∑ χ : DirichletCharacter ℂ q,
                inducingPrimitiveCenteredEndpointMaximum x q χ) := by
      apply Finset.sum_le_sum
      intro q hq
      exact maxCenteredProgressionDiscrepancyUpTo_le_log_sq_add_primitive
        hx (Finset.mem_Icc.mp hq).1
    _ = (∑ q ∈ Finset.Icc 1 Q,
          Real.log ((q * x : ℕ) : ℝ) ^ 2) +
        ∑ q ∈ Finset.Icc 1 Q,
          (q.totient : ℝ)⁻¹ *
            ∑ χ : DirichletCharacter ℂ q,
              inducingPrimitiveCenteredEndpointMaximum x q χ := by
      rw [Finset.sum_add_distrib]
    _ ≤ (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 +
        ∑ q ∈ Finset.Icc 1 Q,
          (q.totient : ℝ)⁻¹ *
            ∑ χ : DirichletCharacter ℂ q,
              inducingPrimitiveCenteredEndpointMaximum x q χ :=
      (add_le_add) (sum_allModuli_log_sq_le x Q hx) le_rfl

theorem
    sum_maxCenteredProgressionDiscrepancyUpTo_le_log_sq_add_small_add_large
    (x Q R : ℕ) (hx : 2 ≤ x) :
    (∑ q ∈ Finset.Icc 1 Q,
      maxCenteredProgressionDiscrepancyUpTo x q) ≤
      (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 +
        smallConductorCenteredMass x Q R +
          largeConductorCenteredMass x Q R := by
  calc
    (∑ q ∈ Finset.Icc 1 Q,
        maxCenteredProgressionDiscrepancyUpTo x q) ≤
        (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 +
          ∑ q ∈ Finset.Icc 1 Q,
            (q.totient : ℝ)⁻¹ *
              ∑ χ : DirichletCharacter ℂ q,
                inducingPrimitiveCenteredEndpointMaximum x q χ :=
      sum_allModuli_maxCenteredProgressionDiscrepancyUpTo_le_log_sq_add_inducing
        x Q hx
    _ = (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 +
        smallConductorCenteredMass x Q R +
          largeConductorCenteredMass x Q R := by
      rw [allModulusCenteredCharacterMass_eq_small_add_large]
      ring

theorem sum_primitiveCenteredEndpointMaximum_nonneg (x d : ℕ) :
    0 ≤ ∑ ψ : primitiveCharacters d,
      primitiveCenteredEndpointMaximum x d ψ := by
  apply Finset.sum_nonneg
  intro ψ hψ
  unfold primitiveCenteredEndpointMaximum
  split_ifs with hx
  · exact (norm_nonneg _).trans (Finset.le_sup'
      (fun y ↦ ‖centeredTwistedChebyshevSum y d ψ.1‖)
      (weightedEndpointRange_nonempty hx).choose_spec)
  · rfl

theorem primitiveCenteredEndpointMaximum_eq_raw
    (x : ℕ) {d : ℕ} (hd : 1 < d)
    (ψ : primitiveCharacters d) :
    primitiveCenteredEndpointMaximum x d ψ =
      primitiveRawEndpointMaximum x d ψ := by
  classical
  unfold primitiveCenteredEndpointMaximum primitiveRawEndpointMaximum
  split_ifs with hx
  · apply Finset.sup'_congr (weightedEndpointRange_nonempty hx) rfl
    intro y hy
    rw [centeredTwistedChebyshevSum_eq_twisted_of_primitive hd ψ]
  · rfl

theorem sum_primitiveCenteredEndpointMaximum_eq_raw
    (x : ℕ) {d : ℕ} (hd : 1 < d) :
    (∑ ψ : primitiveCharacters d,
      primitiveCenteredEndpointMaximum x d ψ) =
      ∑ ψ : primitiveCharacters d,
        primitiveRawEndpointMaximum x d ψ := by
  apply Fintype.sum_congr
  intro ψ
  exact primitiveCenteredEndpointMaximum_eq_raw x hd ψ

theorem vaughanTwistedSumTwo_eq_divisorLogSums
    (V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    vaughanTwistedSumTwo V y q χ =
      ∑ d ∈ vaughanSecondTermIndices V y,
        ((ArithmeticFunction.moebius d : ℝ) : ℂ) * χ d *
          ∑ h ∈ Finset.Icc 1 (y / d),
            χ h * (Real.log h : ℂ) := by
  unfold vaughanTwistedSumTwo
  rw [show Finset.Icc 1 y = Finset.Ioc 0 y by
    simpa using Finset.Icc_succ_left_eq_Ioc 0 y]
  simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  calc
    (∑ n ∈ Finset.Ioc 0 y,
        ∑ p ∈ n.divisorsAntidiagonal.filter
            (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ≤ V),
          χ n *
            (((ArithmeticFunction.moebius p.2 : ℝ) : ℂ) *
              (Real.log p.1 : ℂ))) =
        ∑ n ∈ Finset.Ioc 0 y,
          ∑ p ∈ n.divisorsAntidiagonal,
            if (p.2 : ℝ) ≤ V then
              χ (p.1 * p.2) *
                (((ArithmeticFunction.moebius p.2 : ℝ) : ℂ) *
                  (Real.log p.1 : ℂ))
            else 0 := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1]
      simp only [Nat.cast_mul]
    _ = ∑ p ∈ vaughanSecondTermFactorPairs y,
          if (p.2 : ℝ) ≤ V then
            χ (p.1 * p.2) *
              (((ArithmeticFunction.moebius p.2 : ℝ) : ℂ) *
                (Real.log p.1 : ℂ))
          else 0 :=
      sum_divisorsAntidiagonal_up_to_eq_sum_secondTermFactorPairs
        (fun h d ↦ if (d : ℝ) ≤ V then
          χ (h * d) *
            (((ArithmeticFunction.moebius d : ℝ) : ℂ) *
              (Real.log h : ℂ))
          else 0)
    _ = ∑ p ∈ (vaughanSecondTermFactorPairs y).filter
            (fun p ↦ (p.2 : ℝ) ≤ V),
          ((ArithmeticFunction.moebius p.2 : ℝ) : ℂ) * χ p.2 *
            (χ p.1 * (Real.log p.1 : ℂ)) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _hp
      by_cases hpV : (p.2 : ℝ) ≤ V
      · rw [ite_eq_left hpV, ite_eq_left hpV, map_mul]
        ring
      · rw [ite_eq_right hpV, ite_eq_right hpV]
    _ = ∑ d ∈ vaughanSecondTermIndices V y,
          ∑ h ∈ Finset.Icc 1 (y / d),
            ((ArithmeticFunction.moebius d : ℝ) : ℂ) * χ d *
              (χ h * (Real.log h : ℂ)) :=
      Finset.sum_finset_product_right'
        ((vaughanSecondTermFactorPairs y).filter
          (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ≤ V))
        (vaughanSecondTermIndices V y)
        (fun d ↦ Finset.Icc 1 (y / d))
        mem_secondTermFactorPairs_filter_iff
        (f := fun h d ↦
          ((ArithmeticFunction.moebius d : ℝ) : ℂ) * χ d *
            (χ h * (Real.log h : ℂ)))

theorem norm_vaughanTwistedSumTwo_le_log_mul_sum_suffixMaximum
    {V : ℝ} {y q : ℕ} (hy : 1 ≤ y)
    (χ : DirichletCharacter ℂ q) :
    ‖vaughanTwistedSumTwo V y q χ‖ ≤
      Real.log y *
        ∑ d ∈ vaughanSecondTermIndices V y,
          dirichletCharacterSuffixMaximum y (y / d) q χ := by
  rw [vaughanTwistedSumTwo_eq_divisorLogSums]
  conv_rhs => rw [Finset.mul_sum]
  apply norm_sum_le_of_le
  intro d _hd
  have hmu : ‖((ArithmeticFunction.moebius d : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  rw [norm_mul, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) hmu).trans (χ.norm_le_one d))).trans
      (norm_sum_character_mul_log_le_log_mul_suffixMaximum
        (H := y / d) (x := y) (Nat.div_le_self y d) hy χ)

theorem norm_vaughanTwistedSumTwo_le_card_mul_of_intervalBound
    {V C : ℝ} {y q : ℕ} (hy : 1 ≤ y)
    (χ : DirichletCharacter ℂ q)
    (hinterval :
      ∀ d ∈ vaughanSecondTermIndices V y,
        ∀ a ∈ Finset.Icc 1 y,
          ‖dirichletCharacterIntervalSum a (y / d) q χ‖ ≤ C) :
    ‖vaughanTwistedSumTwo V y q χ‖ ≤
      Real.log y * ((vaughanSecondTermIndices V y).card : ℝ) * C := by
  have hlog : 0 ≤ Real.log y := Real.log_nonneg (by exact_mod_cast hy)
  have hmax (d : ℕ) (hd : d ∈ vaughanSecondTermIndices V y) :
      dirichletCharacterSuffixMaximum y (y / d) q χ ≤ C := by
    rw [dirichletCharacterSuffixMaximum, dite_eq_left hy]
    apply Finset.sup'_le
    intro a ha
    exact hinterval d hd a ha
  calc
    ‖vaughanTwistedSumTwo V y q χ‖ ≤
        Real.log y *
          ∑ d ∈ vaughanSecondTermIndices V y,
            dirichletCharacterSuffixMaximum y (y / d) q χ :=
      norm_vaughanTwistedSumTwo_le_log_mul_sum_suffixMaximum hy χ
    _ ≤ Real.log y *
        ∑ _d ∈ vaughanSecondTermIndices V y, C := by
      gcongr with d hd
      exact hmax d hd
    _ = Real.log y * ((vaughanSecondTermIndices V y).card : ℝ) * C := by
      simp [mul_assoc]

theorem norm_vaughanTwistedSumTwo_le_cutoff_mul_of_intervalBound
    {V C : ℝ} {y q : ℕ} (hV : 1 ≤ V) (hy : 1 ≤ y)
    (hC : 0 ≤ C) (χ : DirichletCharacter ℂ q)
    (hinterval :
      ∀ d ∈ vaughanSecondTermIndices V y,
        ∀ a ∈ Finset.Icc 1 y,
          ‖dirichletCharacterIntervalSum a (y / d) q χ‖ ≤ C) :
    ‖vaughanTwistedSumTwo V y q χ‖ ≤ V * Real.log y * C := by
  have hcard := norm_vaughanTwistedSumTwo_le_card_mul_of_intervalBound
    hy χ hinterval
  have hlog : 0 ≤ Real.log y := Real.log_nonneg (by exact_mod_cast hy)
  have hcardCut := card_vaughanSecondTermIndices_le_cutoff hV y
  calc
    ‖vaughanTwistedSumTwo V y q χ‖ ≤
        Real.log y * ((vaughanSecondTermIndices V y).card : ℝ) * C := hcard
    _ ≤ Real.log y * V * C :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcardCut hlog) hC
    _ = V * Real.log y * C := by ring

theorem norm_vaughanTwistedSumTwo_level_one_le_endpoint_mul_log_mul_one_add_log
    {V : ℝ} {y : ℕ} (hV : 1 ≤ V) (hy : 1 ≤ y)
    (chi : DirichletCharacter ℂ 1) :
    ‖vaughanTwistedSumTwo V y 1 chi‖ ≤
      (y : ℝ) * Real.log (y : ℝ) * (1 + Real.log V) := by
  have hlogy : 0 ≤ Real.log (y : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hy)
  have hsuffix (d : ℕ) (hd : d ∈ vaughanSecondTermIndices V y) :
      dirichletCharacterSuffixMaximum y (y / d) 1 chi ≤
        (y : ℝ) * ((d : ℝ))⁻¹ := by
    have hmax :
        dirichletCharacterSuffixMaximum y (y / d) 1 chi ≤
          ((y / d : ℕ) : ℝ) := by
      rw [dirichletCharacterSuffixMaximum, dite_eq_left hy]
      apply Finset.sup'_le
      intro a ha
      exact norm_dirichletCharacterIntervalSum_level_one_le_upper
        (Finset.mem_Icc.mp ha).1 chi
    calc
      dirichletCharacterSuffixMaximum y (y / d) 1 chi ≤
          ((y / d : ℕ) : ℝ) := hmax
      _ ≤ (y : ℝ) / (d : ℝ) := Nat.cast_div_le
      _ = (y : ℝ) * ((d : ℝ))⁻¹ := by rw [div_eq_mul_inv]
  calc
    ‖vaughanTwistedSumTwo V y 1 chi‖ ≤
        Real.log (y : ℝ) *
          ∑ d ∈ vaughanSecondTermIndices V y,
            dirichletCharacterSuffixMaximum y (y / d) 1 chi :=
      norm_vaughanTwistedSumTwo_le_log_mul_sum_suffixMaximum hy chi
    _ ≤ Real.log (y : ℝ) *
        ∑ d ∈ vaughanSecondTermIndices V y,
          (y : ℝ) * ((d : ℝ))⁻¹ := by
      gcongr with d hd
      exact hsuffix d hd
    _ = (y : ℝ) * Real.log (y : ℝ) *
        ∑ d ∈ vaughanSecondTermIndices V y, ((d : ℝ))⁻¹ := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ (y : ℝ) * Real.log (y : ℝ) * (1 + Real.log V) := by
      gcongr
      exact sum_inv_vaughanSecondTermIndices_le_one_add_log hV y

theorem norm_vaughanTwistedSumTwo_level_one_lt_endpoint_mul_log_sq
    {V : ℝ} {x y : ℕ}
    (hx : 4 ≤ x) (hV : 1 ≤ V) (hyx : y ≤ x)
    (chi : DirichletCharacter ℂ 1) :
    ‖vaughanTwistedSumTwo V y 1 chi‖ <
      (x : ℝ) * (Real.log ((x : ℝ) * V)) ^ 2 := by
  have hxpos : (0 : ℝ) < x := by
    exact_mod_cast (show 0 < x by omega)
  have hxone : (1 : ℝ) < x := by
    exact_mod_cast (show 1 < x by omega)
  have hVpos : (0 : ℝ) < V := zero_lt_one.trans_le hV
  have hlogV : 0 ≤ Real.log V := Real.log_nonneg hV
  have hlogTwo : (2 / 3 : ℝ) < Real.log 2 := by
    convert Real.lt_log_one_add_of_pos (x := (1 : ℝ)) (by norm_num) using 1 <;>
      norm_num
  have hlogFour : (4 / 3 : ℝ) < Real.log 4 := by
    calc
      (4 / 3 : ℝ) = 2 * (2 / 3) := by ring
      _ < 2 * Real.log 2 := by nlinarith
      _ = Real.log 4 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num,
          Real.log_mul (by norm_num) (by norm_num)]
        ring
  have hlogFourLe : Real.log (4 : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hx)
  have hlogx : 1 < Real.log (x : ℝ) := by linarith
  have hlogStrict :
      Real.log (x : ℝ) * (1 + Real.log V) <
        (Real.log ((x : ℝ) * V)) ^ 2 := by
    rw [Real.log_mul hxpos.ne' hVpos.ne']
    nlinarith [mul_pos (zero_lt_one.trans hlogx) (sub_pos.mpr hlogx),
      sq_nonneg (Real.log V)]
  by_cases hyzero : y = 0
  · subst y
    rw [vaughanTwistedSumTwo_eq_divisorLogSums]
    have hxle : (x : ℝ) ≤ (x : ℝ) * V := by nlinarith
    simpa [vaughanSecondTermIndices] using mul_pos hxpos
      (sq_pos_of_pos (Real.log_pos (hxone.trans_le hxle)))
  · have hy : 1 ≤ y := Nat.one_le_iff_ne_zero.mpr hyzero
    have hyReal : (y : ℝ) ≤ x := by exact_mod_cast hyx
    have hypos : (0 : ℝ) < y := by
      exact_mod_cast (show 0 < y by omega)
    have hlogy : 0 ≤ Real.log (y : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hy)
    have hlogyx : Real.log (y : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log hypos hyReal
    have hprefix :
        (y : ℝ) * Real.log (y : ℝ) * (1 + Real.log V) ≤
          (x : ℝ) * Real.log (x : ℝ) * (1 + Real.log V) := by
      have hylog :
          (y : ℝ) * Real.log (y : ℝ) ≤
            (x : ℝ) * Real.log (x : ℝ) :=
        mul_le_mul hyReal hlogyx hlogy (le_of_lt hxpos)
      exact mul_le_mul_of_nonneg_right hylog (by linarith)
    calc
      ‖vaughanTwistedSumTwo V y 1 chi‖ ≤
          (y : ℝ) * Real.log (y : ℝ) * (1 + Real.log V) :=
        norm_vaughanTwistedSumTwo_level_one_le_endpoint_mul_log_mul_one_add_log
          hV hy chi
      _ ≤ (x : ℝ) * Real.log (x : ℝ) * (1 + Real.log V) :=
        hprefix
      _ < (x : ℝ) * (Real.log ((x : ℝ) * V)) ^ 2 := by
        simpa only [mul_assoc] using mul_lt_mul_of_pos_left hlogStrict hxpos

theorem neg_vaughanTwistedSumThree_eq_allCoefficientPrefixSums
    (U V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    -vaughanTwistedSumThree U V y q χ =
      ∑ t ∈ Finset.Icc 1 y,
        ((vaughanThirdCoefficient U V t : ℝ) : ℂ) * χ t *
          dirichletCharacterIntervalSum 1 (y / t) q χ := by
  unfold vaughanTwistedSumThree
  change -(∑ n ∈ Finset.Icc 1 y,
      χ n * ((-∑ tr ∈ n.divisorsAntidiagonal,
        vaughanThirdCoefficient U V tr.1 : ℝ) : ℂ)) = _
  rw [← Finset.sum_neg_distrib]
  calc
    (∑ n ∈ Finset.Icc 1 y,
        -(χ n * ((-∑ tr ∈ n.divisorsAntidiagonal,
          vaughanThirdCoefficient U V tr.1 : ℝ) : ℂ))) =
        ∑ n ∈ Finset.Icc 1 y,
          ∑ tr ∈ n.divisorsAntidiagonal,
            χ n * ((vaughanThirdCoefficient U V tr.1 : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [Complex.ofReal_neg, Complex.ofReal_sum]
      simp only [mul_neg, neg_neg]
      rw [Finset.mul_sum]
    _ = ∑ n ∈ Finset.Ioc 0 y,
        ∑ tr ∈ n.divisorsAntidiagonal,
          χ (tr.1 * tr.2) *
            ((vaughanThirdCoefficient U V tr.1 : ℝ) : ℂ) := by
      rw [show Finset.Icc 1 y = Finset.Ioc 0 y by
        simpa using Finset.Icc_succ_left_eq_Ioc 0 y]
      apply Finset.sum_congr rfl
      intro n _hn
      apply Finset.sum_congr rfl
      intro tr htr
      rw [← (Nat.mem_divisorsAntidiagonal.mp htr).1]
      simp only [Nat.cast_mul]
    _ = ∑ tr ∈ positiveFactorPairs y,
        χ (tr.1 * tr.2) *
          ((vaughanThirdCoefficient U V tr.1 : ℝ) : ℂ) :=
      sum_divisorsAntidiagonal_up_to_eq_sum_positiveFactorPairs
        (fun t r ↦
          χ (t * r) * ((vaughanThirdCoefficient U V t : ℝ) : ℂ))
    _ = ∑ t ∈ Finset.Icc 1 y,
        ∑ r ∈ Finset.Icc 1 (y / t),
          χ (t * r) *
            ((vaughanThirdCoefficient U V t : ℝ) : ℂ) :=
      Finset.sum_finset_product
        (positiveFactorPairs y) (Finset.Icc 1 y)
        (fun t ↦ Finset.Icc 1 (y / t)) mem_positiveFactorPairs_iff
    _ = ∑ t ∈ Finset.Icc 1 y,
        ((vaughanThirdCoefficient U V t : ℝ) : ℂ) * χ t *
          dirichletCharacterIntervalSum 1 (y / t) q χ := by
      unfold dirichletCharacterIntervalSum
      apply Finset.sum_congr rfl
      intro t _ht
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _hr
      rw [map_mul]
      ring

theorem neg_vaughanTwistedSumThree_eq_coefficientPrefixSums
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    -vaughanTwistedSumThree U V y q χ =
      ∑ t ∈ (Finset.Icc 1 y).filter
          (fun t : ℕ ↦ (t : ℝ) ≤ U * V),
        ((vaughanThirdCoefficient U V t : ℝ) : ℂ) * χ t *
          dirichletCharacterIntervalSum 1 (y / t) q χ := by
  rw [neg_vaughanTwistedSumThree_eq_allCoefficientPrefixSums]
  symm
  apply Finset.sum_filter_of_ne
  intro t _ht hterm
  by_contra htUV
  have hzero := vaughanThirdCoefficient_eq_zero_of_cutoffProduct_lt
    (zero_le_one.trans hU) (zero_le_one.trans hV) (lt_of_not_ge htUV)
  simp [hzero] at hterm

theorem neg_vaughanTwistedSumThree_eq_small_add_large
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    -vaughanTwistedSumThree U V y q χ =
      vaughanTwistedSumThreeSmall U V y q χ +
        vaughanTwistedSumThreeLarge U V y q χ := by
  let f : ℕ → ℂ := fun t ↦
    ((vaughanThirdCoefficient U V t : ℝ) : ℂ) * χ t *
      dirichletCharacterIntervalSum 1 (y / t) q χ
  have hUUV : U ≤ U * V := by
    calc
      U = U * 1 := (mul_one U).symm
      _ ≤ U * V := mul_le_mul_of_nonneg_left hV (zero_le_one.trans hU)
  have hunion :
      vaughanThirdSmallIndices U y ∪ vaughanThirdLargeIndices U V y =
        (Finset.Icc 1 y).filter (fun t : ℕ ↦ (t : ℝ) ≤ U * V) := by
    ext t
    simp only [vaughanThirdSmallIndices, vaughanThirdLargeIndices,
      Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨ht, htU⟩ | ⟨ht, _htU, htUV⟩)
      · exact ⟨ht, htU.trans hUUV⟩
      · exact ⟨ht, htUV⟩
    · rintro ⟨ht, htUV⟩
      by_cases htU : (t : ℝ) ≤ U
      · exact Or.inl ⟨ht, htU⟩
      · exact Or.inr ⟨ht, lt_of_not_ge htU, htUV⟩
  have hdisjoint :
      Disjoint (vaughanThirdSmallIndices U y)
        (vaughanThirdLargeIndices U V y) := by
    rw [Finset.disjoint_left]
    intro t htSmall htLarge
    exact (not_lt_of_ge (Finset.mem_filter.mp htSmall).2)
      (Finset.mem_filter.mp htLarge).2.1
  rw [neg_vaughanTwistedSumThree_eq_coefficientPrefixSums hU hV]
  change (∑ t ∈ (Finset.Icc 1 y).filter
      (fun t : ℕ ↦ (t : ℝ) ≤ U * V), f t) = _
  rw [← hunion, Finset.sum_union hdisjoint]
  rfl

theorem vaughanTwistedSumFour_eq_sum_positiveFactorPairs
    (U V : ℝ) (y q : ℕ) (chi : DirichletCharacter ℂ q) :
    vaughanTwistedSumFour U V y q chi =
      -∑ mk ∈ vaughanFourthPairIndices U V y,
        ((ArithmeticFunction.vonMangoldt mk.1 : ℝ) : ℂ) *
          ((vaughanFourthCoefficient V mk.2 : ℝ) : ℂ) *
          chi (mk.1 * mk.2) := by
  let f : ℕ → ℕ → ℂ := fun m k ↦
    if U < (m : ℝ) ∧ V < (k : ℝ) then
      ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
        ((vaughanFourthCoefficient V k : ℝ) : ℂ) * chi (m * k)
    else 0
  unfold vaughanTwistedSumFour
  calc
    (∑ n ∈ Finset.Icc 1 y,
        chi n *
          ((-∑ mk ∈ n.divisorsAntidiagonal.filter
              (fun mk : ℕ × ℕ ↦
                U < (mk.1 : ℝ) ∧ V < (mk.2 : ℝ)),
              ArithmeticFunction.vonMangoldt mk.1 *
                ∑ d ∈ mk.2.divisors.filter
                  (fun d : ℕ ↦ (d : ℝ) ≤ V),
                  (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d : ℝ) : ℂ)) =
        -(∑ n ∈ Finset.Ioc 0 y,
          ∑ mk ∈ n.divisorsAntidiagonal, f mk.1 mk.2) := by
      rw [show Finset.Icc 1 y = Finset.Ioc 0 y by
        simpa using Finset.Icc_succ_left_eq_Ioc 0 y]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro n _hn
      rw [Complex.ofReal_neg, Complex.ofReal_sum, mul_neg, neg_inj,
        Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro mk hmk
      have hprod := (Nat.mem_divisorsAntidiagonal.mp hmk).1
      by_cases hcut : U < (mk.1 : ℝ) ∧ V < (mk.2 : ℝ)
      · simp only [ite_eq_left hcut, f]
        rw [← hprod, Complex.ofReal_mul,
          show (∑ d ∈ mk.2.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ V),
              (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d) =
              vaughanFourthCoefficient V mk.2 by rfl]
        simp only [Nat.cast_mul, map_mul]
        ring
      · simp only [f, ite_eq_right hcut]
        simp
    _ = -(∑ mk ∈ positiveFactorPairs y, f mk.1 mk.2) := by
      rw [sum_divisorsAntidiagonal_up_to_eq_sum_positiveFactorPairs f]
    _ = -∑ mk ∈ vaughanFourthPairIndices U V y,
        ((ArithmeticFunction.vonMangoldt mk.1 : ℝ) : ℂ) *
          ((vaughanFourthCoefficient V mk.2 : ℝ) : ℂ) *
          chi (mk.1 * mk.2) := by
      unfold vaughanFourthPairIndices
      rw [Finset.sum_filter]

theorem vaughanTwistedSumFour_eq_nestedFactorSum
    (U V : ℝ) (y q : ℕ) (chi : DirichletCharacter ℂ q) :
    vaughanTwistedSumFour U V y q chi =
      -∑ m ∈ (Finset.Icc 1 y).filter (fun m : ℕ ↦ U < (m : ℝ)),
        ∑ k ∈ (Finset.Icc 1 (y / m)).filter (fun k : ℕ ↦ V < (k : ℝ)),
          ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
            ((vaughanFourthCoefficient V k : ℝ) : ℂ) * chi (m * k) := by
  rw [vaughanTwistedSumFour_eq_sum_positiveFactorPairs]
  apply congrArg Neg.neg
  let f : ℕ → ℕ → ℂ := fun m k ↦
    ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
      ((vaughanFourthCoefficient V k : ℝ) : ℂ) * chi (m * k)
  change (∑ mk ∈ vaughanFourthPairIndices U V y, f mk.1 mk.2) = _
  rw [vaughanFourthPairIndices, Finset.sum_filter]
  calc
    (∑ mk ∈ positiveFactorPairs y,
        if U < (mk.1 : ℝ) ∧ V < (mk.2 : ℝ) then f mk.1 mk.2 else 0) =
        ∑ m ∈ Finset.Icc 1 y,
          ∑ k ∈ Finset.Icc 1 (y / m),
            if U < (m : ℝ) ∧ V < (k : ℝ) then f m k else 0 :=
      Finset.sum_finset_product
        (positiveFactorPairs y) (Finset.Icc 1 y)
        (fun m ↦ Finset.Icc 1 (y / m)) mem_positiveFactorPairs_iff
    _ = ∑ m ∈ (Finset.Icc 1 y).filter (fun m : ℕ ↦ U < (m : ℝ)),
        ∑ k ∈ (Finset.Icc 1 (y / m)).filter (fun k : ℕ ↦ V < (k : ℝ)),
          f m k := by
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m _hm
      by_cases hmU : U < (m : ℝ)
      · simp only [ite_true, hmU, true_and]
      · simp only [ite_false, hmU, false_and, Finset.sum_const_zero]

noncomputable def vaughanTwistedSumFourEndpointMaximum
    (U V : ℝ) (x q : ℕ)
    (chi : DirichletCharacter ℂ q) : ℝ :=
  if hx : 1 ≤ x then
    (Finset.Icc 1 x).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
      (fun y ↦ ‖vaughanTwistedSumFour U V y q chi‖)
  else 0

theorem smallConductorCenteredMass_eq_sum_multipliers
    (x Q R : ℕ) :
    smallConductorCenteredMass x Q R =
      ∑ d ∈ Finset.Ioc 1 (min R Q),
        (∑ ψ : primitiveCharacters d,
          primitiveCenteredEndpointMaximum x d ψ) *
          ∑ k ∈ Finset.Ioc 0 (Q / d),
            ((d * k).totient : ℝ)⁻¹ := by
  classical
  unfold smallConductorCenteredMass
  have hreindex :
      (∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦
          p.1 ≠ 1 ∧ p.1 ≤ R),
        ((p.1 * p.2).totient : ℝ)⁻¹ *
          ∑ ψ : primitiveCharacters p.1,
            primitiveCenteredEndpointMaximum x p.1 ψ) =
        ∑ d ∈ Finset.Ioc 0 Q with d ≠ 1 ∧ d ≤ R,
          ∑ k ∈ Finset.Ioc 0 (Q / d),
            ((d * k).totient : ℝ)⁻¹ *
              ∑ ψ : primitiveCharacters d,
                primitiveCenteredEndpointMaximum x d ψ := by
    simpa only using
      (sum_positiveFactorPairs_filter_fst_eq_sum_multipliers
        (Q := Q) (fun d ↦ d ≠ 1 ∧ d ≤ R)
        (fun d k ↦ ((d * k).totient : ℝ)⁻¹ *
          ∑ ψ : primitiveCharacters d,
            primitiveCenteredEndpointMaximum x d ψ))
  have hindex :
      (Finset.Ioc 0 Q).filter (fun d ↦ d ≠ 1 ∧ d ≤ R) =
        Finset.Ioc 1 (min R Q) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    omega
  rw [hreindex, hindex]
  apply Finset.sum_congr rfl
  intro d _hd
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _hk
  rw [mul_comm]

theorem smallConductorCenteredMass_le_of_endpointMaximum
    {x Q R : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hendpoint : ∀ d : ℕ, 1 < d → d ≤ min R Q →
      ∀ ψ : primitiveCharacters d,
        primitiveCenteredEndpointMaximum x d ψ ≤ B) :
    smallConductorCenteredMass x Q R ≤
      4 * (((min R Q - 1 : ℕ) : ℝ)) *
        (1 + Real.log (Q : ℝ)) * B := by
  rw [smallConductorCenteredMass_eq_sum_multipliers]
  have hlogQ : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  calc
    (∑ d ∈ Finset.Ioc 1 (min R Q),
        (∑ ψ : primitiveCharacters d,
          primitiveCenteredEndpointMaximum x d ψ) *
          ∑ k ∈ Finset.Ioc 0 (Q / d),
            ((d * k).totient : ℝ)⁻¹) ≤
        ∑ _d ∈ Finset.Ioc 1 (min R Q),
          4 * (1 + Real.log (Q : ℝ)) * B := by
      apply Finset.sum_le_sum
      intro d hdmem
      have hdBounds := Finset.mem_Ioc.mp hdmem
      have hdpos : 0 < d := by omega
      have hdQ : d ≤ Q := hdBounds.2.trans (min_le_right R Q)
      have hQdiv : 0 < Q / d := Nat.div_pos hdQ hdpos
      have hphi : 0 < (d.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hdpos
      have hmass :
          (∑ ψ : primitiveCharacters d,
            primitiveCenteredEndpointMaximum x d ψ) ≤
            (d.totient : ℝ) * B := by
        calc
          (∑ ψ : primitiveCharacters d,
              primitiveCenteredEndpointMaximum x d ψ) ≤
              ∑ _ψ : primitiveCharacters d, B := by
            apply Finset.sum_le_sum
            intro ψ _hψ
            exact hendpoint d hdBounds.1 hdBounds.2 ψ
          _ = (Fintype.card (primitiveCharacters d) : ℝ) * B := by
            simp
          _ ≤ (d.totient : ℝ) * B := by
            apply mul_le_mul_of_nonneg_right _ hB
            exact_mod_cast card_primitiveCharacters_le_totient hdpos
      have hprefix :
          (∑ k ∈ Finset.Ioc 0 (Q / d),
            (k.totient : ℝ)⁻¹) ≤
            4 * (1 + Real.log ((Q / d : ℕ) : ℝ)) := by
        simpa [reciprocalTotientPrefix] using
          reciprocalTotientPrefix_le_four_mul_one_add_log hQdiv
      have hlogDiv :
          Real.log ((Q / d : ℕ) : ℝ) ≤ Real.log (Q : ℝ) := by
        apply Real.log_le_log
        · exact_mod_cast hQdiv
        · exact_mod_cast Nat.div_le_self Q d
      have hweight :
          (∑ k ∈ Finset.Ioc 0 (Q / d),
            ((d * k).totient : ℝ)⁻¹) ≤
            (d.totient : ℝ)⁻¹ *
              (4 * (1 + Real.log (Q : ℝ))) := by
        calc
          (∑ k ∈ Finset.Ioc 0 (Q / d),
              ((d * k).totient : ℝ)⁻¹) ≤
              (d.totient : ℝ)⁻¹ *
                ∑ k ∈ Finset.Ioc 0 (Q / d),
                  (k.totient : ℝ)⁻¹ :=
            sum_inv_totient_mul_le_inv_totient_mul_sum Q d hdpos
          _ ≤ (d.totient : ℝ)⁻¹ *
              (4 * (1 + Real.log ((Q / d : ℕ) : ℝ))) := by
            exact mul_le_mul_of_nonneg_left hprefix (by positivity)
          _ ≤ (d.totient : ℝ)⁻¹ *
              (4 * (1 + Real.log (Q : ℝ))) := by
            apply mul_le_mul_of_nonneg_left
            · gcongr
            · positivity
      calc
        (∑ ψ : primitiveCharacters d,
            primitiveCenteredEndpointMaximum x d ψ) *
            ∑ k ∈ Finset.Ioc 0 (Q / d),
              ((d * k).totient : ℝ)⁻¹ ≤
            (∑ ψ : primitiveCharacters d,
              primitiveCenteredEndpointMaximum x d ψ) *
              ((d.totient : ℝ)⁻¹ *
                (4 * (1 + Real.log (Q : ℝ)))) :=
          mul_le_mul_of_nonneg_left hweight
            (sum_primitiveCenteredEndpointMaximum_nonneg x d)
        _ ≤ ((d.totient : ℝ) * B) *
              ((d.totient : ℝ)⁻¹ *
                (4 * (1 + Real.log (Q : ℝ)))) := by
          apply mul_le_mul_of_nonneg_right hmass
          positivity
        _ = 4 * (1 + Real.log (Q : ℝ)) * B := by
          field_simp [ne_of_gt hphi]
    _ = 4 * (((min R Q - 1 : ℕ) : ℝ)) *
        (1 + Real.log (Q : ℝ)) * B := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
      ring

noncomputable def vaughanCubeRoot (x : ℕ) : ℝ :=
  Real.rpow (x : ℝ) (1 / 3 : ℝ)

noncomputable def vaughanSixthRoot (x : ℕ) : ℝ :=
  Real.rpow (x : ℝ) (1 / 6 : ℝ)

theorem vaughanCubeRoot_nonneg (x : ℕ) :
    0 ≤ vaughanCubeRoot x :=
  Real.rpow_nonneg (Nat.cast_nonneg x) _

theorem vaughanSixthRoot_nonneg (x : ℕ) :
    0 ≤ vaughanSixthRoot x :=
  Real.rpow_nonneg (Nat.cast_nonneg x) _

theorem vaughanCubeRoot_pos {x : ℕ} (hx : 1 ≤ x) :
    0 < vaughanCubeRoot x := by
  apply Real.rpow_pos_of_pos
  exact_mod_cast (Nat.zero_lt_of_lt hx)

theorem vaughanSixthRoot_pos {x : ℕ} (hx : 1 ≤ x) :
    0 < vaughanSixthRoot x := by
  apply Real.rpow_pos_of_pos
  exact_mod_cast (Nat.zero_lt_of_lt hx)

theorem one_le_vaughanCubeRoot {x : ℕ} (hx : 1 ≤ x) :
    1 ≤ vaughanCubeRoot x :=
  Real.one_le_rpow (by exact_mod_cast hx) (by norm_num)

theorem one_le_vaughanSixthRoot {x : ℕ} (hx : 1 ≤ x) :
    1 ≤ vaughanSixthRoot x :=
  Real.one_le_rpow (by exact_mod_cast hx) (by norm_num)

theorem vaughanSixthRoot_sq (x : ℕ) :
    vaughanSixthRoot x ^ 2 = vaughanCubeRoot x := by
  convert (Real.rpow_mul_natCast (Nat.cast_nonneg x) (1 / 6 : ℝ) 2).symm using 1 <;>
    norm_num [vaughanSixthRoot, vaughanCubeRoot]

theorem vaughanSixthRoot_cube (x : ℕ) :
    vaughanSixthRoot x ^ 3 = Real.sqrt (x : ℝ) := by
  convert (Real.rpow_mul_natCast (Nat.cast_nonneg x) (1 / 6 : ℝ) 3).symm using 1 <;>
    norm_num [vaughanSixthRoot, Real.sqrt_eq_rpow]

theorem vaughanSixthRoot_pow_six (x : ℕ) :
    vaughanSixthRoot x ^ 6 = (x : ℝ) := by
  unfold vaughanSixthRoot
  calc
    Real.rpow (x : ℝ) (1 / 6 : ℝ) ^ 6 =
        Real.rpow (Real.rpow (x : ℝ) (1 / 6 : ℝ)) (6 : ℝ) :=
      (Real.rpow_natCast _ 6).symm
    _ = Real.rpow (x : ℝ) ((1 / 6 : ℝ) * 6) :=
      (Real.rpow_mul (Nat.cast_nonneg x) (1 / 6 : ℝ) 6).symm
    _ = (x : ℝ) := by norm_num [Real.rpow_one]

theorem vaughanSixthRoot_pow_four (x : ℕ) :
    vaughanSixthRoot x ^ 4 = vaughanCubeRoot x ^ 2 := by
  rw [show vaughanSixthRoot x ^ 4 = (vaughanSixthRoot x ^ 2) ^ 2 by ring,
    vaughanSixthRoot_sq]

theorem vaughanSixthRoot_pow_five (x : ℕ) :
    vaughanSixthRoot x ^ 5 =
      Real.sqrt (x : ℝ) * vaughanCubeRoot x := by
  rw [show vaughanSixthRoot x ^ 5 =
      vaughanSixthRoot x ^ 3 * vaughanSixthRoot x ^ 2 by ring,
    vaughanSixthRoot_cube, vaughanSixthRoot_sq]

theorem vaughanCubeRoot_cube (x : ℕ) :
    vaughanCubeRoot x ^ 3 = (x : ℝ) := by
  rw [← vaughanSixthRoot_sq]
  calc
    (vaughanSixthRoot x ^ 2) ^ 3 = vaughanSixthRoot x ^ 6 := by ring
    _ = (x : ℝ) := vaughanSixthRoot_pow_six x

theorem sqrt_natCast_le_vaughanCubeRoot_sq {x : ℕ} (hx : 1 ≤ x) :
    Real.sqrt (x : ℝ) ≤ vaughanCubeRoot x ^ 2 := by
  rw [← vaughanSixthRoot_cube, ← vaughanSixthRoot_pow_four]
  have hr := one_le_vaughanSixthRoot hx
  nlinarith [sq_nonneg (vaughanSixthRoot x),
    sq_nonneg (vaughanSixthRoot x - 1)]

theorem one_le_vaughanPrimitiveMeanHighCutoff
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq : vaughanCubeRoot x ≤ q)
    (hqsqrt : q ≤ Real.sqrt (x : ℝ)) :
    1 ≤ vaughanCubeRoot x ^ 2 / q := by
  have hcpos : 0 < vaughanCubeRoot x := vaughanCubeRoot_pos (by omega)
  have hqpos : 0 < q := hcpos.trans_le hq
  rw [le_div_iff₀ hqpos, one_mul]
  exact hqsqrt.trans (sqrt_natCast_le_vaughanCubeRoot_sq (by omega))

noncomputable def vaughanPrimitiveMeanPolynomial
    (x : ℕ) (q : ℝ) : ℝ :=
  4 * (x : ℝ) + 2 * Real.sqrt (x : ℝ) * q ^ 2 +
    6 * vaughanCubeRoot x ^ 2 * (q * Real.sqrt q) +
    5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) * q

theorem vaughanPrimitiveMeanPolynomial_nonneg
    (x : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ vaughanPrimitiveMeanPolynomial x q := by
  have hc := vaughanCubeRoot_nonneg x
  unfold vaughanPrimitiveMeanPolynomial
  positivity

theorem vaughanPrimitiveMeanPolynomial_mono
    (x : ℕ) {q r : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r) :
    vaughanPrimitiveMeanPolynomial x q ≤
      vaughanPrimitiveMeanPolynomial x r := by
  have hr : 0 ≤ r := hq.trans hqr
  have hsqrt : Real.sqrt q ≤ Real.sqrt r := Real.sqrt_le_sqrt hqr
  have hsq : q ^ 2 ≤ r ^ 2 := by nlinarith
  have hthreeHalves : q * Real.sqrt q ≤ r * Real.sqrt r :=
    mul_le_mul hqr hsqrt (Real.sqrt_nonneg q) hr
  have hc := vaughanCubeRoot_nonneg x
  unfold vaughanPrimitiveMeanPolynomial
  gcongr

noncomputable def vaughanPrimitiveMeanLogPower
    (x : ℕ) : ℝ :=
  Real.log (x : ℝ) ^ 3 * Real.sqrt (Real.log (x : ℝ))

theorem vaughanPrimitiveMeanLogPower_nonneg (x : ℕ) :
    0 ≤ vaughanPrimitiveMeanLogPower x := by
  unfold vaughanPrimitiveMeanLogPower
  positivity

theorem one_le_log_natCast {x : ℕ} (hx : 4 ≤ x) :
    1 ≤ Real.log (x : ℝ) := by
  have hlogTwo : (1 / 2 : ℝ) < Real.log 2 :=
    (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9
  calc
    (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
    _ = Real.log 4 := Real.log_four_eq.symm
    _ ≤ Real.log (x : ℝ) := by
      apply Real.log_le_log (by norm_num)
      exact_mod_cast hx

theorem one_le_vaughanPrimitiveMeanLogPower
    {x : ℕ} (hx : 4 ≤ x) :
    1 ≤ vaughanPrimitiveMeanLogPower x := by
  have hlog := one_le_log_natCast hx
  unfold vaughanPrimitiveMeanLogPower
  have hsqrt : 1 ≤ Real.sqrt (Real.log (x : ℝ)) :=
    Real.one_le_sqrt.mpr hlog
  have hcube : 1 ≤ Real.log (x : ℝ) ^ 3 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlog 3
  simpa only [one_mul] using
    mul_le_mul hcube hsqrt (by norm_num : (0 : ℝ) ≤ 1) (by linarith)

noncomputable def vaughanFourthScaleLog (V : ℝ) (x : ℕ) : ℝ :=
  max 0 (Real.log (2 * (x : ℝ) / V))

theorem vaughanFourthScaleLog_nonneg (V : ℝ) (x : ℕ) :
    0 ≤ vaughanFourthScaleLog V x :=
  le_max_left _ _

theorem card_vaughanFourthDyadicExponents_le_scaleLog
    {U V : ℝ} (hV : 1 ≤ V) (x : ℕ) :
    ((vaughanFourthDyadicExponents U V x).card : ℝ) ≤
      vaughanFourthScaleLog V x / Real.log 2 := by
  have hVpos : 0 < V := zero_lt_one.trans_le hV
  have hquotNonneg : 0 ≤ (x : ℝ) / V :=
    div_nonneg (Nat.cast_nonneg x) hVpos.le
  by_cases hfloorZero : ⌊(x : ℝ) / V⌋₊ = 0
  · have hempty : vaughanFourthDyadicExponents U V x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro alpha halpha
      rcases Finset.mem_filter.mp halpha with ⟨_halphaRange, halphaBounds⟩
      dsimp only at halphaBounds
      have hMfloor : 2 ^ alpha ≤ ⌊(x : ℝ) / V⌋₊ :=
        Nat.le_floor halphaBounds.2.le
      rw [hfloorZero] at hMfloor
      have hMpos : 0 < 2 ^ alpha := by positivity
      omega
    rw [hempty]
    simp only [Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (vaughanFourthScaleLog_nonneg V x)
      (Real.log_pos (by norm_num)).le
  · have hfloorPos : 0 < ⌊(x : ℝ) / V⌋₊ :=
      Nat.pos_of_ne_zero hfloorZero
    have hfloorLe : ((⌊(x : ℝ) / V⌋₊ : ℕ) : ℝ) ≤ (x : ℝ) / V :=
      Nat.floor_le hquotNonneg
    have htwiceFloorLe :
        2 * ((⌊(x : ℝ) / V⌋₊ : ℕ) : ℝ) ≤ 2 * (x : ℝ) / V := by
      calc
        2 * ((⌊(x : ℝ) / V⌋₊ : ℕ) : ℝ) ≤
            2 * ((x : ℝ) / V) :=
          mul_le_mul_of_nonneg_left hfloorLe (by norm_num)
        _ = 2 * (x : ℝ) / V := by ring
    calc
      ((vaughanFourthDyadicExponents U V x).card : ℝ) ≤
          ((dyadicExponentRange ⌊(x : ℝ) / V⌋₊).card : ℝ) := by
        rw [vaughanFourthDyadicExponents]
        exact_mod_cast Finset.card_filter_le
          (dyadicExponentRange ⌊(x : ℝ) / V⌋₊) _
      _ ≤ Real.log (2 * ((⌊(x : ℝ) / V⌋₊ : ℕ) : ℝ)) /
          Real.log 2 :=
        card_dyadicExponentRange_le_log hfloorPos
      _ ≤ Real.log (2 * (x : ℝ) / V) / Real.log 2 := by
        apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
        exact Real.log_le_log (by positivity) htwiceFloorLe
      _ ≤ vaughanFourthScaleLog V x / Real.log 2 := by
        apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
        exact le_max_right _ _

noncomputable def vaughanPrimitiveMeanLowLogCoefficient : ℝ :=
  2 * (7 / 6 : ℝ) * Real.sqrt (7 / 6 : ℝ) *
    (1 / 3 + 3 / (2 * Real.log 2))

noncomputable def vaughanPrimitiveMeanHighLogCoefficient : ℝ :=
  2 * (4 / 3 : ℝ) * Real.sqrt (4 / 3 : ℝ) *
    (1 / 3 + 3 / (2 * Real.log 2))

noncomputable def vaughanPrimitiveMeanAlgebraicScale
    (U V : ℝ) (x : ℕ) (q : ℝ) : ℝ :=
  U * q ^ 2 +
    ((x : ℝ) + q ^ 2 * Real.sqrt q * V) +
    ((x : ℝ) + q ^ 2 * Real.sqrt q * U) +
    ((x : ℝ) + q * Real.sqrt ((x : ℝ) * U * V) +
      Real.sqrt 2 * q * (x : ℝ) / Real.sqrt U +
      q ^ 2 * Real.sqrt (x : ℝ)) +
    ((x : ℝ) + q * (x : ℝ) / Real.sqrt V +
      Real.sqrt 2 * q * (x : ℝ) / Real.sqrt U +
      q ^ 2 * Real.sqrt (x : ℝ))

noncomputable def vaughanPrimitiveMeanLogScale
    (U V : ℝ) (x : ℕ) : ℝ :=
  max ((Real.log ((x : ℝ) * V)) ^ 2)
    (max ((Real.log ((x : ℝ) * U)) ^ 2)
      (max ((Real.log (2 * U * V)) ^ 2 * Real.log (4 * (x : ℝ)))
        (vaughanFourthScaleLog V x *
          Real.sqrt (vaughanFourthScaleLog V x) *
          Real.log (Real.exp 3 * V) * Real.log (4 * (x : ℝ)))))

theorem vaughanPrimitiveMeanHighLogCoefficient_pos :
    0 < vaughanPrimitiveMeanHighLogCoefficient := by
  unfold vaughanPrimitiveMeanHighLogCoefficient
  positivity

theorem vaughanPrimitiveMeanLogScale_nonneg (U V : ℝ) (x : ℕ) :
    0 ≤ vaughanPrimitiveMeanLogScale U V x :=
  (sq_nonneg _).trans (le_max_left _ _)

theorem vaughanPrimitiveMeanLogScale_first_le (U V : ℝ) (x : ℕ) :
    Real.log ((x : ℝ) * V) ^ 2 ≤ vaughanPrimitiveMeanLogScale U V x :=
  le_max_left _ _

theorem vaughanPrimitiveMeanLogScale_second_le (U V : ℝ) (x : ℕ) :
    Real.log ((x : ℝ) * U) ^ 2 ≤ vaughanPrimitiveMeanLogScale U V x :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem vaughanPrimitiveMeanLogScale_third_le (U V : ℝ) (x : ℕ) :
    Real.log (2 * U * V) ^ 2 * Real.log (4 * (x : ℝ)) ≤
      vaughanPrimitiveMeanLogScale U V x :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem vaughanPrimitiveMeanLogScale_fourth_le (U V : ℝ) (x : ℕ) :
    vaughanFourthScaleLog V x * Real.sqrt (vaughanFourthScaleLog V x) *
        Real.log (Real.exp 3 * V) * Real.log (4 * (x : ℝ)) ≤
      vaughanPrimitiveMeanLogScale U V x :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem one_le_vaughanPrimitiveMeanLogScale
    {U V : ℝ} {x : ℕ} (hx : 4 ≤ x) (hV : 1 ≤ V) :
    1 ≤ vaughanPrimitiveMeanLogScale U V x := by
  have hx0 : 0 ≤ (x : ℝ) := by positivity
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hxV : (x : ℝ) ≤ (x : ℝ) * V := by
    calc
      (x : ℝ) = (x : ℝ) * 1 := by ring
      _ ≤ (x : ℝ) * V := mul_le_mul_of_nonneg_left hV hx0
  have hlog : 1 ≤ Real.log ((x : ℝ) * V) :=
    (one_le_log_natCast hx).trans (Real.log_le_log hxpos hxV)
  have hsq : 1 ≤ Real.log ((x : ℝ) * V) ^ 2 := by nlinarith
  exact hsq.trans (vaughanPrimitiveMeanLogScale_first_le U V x)

theorem sqrt_vaughanCubeRoot (x : ℕ) :
    Real.sqrt (vaughanCubeRoot x) = vaughanSixthRoot x := by
  rw [← vaughanSixthRoot_sq x]
  exact Real.sqrt_sq (vaughanSixthRoot_nonneg x)

theorem sqrt_natCast_mul_vaughanCubeRoot_sq (x : ℕ) :
    Real.sqrt ((x : ℝ) * vaughanCubeRoot x * vaughanCubeRoot x) =
      Real.sqrt (x : ℝ) * vaughanCubeRoot x := by
  rw [mul_assoc, Real.sqrt_mul (Nat.cast_nonneg x),
    Real.sqrt_mul_self (vaughanCubeRoot_nonneg x)]

theorem natCast_div_vaughanSixthRoot {x : ℕ} (hx : 1 ≤ x) :
    (x : ℝ) / vaughanSixthRoot x =
      Real.sqrt (x : ℝ) * vaughanCubeRoot x := by
  rw [← vaughanSixthRoot_pow_five x,
    div_eq_iff (vaughanSixthRoot_pos hx).ne', ← pow_succ]
  exact (vaughanSixthRoot_pow_six x).symm

theorem sqrt_mul_mul_self
    {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) :
    Real.sqrt (a * u * u) = Real.sqrt a * u := by
  rw [mul_assoc, Real.sqrt_mul ha, Real.sqrt_mul_self hu]

theorem vaughanPrimitiveMeanAlgebraicScale_low_le
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq0 : 0 ≤ q) (hq : q ≤ vaughanCubeRoot x) :
    vaughanPrimitiveMeanAlgebraicScale
        (vaughanCubeRoot x) (vaughanCubeRoot x) x q ≤
      4 * (x : ℝ) + 2 * Real.sqrt (x : ℝ) * q ^ 2 +
        3 * (q * Real.sqrt q) * vaughanCubeRoot x ^ 2 +
        (2 + 2 * Real.sqrt 2) * q *
          (Real.sqrt (x : ℝ) * vaughanCubeRoot x) := by
  have hx1 : 1 ≤ x := by omega
  have hc0 : 0 ≤ vaughanCubeRoot x := vaughanCubeRoot_nonneg x
  have hc1 : 1 ≤ vaughanCubeRoot x := one_le_vaughanCubeRoot hx1
  have hsqrtq0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hsqrtq_le_c : Real.sqrt q ≤ vaughanCubeRoot x := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact hc0
    · have hc_le_sq : vaughanCubeRoot x ≤ vaughanCubeRoot x ^ 2 := by
        nlinarith
      exact hq.trans hc_le_sq
  have hq_le_sqrtq_mul_c :
      q ≤ Real.sqrt q * vaughanCubeRoot x := by
    calc
      q = Real.sqrt q * Real.sqrt q := by
        nlinarith [Real.sq_sqrt hq0]
      _ ≤ Real.sqrt q * vaughanCubeRoot x :=
        mul_le_mul_of_nonneg_left hsqrtq_le_c hsqrtq0
  have hfirst :
      vaughanCubeRoot x * q ^ 2 ≤
        (q * Real.sqrt q) * vaughanCubeRoot x ^ 2 := by
    calc
      vaughanCubeRoot x * q ^ 2 =
          (q * vaughanCubeRoot x) * q := by ring
      _ ≤ (q * vaughanCubeRoot x) *
          (Real.sqrt q * vaughanCubeRoot x) :=
        mul_le_mul_of_nonneg_left hq_le_sqrtq_mul_c
          (mul_nonneg hq0 hc0)
      _ = (q * Real.sqrt q) * vaughanCubeRoot x ^ 2 := by ring
  have hsecond :
      q ^ 2 * Real.sqrt q * vaughanCubeRoot x ≤
        (q * Real.sqrt q) * vaughanCubeRoot x ^ 2 := by
    calc
      q ^ 2 * Real.sqrt q * vaughanCubeRoot x =
          (q * Real.sqrt q * vaughanCubeRoot x) * q := by ring
      _ ≤ (q * Real.sqrt q * vaughanCubeRoot x) *
          vaughanCubeRoot x :=
        mul_le_mul_of_nonneg_left hq
          (mul_nonneg (mul_nonneg hq0 hsqrtq0) hc0)
      _ = (q * Real.sqrt q) * vaughanCubeRoot x ^ 2 := by ring
  have hcollect :
      vaughanPrimitiveMeanAlgebraicScale
          (vaughanCubeRoot x) (vaughanCubeRoot x) x q =
        4 * (x : ℝ) + 2 * Real.sqrt (x : ℝ) * q ^ 2 +
          vaughanCubeRoot x * q ^ 2 +
          2 * (q ^ 2 * Real.sqrt q * vaughanCubeRoot x) +
          (2 + 2 * Real.sqrt 2) * q *
            (Real.sqrt (x : ℝ) * vaughanCubeRoot x) := by
    unfold vaughanPrimitiveMeanAlgebraicScale
    rw [sqrt_natCast_mul_vaughanCubeRoot_sq x, sqrt_vaughanCubeRoot x]
    simp only [mul_div_assoc]
    rw [natCast_div_vaughanSixthRoot hx1]
    ring
  rw [hcollect]
  nlinarith

theorem vaughanPrimitiveMeanAlgebraicScale_high_le
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq : vaughanCubeRoot x ≤ q)
    (hqsqrt : q ≤ Real.sqrt (x : ℝ)) :
    vaughanPrimitiveMeanAlgebraicScale
        (vaughanCubeRoot x ^ 2 / q)
        (vaughanCubeRoot x ^ 2 / q) x q ≤
      4 * (x : ℝ) + 2 * Real.sqrt (x : ℝ) * q ^ 2 +
        (3 + 2 * Real.sqrt 2) * (q * Real.sqrt q) *
          vaughanCubeRoot x ^ 2 +
        2 * q * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) := by
  have hx1 : 1 ≤ x := by omega
  have hc0 : 0 ≤ vaughanCubeRoot x := vaughanCubeRoot_nonneg x
  have hcpos : 0 < vaughanCubeRoot x := vaughanCubeRoot_pos hx1
  have hqpos : 0 < q := hcpos.trans_le hq
  have hq0 : 0 ≤ q := hqpos.le
  have hsqrtqpos : 0 < Real.sqrt q := Real.sqrt_pos.2 hqpos
  have hU0 : 0 ≤ vaughanCubeRoot x ^ 2 / q := by positivity
  have hsqrtU :
      Real.sqrt (vaughanCubeRoot x ^ 2 / q) =
        vaughanCubeRoot x / Real.sqrt q := by
    rw [Real.sqrt_div (sq_nonneg (vaughanCubeRoot x)) q,
      Real.sqrt_sq hc0]
  have hUqSq :
      (vaughanCubeRoot x ^ 2 / q) * q ^ 2 =
        vaughanCubeRoot x ^ 2 * q := by
    field_simp [ne_of_gt hqpos]
  have hqSqSqrtU :
      q ^ 2 * Real.sqrt q * (vaughanCubeRoot x ^ 2 / q) =
        (q * Real.sqrt q) * vaughanCubeRoot x ^ 2 := by
    field_simp [ne_of_gt hqpos]
  have hmixed :
      q * Real.sqrt ((x : ℝ) *
          (vaughanCubeRoot x ^ 2 / q) *
          (vaughanCubeRoot x ^ 2 / q)) =
        Real.sqrt (x : ℝ) * vaughanCubeRoot x ^ 2 := by
    rw [sqrt_mul_mul_self (Nat.cast_nonneg x) hU0]
    field_simp [ne_of_gt hqpos]
  have hplainDiv :
      q * (x : ℝ) /
          Real.sqrt (vaughanCubeRoot x ^ 2 / q) =
        (q * Real.sqrt q) * vaughanCubeRoot x ^ 2 := by
    rw [hsqrtU, ← vaughanCubeRoot_cube x]
    field_simp [ne_of_gt hcpos, ne_of_gt hsqrtqpos]
  have hsqrtTwoDiv :
      Real.sqrt 2 * q * (x : ℝ) /
          Real.sqrt (vaughanCubeRoot x ^ 2 / q) =
        Real.sqrt 2 * (q * Real.sqrt q) * vaughanCubeRoot x ^ 2 := by
    rw [hsqrtU, ← vaughanCubeRoot_cube x]
    field_simp [ne_of_gt hcpos, ne_of_gt hsqrtqpos]
  have hcollect :
      vaughanPrimitiveMeanAlgebraicScale
          (vaughanCubeRoot x ^ 2 / q)
          (vaughanCubeRoot x ^ 2 / q) x q =
        4 * (x : ℝ) + 2 * Real.sqrt (x : ℝ) * q ^ 2 +
          (3 + 2 * Real.sqrt 2) * (q * Real.sqrt q) *
            vaughanCubeRoot x ^ 2 +
          q * vaughanCubeRoot x ^ 2 +
          Real.sqrt (x : ℝ) * vaughanCubeRoot x ^ 2 := by
    unfold vaughanPrimitiveMeanAlgebraicScale
    rw [hUqSq, hqSqSqrtU, hmixed, hsqrtTwoDiv, hplainDiv]
    ring
  have hc_le_sqrt :
      vaughanCubeRoot x ≤ Real.sqrt (x : ℝ) :=
    hq.trans hqsqrt
  have hcSq_le :
      vaughanCubeRoot x ^ 2 ≤
        Real.sqrt (x : ℝ) * vaughanCubeRoot x := by
    simpa [pow_two] using mul_le_mul_of_nonneg_right hc_le_sqrt hc0
  have hlinearOne :
      q * vaughanCubeRoot x ^ 2 ≤
        q * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) :=
    mul_le_mul_of_nonneg_left hcSq_le hq0
  have hlinearTwo :
      Real.sqrt (x : ℝ) * vaughanCubeRoot x ^ 2 ≤
        q * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) := by
    calc
      Real.sqrt (x : ℝ) * vaughanCubeRoot x ^ 2 =
          (Real.sqrt (x : ℝ) * vaughanCubeRoot x) *
            vaughanCubeRoot x := by ring
      _ ≤ (Real.sqrt (x : ℝ) * vaughanCubeRoot x) * q :=
        mul_le_mul_of_nonneg_left hq
          (mul_nonneg (Real.sqrt_nonneg _) hc0)
      _ = q * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) := by ring
  rw [hcollect]
  nlinarith

theorem two_add_two_sqrt_two_le_five :
    (2 : ℝ) + 2 * Real.sqrt 2 ≤ 5 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_nonneg (2 : ℝ)]

theorem three_add_two_sqrt_two_le_six :
    (3 : ℝ) + 2 * Real.sqrt 2 ≤ 6 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_nonneg (2 : ℝ)]

theorem vaughanPrimitiveMeanAlgebraicScale_low_le_polynomial
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq0 : 0 ≤ q) (hq : q ≤ vaughanCubeRoot x) :
    vaughanPrimitiveMeanAlgebraicScale
        (vaughanCubeRoot x) (vaughanCubeRoot x) x q ≤
      vaughanPrimitiveMeanPolynomial x q := by
  have hbase := vaughanPrimitiveMeanAlgebraicScale_low_le hx hq0 hq
  have hthree : 0 ≤ (q * Real.sqrt q) * vaughanCubeRoot x ^ 2 := by
    positivity
  have hlinear :
      0 ≤ q * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) :=
    mul_nonneg hq0
      (mul_nonneg (Real.sqrt_nonneg _) (vaughanCubeRoot_nonneg x))
  have hthreeCoeff :
      3 * ((q * Real.sqrt q) * vaughanCubeRoot x ^ 2) ≤
        6 * ((q * Real.sqrt q) * vaughanCubeRoot x ^ 2) := by
    nlinarith
  have hlinearCoeff :
      (2 + 2 * Real.sqrt 2) *
          (q * (Real.sqrt (x : ℝ) * vaughanCubeRoot x)) ≤
        5 * (q * (Real.sqrt (x : ℝ) * vaughanCubeRoot x)) :=
    mul_le_mul_of_nonneg_right two_add_two_sqrt_two_le_five hlinear
  unfold vaughanPrimitiveMeanPolynomial
  nlinarith

theorem vaughanPrimitiveMeanAlgebraicScale_high_le_polynomial
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq : vaughanCubeRoot x ≤ q)
    (hqsqrt : q ≤ Real.sqrt (x : ℝ)) :
    vaughanPrimitiveMeanAlgebraicScale
        (vaughanCubeRoot x ^ 2 / q)
        (vaughanCubeRoot x ^ 2 / q) x q ≤
      vaughanPrimitiveMeanPolynomial x q := by
  have hbase := vaughanPrimitiveMeanAlgebraicScale_high_le hx hq hqsqrt
  have hq0 : 0 ≤ q :=
    (vaughanCubeRoot_nonneg x).trans hq
  have hthree : 0 ≤ (q * Real.sqrt q) * vaughanCubeRoot x ^ 2 := by
    positivity
  have hlinear :
      0 ≤ q * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) :=
    mul_nonneg hq0
      (mul_nonneg (Real.sqrt_nonneg _) (vaughanCubeRoot_nonneg x))
  have hthreeCoeff :
      (3 + 2 * Real.sqrt 2) *
          ((q * Real.sqrt q) * vaughanCubeRoot x ^ 2) ≤
        6 * ((q * Real.sqrt q) * vaughanCubeRoot x ^ 2) :=
    mul_le_mul_of_nonneg_right three_add_two_sqrt_two_le_six hthree
  have hlinearCoeff :
      2 * (q * (Real.sqrt (x : ℝ) * vaughanCubeRoot x)) ≤
        5 * (q * (Real.sqrt (x : ℝ) * vaughanCubeRoot x)) := by
    nlinarith
  unfold vaughanPrimitiveMeanPolynomial
  nlinarith

theorem log_two_le_half_log_natCast
    {x : ℕ} (hx : 4 ≤ x) :
    Real.log 2 ≤ (1 / 2 : ℝ) * Real.log (x : ℝ) := by
  have hlogFour : Real.log 4 ≤ Real.log (x : ℝ) := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast hx
  rw [Real.log_four_eq] at hlogFour
  linarith

theorem log_natCast_mul_vaughanCubeRoot_eq
    {x : ℕ} (hx : 1 ≤ x) :
    Real.log ((x : ℝ) * vaughanCubeRoot x) =
      (4 / 3 : ℝ) * Real.log (x : ℝ) := by
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hx)
  have hcpos := vaughanCubeRoot_pos hx
  have hlogCube : Real.log (vaughanCubeRoot x) =
      (1 / 3 : ℝ) * Real.log (x : ℝ) := by
    unfold vaughanCubeRoot
    exact Real.log_rpow hxpos _
  rw [Real.log_mul hxpos.ne' hcpos.ne', hlogCube]
  ring

theorem log_two_mul_vaughanCubeRoot_sq_eq
    {x : ℕ} (hx : 1 ≤ x) :
    Real.log (2 * vaughanCubeRoot x * vaughanCubeRoot x) =
      Real.log 2 + (2 / 3 : ℝ) * Real.log (x : ℝ) := by
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hx)
  have hcpos := vaughanCubeRoot_pos hx
  have hlogCube : Real.log (vaughanCubeRoot x) =
      (1 / 3 : ℝ) * Real.log (x : ℝ) := by
    unfold vaughanCubeRoot
    exact Real.log_rpow hxpos _
  rw [Real.log_mul (mul_ne_zero (by norm_num) hcpos.ne') hcpos.ne',
    Real.log_mul (by norm_num) hcpos.ne', hlogCube]
  ring

theorem log_two_mul_vaughanCubeRoot_sq_le
    {x : ℕ} (hx : 4 ≤ x) :
    Real.log (2 * vaughanCubeRoot x * vaughanCubeRoot x) ≤
      (7 / 6 : ℝ) * Real.log (x : ℝ) := by
  rw [log_two_mul_vaughanCubeRoot_sq_eq (by omega : 1 ≤ x)]
  linarith [log_two_le_half_log_natCast hx]

theorem log_exp_three_mul_vaughanCubeRoot_eq
    {x : ℕ} (hx : 1 ≤ x) :
    Real.log (Real.exp 3 * vaughanCubeRoot x) =
      3 + (1 / 3 : ℝ) * Real.log (x : ℝ) := by
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hx)
  have hcpos := vaughanCubeRoot_pos hx
  have hlogCube : Real.log (vaughanCubeRoot x) =
      (1 / 3 : ℝ) * Real.log (x : ℝ) := by
    unfold vaughanCubeRoot
    exact Real.log_rpow hxpos _
  rw [Real.log_mul (Real.exp_ne_zero 3) hcpos.ne', Real.log_exp,
    hlogCube]

theorem log_exp_three_mul_vaughanCubeRoot_le
    {x : ℕ} (hx : 4 ≤ x) :
    Real.log (Real.exp 3 * vaughanCubeRoot x) ≤
      (1 / 3 + 3 / (2 * Real.log 2)) * Real.log (x : ℝ) := by
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio :
      1 ≤ Real.log (x : ℝ) / (2 * Real.log 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hlogFour : Real.log 4 ≤ Real.log (x : ℝ) := by
      apply Real.log_le_log (by norm_num)
      exact_mod_cast hx
    rw [Real.log_four_eq] at hlogFour
    simpa only [one_mul] using hlogFour
  rw [log_exp_three_mul_vaughanCubeRoot_eq (by omega : 1 ≤ x)]
  have hthree : (3 : ℝ) ≤
      3 * (Real.log (x : ℝ) / (2 * Real.log 2)) := by
    nlinarith
  calc
    3 + (1 / 3 : ℝ) * Real.log (x : ℝ) ≤
        3 * (Real.log (x : ℝ) / (2 * Real.log 2)) +
          (1 / 3 : ℝ) * Real.log (x : ℝ) := by
      nlinarith [hthree]
    _ = (1 / 3 + 3 / (2 * Real.log 2)) * Real.log (x : ℝ) := by
      field_simp; ring

theorem log_four_mul_natCast_le
    {x : ℕ} (hx : 4 ≤ x) :
    Real.log (4 * (x : ℝ)) ≤ 2 * Real.log (x : ℝ) := by
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  rw [Real.log_mul (by norm_num) hxpos.ne']
  have hlogFour : Real.log 4 ≤ Real.log (x : ℝ) := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast hx
  linarith

theorem eleven_sixths_le_vaughan_log_coefficient_base :
    (11 / 6 : ℝ) ≤ 1 / 3 + 3 / (2 * Real.log 2) := by
  have hlogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogTwoLe : Real.log 2 ≤ 1 :=
    (le_of_lt Real.log_two_lt_d9).trans (by norm_num)
  have hfrac : (3 / 2 : ℝ) ≤ 3 / (2 * Real.log 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

theorem eleven_thirds_le_vaughanPrimitiveMeanLowLogCoefficient :
    (11 / 3 : ℝ) ≤ vaughanPrimitiveMeanLowLogCoefficient := by
  unfold vaughanPrimitiveMeanLowLogCoefficient
  calc
    (11 / 3 : ℝ) = 2 * 1 * 1 * (11 / 6 : ℝ) := by ring
    _ ≤ 2 * (7 / 6 : ℝ) * Real.sqrt (7 / 6 : ℝ) *
        (1 / 3 + 3 / (2 * Real.log 2)) := by
      gcongr
      · norm_num
      · exact Real.one_le_sqrt.mpr (by norm_num)
      · exact eleven_sixths_le_vaughan_log_coefficient_base

theorem sq_le_mul_cube_mul_sqrt_of_le_mul
    {ell z b C : ℝ} (hell : 1 ≤ ell) (hz0 : 0 ≤ z) (hb0 : 0 ≤ b)
    (hz : z ≤ b * ell) (hcoef : b ^ 2 ≤ C) :
    z ^ 2 ≤ C * (ell ^ 3 * Real.sqrt ell) := by
  have hsqrt : 1 ≤ Real.sqrt ell := Real.one_le_sqrt.mpr hell
  have htail : ell ^ 2 ≤ ell ^ 3 * Real.sqrt ell := by
    calc
      ell ^ 2 = ell ^ 2 * 1 := by ring
      _ ≤ ell ^ 2 * (ell * Real.sqrt ell) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg ell)
        nlinarith
      _ = ell ^ 3 * Real.sqrt ell := by ring
  calc
    z ^ 2 ≤ (b * ell) ^ 2 :=
      (sq_le_sq₀ hz0 (mul_nonneg hb0 (zero_le_one.trans hell))).2 hz
    _ = b ^ 2 * ell ^ 2 := by ring
    _ ≤ C * ell ^ 2 :=
      mul_le_mul_of_nonneg_right hcoef (sq_nonneg ell)
    _ ≤ C * (ell ^ 3 * Real.sqrt ell) :=
      mul_le_mul_of_nonneg_left htail ((sq_nonneg b).trans hcoef)

theorem sq_mul_le_mul_cube_mul_sqrt_of_le_mul
    {ell z b f C : ℝ} (hell : 1 ≤ ell) (hz0 : 0 ≤ z) (hb0 : 0 ≤ b)
    (hz : z ≤ b * ell) (hf0 : 0 ≤ f) (hf : f ≤ 2 * ell)
    (hcoef : 2 * b ^ 2 ≤ C) :
    z ^ 2 * f ≤ C * (ell ^ 3 * Real.sqrt ell) := by
  have hsqrt : 1 ≤ Real.sqrt ell := Real.one_le_sqrt.mpr hell
  have hzsq : z ^ 2 ≤ (b * ell) ^ 2 :=
    (sq_le_sq₀ hz0 (mul_nonneg hb0 (zero_le_one.trans hell))).2 hz
  calc
    z ^ 2 * f ≤ (b * ell) ^ 2 * (2 * ell) :=
      mul_le_mul hzsq hf hf0 (sq_nonneg _)
    _ = (2 * b ^ 2) * ell ^ 3 := by ring
    _ ≤ C * ell ^ 3 := by
      apply mul_le_mul_of_nonneg_right hcoef
      positivity
    _ ≤ C * (ell ^ 3 * Real.sqrt ell) := by
      apply mul_le_mul_of_nonneg_left _ ((mul_nonneg (by norm_num) (sq_nonneg b)).trans hcoef)
      calc
        ell ^ 3 = ell ^ 3 * 1 := by ring
        _ ≤ ell ^ 3 * Real.sqrt ell :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)

theorem mul_sqrt_mul_mul_le_log_envelope
    {ell scale b e D f : ℝ} (hell : 1 ≤ ell)
    (_hscale0 : 0 ≤ scale) (hscale : scale ≤ b * ell)
    (hb0 : 0 ≤ b) (he0 : 0 ≤ e) (he : e ≤ D * ell)
    (hD0 : 0 ≤ D) (hf0 : 0 ≤ f) (hf : f ≤ 2 * ell) :
    scale * Real.sqrt scale * e * f ≤
      (2 * b * Real.sqrt b * D) * (ell ^ 3 * Real.sqrt ell) := by
  have hell0 : 0 ≤ ell := zero_le_one.trans hell
  have hsqrt : Real.sqrt scale ≤ Real.sqrt (b * ell) :=
    Real.sqrt_le_sqrt hscale
  calc
    scale * Real.sqrt scale * e * f ≤
        (b * ell) * Real.sqrt (b * ell) * (D * ell) * (2 * ell) := by
      gcongr
    _ = (2 * b * Real.sqrt b * D) * (ell ^ 3 * Real.sqrt ell) := by
      rw [Real.sqrt_mul hb0]
      ring

theorem vaughanFourthScaleLog_low_le
    {x : ℕ} (hx : 4 ≤ x) :
    vaughanFourthScaleLog (vaughanCubeRoot x) x ≤
      (7 / 6 : ℝ) * Real.log (x : ℝ) := by
  have hcpos := vaughanCubeRoot_pos (by omega : 1 ≤ x)
  have harg :
      2 * (x : ℝ) / vaughanCubeRoot x =
        2 * vaughanCubeRoot x * vaughanCubeRoot x := by
    rw [← vaughanCubeRoot_cube x]
    field_simp [hcpos.ne']
  have hraw0 : 0 ≤ Real.log (2 * (x : ℝ) / vaughanCubeRoot x) := by
    rw [harg]
    apply Real.log_nonneg
    nlinarith [one_le_vaughanCubeRoot (by omega : 1 ≤ x),
      sq_nonneg (vaughanCubeRoot x)]
  rw [vaughanFourthScaleLog, max_eq_right hraw0, harg]
  exact log_two_mul_vaughanCubeRoot_sq_le hx

theorem vaughanPrimitiveMeanLogScale_low_le
    {x : ℕ} (hx : 4 ≤ x) :
    vaughanPrimitiveMeanLogScale
        (vaughanCubeRoot x) (vaughanCubeRoot x) x ≤
      vaughanPrimitiveMeanLowLogCoefficient *
        vaughanPrimitiveMeanLogPower x := by
  have hxone : 1 ≤ x := by omega
  have hell := one_le_log_natCast hx
  have hcpos := vaughanCubeRoot_pos hxone
  have hfirst0 : 0 ≤ Real.log ((x : ℝ) * vaughanCubeRoot x) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast hxone) (one_le_vaughanCubeRoot hxone))
  have hfirst : Real.log ((x : ℝ) * vaughanCubeRoot x) ≤
      (4 / 3 : ℝ) * Real.log (x : ℝ) := by
    rw [log_natCast_mul_vaughanCubeRoot_eq hxone]
  have hthird0 :
      0 ≤ Real.log (2 * vaughanCubeRoot x * vaughanCubeRoot x) := by
    apply Real.log_nonneg
    nlinarith [one_le_vaughanCubeRoot hxone,
      sq_nonneg (vaughanCubeRoot x)]
  have hthird := log_two_mul_vaughanCubeRoot_sq_le hx
  have hfourLog0 : 0 ≤ Real.log (4 * (x : ℝ)) := by
    apply Real.log_nonneg
    have hxReal : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxone
    nlinarith
  have hfourLog := log_four_mul_natCast_le hx
  have hExp0 : 0 ≤ Real.log (Real.exp 3 * vaughanCubeRoot x) := by
    apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num))
      (one_le_vaughanCubeRoot hxone)
  have hExp := log_exp_three_mul_vaughanCubeRoot_le hx
  have hbase0 : 0 ≤ 1 / 3 + 3 / (2 * Real.log 2) := by positivity
  have hlowFirst : (4 / 3 : ℝ) ^ 2 ≤
      vaughanPrimitiveMeanLowLogCoefficient := by
    exact (by norm_num : (4 / 3 : ℝ) ^ 2 ≤ 11 / 3).trans
      eleven_thirds_le_vaughanPrimitiveMeanLowLogCoefficient
  have hlowThird : 2 * (7 / 6 : ℝ) ^ 2 ≤
      vaughanPrimitiveMeanLowLogCoefficient := by
    exact (by norm_num : 2 * (7 / 6 : ℝ) ^ 2 ≤ 11 / 3).trans
      eleven_thirds_le_vaughanPrimitiveMeanLowLogCoefficient
  unfold vaughanPrimitiveMeanLogScale
  apply max_le
  · exact sq_le_mul_cube_mul_sqrt_of_le_mul hell hfirst0 (by norm_num) hfirst hlowFirst
  · apply max_le
    · exact sq_le_mul_cube_mul_sqrt_of_le_mul hell hfirst0 (by norm_num) hfirst hlowFirst
    · apply max_le
      · exact sq_mul_le_mul_cube_mul_sqrt_of_le_mul hell hthird0 (by norm_num) hthird hfourLog0
          hfourLog hlowThird
      · unfold vaughanPrimitiveMeanLowLogCoefficient
        exact mul_sqrt_mul_mul_le_log_envelope hell
          (vaughanFourthScaleLog_nonneg (vaughanCubeRoot x) x)
          (vaughanFourthScaleLog_low_le hx) (by norm_num) hExp0 hExp hbase0
          hfourLog0 hfourLog

theorem vaughanPrimitiveMeanLowLogCoefficient_le_high :
    vaughanPrimitiveMeanLowLogCoefficient ≤
      vaughanPrimitiveMeanHighLogCoefficient := by
  unfold vaughanPrimitiveMeanLowLogCoefficient
    vaughanPrimitiveMeanHighLogCoefficient
  have hab : (7 / 6 : ℝ) ≤ 4 / 3 := by norm_num
  have hsqrt : Real.sqrt (7 / 6 : ℝ) ≤ Real.sqrt (4 / 3 : ℝ) :=
    Real.sqrt_le_sqrt hab
  have hD : 0 ≤ 1 / 3 + 3 / (2 * Real.log 2) := by positivity
  have hproduct :
      (7 / 6 : ℝ) * Real.sqrt (7 / 6 : ℝ) ≤
        (4 / 3 : ℝ) * Real.sqrt (4 / 3 : ℝ) :=
    mul_le_mul hab hsqrt (Real.sqrt_nonneg _) (by norm_num)
  apply mul_le_mul_of_nonneg_right _ hD
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left hproduct (by norm_num : (0 : ℝ) ≤ 2)

theorem vaughanCubeRoot_sq_div_pos
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq : vaughanCubeRoot x ≤ q) :
    0 < vaughanCubeRoot x ^ 2 / q := by
  have hcpos := vaughanCubeRoot_pos (by omega : 1 ≤ x)
  have hqpos : 0 < q := hcpos.trans_le hq
  positivity

theorem vaughanCubeRoot_sq_div_le_vaughanCubeRoot
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq : vaughanCubeRoot x ≤ q) :
    vaughanCubeRoot x ^ 2 / q ≤ vaughanCubeRoot x := by
  have hcpos := vaughanCubeRoot_pos (by omega : 1 ≤ x)
  have hqpos : 0 < q := hcpos.trans_le hq
  rw [div_le_iff₀ hqpos]
  nlinarith

theorem vaughanFourthScaleLog_high_le
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq : vaughanCubeRoot x ≤ q)
    (hqsqrt : q ≤ Real.sqrt (x : ℝ)) :
    vaughanFourthScaleLog (vaughanCubeRoot x ^ 2 / q) x ≤
      (4 / 3 : ℝ) * Real.log (x : ℝ) := by
  have hxone : 1 ≤ x := by omega
  have hcpos := vaughanCubeRoot_pos hxone
  have hqpos : 0 < q := hcpos.trans_le hq
  have hcutpos := vaughanCubeRoot_sq_div_pos hx hq
  have hsqrtTwo : 2 ≤ Real.sqrt (x : ℝ) := by
    calc
      (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ Real.sqrt (x : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hx)
  have htwoQ : 2 * q ≤ (x : ℝ) := by
    have hsqrtSq := Real.sq_sqrt (show 0 ≤ (x : ℝ) by positivity)
    nlinarith
  have hargEq :
      2 * (x : ℝ) / (vaughanCubeRoot x ^ 2 / q) =
        2 * vaughanCubeRoot x * q := by
    rw [← vaughanCubeRoot_cube x]
    field_simp [hcpos.ne', hqpos.ne']
  have hargLe :
      2 * (x : ℝ) / (vaughanCubeRoot x ^ 2 / q) ≤
        (x : ℝ) * vaughanCubeRoot x := by
    rw [hargEq]
    calc
      2 * vaughanCubeRoot x * q = vaughanCubeRoot x * (2 * q) := by ring
      _ ≤ vaughanCubeRoot x * (x : ℝ) :=
        mul_le_mul_of_nonneg_left htwoQ hcpos.le
      _ = (x : ℝ) * vaughanCubeRoot x := by ring
  have hraw0 :
      0 ≤ Real.log (2 * (x : ℝ) /
        (vaughanCubeRoot x ^ 2 / q)) := by
    rw [hargEq]
    apply Real.log_nonneg
    nlinarith [one_le_vaughanCubeRoot hxone]
  rw [vaughanFourthScaleLog, max_eq_right hraw0]
  exact (Real.log_le_log (by positivity) hargLe).trans_eq
    (log_natCast_mul_vaughanCubeRoot_eq hxone)

theorem vaughanPrimitiveMeanLogScale_high_le
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq : vaughanCubeRoot x ≤ q)
    (hqsqrt : q ≤ Real.sqrt (x : ℝ)) :
    vaughanPrimitiveMeanLogScale
        (vaughanCubeRoot x ^ 2 / q)
        (vaughanCubeRoot x ^ 2 / q) x ≤
      vaughanPrimitiveMeanHighLogCoefficient *
        vaughanPrimitiveMeanLogPower x := by
  have hxone : 1 ≤ x := by omega
  have hcpos := vaughanCubeRoot_pos hxone
  have hqpos : 0 < q := hcpos.trans_le hq
  let U := vaughanCubeRoot x ^ 2 / q
  have hUpos : 0 < U := vaughanCubeRoot_sq_div_pos hx hq
  have hUone : 1 ≤ U :=
    one_le_vaughanPrimitiveMeanHighCutoff hx hq hqsqrt
  have hUle : U ≤ vaughanCubeRoot x := vaughanCubeRoot_sq_div_le_vaughanCubeRoot hx hq
  have hell := one_le_log_natCast hx
  have hxpos : 0 < (x : ℝ) := by positivity
  have hfirstArg : (x : ℝ) * U ≤ (x : ℝ) * vaughanCubeRoot x :=
    mul_le_mul_of_nonneg_left hUle (by positivity)
  have hfirst0 : 0 ≤ Real.log ((x : ℝ) * U) := by
    apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hxone)
      hUone
  have hfirst : Real.log ((x : ℝ) * U) ≤
      (4 / 3 : ℝ) * Real.log (x : ℝ) :=
    (Real.log_le_log (by positivity) hfirstArg).trans_eq
      (log_natCast_mul_vaughanCubeRoot_eq hxone)
  have hthirdArg : 2 * U * U ≤
      2 * vaughanCubeRoot x * vaughanCubeRoot x := by
    nlinarith [hUpos.le, hcpos.le]
  have hthird0 : 0 ≤ Real.log (2 * U * U) := by
    apply Real.log_nonneg
    nlinarith [hUone]
  have hthird : Real.log (2 * U * U) ≤
      (7 / 6 : ℝ) * Real.log (x : ℝ) :=
    (Real.log_le_log (by positivity) hthirdArg).trans
      (log_two_mul_vaughanCubeRoot_sq_le hx)
  have hfourLog0 : 0 ≤ Real.log (4 * (x : ℝ)) :=
    Real.log_nonneg (by
      have : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxone
      nlinarith)
  have hfourLog := log_four_mul_natCast_le hx
  have hExpArg : Real.exp 3 * U ≤
      Real.exp 3 * vaughanCubeRoot x :=
    mul_le_mul_of_nonneg_left hUle (Real.exp_pos 3).le
  have hExp0 : 0 ≤ Real.log (Real.exp 3 * U) := by
    apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (by norm_num)) hUone
  have hExp : Real.log (Real.exp 3 * U) ≤
      (1 / 3 + 3 / (2 * Real.log 2)) * Real.log (x : ℝ) :=
    (Real.log_le_log (by positivity) hExpArg).trans
      (log_exp_three_mul_vaughanCubeRoot_le hx)
  have hbase0 : 0 ≤ 1 / 3 + 3 / (2 * Real.log 2) := by positivity
  have hhighFirst : (4 / 3 : ℝ) ^ 2 ≤
      vaughanPrimitiveMeanHighLogCoefficient :=
    (by norm_num : (4 / 3 : ℝ) ^ 2 ≤ 11 / 3).trans
      (eleven_thirds_le_vaughanPrimitiveMeanLowLogCoefficient.trans
        vaughanPrimitiveMeanLowLogCoefficient_le_high)
  have hhighThird : 2 * (7 / 6 : ℝ) ^ 2 ≤
      vaughanPrimitiveMeanHighLogCoefficient :=
    (by norm_num : 2 * (7 / 6 : ℝ) ^ 2 ≤ 11 / 3).trans
      (eleven_thirds_le_vaughanPrimitiveMeanLowLogCoefficient.trans
        vaughanPrimitiveMeanLowLogCoefficient_le_high)
  change vaughanPrimitiveMeanLogScale U U x ≤ _
  unfold vaughanPrimitiveMeanLogScale
  apply max_le
  · exact sq_le_mul_cube_mul_sqrt_of_le_mul hell hfirst0 (by norm_num) hfirst hhighFirst
  · apply max_le
    · exact sq_le_mul_cube_mul_sqrt_of_le_mul hell hfirst0 (by norm_num) hfirst hhighFirst
    · apply max_le
      · exact sq_mul_le_mul_cube_mul_sqrt_of_le_mul hell hthird0 (by norm_num) hthird hfourLog0
          hfourLog hhighThird
      · unfold vaughanPrimitiveMeanHighLogCoefficient
        exact mul_sqrt_mul_mul_le_log_envelope hell
          (vaughanFourthScaleLog_nonneg U x)
          (vaughanFourthScaleLog_high_le hx hq hqsqrt) (by norm_num)
          hExp0 hExp hbase0 hfourLog0 hfourLog

theorem one_le_vaughanPrimitiveMeanHighLogCoefficient :
    1 ≤ vaughanPrimitiveMeanHighLogCoefficient := by
  have hlogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogTwoLe : Real.log 2 ≤ 1 :=
    Real.log_two_lt_d9.le.trans (by norm_num)
  have hfrac : (1 : ℝ) ≤ 3 / (2 * Real.log 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hD : (1 : ℝ) ≤ 1 / 3 + 3 / (2 * Real.log 2) := by
    linarith
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (4 / 3 : ℝ) :=
    Real.one_le_sqrt.mpr (by norm_num)
  unfold vaughanPrimitiveMeanHighLogCoefficient
  calc
    (1 : ℝ) ≤ 2 * 1 * 1 * 1 := by norm_num
    _ ≤ 2 * (4 / 3 : ℝ) * Real.sqrt (4 / 3 : ℝ) *
        (1 / 3 + 3 / (2 * Real.log 2)) := by
      gcongr
      norm_num

theorem natCast_le_vaughanPrimitiveMeanPolynomial
    (x : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    (x : ℝ) ≤ vaughanPrimitiveMeanPolynomial x q := by
  have hc0 : 0 ≤ vaughanCubeRoot x := vaughanCubeRoot_nonneg x
  have hsecond : 0 ≤ 2 * Real.sqrt (x : ℝ) * q ^ 2 := by positivity
  have hthird :
      0 ≤ 6 * vaughanCubeRoot x ^ 2 * (q * Real.sqrt q) := by
    positivity
  have hfourth :
      0 ≤ 5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) * q := by
    positivity
  unfold vaughanPrimitiveMeanPolynomial
  have hx0 : 0 ≤ (x : ℝ) := by positivity
  linarith

theorem exists_log_rpow_natCast_le_rpow
    (r s : ℝ) (hs : 0 < s) :
    ∃ X0 : ℕ, 4 ≤ X0 ∧ ∀ x : ℕ, X0 ≤ x →
      Real.rpow (Real.log (x : ℝ)) r ≤ Real.rpow (x : ℝ) s := by
  have hlittle := isLittleO_log_rpow_rpow_atTop r hs
  have hnat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    hlittle.eventuallyLE
  rw [Filter.eventually_atTop] at hnat
  obtain ⟨N, hN⟩ := hnat
  refine ⟨max 4 N, le_max_left _ _, ?_⟩
  intro x hx
  have hNx : N ≤ x := (le_max_right 4 N).trans hx
  have hx4 : 4 ≤ x := (le_max_left 4 N).trans hx
  have hxpos : (0 : ℝ) < (x : ℝ) := by positivity
  have hlogNonneg : 0 ≤ Real.log (x : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
  simpa [Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hlogNonneg r),
    abs_of_nonneg (Real.rpow_nonneg hxpos.le s)] using hN x hNx

theorem vaughanCubeRoot_sq_eq_rpow_two_thirds
    {x : ℕ} (hx : 1 ≤ x) :
    vaughanCubeRoot x ^ 2 = Real.rpow (x : ℝ) (2 / 3 : ℝ) := by
  have hxpos : (0 : ℝ) < x := by positivity
  norm_num [vaughanCubeRoot, Real.rpow_eq_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul hxpos.le]

theorem sqrt_sqrt_natCast_eq_rpow_one_fourth
    {x : ℕ} (hx : 1 ≤ x) :
    Real.sqrt (Real.sqrt (x : ℝ)) =
      Real.rpow (x : ℝ) (1 / 4 : ℝ) := by
  have hxpos : (0 : ℝ) < x := by positivity
  norm_num [Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]

theorem vaughanCubeRoot_sq_mul_sqrt_le_rpow_eleven_twelfths
    {x Q : ℕ} (hx : 1 ≤ x)
    (hQ : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    vaughanCubeRoot x ^ 2 * Real.sqrt (Q : ℝ) ≤
      Real.rpow (x : ℝ) (11 / 12 : ℝ) := by
  calc
    _ ≤ vaughanCubeRoot x ^ 2 * Real.sqrt (Real.sqrt (x : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQ) (sq_nonneg _)
    _ = Real.rpow (x : ℝ) (11 / 12 : ℝ) := by
      rw [vaughanCubeRoot_sq_eq_rpow_two_thirds hx,
        sqrt_sqrt_natCast_eq_rpow_one_fourth hx]
      norm_num [← Real.rpow_add (show (0 : ℝ) < x by positivity)]

theorem sqrt_mul_vaughanCubeRoot_eq_rpow_five_sixths
    {x : ℕ} (hx : 1 ≤ x) :
    Real.sqrt (x : ℝ) * vaughanCubeRoot x =
      Real.rpow (x : ℝ) (5 / 6 : ℝ) := by
  norm_num [vaughanCubeRoot, Real.sqrt_eq_rpow,
    ← Real.rpow_add (show (0 : ℝ) < x by positivity)]

end

section
open scoped ContDiff

open scoped Interval

noncomputable def vaughanPrimitiveMeanAbelSharpPolynomial
    (x : ℕ) (Q1 Q : ℝ) : ℝ :=
  4 * (x : ℝ) / Q1 +
    4 * Real.sqrt (x : ℝ) * Q -
    2 * Real.sqrt (x : ℝ) * Q1 +
    18 * vaughanCubeRoot x ^ 2 * Real.sqrt Q -
    12 * vaughanCubeRoot x ^ 2 * Real.sqrt Q1 +
    5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) *
      (1 + Real.log (Q / Q1))

noncomputable def vaughanPrimitiveMeanAbelEnvelope
    (x : ℕ) (Q1 Q : ℝ) : ℝ :=
  4 * (x : ℝ) / Q1 +
    4 * Real.sqrt (x : ℝ) * Q +
    18 * vaughanCubeRoot x ^ 2 * Real.sqrt Q +
    5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) *
      Real.log (Real.exp 1 * Q / Q1)

theorem zero_notMem_uIcc {Q1 Q : ℝ}
    (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q) :
    (0 : ℝ) ∉ [[Q1, Q]] := by
  rw [Set.uIcc_of_le hQ]
  intro hzero
  linarith [hzero.1]

theorem vaughanPrimitiveMeanPolynomial_div_sq_eq
    (x : ℕ) {t : ℝ} (ht : 0 < t) :
    vaughanPrimitiveMeanPolynomial x t / t ^ 2 =
      (4 * (x : ℝ)) * t ^ (-2 : ℝ) +
        2 * Real.sqrt (x : ℝ) +
        (6 * vaughanCubeRoot x ^ 2) * t ^ (-(1 / 2) : ℝ) +
        (5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x)) * t⁻¹ := by
  rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg ht.le,
    Real.rpow_two, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  unfold vaughanPrimitiveMeanPolynomial
  have htne : t ≠ 0 := ne_of_gt ht
  have hsqrtne : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.2 ht)
  field_simp
  ring_nf
  rw [Real.sq_sqrt ht.le]
  ring

theorem vaughanPrimitiveMeanPolynomial_div_sq_intervalIntegrable
    (x : ℕ) {Q1 Q : ℝ} (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q) :
    IntervalIntegrable
      (fun t ↦ vaughanPrimitiveMeanPolynomial x t / t ^ 2)
      volume Q1 Q := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div (f := fun t : ℝ => vaughanPrimitiveMeanPolynomial x t) (g := fun t : ℝ => t
    ^ 2)
  · unfold vaughanPrimitiveMeanPolynomial
    fun_prop
  · fun_prop
  · intro t ht
    rw [Set.uIcc_of_le hQ] at ht
    have htpos : 0 < t := zero_lt_one.trans_le (hQ1.trans ht.1)
    exact pow_ne_zero 2 htpos.ne'

theorem integral_vaughanPrimitiveMeanPolynomial_div_sq
    (x : ℕ) {Q1 Q : ℝ} (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q) :
    (∫ t in Set.Ioc Q1 Q,
      vaughanPrimitiveMeanPolynomial x t / t ^ 2) =
      4 * (x : ℝ) * (Q1⁻¹ - Q⁻¹) +
      2 * Real.sqrt (x : ℝ) * (Q - Q1) +
      12 * vaughanCubeRoot x ^ 2 *
        (Real.sqrt Q - Real.sqrt Q1) +
      5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) *
        Real.log (Q / Q1) := by
  have hQ1pos : 0 < Q1 := zero_lt_one.trans_le hQ1
  have hQpos : 0 < Q := hQ1pos.trans_le hQ
  have hzero : (0 : ℝ) ∉ [[Q1, Q]] := zero_notMem_uIcc hQ1 hQ
  have hnegTwo : IntervalIntegrable (fun t : ℝ ↦ t ^ (-2 : ℝ)) volume Q1 Q :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hzero)
  have hnegHalf :
      IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2) : ℝ)) volume Q1 Q :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hinv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume Q1 Q :=
    intervalIntegral.intervalIntegrable_inv
      (fun t ht ↦ ne_of_mem_of_not_mem ht hzero) continuousOn_id
  have hfirst := hnegTwo.const_mul (4 * (x : ℝ))
  have hsecond : IntervalIntegrable
      (fun _ : ℝ ↦ 2 * Real.sqrt (x : ℝ)) volume Q1 Q :=
    intervalIntegrable_const
  have hthird := hnegHalf.const_mul (6 * vaughanCubeRoot x ^ 2)
  have hfourth := hinv.const_mul
    (5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x))
  have hnegTwoIntegral :
      (∫ t : ℝ in Q1..Q, t ^ (-2 : ℝ)) = Q1⁻¹ - Q⁻¹ := by
    rw [integral_rpow (Or.inr ⟨by norm_num, hzero⟩)]
    norm_num [Real.rpow_neg_one]
    ring
  have hnegHalfIntegral :
      (∫ t : ℝ in Q1..Q, t ^ (-(1 / 2) : ℝ)) =
        2 * (Real.sqrt Q - Real.sqrt Q1) := by
    rw [integral_rpow (Or.inl (by norm_num))]
    norm_num
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    ring
  rw [← intervalIntegral.integral_of_le hQ]
  calc
    (∫ t : ℝ in Q1..Q,
        vaughanPrimitiveMeanPolynomial x t / t ^ 2) =
        ∫ t : ℝ in Q1..Q,
          (4 * (x : ℝ)) * t ^ (-2 : ℝ) +
            2 * Real.sqrt (x : ℝ) +
            (6 * vaughanCubeRoot x ^ 2) * t ^ (-(1 / 2) : ℝ) +
            (5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x)) * t⁻¹ := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hQ] at ht
      exact vaughanPrimitiveMeanPolynomial_div_sq_eq x
        (zero_lt_one.trans_le (hQ1.trans ht.1))
    _ = 4 * (x : ℝ) * (Q1⁻¹ - Q⁻¹) +
        2 * Real.sqrt (x : ℝ) * (Q - Q1) +
        12 * vaughanCubeRoot x ^ 2 *
          (Real.sqrt Q - Real.sqrt Q1) +
        5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) *
          Real.log (Q / Q1) := by
      rw [intervalIntegral.integral_add ((hfirst.add hsecond).add hthird) hfourth,
        intervalIntegral.integral_add (hfirst.add hsecond) hthird,
        intervalIntegral.integral_add hfirst hsecond]
      simp only [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, hnegTwoIntegral, hnegHalfIntegral,
        integral_inv_of_pos hQ1pos hQpos, smul_eq_mul]
      ring

theorem inv_mul_polynomial_add_integral_eq_abelSharp
    (x : ℕ) {Q1 Q : ℝ} (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q) :
    Q⁻¹ * vaughanPrimitiveMeanPolynomial x Q +
        ∫ t in Set.Ioc Q1 Q,
          vaughanPrimitiveMeanPolynomial x t / t ^ 2 =
      vaughanPrimitiveMeanAbelSharpPolynomial x Q1 Q := by
  have hQ1pos : 0 < Q1 := zero_lt_one.trans_le hQ1
  have hQpos : 0 < Q := hQ1pos.trans_le hQ
  rw [integral_vaughanPrimitiveMeanPolynomial_div_sq x hQ1 hQ]
  unfold vaughanPrimitiveMeanPolynomial
    vaughanPrimitiveMeanAbelSharpPolynomial
  field_simp [hQ1pos.ne', hQpos.ne']
  ring

theorem abelEnvelope_log_eq
    {Q1 Q : ℝ} (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q) :
    Real.log (Real.exp 1 * Q / Q1) = 1 + Real.log (Q / Q1) := by
  have hQ1pos : 0 < Q1 := zero_lt_one.trans_le hQ1
  have hQpos : 0 < Q := hQ1pos.trans_le hQ
  rw [Real.log_div (mul_ne_zero (Real.exp_ne_zero 1) hQpos.ne') hQ1pos.ne',
    Real.log_mul (Real.exp_ne_zero 1) hQpos.ne', Real.log_exp,
    Real.log_div hQpos.ne' hQ1pos.ne']
  ring

theorem vaughanPrimitiveMeanAbelSharpPolynomial_le_envelope
    (x : ℕ) {Q1 Q : ℝ} (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q) :
    vaughanPrimitiveMeanAbelSharpPolynomial x Q1 Q ≤
      vaughanPrimitiveMeanAbelEnvelope x Q1 Q := by
  have hQ10 : 0 ≤ Q1 := zero_le_one.trans hQ1
  have hlowerSqrt :
      0 ≤ 2 * Real.sqrt (x : ℝ) * Q1 := by positivity
  have hlowerCube :
      0 ≤ 12 * vaughanCubeRoot x ^ 2 * Real.sqrt Q1 := by positivity
  unfold vaughanPrimitiveMeanAbelSharpPolynomial
    vaughanPrimitiveMeanAbelEnvelope
  rw [abelEnvelope_log_eq hQ1 hQ]
  linarith

end

section
open scoped ContDiff

theorem log_exp_mul_sqrt_lt_five_fourths_mul_log
    {x : ℝ} (hx : 4 ≤ x) :
    Real.log (Real.exp 1 * Real.sqrt x) <
      (5 / 4 : ℝ) * Real.log x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hlogFourLe : Real.log (4 : ℝ) ≤ Real.log x :=
    Real.log_le_log (by norm_num) hx
  have hlogTwo : (2 / 3 : ℝ) < Real.log 2 := by
    convert Real.lt_log_one_add_of_pos (x := (1 : ℝ)) (by norm_num) using 1 <;>
      norm_num
  have hlogFour : (4 / 3 : ℝ) < Real.log 4 := by
    calc
      (4 / 3 : ℝ) = 2 * (2 / 3) := by ring
      _ < 2 * Real.log 2 := by nlinarith
      _ = Real.log 4 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num,
          Real.log_mul (by norm_num) (by norm_num)]
        ring
  have hfour : (4 : ℝ) < 3 * Real.log x := by
    nlinarith
  rw [Real.log_mul (Real.exp_ne_zero 1) (Real.sqrt_pos.2 hx0).ne',
    Real.log_exp, Real.log_sqrt hx0.le]
  nlinarith

theorem four_mul_one_add_log_lt_five_mul_log_of_le_sqrt
    {x K : ℕ} (hx : 4 ≤ x) (hK : 0 < K)
    (hKsqrt : (K : ℝ) ≤ Real.sqrt (x : ℝ)) :
    4 * (1 + Real.log (K : ℝ)) <
      5 * Real.log (x : ℝ) := by
  have hx0 : (0 : ℝ) < x := by
    exact_mod_cast (show 0 < x by omega)
  have hsource := log_exp_mul_sqrt_lt_five_fourths_mul_log
    (show (4 : ℝ) ≤ x by exact_mod_cast hx)
  rw [Real.log_mul (Real.exp_ne_zero 1) (Real.sqrt_pos.2 hx0).ne',
    Real.log_exp, Real.log_sqrt hx0.le] at hsource
  have hK0 : (0 : ℝ) < K := by
    exact_mod_cast hK
  have hlogK : Real.log (K : ℝ) ≤ Real.log (Real.sqrt (x : ℝ)) :=
    Real.log_le_log hK0 hKsqrt
  rw [Real.log_sqrt hx0.le] at hlogK
  nlinarith

theorem four_mul_one_add_log_natDiv_lt_five_mul_log
    {x Q d : ℕ} (hx : 4 ≤ x) (hd : 0 < d) (hdQ : d ≤ Q)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    4 * (1 + Real.log ((Q / d : ℕ) : ℝ)) <
      5 * Real.log (x : ℝ) := by
  apply four_mul_one_add_log_lt_five_mul_log_of_le_sqrt hx
    (Nat.div_pos hdQ hd)
  have hdivQ : ((Q / d : ℕ) : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast Nat.div_le_self Q d
  exact hdivQ.trans hQsqrt

end

section
open scoped ContDiff

noncomputable local instance (Q₁ : ℝ) : DecidablePred (fun q : ℕ => Q₁ < (q : ℝ)) :=
  PrimeGap186.realCutoffDecidableForMeanNormalization Q₁

noncomputable def primitiveRawMeanValueWeight (x q : ℕ) : ℝ :=
  ((q : ℝ) / (q.totient : ℝ)) *
    ∑ ψ : primitiveCharacters q,
      primitiveRawEndpointMaximum x q ψ

theorem primitiveRawMeanValueWeight_zero (x : ℕ) :
    primitiveRawMeanValueWeight x 0 = 0 := by
  simp [primitiveRawMeanValueWeight]

theorem primitiveRawMeanValueWeight_nonneg (x q : ℕ) :
    0 ≤ primitiveRawMeanValueWeight x q := by
  unfold primitiveRawMeanValueWeight
  apply mul_nonneg
  · positivity
  · exact sum_primitiveRawEndpointMaximum_nonneg x q

theorem inv_totient_mul_sum_primitiveRawEndpointMaximum_eq_meanValueWeight_div
    {x q : ℕ} (hq : 0 < q) :
    (q.totient : ℝ)⁻¹ *
        (∑ ψ : primitiveCharacters q,
          primitiveRawEndpointMaximum x q ψ) =
      primitiveRawMeanValueWeight x q / (q : ℝ) := by
  have hq0 : (q : ℝ) ≠ 0 := by
    exact_mod_cast hq.ne'
  have hphi0 : (q.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  unfold primitiveRawMeanValueWeight
  field_simp

theorem sum_interval_invTotient_primitiveRaw_eq_meanValueWeight_div
    (x Q : ℕ) (Q1 : ℝ) :
    (∑ q ∈ Finset.Ioc ⌊Q1⌋₊ Q,
      (q.totient : ℝ)⁻¹ *
        ∑ ψ : primitiveCharacters q,
          primitiveRawEndpointMaximum x q ψ) =
      ∑ q ∈ Finset.Ioc ⌊Q1⌋₊ Q,
        primitiveRawMeanValueWeight x q / (q : ℝ) := by
  apply Finset.sum_congr rfl
  intro q hqmem
  have hqpos : 0 < q :=
    (Nat.zero_le ⌊Q1⌋₊).trans_lt (Finset.mem_Ioc.mp hqmem).1
  exact inv_totient_mul_sum_primitiveRawEndpointMaximum_eq_meanValueWeight_div
    hqpos

end

section
open scoped ContDiff

noncomputable def primitiveRawMeanValueCumulative (x : ℕ) (t : ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 0 ⌊t⌋₊, primitiveRawMeanValueWeight x q

theorem primitiveRawMeanValueCumulative_nonneg (x : ℕ) (t : ℝ) :
    0 ≤ primitiveRawMeanValueCumulative x t := by
  unfold primitiveRawMeanValueCumulative
  exact Finset.sum_nonneg fun q _ ↦ primitiveRawMeanValueWeight_nonneg x q

theorem primitiveRawMeanValueCumulative_nat (x Q : ℕ) :
    primitiveRawMeanValueCumulative x (Q : ℝ) =
      ∑ q ∈ Finset.Icc 0 Q, primitiveRawMeanValueWeight x q := by
  simp [primitiveRawMeanValueCumulative]

theorem sum_meanValueWeight_div_eq_rawPrimitiveAbel
    (x : ℕ) (Q1 Q : ℝ) (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q) :
    (∑ q ∈ Finset.Ioc ⌊Q1⌋₊ ⌊Q⌋₊,
      primitiveRawMeanValueWeight x q / (q : ℝ)) =
      Q⁻¹ * primitiveRawMeanValueCumulative x Q -
        Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 +
          ∫ t in Set.Ioc Q1 Q,
            primitiveRawMeanValueCumulative x t / t ^ 2 := by
  have hQ1pos : 0 < Q1 := zero_lt_one.trans_le hQ1
  have habel := sum_mul_eq_sub_sub_integral_mul
    (f := fun t : ℝ ↦ t⁻¹)
    (fun q ↦ primitiveRawMeanValueWeight x q)
    hQ1pos.le hQ
    (fun t ht ↦ differentiableAt_inv (ne_of_gt (hQ1pos.trans_le ht.1)))
    (by
      rw [show deriv (fun t : ℝ ↦ t⁻¹) = fun t ↦ -(t ^ 2)⁻¹ by
        funext t
        exact deriv_inv]
      exact (((continuousOn_id.pow 2).inv₀ (fun t ht ↦ by
        have htpos : 0 < t := hQ1pos.trans_le ht.1
        exact pow_ne_zero 2 htpos.ne')).neg).integrableOn_Icc)
  have habel' :
      (∑ q ∈ Finset.Ioc ⌊Q1⌋₊ ⌊Q⌋₊,
          (q : ℝ)⁻¹ * primitiveRawMeanValueWeight x q) =
        Q⁻¹ * primitiveRawMeanValueCumulative x Q -
          Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 -
            ∫ t in Set.Ioc Q1 Q,
              deriv (fun y : ℝ ↦ y⁻¹) t *
                primitiveRawMeanValueCumulative x t := by
    simpa [primitiveRawMeanValueCumulative] using habel
  have hleft :
      (∑ q ∈ Finset.Ioc ⌊Q1⌋₊ ⌊Q⌋₊,
          primitiveRawMeanValueWeight x q / (q : ℝ)) =
        ∑ q ∈ Finset.Ioc ⌊Q1⌋₊ ⌊Q⌋₊,
          (q : ℝ)⁻¹ * primitiveRawMeanValueWeight x q := by
    apply Finset.sum_congr rfl
    intro q _
    rw [div_eq_mul_inv, mul_comm]
  have hintegrand :
      (fun t : ℝ ↦
          deriv (fun y : ℝ ↦ y⁻¹) t *
            primitiveRawMeanValueCumulative x t) =
        fun t ↦ -(primitiveRawMeanValueCumulative x t / t ^ 2) := by
    funext t
    rw [deriv_inv]
    ring
  rw [hleft, habel', hintegrand, MeasureTheory.integral_neg]
  ring

theorem sum_meanValueWeight_div_eq_rawPrimitiveAbel_natUpper
    (x Q : ℕ) (Q1 : ℝ) (hQ1 : 1 ≤ Q1)
    (hQ : Q1 ≤ (Q : ℝ)) :
    (∑ q ∈ Finset.Ioc ⌊Q1⌋₊ Q,
      primitiveRawMeanValueWeight x q / (q : ℝ)) =
      (Q : ℝ)⁻¹ * primitiveRawMeanValueCumulative x Q -
        Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 +
          ∫ t in Set.Ioc Q1 (Q : ℝ),
            primitiveRawMeanValueCumulative x t / t ^ 2 := by
  simpa only [Nat.floor_natCast] using
    sum_meanValueWeight_div_eq_rawPrimitiveAbel
      x Q1 (Q : ℝ) hQ1 hQ

noncomputable def vaughanProgressionMeanLogPower
    (x : ℕ) : ℝ :=
  Real.log (x : ℝ) ^ 4 * Real.sqrt (Real.log (x : ℝ))

theorem vaughanProgressionMeanLogPower_nonneg (x : ℕ) :
    0 ≤ vaughanProgressionMeanLogPower x := by
  unfold vaughanProgressionMeanLogPower
  positivity

theorem five_log_mul_vaughanPrimitiveMeanLogPower (x : ℕ) :
    (5 * Real.log (x : ℝ)) *
        vaughanPrimitiveMeanLogPower x =
      5 * vaughanProgressionMeanLogPower x := by
  unfold vaughanPrimitiveMeanLogPower
    vaughanProgressionMeanLogPower
  ring

theorem largeConductorCenteredMass_eq_sum_multipliers
    (x Q R : ℕ) (hR : 1 ≤ R) :
    largeConductorCenteredMass x Q R =
      ∑ d ∈ Finset.Ioc R Q,
        (∑ ψ : primitiveCharacters d,
          primitiveCenteredEndpointMaximum x d ψ) *
          ∑ k ∈ Finset.Ioc 0 (Q / d),
            ((d * k).totient : ℝ)⁻¹ := by
  classical
  unfold largeConductorCenteredMass
  let S : Finset (ℕ × ℕ) :=
    (positiveFactorPairs Q).filter (fun p ↦ p.1 ≠ 1 ∧ R < p.1)
  let T : Finset ((d : ℕ) × ℕ) :=
    Finset.sigma (Finset.Ioc R Q) (fun d ↦ Finset.Ioc 0 (Q / d))
  let F : ℕ × ℕ → ℝ := fun p ↦
    ((p.1 * p.2).totient : ℝ)⁻¹ *
      ∑ ψ : primitiveCharacters p.1,
        primitiveCenteredEndpointMaximum x p.1 ψ
  have hbij : (∑ p ∈ S, F p) = ∑ z ∈ T, F (z.1, z.2) := by
    apply Finset.sum_bij (fun p _hp ↦ ⟨p.1, p.2⟩)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpairs, _hdne, hRd⟩
      rcases Finset.mem_filter.mp hpairs with ⟨hprodmem, hprod⟩
      rcases Finset.mem_product.mp hprodmem with ⟨hdmem, hkmem⟩
      have hdpos : 0 < p.1 := (Finset.mem_Ioc.mp hdmem).1
      have hkdiv : p.2 ≤ Q / p.1 := by
        apply (Nat.le_div_iff_mul_le hdpos).2
        simpa [Nat.mul_comm] using hprod
      exact Finset.mem_sigma.mpr ⟨
        Finset.mem_Ioc.mpr ⟨hRd, (Finset.mem_Ioc.mp hdmem).2⟩,
        Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hkmem).1, hkdiv⟩⟩
    · intro p _hp p' _hp' heq
      apply Prod.ext
      · exact congrArg Sigma.fst heq
      · exact congrArg Sigma.snd heq
    · intro z hz
      rcases z with ⟨d, k⟩
      rcases Finset.mem_sigma.mp hz with ⟨hdmem, hkmem⟩
      have hdBounds := Finset.mem_Ioc.mp hdmem
      have hdpos : 0 < d := (Nat.zero_lt_one.trans_le hR).trans hdBounds.1
      have hkBounds := Finset.mem_Ioc.mp hkmem
      have hprod : d * k ≤ Q := by
        have h := (Nat.le_div_iff_mul_le hdpos).1 hkBounds.2
        simpa [Nat.mul_comm] using h
      have hkQ : k ≤ Q := hkBounds.2.trans (Nat.div_le_self Q d)
      have hpairs : (d, k) ∈ positiveFactorPairs Q := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_product.mpr ⟨
          Finset.mem_Ioc.mpr ⟨hdpos, hdBounds.2⟩,
          Finset.mem_Ioc.mpr ⟨hkBounds.1, hkQ⟩⟩, hprod⟩
      refine ⟨(d, k), Finset.mem_filter.mpr ⟨hpairs, ?_, hdBounds.1⟩, ?_⟩
      · exact (hR.trans_lt hdBounds.1).ne'
      · rfl
    · intro p _hp
      rfl
  have hsum := Finset.sum_sigma' (Finset.Ioc R Q)
    (fun d ↦ Finset.Ioc 0 (Q / d)) (fun d k ↦ F (d, k))
  calc
    (∑ p ∈ S, F p) =
        ∑ d ∈ Finset.Ioc R Q,
          ∑ k ∈ Finset.Ioc 0 (Q / d),
            ((d * k).totient : ℝ)⁻¹ *
              ∑ ψ : primitiveCharacters d,
                primitiveCenteredEndpointMaximum x d ψ := by
      simpa [T, F] using hbij.trans hsum.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _hd
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _hk
      rw [mul_comm]

theorem largeConductorCenteredMass_le_five_log_meanValueInterval
    (x Q R : ℕ) (hx : 4 ≤ x)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) (hR : 1 ≤ R) :
    largeConductorCenteredMass x Q R ≤
      (5 * Real.log (x : ℝ)) *
        ∑ d ∈ Finset.Ioc R Q,
          primitiveRawMeanValueWeight x d / (d : ℝ) := by
  rw [largeConductorCenteredMass_eq_sum_multipliers x Q R hR]
  calc
    (∑ d ∈ Finset.Ioc R Q,
        (∑ ψ : primitiveCharacters d,
          primitiveCenteredEndpointMaximum x d ψ) *
          ∑ k ∈ Finset.Ioc 0 (Q / d),
            ((d * k).totient : ℝ)⁻¹) ≤
        ∑ d ∈ Finset.Ioc R Q,
          (∑ ψ : primitiveCharacters d,
            primitiveCenteredEndpointMaximum x d ψ) *
            ((d.totient : ℝ)⁻¹ *
              ∑ k ∈ Finset.Ioc 0 (Q / d),
                (k.totient : ℝ)⁻¹) := by
      apply Finset.sum_le_sum
      intro d hdmem
      apply mul_le_mul_of_nonneg_left
      · exact sum_inv_totient_mul_le_inv_totient_mul_sum Q d
          ((Nat.zero_lt_one.trans_le hR).trans (Finset.mem_Ioc.mp hdmem).1)
      · exact sum_primitiveCenteredEndpointMaximum_nonneg x d
    _ ≤ ∑ d ∈ Finset.Ioc R Q,
          (∑ ψ : primitiveCharacters d,
            primitiveCenteredEndpointMaximum x d ψ) *
            ((d.totient : ℝ)⁻¹ * (5 * Real.log (x : ℝ))) := by
      apply Finset.sum_le_sum
      intro d hdmem
      have hdBounds := Finset.mem_Ioc.mp hdmem
      have hdpos : 0 < d := (Nat.zero_lt_one.trans_le hR).trans hdBounds.1
      have hK : 0 < Q / d := Nat.div_pos hdBounds.2 hdpos
      have hprefix :
          (∑ k ∈ Finset.Ioc 0 (Q / d), (k.totient : ℝ)⁻¹) ≤
            4 * (1 + Real.log ((Q / d : ℕ) : ℝ)) := by
        simpa [reciprocalTotientPrefix] using
          (reciprocalTotientPrefix_le_four_mul_one_add_log hK)
      have hlog := four_mul_one_add_log_natDiv_lt_five_mul_log
        hx hdpos hdBounds.2 hQsqrt
      apply mul_le_mul_of_nonneg_left
      · apply mul_le_mul_of_nonneg_left (hprefix.trans hlog.le)
        positivity
      · exact sum_primitiveCenteredEndpointMaximum_nonneg x d
    _ = (5 * Real.log (x : ℝ)) *
        ∑ d ∈ Finset.Ioc R Q,
          (d.totient : ℝ)⁻¹ *
            ∑ ψ : primitiveCharacters d,
              primitiveCenteredEndpointMaximum x d ψ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _hd
      ring
    _ = (5 * Real.log (x : ℝ)) *
        ∑ d ∈ Finset.Ioc R Q,
          (d.totient : ℝ)⁻¹ *
            ∑ ψ : primitiveCharacters d,
              primitiveRawEndpointMaximum x d ψ := by
      congr 1
      apply Finset.sum_congr rfl
      intro d hdmem
      rw [sum_primitiveCenteredEndpointMaximum_eq_raw x
        (hR.trans_lt (Finset.mem_Ioc.mp hdmem).1)]
    _ = (5 * Real.log (x : ℝ)) *
        ∑ d ∈ Finset.Ioc R Q,
          primitiveRawMeanValueWeight x d / (d : ℝ) := by
      congr 1
      simpa only [Nat.floor_natCast] using
        (sum_interval_invTotient_primitiveRaw_eq_meanValueWeight_div
          x Q (R : ℝ))

end

section
open scoped ContDiff

open scoped ArithmeticFunction ArithmeticFunction.Moebius
  ArithmeticFunction.zeta BigOperators
theorem arithmeticFunctionLowCutoff_apply_of_lt
    {U : ℝ} {f : ArithmeticFunction ℝ} {n : ℕ}
    (hn : U < (n : ℝ)) :
    arithmeticFunctionLowCutoff U f n = 0 := by
  simp [arithmeticFunctionLowCutoff, not_le_of_gt hn]

theorem arithmeticFunctionHighCutoff_apply_of_lt
    {U : ℝ} {f : ArithmeticFunction ℝ} {n : ℕ}
    (hn : U < (n : ℝ)) :
    arithmeticFunctionHighCutoff U f n = f n := by
  change f n - arithmeticFunctionLowCutoff U f n = f n
  rw [arithmeticFunctionLowCutoff_apply_of_lt hn]
  ring

theorem arithmeticFunctionLowCutoff_mul_zeta_apply
    (V : ℝ) (f : ArithmeticFunction ℝ) (k : ℕ) :
    (arithmeticFunctionLowCutoff V f *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k =
      ∑ d ∈ k.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ V), f d := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  simp only [arithmeticFunctionLowCutoff, ArithmeticFunction.coe_mk,
    Finset.sum_filter]

theorem moebiusLowCutoff_mul_zeta_apply_of_le
    {V : ℝ} {k : ℕ} (hk : (k : ℝ) ≤ V) :
    (arithmeticFunctionLowCutoff V
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k =
      (1 : ArithmeticFunction ℝ) k := by
  by_cases hk0 : k = 0
  · subst k
    simp [arithmeticFunctionLowCutoff]
  calc
    (arithmeticFunctionLowCutoff V
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k =
        ∑ d ∈ k.divisors,
          arithmeticFunctionLowCutoff V
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d :=
      ArithmeticFunction.coe_mul_zeta_apply
    _ = ∑ d ∈ k.divisors,
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d := by
      apply Finset.sum_congr rfl
      intro d hd
      apply arithmeticFunctionLowCutoff_apply_of_le
      exact (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0)
        (Nat.mem_divisors.mp hd).1)).trans hk
    _ = ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k :=
      ArithmeticFunction.coe_mul_zeta_apply.symm
    _ = (1 : ArithmeticFunction ℝ) k := by
      rw [ArithmeticFunction.coe_moebius_mul_coe_zeta]

theorem vaughanConvolutionIdentity (U V : ℝ) :
    arithmeticFunctionLowCutoff U ArithmeticFunction.vonMangoldt +
        arithmeticFunctionLowCutoff V
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
            ArithmeticFunction.log -
        arithmeticFunctionLowCutoff U ArithmeticFunction.vonMangoldt *
          arithmeticFunctionLowCutoff V
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
              (ArithmeticFunction.zeta : ArithmeticFunction ℝ) +
      (arithmeticFunctionHighCutoff U ArithmeticFunction.vonMangoldt -
        arithmeticFunctionHighCutoff U ArithmeticFunction.vonMangoldt *
          arithmeticFunctionLowCutoff V
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
              (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) =
      ArithmeticFunction.vonMangoldt := by
  rw [← ArithmeticFunction.vonMangoldt_mul_zeta]
  unfold arithmeticFunctionHighCutoff
  ring

theorem one_sub_moebiusLowCutoff_mul_zeta_apply
    {V : ℝ} (hV : 1 ≤ V) (k : ℕ) :
    (((1 : ArithmeticFunction ℝ) -
        arithmeticFunctionLowCutoff V
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k =
      if V < (k : ℝ) then
        -∑ d ∈ k.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ V),
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d
      else 0) := by
  change (1 : ArithmeticFunction ℝ) k -
      (arithmeticFunctionLowCutoff V
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k = _
  by_cases hk : (k : ℝ) ≤ V
  · rw [moebiusLowCutoff_mul_zeta_apply_of_le hk]
    simp [not_lt_of_ge hk]
  · have hk' : V < (k : ℝ) := lt_of_not_ge hk
    have hk1 : k ≠ 1 := by
      intro hk1
      subst k
      norm_num at hk'
      exact (not_lt_of_ge hV) hk'
    rw [ArithmeticFunction.one_apply_ne hk1,
      arithmeticFunctionLowCutoff_mul_zeta_apply, zero_sub, ite_eq_left hk']

theorem vaughanLambdaThree_apply
    {U V : ℝ} (_hU : 1 ≤ U) (_hV : 1 ≤ V) (n : ℕ) :
    (-(arithmeticFunctionLowCutoff U ArithmeticFunction.vonMangoldt *
        arithmeticFunctionLowCutoff V
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) n =
      -∑ tr ∈ n.divisorsAntidiagonal,
        ∑ md ∈ tr.1.divisorsAntidiagonal.filter
          (fun md : ℕ × ℕ ↦
            (md.1 : ℝ) ≤ U ∧ (md.2 : ℝ) ≤ V),
          ArithmeticFunction.vonMangoldt md.1 *
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) md.2 := by
  rw [gap186NegApply, ArithmeticFunction.mul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro tr htr
  have hmem := Nat.mem_divisorsAntidiagonal.mp htr
  have htr2 : tr.2 ≠ 0 := by
    apply right_ne_zero_of_mul
    rw [hmem.1]
    exact hmem.2
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
    ite_eq_right htr2, Nat.cast_one, mul_one, ArithmeticFunction.mul_apply]
  simp only [Finset.sum_filter, arithmeticFunctionLowCutoff,
    ArithmeticFunction.coe_mk]
  apply Finset.sum_congr rfl
  intro md _hmd
  by_cases hm : (md.1 : ℝ) ≤ U
  · by_cases hd : (md.2 : ℝ) ≤ V
    · simp [hm, hd]
    · simp [hm, hd]
  · simp [hm]

theorem vaughanLambdaFour_apply
    {U V : ℝ} (_hU : 1 ≤ U) (hV : 1 ≤ V) (n : ℕ) :
    (arithmeticFunctionHighCutoff U ArithmeticFunction.vonMangoldt -
        arithmeticFunctionHighCutoff U ArithmeticFunction.vonMangoldt *
          arithmeticFunctionLowCutoff V
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n =
      -∑ mk ∈ n.divisorsAntidiagonal.filter
        (fun mk : ℕ × ℕ ↦
          U < (mk.1 : ℝ) ∧ V < (mk.2 : ℝ)),
        ArithmeticFunction.vonMangoldt mk.1 *
          ∑ d ∈ mk.2.divisors.filter
            (fun d : ℕ ↦ (d : ℝ) ≤ V),
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d := by
  let H := arithmeticFunctionHighCutoff U ArithmeticFunction.vonMangoldt
  let M := arithmeticFunctionLowCutoff V
    (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  let Z := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  have hrearrange : H - H * M * Z = H * (1 - M * Z) := by ring
  change (H - H * M * Z) n = _
  rw [hrearrange, ArithmeticFunction.mul_apply,
    ← Finset.sum_neg_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro mk _hmk
  change H mk.1 * ((1 : ArithmeticFunction ℝ) - M * Z) mk.2 = _
  rw [show ((1 : ArithmeticFunction ℝ) - M * Z) mk.2 =
      if V < (mk.2 : ℝ) then
        -∑ d ∈ mk.2.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ V),
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d
      else 0 by exact one_sub_moebiusLowCutoff_mul_zeta_apply hV mk.2]
  by_cases hm : U < (mk.1 : ℝ)
  · change arithmeticFunctionHighCutoff U
        ArithmeticFunction.vonMangoldt mk.1 * _ = _
    rw [arithmeticFunctionHighCutoff_apply_of_lt hm]
    by_cases hk : V < (mk.2 : ℝ)
    · simp [hm, hk]
    · simp [hm, hk]
  · have hmle : (mk.1 : ℝ) ≤ U := le_of_not_gt hm
    change arithmeticFunctionHighCutoff U
        ArithmeticFunction.vonMangoldt mk.1 * _ = _
    rw [arithmeticFunctionHighCutoff_apply_of_le hmle]
    simp [hm]

end

section
open scoped ContDiff

open scoped ArithmeticFunction.vonMangoldt

theorem twistedChebyshevSum_eq_vaughanTwistedSums
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    twistedChebyshevSum y q χ =
      vaughanTwistedSumOne U y q χ +
      vaughanTwistedSumTwo V y q χ +
      vaughanTwistedSumThree U V y q χ +
      vaughanTwistedSumFour U V y q χ := by
  unfold twistedChebyshevSum vaughanTwistedSumOne
    vaughanTwistedSumTwo vaughanTwistedSumThree vaughanTwistedSumFour
  rw [Finset.sum_filter]
  simp_rw [← vaughanLambdaTwo_apply,
    ← vaughanLambdaThree_apply hU hV,
    ← vaughanLambdaFour_apply hU hV]
  have hS1 :
      (∑ n ∈ Finset.Icc 1 y,
        if (n : ℝ) ≤ U then
          χ n * (ArithmeticFunction.vonMangoldt n : ℂ)
        else 0) =
      ∑ n ∈ Finset.Icc 1 y,
        χ n *
          (arithmeticFunctionLowCutoff U
            ArithmeticFunction.vonMangoldt n : ℂ) := by
    apply Finset.sum_congr rfl
    intro n _hn
    by_cases hnU : (n : ℝ) ≤ U
    · rw [ite_eq_left hnU, arithmeticFunctionLowCutoff_apply_of_le hnU]
    · rw [ite_eq_right hnU,
        arithmeticFunctionLowCutoff_apply_of_lt (lt_of_not_ge hnU)]
      simp
  rw [hS1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _hn
  rw [← mul_add, ← mul_add, ← mul_add]
  congr 1
  rw [← Complex.ofReal_add, ← Complex.ofReal_add,
    ← Complex.ofReal_add]
  simpa only [sub_eq_add_neg, add_apply,
    gap186NegApply] using
    (congrArg (fun f : ArithmeticFunction ℝ ↦ (f n : ℂ))
      (vaughanConvolutionIdentity U V)).symm

theorem twistedChebyshevSum_eq_vaughanFiveTerms
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (y q : ℕ) (chi : DirichletCharacter ℂ q) :
    twistedChebyshevSum y q chi =
      vaughanTwistedSumOne U y q chi +
      vaughanTwistedSumTwo V y q chi -
      vaughanTwistedSumThreeSmall U V y q chi -
      vaughanTwistedSumThreeLarge U V y q chi +
      vaughanTwistedSumFour U V y q chi := by
  rw [twistedChebyshevSum_eq_vaughanTwistedSums hU hV]
  have hthree :
      vaughanTwistedSumThree U V y q chi =
        -(vaughanTwistedSumThreeSmall U V y q chi +
          vaughanTwistedSumThreeLarge U V y q chi) := by
    rw [← neg_vaughanTwistedSumThree_eq_small_add_large hU hV]
    simp
  rw [hthree]
  ring

end

section
open scoped ContDiff

theorem norm_vaughanTwistedSumTwo_lt_sqrt_mul_cutoff_mul_log_sq
    {Q V : ℝ} {x y q : ℕ}
    (hx : 4 ≤ x) (hV : 1 ≤ V) (hyx : y ≤ x)
    (hq : 1 < q) (hqQ : (q : ℝ) ≤ Q)
    (hQsqrt : Q ≤ Real.sqrt (x : ℝ))
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive) :
    ‖vaughanTwistedSumTwo V y q chi‖ <
      Real.sqrt (q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
  let : NeZero q := ⟨Nat.ne_zero_of_lt hq⟩
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast Nat.zero_lt_of_lt hq
  have hsqrtq : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.2 hqpos
  have hlogq : 0 < Real.log (q : ℝ) :=
    Real.log_pos (by exact_mod_cast hq)
  have hC : 0 ≤ Real.sqrt (q : ℝ) * Real.log (q : ℝ) :=
    (mul_pos hsqrtq hlogq).le
  have hxReal : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hsqrtxlt : Real.sqrt (x : ℝ) < (x : ℝ) :=
    Real.sqrt_lt_self_iff.mpr hxReal
  have hxle : (x : ℝ) ≤ (x : ℝ) * V := by
    nlinarith [show (0 : ℝ) < x by positivity]
  have hq_lt_xV : (q : ℝ) < (x : ℝ) * V :=
    (hqQ.trans hQsqrt).trans_lt (hsqrtxlt.trans_le hxle)
  have hxVpos : 0 < (x : ℝ) * V := by positivity
  have hlogq_lt : Real.log (q : ℝ) < Real.log ((x : ℝ) * V) :=
    Real.strictMonoOn_log hqpos hxVpos hq_lt_xV
  have hlogxVpos : 0 < Real.log ((x : ℝ) * V) :=
    Real.log_pos (hxReal.trans_le hxle)
  by_cases hyzero : y = 0
  · subst y
    rw [vaughanTwistedSumTwo_eq_divisorLogSums]
    simpa [vaughanSecondTermIndices] using
      mul_pos (mul_pos hsqrtq (zero_lt_one.trans_le hV)) (sq_pos_of_pos hlogxVpos)
  have hy : 1 ≤ y := Nat.one_le_iff_ne_zero.mpr hyzero
  have hbase := norm_vaughanTwistedSumTwo_le_cutoff_mul_of_intervalBound
    hV hy hC chi (fun _d _hd a _ha ↦
      (norm_dirichletCharacterIntervalSum_lt_sqrt_mul_log
        hq chi hchi a (y / _d)).le)
  have hy_le_xV : (y : ℝ) ≤ (x : ℝ) * V := by
    exact (by exact_mod_cast hyx : (y : ℝ) ≤ x) |>.trans hxle
  have hlogy_le : Real.log (y : ℝ) ≤ Real.log ((x : ℝ) * V) :=
    Real.log_le_log (by exact_mod_cast (show 0 < y by omega)) hy_le_xV
  have hlogs :
      Real.log (y : ℝ) * Real.log (q : ℝ) <
        (Real.log ((x : ℝ) * V)) ^ 2 := by
    calc
      Real.log (y : ℝ) * Real.log (q : ℝ) ≤
          Real.log ((x : ℝ) * V) * Real.log (q : ℝ) :=
        mul_le_mul_of_nonneg_right hlogy_le hlogq.le
      _ < Real.log ((x : ℝ) * V) * Real.log ((x : ℝ) * V) :=
        mul_lt_mul_of_pos_left hlogq_lt hlogxVpos
      _ = (Real.log ((x : ℝ) * V)) ^ 2 := by ring
  calc
    ‖vaughanTwistedSumTwo V y q chi‖ ≤
        V * Real.log (y : ℝ) *
          (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) := hbase
    _ = Real.sqrt (q : ℝ) * V *
        (Real.log (y : ℝ) * Real.log (q : ℝ)) := by ring
    _ < Real.sqrt (q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
      gcongr

end

section
open scoped ContDiff

noncomputable local instance : Unique (primitiveCharacters 1) :=
  PrimeGap186.primitiveCharactersOneUnique

noncomputable def vaughanTwistedSumTwoEndpointMaximum
    (V : ℝ) (x q : ℕ) (chi : DirichletCharacter ℂ q) : ℝ :=
  if hx : 1 ≤ x then
    (Finset.Icc 1 x).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
      (fun y ↦ ‖vaughanTwistedSumTwo V y q chi‖)
  else 0

theorem vaughanTwistedSumTwoEndpointMaximum_level_one_lt_endpoint_mul_log_sq
    {V : ℝ} {x : ℕ} (hx : 4 ≤ x) (hV : 1 ≤ V)
    (chi : DirichletCharacter ℂ 1) :
    vaughanTwistedSumTwoEndpointMaximum V x 1 chi <
      (x : ℝ) * (Real.log ((x : ℝ) * V)) ^ 2 := by
  unfold vaughanTwistedSumTwoEndpointMaximum
  rw [dite_eq_left (by omega)]
  apply (Finset.sup'_lt_iff _).mpr
  intro y hy
  exact norm_vaughanTwistedSumTwo_level_one_lt_endpoint_mul_log_sq
    hx hV (Finset.mem_Icc.mp hy).2 chi

theorem vaughanTwistedSumTwoEndpointMaximum_lt_sqrt_mul_cutoff_mul_log_sq
    {Q V : ℝ} {x q : ℕ}
    (hx : 4 ≤ x) (hV : 1 ≤ V)
    (hq : 1 < q) (hqQ : (q : ℝ) ≤ Q)
    (hQsqrt : Q ≤ Real.sqrt (x : ℝ))
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive) :
    vaughanTwistedSumTwoEndpointMaximum V x q chi <
      Real.sqrt (q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
  unfold vaughanTwistedSumTwoEndpointMaximum
  rw [dite_eq_left (by omega)]
  apply (Finset.sup'_lt_iff _).mpr
  intro y hy
  exact norm_vaughanTwistedSumTwo_lt_sqrt_mul_cutoff_mul_log_sq
    hx hV (Finset.mem_Icc.mp hy).2 hq hqQ hQsqrt chi hchi

theorem weightedPrimitiveVaughanTwistedSumTwoEndpointMaximum_le
    {V : ℝ} {x Q q : ℕ}
    (hx : 4 ≤ x) (hV : 1 ≤ V)
    (hq : 1 < q) (hqQ : q ≤ Q)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : primitiveCharacters q,
          vaughanTwistedSumTwoEndpointMaximum V x q chi.1 ≤
      (q : ℝ) * Real.sqrt (q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
  have hqpos : 0 < q := Nat.zero_lt_of_lt hq
  have hphi : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hqpos
  have hboundNonneg :
      0 ≤ Real.sqrt (q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
    positivity
  have hmass :
      (∑ chi : primitiveCharacters q,
          vaughanTwistedSumTwoEndpointMaximum V x q chi.1) ≤
        (q.totient : ℝ) *
          (Real.sqrt (q : ℝ) * V *
            (Real.log ((x : ℝ) * V)) ^ 2) := by
    calc
      (∑ chi : primitiveCharacters q,
          vaughanTwistedSumTwoEndpointMaximum V x q chi.1) ≤
          ∑ _chi : primitiveCharacters q,
            Real.sqrt (q : ℝ) * V *
              (Real.log ((x : ℝ) * V)) ^ 2 := by
        apply Finset.sum_le_sum
        intro chi _hchi
        exact (vaughanTwistedSumTwoEndpointMaximum_lt_sqrt_mul_cutoff_mul_log_sq
          hx hV hq (by exact_mod_cast hqQ) hQsqrt chi.1 chi.2).le
      _ = (Fintype.card (primitiveCharacters q) : ℝ) *
          (Real.sqrt (q : ℝ) * V *
            (Real.log ((x : ℝ) * V)) ^ 2) := by
        simp
      _ ≤ (q.totient : ℝ) *
          (Real.sqrt (q : ℝ) * V *
            (Real.log ((x : ℝ) * V)) ^ 2) := by
        gcongr
        exact_mod_cast card_primitiveCharacters_le_totient hqpos
  calc
    (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : primitiveCharacters q,
          vaughanTwistedSumTwoEndpointMaximum V x q chi.1 ≤
      (q : ℝ) / (q.totient : ℝ) *
        ((q.totient : ℝ) *
          (Real.sqrt (q : ℝ) * V *
            (Real.log ((x : ℝ) * V)) ^ 2)) := by
      gcongr
    _ = (q : ℝ) * Real.sqrt (q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
      field_simp

theorem sum_weightedPrimitiveVaughanTwistedSumTwoEndpointMaximum_rest_le
    {V : ℝ} {x Q : ℕ}
    (hx : 4 ≤ x) (hV : 1 ≤ V)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (∑ q ∈ Finset.Ioc 1 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : primitiveCharacters q,
          vaughanTwistedSumTwoEndpointMaximum V x q chi.1) ≤
      (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
  have hVsqrtNonneg :
      0 ≤ Real.sqrt (Q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
    positivity
  calc
    (∑ q ∈ Finset.Ioc 1 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanTwistedSumTwoEndpointMaximum V x q chi.1) ≤
        ∑ q ∈ Finset.Ioc 1 Q,
          (q : ℝ) * Real.sqrt (q : ℝ) * V *
            (Real.log ((x : ℝ) * V)) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      exact weightedPrimitiveVaughanTwistedSumTwoEndpointMaximum_le
        hx hV (Finset.mem_Ioc.mp hq).1 (Finset.mem_Ioc.mp hq).2 hQsqrt
    _ ≤ ∑ _q ∈ Finset.Ioc 1 Q,
        (Q : ℝ) * Real.sqrt (Q : ℝ) * V *
          (Real.log ((x : ℝ) * V)) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      have hqQ : (q : ℝ) ≤ Q := by
        exact_mod_cast (Finset.mem_Ioc.mp hq).2
      have hsqrt : Real.sqrt (q : ℝ) ≤ Real.sqrt (Q : ℝ) :=
        Real.sqrt_le_sqrt hqQ
      gcongr
    _ ≤ (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        (Finset.Ioc 1 Q).card *
            ((Q : ℝ) * Real.sqrt (Q : ℝ) * V *
              (Real.log ((x : ℝ) * V)) ^ 2) ≤
            (Q : ℝ) *
              ((Q : ℝ) * Real.sqrt (Q : ℝ) * V *
                (Real.log ((x : ℝ) * V)) ^ 2) := by
          gcongr
          exact_mod_cast (show (Finset.Ioc 1 Q).card ≤ Q by
            simp [Nat.card_Ioc])
        _ = (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * V *
            (Real.log ((x : ℝ) * V)) ^ 2 := by ring

theorem sum_weightedPrimitiveVaughanTwistedSumTwoEndpointMaximum_lt
    {V : ℝ} {x Q : ℕ}
    (hx : 4 ≤ x) (hV : 1 ≤ V) (hQ : 2 ≤ Q)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : primitiveCharacters q,
          vaughanTwistedSumTwoEndpointMaximum V x q chi.1) <
      ((x : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * V) *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
  have hone : 1 ∈ Finset.Ioc 0 Q := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have honeValue :
      (1 : ℝ) / ((1 : ℕ).totient : ℝ) *
          ∑ chi : primitiveCharacters 1,
            vaughanTwistedSumTwoEndpointMaximum V x 1 chi.1 <
        (x : ℝ) * (Real.log ((x : ℝ) * V)) ^ 2 := by
    simp only [Nat.totient_one, Nat.cast_one, div_one, one_mul]
    rw [Fintype.sum_unique]
    exact vaughanTwistedSumTwoEndpointMaximum_level_one_lt_endpoint_mul_log_sq
      hx hV primitiveCharacterOne.1
  have hsplit : Finset.Ioc 0 Q \ {1} = Finset.Ioc 1 Q := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_singleton]
    omega
  calc
    (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanTwistedSumTwoEndpointMaximum V x q chi.1) =
        (1 : ℝ) / ((1 : ℕ).totient : ℝ) *
            ∑ chi : primitiveCharacters 1,
              vaughanTwistedSumTwoEndpointMaximum V x 1 chi.1 +
          ∑ q ∈ Finset.Ioc 1 Q,
            (q : ℝ) / (q.totient : ℝ) *
              ∑ chi : primitiveCharacters q,
                vaughanTwistedSumTwoEndpointMaximum V x q chi.1 := by
      rw [← hsplit, Finset.sdiff_singleton_eq_erase]
      simpa only [Nat.cast_one] using
        (Finset.add_sum_erase (M := ℝ) (Finset.Ioc 0 Q)
        (fun q : ℕ ↦
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : primitiveCharacters q,
              vaughanTwistedSumTwoEndpointMaximum V x q chi.1) hone).symm
    _ < (x : ℝ) * (Real.log ((x : ℝ) * V)) ^ 2 +
        (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * V *
          (Real.log ((x : ℝ) * V)) ^ 2 :=
      (add_lt_add_of_lt_of_le) honeValue
        (sum_weightedPrimitiveVaughanTwistedSumTwoEndpointMaximum_rest_le
          hx hV hQsqrt)
    _ = ((x : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * V) *
        (Real.log ((x : ℝ) * V)) ^ 2 := by ring

end

section
open scoped ContDiff

noncomputable local instance : Unique (primitiveCharacters 1) :=
  PrimeGap186.primitiveCharactersOneUnique

noncomputable def vaughanTwistedSumThreeSmallEndpointMaximum
    (U V : ℝ) (x q : ℕ) (χ : DirichletCharacter ℂ q) : ℝ :=
  if hx : 1 ≤ x then
    (Finset.Icc 1 x).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
      (fun y ↦ ‖vaughanTwistedSumThreeSmall U V y q χ‖)
  else 0

theorem vaughanTwistedSumThreeSmallEndpointMaximum_level_one_lt_endpoint_mul_log_sq
    {U V : ℝ} {x : ℕ} (hx : 4 ≤ x) (hU : 1 ≤ U)
    (χ : DirichletCharacter ℂ 1) :
    vaughanTwistedSumThreeSmallEndpointMaximum U V x 1 χ <
      (x : ℝ) * (Real.log ((x : ℝ) * U)) ^ 2 := by
  unfold vaughanTwistedSumThreeSmallEndpointMaximum
  rw [dite_eq_left (by omega)]
  apply (Finset.sup'_lt_iff _).mpr
  intro y hy
  exact norm_vaughanTwistedSumThreeSmall_level_one_lt_endpoint_mul_log_sq
    hx hU (Finset.mem_Icc.mp hy).2 χ

theorem vaughanTwistedSumThreeSmallEndpointMaximum_lt_sqrt_mul_cutoff_mul_log_sq
    {Q U V : ℝ} {x q : ℕ}
    (hx : 4 ≤ x) (hU : 1 ≤ U)
    (hq : 1 < q) (hqQ : (q : ℝ) ≤ Q)
    (hQsqrt : Q ≤ Real.sqrt (x : ℝ))
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ <
      Real.sqrt (q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
  unfold vaughanTwistedSumThreeSmallEndpointMaximum
  rw [dite_eq_left (by omega)]
  apply (Finset.sup'_lt_iff _).mpr
  intro y _hy
  exact norm_vaughanTwistedSumThreeSmall_lt_sqrt_mul_cutoff_mul_log_sq
    hx hU hq hqQ hQsqrt χ hχ

theorem weightedPrimitiveVaughanTwistedSumThreeSmallEndpointMaximum_le
    {U V : ℝ} {x Q q : ℕ}
    (hx : 4 ≤ x) (hU : 1 ≤ U)
    (hq : 1 < q) (hqQ : q ≤ Q)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (q : ℝ) / (q.totient : ℝ) *
        ∑ χ : primitiveCharacters q,
          vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1 ≤
      (q : ℝ) * Real.sqrt (q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
  have hqpos : 0 < q := Nat.zero_lt_of_lt hq
  have hphi : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hqpos
  have hboundNonneg :
      0 ≤ Real.sqrt (q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
    positivity
  have hmass :
      (∑ χ : primitiveCharacters q,
          vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1) ≤
        (q.totient : ℝ) *
          (Real.sqrt (q : ℝ) * U *
            (Real.log ((x : ℝ) * U)) ^ 2) := by
    calc
      (∑ χ : primitiveCharacters q,
          vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1) ≤
          ∑ _χ : primitiveCharacters q,
            Real.sqrt (q : ℝ) * U *
              (Real.log ((x : ℝ) * U)) ^ 2 := by
        apply Finset.sum_le_sum
        intro χ _hχ
        exact
          (vaughanTwistedSumThreeSmallEndpointMaximum_lt_sqrt_mul_cutoff_mul_log_sq
            hx hU hq (by exact_mod_cast hqQ) hQsqrt χ.1 χ.2).le
      _ = (Fintype.card (primitiveCharacters q) : ℝ) *
          (Real.sqrt (q : ℝ) * U *
            (Real.log ((x : ℝ) * U)) ^ 2) := by
        simp
      _ ≤ (q.totient : ℝ) *
          (Real.sqrt (q : ℝ) * U *
            (Real.log ((x : ℝ) * U)) ^ 2) := by
        gcongr
        exact_mod_cast card_primitiveCharacters_le_totient hqpos
  calc
    (q : ℝ) / (q.totient : ℝ) *
        ∑ χ : primitiveCharacters q,
          vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1 ≤
      (q : ℝ) / (q.totient : ℝ) *
        ((q.totient : ℝ) *
          (Real.sqrt (q : ℝ) * U *
            (Real.log ((x : ℝ) * U)) ^ 2)) := by
      gcongr
    _ = (q : ℝ) * Real.sqrt (q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
      field_simp

theorem sum_weightedPrimitiveVaughanTwistedSumThreeSmallEndpointMaximum_rest_le
    {U V : ℝ} {x Q : ℕ}
    (hx : 4 ≤ x) (hU : 1 ≤ U)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (∑ q ∈ Finset.Ioc 1 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ χ : primitiveCharacters q,
          vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1) ≤
      (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
  have hUsqrtNonneg :
      0 ≤ Real.sqrt (Q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
    positivity
  calc
    (∑ q ∈ Finset.Ioc 1 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ χ : primitiveCharacters q,
            vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1) ≤
        ∑ q ∈ Finset.Ioc 1 Q,
          (q : ℝ) * Real.sqrt (q : ℝ) * U *
            (Real.log ((x : ℝ) * U)) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      exact weightedPrimitiveVaughanTwistedSumThreeSmallEndpointMaximum_le
        hx hU (Finset.mem_Ioc.mp hq).1 (Finset.mem_Ioc.mp hq).2 hQsqrt
    _ ≤ ∑ _q ∈ Finset.Ioc 1 Q,
        (Q : ℝ) * Real.sqrt (Q : ℝ) * U *
          (Real.log ((x : ℝ) * U)) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      have hqQ : (q : ℝ) ≤ Q := by
        exact_mod_cast (Finset.mem_Ioc.mp hq).2
      have hsqrt : Real.sqrt (q : ℝ) ≤ Real.sqrt (Q : ℝ) :=
        Real.sqrt_le_sqrt hqQ
      gcongr
    _ ≤ (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        (Finset.Ioc 1 Q).card *
            ((Q : ℝ) * Real.sqrt (Q : ℝ) * U *
              (Real.log ((x : ℝ) * U)) ^ 2) ≤
            (Q : ℝ) *
              ((Q : ℝ) * Real.sqrt (Q : ℝ) * U *
                (Real.log ((x : ℝ) * U)) ^ 2) := by
          gcongr
          exact_mod_cast (show (Finset.Ioc 1 Q).card ≤ Q by
            simp [Nat.card_Ioc])
        _ = (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * U *
            (Real.log ((x : ℝ) * U)) ^ 2 := by ring

theorem sum_weightedPrimitiveVaughanTwistedSumThreeSmallEndpointMaximum_lt
    {U V : ℝ} {x Q : ℕ}
    (hx : 4 ≤ x) (hU : 1 ≤ U) (hQ : 2 ≤ Q)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ χ : primitiveCharacters q,
          vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1) <
      ((x : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * U) *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
  have hone : 1 ∈ Finset.Ioc 0 Q :=
    Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have honeValue :
      (1 : ℝ) / ((1 : ℕ).totient : ℝ) *
          ∑ χ : primitiveCharacters 1,
            vaughanTwistedSumThreeSmallEndpointMaximum U V x 1 χ.1 <
        (x : ℝ) * (Real.log ((x : ℝ) * U)) ^ 2 := by
    simp only [Nat.totient_one, Nat.cast_one, div_one, one_mul]
    rw [Fintype.sum_unique]
    exact
      vaughanTwistedSumThreeSmallEndpointMaximum_level_one_lt_endpoint_mul_log_sq
        hx hU primitiveCharacterOne.1
  have hsplit : Finset.Ioc 0 Q \ {1} = Finset.Ioc 1 Q := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_singleton]
    omega
  calc
    (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ χ : primitiveCharacters q,
            vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1) =
        (1 : ℝ) / ((1 : ℕ).totient : ℝ) *
            ∑ χ : primitiveCharacters 1,
              vaughanTwistedSumThreeSmallEndpointMaximum U V x 1 χ.1 +
          ∑ q ∈ Finset.Ioc 1 Q,
            (q : ℝ) / (q.totient : ℝ) *
              ∑ χ : primitiveCharacters q,
                vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1 := by
      rw [← hsplit, Finset.sdiff_singleton_eq_erase]
      simpa only [Nat.cast_one] using
        (Finset.add_sum_erase (M := ℝ) (Finset.Ioc 0 Q)
        (fun q : ℕ ↦
          (q : ℝ) / (q.totient : ℝ) *
            ∑ χ : primitiveCharacters q,
              vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1) hone).symm
    _ < (x : ℝ) * (Real.log ((x : ℝ) * U)) ^ 2 +
        (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * U *
          (Real.log ((x : ℝ) * U)) ^ 2 :=
      (add_lt_add_of_lt_of_le) honeValue
        (sum_weightedPrimitiveVaughanTwistedSumThreeSmallEndpointMaximum_rest_le
          hx hU hQsqrt)
    _ = ((x : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * U) *
        (Real.log ((x : ℝ) * U)) ^ 2 := by ring

end

section
open scoped ContDiff

open Set
open scoped Interval

theorem abs_integral_mul_sinc_sub_sign_pi_div_two_le_inv
    {T Y : ℝ} (hT : 0 < T) (hY : Y ≠ 0) :
    |(∫ t in (0 : ℝ)..T, Y * Real.sinc (Y * t)) -
      Real.sign Y * (Real.pi / 2)| ≤ (T * |Y|) ^ (-1 : ℤ) := by
  have hTY : T * Y ≠ 0 := mul_ne_zero hT.ne' hY
  have h := abs_integral_sinc_sub_sign_pi_div_two_le_inv_abs hTY
  have hsign : Real.sign (T * Y) = Real.sign Y := by
    rcases lt_or_gt_of_ne hY with hYneg | hYpos
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hT hYneg), Real.sign_of_neg hYneg]
    · rw [Real.sign_of_pos (mul_pos hT hYpos), Real.sign_of_pos hYpos]
  have hsub : (∫ t in (0 : ℝ)..T, Y * Real.sinc (Y * t)) =
      ∫ u in (0 : ℝ)..(T * Y), Real.sinc u := by
    rw [intervalIntegral.integral_const_mul]
    have hchange := intervalIntegral.mul_integral_comp_mul_left (f := Real.sinc) Y
      (a := (0 : ℝ)) (b := T)
    simp only [mul_zero, mul_comm] at hchange
    exact hchange
  rw [← hsub] at h
  simpa [hsign, abs_mul, abs_of_pos hT, mul_assoc,
    mul_comm, mul_left_comm] using h

noncomputable def symmetricPerronIntegrand (alpha beta t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((t * alpha : ℝ) : ℂ)) *
    ((beta * Real.sinc (beta * t) : ℝ) : ℂ)

noncomputable def pairedSincIntegrand (alpha beta t : ℝ) : ℝ :=
  (beta + alpha) * Real.sinc ((beta + alpha) * t) +
    (beta - alpha) * Real.sinc ((beta - alpha) * t)

theorem neg_I_mul_ofReal (x : ℝ) :
    -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by
  push_cast
  ring_nf

theorem mul_sinc_mul_eq (x t : ℝ) :
    x * Real.sinc (x * t) =
      if t = 0 then x else Real.sin (x * t) / t := by
  by_cases ht : t = 0
  · simp [ht]
  by_cases hx : x = 0
  · simp [hx, ht]
  rw [ite_eq_right ht, Real.sinc_of_ne_zero (mul_ne_zero hx ht)]
  field_simp

theorem symmetricPerronIntegrand_add_neg (alpha beta t : ℝ) :
    symmetricPerronIntegrand alpha beta t +
        symmetricPerronIntegrand alpha beta (-t) =
      (pairedSincIntegrand alpha beta t : ℂ) := by
  rw [symmetricPerronIntegrand, symmetricPerronIntegrand,
    pairedSincIntegrand]
  rw [neg_I_mul_ofReal, neg_I_mul_ofReal]
  simp only [neg_mul, mul_neg, neg_neg, Complex.exp_ofReal_mul_I, Real.cos_neg,
    Real.sin_neg, Real.sinc_neg]
  simp_rw [mul_sinc_mul_eq]
  by_cases ht : t = 0
  · simp [ht]
  simp only [ite_eq_right ht]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      mul_one, add_zero]
    field_simp [ht]
    calc
      Real.cos (t * alpha) * Real.sin (t * beta) * (1 + 1) =
          2 * Real.sin (t * beta) * Real.cos (t * alpha) := by ring_nf
      _ = Real.sin (t * beta - t * alpha) +
          Real.sin (t * beta + t * alpha) :=
        Real.two_mul_sin_mul_cos _ _
      _ = Real.sin (t * (beta + alpha)) +
          Real.sin (t * (beta - alpha)) := by
        rw [mul_add, mul_sub, add_comm]
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      (add_zero)]
    ring_nf

theorem continuous_symmetricPerronIntegrand (alpha beta : ℝ) :
    Continuous (symmetricPerronIntegrand alpha beta) := by
  unfold symmetricPerronIntegrand
  fun_prop

theorem integral_pairedSincIntegrand_eq (alpha beta T : ℝ) :
    (∫ t in (0 : ℝ)..T, pairedSincIntegrand alpha beta t) =
      (∫ t in (0 : ℝ)..T,
        (beta + alpha) * Real.sinc ((beta + alpha) * t)) +
      ∫ t in (0 : ℝ)..T,
        (beta - alpha) * Real.sinc ((beta - alpha) * t) := by
  unfold pairedSincIntegrand
  rw [intervalIntegral.integral_add]
  · exact (by fun_prop : Continuous fun t : ℝ ↦
      (beta + alpha) * Real.sinc ((beta + alpha) * t)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun t : ℝ ↦
      (beta - alpha) * Real.sinc ((beta - alpha) * t)).intervalIntegrable _ _

theorem integral_symmetricPerronIntegrand_eq_sinc (alpha beta T : ℝ) :
    (∫ t in -T..T, symmetricPerronIntegrand alpha beta t) =
      Complex.ofReal
        ((∫ t in 0..T,
            (beta + alpha) * Real.sinc ((beta + alpha) * t)) +
          ∫ t in 0..T,
            (beta - alpha) * Real.sinc ((beta - alpha) * t)) := by
  have hcontinuous := continuous_symmetricPerronIntegrand alpha beta
  have hneg : IntervalIntegrable (symmetricPerronIntegrand alpha beta)
      volume (-T) 0 := hcontinuous.intervalIntegrable _ _
  have hpos : IntervalIntegrable (symmetricPerronIntegrand alpha beta)
      volume 0 T := hcontinuous.intervalIntegrable _ _
  have hcomp : IntervalIntegrable
      (fun t : ℝ ↦ symmetricPerronIntegrand alpha beta (-t)) volume 0 T :=
    (by fun_prop : Continuous fun t : ℝ ↦
      symmetricPerronIntegrand alpha beta (-t)).intervalIntegrable _ _
  calc
    (∫ t in -T..T, symmetricPerronIntegrand alpha beta t) =
        (∫ t in -T..(0 : ℝ), symmetricPerronIntegrand alpha beta t) +
          ∫ t in (0 : ℝ)..T, symmetricPerronIntegrand alpha beta t :=
      (intervalIntegral.integral_add_adjacent_intervals hneg hpos).symm
    _ = (∫ t in (0 : ℝ)..T, symmetricPerronIntegrand alpha beta (-t)) +
          ∫ t in (0 : ℝ)..T, symmetricPerronIntegrand alpha beta t := by
      rw [intervalIntegral.integral_comp_neg]
      simp
    _ = ∫ t in (0 : ℝ)..T,
          (symmetricPerronIntegrand alpha beta (-t) +
            symmetricPerronIntegrand alpha beta t) := by
      rw [intervalIntegral.integral_add hcomp hpos]
    _ = ∫ t in (0 : ℝ)..T,
          (symmetricPerronIntegrand alpha beta t +
            symmetricPerronIntegrand alpha beta (-t)) := by
      apply intervalIntegral.integral_congr
      intro t _
      exact add_comm _ _
    _ = ∫ t in (0 : ℝ)..T, (pairedSincIntegrand alpha beta t : ℂ) := by
      apply intervalIntegral.integral_congr
      intro t _
      exact symmetricPerronIntegrand_add_neg alpha beta t
    _ = (∫ t in (0 : ℝ)..T, pairedSincIntegrand alpha beta t : ℝ) :=
      intervalIntegral.integral_ofReal
    _ = Complex.ofReal
        ((∫ t in 0..T,
            (beta + alpha) * Real.sinc ((beta + alpha) * t)) +
          ∫ t in 0..T,
            (beta - alpha) * Real.sinc ((beta - alpha) * t)) :=
      congrArg Complex.ofReal
        (integral_pairedSincIntegrand_eq alpha beta T)

theorem inverse_sum_frequency_le_inverse_difference
    {alpha beta T : ℝ} (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hT : 0 < T) (hne : alpha ≠ beta) :
    (T * |beta + alpha|) ^ (-1 : ℤ) ≤
      (T * |alpha - beta|) ^ (-1 : ℤ) := by
  have hsum : 0 < |beta + alpha| :=
    abs_pos.mpr (ne_of_gt (add_pos_of_pos_of_nonneg hbeta halpha))
  have hdiff : 0 < |alpha - beta| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  have habs : |alpha - beta| ≤ |beta + alpha| := by
    calc
      |alpha - beta| ≤ |alpha| + |beta| := abs_sub alpha beta
      _ = alpha + beta := by
        rw [abs_of_nonneg halpha, abs_of_pos hbeta]
      _ = |beta + alpha| := by
        rw [abs_of_pos (add_pos_of_pos_of_nonneg hbeta halpha)]
        ring_nf
  rw [zpow_neg_one, zpow_neg_one]
  exact (inv_le_inv₀ (mul_pos hT hsum) (mul_pos hT hdiff)).2
    (mul_le_mul_of_nonneg_left habs hT.le)

theorem abs_integral_pairedSincIntegrand_sub_step_le
    {alpha beta T : ℝ} (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hT : 0 < T) (hne : alpha ≠ beta) :
    |(∫ t in (0 : ℝ)..T, pairedSincIntegrand alpha beta t) -
        (if alpha < beta then Real.pi else 0)| ≤
      2 * (T * |alpha - beta|) ^ (-1 : ℤ) := by
  have hsum_ne : beta + alpha ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg hbeta halpha)
  have hsum := abs_integral_mul_sinc_sub_sign_pi_div_two_le_inv hT hsum_ne
  have hcompare :=
    inverse_sum_frequency_le_inverse_difference halpha hbeta hT hne
  have hsame :
      (T * |beta - alpha|) ^ (-1 : ℤ) =
        (T * |alpha - beta|) ^ (-1 : ℤ) := by
    rw [abs_sub_comm]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdiff_ne : beta - alpha ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hdiff :=
      abs_integral_mul_sinc_sub_sign_pi_div_two_le_inv hT hdiff_ne
    rw [Real.sign_of_pos (add_pos_of_pos_of_nonneg hbeta halpha)] at hsum
    rw [Real.sign_of_pos (sub_pos.mpr hlt)] at hdiff
    rw [ite_eq_left hlt, integral_pairedSincIntegrand_eq]
    calc
      |((∫ t in (0 : ℝ)..T,
            (beta + alpha) * Real.sinc ((beta + alpha) * t)) +
          ∫ t in (0 : ℝ)..T,
            (beta - alpha) * Real.sinc ((beta - alpha) * t)) - Real.pi| =
          |((∫ t in (0 : ℝ)..T,
              (beta + alpha) * Real.sinc ((beta + alpha) * t)) - Real.pi / 2) +
            ((∫ t in (0 : ℝ)..T,
              (beta - alpha) * Real.sinc ((beta - alpha) * t)) - Real.pi / 2)| := by
        ring_nf
      _ ≤ |(∫ t in (0 : ℝ)..T,
              (beta + alpha) * Real.sinc ((beta + alpha) * t)) - Real.pi / 2| +
            |(∫ t in (0 : ℝ)..T,
              (beta - alpha) * Real.sinc ((beta - alpha) * t)) - Real.pi / 2| :=
        abs_add_le _ _
      _ ≤ (T * |beta + alpha|) ^ (-1 : ℤ) +
            (T * |beta - alpha|) ^ (-1 : ℤ) :=
        (add_le_add) (by simpa only [one_mul] using hsum)
          (by simpa only [one_mul] using hdiff)
      _ ≤ (T * |alpha - beta|) ^ (-1 : ℤ) +
            (T * |alpha - beta|) ^ (-1 : ℤ) :=
        (add_le_add) hcompare hsame.le
      _ = 2 * (T * |alpha - beta|) ^ (-1 : ℤ) := by
        ring_nf
  · have hdiff_ne : beta - alpha ≠ 0 := sub_ne_zero.mpr hgt.ne
    have hdiff :=
      abs_integral_mul_sinc_sub_sign_pi_div_two_le_inv hT hdiff_ne
    rw [Real.sign_of_pos (add_pos_of_pos_of_nonneg hbeta halpha)] at hsum
    rw [Real.sign_of_neg (sub_neg.mpr hgt)] at hdiff
    rw [ite_eq_right (not_lt_of_ge hgt.le), integral_pairedSincIntegrand_eq,
      sub_zero]
    calc
      |(∫ t in (0 : ℝ)..T,
            (beta + alpha) * Real.sinc ((beta + alpha) * t)) +
          ∫ t in (0 : ℝ)..T,
            (beta - alpha) * Real.sinc ((beta - alpha) * t)| =
          |((∫ t in (0 : ℝ)..T,
              (beta + alpha) * Real.sinc ((beta + alpha) * t)) - Real.pi / 2) +
            ((∫ t in (0 : ℝ)..T,
              (beta - alpha) * Real.sinc ((beta - alpha) * t)) + Real.pi / 2)| := by
        ring_nf
      _ ≤ |(∫ t in (0 : ℝ)..T,
              (beta + alpha) * Real.sinc ((beta + alpha) * t)) - Real.pi / 2| +
            |(∫ t in (0 : ℝ)..T,
              (beta - alpha) * Real.sinc ((beta - alpha) * t)) + Real.pi / 2| :=
        abs_add_le _ _
      _ ≤ (T * |beta + alpha|) ^ (-1 : ℤ) +
            (T * |beta - alpha|) ^ (-1 : ℤ) :=
        (add_le_add) (by simpa only [one_mul] using hsum)
          (by simpa only [neg_mul, one_mul, sub_neg_eq_add] using hdiff)
      _ ≤ (T * |alpha - beta|) ^ (-1 : ℤ) +
            (T * |alpha - beta|) ^ (-1 : ℤ) :=
        (add_le_add) hcompare hsame.le
      _ = 2 * (T * |alpha - beta|) ^ (-1 : ℤ) := by
        ring_nf

theorem norm_integral_symmetricPerronIntegrand_sub_step_le
    {alpha beta T : ℝ} (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hT : 0 < T) (hne : alpha ≠ beta) :
    ‖(∫ t in -T..T, symmetricPerronIntegrand alpha beta t) -
      (if alpha < beta then (Real.pi : ℂ) else 0)‖ ≤
      2 / (T * |alpha - beta|) := by
  rw [integral_symmetricPerronIntegrand_eq_sinc]
  rw [← integral_pairedSincIntegrand_eq]
  have hstep : (if alpha < beta then (Real.pi : ℂ) else 0) =
      ((if alpha < beta then Real.pi else 0 : ℝ) : ℂ) := by
    by_cases h : alpha < beta <;> simp [h]
  rw [hstep, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simpa [
    div_eq_mul_inv, zpow_neg_one] using
    abs_integral_pairedSincIntegrand_sub_step_le halpha hbeta hT hne

end

section
open scoped ContDiff

open scoped Interval

theorem log_four_div_three_div_le_abs_log_natCast_div_natCast_add_half
    {r k : ℕ} {L : ℝ} (hr : 0 < r) (hk : 0 < k) (hL : 0 < L)
    (hrL : (r : ℝ) ≤ L) (hkL : (k : ℝ) ≤ L) :
    Real.log (4 / 3 : ℝ) / L ≤
      |Real.log ((r : ℝ) / ((k : ℝ) + 1 / 2))| := by
  let y : ℝ := (k : ℝ) + 1 / 2
  have hrR : 0 < (r : ℝ) := by positivity
  have hy : 0 < y := by
    dsimp [y]
    positivity
  have hrone : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hLone : (1 : ℝ) ≤ L := hrone.trans hrL
  have hlog_le : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    norm_num at h ⊢
    exact h
  have hbase : Real.log (4 / 3 : ℝ) / L ≤ 1 / (2 * L + 1) := by
    calc
      Real.log (4 / 3 : ℝ) / L ≤ (1 / 3 : ℝ) / L :=
        div_le_div_of_nonneg_right hlog_le hL.le
      _ = 1 / (3 * L) := by
        field_simp [hL.ne']
      _ ≤ 1 / (2 * L + 1) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
  apply hbase.trans
  by_cases hrk : r ≤ k
  · have hrkR : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
    have hry : (r : ℝ) < y := by
      dsimp [y]
      nlinarith
    have hloglt : Real.log (r : ℝ) < Real.log y :=
      Real.log_lt_log hrR hry
    have hratio : 0 < y / (r : ℝ) := div_pos hy hrR
    have hloglower := Real.one_sub_inv_le_log_of_pos hratio
    rw [Real.log_div hy.ne' hrR.ne'] at hloglower
    have hgap : (1 / 2 : ℝ) ≤ y - (r : ℝ) := by
      dsimp [y]
      nlinarith
    have hyL : y ≤ L + 1 / 2 := by
      dsimp [y]
      nlinarith
    have hone : 1 / (2 * L + 1) ≤ (1 / 2 : ℝ) / y := by
      rw [div_le_div_iff₀ (by positivity) hy]
      nlinarith
    have hinv : 1 - (y / (r : ℝ))⁻¹ = (y - (r : ℝ)) / y := by
      field_simp [hy.ne', hrR.ne']
    rw [hinv] at hloglower
    have hhalf : (1 / 2 : ℝ) / y ≤ (y - (r : ℝ)) / y :=
      div_le_div_of_nonneg_right hgap hy.le
    rw [Real.log_div hrR.ne' hy.ne', abs_of_neg (sub_neg.mpr hloglt)]
    simpa only [neg_sub] using hone.trans (hhalf.trans hloglower)
  · have hkr : k < r := lt_of_not_ge hrk
    have hk1r : k + 1 ≤ r := Nat.succ_le_iff.mpr hkr
    have hk1rR : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hk1r
    have hyr : y < (r : ℝ) := by
      dsimp [y]
      norm_num at hk1rR ⊢
      nlinarith
    have hloglt : Real.log y < Real.log (r : ℝ) :=
      Real.log_lt_log hy hyr
    have hratio : 0 < (r : ℝ) / y := div_pos hrR hy
    have hloglower := Real.one_sub_inv_le_log_of_pos hratio
    rw [Real.log_div hrR.ne' hy.ne'] at hloglower
    have hgap : (1 / 2 : ℝ) ≤ (r : ℝ) - y := by
      dsimp [y]
      norm_num at hk1rR ⊢
      nlinarith
    have hone : 1 / (2 * L + 1) ≤ (1 / 2 : ℝ) / (r : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hrR]
      nlinarith
    have hinv : 1 - ((r : ℝ) / y)⁻¹ = ((r : ℝ) - y) / (r : ℝ) := by
      field_simp [hy.ne', hrR.ne']
    rw [hinv] at hloglower
    have hhalf : (1 / 2 : ℝ) / (r : ℝ) ≤
        ((r : ℝ) - y) / (r : ℝ) :=
      div_le_div_of_nonneg_right hgap hrR.le
    rw [Real.log_div hrR.ne' hy.ne', abs_of_pos (sub_pos.mpr hloglt)]
    exact hone.trans (hhalf.trans hloglower)

theorem log_natCast_add_half_le_log_two_mul
    {k : ℕ} {L : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hkL : (k : ℝ) ≤ L) :
    Real.log ((k : ℝ) + 1 / 2) ≤ Real.log (2 * L) := by
  have hkone : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hLone : (1 : ℝ) ≤ L := hkone.trans hkL
  apply Real.log_le_log (by positivity)
  nlinarith

theorem norm_integral_log_natCast_halfIntegerPerron_sub_step_le_exact
    {r k : ℕ} {T : ℝ} (hr : 0 < r) (hk : 0 < k) (hT : 0 < T) :
    ‖(∫ t in -T..T,
        symmetricPerronIntegrand (Real.log (r : ℝ))
          (Real.log ((k : ℝ) + 1 / 2)) t) -
      (if r ≤ k then (Real.pi : ℂ) else 0)‖ ≤
      2 / (T * |Real.log ((r : ℝ) / ((k : ℝ) + 1 / 2))|) := by
  let y : ℝ := (k : ℝ) + 1 / 2
  have hrR : 0 < (r : ℝ) := by positivity
  have hy : 0 < y := by
    dsimp [y]
    positivity
  have hkone : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hyone : 1 < y := by
    dsimp [y]
    nlinarith
  have halpha : 0 ≤ Real.log (r : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast hr
  have hbeta : 0 < Real.log y := Real.log_pos hyone
  have hcutoff : (r : ℝ) < y ↔ r ≤ k := by
    constructor
    · intro hry
      by_contra hrk
      have hk1r : k + 1 ≤ r := Nat.succ_le_iff.mpr (lt_of_not_ge hrk)
      have hk1rR : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hk1r
      dsimp [y] at hry
      norm_num at hk1rR
      nlinarith
    · intro hrk
      have hrkR : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
      dsimp [y]
      nlinarith
  have hlogcutoff : Real.log (r : ℝ) < Real.log y ↔ r ≤ k :=
    (Real.log_lt_log_iff hrR hy).trans hcutoff
  have hry_ne : (r : ℝ) ≠ y := by
    by_cases hrk : r ≤ k
    · exact ne_of_lt (hcutoff.mpr hrk)
    · have hk1r : k + 1 ≤ r := Nat.succ_le_iff.mpr (lt_of_not_ge hrk)
      have hk1rR : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hk1r
      dsimp [y]
      norm_num at hk1rR ⊢
      nlinarith
  have hlog_ne : Real.log (r : ℝ) ≠ Real.log y := by
    intro h
    apply hry_ne
    exact Real.log_injOn_pos (Set.mem_Ioi.2 hrR) (Set.mem_Ioi.2 hy) h
  have hkernel := norm_integral_symmetricPerronIntegrand_sub_step_le
    halpha hbeta hT hlog_ne
  rw [← Real.log_div hrR.ne' hy.ne'] at hkernel
  dsimp [y] at hlogcutoff hkernel ⊢
  simpa only [hlogcutoff] using hkernel

theorem norm_integral_log_natCast_halfIntegerPerron_sub_step_le
    {r k : ℕ} {L T : ℝ}
    (hr : 0 < r) (hk : 0 < k) (hL : 0 < L)
    (hrL : (r : ℝ) ≤ L) (hkL : (k : ℝ) ≤ L) (hT : 0 < T) :
    ‖(∫ t in -T..T,
        symmetricPerronIntegrand (Real.log (r : ℝ))
          (Real.log ((k : ℝ) + 1 / 2)) t) -
      (if r ≤ k then (Real.pi : ℂ) else 0)‖ ≤
      2 * L / (T * Real.log (4 / 3 : ℝ)) := by
  have hexact :=
    norm_integral_log_natCast_halfIntegerPerron_sub_step_le_exact hr hk hT
  have hsep := log_four_div_three_div_le_abs_log_natCast_div_natCast_add_half
    hr hk hL hrL hkL
  have hlog : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hsmall : 0 < Real.log (4 / 3 : ℝ) / L := div_pos hlog hL
  calc
    ‖(∫ t in -T..T,
        symmetricPerronIntegrand (Real.log (r : ℝ))
          (Real.log ((k : ℝ) + 1 / 2)) t) -
      (if r ≤ k then (Real.pi : ℂ) else 0)‖ ≤
        2 / (T * |Real.log ((r : ℝ) / ((k : ℝ) + 1 / 2))|) := hexact
    _ ≤ 2 / (T * (Real.log (4 / 3 : ℝ) / L)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hT hsmall)
        (mul_le_mul_of_nonneg_left hsep hT.le)
    _ = 2 * L / (T * Real.log (4 / 3 : ℝ)) := by
      field_simp [hT.ne', hlog.ne', hL.ne']

end

section
open scoped ContDiff

noncomputable def perronEnvelope (B t : ℝ) : ℝ :=
  if B = 0 then 0 else (max |t| B⁻¹)⁻¹

theorem perronEnvelope_zero {B : ℝ} (hB : 0 ≤ B) :
    perronEnvelope B 0 = B := by
  by_cases hB0 : B = 0
  · simp [perronEnvelope, hB0]
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    rw [perronEnvelope, ite_eq_right hB0, abs_zero,
      max_eq_right (inv_nonneg.mpr hBpos.le), inv_inv]

theorem perronEnvelope_of_ne {B t : ℝ} (hB : 0 ≤ B) (ht : t ≠ 0) :
    perronEnvelope B t = min |t|⁻¹ B := by
  by_cases hB0 : B = 0
  · simp [perronEnvelope, hB0, inv_nonneg]
  have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  rw [perronEnvelope, ite_eq_right hB0]
  rcases le_total |t| B⁻¹ with h | h
  · rw [max_eq_right h, inv_inv, min_eq_right]
    exact (le_inv_comm₀ hBpos (abs_pos.mpr ht)).2 h
  · rw [max_eq_left h, min_eq_left]
    exact (inv_le_comm₀ (abs_pos.mpr ht) hBpos).2 h

theorem continuous_perronEnvelope {B : ℝ} (hB : 0 ≤ B) :
    Continuous (perronEnvelope B) := by
  by_cases hB0 : B = 0
  · subst B
    unfold perronEnvelope
    simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  change Continuous (fun t => if B = 0 then 0 else (max |t| B⁻¹)⁻¹)
  simp only [ite_eq_right hB0]
  apply Continuous.inv₀ (continuous_abs.max continuous_const)
  intro t
  exact ne_of_gt ((inv_pos.mpr hBpos).trans_le (le_max_right _ _))

theorem abs_mul_sinc_le_self (beta t : ℝ) (hbeta : 0 ≤ beta) :
    |beta * Real.sinc (beta * t)| ≤ beta := by
  rw [abs_mul, abs_of_nonneg hbeta]
  exact mul_le_of_le_one_right hbeta (Real.abs_sinc_le_one _)

theorem abs_mul_sinc_le_inv (beta t : ℝ) (ht : t ≠ 0) :
    |beta * Real.sinc (beta * t)| ≤ |t|⁻¹ := by
  by_cases hb : beta = 0
  · simp [hb, abs_nonneg]
  rw [Real.sinc_of_ne_zero (mul_ne_zero hb ht)]
  have hrewrite : beta * (Real.sin (beta * t) / (beta * t)) =
      Real.sin (beta * t) / t := by
    field_simp
  rw [hrewrite, abs_div, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (abs_nonneg t))
    (Real.abs_sin_le_one _)

theorem abs_mul_sinc_le_perronEnvelope
    {beta B : ℝ} (hbeta : 0 ≤ beta) (hbetaB : beta ≤ B) (t : ℝ) :
    |beta * Real.sinc (beta * t)| ≤ perronEnvelope B t := by
  have hB : 0 ≤ B := hbeta.trans hbetaB
  by_cases ht : t = 0
  · subst t
    rw [perronEnvelope_zero hB]
    simpa [abs_of_nonneg hbeta] using hbetaB
  rw [perronEnvelope_of_ne hB ht]
  exact le_min (abs_mul_sinc_le_inv beta t ht)
    ((abs_mul_sinc_le_self beta t hbeta).trans hbetaB)

end

section
open scoped ContDiff

open scoped Interval

theorem norm_integral_finset_halfIntegerPerron_sub_steps_le
    {ι : Type*} (s : Finset ι) (r : ι → ℕ) (c : ι → ℂ)
    {k : ℕ} {L T : ℝ}
    (hr : ∀ i ∈ s, 0 < r i) (hk : 0 < k) (hL : 0 < L)
    (hrL : ∀ i ∈ s, (r i : ℝ) ≤ L) (hkL : (k : ℝ) ≤ L)
    (hT : 0 < T) :
    ‖(∫ t in -T..T, ∑ i ∈ s,
        c i * symmetricPerronIntegrand (Real.log (r i : ℝ))
          (Real.log ((k : ℝ) + 1 / 2)) t) -
      ∑ i ∈ s, c i * (if r i ≤ k then (Real.pi : ℂ) else 0)‖ ≤
      (2 * L / (T * Real.log (4 / 3 : ℝ))) *
        ∑ i ∈ s, ‖c i‖ := by
  have hint (i : ι) (hi : i ∈ s) :
      IntervalIntegrable
        (fun t : ℝ => c i *
          symmetricPerronIntegrand (Real.log (r i : ℝ))
            (Real.log ((k : ℝ) + 1 / 2)) t) volume (-T) T := by
    apply Continuous.intervalIntegrable
    unfold symmetricPerronIntegrand
    fun_prop
  rw [intervalIntegral.integral_finsetSum hint]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ i ∈ s,
        (c i * (∫ t in -T..T,
          symmetricPerronIntegrand (Real.log (r i : ℝ))
            (Real.log ((k : ℝ) + 1 / 2)) t) -
          c i * (if r i ≤ k then (Real.pi : ℂ) else 0))‖ ≤
        ∑ i ∈ s,
          ‖c i‖ * (2 * L / (T * Real.log (4 / 3 : ℝ))) := by
      apply norm_sum_le_of_le
      intro i hi
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_integral_log_natCast_halfIntegerPerron_sub_step_le
          (hr i hi) hk hL (hrL i hi) hkL hT)
        (norm_nonneg _)
    _ = (2 * L / (T * Real.log (4 / 3 : ℝ))) *
        ∑ i ∈ s, ‖c i‖ := by
      rw [← Finset.sum_mul]
      ring

noncomputable def natLogTwist (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ))

theorem natLogTwist_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : ℝ) :
    natLogTwist (m * n) t = natLogTwist m t * natLogTwist n t := by
  unfold natLogTwist
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), mul_add]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp] theorem norm_natLogTwist (n : ℕ) (t : ℝ) :
    ‖natLogTwist n t‖ = 1 := by
  unfold natLogTwist
  have hphase : -Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ) =
      ((-(t * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hphase, Complex.norm_exp_ofReal_mul_I]

theorem norm_integral_bilinearPerron_sub_cutoff_le
    (q : ℕ) (χ : DirichletCharacter ℂ q)
    (sm sn : Finset ℕ) (a b : ℕ → ℂ)
    {k : ℕ} {L T : ℝ}
    (hk : 0 < k) (hL : 0 < L) (hkL : (k : ℝ) ≤ L) (hT : 0 < T)
    (hmPos : ∀ m ∈ sm, 0 < m)
    (hnPos : ∀ n ∈ sn, 0 < n)
    (hprod : ∀ m ∈ sm, ∀ n ∈ sn, ((m * n : ℕ) : ℝ) ≤ L) :
    ‖(∫ t in -T..T,
        ((Real.log ((k : ℝ) + 1 / 2) *
          Real.sinc (Real.log ((k : ℝ) + 1 / 2) * t) : ℝ) : ℂ) *
          (∑ m ∈ sm, ∑ n ∈ sn,
            (a m * natLogTwist m t) * (b n * natLogTwist n t) * χ (m * n))) -
      (Real.pi : ℂ) *
        (∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
          a m * b n * χ (m * n))‖ ≤
      2 * L / (T * Real.log (4 / 3 : ℝ)) *
        (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
  classical
  let s := sm ×ˢ sn
  let r : ℕ × ℕ → ℕ := fun x => x.1 * x.2
  let c : ℕ × ℕ → ℂ := fun x => a x.1 * b x.2 * χ (x.1 * x.2)
  have hr : ∀ x ∈ s, 0 < r x := by
    intro x hx
    rw [Finset.mem_product] at hx
    exact Nat.mul_pos (hmPos x.1 hx.1) (hnPos x.2 hx.2)
  have hrL : ∀ x ∈ s, (r x : ℝ) ≤ L := by
    intro x hx
    rw [Finset.mem_product] at hx
    exact hprod x.1 hx.1 x.2 hx.2
  have hagg := norm_integral_finset_halfIntegerPerron_sub_steps_le
    s r c hr hk hL hrL hkL hT
  have hintegrand (t : ℝ) :
      (∑ x ∈ s, c x *
        symmetricPerronIntegrand (Real.log (r x : ℝ))
          (Real.log ((k : ℝ) + 1 / 2)) t) =
        ((Real.log ((k : ℝ) + 1 / 2) *
          Real.sinc (Real.log ((k : ℝ) + 1 / 2) * t) : ℝ) : ℂ) *
          (∑ m ∈ sm, ∑ n ∈ sn,
            (a m * natLogTwist m t) * (b n * natLogTwist n t) * χ (m * n)) := by
    rw [Finset.sum_product]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hmm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hnn
    simp only [c, r, symmetricPerronIntegrand]
    change (a m * b n * χ (m * n)) *
        (natLogTwist (m * n) t *
          ((Real.log ((k : ℝ) + 1 / 2) *
            Real.sinc (Real.log ((k : ℝ) + 1 / 2) * t) : ℝ) : ℂ)) = _
    rw [natLogTwist_mul (hmPos m hmm) (hnPos n hnn)]
    ring
  have hcutoff :
      (∑ x ∈ s, c x * (if r x ≤ k then (Real.pi : ℂ) else 0)) =
        (Real.pi : ℂ) *
          (∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
            a m * b n * χ (m * n)) := by
    rw [Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _hmm
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _hnn
    by_cases hmn : m * n ≤ k <;> simp [r, c, hmn]
    ring
  have hcoeff :
      (∑ x ∈ s, ‖c x‖) ≤
        (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
    rw [Finset.sum_product, Finset.sum_mul_sum]
    apply Finset.sum_le_sum
    intro m _hmm
    apply Finset.sum_le_sum
    intro n _hnn
    simp only [c, norm_mul]
    calc
      ‖a m‖ * ‖b n‖ * ‖χ (m * n)‖ ≤ ‖a m‖ * ‖b n‖ * 1 :=
        mul_le_mul_of_nonneg_left (χ.norm_le_one _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖a m‖ * ‖b n‖ := mul_one _
  have herror : 0 ≤ 2 * L / (T * Real.log (4 / 3 : ℝ)) := by positivity
  rw [intervalIntegral.integral_congr (fun t _ => hintegrand t), hcutoff] at hagg
  calc
    ‖(∫ t in -T..T,
        ((Real.log ((k : ℝ) + 1 / 2) *
          Real.sinc (Real.log ((k : ℝ) + 1 / 2) * t) : ℝ) : ℂ) *
          (∑ m ∈ sm, ∑ n ∈ sn,
            (a m * natLogTwist m t) * (b n * natLogTwist n t) * χ (m * n))) -
      (Real.pi : ℂ) *
        (∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
          a m * b n * χ (m * n))‖ ≤
        2 * L / (T * Real.log (4 / 3 : ℝ)) * ∑ x ∈ s, ‖c x‖ := hagg
    _ ≤ 2 * L / (T * Real.log (4 / 3 : ℝ)) *
        ((∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖)) :=
      mul_le_mul_of_nonneg_left hcoeff herror
    _ = 2 * L / (T * Real.log (4 / 3 : ℝ)) *
        (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by ring

theorem pi_mul_norm_bilinearCutoff_le_integral_perronEnvelope_add
    (q : ℕ) (χ : DirichletCharacter ℂ q)
    (sm sn : Finset ℕ) (a b : ℕ → ℂ)
    {k : ℕ} {L T : ℝ}
    (hk : 0 < k) (hL : 0 < L) (hkL : (k : ℝ) ≤ L) (hT : 0 < T)
    (hmPos : ∀ m ∈ sm, 0 < m)
    (hnPos : ∀ n ∈ sn, 0 < n)
    (hprod : ∀ m ∈ sm, ∀ n ∈ sn, ((m * n : ℕ) : ℝ) ≤ L) :
    Real.pi *
        ‖∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
          a m * b n * χ (m * n)‖ ≤
      (∫ t in -T..T,
        perronEnvelope (Real.log (2 * L)) t *
          ‖∑ m ∈ sm, ∑ n ∈ sn,
            (a m * natLogTwist m t) * (b n * natLogTwist n t) * χ (m * n)‖) +
      2 * L / (T * Real.log (4 / 3 : ℝ)) *
        (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
  classical
  let beta : ℝ := Real.log ((k : ℝ) + 1 / 2)
  let B : ℝ := Real.log (2 * L)
  let rect : ℝ → ℂ := fun t =>
    ∑ m ∈ sm, ∑ n ∈ sn,
      (a m * natLogTwist m t) * (b n * natLogTwist n t) * χ (m * n)
  let cutoff : ℂ :=
    ∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
      a m * b n * χ (m * n)
  let error : ℝ := 2 * L / (T * Real.log (4 / 3 : ℝ)) *
    (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖)
  have hbeta : 0 < beta := by
    apply Real.log_pos
    have hkone : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hbetaB : beta ≤ B :=
    log_natCast_add_half_le_log_two_mul hk hL hkL
  have hB : 0 ≤ B := hbeta.le.trans hbetaB
  have hraw :
      ‖(∫ t in -T..T,
          ((beta * Real.sinc (beta * t) : ℝ) : ℂ) * rect t) -
        (Real.pi : ℂ) * cutoff‖ ≤ error := by
    simpa only [beta, rect, cutoff, error] using
      norm_integral_bilinearPerron_sub_cutoff_le
        q χ sm sn a b hk hL hkL hT hmPos hnPos hprod
  have hrect : Continuous rect := by
    dsimp only [rect, natLogTwist]
    fun_prop
  have hbound : IntervalIntegrable
      (fun t => perronEnvelope B t * ‖rect t‖) volume (-T) T :=
    ((continuous_perronEnvelope hB).mul hrect.norm).intervalIntegrable _ _
  have hintegral :
      ‖∫ t in -T..T,
        ((beta * Real.sinc (beta * t) : ℝ) : ℂ) * rect t‖ ≤
        ∫ t in -T..T, perronEnvelope B t * ‖rect t‖ := by
    apply intervalIntegral.norm_integral_le_of_norm_le (by linarith) _ hbound
    filter_upwards with t ht
    have hkernel := abs_mul_sinc_le_perronEnvelope hbeta.le hbetaB t
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul] using
      mul_le_mul_of_nonneg_right hkernel (norm_nonneg (rect t))
  let I : ℂ := ∫ t in -T..T,
    ((beta * Real.sinc (beta * t) : ℝ) : ℂ) * rect t
  have htriangle : ‖(Real.pi : ℂ) * cutoff‖ ≤
      ‖I‖ + ‖I - (Real.pi : ℂ) * cutoff‖ := by
    simpa only [sub_sub_cancel] using
      norm_sub_le I (I - (Real.pi : ℂ) * cutoff)
  calc
    Real.pi * ‖∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
        a m * b n * χ (m * n)‖ = ‖(Real.pi : ℂ) * cutoff‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    _ ≤ ‖I‖ + ‖I - (Real.pi : ℂ) * cutoff‖ := htriangle
    _ ≤ (∫ t in -T..T, perronEnvelope B t * ‖rect t‖) + error :=
      (add_le_add) (by simpa only [I] using hintegral)
        (by simpa only [I] using hraw)
    _ = (∫ t in -T..T,
        perronEnvelope (Real.log (2 * L)) t *
          ‖∑ m ∈ sm, ∑ n ∈ sn,
            (a m * natLogTwist m t) * (b n * natLogTwist n t) * χ (m * n)‖) +
        2 * L / (T * Real.log (4 / 3 : ℝ)) *
          (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
      rfl

noncomputable def bilinearProductCutoffSum
    (k q : ℕ) (χ : DirichletCharacter ℂ q)
    (sm sn : Finset ℕ) (a b : ℕ → ℂ) : ℂ :=
  ∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
    a m * b n * χ (m * n)

noncomputable def bilinearProductCutoffMaximum
    (K q : ℕ) (χ : DirichletCharacter ℂ q)
    (sm sn : Finset ℕ) (a b : ℕ → ℂ) : ℝ :=
  if hK : 1 ≤ K then
    (Finset.Icc 1 K).sup' (Finset.nonempty_Icc.mpr hK)
      (fun k => ‖bilinearProductCutoffSum k q χ sm sn a b‖)
  else 0

theorem norm_bilinearProductCutoffSum_le_maximum
    (K q : ℕ) (χ : DirichletCharacter ℂ q)
    (sm sn : Finset ℕ) (a b : ℕ → ℂ)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 K) :
    ‖bilinearProductCutoffSum k q χ sm sn a b‖ ≤
      bilinearProductCutoffMaximum K q χ sm sn a b := by
  have hK : 1 ≤ K := (Finset.mem_Icc.mp hk).1.trans (Finset.mem_Icc.mp hk).2
  rw [bilinearProductCutoffMaximum, dite_eq_left hK]
  exact Finset.le_sup'
    (fun j => ‖bilinearProductCutoffSum j q χ sm sn a b‖) hk

theorem pi_mul_bilinearProductCutoffMaximum_le_integral_perronEnvelope_add
    {K q : ℕ} (hK : 0 < K) (χ : DirichletCharacter ℂ q)
    (sm sn : Finset ℕ) (a b : ℕ → ℂ) {T : ℝ} (hT : 0 < T)
    (hmPos : ∀ m ∈ sm, 0 < m)
    (hnPos : ∀ n ∈ sn, 0 < n)
    (hprod : ∀ m ∈ sm, ∀ n ∈ sn, m * n ≤ K) :
    Real.pi * bilinearProductCutoffMaximum K q χ sm sn a b ≤
      (∫ t in -T..T,
        perronEnvelope (Real.log (2 * (K : ℝ))) t *
          ‖∑ m ∈ sm, ∑ n ∈ sn,
            (a m * natLogTwist m t) * (b n * natLogTwist n t) *
              χ (m * n)‖) +
      2 * (K : ℝ) / (T * Real.log (4 / 3 : ℝ)) *
        (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
  let s := Finset.Icc 1 K
  let f : ℕ → ℝ := fun k => ‖bilinearProductCutoffSum k q χ sm sn a b‖
  have hKone : 1 ≤ K := hK
  have hs : s.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hKone⟩⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup' hs f
  have hkBounds := Finset.mem_Icc.mp hk
  have hkKReal : (k : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast hkBounds.2
  have hprodReal :
      ∀ m ∈ sm, ∀ n ∈ sn, ((m * n : ℕ) : ℝ) ≤ (K : ℝ) := by
    intro m hm n hn
    exact_mod_cast hprod m hm n hn
  have hfixed :=
    pi_mul_norm_bilinearCutoff_le_integral_perronEnvelope_add
      q χ sm sn a b hkBounds.1 (by positivity) hkKReal hT
        hmPos hnPos hprodReal
  rw [bilinearProductCutoffMaximum, dite_eq_left hKone]
  change Real.pi * s.sup' hs f ≤ _
  rw [hmax]
  simpa only [f, bilinearProductCutoffSum] using hfixed

theorem sum_weighted_card_primitiveCharacters_le_sq (Q : ℕ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        (Fintype.card (primitiveCharacters q) : ℝ)) ≤ (Q : ℝ) ^ 2 := by
  calc
    (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          (Fintype.card (primitiveCharacters q) : ℝ)) ≤
        ∑ q ∈ Finset.Ioc 0 Q, (q : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      have hqpos : 0 < q := (Finset.mem_Ioc.mp hq).1
      have hphi : 0 < (q.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hqpos
      calc
        (q : ℝ) / (q.totient : ℝ) *
            (Fintype.card (primitiveCharacters q) : ℝ) ≤
            (q : ℝ) / (q.totient : ℝ) * (q.totient : ℝ) := by
          gcongr
          exact_mod_cast card_primitiveCharacters_le_totient hqpos
        _ = (q : ℝ) := by field_simp
    _ ≤ ∑ _q ∈ Finset.Ioc 0 Q, (Q : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      exact_mod_cast (Finset.mem_Ioc.mp hq).2
    _ = (Q : ℝ) ^ 2 := by
      simp [Nat.card_Ioc]
      ring

theorem pi_mul_sum_weighted_bilinearProductCutoffMaximum_le
    {K : ℕ} (hK : 0 < K) (Q : ℕ)
    (sm sn : Finset ℕ) (a b : ℕ → ℂ) {T : ℝ} (hT : 0 < T)
    (hmPos : ∀ m ∈ sm, 0 < m)
    (hnPos : ∀ n ∈ sn, 0 < n)
    (hprod : ∀ m ∈ sm, ∀ n ∈ sn, m * n ≤ K) :
    Real.pi *
        (∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ ψ : primitiveCharacters q,
              bilinearProductCutoffMaximum K q ψ.1 sm sn a b) ≤
      (∫ t in -T..T,
        perronEnvelope (Real.log (2 * (K : ℝ))) t *
          ∑ q ∈ Finset.Ioc 0 Q,
            (q : ℝ) / (q.totient : ℝ) *
              ∑ ψ : primitiveCharacters q,
                ‖∑ m ∈ sm, ∑ n ∈ sn,
                  (a m * natLogTwist m t) *
                    (b n * natLogTwist n t) * ψ.1 (m * n)‖) +
      (2 * (K : ℝ) / (T * Real.log (4 / 3 : ℝ)) *
        (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖)) * (Q : ℝ) ^ 2 := by
  let weight : ℕ → ℝ := fun q => (q : ℝ) / (q.totient : ℝ)
  let rect : (q : ℕ) → primitiveCharacters q → ℝ → ℂ :=
    fun _q ψ t => ∑ m ∈ sm, ∑ n ∈ sn,
      (a m * natLogTwist m t) * (b n * natLogTwist n t) * ψ.1 (m * n)
  let envelope : ℝ → ℝ := perronEnvelope (Real.log (2 * (K : ℝ)))
  let f : (q : ℕ) → primitiveCharacters q → ℝ → ℝ :=
    fun q ψ t => envelope t * ‖rect q ψ t‖
  let error : ℝ := 2 * (K : ℝ) / (T * Real.log (4 / 3 : ℝ)) *
    (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖)
  have hB : 0 ≤ Real.log (2 * (K : ℝ)) := by
    apply Real.log_nonneg
    have hKone : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    nlinarith
  have hrect (q : ℕ) (ψ : primitiveCharacters q) :
      Continuous (rect q ψ) := by
    dsimp only [rect, natLogTwist]
    fun_prop
  have hf (q : ℕ) (ψ : primitiveCharacters q) : Continuous (f q ψ) :=
    (continuous_perronEnvelope hB).mul (hrect q ψ).norm
  have hweight {q : ℕ} (hq : q ∈ Finset.Ioc 0 Q) : 0 ≤ weight q := by
    have hqpos : 0 < q := (Finset.mem_Ioc.mp hq).1
    have hphi : 0 < (q.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hqpos
    exact div_nonneg (Nat.cast_nonneg q) hphi.le
  have hfixed (q : ℕ) (_hq : q ∈ Finset.Ioc 0 Q)
      (ψ : primitiveCharacters q) :
      Real.pi * bilinearProductCutoffMaximum K q ψ.1 sm sn a b ≤
        (∫ t in -T..T, f q ψ t) + error := by
    simpa only [f, envelope, rect, error] using
      pi_mul_bilinearProductCutoffMaximum_le_integral_perronEnvelope_add
        hK ψ.1 sm sn a b hT hmPos hnPos hprod
  have hsum :
      (∑ q ∈ Finset.Ioc 0 Q, weight q *
        ∑ ψ : primitiveCharacters q,
          Real.pi * bilinearProductCutoffMaximum K q ψ.1 sm sn a b) ≤
      ∑ q ∈ Finset.Ioc 0 Q, weight q *
        ∑ ψ : primitiveCharacters q,
          ((∫ t in -T..T, f q ψ t) + error) := by
    apply Finset.sum_le_sum
    intro q hq
    apply mul_le_mul_of_nonneg_left _ (hweight hq)
    apply Finset.sum_le_sum
    intro ψ _hψ
    exact hfixed q hq ψ
  have hinterchange :
      (∑ q ∈ Finset.Ioc 0 Q, weight q *
        ∑ ψ : primitiveCharacters q, ∫ t in -T..T, f q ψ t) =
      ∫ t in -T..T,
        ∑ q ∈ Finset.Ioc 0 Q, weight q *
          ∑ ψ : primitiveCharacters q, f q ψ t := by
    symm
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro q _hq
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum]
      intro ψ _hψ
      exact (hf q ψ).intervalIntegrable _ _
    · intro q _hq
      have hsumContinuous : Continuous (fun t =>
          ∑ ψ : primitiveCharacters q, f q ψ t) :=
        continuous_finsetSum Finset.univ (fun ψ _hψ => hf q ψ)
      exact (continuous_const.mul hsumContinuous).intervalIntegrable _ _
  have hmass :
      (∑ q ∈ Finset.Ioc 0 Q, weight q *
        (Fintype.card (primitiveCharacters q) : ℝ)) ≤ (Q : ℝ) ^ 2 := by
    simpa only [weight] using sum_weighted_card_primitiveCharacters_le_sq Q
  have herror : 0 ≤ error := by
    dsimp only [error]
    positivity
  calc
    Real.pi *
        (∑ q ∈ Finset.Ioc 0 Q, weight q *
          ∑ ψ : primitiveCharacters q,
            bilinearProductCutoffMaximum K q ψ.1 sm sn a b) =
        ∑ q ∈ Finset.Ioc 0 Q, weight q *
          ∑ ψ : primitiveCharacters q,
            Real.pi * bilinearProductCutoffMaximum K q ψ.1 sm sn a b := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _hq
      calc
        Real.pi * (weight q *
            ∑ ψ : primitiveCharacters q,
              bilinearProductCutoffMaximum K q ψ.1 sm sn a b) =
            weight q * (Real.pi *
              ∑ ψ : primitiveCharacters q,
                bilinearProductCutoffMaximum K q ψ.1 sm sn a b) := by
          ring
        _ = weight q *
            ∑ ψ : primitiveCharacters q,
              Real.pi * bilinearProductCutoffMaximum K q ψ.1 sm sn a b := by
          rw [Finset.mul_sum]
    _ ≤ ∑ q ∈ Finset.Ioc 0 Q, weight q *
          ∑ ψ : primitiveCharacters q,
            ((∫ t in -T..T, f q ψ t) + error) := hsum
    _ = (∑ q ∈ Finset.Ioc 0 Q, weight q *
          ∑ ψ : primitiveCharacters q, ∫ t in -T..T, f q ψ t) +
        error * (∑ q ∈ Finset.Ioc 0 Q, weight q *
          (Fintype.card (primitiveCharacters q) : ℝ)) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, mul_add]
      rw [Finset.sum_add_distrib]
      congr 1
      calc
        (∑ q ∈ Finset.Ioc 0 Q,
            weight q * ((Fintype.card (primitiveCharacters q) : ℝ) * error)) =
            ∑ q ∈ Finset.Ioc 0 Q,
              (weight q * (Fintype.card (primitiveCharacters q) : ℝ)) * error := by
          apply Finset.sum_congr rfl
          intro q _hq
          ring
        _ = (∑ q ∈ Finset.Ioc 0 Q,
              weight q * (Fintype.card (primitiveCharacters q) : ℝ)) * error := by
          rw [Finset.sum_mul]
        _ = error * (∑ q ∈ Finset.Ioc 0 Q,
              weight q * (Fintype.card (primitiveCharacters q) : ℝ)) := by ring
    _ = (∫ t in -T..T,
          ∑ q ∈ Finset.Ioc 0 Q, weight q *
            ∑ ψ : primitiveCharacters q, f q ψ t) +
        error * (∑ q ∈ Finset.Ioc 0 Q, weight q *
          (Fintype.card (primitiveCharacters q) : ℝ)) := by
      rw [hinterchange]
    _ ≤ (∫ t in -T..T,
          ∑ q ∈ Finset.Ioc 0 Q, weight q *
            ∑ ψ : primitiveCharacters q, f q ψ t) +
        error * (Q : ℝ) ^ 2 := by gcongr
    _ = _ := by
      dsimp only [weight, error]
      congr 1
      apply intervalIntegral.integral_congr
      intro t _ht
      dsimp only [f, envelope, rect]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _hq
      apply Finset.sum_congr rfl
      intro ψ _hψ
      ring

theorem sum_weighted_bilinearProductCutoffMaximum_le
    {K : ℕ} (hK : 0 < K) (Q : ℕ)
    (sm sn : Finset ℕ) (a b : ℕ → ℂ) {T : ℝ} (hT : 0 < T)
    (hmPos : ∀ m ∈ sm, 0 < m)
    (hnPos : ∀ n ∈ sn, 0 < n)
    (hprod : ∀ m ∈ sm, ∀ n ∈ sn, m * n ≤ K) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ ψ : primitiveCharacters q,
          bilinearProductCutoffMaximum K q ψ.1 sm sn a b) ≤
      1 / Real.pi *
        (∫ t in -T..T,
          perronEnvelope (Real.log (2 * (K : ℝ))) t *
            ∑ q ∈ Finset.Ioc 0 Q,
              (q : ℝ) / (q.totient : ℝ) *
                ∑ ψ : primitiveCharacters q,
                  ‖∑ m ∈ sm, ∑ n ∈ sn,
                    (a m * natLogTwist m t) *
                      (b n * natLogTwist n t) * ψ.1 (m * n)‖) +
      2 * (K : ℝ) * (Q : ℝ) ^ 2 /
          (Real.pi * Real.log (4 / 3 : ℝ) * T) *
        (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
  let S : ℝ := ∑ q ∈ Finset.Ioc 0 Q,
    (q : ℝ) / (q.totient : ℝ) *
      ∑ ψ : primitiveCharacters q,
        bilinearProductCutoffMaximum K q ψ.1 sm sn a b
  let I : ℝ := ∫ t in -T..T,
    perronEnvelope (Real.log (2 * (K : ℝ))) t *
      ∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ ψ : primitiveCharacters q,
            ‖∑ m ∈ sm, ∑ n ∈ sn,
              (a m * natLogTwist m t) *
                (b n * natLogTwist n t) * ψ.1 (m * n)‖
  let A : ℝ := ∑ m ∈ sm, ‖a m‖
  let B : ℝ := ∑ n ∈ sn, ‖b n‖
  have hraw : Real.pi * S ≤
      I + (2 * (K : ℝ) / (T * Real.log (4 / 3 : ℝ)) * A * B) *
        (Q : ℝ) ^ 2 := by
    simpa only [S, I, A, B] using
      pi_mul_sum_weighted_bilinearProductCutoffMaximum_le
        hK Q sm sn a b hT hmPos hnPos hprod
  calc
    S ≤ (I + (2 * (K : ℝ) / (T * Real.log (4 / 3 : ℝ)) * A * B) *
        (Q : ℝ) ^ 2) / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]
      simpa only [mul_comm] using hraw
    _ = 1 / Real.pi * I +
        2 * (K : ℝ) * (Q : ℝ) ^ 2 /
            (Real.pi * Real.log (4 / 3 : ℝ) * T) * A * B := by
      have hlog : Real.log (4 / 3 : ℝ) ≠ 0 :=
        (Real.log_pos (by norm_num)).ne'
      field_simp [Real.pi_ne_zero, hT.ne', hlog]
    _ = _ := by rfl

theorem sum_weighted_bilinearProductCutoffMaximum_subset_Ioc_le
    (Q m0 M n0 N : ℕ) (hM : 0 < M) (hN : 0 < N)
    (sm sn : Finset ℕ)
    (hsm : sm ⊆ Finset.Ioc m0 (m0 + M))
    (hsn : sn ⊆ Finset.Ioc n0 (n0 + N))
    (a b : ℕ → ℂ) {T : ℝ} (hT : 0 < T) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ ψ : primitiveCharacters q,
          bilinearProductCutoffMaximum
            ((m0 + M) * (n0 + N)) q ψ.1 sm sn a b) ≤
      1 / Real.pi *
        (∫ t in -T..T,
          perronEnvelope
              (Real.log (2 * (((m0 + M) * (n0 + N) : ℕ) : ℝ))) t *
            ∑ q ∈ Finset.Ioc 0 Q,
              (q : ℝ) / (q.totient : ℝ) *
                ∑ ψ : primitiveCharacters q,
                  ‖∑ m ∈ sm, ∑ n ∈ sn,
                    (a m * natLogTwist m t) *
                      (b n * natLogTwist n t) * ψ.1 (m * n)‖) +
      2 * (((m0 + M) * (n0 + N) : ℕ) : ℝ) * (Q : ℝ) ^ 2 /
          (Real.pi * Real.log (4 / 3 : ℝ) * T) *
        (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
  have hmUpperPos : 0 < m0 + M := by omega
  have hnUpperPos : 0 < n0 + N := by omega
  have hK : 0 < (m0 + M) * (n0 + N) :=
    Nat.mul_pos hmUpperPos hnUpperPos
  have hmPos : ∀ m ∈ sm, 0 < m := by
    intro m hm
    have hmBounds := Finset.mem_Ioc.mp (hsm hm)
    omega
  have hnPos : ∀ n ∈ sn, 0 < n := by
    intro n hn
    have hnBounds := Finset.mem_Ioc.mp (hsn hn)
    omega
  have hprod :
      ∀ m ∈ sm, ∀ n ∈ sn, m * n ≤ (m0 + M) * (n0 + N) := by
    intro m hm n hn
    exact Nat.mul_le_mul
      (Finset.mem_Ioc.mp (hsm hm)).2
      (Finset.mem_Ioc.mp (hsn hn)).2
  exact sum_weighted_bilinearProductCutoffMaximum_le
    hK Q sm sn a b hT hmPos hnPos hprod

theorem sum_weighted_norm_bilinear_natLogTwists_subset_Ioc_le
    (Q m0 M n0 N : ℕ) (sm sn : Finset ℕ)
    (hsm : sm ⊆ Finset.Ioc m0 (m0 + M))
    (hsn : sn ⊆ Finset.Ioc n0 (n0 + N))
    (a b : ℕ → ℂ) (t : ℝ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ psi : primitiveCharacters q,
          ‖∑ m ∈ sm, ∑ n ∈ sn,
            (a m * natLogTwist m t) *
              (b n * natLogTwist n t) * psi.1 (m * n)‖) ≤
      Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2) := by
  simpa only [norm_mul, norm_natLogTwist, mul_one] using
    sum_weighted_norm_bilinear_primitiveTwists_subset_Ioc_le
      Q m0 M n0 N sm sn hsm hsn
        (fun m ↦ a m * natLogTwist m t)
        (fun n ↦ b n * natLogTwist n t)

theorem sum_norm_le_sqrt_card_mul_sqrt_sum_sq
    {α : Type*} (s : Finset α) (a : α → ℂ) :
    (∑ x ∈ s, ‖a x‖) ≤
      Real.sqrt (s.card : ℝ) * Real.sqrt (∑ x ∈ s, ‖a x‖ ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt s
    (fun x ↦ ‖a x‖) (fun _x ↦ (1 : ℝ))
  simpa only [mul_one, one_pow, Finset.sum_const_zero, Finset.sum_const,
    nsmul_eq_mul, mul_comm] using h

theorem sum_norm_le_sqrt_span_mul_sqrt_sum_sq
    {m0 M : ℕ} (s : Finset ℕ)
    (hs : s ⊆ Finset.Ioc m0 (m0 + M)) (a : ℕ → ℂ) :
    (∑ x ∈ s, ‖a x‖) ≤
      Real.sqrt (M : ℝ) * Real.sqrt (∑ x ∈ s, ‖a x‖ ^ 2) := by
  have hcardNat : s.card ≤ M := by
    have h := Finset.card_le_card hs
    simpa only [Nat.card_Ioc, Nat.add_sub_cancel_left] using h
  have hcardReal : (s.card : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hcardNat
  exact (sum_norm_le_sqrt_card_mul_sqrt_sum_sq s a).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcardReal)
      (Real.sqrt_nonneg _))

theorem sq_le_sqrt_add_sq_mul_sqrt_add_sq
    (M N Q : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N) (hQ : 0 ≤ Q) :
    Q ^ 2 ≤ Real.sqrt (M + Q ^ 2) * Real.sqrt (N + Q ^ 2) := by
  have hQM : Q ≤ Real.sqrt (M + Q ^ 2) := by
    rw [Real.le_sqrt hQ (by positivity)]
    linarith
  have hQN : Q ≤ Real.sqrt (N + Q ^ 2) := by
    rw [Real.le_sqrt hQ (by positivity)]
    linarith
  simpa only [pow_two] using
    mul_le_mul hQM hQN hQ (Real.sqrt_nonneg _)

theorem sqrt_mul_sqrt_le_sqrt_product_endpoints
    (m0 M n0 N : ℕ) :
    Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) ≤
      Real.sqrt (((m0 + M) * (n0 + N) : ℕ) : ℝ) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg M)]
  apply Real.sqrt_le_sqrt
  norm_cast
  exact Nat.mul_le_mul (by omega) (by omega)

noncomputable def akbaryHambrookBilinearConstant : ℝ :=
  2 / Real.pi *
    (2 + Real.log (Real.log 2 / Real.log (4 / 3 : ℝ))) /
      Real.log 2

noncomputable def akbaryHambrookPerronTime (P : ℝ) : ℝ :=
  P * Real.sqrt P / Real.log (4 / 3 : ℝ)

theorem akbaryHambrookPerronTime_pos
    {P : ℝ} (hP : 1 ≤ P) :
    0 < akbaryHambrookPerronTime P := by
  unfold akbaryHambrookPerronTime
  positivity

theorem one_le_akbaryHambrookPerronTime_mul_log
    {P : ℝ} (hP : 1 ≤ P) :
    1 ≤ akbaryHambrookPerronTime P * Real.log (2 * P) := by
  have hc : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hsqrt : 1 ≤ Real.sqrt P := Real.one_le_sqrt.mpr hP
  have hscale : 1 ≤ P * Real.sqrt P := by
    simpa using mul_le_mul hP hsqrt (by norm_num : (0 : ℝ) ≤ 1) (by linarith)
  have harg : (4 / 3 : ℝ) ≤ 2 * P := by nlinarith
  have hlog : Real.log (4 / 3 : ℝ) ≤ Real.log (2 * P) :=
    Real.log_le_log (by norm_num) harg
  have hratio : 1 ≤ Real.log (2 * P) / Real.log (4 / 3 : ℝ) :=
    (le_div_iff₀ hc).2 (by simpa using hlog)
  unfold akbaryHambrookPerronTime
  calc
    P * Real.sqrt P / Real.log (4 / 3 : ℝ) * Real.log (2 * P) =
        (P * Real.sqrt P) *
          (Real.log (2 * P) / Real.log (4 / 3 : ℝ)) := by ring
    _ ≥ 1 * 1 := mul_le_mul hscale hratio (by norm_num) (by positivity)
    _ = 1 := one_mul 1

theorem add_log_div_le_of_le
    {A l x : ℝ} (hl : 0 < l) (hlx : l ≤ x)
    (hA : 1 ≤ A + Real.log l) :
    (A + Real.log x) / x ≤ (A + Real.log l) / l := by
  have hx : 0 < x := hl.trans_le hlx
  have hlog : Real.log x - Real.log l ≤ x / l - 1 := by
    rw [← Real.log_div hx.ne' hl.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hx hl)
  have hlog' : l * (Real.log x - Real.log l) ≤ x - l := by
    calc
      l * (Real.log x - Real.log l) ≤ l * (x / l - 1) :=
        mul_le_mul_of_nonneg_left hlog hl.le
      _ = x - l := by field_simp
  have hdelta : 0 ≤ x - l := sub_nonneg.mpr hlx
  have hdelta' : x - l ≤ (x - l) * (A + Real.log l) :=
    le_mul_of_one_le_right hdelta hA
  rw [div_le_div_iff₀ hx hl]
  calc
    (A + Real.log x) * l =
        (A + Real.log l) * l + l * (Real.log x - Real.log l) := by ring
    _ ≤ (A + Real.log l) * l + (x - l) := by gcongr
    _ ≤ (A + Real.log l) * l + (x - l) * (A + Real.log l) := by gcongr
    _ = (A + Real.log l) * x := by ring

theorem one_le_akbaryHambrook_optimized_log_constant :
    1 ≤
      (2 - (3 / 2 : ℝ) * Real.log 2 - Real.log (Real.log (4 / 3 : ℝ))) +
        Real.log (Real.log 2) := by
  have hc : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htwoc : 2 * Real.log (4 / 3 : ℝ) ≤ Real.log 2 := by
    calc
      2 * Real.log (4 / 3 : ℝ) = Real.log ((4 / 3 : ℝ) ^ 2) := by
        rw [Real.log_pow]
        norm_num
      _ ≤ Real.log 2 := Real.log_le_log (by positivity) (by norm_num)
  have hratio : (2 : ℝ) ≤ Real.log 2 / Real.log (4 / 3 : ℝ) := by
    rw [le_div_iff₀ hc]
    exact htwoc
  have hlogratio : Real.log 2 ≤
      Real.log (Real.log 2 / Real.log (4 / 3 : ℝ)) :=
    Real.log_le_log (by norm_num) hratio
  have hl_one : Real.log 2 ≤ 1 := by
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    1 ≤ 2 - (3 / 2 : ℝ) * Real.log 2 + Real.log 2 := by linarith
    _ ≤ 2 - (3 / 2 : ℝ) * Real.log 2 +
        Real.log (Real.log 2 / Real.log (4 / 3 : ℝ)) := by linarith
    _ = (2 - (3 / 2 : ℝ) * Real.log 2 -
          Real.log (Real.log (4 / 3 : ℝ))) +
        Real.log (Real.log 2) := by
      rw [Real.log_div hl.ne' hc.ne']
      ring

theorem akbaryHambrookPerronTime_error_le_bilinearConstant
    {P : ℝ} (hP : 1 ≤ P) :
    2 / Real.pi *
        (Real.log
            (Real.exp 1 * akbaryHambrookPerronTime P *
              Real.log (2 * P)) +
          P * Real.sqrt P /
            (Real.log (4 / 3 : ℝ) * akbaryHambrookPerronTime P)) /
        Real.log (2 * P) ≤
      akbaryHambrookBilinearConstant := by
  let c : ℝ := Real.log (4 / 3 : ℝ)
  let l : ℝ := Real.log 2
  let x : ℝ := Real.log (2 * P)
  let A : ℝ := 2 - (3 / 2 : ℝ) * l - Real.log c
  have hPpos : 0 < P := zero_lt_one.trans_le hP
  have hsqrt : 0 < Real.sqrt P := Real.sqrt_pos.2 hPpos
  have hc : 0 < c := Real.log_pos (by norm_num)
  have hl : 0 < l := Real.log_pos (by norm_num)
  have htwoP : (2 : ℝ) ≤ 2 * P := by nlinarith
  have hx : 0 < x := Real.log_pos (by nlinarith)
  have hlx : l ≤ x := Real.log_le_log (by norm_num) htwoP
  have hlogP : x = l + Real.log P := by
    dsimp only [x, l]
    rw [Real.log_mul (by norm_num) hPpos.ne']
  have hsecond :
      P * Real.sqrt P /
          (c * akbaryHambrookPerronTime P) = 1 := by
    dsimp only [akbaryHambrookPerronTime, c]
    field_simp
  have hlogTime :
      Real.log (akbaryHambrookPerronTime P) =
        Real.log P + Real.log (Real.sqrt P) - Real.log c := by
    rw [akbaryHambrookPerronTime,
      Real.log_div (mul_ne_zero hPpos.ne' hsqrt.ne') hc.ne',
      Real.log_mul hPpos.ne' hsqrt.ne']
  have hlogArg :
      Real.log (Real.exp 1 * akbaryHambrookPerronTime P * x) =
        1 + (3 / 2 : ℝ) * Real.log P - Real.log c + Real.log x := by
    rw [show Real.exp 1 * akbaryHambrookPerronTime P * x =
        Real.exp 1 * (akbaryHambrookPerronTime P * x) by ring,
      Real.log_mul (Real.exp_ne_zero 1)
        (mul_ne_zero (akbaryHambrookPerronTime_pos hP).ne' hx.ne'),
      Real.log_exp,
      Real.log_mul (akbaryHambrookPerronTime_pos hP).ne' hx.ne', hlogTime,
      Real.log_sqrt hPpos.le]
    ring
  have hnorm :
      Real.log (Real.exp 1 * akbaryHambrookPerronTime P * x) +
          P * Real.sqrt P /
            (c * akbaryHambrookPerronTime P) =
        (3 / 2 : ℝ) * x + A + Real.log x := by
    rw [hlogArg, hsecond]
    dsimp only [A]
    rw [hlogP]
    ring
  have hA : 1 ≤ A + Real.log l := by
    simpa only [A, l, c] using one_le_akbaryHambrook_optimized_log_constant
  have hmain : (A + Real.log x) / x ≤ (A + Real.log l) / l :=
    (add_log_div_le_of_le) hl hlx hA
  unfold akbaryHambrookBilinearConstant
  change 2 / Real.pi *
      (Real.log (Real.exp 1 * akbaryHambrookPerronTime P * x) +
        P * Real.sqrt P / (c * akbaryHambrookPerronTime P)) / x ≤ _
  rw [hnorm]
  calc
    2 / Real.pi * ((3 / 2 : ℝ) * x + A + Real.log x) / x =
        2 / Real.pi * ((3 / 2 : ℝ) + (A + Real.log x) / x) := by
      field_simp
      ring
    _ ≤ 2 / Real.pi * ((3 / 2 : ℝ) + (A + Real.log l) / l) := by
      gcongr
    _ = 2 / Real.pi *
        (2 + Real.log (Real.log 2 / Real.log (4 / 3 : ℝ))) /
          Real.log 2 := by
      dsimp only [A, l, c]
      rw [Real.log_div hl.ne' hc.ne']
      field_simp
      ring

theorem perronEnvelope_nonneg (B t : ℝ) :
    0 ≤ perronEnvelope B t := by
  simp only [perronEnvelope]
  split_ifs
  · positivity
  · exact inv_nonneg.mpr (le_max_of_le_left (abs_nonneg t))

theorem integral_perronEnvelope_eq_two_mul_log
    {B T : ℝ} (hB : 0 < B) (hT : 0 < T) (hBT : 1 ≤ T * B) :
    (∫ t in -T..T, perronEnvelope B t) =
      2 * Real.log (Real.exp 1 * T * B) := by
  have hinvT : B⁻¹ ≤ T := (inv_le_iff_one_le_mul₀ hB).2 hBT
  have hcont : Continuous (perronEnvelope B) := continuous_perronEnvelope hB.le
  have hzeroInv : (∫ t in 0..B⁻¹, perronEnvelope B t) = 1 := by
    rw [intervalIntegral.integral_congr (f := perronEnvelope B)
      (g := fun _ ↦ B)]
    · simp [hB.ne']
    · intro t ht
      rw [Set.uIcc_of_le (inv_nonneg.mpr hB.le)] at ht
      rw [perronEnvelope, ite_eq_right hB.ne', abs_of_nonneg ht.1,
        max_eq_right ht.2, inv_inv]
  have hinvTop : (∫ t in B⁻¹..T, perronEnvelope B t) =
      Real.log (T * B) := by
    rw [intervalIntegral.integral_congr (f := perronEnvelope B)
      (g := fun t ↦ t⁻¹)]
    · rw [integral_inv_of_pos (inv_pos.mpr hB) hT]
      congr 1
      field_simp
    · intro t ht
      rw [Set.uIcc_of_le hinvT] at ht
      have ht0 : 0 ≤ t := (inv_pos.mpr hB).le.trans ht.1
      rw [perronEnvelope, ite_eq_right hB.ne', abs_of_nonneg ht0,
        max_eq_left ht.1]
  have hzeroTop : (∫ t in 0..T, perronEnvelope B t) =
      1 + Real.log (T * B) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
      hzeroInv, hinvTop]
  have hneg : (∫ t in -T..0, perronEnvelope B t) =
      ∫ t in 0..T, perronEnvelope B t := by
    calc
      (∫ t in -T..0, perronEnvelope B t) =
          ∫ t in 0..T, perronEnvelope B (-t) := by
            symm
            have h := intervalIntegral.integral_comp_neg
              (a := 0) (b := T) (f := perronEnvelope B)
            rw [neg_zero] at h
            exact h
      _ = ∫ t in 0..T, perronEnvelope B t := by
        apply intervalIntegral.integral_congr
        intro t _ht
        simp [perronEnvelope]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
    hneg, hzeroTop]
  have hTB : T * B ≠ 0 := mul_ne_zero hT.ne' hB.ne'
  rw [show Real.exp 1 * T * B = Real.exp 1 * (T * B) by ring,
    Real.log_mul (Real.exp_ne_zero 1) hTB, Real.log_exp]
  ring

theorem sum_weighted_bilinearProductCutoffMaximum_subset_Ioc_le_preoptimized
    (Q m0 M n0 N : ℕ) (hM : 0 < M) (hN : 0 < N)
    (sm sn : Finset ℕ)
    (hsm : sm ⊆ Finset.Ioc m0 (m0 + M))
    (hsn : sn ⊆ Finset.Ioc n0 (n0 + N))
    (a b : ℕ → ℂ) {T : ℝ} (hT : 0 < T)
    (hregime :
      1 ≤ T * Real.log
        (2 * (((m0 + M) * (n0 + N) : ℕ) : ℝ))) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ psi : primitiveCharacters q,
          bilinearProductCutoffMaximum
            ((m0 + M) * (n0 + N)) q psi.1 sm sn a b) ≤
      (Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2)) *
      (2 / Real.pi * Real.log
          (Real.exp 1 * T *
            Real.log
              (2 * (((m0 + M) * (n0 + N) : ℕ) : ℝ))) +
        2 * (((m0 + M) * (n0 + N) : ℕ) : ℝ) *
            Real.sqrt (((m0 + M) * (n0 + N) : ℕ) : ℝ) /
          (Real.pi * Real.log (4 / 3 : ℝ) * T)) := by
  let K : ℕ := (m0 + M) * (n0 + N)
  let P : ℝ := (K : ℝ)
  let B : ℝ := Real.log (2 * P)
  let D : ℝ := Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
    Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2)
  let EA : ℝ := Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2)
  let EB : ℝ := Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2)
  let G : ℝ := D * EA * EB
  let LA : ℝ := ∑ m ∈ sm, ‖a m‖
  let LB : ℝ := ∑ n ∈ sn, ‖b n‖
  let S : ℝ → ℝ := fun t ↦
    ∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ psi : primitiveCharacters q,
          ‖∑ m ∈ sm, ∑ n ∈ sn,
            (a m * natLogTwist m t) *
              (b n * natLogTwist n t) * psi.1 (m * n)‖
  let I : ℝ := ∫ t in -T..T, perronEnvelope B t * S t
  let L : ℝ := ∑ q ∈ Finset.Ioc 0 Q,
    (q : ℝ) / (q.totient : ℝ) *
      ∑ psi : primitiveCharacters q,
        bilinearProductCutoffMaximum K q psi.1 sm sn a b
  have hK : 0 < K := by
    exact Nat.mul_pos (by omega) (by omega)
  have hP : 1 ≤ P := by
    dsimp only [P]
    exact_mod_cast hK
  have hB : 0 < B := by
    dsimp only [B]
    exact Real.log_pos (by nlinarith)
  have hS : Continuous S := by
    dsimp only [S, natLogTwist]
    fun_prop
  have hphase (t : ℝ) : S t ≤ G := by
    simpa only [S, G, D, EA, EB] using
      sum_weighted_norm_bilinear_natLogTwists_subset_Ioc_le
        Q m0 M n0 N sm sn hsm hsn a b t
  have hI : I ≤ 2 * Real.log (Real.exp 1 * T * B) * G := by
    have hf : IntervalIntegrable (fun t ↦ perronEnvelope B t * S t)
        volume (-T) T :=
      ((continuous_perronEnvelope hB.le).mul hS).intervalIntegrable _ _
    have hg : IntervalIntegrable (fun t ↦ perronEnvelope B t * G)
        volume (-T) T :=
      ((continuous_perronEnvelope hB.le).mul continuous_const).intervalIntegrable _ _
    calc
      I ≤ ∫ t in -T..T, perronEnvelope B t * G := by
        dsimp only [I]
        exact intervalIntegral.integral_mono_on (by linarith) hf hg
          (fun t _ht ↦ mul_le_mul_of_nonneg_left (hphase t)
            (perronEnvelope_nonneg B t))
      _ = (∫ t in -T..T, perronEnvelope B t) * G := by
        rw [intervalIntegral.integral_mul_const]
      _ = 2 * Real.log (Real.exp 1 * T * B) * G := by
        rw [integral_perronEnvelope_eq_two_mul_log hB hT]
        simpa only [B, P, K] using hregime
  have hbase : L ≤
      1 / Real.pi * I +
        2 * P * (Q : ℝ) ^ 2 /
            (Real.pi * Real.log (4 / 3 : ℝ) * T) * LA * LB := by
    simpa only [L, I, S, B, P, K, LA, LB] using
      sum_weighted_bilinearProductCutoffMaximum_subset_Ioc_le
        Q m0 M n0 N hM hN sm sn hsm hsn a b hT
  have hmain : 1 / Real.pi * I ≤
      G * (2 / Real.pi * Real.log (Real.exp 1 * T * B)) := by
    calc
      1 / Real.pi * I ≤
          1 / Real.pi *
            (2 * Real.log (Real.exp 1 * T * B) * G) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
      _ = G * (2 / Real.pi * Real.log (Real.exp 1 * T * B)) := by ring
  have hLA : LA ≤ Real.sqrt (M : ℝ) * EA := by
    simpa only [LA, EA] using
      sum_norm_le_sqrt_span_mul_sqrt_sum_sq sm hsm a
  have hLB : LB ≤ Real.sqrt (N : ℝ) * EB := by
    simpa only [LB, EB] using
      sum_norm_le_sqrt_span_mul_sqrt_sum_sq sn hsn b
  have hQL : (Q : ℝ) ^ 2 ≤ D := by
    simpa only [D] using sq_le_sqrt_add_sq_mul_sqrt_add_sq
      (M : ℝ) (N : ℝ) (Q : ℝ) (by positivity) (by positivity) (by positivity)
  have hspan : Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) ≤ Real.sqrt P := by
    simpa only [P, K] using sqrt_mul_sqrt_le_sqrt_product_endpoints m0 M n0 N
  have hLALB : LA * LB ≤
      Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * EA * EB := by
    calc
      LA * LB ≤ (Real.sqrt (M : ℝ) * EA) *
          (Real.sqrt (N : ℝ) * EB) :=
        mul_le_mul hLA hLB (by positivity) (by positivity)
      _ = Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * EA * EB := by ring
  have hcore : (Q : ℝ) ^ 2 * LA * LB ≤ D * Real.sqrt P * EA * EB := by
    calc
      (Q : ℝ) ^ 2 * LA * LB ≤ D *
          (Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * EA * EB) := by
        calc
          (Q : ℝ) ^ 2 * LA * LB = (Q : ℝ) ^ 2 * (LA * LB) := by ring
          _ ≤ D * (Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * EA * EB) :=
            mul_le_mul hQL hLALB (by positivity) (by positivity)
      _ ≤ D * (Real.sqrt P * EA * EB) := by gcongr
      _ = D * Real.sqrt P * EA * EB := by ring
  have herror :
      2 * P * (Q : ℝ) ^ 2 /
            (Real.pi * Real.log (4 / 3 : ℝ) * T) * LA * LB ≤
        G * (2 * P * Real.sqrt P /
          (Real.pi * Real.log (4 / 3 : ℝ) * T)) := by
    have hc : 0 ≤ 2 * P /
        (Real.pi * Real.log (4 / 3 : ℝ) * T) := by positivity
    calc
      2 * P * (Q : ℝ) ^ 2 /
            (Real.pi * Real.log (4 / 3 : ℝ) * T) * LA * LB =
          (2 * P / (Real.pi * Real.log (4 / 3 : ℝ) * T)) *
            ((Q : ℝ) ^ 2 * LA * LB) := by ring
      _ ≤ (2 * P / (Real.pi * Real.log (4 / 3 : ℝ) * T)) *
          (D * Real.sqrt P * EA * EB) :=
        mul_le_mul_of_nonneg_left hcore hc
      _ = G * (2 * P * Real.sqrt P /
          (Real.pi * Real.log (4 / 3 : ℝ) * T)) := by
        dsimp only [G]
        ring
  change L ≤ G *
    (2 / Real.pi * Real.log (Real.exp 1 * T * B) +
      2 * P * Real.sqrt P /
        (Real.pi * Real.log (4 / 3 : ℝ) * T))
  calc
    L ≤ 1 / Real.pi * I +
        2 * P * (Q : ℝ) ^ 2 /
          (Real.pi * Real.log (4 / 3 : ℝ) * T) * LA * LB := hbase
    _ ≤ G * (2 / Real.pi * Real.log (Real.exp 1 * T * B)) +
        G * (2 * P * Real.sqrt P /
          (Real.pi * Real.log (4 / 3 : ℝ) * T)) := add_le_add hmain herror
    _ = G *
        (2 / Real.pi * Real.log (Real.exp 1 * T * B) +
          2 * P * Real.sqrt P /
            (Real.pi * Real.log (4 / 3 : ℝ) * T)) := by ring

end

section
open scoped ContDiff

theorem akbaryHambrookBilinearConstant_pos : 0 < akbaryHambrookBilinearConstant := by
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogFourThirds : 0 < Real.log (4 / 3 : ℝ) :=
    Real.log_pos (by norm_num)
  have hlogCompare : Real.log (4 / 3 : ℝ) < Real.log 2 :=
    Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num)
  have hratio : 1 < Real.log 2 / Real.log (4 / 3 : ℝ) :=
    (one_lt_div hlogFourThirds).2 hlogCompare
  have hlogRatio : 0 <
      Real.log (Real.log 2 / Real.log (4 / 3 : ℝ)) :=
    Real.log_pos hratio
  unfold akbaryHambrookBilinearConstant
  positivity

theorem sum_weighted_bilinearProductCutoffMaximum_subset_Ioc_le_akbaryHambrookBilinearConstant
    (Q m0 M n0 N : ℕ) (hM : 0 < M) (hN : 0 < N)
    (sm sn : Finset ℕ)
    (hsm : sm ⊆ Finset.Ioc m0 (m0 + M))
    (hsn : sn ⊆ Finset.Ioc n0 (n0 + N))
    (a b : ℕ → ℂ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ psi : primitiveCharacters q,
          bilinearProductCutoffMaximum
            ((m0 + M) * (n0 + N)) q psi.1 sm sn a b) ≤
      akbaryHambrookBilinearConstant *
        Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2) *
        Real.log
          (2 * (((m0 + M) * (n0 + N) : ℕ) : ℝ)) := by
  let K : ℕ := (m0 + M) * (n0 + N)
  let P : ℝ := (K : ℝ)
  let B : ℝ := Real.log (2 * P)
  let T : ℝ := akbaryHambrookPerronTime P
  let G : ℝ := Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
    Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2) *
    Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2) *
    Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2)
  let L : ℝ := ∑ q ∈ Finset.Ioc 0 Q,
    (q : ℝ) / (q.totient : ℝ) *
      ∑ psi : primitiveCharacters q,
        bilinearProductCutoffMaximum K q psi.1 sm sn a b
  have hK : 0 < K := Nat.mul_pos (by omega) (by omega)
  have hP : 1 ≤ P := by
    dsimp only [P]
    exact_mod_cast hK
  have hB : 0 < B := by
    dsimp only [B]
    exact Real.log_pos (by nlinarith)
  have hT : 0 < T :=
    akbaryHambrookPerronTime_pos hP
  have hregime : 1 ≤ T * B :=
    one_le_akbaryHambrookPerronTime_mul_log hP
  have hpre :=
    sum_weighted_bilinearProductCutoffMaximum_subset_Ioc_le_preoptimized
      Q m0 M n0 N hM hN sm sn hsm hsn a b hT hregime
  change L ≤ G *
    (2 / Real.pi * Real.log (Real.exp 1 * T * B) +
      2 * P * Real.sqrt P /
        (Real.pi * Real.log (4 / 3 : ℝ) * T)) at hpre
  have heq := akbaryHambrookPerronTime_error_le_bilinearConstant hP
  change 2 / Real.pi *
      (Real.log (Real.exp 1 * T * B) +
        P * Real.sqrt P / (Real.log (4 / 3 : ℝ) * T)) / B ≤
    akbaryHambrookBilinearConstant at heq
  have hraw := (div_le_iff₀ hB).mp heq
  have hcoefficient :
      2 / Real.pi * Real.log (Real.exp 1 * T * B) +
          2 * P * Real.sqrt P /
            (Real.pi * Real.log (4 / 3 : ℝ) * T) ≤
        akbaryHambrookBilinearConstant * B := by
    calc
      2 / Real.pi * Real.log (Real.exp 1 * T * B) +
          2 * P * Real.sqrt P /
            (Real.pi * Real.log (4 / 3 : ℝ) * T) =
          2 / Real.pi *
            (Real.log (Real.exp 1 * T * B) +
              P * Real.sqrt P /
                (Real.log (4 / 3 : ℝ) * T)) := by ring
      _ ≤ akbaryHambrookBilinearConstant * B := hraw
  have hfinal : L ≤ akbaryHambrookBilinearConstant * G * B := by
    calc
      L ≤ G *
          (2 / Real.pi * Real.log (Real.exp 1 * T * B) +
            2 * P * Real.sqrt P /
              (Real.pi * Real.log (4 / 3 : ℝ) * T)) := hpre
      _ ≤ G * (akbaryHambrookBilinearConstant * B) :=
        mul_le_mul_of_nonneg_left hcoefficient (by positivity)
      _ = akbaryHambrookBilinearConstant * G * B := by ring
  simpa only [L, G, B, P, K, mul_assoc] using hfinal

theorem vaughanProgressionMeanLogPower_le_log_pow_five
    {x : ℕ} (hx : 4 ≤ x) :
    vaughanProgressionMeanLogPower x ≤
      Real.log (x : ℝ) ^ 5 := by
  have hlog := one_le_log_natCast hx
  have hsqrt : Real.sqrt (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) :=
    Real.sqrt_le_self_iff.mpr (Or.inr hlog)
  unfold vaughanProgressionMeanLogPower
  calc
    Real.log (x : ℝ) ^ 4 * Real.sqrt (Real.log (x : ℝ)) ≤
        Real.log (x : ℝ) ^ 4 * Real.log (x : ℝ) :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = Real.log (x : ℝ) ^ 5 := by ring

noncomputable def vaughanTwistedSumThreeLargeDyadicBlock
    (U V : ℝ) (x y q alpha : ℕ)
    (chi : DirichletCharacter ℂ q) : ℂ :=
  bilinearProductCutoffSum y q chi
    (vaughanThirdLargeDyadicIndices U V x alpha)
    (vaughanThirdLargeDyadicRIndices x alpha)
    (fun t ↦ ((vaughanThirdCoefficient U V t : ℝ) : ℂ))
    (fun _ ↦ 1)

theorem vaughanTwistedSumThreeLarge_eq_sum_dyadicBlocks
    {U V : ℝ} (hU : 1 ≤ U) (_hV : 1 ≤ V)
    {x y q : ℕ} (hy : y ≤ x)
    (chi : DirichletCharacter ℂ q) :
    vaughanTwistedSumThreeLarge U V y q chi =
      ∑ alpha ∈ vaughanThirdLargeDyadicExponents U V x,
        vaughanTwistedSumThreeLargeDyadicBlock U V x y q alpha chi := by
  let f : ℕ → ℂ := fun t ↦
    ((vaughanThirdCoefficient U V t : ℝ) : ℂ) * chi t *
      dirichletCharacterIntervalSum 1 (y / t) q chi
  have hsupport : ∀ t ∈ vaughanThirdLargeIndices U V y,
      2 ≤ t ∧ t ≤ ⌊U * V⌋₊ := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htIcc, htU, htUV⟩
    have htOneReal : (1 : ℝ) < t := hU.trans_lt htU
    have htOne : 1 < t := by exact_mod_cast htOneReal
    exact ⟨by omega, Nat.le_floor htUV⟩
  have hactive_of_mem {alpha t : ℕ}
      (ht : t ∈ vaughanThirdLargeIndices U V y)
      (htBlock : t ∈ dyadicBlock alpha) :
      alpha ∈ vaughanThirdLargeDyadicExponents U V x := by
    rcases Finset.mem_filter.mp ht with ⟨htIcc, htU, htUV⟩
    have htTwo := (hsupport t ht).1
    have htFloor := (hsupport t ht).2
    have hlog := (mem_dyadicBlock_iff_log_pred_eq htTwo).mp htBlock
    have hpredLe : t - 1 ≤ ⌊U * V⌋₊ := by omega
    have hlogLe : Nat.log 2 (t - 1) ≤ Nat.log 2 ⌊U * V⌋₊ :=
      Nat.log_mono_right hpredLe
    have halphaRange : alpha ∈ dyadicExponentRange ⌊U * V⌋₊ := by
      rw [dyadicExponentRange, Finset.mem_range]
      rw [hlog] at hlogLe
      exact Nat.lt_succ_of_le hlogLe
    have htBlockBounds := Finset.mem_Ioc.mp htBlock
    have htUpper : t ≤ 2 * 2 ^ alpha := by
      simpa only [pow_succ, Nat.succ_eq_add_one, Nat.mul_comm] using
        htBlockBounds.2
    have hMltTReal : ((2 ^ alpha : ℕ) : ℝ) < t := by
      exact_mod_cast htBlockBounds.1
    have htUpperReal : (t : ℝ) ≤ 2 * (2 ^ alpha : ℕ) := by
      exact_mod_cast htUpper
    rw [vaughanThirdLargeDyadicExponents, Finset.mem_filter]
    refine ⟨halphaRange, ?_⟩
    dsimp only
    refine ⟨by linarith, hMltTReal.le.trans htUV, ?_⟩
    exact htBlockBounds.1.trans_le ((Finset.mem_Icc.mp htIcc).2.trans hy)
  have hactiveSubset :
      vaughanThirdLargeDyadicExponents U V x ⊆
        dyadicExponentRange ⌊U * V⌋₊ := by
    intro alpha halpha
    exact (Finset.mem_filter.mp
      (by simpa only [vaughanThirdLargeDyadicExponents] using halpha)).1
  have hblock_eq (alpha : ℕ) :
      (∑ t ∈ (vaughanThirdLargeIndices U V y).filter
          (fun t ↦ t ∈ dyadicBlock alpha), f t) =
        vaughanTwistedSumThreeLargeDyadicBlock U V x y q alpha chi := by
    let M := 2 ^ alpha
    let sm := vaughanThirdLargeDyadicIndices U V x alpha
    let sy := (vaughanThirdLargeIndices U V y).filter
      (fun t ↦ t ∈ dyadicBlock alpha)
    let sn := vaughanThirdLargeDyadicRIndices x alpha
    have hsySubset : sy ⊆ sm := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htLarge, htBlock⟩
      rcases Finset.mem_filter.mp htLarge with ⟨htIcc, htCutoffs⟩
      change t ∈ vaughanThirdLargeIndices U V x ∩ dyadicBlock alpha
      rw [Finset.mem_inter]
      refine ⟨Finset.mem_filter.mpr ⟨?_, htCutoffs⟩, htBlock⟩
      exact Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp htIcc).1, (Finset.mem_Icc.mp htIcc).2.trans hy⟩
    have hinner (t : ℕ) (ht : t ∈ sm) :
        sn.filter (fun r ↦ t * r ≤ y) = Finset.Icc 1 (y / t) := by
      rcases Finset.mem_inter.mp
        (by simpa only [sm, vaughanThirdLargeDyadicIndices] using ht) with
        ⟨htLarge, htBlock⟩
      have htPos : 0 < t := (Finset.mem_Icc.mp
        (Finset.mem_filter.mp htLarge).1).1
      have hMPos : 0 < M := by
        dsimp only [M]
        positivity
      have hMltT : M < t := (Finset.mem_Ioc.mp
        (by simpa only [M, dyadicBlock] using htBlock)).1
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc, sn,
        vaughanThirdLargeDyadicRIndices]
      constructor
      · rintro ⟨⟨hrPos, _hrX⟩, htr⟩
        refine ⟨hrPos, ?_⟩
        exact (Nat.le_div_iff_mul_le htPos).mpr
          (by simpa only [Nat.mul_comm] using htr)
      · rintro ⟨hrPos, hry⟩
        have htr : t * r ≤ y := by
          simpa only [Nat.mul_comm] using
            (Nat.le_div_iff_mul_le htPos).mp hry
        have hMr : M * r ≤ x := by
          calc
            M * r ≤ t * r := Nat.mul_le_mul_right r hMltT.le
            _ ≤ y := htr
            _ ≤ x := hy
        refine ⟨⟨hrPos, ?_⟩, htr⟩
        exact (Nat.le_div_iff_mul_le hMPos).mpr
          (by simpa only [M, Nat.mul_comm] using hMr)
    have hsumInner (t : ℕ) (ht : t ∈ sm) :
        (∑ r ∈ sn.filter (fun r ↦ t * r ≤ y),
          ((vaughanThirdCoefficient U V t : ℝ) : ℂ) * 1 * chi (t * r)) =
          f t := by
      rw [hinner t ht]
      simp only [f, dirichletCharacterIntervalSum, mul_one, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _hr
      rw [map_mul]
      ring
    have hsumSubset :
        (∑ t ∈ sm, f t) = ∑ t ∈ sy, f t := by
      symm
      apply Finset.sum_subset hsySubset
      intro t htSm htNotSy
      rcases Finset.mem_inter.mp
        (by simpa only [sm, vaughanThirdLargeDyadicIndices] using htSm) with
        ⟨htLarge, htBlock⟩
      have htNotLarge : t ∉ vaughanThirdLargeIndices U V y := by
        intro htLargeY
        exact htNotSy (Finset.mem_filter.mpr ⟨htLargeY, htBlock⟩)
      have hyt : y < t := by
        by_contra hnot
        apply htNotLarge
        rcases Finset.mem_filter.mp htLarge with ⟨htIcc, htCutoffs⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp htIcc).1, Nat.le_of_not_gt hnot⟩, htCutoffs⟩
      simp only [f, dirichletCharacterIntervalSum, Nat.div_eq_of_lt hyt]
      simp
    symm
    calc
      vaughanTwistedSumThreeLargeDyadicBlock U V x y q alpha chi =
          ∑ t ∈ sm, ∑ r ∈ sn.filter (fun r ↦ t * r ≤ y),
            ((vaughanThirdCoefficient U V t : ℝ) : ℂ) * 1 * chi (t * r) := by
        rfl
      _ = ∑ t ∈ sm, f t := by
        apply Finset.sum_congr rfl
        intro t ht
        exact hsumInner t ht
      _ = ∑ t ∈ sy, f t := hsumSubset
      _ = ∑ t ∈ (vaughanThirdLargeIndices U V y).filter
          (fun t ↦ t ∈ dyadicBlock alpha), f t := rfl
  change (∑ t ∈ vaughanThirdLargeIndices U V y, f t) = _
  calc
    (∑ t ∈ vaughanThirdLargeIndices U V y, f t) =
        ∑ alpha ∈ dyadicExponentRange ⌊U * V⌋₊,
          ∑ t ∈ (vaughanThirdLargeIndices U V y).filter
            (fun t ↦ t ∈ dyadicBlock alpha), f t :=
      sum_eq_sum_dyadicBlocks (vaughanThirdLargeIndices U V y) hsupport f
    _ = ∑ alpha ∈ vaughanThirdLargeDyadicExponents U V x,
        ∑ t ∈ (vaughanThirdLargeIndices U V y).filter
          (fun t ↦ t ∈ dyadicBlock alpha), f t := by
      symm
      apply Finset.sum_subset hactiveSubset
      intro alpha halphaRange halphaNotActive
      apply Finset.sum_eq_zero
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htLarge, htBlock⟩
      exact False.elim (halphaNotActive (hactive_of_mem htLarge htBlock))
    _ = ∑ alpha ∈ vaughanThirdLargeDyadicExponents U V x,
        vaughanTwistedSumThreeLargeDyadicBlock U V x y q alpha chi := by
      apply Finset.sum_congr rfl
      intro alpha _halpha
      exact hblock_eq alpha

noncomputable def vaughanThirdLargeDyadicBlockMaximum
    (U V : ℝ) (x q alpha : ℕ)
    (chi : DirichletCharacter ℂ q) : ℝ :=
  let M := 2 ^ alpha
  let R := x / M
  bilinearProductCutoffMaximum ((M + M) * R) q chi
    (vaughanThirdLargeDyadicIndices U V x alpha)
    (vaughanThirdLargeDyadicRIndices x alpha)
    (fun t ↦ ((vaughanThirdCoefficient U V t : ℝ) : ℂ))
    (fun _ ↦ 1)

theorem norm_vaughanTwistedSumThreeLargeDyadicBlock_le_maximum
    {U V : ℝ} {x y q alpha : ℕ}
    (halpha : alpha ∈ vaughanThirdLargeDyadicExponents U V x)
    (hy : y ∈ Finset.Icc 1 x)
    (chi : DirichletCharacter ℂ q) :
    ‖vaughanTwistedSumThreeLargeDyadicBlock U V x y q alpha chi‖ ≤
      vaughanThirdLargeDyadicBlockMaximum U V x q alpha chi := by
  have hMlt : 2 ^ alpha < x := by
    rcases Finset.mem_filter.mp halpha with ⟨_halphaRange, halphaBounds⟩
    dsimp only at halphaBounds
    exact halphaBounds.2.2
  have hyCap : y ∈
      Finset.Icc 1 ((2 ^ alpha + 2 ^ alpha) * (x / 2 ^ alpha)) :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hy).1,
      (Finset.mem_Icc.mp hy).2.trans
        (le_two_mul_pow_two_mul_div_of_pow_two_lt hMlt)⟩
  simpa only [vaughanTwistedSumThreeLargeDyadicBlock,
      vaughanThirdLargeDyadicBlockMaximum] using
    norm_bilinearProductCutoffSum_le_maximum
      ((2 ^ alpha + 2 ^ alpha) * (x / 2 ^ alpha)) q chi
      (vaughanThirdLargeDyadicIndices U V x alpha)
      (vaughanThirdLargeDyadicRIndices x alpha)
      (fun t ↦ ((vaughanThirdCoefficient U V t : ℝ) : ℂ))
      (fun _ ↦ (1 : ℂ)) hyCap

theorem vaughanTwistedSumThreeLargeEndpointMaximum_le_sum_dyadicBlockMaximum
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    {x q : ℕ} (hx : 1 ≤ x)
    (chi : DirichletCharacter ℂ q) :
    vaughanTwistedSumThreeLargeEndpointMaximum U V x q chi ≤
      ∑ alpha ∈ vaughanThirdLargeDyadicExponents U V x,
        vaughanThirdLargeDyadicBlockMaximum U V x q alpha chi := by
  rw [vaughanTwistedSumThreeLargeEndpointMaximum, dite_eq_left hx]
  apply Finset.sup'_le
  intro y hy
  rw [vaughanTwistedSumThreeLarge_eq_sum_dyadicBlocks
    hU hV (Finset.mem_Icc.mp hy).2 chi]
  calc
    ‖∑ alpha ∈ vaughanThirdLargeDyadicExponents U V x,
        vaughanTwistedSumThreeLargeDyadicBlock U V x y q alpha chi‖ ≤
        ∑ alpha ∈ vaughanThirdLargeDyadicExponents U V x,
          ‖vaughanTwistedSumThreeLargeDyadicBlock U V x y q alpha chi‖ :=
      norm_sum_le _ _
    _ ≤ ∑ alpha ∈ vaughanThirdLargeDyadicExponents U V x,
        vaughanThirdLargeDyadicBlockMaximum U V x q alpha chi := by
      apply Finset.sum_le_sum
      intro alpha halpha
      exact norm_vaughanTwistedSumThreeLargeDyadicBlock_le_maximum
        halpha hy chi

noncomputable def vaughanTwistedSumFourDyadicBlock
    (U V : ℝ) (x y q alpha : ℕ)
    (chi : DirichletCharacter ℂ q) : ℂ :=
  -bilinearProductCutoffSum y q chi
    (vaughanFourthDyadicMIndices U V x alpha)
    (vaughanFourthDyadicKIndices V x alpha)
    (fun m ↦ ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ))
    (fun k ↦ ((vaughanFourthCoefficient V k : ℝ) : ℂ))

theorem vaughanTwistedSumFour_eq_sum_dyadicBlocks
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    {x y q : ℕ} (hy : y ≤ x)
    (chi : DirichletCharacter ℂ q) :
    vaughanTwistedSumFour U V y q chi =
      ∑ alpha ∈ vaughanFourthDyadicExponents U V x,
        vaughanTwistedSumFourDyadicBlock U V x y q alpha chi := by
  let source : Finset ℕ :=
    (Finset.Icc 1 y).filter (fun m : ℕ ↦ U < (m : ℝ))
  let s : Finset ℕ :=
    (Finset.Icc 1 y).filter (fun m : ℕ ↦
      U < (m : ℝ) ∧ (m : ℝ) ≤ (x : ℝ) / V)
  let f : ℕ → ℕ → ℂ := fun m k ↦
    ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
      ((vaughanFourthCoefficient V k : ℝ) : ℂ) * chi (m * k)
  let g : ℕ → ℂ := fun m ↦
    ∑ k ∈ (Finset.Icc 1 (y / m)).filter
      (fun k : ℕ ↦ V < (k : ℝ)), f m k
  have hVpos : 0 < V := zero_lt_one.trans_le hV
  have hs_eq :
      s = source.filter (fun m : ℕ ↦ (m : ℝ) ≤ (x : ℝ) / V) := by
    ext m
    simp only [s, source, Finset.mem_filter]
    tauto
  have hsource : (∑ m ∈ source, g m) = ∑ m ∈ s, g m := by
    rw [hs_eq]
    symm
    apply Finset.sum_filter_of_ne
    intro m hm hgm
    by_contra hmCap
    have hmPos : 0 < m := (Finset.mem_Icc.mp
      (Finset.mem_filter.mp (by simpa only [source] using hm)).1).1
    have hzero : g m = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkIcc, hkV⟩
      have hmk : m * k ≤ y := by
        simpa only [Nat.mul_comm] using
          (Nat.le_div_iff_mul_le hmPos).mp (Finset.mem_Icc.mp hkIcc).2
      have hmkReal : ((m * k : ℕ) : ℝ) ≤ (x : ℝ) := by
        exact_mod_cast hmk.trans hy
      have hmV : (m : ℝ) * V < ((m * k : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        exact mul_lt_mul_of_pos_left hkV (Nat.cast_pos.mpr hmPos)
      have hmLt : (m : ℝ) < (x : ℝ) / V :=
        (lt_div_iff₀ hVpos).2 (hmV.trans_le hmkReal)
      exact False.elim (hmCap hmLt.le)
    exact hgm hzero
  have hsupport : ∀ m ∈ s,
      2 ≤ m ∧ m ≤ ⌊(x : ℝ) / V⌋₊ := by
    intro m hm
    rcases Finset.mem_filter.mp (by simpa only [s] using hm) with
      ⟨hmIcc, hmU, hmCap⟩
    have hmOneReal : (1 : ℝ) < m := hU.trans_lt hmU
    have hmOne : 1 < m := by exact_mod_cast hmOneReal
    exact ⟨by omega, Nat.le_floor hmCap⟩
  have hactive_of_mem {alpha m : ℕ}
      (hm : m ∈ s) (hmBlock : m ∈ dyadicBlock alpha) :
      alpha ∈ vaughanFourthDyadicExponents U V x := by
    rcases Finset.mem_filter.mp (by simpa only [s] using hm) with
      ⟨_hmIcc, hmU, hmCap⟩
    have hmTwo := (hsupport m hm).1
    have hmFloor := (hsupport m hm).2
    have hlog := (mem_dyadicBlock_iff_log_pred_eq hmTwo).mp hmBlock
    have hpredLe : m - 1 ≤ ⌊(x : ℝ) / V⌋₊ := by omega
    have hlogLe :
        Nat.log 2 (m - 1) ≤ Nat.log 2 ⌊(x : ℝ) / V⌋₊ :=
      Nat.log_mono_right hpredLe
    have halphaRange :
        alpha ∈ dyadicExponentRange ⌊(x : ℝ) / V⌋₊ := by
      rw [dyadicExponentRange, Finset.mem_range]
      rw [hlog] at hlogLe
      exact Nat.lt_succ_of_le hlogLe
    have hmBlockBounds := Finset.mem_Ioc.mp hmBlock
    have hmUpper : m ≤ 2 * 2 ^ alpha := by
      simpa only [dyadicBlock, pow_succ, Nat.succ_eq_add_one,
        Nat.mul_comm] using hmBlockBounds.2
    have hMltMReal : ((2 ^ alpha : ℕ) : ℝ) < m := by
      exact_mod_cast hmBlockBounds.1
    have hmUpperReal : (m : ℝ) ≤ 2 * (2 ^ alpha : ℕ) := by
      exact_mod_cast hmUpper
    rw [vaughanFourthDyadicExponents, Finset.mem_filter]
    refine ⟨halphaRange, ?_⟩
    dsimp only
    exact ⟨by linarith, hMltMReal.trans_le hmCap⟩
  have hactiveSubset :
      vaughanFourthDyadicExponents U V x ⊆
        dyadicExponentRange ⌊(x : ℝ) / V⌋₊ := by
    intro alpha halpha
    exact (Finset.mem_filter.mp
      (by simpa only [vaughanFourthDyadicExponents] using halpha)).1
  have hblock_eq (alpha : ℕ) :
      -(∑ m ∈ s.filter (fun m ↦ m ∈ dyadicBlock alpha), g m) =
        vaughanTwistedSumFourDyadicBlock U V x y q alpha chi := by
    let M : ℕ := 2 ^ alpha
    let sm := vaughanFourthDyadicMIndices U V x alpha
    let sy := s.filter (fun m ↦ m ∈ dyadicBlock alpha)
    let sn := vaughanFourthDyadicKIndices V x alpha
    have hsySubset : sy ⊆ sm := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmS, hmBlock⟩
      rcases Finset.mem_filter.mp (by simpa only [s] using hmS) with
        ⟨_hmIcc, hmCuts⟩
      exact Finset.mem_filter.mpr ⟨hmBlock, hmCuts⟩
    have hinner (m : ℕ) (hm : m ∈ sm) :
        sn.filter (fun k ↦ m * k ≤ y) =
          (Finset.Icc 1 (y / m)).filter (fun k : ℕ ↦ V < (k : ℝ)) := by
      rcases Finset.mem_filter.mp
        (by simpa only [sm, vaughanFourthDyadicMIndices] using hm) with
        ⟨hmBlock, _hmCuts⟩
      have hMltM : M < m := (Finset.mem_Ioc.mp
        (by simpa only [M, dyadicBlock] using hmBlock)).1
      have hmPos : 0 < m := by
        have hMPos : 0 < M := by
          dsimp only [M]
          positivity
        exact hMPos.trans hMltM
      have hMPos : 0 < M := by
        dsimp only [M]
        positivity
      ext k
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc,
        sn, vaughanFourthDyadicKIndices]
      constructor
      · rintro ⟨⟨⟨hkPos, _hkX⟩, hkV⟩, hmk⟩
        refine ⟨⟨hkPos, ?_⟩, hkV⟩
        exact (Nat.le_div_iff_mul_le hmPos).mpr
          (by simpa only [Nat.mul_comm] using hmk)
      · rintro ⟨⟨hkPos, hky⟩, hkV⟩
        have hmk : m * k ≤ y := by
          simpa only [Nat.mul_comm] using
            (Nat.le_div_iff_mul_le hmPos).mp hky
        have hMk : M * k ≤ x := by
          calc
            M * k ≤ m * k := Nat.mul_le_mul_right k hMltM.le
            _ ≤ y := hmk
            _ ≤ x := hy
        refine ⟨⟨⟨hkPos, ?_⟩, hkV⟩, hmk⟩
        exact (Nat.le_div_iff_mul_le hMPos).mpr
          (by simpa only [M, Nat.mul_comm] using hMk)
    have hsumInner (m : ℕ) (hm : m ∈ sm) :
        (∑ k ∈ sn.filter (fun k ↦ m * k ≤ y), f m k) = g m := by
      rw [hinner m hm]
    have hsumSubset : (∑ m ∈ sm, g m) = ∑ m ∈ sy, g m := by
      symm
      apply Finset.sum_subset hsySubset
      intro m hmSm hmNotSy
      rcases Finset.mem_filter.mp
        (by simpa only [sm, vaughanFourthDyadicMIndices] using hmSm) with
        ⟨hmBlock, hmCuts⟩
      have hmNotS : m ∉ s := by
        intro hmS
        exact hmNotSy (Finset.mem_filter.mpr ⟨hmS, hmBlock⟩)
      have hym : y < m := by
        by_contra hnot
        apply hmNotS
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr
            ⟨by
              have hMPos : 0 < (2 ^ alpha : ℕ) := by positivity
              exact hMPos.trans (Finset.mem_Ioc.mp
                (by simpa only [dyadicBlock] using hmBlock)).1,
              Nat.le_of_not_gt hnot⟩,
            hmCuts⟩
      simp only [g, Nat.div_eq_of_lt hym]
      simp
    symm
    calc
      vaughanTwistedSumFourDyadicBlock U V x y q alpha chi =
          -(∑ m ∈ sm, ∑ k ∈ sn.filter (fun k ↦ m * k ≤ y), f m k) := by
        rfl
      _ = -(∑ m ∈ sm, g m) := by
        apply congrArg Neg.neg
        apply Finset.sum_congr rfl
        intro m hm
        exact hsumInner m hm
      _ = -(∑ m ∈ sy, g m) := congrArg Neg.neg hsumSubset
      _ = -(∑ m ∈ s.filter (fun m ↦ m ∈ dyadicBlock alpha), g m) := rfl
  rw [vaughanTwistedSumFour_eq_nestedFactorSum]
  change -(∑ m ∈ source, g m) = _
  rw [hsource]
  calc
    -(∑ m ∈ s, g m) =
        ∑ alpha ∈ dyadicExponentRange ⌊(x : ℝ) / V⌋₊,
          -(∑ m ∈ s.filter (fun m ↦ m ∈ dyadicBlock alpha), g m) := by
      rw [sum_eq_sum_dyadicBlocks s hsupport g]
      rw [← Finset.sum_neg_distrib]
    _ = ∑ alpha ∈ vaughanFourthDyadicExponents U V x,
        -(∑ m ∈ s.filter (fun m ↦ m ∈ dyadicBlock alpha), g m) := by
      symm
      apply Finset.sum_subset hactiveSubset
      intro alpha halphaRange halphaNotActive
      apply neg_eq_zero.mpr
      apply Finset.sum_eq_zero
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmS, hmBlock⟩
      exact False.elim (halphaNotActive (hactive_of_mem hmS hmBlock))
    _ = ∑ alpha ∈ vaughanFourthDyadicExponents U V x,
        vaughanTwistedSumFourDyadicBlock U V x y q alpha chi := by
      apply Finset.sum_congr rfl
      intro alpha _halpha
      exact hblock_eq alpha

noncomputable def vaughanFourthDyadicBlockMaximum
    (U V : ℝ) (x q alpha : ℕ)
    (chi : DirichletCharacter ℂ q) : ℝ :=
  let M := 2 ^ alpha
  let R := x / M
  bilinearProductCutoffMaximum ((M + M) * R) q chi
    (vaughanFourthDyadicMIndices U V x alpha)
    (vaughanFourthDyadicKIndices V x alpha)
    (fun m ↦ ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ))
    (fun k ↦ ((vaughanFourthCoefficient V k : ℝ) : ℂ))

theorem norm_vaughanTwistedSumFourDyadicBlock_le_maximum
    {U V : ℝ} {x y q alpha : ℕ}
    (hV : 1 ≤ V)
    (halpha : alpha ∈ vaughanFourthDyadicExponents U V x)
    (hy : y ∈ Finset.Icc 1 x)
    (chi : DirichletCharacter ℂ q) :
    ‖vaughanTwistedSumFourDyadicBlock U V x y q alpha chi‖ ≤
      vaughanFourthDyadicBlockMaximum U V x q alpha chi := by
  have hMltReal : ((2 ^ alpha : ℕ) : ℝ) < (x : ℝ) := by
    rcases Finset.mem_filter.mp halpha with ⟨_halphaRange, halphaBounds⟩
    dsimp only at halphaBounds
    have hVpos : 0 < V := lt_of_lt_of_le zero_lt_one hV
    calc
      ((2 ^ alpha : ℕ) : ℝ) < (x : ℝ) / V := halphaBounds.2
      _ ≤ (x : ℝ) := by
        rw [div_le_iff₀ hVpos]
        nlinarith
  have hMlt : 2 ^ alpha < x := by exact_mod_cast hMltReal
  have hyCap : y ∈
      Finset.Icc 1 ((2 ^ alpha + 2 ^ alpha) * (x / 2 ^ alpha)) :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hy).1,
      (Finset.mem_Icc.mp hy).2.trans
        (le_two_mul_pow_two_mul_div_of_pow_two_lt hMlt)⟩
  simpa only [vaughanTwistedSumFourDyadicBlock,
      vaughanFourthDyadicBlockMaximum, norm_neg] using
    norm_bilinearProductCutoffSum_le_maximum
      ((2 ^ alpha + 2 ^ alpha) * (x / 2 ^ alpha)) q chi
      (vaughanFourthDyadicMIndices U V x alpha)
      (vaughanFourthDyadicKIndices V x alpha)
      (fun m ↦ ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ))
      (fun k ↦ ((vaughanFourthCoefficient V k : ℝ) : ℂ)) hyCap

theorem vaughanTwistedSumFourEndpointMaximum_le_sum_dyadicBlockMaximum
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    {x q : ℕ} (hx : 1 ≤ x)
    (chi : DirichletCharacter ℂ q) :
    vaughanTwistedSumFourEndpointMaximum U V x q chi ≤
      ∑ alpha ∈ vaughanFourthDyadicExponents U V x,
        vaughanFourthDyadicBlockMaximum U V x q alpha chi := by
  rw [vaughanTwistedSumFourEndpointMaximum, dite_eq_left hx]
  apply Finset.sup'_le
  intro y hy
  rw [vaughanTwistedSumFour_eq_sum_dyadicBlocks
    hU hV (Finset.mem_Icc.mp hy).2 chi]
  calc
    ‖∑ alpha ∈ vaughanFourthDyadicExponents U V x,
        vaughanTwistedSumFourDyadicBlock U V x y q alpha chi‖ ≤
        ∑ alpha ∈ vaughanFourthDyadicExponents U V x,
          ‖vaughanTwistedSumFourDyadicBlock U V x y q alpha chi‖ :=
      norm_sum_le _ _
    _ ≤ ∑ alpha ∈ vaughanFourthDyadicExponents U V x,
        vaughanFourthDyadicBlockMaximum U V x q alpha chi := by
      apply Finset.sum_le_sum
      intro alpha halpha
      exact norm_vaughanTwistedSumFourDyadicBlock_le_maximum
        hV halpha hy chi

noncomputable def vaughanFourthBlockConstant (A : ℝ) : ℝ :=
  2 * Real.sqrt 2 * Real.sqrt A * akbaryHambrookBilinearConstant / Real.sqrt 3

theorem sum_weighted_vaughanFourthDyadicBlockMaximum_le_of_psi
    {A U V : ℝ} {x Q alpha : ℕ}
    (hA : 0 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    (_hx : 1 ≤ x) (_hU : 1 ≤ U) (hV : 1 ≤ V)
    (halpha : alpha ∈ vaughanFourthDyadicExponents U V x) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : primitiveCharacters q,
          vaughanFourthDyadicBlockMaximum U V x q alpha chi) ≤
      vaughanFourthBlockConstant A *
        ((x : ℝ) +
          (Q : ℝ) * Real.sqrt ((x : ℝ) * (2 ^ alpha : ℕ)) +
          (Q : ℝ) * (x : ℝ) /
            Real.sqrt ((2 ^ alpha : ℕ) : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
        Real.sqrt (Real.log (2 * ((2 ^ alpha : ℕ) : ℝ))) *
        Real.log (Real.exp 3 * V) * Real.log (4 * (x : ℝ)) := by
  classical
  let M : ℕ := 2 ^ alpha
  let R : ℕ := x / M
  have hM : 0 < M := by positivity
  have hMReal : 0 < (M : ℝ) := by exact_mod_cast hM
  rcases Finset.mem_filter.mp halpha with
    ⟨_halphaRange, _hMlower, hMupper⟩
  change (M : ℝ) < (x : ℝ) / V at hMupper
  have hVpos : 0 < V := zero_lt_one.trans_le hV
  have hQuotientLeX : (x : ℝ) / V ≤ (x : ℝ) := by
    apply (div_le_iff₀ hVpos).2
    nlinarith [show (0 : ℝ) ≤ (x : ℝ) by positivity]
  have hMltReal : (M : ℝ) < (x : ℝ) := hMupper.trans_le hQuotientLeX
  have hMlt : M < x := by exact_mod_cast hMltReal
  have hR : 0 < R := Nat.div_pos hMlt.le hM
  have hsm : vaughanFourthDyadicMIndices U V x alpha ⊆
      Finset.Ioc M (M + M) := by
    intro m hm
    have hmBlock := (Finset.mem_filter.mp hm).1
    rw [dyadicBlock, Finset.mem_Ioc] at hmBlock
    rw [Finset.mem_Ioc]
    constructor
    · simpa only [M] using hmBlock.1
    · calc
        m ≤ 2 ^ (alpha + 1) := hmBlock.2
        _ = M + M := by
          rw [pow_succ]
          dsimp only [M]
          omega
  have hsn : vaughanFourthDyadicKIndices V x alpha ⊆
      Finset.Ioc 0 (0 + R) := by
    intro k hk
    have hkIoc := (Finset.mem_filter.mp hk).1
    rw [Finset.mem_Ioc]
    constructor
    · exact (Finset.mem_Ioc.mp hkIoc).1
    · simpa only [vaughanFourthDyadicKIndices, R, M, zero_add] using
        (Finset.mem_Ioc.mp hkIoc).2
  have hblock :=
    sum_weighted_bilinearProductCutoffMaximum_subset_Ioc_le_akbaryHambrookBilinearConstant
      Q M M 0 R hM hR
      (vaughanFourthDyadicMIndices U V x alpha)
      (vaughanFourthDyadicKIndices V x alpha)
      hsm hsn
      (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ))
      (fun k ↦ (vaughanFourthCoefficient V k : ℂ))
  have hraw :
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanFourthDyadicBlockMaximum U V x q alpha chi) ≤
        akbaryHambrookBilinearConstant *
          Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
          Real.sqrt ((R : ℝ) + (Q : ℝ) ^ 2) *
          Real.sqrt (∑ m ∈ vaughanFourthDyadicMIndices U V x alpha,
            ‖(ArithmeticFunction.vonMangoldt m : ℂ)‖ ^ 2) *
          Real.sqrt (∑ k ∈ vaughanFourthDyadicKIndices V x alpha,
            ‖(vaughanFourthCoefficient V k : ℂ)‖ ^ 2) *
          Real.log (2 * (((M + M) * R : ℕ) : ℝ)) := by
    simpa only [vaughanFourthDyadicBlockMaximum, M, R, zero_add] using hblock
  have hmEnergy :=
    sqrt_sum_norm_sq_vonMangoldt_vaughanFourthDyadic_le_of_psi
      (A := A) (U := U) (V := V) hA hpsi x alpha
  have hkEnergy :=
    sqrt_sum_norm_sq_vaughanFourthCoefficient_dyadic_le
      (V := V) (x := x) (alpha := alpha) hV
  have hMRNat : M * R ≤ x := by
    simpa only [R, Nat.mul_comm] using Nat.div_mul_le_self x M
  have hMR : (M : ℝ) * (R : ℝ) ≤ (x : ℝ) := by exact_mod_cast hMRNat
  have hcap :
      2 * ((((M + M) * R : ℕ) : ℝ)) ≤ 4 * (x : ℝ) := by
    norm_num only [Nat.cast_mul, Nat.cast_add]
    nlinarith
  have hlogCap :
      Real.log (2 * ((((M + M) * R : ℕ) : ℝ))) ≤
        Real.log (4 * (x : ℝ)) :=
    Real.log_le_log (by positivity) hcap
  have hRle : (R : ℝ) ≤ (x : ℝ) / (M : ℝ) := by
    simpa only [R] using
      (Nat.cast_div_le (α := ℝ) (m := x) (n := M))
  have hsqrtR : Real.sqrt (R : ℝ) ≤
      Real.sqrt ((x : ℝ) / (M : ℝ)) := Real.sqrt_le_sqrt hRle
  have hsqrtAddM :
      Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) ≤
        Real.sqrt (M : ℝ) + (Q : ℝ) := by
    simpa only [← Real.sqrt_eq_rpow, Real.sqrt_sq (Nat.cast_nonneg Q)] using
      Real.rpow_add_le_add_rpow (Nat.cast_nonneg M) (sq_nonneg (Q : ℝ))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hsqrtAddR :
      Real.sqrt ((R : ℝ) + (Q : ℝ) ^ 2) ≤
        Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ) := by
    refine le_trans ?_ (gap186AddLeAdd hsqrtR le_rfl)
    simpa only [← Real.sqrt_eq_rpow, Real.sqrt_sq (Nat.cast_nonneg Q)] using
      Real.rpow_add_le_add_rpow (Nat.cast_nonneg R) (sq_nonneg (Q : ℝ))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hLogM : 0 ≤ Real.log (2 * (M : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * M by omega))
  have hLogV : 0 ≤ Real.log (Real.exp 3 * V) := by
    apply Real.log_nonneg
    have hExp : 1 ≤ Real.exp (3 : ℝ) :=
      (Real.one_le_exp_iff).2 (by norm_num)
    nlinarith [mul_pos (Real.exp_pos 3) hVpos]
  have hLogX : 0 ≤ Real.log (4 * (x : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4 * x by omega))
  have hLogK : 0 ≤
      Real.log (2 * ((((M + M) * R : ℕ) : ℝ))) :=
    Real.log_nonneg (by
      have hKpos : 0 < (M + M) * R := Nat.mul_pos (by omega) hR
      exact_mod_cast (show 1 ≤ 2 * ((M + M) * R) by omega))
  have hstage :
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanFourthDyadicBlockMaximum U V x q alpha chi) ≤
        akbaryHambrookBilinearConstant *
          (Real.sqrt (M : ℝ) + (Q : ℝ)) *
          (Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ)) *
          (Real.sqrt 2 * Real.sqrt A * Real.sqrt (M : ℝ) *
            Real.sqrt (Real.log (2 * (M : ℝ)))) *
          (2 / Real.sqrt 3 *
            Real.sqrt ((x : ℝ) / (M : ℝ)) *
            Real.log (Real.exp 3 * V)) *
          Real.log (4 * (x : ℝ)) := by
    calc
      _ ≤ akbaryHambrookBilinearConstant *
          Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
          Real.sqrt ((R : ℝ) + (Q : ℝ) ^ 2) *
          (Real.sqrt 2 * Real.sqrt A * Real.sqrt (M : ℝ) *
            Real.sqrt (Real.log (2 * (M : ℝ)))) *
          (2 / Real.sqrt 3 *
            Real.sqrt ((x : ℝ) / (M : ℝ)) *
            Real.log (Real.exp 3 * V)) *
          Real.log (2 * ((((M + M) * R : ℕ) : ℝ))) := by
        exact hraw.trans (by
          gcongr
          all_goals positivity [akbaryHambrookBilinearConstant_pos])
      _ ≤ _ := by
        gcongr <;> positivity [akbaryHambrookBilinearConstant_pos]
  have hscalar :
      (Real.sqrt (M : ℝ) + (Q : ℝ)) *
          (Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ)) *
          Real.sqrt (M : ℝ) * Real.sqrt ((x : ℝ) / (M : ℝ)) =
        (x : ℝ) +
          (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
          (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ) := by
    rw [Real.sqrt_div (Nat.cast_nonneg x), Real.sqrt_mul (Nat.cast_nonneg x)]
    field_simp [Real.sqrt_ne_zero'.2 hMReal]
    ring_nf
    rw [Real.sq_sqrt (Nat.cast_nonneg x)]
  calc
    _ ≤ akbaryHambrookBilinearConstant *
        (Real.sqrt (M : ℝ) + (Q : ℝ)) *
        (Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ)) *
        (Real.sqrt 2 * Real.sqrt A * Real.sqrt (M : ℝ) *
          Real.sqrt (Real.log (2 * (M : ℝ)))) *
        (2 / Real.sqrt 3 *
          Real.sqrt ((x : ℝ) / (M : ℝ)) *
          Real.log (Real.exp 3 * V)) *
        Real.log (4 * (x : ℝ)) := hstage
    _ = vaughanFourthBlockConstant A *
        ((x : ℝ) +
          (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
          (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
        Real.sqrt (Real.log (2 * (M : ℝ))) *
        Real.log (Real.exp 3 * V) * Real.log (4 * (x : ℝ)) := by
      rw [← hscalar]
      unfold vaughanFourthBlockConstant
      ring
    _ = _ := by rfl

theorem sum_weightedPrimitiveVaughanTwistedSumFourEndpointMaximum_le_sum_dyadicBlockMaximum
    {U V : ℝ} {x Q : ℕ}
    (hx : 1 ≤ x) (hU : 1 ≤ U) (hV : 1 ≤ V) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : primitiveCharacters q,
          vaughanTwistedSumFourEndpointMaximum U V x q chi.1) ≤
      ∑ alpha ∈ vaughanFourthDyadicExponents U V x,
        ∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : primitiveCharacters q,
              vaughanFourthDyadicBlockMaximum U V x q alpha chi.1 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun chi _ ↦
    vaughanTwistedSumFourEndpointMaximum_le_sum_dyadicBlockMaximum
      hU hV hx chi.1) (by positivity)

theorem sum_weightedPrimitiveVaughanTwistedSumFourEndpointMaximum_le_of_psi
    {A U V : ℝ} {x Q : ℕ}
    (hA : 0 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    (hx : 1 ≤ x) (hU : 1 ≤ U) (hV : 1 ≤ V) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : primitiveCharacters q,
          vaughanTwistedSumFourEndpointMaximum U V x q chi.1) ≤
      vaughanFourthBlockConstant A / Real.log 2 *
        ((x : ℝ) + (Q : ℝ) * (x : ℝ) / Real.sqrt V +
          Real.sqrt 2 * (Q : ℝ) * (x : ℝ) / Real.sqrt U +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
        (vaughanFourthScaleLog V x * Real.sqrt (vaughanFourthScaleLog V x)) *
        Real.log (Real.exp 3 * V) * Real.log (4 * (x : ℝ)) := by
  classical
  let scales := vaughanFourthDyadicExponents U V x
  let B : ℝ := (x : ℝ) + (Q : ℝ) * (x : ℝ) / Real.sqrt V +
    Real.sqrt 2 * (Q : ℝ) * (x : ℝ) / Real.sqrt U +
    (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)
  let L : ℝ := vaughanFourthScaleLog V x
  let Vlog : ℝ := Real.log (Real.exp 3 * V)
  let Xlog : ℝ := Real.log (4 * (x : ℝ))
  let C : ℝ := vaughanFourthBlockConstant A * B * Real.sqrt L * Vlog * Xlog
  have hxReal : 0 < (x : ℝ) := by exact_mod_cast hx
  have hxOneReal : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  have hVpos : 0 < V := zero_lt_one.trans_le hV
  have hLnonneg : 0 ≤ L :=
    vaughanFourthScaleLog_nonneg V x
  have hVlogPos : 0 < Vlog := by
    dsimp only [Vlog]
    apply Real.log_pos
    have hExp : 1 < Real.exp (3 : ℝ) := (Real.one_lt_exp_iff).2 (by norm_num)
    nlinarith [mul_pos (Real.exp_pos 3) hVpos]
  have hXlogPos : 0 < Xlog := by
    dsimp only [Xlog]
    exact Real.log_pos (by nlinarith [hxOneReal])
  have hBnonneg : 0 ≤ B := by
    dsimp only [B]
    positivity
  have hConstantNonneg : 0 ≤ vaughanFourthBlockConstant A := by
    unfold vaughanFourthBlockConstant
    positivity [akbaryHambrookBilinearConstant_pos]
  have hCnonneg : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hbridge :=
    sum_weightedPrimitiveVaughanTwistedSumFourEndpointMaximum_le_sum_dyadicBlockMaximum
      (U := U) (V := V) (x := x) (Q := Q) hx hU hV
  have hsum :
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanTwistedSumFourEndpointMaximum U V x q chi.1) ≤
        ∑ _alpha ∈ scales, C := by
    apply hbridge.trans
    apply Finset.sum_le_sum
    intro alpha halpha
    let M : ℕ := 2 ^ alpha
    have hMpos : 0 < M := by positivity
    have hMreal : 0 < (M : ℝ) := by exact_mod_cast hMpos
    rcases Finset.mem_filter.mp halpha with
      ⟨_halphaRange, hMlower, hMupper⟩
    change U / 2 < (M : ℝ) at hMlower
    change (M : ℝ) < (x : ℝ) / V at hMupper
    have hRoot :
        Real.sqrt ((x : ℝ) * (M : ℝ)) ≤
          (x : ℝ) / Real.sqrt V := by
      have hroot' : Real.sqrt ((x : ℝ) * (M : ℝ)) ≤
          Real.sqrt ((x : ℝ) * ((x : ℝ) / V)) := by
        apply Real.sqrt_le_sqrt
        exact mul_le_mul_of_nonneg_left hMupper.le hxReal.le
      have heq : Real.sqrt ((x : ℝ) * ((x : ℝ) / V)) =
          (x : ℝ) / Real.sqrt V := by
        rw [Real.sqrt_mul hxReal.le, Real.sqrt_div hxReal.le]
        rw [← mul_div_assoc, Real.mul_self_sqrt hxReal.le]
      rwa [heq] at hroot'
    have hUtwoM : U ≤ 2 * (M : ℝ) := by linarith
    have hsqrtUle : Real.sqrt U ≤ Real.sqrt 2 * Real.sqrt (M : ℝ) := by
      calc
        Real.sqrt U ≤ Real.sqrt (2 * (M : ℝ)) :=
          Real.sqrt_le_sqrt hUtwoM
        _ = Real.sqrt 2 * Real.sqrt (M : ℝ) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hsqrtUpos : 0 < Real.sqrt U := Real.sqrt_pos.2 hUpos
    have hsqrtMpos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 hMreal
    have hInv : 1 / Real.sqrt (M : ℝ) ≤
        Real.sqrt 2 / Real.sqrt U := by
      apply (div_le_div_iff₀ hsqrtMpos hsqrtUpos).2
      simpa only [one_mul] using hsqrtUle
    have hRootTerm :
        (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) ≤
          (Q : ℝ) * (x : ℝ) / Real.sqrt V := by
      calc
        _ ≤ (Q : ℝ) * ((x : ℝ) / Real.sqrt V) :=
          mul_le_mul_of_nonneg_left hRoot (Nat.cast_nonneg Q)
        _ = _ := by ring
    have hInvTerm :
        (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) ≤
          Real.sqrt 2 * (Q : ℝ) * (x : ℝ) / Real.sqrt U := by
      calc
        _ = ((Q : ℝ) * (x : ℝ)) * (1 / Real.sqrt (M : ℝ)) := by ring
        _ ≤ ((Q : ℝ) * (x : ℝ)) *
            (Real.sqrt 2 / Real.sqrt U) :=
          mul_le_mul_of_nonneg_left hInv (by positivity)
        _ = _ := by ring
    have hBlockLe :
        (x : ℝ) +
            (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
            (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
            (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ) ≤ B := by
      dsimp only [B]
      linarith
    have hLog : Real.log (2 * (M : ℝ)) ≤ L := by
      have hArg : 2 * (M : ℝ) ≤ 2 * (x : ℝ) / V := by
        calc
          2 * (M : ℝ) ≤ 2 * ((x : ℝ) / V) :=
            mul_le_mul_of_nonneg_left hMupper.le (by norm_num)
          _ = 2 * (x : ℝ) / V := by ring
      have hRaw := Real.log_le_log (by positivity) hArg
      dsimp only [L, vaughanFourthScaleLog]
      exact hRaw.trans (le_max_right _ _)
    have hSqrtLog : Real.sqrt (Real.log (2 * (M : ℝ))) ≤
        Real.sqrt L := Real.sqrt_le_sqrt hLog
    have hBlockNonneg : 0 ≤
        (x : ℝ) +
          (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
          (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ) := by positivity
    have hBlock :=
      sum_weighted_vaughanFourthDyadicBlockMaximum_le_of_psi
        (A := A) (U := U) (V := V) (x := x) (Q := Q) (alpha := alpha)
        hA hpsi hx hU hV halpha
    apply hBlock.trans
    dsimp only [C]
    calc
      vaughanFourthBlockConstant A *
          ((x : ℝ) +
            (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
            (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
            (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
          Real.sqrt (Real.log (2 * (M : ℝ))) * Vlog * Xlog ≤
          vaughanFourthBlockConstant A * B *
            Real.sqrt (Real.log (2 * (M : ℝ))) * Vlog * Xlog := by
        gcongr
      _ ≤ vaughanFourthBlockConstant A * B * Real.sqrt L * Vlog * Xlog := by
        gcongr
  have hcard := card_vaughanFourthDyadicExponents_le_scaleLog
    (U := U) hV x
  change ((scales.card : ℕ) : ℝ) ≤ L / Real.log 2 at hcard
  calc
    _ ≤ ∑ _alpha ∈ scales, C := hsum
    _ = (scales.card : ℝ) * C := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (L / Real.log 2) * C :=
      mul_le_mul_of_nonneg_right hcard hCnonneg
    _ = vaughanFourthBlockConstant A / Real.log 2 * B *
        (L * Real.sqrt L) * Vlog * Xlog := by ring
    _ = _ := by rfl

theorem sum_weighted_vaughanThirdLargeDyadicBlockMaximum_le
    {U V : ℝ} {x Q alpha : ℕ}
    (_hx : 1 ≤ x) (_hU : 1 ≤ U) (_hV : 1 ≤ V)
    (halpha : alpha ∈ vaughanThirdLargeDyadicExponents U V x) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : primitiveCharacters q,
          vaughanThirdLargeDyadicBlockMaximum U V x q alpha chi) ≤
      akbaryHambrookBilinearConstant *
        ((x : ℝ) +
          (Q : ℝ) * Real.sqrt ((x : ℝ) * (2 ^ alpha : ℕ)) +
          (Q : ℝ) * (x : ℝ) /
            Real.sqrt ((2 ^ alpha : ℕ) : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
        Real.log (2 * ((2 ^ alpha : ℕ) : ℝ)) *
        Real.log (4 * (x : ℝ)) := by
  classical
  let M : ℕ := 2 ^ alpha
  let R : ℕ := x / M
  have hM : 0 < M := by positivity
  have hMlt : M < x := by
    rcases Finset.mem_filter.mp halpha with ⟨_halphaRange, halphaBounds⟩
    dsimp only [M] at halphaBounds
    exact halphaBounds.2.2
  have hR : 0 < R := Nat.div_pos hMlt.le hM
  have hsm : vaughanThirdLargeDyadicIndices U V x alpha ⊆
      Finset.Ioc M (M + M) := by
    intro t ht
    have htBlock := (Finset.mem_inter.mp ht).2
    rw [dyadicBlock, Finset.mem_Ioc] at htBlock
    rw [Finset.mem_Ioc]
    constructor
    · simpa only [M] using htBlock.1
    · calc
        t ≤ 2 ^ (alpha + 1) := htBlock.2
        _ = M + M := by
          rw [pow_succ]
          dsimp only [M]
          omega
  have hsn : vaughanThirdLargeDyadicRIndices x alpha ⊆
      Finset.Ioc 0 (0 + R) := by
    intro r hr
    rw [vaughanThirdLargeDyadicRIndices, Finset.mem_Icc] at hr
    rw [Finset.mem_Ioc]
    constructor
    · omega
    · simpa only [R, M, zero_add] using hr.2
  have hblock :=
    sum_weighted_bilinearProductCutoffMaximum_subset_Ioc_le_akbaryHambrookBilinearConstant
      Q M M 0 R hM hR
      (vaughanThirdLargeDyadicIndices U V x alpha)
      (vaughanThirdLargeDyadicRIndices x alpha)
      hsm hsn
      (fun t ↦ ((vaughanThirdCoefficient U V t : ℝ) : ℂ))
      (fun _ ↦ (1 : ℂ))
  have hcardR : (vaughanThirdLargeDyadicRIndices x alpha).card = R := by
    rw [vaughanThirdLargeDyadicRIndices, Nat.card_Icc]
    simp [R, M]
  have hraw :
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanThirdLargeDyadicBlockMaximum U V x q alpha chi) ≤
        akbaryHambrookBilinearConstant *
          Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
          Real.sqrt ((R : ℝ) + (Q : ℝ) ^ 2) *
          Real.sqrt (∑ t ∈ vaughanThirdLargeDyadicIndices U V x alpha,
            ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ)‖ ^ 2) *
          Real.sqrt (R : ℝ) *
          Real.log (2 * (((M + M) * R : ℕ) : ℝ)) := by
    simpa only [vaughanThirdLargeDyadicBlockMaximum, M, R, zero_add,
      norm_one, one_pow, Finset.sum_const, hcardR, Nat.cast_id,
      nsmul_eq_mul, mul_one] using hblock
  have henergy :=
    sqrt_sum_norm_sq_vaughanThirdCoefficient_dyadic_le U V x alpha
  have henergy' :
      Real.sqrt (∑ t ∈ vaughanThirdLargeDyadicIndices U V x alpha,
        ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ)‖ ^ 2) ≤
        Real.sqrt (M : ℝ) * Real.log (2 * (M : ℝ)) := by
    simpa only [M] using henergy
  have hMRNat : M * R ≤ x := by
    simpa only [R, Nat.mul_comm] using Nat.div_mul_le_self x M
  have hMR : (M : ℝ) * (R : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast hMRNat
  have hcap :
      2 * ((((M + M) * R : ℕ) : ℝ)) ≤ 4 * (x : ℝ) := by
    norm_num only [Nat.cast_mul, Nat.cast_add]
    nlinarith
  have hlogCap :
      Real.log (2 * ((((M + M) * R : ℕ) : ℝ))) ≤
        Real.log (4 * (x : ℝ)) := by
    exact Real.log_le_log (by positivity) hcap
  have hRle : (R : ℝ) ≤ (x : ℝ) / (M : ℝ) := by
    simpa only [R] using
      (Nat.cast_div_le (α := ℝ) (m := x) (n := M))
  have hsqrtR : Real.sqrt (R : ℝ) ≤
      Real.sqrt ((x : ℝ) / (M : ℝ)) := Real.sqrt_le_sqrt hRle
  have hsqrtAddM :
      Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) ≤
        Real.sqrt (M : ℝ) + (Q : ℝ) := by
    simpa only [← Real.sqrt_eq_rpow, Real.sqrt_sq (Nat.cast_nonneg Q)] using
      Real.rpow_add_le_add_rpow (Nat.cast_nonneg M) (sq_nonneg (Q : ℝ))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hsqrtAddR :
      Real.sqrt ((R : ℝ) + (Q : ℝ) ^ 2) ≤
        Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ) := by
    refine le_trans ?_ (gap186AddLeAdd hsqrtR le_rfl)
    simpa only [← Real.sqrt_eq_rpow, Real.sqrt_sq (Nat.cast_nonneg Q)] using
      Real.rpow_add_le_add_rpow (Nat.cast_nonneg R) (sq_nonneg (Q : ℝ))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hlogM : 0 ≤ Real.log (2 * (M : ℝ)) :=
    Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ 2 * M by omega))
  have hlogX : 0 ≤ Real.log (4 * (x : ℝ)) :=
    Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ 4 * x by omega))
  have hlogK : 0 ≤
      Real.log (2 * ((((M + M) * R : ℕ) : ℝ))) :=
    Real.log_nonneg (by
      have hKpos : 0 < (M + M) * R := Nat.mul_pos (by omega) hR
      exact_mod_cast (show 1 ≤ 2 * ((M + M) * R) by omega))
  have hstage :
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanThirdLargeDyadicBlockMaximum U V x q alpha chi) ≤
        akbaryHambrookBilinearConstant *
          (Real.sqrt (M : ℝ) + (Q : ℝ)) *
          (Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ)) *
          Real.sqrt (M : ℝ) *
          Real.sqrt ((x : ℝ) / (M : ℝ)) *
          Real.log (2 * (M : ℝ)) * Real.log (4 * (x : ℝ)) := by
    calc
      _ ≤ akbaryHambrookBilinearConstant *
          Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
          Real.sqrt ((R : ℝ) + (Q : ℝ) ^ 2) *
          (Real.sqrt (M : ℝ) * Real.log (2 * (M : ℝ))) *
          Real.sqrt (R : ℝ) *
          Real.log (2 * ((((M + M) * R : ℕ) : ℝ))) := by
        exact hraw.trans (by
          gcongr
          positivity [akbaryHambrookBilinearConstant_pos])
      _ ≤ akbaryHambrookBilinearConstant *
          (Real.sqrt (M : ℝ) + (Q : ℝ)) *
          (Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ)) *
          (Real.sqrt (M : ℝ) * Real.log (2 * (M : ℝ))) *
          Real.sqrt ((x : ℝ) / (M : ℝ)) *
          Real.log (4 * (x : ℝ)) := by
        gcongr <;> positivity [akbaryHambrookBilinearConstant_pos]
      _ = akbaryHambrookBilinearConstant *
          (Real.sqrt (M : ℝ) + (Q : ℝ)) *
          (Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ)) *
          Real.sqrt (M : ℝ) *
          Real.sqrt ((x : ℝ) / (M : ℝ)) *
          Real.log (2 * (M : ℝ)) * Real.log (4 * (x : ℝ)) := by ring
  have hmReal : 0 < (M : ℝ) := by exact_mod_cast hM
  have hscalar :
      (Real.sqrt (M : ℝ) + (Q : ℝ)) *
          (Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ)) *
          Real.sqrt (M : ℝ) * Real.sqrt ((x : ℝ) / (M : ℝ)) =
        (x : ℝ) +
          (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
          (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ) := by
    rw [Real.sqrt_div (Nat.cast_nonneg x), Real.sqrt_mul (Nat.cast_nonneg x)]
    field_simp [Real.sqrt_ne_zero'.2 hmReal]
    ring_nf
    rw [Real.sq_sqrt (Nat.cast_nonneg x)]
  calc
    _ ≤ akbaryHambrookBilinearConstant *
        ((x : ℝ) +
          (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
          (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
        Real.log (2 * (M : ℝ)) * Real.log (4 * (x : ℝ)) := by
      rw [← hscalar]
      simpa only [mul_assoc] using hstage
    _ = _ := by rfl

theorem sum_weightedPrimitiveVaughanTwistedSumThreeLargeEndpointMaximum_le_sum_dyadicBlockMaximum
    {U V : ℝ} {x Q : ℕ}
    (hx : 1 ≤ x) (hU : 1 ≤ U) (hV : 1 ≤ V) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : primitiveCharacters q,
          vaughanTwistedSumThreeLargeEndpointMaximum U V x q chi.1) ≤
      ∑ alpha ∈ vaughanThirdLargeDyadicExponents U V x,
        ∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : primitiveCharacters q,
              vaughanThirdLargeDyadicBlockMaximum U V x q alpha chi.1 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun chi _ ↦
    vaughanTwistedSumThreeLargeEndpointMaximum_le_sum_dyadicBlockMaximum
      hU hV hx chi.1) (by positivity)

theorem sum_weightedPrimitiveVaughanTwistedSumThreeLargeEndpointMaximum_le
    {U V : ℝ} {x Q : ℕ}
    (hx : 1 ≤ x) (hU : 1 ≤ U) (hV : 1 ≤ V) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : primitiveCharacters q,
          vaughanTwistedSumThreeLargeEndpointMaximum U V x q chi.1) ≤
      akbaryHambrookBilinearConstant / Real.log 2 *
        ((x : ℝ) +
          (Q : ℝ) * Real.sqrt ((x : ℝ) * U * V) +
          Real.sqrt 2 * (Q : ℝ) * (x : ℝ) / Real.sqrt U +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
        (Real.log (2 * U * V)) ^ 2 * Real.log (4 * (x : ℝ)) := by
  classical
  let scales := vaughanThirdLargeDyadicExponents U V x
  let A : ℝ := (x : ℝ) +
    (Q : ℝ) * Real.sqrt ((x : ℝ) * U * V) +
    Real.sqrt 2 * (Q : ℝ) * (x : ℝ) / Real.sqrt U +
    (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)
  let L : ℝ := Real.log (2 * U * V)
  let Xlog : ℝ := Real.log (4 * (x : ℝ))
  let C : ℝ := akbaryHambrookBilinearConstant * A * L * Xlog
  have hxReal : 0 < (x : ℝ) := by exact_mod_cast hx
  have hxOne : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  have hVpos : 0 < V := zero_lt_one.trans_le hV
  have hLpos : 0 < L := by
    dsimp only [L]
    apply Real.log_pos
    nlinarith [mul_pos hUpos hVpos]
  have hXlogPos : 0 < Xlog := by
    dsimp only [Xlog]
    exact Real.log_pos (by nlinarith)
  have hAnonneg : 0 ≤ A := by
    dsimp only [A]
    positivity
  have hCnonneg : 0 ≤ C := by
    dsimp only [C]
    positivity [akbaryHambrookBilinearConstant_pos]
  have hbridge :=
    sum_weightedPrimitiveVaughanTwistedSumThreeLargeEndpointMaximum_le_sum_dyadicBlockMaximum
      (U := U) (V := V) (x := x) (Q := Q) hx hU hV
  have hsum :
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanTwistedSumThreeLargeEndpointMaximum U V x q chi.1) ≤
        ∑ _alpha ∈ scales, C := by
    apply hbridge.trans
    apply Finset.sum_le_sum
    intro alpha halpha
    let M : ℕ := 2 ^ alpha
    have hMpos : 0 < M := by positivity
    have hmReal : 0 < (M : ℝ) := by exact_mod_cast hMpos
    rcases Finset.mem_filter.mp halpha with
      ⟨_halphaRange, hMlower, hMupper, _hMx⟩
    change U / 2 < (M : ℝ) at hMlower
    change (M : ℝ) ≤ U * V at hMupper
    have hroot :
        Real.sqrt ((x : ℝ) * (M : ℝ)) ≤
          Real.sqrt ((x : ℝ) * U * V) := by
      apply Real.sqrt_le_sqrt
      calc
        (x : ℝ) * (M : ℝ) ≤ (x : ℝ) * (U * V) :=
          mul_le_mul_of_nonneg_left hMupper hxReal.le
        _ = (x : ℝ) * U * V := by ring
    have hUtwoM : U ≤ 2 * (M : ℝ) := by linarith
    have hsqrtUle : Real.sqrt U ≤ Real.sqrt 2 * Real.sqrt (M : ℝ) := by
      calc
        Real.sqrt U ≤ Real.sqrt (2 * (M : ℝ)) :=
          Real.sqrt_le_sqrt hUtwoM
        _ = Real.sqrt 2 * Real.sqrt (M : ℝ) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hsqrtUpos : 0 < Real.sqrt U := Real.sqrt_pos.2 hUpos
    have hsqrtMpos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 hmReal
    have hinv : 1 / Real.sqrt (M : ℝ) ≤
        Real.sqrt 2 / Real.sqrt U := by
      apply (div_le_div_iff₀ hsqrtMpos hsqrtUpos).2
      simpa only [one_mul] using hsqrtUle
    have hrootTerm :
        (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) ≤
          (Q : ℝ) * Real.sqrt ((x : ℝ) * U * V) :=
      mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg Q)
    have hinvTerm :
        (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) ≤
          Real.sqrt 2 * (Q : ℝ) * (x : ℝ) / Real.sqrt U := by
      calc
        (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) =
            ((Q : ℝ) * (x : ℝ)) *
              (1 / Real.sqrt (M : ℝ)) := by ring
        _ ≤ ((Q : ℝ) * (x : ℝ)) *
            (Real.sqrt 2 / Real.sqrt U) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = Real.sqrt 2 * (Q : ℝ) * (x : ℝ) / Real.sqrt U := by ring
    have hAblock :
        (x : ℝ) +
            (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
            (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
            (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ) ≤ A := by
      dsimp only [A]
      linarith
    have hlog : Real.log (2 * (M : ℝ)) ≤ L := by
      dsimp only [L]
      apply Real.log_le_log (by positivity)
      nlinarith
    have hAblockNonneg : 0 ≤
        (x : ℝ) +
          (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
          (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ) := by positivity
    have hlogMNonneg : 0 ≤ Real.log (2 * (M : ℝ)) :=
      Real.log_nonneg (by
        exact_mod_cast (show 1 ≤ 2 * M by omega))
    calc
      _ ≤ akbaryHambrookBilinearConstant *
          ((x : ℝ) +
            (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
            (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
            (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
          Real.log (2 * (M : ℝ)) * Xlog := by
        simpa only [scales, M, Xlog] using
          (sum_weighted_vaughanThirdLargeDyadicBlockMaximum_le
            (U := U) (V := V) (x := x) (Q := Q) (alpha := alpha)
            hx hU hV halpha)
      _ ≤ C := by
        dsimp only [C]
        calc
          _ ≤ akbaryHambrookBilinearConstant * A * Real.log (2 * (M : ℝ)) * Xlog := by
            apply mul_le_mul_of_nonneg_right _ hXlogPos.le
            apply mul_le_mul_of_nonneg_right _ hlogMNonneg
            exact mul_le_mul_of_nonneg_left hAblock
              akbaryHambrookBilinearConstant_pos.le
          _ ≤ akbaryHambrookBilinearConstant * A * L * Xlog := by
            apply mul_le_mul_of_nonneg_right _ hXlogPos.le
            exact mul_le_mul_of_nonneg_left hlog
              (mul_nonneg akbaryHambrookBilinearConstant_pos.le hAnonneg)
  have hcard := card_vaughanThirdLargeDyadicExponents_le_log hU hV x
  change ((scales.card : ℕ) : ℝ) ≤ L / Real.log 2 at hcard
  calc
    _ ≤ ∑ _alpha ∈ scales, C := hsum
    _ = (scales.card : ℝ) * C := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (L / Real.log 2) * C :=
      mul_le_mul_of_nonneg_right hcard hCnonneg
    _ = akbaryHambrookBilinearConstant / Real.log 2 * A * L ^ 2 * Xlog := by ring
    _ = _ := by rfl

theorem primitiveRawMeanValueCumulative_nat_eq_weightedRawEndpointMaximum
    (x Q : ℕ) :
    primitiveRawMeanValueCumulative x Q =
      ∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            primitiveRawEndpointMaximum x q chi := by
  rw [primitiveRawMeanValueCumulative_nat]
  change (∑ q ∈ Finset.Icc 0 Q, primitiveRawMeanValueWeight x q) =
    ∑ q ∈ Finset.Ioc 0 Q, primitiveRawMeanValueWeight x q
  symm
  apply Finset.sum_subset
  · intro q hq
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le q, (Finset.mem_Ioc.mp hq).2⟩
  · intro q hqIcc hqNotIoc
    have hqZero : q = 0 := by
      rcases Finset.mem_Icc.mp hqIcc with ⟨_hqNonneg, hqQ⟩
      by_contra hqNe
      exact hqNotIoc (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hqNe, hqQ⟩)
    subst q
    exact primitiveRawMeanValueWeight_zero x

theorem primitiveRawMeanValueCumulative_nat_le_psi_mul_sq
    (x Q : ℕ) :
    primitiveRawMeanValueCumulative x Q ≤
      Chebyshev.psi x * (Q : ℝ) ^ 2 := by
  rw [primitiveRawMeanValueCumulative_nat_eq_weightedRawEndpointMaximum]
  have hpsi : 0 ≤ Chebyshev.psi x := Chebyshev.psi_nonneg x
  calc
    (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            primitiveRawEndpointMaximum x q chi) ≤
        ∑ q ∈ Finset.Ioc 0 Q, (q : ℝ) * Chebyshev.psi x := by
      apply Finset.sum_le_sum
      intro q hq
      have hqpos : 0 < q := (Finset.mem_Ioc.mp hq).1
      have hphi : 0 < (q.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hqpos
      have hmass :
          (∑ chi : primitiveCharacters q,
              primitiveRawEndpointMaximum x q chi) ≤
            (q.totient : ℝ) * Chebyshev.psi x := by
        calc
          (∑ chi : primitiveCharacters q,
              primitiveRawEndpointMaximum x q chi) ≤
              ∑ _chi : primitiveCharacters q, Chebyshev.psi x := by
            apply Finset.sum_le_sum
            intro chi _hchi
            exact primitiveRawEndpointMaximum_le_psi x q chi
          _ = (Fintype.card (primitiveCharacters q) : ℝ) *
              Chebyshev.psi x := by simp
          _ ≤ (q.totient : ℝ) * Chebyshev.psi x := by
            apply mul_le_mul_of_nonneg_right _ hpsi
            exact_mod_cast card_primitiveCharacters_le_totient hqpos
      calc
        (q : ℝ) / (q.totient : ℝ) *
            (∑ chi : primitiveCharacters q,
              primitiveRawEndpointMaximum x q chi) ≤
            (q : ℝ) / (q.totient : ℝ) *
              ((q.totient : ℝ) * Chebyshev.psi x) := by
          exact mul_le_mul_of_nonneg_left hmass (by positivity)
        _ = (q : ℝ) * Chebyshev.psi x := by field_simp
    _ ≤ ∑ _q ∈ Finset.Ioc 0 Q,
        (Q : ℝ) * Chebyshev.psi x := by
      apply Finset.sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_right _ hpsi
      exact_mod_cast (Finset.mem_Ioc.mp hq).2
    _ = Chebyshev.psi x * (Q : ℝ) ^ 2 := by
      simp [Nat.card_Ioc]
      ring

noncomputable def vaughanPrimitiveMeanMajorant
    (A U V : ℝ) (x Q : ℕ) : ℝ :=
  A * U * (Q : ℝ) ^ 2 +
    ((x : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * V) *
      (Real.log ((x : ℝ) * V)) ^ 2 +
    ((x : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * U) *
      (Real.log ((x : ℝ) * U)) ^ 2 +
    akbaryHambrookBilinearConstant / Real.log 2 *
      ((x : ℝ) + (Q : ℝ) * Real.sqrt ((x : ℝ) * U * V) +
        Real.sqrt 2 * (Q : ℝ) * (x : ℝ) / Real.sqrt U +
        (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
      (Real.log (2 * U * V)) ^ 2 * Real.log (4 * (x : ℝ)) +
    vaughanFourthBlockConstant A / Real.log 2 *
      ((x : ℝ) + (Q : ℝ) * (x : ℝ) / Real.sqrt V +
        Real.sqrt 2 * (Q : ℝ) * (x : ℝ) / Real.sqrt U +
        (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
      (vaughanFourthScaleLog V x * Real.sqrt (vaughanFourthScaleLog V x)) *
      Real.log (Real.exp 3 * V) * Real.log (4 * (x : ℝ))

theorem one_le_siegelWalfiszConductorCutoff
    {D : ℝ} (hD : 0 < D) {x : ℕ} (hx : 4 ≤ x) :
    1 ≤ siegelWalfiszConductorCutoff D x := by
  unfold siegelWalfiszConductorCutoff
  exact (Nat.one_le_floor_iff _).2
    (Real.one_le_rpow (one_le_log_natCast hx) hD.le)

theorem vaughanPrimitiveMeanElementaryCorrection_le_abelEnvelope
    (x Q : ℕ) (Q1 : ℝ) (hx : 4 ≤ x)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ))
    (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ (Q : ℝ)) :
    (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 ≤
      vaughanPrimitiveMeanAbelEnvelope x Q1 Q *
        vaughanProgressionMeanLogPower x := by
  have hxone : (1 : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast (show 1 ≤ x by omega)
  have hxpos : (0 : ℝ) < (x : ℝ) := zero_lt_one.trans_le hxone
  have hQone : (1 : ℝ) ≤ (Q : ℝ) := hQ1.trans hQ
  have hQnonneg : (0 : ℝ) ≤ (Q : ℝ) := zero_le_one.trans hQone
  have hsqrt_le_x : Real.sqrt (x : ℝ) ≤ (x : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact hxpos.le
    · nlinarith
  have hQleX : (Q : ℝ) ≤ (x : ℝ) := hQsqrt.trans hsqrt_le_x
  have hprod_one : (1 : ℝ) ≤ ((Q * x : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    nlinarith
  have hprod_le : ((Q * x : ℕ) : ℝ) ≤ (x : ℝ) ^ 2 := by
    rw [Nat.cast_mul]
    nlinarith
  have hlogX_nonneg : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg hxone
  have hlogProd_nonneg : 0 ≤ Real.log ((Q * x : ℕ) : ℝ) :=
    Real.log_nonneg hprod_one
  have hlogProd_le :
      Real.log ((Q * x : ℕ) : ℝ) ≤ 2 * Real.log (x : ℝ) := by
    calc
      Real.log ((Q * x : ℕ) : ℝ) ≤ Real.log ((x : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) hprod_le
      _ = 2 * Real.log (x : ℝ) := by rw [Real.log_pow]; norm_num
  have hlogSq :
      Real.log ((Q * x : ℕ) : ℝ) ^ 2 ≤
        4 * Real.log (x : ℝ) ^ 2 := by
    have hsquares := (sq_le_sq₀ hlogProd_nonneg (by positivity :
      0 ≤ 2 * Real.log (x : ℝ))).2 hlogProd_le
    nlinarith
  have hlogOne : 1 ≤ Real.log (x : ℝ) := one_le_log_natCast hx
  have hlogSq_le_fourth :
      Real.log (x : ℝ) ^ 2 ≤ Real.log (x : ℝ) ^ 4 := by
    calc
      Real.log (x : ℝ) ^ 2 = Real.log (x : ℝ) ^ 2 * 1 := by ring
      _ ≤ Real.log (x : ℝ) ^ 2 * Real.log (x : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ hlogOne)
          (sq_nonneg (Real.log (x : ℝ)))
      _ = Real.log (x : ℝ) ^ 4 := by ring
  have hsqrtLogOne : 1 ≤ Real.sqrt (Real.log (x : ℝ)) :=
    Real.one_le_sqrt.mpr hlogOne
  have hlogSq_le_L9 :
      Real.log (x : ℝ) ^ 2 ≤
        vaughanProgressionMeanLogPower x := by
    unfold vaughanProgressionMeanLogPower
    calc
      Real.log (x : ℝ) ^ 2 ≤ Real.log (x : ℝ) ^ 4 := hlogSq_le_fourth
      _ = Real.log (x : ℝ) ^ 4 * 1 := by ring
      _ ≤ Real.log (x : ℝ) ^ 4 *
          Real.sqrt (Real.log (x : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hsqrtLogOne (by positivity)
  have hsqrtXOne : 1 ≤ Real.sqrt (x : ℝ) := Real.one_le_sqrt.mpr hxone
  have hL9nonneg := vaughanProgressionMeanLogPower_nonneg x
  have hlogSq_le_sqrt_L9 :
      Real.log (x : ℝ) ^ 2 ≤ Real.sqrt (x : ℝ) *
        vaughanProgressionMeanLogPower x := by
    calc
      Real.log (x : ℝ) ^ 2 ≤
          vaughanProgressionMeanLogPower x := hlogSq_le_L9
      _ = 1 * vaughanProgressionMeanLogPower x := by ring
      _ ≤ Real.sqrt (x : ℝ) *
          vaughanProgressionMeanLogPower x :=
        mul_le_mul_of_nonneg_right hsqrtXOne hL9nonneg
  have hQ1pos : 0 < Q1 := zero_lt_one.trans_le hQ1
  have hexpQ : (Q : ℝ) ≤ Real.exp 1 * (Q : ℝ) := by
    calc
      (Q : ℝ) = 1 * (Q : ℝ) := by ring
      _ ≤ Real.exp 1 * (Q : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.one_le_exp (by norm_num)) hQnonneg
  have hratioOne : 1 ≤ Real.exp 1 * (Q : ℝ) / Q1 := by
    apply (le_div_iff₀ hQ1pos).2
    simpa using hQ.trans hexpQ
  have hlogRatio : 0 ≤ Real.log (Real.exp 1 * (Q : ℝ) / Q1) :=
    Real.log_nonneg hratioOne
  have hcuberoot := vaughanCubeRoot_nonneg x
  have hfirst : 0 ≤ 4 * (x : ℝ) / Q1 := by positivity
  have hthird :
      0 ≤ 18 * vaughanCubeRoot x ^ 2 * Real.sqrt (Q : ℝ) := by
    positivity
  have hfourth :
      0 ≤ 5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) *
        Real.log (Real.exp 1 * (Q : ℝ) / Q1) := by
    positivity
  have hcoefficient :
      4 * Real.sqrt (x : ℝ) * (Q : ℝ) ≤
        vaughanPrimitiveMeanAbelEnvelope x Q1 Q := by
    unfold vaughanPrimitiveMeanAbelEnvelope
    linarith
  calc
    (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 ≤
        (Q : ℝ) * (4 * Real.log (x : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hlogSq hQnonneg
    _ ≤ (Q : ℝ) *
        (4 * (Real.sqrt (x : ℝ) *
          vaughanProgressionMeanLogPower x)) := by
      gcongr
    _ = (4 * Real.sqrt (x : ℝ) * (Q : ℝ)) *
        vaughanProgressionMeanLogPower x := by ring
    _ ≤ vaughanPrimitiveMeanAbelEnvelope x Q1 Q *
        vaughanProgressionMeanLogPower x :=
      mul_le_mul_of_nonneg_right hcoefficient hL9nonneg

end

section
open scoped ContDiff

open scoped ArithmeticFunction.vonMangoldt

noncomputable def vaughanFiveTermEndpointMajorant
    (U V : ℝ) (x q : ℕ) (chi : DirichletCharacter ℂ q) : ℝ :=
  vaughanTwistedSumOneEndpointMaximum U x q chi +
    vaughanTwistedSumTwoEndpointMaximum V x q chi +
    vaughanTwistedSumThreeSmallEndpointMaximum U V x q chi +
    vaughanTwistedSumThreeLargeEndpointMaximum U V x q chi +
    vaughanTwistedSumFourEndpointMaximum U V x q chi

theorem primitiveRawEndpointMaximum_le_vaughanFiveTermEndpointMajorant
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    {x q : ℕ} (hx : 2 ≤ x) (chi : primitiveCharacters q) :
    primitiveRawEndpointMaximum x q chi ≤
      vaughanFiveTermEndpointMajorant U V x q chi.1 := by
  classical
  have hxOne : 1 ≤ x := by omega
  unfold primitiveRawEndpointMaximum
  rw [dite_eq_left hx]
  apply Finset.sup'_le
  intro y hy
  have hyBounds := Finset.mem_Icc.mp hy
  have hyComponent : y ∈ Finset.Icc 1 x :=
    Finset.mem_Icc.mpr ⟨by omega, hyBounds.2⟩
  have hOne :
      ‖vaughanTwistedSumOne U y q chi.1‖ ≤
        vaughanTwistedSumOneEndpointMaximum U x q chi.1 := by
    unfold vaughanTwistedSumOneEndpointMaximum
    rw [dite_eq_left hxOne]
    exact Finset.le_sup'
      (fun z ↦ ‖vaughanTwistedSumOne U z q chi.1‖) hyComponent
  have hTwo :
      ‖vaughanTwistedSumTwo V y q chi.1‖ ≤
        vaughanTwistedSumTwoEndpointMaximum V x q chi.1 := by
    unfold vaughanTwistedSumTwoEndpointMaximum
    rw [dite_eq_left hxOne]
    exact Finset.le_sup'
      (fun z ↦ ‖vaughanTwistedSumTwo V z q chi.1‖) hyComponent
  have hThreeSmall :
      ‖vaughanTwistedSumThreeSmall U V y q chi.1‖ ≤
        vaughanTwistedSumThreeSmallEndpointMaximum U V x q chi.1 := by
    unfold vaughanTwistedSumThreeSmallEndpointMaximum
    rw [dite_eq_left hxOne]
    exact Finset.le_sup'
      (fun z ↦ ‖vaughanTwistedSumThreeSmall U V z q chi.1‖) hyComponent
  have hThreeLarge :
      ‖vaughanTwistedSumThreeLarge U V y q chi.1‖ ≤
        vaughanTwistedSumThreeLargeEndpointMaximum U V x q chi.1 := by
    unfold vaughanTwistedSumThreeLargeEndpointMaximum
    rw [dite_eq_left hxOne]
    exact Finset.le_sup'
      (fun z ↦ ‖vaughanTwistedSumThreeLarge U V z q chi.1‖) hyComponent
  have hFour :
      ‖vaughanTwistedSumFour U V y q chi.1‖ ≤
        vaughanTwistedSumFourEndpointMaximum U V x q chi.1 := by
    unfold vaughanTwistedSumFourEndpointMaximum
    rw [dite_eq_left hxOne]
    exact Finset.le_sup'
      (fun z ↦ ‖vaughanTwistedSumFour U V z q chi.1‖) hyComponent
  rw [twistedChebyshevSum_eq_vaughanFiveTerms hU hV]
  unfold vaughanFiveTermEndpointMajorant
  calc
    ‖vaughanTwistedSumOne U y q chi.1 +
        vaughanTwistedSumTwo V y q chi.1 -
        vaughanTwistedSumThreeSmall U V y q chi.1 -
        vaughanTwistedSumThreeLarge U V y q chi.1 +
        vaughanTwistedSumFour U V y q chi.1‖ ≤
      ‖vaughanTwistedSumOne U y q chi.1 +
          vaughanTwistedSumTwo V y q chi.1 -
          vaughanTwistedSumThreeSmall U V y q chi.1 -
          vaughanTwistedSumThreeLarge U V y q chi.1‖ +
        ‖vaughanTwistedSumFour U V y q chi.1‖ :=
      norm_add_le _ _
    _ ≤
      (‖vaughanTwistedSumOne U y q chi.1 +
          vaughanTwistedSumTwo V y q chi.1 -
          vaughanTwistedSumThreeSmall U V y q chi.1‖ +
        ‖vaughanTwistedSumThreeLarge U V y q chi.1‖) +
        ‖vaughanTwistedSumFour U V y q chi.1‖ := by
      gcongr
      exact norm_sub_le _ _
    _ ≤
      ((‖vaughanTwistedSumOne U y q chi.1 +
          vaughanTwistedSumTwo V y q chi.1‖ +
        ‖vaughanTwistedSumThreeSmall U V y q chi.1‖) +
        ‖vaughanTwistedSumThreeLarge U V y q chi.1‖) +
        ‖vaughanTwistedSumFour U V y q chi.1‖ := by
      gcongr
      exact norm_sub_le _ _
    _ ≤
      (((‖vaughanTwistedSumOne U y q chi.1‖ +
          ‖vaughanTwistedSumTwo V y q chi.1‖) +
        ‖vaughanTwistedSumThreeSmall U V y q chi.1‖) +
        ‖vaughanTwistedSumThreeLarge U V y q chi.1‖) +
        ‖vaughanTwistedSumFour U V y q chi.1‖ := by
      gcongr
      exact norm_add_le _ _
    _ ≤ _ := by
      gcongr

end

section
open scoped ContDiff

theorem sum_weightedPrimitiveVaughanFiveTermEndpointMajorant_eq
    (U V : ℝ) (x Q : ℕ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : primitiveCharacters q,
          vaughanFiveTermEndpointMajorant U V x q chi.1) =
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanTwistedSumOneEndpointMaximum U x q chi.1) +
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanTwistedSumTwoEndpointMaximum V x q chi.1) +
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanTwistedSumThreeSmallEndpointMaximum U V x q chi.1) +
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanTwistedSumThreeLargeEndpointMaximum U V x q chi.1) +
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanTwistedSumFourEndpointMaximum U V x q chi.1) := by
  simp_rw [vaughanFiveTermEndpointMajorant, Finset.sum_add_distrib, mul_add]
  repeat rw [Finset.sum_add_distrib]

theorem primitiveRawMeanValueCumulative_nat_le_vaughanFiveTermAggregate
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    {x Q : ℕ} (hx : 2 ≤ x) :
    primitiveRawMeanValueCumulative x Q ≤
      ∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanFiveTermEndpointMajorant U V x q chi.1 := by
  rw [primitiveRawMeanValueCumulative_nat_eq_weightedRawEndpointMaximum]
  apply Finset.sum_le_sum
  intro q _hq
  apply mul_le_mul_of_nonneg_left
  · apply Finset.sum_le_sum
    intro chi _hchi
    exact primitiveRawEndpointMaximum_le_vaughanFiveTermEndpointMajorant
      hU hV hx chi
  · positivity

theorem primitiveRawMeanValueCumulative_nat_le_vaughanPrimitiveMeanMajorant_of_psi
    {A U V : ℝ}
    (hA : 0 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    {x Q : ℕ} (hx : 4 ≤ x) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hQ : 2 ≤ Q) (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    primitiveRawMeanValueCumulative x Q ≤
      vaughanPrimitiveMeanMajorant A U V x Q := by
  have hpsiU : Chebyshev.psi U ≤ A * U :=
    hpsi U (zero_le_one.trans hU)
  have hOne :=
    sum_weightedPrimitiveVaughanTwistedSumOneEndpointMaximum_le
      hpsiU x Q
  have hTwo :=
    (sum_weightedPrimitiveVaughanTwistedSumTwoEndpointMaximum_lt
      (V := V) (x := x) (Q := Q) hx hV hQ hQsqrt).le
  have hThreeSmall :=
    (sum_weightedPrimitiveVaughanTwistedSumThreeSmallEndpointMaximum_lt
      (U := U) (V := V) (x := x) (Q := Q) hx hU hQ hQsqrt).le
  have hThreeLarge :=
    sum_weightedPrimitiveVaughanTwistedSumThreeLargeEndpointMaximum_le
      (U := U) (V := V) (x := x) (Q := Q) (by omega) hU hV
  have hFour :=
    sum_weightedPrimitiveVaughanTwistedSumFourEndpointMaximum_le_of_psi
      (A := A) (U := U) (V := V) (x := x) (Q := Q)
      hA hpsi (by omega) hU hV
  calc
    primitiveRawMeanValueCumulative x Q ≤
        ∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : primitiveCharacters q,
              vaughanFiveTermEndpointMajorant U V x q chi.1 :=
      primitiveRawMeanValueCumulative_nat_le_vaughanFiveTermAggregate
        hU hV (by omega)
    _ =
        (∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : primitiveCharacters q,
              vaughanTwistedSumOneEndpointMaximum U x q chi.1) +
        (∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : primitiveCharacters q,
              vaughanTwistedSumTwoEndpointMaximum V x q chi.1) +
        (∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : primitiveCharacters q,
              vaughanTwistedSumThreeSmallEndpointMaximum U V x q chi.1) +
        (∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : primitiveCharacters q,
              vaughanTwistedSumThreeLargeEndpointMaximum U V x q chi.1) +
        (∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : primitiveCharacters q,
              vaughanTwistedSumFourEndpointMaximum U V x q chi.1) :=
      sum_weightedPrimitiveVaughanFiveTermEndpointMajorant_eq U V x Q
    _ ≤ vaughanPrimitiveMeanMajorant A U V x Q := by
      unfold vaughanPrimitiveMeanMajorant
      linarith

noncomputable def vaughanPrimitiveMeanCoefficient (A : ℝ) : ℝ :=
  max A (max (akbaryHambrookBilinearConstant / Real.log 2)
    (vaughanFourthBlockConstant A / Real.log 2))

noncomputable def vaughanPrimitiveMeanConstant (A : ℝ) : ℝ :=
  vaughanPrimitiveMeanCoefficient A *
    vaughanPrimitiveMeanHighLogCoefficient

theorem vaughanPrimitiveMeanCoefficient_nonneg (A : ℝ) :
    0 ≤ vaughanPrimitiveMeanCoefficient A := by
  have hc3 : 0 ≤ akbaryHambrookBilinearConstant / Real.log 2 := by
    positivity [akbaryHambrookBilinearConstant_pos]
  exact hc3.trans ((le_max_left _ _).trans (le_max_right _ _))

theorem self_le_vaughanPrimitiveMeanCoefficient (A : ℝ) :
    A ≤ vaughanPrimitiveMeanCoefficient A :=
  le_max_left _ _

theorem akbaryHambrookBilinearConstant_div_log_two_le_vaughanPrimitiveMeanCoefficient
    (A : ℝ) :
    akbaryHambrookBilinearConstant / Real.log 2 ≤
      vaughanPrimitiveMeanCoefficient A :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem vaughanFourthBlockConstant_div_log_two_le_vaughanPrimitiveMeanCoefficient
    (A : ℝ) :
    vaughanFourthBlockConstant A / Real.log 2 ≤
      vaughanPrimitiveMeanCoefficient A :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem one_le_vaughanPrimitiveMeanCoefficient
    {A : ℝ} (hA : 1 ≤ A) :
    1 ≤ vaughanPrimitiveMeanCoefficient A :=
  hA.trans (self_le_vaughanPrimitiveMeanCoefficient A)

theorem vaughanPrimitiveMeanConstant_nonneg (A : ℝ) :
    0 ≤ vaughanPrimitiveMeanConstant A := by
  unfold vaughanPrimitiveMeanConstant
  exact mul_nonneg (vaughanPrimitiveMeanCoefficient_nonneg A)
    vaughanPrimitiveMeanHighLogCoefficient_pos.le

theorem vaughanPrimitiveMeanMajorant_le_coefficient_mul_scales
    {A U V : ℝ} {x Q : ℕ}
    (hA : 1 ≤ A) (hx : 4 ≤ x) (hU : 1 ≤ U) (hV : 1 ≤ V) :
    vaughanPrimitiveMeanMajorant A U V x Q ≤
      vaughanPrimitiveMeanCoefficient A *
        vaughanPrimitiveMeanAlgebraicScale U V x (Q : ℝ) *
          vaughanPrimitiveMeanLogScale U V x := by
  let q : ℝ := Q
  let B1 : ℝ := U * q ^ 2
  let B2 : ℝ := (x : ℝ) + q ^ 2 * Real.sqrt q * V
  let B3 : ℝ := (x : ℝ) + q ^ 2 * Real.sqrt q * U
  let B4 : ℝ :=
    (x : ℝ) + q * Real.sqrt ((x : ℝ) * U * V) +
      Real.sqrt 2 * q * (x : ℝ) / Real.sqrt U +
      q ^ 2 * Real.sqrt (x : ℝ)
  let B5 : ℝ :=
    (x : ℝ) + q * (x : ℝ) / Real.sqrt V +
      Real.sqrt 2 * q * (x : ℝ) / Real.sqrt U +
      q ^ 2 * Real.sqrt (x : ℝ)
  let L1 : ℝ := Real.log ((x : ℝ) * V) ^ 2
  let L2 : ℝ := Real.log ((x : ℝ) * U) ^ 2
  let L3 : ℝ := Real.log (2 * U * V) ^ 2 * Real.log (4 * (x : ℝ))
  let L4 : ℝ :=
    vaughanFourthScaleLog V x * Real.sqrt (vaughanFourthScaleLog V x) *
      Real.log (Real.exp 3 * V) * Real.log (4 * (x : ℝ))
  let C : ℝ := vaughanPrimitiveMeanCoefficient A
  let L : ℝ := vaughanPrimitiveMeanLogScale U V x
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hV0 : 0 ≤ V := zero_le_one.trans hV
  have hC0 : 0 ≤ C := vaughanPrimitiveMeanCoefficient_nonneg A
  have hCone : 1 ≤ C := one_le_vaughanPrimitiveMeanCoefficient hA
  have hL0 : 0 ≤ L := vaughanPrimitiveMeanLogScale_nonneg U V x
  have hLone : 1 ≤ L := one_le_vaughanPrimitiveMeanLogScale hx hV
  have hlogFourX : 0 ≤ Real.log (4 * (x : ℝ)) := by
    apply Real.log_nonneg
    have hxReal : (4 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    nlinarith
  have hlogExpV : 0 ≤ Real.log (Real.exp 3 * V) := by
    apply Real.log_nonneg
    have hexp : 1 ≤ Real.exp (3 : ℝ) := (Real.one_le_exp_iff).2 (by norm_num)
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ Real.exp 3 * V :=
        mul_le_mul hexp hV (by norm_num) (Real.exp_pos 3).le
  have hB1 : 0 ≤ B1 := by dsimp only [B1]; positivity
  have hB2 : 0 ≤ B2 := by dsimp only [B2]; positivity
  have hB3 : 0 ≤ B3 := by dsimp only [B3]; positivity
  have hB4 : 0 ≤ B4 := by dsimp only [B4]; positivity
  have hB5 : 0 ≤ B5 := by dsimp only [B5]; positivity
  have hL1 : 0 ≤ L1 := by dsimp only [L1]; positivity
  have hL2 : 0 ≤ L2 := by dsimp only [L2]; positivity
  have hL3 : 0 ≤ L3 := by dsimp only [L3]; positivity
  have hL4 : 0 ≤ L4 := by
    dsimp only [L4]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (vaughanFourthScaleLog_nonneg V x)
          (Real.sqrt_nonneg _)) hlogExpV) hlogFourX
  have hL1L : L1 ≤ L :=
    vaughanPrimitiveMeanLogScale_first_le U V x
  have hL2L : L2 ≤ L :=
    vaughanPrimitiveMeanLogScale_second_le U V x
  have hL3L : L3 ≤ L :=
    vaughanPrimitiveMeanLogScale_third_le U V x
  have hL4L : L4 ≤ L :=
    vaughanPrimitiveMeanLogScale_fourth_le U V x
  have hterm1 : A * B1 ≤ C * B1 * L := by
    calc
      A * B1 ≤ C * B1 :=
        mul_le_mul_of_nonneg_right
          (self_le_vaughanPrimitiveMeanCoefficient A) hB1
      _ = C * B1 * 1 := by ring
      _ ≤ C * B1 * L :=
        mul_le_mul_of_nonneg_left hLone (mul_nonneg hC0 hB1)
  have hterm2 : B2 * L1 ≤ C * B2 * L := by
    calc
      B2 * L1 ≤ B2 * L := mul_le_mul_of_nonneg_left hL1L hB2
      _ = 1 * (B2 * L) := by ring
      _ ≤ C * (B2 * L) :=
        mul_le_mul_of_nonneg_right hCone (mul_nonneg hB2 hL0)
      _ = C * B2 * L := by ring
  have hterm3 : B3 * L2 ≤ C * B3 * L := by
    calc
      B3 * L2 ≤ B3 * L := mul_le_mul_of_nonneg_left hL2L hB3
      _ = 1 * (B3 * L) := by ring
      _ ≤ C * (B3 * L) :=
        mul_le_mul_of_nonneg_right hCone (mul_nonneg hB3 hL0)
      _ = C * B3 * L := by ring
  have hterm4 :
      akbaryHambrookBilinearConstant / Real.log 2 * B4 * L3 ≤ C * B4 * L := by
    calc
      akbaryHambrookBilinearConstant / Real.log 2 * B4 * L3 =
          (akbaryHambrookBilinearConstant / Real.log 2) * (B4 * L3) := by ring
      _ ≤ C * (B4 * L3) := mul_le_mul_of_nonneg_right
        (akbaryHambrookBilinearConstant_div_log_two_le_vaughanPrimitiveMeanCoefficient A)
        (mul_nonneg hB4 hL3)
      _ = C * B4 * L3 := by ring
      _ ≤ C * B4 * L :=
        mul_le_mul_of_nonneg_left hL3L (mul_nonneg hC0 hB4)
  have hterm5 :
      vaughanFourthBlockConstant A / Real.log 2 * B5 * L4 ≤
        C * B5 * L := by
    calc
      vaughanFourthBlockConstant A / Real.log 2 * B5 * L4 =
          (vaughanFourthBlockConstant A / Real.log 2) * (B5 * L4) := by ring
      _ ≤ C * (B5 * L4) := mul_le_mul_of_nonneg_right
        (vaughanFourthBlockConstant_div_log_two_le_vaughanPrimitiveMeanCoefficient A)
        (mul_nonneg hB5 hL4)
      _ = C * B5 * L4 := by ring
      _ ≤ C * B5 * L :=
        mul_le_mul_of_nonneg_left hL4L (mul_nonneg hC0 hB5)
  have hmajorant :
      vaughanPrimitiveMeanMajorant A U V x Q =
        A * B1 + B2 * L1 + B3 * L2 +
          akbaryHambrookBilinearConstant / Real.log 2 * B4 * L3 +
          vaughanFourthBlockConstant A / Real.log 2 * B5 * L4 := by
    unfold vaughanPrimitiveMeanMajorant
    dsimp only [q, B1, B2, B3, B4, B5, L1, L2, L3, L4]
    ring
  have hscale :
      vaughanPrimitiveMeanAlgebraicScale U V x (Q : ℝ) =
        B1 + B2 + B3 + B4 + B5 := by
    unfold vaughanPrimitiveMeanAlgebraicScale
    dsimp only [q, B1, B2, B3, B4, B5]
  rw [hmajorant, hscale]
  change _ ≤ C * (B1 + B2 + B3 + B4 + B5) * L
  calc
    _ ≤ C * B1 * L + C * B2 * L + C * B3 * L +
        C * B4 * L + C * B5 * L := by linarith
    _ = C * (B1 + B2 + B3 + B4 + B5) * L := by ring

theorem vaughanPrimitiveMeanMajorant_low_le_polynomial_mul_logPower
    {A : ℝ} (hA : 1 ≤ A) {x Q : ℕ} (hx : 4 ≤ x)
    (hQ : (Q : ℝ) ≤ vaughanCubeRoot x) :
    vaughanPrimitiveMeanMajorant
        A (vaughanCubeRoot x) (vaughanCubeRoot x) x Q ≤
      vaughanPrimitiveMeanConstant A *
        vaughanPrimitiveMeanPolynomial x Q *
          vaughanPrimitiveMeanLogPower x := by
  have hx1 : 1 ≤ x := by omega
  have hc1 : 1 ≤ vaughanCubeRoot x := one_le_vaughanCubeRoot hx1
  have hcoefficient : 0 ≤ vaughanPrimitiveMeanCoefficient A :=
    vaughanPrimitiveMeanCoefficient_nonneg A
  have hscale : 0 ≤ vaughanPrimitiveMeanLogScale
      (vaughanCubeRoot x) (vaughanCubeRoot x) x :=
    vaughanPrimitiveMeanLogScale_nonneg _ _ _
  have hpolynomial : 0 ≤
      vaughanPrimitiveMeanPolynomial x (Q : ℝ) :=
    vaughanPrimitiveMeanPolynomial_nonneg x (by positivity)
  have hlogPower : 0 ≤ vaughanPrimitiveMeanLogPower x :=
    vaughanPrimitiveMeanLogPower_nonneg x
  have halgebraic :=
    vaughanPrimitiveMeanAlgebraicScale_low_le_polynomial
      hx (by positivity : (0 : ℝ) ≤ Q) hQ
  have hlog := vaughanPrimitiveMeanLogScale_low_le hx
  have hlogCoefficient :=
    vaughanPrimitiveMeanLowLogCoefficient_le_high
  calc
    vaughanPrimitiveMeanMajorant
        A (vaughanCubeRoot x) (vaughanCubeRoot x) x Q ≤
        vaughanPrimitiveMeanCoefficient A *
          vaughanPrimitiveMeanAlgebraicScale
            (vaughanCubeRoot x) (vaughanCubeRoot x) x (Q : ℝ) *
          vaughanPrimitiveMeanLogScale
            (vaughanCubeRoot x) (vaughanCubeRoot x) x :=
      vaughanPrimitiveMeanMajorant_le_coefficient_mul_scales
        hA hx hc1 hc1
    _ ≤ vaughanPrimitiveMeanCoefficient A *
          vaughanPrimitiveMeanPolynomial x Q *
          vaughanPrimitiveMeanLogScale
            (vaughanCubeRoot x) (vaughanCubeRoot x) x := by
      apply mul_le_mul_of_nonneg_right _ hscale
      exact mul_le_mul_of_nonneg_left halgebraic hcoefficient
    _ ≤ vaughanPrimitiveMeanCoefficient A *
          vaughanPrimitiveMeanPolynomial x Q *
          (vaughanPrimitiveMeanLowLogCoefficient *
            vaughanPrimitiveMeanLogPower x) :=
      mul_le_mul_of_nonneg_left hlog
        (mul_nonneg hcoefficient hpolynomial)
    _ ≤ vaughanPrimitiveMeanCoefficient A *
          vaughanPrimitiveMeanPolynomial x Q *
          (vaughanPrimitiveMeanHighLogCoefficient *
            vaughanPrimitiveMeanLogPower x) := by
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg hcoefficient hpolynomial)
      exact mul_le_mul_of_nonneg_right hlogCoefficient hlogPower
    _ = vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanPolynomial x Q *
          vaughanPrimitiveMeanLogPower x := by
      unfold vaughanPrimitiveMeanConstant
      ring

theorem vaughanPrimitiveMeanMajorant_high_le_polynomial_mul_logPower
    {A : ℝ} (hA : 1 ≤ A) {x Q : ℕ} (hx : 4 ≤ x)
    (hQ : vaughanCubeRoot x ≤ (Q : ℝ))
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    vaughanPrimitiveMeanMajorant
        A (vaughanCubeRoot x ^ 2 / (Q : ℝ))
          (vaughanCubeRoot x ^ 2 / (Q : ℝ)) x Q ≤
      vaughanPrimitiveMeanConstant A *
        vaughanPrimitiveMeanPolynomial x Q *
          vaughanPrimitiveMeanLogPower x := by
  let U : ℝ := vaughanCubeRoot x ^ 2 / (Q : ℝ)
  have hU : 1 ≤ U :=
    one_le_vaughanPrimitiveMeanHighCutoff hx hQ hQsqrt
  have hcoefficient : 0 ≤ vaughanPrimitiveMeanCoefficient A :=
    vaughanPrimitiveMeanCoefficient_nonneg A
  have hscale : 0 ≤ vaughanPrimitiveMeanLogScale U U x :=
    vaughanPrimitiveMeanLogScale_nonneg _ _ _
  have hpolynomial : 0 ≤
      vaughanPrimitiveMeanPolynomial x (Q : ℝ) :=
    vaughanPrimitiveMeanPolynomial_nonneg x (by positivity)
  have halgebraic :=
    vaughanPrimitiveMeanAlgebraicScale_high_le_polynomial hx hQ hQsqrt
  have hlog := vaughanPrimitiveMeanLogScale_high_le hx hQ hQsqrt
  calc
    vaughanPrimitiveMeanMajorant A U U x Q ≤
        vaughanPrimitiveMeanCoefficient A *
          vaughanPrimitiveMeanAlgebraicScale U U x (Q : ℝ) *
          vaughanPrimitiveMeanLogScale U U x :=
      vaughanPrimitiveMeanMajorant_le_coefficient_mul_scales
        hA hx hU hU
    _ ≤ vaughanPrimitiveMeanCoefficient A *
          vaughanPrimitiveMeanPolynomial x Q *
          vaughanPrimitiveMeanLogScale U U x := by
      apply mul_le_mul_of_nonneg_right _ hscale
      exact mul_le_mul_of_nonneg_left halgebraic hcoefficient
    _ ≤ vaughanPrimitiveMeanCoefficient A *
          vaughanPrimitiveMeanPolynomial x Q *
          (vaughanPrimitiveMeanHighLogCoefficient *
            vaughanPrimitiveMeanLogPower x) :=
      mul_le_mul_of_nonneg_left hlog
        (mul_nonneg hcoefficient hpolynomial)
    _ = vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanPolynomial x Q *
          vaughanPrimitiveMeanLogPower x := by
      unfold vaughanPrimitiveMeanConstant
      ring

theorem self_le_vaughanPrimitiveMeanConstant
    (A : ℝ) :
    A ≤ vaughanPrimitiveMeanConstant A := by
  unfold vaughanPrimitiveMeanConstant
  calc
    A ≤ vaughanPrimitiveMeanCoefficient A :=
      self_le_vaughanPrimitiveMeanCoefficient A
    _ = vaughanPrimitiveMeanCoefficient A * 1 := by ring
    _ ≤ vaughanPrimitiveMeanCoefficient A *
        vaughanPrimitiveMeanHighLogCoefficient :=
      mul_le_mul_of_nonneg_left
        one_le_vaughanPrimitiveMeanHighLogCoefficient
        (vaughanPrimitiveMeanCoefficient_nonneg A)

theorem primitiveRawMeanValueCumulative_nat_le_vaughan_bound_of_psi
    {A : ℝ} (hA : 1 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    {x Q : ℕ} (hx : 4 ≤ x)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    primitiveRawMeanValueCumulative x Q ≤
      vaughanPrimitiveMeanConstant A *
        vaughanPrimitiveMeanPolynomial x Q *
          vaughanPrimitiveMeanLogPower x := by
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  by_cases hQlarge : 2 ≤ Q
  · by_cases hQlow : (Q : ℝ) ≤ vaughanCubeRoot x
    · exact
        (primitiveRawMeanValueCumulative_nat_le_vaughanPrimitiveMeanMajorant_of_psi
          hA0 hpsi hx (one_le_vaughanCubeRoot (by omega))
            (one_le_vaughanCubeRoot (by omega)) hQlarge hQsqrt).trans
          (vaughanPrimitiveMeanMajorant_low_le_polynomial_mul_logPower hA hx hQlow)
    · have hQhigh : vaughanCubeRoot x ≤ (Q : ℝ) := le_of_not_ge hQlow
      have hcutoff : 1 ≤ vaughanCubeRoot x ^ 2 / (Q : ℝ) :=
        one_le_vaughanPrimitiveMeanHighCutoff hx hQhigh hQsqrt
      exact
        (primitiveRawMeanValueCumulative_nat_le_vaughanPrimitiveMeanMajorant_of_psi
          hA0 hpsi hx hcutoff hcutoff hQlarge hQsqrt).trans
          (vaughanPrimitiveMeanMajorant_high_le_polynomial_mul_logPower
            hA hx hQhigh hQsqrt)
  · have hQone : Q ≤ 1 := by omega
    have hQoneReal : (Q : ℝ) ≤ 1 := by exact_mod_cast hQone
    have hQsq : (Q : ℝ) ^ 2 ≤ 1 := by
      have hQ0 : (0 : ℝ) ≤ Q := by positivity
      nlinarith
    have hpsiX : Chebyshev.psi x ≤ A * (x : ℝ) :=
      hpsi (x : ℝ) (by positivity)
    have hsmall : primitiveRawMeanValueCumulative x Q ≤ A * (x : ℝ) := by
      calc
        primitiveRawMeanValueCumulative x Q ≤
            Chebyshev.psi x * (Q : ℝ) ^ 2 :=
          primitiveRawMeanValueCumulative_nat_le_psi_mul_sq x Q
        _ ≤ (A * (x : ℝ)) * (Q : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hpsiX (sq_nonneg _)
        _ ≤ A * (x : ℝ) := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hQsq
              (mul_nonneg hA0 (by positivity : (0 : ℝ) ≤ x))
    have hconstant : A ≤ vaughanPrimitiveMeanConstant A :=
      self_le_vaughanPrimitiveMeanConstant A
    have hconstant0 : 0 ≤ vaughanPrimitiveMeanConstant A :=
      vaughanPrimitiveMeanConstant_nonneg A
    have hpolynomial : (x : ℝ) ≤
        vaughanPrimitiveMeanPolynomial x (Q : ℝ) :=
      natCast_le_vaughanPrimitiveMeanPolynomial x (by positivity)
    have hpolynomial0 : 0 ≤
        vaughanPrimitiveMeanPolynomial x (Q : ℝ) :=
      vaughanPrimitiveMeanPolynomial_nonneg x (by positivity)
    have hlogPower : 1 ≤ vaughanPrimitiveMeanLogPower x :=
      one_le_vaughanPrimitiveMeanLogPower hx
    apply hsmall.trans
    calc
      A * (x : ℝ) ≤
          vaughanPrimitiveMeanConstant A *
            vaughanPrimitiveMeanPolynomial x Q :=
        mul_le_mul hconstant hpolynomial (by positivity) hconstant0
      _ = vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanPolynomial x Q * 1 := by ring
      _ ≤ vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanPolynomial x Q *
            vaughanPrimitiveMeanLogPower x :=
        mul_le_mul_of_nonneg_left hlogPower
          (mul_nonneg hconstant0 hpolynomial0)

theorem primitiveRawMeanValueCumulative_le_vaughan_bound_of_psi
    {A t : ℝ} (hA : 1 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    {x : ℕ} (hx : 4 ≤ x) (ht0 : 0 ≤ t)
    (htsqrt : t ≤ Real.sqrt (x : ℝ)) :
    primitiveRawMeanValueCumulative x t ≤
      vaughanPrimitiveMeanConstant A *
        vaughanPrimitiveMeanPolynomial x t *
          vaughanPrimitiveMeanLogPower x := by
  have hfloor : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
  have hfloorSqrt : (⌊t⌋₊ : ℝ) ≤ Real.sqrt (x : ℝ) :=
    hfloor.trans htsqrt
  have hnatural :=
    primitiveRawMeanValueCumulative_nat_le_vaughan_bound_of_psi
      hA hpsi hx hfloorSqrt
  have hpolynomial :=
    vaughanPrimitiveMeanPolynomial_mono x
      (Nat.cast_nonneg ⌊t⌋₊) hfloor
  have hconstant0 : 0 ≤ vaughanPrimitiveMeanConstant A :=
    vaughanPrimitiveMeanConstant_nonneg A
  have hlogPower0 : 0 ≤ vaughanPrimitiveMeanLogPower x :=
    vaughanPrimitiveMeanLogPower_nonneg x
  have henlarged :
      primitiveRawMeanValueCumulative x (⌊t⌋₊ : ℝ) ≤
        vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanPolynomial x t *
            vaughanPrimitiveMeanLogPower x := by
    apply hnatural.trans
    apply mul_le_mul_of_nonneg_right _ hlogPower0
    exact mul_le_mul_of_nonneg_left hpolynomial hconstant0
  simpa only [primitiveRawMeanValueCumulative, Nat.floor_natCast] using
    henlarged

theorem exists_vaughanPrimitiveMeanAbelEnvelope_mul_logPower_le_logSaving
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ X0 : ℕ, 4 ≤ X0 ∧
      ∀ x : ℕ, X0 ≤ x →
        ∀ Q : ℕ, siegelWalfiszConductorCutoff (A + 5) x ≤ Q →
          (Q : ℝ) ≤ Real.sqrt (x : ℝ) /
              Real.rpow (Real.log (x : ℝ)) (A + 5) →
            vaughanPrimitiveMeanAbelEnvelope x
                (siegelWalfiszConductorCutoff (A + 5) x : ℝ) Q *
                vaughanProgressionMeanLogPower x ≤
              40 * (x : ℝ) /
                Real.rpow (Real.log (x : ℝ)) A := by
  obtain ⟨Xthird, hXthird, hthirdGrowth⟩ :=
    exists_log_rpow_natCast_le_rpow (A + 5) (1 / 12) (by norm_num)
  obtain ⟨Xfourth, hXfourth, hfourthGrowth⟩ :=
    exists_log_rpow_natCast_le_rpow (A + 6) (1 / 6) (by norm_num)
  refine ⟨max Xthird Xfourth,
    hXthird.trans (le_max_left Xthird Xfourth), ?_⟩
  intro x hx Q hRQ hQrange
  have hxThird : Xthird ≤ x :=
    (le_max_left Xthird Xfourth).trans hx
  have hxFourth : Xfourth ≤ x :=
    (le_max_right Xthird Xfourth).trans hx
  have hx4 : 4 ≤ x := hXthird.trans hxThird
  have hxone : 1 ≤ x := by omega
  have hxpos : (0 : ℝ) < (x : ℝ) := by positivity
  have hlogOne : 1 ≤ Real.log (x : ℝ) := one_le_log_natCast hx4
  have hlogPos : 0 < Real.log (x : ℝ) := zero_lt_one.trans_le hlogOne
  have hApFive : 0 < A + 5 := by linarith
  have hscaleOne :
      1 ≤ Real.rpow (Real.log (x : ℝ)) (A + 5) :=
    Real.one_le_rpow hlogOne hApFive.le
  have hscalePos :
      0 < Real.rpow (Real.log (x : ℝ)) (A + 5) :=
    Real.rpow_pos_of_pos hlogPos _
  have hsavePos : 0 < Real.rpow (Real.log (x : ℝ)) A :=
    Real.rpow_pos_of_pos hlogPos _
  have hRone : 1 ≤ siegelWalfiszConductorCutoff (A + 5) x :=
    one_le_siegelWalfiszConductorCutoff hApFive hx4
  have hRoneReal :
      (1 : ℝ) ≤ (siegelWalfiszConductorCutoff (A + 5) x : ℝ) := by
    exact_mod_cast hRone
  have hRpos :
      (0 : ℝ) < (siegelWalfiszConductorCutoff (A + 5) x : ℝ) :=
    zero_lt_one.trans_le hRoneReal
  have hRQReal :
      (siegelWalfiszConductorCutoff (A + 5) x : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast hRQ
  have hQnonneg : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ) :=
    hQrange.trans (div_le_self (Real.sqrt_nonneg _) hscaleOne)
  have hlogPowerNonneg :=
    vaughanProgressionMeanLogPower_nonneg x
  have hlogPowerLe :=
    vaughanProgressionMeanLogPower_le_log_pow_five hx4
  have hscaleSplit :
      Real.rpow (Real.log (x : ℝ)) (A + 5) =
        Real.rpow (Real.log (x : ℝ)) A * Real.log (x : ℝ) ^ 5 := by
    simpa only [Real.rpow_eq_pow, Nat.cast_ofNat] using
      Real.rpow_add_natCast hlogPos.ne' A 5
  have hscaleSixSplit :
      Real.rpow (Real.log (x : ℝ)) (A + 6) =
        Real.rpow (Real.log (x : ℝ)) A * Real.log (x : ℝ) ^ 6 := by
    simpa only [Real.rpow_eq_pow, Nat.cast_ofNat] using
      Real.rpow_add_natCast hlogPos.ne' A 6
  have hfloor :
      Real.rpow (Real.log (x : ℝ)) (A + 5) / 2 <
        (siegelWalfiszConductorCutoff (A + 5) x : ℝ) :=
    Nat.div_two_lt_floor hscaleOne
  have hlogFifthDivFloor :
      Real.log (x : ℝ) ^ 5 /
          (siegelWalfiszConductorCutoff (A + 5) x : ℝ) ≤
        2 / Real.rpow (Real.log (x : ℝ)) A := by
    apply (div_le_div_iff₀ hRpos hsavePos).2
    rw [mul_comm, ← hscaleSplit]
    nlinarith
  have hfirst :
      (4 * (x : ℝ) /
          (siegelWalfiszConductorCutoff (A + 5) x : ℝ)) *
          vaughanProgressionMeanLogPower x ≤
        8 * ((x : ℝ) / Real.rpow (Real.log (x : ℝ)) A) := by
    have hp := mul_le_mul_of_nonneg_left hlogPowerLe
      (by positivity : 0 ≤ 4 * (x : ℝ) /
        (siegelWalfiszConductorCutoff (A + 5) x : ℝ))
    have hr := mul_le_mul_of_nonneg_left hlogFifthDivFloor
      (by positivity : 0 ≤ 4 * (x : ℝ))
    simp only [div_eq_mul_inv] at hp hr ⊢
    nlinarith only [hp, hr]
  have hQScale :
      (Q : ℝ) * Real.rpow (Real.log (x : ℝ)) (A + 5) ≤
        Real.sqrt (x : ℝ) :=
    (le_div_iff₀ hscalePos).1 hQrange
  have hQLogFifth :
      (Q : ℝ) * Real.log (x : ℝ) ^ 5 ≤
        Real.sqrt (x : ℝ) /
          Real.rpow (Real.log (x : ℝ)) A := by
    apply (le_div_iff₀ hsavePos).2
    simpa only [hscaleSplit, mul_comm, mul_left_comm, mul_assoc] using hQScale
  have hsecond :
      (4 * Real.sqrt (x : ℝ) * (Q : ℝ)) *
          vaughanProgressionMeanLogPower x ≤
        4 * ((x : ℝ) / Real.rpow (Real.log (x : ℝ)) A) := by
    have hp := mul_le_mul_of_nonneg_left hlogPowerLe
      (by positivity : 0 ≤ 4 * Real.sqrt (x : ℝ) * (Q : ℝ))
    have hq := mul_le_mul_of_nonneg_left hQLogFifth (Real.sqrt_nonneg (x : ℝ))
    rw [← mul_div_assoc, Real.mul_self_sqrt hxpos.le] at hq
    nlinarith only [hp, hq]
  have hthirdPower := hthirdGrowth x hxThird
  have hXElevenAdd :
      Real.rpow (x : ℝ) (11 / 12 : ℝ) *
          Real.rpow (x : ℝ) (1 / 12 : ℝ) = (x : ℝ) := by
    norm_num only [Real.rpow_eq_pow, ← Real.rpow_add hxpos, Real.rpow_one]
  have hthirdScale :
      Real.rpow (x : ℝ) (11 / 12 : ℝ) *
          Real.log (x : ℝ) ^ 5 ≤
        (x : ℝ) / Real.rpow (Real.log (x : ℝ)) A := by
    apply (le_div_iff₀ hsavePos).2
    have h := mul_le_mul_of_nonneg_left hthirdPower
      (show 0 ≤ Real.rpow (x : ℝ) (11 / 12 : ℝ) from
        Real.rpow_nonneg hxpos.le _)
    rw [hscaleSplit, hXElevenAdd] at h
    nlinarith only [h]
  have hthirdRoot :=
    vaughanCubeRoot_sq_mul_sqrt_le_rpow_eleven_twelfths hxone hQsqrt
  have hthird :
      (18 * vaughanCubeRoot x ^ 2 * Real.sqrt (Q : ℝ)) *
          vaughanProgressionMeanLogPower x ≤
        18 * ((x : ℝ) / Real.rpow (Real.log (x : ℝ)) A) := by
    have h := (mul_le_mul hthirdRoot hlogPowerLe hlogPowerNonneg
      (Real.rpow_nonneg hxpos.le _)).trans hthirdScale
    nlinarith only [h]
  have hQdivRone :
      (1 : ℝ) ≤ (Q : ℝ) /
          (siegelWalfiszConductorCutoff (A + 5) x : ℝ) :=
    (one_le_div hRpos).2 hRQReal
  have hargOne :
      (1 : ℝ) ≤ Real.exp 1 * (Q : ℝ) /
          (siegelWalfiszConductorCutoff (A + 5) x : ℝ) := by
    simpa only [mul_div_assoc] using
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) hQdivRone
  have hargPos :
      0 < Real.exp 1 * (Q : ℝ) /
          (siegelWalfiszConductorCutoff (A + 5) x : ℝ) :=
    zero_lt_one.trans_le hargOne
  have hargLe :
      Real.exp 1 * (Q : ℝ) /
          (siegelWalfiszConductorCutoff (A + 5) x : ℝ) ≤
        Real.exp 1 * Real.sqrt (x : ℝ) :=
    (div_le_self
      (mul_nonneg (Real.exp_pos 1).le hQnonneg) hRoneReal).trans
      (mul_le_mul_of_nonneg_left hQsqrt (Real.exp_pos 1).le)
  have hlogRatio :
      Real.log (Real.exp 1 * (Q : ℝ) /
          (siegelWalfiszConductorCutoff (A + 5) x : ℝ)) ≤
        (5 / 4 : ℝ) * Real.log (x : ℝ) := by
    exact (Real.log_le_log hargPos hargLe).trans
      (log_exp_mul_sqrt_lt_five_fourths_mul_log
        (show (4 : ℝ) ≤ (x : ℝ) by exact_mod_cast hx4)).le
  have hfourthPower := hfourthGrowth x hxFourth
  have hXFiveAdd :
      Real.rpow (x : ℝ) (5 / 6 : ℝ) *
          Real.rpow (x : ℝ) (1 / 6 : ℝ) = (x : ℝ) := by
    norm_num only [Real.rpow_eq_pow, ← Real.rpow_add hxpos, Real.rpow_one]
  have hfourthScale :
      Real.rpow (x : ℝ) (5 / 6 : ℝ) *
          Real.log (x : ℝ) ^ 6 ≤
        (x : ℝ) / Real.rpow (Real.log (x : ℝ)) A := by
    apply (le_div_iff₀ hsavePos).2
    have h := mul_le_mul_of_nonneg_left hfourthPower
      (show 0 ≤ Real.rpow (x : ℝ) (5 / 6 : ℝ) from
        Real.rpow_nonneg hxpos.le _)
    rw [hscaleSixSplit, hXFiveAdd] at h
    nlinarith only [h]
  have hfourthRoot :=
    sqrt_mul_vaughanCubeRoot_eq_rpow_five_sixths hxone
  have hfourth :
      (5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) *
          Real.log (Real.exp 1 * (Q : ℝ) /
            (siegelWalfiszConductorCutoff (A + 5) x : ℝ))) *
          vaughanProgressionMeanLogPower x ≤
        (25 / 4 : ℝ) * ((x : ℝ) /
          Real.rpow (Real.log (x : ℝ)) A) := by
    rw [hfourthRoot]
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul hlogRatio hlogPowerLe hlogPowerNonneg (by positivity))
      (show 0 ≤ 5 * Real.rpow (x : ℝ) (5 / 6 : ℝ) from
        mul_nonneg (by norm_num) (Real.rpow_nonneg hxpos.le _))
    nlinarith only [h, hfourthScale]
  have htargetNonneg :
      0 ≤ (x : ℝ) / Real.rpow (Real.log (x : ℝ)) A := by positivity
  unfold vaughanPrimitiveMeanAbelEnvelope
  simp only [div_eq_mul_inv] at hfirst hsecond hthird hfourth htargetNonneg ⊢
  nlinarith only [hfirst, hsecond, hthird, hfourth, htargetNonneg]

theorem primitiveRawMeanValueCumulative_measurable (x : ℕ) :
    Measurable (primitiveRawMeanValueCumulative x) := by
  unfold primitiveRawMeanValueCumulative
  change Measurable
    ((fun n : ℕ ↦ ∑ q ∈ Finset.Icc 0 n,
      primitiveRawMeanValueWeight x q) ∘ (Nat.floor : ℝ → ℕ))
  exact
    (measurable_of_countable
      (fun n : ℕ ↦ ∑ q ∈ Finset.Icc 0 n, primitiveRawMeanValueWeight x q)).comp
        (Nat.measurable_floor (R := ℝ))

theorem primitiveRawMeanValueCumulative_div_sq_le_of_psi
    {A : ℝ} (hA : 1 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    {x : ℕ} (hx : 4 ≤ x) {Q1 Q t : ℝ}
    (hQ1 : 1 ≤ Q1)
    (hQsqrt : Q ≤ Real.sqrt (x : ℝ)) (ht : t ∈ Set.Ioc Q1 Q) :
    primitiveRawMeanValueCumulative x t / t ^ 2 ≤
      (vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanLogPower x) *
        (vaughanPrimitiveMeanPolynomial x t / t ^ 2) := by
  have ht0 : 0 ≤ t := (zero_le_one.trans hQ1).trans ht.1.le
  have htsqrt : t ≤ Real.sqrt (x : ℝ) := ht.2.trans hQsqrt
  have hcumulative :=
    primitiveRawMeanValueCumulative_le_vaughan_bound_of_psi
      hA hpsi hx ht0 htsqrt
  calc
    primitiveRawMeanValueCumulative x t / t ^ 2 ≤
        (vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanPolynomial x t *
            vaughanPrimitiveMeanLogPower x) / t ^ 2 :=
      div_le_div_of_nonneg_right hcumulative (sq_nonneg t)
    _ = (vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanLogPower x) *
        (vaughanPrimitiveMeanPolynomial x t / t ^ 2) := by
      ring

theorem integrableOn_scaled_vaughanPrimitiveMeanPolynomial_div_sq
    (A : ℝ) (x : ℕ) {Q1 Q : ℝ} (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q) :
    IntegrableOn
      (fun t ↦ (vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanLogPower x) *
        (vaughanPrimitiveMeanPolynomial x t / t ^ 2))
      (Set.Ioc Q1 Q) := by
  have hbase : IntegrableOn
      (fun t ↦ vaughanPrimitiveMeanPolynomial x t / t ^ 2)
      (Set.Ioc Q1 Q) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hQ).mp
      (vaughanPrimitiveMeanPolynomial_div_sq_intervalIntegrable x hQ1 hQ)
  exact hbase.const_mul _

theorem integrableOn_primitiveRawMeanValueCumulative_div_sq_of_psi
    {A : ℝ} (hA : 1 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    {x : ℕ} (hx : 4 ≤ x) {Q1 Q : ℝ}
    (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q)
    (hQsqrt : Q ≤ Real.sqrt (x : ℝ)) :
    IntegrableOn
      (fun t ↦ primitiveRawMeanValueCumulative x t / t ^ 2)
      (Set.Ioc Q1 Q) := by
  have hscaled :=
    integrableOn_scaled_vaughanPrimitiveMeanPolynomial_div_sq
      A x hQ1 hQ
  have hmeasurable : Measurable
      (fun t ↦ primitiveRawMeanValueCumulative x t / t ^ 2) :=
    (primitiveRawMeanValueCumulative_measurable x).div
      (measurable_id.pow_const 2)
  apply Integrable.mono_nonneg hscaled
  · exact hmeasurable.aestronglyMeasurable.restrict
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun t _ ↦
      div_nonneg (primitiveRawMeanValueCumulative_nonneg x t) (sq_nonneg t)
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun _ ht ↦
      primitiveRawMeanValueCumulative_div_sq_le_of_psi
        hA hpsi hx hQ1 hQsqrt ht

theorem integral_primitiveRawMeanValueCumulative_div_sq_le_of_psi
    {A : ℝ} (hA : 1 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    {x : ℕ} (hx : 4 ≤ x) {Q1 Q : ℝ}
    (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q)
    (hQsqrt : Q ≤ Real.sqrt (x : ℝ)) :
    (∫ t in Set.Ioc Q1 Q,
      primitiveRawMeanValueCumulative x t / t ^ 2) ≤
      (vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanLogPower x) *
        ∫ t in Set.Ioc Q1 Q,
          vaughanPrimitiveMeanPolynomial x t / t ^ 2 := by
  have hcumulative :=
    integrableOn_primitiveRawMeanValueCumulative_div_sq_of_psi
      hA hpsi hx hQ1 hQ hQsqrt
  have hscaled :=
    integrableOn_scaled_vaughanPrimitiveMeanPolynomial_div_sq
      A x hQ1 hQ
  calc
    (∫ t in Set.Ioc Q1 Q,
        primitiveRawMeanValueCumulative x t / t ^ 2) ≤
        ∫ t in Set.Ioc Q1 Q,
          (vaughanPrimitiveMeanConstant A *
              vaughanPrimitiveMeanLogPower x) *
            (vaughanPrimitiveMeanPolynomial x t / t ^ 2) := by
      apply integral_mono_ae hcumulative hscaled
      exact ae_restrict_of_forall_mem measurableSet_Ioc fun _ ht ↦
        primitiveRawMeanValueCumulative_div_sq_le_of_psi
          hA hpsi hx hQ1 hQsqrt ht
    _ = (vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanLogPower x) *
        ∫ t in Set.Ioc Q1 Q,
          vaughanPrimitiveMeanPolynomial x t / t ^ 2 := by
      rw [integral_const_mul]

theorem primitiveRawMeanValue_lowerBoundary_nonpos
    (x : ℕ) {Q1 : ℝ} (hQ1 : 0 ≤ Q1) :
    -(Q1⁻¹ * primitiveRawMeanValueCumulative x Q1) ≤ 0 :=
  neg_nonpos.mpr
    (mul_nonneg (inv_nonneg.mpr hQ1)
      (primitiveRawMeanValueCumulative_nonneg x Q1))

theorem primitiveRawMeanValueAbelExpression_natUpper_le_sharp_of_psi
    {A : ℝ} (hA : 1 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    {x Q : ℕ} (hx : 4 ≤ x) {Q1 : ℝ}
    (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ (Q : ℝ))
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (Q : ℝ)⁻¹ * primitiveRawMeanValueCumulative x Q -
        Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 +
        ∫ t in Set.Ioc Q1 (Q : ℝ),
          primitiveRawMeanValueCumulative x t / t ^ 2 ≤
      vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanAbelSharpPolynomial x Q1 (Q : ℝ) *
          vaughanPrimitiveMeanLogPower x -
        Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 := by
  have hQ0 : 0 ≤ (Q : ℝ) := (zero_le_one.trans hQ1).trans hQ
  have hendpointBound :=
    primitiveRawMeanValueCumulative_le_vaughan_bound_of_psi
      hA hpsi hx hQ0 hQsqrt
  have hendpoint :
      (Q : ℝ)⁻¹ * primitiveRawMeanValueCumulative x Q ≤
        (Q : ℝ)⁻¹ *
          (vaughanPrimitiveMeanConstant A *
            vaughanPrimitiveMeanPolynomial x Q *
              vaughanPrimitiveMeanLogPower x) :=
    mul_le_mul_of_nonneg_left hendpointBound (inv_nonneg.mpr hQ0)
  have hintegral :=
    integral_primitiveRawMeanValueCumulative_div_sq_le_of_psi
      hA hpsi hx hQ1 hQ hQsqrt
  calc
    (Q : ℝ)⁻¹ * primitiveRawMeanValueCumulative x Q -
          Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 +
          ∫ t in Set.Ioc Q1 (Q : ℝ),
            primitiveRawMeanValueCumulative x t / t ^ 2 ≤
        (Q : ℝ)⁻¹ *
            (vaughanPrimitiveMeanConstant A *
              vaughanPrimitiveMeanPolynomial x Q *
                vaughanPrimitiveMeanLogPower x) -
          Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 +
          (vaughanPrimitiveMeanConstant A *
              vaughanPrimitiveMeanLogPower x) *
            ∫ t in Set.Ioc Q1 (Q : ℝ),
              vaughanPrimitiveMeanPolynomial x t / t ^ 2 := by
      linarith
    _ = vaughanPrimitiveMeanConstant A *
          ((Q : ℝ)⁻¹ *
              vaughanPrimitiveMeanPolynomial x Q +
            ∫ t in Set.Ioc Q1 (Q : ℝ),
              vaughanPrimitiveMeanPolynomial x t / t ^ 2) *
          vaughanPrimitiveMeanLogPower x -
        Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 := by
      ring
    _ = vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanAbelSharpPolynomial x Q1 (Q : ℝ) *
          vaughanPrimitiveMeanLogPower x -
        Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 := by
      rw [inv_mul_polynomial_add_integral_eq_abelSharp x hQ1 hQ]

theorem primitiveRawMeanValueAbelExpression_natUpper_le_envelope_of_psi
    {A : ℝ} (hA : 1 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    {x Q : ℕ} (hx : 4 ≤ x) {Q1 : ℝ}
    (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ (Q : ℝ))
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (Q : ℝ)⁻¹ * primitiveRawMeanValueCumulative x Q -
        Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 +
        ∫ t in Set.Ioc Q1 (Q : ℝ),
          primitiveRawMeanValueCumulative x t / t ^ 2 ≤
      vaughanPrimitiveMeanConstant A *
        vaughanPrimitiveMeanAbelEnvelope x Q1 Q *
          vaughanPrimitiveMeanLogPower x := by
  have hsharp :=
    primitiveRawMeanValueAbelExpression_natUpper_le_sharp_of_psi
      hA hpsi hx hQ1 hQ hQsqrt
  have hlower := primitiveRawMeanValue_lowerBoundary_nonpos x
    (zero_le_one.trans hQ1)
  have henvelope :=
    vaughanPrimitiveMeanAbelSharpPolynomial_le_envelope x hQ1 hQ
  have hconstant : 0 ≤ vaughanPrimitiveMeanConstant A :=
    vaughanPrimitiveMeanConstant_nonneg A
  have hlogPower : 0 ≤ vaughanPrimitiveMeanLogPower x :=
    vaughanPrimitiveMeanLogPower_nonneg x
  calc
    (Q : ℝ)⁻¹ * primitiveRawMeanValueCumulative x Q -
          Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 +
          ∫ t in Set.Ioc Q1 (Q : ℝ),
            primitiveRawMeanValueCumulative x t / t ^ 2 ≤
        vaughanPrimitiveMeanConstant A *
            vaughanPrimitiveMeanAbelSharpPolynomial x Q1 (Q : ℝ) *
            vaughanPrimitiveMeanLogPower x -
          Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 := hsharp
    _ ≤ vaughanPrimitiveMeanConstant A *
        vaughanPrimitiveMeanAbelSharpPolynomial x Q1 (Q : ℝ) *
          vaughanPrimitiveMeanLogPower x := by
      linarith
    _ ≤ vaughanPrimitiveMeanConstant A *
        vaughanPrimitiveMeanAbelEnvelope x Q1 Q *
          vaughanPrimitiveMeanLogPower x :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left henvelope hconstant) hlogPower

theorem largeConductorCenteredMass_le_abelEnvelope_of_psi
    {A : ℝ} (hA : 1 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    (x Q R : ℕ) (hx : 4 ≤ x)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ))
    (hR : 1 ≤ R) (hRQ : R ≤ Q) :
    largeConductorCenteredMass x Q R ≤
      (5 * vaughanPrimitiveMeanConstant A) *
        vaughanPrimitiveMeanAbelEnvelope x (R : ℝ) Q *
          vaughanProgressionMeanLogPower x := by
  have hRreal : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hRQreal : (R : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hRQ
  have habelEq :
      (∑ d ∈ Finset.Ioc R Q,
          primitiveRawMeanValueWeight x d / (d : ℝ)) =
        (Q : ℝ)⁻¹ * primitiveRawMeanValueCumulative x Q -
          (R : ℝ)⁻¹ * primitiveRawMeanValueCumulative x R +
            ∫ t in Set.Ioc (R : ℝ) (Q : ℝ),
              primitiveRawMeanValueCumulative x t / t ^ 2 := by
    simpa only [Nat.floor_natCast] using
      (sum_meanValueWeight_div_eq_rawPrimitiveAbel_natUpper
        x Q (R : ℝ) hRreal hRQreal)
  have habelBound :=
    primitiveRawMeanValueAbelExpression_natUpper_le_envelope_of_psi
      hA hpsi hx hRreal hRQreal hQsqrt
  have hlog : 0 ≤ 5 * Real.log (x : ℝ) := by
    apply mul_nonneg (by norm_num)
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
  calc
    largeConductorCenteredMass x Q R ≤
        (5 * Real.log (x : ℝ)) *
          ∑ d ∈ Finset.Ioc R Q,
            primitiveRawMeanValueWeight x d / (d : ℝ) :=
      largeConductorCenteredMass_le_five_log_meanValueInterval
        x Q R hx hQsqrt hR
    _ = (5 * Real.log (x : ℝ)) *
        ((Q : ℝ)⁻¹ * primitiveRawMeanValueCumulative x Q -
          (R : ℝ)⁻¹ * primitiveRawMeanValueCumulative x R +
            ∫ t in Set.Ioc (R : ℝ) (Q : ℝ),
              primitiveRawMeanValueCumulative x t / t ^ 2) := by rw [habelEq]
    _ ≤ (5 * Real.log (x : ℝ)) *
        (vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanAbelEnvelope x (R : ℝ) Q *
            vaughanPrimitiveMeanLogPower x) :=
      mul_le_mul_of_nonneg_left habelBound hlog
    _ = vaughanPrimitiveMeanConstant A *
        vaughanPrimitiveMeanAbelEnvelope x (R : ℝ) Q *
          ((5 * Real.log (x : ℝ)) *
            vaughanPrimitiveMeanLogPower x) := by ring
    _ = vaughanPrimitiveMeanConstant A *
        vaughanPrimitiveMeanAbelEnvelope x (R : ℝ) Q *
          (5 * vaughanProgressionMeanLogPower x) := by
      rw [five_log_mul_vaughanPrimitiveMeanLogPower]
    _ = (5 * vaughanPrimitiveMeanConstant A) *
        vaughanPrimitiveMeanAbelEnvelope x (R : ℝ) Q *
          vaughanProgressionMeanLogPower x := by ring

theorem largeConductorCenteredMass_le_abelEnvelope
    (x Q R : ℕ) (hx : 4 ≤ x)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ))
    (hR : 1 ≤ R) (hRQ : R ≤ Q) :
    largeConductorCenteredMass x Q R ≤
      (5 * vaughanPrimitiveMeanConstant
          (Real.log 4 + 4)) *
        vaughanPrimitiveMeanAbelEnvelope x (R : ℝ) Q *
          vaughanProgressionMeanLogPower x := by
  refine largeConductorCenteredMass_le_abelEnvelope_of_psi
    (A := Real.log 4 + 4) ?_ ?_ x Q R hx hQsqrt hR hRQ
  · have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  · intro z hz
    exact Chebyshev.psi_le_const_mul_self hz

end

section
open scoped ContDiff

theorem exists_siegelWalfisz_primitiveCenteredEndpointMaximum_le :
    ∀ D : ℝ, 0 < D →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∃ X0 : ℕ, 4 ≤ X0 ∧
          ∀ x : ℕ, X0 ≤ x →
            ∀ d : ℕ, 1 < d →
              (d : ℝ) ≤ Real.log (x : ℝ) ^ D →
                ∀ ψ : primitiveCharacters d,
                  primitiveCenteredEndpointMaximum x d ψ ≤
                    C * ((x : ℝ) * Real.exp
                      (-c * Real.sqrt (Real.log (x : ℝ)))) := by
  intro D hD
  obtain ⟨C0, c0, hC0, hc0, Xs, hXsFour, hpoint⟩ :=
    exists_siegelWalfisz_norm_twistedChebyshevSum_le
      (2 * D) (by positivity)
  let Kψ : ℝ := Real.log 4 + 4
  let C : ℝ := C0 + Kψ
  let c : ℝ := min (c0 / 2) 1
  have hKψ : 0 < Kψ := by
    dsimp [Kψ]
    positivity
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hc : 0 < c := by
    dsimp [c]
    exact lt_min (by positivity) zero_lt_one
  have hcC0 : c ≤ c0 / 2 :=
    min_le_left _ _
  have hcOne : c ≤ 1 :=
    min_le_right _ _
  have hlogTop : Tendsto
      (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hevent : ∀ᶠ x : ℕ in atTop, 4 ≤ Real.log (x : ℝ) :=
    hlogTop.eventually (eventually_ge_atTop 4)
  rw [Filter.eventually_atTop] at hevent
  obtain ⟨Xlog, hXlog⟩ := hevent
  let X0 : ℕ := max 4 (max Xlog (Xs ^ 2))
  refine ⟨C, c, hC, hc, X0, by simp [X0], ?_⟩
  intro x hxX0 d hd hdLog ψ
  have hxFour : 4 ≤ x := by
    dsimp [X0] at hxX0
    omega
  have hXlogX : Xlog ≤ x := by
    dsimp [X0] at hxX0
    omega
  have hXsSqX : Xs ^ 2 ≤ x := by
    dsimp [X0] at hxX0
    omega
  have hLFour : 4 ≤ Real.log (x : ℝ) := hXlog x hXlogX
  have hxpos : (0 : ℝ) < x := by
    exact_mod_cast (show 0 < x by omega)
  have hxnonneg : (0 : ℝ) ≤ x := hxpos.le
  have hXsRoot : (Xs : ℝ) ≤ Real.sqrt (x : ℝ) := by
    have hsquares : (Xs : ℝ) ^ 2 ≤ (x : ℝ) := by
      exact_mod_cast hXsSqX
    have hsqrt := Real.sqrt_le_sqrt hsquares
    rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Xs)] at hsqrt
    exact hsqrt
  rw [primitiveCenteredEndpointMaximum_eq_raw x hd ψ]
  unfold primitiveRawEndpointMaximum
  rw [dite_eq_left (by omega : 2 ≤ x)]
  apply Finset.sup'_le
  intro y hy
  have hyBounds : 2 ≤ y ∧ y ≤ x := Finset.mem_Icc.mp hy
  have hypos : (0 : ℝ) < y := by
    exact_mod_cast (show 0 < y by omega)
  have hynonneg : (0 : ℝ) ≤ y := hypos.le
  by_cases hySmall : (y : ℝ) ≤ Real.sqrt (x : ℝ)
  · have hlinear :
        ‖twistedChebyshevSum y d ψ.1‖ ≤
          Kψ * Real.sqrt (x : ℝ) := by
      calc
        ‖twistedChebyshevSum y d ψ.1‖ ≤ Chebyshev.psi (y : ℝ) :=
          norm_twistedChebyshevSum_le_psi y d ψ.1
        _ ≤ Kψ * (y : ℝ) := by
          simpa [Kψ] using Chebyshev.psi_le_const_mul_self hynonneg
        _ ≤ Kψ * Real.sqrt (x : ℝ) :=
          mul_le_mul_of_nonneg_left hySmall hKψ.le
    let L : ℝ := Real.log (x : ℝ)
    let u : ℝ := Real.sqrt L
    have hLFour' : 4 ≤ L := by simpa [L] using hLFour
    have hLnonneg : 0 ≤ L := by linarith
    have huNonneg : 0 ≤ u := by dsimp [u]; positivity
    have huSq : u ^ 2 = L := by
      dsimp [u]
      exact Real.sq_sqrt hLnonneg
    have hTwoLeU : (2 : ℝ) ≤ u := by
      apply (sq_le_sq₀ (by norm_num) huNonneg).mp
      nlinarith
    have huLHalf : u ≤ L / 2 := by
      nlinarith [mul_nonneg huNonneg (sub_nonneg.mpr hTwoLeU)]
    have hcu : c * u ≤ L / 2 := by
      have hcu' : c * u ≤ 1 * u :=
        mul_le_mul_of_nonneg_right hcOne huNonneg
      nlinarith
    have hsqrtEnvelope :
        Real.sqrt (x : ℝ) ≤
          (x : ℝ) * Real.exp
            (-c * Real.sqrt (Real.log (x : ℝ))) := by
      calc
        Real.sqrt (x : ℝ) = Real.exp (L / 2) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hxpos]
          congr 1
          dsimp [L]
          ring
        _ ≤ Real.exp (L - c * u) := by
          apply Real.exp_monotone
          linarith
        _ = (x : ℝ) * Real.exp
            (-c * Real.sqrt (Real.log (x : ℝ))) := by
          rw [show L - c * u = L + (-c * u) by ring,
            Real.exp_add]
          dsimp [L, u]
          rw [Real.exp_log hxpos]
    have hKψC : Kψ ≤ C := by
      dsimp [C]
      linarith
    calc
      ‖twistedChebyshevSum y d ψ.1‖ ≤
          Kψ * Real.sqrt (x : ℝ) := hlinear
      _ ≤ Kψ * ((x : ℝ) * Real.exp
          (-c * Real.sqrt (Real.log (x : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsqrtEnvelope hKψ.le
      _ ≤ C * ((x : ℝ) * Real.exp
          (-c * Real.sqrt (Real.log (x : ℝ)))) := by
        apply mul_le_mul_of_nonneg_right hKψC
        positivity
  · have hyLarge : Real.sqrt (x : ℝ) < (y : ℝ) :=
      lt_of_not_ge hySmall
    let L : ℝ := Real.log (x : ℝ)
    let l : ℝ := Real.log (y : ℝ)
    have hLFour' : 4 ≤ L := by simpa [L] using hLFour
    have hLnonneg : 0 ≤ L := by linarith
    have hsqrtPos : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.2 hxpos
    have hlogHalf : L / 2 ≤ l := by
      calc
        L / 2 = Real.log (Real.sqrt (x : ℝ)) := by
          rw [Real.log_sqrt hxnonneg]
        _ ≤ Real.log (y : ℝ) :=
          Real.log_le_log hsqrtPos hyLarge.le
        _ = l := rfl
    have hlTwo : (2 : ℝ) ≤ l := by linarith
    have hlNonneg : 0 ≤ l := by linarith
    have hLleLSq : L ≤ l ^ 2 := by
      have hLleTwoL : L ≤ 2 * l := by linarith
      have hTwoLleSq : 2 * l ≤ l ^ 2 := by
        nlinarith [mul_nonneg hlNonneg (sub_nonneg.mpr hlTwo)]
      exact hLleTwoL.trans hTwoLleSq
    have hpower : L ^ D ≤ l ^ (2 * D) := by
      calc
        L ^ D ≤ (l ^ 2) ^ D :=
          Real.rpow_le_rpow hLnonneg hLleLSq hD.le
        _ = (l ^ (2 : ℝ)) ^ D := by rw [Real.rpow_two]
        _ = l ^ (2 * D) := (Real.rpow_mul hlNonneg 2 D).symm
    have hdLogY : (d : ℝ) ≤ Real.log (y : ℝ) ^ (2 * D) :=
      hdLog.trans (by simpa [L, l] using hpower)
    have hXsLtY : Xs < y := by
      exact_mod_cast hXsRoot.trans_lt hyLarge
    let : NeZero d := ⟨by omega⟩
    have hpointY := hpoint y (by omega) d ψ.1
      (primitiveCharacter_ne_one_of_one_lt hd ψ) hdLogY
    have hquarter : L / 4 ≤ l := by linarith
    have hhalfSqrt :
        Real.sqrt L / 2 ≤ Real.sqrt l := by
      apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg l)).mp
      rw [div_pow, Real.sq_sqrt hLnonneg, Real.sq_sqrt hlNonneg]
      nlinarith
    have hdecayScale :
        c * Real.sqrt L ≤ c0 * Real.sqrt l := by
      calc
        c * Real.sqrt L ≤ (c0 / 2) * Real.sqrt L :=
          mul_le_mul_of_nonneg_right hcC0 (Real.sqrt_nonneg L)
        _ = c0 * (Real.sqrt L / 2) := by ring
        _ ≤ c0 * Real.sqrt l :=
          mul_le_mul_of_nonneg_left hhalfSqrt hc0.le
    have hdecay :
        Real.exp (-c0 * Real.sqrt l) ≤
          Real.exp (-c * Real.sqrt L) := by
      apply Real.exp_monotone
      linarith
    have hyCast : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast hyBounds.2
    have hC0C : C0 ≤ C := by
      dsimp [C]
      linarith
    calc
      ‖twistedChebyshevSum y d ψ.1‖ ≤
          C0 * ((y : ℝ) * Real.exp
            (-c0 * Real.sqrt (Real.log (y : ℝ)))) := hpointY
      _ ≤ C0 * ((x : ℝ) * Real.exp
          (-c * Real.sqrt (Real.log (x : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ hC0.le
        apply mul_le_mul hyCast
        · simpa [L, l] using hdecay
        · positivity
        · positivity
      _ ≤ C * ((x : ℝ) * Real.exp
          (-c * Real.sqrt (Real.log (x : ℝ)))) := by
        apply mul_le_mul_of_nonneg_right hC0C
        positivity

end

section
open scoped ContDiff

theorem exists_siegelWalfisz_smallConductorCenteredMass_le :
    ∀ D : ℝ, 0 < D →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∃ X0 : ℕ, 4 ≤ X0 ∧
          ∀ x : ℕ, X0 ≤ x →
            ∀ Q R : ℕ,
              ((min R Q : ℕ) : ℝ) ≤ Real.log (x : ℝ) ^ D →
                smallConductorCenteredMass x Q R ≤
                  4 * (((min R Q - 1 : ℕ) : ℝ)) *
                    (1 + Real.log (Q : ℝ)) *
                      (C * ((x : ℝ) * Real.exp
                        (-c * Real.sqrt (Real.log (x : ℝ))))) := by
  intro D hD
  obtain ⟨C, c, hC, hc, X0, hX0, hSiegelWalfisz⟩ :=
    exists_siegelWalfisz_primitiveCenteredEndpointMaximum_le D hD
  refine ⟨C, c, hC, hc, X0, hX0, ?_⟩
  intro x hx Q R hcutoff
  apply smallConductorCenteredMass_le_of_endpointMaximum
  · positivity
  · intro d hd hdCutoff ψ
    apply hSiegelWalfisz x hx d hd
    exact (by exact_mod_cast hdCutoff :
      (d : ℝ) ≤ ((min R Q : ℕ) : ℝ)).trans hcutoff

theorem
    exists_siegelWalfisz_sum_maxCenteredProgressionDiscrepancyUpTo_le_abelEnvelope :
    ∀ D : ℝ, 0 < D →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∃ X0 : ℕ, 4 ≤ X0 ∧
          ∀ x : ℕ, X0 ≤ x →
            ∀ Q : ℕ, siegelWalfiszConductorCutoff D x ≤ Q →
              (Q : ℝ) ≤ Real.sqrt (x : ℝ) →
                (∑ q ∈ Finset.Icc 1 Q,
                  maxCenteredProgressionDiscrepancyUpTo x q) ≤
                  (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 +
                    4 * (((siegelWalfiszConductorCutoff D x - 1 : ℕ) : ℝ)) *
                      (1 + Real.log (Q : ℝ)) *
                        (C * ((x : ℝ) * Real.exp
                          (-c * Real.sqrt (Real.log (x : ℝ))))) +
                    (5 * vaughanPrimitiveMeanConstant
                        (Real.log 4 + 4)) *
                      vaughanPrimitiveMeanAbelEnvelope x
                        (siegelWalfiszConductorCutoff D x : ℝ) Q *
                        vaughanProgressionMeanLogPower x := by
  intro D hD
  obtain ⟨C, c, hC, hc, X0, hX0, hsmall⟩ :=
    exists_siegelWalfisz_smallConductorCenteredMass_le D hD
  refine ⟨C, c, hC, hc, X0, hX0, ?_⟩
  intro x hx Q hcutoffQ hQsqrt
  let R := siegelWalfiszConductorCutoff D x
  have hx4 : 4 ≤ x := hX0.trans hx
  have hR : 1 ≤ R := by
    simpa only [R] using one_le_siegelWalfiszConductorCutoff hD hx4
  have hRQ : R ≤ Q := by
    simpa only [R] using hcutoffQ
  have hmin : min R Q = R := min_eq_left hRQ
  have hcutoff :
      ((min R Q : ℕ) : ℝ) ≤ Real.log (x : ℝ) ^ D := by
    rw [hmin]
    simpa only [R] using natCast_siegelWalfiszConductorCutoff_le D x
  have hsmallBound := hsmall x hx Q R hcutoff
  have hlargeBound := largeConductorCenteredMass_le_abelEnvelope
    x Q R hx4 hQsqrt hR hRQ
  have hsplit :=
    sum_maxCenteredProgressionDiscrepancyUpTo_le_log_sq_add_small_add_large
      x Q R (by omega)
  calc
    (∑ q ∈ Finset.Icc 1 Q,
        maxCenteredProgressionDiscrepancyUpTo x q) ≤
        (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 +
          smallConductorCenteredMass x Q R +
            largeConductorCenteredMass x Q R := hsplit
    _ ≤ (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 +
          4 * (((min R Q - 1 : ℕ) : ℝ)) *
            (1 + Real.log (Q : ℝ)) *
              (C * ((x : ℝ) * Real.exp
                (-c * Real.sqrt (Real.log (x : ℝ))))) +
          (5 * vaughanPrimitiveMeanConstant
              (Real.log 4 + 4)) *
            vaughanPrimitiveMeanAbelEnvelope x (R : ℝ) Q *
              vaughanProgressionMeanLogPower x :=
      (add_le_add) (add_le_add le_rfl hsmallBound) hlargeBound
    _ = _ := by simp only [hmin, R]

noncomputable def vaughanProgressionMeanConstant
    (A : ℝ) : ℝ :=
  1 + 5 * vaughanPrimitiveMeanConstant A

theorem
    exists_siegelWalfisz_sum_maxCenteredProgressionDiscrepancyUpTo_le_small_add_vaughanBound :
    ∀ D : ℝ, 0 < D →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∃ X0 : ℕ, 4 ≤ X0 ∧
          ∀ x : ℕ, X0 ≤ x →
            ∀ Q : ℕ, siegelWalfiszConductorCutoff D x ≤ Q →
              (Q : ℝ) ≤ Real.sqrt (x : ℝ) →
                (∑ q ∈ Finset.Icc 1 Q,
                  maxCenteredProgressionDiscrepancyUpTo x q) ≤
                  4 * (((siegelWalfiszConductorCutoff D x - 1 : ℕ) : ℝ)) *
                    (1 + Real.log (Q : ℝ)) *
                      (C * ((x : ℝ) * Real.exp
                        (-c * Real.sqrt (Real.log (x : ℝ))))) +
                    vaughanProgressionMeanConstant
                        (Real.log 4 + 4) *
                      vaughanPrimitiveMeanAbelEnvelope x
                        (siegelWalfiszConductorCutoff D x : ℝ) Q *
                        vaughanProgressionMeanLogPower x := by
  intro D hD
  obtain ⟨C, c, hC, hc, X0, hX0, hcomposition⟩ :=
    exists_siegelWalfisz_sum_maxCenteredProgressionDiscrepancyUpTo_le_abelEnvelope
      D hD
  refine ⟨C, c, hC, hc, X0, hX0, ?_⟩
  intro x hx Q hcutoffQ hQsqrt
  have hx4 : 4 ≤ x := hX0.trans hx
  have hcutoffOne : 1 ≤ siegelWalfiszConductorCutoff D x :=
    one_le_siegelWalfiszConductorCutoff hD hx4
  have hcutoffOneReal :
      (1 : ℝ) ≤ (siegelWalfiszConductorCutoff D x : ℝ) := by
    exact_mod_cast hcutoffOne
  have hcutoffQReal :
      (siegelWalfiszConductorCutoff D x : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast hcutoffQ
  have hcorrection := vaughanPrimitiveMeanElementaryCorrection_le_abelEnvelope
    x Q (siegelWalfiszConductorCutoff D x : ℝ) hx4 hQsqrt
      hcutoffOneReal hcutoffQReal
  have hbase := hcomposition x hx Q hcutoffQ hQsqrt
  calc
    (∑ q ∈ Finset.Icc 1 Q,
        maxCenteredProgressionDiscrepancyUpTo x q) ≤
        (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 +
          4 * (((siegelWalfiszConductorCutoff D x - 1 : ℕ) : ℝ)) *
            (1 + Real.log (Q : ℝ)) *
              (C * ((x : ℝ) * Real.exp
                (-c * Real.sqrt (Real.log (x : ℝ))))) +
          (5 * vaughanPrimitiveMeanConstant
              (Real.log 4 + 4)) *
            vaughanPrimitiveMeanAbelEnvelope x
              (siegelWalfiszConductorCutoff D x : ℝ) Q *
              vaughanProgressionMeanLogPower x := hbase
    _ ≤ vaughanPrimitiveMeanAbelEnvelope x
            (siegelWalfiszConductorCutoff D x : ℝ) Q *
            vaughanProgressionMeanLogPower x +
          4 * (((siegelWalfiszConductorCutoff D x - 1 : ℕ) : ℝ)) *
            (1 + Real.log (Q : ℝ)) *
              (C * ((x : ℝ) * Real.exp
                (-c * Real.sqrt (Real.log (x : ℝ))))) +
          (5 * vaughanPrimitiveMeanConstant
              (Real.log 4 + 4)) *
            vaughanPrimitiveMeanAbelEnvelope x
              (siegelWalfiszConductorCutoff D x : ℝ) Q *
              vaughanProgressionMeanLogPower x :=
      (add_le_add) (add_le_add hcorrection le_rfl) le_rfl
    _ = _ := by
      unfold vaughanProgressionMeanConstant
      ring

theorem exists_vaughanProgressionMeanAbelTerm_le_logSaving
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ X0 : ℕ, 4 ≤ X0 ∧
      ∀ x : ℕ, X0 ≤ x →
        ∀ Q : ℕ, siegelWalfiszConductorCutoff (A + 5) x ≤ Q →
          (Q : ℝ) ≤ Real.sqrt (x : ℝ) /
              Real.rpow (Real.log (x : ℝ)) (A + 5) →
            vaughanProgressionMeanConstant (Real.log 4 + 4) *
                vaughanPrimitiveMeanAbelEnvelope x
                  (siegelWalfiszConductorCutoff (A + 5) x : ℝ) Q *
                  vaughanProgressionMeanLogPower x ≤
              (40 * vaughanProgressionMeanConstant
                (Real.log 4 + 4)) * (x : ℝ) /
                  Real.rpow (Real.log (x : ℝ)) A := by
  obtain ⟨X0, hX0, hbound⟩ :=
    exists_vaughanPrimitiveMeanAbelEnvelope_mul_logPower_le_logSaving A hA
  refine ⟨X0, hX0, ?_⟩
  intro x hx Q hRQ hQrange
  have hbase := hbound x hx Q hRQ hQrange
  have hconstant :
      0 ≤ vaughanProgressionMeanConstant (Real.log 4 + 4) := by
    unfold vaughanProgressionMeanConstant
    have := vaughanPrimitiveMeanConstant_nonneg
      (Real.log 4 + 4)
    linarith
  calc
    vaughanProgressionMeanConstant (Real.log 4 + 4) *
          vaughanPrimitiveMeanAbelEnvelope x
            (siegelWalfiszConductorCutoff (A + 5) x : ℝ) Q *
          vaughanProgressionMeanLogPower x =
        vaughanProgressionMeanConstant (Real.log 4 + 4) *
          (vaughanPrimitiveMeanAbelEnvelope x
            (siegelWalfiszConductorCutoff (A + 5) x : ℝ) Q *
              vaughanProgressionMeanLogPower x) := by ring
    _ ≤ vaughanProgressionMeanConstant (Real.log 4 + 4) *
        (40 * (x : ℝ) /
          Real.rpow (Real.log (x : ℝ)) A) :=
      mul_le_mul_of_nonneg_left hbase hconstant
    _ = (40 * vaughanProgressionMeanConstant
          (Real.log 4 + 4)) * (x : ℝ) /
        Real.rpow (Real.log (x : ℝ)) A := by ring

end

section
open scoped ContDiff

theorem exists_five_mul_sqrtLog_rpow_le_exp
    (A c : ℝ) (hc : 0 < c) :
    ∃ X0 : ℕ, 4 ≤ X0 ∧
      ∀ x : ℕ, X0 ≤ x →
        5 * Real.rpow (Real.sqrt (Real.log (x : ℝ))) (4 * A + 12) ≤
          Real.exp (c * Real.sqrt (Real.log (x : ℝ))) := by
  have huTop : Tendsto
      (fun x : ℕ ↦ Real.sqrt (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hdom :=
    (((isLittleO_rpow_exp_pos_mul_atTop (4 * A + 12) hc).const_mul_left 5).comp_tendsto
      huTop).eventuallyLE
  rw [Filter.eventually_atTop] at hdom
  obtain ⟨N, hN⟩ := hdom
  refine ⟨max 4 N, le_max_left _ _, ?_⟩
  intro x hx
  have hNx : N ≤ x := (le_max_right 4 N).trans hx
  have huNonneg : 0 ≤ Real.sqrt (Real.log (x : ℝ)) := Real.sqrt_nonneg _
  have hleft :
      0 ≤ 5 * (Real.sqrt (Real.log (x : ℝ))) ^ (4 * A + 12) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg huNonneg _)
  have hbound := hN x hNx
  simp only [Function.comp_apply, Real.norm_eq_abs] at hbound
  rw [abs_of_nonneg hleft, abs_of_pos (Real.exp_pos _)] at hbound
  simpa only [Real.rpow_eq_pow] using hbound

theorem exists_siegelWalfiszSmallTerm_le_logSaving
    (A c : ℝ) (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ X0 : ℕ, 4 ≤ X0 ∧
      ∀ C : ℝ, 0 ≤ C →
        ∀ x : ℕ, X0 ≤ x →
          ∀ Q : ℕ,
            siegelWalfiszConductorCutoff (A + 5) x ≤ Q →
              (Q : ℝ) ≤ Real.sqrt (x : ℝ) →
                4 * (((siegelWalfiszConductorCutoff (A + 5) x - 1 : ℕ) : ℝ)) *
                    (1 + Real.log (Q : ℝ)) *
                      (C * ((x : ℝ) * Real.exp
                        (-c * Real.sqrt (Real.log (x : ℝ))))) ≤
                  C * (x : ℝ) /
                    Real.rpow (Real.log (x : ℝ)) A := by
  obtain ⟨X0, hX0, hpolynomial⟩ :=
    exists_five_mul_sqrtLog_rpow_le_exp A c hc
  refine ⟨X0, hX0, ?_⟩
  intro C hC x hx Q hRQ hQsqrt
  have hx4 : 4 ≤ x := hX0.trans hx
  have hxpos : (0 : ℝ) < (x : ℝ) := by positivity
  have hlogOne : 1 ≤ Real.log (x : ℝ) := one_le_log_natCast hx4
  have hlogPos : 0 < Real.log (x : ℝ) := zero_lt_one.trans_le hlogOne
  have hlogNonneg : 0 ≤ Real.log (x : ℝ) := hlogPos.le
  have hApFive : 0 < A + 5 := by linarith
  have hRone : 1 ≤ siegelWalfiszConductorCutoff (A + 5) x :=
    one_le_siegelWalfiszConductorCutoff hApFive hx4
  have hQone : 1 ≤ Q := hRone.trans hRQ
  have hQpos : 0 < Q := Nat.zero_lt_of_lt hQone
  have hQoneReal : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQone
  have hRsubScale :
      (((siegelWalfiszConductorCutoff (A + 5) x - 1 : ℕ) : ℝ)) ≤
        Real.rpow (Real.log (x : ℝ)) (A + 5) := by
    calc
      (((siegelWalfiszConductorCutoff (A + 5) x - 1 : ℕ) : ℝ)) ≤
          (siegelWalfiszConductorCutoff (A + 5) x : ℝ) := by
        exact_mod_cast Nat.sub_le (siegelWalfiszConductorCutoff (A + 5) x) 1
      _ ≤ Real.rpow (Real.log (x : ℝ)) (A + 5) :=
        natCast_siegelWalfiszConductorCutoff_le (A + 5) x
  have hfourLog :
      4 * (1 + Real.log (Q : ℝ)) ≤ 5 * Real.log (x : ℝ) :=
    (four_mul_one_add_log_lt_five_mul_log_of_le_sqrt hx4 hQpos hQsqrt).le
  have hfourLogNonneg : 0 ≤ 4 * (1 + Real.log (Q : ℝ)) := by
    have : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQoneReal
    positivity
  have hprefix :
      4 * (((siegelWalfiszConductorCutoff (A + 5) x - 1 : ℕ) : ℝ)) *
          (1 + Real.log (Q : ℝ)) ≤
        5 * Real.rpow (Real.log (x : ℝ)) (A + 6) := by
    calc
      4 * (((siegelWalfiszConductorCutoff (A + 5) x - 1 : ℕ) : ℝ)) *
          (1 + Real.log (Q : ℝ)) =
        (((siegelWalfiszConductorCutoff (A + 5) x - 1 : ℕ) : ℝ)) *
          (4 * (1 + Real.log (Q : ℝ))) := by ring
      _ ≤ Real.rpow (Real.log (x : ℝ)) (A + 5) *
          (5 * Real.log (x : ℝ)) :=
        mul_le_mul hRsubScale hfourLog hfourLogNonneg
          (Real.rpow_nonneg hlogNonneg _)
      _ = 5 * (Real.rpow (Real.log (x : ℝ)) (A + 5) *
          Real.log (x : ℝ)) := by ring
      _ = 5 * (Real.rpow (Real.log (x : ℝ)) (A + 5) *
          Real.rpow (Real.log (x : ℝ)) (1 : ℝ)) :=
        congrArg
          (fun y : ℝ => 5 *
            (Real.rpow (Real.log (x : ℝ)) (A + 5) * y))
          (Real.rpow_one (Real.log (x : ℝ))).symm
      _ = 5 * Real.rpow (Real.log (x : ℝ)) ((A + 5) + 1) :=
        congrArg (fun y : ℝ => 5 * y)
          (Real.rpow_add hlogPos (A + 5) 1).symm
      _ = 5 * Real.rpow (Real.log (x : ℝ)) (A + 6) := by ring_nf
  have hsqrtSq : Real.sqrt (Real.log (x : ℝ)) ^ 2 =
      Real.log (x : ℝ) := Real.sq_sqrt hlogNonneg
  have hpowerIdentity :
      Real.rpow (Real.log (x : ℝ)) (2 * A + 6) =
        Real.rpow (Real.sqrt (Real.log (x : ℝ))) (4 * A + 12) := by
    calc
      Real.rpow (Real.log (x : ℝ)) (2 * A + 6) =
          Real.rpow (Real.sqrt (Real.log (x : ℝ)) ^ 2) (2 * A + 6) := by
        rw [hsqrtSq]
      _ = Real.rpow
          (Real.rpow (Real.sqrt (Real.log (x : ℝ))) (2 : ℝ))
            (2 * A + 6) :=
        congrArg (fun y : ℝ => Real.rpow y (2 * A + 6))
          (Real.rpow_two (Real.sqrt (Real.log (x : ℝ)))).symm
      _ = Real.rpow (Real.sqrt (Real.log (x : ℝ)))
          ((2 : ℝ) * (2 * A + 6)) :=
        (Real.rpow_mul (Real.sqrt_nonneg _) 2 (2 * A + 6)).symm
      _ = Real.rpow (Real.sqrt (Real.log (x : ℝ))) (4 * A + 12) := by
        ring_nf
  have hpolynomialAtX := hpolynomial x hx
  have hdecay :
      5 * Real.rpow (Real.log (x : ℝ)) (2 * A + 6) *
          Real.exp (-c * Real.sqrt (Real.log (x : ℝ))) ≤ 1 := by
    rw [hpowerIdentity]
    calc
      5 * Real.rpow (Real.sqrt (Real.log (x : ℝ))) (4 * A + 12) *
          Real.exp (-c * Real.sqrt (Real.log (x : ℝ))) ≤
        Real.exp (c * Real.sqrt (Real.log (x : ℝ))) *
          Real.exp (-c * Real.sqrt (Real.log (x : ℝ))) :=
        mul_le_mul_of_nonneg_right hpolynomialAtX (Real.exp_pos _).le
      _ = 1 := by
        rw [← Real.exp_add]
        convert Real.exp_zero using 1
        ring_nf
  have hscaleSplit :
      Real.rpow (Real.log (x : ℝ)) (2 * A + 6) =
        Real.rpow (Real.log (x : ℝ)) (A + 6) *
          Real.rpow (Real.log (x : ℝ)) A := by
    calc
      Real.rpow (Real.log (x : ℝ)) (2 * A + 6) =
          Real.rpow (Real.log (x : ℝ)) ((A + 6) + A) := by ring_nf
      _ = Real.rpow (Real.log (x : ℝ)) (A + 6) *
          Real.rpow (Real.log (x : ℝ)) A :=
        Real.rpow_add hlogPos (A + 6) A
  have hsavePos : 0 < Real.rpow (Real.log (x : ℝ)) A :=
    Real.rpow_pos_of_pos hlogPos _
  have hdecayDiv :
      5 * Real.rpow (Real.log (x : ℝ)) (A + 6) *
          Real.exp (-c * Real.sqrt (Real.log (x : ℝ))) ≤
        1 / Real.rpow (Real.log (x : ℝ)) A := by
    apply (le_div_iff₀ hsavePos).2
    calc
      5 * Real.rpow (Real.log (x : ℝ)) (A + 6) *
            Real.exp (-c * Real.sqrt (Real.log (x : ℝ))) *
          Real.rpow (Real.log (x : ℝ)) A =
        5 * Real.rpow (Real.log (x : ℝ)) (2 * A + 6) *
          Real.exp (-c * Real.sqrt (Real.log (x : ℝ))) := by
        rw [hscaleSplit]
        ring
      _ ≤ 1 := hdecay
  have htailNonneg :
      0 ≤ C * ((x : ℝ) *
        Real.exp (-c * Real.sqrt (Real.log (x : ℝ)))) := by positivity
  calc
    4 * (((siegelWalfiszConductorCutoff (A + 5) x - 1 : ℕ) : ℝ)) *
          (1 + Real.log (Q : ℝ)) *
            (C * ((x : ℝ) * Real.exp
              (-c * Real.sqrt (Real.log (x : ℝ))))) ≤
        (5 * Real.rpow (Real.log (x : ℝ)) (A + 6)) *
          (C * ((x : ℝ) * Real.exp
            (-c * Real.sqrt (Real.log (x : ℝ))))) :=
      mul_le_mul_of_nonneg_right hprefix htailNonneg
    _ = (C * (x : ℝ)) *
        (5 * Real.rpow (Real.log (x : ℝ)) (A + 6) *
          Real.exp (-c * Real.sqrt (Real.log (x : ℝ)))) := by ring
    _ ≤ (C * (x : ℝ)) *
        (1 / Real.rpow (Real.log (x : ℝ)) A) :=
      mul_le_mul_of_nonneg_left hdecayDiv (mul_nonneg hC hxpos.le)
    _ = C * (x : ℝ) /
        Real.rpow (Real.log (x : ℝ)) A := by ring

theorem
    exists_siegelWalfisz_sum_maxCenteredProgressionDiscrepancyUpTo_le_logSaving :
    ∀ A : ℝ, 0 ≤ A →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∃ X0 : ℕ, 4 ≤ X0 ∧
          ∀ x : ℕ, X0 ≤ x →
            ∀ Q : ℕ,
              siegelWalfiszConductorCutoff (A + 5) x ≤ Q →
                (Q : ℝ) ≤ Real.sqrt (x : ℝ) /
                    Real.rpow (Real.log (x : ℝ)) (A + 5) →
                  (∑ q ∈ Finset.Icc 1 Q,
                    maxCenteredProgressionDiscrepancyUpTo x q) ≤
                    (C + 40 * vaughanProgressionMeanConstant
                      (Real.log 4 + 4)) * (x : ℝ) /
                        Real.rpow (Real.log (x : ℝ)) A := by
  intro A hA
  have hApFive : 0 < A + 5 := by linarith
  obtain ⟨C, c, hC, hc, Xbase, hXbase, hbase⟩ :=
    exists_siegelWalfisz_sum_maxCenteredProgressionDiscrepancyUpTo_le_small_add_vaughanBound
      (A + 5) hApFive
  obtain ⟨Xsmall, hXsmall, hsmall⟩ :=
    exists_siegelWalfiszSmallTerm_le_logSaving A c hA hc
  obtain ⟨Xabel, hXabel, habel⟩ :=
    exists_vaughanProgressionMeanAbelTerm_le_logSaving A hA
  refine ⟨C, c, hC, hc, max Xbase (max Xsmall Xabel),
    hXbase.trans (le_max_left _ _), ?_⟩
  intro x hx Q hRQ hQrange
  have hxBase : Xbase ≤ x := (le_max_left Xbase (max Xsmall Xabel)).trans hx
  have hxPair : max Xsmall Xabel ≤ x :=
    (le_max_right Xbase (max Xsmall Xabel)).trans hx
  have hxSmall : Xsmall ≤ x := (le_max_left Xsmall Xabel).trans hxPair
  have hxAbel : Xabel ≤ x := (le_max_right Xsmall Xabel).trans hxPair
  have hx4 : 4 ≤ x := hXbase.trans hxBase
  have hlogOne : 1 ≤ Real.log (x : ℝ) := one_le_log_natCast hx4
  have hscaleOne :
      1 ≤ Real.rpow (Real.log (x : ℝ)) (A + 5) :=
    Real.one_le_rpow hlogOne hApFive.le
  have hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ) :=
    hQrange.trans (div_le_self (Real.sqrt_nonneg _) hscaleOne)
  have hbaseAtX := hbase x hxBase Q hRQ hQsqrt
  have hsmallAtX := hsmall C hC.le x hxSmall Q hRQ hQsqrt
  have habelAtX := habel x hxAbel Q hRQ hQrange
  calc
    (∑ q ∈ Finset.Icc 1 Q,
        maxCenteredProgressionDiscrepancyUpTo x q) ≤
        4 * (((siegelWalfiszConductorCutoff (A + 5) x - 1 : ℕ) : ℝ)) *
          (1 + Real.log (Q : ℝ)) *
            (C * ((x : ℝ) * Real.exp
              (-c * Real.sqrt (Real.log (x : ℝ))))) +
          vaughanProgressionMeanConstant (Real.log 4 + 4) *
            vaughanPrimitiveMeanAbelEnvelope x
              (siegelWalfiszConductorCutoff (A + 5) x : ℝ) Q *
              vaughanProgressionMeanLogPower x := hbaseAtX
    _ ≤ C * (x : ℝ) / Real.rpow (Real.log (x : ℝ)) A +
        (40 * vaughanProgressionMeanConstant
          (Real.log 4 + 4)) * (x : ℝ) /
            Real.rpow (Real.log (x : ℝ)) A :=
      (add_le_add) hsmallAtX habelAtX
    _ = (C + 40 * vaughanProgressionMeanConstant
          (Real.log 4 + 4)) * (x : ℝ) /
        Real.rpow (Real.log (x : ℝ)) A := by ring

theorem maxCenteredProgressionDiscrepancyUpTo_nonneg (x q : ℕ) :
    0 ≤ maxCenteredProgressionDiscrepancyUpTo x q := by
  by_cases hx : 2 ≤ x
  · by_cases hq : 0 < q
    · rw [maxCenteredProgressionDiscrepancyUpTo_eq_sup_endpoint_residues hx hq]
      let a := (coprimeResidues_nonempty hq).choose
      have ha : a ∈ coprimeResidues q := (coprimeResidues_nonempty hq).choose_spec
      exact Finset.le_sup'_of_le
        (fun y ↦
          (coprimeResidues q).sup' (coprimeResidues_nonempty hq) (fun b ↦
            |chebyshevProgressionSum y q b -
              Chebyshev.psi (y : ℝ) / (q.totient : ℝ)|))
        (Finset.mem_Icc.mpr ⟨le_rfl, hx⟩)
        (Finset.le_sup'_of_le
          (fun b ↦
            |chebyshevProgressionSum 2 q b -
              Chebyshev.psi (2 : ℝ) / (q.totient : ℝ)|)
          ha (abs_nonneg _))
    · simp [maxCenteredProgressionDiscrepancyUpTo,
        maxCenteredProgressionDiscrepancy, hx, hq]
  · simp [maxCenteredProgressionDiscrepancyUpTo, hx]

theorem exists_siegelWalfiszConductorCutoff_le_logReducedSqrt
    (A : ℝ) :
    ∃ X0 : ℕ, 4 ≤ X0 ∧
      ∀ x : ℕ, X0 ≤ x →
        (siegelWalfiszConductorCutoff (A + 5) x : ℝ) ≤
          Real.sqrt (x : ℝ) /
            Real.rpow (Real.log (x : ℝ)) (A + 5) := by
  have hdom :=
    ((isLittleO_log_rpow_rpow_atTop (2 * (A + 5))
      (show (0 : ℝ) < 1 / 2 by norm_num)).comp_tendsto
        tendsto_natCast_atTop_atTop).eventuallyLE
  rw [Filter.eventually_atTop] at hdom
  obtain ⟨N, hN⟩ := hdom
  refine ⟨max 4 N, le_max_left _ _, ?_⟩
  intro x hx
  have hNx : N ≤ x := (le_max_right 4 N).trans hx
  have hx4 : 4 ≤ x := (le_max_left 4 N).trans hx
  have hxpos : (0 : ℝ) < (x : ℝ) := by positivity
  have hlogOne : 1 ≤ Real.log (x : ℝ) := one_le_log_natCast hx4
  have hlogPos : 0 < Real.log (x : ℝ) := zero_lt_one.trans_le hlogOne
  have hscalePos :
      0 < Real.rpow (Real.log (x : ℝ)) (A + 5) :=
    Real.rpow_pos_of_pos hlogPos _
  have hgrowth := hN x hNx
  simp only [Function.comp_apply, Real.norm_eq_abs] at hgrowth
  rw [abs_of_nonneg (Real.rpow_nonneg hlogPos.le _),
    abs_of_nonneg (Real.rpow_nonneg hxpos.le _)] at hgrowth
  apply (le_div_iff₀ hscalePos).2
  calc
    (siegelWalfiszConductorCutoff (A + 5) x : ℝ) *
          Real.rpow (Real.log (x : ℝ)) (A + 5) ≤
        Real.rpow (Real.log (x : ℝ)) (A + 5) *
          Real.rpow (Real.log (x : ℝ)) (A + 5) :=
      mul_le_mul_of_nonneg_right
        (natCast_siegelWalfiszConductorCutoff_le (A + 5) x) hscalePos.le
    _ = Real.rpow (Real.log (x : ℝ)) ((A + 5) + (A + 5)) :=
      (Real.rpow_add hlogPos (A + 5) (A + 5)).symm
    _ = Real.rpow (Real.log (x : ℝ)) (2 * (A + 5)) := by ring_nf
    _ ≤ Real.rpow (x : ℝ) (1 / 2 : ℝ) := hgrowth
    _ = Real.sqrt (x : ℝ) := (Real.sqrt_eq_rpow (x : ℝ)).symm

theorem
    exists_siegelWalfisz_sum_maxCenteredProgressionDiscrepancyUpTo_le_logSaving_allCutoffs :
    ∀ A : ℝ, 0 ≤ A →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∃ X0 : ℕ, 4 ≤ X0 ∧
          ∀ x : ℕ, X0 ≤ x →
            ∀ Q : ℕ,
              (Q : ℝ) ≤ Real.sqrt (x : ℝ) /
                  Real.rpow (Real.log (x : ℝ)) (A + 5) →
                (∑ q ∈ Finset.Icc 1 Q,
                  maxCenteredProgressionDiscrepancyUpTo x q) ≤
                  (C + 40 * vaughanProgressionMeanConstant
                    (Real.log 4 + 4)) * (x : ℝ) /
                      Real.rpow (Real.log (x : ℝ)) A := by
  intro A hA
  obtain ⟨C, c, hC, hc, Xbase, hXbase, hbase⟩ :=
    exists_siegelWalfisz_sum_maxCenteredProgressionDiscrepancyUpTo_le_logSaving
      A hA
  obtain ⟨Xrange, hXrange, hrange⟩ :=
    exists_siegelWalfiszConductorCutoff_le_logReducedSqrt A
  refine ⟨C, c, hC, hc, max Xbase Xrange,
    hXbase.trans (le_max_left _ _), ?_⟩
  intro x hx Q hQrange
  have hxBase : Xbase ≤ x := (le_max_left Xbase Xrange).trans hx
  have hxRange : Xrange ≤ x := (le_max_right Xbase Xrange).trans hx
  let R := siegelWalfiszConductorCutoff (A + 5) x
  have hRrange :
      (R : ℝ) ≤ Real.sqrt (x : ℝ) /
        Real.rpow (Real.log (x : ℝ)) (A + 5) := by
    simpa only [R] using hrange x hxRange
  by_cases hRQ : R ≤ Q
  · exact hbase x hxBase Q (by simpa only [R] using hRQ) hQrange
  · have hQR : Q ≤ R := (Nat.lt_of_not_ge hRQ).le
    calc
      (∑ q ∈ Finset.Icc 1 Q,
          maxCenteredProgressionDiscrepancyUpTo x q) ≤
          ∑ q ∈ Finset.Icc 1 R,
            maxCenteredProgressionDiscrepancyUpTo x q := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc le_rfl hQR)
        intro q _ _
        exact maxCenteredProgressionDiscrepancyUpTo_nonneg x q
      _ ≤ (C + 40 * vaughanProgressionMeanConstant
            (Real.log 4 + 4)) * (x : ℝ) /
          Real.rpow (Real.log (x : ℝ)) A :=
        hbase x hxBase R le_rfl hRrange

end

theorem ae_sum_add_mul_eval_ne_pi
    {ι : Type} [Fintype ι] (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (j : ι) [NullSingletonClass (ν j)]
    (a b : ℝ) (ha : 0 ≤ a) :
    ∀ᵐ x ∂Measure.pi ν, (∑ i : ι, x i) + a * x j ≠ b := by
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun i => i = j)
  have he := measurePreserving_piEquivPiSubtypeProd ν (fun i => i = j)
  have hP : MeasurableSet {x : ι → ℝ | (∑ i : ι, x i) + a * x j ≠ b} :=
    (measurableSet_eq_fun
      ((Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i).add
        (measurable_const.mul (measurable_pi_apply j))) measurable_const).compl
  rw [← he.symm.map_eq, ae_map_iff e.symm.measurable.aemeasurable hP]
  have hpair := hP.preimage e.symm.measurable
  rw [Set.preimage_ofPred_eq] at hpair
  apply (Measure.ae_prod_iff_ae_ae hpair).2
  apply (Measure.ae_ae_comm
    (p := fun z y => (∑ i : ι, e.symm (z, y) i) + a * e.symm (z, y) j ≠ b)
    hpair).2
  filter_upwards [] with y
  let : Fintype {i : ι // i = j} := Subtype.fintype (fun i => i = j)
  have hz : ∀ᵐ z ∂Measure.pi (fun i : {i : ι // i = j} => ν i),
      z ⟨j, rfl⟩ ≠ (b - ∑ i : {i : ι // ¬ i = j}, y i) / (1 + a) :=
    Measure.ae_eval_ne (fun i : {i : ι // i = j} => ν i) ⟨j, rfl⟩ _
  refine hz.mono ?_
  intro z hz
  have hj : e.symm (z, y) j = z ⟨j, rfl⟩ := by
    simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
  have hsum : (∑ i : ι, e.symm (z, y) i) =
      z ⟨j, rfl⟩ + ∑ i : {i : ι // ¬ i = j}, y i := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i : ι => i = j)
      (fun i => e.symm (z, y) i)]
    congr 1
    · calc
        (∑ i : {i : ι // i = j}, e.symm (z, y) i) = ∑ i : {i : ι // i = j}, z i := by
          apply Finset.sum_congr rfl
          intro i _
          have hi : (⟨j, rfl⟩ : {i : ι // i = j}) = i := Subtype.ext i.property.symm
          simpa [e, MeasurableEquiv.piEquivPiSubtypeProd,
            Equiv.piEquivPiSubtypeProd, i.property] using congrArg z hi
        _ = z ⟨j, rfl⟩ := Fintype.sum_subsingleton _ _
    · apply Finset.sum_congr rfl
      intro i _
      simp [e, MeasurableEquiv.piEquivPiSubtypeProd,
        Equiv.piEquivPiSubtypeProd, i.property]
  intro h
  apply hz
  apply (eq_div_iff (by linarith : (1 : ℝ) + a ≠ 0)).2
  rw [hsum, hj] at h
  linarith only [h]

theorem ae_finset_sum_add_mul_eval_ne_infinitePi
    {ι : Type} (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (S : Finset ι) (j : ι) (hj : j ∈ S) [NullSingletonClass (ν j)]
    (a b : ℝ) (ha : 0 ≤ a) :
    ∀ᵐ x ∂Measure.infinitePi ν, (∑ i ∈ S, x i) + a * x j ≠ b := by
  classical
  have h := ae_sum_add_mul_eval_ne_pi (fun i : S => ν i) ⟨j, hj⟩ a b ha
  have hrestrict : MeasurePreserving S.restrict (Measure.infinitePi ν)
      (Measure.pi fun i : S => ν i) :=
    ⟨S.measurable_restrict, Measure.infinitePi_map_restrict ν⟩
  simpa only [Finset.restrict, Finset.sum_coe_sort] using
    hrestrict.quasiMeasurePreserving.ae h

theorem cappedDyadicIntensity_ae_marks_mem_bands_and_affine_ne
    (κ : ℝ) (d : ℕ) (a b : ℝ) (ha : 0 ≤ a) :
    let μ : ℤ → FiniteMeasure ℝ := cappedDyadicIntensity κ
    let ν : ℤ → Measure (ℕ × (ℕ → ℝ)) := fun k =>
      (ProbabilityTheory.poissonMeasure (μ k).mass).prod
        (Measure.infinitePi (fun _ : ℕ => ((μ k).normalize : Measure ℝ)))
    let ρ := Measure.infinitePi (fun u : Fin d × ℤ => ν u.2)
    ∀ᵐ Ω ∂ρ,
      (∀ (u : Fin d × ℤ) (n : ℕ), n < (Ω u).1 →
        (2 : ℝ) ^ u.2 < (Ω u).2 n ∧ (Ω u).2 n ≤ κ ∧
          (Ω u).2 n ≤ (2 : ℝ) ^ (u.2 + 1)) ∧
      ∀ (S : Finset ((Fin d × ℤ) × ℕ)) (j : (Fin d × ℤ) × ℕ),
        j ∈ S → j.2 < (Ω j.1).1 →
        (∑ v ∈ S, (Ω v.1).2 v.2) + a * (Ω j.1).2 j.2 ≠ b := by
  classical
  intro μ ν ρ
  let : ∀ k : ℤ, IsProbabilityMeasure (ν k) := fun k => by
    dsimp only [ν]
    infer_instance
  have hzero (k : ℤ) (hz : μ k = 0) : ∀ᵐ p ∂ν k, p.1 = 0 := by
    have hm : (μ k).mass = 0 := congrArg FiniteMeasure.mass hz
    have hc : ∀ᵐ n ∂ProbabilityTheory.poissonMeasure (μ k).mass, n = 0 := by
      rw [ae_iff]
      change ProbabilityTheory.poissonMeasure (μ k).mass ({0} : Set ℕ)ᶜ = 0
      rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ]
      simp [hm, ProbabilityTheory.poissonMeasure_singleton]
    exact measurePreserving_fst.quasiMeasurePreserving.ae hc
  have hused : ∀ᵐ Ω ∂ρ,
      ∀ (u : Fin d × ℤ) (n : ℕ), n < (Ω u).1 →
        (2 : ℝ) ^ u.2 < (Ω u).2 n ∧ (Ω u).2 n ≤ κ ∧
          (Ω u).2 n ≤ (2 : ℝ) ^ (u.2 + 1) := by
    rw [ae_all_iff]
    intro u
    have hu : ∀ᵐ p ∂ν u.2, ∀ n : ℕ, n < p.1 →
        (2 : ℝ) ^ u.2 < p.2 n ∧ p.2 n ≤ κ ∧
          p.2 n ≤ (2 : ℝ) ^ (u.2 + 1) := by
      by_cases hz : μ u.2 = 0
      · filter_upwards [hzero u.2 hz] with p hp n hn
        omega
      · let B := Set.Ioc ((2 : ℝ) ^ u.2) (min κ ((2 : ℝ) ^ (u.2 + 1)))
        have hcap : (μ u.2 : Measure ℝ) Bᶜ = 0 :=
          (cappedDyadicIntensity_measure κ u.2).2
        have hm : ∀ᵐ t ∂((μ u.2).normalize : Measure ℝ), t ∈ B := by
          rw [ae_iff]
          change ((μ u.2).normalize : Measure ℝ) Bᶜ = 0
          rw [(μ u.2).toMeasure_normalize_eq_of_ne_zero hz,
            smul_apply, hcap, smul_zero]
        have hs : ∀ᵐ z ∂Measure.infinitePi
            (fun _ : ℕ => ((μ u.2).normalize : Measure ℝ)), ∀ n : ℕ, z n ∈ B := by
          rw [ae_all_iff]
          intro n
          exact (measurePreserving_eval_infinitePi
            (fun _ : ℕ => ((μ u.2).normalize : Measure ℝ)) n).quasiMeasurePreserving.ae hm
        have hp : ∀ᵐ p ∂ν u.2, ∀ n : ℕ, p.2 n ∈ B :=
          measurePreserving_snd.quasiMeasurePreserving.ae hs
        filter_upwards [hp] with p hp n _
        exact ⟨(hp n).1, (le_min_iff.mp (hp n).2).1, (le_min_iff.mp (hp n).2).2⟩
    exact (measurePreserving_eval_infinitePi (fun u : Fin d × ℤ => ν u.2)
      u).quasiMeasurePreserving.ae hu
  let mark : ((Fin d × ℤ) → ℕ × (ℕ → ℝ)) → ((Fin d × ℤ) × ℕ) → ℝ :=
    fun Ω v => (Ω v.1).2 v.2
  have hm : Measurable mark :=
    Measurable.of_eval fun v =>
      (measurable_pi_apply v.2).comp (measurable_snd.comp (measurable_pi_apply v.1))
  have hmarks : ρ.map (fun Ω u => (Ω u).2) =
      Measure.infinitePi (fun u : Fin d × ℤ =>
        Measure.infinitePi (fun _ : ℕ => ((μ u.2).normalize : Measure ℝ))) := by
    rw [Measure.infinitePi_map_pi _ (fun _ => measurable_snd)]
    simp only [ν, Measure.map_snd_prod, measure_univ, one_smul]
  have hsecond : Measurable
      (fun Ω : (Fin d × ℤ) → ℕ × (ℕ → ℝ) => fun u => (Ω u).2) :=
    Measurable.of_eval fun u => measurable_snd.comp (measurable_pi_apply u)
  have hmarklaw : ρ.map mark =
      Measure.infinitePi
        (fun v : (Fin d × ℤ) × ℕ => ((μ v.1.2).normalize : Measure ℝ)) := by
    calc
      ρ.map mark = (ρ.map (fun Ω u => (Ω u).2)).map
          (MeasurableEquiv.curry (Fin d × ℤ) ℕ ℝ).symm :=
        (Measure.map_map (MeasurableEquiv.curry (Fin d × ℤ) ℕ ℝ).symm.measurable
          hsecond).symm
      _ = _ := by
        rw [hmarks, Measure.infinitePi_map_curry_symm]
  have hgeneral : ∀ᵐ Ω ∂ρ,
      ∀ (S : Finset ((Fin d × ℤ) × ℕ)) (j : (Fin d × ℤ) × ℕ),
        j ∈ S → j.2 < (Ω j.1).1 →
        (∑ v ∈ S, (Ω v.1).2 v.2) + a * (Ω j.1).2 j.2 ≠ b := by
    rw [ae_all_iff]
    intro S
    rw [ae_all_iff]
    intro j
    by_cases hj : j ∈ S
    · by_cases hz : μ j.1.2 = 0
      · have hc := (measurePreserving_eval_infinitePi
          (fun u : Fin d × ℤ => ν u.2) j.1).quasiMeasurePreserving.ae
            (hzero j.1.2 hz)
        filter_upwards [hc] with Ω hΩ _ hused
        have hzcount : (Ω j.1).1 = 0 := hΩ
        exact (Nat.not_lt_zero _ (hzcount ▸ hused)).elim
      · let : NullSingletonClass ((μ j.1.2).normalize : Measure ℝ) := by
          refine ⟨fun x => ?_⟩
          rw [(μ j.1.2).toMeasure_normalize_eq_of_ne_zero hz,
            (cappedDyadicIntensity_measure κ j.1.2).1]
          simp [smul_apply]
        have h := ae_finset_sum_add_mul_eval_ne_infinitePi
          (fun v : (Fin d × ℤ) × ℕ => ((μ v.1.2).normalize : Measure ℝ)) S j hj a b ha
        have hmap : ∀ᵐ z ∂ρ.map mark, (∑ v ∈ S, z v) + a * z j ≠ b := by
          rw [hmarklaw]
          exact h
        filter_upwards [ae_of_ae_map hm.aemeasurable hmap] with Ω hΩ _ _
        exact hΩ
    · exact ae_of_all _ fun _ h => (hj h).elim
  filter_upwards [hused, hgeneral] with Ω hΩ hG
  exact ⟨hΩ, hG⟩

theorem exists_finset_sum_finiteFragments_restrict_Ioi_eq_sum_dirac
    (κ δ : ℝ) (hκ : 0 < κ) (hδ : 0 < δ) (d : ℕ)
    (Ω : (Fin d × ℤ) → ℕ × (ℕ → ℝ))
    (hΩ : ∀ (u : Fin d × ℤ) (n : ℕ), n < (Ω u).1 →
      (2 : ℝ) ^ u.2 < (Ω u).2 n ∧ (Ω u).2 n ≤ κ ∧
        (Ω u).2 n ≤ (2 : ℝ) ^ (u.2 + 1))
    (hfinite : ∀ i : Fin d, IsFiniteMeasure
      (Measure.sum (fun k : ℤ =>
        (weightedEmpirical (Ω (i, k)).1 (fun n => (Ω (i, k)).2 n.val) : Measure ℝ)))) :
    let X : Fin d → FiniteMeasure ℝ := fun i =>
      finiteFragments (fun k =>
        weightedEmpirical (Ω (i, k)).1 (fun n => (Ω (i, k)).2 n.val))
    ∃ S : Finset ((Fin d × ℤ) × ℕ),
      (∀ v ∈ S, v.2 < (Ω v.1).1 ∧ δ < (Ω v.1).2 v.2) ∧
      (∑ i : Fin d, (X i : Measure ℝ)).restrict (Set.Ioi δ) =
        ∑ v ∈ S, ENNReal.ofReal ((Ω v.1).2 v.2) • Measure.dirac ((Ω v.1).2 v.2) := by
  classical
  intro X
  let ξ (i : Fin d) (k : ℤ) :=
    weightedEmpirical (Ω (i, k)).1 (fun n => (Ω (i, k)).2 n.val)
  let M (i : Fin d) := Measure.sum (fun k : ℤ => (ξ i k : Measure ℝ))
  let mark (v : (Fin d × ℤ) × ℕ) := (Ω v.1).2 v.2
  let atom (u : ℝ) : Measure ℝ := ENNReal.ofReal u • Measure.dirac u
  have hX (i : Fin d) : (X i : Measure ℝ) = M i := by
    have hi : X i = (⟨M i, hfinite i⟩ : FiniteMeasure ℝ) := dite_eq_left (hfinite i)
    exact congrArg (fun Z : FiniteMeasure ℝ => (Z : Measure ℝ)) hi
  obtain ⟨lo, hlo⟩ := exists_mem_Ioc_zpow hδ (by norm_num : (1 : ℝ) < 2)
  obtain ⟨hi, hhi⟩ := exists_mem_Ioc_zpow hκ (by norm_num : (1 : ℝ) < 2)
  let W : Finset ℤ := Finset.Icc lo hi
  let A : Finset (Fin d × ℤ) := Finset.univ ×ˢ W
  let indices (u : Fin d × ℤ) : Finset ((Fin d × ℤ) × ℕ) :=
    (Finset.range (Ω u).1).image (fun n => (u, n))
  let R := A.biUnion indices
  let S := R.filter (fun v => δ < mark v)
  have hband (u : Fin d × ℤ) (n : ℕ) (hn : n < (Ω u).1)
      (hδn : δ < (Ω u).2 n) : u.2 ∈ W := by
    apply Finset.mem_Icc.mpr
    constructor
    · by_contra hlow
      have hle : u.2 + 1 ≤ lo := by omega
      have hupper : (Ω u).2 n ≤ (2 : ℝ) ^ lo :=
        (hΩ u n hn).2.2.trans (zpow_le_zpow_right₀ (by norm_num) hle)
      exact (lt_trans hlo.1 hδn).not_ge hupper
    · by_contra hhigh
      have hle : hi + 1 ≤ u.2 := by omega
      have hupper : κ ≤ (2 : ℝ) ^ u.2 :=
        hhi.2.trans (zpow_le_zpow_right₀ (by norm_num) hle)
      exact (lt_of_le_of_lt hupper (hΩ u n hn).1).not_ge (hΩ u n hn).2.1
  have hrestrict (u : Fin d × ℤ) :
      (ξ u.1 u.2 : Measure ℝ).restrict (Set.Ioi δ) =
        ∑ n ∈ Finset.range (Ω u).1,
          if δ < mark (u, n) then atom (mark (u, n)) else 0 := by
    rw [coe_weightedEmpirical]
    conv_lhs =>
      rw [← Measure.sum_fintype, Measure.restrict_sum _ measurableSet_Ioi,
        Measure.sum_fintype]
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro n _
    simp only [Measure.restrict_smul, restrict_dirac, Set.mem_Ioi, atom, mark,
      smul_ite, smul_zero]
  have houtside (i : Fin d) (k : ℤ) (hk : k ∉ W) :
      (ξ i k : Measure ℝ).restrict (Set.Ioi δ) = 0 := by
    rw [hrestrict (i, k)]
    apply Finset.sum_eq_zero
    intro n hn
    have hz : ¬ δ < mark ((i, k), n) :=
      fun h => hk (hband (i, k) n (Finset.mem_range.mp hn) h)
    exact ite_eq_right hz
  have hcut (i : Fin d) :
      (M i).restrict (Set.Ioi δ) =
        ∑ k ∈ W, (ξ i k : Measure ℝ).restrict (Set.Ioi δ) := by
    apply Measure.ext
    intro s hs
    change (Measure.sum (fun k : ℤ => (ξ i k : Measure ℝ))).restrict (Set.Ioi δ) s = _
    rw [Measure.restrict_sum _ measurableSet_Ioi, Measure.sum_apply _ hs,
      gap186SumApply]
    exact tsum_eq_sum (s := W) fun k hk => by simp [houtside i k hk]
  have hdis : Set.PairwiseDisjoint (A : Set (Fin d × ℤ)) indices := by
    intro u _ v _ huv
    apply Finset.disjoint_left.mpr
    intro z hzu hzv
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hzu
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hzv
    exact huv (congrArg Prod.fst hm).symm
  have hused (v : (Fin d × ℤ) × ℕ) (hv : v ∈ R) :
      v.2 < (Ω v.1).1 := by
    obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_range.mp hn
  refine ⟨S, ?_, ?_⟩
  · intro v hv
    exact ⟨hused v (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩
  · calc
      (∑ i : Fin d, (X i : Measure ℝ)).restrict (Set.Ioi δ) =
          ∑ i : Fin d, (M i).restrict (Set.Ioi δ) := by
        simp_rw [hX]
        rw [← Measure.sum_fintype, Measure.restrict_sum _ measurableSet_Ioi,
          Measure.sum_fintype]
      _ = ∑ i : Fin d, ∑ k ∈ W, (ξ i k : Measure ℝ).restrict (Set.Ioi δ) :=
        Finset.sum_congr rfl fun i _ => hcut i
      _ = ∑ u ∈ A, (ξ u.1 u.2 : Measure ℝ).restrict (Set.Ioi δ) :=
        (Finset.sum_product Finset.univ W
          (fun u : Fin d × ℤ => (ξ u.1 u.2 : Measure ℝ).restrict (Set.Ioi δ))).symm
      _ = ∑ u ∈ A, ∑ n ∈ Finset.range (Ω u).1,
          if δ < mark (u, n) then atom (mark (u, n)) else 0 :=
        Finset.sum_congr rfl fun u _ => hrestrict u
      _ = ∑ v ∈ R, if δ < mark v then atom (mark v) else 0 := by
        rw [Finset.sum_biUnion hdis]
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_image]
        intro n _ m _ hnm
        exact (Prod.mk.inj hnm).2
      _ = ∑ v ∈ S, atom (mark v) :=
        (Finset.sum_filter (s := R) (fun v => δ < mark v) (fun v => atom (mark v))).symm

end PrimeGap186

open scoped ContDiff Manifold in
theorem MeasureTheory.MemLp.exists_contDiff_tsupport_subset_eLpNorm_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E}
    [MeasureTheory.IsFiniteMeasure μ] {f : E → ℝ}
    (hf : MeasureTheory.MemLp f 2 μ) {K U : Set E} (hK : IsCompact K)
    (hfK : Function.support f ⊆ K) (hU : IsOpen U) (hKU : K ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      MeasureTheory.eLpNorm (f - g) 2 μ ≤ ENNReal.ofReal ε := by
  classical
  obtain ⟨V, hV, hKV, hVU, _⟩ :=
    exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨θ, hθ0, hθ1, hθbounds⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed (𝓘(ℝ, E)) (n := ⊤)
      hV.isClosed_compl hK.isClosed
      (Set.disjoint_left.mpr fun x hxV hxK ↦ hxV (hKV hxK))
  obtain ⟨g, hgCompact, hgSmooth, hgε⟩ :=
    hf.exist_eLpNorm_sub_le (by norm_num) (by norm_num) hε
  have hθsupp : Function.support (fun x : E ↦ θ x) ⊆ V := by
    intro x hx
    by_contra hxV
    exact hx (hθ0 hxV)
  have hθf (x : E) : θ x * f x = f x := by
    by_cases hx : f x = 0
    · simp [hx]
    · calc
        θ x * f x = 1 * f x := congrArg (fun r : ℝ ↦ r * f x) (hθ1 (hfK hx))
        _ = f x := one_mul _
  refine ⟨fun x ↦ θ x * g x, θ.contMDiff.contDiff.mul hgSmooth, hgCompact.mul_left,
    ?_, ?_⟩
  · exact (tsupport_mul_subset_left (f := fun x ↦ θ x) (g := g)).trans
      ((closure_mono hθsupp).trans hVU)
  · refine (MeasureTheory.eLpNorm_mono
      (hf.aestronglyMeasurable.sub (θ.contMDiff.contDiff.continuous.mul
        hgSmooth.continuous).aestronglyMeasurable) fun x ↦ ?_).trans hgε
    calc
      ‖f x - θ x * g x‖ = ‖θ x * (f x - g x)‖ := by rw [mul_sub, hθf x]
      _ = θ x * ‖f x - g x‖ := by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hθbounds x).1]
      _ ≤ ‖f x - g x‖ := mul_le_of_le_one_left (norm_nonneg _) (hθbounds x).2

section
open Polynomial

universe u v w

namespace PrimeGap186

open Classical in
theorem reciprocalUnitPhase_and_product_norm
    (q : ℕ) [NeZero q]
    (M : (p : q.primeFactors) → Finset (ZMod p.1))
    (a : (p : q.primeFactors) → ZMod p.1 → ZMod p.1) :
    (∀ c x : ZMod q,
      ‖reciprocalUnitPhase q c x‖ = if IsUnit x then 1 else 0) ∧
    (∀ x : ZMod q,
      ‖maskedReciprocalProduct q M a x‖ =
        if ∀ p : q.primeFactors, (x.val : ZMod p.1) ∉ M p then 1 else 0) ∧
    (∀ x : ZMod q, ‖maskedReciprocalProduct q M a x‖ ≤ 1) ∧
    (q = 1 → ∀ x : ZMod q, maskedReciprocalProduct q M a x = 1) ∧
    (∀ c x : ZMod 1, reciprocalUnitPhase 1 c x = 1) := by
  have hnproc (c x : ZMod q) : ‖reciprocalUnitPhase q c x‖ =
      if IsUnit x then 1 else 0 := by
    by_cases h : IsUnit x
    · rw [reciprocalUnitPhase, ite_eq_left h, ite_eq_left h, ZMod.stdAddChar_apply]
      exact Circle.norm_coe _
    · simp [reciprocalUnitPhase, h]
  have hnprod (x : ZMod q) : ‖maskedReciprocalProduct q M a x‖ =
      if ∀ p : q.primeFactors, (x.val : ZMod p.1) ∉ M p then 1 else 0 := by
    rw [maskedReciprocalProduct, norm_prod]
    have natt (u : q.primeFactors) : ‖@maskedReciprocalLocal u.1
      ⟨Nat.prime_of_mem_primeFactors u.2⟩ (M u) (a u) (x.val : ZMod u.1)‖ =
      if (x.val : ZMod u.1) ∈ M u then 0 else 1 :=
      @norm_maskedReciprocalLocal u.1 ⟨Nat.prime_of_mem_primeFactors u.2⟩ _ _ _
    simp_rw [natt]
    by_cases hall : ∀ p : q.primeFactors, (x.val : ZMod p.1) ∉ M p
    · rw [ite_eq_left hall]
      apply Finset.prod_eq_one
      intro i hi
      simp only [hall i, ite_false]
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨j, hj⟩ := hall
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      have hxj : x.cast ∈ (M j) := by simpa [← ZMod.natCast_val] using hj
      simp [hxj]
  refine ⟨hnproc, hnprod, ?_, ?_, ?_⟩
  · intro x
    rw [hnprod x]
    split_ifs <;> norm_num
  · intro hq x
    subst q
    change (∏ p : (1 : ℕ).primeFactors, _) = _
    let : IsEmpty (1 : ℕ).primeFactors := by
      apply Set.isEmpty_coe_sort.2
      simp
    simp
  · intro c x
    rw [reciprocalUnitPhase, ite_eq_left (show IsUnit x by
      rw [Subsingleton.elim x (1 : ZMod 1)]; exact isUnit_one)]
    have hx : c * x⁻¹ = 0 := Subsingleton.elim _ 0
    simp [hx]

theorem exclusive_inv_product (q m n k : ℕ) [NeZero q] [NeZero m] [NeZero n]
    (hmq : m ∣ q) (hms : Squarefree m) :
    (∏ j : q.primeFactors,
      if j.1 ∣ m ∧ ¬j.1 ∣ n ∧ ¬j.1 ∣ k then (j.1 : ℝ)⁻¹ else 1) =
        (Nat.gcd k (m / m.gcd n) : ℝ) / (m / m.gcd n : ℕ) := by
  classical
  let δ := m / m.gcd n
  have hmpos : 0 < m := NeZero.pos m
  have hdpos : 0 < δ := Nat.div_pos (Nat.gcd_le_left n hmpos) (Nat.gcd_pos_of_pos_left n hmpos)
  let _ : NeZero δ := NeZero.mk (Nat.ne_of_gt hdpos)
  have hdq : δ ∣ q := (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m n)).trans hmq
  have hdS : Squarefree δ :=
    Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m n)) hms
  have hchar (u : q.primeFactors) : u.val ∣ δ ↔ u.val ∣ m ∧ ¬u.val ∣ n := by
    have hchr : u.1.Prime := Nat.prime_of_mem_primeFactors u.2
    have hdelta : u.1 ∈ δ.primeFactors ↔ u.1 ∣ δ :=
      (Nat.mem_primeFactors_of_ne_zero (NeZero.ne δ)).trans (by simp [hchr])
    rw [← hdelta]
    dsimp [δ]
    rw [Nat.primeFactors_div_gcd hms (NeZero.ne n), Finset.mem_sdiff,
      Nat.mem_primeFactors_of_ne_zero (NeZero.ne m), Nat.mem_primeFactors_of_ne_zero (NeZero.ne n)]
    simp [hchr]
  calc
    _ = ∏ u : q.primeFactors, if u.val ∣ δ then
        (if ¬u.val ∣ k then (u.val : ℝ)⁻¹ else 1) else 1 := by
      apply Finset.prod_congr rfl
      intro u hu
      split_ifs with h1 h2 h3 <;> simp_all only [not_false_eq_true, true_and]
      all_goals (exfalso; tauto)
    _ = ∏ p : δ.primeFactors, if ¬p.val ∣ k then (p.val : ℝ)⁻¹ else 1 := by
      apply restrict_divisor_primes q δ hdq
    _ = (Nat.gcd k δ : ℝ) / (δ : ℝ) := by
      rw [show (∏ p : δ.primeFactors, if ¬p.val ∣ k then (p.val : ℝ)⁻¹ else 1) =
          ∏ p ∈ δ.primeFactors.filter (fun p => ¬p ∣ k), (p : ℝ)⁻¹ by
        rw [Finset.prod_coe_sort_eq_attach, Finset.prod_filter]
        exact Finset.prod_attach δ.primeFactors
          (fun p : ℕ => if ¬p ∣ k then (p : ℝ)⁻¹ else 1), inv_primes_not_dvd δ hdS k]
    _ = _ := rfl

theorem reciprocalUnitPhase_pair_mean_norm_le
    (q : ℕ) [NeZero q] (hq : Squarefree q)
    (d : Fin 2 → ℕ) (hd : ∀ i, d i ∣ q) (c ℓ : Fin 2 → ℤ) :
    let δ : Fin 2 → ℕ := fun i => d i / Nat.gcd (d 0) (d 1)
    ‖(∑ x : ZMod q, ∏ i : Fin 2,
        letI : NeZero (d i) :=
          ⟨ne_zero_of_dvd_ne_zero (NeZero.ne q) (hd i)⟩
        reciprocalUnitPhase (d i) (c i : ZMod (d i))
          ((x.val : ZMod (d i)) + (ℓ i : ZMod (d i)))) / (q : ℂ)‖ ≤
      ∏ i : Fin 2, (Nat.gcd (c i).natAbs (δ i) : ℝ) / (δ i : ℝ) := by
  classical
  let I : (p : q.primeFactors) → Finset (Fin 2) := fun p =>
    Finset.univ.filter (fun i => p.1 ∣ d i)
  let M (p : q.primeFactors) := (I p).image (fun i => -(ℓ i : ZMod p.1))
  let a (p : q.primeFactors) : ZMod p.1 → ZMod p.1 := fun z =>
    ∑ i ∈ I p, if -(ℓ i : ZMod p.1) = z then
      (c i : ZMod p.1) * (((d i / p.1 : ℕ) : ZMod p.1)⁻¹) else 0
  let U0 : Finset q.primeFactors := Finset.univ.filter
      (fun z => z.val ∣ d 0 ∧ ¬z.val ∣ d 1 ∧ ¬z.val ∣ (c 0).natAbs)
  let U1 : Finset q.primeFactors := Finset.univ.filter
      (fun z => z.val ∣ d 1 ∧ ¬z.val ∣ d 0 ∧ ¬z.val ∣ (c 1).natAbs)
  let E := U0 ∪ U1
  have hdis : Disjoint U0 U1 := by
    apply Finset.disjoint_left.mpr
    intro z hz h'z
    simp only [U0, U1, Finset.mem_filter, Finset.mem_univ, true_and] at hz h'z
    tauto
  have (p : q.primeFactors) : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have hco (p : q.primeFactors) (i : Fin 2) (hpi : p.1 ∣ d i) :
      (((d i / p.1 : ℕ) : ZMod p.1)⁻¹) ≠ 0 := by
    have hw := isUnit_cofactor_of_squarefree (hq.squarefree_of_dvd (hd i))
      ((Fact.out : Nat.Prime p.1).mem_primeFactors hpi
        (ne_zero_of_dvd_ne_zero (NeZero.ne q) (hd i)))
    exact inv_ne_zero ((isUnit_iff_ne_zero).mp hw)
  have honly (p : q.primeFactors) (i j : Fin 2) (hdiv : p.1 ∣ d i) (hn : ¬p.1 ∣ d j)
      (hnc : ¬p.1 ∣ (c i).natAbs) (hne : j ≠ i) :
      M p = {-(ℓ i : ZMod p.1)} ∧ a p (-(ℓ i : ZMod p.1)) ≠ 0 := by
    have heq : I p = {i} := by
      fin_cases i <;> fin_cases j <;> simp_all [I, Finset.ext_iff, Fin.forall_fin_succ]
    have hc : (c i : ZMod p.1) ≠ 0 := fun hc => hnc (Int.natCast_dvd.mp
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (c i) p.1).mp hc))
    refine ⟨by simp [M, heq], ?_⟩
    simp [a, heq, hc, hco p i hdiv]
  have hbound (p : q.primeFactors) (hpe : p ∈ E) : ∃ v, M p = {v} ∧ a p v ≠ 0 := by
    rcases Finset.mem_union.mp hpe with (h0 | h1)
    · simp only [U0, Finset.mem_filter, Finset.mem_univ, true_and] at h0
      obtain ⟨h00, h01, hc0⟩ := h0
      exact ⟨-(ℓ 0 : ZMod p.1), honly p 0 1 h00 h01 hc0 (by decide)⟩
    · simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      obtain ⟨h10, h11, hc1⟩ := h1
      exact ⟨-(ℓ 1 : ZMod p.1), honly p 1 0 h10 h11 hc1 (by decide)⟩
  let z (p : q.primeFactors) : ZMod p.1 := if hp : p ∈ E then (hbound p hp).choose else 0
  have hE (p : q.primeFactors) (hp : p ∈ E) : M p = {z p} ∧ a p (z p) ≠ 0 := by
    have hf := (hbound p hp).choose_spec
    simpa [z, hp] using hf
  have htem := (reciprocalUnitPhase_pair_eq_maskedReciprocalProduct q hq d hd c ℓ).2
  have ht := (maskedReciprocalProduct_exclusive_mean q hq M a E z hE).2
  simp_rw [htem]
  rw [Fin.prod_univ_two]
  calc
    _ ≤ ∏ p ∈ E, (p.1 : ℝ)⁻¹ := ht
    _ = _ := by
      let _ (i : Fin 2) : NeZero (d i) := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne q) (hd i)⟩
      have hs (i : Fin 2) : Squarefree (d i) := hq.squarefree_of_dvd (hd i)
      rw [Finset.prod_union hdis]
      have h0 : (∏ p ∈ U0, (p.val : ℝ)⁻¹) =
          (Nat.gcd (c 0).natAbs (d 0 / Nat.gcd (d 0) (d 1)) : ℝ) /
            (d 0 / Nat.gcd (d 0) (d 1) : ℕ) := by
        have ht0 := exclusive_inv_product q (d 0) (d 1) (c 0).natAbs (hd 0) (hs 0)
        simpa only [U0, Finset.prod_filter] using ht0
      have h1 : (∏ p ∈ U1, (p.val : ℝ)⁻¹) =
          (Nat.gcd (c 1).natAbs (d 1 / Nat.gcd (d 0) (d 1)) : ℝ) /
            (d 1 / Nat.gcd (d 0) (d 1) : ℕ) := by
        have ht1 := exclusive_inv_product q (d 1) (d 0) (c 1).natAbs (hd 1) (hs 1)
        simpa only [U1, Finset.prod_filter, Nat.gcd_comm (d 1)] using ht1
      rw [h0, h1]

theorem maskedReciprocalProduct_correlation_exact
    (q : ℕ) [NeZero q] (hq : Squarefree q)
    (M : (p : q.primeFactors) → Finset (ZMod p.1))
    (a : (p : q.primeFactors) → ZMod p.1 → ZMod p.1)
    (h : ZMod q) :
    let C : ZMod q → ℂ := fun x =>
      maskedReciprocalProduct q M a (x + h) *
        star (maskedReciprocalProduct q M a x)
    let U : (p : q.primeFactors) → Finset (ZMod p.1) := fun p =>
      M p ∪ (M p).image (fun z => z - (h.val : ZMod p.1))
    let b : (p : q.primeFactors) → ZMod p.1 → ZMod p.1 := fun p z =>
      (if z + (h.val : ZMod p.1) ∈ M p then a p (z + (h.val : ZMod p.1)) else 0) -
        (if z ∈ M p then a p z else 0)
    (∀ p : q.primeFactors, (U p).card ≤ 2 * (M p).card) ∧
    (∀ x : ZMod q, C x = maskedReciprocalProduct q U b x) ∧
    (∀ ξ : ZMod q,
      ZMod.dft C ξ = ∏ p : q.primeFactors,
        letI : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
        ZMod.dft (fun u : ZMod p.1 =>
          maskedReciprocalLocal p.1 (M p) (a p) (u + (h.val : ZMod p.1)) *
            star (maskedReciprocalLocal p.1 (M p) (a p) u))
          (((q / p.1 : ℕ) : ZMod p.1)⁻¹ * (ξ.val : ZMod p.1))) ∧
    (h = 0 → ∀ ξ : ZMod q,
      ZMod.dft C ξ = ∏ p : q.primeFactors,
        letI : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
        let η : ZMod p.1 :=
          ((q / p.1 : ℕ) : ZMod p.1)⁻¹ * (ξ.val : ZMod p.1)
        (if η = 0 then (p.1 : ℂ) else 0) -
          ∑ z ∈ M p, ZMod.stdAddChar (-(z * η))) ∧
    (h = 0 → (∑ x : ZMod q, C x) =
      ∏ p : q.primeFactors, ((p.1 : ℂ) - ((M p).card : ℂ))) := by
  classical
  intro C U b
  let F : (p : q.primeFactors) → ZMod p.1 → ℂ := fun p u =>
    letI : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    maskedReciprocalLocal p.1 (M p) (a p) (u + (h.val : ZMod p.1)) *
      star (maskedReciprocalLocal p.1 (M p) (a p) u)
  have hfactor : C = fun x : ZMod q =>
      ∏ p : q.primeFactors, F p (x.val : ZMod p.1) := by
    funext x
    dsimp only [C, F, maskedReciprocalProduct]
    rw [star_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    have hpq := Nat.dvd_of_mem_primeFactors p.property
    congr 2
    rw [← zmod_castHom_apply_eq_natCast_val hpq, map_add,
      zmod_castHom_apply_eq_natCast_val hpq, zmod_castHom_apply_eq_natCast_val hpq]
  have hfourier (ξ : ZMod q) : ZMod.dft C ξ =
      ∏ p : q.primeFactors,
        letI : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
        ZMod.dft (F p)
          (((q / p.1 : ℕ) : ZMod p.1)⁻¹ * (ξ.val : ZMod p.1)) := by
    rw [hfactor]
    exact (squarefree_crt_character_dft_mean q hq F).2.1 ξ
  refine ⟨?_, ?_, hfourier, ?_, ?_⟩
  · intro p
    let : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    exact (maskedReciprocalLocal_translate p.1 (M p) (a p)
      (h.val : ZMod p.1)).1
  · intro x
    rw [hfactor, maskedReciprocalProduct]
    apply Finset.prod_congr rfl
    intro p _
    let : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    exact (maskedReciprocalLocal_translate p.1 (M p) (a p)
      (h.val : ZMod p.1)).2 (x.val : ZMod p.1)
  · intro hh ξ
    rw [hfourier]
    apply Finset.prod_congr rfl
    intro p _
    let : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    simpa only [F, hh, ZMod.val_zero, Nat.cast_zero, add_zero] using
      (diag_dft_local p.1 (M p) (a p)
        (((q / p.1 : ℕ) : ZMod p.1)⁻¹ * (ξ.val : ZMod p.1)))
  · intro hh
    rw [← ZMod.dft_apply_zero, hfourier]
    apply Finset.prod_congr rfl
    intro p _
    let : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    simpa only [F, hh, ZMod.val_zero, Nat.cast_zero, add_zero, mul_zero,
      neg_zero, ite_true, AddChar.map_zero_eq_one, Finset.sum_const,
      nsmul_eq_mul, mul_one] using
      (diag_dft_local p.1 (M p) (a p) (0 : ZMod p.1))

end PrimeGap186
end
